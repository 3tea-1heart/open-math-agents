import OMAStatements.S_lieb_simon_monotonicity_electronic_energy

-- Reduction lieb-simon-monotonicity-electronic-energy.R1 of Does the electronic energy of a neutral molecule always rise when it is stretched?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_lieb_simon_monotonicity_electronic_energy_R1

open OMA.S_lieb_simon_monotonicity_electronic_energy MeasureTheory Filter Topology

/- Lieb and Simon, J. Phys. B 11 (1978), L537–L538, following Theorem 2.
The paper uses kinetic coefficient one. In the project units with coefficient
one half, the energy at λ is twice the paper energy at 2λ by change of
length units. Both use physical electron repulsion and no internuclear term.
All variational estimates below use a single nuclear configuration. -/

/-- A single neutral atom at the origin. This asks for integrability
of its potential form and a finite lower bound for its form quotient. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible ψ → normSq ψ ≠ 0 →
      let Z := fun _ : Fin 1 => (N : ℝ)
      let O := fun _ : Fin 1 => (0 : E3)
      (∀ s, Integrable (fun x => coulomb Z O x * ‖ψ s x‖ ^ 2)) ∧
        -C ≤ (kinetic ψ + potential Z O ψ) / normSq ψ

/-- A local descent problem. At fixed nuclear positions, any trial with
normalized virial at least ε can be improved in energy by at least δ.
The improvement may depend on ε and the molecule, but is uniform over
these trials. There is no ground energy in this test. -/
def H2 : Prop :=
  ∀ (M : ℕ) (z : Fin M → ℕ) (R : Fin M → E3),
    2 ≤ M → (∀ j, 1 ≤ z j) → Function.Injective R →
    let Z := fun j => (z j : ℝ)
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ψ : (Fin (∑ j, z j) → Fin 2) → (Fin (∑ j, z j) → E3) → ℂ,
        Admissible ψ → normSq ψ ≠ 0 →
        ε ≤ (2 * kinetic ψ + potential Z R ψ) / normSq ψ →
        ∃ φ : (Fin (∑ j, z j) → Fin 2) → (Fin (∑ j, z j) → E3) → ℂ,
          Admissible φ ∧ normSq φ ≠ 0 ∧
          (kinetic φ + potential Z R φ) / normSq φ + δ ≤
            (kinetic ψ + potential Z R ψ) / normSq ψ

lemma translate_trial {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) (p : E3) :
    Admissible (fun s (x : Fin N → E3) => ψ s (x + fun _ => p)) := by
  constructor
  · intro s
    exact ⟨(hψ.1 s).1.comp (contDiff_id.add contDiff_const),
      (hψ.1 s).2.comp_homeomorph (Homeomorph.addRight (fun _ => p))⟩
  · intro σ s x
    exact hψ.2 σ s (x + fun _ => p)

lemma translate_norm {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (p : Fin N → E3) : normSq (fun s x => ψ s (x + p)) = normSq ψ := by
  unfold normSq
  exact Finset.sum_congr rfl fun s _ => integral_add_right_eq_self (fun x => ‖ψ s x‖ ^ 2) p

lemma translate_kinetic {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) (p : Fin N → E3) :
    kinetic (fun s x => ψ s (x + p)) = kinetic ψ := by
  have hd (s) (x : Fin N → E3) :
      fderiv ℝ (fun y => ψ s (y + p)) x = fderiv ℝ (ψ s) (x + p) :=
    (((hψ.1 s).1.differentiable one_ne_zero (x + p)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const p)).fderiv
  unfold kinetic
  simp_rw [hd]
  exact Finset.sum_congr rfl fun s _ => integral_add_right_eq_self
    (fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) p

lemma centered_coulomb {N : ℕ} (q : ℝ) (p : E3) (x : Fin N → E3) :
    coulomb (fun _ : Fin 1 => q) (fun _ => (0 : E3)) x =
      coulomb (fun _ : Fin 1 => q) (fun _ => p) (x + fun _ => p) := by
  have h (y : E3) : dist (y + p) p = dist y 0 := by
    simpa only [zero_add] using dist_add_right y 0 p
  simp only [coulomb, Pi.add_apply, h, dist_add_right]

lemma translate_atom {N : ℕ} (q : ℝ) (p : E3)
    (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) :
    potential (fun _ : Fin 1 => q) (fun _ => (0 : E3))
        (fun s x => ψ s (x + fun _ => p)) =
      potential (fun _ : Fin 1 => q) (fun _ => p) ψ := by
  unfold potential
  simp_rw [centered_coulomb q p]
  exact Finset.sum_congr rfl fun s _ => integral_add_right_eq_self
    (fun x => coulomb (fun _ : Fin 1 => q) (fun _ => p) x * ‖ψ s x‖ ^ 2) (fun _ => p)

/- The united-atom comparison (Lieb and Simon, Theorem 3) at the level
of trial forms. Keep the electron repulsion in every single-center form.
Multiplying by the total charge avoids dividing by individual charges. -/
lemma coulomb_average {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (q : ℝ) (hq : ∑ m, Z m = q) (x : Fin N → E3) :
    q * coulomb Z R x =
      ∑ m, Z m * coulomb (fun _ : Fin 1 => q) (fun _ => R m) x := by
  unfold coulomb
  simp only [Fintype.sum_unique, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hq]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma potential_average {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (q : ℝ) (hq : ∑ m, Z m = q) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (hI : ∀ (m : Fin M) s, Integrable (fun x =>
      coulomb (fun _ : Fin 1 => q) (fun _ => R m) x * ‖ψ s x‖ ^ 2)) :
    q * potential Z R ψ =
      ∑ m, Z m * potential (fun _ : Fin 1 => q) (fun _ => R m) ψ := by
  unfold potential
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin M))]
  refine Finset.sum_congr rfl fun s _ => ?_
  let F := fun (m : Fin M) (x : Fin N → E3) =>
    Z m * (coulomb (fun _ : Fin 1 => q) (fun _ => R m) x * ‖ψ s x‖ ^ 2)
  have eq (x : Fin N → E3) : q * (coulomb Z R x * ‖ψ s x‖ ^ 2) = ∑ m, F m x := by
    rw [← mul_assoc, coulomb_average Z R q hq x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  rw [← integral_const_mul]
  simp_rw [eq]
  rw [integral_finsetSum _ (f := F) (fun m _ => (hI m s).const_mul (Z m))]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

lemma form_average {M : ℕ} (Z U : Fin M → ℝ) (q K V D C : ℝ)
    (hq : ∑ m, Z m = q) (hp : 0 < q) (hz : ∀ m, 0 ≤ Z m)
    (hV : q * V = ∑ m, Z m * U m) (h : ∀ m, -C ≤ (K + U m) / D) :
    -C ≤ (K + V) / D := by
  apply le_of_mul_le_mul_left _ hp
  calc
    q * -C = ∑ m, Z m * -C := by rw [← Finset.sum_mul, hq]
    _ ≤ ∑ m, Z m * ((K + U m) / D) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (hz m)
    _ = q * ((K + V) / D) := by
      simp_rw [← mul_div_assoc, mul_add]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hq, hV]

/-- Stability for one atom at the origin suffices for all configurations
of the same positive total charge, with the very same lower bound. -/
lemma molecular_stability (h1 : H1) (M : ℕ) (z : Fin M → ℕ)
    (hM : 2 ≤ M) (hz : ∀ j, 1 ≤ z j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Fin M → E3),
      ∀ ψ : (Fin (∑ j, z j) → Fin 2) → (Fin (∑ j, z j) → E3) → ℂ,
        Admissible ψ → normSq ψ ≠ 0 →
        -C ≤ (kinetic ψ + potential (fun j => (z j : ℝ)) R ψ) / normSq ψ := by
  let N := ∑ j, z j
  have hN : 2 ≤ N := by
    calc
      2 ≤ M := hM
      _ = ∑ _ : Fin M, (1 : ℕ) := by simp
      _ ≤ N := Finset.sum_le_sum fun j _ => hz j
  obtain ⟨C, hC, hbound⟩ := h1 N hN
  refine ⟨C, hC, ?_⟩
  intro R ψ ha hn
  let Z := fun j => (z j : ℝ)
  let Q := fun _ : Fin 1 => (N : ℝ)
  have hs : ∑ m, Z m = (N : ℝ) := (Nat.cast_sum _ _).symm
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hatom (m : Fin M) :
      (∀ s, Integrable (fun x => coulomb Q (fun _ => R m) x * ‖ψ s x‖ ^ 2)) ∧
        -C ≤ (kinetic ψ + potential Q (fun _ => R m) ψ) / normSq ψ := by
    obtain ⟨hI, hb⟩ := hbound _ (translate_trial ha (R m))
      (by rw [translate_norm]; exact hn)
    constructor
    · intro s
      apply ((measurePreserving_add_right volume (fun _ : Fin N => R m)).integrable_comp_emb
        (Homeomorph.addRight (fun _ : Fin N => R m)).measurableEmbedding).mp
      have hi := hI s
      simp_rw [centered_coulomb (N : ℝ) (R m)] at hi
      exact hi
    · rw [translate_kinetic ha, translate_atom, translate_norm] at hb
      exact hb
  exact form_average Z (fun m => potential Q (fun _ => R m) ψ) (N : ℝ)
    (kinetic ψ) (potential Z R ψ) (normSq ψ) C hs hp (fun j => Nat.cast_nonneg _)
    (potential_average Z R (N : ℝ) hs ψ (fun m => (hatom m).1)) (fun m => (hatom m).2)


/- Dilation acts on every electron coordinate, leaving spin unchanged.
There is no amplitude factor. The common Jacobian cancels in the quotient. -/
lemma scale_admissible {N : ℕ}
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (hψ : Admissible ψ)
    {r : ℝ} (hr : 0 < r) : Admissible (fun s x => ψ s (r • x)) := by
  constructor
  · intro s
    refine ⟨?_, (hψ.1 s).2.comp_smul hr.ne'⟩
    exact (hψ.1 s).1.comp (contDiff_id.const_smul r)
  · intro σ s x
    exact hψ.2 σ s (r • x)

lemma scale_inverse_distance (a : ℝ) (x y : E3) {r : ℝ} (hr : 0 < r) :
    a / dist x y = r * (a / dist (r • x) (r • y)) := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr,
    ← mul_div_assoc, mul_div_mul_left _ _ hr.ne']

lemma scale_coulomb {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (x : Fin N → E3) (r : ℝ) (hr : 0 < r) :
    coulomb Z R x = r * coulomb Z (r • R) (r • x) := by
  unfold coulomb
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg]
    exact congrArg Neg.neg (scale_inverse_distance (Z j) (x i) (R j) hr)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact scale_inverse_distance 1 (x i) (x j) hr
    · exact (mul_zero r).symm

lemma scale_integral {N : ℕ} (f : (Fin N → E3) → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f (r • x)) = (r ^ Module.finrank ℝ (Fin N → E3))⁻¹ * ∫ x, f x :=
  Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)

lemma scale_norm {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    {r : ℝ} (hr : 0 < r) :
    normSq (fun s x => ψ s (r • x)) =
      (r ^ Module.finrank ℝ (Fin N → E3))⁻¹ * normSq ψ := by
  unfold normSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => scale_integral (fun x => ‖ψ s x‖ ^ 2) hr

lemma scale_potential {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) {r : ℝ} (hr : 0 < r) :
    potential Z R (fun s x => ψ s (r • x)) =
      r * ((r ^ Module.finrank ℝ (Fin N → E3))⁻¹ * potential Z (r • R) ψ) := by
  unfold potential
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let F := fun x : Fin N → E3 => coulomb Z (r • R) x * ‖ψ s x‖ ^ 2
  have hF (x : Fin N → E3) :
      coulomb Z R x * ‖ψ s (r • x)‖ ^ 2 = r * F (r • x) := by
    rw [scale_coulomb Z R x r hr, mul_assoc]
  simp_rw [hF]
  rw [integral_const_mul, scale_integral F hr]

lemma scale_derivative {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (x v : Fin N → E3) (r : ℝ) :
    fderiv ℝ (fun y => f (r • y)) x v = r • fderiv ℝ f (r • x) v := by
  have hd := (hf.differentiable one_ne_zero (r • x)).hasFDerivAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r
  have hh := (hd.comp x hi).fderiv
  exact (congrArg (fun g : (Fin N → E3) →L[ℝ] ℂ => g v) hh).trans
    ((fderiv ℝ f (r • x)).map_smul r v)

lemma scale_density {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    (x : Fin N → E3) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * (∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (fun y => f (r • y)) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
    r ^ 2 * ((1 / 2 : ℝ) * (∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ f (r • x) (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) := by
  rw [mul_left_comm (r ^ 2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scale_derivative hf, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]

lemma scale_kinetic {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) {r : ℝ} (hr : 0 < r) :
    kinetic (fun s x => ψ s (r • x)) =
      r ^ 2 * ((r ^ Module.finrank ℝ (Fin N → E3))⁻¹ * kinetic ψ) := by
  unfold kinetic
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [fun x => scale_density (hψ.1 s).1 x hr]
  rw [integral_const_mul]
  exact congrArg (r ^ 2 * ·) (scale_integral (fun x =>
    (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) hr)

lemma mass_pos {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (h : normSq ψ ≠ 0) : 0 < normSq ψ := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _) h.symm

lemma scale_quotient {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (hψ : Admissible ψ)
    {r : ℝ} (hr : 0 < r) :
    (kinetic (fun s x => ψ s (r • x)) + potential Z R (fun s x => ψ s (r • x))) /
        normSq (fun s x => ψ s (r • x)) =
      r ^ 2 * (kinetic ψ / normSq ψ) + r * (potential Z (r • R) ψ / normSq ψ) := by
  rw [scale_kinetic hψ hr, scale_potential Z R ψ hr, scale_norm ψ hr]
  let J := (r ^ Module.finrank ℝ (Fin N → E3))⁻¹
  have hJ : J ≠ 0 := by unfold J; positivity
  rw [mul_left_comm (r ^ 2) J, mul_left_comm r J, ← mul_add,
    mul_div_mul_left _ _ hJ, add_div, mul_div_assoc, mul_div_assoc]

/-- The one-sided quadratic error is divided by two upon bisection.
No continuity assumption is needed. -/
lemma quadratic_order (f : ℝ → ℝ) (x y C : ℝ) (hxy : x ≤ y)
    (h : ∀ u v, x ≤ u → u ≤ v → v ≤ y → f u ≤ f v + C * (v - u) ^ 2) :
    f x ≤ f y := by
  have aux (n : ℕ) : ∀ u v, x ≤ u → u ≤ v → v ≤ y →
      f u ≤ f v + C * (v - u) ^ 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro u v hxu huv hvy
      let m := (u + v) / 2
      have hum : u ≤ m := by unfold m; linarith
      have hmv : m ≤ v := by unfold m; linarith
      have h1 := ih u m hxu hum (hmv.trans hvy)
      have h2 := ih m v (hxu.trans hum) hmv hvy
      calc
        f u ≤ (f v + C * (v - m) ^ 2 * (1 / 2 : ℝ) ^ n) +
            C * (m - u) ^ 2 * (1 / 2 : ℝ) ^ n := h1.trans (add_le_add_left h2 _)
        _ = f v + C * (v - u) ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
          unfold m
          rw [pow_succ]
          ring
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  have lim := (ht.const_mul (C * (y - x) ^ 2)).const_add (f y)
  simpa using ge_of_tendsto' lim (fun n => aux n x y le_rfl hxy le_rfl)

/-- The finite-scale estimate comes from the exact identity
r²T + rV = (T+V) + r(r-1)(2T+V) - (r-1)²(T+V).
The lower form bound controls the final, quadratic term. -/
lemma virial_step (T V E C r δ : ℝ) (hr : 1 ≤ r)
    (hlow : -C ≤ T + V) (hmin : T + V ≤ E + δ) (hvir : 2 * T + V ≤ δ) :
    r ^ 2 * T + r * V ≤ E + C * (r - 1) ^ 2 + (1 + r * (r - 1)) * δ := by
  have h1 := mul_le_mul_of_nonneg_left hlow (sq_nonneg (r - 1))
  have h2 := mul_le_mul_of_nonneg_left hvir
    (mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hr))
  linarith only [hmin, h1, h2]

lemma trial_upper {N M : ℕ} {Z : Fin M → ℝ} {R : Fin M → E3} {C : ℝ}
    (hlow : ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
      -C ≤ (kinetic ψ + potential Z R ψ) / normSq ψ)
    {φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (ha : Admissible φ) (hn : normSq φ ≠ 0) :
    groundEnergy N Z R ≤ (kinetic φ + potential Z R φ) / normSq φ := by
  unfold groundEnergy
  refine csInf_le ?_ ⟨φ, ha, hn, rfl⟩
  refine ⟨-C, ?_⟩
  rintro _ ⟨ψ, hψ, hnψ, rfl⟩
  exact hlow ψ hψ hnψ

/-- A variational infimum can be approached by trials even when the
minimizing state is outside the chosen class. -/
lemma near_inf {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (hne : ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      (kinetic ψ + potential Z R ψ) / normSq ψ < groundEnergy N Z R + δ := by
  obtain ⟨φ, ha, hn⟩ := hne
  let S : Set ℝ := {e | ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
    Admissible ψ ∧ normSq ψ ≠ 0 ∧ e = (kinetic ψ + potential Z R ψ) / normSq ψ}
  have hs : S.Nonempty := ⟨_, φ, ha, hn, rfl⟩
  have hlt : sInf S < sInf S + δ := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨ψ, hψ, hnorm, rfl⟩, hclose⟩ := exists_lt_of_csInf_lt hs hlt
  exact ⟨ψ, hψ, hnorm, hclose⟩

lemma empty_form {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (hne : ¬ ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0) :
    groundEnergy N Z R = sInf (∅ : Set ℝ) := by
  unfold groundEnergy
  congr 1
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨ψ, hψ, hn, _⟩
  exact hne ⟨ψ, hψ, hn⟩

lemma finite_stretch {M N : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3) (C r : ℝ)
    (hr : 1 ≤ r)
    (hbase : ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible ψ → normSq ψ ≠ 0 → -C ≤ (kinetic ψ + potential Z R ψ) / normSq ψ)
    (hfar : ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible ψ → normSq ψ ≠ 0 → -C ≤ (kinetic ψ + potential Z (r • R) ψ) / normSq ψ)
    (hvir : ∀ δ : ℝ, 0 < δ →
      ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
        (kinetic ψ + potential Z (r • R) ψ) / normSq ψ ≤ groundEnergy N Z (r • R) + δ ∧
        (2 * kinetic ψ + potential Z (r • R) ψ) / normSq ψ ≤ δ) :
    groundEnergy N Z R ≤ groundEnergy N Z (r • R) + C * (r - 1) ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ha : 0 < 1 + r * (r - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr0.le (sub_nonneg.mpr hr))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ψ, hψ, hn, hmin, hlocal⟩ := hvir _ (div_pos hε ha)
  have hlow := hfar ψ hψ hn
  rw [add_div] at hlow hmin
  rw [add_div, mul_div_assoc] at hlocal
  have hcmp := virial_step _ _ _ _ _ _ hr hlow hmin hlocal
  rw [mul_div_cancel₀ _ ha.ne'] at hcmp
  have hn' : normSq (fun s x => ψ s (r • x)) ≠ 0 := by
    rw [scale_norm ψ hr0]
    exact (mul_pos (by positivity) (mass_pos hn)).ne'
  have hupper := trial_upper hbase (scale_admissible hψ hr0) hn'
  rw [scale_quotient Z R hψ hr0] at hupper
  exact hupper.trans hcmp

/- A check on the strength of the descent test. If the energies do obey
the proposed order, a trial with positive virial gives a uniform saving
in a slightly expanded geometry. Pull this bound back to the original
geometry by the assumed ordering and approximate its infimum there. -/
lemma descent_saving (T V C ε t : ℝ) (hlow : -C ≤ T + V) (hpos : ε ≤ 2 * T + V)
    (ht : 0 < t) (ht1 : t < 1) (hchoice : t * (2 * (C + ε)) = ε) :
    (1 - t) ^ 2 * T + (1 - t) * V + t * ε / 2 ≤ T + V := by
  have h1 := mul_le_mul_of_nonneg_left hlow (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left hpos (mul_nonneg ht.le (sub_nonneg.mpr ht1.le))
  have h3 := congrArg (fun x : ℝ => t * x) hchoice
  linarith only [h1, h2, h3]

lemma descent_of_order (h1 : H1)
    (hord : ∀ (M : ℕ) (z : Fin M → ℕ) (R : Fin M → E3),
      2 ≤ M → (∀ j, 1 ≤ z j) → Function.Injective R → ∀ l : ℝ, 1 ≤ l →
        groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) R ≤
          groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) (l • R)) :
    H2 := by
  intro M z R hM hz hR Z ε hε
  obtain ⟨C, hC, hbound⟩ := molecular_stability h1 M z hM hz
  let t := ε / (2 * (C + ε))
  have ha : 0 < 2 * (C + ε) := by positivity
  have ht : 0 < t := div_pos hε ha
  have ht1 : t < 1 := (div_lt_one ha).mpr (by linarith)
  have hchoice : t * (2 * (C + ε)) = ε := div_mul_cancel₀ _ ha.ne'
  have hδ : 0 < t * ε / 4 := by positivity
  refine ⟨t * ε / 4, hδ, ?_⟩
  intro ψ hψ hn hvir
  have hlow := hbound R ψ hψ hn
  rw [add_div] at hlow
  rw [add_div, mul_div_assoc] at hvir
  have hs := descent_saving _ _ _ _ _ hlow hvir ht ht1 hchoice
  have hr : 0 < 1 - t := sub_pos.mpr ht1
  have hn' : normSq (fun s x => ψ s ((1 - t) • x)) ≠ 0 := by
    rw [scale_norm ψ hr]
    exact mul_ne_zero (by positivity) hn
  have he := trial_upper (hbound ((1 - t)⁻¹ • R)) (scale_admissible hψ hr) hn'
  rw [scale_quotient _ _ hψ hr, smul_inv_smul₀ hr.ne'] at he
  have hmono := hord M z R hM hz hR (1 - t)⁻¹ (one_le_inv_iff₀.mpr ⟨hr, by linarith⟩)
  obtain ⟨φ, hφ, hm, hsmall⟩ := near_inf Z R ⟨ψ, hψ, hn⟩ hδ
  refine ⟨φ, hφ, hm, ?_⟩
  rw [add_div (kinetic ψ)]
  have hclose := hsmall.trans_le (add_le_add (hmono.trans he) le_rfl)
  linarith only [hclose, hs]

theorem main : H1 → H2 → type_of% @OMA.S_lieb_simon_monotonicity_electronic_energy.main := by
  intro h1 h2 M z R hM hz hR x y hx hxy
  obtain ⟨C, hC, hbound⟩ := molecular_stability h1 M z hM hz
  let Z := fun j => (z j : ℝ)
  by_cases hne : ∃ ψ : (Fin (∑ j, z j) → Fin 2) → (Fin (∑ j, z j) → E3) → ℂ,
      Admissible ψ ∧ normSq ψ ≠ 0
  swap
  · rw [empty_form Z _ hne, empty_form Z _ hne]
  let f : ℝ → ℝ := fun t : ℝ => groundEnergy (∑ j, z j) Z (t • R)
  refine quadratic_order f x y (C / x ^ 2) hxy ?_
  intro u v hxu huv _
  have hu := hx.trans_le hxu
  have hr : 1 ≤ v / u := (one_le_div hu).mpr huv
  have hU : Function.Injective (u • R) := (smul_right_injective E3 hu.ne').comp hR
  have hV : Function.Injective ((v / u) • (u • R)) :=
    (smul_right_injective E3 (zero_lt_one.trans_le hr).ne').comp hU
  have hs := finite_stretch Z (u • R) C (v / u) hr (hbound (u • R)) (hbound ((v / u) • (u • R)))
    (by
      intro ε hε
      obtain ⟨δ, hδ, hdescent⟩ := h2 M z _ hM hz hV ε hε
      obtain ⟨ψ, hψ, hn, hq⟩ := near_inf Z ((v / u) • (u • R)) hne (lt_min hε hδ)
      refine ⟨ψ, hψ, hn, hq.le.trans (add_le_add le_rfl (min_le_left _ _)), ?_⟩
      by_contra! hbad
      obtain ⟨φ, hφ, hm, hbetter⟩ := hdescent ψ hψ hn hbad.le
      have horig := trial_upper (hbound ((v / u) • (u • R))) hφ hm
      exact (hq.trans_le (add_le_add horig (min_le_right _ _))).not_ge hbetter)
  rw [smul_smul, div_mul_cancel₀ _ hu.ne'] at hs
  have hratio : v / u - 1 ≤ (v - u) / x := by
    rw [show v / u - 1 = (v - u) / u by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hx hxu
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hr) hratio 2
  calc
    f u ≤ f v + C * (v / u - 1) ^ 2 := hs
    _ ≤ f v + C * ((v - u) / x) ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hC)
    _ = f v + C / x ^ 2 * (v - u) ^ 2 := by rw [div_pow]; ring

end OMA.R_lieb_simon_monotonicity_electronic_energy_R1
