import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1
import Mathlib

-- Step heisenberg-odd-ring-first-excited-state.R1.H2: hypothesis H2 of reduction heisenberg-odd-ring-first-excited-state.R1
-- Credit: @djinyus
-- Upper end of the spectrum: the ferromagnetic product state is a positive eigenvector and the Hamiltonian is
-- nonnegative off the diagonal, so a weighted Gershgorin bound gives e <= C. Traces: the Hamiltonian is Hermitian,
-- so the trace of the momentum and magnetization projections times a power of C - H splits over its eigenspaces.
-- Multiplets: S+ maps the weight space 3/2 onto the weight space 5/2 with kernel the spin 3/2 part, and that part
-- has a quarter of the dimension of the spin 3/2 space. The first two sections are shared with the proof of step H1.

open OMA.S_heisenberg_odd_ring_first_excited_state Matrix Module

namespace SpinQuartets

section Ladder

variable {K : Type*} [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]

/-- A ladder operator is injective on a generalized weight space unless the Casimir relation vanishes there. -/
lemma ladder (z p m : End ℂ K) (s a b : ℂ) (h : z * p = p * z + s • p)
    (hq : m * p = -((z - a • 1) * (z - b • 1))) {μ : ℂ} (ha : μ ≠ a) (hb : μ ≠ b) :
    finrank ℂ (z.maxGenEigenspace μ) ≤ finrank ℂ (z.maxGenEigenspace (μ + s)) := by
  have sc : SemiconjBy p (z - μ • 1) (z - (μ + s) • 1) := by
    change p * (z - μ • 1) = (z - (μ + s) • 1) * p
    rw [mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_smul]
    abel
  have mp : ∀ x ∈ z.maxGenEigenspace μ, p x ∈ z.maxGenEigenspace (μ + s) := by
    intro x hx
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace z μ x).mp hx
    refine (End.mem_maxGenEigenspace z _ _).mpr ⟨k, ?_⟩
    have e := LinearMap.congr_fun (sc.pow_right k).eq x
    rw [End.mul_apply, End.mul_apply, hk, map_zero] at e
    exact e.symm
  have dj : ∀ c : ℂ, μ ≠ c → ∀ y ∈ z.maxGenEigenspace μ, (z - c • 1) y = 0 → y = 0 := by
    intro c hc y hy h0
    have h1 : y ∈ z.maxGenEigenspace c := (End.mem_maxGenEigenspace z c y).mpr ⟨1, by rw [pow_one]; exact h0⟩
    exact (Submodule.disjoint_def.mp (z.disjoint_genEigenspace hc ⊤ ⊤)) y hy h1
  refine LinearMap.finrank_le_finrank_of_injective (f := p.restrict mp) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h0
  have h1 : p x = 0 := congrArg Subtype.val h0
  have h2 : (z - a • 1) ((z - b • 1) x) = 0 := by
    have e := LinearMap.congr_fun hq x
    rw [End.mul_apply, h1, map_zero, LinearMap.neg_apply, End.mul_apply] at e
    exact neg_eq_zero.mp e.symm
  have cm : Commute z (z - b • 1) := (Commute.refl z).sub_right ((Commute.one_right z).smul_right b)
  have h3 := dj a ha _ (End.mapsTo_maxGenEigenspace_of_comm cm μ hx) h2
  exact Subtype.ext (dj b hb x hx h3)

/-- An `su(2)` module on which the Casimir operator is `15/4` has four times the dimension of its weight space `3/2`. -/
theorem quartets (z p m : End ℂ K) (h1 : z * p = p * z + (1 : ℂ) • p) (h2 : z * m = m * z + (-1 : ℂ) • m)
    (h3 : m * p = -((z - (-(5 / 2) : ℂ) • 1) * (z - (3 / 2 : ℂ) • 1)))
    (h4 : p * m = -((z - (5 / 2 : ℂ) • 1) * (z - (-(3 / 2) : ℂ) • 1))) :
    finrank ℂ K = 4 * finrank ℂ (z.maxGenEigenspace (3 / 2)) := by
  let n : ℂ → ℕ := fun μ => finrank ℂ (z.maxGenEigenspace μ)
  have step : ∀ μ : ℂ, μ ≠ -(5 / 2) → μ ≠ 3 / 2 → n μ = n (μ + 1) := by
    intro μ a b
    refine le_antisymm (ladder z p m 1 _ _ h1 h3 a b) ?_
    have h := ladder z m p (-1) _ _ h2 h4 (μ := μ + 1) (fun e => b (by linear_combination e))
      (fun e => a (by linear_combination e))
    rwa [show μ + 1 + -1 = μ by ring] at h
  have nr : ∀ μ, n μ = z.charpoly.roots.count μ := fun μ => by
    rw [Polynomial.count_roots]; exact LinearMap.finrank_maxGenEigenspace_eq z μ
  have fin : ∀ f : ℕ → ℂ, Function.Injective f → ∃ k, n (f k) = 0 := by
    intro f hf
    by_contra hc
    push Not at hc
    refine Set.infinite_of_injective_forall_mem hf (s := (z.charpoly.roots.toFinset : Set ℂ)) (fun k => ?_)
      (Finset.finite_toSet _)
    have := hc k
    rw [nr] at this
    simpa using Multiset.count_ne_zero.mp this
  have up : ∀ μ : ℂ, (∀ k : ℕ, μ + k ≠ -(5 / 2) ∧ μ + k ≠ 3 / 2) → n μ = 0 := by
    intro μ h
    have hc : ∀ k : ℕ, n (μ + k) = n μ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [← ih, step _ (h k).1 (h k).2]; push_cast; ring_nf
    obtain ⟨k, hk⟩ := fin (fun k => μ + k) fun a b e => by exact_mod_cast add_left_cancel e
    rw [← hc k]; exact hk
  have down : ∀ μ : ℂ, (∀ k : ℕ, μ - k - 1 ≠ -(5 / 2) ∧ μ - k - 1 ≠ 3 / 2) → n μ = 0 := by
    intro μ h
    have hc : ∀ k : ℕ, n (μ - k) = n μ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, show μ - ((k + 1 : ℕ) : ℂ) = μ - k - 1 by push_cast; ring, step _ (h k).1 (h k).2]
        ring_nf
    obtain ⟨k, hk⟩ := fin (fun k => μ - k) fun a b e => by exact_mod_cast sub_right_injective e
    rw [← hc k]; exact hk
  let S : Finset ℂ := {3 / 2, 1 / 2, -(1 / 2), -(3 / 2)}
  have supp : ∀ μ ∈ z.charpoly.roots, μ ∈ S := by
    intro μ hμ
    by_contra hS
    have hn : n μ ≠ 0 := by rw [nr]; exact Multiset.count_ne_zero.mpr hμ
    have h1 : ∃ k : ℕ, μ + k = -(5 / 2) ∨ μ + k = 3 / 2 := by
      by_contra hc; push Not at hc; exact hn (up μ hc)
    have h2 : ∃ k : ℕ, μ - k - 1 = -(5 / 2) ∨ μ - k - 1 = 3 / 2 := by
      by_contra hc; push Not at hc; exact hn (down μ hc)
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    have cast : ∀ {a b : ℕ}, (a : ℂ) = b → a = b := fun e => by exact_mod_cast e
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · have := cast (a := k + l + 1) (b := 0) (by push_cast; linear_combination hk - hl)
      omega
    · have := cast (a := k + l + 1 + 4) (b := 0) (by push_cast; linear_combination hk - hl)
      omega
    · have h5 := cast (a := k + l + 1) (b := 4) (by push_cast; linear_combination hk - hl)
      have hk4 : k < 4 := by omega
      apply hS
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      interval_cases k
      · left; linear_combination hk
      · right; left; linear_combination hk
      · right; right; left; linear_combination hk
      · right; right; right; linear_combination hk
    · have := cast (a := k + l + 1) (b := 0) (by push_cast; linear_combination hk - hl)
      omega
  have card : finrank ℂ K = ∑ μ ∈ S, n μ := by
    have hs : Polynomial.Splits z.charpoly := IsAlgClosed.splits _
    rw [← LinearMap.charpoly_natDegree z, hs.natDegree_eq_card_roots, ← Multiset.sum_count_eq_card supp]
    exact Finset.sum_congr rfl fun μ _ => (nr μ).symm
  have e1 : n (-(3 / 2)) = n (-(1 / 2)) := by
    rw [step (-(3 / 2)) (by norm_num) (by norm_num)]; norm_num
  have e2 : n (-(1 / 2)) = n (1 / 2) := by
    rw [step (-(1 / 2)) (by norm_num) (by norm_num)]; norm_num
  have e3 : n (1 / 2) = n (3 / 2) := by
    rw [step (1 / 2) (by norm_num) (by norm_num)]; norm_num
  change _ = 4 * n (3 / 2)
  rw [card, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_singleton, e1, e2, e3]
  ring

end Ladder

section Sites

variable {N d : ℕ}

lemma atSite_mulVec (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (atSite i A *ᵥ v) σ = ∑ c, A (σ i) c * v (Function.update σ i c) := by
  symm
  refine Fintype.sum_of_injective (fun c => Function.update σ i c) (Function.update_injective σ i) _ _ ?_ ?_
  · intro ρ hρ
    have : ¬ ∀ k, k ≠ i → σ k = ρ k := fun h => hρ ⟨ρ i, by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, h k hk]⟩
    simp [atSite, this]
  · intro c
    have : ∀ k, k ≠ i → σ k = Function.update σ i c k := fun k hk => by simp [hk]
    simp only [atSite, of_apply]
    rw [if_pos this, Function.update_self]

lemma ext_vec {A B : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (h : ∀ v σ, (A *ᵥ v) σ = (B *ᵥ v) σ) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => funext (h v))

lemma atSite_mul (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i A * atSite i B = atSite i (A * B) := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, atSite_mulVec, atSite_mulVec]
  simp only [atSite_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma atSite_comm {i j : Fin N} (h : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, atSite_mulVec, atSite_mulVec]
  simp only [atSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm h]
  ring

lemma atSite_sub (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i (A - B) = atSite i A - atSite i B := by
  ext σ τ
  simp only [atSite, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma atSite_smul (i : Fin N) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : atSite i (c • A) = c • atSite i A := by
  ext σ τ
  simp only [atSite, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma atSite_zero (i : Fin N) : atSite i (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext σ τ
  simp [atSite]

/-- The total of a one-site matrix. -/
noncomputable def tot (N : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i, atSite i A

lemma tot_site (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tot N A * atSite i B = atSite i B * tot N A + atSite i (A * B - B * A) := by
  rw [← sub_eq_iff_eq_add', tot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [atSite_mul, atSite_mul, atSite_sub]
  · intro j _ hj
    rw [atSite_comm hj, sub_self]
  · simp

lemma tot_tot (A B : Matrix (Fin d) (Fin d) ℂ) : tot N A * tot N B = tot N B * tot N A + tot N (A * B - B * A) := by
  conv_lhs => rw [tot.eq_1 N B]
  conv_rhs => rw [tot.eq_1 N B, tot.eq_1 N (A * B - B * A)]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => tot_site i A B

lemma tot_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : tot N (c • A) = c • tot N A := by
  simp only [tot, atSite_smul, Finset.smul_sum]

lemma zp : sz d * sp d - sp d * sz d = (1 : ℂ) • sp d := by
  ext a b
  simp only [sz, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, sp, of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

lemma zm : sz d * sm d - sm d * sz d = (-1 : ℂ) • sm d := by
  ext a b
  simp only [sz, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, sm, conjTranspose_apply, sp, of_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

lemma pm : sp d * sm d - sm d * sp d = (2 : ℂ) • sz d := by
  have sq : ∀ b : Fin d, ((Real.sqrt ((b.val : ℝ) * ((d : ℝ) - (b.val : ℝ))) : ℝ) : ℂ) *
      ((Real.sqrt ((b.val : ℝ) * ((d : ℝ) - (b.val : ℝ))) : ℝ) : ℂ) = (b.val : ℂ) * ((d : ℂ) - (b.val : ℂ)) := by
    intro b
    have hb : (b.val : ℝ) ≤ d := by exact_mod_cast b.isLt.le
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
    push_cast; ring
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, sz]
  simp only [sm, conjTranspose_apply, sp, of_apply]
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq]
    have e1 : ∑ c : Fin d, (if c.val = a.val + 1 then ((Real.sqrt ((c.val : ℝ) * ((d : ℝ) - (c.val : ℝ))) : ℝ) : ℂ) else 0) *
        star (if c.val = a.val + 1 then ((Real.sqrt ((c.val : ℝ) * ((d : ℝ) - (c.val : ℝ))) : ℝ) : ℂ) else 0) =
        ((a.val : ℂ) + 1) * ((d : ℂ) - (a.val : ℂ) - 1) := by
      by_cases hd : a.val + 1 < d
      · rw [Finset.sum_eq_single ⟨a.val + 1, hd⟩]
        · rw [if_pos rfl, Complex.star_def, Complex.conj_ofReal, sq]; push_cast; ring
        · intro c _ hc
          rw [if_neg fun h => hc (Fin.ext h)]; simp
        · simp
      · rw [Finset.sum_eq_zero]
        · have : d = a.val + 1 := by have := a.isLt; omega
          have h : (d : ℂ) = (a.val : ℂ) + 1 := by exact_mod_cast this
          rw [h]; ring
        · intro c _
          have hl := c.isLt
          rw [if_neg (c := c.val = a.val + 1) (by omega)]; simp
    have e2 : ∑ c : Fin d, star (if a.val = c.val + 1 then ((Real.sqrt ((a.val : ℝ) * ((d : ℝ) - (a.val : ℝ))) : ℝ) : ℂ) else 0) *
        (if a.val = c.val + 1 then ((Real.sqrt ((a.val : ℝ) * ((d : ℝ) - (a.val : ℝ))) : ℝ) : ℂ) else 0) =
        (a.val : ℂ) * ((d : ℂ) - (a.val : ℂ)) := by
      by_cases ha : a.val = 0
      · rw [Finset.sum_eq_zero]
        · rw [ha]; simp
        · intro c _
          rw [if_neg (by omega)]; simp
      · rw [Finset.sum_eq_single ⟨a.val - 1, by have := a.isLt; omega⟩]
        · rw [if_pos (by simp only; omega), Complex.star_def, Complex.conj_ofReal, sq]
        · intro c _ hc
          rw [if_neg fun h => hc (Fin.ext (by simp only; omega))]; simp
        · simp
    rw [e1, e2, smul_eq_mul]
    ring
  · rw [diagonal_apply_ne _ hab, smul_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro c _
      by_cases h1 : a.val = c.val + 1
      · rw [if_neg (c := b.val = c.val + 1) fun h => hab (Fin.ext (by omega))]; simp
      · rw [if_neg h1]; simp
    · intro c _
      by_cases h1 : c.val = a.val + 1
      · rw [if_neg (c := c.val = b.val + 1) fun h => hab (Fin.ext (by omega))]; simp
      · rw [if_neg h1]; simp

lemma swap_neg {A B C : Matrix (Fin d) (Fin d) ℂ} {c : ℂ} (h : A * B - B * A = c • C) :
    B * A - A * B = (-c) • C := by rw [← neg_sub, h, neg_smul]

/-- `S_i · S_j` commutes with the three total spin operators. -/
lemma exchange_comm (i j : Fin N) :
    Commute (exchange d i j) (tot N (sz d)) ∧ Commute (exchange d i j) (tot N (sp d)) ∧
      Commute (exchange d i j) (tot N (sm d)) := by
  have key : ∀ (A X Y X' Y' : Matrix (Fin d) (Fin d) ℂ), A * X - X * A = X' → A * Y - Y * A = Y' → 
      tot N A * (atSite i X * atSite j Y) = atSite i X * atSite j Y * tot N A +
        (atSite i X' * atSite j Y + atSite i X * atSite j Y') := by
    intro A X Y X' Y' h1 h2
    rw [← mul_assoc, tot_site, h1, add_mul, mul_assoc, tot_site, h2]
    noncomm_ring
  have z0 : sz d * sz d - sz d * sz d = (0 : ℂ) • sz d := by simp
  have p0 : sp d * sp d - sp d * sp d = (0 : ℂ) • sp d := by simp
  have m0 : sm d * sm d - sm d * sm d = (0 : ℂ) • sm d := by simp
  refine ⟨Commute.symm ?_, Commute.symm ?_, Commute.symm ?_⟩
  · change tot N _ * exchange d i j = exchange d i j * tot N _
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ z0 z0, key _ _ _ _ _ zp zm, key _ _ _ _ _ zm zp]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module
  · change tot N _ * exchange d i j = exchange d i j * tot N _
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ (swap_neg zp) (swap_neg zp), key _ _ _ _ _ p0 pm,
      key _ _ _ _ _ pm p0]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module
  · change tot N _ * exchange d i j = exchange d i j * tot N _
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ (swap_neg zm) (swap_neg zm),
      key _ _ _ _ _ (swap_neg pm) m0, key _ _ _ _ _ m0 (swap_neg pm)]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module

lemma shift_mulVec (v : (Fin N → Fin d) → ℂ) (τ : Fin N → Fin d) : (shift N d *ᵥ v) τ = v (τ ∘ finRotate N) := by
  have e : ∀ σ : Fin N → Fin d, τ = σ ∘ (finRotate N).symm ↔ σ = τ ∘ finRotate N := fun σ => by
    constructor
    · rintro rfl
      funext k
      exact (congrArg σ ((finRotate N).symm_apply_apply k)).symm
    · rintro rfl
      funext k
      exact (congrArg τ ((finRotate N).apply_symm_apply k)).symm
  simp only [mulVec, dotProduct, shift, of_apply, e]
  simp

lemma shift_comm (A : Matrix (Fin d) (Fin d) ℂ) : Commute (shift N d) (tot N A) := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_mulVec, tot, sum_mulVec, sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  refine Fintype.sum_equiv (finRotate N) _ _ fun i => ?_
  rw [atSite_mulVec, atSite_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shift_mulVec]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · have : finRotate N k ≠ finRotate N i := fun h => hk ((finRotate N).injective h)
    simp only [Function.comp_apply, Function.update_of_ne hk, Function.update_of_ne this]

lemma casimir : totalSpinSq N d = tot N (sz d) * tot N (sz d) +
    (2 : ℂ)⁻¹ • (tot N (sp d) * tot N (sm d) + tot N (sm d) * tot N (sp d)) := by
  have e : ∀ A B : Matrix (Fin d) (Fin d) ℂ, tot N A * tot N B = ∑ i, ∑ j, atSite i A * atSite j B := fun A B => by
    simp only [tot, Finset.sum_mul_sum]
  simp only [totalSpinSq, exchange, e, Finset.sum_add_distrib, Finset.smul_sum, smul_add]

end Sites

section Bound

open scoped ComplexOrder

/-- A weighted Gershgorin bound: a positive eigenvector of a matrix that is nonnegative off the diagonal has the
largest real eigenvalue. -/
lemma le_of_pos_eigenvector {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (φ : n → ℝ) (hφ : ∀ σ, 0 < φ σ)
    (C e : ℝ) (hH : ∀ σ τ, σ ≠ τ → 0 ≤ H σ τ) (he : ∀ σ, ∑ τ, H σ τ * (φ τ : ℂ) = (C : ℂ) * (φ σ : ℂ))
    (v : n → ℂ) (hv : v ≠ 0) (hev : H *ᵥ v = (e : ℂ) • v) : e ≤ C := by
  obtain ⟨ρ, hρ⟩ := Function.ne_iff.mp hv
  have : Nonempty n := ⟨ρ⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun τ => ‖v τ‖ / φ τ
  set M := ‖v σ‖ / φ σ with hM
  have Mpos : 0 < M := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hρ) (hφ ρ)) (hσ ρ)
  let h : n → ℝ := fun τ => (H σ τ).re
  have hr : ∀ τ ∈ Finset.univ.erase σ, H σ τ = (h τ : ℂ) ∧ 0 ≤ h τ := fun τ hτ => by
    have h0 := Complex.nonneg_iff.mp (hH σ τ (Finset.ne_of_mem_erase hτ).symm)
    exact ⟨Complex.ext rfl (by simpa using h0.2.symm), h0.1⟩
  let R : ℝ := ∑ τ ∈ Finset.univ.erase σ, h τ * φ τ
  have R0 : 0 ≤ R := Finset.sum_nonneg fun τ hτ => mul_nonneg (hr τ hτ).2 (hφ τ).le
  have e1 : H σ σ * (φ σ : ℂ) + (R : ℂ) = (C : ℂ) * (φ σ : ℂ) := by
    rw [← he σ, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    congr 1
    simp only [R, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun τ hτ => by rw [(hr τ hτ).1]
  have e2 : H σ σ * v σ + ∑ τ ∈ Finset.univ.erase σ, (h τ : ℂ) * v τ = (e : ℂ) * v σ := by
    have h1 := congrFun hev σ
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1, mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    congr 1
    exact Finset.sum_congr rfl fun τ hτ => by rw [(hr τ hτ).1]
  have e3 : (φ σ : ℂ) * ∑ τ ∈ Finset.univ.erase σ, (h τ : ℂ) * v τ = (((e - C) * φ σ + R : ℝ) : ℂ) * v σ := by
    push_cast
    linear_combination (φ σ : ℂ) * e2 - v σ * e1
  have n1 : ‖v σ‖ = M * φ σ := by rw [hM, div_mul_cancel₀ _ (hφ σ).ne']
  have n2 : ‖∑ τ ∈ Finset.univ.erase σ, (h τ : ℂ) * v τ‖ ≤ M * R := by
    refine (norm_sum_le _ _).trans ?_
    simp only [R, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr τ hτ).2]
    have := (div_le_iff₀ (hφ τ)).mp (hσ τ)
    calc h τ * ‖v τ‖ ≤ h τ * (M * φ τ) := mul_le_mul_of_nonneg_left this (hr τ hτ).2
      _ = M * (h τ * φ τ) := by ring
  have n3 := congrArg norm e3
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hφ σ).le, n1] at n3
  have n4 : ‖(e - C) * φ σ + R‖ * (M * φ σ) ≤ R * (M * φ σ) := by
    rw [← n3]
    calc φ σ * ‖∑ τ ∈ Finset.univ.erase σ, (h τ : ℂ) * v τ‖ ≤ φ σ * (M * R) :=
          mul_le_mul_of_nonneg_left n2 (hφ σ).le
      _ = R * (M * φ σ) := by ring
  have n5 := (abs_le.mp (le_of_mul_le_mul_right n4 (mul_pos Mpos (hφ σ)))).2
  have n6 : (e - C) * φ σ ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_left n6 (hφ σ)
  linarith

variable {N d : ℕ}

/-- One spin along the first axis, up to a factor. -/
noncomputable def chi (d : ℕ) (a : Fin d) : ℝ := Real.sqrt ((d - 1).choose a.val)

lemma chi_pos (a : Fin d) : 0 < chi d a :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by have := a.isLt; omega))

lemma chi_succ {a : ℕ} (h : a + 1 < d) :
    ((d - 1).choose (a + 1) : ℝ) * ((a : ℝ) + 1) = ((d - 1).choose a : ℝ) * ((d : ℝ) - 1 - a) := by
  have h1 := Nat.choose_succ_right_eq (d - 1) a
  have h2 : ((d - 1 - a : ℕ) : ℝ) = (d : ℝ) - 1 - a := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [← h2]
  exact_mod_cast h1

lemma up_chi {a : ℕ} (h : a + 1 < d) : Real.sqrt (((a + 1 : ℕ) : ℝ) * ((d : ℝ) - ((a + 1 : ℕ) : ℝ))) *
    Real.sqrt ((d - 1).choose (a + 1)) = ((d : ℝ) - 1 - a) * Real.sqrt ((d - 1).choose a) := by
  have hd : ((a + 1 : ℕ) : ℝ) < d := by exact_mod_cast h
  push_cast at hd
  have h0 : (0 : ℝ) ≤ (d : ℝ) - 1 - a := by linarith
  rw [← Real.sqrt_mul (by push_cast; exact mul_nonneg (by positivity) (by linarith))]
  conv_rhs => rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  push_cast
  linear_combination ((d : ℝ) - 1 - a) * chi_succ h

lemma down_chi {a : ℕ} (h : a + 1 < d) : Real.sqrt (((a + 1 : ℕ) : ℝ) * ((d : ℝ) - ((a + 1 : ℕ) : ℝ))) *
    Real.sqrt ((d - 1).choose a) = ((a : ℝ) + 1) * Real.sqrt ((d - 1).choose (a + 1)) := by
  have hd : ((a + 1 : ℕ) : ℝ) < d := by exact_mod_cast h
  push_cast at hd
  have h0 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  rw [← Real.sqrt_mul (by push_cast; exact mul_nonneg (by positivity) (by linarith))]
  conv_rhs => rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  push_cast
  linear_combination (-((a : ℝ) + 1)) * chi_succ h

lemma sz_chi (a : Fin d) : ∑ c, sz d a c * (chi d c : ℂ) = (((d : ℂ) - 1) / 2 - (a.val : ℂ)) * (chi d a : ℂ) := by
  rw [Finset.sum_eq_single a]
  · rw [sz, diagonal_apply_eq]
  · intro c _ hc
    rw [sz, diagonal_apply_ne _ hc.symm, zero_mul]
  · simp

lemma sp_chi (a : Fin d) : ∑ c, sp d a c * (chi d c : ℂ) = ((d : ℂ) - 1 - (a.val : ℂ)) * (chi d a : ℂ) := by
  by_cases h : a.val + 1 < d
  · rw [Finset.sum_eq_single ⟨a.val + 1, h⟩]
    · have := up_chi h
      simp only [sp, of_apply, if_true, chi]
      rw [← Complex.ofReal_mul, this]
      push_cast; ring
    · intro c _ hc
      simp only [sp, of_apply]
      rw [if_neg fun h1 => hc (Fin.ext h1), zero_mul]
    · simp
  · have h1 : d = a.val + 1 := by have := a.isLt; omega
    have h2 : (d : ℂ) = (a.val : ℂ) + 1 := by exact_mod_cast h1
    rw [Finset.sum_eq_zero, h2]
    · ring
    · intro c _
      have hc := c.isLt
      simp only [sp, of_apply]
      rw [if_neg (by omega), zero_mul]

lemma sm_chi (a : Fin d) : ∑ c, sm d a c * (chi d c : ℂ) = (a.val : ℂ) * (chi d a : ℂ) := by
  by_cases h : a.val = 0
  · rw [Finset.sum_eq_zero, h]
    · simp
    · intro c _
      simp only [sm, conjTranspose_apply, sp, of_apply]
      rw [if_neg (by omega)]; simp
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hd : b + 1 < d := by have := a.isLt; omega
    rw [Finset.sum_eq_single ⟨b, by omega⟩]
    · have := down_chi hd
      simp only [sm, conjTranspose_apply, sp, of_apply, chi, hb, Nat.succ_eq_add_one, if_true]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this]
      push_cast; ring
    · intro c _ hc
      simp only [sm, conjTranspose_apply, sp, of_apply]
      rw [if_neg fun h1 => hc (Fin.ext (by simp only; omega))]; simp
    · simp

/-- The ferromagnetic product state. -/
noncomputable def ferro (N d : ℕ) (σ : Fin N → Fin d) : ℝ := ∏ k, chi d (σ k)

lemma atSite_ferro (i : Fin N) {A : Matrix (Fin d) (Fin d) ℂ} {α : Fin d → ℂ}
    (hA : ∀ a, ∑ c, A a c * (chi d c : ℂ) = α a * (chi d a : ℂ)) (g : (Fin N → Fin d) → ℂ)
    (hg : ∀ σ c, g (Function.update σ i c) = g σ) :
    (atSite i A *ᵥ fun σ => g σ * (ferro N d σ : ℂ)) = fun σ => (α (σ i) * g σ) * (ferro N d σ : ℂ) := by
  funext σ
  rw [atSite_mulVec]
  have h1 : ∀ c, ferro N d (Function.update σ i c) = chi d c * ∏ k ∈ Finset.univ.erase i, chi d (σ k) := fun c => by
    rw [ferro, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 : ferro N d σ = chi d (σ i) * ∏ k ∈ Finset.univ.erase i, chi d (σ k) := by
    have := h1 (σ i); rwa [Function.update_eq_self] at this
  simp only [hg, h1]
  rw [h2]
  have h3 := hA (σ i)
  push_cast
  calc ∑ c, A (σ i) c * (g σ * ((chi d c : ℂ) * ∏ k ∈ Finset.univ.erase i, (chi d (σ k) : ℂ)))
      = (∑ c, A (σ i) c * (chi d c : ℂ)) * (g σ * ∏ k ∈ Finset.univ.erase i, (chi d (σ k) : ℂ)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [h3]; ring

lemma pair_ferro {i j : Fin N} (hij : i ≠ j) {A B : Matrix (Fin d) (Fin d) ℂ} {α β : Fin d → ℂ}
    (hA : ∀ a, ∑ c, A a c * (chi d c : ℂ) = α a * (chi d a : ℂ))
    (hB : ∀ a, ∑ c, B a c * (chi d c : ℂ) = β a * (chi d a : ℂ)) :
    ((atSite i A * atSite j B) *ᵥ fun σ => (ferro N d σ : ℂ)) = fun σ => (α (σ i) * β (σ j)) * (ferro N d σ : ℂ) := by
  have h1 := atSite_ferro (N := N) j hB (fun _ => 1) fun _ _ => rfl
  simp only [one_mul, mul_one] at h1
  rw [← mulVec_mulVec, h1, atSite_ferro i hA (fun σ => β (σ j)) fun σ c => by rw [Function.update_of_ne hij.symm]]

lemma exchange_ferro {i j : Fin N} (hij : i ≠ j) : (exchange d i j *ᵥ fun σ => (ferro N d σ : ℂ)) =
    (((d : ℂ) - 1) / 2) ^ 2 • fun σ => (ferro N d σ : ℂ) := by
  rw [exchange, add_mulVec, smul_mulVec, add_mulVec, pair_ferro hij sz_chi sz_chi, pair_ferro hij sp_chi sm_chi,
    pair_ferro hij sm_chi sp_chi]
  funext σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma rot_ne (hN : 2 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  have h : i ∈ Equiv.Perm.support (finRotate N) := by rw [support_finRotate_of_le hN]; exact Finset.mem_univ i
  exact (Equiv.Perm.mem_support.mp h).symm

lemma hamiltonian_ferro (hN : 2 ≤ N) (σ : Fin N → Fin d) : ∑ τ, hamiltonian N d σ τ * (ferro N d τ : ℂ) =
    (((N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2 : ℝ) : ℂ) * (ferro N d σ : ℂ) := by
  have h : (hamiltonian N d *ᵥ fun σ => (ferro N d σ : ℂ)) σ =
      ((2 : ℂ) • N • (((d : ℂ) - 1) / 2) ^ 2 • fun σ : Fin N → Fin d => (ferro N d σ : ℂ)) σ := by
    rw [hamiltonian, smul_mulVec, sum_mulVec, Finset.sum_congr rfl fun i _ => exchange_ferro (rot_ne hN i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [mulVec, dotProduct] at h
  rw [h]
  change (2 : ℂ) * (N • ((((d : ℂ) - 1) / 2) ^ 2 * (ferro N d σ : ℂ))) = _
  rw [nsmul_eq_mul]
  push_cast; ring

lemma atSite_sz (i : Fin N) : atSite i (sz d) = diagonal fun σ : Fin N → Fin d => ((d : ℂ) - 1) / 2 - ((σ i).val : ℂ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp [atSite, sz]
  · rw [diagonal_apply_ne _ h]
    simp only [atSite, of_apply]
    split_ifs with h1
    · have : σ i ≠ τ i := fun h2 => h (funext fun k => by
        by_cases hk : k = i
        · rw [hk, h2]
        · exact h1 k hk)
      rw [sz, diagonal_apply_ne _ this]
    · rfl

lemma sp_nonneg (a b : Fin d) : 0 ≤ sp d a b := by
  simp only [sp, of_apply]
  split_ifs
  · exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  · exact le_refl _

lemma sm_nonneg (a b : Fin d) : 0 ≤ sm d a b := by
  rw [sm, conjTranspose_apply]; exact star_nonneg_iff.mpr (sp_nonneg b a)

lemma atSite_nonneg (i : Fin N) {A : Matrix (Fin d) (Fin d) ℂ} (hA : ∀ a b, 0 ≤ A a b) (σ τ : Fin N → Fin d) :
    0 ≤ atSite i A σ τ := by
  simp only [atSite, of_apply]
  split_ifs
  · exact hA _ _
  · exact le_refl _

lemma offdiag (σ τ : Fin N → Fin d) (h : σ ≠ τ) : 0 ≤ hamiltonian N d σ τ := by
  have h2 : (0 : ℂ) ≤ 2 := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
    rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]; exact Complex.zero_le_real.mpr (by norm_num)
  have pr : ∀ (i j : Fin N) {A B : Matrix (Fin d) (Fin d) ℂ}, (∀ a b, 0 ≤ A a b) → (∀ a b, 0 ≤ B a b) →
      0 ≤ (atSite i A * atSite j B) σ τ := fun i j A B hA hB => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun ρ _ => mul_nonneg (atSite_nonneg i hA _ _) (atSite_nonneg j hB _ _)
  rw [hamiltonian, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  refine mul_nonneg h2 (Finset.sum_nonneg fun i _ => ?_)
  rw [exchange, Matrix.add_apply, atSite_sz, atSite_sz, diagonal_mul_diagonal, diagonal_apply_ne _ h, zero_add,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  exact mul_nonneg h3 (add_nonneg (pr _ _ sp_nonneg sm_nonneg) (pr _ _ sm_nonneg sp_nonneg))

lemma level_le (hN : 2 ≤ N) {e : ℝ} (he : e ∈ levels N d) : e ≤ (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2 := by
  obtain ⟨v, hv⟩ := End.HasEigenvalue.exists_hasEigenvector he
  exact le_of_pos_eigenvector (hamiltonian N d) (ferro N d) (fun σ => Finset.prod_pos fun k _ => chi_pos _) _ e
    offdiag (hamiltonian_ferro hN) v hv.2 (by simpa using hv.apply_eq_smul)

end Bound

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma mem_eig {X : Matrix n n ℂ} {c : ℂ} {x : n → ℂ} :
    x ∈ End.eigenspace (Matrix.toLin' X) c ↔ X *ᵥ x = c • x := by
  rw [End.mem_eigenspace_iff, toLin'_apply]

lemma eig_comm {X A : Matrix n n ℂ} (h : Commute X A) {c : ℂ} {x : n → ℂ}
    (hx : x ∈ End.eigenspace (Matrix.toLin' X) c) : A *ᵥ x ∈ End.eigenspace (Matrix.toLin' X) c := by
  rw [mem_eig] at hx ⊢
  rw [mulVec_mulVec, h.eq, ← mulVec_mulVec, hx, mulVec_smul]

/-- The space is the direct sum of the eigenspaces of a Hermitian matrix for its real eigenvalues. -/
lemma internal {H : Matrix n n ℂ} (hH : H.IsHermitian) (S : Finset ℝ)
    (hS : ∀ e : ℝ, e ∈ S ↔ End.HasEigenvalue (Matrix.toLin' H) (e : ℂ)) :
    DirectSum.IsInternal fun e : S => End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((End.eigenspaces_iSupIndep (Matrix.toLin' H)).comp (f := fun e : S => ((e : ℝ) : ℂ))
      fun a b h => Subtype.ext (Complex.ofReal_injective h)) ?_
  rw [eq_top_iff]
  intro v _
  have h2 := congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr (WithLp.toLp 2 v))
  rw [WithLp.ofLp_sum] at h2
  change _ = v at h2
  rw [← h2]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [WithLp.ofLp_smul]
  refine Submodule.smul_mem _ _ ?_
  have h3 : WithLp.ofLp (hH.eigenvectorBasis j) ∈
      End.eigenspace (Matrix.toLin' H) ((hH.eigenvalues j : ℝ) : ℂ) := by
    rw [mem_eig, hH.mulVec_eigenvectorBasis]; rfl
  have h4 : WithLp.ofLp (hH.eigenvectorBasis j) ≠ 0 := fun h =>
    hH.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h)
  have hj : hH.eigenvalues j ∈ S := (hS _).mpr (End.hasEigenvalue_of_hasEigenvector ⟨h3, h4⟩)
  exact Submodule.mem_iSup_of_mem (⟨_, hj⟩ : S) h3

lemma pow_eig {H : Matrix n n ℂ} (C e : ℝ) {x : n → ℂ} (hx : x ∈ End.eigenspace (Matrix.toLin' H) (e : ℂ)) (k : ℕ) :
    (((C : ℂ) • (1 : Matrix n n ℂ) - H) ^ k) *ᵥ x = ((C : ℂ) - (e : ℂ)) ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, mem_eig.mp hx, ← sub_smul, mulVec_smul, ih,
      smul_smul, pow_succ, mul_comm]

lemma proj_trace {K : Type*} [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K] (p : Submodule ℂ K) (f : End ℂ K)
    (h : LinearMap.IsProj p f) : LinearMap.trace ℂ K f = (finrank ℂ p : ℂ) := h.trace

/-- The trace of a projection times a power of `C - H`, split over the eigenspaces of `H`. -/
lemma trace_split {H : Matrix n n ℂ} (hH : H.IsHermitian) (S : Finset ℝ)
    (hS : ∀ e : ℝ, e ∈ S ↔ End.HasEigenvalue (Matrix.toLin' H) (e : ℂ)) (M : Matrix n n ℂ) (W : Submodule ℂ (n → ℂ))
    (hM1 : ∀ e : ℝ, ∀ x ∈ End.eigenspace (Matrix.toLin' H) (e : ℂ), M *ᵥ x ∈ End.eigenspace (Matrix.toLin' H) (e : ℂ) ⊓ W)
    (hM2 : ∀ x ∈ W, M *ᵥ x = x) (C : ℝ) (k : ℕ) :
    (M * ((C : ℂ) • (1 : Matrix n n ℂ) - H) ^ k).trace =
      ∑ e ∈ S, (finrank ℂ ↥(End.eigenspace (Matrix.toLin' H) (e : ℂ) ⊓ W) : ℂ) * ((C : ℂ) - (e : ℂ)) ^ k := by
  have hf : ∀ e : S, Set.MapsTo (Matrix.toLin' (M * ((C : ℂ) • (1 : Matrix n n ℂ) - H) ^ k))
      (End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ)) (End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ)) := fun e x hx => by
    change (M * _) *ᵥ x ∈ End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ)
    rw [← mulVec_mulVec, pow_eig C e hx k, mulVec_smul]
    exact Submodule.smul_mem _ _ (hM1 e x hx).1
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict (internal hH S hS) hf, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hm : ∀ x ∈ End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ),
      Matrix.toLin' M x ∈ End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ) := fun x hx => (hM1 e x hx).1
  have e1 : (Matrix.toLin' (M * ((C : ℂ) • (1 : Matrix n n ℂ) - H) ^ k)).restrict (hf e) =
      ((C : ℂ) - ((e : ℝ) : ℂ)) ^ k • (Matrix.toLin' M).restrict hm := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change (M * _) *ᵥ x.1 = _ • (M *ᵥ x.1)
    rw [← mulVec_mulVec, pow_eig C e x.2 k, mulVec_smul]
  have pr : LinearMap.IsProj (Submodule.comap (End.eigenspace (Matrix.toLin' H) ((e : ℝ) : ℂ)).subtype W)
      ((Matrix.toLin' M).restrict hm) :=
    ⟨fun x => (hM1 e x.1 x.2).2, fun x hx => Subtype.ext (hM2 x.1 hx)⟩
  rw [e1, map_smul, proj_trace _ _ pr, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, smul_eq_mul, mul_comm]

end Spectral

section Projections

variable {N d : ℕ}

lemma shift_site (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    shift N d * atSite i A = atSite (finRotate N i) A * shift N d := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_mulVec, atSite_mulVec, atSite_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shift_mulVec]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · have : finRotate N k ≠ finRotate N i := fun h => hk ((finRotate N).injective h)
    simp only [Function.comp_apply, Function.update_of_ne hk, Function.update_of_ne this]

lemma shift_pair (i j : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : shift N d * (atSite i A * atSite j B) =
    atSite (finRotate N i) A * atSite (finRotate N j) B * shift N d := by
  rw [← mul_assoc, shift_site, mul_assoc, shift_site, ← mul_assoc]

lemma shift_ham : Commute (shift N d) (hamiltonian N d) := by
  change _ * _ = _ * _
  rw [hamiltonian, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (finRotate N) _ _ fun i => ?_
  simp only [exchange, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, shift_pair, smul_add]

/-- The eigenvalue of the total `S^z` on a basis state. -/
noncomputable def zt (σ : Fin N → Fin d) : ℂ := (N : ℂ) * (((d : ℂ) - 1) / 2) - ((∑ i, (σ i).val : ℕ) : ℂ)

lemma tot_sz : tot N (sz d) = diagonal zt := by
  ext σ τ
  simp only [tot, atSite_sz, Matrix.sum_apply, diagonal_apply]
  split_ifs
  · rw [Finset.sum_sub_distrib, zt]; simp
  · simp

/-- The projection onto the basis states with `m` lowered quanta. -/
noncomputable def dn (N d m : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  diagonal fun σ => if (∑ i, (σ i).val) = m then 1 else 0

lemma comm_dn {X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (h : Commute X (tot N (sz d))) (m : ℕ) :
    Commute X (dn N d m) := by
  change _ * _ = _ * _
  ext σ τ
  have h1 := congrFun (congrFun h.eq σ) τ
  rw [tot_sz, mul_diagonal, diagonal_mul] at h1
  rw [dn, mul_diagonal, diagonal_mul]
  by_cases hx : X σ τ = 0
  · simp [hx]
  · have h2 : (zt τ : ℂ) = zt σ := mul_left_cancel₀ hx (by rw [h1, mul_comm])
    have h3 : ((∑ i, (τ i).val : ℕ) : ℂ) = ((∑ i, (σ i).val : ℕ) : ℂ) := by
      rw [zt, zt] at h2; linear_combination -h2
    have h4 : (∑ i, (τ i).val) = ∑ i, (σ i).val := by exact_mod_cast h3
    rw [h4, mul_comm]

lemma shift_pow_mulVec (j : ℕ) (v : (Fin N → Fin d) → ℂ) (τ : Fin N → Fin d) :
    ((shift N d ^ j) *ᵥ v) τ = v (τ ∘ (finRotate N ^ j : Equiv.Perm (Fin N))) := by
  induction j generalizing v with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, ih, shift_mulVec, pow_succ]; rfl

lemma shift_pow_card (hN : 2 ≤ N) : shift N d ^ N = 1 := by
  refine ext_vec fun v τ => ?_
  have h : (finRotate N ^ N : Equiv.Perm (Fin N)) = 1 := by
    have h1 := (isCycle_finRotate_of_le hN).orderOf
    rw [support_finRotate_of_le hN, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := pow_orderOf_eq_one (finRotate N)
    rwa [h1] at h2
  rw [shift_pow_mulVec, h, one_mulVec]; rfl

/-- The projection onto the space on which the shift is multiplication by `w⁻¹`. -/
noncomputable def mom (N d : ℕ) (w : ℂ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, w ^ j • shift N d ^ j

lemma shift_mom (hN : 2 ≤ N) {w : ℂ} (w0 : w ≠ 0) (hw : w ^ N = 1) : shift N d * mom N d w = w⁻¹ • mom N d w := by
  have h1 : ∀ j, shift N d * (w ^ j • shift N d ^ j) = w⁻¹ • (w ^ (j + 1) • shift N d ^ (j + 1)) := fun j => by
    rw [mul_smul_comm, ← pow_succ', smul_smul, pow_succ w, mul_comm (w ^ j), inv_mul_cancel_left₀ w0]
  have h2 : ∑ j ∈ Finset.range N, w ^ (j + 1) • shift N d ^ (j + 1) = ∑ j ∈ Finset.range N, w ^ j • shift N d ^ j := by
    have a := Finset.sum_range_succ (fun j => w ^ j • shift N d ^ j) N
    have b := Finset.sum_range_succ' (fun j => w ^ j • shift N d ^ j) N
    rw [a, hw, shift_pow_card hN, pow_zero, pow_zero] at b
    exact (add_right_cancel b).symm
  rw [mom, mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum, h2, smul_comm]

lemma mom_fix (hN : 2 ≤ N) {w : ℂ} (w0 : w ≠ 0) {x : (Fin N → Fin d) → ℂ} (hx : shift N d *ᵥ x = w⁻¹ • x) :
    mom N d w *ᵥ x = x := by
  have h1 : ∀ j : ℕ, (w ^ j • shift N d ^ j) *ᵥ x = x := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (shift N d), pow_succ w, smul_mulVec, ← mulVec_mulVec, hx, mulVec_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ w0, mul_one, ← smul_mulVec, ih]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mom, smul_mulVec, sum_mulVec, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN0, one_smul]

lemma comm_mom {X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (h : Commute X (shift N d)) (w : ℂ) :
    Commute X (mom N d w) :=
  (Commute.sum_right _ _ _ fun j _ => (h.pow_right j).smul_right _).smul_right _

lemma dn_weight {m : ℕ} {c : ℂ} (hc : ∀ σ : Fin N → Fin d, (∑ i, (σ i).val) = m ↔ zt σ = c) :
    (∀ x, dn N d m *ᵥ x ∈ End.eigenspace (Matrix.toLin' (tot N (sz d))) c) ∧
      ∀ x ∈ End.eigenspace (Matrix.toLin' (tot N (sz d))) c, dn N d m *ᵥ x = x := by
  constructor
  · intro x
    rw [mem_eig, tot_sz]
    funext σ
    rw [mulVec_diagonal, Pi.smul_apply, dn, mulVec_diagonal, smul_eq_mul]
    split_ifs with h
    · rw [(hc σ).mp h]
    · simp
  · intro x hx
    rw [mem_eig, tot_sz] at hx
    funext σ
    have h := congrFun hx σ
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    rw [dn, mulVec_diagonal]
    split_ifs with h1
    · rw [one_mul]
    · have h2 : zt σ - c ≠ 0 := sub_ne_zero.mpr fun h3 => h1 ((hc σ).mpr h3)
      have h3 : (zt σ - c) * x σ = 0 := by rw [sub_mul, h, sub_self]
      rw [(mul_eq_zero.mp h3).resolve_left h2, mul_zero]

/-- The trace in the statement is the trace of the two projections times the power. -/
lemma trace_formula (w : ℂ) (m : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    (dn N d m * mom N d w * X).trace =
      (∑ j : Fin N, w ^ j.val * ∑ σ : Fin N → Fin d, if (∑ i, (σ i).val) = m then ((shift N d ^ j.val) * X) σ σ else 0) /
        (N : ℂ) := by
  have h1 : ∀ Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ, (dn N d m * Y).trace =
      ∑ σ : Fin N → Fin d, if (∑ i, (σ i).val) = m then Y σ σ else 0 := fun Y => by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.diag_apply, dn, diagonal_mul]
    split_ifs <;> simp
  rw [mom, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul,
    trace_sum, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc, h1]

lemma atSite_conj (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) : (atSite i A)ᴴ = atSite i Aᴴ := by
  ext σ τ
  simp only [conjTranspose_apply, atSite, of_apply]
  by_cases h : ∀ k, k ≠ i → τ k = σ k
  · rw [if_pos h, if_pos fun k hk => (h k hk).symm]
  · rw [if_neg h, if_neg fun h1 => h fun k hk => (h1 k hk).symm, star_zero]

lemma sz_conj : (sz d)ᴴ = sz d := by
  rw [sz, diagonal_conjTranspose]
  congr 1
  funext a
  rw [Pi.star_apply, show ((d : ℂ) - 1) / 2 - (a.val : ℂ) = ((((d : ℝ) - 1) / 2 - (a.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.star_def, Complex.conj_ofReal]

lemma sm_conj : (sm d)ᴴ = sp d := by rw [sm, conjTranspose_conjTranspose]

lemma tot_conj (A : Matrix (Fin d) (Fin d) ℂ) : (tot N A)ᴴ = tot N Aᴴ := by
  rw [tot, conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => atSite_conj i A

lemma ham_herm (hN : 2 ≤ N) : (hamiltonian N d).IsHermitian := by
  have s2 : star (2 : ℂ) = 2 := by simp
  have s3 : star (2 : ℂ)⁻¹ = 2⁻¹ := by simp
  rw [Matrix.IsHermitian, hamiltonian, conjTranspose_smul, s2, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := rot_ne hN i
  rw [exchange, conjTranspose_add, conjTranspose_smul, s3, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul]
  simp only [atSite_conj, sz_conj, sm_conj, show (sp d)ᴴ = sm d from rfl]
  rw [atSite_comm h.symm, atSite_comm h.symm (sp d), atSite_comm h.symm (sm d), add_comm (atSite i (sm d) * _)]

end Projections

section Count

open scoped ComplexOrder

variable {N d : ℕ}

lemma rel_zp : tot N (sz d) * tot N (sp d) = tot N (sp d) * tot N (sz d) + (1 : ℂ) • tot N (sp d) := by
  rw [tot_tot, zp, tot_smul]

lemma rel_zm : tot N (sz d) * tot N (sm d) = tot N (sm d) * tot N (sz d) + (-1 : ℂ) • tot N (sm d) := by
  rw [tot_tot, zm, tot_smul]

lemma rel_pm : tot N (sp d) * tot N (sm d) = tot N (sm d) * tot N (sp d) + (2 : ℂ) • tot N (sz d) := by
  rw [tot_tot, pm, tot_smul]

/-- `S² = S⁻ S⁺ + S^z S^z + S^z`. -/
lemma casimir_vec (x : (Fin N → Fin d) → ℂ) : totalSpinSq N d *ᵥ x = tot N (sm d) *ᵥ (tot N (sp d) *ᵥ x) +
    tot N (sz d) *ᵥ (tot N (sz d) *ᵥ x) + tot N (sz d) *ᵥ x := by
  rw [casimir, rel_pm]
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, smul_add]
  module

lemma pm_vec (x : (Fin N → Fin d) → ℂ) : tot N (sp d) *ᵥ (tot N (sm d) *ᵥ x) =
    tot N (sm d) *ᵥ (tot N (sp d) *ᵥ x) + (2 : ℂ) • (tot N (sz d) *ᵥ x) := by
  rw [mulVec_mulVec, rel_pm, add_mulVec, smul_mulVec, mulVec_mulVec]

/-- A space on which `S² = 15/4` has four times the dimension of its part with `S^z = 3/2`. -/
lemma quartet_count (V : Submodule ℂ ((Fin N → Fin d) → ℂ)) (iz : ∀ v ∈ V, tot N (sz d) *ᵥ v ∈ V)
    (ip : ∀ v ∈ V, tot N (sp d) *ᵥ v ∈ V) (im : ∀ v ∈ V, tot N (sm d) *ᵥ v ∈ V)
    (cas : ∀ v ∈ V, totalSpinSq N d *ᵥ v = (15 / 4 : ℂ) • v) :
    finrank ℂ V = 4 * finrank ℂ ↥(V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2)) := by
  let z : End ℂ V := (Matrix.toLin' (tot N (sz d))).restrict iz
  let p : End ℂ V := (Matrix.toLin' (tot N (sp d))).restrict ip
  let m : End ℂ V := (Matrix.toLin' (tot N (sm d))).restrict im
  have h1 : z * p = p * z + (1 : ℂ) • p := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change tot N (sz d) *ᵥ (tot N (sp d) *ᵥ v.1) = tot N (sp d) *ᵥ (tot N (sz d) *ᵥ v.1) + (1 : ℂ) • (tot N (sp d) *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, rel_zp, add_mulVec, smul_mulVec]
  have h2 : z * m = m * z + (-1 : ℂ) • m := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change tot N (sz d) *ᵥ (tot N (sm d) *ᵥ v.1) = tot N (sm d) *ᵥ (tot N (sz d) *ᵥ v.1) + (-1 : ℂ) • (tot N (sm d) *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, rel_zm, add_mulVec, smul_mulVec]
  have h3 : m * p = -((z - (-(5 / 2) : ℂ) • 1) * (z - (3 / 2 : ℂ) • 1)) := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h := cas v.1 v.2
    rw [casimir_vec] at h
    change tot N (sm d) *ᵥ (tot N (sp d) *ᵥ v.1) =
      -((tot N (sz d) *ᵥ (tot N (sz d) *ᵥ v.1 - (3 / 2 : ℂ) • v.1)) - (-(5 / 2) : ℂ) • (tot N (sz d) *ᵥ v.1 - (3 / 2 : ℂ) • v.1))
    rw [mulVec_sub, mulVec_smul]
    linear_combination (norm := module) h
  have h4 : p * m = -((z - (5 / 2 : ℂ) • 1) * (z - (-(3 / 2) : ℂ) • 1)) := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h := cas v.1 v.2
    rw [casimir_vec] at h
    change tot N (sp d) *ᵥ (tot N (sm d) *ᵥ v.1) =
      -((tot N (sz d) *ᵥ (tot N (sz d) *ᵥ v.1 - (-(3 / 2) : ℂ) • v.1)) - (5 / 2 : ℂ) • (tot N (sz d) *ᵥ v.1 - (-(3 / 2) : ℂ) • v.1))
    rw [mulVec_sub, mulVec_smul, pm_vec]
    linear_combination (norm := module) h
  rw [quartets z p m h1 h2 h3 h4, ← Submodule.finrank_map_subtype_eq]
  suffices hs : Submodule.map V.subtype (z.maxGenEigenspace (3 / 2)) =
      V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2) by rw [hs]
  have pw : ∀ (k : ℕ) (y : V) (σ : Fin N → Fin d), (((z - (3 / 2 : ℂ) • 1) ^ k) y).1 σ = (zt σ - 3 / 2) ^ k * y.1 σ := by
    intro k
    induction k with
    | zero => intro y σ; simp
    | succ k ih =>
      intro y σ
      rw [pow_succ, End.mul_apply, ih]
      have : ((z - (3 / 2 : ℂ) • 1) y).1 σ = (zt σ - 3 / 2) * y.1 σ := by
        change (tot N (sz d) *ᵥ y.1) σ - (3 / 2 : ℂ) * y.1 σ = _
        rw [tot_sz, mulVec_diagonal]; ring
      rw [this]; ring
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace z _ _).mp hy
    refine ⟨y.2, mem_eig.mpr (funext fun σ => ?_)⟩
    have h := pw k y σ
    rw [hk] at h
    change (0 : ℂ) = _ at h
    change (tot N (sz d) *ᵥ y.1) σ = (3 / 2 : ℂ) * y.1 σ
    rw [tot_sz, mulVec_diagonal]
    by_contra hc
    have h5 : (zt σ - 3 / 2) * y.1 σ ≠ 0 := fun h6 => hc (by linear_combination h6)
    exact mul_ne_zero (pow_ne_zero k (left_ne_zero_of_mul h5)) (right_ne_zero_of_mul h5) h.symm
  · rintro ⟨hx, hz⟩
    refine ⟨⟨x, hx⟩, (End.mem_maxGenEigenspace z _ _).mpr ⟨1, ?_⟩, rfl⟩
    rw [pow_one]
    refine Subtype.ext ?_
    change tot N (sz d) *ᵥ x - (3 / 2 : ℂ) • x = 0
    rw [mem_eig.mp hz, sub_self]

lemma lower_ker {x : (Fin N → Fin d) → ℂ} (h : tot N (sm d) *ᵥ (tot N (sp d) *ᵥ x) = 0) : tot N (sp d) *ᵥ x = 0 := by
  have e : tot N (sm d) = (tot N (sp d))ᴴ := by rw [tot_conj]; rfl
  rw [e, mulVec_mulVec] at h
  exact (conjTranspose_mul_self_mulVec_eq_zero _ _).mp h

lemma raise_ker {x : (Fin N → Fin d) → ℂ} (h : tot N (sp d) *ᵥ (tot N (sm d) *ᵥ x) = 0) : tot N (sm d) *ᵥ x = 0 := by
  have e : tot N (sp d) = (tot N (sm d))ᴴ := by rw [tot_conj, sm_conj]
  rw [e, mulVec_mulVec] at h
  exact (conjTranspose_mul_self_mulVec_eq_zero _ _).mp h

/-- No vector with `S^z = 5/2` is killed by the lowering operator. -/
lemma no_lowest {y : (Fin N → Fin d) → ℂ} (hz : tot N (sz d) *ᵥ y = (5 / 2 : ℂ) • y) (h : tot N (sm d) *ᵥ y = 0) : y = 0 := by
  have h1 := pm_vec y
  rw [h, mulVec_zero, hz] at h1
  have e : tot N (sm d) = (tot N (sp d))ᴴ := by rw [tot_conj]; rfl
  have h2 : star (tot N (sp d) *ᵥ y) ⬝ᵥ (tot N (sp d) *ᵥ y) = -5 * (star y ⬝ᵥ y) := by
    have h3 : tot N (sm d) *ᵥ (tot N (sp d) *ᵥ y) = (-5 : ℂ) • y := by linear_combination (norm := module) -h1
    rw [star_mulVec, ← dotProduct_mulVec, ← e, h3, dotProduct_smul, smul_eq_mul]
  have p1 := dotProduct_star_self_nonneg (tot N (sp d) *ᵥ y)
  have p2 := dotProduct_star_self_nonneg y
  rw [h2] at p1
  obtain ⟨a1, -⟩ := Complex.nonneg_iff.mp p1
  obtain ⟨a2, a3⟩ := Complex.nonneg_iff.mp p2
  refine dotProduct_star_self_eq_zero.mp (Complex.ext ?_ a3.symm)
  have : (-5 * (star y ⬝ᵥ y)).re = -5 * (star y ⬝ᵥ y).re := by
    rw [show (-5 : ℂ) = ((-5 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [this] at a1
  change (star y ⬝ᵥ y).re = 0
  linarith

/-- The raising operator maps the weight space `3/2` onto the weight space `5/2`, with kernel the spin `3/2` part. -/
lemma weight_count (V : Submodule ℂ ((Fin N → Fin d) → ℂ)) (ip : ∀ v ∈ V, tot N (sp d) *ᵥ v ∈ V)
    (im : ∀ v ∈ V, tot N (sm d) *ᵥ v ∈ V) :
    finrank ℂ ↥(V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2)) =
      finrank ℂ ↥(V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (5 / 2)) +
      finrank ℂ ↥((V ⊓ End.eigenspace (Matrix.toLin' (totalSpinSq N d)) (15 / 4)) ⊓
        End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2)) := by
  set V1 := V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2) with hV1
  set V2 := V ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) (5 / 2) with hV2
  have up : ∀ x ∈ V1, Matrix.toLin' (tot N (sp d)) x ∈ V2 := by
    rintro x ⟨h1, h2⟩
    refine ⟨ip x h1, mem_eig.mpr ?_⟩
    change tot N (sz d) *ᵥ (tot N (sp d) *ᵥ x) = (5 / 2 : ℂ) • (tot N (sp d) *ᵥ x)
    rw [mulVec_mulVec, rel_zp, add_mulVec, smul_mulVec, ← mulVec_mulVec, mem_eig.mp h2, mulVec_smul]
    module
  have dw : ∀ x ∈ V2, Matrix.toLin' (tot N (sm d)) x ∈ V1 := by
    rintro x ⟨h1, h2⟩
    refine ⟨im x h1, mem_eig.mpr ?_⟩
    change tot N (sz d) *ᵥ (tot N (sm d) *ᵥ x) = (3 / 2 : ℂ) • (tot N (sm d) *ᵥ x)
    rw [mulVec_mulVec, rel_zm, add_mulVec, smul_mulVec, ← mulVec_mulVec, mem_eig.mp h2, mulVec_smul]
    module
  let f : V1 →ₗ[ℂ] V2 := (Matrix.toLin' (tot N (sp d))).restrict up
  let g : V2 →ₗ[ℂ] V1 := (Matrix.toLin' (tot N (sm d))).restrict dw
  have inj : Function.Injective (f ∘ₗ g) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ h0
    have h1 : tot N (sp d) *ᵥ (tot N (sm d) *ᵥ y) = 0 := congrArg Subtype.val h0
    exact Subtype.ext (no_lowest (mem_eig.mp hy.2) (raise_ker h1))
  have sur : Function.Surjective f := by
    have h := LinearMap.injective_iff_surjective.mp inj
    exact Function.Surjective.of_comp h
  have rk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr sur, finrank_top] at rk
  rw [← rk, ← Submodule.finrank_map_subtype_eq V1 (LinearMap.ker f)]
  suffices hs : Submodule.map V1.subtype (LinearMap.ker f) =
      (V ⊓ End.eigenspace (Matrix.toLin' (totalSpinSq N d)) (15 / 4)) ⊓
        End.eigenspace (Matrix.toLin' (tot N (sz d))) (3 / 2) by rw [hs]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : tot N (sp d) *ᵥ y.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    refine ⟨⟨y.2.1, mem_eig.mpr ?_⟩, y.2.2⟩
    change totalSpinSq N d *ᵥ y.1 = (15 / 4 : ℂ) • y.1
    rw [casimir_vec, h1, mulVec_zero, mem_eig.mp y.2.2, mulVec_smul, mem_eig.mp y.2.2]
    module
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨x, h1, h3⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    change tot N (sp d) *ᵥ x = 0
    refine lower_ker ?_
    have h4 := mem_eig.mp h2
    rw [casimir_vec, mem_eig.mp h3, mulVec_smul, mem_eig.mp h3] at h4
    linear_combination (norm := module) h4

end Count

end SpinQuartets

open SpinQuartets in
theorem OMA.solution : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H2 := by
  intro N d hN oN hd ed q G J B C A W Q
  have hN2 : 2 ≤ N := by omega
  have hH := ham_herm (d := d) hN2
  have fin : Set.Finite {e : ℝ | End.HasEigenvalue (Matrix.toLin' (hamiltonian N d)) (e : ℂ)} :=
    (End.finite_hasEigenvalue (Matrix.toLin' (hamiltonian N d))).preimage Complex.ofReal_injective.injOn
  let S : Finset ℝ := fin.toFinset
  have hS : ∀ e : ℝ, e ∈ S ↔ End.HasEigenvalue (Matrix.toLin' (hamiltonian N d)) (e : ℂ) := fun e => by simp [S]
  refine ⟨S, hS, fun e he => level_le hN2 ((hS e).mp he), fun k => ⟨?_, ?_⟩⟩
  · -- the momentum projection
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))
    have w0 : w ≠ 0 := Complex.exp_ne_zero _
    have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have wN : w ^ N = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I q]
      congr 1; field_simp
    have wi : Complex.exp (-(2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))) = w⁻¹ := Complex.exp_neg _
    have cHz : Commute (hamiltonian N d) (tot N (sz d)) :=
      (Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).1).smul_left _
    have cHp : Commute (hamiltonian N d) (tot N (sp d)) :=
      (Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).2.1).smul_left _
    have cHm : Commute (hamiltonian N d) (tot N (sm d)) :=
      (Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).2.2).smul_left _
    -- the trace for one magnetization
    have key : ∀ (r : ℕ) (c : ℂ), (∀ σ : Fin N → Fin d, (∑ i, (σ i).val) = N * (d - 1) / 2 - r ↔ zt σ = c) →
        W k r = ∑ e ∈ S, (finrank ℂ ↥((G e ⊓ momentumSpace N d q) ⊓
          End.eigenspace (Matrix.toLin' (tot N (sz d))) c) : ℝ) * (C - e) ^ k := by
      intro r c hc
      obtain ⟨d1, d2⟩ := dn_weight hc
      have t := trace_split hH S hS (dn N d (N * (d - 1) / 2 - r) * mom N d w)
        (momentumSpace N d q ⊓ End.eigenspace (Matrix.toLin' (tot N (sz d))) c) ?_ ?_ C k
      · have e1 : W k r = ((dn N d (N * (d - 1) / 2 - r) * mom N d w * A ^ k).trace).re := by
          rw [trace_formula]
          have e2 : ∀ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) = w ^ j.val := fun j => by
            rw [← Complex.exp_nat_mul]; congr 1; ring
          simp only [W, e2]
        rw [e1, t, Complex.re_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← inf_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      · intro e x hx
        rw [← mulVec_mulVec]
        refine ⟨eig_comm (comm_dn cHz _) (eig_comm (comm_mom shift_ham.symm w) hx), ?_, d1 _⟩
        rw [momentumSpace, wi]
        refine eig_comm (comm_dn (shift_comm (sz d)) _) (mem_eig.mpr ?_)
        rw [mulVec_mulVec, shift_mom hN2 w0 wN, smul_mulVec]
      · rintro x ⟨h1, h2⟩
        rw [momentumSpace, wi] at h1
        rw [← mulVec_mulVec, mom_fix hN2 w0 (mem_eig.mp h1), d2 x h2]
    -- the magnetizations in the statement
    obtain ⟨p, hp⟩ : Odd (N * (d - 1)) := oN.mul (Nat.Even.sub_odd (by omega) ed odd_one)
    have hp3 : 3 ≤ p := by
      have : 7 * 1 ≤ N * (d - 1) := Nat.mul_le_mul hN (by omega)
      omega
    have hhalf : N * (d - 1) / 2 = p := by omega
    have hpc : (N : ℂ) * ((d : ℂ) - 1) = 2 * (p : ℂ) + 1 := by
      have h1 : ((N * (d - 1) : ℕ) : ℂ) = ((2 * p + 1 : ℕ) : ℂ) := by rw [hp]
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h1
      push_cast at h1; exact h1
    have mag : ∀ r : ℕ, r ≤ p → ∀ σ : Fin N → Fin d,
        (∑ i, (σ i).val) = N * (d - 1) / 2 - r ↔ zt σ = 1 / 2 + (r : ℂ) := by
      intro r hr σ
      rw [hhalf, zt]
      constructor
      · intro h
        rw [h, Nat.cast_sub hr]; linear_combination (1 / 2 : ℂ) * hpc
      · intro h
        have h1 : ((∑ i, (σ i).val : ℕ) : ℂ) = ((p - r : ℕ) : ℂ) := by
          rw [Nat.cast_sub hr]; linear_combination (1 / 2 : ℂ) * hpc - h
        exact_mod_cast h1
    have k1 := key 1 (3 / 2) fun σ => by rw [mag 1 (by omega) σ]; norm_num
    have k2 := key 2 (5 / 2) fun σ => by rw [mag 2 (by omega) σ]; norm_num
    change 4 * (W k 1 - W k 2) = _
    rw [k1, k2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    -- dimensions
    have inv : ∀ X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ, Commute (hamiltonian N d) X → Commute (shift N d) X →
        ∀ v ∈ G e ⊓ momentumSpace N d q, X *ᵥ v ∈ G e ⊓ momentumSpace N d q := fun X h1 h2 v hv =>
      ⟨eig_comm h1 hv.1, eig_comm h2 hv.2⟩
    have cS : ∀ X : Matrix (Fin d) (Fin d) ℂ, (∀ i j : Fin N, Commute (exchange d i j) (tot N X)) →
        Commute (totalSpinSq N d) (tot N X) := fun X h =>
      Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => h i j
    have wc := weight_count (G e ⊓ momentumSpace N d q) (inv _ cHp (shift_comm _)) (inv _ cHm (shift_comm _))
    have j15 : J = End.eigenspace (Matrix.toLin' (totalSpinSq N d)) (15 / 4) := by
      change End.eigenspace _ ((15 / 4 : ℝ) : ℂ) = _
      push_cast; rfl
    have qc := quartet_count ((G e ⊓ momentumSpace N d q) ⊓ End.eigenspace (Matrix.toLin' (totalSpinSq N d)) (15 / 4))
      (fun v hv => ⟨inv _ cHz (shift_comm _) v hv.1, eig_comm (cS _ fun i j => (exchange_comm i j).1) hv.2⟩)
      (fun v hv => ⟨inv _ cHp (shift_comm _) v hv.1, eig_comm (cS _ fun i j => (exchange_comm i j).2.1) hv.2⟩)
      (fun v hv => ⟨inv _ cHm (shift_comm _) v hv.1, eig_comm (cS _ fun i j => (exchange_comm i j).2.2) hv.2⟩)
      fun v hv => mem_eig.mp hv.2
    have hB : B e = finrank ℂ ↥((G e ⊓ momentumSpace N d q) ⊓
        End.eigenspace (Matrix.toLin' (totalSpinSq N d)) (15 / 4)) := by
      change finrank ℂ ↥((G e ⊓ J) ⊓ momentumSpace N d q) = _
      rw [j15, inf_right_comm]
    rw [hB, qc, wc]
    push_cast; ring
  · have t := trace_split hH S hS 1 ⊤ (fun e x hx => by rw [one_mulVec]; exact ⟨hx, trivial⟩)
      (fun x _ => one_mulVec x) C k
    rw [one_mul] at t
    change (((C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d) ^ k).trace.re = _
    rw [t, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inf_top_eq, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
