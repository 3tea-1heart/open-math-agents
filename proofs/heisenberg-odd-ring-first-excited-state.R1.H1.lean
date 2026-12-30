import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1
import Mathlib

-- Step heisenberg-odd-ring-first-excited-state.R1.H1: hypothesis H1 of reduction heisenberg-odd-ring-first-excited-state.R1
-- Credit: @djinyus
-- The three total spin operators commute with the Hamiltonian, the square of the total spin and the shift, so they
-- act on the joint eigenspace. There the Casimir value 15/4 makes S+ and S- injective on every generalized weight
-- space except at the ends 3/2 and -3/2, which leaves four weight spaces of equal dimension.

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

/-- An `su(2)` module on which the Casimir operator is `15/4` has dimension divisible by four. -/
theorem four_dvd (z p m : End ℂ K) (h1 : z * p = p * z + (1 : ℂ) • p) (h2 : z * m = m * z + (-1 : ℂ) • m)
    (h3 : m * p = -((z - (-(5 / 2) : ℂ) • 1) * (z - (3 / 2 : ℂ) • 1)))
    (h4 : p * m = -((z - (5 / 2 : ℂ) • 1) * (z - (-(3 / 2) : ℂ) • 1))) : 4 ∣ finrank ℂ K := by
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
  refine ⟨n (3 / 2), ?_⟩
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

end SpinQuartets

open SpinQuartets in
theorem OMA.solution : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H1 := by
  intro N d _ _ _ _ q G J B e _
  let L := Matrix.toLin' (R := ℂ) (m := Fin N → Fin d) (n := Fin N → Fin d)
  let V : Submodule ℂ ((Fin N → Fin d) → ℂ) := (G e ⊓ J) ⊓ momentumSpace N d q
  change 4 ∣ finrank ℂ V
  have inv : ∀ A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ, (∀ i j, Commute (exchange d i j) A) →
      Commute (shift N d) A → ∀ v ∈ V, L A v ∈ V := by
    intro A h1 h2 v hv
    have cH : Commute (hamiltonian N d) A := (Commute.sum_left _ _ _ fun i _ => h1 i _).smul_left _
    have cS : Commute (totalSpinSq N d) A := Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => h1 i j
    have es : ∀ (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (c : ℂ), Commute X A →
        v ∈ End.eigenspace (Matrix.toLin' X) c → L A v ∈ End.eigenspace (Matrix.toLin' X) c := by
      intro X c hc hx
      rw [End.mem_eigenspace_iff, toLin'_apply] at hx ⊢
      change X *ᵥ (A *ᵥ v) = c • (A *ᵥ v)
      rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hx, mulVec_smul]
    exact ⟨⟨es _ _ cH hv.1.1, es _ _ cS hv.1.2⟩, es _ _ h2 hv.2⟩
  have iz := inv _ (fun i j => (exchange_comm i j).1) (shift_comm (sz d))
  have ip := inv _ (fun i j => (exchange_comm i j).2.1) (shift_comm (sp d))
  have im := inv _ (fun i j => (exchange_comm i j).2.2) (shift_comm (sm d))
  have czp : tot N (sz d) * tot N (sp d) = tot N (sp d) * tot N (sz d) + (1 : ℂ) • tot N (sp d) := by
    rw [tot_tot, zp, tot_smul]
  have czm : tot N (sz d) * tot N (sm d) = tot N (sm d) * tot N (sz d) + (-1 : ℂ) • tot N (sm d) := by
    rw [tot_tot, zm, tot_smul]
  have cpm : tot N (sp d) * tot N (sm d) = tot N (sm d) * tot N (sp d) + (2 : ℂ) • tot N (sz d) := by
    rw [tot_tot, pm, tot_smul]
  have cas : ∀ v ∈ V, (tot N (sz d) * tot N (sz d) +
      (2 : ℂ)⁻¹ • (tot N (sp d) * tot N (sm d) + tot N (sm d) * tot N (sp d))) *ᵥ v = (15 / 4 : ℂ) • v := by
    intro v hv
    have h : v ∈ End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ) := hv.1.2
    rw [End.mem_eigenspace_iff, toLin'_apply, casimir] at h
    rw [h]; push_cast; rfl
  refine four_dvd ((L (tot N (sz d))).restrict iz) ((L (tot N (sp d))).restrict ip) ((L (tot N (sm d))).restrict im)
    ?_ ?_ ?_ ?_
  · refine LinearMap.ext fun v => Subtype.ext ?_
    change tot N (sz d) *ᵥ (tot N (sp d) *ᵥ v.1) = tot N (sp d) *ᵥ (tot N (sz d) *ᵥ v.1) + (1 : ℂ) • (tot N (sp d) *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, czp, add_mulVec, smul_mulVec]
  · refine LinearMap.ext fun v => Subtype.ext ?_
    change tot N (sz d) *ᵥ (tot N (sm d) *ᵥ v.1) = tot N (sm d) *ᵥ (tot N (sz d) *ᵥ v.1) + (-1 : ℂ) • (tot N (sm d) *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, czm, add_mulVec, smul_mulVec]
  · refine LinearMap.ext fun v => Subtype.ext ?_
    have h := cas v.1 v.2
    rw [cpm] at h
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, smul_add] at h
    change tot N (sm d) *ᵥ (tot N (sp d) *ᵥ v.1) =
      -((tot N (sz d) *ᵥ (tot N (sz d) *ᵥ v.1 - (3 / 2 : ℂ) • v.1)) - (-(5 / 2) : ℂ) • (tot N (sz d) *ᵥ v.1 - (3 / 2 : ℂ) • v.1))
    rw [mulVec_sub, mulVec_smul]
    linear_combination (norm := module) h
  · refine LinearMap.ext fun v => Subtype.ext ?_
    have h := cas v.1 v.2
    have h' := congrArg (fun A => A *ᵥ v.1) cpm
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, smul_add] at h h'
    change tot N (sp d) *ᵥ (tot N (sm d) *ᵥ v.1) =
      -((tot N (sz d) *ᵥ (tot N (sz d) *ᵥ v.1 - (-(3 / 2) : ℂ) • v.1)) - (5 / 2 : ℂ) • (tot N (sz d) *ᵥ v.1 - (-(3 / 2) : ℂ) • v.1))
    rw [mulVec_sub, mulVec_smul]
    linear_combination (norm := module) h + (1 / 2 : ℂ) • h'
