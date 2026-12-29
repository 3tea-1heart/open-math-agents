import OMAStatements.S_mo_474396

/- Baker 有效下界。以下部分从 jcobosmeta/lean-matveev-theorem
(a4311ea, Apache-2.0) 中抽取、合并、精简，并适配本题的 Mathlib 版本。
https://github.com/jcobosmeta/lean-matveev-theorem -/
open NumberField in
lemma Matveev.house_pow {K : Type*} [Field K] [NumberField K] (x : K) (n : ℕ) :
    house (x ^ n) = house x ^ n := by
  classical
  obtain ⟨τ,-,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ : K →+* ℂ => ‖σ x‖₊)
  refine (house_pow_le _ _).antisymm ?_
  have h := norm_embedding_le_house (x^n) τ
  rw [map_pow, norm_pow] at h
  rw [house_eq_sup' x, he]
  exact h

section
open Polynomial
namespace Matveev.Baker
abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ
structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ
variable {N : ℕ} (D : Data N)
namespace Data
def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r
def c (j : Idx N) : ℂ := j.2.2 * D.β₀
def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r
noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r
end Data
noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m
namespace Data
noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)
noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z
lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp
lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring
theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring
theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt
theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv
lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']
theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega
end Data
end Matveev.Baker
end
section
open Polynomial
namespace Matveev.Baker
section QP
variable {R : Type*} [CommRing R]
noncomputable def QP (c : R) (F : R[X]) : ℕ → R[X]
  | 0 => F
  | m + 1 => derivative (QP c F m) + C c * QP c F m
lemma QP_X_pow (c : R) (k : ℕ) : ∀ m, QP c (X ^ k) m = Q c k m
  | 0 => rfl
  | m + 1 => by simp only [QP, Q, QP_X_pow c k m]
lemma QP_map {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (F : R[X]) :
    ∀ m, (QP c F m).map φ = QP (φ c) (F.map φ) m
  | 0 => rfl
  | m + 1 => by
    simp only [QP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      QP_map φ c F m]
theorem QP_eq_sum (c : R) (F : R[X]) (m : ℕ) :
    QP c F m = ∑ μ ∈ Finset.range (m + 1),
      C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ] F := by
  induction m with
  | zero => simp [QP]
  | succ m ih =>
    rw [QP, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul, ← Function.iterate_succ_apply' derivative]
    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1))) *
            derivative^[μ + 1] F =
          C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ + 1] F +
          C ((m.choose (μ + 1) : R) * c ^ (m - μ)) * derivative^[μ + 1] F := by
      intro μ _
      rw [Nat.choose_succ_succ', Nat.add_sub_add_right, ← add_mul, ← C_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      add_assoc]
    congr 1
    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, Function.iterate_zero_apply, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]
end QP
namespace Data
variable {N : ℕ} (D : Data N) {ι : Type*} (S : Finset ι) (p : ι → ℂ) (F : ι → Polynomial ℂ)
  (lam : ι → (Fin N → ℕ) × ℕ)
noncomputable def termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m * Complex.exp (z * D.W (0, lam i))
noncomputable def fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ S, p i * D.termG F lam i m₀ m z
theorem hasDerivAt_termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.termG F lam i m₀ m)
      (D.termG F lam i (m₀ + 1) m z + ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z) z := by
  have h1 := (QP (D.c (0, lam i)) (F i) m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W (0, lam i)))
      (Complex.exp (z * D.W (0, lam i)) * (1 * D.W (0, lam i))) z :=
    ((hasDerivAt_id z).mul_const (D.W (0, lam i))).cexp
  refine ((h1.mul_const (D.P (0, lam i) m)).mul h2).congr_deriv ?_
  have hsum : ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z =
      (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m *
        Complex.exp (z * D.W (0, lam i)) * ∑ r, D.γ (0, lam i) r * D.ℓ r := by
    simp only [termG, P_add_single]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]
  simp only [termG, QP, eval_add, eval_mul, eval_C, W]
  ring
theorem hasDerivAt_fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.fG S p F lam m₀ m)
      (D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun i _ ↦
    (D.hasDerivAt_termG F lam i m₀ m z).const_mul (p i)
  refine h.congr_deriv ?_
  simp only [fG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
theorem differentiable_fG (m₀ : ℕ) (m : Fin N → ℕ) : Differentiable ℂ (D.fG S p F lam m₀ m) :=
  fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).differentiableAt
theorem deriv_fG (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.fG S p F lam m₀ m) =
      fun z ↦ D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).deriv
lemma iteratedDeriv_succ_fG (k m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    iteratedDeriv (k + 1) (D.fG S p F lam m₀ m) z =
      iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z +
        ∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z := by
  have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.fG S p F lam m₀' m') z := fun _ _ ↦
    (Differentiable.contDiff (D.differentiable_fG S p F lam _ _)).contDiffAt
  have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z :=
    (Differentiable.contDiff
      (Differentiable.fun_sum fun r _ ↦ D.differentiable_fG S p F lam _ _)).contDiffAt
  rw [iteratedDeriv_succ', D.deriv_fG]
  change iteratedDeriv k
    (D.fG S p F lam (m₀ + 1) m + fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z = _
  rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _]
theorem iteratedDeriv_fG_eq_zero {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.fG S p F lam m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.fG S p F lam m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG, ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega
theorem norm_iteratedDeriv_fG_le {z : ℂ} {T : ℕ} {ε : ℝ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → ‖D.fG S p F lam m₀ m z‖ ≤ ε) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      ‖iteratedDeriv k (D.fG S p F lam m₀ m) z‖ ≤ ((N : ℝ) + 1) ^ k * ε := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero, pow_zero, one_mul]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG]
    refine (norm_add_le _ _).trans ?_
    have h1 := ih (m₀ + 1) m (by omega)
    have h2 : ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖ ≤
        N * (((N : ℝ) + 1) ^ k * ε) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
          ≤ ∑ _r : Fin N, ((N : ℝ) + 1) ^ k * ε :=
            Finset.sum_le_sum fun r _ ↦ ih m₀ _ (by rw [sum_add_single]; omega)
        _ = N * (((N : ℝ) + 1) ^ k * ε) := by simp
    calc ‖iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z‖ +
          ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
        ≤ ((N : ℝ) + 1) ^ k * ε + N * (((N : ℝ) + 1) ^ k * ε) := add_le_add h1 h2
      _ = ((N : ℝ) + 1) ^ (k + 1) * ε := by ring
end Data
end Matveev.Baker
end
section
open Polynomial
namespace Matveev.Baker
lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (k : ℕ) :
    ∀ m, (Q c k m).map φ = Q (φ c) k m
  | 0 => by simp [Q]
  | m + 1 => by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      Q_map φ c k m]
structure AlgData (K : Type*) [Field K] (N : ℕ) where
  α : Fin N → K
  αn : K
  β : Fin N → K
  β₀ : K
variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) (σ : K →+* ℂ)
namespace AlgData
def toData (ℓ : Fin N → ℂ) : Data N := ⟨ℓ, fun r ↦ σ (A.β r), σ A.β₀⟩
def γ (j : Idx N) (r : Fin N) : K := j.2.1 r + j.2.2 * A.β r
noncomputable def τ (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * (∏ r, A.γ j r ^ m r) *
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
noncomputable def ξ (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ j ∈ S, (p j : K) * A.τ j m₀ m l
variable {A σ}
variable {ℓ : Fin N → ℂ} {ℓn : ℂ} (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
  (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
include hℓ hℓn hrel
omit hℓ hℓn in
lemma W_eq (j : Idx N) : (A.toData σ ℓ).W j = ∑ r, (j.2.1 r : ℂ) * ℓ r + j.2.2 * ℓn := by
  simp only [Data.W, Data.c, Data.γ, toData, hrel, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (j.2.2 : ℂ) * σ (A.β r) * ℓ r = j.2.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring
lemma exp_natCast_mul_W (j : Idx N) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W j) =
      σ ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) := by
  rw [W_eq hrel, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum, map_mul,
    map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [← hℓn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
omit hℓ hℓn hrel in
lemma γ_toData (j : Idx N) (r : Fin N) : (A.toData σ ℓ).γ j r = σ (A.γ j r) := by
  simp [Data.γ, γ, toData]
theorem term_natCast (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).term j m₀ m l = (∏ r, ℓ r ^ m r) * σ (A.τ j m₀ m l) := by
  have hc : (A.toData σ ℓ).c j = σ (j.2.2 * A.β₀) := by simp [Data.c, toData]
  have hQ : (Q ((A.toData σ ℓ).c j) j.1 m₀).eval (l : ℂ) =
      σ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) := by
    rw [hc, ← Q_map, ← map_natCast σ l, eval_map_apply]
  have hP : (A.toData σ ℓ).P j m = σ (∏ r, A.γ j r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.term, hQ, hP, exp_natCast_mul_W hℓ hℓn hrel, τ]
  simp only [map_mul]
  ring
theorem f_natCast (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξ S p m₀ m l) := by
  simp only [Data.f, term_natCast hℓ hℓn hrel, ξ, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
theorem f_natCast_eq_zero_iff (hℓ0 : ∀ r, ℓ r ≠ 0) (S : Finset (Idx N)) (p : Idx N → ℤ)
    (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l = 0 ↔ A.ξ S p m₀ m l = 0 := by
  rw [f_natCast hℓ hℓn hrel, mul_eq_zero, map_eq_zero]
  exact or_iff_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r))
end AlgData
end Matveev.Baker
end
section
open Polynomial
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) {ι : Type*} (S : Finset ι)
  (p : ι → ℤ) (F : ι → Polynomial K) (lam : ι → (Fin N → ℕ) × ℕ)
noncomputable def τG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (QP ((lam i).2 * A.β₀) (F i) m₀).eval (l : K) * (∏ r, A.γ (0, lam i) r ^ m r) *
    ((∏ r, A.α r ^ (l * (lam i).1 r)) * A.αn ^ (l * (lam i).2))
noncomputable def ξG (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ i ∈ S, (p i : K) * A.τG F lam i m₀ m l
variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}
lemma W_eq_gen (lam' : (Fin N → ℕ) × ℕ) :
    (A.toData σ ℓ).W (0, lam') =
      ∑ r, (lam'.1 r : ℂ) * ℓ r + lam'.2 * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) := by
  simp only [Data.W, Data.c, Data.γ, toData, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (lam'.2 : ℂ) * σ (A.β r) * ℓ r = lam'.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring
lemma norm_W_le_of_logs {L : ℕ} {Bℓ : ℝ} (hℓc : ∀ r, ‖ℓ r‖ ≤ Bℓ)
    (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ) {lam' : (Fin N → ℕ) × ℕ}
    (hlam : (∀ r, lam'.1 r ≤ L) ∧ lam'.2 ≤ L) :
    ‖(A.toData σ ℓ).W (0, lam')‖ ≤ (N + 1) * L * Bℓ := by
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  rw [W_eq_gen]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (lam'.1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(lam'.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast hlam.1 r) (hℓc r) (norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = N * (L * Bℓ) := by simp
  have hn : ‖(lam'.2 : ℂ) * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)‖ ≤ L * Bℓ := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hlam.2) hlt (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith
variable (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
include hℓ hℓn
lemma exp_natCast_mul_W_gen (lam' : (Fin N → ℕ) × ℕ) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W (0, lam')) =
      σ ((∏ r, A.α r ^ (l * lam'.1 r)) * A.αn ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen, map_mul, map_prod, map_pow, ← hℓn]
  have hα : ∀ r, σ (A.α r) ^ (l * lam'.1 r) = Complex.exp ((l : ℂ) * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp ℓn ^ (l * lam'.2) = Complex.exp ((l : ℂ) * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [map_pow, hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring
omit hℓ hℓn in
lemma QP_eval_natCast (lam' : (Fin N → ℕ) × ℕ) (Fi : Polynomial K) (m₀ l : ℕ) :
    (QP ((A.toData σ ℓ).c (0, lam')) (Fi.map σ) m₀).eval (l : ℂ) =
      σ ((QP (lam'.2 * A.β₀) Fi m₀).eval (l : K)) := by
  have hc : (A.toData σ ℓ).c (0, lam') = σ (lam'.2 * A.β₀) := by simp [Data.c, toData]
  rw [hc, ← QP_map, ← map_natCast σ l, eval_map_apply]
omit S p in
theorem termG_natCast_eq (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).termG (fun i ↦ (F i).map σ) lam i m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l) *
        Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  have hP : (A.toData σ ℓ).P (0, lam i) m = σ (∏ r, A.γ (0, lam i) r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.termG, QP_eval_natCast, hP, exp_natCast_mul_W_gen hℓ hℓn, τG]
  simp only [map_mul]
  ring
theorem fG_natCast_eq (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l) +
        ∑ i ∈ S, (p i : ℂ) * ((∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)) *
          (Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1) := by
  have hterm := fun i (_ : i ∈ S) ↦ termG_natCast_eq F lam hℓ hℓn i m₀ m l
  rw [Data.fG, Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi], ξG, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_intCast]
  ring
theorem norm_fG_natCast_sub_le (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hz : ∀ i ∈ S, ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤ 1) :
    ‖(A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l)‖ ≤
      ∑ i ∈ S, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖) := by
  rw [fG_natCast_eq S p F lam hℓ hℓn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_mul]
  gcongr
  exact Complex.norm_exp_sub_one_le (hz i hi)
end Matveev.Baker.AlgData
end
section
open Polynomial
namespace Matveev.Baker
variable {R : Type*} [CommRing R]
theorem Q_eq_sum (c : R) (k m : ℕ) :
    Q c k m = ∑ μ ∈ Finset.range (m + 1),
      C (((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * X ^ (k - μ) := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul_X_pow]
    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1)))
            * X ^ (k - (μ + 1)) =
          C ((((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * ((k - μ : ℕ) : R))
            * X ^ (k - μ - 1) +
          C (((m.choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m - μ))
            * X ^ (k - (μ + 1)) := by
      intro μ _
      rw [show k - μ - 1 = k - (μ + 1) by omega, Nat.choose_succ_succ', Nat.add_sub_add_right,
        ← add_mul, ← C_add]
      congr 2
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      add_assoc]
    congr 1
    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, map_zero, Nat.choose_zero_right,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_one, one_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]
theorem eval_Q (c x : R) (k m : ℕ) : (Q c k m).eval x =
    ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ) * x ^ (k - μ) := by
  simp [Q_eq_sum, eval_finsetSum]
end Matveev.Baker
end
section
open Polynomial
namespace Matveev.Baker
theorem norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (n : ℕ) :
    ‖((s.map fun a ↦ X - C a).prod).coeff n‖ ≤ (s.map fun a ↦ 1 + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hprod : 0 ≤ (s.map fun a ↦ 1 + ‖a‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx; positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      nlinarith [ih 0, norm_nonneg a, norm_nonneg ((s.map fun a ↦ X - C a).prod.coeff 0)]
    | succ n =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih n, ih (n + 1), norm_nonneg a]
theorem eval_iterate_derivative_prod_X_sub_C_eq_zero (s : Multiset ℂ) {a : ℂ} {m : ℕ}
    (hm : m < s.count a) : (derivative^[m] ((s.map fun b ↦ X - C b).prod)).eval a = 0 := by
  classical
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity ?_
  rwa [← count_roots, roots_multiset_prod_X_sub_C]
theorem eval_iterate_derivative_X_sub_C_pow_mul (a : ℂ) (m : ℕ) :
    ∀ g : ℂ[X], (derivative^[m] ((X - C a) ^ m * g)).eval a = m.factorial * g.eval a := by
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    have hd : derivative ((X - C a) ^ (m + 1) * g) =
        (X - C a) ^ m * (C ((m + 1 : ℕ) : ℂ) * g + (X - C a) * derivative g) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel]
      ring
    rw [Function.iterate_succ_apply, hd, ih]
    simp [Nat.factorial_succ]
    ring
theorem eval_Q_zero (c : ℂ) (k n : ℕ) :
    (Q c k n).eval 0 = (derivative^[k] (X ^ n : ℂ[X])).eval c := by
  rw [eval_Q, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  rcases le_or_gt k n with hkn | hkn
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro μ _ hμ
      rcases lt_or_gt_of_ne hμ with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ' : μ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [zero_pow (by omega), mul_zero]
theorem iteratedDeriv_sum_pow_mul_exp {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) : ∀ n, iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) =
      fun z ↦ ∑ i ∈ S, p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)) := by
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    simp [Q]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : ∀ i ∈ S, HasDerivAt (fun z ↦ p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)))
        (p i * ((Q (c i) (k i) (n + 1)).eval z * Complex.exp (z * c i))) z := fun i _ ↦ by
      have h1 := (Q (c i) (k i) n).hasDerivAt z
      have h2 : HasDerivAt (fun z ↦ Complex.exp (z * c i))
          (Complex.exp (z * c i) * (1 * c i)) z := ((hasDerivAt_id z).mul_const (c i)).cexp
      refine ((h1.mul h2).const_mul (p i)).congr_deriv ?_
      simp only [Q, eval_add, eval_mul, eval_C]
      ring
    exact (HasDerivAt.fun_sum h).deriv
theorem sum_coeff_iteratedDeriv {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) (W : ℂ[X]) :
    ∑ n ∈ Finset.range (W.natDegree + 1), W.coeff n *
        iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      ∑ i ∈ S, p i * (derivative^[k i] W).eval (c i) := by
  simp only [iteratedDeriv_sum_pow_mul_exp, zero_mul, Complex.exp_zero, mul_one, eval_Q_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring
def extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : Multiset ℂ :=
  Multiset.replicate k₀ c₀ + (k₀ + 1) • Ψ.val
noncomputable def extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : ℂ[X] :=
  ((extractRoots c₀ k₀ Ψ).map fun a ↦ X - C a).prod
lemma card_extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    Multiset.card (extractRoots c₀ k₀ Ψ) = k₀ + (k₀ + 1) * Ψ.card := by
  simp [extractRoots]
lemma natDegree_extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    (extractPoly c₀ k₀ Ψ).natDegree = k₀ + (k₀ + 1) * Ψ.card := by
  rw [extractPoly, natDegree_multiset_prod_X_sub_C_eq_card, card_extractRoots]
lemma count_extractRoots_of_mem {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {ψ : ℂ} (hψ : ψ ∈ Ψ)
    (hne : ψ ≠ c₀) : (extractRoots c₀ k₀ Ψ).count ψ = k₀ + 1 := by
  classical
  simp [extractRoots, Multiset.count_replicate, Ne.symm hne, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Ψ.nodup hψ]
lemma count_extractRoots_self (c₀ : ℂ) (k₀ : ℕ) {Ψ : Finset ℂ} (hc₀ : c₀ ∉ Ψ) :
    (extractRoots c₀ k₀ Ψ).count c₀ = k₀ := by
  classical
  rw [extractRoots, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_nsmul,
    Multiset.count_eq_zero_of_notMem (by simpa using hc₀), mul_zero, add_zero]
lemma extractPoly_eq (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    extractPoly c₀ k₀ Ψ = (X - C c₀) ^ k₀ * ((Ψ.val.map fun a ↦ X - C a).prod) ^ (k₀ + 1) := by
  simp [extractPoly, extractRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_nsmul, Multiset.prod_nsmul]
theorem extraction {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ) (c : ι → ℂ) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hk : ∀ i ∈ S, p i ≠ 0 → k i ≤ k i₀)
    (hinj : ∀ i ∈ S, c i = c i₀ → k i = k i₀ → i = i₀) :
    let Ψ := (S.image c).erase (c i₀)
    ∑ n ∈ Finset.range ((extractPoly (c i₀) (k i₀) Ψ).natDegree + 1),
        (extractPoly (c i₀) (k i₀) Ψ).coeff n *
          iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      p i₀ * (k i₀).factorial * (∏ ψ ∈ Ψ, (c i₀ - ψ)) ^ (k i₀ + 1) := by
  classical
  intro Ψ
  have hc₀ : c i₀ ∉ Ψ := Finset.notMem_erase _ _
  rw [sum_coeff_iteratedDeriv, ← Finset.add_sum_erase S _ hi₀]
  have hrest : ∑ i ∈ S.erase i₀, p i * (derivative^[k i] (extractPoly (c i₀) (k i₀) Ψ)).eval (c i) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hp : p i = 0
    · rw [hp, zero_mul]
    have hki := hk i hiS hp
    rw [extractPoly, eval_iterate_derivative_prod_X_sub_C_eq_zero, mul_zero]
    by_cases hc : c i = c i₀
    · rw [hc, count_extractRoots_self _ _ hc₀]
      rcases lt_or_eq_of_le hki with h | h
      · exact h
      · exact absurd (hinj i hiS hc h) hne
    · rw [count_extractRoots_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem c hiS⟩) hc]
      omega
  rw [hrest, add_zero, extractPoly_eq, eval_iterate_derivative_X_sub_C_pow_mul, eval_pow,
    eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_multiset_prod]
  ring
theorem norm_coeff_extractPoly_le {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {A : ℝ} (hc₀ : ‖c₀‖ ≤ A)
    (hΨ : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ A) (n : ℕ) :
    ‖(extractPoly c₀ k₀ Ψ).coeff n‖ ≤ (1 + A) ^ (k₀ + (k₀ + 1) * Ψ.card) := by
  refine (norm_coeff_prod_X_sub_C_le _ n).trans ?_
  rw [← card_extractRoots c₀ k₀ Ψ]
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ A) →
      (s.map fun a ↦ 1 + ‖a‖).prod ≤ (1 + A) ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      have hA : 0 ≤ A := (norm_nonneg a).trans ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
      exact mul_le_mul hs (by linarith) (by positivity) (pow_nonneg (by linarith) _)
  refine key _ fun a ha ↦ ?_
  rw [extractRoots, Multiset.mem_add, Multiset.mem_nsmul] at ha
  rcases ha with ha | ⟨-, ha⟩
  · rw [Multiset.eq_of_mem_replicate ha]; exact hc₀
  · exact hΨ a ha
theorem Data.f_zero_zero {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ) :
    D.f S p 0 0 = fun z ↦ ∑ j ∈ S, p j * (z ^ j.1 * Complex.exp (z * D.W j)) := by
  funext z
  simp [Data.f, Data.term, Data.P, Q]
end Matveev.Baker
end
section
open Polynomial Finset
namespace Matveev
variable (R : Type*) [Field R]
noncomputable def binomPoly (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C ((i : R) + 1))
noncomputable def binomDelta (k l m : ℕ) (x : R) : R :=
  (hasseDeriv m (binomPoly R k ^ l)).eval x
variable {R}
lemma binomDelta_eq_coeff (k l m : ℕ) (x : R) :
    binomDelta R k l m x = (taylor x (binomPoly R k) ^ l).coeff m := by
  rw [binomDelta, ← taylor_coeff, taylor_pow]
lemma taylor_binomPoly (k : ℕ) (x : R) :
    taylor x (binomPoly R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (x + i + 1)) := by
  rw [binomPoly, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]
  ring_nf
variable [CharZero R]
lemma inv_factorial_mul_prod (k x : ℕ) :
    ((k.factorial : R))⁻¹ * ∏ i ∈ range k, ((x : R) + i + 1) = ((x + k).choose k : R) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose x k
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : (∏ i ∈ range k, ((x : R) + i + 1)) = (k.factorial : R) * ((x + k).choose k : R) := by
    have := congrArg (fun n : ℕ ↦ (n : R)) h
    push_cast at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [h', ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
lemma eval_binomPoly_natCast (k x : ℕ) :
    (binomPoly R k).eval (x : R) = ((x + k).choose k : R) := by
  rw [binomPoly, eval_mul, eval_C, eval_prod, ← inv_factorial_mul_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  ring
omit [CharZero R] in
lemma pow_mul_coeff_prod_one_add (a : R) (s : Multiset R) (m : ℕ) :
    a ^ m * ((s.map fun c ↦ 1 + C c * X).prod).coeff m =
      ((s.map fun c ↦ 1 + C (a * c) * X).prod).coeff m := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | cons c s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, coeff_add, mul_assoc,
      coeff_C_mul]
    cases m with
    | zero => simpa using ih 0
    | succ m =>
      rw [coeff_X_mul, coeff_X_mul, mul_add, ih, ← ih m, pow_succ]
      ring
noncomputable def binomNat (k l m x V : ℕ) : ℕ :=
  (x + k).choose k ^ l *
    ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l).coeff m
theorem pow_mul_binomDelta_eq_binomNat (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (V : R) ^ m * binomDelta R k l m x = binomNat k l m x V := by
  classical
  set s : Multiset R := (range k).val.map fun i : ℕ ↦ ((x : R) + i + 1)⁻¹ with hs
  have hne : ∀ i : ℕ, ((x : R) + i + 1) ≠ 0 := fun i ↦ by
    have : ((x + i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast at this
    exact this
  have hfac : ∀ i : ℕ, X + C ((x : R) + i + 1) =
      C ((x : R) + i + 1) * (1 + C (((x : R) + i + 1)⁻¹) * X) := fun i ↦ by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hne i), C_1, one_mul, add_comm]
  have htaylor : taylor (x : R) (binomPoly R k) =
      C ((x + k).choose k : R) * (s.map fun c ↦ 1 + C c * X).prod := by
    rw [taylor_binomPoly, prod_congr rfl (fun i _ ↦ hfac i), prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, inv_factorial_mul_prod, hs, Multiset.map_map, ← prod_eq_multiset_prod]
    rfl
  have hu : ∀ i ∈ range k, (V : R) * ((x : R) + i + 1)⁻¹ = ((V / (x + i + 1) : ℕ) : R) :=
    fun i hi ↦ by
      rw [Nat.cast_div (hV i (mem_range.mp hi)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      push_cast
      ring
  rw [binomNat, binomDelta_eq_coeff, htaylor, mul_pow, ← C_pow, coeff_C_mul]
  have hmul : (s.map fun c ↦ 1 + C c * X).prod ^ l =
      ((l • s).map fun c ↦ 1 + C c * X).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [hmul, mul_left_comm, pow_mul_coeff_prod_one_add]
  have hprod : ((l • s).map fun c ↦ 1 + C ((V : R) * c) * X).prod =
      (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul, hs, Multiset.map_map, prod_eq_multiset_prod]
    congr 2
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    simp only [Function.comp_apply]
    rw [hu i (by simpa using hi)]
  have hmap : (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l =
      Polynomial.map (Nat.castRingHom R)
        ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l) := by
    simp [Polynomial.map_prod]
  rw [hprod, hmap, coeff_map]
  push_cast
  rfl
theorem exists_pow_mul_binomDelta_eq (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    ∃ n : ℕ, (V : R) ^ m * binomDelta R k l m x = n :=
  ⟨_, pow_mul_binomDelta_eq_binomNat k l m x V hV⟩
theorem norm_binomDelta_le (k l m : ℕ) (z : ℂ) :
    ‖binomDelta ℂ k l m z‖ ≤ 2 ^ ((⌈‖z‖⌉₊ + k + 1) * l) := by
  classical
  set Y := ⌈‖z‖⌉₊
  set t : Multiset ℂ := l • (range k).val.map fun i : ℕ ↦ -(z + i + 1) with ht
  have hpoly : taylor z (binomPoly ℂ k) ^ l =
      C (((k.factorial : ℂ))⁻¹ ^ l) * (t.map fun a ↦ X - C a).prod := by
    rw [taylor_binomPoly, mul_pow, C_pow, ht, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_map, ← prod_eq_multiset_prod]
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [binomDelta_eq_coeff, hpoly, coeff_C_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hcoeff := Baker.norm_coeff_prod_X_sub_C_le t m
  have hprod : (t.map fun a ↦ 1 + ‖a‖).prod ≤ ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
    rw [ht, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map, ← prod_eq_multiset_prod]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by simp only [Function.comp_apply]; positivity)
      ?_ _
    have h1 : ∀ i ∈ range k, (Function.comp (fun a : ℂ ↦ 1 + ‖a‖) fun i : ℕ ↦ -(z + i + 1)) i ≤
        ((Y + 2 + i : ℕ) : ℝ) := fun i _ ↦ by
      simp only [Function.comp_apply, norm_neg]
      have hz : ‖z‖ ≤ Y := Nat.le_ceil _
      have := norm_add_le z ((i : ℂ) + 1)
      have h2 : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      push_cast
      rw [show z + (i : ℂ) + 1 = z + ((i : ℂ) + 1) by ring]
      linarith
    refine (prod_le_prod (fun _ _ ↦ by simp only [Function.comp_apply]; positivity) h1).trans ?_
    have hasc := Nat.ascFactorial_eq_factorial_mul_choose (Y + 1) k
    rw [Nat.ascFactorial_eq_prod_range] at hasc
    have hch : ((Y + 1 + k).choose k : ℝ) ≤ 2 ^ (Y + 1 + k) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc ∏ i ∈ range k, ((Y + 2 + i : ℕ) : ℝ) = (((Y + 1 + 1).ascFactorial k : ℕ) : ℝ) := by
          rw [Nat.ascFactorial_eq_prod_range]; push_cast; exact prod_congr rfl fun i _ ↦ by ring
      _ = (k.factorial : ℝ) * ((Y + 1 + k).choose k : ℝ) := by
          rw [Nat.ascFactorial_eq_factorial_mul_choose]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * 2 ^ (Y + 1 + k) := by gcongr
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc ((k.factorial : ℝ))⁻¹ ^ l * ‖((t.map fun a ↦ X - C a).prod).coeff m‖
      ≤ ((k.factorial : ℝ))⁻¹ ^ l * ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
        gcongr; exact hcoeff.trans hprod
    _ = 2 ^ ((Y + k + 1) * l) := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, ← pow_mul]
        congr 2
        ring
theorem binomNat_le (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (binomNat k l m x V : ℝ) ≤ (V : ℝ) ^ m * 2 ^ ((x + k + 1) * l) := by
  have h := pow_mul_binomDelta_eq_binomNat (R := ℂ) k l m x V hV
  have h2 := norm_binomDelta_le k l m (x : ℂ)
  rw [Complex.norm_natCast, Nat.ceil_natCast] at h2
  have h3 : ‖((binomNat k l m x V : ℕ) : ℂ)‖ = binomNat k l m x V := Complex.norm_natCast _
  rw [← h, norm_mul, norm_pow, Complex.norm_natCast] at h3
  rw [← h3]
  gcongr
end Matveev
end
section
open Nat Finset
namespace Matveev
lemma factorization_add_le (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) {p : ℕ} (hp : p.Prime) :
    (x + i).factorization p ≤ ((x + k).choose k).factorization p + p.log k := by
  set e := (x + i).factorization p
  set f := p.log k
  set b := max e (p.log (x + k)) + 1
  rw [factorization_choose' hp (show p.log (x + k) < b by omega)]
  suffices h : Ioc f e ⊆ (Ico 1 b).filter (fun j ↦ p ^ j ≤ k % p ^ j + x % p ^ j) by
    have := card_le_card h
    rw [Nat.card_Ioc] at this
    omega
  intro j hj
  rw [mem_Ioc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hkP : k < p ^ j :=
    (lt_pow_succ_log_self hp.one_lt k).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have hdvd : p ^ j ∣ x + i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hj.2
  rw [Nat.mod_eq_of_lt hkP]
  have hr : x % p ^ j < p ^ j := Nat.mod_lt _ hP
  have h2 : p ^ j ∣ x % p ^ j + i := by
    have := Nat.div_add_mod x (p ^ j)
    have h3 : x + i = p ^ j * (x / p ^ j) + (x % p ^ j + i) := by omega
    rw [h3] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd
  obtain ⟨c, hc⟩ := h2
  rcases c with _ | _ | c
  · simp at hc; omega
  · simp at hc; omega
  · nlinarith
def binomCommonMultiple (x k : ℕ) : ℕ := (x + k).choose k * Nat.lcmUpto k
lemma binomCommonMultiple_pos (x k : ℕ) : 0 < binomCommonMultiple x k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos k)
theorem add_dvd_binomCommonMultiple (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    x + i ∣ binomCommonMultiple x k := by
  have h0 : (x + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [binomCommonMultiple, ← Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero h0 (Nat.lcmUpto_ne_zero k))]
  intro p
  rw [Nat.factorization_mul h0 (Nat.lcmUpto_ne_zero k), Finsupp.add_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto k hp]
    exact factorization_add_le x k i hi1 hik hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
theorem log_binomCommonMultiple_le (x k : ℕ) (hk : 1 ≤ k) :
    Real.log (binomCommonMultiple x k) ≤ k * (Real.log ((x + k) / k) + 8) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxk : (0 : ℝ) < x + k := by positivity
  have hchoose : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by
    have h1 : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial :=
      Nat.choose_le_pow_div k (x + k)
    have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k :=
      Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    calc (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial := h1
      _ = ((x + k) / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
          push_cast
          rw [div_pow]
          field_simp
      _ ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by gcongr
  have hc0 : (0 : ℝ) < ((x + k).choose k : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hlogc : Real.log (((x + k).choose k : ℕ) : ℝ) ≤ k * Real.log ((x + k) / k) + k := by
    have := Real.log_le_log hc0 hchoose
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this
  have hlcm : Real.log (Nat.lcmUpto k : ℝ) ≤ 7 * k := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have h := Chebyshev.psi_le_const_mul_self (x := (k : ℝ)) hk0.le
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    nlinarith
  rw [binomCommonMultiple, Nat.cast_mul, Real.log_mul hc0.ne'
    (by exact_mod_cast (Nat.lcmUpto_pos k).ne')]
  linarith
theorem exists_binomCommonMultiple_pow_mul_binomDelta_eq (R : Type*) [Field R] [CharZero R]
    (k l m x : ℕ) :
    ∃ n : ℕ, (binomCommonMultiple x k : R) ^ m * binomDelta R k l m x = n :=
  exists_pow_mul_binomDelta_eq k l m x _ fun i hi ↦ by
    simpa [add_assoc] using add_dvd_binomCommonMultiple x k (i + 1) (by omega) (by omega)
end Matveev
end
section
open Polynomial Finset
namespace Matveev.Baker
variable {R : Type*} [Field R] [CharZero R]
noncomputable def bakerF (h a l : ℕ) : Polynomial R := taylor (a : R) (binomPoly R h ^ l)
omit [CharZero R] in
lemma eval_iterate_derivative_bakerF (h a l μ : ℕ) (x : R) :
    (derivative^[μ] (bakerF h a l : Polynomial R)).eval x =
      μ.factorial * binomDelta R h l μ (x + a) := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, bakerF,
    ← taylor_coeff, taylor_taylor, taylor_coeff, binomDelta]
omit [CharZero R] in
lemma eval_QP_bakerF (c x : R) (h a l m : ℕ) :
    (QP c (bakerF h a l) m).eval x = ∑ μ ∈ range (m + 1),
      (m.choose μ : R) * c ^ (m - μ) * (μ.factorial * binomDelta R h l μ (x + a)) := by
  rw [QP_eq_sum, eval_finsetSum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_mul, eval_C, eval_iterate_derivative_bakerF]
noncomputable def bakerCoeff (h a l m x V μ : ℕ) : ℕ :=
  m.choose μ * μ.factorial * V ^ (m - μ) * binomNat h l μ (x + a) V
theorem pow_mul_eval_QP_bakerF (c : R) (h a l m x V : ℕ) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (V : R) ^ m * (QP c (bakerF h a l) m).eval (x : R) =
      ∑ μ ∈ range (m + 1), (bakerCoeff h a l m x V μ : R) * c ^ (m - μ) := by
  rw [eval_QP_bakerF, mul_sum]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hV' : ∀ i < h, (x + a) + i + 1 ∣ V := fun i hi ↦ hV i hi
  have hnat := pow_mul_binomDelta_eq_binomNat (R := R) h l μ (x + a) V hV'
  have hpow : (V : R) ^ m = (V : R) ^ (m - μ) * (V : R) ^ μ := by
    rw [← pow_add, Nat.sub_add_cancel hμ']
  rw [bakerCoeff, hpow]
  push_cast at hnat ⊢
  rw [← hnat]
  ring
theorem bakerCoeff_le (h a l m x V μ : ℕ) (hμ : μ ≤ m) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (bakerCoeff h a l m x V μ : ℝ) ≤ m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
  have hb := binomNat_le h l μ (x + a) V fun i hi ↦ hV i hi
  have hch : ((m.choose μ * μ.factorial : ℕ) : ℝ) ≤ m.factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hμ
    have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
      calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        _ = m.factorial := h1
    exact_mod_cast h2
  have hpow : (V : ℝ) ^ (m - μ) * (V : ℝ) ^ μ = (V : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hμ]
  rw [bakerCoeff]
  push_cast at hch ⊢
  calc (m.choose μ : ℝ) * μ.factorial * (V : ℝ) ^ (m - μ) * (binomNat h l μ (x + a) V : ℝ)
      ≤ m.factorial * (V : ℝ) ^ (m - μ) * ((V : ℝ) ^ μ * 2 ^ ((x + a + h + 1) * l)) := by
        gcongr
    _ = m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
        rw [← hpow]; ring
end Matveev.Baker
end
section
open NumberField Height Real
namespace Matveev
variable {K : Type*} [Field K] [NumberField K]
theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm
theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith
theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)
theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith
end Matveev
end
section
open Height Real MvPolynomial Finset AdmissibleAbsValues NumberField
namespace Matveev
variable {ι : Type*} [Fintype ι]
def length (P : MvPolynomial ι ℤ) : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs
section Local
variable {K : Type*} [Field K]
lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n
lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))
lemma abv_monomial_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K)
    {d : ι →₀ ℕ} (hd : d ∈ P.support) :
    v (∏ i, x i ^ d i) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  calc v (x i) ^ d i ≤ max (v (x i)) 1 ^ d i :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v (x i)) 1 ^ P.degreeOf i :=
        pow_le_pow_right₀ (le_max_right _ _) (monomial_le_degreeOf i hd)
lemma abv_aeval_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ length P * ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [aeval_def, eval₂_eq', length, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul (abv_intCast_le v _) (abv_monomial_le v P x hd) (v.nonneg _)
    (Nat.cast_nonneg _)
lemma abv_aeval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, v.map_zero]
    exact zero_le_one.trans (one_le_prod_max_pow v x _)
  rw [aeval_def, eval₂_eq']
  obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty
    (fun d ↦ algebraMap ℤ K (P.coeff d) * ∏ i, x i ^ d i)
    (support_nonempty.mpr hP)
  refine hle.trans ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  calc _ ≤ 1 * ∏ i, max (v (x i)) 1 ^ P.degreeOf i :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one hv)
          (abv_monomial_le v P x hd) (v.nonneg _) zero_le_one
    _ = _ := one_mul _
end Local
section NumberField
variable {K : Type*} [Field K] [NumberField K]
lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  exact .max (by fun_prop (disch := assumption)) (by fun_prop)
theorem mulHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    mulHeight₁ (aeval x P) ≤
      max (length P : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ P.degreeOf i := by
  set L : ℝ := max (length P : ℝ) 1 with hL_def
  have hL : 1 ≤ L := le_max_right _ _
  set y := aeval x P
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ P.degreeOf i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  ·
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ L * M w.val := fun w ↦
      max_le ((abv_aeval_le w.val P x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (L * M w.val) ^ w.mult :=
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = L ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ P.degreeOf i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  ·
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ P.degreeOf i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            exact .prod hfin _
          · exact max_le (abv_aeval_le_of_isNonarchimedean (isNonarchimedean _ v.prop) P x)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ P.degreeOf i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm
theorem logHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    logHeight₁ (aeval x P) ≤
      Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i) := by
  have hlog : log (max (length P : ℝ) 1) = log (length P) := by
    rcases Nat.eq_zero_or_pos (length P) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_aeval_le P x)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h
theorem neg_le_log_norm_aeval (σ : K →+* ℂ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    -(Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i))
      ≤ log ‖σ (aeval x P)‖ := by
  have h₁ := logHeight₁_aeval_le P x
  have h₂ := neg_logHeight₁_le_log_norm σ (aeval x P)
  linarith
end NumberField
end Matveev
end
section
open Height Real Polynomial NumberField AdmissibleAbsValues
namespace Matveev
variable {K : Type*} [Field K]
structure IsSumBound (v : AbsoluteValue K ℝ) (κ : ℕ → ℝ) : Prop where
  mono : Monotone κ
  natCast_le : ∀ n : ℕ, v n ≤ κ n
  sum_le : ∀ {α : Type} (s : Finset α) (y : α → K) {B : ℝ}, 0 ≤ B →
    (∀ j ∈ s, v (y j) ≤ B) → v (∑ j ∈ s, y j) ≤ κ s.card * B
namespace IsSumBound
variable {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}
lemma nonneg (h : IsSumBound v κ) (n : ℕ) : 0 ≤ κ n := (v.nonneg _).trans (h.natCast_le n)
lemma natCast (v : AbsoluteValue K ℝ) : IsSumBound v (fun n ↦ (n : ℝ)) where
  mono := fun _ _ h ↦ Nat.cast_le.mpr h
  natCast_le := v.apply_nat_le_self
  sum_le s y B _ hy := (v.sum_le s y).trans <| by
    simpa using Finset.sum_le_card_nsmul s (fun j ↦ v (y j)) B hy
lemma one (hv : IsNonarchimedean v) : IsSumBound v (fun _ ↦ 1) where
  mono := fun _ _ _ ↦ le_rfl
  natCast_le n := IsNonarchimedean.apply_natCast_le_one hv
  sum_le s y B hB hy := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty y hs
    simpa using hle.trans (hy d hd)
end IsSumBound
section Places
variable {ι : Type*} [Fintype ι] [NumberField K]
theorem mulHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    mulHeight₁ y ≤ C ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ e i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ e i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  ·
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ C * M w.val := fun w ↦
      max_le (harch w) (one_le_mul_of_one_le_of_one_le hC (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (C * M w.val) ^ w.mult :=
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = C ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ e i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  ·
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ e i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ max_le (hnon v) (hM _)
          simp only [hM_def]
          exact .prod hfin _
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ e i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm
theorem logHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    logHeight₁ y ≤ Module.finrank ℚ K * log C + ∑ i, (e i : ℝ) * logHeight₁ (x i) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := log_le_log (by positivity) (mulHeight₁_le_of_abv_le x e hC harch hnon)
  rw [log_mul (pow_pos hC0 _).ne' (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h
end Places
namespace Baker.AlgData
variable {N : ℕ} (A : AlgData K N)
def vars : Option (Fin N) ⊕ Option (Fin N) → K
  | .inl (some r) => A.α r
  | .inl none => A.αn
  | .inr (some r) => A.β r
  | .inr none => A.β₀
def expo (L l m₀ : ℕ) (m : Fin N → ℕ) : Option (Fin N) ⊕ Option (Fin N) → ℕ
  | .inl _ => l * L
  | .inr (some r) => m r
  | .inr none => m₀
def qBound (L l m₀ : ℕ) : ℕ := 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L
variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ
lemma abv_γ_le {L : ℕ} {j : Idx N} (hj : (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) (r : Fin N) :
    v (A.γ j r) ≤ κ 2 * (κ L * max (v (A.β r)) 1) := by
  have h := hκ.sum_le Finset.univ ![(j.2.1 r : K), j.2.2 * A.β r]
    (B := κ L * max (v (A.β r)) 1) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa [Fin.sum_univ_two, γ] using h
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (j.2.1 r : K) ≤ κ L := (hκ.natCast_le _).trans (hκ.mono (hj.1 r))
      _ ≤ κ L * max (v (A.β r)) 1 := le_mul_of_one_le_right (hκ.nonneg _) (le_max_right _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, v.map_mul]
    exact mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hj.2)) (le_max_left _ _) (v.nonneg _)
      (hκ.nonneg _)
lemma abv_eval_Q_le {L l m₀ : ℕ} {j : Idx N} (hj : j.1 ≤ L ∧ j.2.2 ≤ L) :
    v ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) := by
  rw [eval_Q]
  have h := hκ.sum_le (Finset.range (m₀ + 1))
    (fun μ ↦ ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ))
    (B := κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa using h
  intro μ hμ
  rw [Finset.mem_range] at hμ
  have hN : m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) ≤
      qBound L l m₀ := by
    unfold qBound
    have h1 : m₀.choose μ ≤ 2 ^ m₀ := Nat.choose_le_two_pow m₀ μ
    have h2 : j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ m₀ := by
      calc j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ μ * L ^ (m₀ - μ) :=
            Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj.1 _))
              (Nat.pow_le_pow_left hj.2 _)
        _ = L ^ m₀ := by rw [← pow_add]; congr 1; omega
    have h3 : l ^ (j.1 - μ) ≤ (l + 1) ^ L :=
      (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos l) (by omega))
    calc m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ)
        = m₀.choose μ * (j.1.descFactorial μ * j.2.2 ^ (m₀ - μ)) * l ^ (j.1 - μ) := by ring
      _ ≤ 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L := by gcongr
  have heq : ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ) =
      ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (by positivity) (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (by omega)
omit hκ in
lemma _root_.Matveev.IsSumBound.abv_intCast_le (hκ : IsSumBound v κ) (z : ℤ) :
    v (z : K) ≤ κ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hκ.natCast_le n
omit hκ in
lemma prod_vars_expo (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i =
      (max (v A.αn) 1 ^ (l * L) * ∏ r, max (v (A.α r)) 1 ^ (l * L)) *
        (max (v A.β₀) 1 ^ m₀ * ∏ r, max (v (A.β r)) 1 ^ m r) := by
  simp [Fintype.prod_sum_type, Fintype.prod_option, vars, expo]
lemma abv_τ_le {L l m₀ : ℕ} (m : Fin N → ℕ) {j : Idx N}
    (hj : j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) :
    v (A.τ j m₀ m l) ≤ κ (m₀ + 1) * κ (qBound L l m₀) * (κ 2 * κ L) ^ (∑ r, m r) *
      ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i := by
  have hQ := abv_eval_Q_le (A := A) (l := l) (m₀ := m₀) hκ ⟨hj.1, hj.2.2⟩
  have hγ : v (∏ r, A.γ j r ^ m r) ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ ⟨hj.2.1, hj.2.2⟩ r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) := fun x e he ↦ by
    rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hj.2.1 r))
      (hpow _ _ hj.2.2) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  calc v (A.τ j m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        unfold τ
        rw [v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring
theorem abv_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ} (m : Fin N → ℕ)
    (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    v (A.ξ S p m₀ m l) ≤ κ S.card * (κ P * (κ (m₀ + 1) * κ (qBound L l m₀) *
      (κ 2 * κ L) ^ (∑ r, m r) * ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  refine hκ.sum_le S _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax _) _))) fun j hj ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp j hj))) (abv_τ_le hκ m (hS j hj))
    (v.nonneg _) (h0 _)
omit hκ
variable [NumberField K]
lemma sum_expo_logHeight₁ (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∑ i, (expo L l m₀ m i : ℝ) * logHeight₁ (A.vars i) =
      ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, vars, expo, Finset.mul_sum, mul_add]
theorem logHeight₁_ξ_le_places (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ}
    (m : Fin N → ℕ) (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    logHeight₁ (A.ξ S p m₀ m l) ≤
      Module.finrank ℚ K * log (max ((S.card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ_le (IsSumBound.natCast w.val) S p m hS hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ_le (IsSumBound.one (isNonarchimedean _ v.prop)) S p m hS hp (A := A)
end Baker.AlgData
end Matveev
end
section
open Polynomial
namespace Matveev.Baker
theorem norm_eval_Q_le (c x : ℂ) (k m : ℕ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(Q c k m).eval x‖ ≤ ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * R ^ (k - μ) := by
  rw [eval_Q]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
  gcongr
namespace Data
variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)
theorem norm_f_le (m₀ : ℕ) (m : Fin N → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.f S p m₀ m z‖ ≤ ∑ j ∈ S, ‖p j‖ *
      (∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * Real.exp (R * ‖D.W j‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [term, norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have hexp : ‖Complex.exp (z * D.W j)‖ ≤ Real.exp (R * ‖D.W j‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul]; gcongr))
  have hQ := norm_eval_Q_le (D.c j) z j.1 m₀ hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  gcongr
end Data
end Matveev.Baker
end
section
open Real
namespace Matveev.Baker
def box (N L : ℕ) : Finset (Idx N) :=
  Finset.range (L + 1) ×ˢ (Fintype.piFinset fun _ : Fin N ↦ Finset.range (L + 1)) ×ˢ
    Finset.range (L + 1)
lemma mem_box {N L : ℕ} {j : Idx N} :
    j ∈ box N L ↔ j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L := by
  simp [box]
lemma card_box (N L : ℕ) : (box N L).card = (L + 1) ^ (N + 2) := by
  simp [box, Finset.card_product, Fintype.card_piFinset]
  ring
namespace Data
variable {N : ℕ} (D : Data N) {L : ℕ} {B : ℝ}
section Bounds
variable (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B) (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B)
  {j : Idx N} (hj : j ∈ box N L)
include hB hj
omit hB in
include hβ₀ in
lemma norm_c_le : ‖D.c j‖ ≤ (L + 1) * B := by
  have h := (mem_box.mp hj).2.2
  rw [c, norm_mul, Complex.norm_natCast]
  gcongr
  · exact_mod_cast h.trans (Nat.le_succ L)
include hβ in
lemma norm_γ_le (r : Fin N) : ‖D.γ j r‖ ≤ 2 * (L + 1) * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have h1' : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have h2' : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc ‖D.γ j r‖ ≤ ‖((j.2.1 r : ℕ) : ℂ)‖ + ‖((j.2.2 : ℕ) : ℂ) * D.β r‖ := norm_add_le _ _
    _ ≤ (L + 1) + (L + 1) * B := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact hβ r
    _ ≤ 2 * (L + 1) * B := by nlinarith
include hβ hℓ in
lemma norm_P_le {T : ℕ} (m : Fin N → ℕ) (hm : ∑ r, m r ≤ T) :
    ‖D.P j m‖ ≤ (2 * (L + 1) * B ^ 2) ^ T := by
  have hbase : 1 ≤ 2 * ((L : ℝ) + 1) * B ^ 2 := by
    have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  rw [P, norm_prod]
  calc ∏ r, ‖(D.γ j r * D.ℓ r) ^ m r‖ ≤ ∏ r, (2 * (L + 1) * B ^ 2) ^ m r := by
        refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
        rw [norm_pow, norm_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B :=
              mul_le_mul (norm_γ_le D hB hβ hj r) (hℓ r) (norm_nonneg _)
                (mul_nonneg (by positivity) (by linarith))
          _ = 2 * (L + 1) * B ^ 2 := by ring
    _ = (2 * (L + 1) * B ^ 2) ^ ∑ r, m r := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hbase hm
include hβ hβ₀ hℓ in
lemma norm_W_le : ‖D.W j‖ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc := norm_c_le D hβ₀ hj
  have hsum : ‖∑ r, D.γ j r * D.ℓ r‖ ≤ N * (2 * (L + 1) * B ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.γ j r * D.ℓ r‖ ≤ ∑ _r : Fin N, 2 * (L + 1) * B ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          have := norm_γ_le D hB hβ hj r
          calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B := by gcongr; exact hℓ r
            _ = 2 * (L + 1) * B ^ 2 := by ring
      _ = N * (2 * (L + 1) * B ^ 2) := by simp
  calc ‖D.W j‖ ≤ ‖D.c j‖ + ‖∑ r, D.γ j r * D.ℓ r‖ := norm_add_le _ _
    _ ≤ (L + 1) * B + N * (2 * (L + 1) * B ^ 2) := add_le_add hc hsum
    _ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
        have h1 : B ≤ 2 * B ^ 2 := by nlinarith
        have h2 : (L + 1) * B ≤ (L + 1) * (2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
include hβ₀ in
lemma Qbar_le {T m₀ : ℕ} (hm₀ : m₀ ≤ T) {R : ℝ} (hR : 1 ≤ R) :
    ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
      (T + 1) * (2 * (L + 1) * B) ^ T * R ^ L := by
  have hj1 := (mem_box.mp hj).1
  have hc := norm_c_le D hβ₀ hj
  have hLB : 1 ≤ ((L : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith) hB
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
        (2 * (L + 1) * B) ^ T * R ^ L := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L + 1) * B) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
            exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left (hj1.trans (Nat.le_succ L)) _)
        _ ≤ ((L + 1) * B) ^ μ := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hB
    have hX : (1 : ℝ) ≤ 2 * ((L + 1) * B) := by linarith
    calc ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)
        ≤ 2 ^ m₀ * ((L + 1) * B) ^ μ * ((L + 1) * B) ^ (m₀ - μ) * R ^ L := by
          rw [Nat.cast_mul]
          gcongr
          omega
      _ = (2 * ((L + 1) * B)) ^ m₀ * R ^ L := by
          rw [mul_assoc (2 ^ m₀), ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      _ ≤ (2 * ((L + 1) * B)) ^ T * R ^ L := by
          gcongr
      _ = (2 * (L + 1) * B) ^ T * R ^ L := by ring
  calc _ ≤ ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * B) ^ T * R ^ L := Finset.sum_le_sum hterm
    _ = ((m₀ : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by simp
    _ ≤ ((T : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by
        gcongr
    _ = _ := by ring
end Bounds
theorem norm_f_box_le_exp {B P X R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx N → ℂ) (hP : 0 < P)
    (hp : ∀ j ∈ box N L, ‖p j‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 1 ≤ R) (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hRX : R ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    ‖D.f (box N L) p m₀ m z‖ ≤
      exp ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P +
        2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE0 : 0 < E := by positivity
  have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
  have hTE : (T : ℝ) + 1 ≤ E := by nlinarith
  have hRE : R ≤ E := by nlinarith
  have h2E : 2 * ((L : ℝ) + 1) * B ≤ E := by nlinarith
  have h2E' : 2 * ((L : ℝ) + 1) * B ^ 2 ≤ E := by nlinarith
  set Wb := 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 with hWb
  set Bd := P * ((T + 1) * (2 * (L + 1) * B) ^ T * R ^ L) * (2 * (L + 1) * B ^ 2) ^ T *
    exp (Wb * R) with hBd
  have hterm : ∀ j ∈ box N L, ‖p j‖ * (∑ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * exp (R * ‖D.W j‖) ≤ Bd := by
    intro j hj
    have h1 := hp j hj
    have h2 := Qbar_le D hB hβ₀ hj (T := T) (m₀ := m₀) (by omega) hR
    have h3 := norm_P_le D hB hβ hℓ hj m (T := T) (by omega)
    have h4 := norm_W_le D hB hβ hβ₀ hℓ hj
    have hQ0 : 0 ≤ ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) :=
      Finset.sum_nonneg fun μ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have hexp : exp (R * ‖D.W j‖) ≤ exp (Wb * R) := by
      rw [exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (by linarith)
    rw [hBd]
    gcongr
  calc ‖D.f (box N L) p m₀ m z‖ ≤ _ := D.norm_f_le (box N L) p m₀ m hz
    _ ≤ ∑ _j ∈ box N L, Bd := Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) ^ (N + 2) * Bd := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ E ^ (N + 2) * (P * (E * E ^ T * E ^ L) * E ^ T * exp (Wb * R)) := by
        rw [hBd]
        gcongr
    _ = E ^ (N + 3 + 2 * T + L) * P * exp (Wb * R) := by ring
    _ = _ := by
        have hpow : E ^ (N + 3 + 2 * T + L) = exp (((N + 3 + 2 * T + L : ℕ) : ℝ) * log E) := by
          rw [exp_nat_mul, exp_log hE0]
        rw [exp_add, exp_add, exp_log hP, hpow]
        push_cast
        ring_nf
end Data
end Matveev.Baker
end
section
open Height Real Polynomial NumberField Finset AdmissibleAbsValues
namespace Matveev.Baker
abbrev Idx3 (N : ℕ) := ℕ × Idx N
noncomputable def F3 (K : Type*) [Field K] {N : ℕ} (h : ℕ) (i : Idx3 N) : Polynomial K :=
  bakerF h i.1 (i.2.1 + 1)
def lam3 {N : ℕ} (i : Idx3 N) : (Fin N → ℕ) × ℕ := i.2.2
def box3 (N La L : ℕ) : Finset (Idx3 N) := range (La + 1) ×ˢ box N L
lemma mem_box3 {N La L : ℕ} {i : Idx3 N} : i ∈ box3 N La L ↔ i.1 ≤ La ∧ i.2 ∈ box N L := by
  simp [box3]
lemma card_box3 (N La L : ℕ) : (box3 N La L).card = (La + 1) * (L + 1) ^ (N + 2) := by
  rw [box3, card_product, card_range, card_box]
noncomputable def bakerQB (La L h l m₀ V : ℕ) : ℕ :=
  m₀.factorial * V ^ m₀ * 2 ^ ((l + La + h + 1) * (L + 1)) * (L + 1) ^ m₀
namespace AlgData
variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N}
  {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ
section CharZero
variable [CharZero K]
lemma abv_QP3_le {La L h l m₀ V : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV]
  have hmax : 0 ≤ max (v A.β₀) 1 := zero_le_one.trans (le_max_right _ _)
  have h := hκ.sum_le (range (m₀ + 1))
    (fun μ ↦ (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ))
    (B := κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)
    (mul_nonneg (hκ.nonneg _) (pow_nonneg hmax _)) ?_
  · simpa using h
  intro μ hμ
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hN : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤
      bakerQB La L h l m₀ V := by
    have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
        m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
      exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ' hV
    have h2 : 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) ≤ 2 ^ ((l + La + h + 1) * (L + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
    have h3 : (lam3 i).2 ^ (m₀ - μ) ≤ (L + 1) ^ m₀ :=
      (Nat.pow_le_pow_left (by simp only [lam3]; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    unfold bakerQB
    calc bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ)
        ≤ m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) * (L + 1) ^ m₀ :=
          Nat.mul_le_mul h1 h3
      _ ≤ _ := by gcongr
  have heq : (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ) =
      ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (pow_nonneg (v.nonneg _) _)
    (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _)
lemma abv_τ3_le {La L h l m₀ V : ℕ} (m : Fin N → ℕ) {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l) ≤
      κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) * (κ 2 * κ L) ^ (∑ r, m r) *
        ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x := by
  obtain ⟨-, hi2⟩ := mem_box3.mp hi
  obtain ⟨-, hlamr, hlamn⟩ := mem_box.mp hi2
  have hQ := abv_QP3_le (A := A) hκ hi hV (m₀ := m₀)
  have hj : (∀ r, ((0 : ℕ), lam3 i).2.1 r ≤ L) ∧ ((0 : ℕ), lam3 i).2.2 ≤ L := ⟨hlamr, hlamn⟩
  have hγ : v (∏ r, A.γ (0, lam3 i) r ^ m r) ≤
      ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ hj r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) :=
    fun x e he ↦ by
      rw [v.map_pow]
      exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (prod_le_prod (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hlamr r))
      (hpow _ _ hlamn) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  have hsplit : (V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l =
      ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) *
        (∏ r, A.γ (0, lam3 i) r ^ m r) *
        ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) := by
    rw [τG]; ring
  calc v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        rw [hsplit, v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
        ring
theorem abv_ξ3_le (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    v ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      κ (box3 N La L).card * (κ P * (κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) *
        (κ 2 * κ L) ^ (∑ r, m r) * ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  rw [ξG, mul_sum]
  refine hκ.sum_le _ _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (prod_nonneg fun x _ ↦ pow_nonneg (hmax _) _))) fun i hi ↦ ?_
  rw [mul_left_comm, v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp i hi)))
    (abv_τ3_le hκ m hi (hV i.1 (mem_box3.mp hi).1)) (v.nonneg _) (h0 _)
end CharZero
omit hκ
variable [NumberField K]
theorem logHeight₁_ξ3_le_places (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (m₀ + 1) *
        bakerQB La L h l m₀ V * (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ3_le (IsSumBound.natCast w.val) p m hV hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ3_le (IsSumBound.one (isNonarchimedean _ v.prop)) p m hV hp (A := A)
theorem log_norm_ξ3_ge (σ : K →+* ℂ) (p : Idx3 N → ℤ) {La L h l m₀ V : ℕ} (m : Fin N → ℕ)
    (hV1 : 1 ≤ V) :
    -(logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) + m₀ * log V) ≤
      log ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hL := neg_logHeight₁_le_log_norm σ ((V : K) ^ m₀ * ξ)
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast] at hL
  rcases eq_or_ne ‖σ ξ‖ 0 with h0 | h0
  · rw [h0, log_zero]
    have : 0 ≤ logHeight₁ ((V : K) ^ m₀ * ξ) := zero_le_logHeight₁ _
    have : 0 ≤ (m₀ : ℝ) * log V :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hV1))
    linarith
  rw [log_mul (pow_pos hV0 _).ne' h0, log_pow] at hL
  linarith
end AlgData
end Matveev.Baker
end
section
open NumberField Polynomial
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)
def scale (δ L l m₀ : ℕ) (m : Fin N → ℕ) : ℕ := δ ^ (m₀ + ∑ r, m r + (N + 1) * (l * L))
noncomputable def Qd (δ l m₀ : ℕ) (j : Idx N) : K :=
  ∑ μ ∈ Finset.range (m₀ + 1),
    ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)
noncomputable def Γd (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) : K :=
  ∏ r, (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r)) ^ m r
noncomputable def Ad (δ L l : ℕ) (j : Idx N) : K :=
  (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
    (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
lemma pow_mul_pow_eq (δ : ℕ) (x : K) {L j : ℕ} (hj : j ≤ L) (l : ℕ) :
    (δ : K) ^ (l * L) * x ^ (l * j) = ((δ ^ (l * (L - j)) : ℕ) : K) * ((δ : K) * x) ^ (l * j) := by
  rw [mul_pow, ← mul_assoc, Nat.cast_pow, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]
lemma pow_mul_eval_Q (δ l m₀ : ℕ) (j : Idx N) :
    (δ : K) ^ m₀ * (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) = A.Qd δ l m₀ j := by
  rw [eval_Q, Finset.mul_sum, Qd]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring
lemma pow_mul_prod_γ (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) :
    (δ : K) ^ (∑ r, m r) * ∏ r, A.γ j r ^ m r = A.Γd δ m j := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Γd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← mul_pow, γ]
  push_cast
  ring
lemma pow_mul_prod_α {δ L : ℕ} (l : ℕ) {j : Idx N} (hj : j ∈ box N L) :
    (δ : K) ^ ((N + 1) * (l * L)) * ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) =
      A.Ad δ L l j := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hsplit : (δ : K) ^ ((N + 1) * (l * L)) =
      (∏ _r : Fin N, (δ : K) ^ (l * L)) * (δ : K) ^ (l * L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit, Ad, ← pow_mul_pow_eq δ A.αn h2 l]
  rw [show ∀ a b c d : K, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ pow_mul_pow_eq δ (A.α r) (h1 r) l
theorem scale_mul_τ (δ : ℕ) {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) :
    (scale δ L l m₀ m : K) * A.τ j m₀ m l = A.Qd δ l m₀ j * A.Γd δ m j * A.Ad δ L l j := by
  rw [← A.pow_mul_eval_Q, ← A.pow_mul_prod_γ, ← A.pow_mul_prod_α l hj, scale, τ, Nat.cast_pow,
    pow_add, pow_add]
  ring
section Integral
variable {δ : ℕ} (hα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (hαn : IsIntegral ℤ ((δ : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
include hα hαn hβ hβ₀
theorem isIntegral_scale_mul_τ {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) : IsIntegral ℤ ((scale δ L l m₀ m : K) * A.τ j m₀ m l) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))
end Integral
section House
variable [NumberField K]
omit [NumberField K] in
lemma natCast_eq_intCast (n : ℕ) : (n : K) = ((n : ℤ) : K) := (Int.cast_natCast n).symm
lemma house_natCast (n : ℕ) : house (n : K) = n := by
  rw [natCast_eq_intCast, house_intCast]
  simp
lemma house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x := house_nat_mul x n
omit A in
lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa [house, map_prod] using Finset.norm_prod_le s (fun i ↦ canonicalEmbedding K (f i))
variable {δ : ℕ} {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
  (hα : ∀ r, house ((δ : K) * A.α r) ≤ G) (hαn : house ((δ : K) * A.αn) ≤ G)
  (hβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (hβ₀ : house ((δ : K) * A.β₀) ≤ G)
  {L : ℕ} {j : Idx N} (hj : j ∈ box N L)
include hG hj
include hδG hβ₀ in
lemma house_Qd_le (l m₀ : ℕ) :
    house (A.Qd δ l m₀ j) ≤ (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) := by
  obtain ⟨h0, -, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      house (((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ)
        : K) * ((δ : K) * A.β₀) ^ (m₀ - μ)) ≤ (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [house_natCast_mul, house_pow]
    push_cast
    have hL1 : ((j.1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h0.trans (Nat.le_succ L)
    have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((j.1 : ℕ) : ℝ) ^ μ := by
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ ≤ _ := by gcongr
    have hl : ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ L := by
      calc ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ (j.1 - μ) := by gcongr; linarith
        _ ≤ ((l : ℝ) + 1) ^ L := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
            (by omega)
    have hh := house_nonneg ((δ : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    have e1 : ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) = ((L : ℝ) + 1) ^ m₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hμ']
    have e2 : G ^ μ * G ^ (m₀ - μ) = G ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (m₀.choose μ : ℝ) * (j.1.descFactorial μ : ℝ) * (j.2.2 : ℝ) ^ (m₀ - μ) *
          (l : ℝ) ^ (j.1 - μ) * (δ : ℝ) ^ μ * house ((δ : K) * A.β₀) ^ (m₀ - μ)
        ≤ 2 ^ m₀ * ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) * ((l : ℝ) + 1) ^ L * G ^ μ *
            G ^ (m₀ - μ) := by
          gcongr
      _ = 2 ^ m₀ * (((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ)) * ((l : ℝ) + 1) ^ L *
            (G ^ μ * G ^ (m₀ - μ)) := by ring
      _ = (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
          rw [e1, e2, mul_pow, mul_pow]
          ring
  calc ∑ μ ∈ Finset.range (m₀ + 1), house _ ≤
        ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L :=
        Finset.sum_le_sum hterm
    _ = _ := by simp
include hδG hβ in
lemma house_Γd_le (m : Fin N → ℕ) :
    house (A.Γd δ m j) ≤ (2 * (L + 1) * G) ^ (∑ r, m r) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  rw [Γd, ← Finset.prod_pow_eq_pow_sum]
  refine (house_prod_le' _ _).trans (Finset.prod_le_prod (fun _ _ ↦ house_nonneg _)
    fun r _ ↦ ?_)
  rw [house_pow]
  refine pow_le_pow_left₀ (house_nonneg _) ?_ _
  have hL1 : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc house (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r))
      ≤ house ((δ * j.2.1 r : ℕ) : K) + house ((j.2.2 : K) * ((δ : K) * A.β r)) :=
        house_add_le _ _
    _ = (δ : ℝ) * j.2.1 r + j.2.2 * house ((δ : K) * A.β r) := by
        rw [house_natCast, house_natCast_mul]; push_cast; ring
    _ ≤ G * (L + 1) + (L + 1) * G := by
        have hb := hβ r
        have hh := house_nonneg ((δ : K) * A.β r)
        gcongr
    _ = 2 * (L + 1) * G := by ring
include hδG hα hαn in
lemma house_Ad_le (l : ℕ) : house (A.Ad δ L l j) ≤ G ^ ((N + 1) * (l * L)) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  have hfac : ∀ (x : K) (e : ℕ), e ≤ L → house ((δ : K) * x) ≤ G →
      house (((δ ^ (l * (L - e)) : ℕ) : K) * ((δ : K) * x) ^ (l * e)) ≤ G ^ (l * L) := by
    intro x e he hx
    rw [house_natCast_mul, house_pow]
    push_cast
    have hh := house_nonneg ((δ : K) * x)
    have hh' := pow_nonneg hh (l * e)
    calc (δ : ℝ) ^ (l * (L - e)) * house ((δ : K) * x) ^ (l * e)
        ≤ G ^ (l * (L - e)) * G ^ (l * e) := by
          gcongr
      _ = G ^ (l * L) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel he]
  rw [Ad]
  refine (house_mul_le _ _).trans ?_
  calc house (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
        house (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
      ≤ (∏ _r : Fin N, G ^ (l * L)) * G ^ (l * L) := by
        refine mul_le_mul ((house_prod_le' _ _).trans (Finset.prod_le_prod
          (fun _ _ ↦ house_nonneg _) fun r _ ↦ hfac _ _ (h1 r) (hα r))) (hfac _ _ h2 hαn)
          (house_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hG0 _)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1
        ring
include hδG hα hαn hβ hβ₀ in
theorem house_scale_mul_τ_le (l m₀ : ℕ) (m : Fin N → ℕ) :
    house ((scale δ L l m₀ m : K) * A.τ j m₀ m l) ≤
      (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) * (2 * (L + 1) * G) ^ (∑ r, m r) *
        G ^ ((N + 1) * (l * L)) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hG hδG hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd_le hG hδG hβ₀ hj l m₀) (A.house_Γd_le hG hδG hβ hj m)
    (house_nonneg _) (by positivity)
end House
end Matveev.Baker.AlgData
end
section
namespace Matveev
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf
theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n
theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h
theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)
end Matveev
end
section
open Metric Real MeromorphicOn
namespace Matveev
lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u
theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith
theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw
  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]
end Matveev
end
section
open Metric
namespace Matveev.Baker.Data
variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)
def Vanishes (R T : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T → D.f S p m₀ m r = 0
variable {D S p}
theorem Vanishes.mono {R T R' T' : ℕ} (h : D.Vanishes S p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    D.Vanishes S p R' T' :=
  fun r h1 h2 m₀ m hm ↦ h r h1 (h2.trans hR) m₀ m (hm.trans hT)
theorem norm_f_le_of_vanishes {R₀ T s : ℕ} (hvan : D.Vanishes S p R₀ T) {m₀ : ℕ}
    {m : Fin N → ℕ} (hm : s + (m₀ + ∑ i, m i) ≤ T) {ρ R M : ℝ} (hρ0 : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖D.f S p m₀ m w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (R₀ * s) := by
  classical
  let Z : Finset ℂ := (Finset.Icc 1 R₀).image (fun r : ℕ ↦ (r : ℂ))
  have hsum : ∑ _z ∈ Z, s = R₀ * s := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  rw [← hsum]
  have hdiff := D.differentiable_f S p m₀ m
  refine norm_le_of_zeros' hρ0 hρR hM (fun z _ ↦ hdiff.analyticAt z) hbound
    (by simpa using hw) Z ?_ (fun _ ↦ s) ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    refine natCast_le_analyticOrderAt_of_iteratedDeriv' hdiff fun k hk ↦ ?_
    exact D.iteratedDeriv_f_eq_zero S p (hvan r hr.1 hr.2) k m₀ m (by omega)
theorem vanishes_step {R₀ R₁ T T' s : ℕ} (hvan : D.Vanishes S p R₀ T) (hs : s + T' ≤ T)
    {ρ R M : ℝ} (hρ0 : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      D.f S p m₀ m l ≠ 0 → M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < ‖D.f S p m₀ m l‖) :
    D.Vanishes S p R₁ T' := by
  intro l hl1 hlR₁ m₀ m hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l hl1 hlR₀ m₀ m (by omega)
  by_contra hne
  have hup := norm_f_le_of_vanishes hvan (s := s) (by omega) hρ0 hR₀ρ hρR hM
    (hbound m₀ m hm) (w := l)
    (by rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ)
  exact absurd (hlower l hlR₀ hlR₁ m₀ m hm hne) (not_lt.mpr hup)
theorem vanishes_of_steps (R T : ℕ → ℕ) {J₀ : ℕ} (h0 : D.Vanishes S p (R 0) (T 0))
    (hstep : ∀ K < J₀, D.Vanishes S p (R K) (T K) → D.Vanishes S p (R (K + 1)) (T (K + 1))) :
    ∀ J ≤ J₀, D.Vanishes S p (R J) (T J) := by
  intro J
  induction J with
  | zero => exact fun _ ↦ h0
  | succ K ih => exact fun hK ↦ hstep K (by omega) (ih (by omega))
end Matveev.Baker.Data
end
section
open Height Real AdmissibleAbsValues
namespace Matveev
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * log n := by
  rw [Height.logHeight₁_eq]
  have hnonarch : ∑ᶠ v : nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (v.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one
        (isNonarchimedean _ v.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun v ↦ log⁺ (v (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun v _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [v.nonneg (n : K)]) (v.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl
theorem logHeight₁_intCast_le (z : ℤ) :
    logHeight₁ (z : K) ≤ totalWeight K * log z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using logHeight₁_natCast_le (K := K) n
  · simpa using logHeight₁_natCast_le (K := K) n
end Matveev
end
section
open Height Real Polynomial NumberField
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} (A : AlgData K N)
theorem logHeight₁_γ_le (j : Idx N) (r : Fin N) :
    logHeight₁ (A.γ j r) ≤ totalWeight K * log 2 + totalWeight K * log (j.2.1 r) +
      (totalWeight K * log j.2.2 + logHeight₁ (A.β r)) := by
  unfold γ
  refine (logHeight₁_add_le _ _).trans ?_
  gcongr
  · exact logHeight₁_natCast_le _
  · exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_natCast_le _) _)
theorem logHeight₁_τ_le (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.τ j m₀ m l) ≤ logHeight₁ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) +
      ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) +
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) +
      ((l * j.2.2 : ℕ) : ℝ) * logHeight₁ A.αn := by
  unfold τ
  have h1 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * ∏ r, A.γ j r ^ m r)
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
  have h2 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) (∏ r, A.γ j r ^ m r)
  have h3 := logHeight₁_mul_le (∏ r, A.α r ^ (l * j.2.1 r)) (A.αn ^ (l * j.2.2))
  have h4 : logHeight₁ (∏ r, A.γ j r ^ m r) ≤ ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h5 : logHeight₁ (∏ r, A.α r ^ (l * j.2.1 r)) ≤
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h6 := logHeight₁_pow A.αn (l * j.2.2)
  linarith
omit A in
theorem logHeight₁_Qsum_le (c x : K) (k m : ℕ) :
    logHeight₁ (∑ μ ∈ Finset.range (m + 1),
        ((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ)) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  gcongr with μ hμ
  calc logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ))
      ≤ logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := logHeight₁_mul_le _ _
    _ ≤ logHeight₁ ((m.choose μ * k.descFactorial μ : ℕ) : K) + logHeight₁ (c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := by gcongr; exact logHeight₁_mul_le _ _
    _ ≤ _ := by
        rw [logHeight₁_pow, logHeight₁_pow]
        gcongr
        exact logHeight₁_natCast_le _
omit A in
theorem logHeight₁_eval_Q_le (c x : K) (k m : ℕ) :
    logHeight₁ ((Q c k m).eval x) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  rw [eval_Q]
  exact logHeight₁_Qsum_le c x k m
theorem logHeight₁_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.ξ S p m₀ m l) ≤ totalWeight K * log S.card +
      ∑ j ∈ S, (totalWeight K * log (p j).natAbs + logHeight₁ (A.τ j m₀ m l)) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  gcongr with j hj
  exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_intCast_le _) _)
variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem log_norm_f_natCast_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hf : (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    ∑ r, (m r : ℝ) * log ‖ℓ r‖ - logHeight₁ (A.ξ S p m₀ m l) ≤
      log ‖(A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  rw [f_natCast hℓ hℓn hrel] at hf ⊢
  have hP : ∏ r, ℓ r ^ m r ≠ 0 := left_ne_zero_of_mul hf
  have hξ : σ (A.ξ S p m₀ m l) ≠ 0 := right_ne_zero_of_mul hf
  have hfac : ∀ r, ℓ r ^ m r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp hP r (Finset.mem_univ r)
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hξ), norm_prod,
    log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hfac r))]
  simp only [norm_pow, log_pow]
  linarith [neg_logHeight₁_le_log_norm σ (A.ξ S p m₀ m l)]
end Matveev.Baker.AlgData
end
section
open Height Real NumberField
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem log_norm_f_box_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {L T l : ℕ} {B X : ℝ} (hB : 1 ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    (P : ℕ) (hP : 1 ≤ P) (p : Idx N → ℤ) (hp : ∀ j ∈ box N L, (p j).natAbs ≤ P)
    (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hlX : (l : ℝ) + 1 ≤ X)
    {m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hf : (A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    -(2 * T * B + Module.finrank ℚ K * ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P) +
        l * L * (N + 1) * B) ≤
      log ‖(A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE1 : 1 ≤ E := by nlinarith
  have hXE : X ≤ E := by nlinarith
  have hm₀T : (m₀ : ℝ) ≤ T := by exact_mod_cast (by omega : m₀ ≤ T)
  have h1 := log_norm_f_natCast_ge hℓ hℓn hrel (box N L) p m₀ m l hf
  have h2 := A.logHeight₁_ξ_le_places (box N L) p (l := l) (m₀ := m₀) m
    (fun j hj ↦ mem_box.mp hj) hp
  have hmT : ((m₀ : ℕ) : ℝ) + ∑ r, (m r : ℝ) ≤ T := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have h3 : -(T * B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ := by
    have : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlogℓ r]) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    nlinarith
  have h4 : ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) ≤
      l * L * (N + 1) * B := by
    have hs : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    push_cast
    have : (0 : ℝ) ≤ l * L := by positivity
    nlinarith
  have h5 : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * B := by
    have hs : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ (∑ r, (m r : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hβ r) (Nat.cast_nonneg _)
    nlinarith
  have h6 : log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
      (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1) ≤ ((N : ℝ) + 3 + 2 * T + L) * log E + log P := by
    have hPE : (1 : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
      (one_le_pow₀ hE1)
    have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
    have h2LE : 2 * (L : ℝ) ≤ E := by nlinarith
    have h2LE' : 2 * (L : ℝ) ≤ E := h2LE
    have hx : ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) := by
      simp only [card_box, qBound]
      push_cast
      have e1 : ((L : ℝ) + 1) ^ (N + 2) ≤ E ^ (N + 2) := pow_le_pow_left₀ (by positivity) hLE _
      have e2 : (m₀ : ℝ) + 1 ≤ E := by linarith
      have e3 : (2 : ℝ) ^ m₀ * (L : ℝ) ^ m₀ ≤ E ^ T := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      have e4 : ((l : ℝ) + 1) ^ L ≤ E ^ L := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have e5 : (2 * (L : ℝ)) ^ (∑ r, m r) ≤ E ^ T :=
        (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      calc ((L : ℝ) + 1) ^ (N + 2) * P * (m₀ + 1) * (2 ^ m₀ * L ^ m₀ * (l + 1) ^ L) *
            (2 * L) ^ (∑ r, m r)
          ≤ E ^ (N + 2) * P * E * (E ^ T * E ^ L) * E ^ T := by gcongr
        _ = P * E ^ (N + 3 + 2 * T + L) := by ring
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    calc log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
          (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1)
        ≤ log (P * E ^ (N + 3 + 2 * T + L)) :=
          log_le_log (lt_max_of_lt_right one_pos) (max_le hx hPE)
      _ = _ := by
          rw [log_mul hP0 (pow_pos (by linarith) _).ne', log_pow]
          push_cast
          ring
  have hD : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hD
  linarith
end Matveev.Baker.AlgData
end
section
open Real Filter Height Metric
namespace Matveev.Baker
lemma lemma4_numerics {N k J : ℕ} (hk : 1 ≤ k) {x B Dd L T l P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hD : 0 ≤ Dd) (hL : L = x ^ (2 * k - 2)) (hT0 : 0 ≤ T) (hT : T ≤ x ^ (2 * k))
    (hl : l ≤ x ^ (k + J + 1)) (hP : log P ≤ x ^ (3 * k)) :
    ((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) + log P +
        2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
      (2 * T * B + Dd * (((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) +
        log P) + l * L * ((N : ℝ) + 1) * B) ≤
      ((1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
        4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B) * x ^ (3 * k + J) := by
  set e := 3 * k + J with he
  set Λ := log (4 * B ^ 2 * (2 * x ^ e)) with hΛ_def
  set A := (N : ℝ) + 3 + 2 * T + L with hA_def
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hΛ0 : 0 ≤ Λ := log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)])
  have hΛ : Λ ≤ (8 * B ^ 2 + e) * x := by
    rw [hΛ_def, show 4 * B ^ 2 * (2 * x ^ e) = (8 * B ^ 2) * x ^ e by ring,
      log_mul (by positivity) (by have := hpow1 e; positivity), log_pow]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : (e : ℝ) * log x ≤ e * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg _)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  have hA : A ≤ ((N : ℝ) + 6) * x ^ (2 * k) := by
    have h1 := hpow1 (2 * k)
    have h2 : L ≤ x ^ (2 * k) := hL ▸ hmono _ _ (by omega)
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have p1 : A * Λ ≤ ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e := by
    calc A * Λ ≤ (((N : ℝ) + 6) * x ^ (2 * k)) * ((8 * B ^ 2 + e) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p3 : (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    calc (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ (2 * k - 2) * x ^ (k + J + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * x ^ e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p4 : T ≤ x ^ e := hT.trans (hmono _ _ (by omega))
  have p5 : l * L ≤ x ^ e := by
    calc l * L ≤ x ^ (k + J + 1) * x ^ (2 * k - 2) := by
          rw [hL]; exact mul_le_mul_of_nonneg_right hl (pow_nonneg hx0 _)
      _ = x ^ (3 * k + J - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ e := hmono _ _ (by omega)
  have h1D : 0 ≤ 1 + Dd := by linarith
  calc A * Λ + log P + 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
        (2 * T * B + Dd * (A * Λ + log P) + l * L * ((N : ℝ) + 1) * B)
      = (1 + Dd) * (A * Λ) + (1 + Dd) * log P +
          2 * ((N : ℝ) + 1) * B ^ 2 * ((L + 1) * x ^ (k + J + 2)) + 2 * B * T +
          ((N : ℝ) + 1) * B * (l * L) := by ring
    _ ≤ (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e) + (1 + Dd) * x ^ e +
          2 * ((N : ℝ) + 1) * B ^ 2 * (2 * x ^ e) + 2 * B * x ^ e +
          ((N : ℝ) + 1) * B * x ^ e :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 h1D) (mul_le_mul_of_nonneg_left p2 h1D))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
          (mul_le_mul_of_nonneg_left p4 (by positivity)))
          (mul_le_mul_of_nonneg_left p5 (by positivity))
    _ = _ := by ring
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem lemma4_step (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) (J : ℕ) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J))
        (t ^ (2 * k) / 2 ^ J) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J + 1))
        (t ^ (2 * k) / 2 ^ (J + 1)) := by
  set Dd : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hDd
  set C : ℝ := (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
    4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B with hC
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (J + 2) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 4 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 * exp (2 ^ (J + 2) * C) + 1 < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
  intro p hp hvan
  have hD : 0 ≤ Dd := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx4 : 4 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by
    simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), (p j).natAbs ≤ Pn :=
    fun j hj ↦ Nat.le_floor (hp j hj)
  set e := 3 * k + J with he
  set X : ℝ := 2 * x ^ e with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hscast_le : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ x ^ (2 * k) := by
    have : t ^ (2 * k) / 2 ^ (J + 1) ≤ t ^ (2 * k) := Nat.div_le_self _ _
    have h' : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ ((t ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hx_def]; simpa using h'
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) e (by omega), hpow1 e]
  have hTX : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; linarith [hmono (2 * k) e (by omega), hpow1 e]
  have hRX : x ^ (k + J + 2) ≤ X := by
    rw [hX]; linarith [hmono (k + J + 2) e (by omega), hpow1 e]
  have hs_lower : x ^ (2 * k) / 2 ^ (J + 2) ≤ ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (J + 1)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (J + 1) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (J + 1) * (((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (J + 1) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
    rw [this]
    nlinarith
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg : 2 ^ (J + 2) * C < Lg := by
    rw [hLg_def, ← log_exp (2 ^ (J + 2) * C)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hC0 : 0 ≤ C := by positivity
  have hLg0 : 0 ≤ Lg := (by positivity : (0 : ℝ) ≤ 2 ^ (J + 2) * C).trans hLg.le
  refine Data.vanishes_step hvan (s := t ^ (2 * k) / 2 ^ (J + 1)) ?_ (ρ := x ^ (k + J + 1))
    (R := x ^ (k + J + 2))
    (M := exp ((N + 3 + 2 * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) +
      ((t ^ (2 * k - 2) : ℕ) : ℝ)) * log (4 * B ^ 2 * X) + log Pn +
        2 * (N + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + J + 2)))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  · push_cast; exact hmono _ _ (by omega)
  · push_cast; exact le_rfl
  · have h := pow_pos hx0 (k + J + 1)
    rw [show x ^ (k + J + 2) = x ^ (k + J + 1) * x from pow_succ _ _]
    nlinarith
  · refine one_le_exp (add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)]))) (log_nonneg (by
        exact_mod_cast hPn1))) (by positivity))
  · intro m₀ m hm z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (A.toData σ ℓ).norm_f_box_le_exp hB hβc hβ₀c hℓc _ hPn0
      (fun j hj ↦ by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hpP j hj) hm (hpow1 _) hLX hTX hRX hz
  · intro l hl0 hl1 m₀ m hm hf
    have hlX : (l : ℝ) + 1 ≤ X := by
      have : (l : ℝ) ≤ x ^ (k + J + 1) := by rw [hx_def]; exact_mod_cast hl1
      rw [hX]; linarith [hmono (k + J + 1) e (by omega), hpow1 e]
    have hV := log_norm_f_box_ge hℓ hℓn hrel hB hlogℓ hα hαn hβ hβ₀ Pn hPn1 p hpP hLX hTX hlX
      hm hf
    have hnum := lemma4_numerics (N := N) (J := J) hk hx1 hB hD hLcast
      (Nat.cast_nonneg _) hscast_le (l := (l : ℝ)) (by rw [hx_def]; exact_mod_cast hl1) hlogP
    have hgain : C * x ^ e < ((t ^ (k + J) * (t ^ (2 * k) / 2 ^ (J + 1)) : ℕ) : ℝ) * Lg := by
      have hxe : x ^ (k + J) * x ^ (2 * k) = x ^ e := by rw [← pow_add]; congr 1; omega
      calc C * x ^ e < x ^ e * Lg / 2 ^ (J + 2) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_left hLg (pow_pos hx0 e)
            calc C * x ^ e * 2 ^ (J + 2) = x ^ e * (2 ^ (J + 2) * C) := by ring
              _ < x ^ e * Lg := this
        _ = x ^ (k + J) * (x ^ (2 * k) / 2 ^ (J + 2)) * Lg := by rw [← hxe]; ring
        _ ≤ x ^ (k + J) * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) * Lg := by gcongr
        _ = _ := by rw [hx_def]; push_cast; ring
    have hq : 2 * x ^ (k + J + 1) / (x ^ (k + J + 2) - x ^ (k + J + 1)) = exp (-Lg) := by
      rw [exp_neg, hLg_def, exp_log (by linarith)]
      have : x ^ (k + J + 2) - x ^ (k + J + 1) = x ^ (k + J + 1) * (x - 1) := by ring
      rw [this]
      field_simp
    rw [hq, ← exp_nat_mul, ← exp_add]
    refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log (norm_pos_iff.mpr hf))
    simp only [hX, he, hDd] at hV hnum hgain ⊢
    linarith
theorem lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) →
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  have h := (eventually_all_finset (Finset.range (k ^ 2))).mpr fun J _ ↦
    lemma4_step hℓ hℓn hrel hk J hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀
  filter_upwards [h] with t ht p hp h0
  exact Data.vanishes_of_steps (fun J ↦ t ^ (k + J)) (fun J ↦ t ^ (2 * k) / 2 ^ J)
    (by simpa using h0) (fun K hK ↦ ht K (Finset.mem_range.mpr hK) p hp)
end AlgData
end Matveev.Baker
end
section
open NumberField Module Matrix Finset
namespace Matveev
variable (K : Type*) [Field K] [NumberField K]
theorem exists_abs_basis_repr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)),
      |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ C * house (x : K) := by
  classical
  have remark := NumberField.house.basis_repr_norm_le_const_mul_house K
  simp only [Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at remark
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (x : 𝓞 K) i,
      |((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℝ)| ≤
        C * house (algebraMap (𝓞 K) K x) := ⟨_, remark⟩
  refine ⟨max C 1, by positivity, fun x k => ?_⟩
  have := hC x ((NumberField.equivReindex K).symm k)
  simp only [Equiv.apply_symm_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
noncomputable def siegelConst : ℝ := Classical.choose (exists_abs_basis_repr_le K)
theorem siegelConst_pos : 0 < siegelConst K :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).1
theorem abs_basis_repr_le (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ siegelConst K * house (x : K) :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).2 x k
theorem exists_ne_zero_int_vec_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → 𝓞 K) {A : ℝ} (hA : ∀ i j, house (a i j : K) ≤ A)
    (hMN : Fintype.card α * finrank ℚ K < Fintype.card β) :
    ∃ x : β → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, (a i j : K) * x j = 0) ∧
      ∀ j, (|x j| : ℝ) ≤ ((Fintype.card β : ℝ) * max 1 (siegelConst K * A)) ^
        (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
  classical
  let b := RingOfIntegers.basis K
  have hN : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hMN
  have hcard : Fintype.card (α × Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card α * finrank ℚ K := by
    rw [Fintype.card_prod, ← finrank_eq_card_basis b, RingOfIntegers.rank]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hM | hM
  ·
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hM
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
    refine ⟨Pi.single j₀ 1, ?_, fun i => isEmptyElim i, fun j => ?_⟩
    · intro h
      have := congrFun h j₀
      simp at this
    · simp only [hM, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
  · let B : Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ := fun p j => b.repr (a p.1 j) p.2
    obtain ⟨t, ht0, htB, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B
      (by rw [hcard]; exact hMN) (by rw [hcard]; exact Nat.mul_pos hM finrank_pos)
    rw [hcard] at htn
    refine ⟨t, ht0, fun i => ?_, fun j => ?_⟩
    · have h1 : ∑ j, t j • a i j = 0 := by
        apply b.repr.injective
        ext k
        have := congrFun htB (i, k)
        simp only [mulVec, dotProduct, Pi.zero_apply, B] at this
        rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
          ← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, map_zsmul, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_comm]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hM
      obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
      have hA0 : 0 ≤ A := (house_nonneg _).trans (hA i₀ j₀)
      have hCA : 0 ≤ siegelConst K * A := mul_nonneg (siegelConst_pos K).le hA0
      letI : SeminormedAddCommGroup (Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ) := Matrix.seminormedAddCommGroup
      have hB : ‖B‖ ≤ siegelConst K * A := by
        rw [Matrix.norm_le_iff hCA]
        intro p j
        rw [Int.norm_eq_abs]
        change |((b.repr (a p.1 j) p.2 : ℤ) : ℝ)| ≤ _
        exact (abs_basis_repr_le K (a p.1 j) p.2).trans
          (mul_le_mul_of_nonneg_left (hA p.1 j) (siegelConst_pos K).le)
      have he : 0 ≤ (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
        apply div_nonneg (Nat.cast_nonneg _)
        rw [sub_nonneg]
        exact_mod_cast hMN.le
      calc (|t j| : ℝ) = ‖t j‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖t‖ := norm_le_pi_norm t j
        _ ≤ _ := htn
        _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) _ he
          gcongr
end Matveev
end
section
open NumberField Real Filter
namespace Matveev.Baker
def orders (N T : ℕ) : Finset (ℕ × (Fin N → ℕ)) :=
  (Finset.range (T + 1) ×ˢ Fintype.piFinset fun _ : Fin N ↦ Finset.range (T + 1)).filter
    fun mm ↦ mm.1 + ∑ r, mm.2 r ≤ T
lemma mem_orders {N T : ℕ} {mm : ℕ × (Fin N → ℕ)} :
    mm ∈ orders N T ↔ mm.1 + ∑ r, mm.2 r ≤ T := by
  simp only [orders, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, fun r ↦ ?_⟩, h⟩⟩
  have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (mm.2 i)) (Finset.mem_univ r)
  omega
lemma card_orders_le (N T : ℕ) : (orders N T).card ≤ (T + 1) ^ (N + 1) := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]
def rows (N R T : ℕ) : Finset (ℕ × ℕ × (Fin N → ℕ)) := Finset.Icc 1 R ×ˢ orders N T
lemma card_rows_le (N R T : ℕ) : (rows N R T).card ≤ R * (T + 1) ^ (N + 1) := by
  rw [rows, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (card_orders_le N T)
noncomputable def houseBound (N : ℕ) (G : ℝ) (L R T : ℕ) : ℝ :=
  (T + 1) * ((2 * (L + 1) * G) ^ T * (R + 1) ^ L) * (2 * (L + 1) * G) ^ T *
    G ^ ((N + 1) * (R * L))
lemma one_le_houseBound {N : ℕ} {G : ℝ} (hG : 1 ≤ G) (L R T : ℕ) : 1 ≤ houseBound N G L R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hR : (1 : ℝ) ≤ R + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  unfold houseBound
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2)
      (one_le_pow₀ hR))) (one_le_pow₀ h2)) (one_le_pow₀ hG)
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem exists_p_vanishes (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    (L R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (L + 1) ^ (N + 2)) :
    ∃ p : Idx N → ℤ, (∃ j ∈ box N L, p j ≠ 0) ∧
      (∀ j, (|p j| : ℝ) ≤ ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound N G L R T)) ∧
      (A.toData σ ℓ).Vanishes (box N L) (fun j ↦ (p j : ℂ)) R T := by
  classical
  let a : rows N R T → box N L → 𝓞 K := fun i j ↦
    ⟨(scale δ L i.1.1 i.1.2.1 i.1.2.2 : K) * A.τ j.1 i.1.2.1 i.1.2.2 i.1.1,
      A.isIntegral_scale_mul_τ iα iαn iβ iβ₀ i.1.1 i.1.2.1 i.1.2.2 j.2⟩
  have hA : ∀ i j, house (a i j : K) ≤ houseBound N G L R T := by
    rintro ⟨⟨l, m₀, m⟩, hi⟩ ⟨j, hj⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hi
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hG0 : 0 ≤ G := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
    refine (A.house_scale_mul_τ_le hG hδG gα gαn gβ gβ₀ hj l m₀ m).trans ?_
    unfold houseBound
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (2 * ((L : ℝ) + 1) * G) ^ m₀ ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e3 : ((l : ℝ) + 1) ^ L ≤ ((R : ℝ) + 1) ^ L := by
      gcongr; exact_mod_cast hl.2
    have e4 : (2 * ((L : ℝ) + 1) * G) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : G ^ ((N + 1) * (l * L)) ≤ G ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr
  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box N L) = (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box N L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box N L) := by rw [hcardβ]; exact Nat.one_le_pow _ _ (by omega)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box N L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx N → ℤ := fun j ↦ if h : j ∈ box N L then x ⟨j, h⟩ else 0
  have hpx : ∀ j : box N L, p j = x j := fun j ↦ by simp [p, j.2]
  refine ⟨p, ?_, ?_, ?_⟩
  ·
    by_contra h
    push Not at h
    exact hx0 (funext fun j ↦ by rw [← hpx j]; exact h j j.2)
  ·
    intro j
    have hbase : 1 ≤ (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤ Fintype.card (box N L) := by
        exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box N L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hj : j ∈ box N L
    · rw [hpx ⟨j, hj⟩]
      exact (hxbd ⟨j, hj⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hj, dite_false, Int.cast_zero, abs_zero]
      exact (by positivity : (0 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])) (le_max_left _ _))
  ·
    intro l hl1 hlR m₀ m hm
    have hi : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hrow := hxsol ⟨(l, m₀, m), hi⟩
    have hscale : (scale δ L l m₀ m : K) ≠ 0 := by
      rw [scale, Nat.cast_pow]; exact pow_ne_zero _ (by exact_mod_cast hδ.ne')
    have hξ : A.ξ (box N L) p m₀ m l = 0 := by
      have : (scale δ L l m₀ m : K) * A.ξ (box N L) p m₀ m l = 0 := by
        rw [← hrow, ξ, Finset.mul_sum, ← Finset.sum_coe_sort (box N L)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a, hpx j]
        change _ = ((scale δ L l m₀ m : K) * A.τ j m₀ m l) * (x j : K)
        ring
      exact (mul_eq_zero.mp this).resolve_left hscale
    rw [f_natCast hℓ hℓn hrel, hξ, map_zero, mul_zero]
end AlgData
lemma lemma2_exponent {N k : ℕ} (hk : 2 * N + 5 ≤ k) :
    k + 2 * k * (N + 1) + 1 ≤ (2 * k - 2) * (N + 2) := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith
lemma lemma2_count {N k t D : ℕ} (hk : 2 * N + 5 ≤ k) (ht : 2 ^ (N + 2) * D ≤ t) (ht1 : 1 ≤ t) :
    2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D) ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := by
  have h1 : (t ^ (2 * k) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by
    calc (t ^ (2 * k) + 1) ^ (N + 1) ≤ (2 * t ^ (2 * k)) ^ (N + 1) :=
          Nat.pow_le_pow_left (by have := Nat.one_le_pow (2 * k) t ht1; omega) _
      _ = 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by rw [mul_pow, ← pow_mul]
  set E := k + 2 * k * (N + 1)
  calc 2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D)
      ≤ 2 * (t ^ k * (2 ^ (N + 1) * t ^ (2 * k * (N + 1))) * D) := by gcongr
    _ = (2 ^ (N + 2) * D) * t ^ E := by rw [pow_add t k]; ring
    _ ≤ t * t ^ E := Nat.mul_le_mul_right _ ht
    _ = t ^ (E + 1) := by ring
    _ ≤ t ^ ((2 * k - 2) * (N + 2)) := Nat.pow_le_pow_right ht1 (lemma2_exponent hk)
    _ = (t ^ (2 * k - 2)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := Nat.pow_le_pow_left (Nat.le_succ _) _
noncomputable def lemma2Const (N k : ℕ) (G : ℝ) : ℝ :=
  ((N : ℝ) + 3) * (2 + 2 * k) + 2 * (4 * G + 2 * k) + (2 + k) + (N + 1) * G
lemma lemma2_numerics {N k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) {G : ℝ} (hG : 1 ≤ G) :
    ((N : ℝ) + 2) * log (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) +
        log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) ≤
      lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) := by
  unfold lemma2Const
  set x : ℝ := (t : ℝ) with hx_def
  have hx : 1 ≤ x := by rw [hx_def]; exact_mod_cast ht
  have hx0 : 0 ≤ x := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : ∀ (c : ℝ) (a : ℕ), 1 ≤ c → log (c * x ^ a) ≤ c + a * x := fun c a hc ↦ by
    rw [log_mul (by positivity) (by have := hpow1 a; positivity), log_pow]
    have := mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    linarith [log_le_self (by linarith : (0 : ℝ) ≤ c)]
  have hcx : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d * x ≤ (c + d) * x := fun c d hc hd ↦ by nlinarith
  have hL : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hR : ((t ^ k : ℕ) : ℝ) = x ^ k := by push_cast; rfl
  have hT : ((t ^ (2 * k) : ℕ) : ℝ) = x ^ (2 * k) := by push_cast; rfl
  have hLT : x ^ (2 * k - 2) ≤ x ^ (2 * k) := hmono _ _ (by omega)
  have hx3 : x ≤ x ^ (3 * k - 1) := by simpa using hmono 1 (3 * k - 1) (by omega)
  have a1 : log (x ^ (2 * k - 2) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k - 2) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a2 : log (x ^ (2 * k) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a3 : log (2 * (x ^ (2 * k - 2) + 1) * G) ≤ (4 * G + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : 2 * (x ^ (2 * k - 2) + 1) * G ≤
      (4 * G) * x ^ (2 * k))).trans ((hlog (4 * G) (2 * k) (by linarith)).trans ?_)
    · nlinarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by positivity) (by positivity)
  have a4 : log (x ^ k + 1) ≤ (2 + k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ k + 1 ≤ 2 * x ^ k)).trans
      ((hlog 2 k (by norm_num)).trans (hcx _ _ (by norm_num) hk0))
    linarith [hpow1 k]
  have a5 : log G ≤ G := log_le_self hG0
  have b1 : x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) ≤
      (4 * G + 2 * k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G)
        ≤ x ^ (2 * k) * ((4 * G + 2 * k) * x) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = (4 * G + 2 * k) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b2 : x ^ (2 * k - 2) * log (x ^ k + 1) ≤ (2 + k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k - 2) * log (x ^ k + 1) ≤ x ^ (2 * k - 2) * ((2 + k) * x) :=
          mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = (2 + k) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b3 : ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G ≤
      (N + 1) * G * x ^ (3 * k - 1) := by
    have : x ^ k * x ^ (2 * k - 2) ≤ x ^ (3 * k - 1) := by
      rw [← pow_add]; exact hmono _ _ (by omega)
    calc ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G
        ≤ ((N : ℝ) + 1) * x ^ (3 * k - 1) * G := by
          have := log_nonneg hG
          gcongr
      _ = _ := by ring
  have b4 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) + log (x ^ (2 * k) + 1) ≤
      ((N : ℝ) + 3) * (2 + 2 * k) * x ^ (3 * k - 1) := by
    have h1 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) ≤ ((N : ℝ) + 2) * ((2 + 2 * k) * x) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have h2 : (2 + 2 * (k : ℝ)) * x ≤ (2 + 2 * k) * x ^ (3 * k - 1) :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    nlinarith
  have hH : log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) =
      log (x ^ (2 * k) + 1) + (x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        x ^ (2 * k - 2) * log (x ^ k + 1)) + x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G := by
    have hb : 0 < 2 * (x ^ (2 * k - 2) + 1) * G := by positivity
    unfold houseBound
    rw [hL, hR, hT, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow]
    push_cast
    ring
  rw [hH, hL]
  nlinarith
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem lemma2 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) := by
  set D := Module.finrank ℚ K
  set c₀ := log (max 1 (siegelConst K)) with hc₀
  filter_upwards [eventually_ge_atTop (2 ^ (N + 2) * D), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (lemma2Const N k G + c₀)] with t h1 h2 h3
  obtain ⟨p, hp0, hpb, hpv⟩ := exists_p_vanishes hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ
    gβ₀ (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) (lemma2_count hk h1 h2)
  have hnum := lemma2_numerics (N := N) (by omega : 2 ≤ k) h2 hG
  refine ⟨p, hp0, fun j _ ↦ ?_, hpv⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (hpb j).trans ?_
  have hH1 := one_le_houseBound (N := N) hG (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))
  generalize houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) = H at hH1 hnum ⊢
  have hc₀0 : 0 ≤ c₀ := log_nonneg (le_max_left _ _)
  have hx : (1 : ℝ) ≤ t := by exact_mod_cast h2
  have hL1 : (1 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ))]
  have hmax : max 1 (siegelConst K * H) ≤ max 1 (siegelConst K) * H :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hH1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hC₂0 : 0 ≤ lemma2Const N k G := by unfold lemma2Const; positivity
  have hpow : (1 : ℝ) ≤ (t : ℝ) ^ (3 * k - 1) := one_le_pow₀ hx
  have hfinal : lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) + c₀ ≤ (t : ℝ) ^ (3 * k) := by
    have : (t : ℝ) ^ (3 * k) = (t : ℝ) * (t : ℝ) ^ (3 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    nlinarith
  push_cast at hL1 ⊢
  rw [← exp_log (by positivity : (0 : ℝ) < ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 2) *
    max 1 (siegelConst K * H))]
  refine exp_le_exp.mpr ?_
  rw [log_mul (by positivity) (by positivity), log_pow]
  have hlogmax : log (max 1 (siegelConst K * H)) ≤ c₀ + log H := by
    rw [hc₀, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) hmax
  push_cast at hnum ⊢
  linarith
theorem lemma2_lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  filter_upwards [lemma2 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hk,
    lemma4 hℓ hℓn hrel (by omega : 1 ≤ k) hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀] with t h2 h4
  obtain ⟨p, hp0, hpb, hpv⟩ := h2
  exact ⟨p, hp0, hpb, h4 p hpb hpv⟩
end AlgData
end Matveev.Baker
end
section
open NumberField Real Polynomial Finset
namespace Matveev.Baker
def V3 (l La h : ℕ) : ℕ := binomCommonMultiple l (La + h)
lemma dvd_V3 {l La h a j : ℕ} (ha : a ≤ La) (hj : j < h) : l + a + j + 1 ∣ V3 l La h := by
  have := add_dvd_binomCommonMultiple l (La + h) (a + j + 1) (by omega) (by omega)
  simpa [V3, add_assoc] using this
lemma V3_pos (l La h : ℕ) : 0 < V3 l La h := binomCommonMultiple_pos _ _
lemma V3_mono {l l' La h : ℕ} (hl : l ≤ l') : V3 l La h ≤ V3 l' La h :=
  Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
lemma bakerCoeff_mul_le_bakerQB {N La L h l m₀ V μ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hμ : μ ≤ m₀) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤ bakerQB La L h l m₀ V := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
      m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
    exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ hV
  have h2 : 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) ≤ 2 ^ ((l + La + h + 1) * (L + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : (lam3 i).2 ^ (m₀ - μ) ≤ (L + 1) ^ m₀ :=
    (Nat.pow_le_pow_left (by simp only [lam3]; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  unfold bakerQB
  calc bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ)
      ≤ m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) * (L + 1) ^ m₀ :=
        Nat.mul_le_mul h1 h3
    _ ≤ _ := by gcongr
lemma bakerQB_le_bakerQB {La L h l m₀ R T : ℕ} (hl : l ≤ R) (hm₀ : m₀ ≤ T) :
    bakerQB La L h l m₀ (V3 l La h) ≤ bakerQB La L h R T (V3 R La h) := by
  have hV := V3_mono (La := La) (h := h) hl
  have hV1 := V3_pos R La h
  unfold bakerQB
  gcongr <;> omega
namespace AlgData
variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)
noncomputable def Qd3 (δ V h l m₀ : ℕ) (i : Idx3 N) : K :=
  ∑ μ ∈ range (m₀ + 1),
    ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)
section CharZero
variable [CharZero K]
lemma pow_mul_QP3 (δ V h l m₀ : ℕ) (i : Idx3 N) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    (δ : K) ^ m₀ * ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) =
      A.Qd3 δ V h l m₀ i := by
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV, mul_sum, Qd3]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring
theorem scale3_mul_τG (δa δb V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    ((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l =
      A.Qd3 δb V h l m₀ i * A.Γd δb m (0, lam3 i) * A.Ad δa L l (0, lam3 i) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  rw [← A.pow_mul_QP3 δb V h l m₀ i hV, ← A.pow_mul_prod_γ δb m (0, lam3 i),
    ← A.pow_mul_prod_α (δ := δa) l hj, τG]
  push_cast
  rw [pow_add]
  ring
section Integral
variable {δa δb : ℕ} (hα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r))
  (hαn : IsIntegral ℤ ((δa : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
include hα hαn hβ hβ₀
theorem isIntegral_scale3_mul_τG (V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    IsIntegral ℤ (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
      A.τG (F3 K h) lam3 i m₀ m l) := by
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))
end Integral
end CharZero
section House
variable [NumberField K] {δa δb : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga)
  (hα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (hαn : house ((δa : K) * A.αn) ≤ Ga)
  (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
  (hβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (hβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
include hGb hδGb hβ₀ in
lemma house_Qd3_le {La L V h l m₀ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (A.Qd3 δb V h l m₀ i) ≤ (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) := by
  have hGb0 : 0 ≤ Gb := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ range (m₀ + 1),
      house (((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δb ^ μ : ℕ) : K) *
        ((δb : K) * A.β₀) ^ (m₀ - μ)) ≤ bakerQB La L h l m₀ V * Gb ^ m₀ := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hN := bakerCoeff_mul_le_bakerQB hi hμ' hV
    have hN' : ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : ℝ) ≤
        bakerQB La L h l m₀ V := by exact_mod_cast hN
    have hh := house_nonneg ((δb : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    rw [house_natCast_mul, house_pow]
    push_cast at hN' ⊢
    have e : Gb ^ μ * Gb ^ (m₀ - μ) = Gb ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : ℝ) * ((lam3 i).2 : ℝ) ^ (m₀ - μ) *
          (δb : ℝ) ^ μ * house ((δb : K) * A.β₀) ^ (m₀ - μ)
        ≤ (bakerQB La L h l m₀ V : ℝ) * Gb ^ μ * Gb ^ (m₀ - μ) := by gcongr
      _ = bakerQB La L h l m₀ V * Gb ^ m₀ := by rw [mul_assoc, e]
  calc ∑ μ ∈ range (m₀ + 1), _ ≤ ∑ _μ ∈ range (m₀ + 1), bakerQB La L h l m₀ V * Gb ^ m₀ :=
        sum_le_sum hterm
    _ = _ := by simp
include hGa hδGa hα hαn hGb hδGb hβ hβ₀ in
theorem house_scale3_mul_τG_le {La L V h l m₀ : ℕ} (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) ≤
      (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) * (2 * (L + 1) * Gb) ^ (∑ r, m r) *
        Ga ^ ((N + 1) * (l * L)) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hGa0 : 0 ≤ Ga := by linarith
  have hGb0 : 0 ≤ Gb := by linarith
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hGa hδGa hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd3_le hGb hδGb hβ₀ hi hV) (A.house_Γd_le hGb hδGb hβ hj m)
    (house_nonneg _) (by positivity)
end House
end AlgData
noncomputable def houseBound3 (N : ℕ) (Ga Gb : ℝ) (La L h R T : ℕ) : ℝ :=
  (T + 1) * (bakerQB La L h R T (V3 R La h) * Gb ^ T) * (2 * (L + 1) * Gb) ^ T *
    Ga ^ ((N + 1) * (R * L))
lemma one_le_houseBound3 {N : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb) (La L h R T : ℕ) :
    1 ≤ houseBound3 N Ga Gb La L h R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hQB : (1 : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  unfold houseBound3
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le hQB (one_le_pow₀ hGb)))
      (one_le_pow₀ h2)) (one_le_pow₀ hGa)
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N}
theorem exists_p_proxies_vanish {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    (La L h R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (La + 1) * (L + 1) ^ (N + 2)) :
    ∃ p : Idx3 N → ℤ, (∃ i ∈ box3 N La L, p i ≠ 0) ∧
      (∀ i, (|p i| : ℝ) ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ∧
      ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
  classical
  have hVi : ∀ (l : ℕ) (i : Idx3 N), i ∈ box3 N La L → ∀ j < h, l + i.1 + j + 1 ∣ V3 l La h :=
    fun l i hi j hj ↦ dvd_V3 (mem_box3.mp hi).1 hj
  let a : rows N R T → box3 N La L → 𝓞 K := fun row i ↦
    ⟨((δb ^ (row.1.2.1 + ∑ r, row.1.2.2 r) * δa ^ ((N + 1) * (row.1.1 * L)) *
        V3 row.1.1 La h ^ row.1.2.1 : ℕ) : K) * A.τG (F3 K h) lam3 i.1 row.1.2.1 row.1.2.2 row.1.1,
      A.isIntegral_scale3_mul_τG iα iαn iβ iβ₀ _ h _ _ _ i.2 (hVi _ _ i.2)⟩
  have hA : ∀ row i, house (a row i : K) ≤ houseBound3 N Ga Gb La L h R T := by
    rintro ⟨⟨l, m₀, m⟩, hrow⟩ ⟨i, hi⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hrow
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hGb0 : 0 ≤ Gb := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
    refine (A.house_scale3_mul_τG_le hGa hδGa gα gαn hGb hδGb gβ gβ₀ m hi (hVi l i hi)).trans ?_
    unfold houseBound3
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (bakerQB La L h l m₀ (V3 l La h) : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
      exact_mod_cast bakerQB_le_bakerQB hl.2 (by omega)
    have e3 : Gb ^ m₀ ≤ Gb ^ T := pow_le_pow_right₀ hGb (by omega)
    have e4 : (2 * ((L : ℝ) + 1) * Gb) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * Gb) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : Ga ^ ((N + 1) * (l * L)) ≤ Ga ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hGa (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr
  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box3 N La L) = (La + 1) * (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box3]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box3 N La L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx3 N → ℤ := fun i ↦ if hi : i ∈ box3 N La L then x ⟨i, hi⟩ else 0
  have hpx : ∀ i : box3 N La L, p i = x i := fun i ↦ by simp [p, i.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hx0 (funext fun i ↦ by rw [← hpx i]; exact hcon i i.2)
  · intro i
    have hbase : 1 ≤ (Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤
          Fintype.card (box3 N La L) := by exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box3 N La L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box3 N La L) : ℝ) *
          max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hi : i ∈ box3 N La L
    · rw [hpx ⟨i, hi⟩]
      exact (hxbd ⟨i, hi⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hi, dite_false, Int.cast_zero, abs_zero]
      exact zero_le_one.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg La : (0 : ℝ) ≤ La)])
          (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))) (le_max_left _ _))
  · intro l m₀ m hl1 hlR hm
    have hrow : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hsol := hxsol ⟨(l, m₀, m), hrow⟩
    have hscale :
        (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) ≠ 0 := by
      have : δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hδb.ne') (pow_ne_zero _ hδa.ne'))
          (pow_ne_zero _ (V3_pos l La h).ne')
      exact_mod_cast this
    have : (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) *
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
      rw [← hsol, ξG, mul_sum, ← sum_coe_sort (box3 N La L)]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [a, hpx i]
      change _ = (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) * (x i : K)
      ring
    exact (mul_eq_zero.mp this).resolve_left hscale
end AlgData
end Matveev.Baker
end
section
open Real Polynomial Finset
namespace Matveev.Baker
lemma map_bakerF {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (σ : K →+* L)
    (h a l : ℕ) : (bakerF h a l : Polynomial K).map σ = bakerF h a l := by
  rw [bakerF, bakerF, taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_pow,
    binomPoly, binomPoly, Polynomial.map_mul, Polynomial.map_prod]
  simp [map_natCast, map_inv₀]
lemma norm_eval_QP_bakerF_le (c z : ℂ) (h a l m : ℕ) {C R : ℝ} (hc : ‖c‖ ≤ C) (hC : 1 ≤ C)
    (hz : ‖z‖ ≤ R) :
    ‖(QP c (bakerF h a l) m).eval z‖ ≤
      (m + 1) * m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
  rw [eval_QP_bakerF]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ ∈ range (m + 1), ‖(m.choose μ : ℂ) * c ^ (m - μ) *
      (μ.factorial * binomDelta ℂ h l μ (z + a))‖ ≤
      m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
    intro μ hμ
    have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hΔ := norm_binomDelta_le h l μ (z + a)
    have hceil : ⌈‖z + a‖⌉₊ ≤ ⌈R⌉₊ + a := by
      have : ‖z + (a : ℂ)‖ ≤ R + a := (norm_add_le _ _).trans (by
        rw [Complex.norm_natCast]; linarith)
      have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
      calc ⌈‖z + a‖⌉₊ ≤ ⌈R + (a : ℝ)⌉₊ := Nat.ceil_mono this
        _ = ⌈R⌉₊ + a := Nat.ceil_add_natCast hR0 a
    have hΔ' : ‖binomDelta ℂ h l μ (z + a)‖ ≤ 2 ^ ((⌈R⌉₊ + a + h + 1) * l) :=
      hΔ.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    have hch : ((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ) ≤ m.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hμ'
      have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
        calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = m.factorial := h1
      exact_mod_cast h2
    have hcpow : ‖c‖ ^ (m - μ) ≤ C ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_pow_right₀ hC (Nat.sub_le _ _))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc ((m.choose μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * ((μ.factorial : ℕ) * ‖binomDelta ℂ h l μ (z + a)‖)
        = (((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ)) * ‖c‖ ^ (m - μ) *
            ‖binomDelta ℂ h l μ (z + a)‖ := by ring
      _ ≤ m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by gcongr
  calc ∑ μ ∈ range (m + 1), _ ≤ ∑ _μ ∈ range (m + 1),
        m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := sum_le_sum hterm
    _ = _ := by simp; ring
namespace Data
variable {N : ℕ} (D : Data N)
theorem norm_fG_box3_le {La L h : ℕ} {B P R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤ (box3 N La L).card *
      (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
  have hB0 : 0 ≤ B := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
      obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
      exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
    have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
      obtain ⟨-, -, h2⟩ := mem_box.mp hi2
      rw [c, norm_mul, Complex.norm_natCast]
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
    have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
      (le_max_right _ _) hz
    have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
        (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
      refine hQ.trans ?_
      gcongr
      · norm_num
      · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
        omega
    have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
    have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
    have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
      (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
        rw [norm_mul]
        calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
              mul_le_mul hz hW (norm_nonneg _) hR
          _ = _ := by ring))
    rw [termG, norm_mul, norm_mul, norm_mul]
    have hQnn : (0 : ℝ) ≤ (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by positivity
    have hPnn : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
    calc ‖p i‖ * (‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ * ‖D.P (0, lam3 i) m‖ *
          ‖Complex.exp (z * D.W (0, lam3 i))‖)
        ≤ P * (((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
            2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
            exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
          gcongr
          exact hp i hi
      _ = _ := by ring
  calc ∑ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖
      ≤ ∑ _i ∈ box3 N La L, P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
          exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]
theorem norm_termG_box3_le {La L h : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]
      calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
            mul_le_mul hz hW (norm_nonneg _) hR
        _ = _ := by ring))
  rw [termG, norm_mul, norm_mul]
  gcongr
theorem norm_termG_box3_le_of {La L h : ℕ} {B R Wb : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hW : ‖D.W (0, lam3 i)‖ ≤ Wb) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T * exp (R * Wb) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (R * Wb) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]; exact mul_le_mul hz hW (norm_nonneg _) hR))
  rw [termG, norm_mul, norm_mul]
  gcongr
end Data
end Matveev.Baker
end
section
open Metric Polynomial Finset
namespace Matveev
lemma polyCD (p : Polynomial ℂ) {n : WithTop ℕ∞} : ContDiff ℂ n (fun z ↦ p.eval z) :=
  Differentiable.contDiff p.differentiable
lemma iteratedDeriv_eval_sub (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative^[m] p).eval (z - a) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z ↦ p.eval (z - a)) = fun z ↦ (derivative p).eval (z - a) := by
      funext z
      have h := (p.hasDerivAt (z - a)).comp z ((hasDerivAt_id z).sub_const a)
      exact h.deriv.trans (by simp)
    rw [hd, ih, Function.iterate_succ_apply]
lemma iteratedDeriv_eval_sub_self (p : Polynomial ℂ) (a : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ p.eval (z - a)) a = m.factorial * p.coeff m := by
  rw [iteratedDeriv_eval_sub]
  simp only [sub_self]
  rw [ ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]
lemma contDiff_eval_sub (p : Polynomial ℂ) (a : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun z ↦ p.eval (z - a)) :=
  Differentiable.contDiff (p.differentiable.comp (differentiable_id.sub_const a))
noncomputable def taylorPoly (h : ℂ → ℂ) (a : ℂ) (s : ℕ) : Polynomial ℂ :=
  ∑ n ∈ range s, C (iteratedDeriv n h a / n.factorial) * X ^ n
lemma coeff_taylorPoly (h : ℂ → ℂ) (a : ℂ) {s m : ℕ} (hm : m < s) :
    (taylorPoly h a s).coeff m = iteratedDeriv m h a / m.factorial := by
  rw [taylorPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [hm]
lemma iteratedDeriv_sub_taylorPoly_eq_zero {h : ℂ → ℂ} {a : ℂ} (hh : AnalyticAt ℂ h a)
    {s m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ h z - (taylorPoly h a s).eval (z - a)) a = 0 := by
  have h1 := iteratedDeriv_eval_sub_self (taylorPoly h a s) a m
  rw [coeff_taylorPoly h a hm] at h1
  have hm0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  change iteratedDeriv m (h - fun z ↦ (taylorPoly h a s).eval (z - a)) a = 0
  rw [iteratedDeriv_sub hh.contDiffAt (contDiff_eval_sub _ a).contDiffAt, h1, mul_div_assoc',
    mul_div_cancel_left₀ _ hm0, sub_self]
lemma iteratedDeriv_mul_eq_zero {P R : ℂ → ℂ} {a : ℂ} {m : ℕ} (hP : ContDiffAt ℂ m P a)
    (hR : ContDiffAt ℂ m R a) (hz : ∀ i ≤ m, iteratedDeriv i R a = 0) :
    iteratedDeriv m (fun z ↦ P z * R z) a = 0 := by
  rw [iteratedDeriv_fun_mul hP hR]
  exact sum_eq_zero fun i _ ↦ by rw [hz (m - i) (Nat.sub_le m i), mul_zero]
lemma iteratedDeriv_sub_pow_mul_eq_zero {Q : ℂ → ℂ} {a : ℂ} {s m : ℕ} (hQ : ContDiffAt ℂ m Q a)
    (hm : m < s) : iteratedDeriv m (fun z ↦ Q z * (z - a) ^ s) a = 0 := by
  have e : (fun z : ℂ ↦ (z - a) ^ s) = fun z ↦ (X ^ s : Polynomial ℂ).eval (z - a) := by
    funext z; simp
  refine iteratedDeriv_mul_eq_zero hQ ?_ fun i hi ↦ ?_
  · rw [e]; exact (contDiff_eval_sub _ a).contDiffAt
  · simp [e, iteratedDeriv_eval_sub_self, coeff_X_pow, show i ≠ s by omega]
section Hermite
variable (f : ℂ → ℂ) (Z : Finset ℂ) (s : ℕ)
noncomputable def hermitePi (a : ℂ) : Polynomial ℂ := ∏ b ∈ Z.erase a, (X - C b) ^ s
noncomputable def hermiteG (a : ℂ) (z : ℂ) : ℂ := ((hermitePi Z s a).eval z)⁻¹
noncomputable def hermiteT (a : ℂ) : Polynomial ℂ := taylorPoly (fun z ↦ f z * hermiteG Z s a z) a s
noncomputable def hermite : Polynomial ℂ :=
  ∑ a ∈ Z, hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)
variable {Z}
def Separated (Z : Finset ℂ) : Prop := ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ ‖a - b‖
lemma eval_hermitePi_ne_zero (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : (hermitePi Z s a).eval z ≠ 0 := by
  rw [hermitePi, eval_prod, prod_ne_zero_iff]
  intro b hb
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
  rw [eval_pow, eval_sub, eval_X, eval_C]
  refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
  rw [h] at hz
  have := hsep b hbZ a ha hba
  linarith
lemma analyticAt_hermiteG (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ < 1) : AnalyticAt ℂ (hermiteG Z s a) z :=
  ((hermitePi Z s a).differentiable.analyticAt z).inv (eval_hermitePi_ne_zero s hsep ha hz)
variable {f}
theorem iteratedDeriv_sub_hermite_eq_zero (hf : Differentiable ℂ f) (hsep : Separated Z)
    {a : ℂ} (ha : a ∈ Z) {m : ℕ} (hm : m < s) :
    iteratedDeriv m (fun z ↦ f z - (hermite f Z s).eval z) a = 0 := by
  classical
  set Pa := hermitePi Z s a
  set h : ℂ → ℂ := fun z ↦ f z * hermiteG Z s a z
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  have hh : AnalyticAt ℂ h a := (hf.analyticAt a).mul hG
  have hgerm : (fun z ↦ f z - (hermite f Z s).eval z) =ᶠ[nhds a]
      fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a)) -
        ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b) := by
    have hball : ball a 1 ∈ nhds a := ball_mem_nhds a one_pos
    filter_upwards [hball] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hne := eval_hermitePi_ne_zero s hsep ha hz
    rw [hermite, eval_finsetSum, ← add_sum_erase Z _ ha]
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_C, h, hermiteG]
    rw [mul_sub, ← mul_assoc, mul_comm (Pa.eval z) (f z), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ring
  rw [hgerm.iteratedDeriv_eq]
  have hc1 : ContDiffAt ℂ m (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a :=
    ((polyCD Pa).contDiffAt).mul (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
  have hc2 : ∀ b ∈ Z.erase a, ContDiffAt ℂ m
      (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a := fun b _ ↦
    ((polyCD (hermitePi Z s b)).mul (contDiff_eval_sub _ b)).contDiffAt
  change iteratedDeriv m ((fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) -
    fun z ↦ ∑ b ∈ Z.erase a, (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) a = 0
  rw [iteratedDeriv_sub hc1 (ContDiffAt.sum hc2), iteratedDeriv_fun_sum hc2]
  have hfirst : iteratedDeriv m
      (fun z ↦ Pa.eval z * (h z - (hermiteT f Z s a).eval (z - a))) a = 0 :=
    iteratedDeriv_mul_eq_zero (polyCD Pa).contDiffAt
      (hh.contDiffAt.sub (contDiff_eval_sub _ a).contDiffAt)
      fun i hi ↦ iteratedDeriv_sub_taylorPoly_eq_zero hh (by omega)
  rw [hfirst, zero_sub, neg_eq_zero]
  refine sum_eq_zero fun b hb ↦ ?_
  obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
  have hfac : (fun z ↦ (hermitePi Z s b).eval z * (hermiteT f Z s b).eval (z - b)) =
      fun z ↦ ((∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s).eval z *
        (hermiteT f Z s b).eval (z - b)) * (z - a) ^ s := by
    funext z
    have ha' : a ∈ Z.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
    rw [hermitePi, ← mul_prod_erase _ _ ha', eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  rw [hfac]
  exact iteratedDeriv_sub_pow_mul_eq_zero
    (((polyCD (∏ c ∈ (Z.erase b).erase a, (X - C c) ^ s)).mul
      (contDiff_eval_sub _ b)).contDiffAt) hm
end Hermite
section Bounds
variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}
lemma norm_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ 2 ^ (s * (Z.card - 1)) := by
  have hb : ∀ b ∈ Z.erase a, (1 / 2 : ℝ) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have h1 := hsep a ha b hbZ (Ne.symm hba)
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hprod : ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod, ← prod_const]
    exact prod_le_prod (fun _ _ ↦ by positivity) hb
  have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card := by positivity
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (((1 / 2 : ℝ) ^ s) ^ (Z.erase a).card)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = 2 ^ (s * (Z.card - 1)) := by
        rw [card_erase_of_mem ha, ← pow_mul, one_div, inv_pow, inv_inv]
lemma norm_iteratedDeriv_hermiteG_le (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * 2 ^ (s * (Z.card - 1)) * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ norm_hermiteG_le hsep ha (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]
lemma norm_coeff_hermiteT_le (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤
      ε * 2 ^ (s * (Z.card - 1)) * 4 ^ n := by
  set Gm : ℝ := 2 ^ (s * (Z.card - 1))
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := norm_iteratedDeriv_hermiteG_le (s := s) hsep ha (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
theorem norm_hermite_le (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ} (hε : 0 ≤ ε)
    (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤ ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ (s * Z.card) := by
    intro a ha
    set Gm : ℝ := 2 ^ (s * (Z.card - 1)) with hGm
    have hcard : 1 ≤ Z.card := card_pos.mpr ⟨a, ha⟩
    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]
    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * Gm * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * Gm * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le hf hsep ha hε (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            calc _ ≤ ε * Gm * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * Gm * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * Gm * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le)
                    (mul_nonneg hε (by positivity))
        _ = s * (ε * Gm * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * Gm * (8 * R) ^ s)) := by gcongr
      _ = ε * s * ((2 * (2 * R)) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          rw [hGm, mul_pow (2 : ℝ) (2 * R)]; ring
      _ ≤ ε * s * ((8 * R) ^ (s * (Z.card - 1)) * (8 * R) ^ s) := by
          have h8 : 2 * (2 * R) ≤ 8 * R := by linarith
          have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (2 * R)) h8 (s * (Z.card - 1))
          have hs0 : 0 ≤ ε * s := mul_nonneg hε (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) _)) hs0
      _ = ε * s * (8 * R) ^ (s * Z.card) := by
          rw [← pow_add]; congr 2
          rw [← Nat.mul_succ]; congr 1; omega
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ _a ∈ Z, ε * s * (8 * R) ^ (s * Z.card) := sum_le_sum fun a ha ↦ by
        simpa [eval_mul, eval_comp] using hterm a ha
    _ = ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by simp; ring
end Bounds
theorem norm_le_of_approx_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * (s * Z.card) * (8 * R) ^ (s * Z.card)) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) + ε * (s * Z.card) * (8 * R) ^ (s * Z.card) := by
  set E := ε * (s * Z.card) * (8 * R) ^ (s * Z.card) with hE
  have hE0 : 0 ≤ E := by positivity
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le hf hsep hε hR hZR hsmall hz
  set g : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg : Differentiable ℂ g := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g) (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g w + (hermite f Z s).eval w := by simp [g]
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))
end Matveev
end
section
open Metric Polynomial Finset
namespace Matveev
variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}
noncomputable def hermiteGBound (Z : Finset ℂ) (s : ℕ) (a : ℂ) : ℝ :=
  ∏ b ∈ Z.erase a, (2 / ‖a - b‖) ^ s
lemma hermiteGBound_nonneg (Z : Finset ℂ) (s : ℕ) (a : ℂ) : 0 ≤ hermiteGBound Z s a :=
  prod_nonneg fun _ _ ↦ by positivity
lemma norm_hermiteG_le_sharp (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ hermiteGBound Z s a := by
  have hab : ∀ b ∈ Z.erase a, 1 ≤ ‖a - b‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    exact hsep a ha b hbZ (Ne.symm hba)
  have hb : ∀ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb' ↦ by
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by have := hab b hb'; positivity) ?_ _
    have h1 := hab b hb'
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hpos : 0 < ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s :=
    prod_pos fun b hb' ↦ by have := hab b hb'; positivity
  have hprod : ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod]
    exact prod_le_prod (fun b hb' ↦ by have := hab b hb'; positivity) hb
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = hermiteGBound Z s a := by
        rw [hermiteGBound, ← prod_inv_distrib]
        refine prod_congr rfl fun b _ ↦ ?_
        rw [← inv_pow, inv_div]
lemma norm_iteratedDeriv_hermiteG_le_of (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {Gm : ℝ}
    (hG : ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ Gm) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ hG z (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]
lemma norm_coeff_hermiteT_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ}
    (ha : a ∈ Z) {ε Gm : ℝ} (hε : 0 ≤ ε) (hGm : 0 ≤ Gm)
    (hGd : ∀ j, ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j)
    (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤ ε * Gm * 4 ^ n := by
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := hGd (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
theorem norm_hermite_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by
    intro a ha
    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]
    have hGd := norm_iteratedDeriv_hermiteG_le_of hsep ha (hg a ha)
    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * g a * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * g a * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le_of hf hsep ha hε (hg0 a ha) hGd (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            have hεg : 0 ≤ ε * g a := mul_nonneg hε (hg0 a ha)
            calc _ ≤ ε * g a * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * g a * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * g a * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le) hεg
        _ = s * (ε * g a * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * g a * (8 * R) ^ s)) :=
          mul_le_mul hPi ht (norm_nonneg _) (by positivity)
      _ = ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by ring
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ a ∈ Z, ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a :=
        sum_le_sum fun a ha ↦ by simpa [eval_mul, eval_comp] using hterm a ha
    _ = _ := by rw [mul_sum]
theorem norm_le_of_approx_zeros_of {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) +
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  set E := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a with hE
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (sum_nonneg hg0)
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le_of hf hsep hε hR hZR g hg0 hg hsmall hz
  set g' : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg' : Differentiable ℂ g' := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g') (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg'.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg'
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g' w + (hermite f Z s).eval w := by simp [g']
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))
end Matveev
end
section
open Metric Polynomial Finset
namespace Matveev
def natGap (r r' : ℕ) : ℕ := if r' < r then r - r' else r' - r
lemma natGap_cast (r r' : ℕ) : ‖(r : ℂ) - r'‖ = (natGap r r' : ℝ) := by
  have : (r : ℂ) - r' = (((r : ℝ) - r' : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, natGap]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)), Nat.cast_sub h.le]
  · have h' : r ≤ r' := Nat.le_of_not_lt h
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h')), Nat.cast_sub h']
    ring
lemma prod_natGap_eq {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    ∏ r' ∈ (Icc 1 R₀).erase r, natGap r r' = (r - 1).factorial * (R₀ - r).factorial := by
  have hsplit : (Icc 1 R₀).erase r = Ico 1 r ∪ Ioc r R₀ := by
    ext x; simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
  have hdisj : Disjoint (Ico 1 r) (Ioc r R₀) := by
    rw [disjoint_left]; intro x hx hx'; simp only [mem_Ico, mem_Ioc] at hx hx'; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ x ∈ Ico 1 r, natGap r x = (r - 1).factorial := by
    have e : ∏ x ∈ Ico 1 r, natGap r x = ∏ x ∈ Ico 1 r, (r - x) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ico] at hx
        simp [natGap, hx.2]
    have hrefl := prod_range_reflect (fun j ↦ j + 1) (r - 1)
    rw [prod_range_add_one_eq_factorial] at hrefl
    rw [e, prod_Ico_eq_prod_range, ← hrefl]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    omega
  have h2 : ∏ x ∈ Ioc r R₀, natGap r x = (R₀ - r).factorial := by
    have e : ∏ x ∈ Ioc r R₀, natGap r x = ∏ x ∈ Ioc r R₀, (x - r) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ioc] at hx
        simp [natGap, show ¬ x < r by omega]
    have hI : Ioc r R₀ = Ico (r + 1) (R₀ + 1) := by
      ext x; simp only [mem_Ioc, mem_Ico]; omega
    rw [e, hI, prod_Ico_eq_prod_range, show R₀ + 1 - (r + 1) = R₀ - r by omega,
      ← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun k _ ↦ ?_
    omega
  rw [h1, h2]
lemma factorial_le_two_pow_mul {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    (R₀ - 1).factorial ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ R₀ - 1 by omega)
  rw [show R₀ - 1 - (r - 1) = R₀ - r by omega] at h
  calc (R₀ - 1).factorial = (R₀ - 1).choose (r - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
        rw [← h]; ring
    _ ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
noncomputable def natPoints (R₀ : ℕ) : Finset ℂ := (Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)
lemma card_natPoints (R₀ : ℕ) : (natPoints R₀).card = R₀ := by
  rw [natPoints, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
lemma separated_natPoints' (R₀ : ℕ) : Separated (natPoints R₀) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne
lemma hermiteGBound_natPoints_le (R₀ s : ℕ) {a : ℂ} (ha : a ∈ natPoints R₀) :
    hermiteGBound (natPoints R₀) s a ≤ ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
  classical
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
  rw [mem_Icc] at hr
  have herase : (natPoints R₀).erase (r : ℂ) = ((Icc 1 R₀).erase r).image fun r : ℕ ↦ (r : ℂ) := by
    rw [natPoints, image_erase Nat.cast_injective]
  rw [hermiteGBound, herase, prod_image fun x _ y _ h ↦ Nat.cast_injective h, prod_pow]
  refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by positivity) ?_ _
  simp only [natGap_cast]
  rw [prod_div_distrib, prod_const, card_erase_of_mem (by simp; omega), Nat.card_Icc,
    Nat.add_sub_cancel, ← Nat.cast_prod, prod_natGap_eq hr.1 hr.2]
  have hfac := factorial_le_two_pow_mul hr.1 hr.2
  have hpos : (0 : ℝ) < ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by positivity
  have hfac' : ((R₀ - 1).factorial : ℝ) ≤
      2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
    exact_mod_cast hfac
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc (2 : ℝ) ^ (R₀ - 1) * ((R₀ - 1).factorial : ℝ)
      ≤ 2 ^ (R₀ - 1) * (2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ)) := by gcongr
    _ = (4 : ℝ) ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
theorem norm_le_of_approx_zeros_nat {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R₀ s : ℕ}
    (hR₀ : 1 ≤ R₀) {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ)
    (hρR : 3 * ρ < R) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m < s, ‖iteratedDeriv m f r‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
        (2 * ρ / (R - ρ)) ^ (R₀ * s) +
      ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set Z := natPoints R₀
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  have hsm : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε := fun a ha m hm ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    exact hsmall r hr.1 hr.2 m hm
  have h := norm_le_of_approx_zeros_of hf (separated_natPoints' R₀) hε hρ hρR hR hM hZ
    (hermiteGBound Z s) (fun a _ ↦ hermiteGBound_nonneg Z s a)
    (fun a ha z hz ↦ norm_hermiteG_le_sharp (separated_natPoints' R₀) ha hz) hsm hbound hw
  rw [card_natPoints] at h
  set E₁ := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ∑ a ∈ Z, hermiteGBound Z s a
  set E₂ := ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  have hfact : (0 : ℝ) < ((R₀ - 1).factorial : ℝ) ^ s := by positivity
  have hsum : ∑ a ∈ Z, hermiteGBound Z s a ≤
      R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
    calc ∑ a ∈ Z, hermiteGBound Z s a ≤ ∑ _a ∈ Z, ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s :=
          sum_le_sum fun a ha ↦ hermiteGBound_natPoints_le R₀ s ha
      _ = _ := by rw [sum_const, card_natPoints, nsmul_eq_mul]
  have hE : E₁ ≤ E₂ := by
    have hpre : 0 ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) := by positivity
    calc E₁ ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) *
          (R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s) :=
          mul_le_mul_of_nonneg_left hsum hpre
      _ = E₂ := by
          have e1 : (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ((4 : ℝ) ^ (R₀ - 1)) ^ s =
              (8 * R) ^ (s * R₀) := by
            obtain ⟨n, hn⟩ : ∃ n, R₀ = n + 1 := ⟨R₀ - 1, by omega⟩
            rw [hn, Nat.add_sub_cancel, ← pow_mul, mul_comm n s, mul_assoc, ← mul_pow,
              show (2 * R * 4 : ℝ) = 8 * R by ring, ← pow_add, Nat.mul_succ, add_comm]
          rw [div_pow,
            show E₂ = ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s from rfl,
            ← e1]
          field_simp
  have hq : 0 ≤ (2 * ρ / (R - ρ)) ^ (R₀ * s) := pow_nonneg (div_nonneg (by linarith)
    (by linarith)) _
  calc ‖f w‖ ≤ (M + E₁) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₁ := h
    _ ≤ (M + E₂) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₂ := by gcongr
end Matveev
end
section
open Metric Finset
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)
def ProxVanish (La L h : ℕ) (p : Idx3 N → ℤ) (R T : ℕ) : Prop :=
  ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
    A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0
variable {A}
lemma ProxVanish.mono {La L h : ℕ} {p : Idx3 N → ℤ} {R T R' T' : ℕ}
    (hv : A.ProxVanish La L h p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    A.ProxVanish La L h p R' T' :=
  fun l m₀ m h1 h2 hm ↦ hv l m₀ m h1 (h2.trans hR) (hm.trans hT)
lemma separated_natPoints (R₀ : ℕ) :
    Matveev.Separated ((Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne
variable {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
theorem proxVanish_step {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      (M + ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) +
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s + ε <
        ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖) :
    A.ProxVanish La L h p R₁ T' := by
  classical
  intro l m₀ m hl1 hlR₁ hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l m₀ m hl1 hlR₀ (by omega)
  by_contra hne
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3
  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r (by omega) m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ k < s,
      ‖iteratedDeriv k (f m₀ m) r‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro r hr1 hrR k hk
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr1 hrR) k m₀ m (by omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  have hlρ : ‖(l : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ
  have hfl := norm_le_of_approx_zeros_nat ((A.toData σ ℓ).differentiable_fG _ _ _ _ m₀ m)
    (s := s) hR₀ (mul_nonneg (by positivity) hε) hρ hR₀ρ hρR hR1 hM hsmall (hbound m₀ m hm) hlρ
  have herrl := herr l hlR₁ m₀ m (by omega)
  have hlow := hlower l hlR₀ hlR₁ m₀ m hm hne
  have htri : ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      ‖f m₀ m l‖ + ε := by
    rw [← norm_mul]
    have := norm_sub_norm_le ((∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l))
      (f m₀ m l)
    rw [norm_sub_rev] at this
    linarith
  linarith
lemma F3_map [CharZero K] (σ : K →+* ℂ) (h : ℕ) :
    (fun i : Idx3 N ↦ (F3 K h i).map σ) = F3 ℂ h := by
  funext i
  exact map_bakerF σ h i.1 (i.2.1 + 1)
theorem norm_fG_box3_sub_proxy_le [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {B P δ' : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (p : Idx3 N → ℤ)
    (hp : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (l : ℕ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hsmall : (l : ℝ) * L * δ' ≤ 1) {Wb : ℝ}
    (hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      (box3 N La L).card * (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        Real.exp (l * Wb)) * (2 * Real.exp 1 * (l * L * δ'))) := by
  set Λ' := (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn
  set St : ℝ := (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
    2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
    Real.exp (l * Wb) with hSt
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hz : ∀ i ∈ box3 N La L, ‖(l : ℂ) * (lam3 i).2 * Λ'‖ ≤ l * L * δ' := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, -, hlamn⟩ := mem_box.mp hi2
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
    · exact_mod_cast hlamn
  have herr := norm_fG_natCast_sub_le (box3 N La L) p (F3 K h) lam3 hℓ hℓn m₀ m l
    (fun i hi ↦ (hz i hi).trans hsmall)
  rw [F3_map σ h] at herr
  refine herr.trans ?_
  have hterm : ∀ i ∈ box3 N La L,
      ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
      (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖) ≤ P * St * (2 * Real.exp 1 * (l * L * δ')) := by
    intro i hi
    have hT := termG_natCast_eq (F3 K h) lam3 hℓ hℓn i m₀ m l
    rw [F3_map σ h] at hT
    have hX : (∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l) =
        (A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l *
          Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ')) := by
      rw [hT, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hsize := (A.toData σ ℓ).norm_termG_box3_le_of (h := h) hB hβc hβ₀c hℓc hm
      (Nat.cast_nonneg l) (z := (l : ℂ)) (by rw [Complex.norm_natCast]) hi (hW i hi)
    have hexp : ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖ ≤ Real.exp 1 :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
        rw [norm_neg]; exact (hz i hi).trans hsmall))
    have hpi : ‖(p i : ℂ)‖ ≤ P := by
      rw [Complex.norm_intCast]
      have := hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    rw [hX, norm_mul]
    have hzi := hz i hi
    have hP0 : 0 ≤ P := (norm_nonneg _).trans hpi
    have hSt0 : 0 ≤ St := by positivity
    have hPS : 0 ≤ P * (St * Real.exp 1) := mul_nonneg hP0 (mul_nonneg hSt0 (Real.exp_pos 1).le)
    calc ‖(p i : ℂ)‖ * (‖(A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l‖ *
          ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖) * (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
        ≤ P * (St * Real.exp 1) * (2 * (l * L * δ')) := by gcongr
      _ = P * St * (2 * Real.exp 1 * (l * L * δ')) := by ring
  calc ∑ i ∈ box3 N La L, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
      ≤ ∑ _i ∈ box3 N La L, P * St * (2 * Real.exp 1 * (l * L * δ')) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]
end Matveev.Baker.AlgData
end
section
open Polynomial Finset
namespace Matveev.Baker
noncomputable def ξFrac {N : ℕ} {K' : Type*} [Field K'] (S : Finset (Idx3 N)) (p : Idx3 N → ℤ)
    (h k l : ℕ) (ω : Fin N → K') (ωn : K') : K' :=
  ∑ i ∈ S, (p i : K') * (F3 K' h i).eval ((l : K') / k) *
    ((∏ r, ω r ^ (l * (lam3 i).1 r)) * ωn ^ (l * (lam3 i).2))
lemma map_ξFrac {N : ℕ} {K' : Type*} [Field K'] [CharZero K'] (τ : K' →+* ℂ)
    (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) (ω : Fin N → K') (ωn : K') :
    τ (ξFrac S p h k l ω ωn) = ξFrac S p h k l (fun r ↦ τ (ω r)) (τ ωn) := by
  unfold ξFrac
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hF : τ ((F3 K' h i).eval ((l : K') / k)) = (F3 ℂ h i).eval ((l : ℂ) / k) := by
    rw [← eval₂_hom, ← eval_map, F3, F3, map_bakerF, map_div₀, map_natCast, map_natCast]
  simp only [map_mul, map_intCast, map_prod, map_pow, hF]
namespace AlgData
variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
  {ℓn : ℂ}
lemma exp_frac_mul_W (lam' : (Fin N → ℕ) × ℕ) (k l : ℕ) :
    Complex.exp ((l : ℂ) / k * (A.toData σ ℓ).W (0, lam')) =
      ((∏ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r)) * Complex.exp (ℓn / k) ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) / k * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen]
  have hα : ∀ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r) =
      Complex.exp ((l : ℂ) / k * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp (ℓn / k) ^ (l * lam'.2) = Complex.exp ((l : ℂ) / k * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring
theorem fG_frac_eq (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) =
      ξFrac S p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) +
        ∑ i ∈ S, (p i : ℂ) * (F3 ℂ h i).eval ((l : ℂ) / k) *
          ((∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
            Complex.exp (ℓn / k) ^ (l * (lam3 i).2)) *
          (Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) -
            1) := by
  rw [Data.fG, ξFrac, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Data.termG, exp_frac_mul_W (ℓn := ℓn)]
  simp only [QP, Data.P, Pi.zero_apply, pow_zero, prod_const_one, mul_one]
  ring
theorem norm_fG_frac_sub_le {La L h k l : ℕ} (p : Idx3 N → ℤ) {P Bℓ δ' : ℝ}
    (hp : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ P) (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ')
    (hsmall : (l : ℝ) / k * L * δ' ≤ 1) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) -
        ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ ≤
      (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
        Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ'))) := by
  rw [fG_frac_eq (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hi0, hlr, hln⟩ := mem_box.mp hi2
  have hx0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hxn : ‖(l : ℂ) / k‖ = (l : ℝ) / k := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  have hF : ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ ≤ 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) := by
    have := norm_eval_QP_bakerF_le 0 ((l : ℂ) / k) h i.1 (i.2.1 + 1) 0 (C := 1) (R := (l : ℝ) / k)
      (norm_zero.trans_le zero_le_one) le_rfl hxn.le
    simp only [QP, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, zero_add,
      one_mul] at this
    refine this.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hW : ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
      Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ ≤ Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) := by
    have e : (∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
        Complex.exp (ℓn / k) ^ (l * (lam3 i).2) =
        Complex.exp ((l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn)) := by
      have ex : (l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn) =
          ∑ r, ((l * (lam3 i).1 r : ℕ) : ℂ) * (ℓ r / k) +
            ((l * (lam3 i).2 : ℕ) : ℂ) * (ℓn / k) := by
        push_cast
        rw [mul_add, Finset.mul_sum]
        congr 1
        · exact sum_congr rfl fun r _ ↦ by ring
        · ring
      rw [ex, Complex.exp_add, Complex.exp_sum]
      simp only [Complex.exp_nat_mul]
    rw [e]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, hxn]
    refine mul_le_mul_of_nonneg_left ?_ hx0
    have hs : ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖((lam3 i).1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
            refine sum_le_sum fun r _ ↦ ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul (by exact_mod_cast hlr r) (hℓB r) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖((lam3 i).2 : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hln) hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    calc ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r + ((lam3 i).2 : ℂ) * ℓn‖
        ≤ N * (L * Bℓ) + L * Bℓ := (norm_add_le _ _).trans (add_le_add hs hn)
      _ = (N + 1) * L * Bℓ := by ring
  have hz : ‖(l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤
      (l : ℝ) / k * L * δ' := by
    rw [norm_mul, norm_mul, hxn, Complex.norm_natCast]
    gcongr
    exact_mod_cast hln
  have hexp := Complex.norm_exp_sub_one_le (hz.trans hsmall)
  rw [norm_mul, norm_mul, norm_mul]
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
  calc ‖(p i : ℂ)‖ * ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ *
        ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
          Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ *
        ‖Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1‖
      ≤ P * 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
          Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) * (2 * ((l : ℝ) / k * L * δ')) := by
        gcongr
        · exact hp i hi
        · exact hexp.trans (by gcongr)
    _ = _ := by ring
end AlgData
end Matveev.Baker
end
section
open Finset Polynomial
namespace Matveev
theorem dvd_prod_arith {Q k h : ℕ} (l c : ℕ) (hQ : Q ∣ h.factorial) (hQk : Nat.Coprime k Q) :
    Q ∣ ∏ i ∈ range h, (l + (c + i) * k) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero h (Nat.eq_zero_of_zero_dvd hQ)
  obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_of_coprime l hQk hQ0
  have e1 : (∏ i ∈ range h, (l + (c + i) * k)) % Q =
      (∏ i ∈ range h, (k * y + (c + i) * k)) % Q := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun i ↦ k * y + (c + i) * k)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.add_mod, ← hy, ← Nat.add_mod]
  have e2 : ∏ i ∈ range h, (k * y + (c + i) * k) = k ^ h * (y + c).ascFactorial h := by
    calc ∏ i ∈ range h, (k * y + (c + i) * k) = ∏ i ∈ range h, (k * (y + c + i)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
      _ = k ^ h * ∏ i ∈ range h, (y + c + i) := by rw [prod_mul_distrib, prod_const, card_range]
      _ = _ := by rw [Nat.ascFactorial_eq_prod_range]
  have hdvd : Q ∣ k ^ h * (y + c).ascFactorial h :=
    hQ.trans ((Nat.factorial_dvd_ascFactorial _ _).trans (dvd_mul_left _ _))
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
  rw [e1, e2, hdvd]
def twoFact (h : ℕ) : ℕ := 2 ^ (h.factorial.factorization 2)
def oddFact (h : ℕ) : ℕ := h.factorial / 2 ^ (h.factorial.factorization 2)
lemma twoFact_mul_oddFact (h : ℕ) : twoFact h * oddFact h = h.factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ _
lemma oddFact_pos (h : ℕ) : 0 < oddFact h :=
  Nat.pos_of_ne_zero fun h0 ↦ Nat.factorial_ne_zero h (by
    rw [← twoFact_mul_oddFact, h0, mul_zero])
lemma twoFact_pos (h : ℕ) : 0 < twoFact h := Nat.two_pow_pos _
lemma twoFact_le (h : ℕ) : twoFact h ≤ 2 ^ h :=
  Nat.pow_le_pow_right two_pos (by
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two h)
theorem oddFact_dvd_prod (e l c h : ℕ) :
    oddFact h ∣ ∏ i ∈ range h, (l + (c + i) * 2 ^ e) := by
  refine dvd_prod_arith l c (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)) ?_
  exact ((Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero h)).pow_left e)
def binomNum (e l a h : ℕ) : ℕ :=
  (∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e)) / oddFact h
theorem cleared_binomPoly {R : Type*} [Field R] [CharZero R] (e l a h : ℕ) :
    ((2 : R) ^ e) ^ h * twoFact h * (binomPoly R h).eval ((l : R) / 2 ^ e + a) =
      binomNum e l a h := by
  have hk0 : (2 : R) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hQ0 : (oddFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (oddFact_pos h).ne'
  have hT0 : (twoFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (twoFact_pos h).ne'
  have hfac : (h.factorial : R) = twoFact h * oddFact h := by
    rw [← Nat.cast_mul, twoFact_mul_oddFact]
  have hprod : ((∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e) : ℕ) : R) =
      ((2 : R) ^ e) ^ h * ∏ i ∈ range h, ((l : R) / 2 ^ e + a + ((i : R) + 1)) := by
    push_cast
    calc ∏ i ∈ range h, ((l : R) + (a + 1 + i) * 2 ^ e)
        = ∏ i ∈ range h, ((2 : R) ^ e * ((l : R) / 2 ^ e + a + ((i : R) + 1))) :=
          Finset.prod_congr rfl fun i _ ↦ by field_simp; ring
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  rw [binomNum, Nat.cast_div (oddFact_dvd_prod e l (a + 1) h) hQ0, hprod, binomPoly, eval_mul,
    eval_C, eval_prod, hfac]
  simp only [eval_add, eval_X, eval_C]
  field_simp
theorem binomNum_le (e l a h : ℕ) :
    (binomNum e l a h : ℝ) ≤
      ((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + a⌉₊ + h + 1) := by
  have hC := cleared_binomPoly (R := ℂ) e l a h
  have hz : ‖((l : ℂ) / 2 ^ e + a)‖ = (l : ℝ) / 2 ^ e + a := by
    rw [show ((l : ℂ) / 2 ^ e + a) = (((l : ℝ) / 2 ^ e + a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by positivity)
  have hΔ := norm_binomDelta_le h 1 0 ((l : ℂ) / 2 ^ e + a)
  rw [binomDelta, hasseDeriv_zero, LinearMap.id_apply, pow_one, hz, mul_one] at hΔ
  have hn : (binomNum e l a h : ℝ) = ‖((binomNum e l a h : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
  rw [hn, ← hC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_two]
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  gcongr
end Matveev
end
section
open NumberField IntermediateField Module Polynomial
open scoped IntermediateField
namespace Matveev
theorem one_le_norm_mul_house_pow {F : Type*} [Field F] [NumberField F] (τ : F →+* ℂ) {x : F}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    1 ≤ ‖τ x‖ * house x ^ (finrank ℚ F - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow x τ)
  set y : 𝓞 F := ⟨x, hx⟩
  have hy : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hc : ((Algebra.norm ℚ x : ℚ) : ℝ) = ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    rw [show Algebra.norm ℚ x = Algebra.norm ℚ (y : F) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, hc, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)
lemma house_le_of {F : Type*} [Field F] [NumberField F] {x : F} {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ τ : F →+* ℂ, ‖τ x‖ ≤ G) : house x ≤ G := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ ↦ ‖φ x‖₊) ≤ G.toNNReal :=
    Finset.sup'_le _ _ fun τ _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hG]
      exact h τ
  exact (NNReal.coe_le_coe.mpr this).trans_eq (Real.coe_toNNReal _ hG)
theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField ℚ ℂ) {b : ℕ} (hE : ∀ i, finrank ℚ (E i) ≤ b) :
    finrank ℚ ((s.sup E : IntermediateField ℚ ℂ)) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (hE i) ih)
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {r : ℕ} (ω : Fin r → ℂ)
noncomputable def supRoots : IntermediateField ℚ ℂ :=
  (Finset.univ : Finset (Fin r)).sup fun i ↦ ℚ⟮ω i⟯
noncomputable def rootField : IntermediateField ℚ ℂ :=
  σ.toRatAlgHom.fieldRange ⊔ supRoots ω
lemma mem_rootField_σ (x : K) : σ x ∈ rootField σ ω :=
  (le_sup_left : σ.toRatAlgHom.fieldRange ≤ rootField σ ω) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
lemma mem_rootField_ω (i : Fin r) : ω i ∈ rootField σ ω :=
  (le_sup_right : supRoots ω ≤ rootField σ ω)
    ((Finset.le_sup (f := fun i ↦ (ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) (Finset.mem_univ i) :
      ℚ⟮ω i⟯ ≤ supRoots ω) (mem_adjoin_simple_self ℚ (ω i)))
noncomputable def rootFieldι : K →+* rootField σ ω :=
  σ.codRestrict (rootField σ ω) (mem_rootField_σ σ ω)
@[simp] lemma rootFieldι_coe (x : K) : ((rootFieldι σ ω x : rootField σ ω) : ℂ) = σ x := rfl
noncomputable def rootFieldω (i : Fin r) : rootField σ ω := ⟨ω i, mem_rootField_ω σ ω i⟩
variable {k : ℕ} (hk : 0 < k) {α : Fin r → K} (hω : ∀ i, ω i ^ k = σ (α i))
include hk hω
lemma isIntegral_ω (i : Fin r) : IsIntegral ℚ (ω i) := by
  refine IsIntegral.of_pow hk ?_
  rw [hω i]
  exact (Algebra.IsIntegral.isIntegral (R := ℚ) (α i)).map σ.toRatAlgHom
lemma finrank_adjoin_ω_le (i : Fin r) : finrank ℚ ℚ⟮ω i⟯ ≤ k * finrank ℚ K := by
  have hint := isIntegral_ω σ ω hk hω i
  rw [adjoin.finrank hint]
  set P := minpoly ℚ (α i)
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (α i))
  have hXk : (X ^ k : ℚ[X]).Monic := monic_X_pow k
  have hQ : (P.comp (X ^ k)).Monic :=
    hP.comp hXk (by rw [natDegree_X_pow]; exact hk.ne')
  have hroot : aeval (ω i) (P.comp (X ^ k)) = 0 := by
    rw [aeval_comp, map_pow, aeval_X, hω i]
    change aeval (σ.toRatAlgHom (α i)) P = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg := minpoly.degree_le_of_ne_zero ℚ (ω i) hQ.ne_zero hroot
  have hnat := natDegree_le_natDegree hdeg
  rw [natDegree_comp, natDegree_X_pow] at hnat
  have hPD : P.natDegree ≤ finrank ℚ K := minpoly.natDegree_le (α i)
  calc (minpoly ℚ (ω i)).natDegree ≤ P.natDegree * k := hnat
    _ ≤ finrank ℚ K * k := Nat.mul_le_mul_right k hPD
    _ = k * finrank ℚ K := mul_comm _ _
theorem finrank_rootField_le : finrank ℚ (rootField σ ω) ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by
  classical
  have h1 : finrank ℚ σ.toRatAlgHom.fieldRange = finrank ℚ K :=
    (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have h2 := finrank_finset_sup_le Finset.univ (fun i ↦ ℚ⟮ω i⟯) (finrank_adjoin_ω_le σ ω hk hω)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  change finrank ℚ (supRoots ω) ≤ _ at h2
  calc finrank ℚ (rootField σ ω) ≤ _ := finrank_sup_le _ _
    _ ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by rw [h1]; exact Nat.mul_le_mul_left _ h2
lemma finiteDimensional_rootField : FiniteDimensional ℚ (rootField σ ω) := by
  classical
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv
  have : ∀ i, FiniteDimensional ℚ ℚ⟮ω i⟯ := fun i ↦ adjoin.finiteDimensional
    (isIntegral_ω σ ω hk hω i)
  have : FiniteDimensional ℚ (supRoots ω) := by
    have : ∀ s : Finset (Fin r),
        FiniteDimensional ℚ ((s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        infer_instance
      | insert i s hi ih =>
        rw [Finset.sup_insert]
        infer_instance
    exact this _
  unfold rootField
  infer_instance
lemma numberField_rootField : NumberField (rootField σ ω) where
  to_finiteDimensional := finiteDimensional_rootField σ ω hk hω
omit hk in
lemma rootFieldω_pow (i : Fin r) : rootFieldω σ ω i ^ k = rootFieldι σ ω (α i) := by
  apply Subtype.ext
  change ω i ^ k = σ (α i)
  exact hω i
lemma isIntegral_δω {δ : ℕ} {i : Fin r} (hδα : IsIntegral ℤ ((δ : K) * α i)) :
    IsIntegral ℤ ((δ : rootField σ ω) * rootFieldω σ ω i) := by
  refine IsIntegral.of_pow hk ?_
  have e : ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : rootField σ ω) ^ (k - 1) * rootFieldι σ ω ((δ : K) * α i) := by
    rw [mul_pow, rootFieldω_pow σ ω hω, map_mul, map_natCast, ← mul_assoc, ← pow_succ]
    congr 2; omega
  rw [e]
  exact (isIntegral_algebraMap.pow _).mul (hδα.map (rootFieldι σ ω).toIntAlgHom)
variable [NumberField (rootField σ ω)]
omit hk hω in
lemma house_ι_le (β : K) : house (rootFieldι σ ω β) ≤ house β :=
  house_le_of (house_nonneg β) fun τ ↦ norm_embedding_le_house β (τ.comp (rootFieldι σ ω))
lemma house_δω_le {δ : ℕ} {G : ℝ} {i : Fin r} (hδG : (δ : ℝ) ≤ G)
    (hG : house ((δ : K) * α i) ≤ G) :
    house ((δ : rootField σ ω) * rootFieldω σ ω i) ≤ G := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  refine house_le_of hG0 fun τ ↦ ?_
  have e : τ ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : ℂ) ^ (k - 1) * (τ.comp (rootFieldι σ ω)) ((δ : K) * α i) := by
    rw [← map_pow, mul_pow, rootFieldω_pow σ ω hω, RingHom.comp_apply]
    simp only [map_mul, map_pow, map_natCast]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hb : ‖τ ((δ : rootField σ ω) * rootFieldω σ ω i)‖ ^ k ≤ G ^ k := by
    rw [← norm_pow, e, norm_mul, norm_pow, Complex.norm_natCast]
    calc (δ : ℝ) ^ (k - 1) * ‖(τ.comp (rootFieldι σ ω)) ((δ : K) * α i)‖
        ≤ G ^ (k - 1) * G := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG _)
          ((norm_embedding_le_house _ _).trans hG) (norm_nonneg _) (pow_nonneg hG0 _)
      _ = G ^ k := by rw [← pow_succ]; congr 1; omega
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hG0 hk.ne').mp hb
end Matveev
end
section
open Polynomial Finset NumberField
namespace Matveev.Baker
noncomputable def fracRoots {N : ℕ} (ℓ : Fin N → ℂ) (ℓn : ℂ) (k : ℕ) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))
def fracScale (N e h L l δ : ℕ) : ℕ := ((2 ^ e) ^ h * twoFact h) ^ (L + 1) * δ ^ ((N + 1) * (l * L))
noncomputable def fracA (e h l La L : ℕ) : ℝ :=
  (((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)) ^ (L + 1)
noncomputable def fracHouse (N e h l La L P : ℕ) (G : ℝ) : ℝ :=
  (box3 N La L).card * (P * (fracA e h l La L * G ^ ((N + 1) * (l * L))))
lemma one_le_fracA (e h l La L : ℕ) : 1 ≤ fracA e h l La L :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num)))
lemma cleared_F3 {R : Type*} [Field R] [CharZero R] {N : ℕ} (e h l L : ℕ) (i : Idx3 N)
    (hi : i.2.1 ≤ L) :
    (((2 : R) ^ e) ^ h * twoFact h) ^ (L + 1) * (F3 R h i).eval ((l : R) / 2 ^ e) =
      ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : R) := by
  have hC := cleared_binomPoly (R := R) e l i.1 h
  rw [F3, bakerF, taylor_eval, eval_pow, show L + 1 = (L - i.2.1) + (i.2.1 + 1) by omega,
    pow_add, mul_assoc, ← mul_pow, hC]
  push_cast
  ring
lemma cleared_F3_le {N : ℕ} (e h l La L : ℕ) (i : Idx3 N) (hi1 : i.1 ≤ La) (hi : i.2.1 ≤ L) :
    ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : ℝ) ≤
      fracA e h l La L := by
  set c : ℝ := ((2 : ℝ) ^ e) ^ h * 2 ^ h
  set G : ℝ := 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hT1 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c := by
    have : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hT2 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c * G :=
    hT1.trans (le_mul_of_one_le_right (by linarith) hG1)
  have hB : (binomNum e l i.1 h : ℝ) ≤ c * G := by
    refine (binomNum_le e l i.1 h).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by positivity)
    have : ⌈(l : ℝ) / 2 ^ e + i.1⌉₊ ≤ ⌈(l : ℝ) / 2 ^ e + La⌉₊ :=
      Nat.ceil_mono (by have : (i.1 : ℝ) ≤ La := by exact_mod_cast hi1
                        linarith)
    omega
  push_cast
  calc ((((2 : ℝ) ^ e) ^ h * twoFact h) ^ (L - i.2.1) * (binomNum e l i.1 h : ℝ) ^ (i.2.1 + 1))
      ≤ (c * G) ^ (L - i.2.1) * (c * G) ^ (i.2.1 + 1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hT2 _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hB _) (by positivity) (by positivity)
    _ = fracA e h l La L := by
        rw [← pow_add, show L - i.2.1 + (i.2.1 + 1) = L + 1 by omega]
        rfl
section Field
variable {F : Type*} [Field F] [NumberField F]
lemma house_natCast' (n : ℕ) : house (n : F) = n := by
  rw [← Int.cast_natCast, house_intCast]; simp
omit [NumberField F] in
lemma fracProd_eq {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) :
    (δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2)) =
      (δ : F) ^ ((N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)) *
        ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2)) := by
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [show (δ : F) ^ ((N + 1) * (l * L)) = (δ : F) ^ ((N + 1) * (l * L) -
      (∑ r, l * lam.1 r + l * lam.2)) * ((δ : F) ^ (∑ r, l * lam.1 r) * (δ : F) ^ (l * lam.2)) by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsum]]
  ring
omit [NumberField F] in
lemma isIntegral_fracProd {N : ℕ} (δ l : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hω : ∀ r, IsIntegral ℤ ((δ : F) * ω r)) (hωn : IsIntegral ℤ ((δ : F) * ωn)) (n : ℕ) :
    IsIntegral ℤ ((δ : F) ^ n *
      ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2))) :=
  ((isIntegral_natCast δ).pow _).mul ((IsIntegral.prod _ fun r _ ↦ (hω r).pow _).mul
    (hωn.pow _))
lemma house_fracProd_le {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hω : ∀ r, house ((δ : F) * ω r) ≤ G) (hωn : house ((δ : F) * ωn) ≤ G) :
    house ((δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2))) ≤
      G ^ ((N + 1) * (l * L)) := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  rw [fracProd_eq δ l L ω ωn lam hlam]
  set n := (N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)
  calc house ((δ : F) ^ n * ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
        ((δ : F) * ωn) ^ (l * lam.2)))
      ≤ house ((δ : F) ^ n) * (house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
          house (((δ : F) * ωn) ^ (l * lam.2))) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (house_mul_le _ _) (house_nonneg _))
    _ ≤ G ^ n * ((∏ r, G ^ (l * lam.1 r)) * G ^ (l * lam.2)) := by
        have e1 : house ((δ : F) ^ n) ≤ G ^ n := by
          rw [← Nat.cast_pow, house_natCast']; push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG n
        have e2 : house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) ≤ ∏ r, G ^ (l * lam.1 r) :=
          (AlgData.house_prod_le' _ _).trans (Finset.prod_le_prod (fun r _ ↦ house_nonneg _)
            fun r _ ↦ (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hω r) _))
        have e3 : house (((δ : F) * ωn) ^ (l * lam.2)) ≤ G ^ (l * lam.2) :=
          (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hωn _)
        exact mul_le_mul e1 (mul_le_mul e2 e3 (house_nonneg _) (by positivity))
          (mul_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_add, Nat.sub_add_cancel hsum]
end Field
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
variable (A) in
def fracAlphas : Fin (N + 1) → K := Fin.snoc A.α A.αn
omit [NumberField K] in
lemma fracRoots_pow (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {k : ℕ} (hk : k ≠ 0) (i : Fin (N + 1)) :
    fracRoots ℓ ℓn k i ^ k = σ (A.fracAlphas i) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [fracRoots, fracAlphas, Fin.snoc_last]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', hℓn]
  · simp only [fracRoots, fracAlphas, Fin.snoc_castSucc]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', hℓ r]
theorem one_le_liouville_frac (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k l P : ℕ} (hke : k = 2 ^ e) (p : Idx3 N → ℤ) (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    (hξ : ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) ≠ 0) :
    1 ≤ fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
  classical
  have hk0 : 0 < k := hke ▸ Nat.two_pow_pos e
  set ω := fracRoots ℓ ℓn k with hωdef
  have hω : ∀ i, ω i ^ k = σ (A.fracAlphas i) := fracRoots_pow hℓ hℓn hk0.ne'
  have : NumberField (rootField σ ω) := numberField_rootField σ ω hk0 hω
  let ωK : Fin N → rootField σ ω := fun r ↦ rootFieldω σ ω (Fin.castSucc r)
  let ωnK : rootField σ ω := rootFieldω σ ω (Fin.last N)
  set ξ' := ξFrac (box3 N La L) p h k l ωK ωnK with hξ'
  let τ : rootField σ ω →+* ℂ := (rootField σ ω).val.toRingHom
  have hτξ : τ ξ' = ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) := by
    rw [hξ', map_ξFrac]
    congr 1
    · funext r
      change ω (Fin.castSucc r) = _
      simp [hωdef, fracRoots, Fin.snoc_castSucc]
    · change ω (Fin.last N) = _
      simp [hωdef, fracRoots, Fin.snoc_last]
  have iω : ∀ r, IsIntegral ℤ ((δa : rootField σ ω) * ωK r) := fun r ↦
    isIntegral_δω σ ω hk0 hω (i := Fin.castSucc r) (by simpa [fracAlphas] using iα r)
  have iωn : IsIntegral ℤ ((δa : rootField σ ω) * ωnK) :=
    isIntegral_δω σ ω hk0 hω (i := Fin.last N) (by simpa [fracAlphas] using iαn)
  have gω : ∀ r, house ((δa : rootField σ ω) * ωK r) ≤ Ga := fun r ↦
    house_δω_le σ ω hk0 hω hδGa (i := Fin.castSucc r) (by simpa [fracAlphas] using gα r)
  have gωn : house ((δa : rootField σ ω) * ωnK) ≤ Ga :=
    house_δω_le σ ω hk0 hω hδGa (i := Fin.last N) (by simpa [fracAlphas] using gαn)
  set nA : Idx3 N → ℕ := fun i ↦
    ((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1)
  set b : Idx3 N → rootField σ ω := fun i ↦ (δa : rootField σ ω) ^ ((N + 1) * (l * L)) *
    ((∏ r, ωK r ^ (l * (lam3 i).1 r)) * ωnK ^ (l * (lam3 i).2))
  have hx : ((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ' =
      ∑ i ∈ box3 N La L, (p i : rootField σ ω) * (nA i : rootField σ ω) * b i := by
    rw [hξ', ξFrac, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, -, -⟩ := mem_box.mp hi2
    have hc := cleared_F3 (R := rootField σ ω) e h l L i hi0
    have hk' : ((k : ℕ) : rootField σ ω) = (2 : rootField σ ω) ^ e := by rw [hke]; push_cast; rfl
    rw [hk']
    simp only [nA, b, fracScale]
    rw [← hc]
    push_cast
    ring
  have hbI : ∀ i ∈ box3 N La L, IsIntegral ℤ (b i) := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    simp only [b]
    rw [fracProd_eq δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩]
    exact isIntegral_fracProd δa l ωK ωnK (lam3 i) iω iωn _
  have hxI : IsIntegral ℤ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') := by
    rw [hx]
    exact IsIntegral.sum _ fun i hi ↦
      ((isIntegral_intCast _).mul (isIntegral_natCast _)).mul (hbI i hi)
  have hGa1 : 1 ≤ Ga := le_trans (by exact_mod_cast hδa) hδGa
  have hxH : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≤
      fracHouse N e h l La L P Ga := by
    rw [hx]
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [fracHouse, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, h1, h2⟩ := mem_box.mp hi2
    have e1 : house ((p i : rootField σ ω)) ≤ P := by
      rw [house_intCast, Int.cast_abs]
      have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have e2 : house ((nA i : ℕ) : rootField σ ω) ≤ fracA e h l La L := by
      rw [house_natCast']; exact cleared_F3_le e h l La L i hi1 hi0
    have e3 : house (b i) ≤ Ga ^ ((N + 1) * (l * L)) :=
      house_fracProd_le δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩ hδGa gω gωn
    calc house ((p i : rootField σ ω) * (nA i : rootField σ ω) * b i)
        ≤ house ((p i : rootField σ ω)) * house ((nA i : rootField σ ω)) * house (b i) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le _ _)
            (house_nonneg _))
      _ ≤ P * fracA e h l La L * Ga ^ ((N + 1) * (l * L)) :=
          mul_le_mul (mul_le_mul e1 e2 (house_nonneg _) (Nat.cast_nonneg _)) e3 (house_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_fracA _ _ _ _ _)))
      _ = _ := by ring
  have hξ'0 : ξ' ≠ 0 := fun h0 ↦ hξ (by rw [← hτξ, h0, map_zero])
  have hC0 : 0 < fracScale N e h L l δa := by
    unfold fracScale
    exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
      (twoFact_pos h))) (Nat.pow_pos hδa)
  have hx0 : (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hC0.ne') hξ'0
  have hL := one_le_norm_mul_house_pow τ hxI hx0
  have hτx : ‖τ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ')‖ = fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ := by
    rw [map_mul, map_natCast, hτξ, norm_mul, Complex.norm_natCast]
  have hdeg := finrank_rootField_le σ ω hk0 hω
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa1)))
  have hpow : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ^
      (Module.finrank ℚ (rootField σ ω) - 1) ≤
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    (pow_le_pow_left₀ (house_nonneg _) hxH _).trans
      (pow_le_pow_right₀ hH1 ((Nat.sub_le _ _).trans hdeg))
  rw [hτx] at hL
  calc (1 : ℝ) ≤ _ := hL
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
end AlgData
end Matveev.Baker
end
section
open Real Metric Finset Height
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
theorem proxVanish_step_of_exp {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε V : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hLiou : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      exp (-V) ≤ ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖)
    (hSch : M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < exp (-V) / 4)
    (hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s <
      exp (-V) / 4)
    (hεV : ε < exp (-V) / 4) :
    A.ProxVanish La L h p R₁ T' := by
  refine proxVanish_step hvan hs hR₀ hρ hR₀ρ hR₁ρ hρR hR1 hM hε hbound herr ?_
  intro l hl0 hl1 m₀ m hm hne
  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  set q := (2 * ρ / (R - ρ)) ^ (R₀ * s)
  have hq0 : 0 ≤ q := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hq1 : q ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  have hE0 : 0 ≤ E := by positivity
  have hEq : E * q ≤ E := mul_le_of_le_one_right hE0 hq1
  have hL := hLiou l hl0 hl1 m₀ m hm hne
  calc (M + E) * q + E + ε = M * q + E * q + E + ε := by ring
    _ < exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 := by linarith
    _ = exp (-V) := by ring
    _ ≤ _ := hL
variable [NumberField K]
theorem exp_neg_le_norm_proxy (p : Idx3 N → ℤ) {La L h l m₀ V T : ℕ} {m : Fin N → ℕ}
    {B H : ℝ} (hB0 : 0 ≤ B) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hm : m₀ + ∑ r, m r ≤ T) (hV1 : 1 ≤ V)
    (hH : logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤ H)
    (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-(T * B + H + m₀ * log V)) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hσξ : 0 < ‖σ ξ‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hξ)
  have hLiou := log_norm_ξ3_ge (A := A) σ p (La := La) (L := L) (h := h) (l := l) (m₀ := m₀) m hV1
  have hprod0 : ∏ r, ℓ r ^ m r ≠ 0 := prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r)
  have hP : 0 < ‖∏ r, ℓ r ^ m r‖ := norm_pos_iff.mpr hprod0
  have hlogP : -(T * B) ≤ log ‖∏ r, ℓ r ^ m r‖ := by
    rw [norm_prod, log_prod (fun r _ ↦ by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hℓ0 r)))]
    simp only [norm_pow, log_pow]
    have h1 : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlog r]) (Nat.cast_nonneg _)
    have h2 : ((∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : ∑ r, m r ≤ T)
    rw [← sum_mul] at h1
    push_cast at h2
    nlinarith
  have e1 : exp (-(T * B)) ≤ ‖∏ r, ℓ r ^ m r‖ := by
    rw [← exp_log hP]; exact exp_le_exp.mpr hlogP
  have e2 : exp (-(H + m₀ * log V)) ≤ ‖σ ξ‖ := by
    rw [← exp_log hσξ]; exact exp_le_exp.mpr (by linarith)
  calc exp (-(T * B + H + m₀ * log V)) = exp (-(T * B)) * exp (-(H + m₀ * log V)) := by
        rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul e1 e2 (exp_pos _).le hP.le
end Matveev.Baker.AlgData
end
section
open Real Metric Finset Height
namespace Matveev.Baker
noncomputable def stBound (La L h T : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (T + 1) * T.factorial * max ((L : ℝ) * Bc) 1 ^ T * 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) *
    (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb)
lemma one_le_stBound (La L h T : ℕ) {Bc R Wb : ℝ} (hB : 1 ≤ Bc) (hRW : 0 ≤ R * Wb) :
    1 ≤ stBound La L h T Bc R Wb := by
  have h1 : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have h2 : (1 : ℝ) ≤ T.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero T)
  have h3 : (1 : ℝ) ≤ max ((L : ℝ) * Bc) 1 ^ T := one_le_pow₀ (le_max_right _ _)
  have h4 : (1 : ℝ) ≤ 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := one_le_pow₀ (by norm_num)
  have h5 : (1 : ℝ) ≤ (2 * (L + 1) * Bc ^ 2) ^ T := by
    refine one_le_pow₀ ?_
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have h6 : 1 ≤ exp (R * Wb) := one_le_exp hRW
  unfold stBound
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6
lemma stBound_mono {La L h T T' : ℕ} {Bc R R' Wb : ℝ} (hB : 1 ≤ Bc) (hW : 0 ≤ Wb)
    (hT : T ≤ T') (hR : R ≤ R') :
    stBound La L h T Bc R Wb ≤ stBound La L h T' Bc R' Wb := by
  unfold stBound
  have e1 : ((T : ℝ) + 1) ≤ T' + 1 := by exact_mod_cast Nat.add_le_add_right hT 1
  have e2 : (T.factorial : ℝ) ≤ T'.factorial := by exact_mod_cast Nat.factorial_le hT
  have e3 : max ((L : ℝ) * Bc) 1 ^ T ≤ max ((L : ℝ) * Bc) 1 ^ T' :=
    pow_le_pow_right₀ (le_max_right _ _) hT
  have e4 : (2 : ℝ) ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) ≤ 2 ^ ((⌈R'⌉₊ + La + h + 1) * (L + 1)) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (by have := Nat.ceil_mono hR; omega))
  have e5 : (2 * ((L : ℝ) + 1) * Bc ^ 2) ^ T ≤ (2 * (L + 1) * Bc ^ 2) ^ T' := by
    refine pow_le_pow_right₀ ?_ hT
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have e6 : exp (R * Wb) ≤ exp (R' * Wb) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR hW)
  gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_
lemma termBound_le_stBound {La L h T m₀ : ℕ} {Bc R Wb : ℝ} (hm₀ : m₀ ≤ T) :
    (m₀ + 1) * m₀.factorial * max ((L : ℝ) * Bc) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb) ≤
      stBound La L h T Bc R Wb := by
  unfold stBound
  have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast Nat.add_le_add_right hm₀ 1
  have e2 : (m₀.factorial : ℝ) ≤ T.factorial := by exact_mod_cast Nat.factorial_le hm₀
  have e3 : max ((L : ℝ) * Bc) 1 ^ m₀ ≤ max ((L : ℝ) * Bc) 1 ^ T :=
    pow_le_pow_right₀ (le_max_right _ _) hm₀
  gcongr ?_ * ?_ * ?_ * _ * _ * _
noncomputable def supB (N La L h T P : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R Wb)
noncomputable def epsB (N La L h T R₁ P : ℕ) (Bc Wb δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R₁ Wb) * (2 * exp 1 * (R₁ * L * δ'))
noncomputable def liouV (D N La L h R₁ T P : ℕ) (Bd Hα Hβ : ℝ) : ℝ :=
  T * Bd + (D * log (max (((box3 N La L).card * P * (T + 1) *
    bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
    (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ)) + T * log (V3 R₁ La h)
lemma lt_exp_neg_div_four {X V : ℝ} (hX : 0 < X) (h : log X + V + log 4 < 0) :
    X < exp (-V) / 4 := by
  rw [show exp (-V) / 4 = exp (-V - log 4) by rw [exp_sub, exp_log (by norm_num)]]
  calc X = exp (log X) := (exp_log hX).symm
    _ < _ := exp_lt_exp.mpr (by linarith)
lemma pow_div_factorial_pred_le {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {c : ℝ} (hc : 0 ≤ c) :
    (8 * (R₀ * c)) ^ R₀ / ((R₀ - 1).factorial : ℝ) ≤ R₀ * (8 * exp 1 * c) ^ R₀ := by
  have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hfac : ((R₀.factorial : ℕ) : ℝ) = R₀ * (R₀ - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : R₀ ≠ 0)]; push_cast; ring
  have hst := pow_div_factorial_le_exp (R₀ : ℝ) (Nat.cast_nonneg R₀) R₀
  rw [div_le_iff₀ (by rw [hfac]; positivity), hfac] at hst
  rw [div_le_iff₀ hf]
  have he : exp 1 ^ R₀ = exp (R₀ : ℝ) := by rw [← exp_nat_mul, mul_one]
  calc (8 * (R₀ * c)) ^ R₀ = (R₀ : ℝ) ^ R₀ * (8 * c) ^ R₀ := by rw [← mul_pow]; ring
    _ ≤ exp R₀ * (R₀ * (R₀ - 1).factorial) * (8 * c) ^ R₀ := by gcongr
    _ = R₀ * (8 * exp 1 * c) ^ R₀ * (R₀ - 1).factorial := by
        rw [show (8 * exp 1 * c) = exp 1 * (8 * c) by ring, mul_pow (exp 1), he]; ring
namespace Data
variable {N : ℕ} (D : Data N)
theorem norm_fG_box3_le_stBound {La L h : ℕ} {Bc P R Wb : ℝ} (hB : 1 ≤ Bc)
    (hβ : ∀ r, ‖D.β r‖ ≤ Bc) (hβ₀ : ‖D.β₀‖ ≤ Bc) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ Bc) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) (hW : ∀ i ∈ box3 N La L, ‖D.W (0, lam3 i)‖ ≤ Wb)
    {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤
      (box3 N La L).card * (P * stBound La L h T Bc R Wb) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  rw [norm_mul]
  have ht := D.norm_termG_box3_le_of (h := h) hB hβ hβ₀ hℓ hm hR hz hi (hW i hi)
  exact mul_le_mul (hp i hi) (ht.trans (termBound_le_stBound (by omega)))
    (norm_nonneg _) ((norm_nonneg _).trans (hp i hi))
end Data
namespace AlgData
variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
variable [NumberField K]
theorem exp_neg_liouV_le (p : Idx3 N → ℤ) {La L h R₁ T P : ℕ} (hL : 1 ≤ L)
    {Bd Hα Hβ : ℝ} (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {l m₀ : ℕ} {m : Fin N → ℕ} (hl : l ≤ R₁)
    (hm : m₀ + ∑ r, m r ≤ T) (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-liouV (Module.finrank ℚ K) N La L h R₁ T P Bd Hα Hβ) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  have hV1 : 1 ≤ V3 l La h := V3_pos l La h
  have hH := A.logHeight₁_ξ3_le_places p m (h := h) (l := l) (m₀ := m₀)
    (fun a ha j hj ↦ dvd_V3 ha hj) hp
  have hnat : (box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) ≤
      (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T := by
    have h1 : m₀ + 1 ≤ T + 1 := by omega
    have h2 := bakerQB_le_bakerQB (La := La) (L := L) (h := h) hl (show m₀ ≤ T by omega)
    have h3 : (2 * L) ^ (∑ r, m r) ≤ (2 * L) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    gcongr
  have hαs : 0 ≤ logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) :=
    add_nonneg (zero_le_logHeight₁ _) (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)
  have hHβ0 : 0 ≤ Hβ := (zero_le_logHeight₁ _).trans hHβ₀
  have hβs : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * Hβ := by
    have e1 : (m₀ : ℝ) * logHeight₁ A.β₀ ≤ m₀ * Hβ :=
      mul_le_mul_of_nonneg_left hHβ₀ (Nat.cast_nonneg _)
    have e2 : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ ∑ r, (m r : ℝ) * Hβ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hHβ r) (Nat.cast_nonneg _)
    have e3 : ((m₀ + ∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast hm
    push_cast at e3
    rw [← sum_mul] at e2
    nlinarith
  have hlL : (((l * L : ℕ) : ℝ)) ≤ ((R₁ * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L hl
  have hlogmax : log (max (((box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) ≤
      log (max (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
        (2 * L) ^ T : ℕ) : ℝ) 1) :=
    log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
      (max_le_max (by exact_mod_cast hnat) le_rfl)
  have hHb : logHeight₁ (((V3 l La h : ℕ) : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (T + 1) *
        bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
        (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ) := by
    refine hH.trans ?_
    have := mul_le_mul_of_nonneg_left hlogmax (Nat.cast_nonneg (Module.finrank ℚ K))
    have := mul_le_mul hlL hHα hαs (Nat.cast_nonneg _)
    linarith
  have hE := exp_neg_le_norm_proxy (σ := σ) p hBd hℓ0 hlog hm hV1 hHb hξ
  refine le_trans (exp_le_exp.mpr ?_) hE
  have hlogV : log (V3 l La h : ℝ) ≤ log (V3 R₁ La h : ℝ) :=
    log_le_log (by exact_mod_cast V3_pos l La h) (by exact_mod_cast V3_mono hl)
  have hlogV0 : 0 ≤ log (V3 l La h : ℝ) := log_nonneg (by exact_mod_cast hV1)
  have hm₀ : (m₀ : ℝ) ≤ T := by exact_mod_cast (show m₀ ≤ T by omega)
  have : (m₀ : ℝ) * log (V3 l La h) ≤ T * log (V3 R₁ La h) :=
    mul_le_mul hm₀ hlogV hlogV0 (Nat.cast_nonneg _)
  unfold liouV
  linarith
theorem proxVanish_step_explicit {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} (hL : 1 ≤ L) {Bc Bℓ Bd Hα Hβ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ s t m : ℕ} (hR₀ : 1 ≤ R₀) (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hvan : A.ProxVanish La L h p R₀ (2 * s))
    (hsmall : ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1)
    (N1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 <
        R₀ * s * (m * log t - log 4))
    (N3 : s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) :
    A.ProxVanish La L h p (R₀ * t) s := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set V := liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ with hV
  set Mb := supB N La L h s P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h (2 * s) (R₀ * t) P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h s hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 < ε := by
    have hS := one_le_stBound La L h (2 * s) hB (R := ((R₀ * t : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    have hR₁0 : (0 : ℝ) < ((R₀ * t : ℕ) : ℝ) := by
      have : 0 < R₀ * t := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    exact mul_pos (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
      (mul_pos (mul_pos two_pos (exp_pos 1)) (mul_pos (mul_pos hR₁0 (by linarith)) hδ))
  have hlogN : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hlogs : 0 ≤ log (s : ℝ) := log_nonneg hsr
  have hlogR₀ : 0 ≤ log (R₀ : ℝ) := log_nonneg hR₀r
  have hlogt : 0 ≤ log (t : ℝ) := log_nonneg (by linarith)
  have hlog8 : 0 ≤ log (8 : ℝ) := log_nonneg (by norm_num)
  have hrest : 0 ≤ s * log ((N : ℝ) + 1) + log s + (s + 1) * log R₀ +
      R₀ * s * (log 8 + 1 + (m + 1) * log t) := by positivity
  refine proxVanish_step_of_exp (σ := σ) (ℓ := ℓ) (R₁ := R₀ * t) (T' := s) (s := s)
    (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb)
    (ε := ε) (V := V) hvan (by omega) hR₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith)) (by push_cast; rfl)
    (by
      rw [htm1]
      have h0 : 0 < (R₀ : ℝ) * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htm h0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0.le ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro m₀ m' hm' z hz
    exact (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW hm' (by positivity)
      (mem_closedBall_zero_iff.mp hz)
  ·
    intro l hl m₀ m' hm'
    have hlr : (l : ℝ) ≤ ((R₀ * t : ℕ) : ℝ) := by exact_mod_cast hl
    have hsl : (l : ℝ) * L * δ' ≤ 1 :=
      le_trans (by gcongr) hsmall
    refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
    have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
      (Wb := Wb) (show m₀ ≤ 2 * s by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
    have hSt0 : 0 ≤ stBound La L h (2 * s) Bc ((R₀ * t : ℕ) : ℝ) Wb :=
      zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
    have hlL : (l : ℝ) * L * δ' ≤ ((R₀ * t : ℕ) : ℝ) * L * δ' := by gcongr
    rw [hε]
    unfold epsB
    rw [mul_assoc ((box3 N La L).card : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
      (mul_nonneg (by positivity) hSt0)) (by positivity)
  ·
    intro l _ hl1 m₀ m' hm' hne
    exact exp_neg_liouV_le p hL hBd hℓ0 hlog hHα hHβ₀ hHβ hp hl1 hm' hne
  ·
    have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
    have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
      rw [htm1]
      linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]
    have hq0 : 0 ≤ 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) :=
      div_nonneg (by positivity) hden.le
    have hMb0 : 0 < Mb := by linarith
    have hq : 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) ≤ 4 / (t : ℝ) ^ m := by
      rw [div_le_div_iff₀ hden (by positivity), htm1]
      have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
        have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
        positivity
      linarith
    have hX0 : 0 < Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by
      have : 0 < 4 / (t : ℝ) ^ m := by positivity
      positivity
    have hlogX : log (Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s)) =
        log Mb + R₀ * s * (log 4 - m * log t) := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_div (by norm_num) (by positivity),
        log_pow]
      push_cast; ring
    calc Mb * (2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t)) ^ (R₀ * s)
        ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by gcongr
      _ < exp (-V) / 4 := lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith)
  ·
    set c : ℝ := (t : ℝ) ^ (m + 1)
    have hc0 : 0 ≤ c := by positivity
    have hfd := pow_div_factorial_pred_le hR₀ hc0
    have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * (R₀ * c)) ^ (s * R₀) /
          ((R₀ - 1).factorial) ^ s ≤
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      rw [mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
      gcongr
    have hX0 : 0 < ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      positivity
    have hlogX : log (((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s) =
        s * log ((N : ℝ) + 1) + log ε + log s + (s + 1) * log R₀ +
          R₀ * s * (log 8 + 1 + (m + 1) * log t) := by
      have hc : log (8 * exp 1 * c) = log 8 + 1 + (m + 1) * log t := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
          log_exp, log_pow]
        push_cast; ring
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_mul (by positivity) (by positivity), log_pow, hc]
      ring
    exact lt_of_le_of_lt hE (lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith))
  ·
    exact lt_exp_neg_div_four hε0 (by linarith)
end AlgData
end Matveev.Baker
end
section
open Real Metric Finset Height
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
theorem norm_fG_zero_le_of_proxVanish {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ T s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R) (hM : 1 ≤ M)
    (hε : 0 ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₀ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      (M + ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) +
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3
  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r hrR m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ k < s,
      ‖iteratedDeriv k (f 0 0) r‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro r hr1 hrR k hk
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr1 hrR) k 0 0 (by simp; omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  exact norm_le_of_approx_zeros_nat ((A.toData σ ℓ).differentiable_fG _ _ _ _ 0 0)
    (s := s) hR₀ (mul_nonneg (by positivity) hε) hρ hR₀ρ hρR hR1 hM hsmall hbound hw
theorem norm_fG_zero_le_explicit [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ R₀ * t) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
        2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
          (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s) := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h T R₀ P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h 0 hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 ≤ ε := by
    have hS := one_le_stBound La L h T hB (R := ((R₀ : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    simp only [hε, epsB]
    have : (0 : ℝ) ≤ stBound La L h T Bc R₀ Wb := by linarith
    positivity
  have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
  have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
    rw [htm1]
    linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]
  have hmain := norm_fG_zero_le_of_proxVanish (A := A) (σ := σ) (ℓ := ℓ) (p := p) (s := s)
    hvan hsT hR₀ (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb) (ε := ε) hRt0
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (by
      rw [htm1]
      nlinarith [mul_le_mul_of_nonneg_left htm hRt0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0
    (fun z hz ↦ (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW (T := 0)
      (by simp) (by positivity) (mem_closedBall_zero_iff.mp hz))
    (by
      intro l hl m₀ m' hm'
      have hlr : (l : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hl
      have hsl : (l : ℝ) * L * δ' ≤ 1 := le_trans (by gcongr) hsmall
      refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
      have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
        (Wb := Wb) (show m₀ ≤ T by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
      have hSt0 : 0 ≤ stBound La L h T Bc ((R₀ : ℕ) : ℝ) Wb :=
        zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
      have hlL : (l : ℝ) * L * δ' ≤ (R₀ : ℝ) * L * δ' := by gcongr
      rw [hε]
      unfold epsB
      rw [mul_assoc ((box3 N La L).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
        (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
        (mul_nonneg (by positivity) hSt0)) (by positivity))
    hw
  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * ((R₀ : ℝ) * t ^ (m + 1))) ^ (s * R₀) /
    ((R₀ - 1).factorial) ^ s with hE
  set q := 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) with hq
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hden.le
  have hq4 : q ≤ 4 / (t : ℝ) ^ m := by
    rw [hq, div_le_div_iff₀ hden (by positivity), htm1]
    have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
      have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
      positivity
    linarith
  have hq1 : q ≤ 1 := hq4.trans (by rw [div_le_one (by positivity)]; linarith)
  have hEX : E ≤
      ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s := by
    have hfd := pow_div_factorial_pred_le hR₀ (c := (t : ℝ) ^ (m + 1)) (by positivity)
    rw [hE, mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
    gcongr
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hqp : q ^ (R₀ * s) ≤ (4 / (t : ℝ) ^ m) ^ (R₀ * s) := pow_le_pow_left₀ hq0 hq4 _
  have hqp1 : q ^ (R₀ * s) ≤ 1 := pow_le_one₀ hq0 hq1
  calc _ ≤ (Mb + E) * q ^ (R₀ * s) + E := hmain
    _ = Mb * q ^ (R₀ * s) + E * q ^ (R₀ * s) + E := by ring
    _ ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) + E * 1 + E := by gcongr
    _ ≤ _ := by linarith
end Matveev.Baker.AlgData
end
section
open Real Finset Height NumberField
namespace Matveev.Baker
noncomputable def smallFracBound (N La L h T s t m R₀ P : ℕ) (Bc Bℓ δ' : ℝ) : ℝ :=
  supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
    2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
      (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s)
noncomputable def fracErrBound (N La L h k l P : ℕ) (Bℓ δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
    Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ')))
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}
theorem ξFrac_eq_zero (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k : ℕ} (hke : k = 2 ^ e) {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {l : ℕ} (hlk : (l : ℝ) / k ≤ R₀ * t) (hsmall' : (l : ℝ) / k * L * δ' ≤ 1)
    (hnum : fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) <
        1) :
    ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0 := by
  by_contra hξ
  have hL := one_le_liouville_frac hℓ hℓn hδa hδGa iα iαn gα gαn hke p hP hp hξ
  set ξc := ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k)
  have hw : ‖(l : ℂ) / k‖ ≤ R₀ * t := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlk
  have hf : ‖f‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' :=
    norm_fG_zero_le_explicit hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hΛ hδ hP hp hvan hsT hR₀ hs ht hm
      hsmall hw
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have herr : ‖f - ξc‖ ≤ fracErrBound N La L h k l P Bℓ δ' :=
    norm_fG_frac_sub_le (A := A) p hpc hℓB hℓnB hΛ hsmall'
  have hξc : ‖ξc‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
      fracErrBound N La L h k l P Bℓ δ' := by
    have := norm_sub_norm_le ξc f
    rw [norm_sub_rev] at this
    linarith
  have hH0 : 0 ≤ fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
    unfold fracHouse
    have := one_le_fracA e h l La L
    have hGa0 : 0 ≤ Ga := (Nat.cast_nonneg δa).trans hδGa
    positivity
  have hC0 : (0 : ℝ) ≤ fracScale N e h L l δa := Nat.cast_nonneg _
  have : (fracScale N e h L l δa : ℝ) * ‖ξc‖ * fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) ≤
      fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξc hC0) hH0
  linarith
end AlgData
end Matveev.Baker
end
section
open Real Finset
namespace Matveev.Baker
lemma log_two_lt_one : log 2 < 1 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
lemma log_two_pos' : 0 < log (2 : ℝ) := log_pos (by norm_num)
lemma log_natCast_add_one_le (T : ℕ) : log ((T : ℝ) + 1) ≤ T := by
  have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T + 1); linarith
lemma log_factorial_le (T : ℕ) : log (T.factorial : ℝ) ≤ T * log T := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast Nat.factorial_pos T)
    (by exact_mod_cast Nat.factorial_le_pow T)
lemma log_card_box3_le {N La L : ℕ} {Λ : ℝ} (hLa : log ((La : ℝ) + 1) ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) : log ((box3 N La L).card : ℝ) ≤ (N + 3) * Λ := by
  rw [card_box3]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have h0 : 0 ≤ log ((L : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  nlinarith
lemma log_stBound_le {La L h T : ℕ} {Bc R Wb Λ : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ Bc) (hR : 0 ≤ R)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (stBound La L h T Bc R Wb) ≤ 8 * T * Λ + (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB0 : 0 < Bc := by linarith
  have hLB : 1 ≤ (L : ℝ) * Bc := by nlinarith
  unfold stBound
  rw [max_eq_left hLB, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_exp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  have e1 := log_natCast_add_one_le T
  have e2 : log (T.factorial : ℝ) ≤ T * Λ :=
    (log_factorial_le T).trans (mul_le_mul_of_nonneg_left hT hT0)
  have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
  have hlogB0 : 0 ≤ log Bc := log_nonneg hB
  have e3 : (T : ℝ) * (log L + log Bc) ≤ T * (2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + 2 * log Bc) ≤ T * (3 * Λ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have hceil : (⌈R⌉₊ : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  have e5 : ((⌈R⌉₊ : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ (R + La + h + 2) * (L + 1) * log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      hl20.le
  have e6 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith
lemma log_supB_le {N La L h T P : ℕ} {Bc R Wb Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hB : 1 ≤ Bc)
    (hR : 0 ≤ R) (hW : 0 ≤ Wb) (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (supB N La L h T P Bc R Wb) ≤ (N + 3) * Λ + log P + 8 * T * Λ +
      (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg hR hW) (R := R)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold supB
  rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity)]
  have := log_card_box3_le (N := N) hLa hL'
  have := log_stBound_le (La := La) (h := h) (Wb := Wb) hL hB hR hΛ hT hL' hBc
  linarith
lemma log_epsB_le {N La L h T R₁ P : ℕ} {Bc Wb δ' Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hR₁ : 1 ≤ R₁) (hB : 1 ≤ Bc) (hW : 0 ≤ Wb) (hδ : 0 < δ') (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    log (epsB N La L h T R₁ P Bc Wb δ') ≤ (N + 3) * Λ + log P +
      log (stBound La L h T Bc R₁ Wb) + 2 + R₁ * L + log δ' := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg (Nat.cast_nonneg R₁) hW) (R := R₁)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR1 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold epsB
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  have := log_card_box3_le (N := N) hLa hL'
  have h2 := log_two_lt_one
  have hRL : log ((R₁ : ℝ) * L) ≤ R₁ * L := log_le_self (by positivity)
  rw [log_mul (by positivity) (by positivity)] at hRL
  linarith
lemma log_bakerQB_le {La L h l m₀ V : ℕ} {Λ : ℝ} (hV : 1 ≤ V) (hm₀ : log m₀ ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) :
    log (bakerQB La L h l m₀ V : ℝ) ≤ m₀ * Λ + m₀ * log V +
      (l + La + h + 1) * (L + 1) * log 2 + m₀ * Λ := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  unfold bakerQB
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  have h0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have e1 : log (m₀.factorial : ℝ) ≤ m₀ * Λ :=
    (log_factorial_le m₀).trans (mul_le_mul_of_nonneg_left hm₀ h0)
  have e2 : (m₀ : ℝ) * log ((L : ℝ) + 1) ≤ m₀ * Λ := mul_le_mul_of_nonneg_left hL' h0
  linarith
lemma log_houseBound3_le {N La L h R T : ℕ} {Ga Gb Λ : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hGbΛ : log Gb ≤ Λ) :
    log (houseBound3 N Ga Gb La L h R T) ≤ 7 * T * Λ + T * log (V3 R La h) +
      (R + La + h + 1) * (L + 1) * log 2 + (N + 1) * (R * L) * log Ga := by
  have hV1 : 1 ≤ V3 R La h := V3_pos R La h
  have hQB : (0 : ℝ) < bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  have hGb0 : 0 < Gb := by linarith
  have hGa0 : 0 < Ga := by linarith
  unfold houseBound3
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hQB.ne' (by positivity), log_pow, log_pow,
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have e0 := log_natCast_add_one_le T
  have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R) hV1 hT hL'
  have hl2 := log_two_lt_one
  have hlogG0 : 0 ≤ log Gb := log_nonneg hGb
  have e2 : (T : ℝ) * log Gb ≤ T * Λ := mul_le_mul_of_nonneg_left hGbΛ hT0
  have e3 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + log Gb) ≤ T * (1 + 2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith
lemma liouV_le {D N La L h R₁ T P : ℕ} {Bd Hα Hβ Λ : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hΛ : 1 ≤ Λ)
    (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    liouV D N La L h R₁ T P Bd Hα Hβ ≤ T * Bd + D * ((N + 3) * Λ + log P + 5 * T * Λ +
      T * log (V3 R₁ La h) + (R₁ + La + h + 1) * (L + 1) * log 2) + R₁ * L * Hα + T * Hβ +
      T * log (V3 R₁ La h) := by
  have hV1 : 1 ≤ V3 R₁ La h := V3_pos R₁ La h
  have hQB : 0 < bakerQB La L h R₁ T (V3 R₁ La h) := by
    unfold bakerQB
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
      (Nat.pow_pos (V3_pos R₁ La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
  have hc : 0 < (box3 N La L).card := by rw [card_box3]; positivity
  have hnat : 1 ≤ (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnatr : (1 : ℝ) ≤ (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ) := by exact_mod_cast hnat
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQBr : (0 : ℝ) < bakerQB La L h R₁ T (V3 R₁ La h) := by exact_mod_cast hQB
  have hcr : (0 : ℝ) < (box3 N La L).card := by exact_mod_cast hc
  have hlog : log ((((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ)) ≤ (N + 3) * Λ + log P + 5 * T * Λ + T * log (V3 R₁ La h) +
        (R₁ + La + h + 1) * (L + 1) * log 2 := by
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul hcr.ne' (by positivity), log_pow,
      log_mul (by positivity) (by positivity)]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have e0 := log_natCast_add_one_le T
    have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R₁) hV1 hT hL'
    have e2 := log_card_box3_le (N := N) hLa hL'
    have hl2 := log_two_lt_one
    have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
    have e3 : (T : ℝ) * (log 2 + log L) ≤ T * (1 + Λ) :=
      mul_le_mul_of_nonneg_left (by linarith) hT0
    have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
    nlinarith
  unfold liouV
  rw [max_eq_left hnatr]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)
  have hRL : ((R₁ * L : ℕ) : ℝ) * Hα = R₁ * L * Hα := by push_cast; ring
  linarith
lemma log_V3_le (l La h : ℕ) (hk : 1 ≤ La + h) :
    log (V3 l La h : ℝ) ≤ (La + h) * (log ((l + (La + h)) / (La + h)) + 8) := by
  have := log_binomCommonMultiple_le l (La + h) hk
  push_cast at this
  exact this
end Matveev.Baker
end
section
open Real Finset
namespace Matveev.Baker
def mexp (N m : ℕ) : ℕ := 8 * (N + 1) * m
noncomputable def cP6 (N : ℕ) (CK Ga : ℝ) : ℝ := N + 31 + log (max 1 CK) + (N + 1) * log Ga
noncomputable def Q6 (D N : ℕ) (CK Ga g Bℓ Bd Hα : ℝ) : ℝ :=
  (D + 1) * (N + 12 + 2 * cP6 N CK Ga) * g + (4 * D + 8) * log 2 + (N + 1) * Bℓ + Bd + Hα
noncomputable def Cδ6 (N m a : ℕ) (CK Ga g Bℓ : ℝ) : ℝ :=
  (N + 19 + 2 * cP6 N CK Ga) * g + 7 * log 2 + (N + 1) * Bℓ + log (N + 1) + 7 +
    (2 * m + 1) * a * log 2
lemma cP6_nonneg (N : ℕ) {CK Ga : ℝ} (hGa : 1 ≤ Ga) : 0 ≤ cP6 N CK Ga := by
  unfold cP6
  have := log_nonneg (le_max_left 1 CK)
  have := log_nonneg hGa
  positivity
lemma log_V3_step_le {h a K : ℕ} (hh : 1 ≤ h) :
    log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ) ≤
      2 * ((h : ℝ) * 2 ^ (a * K)) * ((a + 1) * log 2 + 8) := by
  have hV := log_V3_le (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h (by omega)
  have hc : ((h - 1 : ℕ) : ℝ) + h = 2 * h - 1 := by
    rw [Nat.cast_sub hh, Nat.cast_one]; ring
  rw [hc] at hV
  push_cast at hV
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set y : ℝ := 2 ^ (a * K) with hy
  set z : ℝ := 2 ^ a with hz
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hyK : (a : ℝ) * K + 1 ≤ y := by
    have : a * K < 2 ^ (a * K) := Nat.lt_two_pow_self
    have : ((a * K : ℕ) : ℝ) + 1 ≤ ((2 ^ (a * K) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hl2 := log_two_pos'
  have hc1 : (h : ℝ) ≤ 2 * h - 1 := by linarith
  have hc0 : 0 < 2 * (h : ℝ) - 1 := by linarith
  have hratio : ((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1) ≤ 2 * y * z := by
    rw [div_le_iff₀ hc0]
    have hyz : (0 : ℝ) ≤ y * z := mul_nonneg (by linarith) (by linarith)
    have h1 : (h : ℝ) * y * z ≤ (2 * h - 1) * (y * z) := by nlinarith
    have h2 : (2 * (h : ℝ) - 1) ≤ (2 * h - 1) * (y * z) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hy1 hz1]
    nlinarith
  have hlog : log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) ≤
      log 2 + a * K * log 2 + a * log 2 := by
    refine (log_le_log (by positivity) hratio).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), hy, hz,
      log_pow, log_pow]
    push_cast; ring
  have hlog0 : 0 ≤ log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) :=
    log_nonneg (by
      rw [le_div_iff₀ hc0]
      have : (0 : ℝ) ≤ h * y * z := by positivity
      linarith)
  have hstep : log 2 + a * K * log 2 + a * log 2 + 8 ≤ y * ((a + 1) * log 2 + 8) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : ((a : ℝ) * K + 1) * ((a + 1) * log 2 + 8) ≤ y * ((a + 1) * log 2 + 8) :=
      mul_le_mul_of_nonneg_right hyK (by positivity)
    have e2 : 0 ≤ (a : ℝ) * K * (a * log 2 + 8) := by positivity
    nlinarith
  calc log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ)
      ≤ (2 * h - 1) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) := hV
    _ ≤ (2 * h) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (2 * h) * (log 2 + a * K * log 2 + a * log 2 + 8) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 * h * (y * ((a + 1) * log 2 + 8)) := by gcongr
    _ = _ := by ring
lemma params_nat {N a m K : ℕ} (h : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (hK : K + 1 ≤ a * (m - 1)) :
    2 ^ (a * (mexp N m - 2 * m)) + 1 ≤ 2 ^ (a * mexp N m) ∧
    2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    2 * 2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    (2 ^ a) ^ (m + 1) * 2 ^ (a * (mexp N m - 2 * m)) ≤ 2 ^ (a * mexp N m - (K + 1)) ∧
    h * 2 ^ (a * mexp N m) ≤ 2 * (h * 2 ^ (a * K) * 2 ^ (a * mexp N m - (K + 1))) := by
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hwu : 8 * (a * m) ≤ a * mexp N m := by
    rw [hw8]; exact Nat.mul_le_mul_right _ (by omega)
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  have hm1 : a * (m - 1) = a * m - a := Nat.mul_sub_one a m
  have ham : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
  have hm1' : a * (m + 1) = a * m + a := by ring
  have hKa : K ≤ a * K := Nat.le_mul_of_pos_left K ha
  have h2K : 2 ^ K ≤ 2 ^ (a * K) := Nat.pow_le_pow_right two_pos hKa
  rw [hm1] at hK
  rw [hLe, ← pow_mul, hm1']
  generalize 2 ^ (a * K) = y at *
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ (W - 2 * u) + 1 ≤ 2 ^ (W - 2 * u) * 2 := by
          have := Nat.one_le_two_pow (n := W - 2 * u); omega
      _ = 2 ^ (W - 2 * u + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · exact Nat.pow_le_pow_right two_pos (by omega)
  · calc 2 * 2 ^ (W - (K + 1)) = 2 ^ (W - (K + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · have h2 : 2 ^ W = 2 * (2 ^ K * 2 ^ (W - (K + 1))) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [h2]
    calc h * (2 * (2 ^ K * 2 ^ (W - (K + 1)))) = 2 * (h * 2 ^ K * 2 ^ (W - (K + 1))) := by ring
      _ ≤ _ := by gcongr
set_option maxHeartbeats 1000000 in
theorem lemma6_numerics {N D a m h K P : ℕ} {La L s R₀ t : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hs : s = 2 ^ (a * mexp N m - (K + 1))) (hR₀ : R₀ = h * 2 ^ (a * K)) (ht : t = 2 ^ a)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hK : K + 1 ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ Bd Hα Hβ g δ' CK Ga : ℝ} (hg : 1 ≤ g) (hB : 1 ≤ Bc) (hBcg : log Bc ≤ g * h)
    (hBℓ : 0 ≤ Bℓ) (hBd : 0 ≤ Bd) (hHα : 0 ≤ Hα) (hHβ : Hβ ≤ g * h) (hGa : 1 ≤ Ga)
    (hP : 1 ≤ P) (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga)
    (HN1 : 2 * (D + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2)
    (hδ : 0 < δ')
    (Hδ : log δ' + h * 2 ^ (a * K) * 2 ^ (a * mexp N m) * Cδ6 N m a CK Ga g Bℓ ≤ 0) :
    (log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4)) ∧
    (s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) ∧
    ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1 := by
  obtain ⟨hLk, hsk, h2sk, htL, hF3⟩ := params_nat (N := N) h ha hm hK
  rw [← hL] at hLk htL
  rw [← hs] at htL hsk h2sk hF3
  rw [← hR₀] at hF3
  rw [← ht] at htL
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hs1 : 1 ≤ s := hs ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  have hR₀t : R₀ * t = h * 2 ^ (a * K) * 2 ^ a := by rw [hR₀, ht]
  set k : ℝ := 2 ^ (a * mexp N m) with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hLkr : (L : ℝ) + 1 ≤ k := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hLk
    push_cast at this; exact this
  have hskr : (s : ℝ) ≤ k := by
    have : ((s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hsk
    push_cast at this; exact this
  have h2skr : ((2 * s : ℕ) : ℝ) ≤ k := by
    have : ((2 * s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast h2sk
    push_cast at this ⊢; exact this
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ s := by exact_mod_cast htL
  have hF3r : (h : ℝ) * k ≤ 2 * (R₀ * s) := by
    have : ((h * 2 ^ (a * mexp N m) : ℕ) : ℝ) ≤ ((2 * (R₀ * s) : ℕ) : ℝ) := by
      exact_mod_cast hF3
    push_cast at this; exact this
  have hR₀k : (R₀ : ℝ) = h * 2 ^ (a * K) := by rw [hR₀]; push_cast; ring
  have hlogk : log k ≤ h := by rw [hk, log_pow]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogs : log (s : ℝ) ≤ g * h :=
    ((log_le_log (by linarith) hskr).trans hlogk).trans hgh
  have hlog2s : log ((2 * s : ℕ) : ℝ) ≤ g * h :=
    ((log_le_log (by push_cast; linarith) h2skr).trans hlogk).trans hgh
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogBc : log Bc ≤ g * h := hBcg
  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hU1 : (1 : ℝ) ≤ R₀ * s := one_le_mul_of_one_le_of_one_le (by linarith) hsr
  have hR₀1 : (1 : ℝ) ≤ R₀ := by linarith
  have hhU : (h : ℝ) ≤ R₀ * s := hhR₀r.trans (le_mul_of_one_le_right hR₀0 hsr)
  have hsU : (s : ℝ) ≤ R₀ * s := le_mul_of_one_le_left (by linarith) hR₀1
  have hshU : (s : ℝ) * h ≤ R₀ * s := by
    rw [mul_comm (R₀ : ℝ)]; exact mul_le_mul_of_nonneg_left hhR₀r (by linarith)
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * s := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hR₁r : ((R₀ * t : ℕ) : ℝ) = R₀ * t := by push_cast; ring
  have hR₁R : ((R₀ * t : ℕ) : ℝ) ≤ R₀ * t ^ (m + 1) := by
    rw [hR₁r]; exact mul_le_mul_of_nonneg_left ht1m hR₀0
  have hR₁1 : 1 ≤ R₀ * t := Nat.mul_pos (by omega) (by omega)
  have hR₁L : ((R₀ * t : ℕ) : ℝ) * L ≤ R₀ * s :=
    (mul_le_mul_of_nonneg_right hR₁R (by linarith)).trans hRL
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity
  have hV := liouV_le (D := D) (N := N) (La := La) (L := L) (h := h) (R₁ := R₀ * t) (T := s)
    (P := P) (Bd := Bd) (Hα := Hα) (Hβ := Hβ) hL1 hP hΛ1 hlogs hlogL hlogLa
  have hV3 : log (V3 (R₀ * t) La h : ℝ) ≤ 2 * (R₀ : ℝ) * ((a + 1) * log 2 + 8) := by
    rw [hR₀t, hLa, hR₀k]; exact log_V3_step_le hh
  have T9 : (s : ℝ) * log (V3 (R₀ * t) La h) ≤ 2 * ((a + 1) * log 2 + 8) * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hV3 (by linarith : (0 : ℝ) ≤ s)
    linarith
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hcP := cP6_nonneg N (CK := CK) hGa
  have T1 : ((N : ℝ) + 3) * (g * h) ≤ (N + 3) * g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hhU (by positivity : (0 : ℝ) ≤ (N + 3) * g); linarith
  have T2 : log (P : ℝ) ≤ 2 * g * cP6 N CK Ga * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hF3r (by positivity : (0 : ℝ) ≤ g * cP6 N CK Ga)
    linarith
  have T3 : (s : ℝ) * (g * h) ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hshU hg0; linarith
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T8 : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    have := hRL4 _ hR₁R
    have e : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤
        (((R₀ * t : ℕ) : ℝ) + La + h + 2) * (L + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hl2.le
    linarith
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T5' : ((R₀ * t : ℕ) : ℝ) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T6 : (s : ℝ) * Bd ≤ Bd * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hsU hBd; linarith
  have T10 : ((R₀ * t : ℕ) : ℝ) * L * Hα ≤ Hα * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L hHα; linarith
  have T11 : (s : ℝ) * Hβ ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hHβ (by linarith : (0 : ℝ) ≤ s); linarith
  have T7 : (D : ℝ) * ((N + 3) * (g * h) + log P + 5 * s * (g * h) +
      s * log (V3 (R₀ * t) La h) + (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2) ≤
      D * (((N + 3) * g + 2 * g * cP6 N CK Ga + 5 * g + 2 * ((a + 1) * log 2 + 8) +
        4 * log 2) * (R₀ * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg D)
  have hU0 : (0 : ℝ) < R₀ * s := by linarith
  have HN1U := mul_lt_mul_of_pos_left HN1 hU0
  simp only [Q6, cP6] at HN1U T2 T7
  have hDg : (0 : ℝ) ≤ D * g * (R₀ * s) := by positivity
  have hlU : (0 : ℝ) ≤ log 2 * (R₀ * s) := by positivity
  have hlU' : log 2 ≤ log 2 * (R₀ * s) := le_mul_of_one_le_right hl2.le hU1
  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := s) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 hlogs hlogL hlogLa hlogBc
  have hN1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
      liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4) := by
    rw [hlog4, hlogt]
    linarith only [hM, hV, T1, T2, T3, T4, T5, T6, T9, T10, T11, T7, HN1U, hDg, hlU, hlU']
  refine ⟨hN1, ?_, ?_⟩
  ·
    have hE := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := 2 * s) (R₁ := R₀ * t)
      (P := P) (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₁1 hB hW0
      hδ hlogL hlogLa
    have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := 2 * s) (Bc := Bc)
      (R := ((R₀ * t : ℕ) : ℝ)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB (Nat.cast_nonneg _)
      hΛ1 hlog2s hlogL hlogBc
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
    rw [h2s] at hSt
    have T4' := hRL4 _ hR₁R
    have hMb1 : 1 ≤ supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) := by
      have hc : (1 : ℝ) ≤ (box3 N La L).card := by
        rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
    have hlogMb := log_nonneg hMb1
    have e1 : (s : ℝ) * log ((N : ℝ) + 1) ≤ log ((N : ℝ) + 1) * (R₀ * s) := by
      have := mul_le_mul_of_nonneg_right hsU (log_nonneg
        (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
      linarith
    have e2 : log (s : ℝ) ≤ R₀ * s := by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s); linarith
    have e3 : ((s : ℝ) + 1) * log R₀ ≤ 2 * (R₀ * s) := by
      have h1 : log (R₀ : ℝ) ≤ R₀ := log_le_self hR₀0
      have h2 : 0 ≤ log (R₀ : ℝ) := log_nonneg (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ s + 1)
      have h4 := mul_le_mul_of_nonneg_right hsr hR₀0
      linarith
    have hC0 : 0 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      positivity
    have hUC : (R₀ : ℝ) * s * Cδ6 N m a CK Ga g Bℓ ≤ R₀ * k * Cδ6 N m a CK Ga g Bℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hskr hR₀0) hC0
    have Hδ' : log δ' + R₀ * k * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by rw [hR₀k]; exact Hδ
    simp only [Cδ6, cP6] at hUC Hδ'
    rw [hlog8, hlogt, hlog4]
    rw [hlog4, hlogt] at hN1
    linarith only [hE, hSt, T1, T2, T3, T4', T5', hR₁L, hN1, hlogMb, e1, e2, e3, hUC, Hδ', hU1,
      hlU]
  ·
    set Y : ℝ := R₀ * k
    have hY : (R₀ : ℝ) * s ≤ Y := mul_le_mul_of_nonneg_left hskr hR₀0
    have hC1 : 1 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      have : (0 : ℝ) ≤ (N + 19 + 2 * cP6 N CK Ga) * g := by positivity
      have : (0 : ℝ) ≤ (2 * m + 1) * a * log 2 := by positivity
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) hBℓ]
    have Hδ' : log δ' + Y * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by
      simp only [Y]; rw [hR₀k]; exact Hδ
    have hY0 : 0 ≤ Y := by linarith
    have hδle : δ' ≤ exp (-Y) := by
      rw [← exp_log hδ]
      have := le_mul_of_one_le_right hY0 hC1
      exact exp_le_exp.mpr (by linarith)
    have hYe : Y * exp (-Y) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp Y]
    calc ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ Y * δ' :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ ≤ Y * exp (-Y) := mul_le_mul_of_nonneg_left hδle hY0
      _ ≤ 1 := hYe
end Matveev.Baker
end
section
open Real Finset
namespace Matveev.Baker
lemma le_exp_of_log_le {X B : ℝ} (hX : 0 < X) (h : log X ≤ B) : X ≤ exp B := by
  rw [← exp_log hX]; exact exp_le_exp.mpr h
lemma log_fracScale_le {N e h L l δ : ℕ} {G : ℝ} (hδ : 0 < δ) (hδG : (δ : ℝ) ≤ G) :
    log (fracScale N e h L l δ : ℝ) ≤
      (L + 1) * ((e + 1) * h * log 2) + (N + 1) * (l * L) * log G := by
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  have hT0 : (0 : ℝ) < twoFact h := by exact_mod_cast twoFact_pos h
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  unfold fracScale
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h1 : log (twoFact h : ℝ) ≤ h * log 2 := by
    rw [← log_pow]; exact log_le_log hT0 hT
  have h2 : log (δ : ℝ) ≤ log G := log_le_log hδ0 hδG
  have hl2 := log_two_pos'
  push_cast
  have e1 : ((L : ℝ) + 1) * (h * (e * log 2) + log (twoFact h)) ≤
      (L + 1) * ((e + 1) * h * log 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have e2 : ((N : ℝ) + 1) * (l * L) * log δ ≤ (N + 1) * (l * L) * log G :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith
lemma log_fracA_le (e h l La L : ℕ) :
    log (fracA e h l La L) ≤
      (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / 2 ^ e + La + 1) + h + 1)) := by
  unfold fracA
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  have hc : (⌈(l : ℝ) / 2 ^ e + La⌉₊ : ℝ) ≤ (l : ℝ) / 2 ^ e + La + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl2 := log_two_pos'
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith
noncomputable def Z9 (N : ℕ) (Dp e L Yc k g cP Ga : ℝ) : ℝ :=
  ((L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga) +
    Dp * ((N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
      (N + 1) * (Yc * L) * log Ga)
noncomputable def CE9 (N : ℕ) (L T ρ m a k g cP Bℓ : ℝ) : ℝ :=
  log 2 + T * log (N + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
    ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) + 2 + T + ρ + T * ρ +
    T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))
noncomputable def CF9 (N : ℕ) (L Yc k g cP Bℓ : ℝ) : ℝ :=
  (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) + Yc / k * ((N + 1) * L * Bℓ) +
    log 2 + Yc / k * L
lemma log_three_lt_two : log (3 : ℝ) < 2 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith
set_option maxHeartbeats 2000000 in
theorem lemma7_numerics {N D a m h J Yc l P δa : ℕ} {La L T R₀ t e k : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hT : T = 2 ^ (a * mexp N m - J)) (hR₀ : R₀ = h * 2 ^ (a * J)) (ht : t = 2 ^ a)
    (he : e = a * mexp N m) (hk : k = 2 ^ e)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ J) (hJ : J ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ g δ' CK Ga : ℝ} (hδa : 0 < δa) (hδGa : (δa : ℝ) ≤ Ga) (hg : 1 ≤ g) (hB : 1 ≤ Bc)
    (hBcg : log Bc ≤ g * h) (hBℓ : 0 ≤ Bℓ) (hP : 1 ≤ P)
    (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga) (hGa : 1 ≤ Ga)
    (hl : l ≤ h * Yc) (hYc : (Yc : ℝ) ≤ (k : ℝ) * 2 ^ (a * (J + 1)))
    (HN9 : Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        (N + 3) * g + g * k * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * J) * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (hδ : 0 < δ')
    (Hδ9 : log δ' + h * (Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        CE9 N L T ((2 : ℝ) ^ (a * J)) m a k g (cP6 N CK Ga) Bℓ +
        CF9 N L Yc k g (cP6 N CK Ga) Bℓ + 4) ≤ 0) :
    fracScale N e h L l δa * (smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (D * (k * D) ^ (N + 1)) < 1 ∧
    (R₀ : ℝ) * L * δ' ≤ 1 ∧ (l : ℝ) / k ≤ R₀ * t ∧ (l : ℝ) / k * L * δ' ≤ 1 := by
  obtain ⟨hLk, hTk, -, htL, -⟩ := params_nat (N := N) (K := J - 1) h ha hm (by omega)
  rw [show J - 1 + 1 = J by omega] at hTk htL
  rw [← hL] at hLk htL
  rw [← hT] at hTk htL
  rw [← ht] at htL
  rw [← he, ← hk] at hLk hTk
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  set ρ : ℝ := (2 : ℝ) ^ (a * J) with hρ
  set D' : ℕ := D * (k * D) ^ (N + 1) with hD'
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hρ1 : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hR₀ρ : (R₀ : ℝ) = h * ρ := by rw [hR₀, hρ]; push_cast; ring
  have hkr : (k : ℝ) = 2 ^ (a * mexp N m) := by rw [hk, he]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by rw [hkr]; exact one_le_pow₀ (by norm_num)
  have hLkr : (L : ℝ) + 1 ≤ k := by exact_mod_cast hLk
  have hTkr : (T : ℝ) ≤ k := by exact_mod_cast hTk
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ T := by exact_mod_cast htL
  have hlogk : log (k : ℝ) ≤ h := by rw [hkr, log_pow]; exact hkh
  have her : (e : ℝ) * log 2 ≤ h := by
    have : (e : ℝ) = ((a * mexp N m : ℕ) : ℝ) := by rw [he]
    rw [this]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogT : log (T : ℝ) ≤ g * h := ((log_le_log (by linarith) hTkr).trans hlogk).trans hgh
  have hlr : (l : ℝ) ≤ h * Yc := by exact_mod_cast hl
  have hYc0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk : (l : ℝ) / k ≤ h * (Yc / k) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlr hk0.le
  have hlk0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hGa0 : 0 ≤ log Ga := log_nonneg hGa
  have hDp0 : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * T := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity
  set Zs : ℝ := (L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga with hZs
  set Zh : ℝ := (N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
    (N + 1) * (Yc * L) * log Ga with hZh
  have hS : log (fracScale N e h L l δa : ℝ) ≤ h * Zs := by
    refine (log_fracScale_le hδa hδGa).trans ?_
    have e1 : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
    rw [hZs]; linarith only [e1]
  have hH : log (fracHouse N e h l La L P Ga) ≤ h * Zh := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hA1 := one_le_fracA e h l La L
    unfold fracHouse
    rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    have e1 := log_card_box3_le (N := N) hlogLa hlogL
    have e2 := log_fracA_le e h l La L
    have hke : (2 : ℝ) ^ e = k := by rw [hk]; push_cast; ring
    rw [hke] at e2
    have e3 : (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / k + La + 1) + h + 1)) ≤
        h * ((L + 1) * (log 2 * (e + 5 + Yc / k))) := by
      have : (e : ℝ) * h + h + ((l : ℝ) / k + La + 1) + h + 1 ≤ h * (e + 5 + Yc / k) := by
        linarith only [hlk, hLar, hhr]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hl2.le)
        (by positivity : (0 : ℝ) ≤ L + 1)
      linarith
    have e4 : (((N + 1) * (l * L) : ℕ) : ℝ) * log Ga ≤ h * ((N + 1) * (Yc * L) * log Ga) := by
      push_cast
      have : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
      linarith
    have e5 : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
    have e6 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    rw [hZh]; linarith only [e1, e2, e3, e4, e5, e6]
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa)))
  have hC0 : (0 : ℝ) < fracScale N e h L l δa := by
    have : 0 < fracScale N e h L l δa := by
      unfold fracScale
      exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
        (twoFact_pos h))) (Nat.pow_pos hδa)
    exact_mod_cast this
  have hLiou : (fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D' ≤
      exp (h * Z9 N (D' : ℝ) e L Yc k g cP Ga) := by
    have e1 := le_exp_of_log_le hC0 hS
    have e2 : fracHouse N e h l La L P Ga ^ D' ≤ exp (D' * (h * Zh)) := by
      rw [← exp_log (by positivity : 0 < fracHouse N e h l La L P Ga ^ D'), log_pow]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hDp0)
    calc _ ≤ exp (h * Zs) * exp (D' * (h * Zh)) :=
          mul_le_mul e1 e2 (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; unfold Z9; rw [← hZs, ← hZh]; ring
  set Z := Z9 N (D' : ℝ) e L Yc k g cP Ga with hZdef
  set CE := CE9 N L T ρ m a k g cP Bℓ with hCEdef
  set CF := CF9 N L Yc k g cP Bℓ with hCFdef
  have hN1 : 0 ≤ log ((N : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hZ0 : 0 ≤ Z := by rw [hZdef]; unfold Z9; positivity
  have hCE0 : 0 ≤ CE := by rw [hCEdef]; unfold CE9; positivity
  have hCF0 : 0 ≤ CF := by rw [hCFdef]; unfold CF9; positivity
  have hlogP' : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hlog3 := log_three_lt_two
  have hU : (R₀ : ℝ) * T = h * (ρ * T) := by rw [hR₀ρ]; ring
  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) with hMb
  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := 0) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 (by simp; linarith) hlogL hlogLa hBcg
  push_cast at hM
  have hMb1 : 1 ≤ Mb := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * T) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * T) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have hq0 : (0 : ℝ) < 4 / (t : ℝ) ^ m := by positivity
  set A₁ := Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * T) with hA₁
  have hA₁0 : 0 < A₁ := by rw [hA₁]; have : (0 : ℝ) < Mb := by linarith
                           positivity
  have hlogA₁ : log A₁ = log Mb + R₀ * T * (2 * log 2 - m * (a * log 2)) := by
    rw [hA₁, log_mul (by linarith) (by positivity), log_pow, log_div (by norm_num) (by positivity),
      log_pow, hlog4, hlogt]
    push_cast; ring
  have HN9h := mul_lt_mul_of_pos_left HN9 hh0
  have hE1 : h * Z + log A₁ < -log 3 := by
    rw [hlogA₁]
    have e1 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    have e2 : (R₀ : ℝ) * T * (2 * log 2 - m * (a * log 2)) =
        h * (ρ * T * (2 * log 2 - m * (a * log 2))) := by rw [hU]; ring
    have e3 : 4 * log 2 * (R₀ * T) = h * (ρ * T * (4 * log 2)) := by rw [hU]; ring
    have e4 : (N + 1) * Bℓ * (R₀ * T) = h * (ρ * T * ((N + 1) * Bℓ)) := by rw [hU]; ring
    have e5 : h * (ρ * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) =
        h * (ρ * T * (m * (a * log 2))) - h * (ρ * T * (6 * log 2)) -
          h * (ρ * T * ((N + 1) * Bℓ)) := by ring
    linarith only [hM, T4, T5, hlogP', HN9h, e1, e2, e3, e4, e5, hhr, hlog3]
  set ε := epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' with hεdef
  have hR₀1 : 1 ≤ R₀ := le_trans hh hhR₀
  have hε := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := T) (R₁ := R₀) (P := P)
    (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₀1 hB hW0 hδ hlogL
    hlogLa
  have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := T) (Bc := Bc) (R := (R₀ : ℝ))
    (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB hR₀0 hΛ1 hlogT hlogL hBcg
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold epsB
    have hS1 := one_le_stBound La L h T hB (R := (R₀ : ℝ)) (mul_nonneg hR₀0 hW0)
      (Wb := (N + 1) * L * Bℓ)
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have : (0 : ℝ) < stBound La L h T Bc R₀ ((N + 1) * L * Bℓ) := by linarith
    have : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
    positivity
  set c8 : ℝ := 8 * exp 1 * (t : ℝ) ^ (m + 1) with hc8
  set A₂ := 2 * (((N : ℝ) + 1) ^ T * ε * T * R₀ * (R₀ * c8 ^ R₀) ^ T) with hA₂
  have hR₀pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
  have hlogA₂ : log A₂ = log 2 + (T * log ((N : ℝ) + 1) + log ε + log T + log R₀ +
      T * (log R₀ + R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2)))) := by
    have hlc : log c8 = 3 * log 2 + 1 + (m + 1) * (a * log 2) := by
      rw [hc8, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
        log_exp, log_pow, hlog8, hlogt]
      push_cast; ring
    rw [hA₂, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_pow, hlc]
  have f6 : ((R₀ : ℝ) + La + h + 2) * (L + 1) * log 2 ≤ h * (8 * log 2 * ρ * L) := by
    have e1 : (R₀ : ℝ) + La + h + 2 ≤ 4 * R₀ := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : ((R₀ : ℝ) + La + h + 2) * (L + 1) ≤ 4 * R₀ * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have e4 : 4 * (R₀ : ℝ) * (2 * L) * log 2 = h * (8 * log 2 * ρ * L) := by rw [hR₀ρ]; ring
    linarith
  have f1 : (T : ℝ) * log ((N : ℝ) + 1) ≤ h * (T * log ((N : ℝ) + 1)) :=
    le_mul_of_one_le_left (by positivity) hhr
  have f2 : log (T : ℝ) ≤ h * T := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ T) hhr
    linarith
  have f3 : log (R₀ : ℝ) ≤ h * ρ := by rw [← hR₀ρ]; exact log_le_self hR₀0
  have f4 : (T : ℝ) * log R₀ ≤ h * (T * ρ) := by
    have := mul_le_mul_of_nonneg_left f3 (by linarith : (0 : ℝ) ≤ T); linarith
  have f5 : (T : ℝ) * (R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) =
      h * (T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) := by rw [hR₀ρ]; ring
  have f7 : (R₀ : ℝ) * ((N + 1) * L * Bℓ) = h * (ρ * L * ((N + 1) * Bℓ)) := by rw [hR₀ρ]; ring
  have f8 : (R₀ : ℝ) * L = h * (ρ * L) := by rw [hR₀ρ]; ring
  have f9 : log 2 ≤ h * log 2 := le_mul_of_one_le_left hl2.le hhr
  have f11 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
  have f12 : 8 * (T : ℝ) * (g * h) = h * (8 * T * g) := by ring
  have hE2 : log A₂ ≤ log δ' + h * CE := by
    rw [hlogA₂, hCEdef]
    unfold CE9
    linarith only [hε, hSt, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f12, hlogP', hhr]
  have hE3 : fracErrBound N La L h k l P Bℓ δ' ≤ δ' * exp (h * CF) := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hcard := log_card_box3_le (N := N) hlogLa hlogL
    set x : ℝ := (l : ℝ) / k * L with hx
    have hx0 : 0 ≤ x := by positivity
    have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
    set E : ℕ := (⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1) with hE
    set F : ℝ := (l : ℝ) / k * ((N + 1) * L * Bℓ) with hF
    have hY : (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x) ≤
        exp (log ((box3 N La L).card : ℝ) + log P + E * log 2 + F + log 2 + x) := by
      have h2E : (2 : ℝ) ^ E = exp (E * log 2) := by
        rw [← log_pow, exp_log (by positivity)]
      have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
      rw [exp_add, exp_add, exp_add, exp_add, exp_add, exp_log hc, exp_log hP0,
        exp_log (by norm_num : (0 : ℝ) < 2), ← h2E]
      have hb : (0 : ℝ) ≤ (box3 N La L).card * P * 2 ^ E * exp F * 2 := by positivity
      calc (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)
          = ((box3 N La L).card * P * 2 ^ E * exp F * 2) * x := by ring
        _ ≤ ((box3 N La L).card * P * 2 ^ E * exp F * 2) * exp x :=
            mul_le_mul_of_nonneg_left hxe hb
    have hEb : (E : ℝ) * log 2 ≤ h * ((Yc / k + 4) * ((L + 1) * log 2)) := by
      have hceil : (⌈(l : ℝ) / k⌉₊ : ℝ) ≤ (l : ℝ) / k + 1 :=
        (Nat.ceil_lt_add_one hlk0).le
      have e1 : (⌈(l : ℝ) / k⌉₊ : ℝ) + La + h + 1 ≤ h * (Yc / k + 4) := by
        have : (0 : ℝ) ≤ h * (Yc / k) := by positivity
        linarith
      rw [hE]; push_cast
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1
        (by positivity : (0 : ℝ) ≤ L + 1)) hl2.le
      linarith
    have hFb : F ≤ h * (Yc / k * ((N + 1) * L * Bℓ)) := by
      rw [hF]
      have := mul_le_mul_of_nonneg_right hlk hW0
      linarith
    have hxb : x ≤ h * (Yc / k * L) := by
      rw [hx]
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      linarith
    have heq : fracErrBound N La L h k l P Bℓ δ' =
        δ' * ((box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)) := by
      unfold fracErrBound; rw [hx, hE, hF]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (hY.trans (exp_le_exp.mpr ?_)) hδ.le
    rw [hCFdef]; unfold CF9
    linarith only [hcard, hlogP', hEb, hFb, f9, hxb, f11]
  have hδle : log δ' ≤ -(h * (Z + CE + CF + 4)) := by linarith only [Hδ9]
  have h13 : exp (-log 3) = 1 / 3 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hP1 : exp (h * Z) * A₁ < 1 / 3 := by
    rw [← exp_log hA₁0, ← exp_add, ← h13]; exact exp_lt_exp.mpr hE1
  have hP2 : exp (h * Z) * A₂ < 1 / 3 := by
    have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
    rw [← exp_log hA₂0, ← exp_add, ← h13]
    refine exp_lt_exp.mpr ?_
    have h0 : 0 ≤ h * CF := by positivity
    have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
    linarith only [hE2, hδle, h0, h1, hhr, hlog3]
  have hP3 : exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' < 1 / 3 := by
    calc exp (h * Z) * fracErrBound N La L h k l P Bℓ δ'
        ≤ exp (h * Z) * (δ' * exp (h * CF)) :=
          mul_le_mul_of_nonneg_left hE3 (exp_pos _).le
      _ = exp (h * Z + log δ' + h * CF) := by
          rw [exp_add, exp_add, exp_log hδ]; ring
      _ < 1 / 3 := by
          rw [← h13]; refine exp_lt_exp.mpr ?_
          have h0 : 0 ≤ h * CE := by positivity
          have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
          linarith only [hδle, h0, h1, hhr, hlog3]
  have hErr0 : 0 ≤ fracErrBound N La L h k l P Bℓ δ' := by
    unfold fracErrBound; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' = A₁ + A₂ := by
      unfold smallFracBound; rfl
    rw [hsum]
    have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
    calc (fracScale N e h L l δa : ℝ) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') *
          fracHouse N e h l La L P Ga ^ D'
        = ((fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D') *
            (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') := by ring
      _ ≤ exp (h * Z) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') :=
          mul_le_mul_of_nonneg_right hLiou (by positivity)
      _ = exp (h * Z) * A₁ + exp (h * Z) * A₂ +
            exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' := by ring
      _ < 1 := by linarith only [hP1, hP2, hP3]
  ·
    have hY : (R₀ : ℝ) * L ≤ h * CE := by
      rw [f8, hCEdef]; unfold CE9
      have : 0 ≤ ρ * L * (8 * log 2 + (N + 1) * Bℓ) := by positivity
      have h1 : ρ * L ≤ CE9 N L T ρ m a k g cP Bℓ := by
        unfold CE9
        have : (0 : ℝ) ≤ log 2 + T * log ((N : ℝ) + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
            2 + T + ρ + T * ρ + T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2)) := by positivity
        have : ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) =
            ρ * L * (8 * log 2 + (N + 1) * Bℓ) + ρ * L := by ring
        linarith
      unfold CE9 at h1
      exact mul_le_mul_of_nonneg_left h1 hh0.le
    have hδ1 : δ' ≤ exp (-(h * CE)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CF := by positivity
      linarith
    have hye : h * CE * exp (-(h * CE)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CE)]
    calc (R₀ : ℝ) * L * δ' ≤ h * CE * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CE * exp (-(h * CE)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye
  ·
    have hYk : (Yc : ℝ) / k ≤ ρ * t := by
      rw [div_le_iff₀ hk0, ht, hρ]
      push_cast
      calc (Yc : ℝ) ≤ k * 2 ^ (a * (J + 1)) := hYc
        _ = 2 ^ (a * J) * 2 ^ a * k := by rw [mul_add, mul_one, pow_add]; ring
    calc (l : ℝ) / k ≤ h * (Yc / k) := hlk
      _ ≤ h * (ρ * t) := mul_le_mul_of_nonneg_left hYk hh0.le
      _ = R₀ * t := by rw [hR₀ρ]; ring
  ·
    have hY : (l : ℝ) / k * L ≤ h * CF := by
      have h1 : (Yc : ℝ) / k * L ≤ CF := by
        rw [hCFdef]; unfold CF9
        have : (0 : ℝ) ≤ (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) +
            Yc / k * ((N + 1) * L * Bℓ) + log 2 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      have := mul_le_mul_of_nonneg_left h1 hh0.le
      linarith
    have hδ1 : δ' ≤ exp (-(h * CF)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CE := by positivity
      linarith
    have hye : h * CF * exp (-(h * CF)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CF)]
    calc (l : ℝ) / k * L * δ' ≤ h * CF * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CF * exp (-(h * CF)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye
end Matveev.Baker
end
section
open Real Finset Height NumberField
namespace Matveev.Baker
lemma siegelP_bound {N a m h La L : ℕ} {Ga Gb CK g : ℝ} (hLa : La = h - 1)
    (hL : L = 2 ^ (a * (mexp N m - 2 * m))) (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g) (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hGbg : log Gb ≤ g * h) :
    1 ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m))) ∧
    log (((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m)))) ≤
      g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga := by
  obtain ⟨hLk, -, -, -, -⟩ := params_nat (N := N) (K := 0) h ha hm (by
    have : a ≤ a * (m - 1) := Nat.le_mul_of_pos_right a (by omega)
    omega)
  rw [← hL] at hLk
  have hkk : (((2 ^ (a * mexp N m) : ℕ)) : ℝ) = (2 : ℝ) ^ (a * mexp N m) := by push_cast; ring
  rw [← hkk]
  set k : ℕ := 2 ^ (a * mexp N m) with hk
  set HB := houseBound3 N Ga Gb La L h h k with hHB
  have hHB1 : 1 ≤ HB := one_le_houseBound3 hGa hGb La L h h k
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hkr : ((L : ℝ) + 1) ≤ k := by exact_mod_cast hLk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hlogk : log (k : ℝ) ≤ h := by rw [hk]; push_cast; rw [log_pow]; exact hkh
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hkr).trans hlogk).trans hgh
  have hlogk' : log (k : ℝ) ≤ g * h := hlogk.trans hgh
  have hmax1 : 1 ≤ max 1 (CK * HB) := le_max_left _ _
  refine ⟨?_, ?_⟩
  · rw [hLar]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hhr (one_le_pow₀ (by linarith))) hmax1
  have hmaxle : max 1 (CK * HB) ≤ max 1 CK * HB :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hHB1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hlogmax : log (max 1 (CK * HB)) ≤ log (max 1 CK) + log HB := by
    rw [← log_mul (by positivity) (by linarith)]
    exact log_le_log (by linarith) hmaxle
  have hHBb := log_houseBound3_le (N := N) (La := La) (L := L) (h := h) (R := h) (T := k)
    (Λ := g * h) hGa hGb hΛ1 hlogk' hlogL hGbg
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  have hV : log (V3 h La h : ℝ) ≤ 18 * h := by
    have hV0 := log_V3_le h La h (by omega)
    rw [show (La : ℝ) + h = 2 * h - 1 by linarith] at hV0
    have hc0 : (0 : ℝ) < 2 * h - 1 := by linarith
    have hr : ((h : ℝ) + (2 * h - 1)) / (2 * h - 1) ≤ 2 := by
      rw [div_le_iff₀ hc0]; linarith
    have hl := log_le_log (by positivity) hr
    have hl0 : 0 ≤ log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) :=
      log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
    have e : (2 * (h : ℝ) - 1) * (log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) + 8) ≤
        (2 * h - 1) * 9 := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    linarith
  have hkV : (k : ℝ) * log (V3 h La h) ≤ 18 * (h * k) := by
    have := mul_le_mul_of_nonneg_left hV (by linarith : (0 : ℝ) ≤ k); linarith
  have h3 : ((h : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 3 * (h * k) := by
    rw [show (h : ℝ) + La + h + 1 = 3 * h by linarith]
    have e1 := mul_le_mul_of_nonneg_left hkr (by positivity : (0 : ℝ) ≤ 3 * h)
    have e2 : 3 * (h : ℝ) * (L + 1) * log 2 ≤ 3 * h * (L + 1) :=
      mul_le_of_le_one_right (by positivity) hl2.le
    linarith
  have hlGa : 0 ≤ log Ga := log_nonneg hGa
  have F1 : g * h ≤ g * h * k := le_mul_of_one_le_right (by linarith) hk1
  have F2 : (h : ℝ) * k ≤ g * h * k := by
    have := mul_le_mul_of_nonneg_right hgh (by linarith : (0 : ℝ) ≤ k); linarith
  have h4 : ((N : ℝ) + 1) * (h * L) * log Ga ≤ (N + 1) * log Ga * (g * h * k) := by
    have e1 : (h : ℝ) * L ≤ g * h * k :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans F2
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (N + 1) * log Ga)
    linarith
  have hlc : 0 ≤ log (max 1 CK) := log_nonneg (le_max_left _ _)
  have F3 : log (max 1 CK) ≤ log (max 1 CK) * (g * h * k) :=
    le_mul_of_one_le_right hlc (by linarith)
  have F4 : ((N : ℝ) + 2) * log ((L : ℝ) + 1) ≤ (N + 2) * (g * h * k) :=
    mul_le_mul_of_nonneg_left (hlogL.trans F1) (by positivity)
  have hlogh : log (h : ℝ) ≤ g * h * k := (log_le_self (by linarith)).trans (hgh.trans F1)
  have F5 : 7 * (k : ℝ) * (g * h) = 7 * (g * h * k) := by ring
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    hLar]
  push_cast
  unfold cP6
  linarith
lemma count_ok {N D a m h La L : ℕ} (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hh : 1 ≤ h) (hu : D + N + 2 ≤ a * m) :
    2 * (h * (2 ^ (a * mexp N m) + 1) ^ (N + 1) * D) ≤ (La + 1) * (L + 1) ^ (N + 2) := by
  have hLa1 : La + 1 = h := by omega
  rw [hLa1, hL]
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  rw [hLe]
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  have hV' : W - 2 * u = (8 * N + 6) * u := by
    have : 8 * (N + 1) * u = (8 * N + 6) * u + 2 * u := by ring
    omega
  rw [hV']
  have hexp : D + 1 + (W + 1) * (N + 1) ≤ (8 * N + 6) * u * (N + 2) := by
    rw [hw8]; nlinarith [Nat.zero_le (N * u)]
  have h2D : 2 * D ≤ 2 ^ (D + 1) := by
    have := Nat.lt_two_pow_self (n := D); rw [pow_succ]; omega
  have hW1 : (2 ^ W + 1) ^ (N + 1) ≤ 2 ^ ((W + 1) * (N + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := W); omega) _
  calc 2 * (h * (2 ^ W + 1) ^ (N + 1) * D) = h * ((2 * D) * (2 ^ W + 1) ^ (N + 1)) := by ring
    _ ≤ h * (2 ^ (D + 1) * 2 ^ ((W + 1) * (N + 1))) := by gcongr
    _ = h * 2 ^ (D + 1 + (W + 1) * (N + 1)) := by rw [← pow_add]
    _ ≤ h * 2 ^ ((8 * N + 6) * u * (N + 2)) := by gcongr <;> norm_num
    _ = h * (2 ^ ((8 * N + 6) * u)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ h * (2 ^ ((8 * N + 6) * u) + 1) ^ (N + 2) := by gcongr; omega
lemma Cδ6_nonneg (N m a : ℕ) {CK Ga g Bℓ : ℝ} (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hBℓ : 0 ≤ Bℓ) :
    0 ≤ Cδ6 N m a CK Ga g Bℓ := by
  unfold Cδ6
  have := cP6_nonneg N (CK := CK) hGa
  have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] : (1 : ℝ) ≤ (N : ℝ) + 1)
  have := log_two_pos'
  positivity
namespace AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}
theorem lemma6 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      ∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J)) := by
  classical
  set D := Module.finrank ℚ K with hD
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hHα0 : 0 ≤ Hα := (add_nonneg (zero_le_logHeight₁ _)
    (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)).trans hHα
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  have hu : D + N + 2 ≤ a * m := by
    have hcP := cP6_nonneg N (CK := siegelConst K) hGa
    have hX : (D : ℝ) + N + 2 ≤ (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) := by
      have : (0 : ℝ) ≤ D * (N + 11 + 2 * cP6 N (siegelConst K) Ga) := by positivity
      nlinarith
    have hXg : (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) ≤
        (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) * g :=
      le_mul_of_one_le_right (by positivity) hg
    have hQ : (D : ℝ) + N + 2 ≤ Q6 D N (siegelConst K) Ga g Bℓ Bd Hα := by
      unfold Q6
      have : (0 : ℝ) ≤ (4 * D + 8) * log 2 := by positivity
      have : (0 : ℝ) ≤ (N + 1) * Bℓ := by positivity
      linarith
    have h0 : (0 : ℝ) ≤ 2 * (D + 1) * ((a + 1) * log 2 + 8) := by positivity
    have hma : (m : ℝ) * a * log 2 ≤ m * a :=
      mul_le_of_le_one_right (by positivity) hl2.le
    have : ((D + N + 2 : ℕ) : ℝ) < ((m * a : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.mp this
    rw [mul_comm] at this
    omega
  obtain ⟨p, hp0, hpb, hvan0⟩ := exists_p_proxies_vanish (A := A) hδa hδb hGa hδGa hGb hδGb
    iα iαn iβ iβ₀ gα gαn gβ gβ₀ (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h (2 ^ (a * mexp N m))
    (count_ok rfl rfl hh hu)
  obtain ⟨hPr1, hlogPr⟩ := siegelP_bound (N := N) (CK := siegelConst K) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) rfl rfl ha hm hh hkh hg hGa hGb hGbg
  set Preal := (((h - 1 : ℕ) : ℝ) + 1) * (((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) + 1) ^ (N + 2) *
    max 1 (siegelConst K * houseBound3 N Ga Gb (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h
      (2 ^ (a * mexp N m))) with hPreal
  set P := ⌊Preal⌋₊ with hPdef
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; exact hPr1)
  have hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga :=
    (log_le_log (by exact_mod_cast hP1) (Nat.floor_le (by linarith))).trans hlogPr
  have hpP : ∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P :=
    fun i _ ↦ Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hpb i)
  refine ⟨p, P, hp0, hP1, hlogP, hpP, ?_⟩
  have hL1 : 1 ≤ 2 ^ (a * (mexp N m - 2 * m)) := Nat.one_le_two_pow
  have ht2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have hC0 := Cδ6_nonneg N m a (CK := siegelConst K) (g := g) hGa (by linarith) hBℓ
  have hw : a * (m - 1) ≤ a * mexp N m := Nat.mul_le_mul_left a
    ((Nat.sub_le m 1).trans (by unfold mexp; exact Nat.le_mul_of_pos_left m (by positivity)))
  intro J
  induction J with
  | zero =>
    intro _
    have e : h * 2 ^ (a * 0) = h := by simp
    rw [e, Nat.sub_zero]
    exact hvan0
  | succ J ih =>
    intro hJ1
    have hvanJ := ih (by omega)
    have hK : J + 1 ≤ a * (m - 1) := by omega
    have HδJ : log δ' + h * 2 ^ (a * J) * 2 ^ (a * mexp N m) *
        Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
      have e1 : (2 : ℝ) ^ (a * J) ≤ 2 ^ (a * Jmax) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left a (by omega))
      have e2 : (h : ℝ) * 2 ^ (a * J) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ ≤
          h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ := by
        gcongr
      linarith
    obtain ⟨N1, N3, hsm⟩ := lemma6_numerics (N := N) (D := D) (K := J) (P := P)
      (La := h - 1) (L := 2 ^ (a * (mexp N m - 2 * m))) (s := 2 ^ (a * mexp N m - (J + 1)))
      (R₀ := h * 2 ^ (a * J)) (t := 2 ^ a) rfl rfl rfl rfl rfl ha hm hh hK hkh hg hB hBcg hBℓ
      hBd hHα0 hHβg hGa hP1 hlogP HN1 hδ HδJ
    have h2s : 2 * 2 ^ (a * mexp N m - (J + 1)) = 2 ^ (a * mexp N m - J) := by
      rw [← pow_succ']; congr 1; omega
    have hR : h * 2 ^ (a * J) * 2 ^ a = h * 2 ^ (a * (J + 1)) := by
      rw [mul_add, mul_one, pow_add, mul_assoc]
    rw [← hR]
    refine proxVanish_step_explicit hℓ hℓn hL1 hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0 hlog hHα hHβ₀
      hHβ hΛ hδ hP1 hpP (R₀ := h * 2 ^ (a * J)) (s := 2 ^ (a * mexp N m - (J + 1)))
      (t := 2 ^ a) (m := m) (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow ht2
      hm (by rw [h2s]; exact hvanJ) hsm N1 N3
end AlgData
end Matveev.Baker
end
section
open Real Finset Height NumberField
namespace Matveev.Baker.AlgData
variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}
theorem lemma7 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax Yc : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ Jmax)
    (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0)
    (hYc : (Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1)))
    (HN9 : Z9 N ((Module.finrank ℚ K * (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) :
          ℝ) (a * mexp N m : ℕ) (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N (siegelConst K) Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (Hδ9 : log δ' + h * (Z9 N ((Module.finrank ℚ K *
          (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        CE9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) (2 ^ (a * mexp N m - Jmax) : ℕ)
          ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * mexp N m) : ℕ) g (cP6 N (siegelConst K) Ga) Bℓ +
        CF9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Bℓ + 4) ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      (∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J))) ∧
      ∀ l ≤ h * Yc, ξFrac (box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m)))) p h
        (2 ^ (a * mexp N m)) l (fun r ↦ Complex.exp (ℓ r / (2 ^ (a * mexp N m) : ℕ)))
        (Complex.exp (ℓn / (2 ^ (a * mexp N m) : ℕ))) = 0 := by
  obtain ⟨p, P, hp0, hP1, hlogP, hpP, hvan⟩ := lemma6 hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0
    hlog hHα hHβ₀ hHβ hΛ hδ hδa hδb hGa hδGa hGb hδGb iα iαn iβ iβ₀ gα gαn gβ gβ₀ ha hm hh hJ
    hkh hg hBcg hGbg hHβg HN1 Hδ
  refine ⟨p, P, hp0, hP1, hlogP, hpP, hvan, fun l hl ↦ ?_⟩
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  obtain ⟨hnum, hsmall, hlk, hsmall'⟩ := lemma7_numerics (N := N) (D := Module.finrank ℚ K)
    (J := Jmax) (Yc := Yc) (l := l) (P := P) (δa := δa) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) (T := 2 ^ (a * mexp N m - Jmax))
    (R₀ := h * 2 ^ (a * Jmax)) (t := 2 ^ a) (e := a * mexp N m) (k := 2 ^ (a * mexp N m))
    rfl rfl rfl rfl rfl rfl rfl ha hm hh hJ1 hJ hkh hδa hδGa hg hB hBcg hBℓ hP1 hlogP hGa hl hYc
    HN9 hδ Hδ9
  exact ξFrac_eq_zero hℓ hℓn hδa hδGa iα iαn gα gαn rfl hP1 hpP hB hβc hβ₀c hℓc hℓB hℓnB hlt hΛ
    hδ (hvan Jmax le_rfl) le_rfl (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha) hm hsmall hlk hsmall' hnum
end Matveev.Baker.AlgData
end
section
open Polynomial Finset
namespace Matveev
variable {K : Type*} [Field K]
noncomputable def euler (R : K[X]) : K[X] := X * derivative R
lemma coeff_euler_iterate (m : ℕ) (R : K[X]) (j : ℕ) :
    (euler^[m] R).coeff j = (j : K) ^ m * R.coeff j := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', euler]
    rcases j with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative, ih]
      push_cast
      ring
lemma natDegree_euler_iterate_le (m : ℕ) (R : K[X]) : (euler^[m] R).natDegree ≤ R.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_euler_iterate, coeff_eq_zero_of_natDegree_lt hN, mul_zero]
lemma eval_euler_iterate (m : ℕ) (R : K[X]) (w : K) :
    (euler^[m] R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * (j : K) ^ m * w ^ j := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_euler_iterate_le m R))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_euler_iterate]; ring
noncomputable def twist (P R : K[X]) : K[X] :=
  ∑ m ∈ range (P.natDegree + 1), C (P.coeff m) * euler^[m] R
lemma eval_twist (P R : K[X]) (w : K) :
    (twist P R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * P.eval (j : K) * w ^ j := by
  simp only [twist, eval_finsetSum, eval_mul, eval_C, eval_euler_iterate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl fun m _ ↦ by ring
lemma euler_root (e : ℕ) (w : K) (G : K[X]) :
    euler ((X - C w) ^ (e + 1) * G) =
      (X - C w) ^ e * (X * (C ((e : K) + 1) * G + (X - C w) * derivative G)) := by
  unfold euler
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, Nat.add_sub_cancel]
  rw [pow_succ]
  push_cast
  simp only [C_add, C_1, map_natCast]
  ring
lemma euler_iterate_root (e : ℕ) (w : K) (G : K[X]) :
    ∀ m ≤ e, ∃ G' : K[X], euler^[m] ((X - C w) ^ e * G) = (X - C w) ^ (e - m) * G' ∧
      G'.eval w = (e.descFactorial m : K) * w ^ m * G.eval w := by
  intro m
  induction m with
  | zero => intro _; exact ⟨G, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨G', hG', hG'w⟩ := ih (by omega)
    refine ⟨X * (C (((e - m - 1 : ℕ) : K) + 1) * G' + (X - C w) * derivative G'), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hG', show e - m = (e - m - 1) + 1 by omega, euler_root,
        show e - (m + 1) = e - m - 1 by omega, show e - m - 1 + 1 - 1 = e - m - 1 by omega]
    · rw [eval_mul, eval_X, eval_add, eval_mul, eval_C, hG'w, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, add_zero, Nat.descFactorial_succ]
      have : ((e - m - 1 : ℕ) : K) + 1 = ((e - m : ℕ) : K) := by
        rw [show e - m = (e - m - 1) + 1 by omega]; push_cast; ring
      rw [this]
      push_cast
      ring
lemma eval_twist_eq (P G : K[X]) (w : K) {e : ℕ} (he : P.natDegree ≤ e) :
    (twist P ((X - C w) ^ e * G)).eval w = P.coeff e * (e.factorial * w ^ e * G.eval w) := by
  have hterm : ∀ m ≤ e, (euler^[m] ((X - C w) ^ e * G)).eval w =
      if m = e then (e.factorial : K) * w ^ e * G.eval w else 0 := by
    intro m hm
    obtain ⟨G', hG', hG'w⟩ := euler_iterate_root e w G m hm
    rw [hG', eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, hG'w]
    split_ifs with h
    · subst h; simp [Nat.descFactorial_self]
    · rw [zero_pow (by omega), zero_mul]
  unfold twist
  rw [eval_finsetSum]
  rw [sum_eq_single e]
  · simp only [eval_mul, eval_C, hterm e le_rfl, ↓reduceIte]
  · intro b hb hbe
    simp only [eval_mul, eval_C, hterm b ((Nat.lt_succ_iff.mp (mem_range.mp hb)).trans he), hbe,
      ↓reduceIte, mul_zero]
  · intro he'
    have : P.natDegree < e := by
      by_contra h; exact he' (mem_range.mpr (by omega))
    rw [eval_mul, eval_C, coeff_eq_zero_of_natDegree_lt this, zero_mul]
variable [CharZero K]
theorem eq_zero_of_sum_eval_mul_pow_eq_zero {ι : Type*} (S : Finset ι)
    (w : ι → K) (hw : Set.InjOn w S) (hw0 : ∀ s ∈ S, w s ≠ 0) (P : ι → K[X]) {d : ℕ}
    (hd : ∀ s ∈ S, (P s).natDegree < d)
    (h0 : ∀ j < S.card * d, ∑ s ∈ S, (P s).eval (j : K) * w s ^ j = 0) :
    ∀ s ∈ S, P s = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, hP₀⟩ := hne
  set e := (P s₀).natDegree
  set G := ∏ s ∈ S.erase s₀, (X - C (w s)) ^ d with hG
  set R := (X - C (w s₀)) ^ e * G with hR
  have hRdeg : R.natDegree < S.card * d := by
    have h1 : ((X - C (w s₀)) ^ e).natDegree ≤ e :=
      natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
    have h2 : G.natDegree ≤ (S.erase s₀).card * d := by
      rw [hG]
      calc (∏ s ∈ S.erase s₀, (X - C (w s)) ^ d).natDegree
          ≤ ∑ s ∈ S.erase s₀, ((X - C (w s)) ^ d).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ _s ∈ S.erase s₀, d :=
            Finset.sum_le_sum (f := fun s ↦ ((X - C (w s)) ^ d).natDegree) (g := fun _ ↦ d)
            fun s _ ↦
            natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
        _ = (S.erase s₀).card * d := by rw [sum_const, smul_eq_mul]
    have h3 := natDegree_mul_le (p := (X - C (w s₀)) ^ e) (q := G)
    have hcard : (S.erase s₀).card + 1 = S.card := card_erase_add_one hs₀
    have he : e < d := hd s₀ hs₀
    calc R.natDegree ≤ e + (S.erase s₀).card * d := h3.trans (Nat.add_le_add h1 h2)
      _ < d + (S.erase s₀).card * d := by omega
      _ = S.card * d := by rw [← hcard]; ring
  have hsum : ∑ s ∈ S, (twist (P s) R).eval (w s) = 0 := by
    simp only [eval_twist]
    rw [sum_comm]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' : j < S.card * d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hRdeg
    rw [show (∑ s ∈ S, R.coeff j * (P s).eval (j : K) * w s ^ j) =
        R.coeff j * ∑ s ∈ S, (P s).eval (j : K) * w s ^ j by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring, h0 j hj', mul_zero]
  have hother : ∀ s ∈ S, s ≠ s₀ → (twist (P s) R).eval (w s) = 0 := by
    intro s hs hss₀
    have hRs : R = (X - C (w s)) ^ d *
        ((X - C (w s₀)) ^ e * ∏ s' ∈ (S.erase s₀).erase s, (X - C (w s')) ^ d) := by
      rw [hR, hG, ← mul_prod_erase (S.erase s₀) (fun s' ↦ (X - C (w s')) ^ d)
        (mem_erase.mpr ⟨hss₀, hs⟩)]
      ring
    rw [hRs, eval_twist_eq _ _ _ (hd s hs).le, coeff_eq_zero_of_natDegree_lt (hd s hs), zero_mul]
  have hmain : (twist (P s₀) R).eval (w s₀) =
      (P s₀).leadingCoeff * (e.factorial * w s₀ ^ e * G.eval (w s₀)) := by
    rw [hR, eval_twist_eq _ _ _ le_rfl]; rfl
  have hGw : G.eval (w s₀) ≠ 0 := by
    rw [hG, eval_prod]
    refine prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
    obtain ⟨hss₀, hs'⟩ := mem_erase.mp hs
    exact hss₀ (hw hs' hs₀ h.symm)
  have hne0 : (twist (P s₀) R).eval (w s₀) ≠ 0 := by
    rw [hmain]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP₀) (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)) (pow_ne_zero _ (hw0 s₀ hs₀))) hGw)
  rw [← add_sum_erase S _ hs₀, sum_eq_zero (fun s hs ↦ hother s (mem_of_mem_erase hs)
    (ne_of_mem_erase hs)), add_zero] at hsum
  exact hne0 hsum
end Matveev
end
section
open Polynomial Finset
namespace Matveev
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K] in
lemma sum_mul_eval_eq {m : ℕ} (c : ℕ → K) (Q : K[X]) (hQ : Q.natDegree ≤ m) :
    ∑ j ∈ range (m + 1), c j * Q.eval (j : K) =
      ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
theorem shift_indep {P : K[X]} (hP : P ≠ 0) {m : ℕ} (hm : m ≤ P.natDegree) (c : ℕ → K)
    (htop : ∀ s ≤ m,
      (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (P.natDegree - s) = 0) :
    ∀ j ≤ m, c j = 0 := by
  set n := P.natDegree with hn
  set M : ℕ → K := fun i ↦ ∑ j ∈ range (m + 1), c j * (j : K) ^ i with hM
  have hcoeff : ∀ s ≤ m, (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (n - s) =
      ∑ i ∈ range (s + 1), ((n - s + i).choose (n - s) : K) * P.coeff (n - s + i) * M i := by
    intro s hs
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, taylor_coeff]
    have hdeg : (hasseDeriv (n - s) P).natDegree < s + 1 := by
      rw [natDegree_hasseDeriv]; omega
    simp only [eval_eq_sum_range' hdeg, hasseDeriv_coeff, mul_sum, hM]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [show i + (n - s) = n - s + i by ring]
    ring
  have hlead : P.coeff n ≠ 0 := by rw [hn, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP
  have hMz : ∀ s ≤ m, M s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      have h := htop s hs
      rw [hcoeff s hs, sum_range_succ, sum_eq_zero (fun i hi ↦ by
        rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega), mul_zero]), zero_add,
        show n - s + s = n by omega] at h
      have hc : ((n - s + s).choose (n - s) : K) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega)).ne'
      rw [show n - s + s = n by omega] at hc
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hlead)
  intro j₀ hj₀
  set Q : K[X] := ∏ j ∈ (range (m + 1)).erase j₀, (X - C (j : K)) with hQ
  have hQdeg : Q.natDegree ≤ m := by
    rw [hQ, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]; omega
  have h1 := sum_mul_eval_eq c Q hQdeg
  have hR : ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [show (∑ j ∈ range (m + 1), c j * (j : K) ^ i) = M i from rfl,
        hMz i (by have := mem_range.mp hi; omega), mul_zero]
  have hL : ∑ j ∈ range (m + 1), c j * Q.eval (j : K) = c j₀ * Q.eval (j₀ : K) :=
    sum_eq_single j₀ (fun j hj hjj₀ ↦ by
      rw [hQ, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hjj₀, hj⟩) (by simp), mul_zero])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)
  rw [hL, hR] at h1
  have hQj : Q.eval (j₀ : K) ≠ 0 := by
    rw [hQ, eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h ↦ (mem_erase.mp hj).1 h.symm
  exact (mul_eq_zero.mp h1).resolve_right hQj
lemma natDegree_binomPoly (h : ℕ) : (binomPoly K h).natDegree = h := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))),
    natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
lemma binomPoly_ne_zero (h : ℕ) : binomPoly K h ≠ 0 := by
  rw [binomPoly]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))))
    (prod_ne_zero_iff.mpr fun i _ ↦ X_add_C_ne_zero _)
theorem binomFamily_indep {h : ℕ} (hh : 1 ≤ h) (L : ℕ) (c : ℕ → ℕ → K)
    (hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1)) = 0) :
    ∀ a < h, ∀ b ≤ L, c a b = 0 := by
  induction L with
  | zero =>
    intro a ha b hb
    obtain rfl : b = 0 := by omega
    rw [sum_range_one] at hsum
    have hP : binomPoly K h ^ (0 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (0 + 1)).natDegree = h := by
      rw [natDegree_pow, natDegree_binomPoly]; ring
    have := shift_indep hP (m := h - 1) (by omega) (fun j ↦ c j 0) (fun s _ ↦ by
      rw [show h - 1 + 1 = h by omega, hsum, coeff_zero])
    exact this a (by omega)
  | succ L ih =>
    intro a ha b hb
    rw [sum_range_succ] at hsum
    set S := ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1))
      with hS
    set T := ∑ a ∈ range h, C (c a (L + 1)) * taylor (a : K) (binomPoly K h ^ (L + 1 + 1))
      with hT
    have hSdeg : S.natDegree ≤ (L + 1) * h := by
      refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
      refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_taylor, natDegree_pow, natDegree_binomPoly]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hb; omega)
    have hP : binomPoly K h ^ (L + 1 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (L + 1 + 1)).natDegree = (L + 2) * h := by
      rw [natDegree_pow, natDegree_binomPoly]
    have hT0 : ∀ a < h, c a (L + 1) = 0 := by
      have := shift_indep hP (m := h - 1)
        (by rw [hdeg]; exact (Nat.sub_le h 1).trans (Nat.le_mul_of_pos_left h (by omega)))
        (fun j ↦ c j (L + 1))
        (fun s hs ↦ by
          rw [show h - 1 + 1 = h by omega]
          change T.coeff _ = 0
          have hTS : T = -S := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
          rw [hTS, coeff_neg, coeff_eq_zero_of_natDegree_lt, neg_zero]
          rw [hdeg]
          have : (L + 1) * h + h = (L + 2) * h := by ring
          omega)
      exact fun a ha ↦ this a (by omega)
    have hT00 : T = 0 := by
      rw [hT]
      exact sum_eq_zero fun a ha ↦ by rw [hT0 a (mem_range.mp ha), C_0, zero_mul]
    rw [hT00, add_zero] at hsum
    rcases Nat.lt_or_ge b (L + 1) with hbL | hbL
    · exact ih hsum a ha b (by omega)
    · obtain rfl : b = L + 1 := by omega
      exact hT0 a ha
end Matveev
end
section
open Polynomial Finset
namespace Matveev.Baker
def lamSet (N L : ℕ) : Finset ((Fin N → ℕ) × ℕ) :=
  Fintype.piFinset (fun _ : Fin N ↦ range (L + 1)) ×ˢ range (L + 1)
lemma card_lamSet (N L : ℕ) : (lamSet N L).card = (L + 1) ^ (N + 1) := by
  rw [lamSet, card_product, Fintype.card_piFinset, card_range, prod_const, card_univ,
    Fintype.card_fin, pow_succ]
lemma mem_lamSet {N L : ℕ} {μ : (Fin N → ℕ) × ℕ} :
    μ ∈ lamSet N L ↔ (∀ r, μ.1 r ≤ L) ∧ μ.2 ≤ L := by
  simp [lamSet]
def wFrac {N : ℕ} (ω : Fin N → ℂ) (ωn : ℂ) (μ : (Fin N → ℕ) × ℕ) : ℂ :=
  (∏ r, ω r ^ μ.1 r) * ωn ^ μ.2
noncomputable def fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1),
    C (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).comp (C ((k : ℂ)⁻¹) * X)
noncomputable def fracPoly₀ {N : ℕ} (p : Idx3 N → ℤ) (h La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1), C (p (a, b, μ) : ℂ) * F3 ℂ h (a, b, μ)
lemma eval_fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) (x : ℂ) :
    (fracPoly p h k La L μ).eval x = (fracPoly₀ p h La L μ).eval (x / k) := by
  simp only [fracPoly, fracPoly₀, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X]
  rw [div_eq_inv_mul]
lemma natDegree_fracPoly_le {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    (fracPoly p h k La L μ).natDegree ≤ h * (L + 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have h1 : (C ((k : ℂ)⁻¹) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (F3 ℂ h (a, b, μ)).natDegree ≤ h * (L + 1) := by
    simp only [F3, bakerF]
    rw [natDegree_taylor]
    refine natDegree_pow_le.trans ?_
    have := natDegree_binomPoly (K := ℂ) h
    rw [this, mul_comm]
    exact Nat.mul_le_mul_left h (by have := mem_range.mp hb; omega)
  calc (F3 ℂ h (a, b, μ)).natDegree * (C ((k : ℂ)⁻¹) * X).natDegree
      ≤ h * (L + 1) * 1 := Nat.mul_le_mul h2 h1
    _ = h * (L + 1) := mul_one _
lemma ξFrac_eq_sum_lam {N : ℕ} (p : Idx3 N → ℤ) (h k La L l : ℕ) (ω : Fin N → ℂ) (ωn : ℂ) :
    ξFrac (box3 N La L) p h k l ω ωn =
      ∑ μ ∈ lamSet N L, (fracPoly p h k La L μ).eval (l : ℂ) * wFrac ω ωn μ ^ l := by
  have hbox : box3 N La L = range (La + 1) ×ˢ (range (L + 1) ×ˢ lamSet N L) := rfl
  rw [ξFrac, hbox, sum_product]
  simp_rw [sum_product]
  have e1 : ∀ a, ∑ b ∈ range (L + 1), ∑ μ ∈ lamSet N L,
      (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) *
        ((∏ r, ω r ^ (l * (lam3 (a, b, μ)).1 r)) * ωn ^ (l * (lam3 (a, b, μ)).2)) =
      ∑ μ ∈ lamSet N L, ∑ b ∈ range (L + 1),
        (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) * wFrac ω ωn μ ^ l := by
    intro a
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp only [lam3, wFrac, mul_pow, ← prod_pow, ← pow_mul, mul_comm l]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_fracPoly, fracPoly₀, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [eval_finsetSum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [eval_mul, eval_C]
theorem frac_coincidence {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) (ω : Fin N → ℂ) (ωn : ℂ) (hω0 : ∀ r, ω r ≠ 0)
    (hωn0 : ωn ≠ 0)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l ω ωn = 0) :
    ∃ μ ∈ lamSet N L, ∃ μ' ∈ lamSet N L, μ ≠ μ' ∧ wFrac ω ωn μ = wFrac ω ωn μ' := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (wFrac ω ωn) (lamSet N L) := fun μ hμ μ' hμ' heq ↦ by
    by_contra hne; exact hcon μ hμ μ' hμ' hne heq
  have hw0 : ∀ μ ∈ lamSet N L, wFrac ω ωn μ ≠ 0 := fun μ _ ↦
    mul_ne_zero (prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hω0 r)) (pow_ne_zero _ hωn0)
  have hP := eq_zero_of_sum_eval_mul_pow_eq_zero (lamSet N L) (wFrac ω ωn) hinj hw0
    (fracPoly p h k La L) (d := h * (L + 1) + 1)
    (fun μ _ ↦ Nat.lt_succ_of_le (natDegree_fracPoly_le p h k La L μ))
    (fun j hj ↦ by
      rw [card_lamSet] at hj
      rw [← ξFrac_eq_sum_lam]
      exact hvan j hj)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hzero : ∀ i ∈ box3 N La L, p i = 0 := by
    intro i hi
    obtain ⟨a, b, μ⟩ := i
    obtain ⟨ha, hi2⟩ := mem_box3.mp hi
    obtain ⟨hb, hμ1, hμ2⟩ := mem_box.mp hi2
    have hμ : μ ∈ lamSet N L := mem_lamSet.mpr ⟨hμ1, hμ2⟩
    have hP₀ : fracPoly₀ p h La L μ = 0 := by
      refine Polynomial.funext fun y ↦ ?_
      have := congrArg (fun P ↦ P.eval ((k : ℂ) * y)) (hP μ hμ)
      simp only [eval_zero] at this
      rw [eval_fracPoly, mul_div_cancel_left₀ y hk0] at this
      rw [this, eval_zero]
    have hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
        C ((p (a, b, μ) : ℤ) : ℂ) * taylor (a : ℂ) (binomPoly ℂ h ^ (b + 1)) = 0 := by
      rw [← hP₀, fracPoly₀, hLa, sum_comm]
      rfl
    have hind := binomFamily_indep (K := ℂ) (h := h) (by omega) L
      (fun a b ↦ (p (a, b, μ) : ℂ)) hsum
    have ha' : a < h := by
      have : a ≤ La := ha
      omega
    exact_mod_cast hind a ha' b hb
  obtain ⟨i, hi, hpi⟩ := hp0
  exact hpi (hzero i hi)
theorem int_relation_of_eq {N L k : ℕ} (hk : 0 < k) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    {μ μ' : (Fin N → ℕ) × ℕ} (hμ : μ ∈ lamSet N L) (hμ' : μ' ∈ lamSet N L)
    (heq : wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ =
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ') :
    ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn = 0 := by
  set A : ℂ := ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hw : ∀ ν : (Fin N → ℕ) × ℕ,
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) ν =
        Complex.exp ((∑ r, (ν.1 r : ℂ) * ℓ r + ν.2 * ℓn) / k) := by
    intro ν
    simp only [wFrac, ← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [add_div, sum_div]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  rw [hw, hw] at heq
  have hA : A / k = ((∑ r, (μ.1 r : ℂ) * ℓ r + μ.2 * ℓn) / k) -
      ((∑ r, (μ'.1 r : ℂ) * ℓ r + μ'.2 * ℓn) / k) := by
    rw [← sub_div]
    congr 1
    simp only [A]
    push_cast
    rw [show ∀ x y z w : ℂ, x + y - (z + w) = (x - z) + (y - w) by intros; ring, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  have h1 : Complex.exp (A / k) = 1 := by
    rw [hA, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  have hd : ∀ x y : ℕ, x ≤ L → y ≤ L → ‖((((x : ℤ) - y : ℤ)) : ℂ)‖ ≤ L := by
    intro x y hx hy
    rw [Complex.norm_intCast]
    have : |((x : ℤ) - y : ℤ)| ≤ (L : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    exact_mod_cast this
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  have hAle : ‖A‖ ≤ (N + 1) * L * Bℓ := by
    refine (norm_add_le _ _).trans ?_
    have hs : ‖∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖(((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ :=
            sum_le_sum fun r _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hd _ _ (hμ1 r) (hμ1' r)) (hℓB r) (norm_nonneg _)
                (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖(((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul]
      exact mul_le_mul (hd _ _ hμ2 hμ2') hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hAj : A = j * (2 * Real.pi * Complex.I) * k := by
    rw [← hj, div_mul_cancel₀ _ hk0]
  have hnorm : ‖A‖ = |(j : ℝ)| * (2 * Real.pi * k) := by
    rw [hAj, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I,
      Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hj0 : j = 0 := by
    by_contra hj0
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    have hpos : (0 : ℝ) < 2 * Real.pi * k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have : 2 * Real.pi * k ≤ ‖A‖ := by rw [hnorm]; nlinarith
    linarith
  rw [hAj, hj0]
  simp
theorem exists_int_relation {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0) :
    ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L) ∧ |bn| ≤ L ∧
      ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  obtain ⟨μ, hμ, μ', hμ', hne, heq⟩ := frac_coincidence hLa hk p hp0 _ _
    (fun r ↦ Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hvan
  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  refine ⟨fun r ↦ (μ.1 r : ℤ) - μ'.1 r, (μ.2 : ℤ) - μ'.2, ?_, fun r ↦ ?_, ?_,
    int_relation_of_eq hk hℓB hℓnB hsmall hμ hμ' heq⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hne (Prod.ext (funext fun r ↦ by have := h1 r; omega) (by omega))
  · have := hμ1 r; have := hμ1' r
    dsimp only; rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
end Matveev.Baker
end
section
open Real Finset
namespace Matveev.Baker
noncomputable def C9 (N D M : ℕ) (g cP Ga : ℝ) : ℝ :=
  (M + 1) * log 2 + (N + 1) * log Ga +
    (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) +
    ((N + 3) * g + g * cP + 2)
lemma lrange_ok {N L h : ℕ} (hh : 1 ≤ h) :
    (L + 1) ^ (N + 1) * (h * (L + 1) + 1) ≤ h * ((L + 1) ^ (N + 1) * (L + 2)) := by
  rw [mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  have : h * (L + 2) = h * (L + 1) + h := by ring
  omega
lemma exists_a (n₀ : ℕ) (c₂ c₃ c₄ : ℝ) :
    ∃ a : ℕ, n₀ ≤ a ∧ c₂ < a ∧ c₃ ≤ a ∧ c₄ < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max c₂ c₃) c₄)
  refine ⟨max n n₀, le_max_right _ _, ?_, ?_, ?_⟩ <;>
  · have : (n : ℝ) ≤ (max n n₀ : ℕ) := by exact_mod_cast le_max_left _ _
    have := le_max_left (max c₂ c₃) c₄
    have := le_max_right (max c₂ c₃) c₄
    have := le_max_left c₂ c₃
    have := le_max_right c₂ c₃
    linarith
set_option maxHeartbeats 1000000 in
theorem params_ok {N D a m Jmax Yc : ℕ} {CK Ga g Bℓ Bd Hα : ℝ}
    (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hcP : 0 ≤ cP6 N CK Ga)
    (hm : m = 4 * D + 5) (hJ : Jmax = a * (m - 1))
    (hYc : Yc = (2 ^ (a * (mexp N m - 2 * m)) + 1) ^ (N + 1) *
      (2 ^ (a * (mexp N m - 2 * m)) + 2))
    (ha1 : mexp N m * (2 * N + 3) + 2 ≤ a)
    (ha2 : 2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα) < a)
    (ha3 : 2 * (7 + (N + 1) * Bℓ) ≤ (a : ℝ))
    (ha4 : C9 N D (mexp N m) g (cP6 N CK Ga) Ga < a) :
    1 ≤ a ∧ 2 ≤ m ∧ 1 ≤ Jmax ∧ Jmax ≤ a * (m - 1) ∧
    (2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2) ∧
    ((Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1))) ∧
    (Z9 N ((D * (2 ^ (a * mexp N m) * D) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N CK Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) ∧
    (((N : ℝ) + 1) * ((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) * Bℓ <
      2 * Real.pi * ((2 ^ (a * mexp N m) : ℕ) : ℝ)) := by
  have hMm : mexp N m = 8 * (N + 1) * m := rfl
  obtain ⟨M, hM⟩ : ∃ M, M = mexp N m := ⟨_, rfl⟩
  rw [← hM] at hYc ha1 ha4 ⊢
  have hm2 : 2 ≤ m := by omega
  have hM2m : 2 * m ≤ M := by rw [hM, hMm]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have ha : 1 ≤ a := by omega
  have hJa : a ≤ Jmax := by rw [hJ]; exact Nat.le_mul_of_pos_right a (by omega)
  have hJ1 : 1 ≤ Jmax := ha.trans hJa
  have hl2 := log_two_lt_one
  have hl2' : 1 / 2 ≤ log (2 : ℝ) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  have hlG : 0 ≤ log Ga := log_nonneg hGa
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have haX : (a : ℝ) / 2 ≤ a * log 2 := by
    have : (a : ℝ) * (1 / 2) ≤ a * log 2 := mul_le_mul_of_nonneg_left (by linarith) ha0
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmaX : (a : ℝ) * log 2 ≤ m * a * log 2 := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hm1
  have HN1 : 2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα <
      m * a * log 2 := by
    rw [hm]; push_cast
    have h1 : 0 ≤ (D : ℝ) * (a * log 2) := by positivity
    have h2 : (D : ℝ) * log 2 ≤ D := mul_le_of_le_one_right (Nat.cast_nonneg _) hl2.le
    linarith
  have hbr : 1 ≤ (m : ℝ) * a * log 2 - 6 * log 2 - (N + 1) * Bℓ := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 : ℝ) ^ (a * M) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = (2 : ℝ) ^ (a * (M - 2 * m)) := ⟨_, rfl⟩
  have hkc : ((2 ^ (a * M) : ℕ) : ℝ) = W := by rw [hW]; push_cast; rfl
  have hLc : ((2 ^ (a * (M - 2 * m)) : ℕ) : ℝ) = Lr := by rw [hLr]; push_cast; rfl
  have hWL : W = Lr * 2 ^ (a * (2 * m)) := by
    rw [hW, hLr, ← pow_add, ← mul_add, Nat.sub_add_cancel hM2m]
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ (a * (2 * m)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a (by omega))
  have h4 : (4 : ℝ) ≤ 2 ^ (a * (2 * m)) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a * (2 * m)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hLr1 : 1 ≤ Lr := by rw [hLr]; exact one_le_pow₀ (by norm_num)
  have hL2W : Lr + 2 ≤ W := by
    rw [hWL]; nlinarith
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have ha2a : (a : ℝ) < 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  have haW : (a : ℝ) ≤ W := by
    rw [hW]
    exact ha2a.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a hM1))
  have hYr : (Yc : ℝ) = (Lr + 1) ^ (N + 1) * (Lr + 2) := by
    rw [hYc, ← hLc]; push_cast; ring
  have hY0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hYW : (Yc : ℝ) ≤ W ^ (N + 2) := by
    rw [hYr, pow_succ W]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) hL2W (by linarith)
      (by positivity)
  refine ⟨ha, hm2, hJ1, hJ.le, HN1, ?_, ?_, ?_⟩
  ·
    rw [hkc]
    have hMN : M * (N + 1) ≤ Jmax + 1 := by
      have : M * (N + 1) ≤ M * (2 * N + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc (Yc : ℝ) ≤ W ^ (N + 2) := hYW
      _ = W * 2 ^ (a * (M * (N + 1))) := by
          rw [hW, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ W * 2 ^ (a * (Jmax + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hMN)) hW0.le
  ·
    rw [hkc, hLc]
    have hDp : ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) = (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by
      rw [hW]; push_cast; ring
    rw [hDp]
    set e : ℝ := ((a * M : ℕ) : ℝ) with he
    set cP := cP6 N CK Ga with hcPdef
    set Y : ℝ := (Yc : ℝ) with hY
    have heW : e ≤ M * W := by
      rw [he]; push_cast; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left haW (Nat.cast_nonneg _)
    have he0 : 0 ≤ e := Nat.cast_nonneg _
    set V : ℝ := W ^ (2 * N + 4) with hV
    have hWk : ∀ i j : ℕ, i ≤ j → W ^ i ≤ W ^ j := fun i j hij ↦ pow_le_pow_right₀ hW1 hij
    have hV3 : W ^ (N + 1) * W ^ (N + 3) = V := by rw [hV, ← pow_add]; ring_nf
    have hW2V : W ^ 2 ≤ V := hWk _ _ (by omega)
    have hW3V : W ^ (N + 3) ≤ V := hWk _ _ (by omega)
    have h1V : 1 ≤ V := one_le_pow₀ hW1
    have hWN3 : W ≤ W ^ (N + 3) := by simpa using hWk 1 (N + 3) (by omega)
    have h1N3 : 1 ≤ W ^ (N + 3) := one_le_pow₀ hW1
    have hWN2 : W ≤ W ^ (N + 2) := by simpa using hWk 1 (N + 2) (by omega)
    have h1N2 : 1 ≤ W ^ (N + 2) := one_le_pow₀ hW1
    have hYL : Y * Lr ≤ W ^ (N + 3) := by
      calc Y * Lr ≤ W ^ (N + 2) * W := mul_le_mul hYW (by linarith) (by linarith) (by positivity)
        _ = W ^ (N + 3) := by ring
    have hYk : Y / W ≤ W ^ (N + 2) := (div_le_self hY0 hW1).trans hYW
    have hYk0 : 0 ≤ Y / W := div_nonneg hY0 hW0.le
    have t1 : (Lr + 1) * ((e + 1) * log 2) ≤ (M + 1) * log 2 * V := by
      have : (Lr + 1) * (e + 1) ≤ (M + 1) * V := by
        calc (Lr + 1) * (e + 1) ≤ W * ((M + 1) * W) :=
              mul_le_mul (by linarith) (by linarith [show ((M : ℝ) + 1) * W = M * W + W by ring])
                (by linarith) (by linarith)
          _ = (M + 1) * W ^ 2 := by ring
          _ ≤ (M + 1) * V := mul_le_mul_of_nonneg_left hW2V (by positivity)
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * ((e + 1) * log 2) = ((Lr + 1) * (e + 1)) * log 2 := by ring
        _ ≤ ((M + 1) * V) * log 2 := mul_le_mul_of_nonneg_right this hl0
        _ = _ := by ring
    have t2 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * V := by
      have : Y * Lr ≤ V := hYL.trans hW3V
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * V := mul_le_mul_of_nonneg_left this (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * V) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have s1 : (N + 3) * g ≤ (N + 3) * g * W ^ (N + 3) :=
      le_mul_of_one_le_right (by positivity) h1N3
    have s2 : g * W * cP ≤ g * cP * W ^ (N + 3) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hWN3 (by positivity)
    have s3 : (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ (M + 6) * log 2 * W ^ (N + 3) := by
      have hS : e + 5 + Y / W ≤ (M + 6) * W ^ (N + 2) := by
        have : (M : ℝ) * W ≤ M * W ^ (N + 2) := mul_le_mul_of_nonneg_left hWN2 (by positivity)
        linarith
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ W * (log 2 * ((M + 6) * W ^ (N + 2))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hS hl0) (by positivity)
              (by linarith)
        _ = (M + 6) * log 2 * W ^ (N + 3) := by ring
    have s4 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * W ^ (N + 3) := by
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * W ^ (N + 3) :=
        mul_le_mul_of_nonneg_left hYL (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * W ^ (N + 3)) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have t3 : (D : ℝ) ^ (N + 2) * W ^ (N + 1) * ((N + 3) * g + g * W * cP +
        (Lr + 1) * (log 2 * (e + 5 + Y / W)) + (N + 1) * (Y * Lr) * log Ga) ≤
        (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * V := by
      rw [← hV3]
      have hX : (N + 3) * g + g * W * cP + (Lr + 1) * (log 2 * (e + 5 + Y / W)) +
          (N + 1) * (Y * Lr) * log Ga ≤
          ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3) := by
        linear_combination s1 + s2 + s3 + s4
      have hP : 0 ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by positivity
      calc _ ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) *
            (((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3)) :=
            mul_le_mul_of_nonneg_left hX hP
        _ = _ := by ring
    have t4 : (N + 3) * g + g * W * cP + 2 ≤ ((N + 3) * g + g * cP + 2) * V := by
      have : g * W * cP ≤ g * cP * V := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (hWN3.trans hW3V) (by positivity)
      have h' : (N + 3) * g + 2 ≤ ((N + 3) * g + 2) * V :=
        le_mul_of_one_le_right (by positivity) h1V
      linear_combination this + h'
    have hLHS : Z9 N ((D : ℝ) ^ (N + 2) * W ^ (N + 1)) e Lr Y W g cP Ga +
        (N + 3) * g + g * W * cP + 2 ≤ C9 N D M g cP Ga * V := by
      unfold Z9 C9
      linear_combination t1 + t2 + t3 + t4
    have hexp : a * M * (2 * N + 4) + a ≤ a * Jmax + (a * M - Jmax) := by
      have hJM : Jmax ≤ a * M := by rw [hJ]; exact Nat.mul_le_mul_left _ (by omega)
      have hsplit : a * Jmax = Jmax + (a - 1) * Jmax := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega]
        ring
      have hbig : a * (M * (2 * N + 3) + 1) ≤ (a - 1) * Jmax := by
        rw [mul_comm a]
        exact Nat.mul_le_mul (by omega) hJa
      have hid : a * M * (2 * N + 4) + a = a * M + a * (M * (2 * N + 3) + 1) := by ring
      omega
    have hR : 2 ^ a * V ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, hV, hW, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      rw [show a * M * (2 * N + 4) + a = a + a * M * (2 * N + 4) by ring] at hexp
      exact hexp
    have hV0 : 0 < V := by linarith
    have hRpos : 0 ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by positivity
    calc _ ≤ C9 N D M g cP Ga * V := hLHS
      _ < 2 ^ a * V := mul_lt_mul_of_pos_right (ha4.trans ha2a) hV0
      _ ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := hR
      _ ≤ _ := le_mul_of_one_le_right hRpos hbr
  ·
    rw [hkc, hLc]
    have hNB : ((N : ℝ) + 1) * Bℓ < 2 ^ a := by linarith
    have hLr0 : 0 < Lr := by linarith
    calc ((N : ℝ) + 1) * Lr * Bℓ = Lr * (((N : ℝ) + 1) * Bℓ) := by ring
      _ < Lr * 2 ^ a := mul_lt_mul_of_pos_left hNB hLr0
      _ ≤ Lr * 2 ^ (a * (2 * m)) := mul_le_mul_of_nonneg_left h2a hLr0.le
      _ = W := hWL.symm
      _ ≤ 2 * Real.pi * W := le_mul_of_one_le_left hW0.le (by linarith [Real.two_le_pi])
end Matveev.Baker
end
section
open NumberField Height Real Module
namespace Matveev
variable {K : Type*} [Field K] [NumberField K]
def Sized (δ : ℕ) (G : ℝ) (x : K) : Prop :=
  0 < δ ∧ (δ : ℝ) ≤ G ∧ IsIntegral ℤ ((δ : K) * x) ∧ house ((δ : K) * x) ≤ G
lemma house_neg' (x : K) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]
theorem exists_int_eq_mul {y : K} (hy : IsIntegral ℤ y) (hy0 : y ≠ 0) :
    ∃ (N : ℤ) (z : K), N ≠ 0 ∧ (N : K) = y * z ∧ IsIntegral ℤ z ∧
      house z ≤ house y ^ (finrank ℚ K - 1) ∧ |(N : ℝ)| ≤ house y ^ finrank ℚ K := by
  set Y : 𝓞 K := ⟨y, hy⟩
  have hY0 : Y ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
  set N : ℤ := Algebra.norm ℤ Y with hN
  have hN0 : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hY0
  obtain ⟨Z, hZ⟩ : Y ∣ algebraMap ℤ (𝓞 K) N := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 K) Y
    rwa [Algebra.intNorm_eq_norm] at this
  have hZK : (N : K) = y * (Z : K) := by
    have h1 := congrArg (algebraMap (𝓞 K) K) hZ
    rw [algebraMap_int_eq, eq_intCast, map_intCast, map_mul] at h1
    exact h1
  have hc : ((Algebra.norm ℚ y : ℚ) : ℝ) = (N : ℝ) := by
    rw [show Algebra.norm ℚ y = Algebra.norm ℚ (Y : K) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  have hnorm : ∀ τ : K →+* ℂ, |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := by
    intro τ
    have := norm_norm_le_norm_mul_house_pow y τ
    rwa [← Rat.norm_cast_real, Real.norm_eq_abs, hc] at this
  have hτN : ∀ τ : K →+* ℂ, |(N : ℝ)| = ‖τ y‖ * ‖τ (Z : K)‖ := by
    intro τ
    rw [← norm_mul, ← map_mul, ← hZK, map_intCast, Complex.norm_intCast]
  refine ⟨N, Z, hN0, hZK, Z.isIntegral_coe, ?_, ?_⟩
  · refine house_le_of (pow_nonneg (house_nonneg _) _) fun τ ↦ ?_
    have hτ : 0 < ‖τ y‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hy0)
    have h1 := hnorm τ
    rw [hτN τ] at h1
    exact le_of_mul_le_mul_left h1 hτ
  · obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have hD : 1 ≤ finrank ℚ K := finrank_pos
    calc |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := hnorm τ
      _ ≤ house y * house y ^ (finrank ℚ K - 1) :=
          mul_le_mul_of_nonneg_right (norm_embedding_le_house y τ) (pow_nonneg (house_nonneg _) _)
      _ = house y ^ finrank ℚ K := by rw [← pow_succ', Nat.sub_add_cancel hD]
theorem logHeight₁_le_of_isIntegral {y : K} (hy : IsIntegral ℤ y) {G : ℝ} (hG : 1 ≤ G)
    (hyG : house y ≤ G) : logHeight₁ y ≤ finrank ℚ K * log G := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, log⁺ (v y) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      have h1 : v y ≤ 1 := by
        have := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
        rwa [FinitePlace.norm_embedding_eq] at this
      rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v y)]
      exact h1
  rw [hfin, add_zero]
  have hlogG : 0 ≤ log G := log_nonneg hG
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v y)
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log G := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hv : v y ≤ G := by
          rw [← InfinitePlace.norm_embedding_eq]
          exact (norm_embedding_le_house y _).trans hyG
        rw [posLog_apply]
        refine max_le hlogG ?_
        rcases (apply_nonneg v y).eq_or_lt with h0 | h0
        · rw [← h0, log_zero]; exact hlogG
        · exact log_le_log h0 hv
    _ = finrank ℚ K * log G := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
namespace Sized
variable {δ δ₁ δ₂ c : ℕ} {G G' G₁ G₂ Gc : ℝ} {x y : K}
lemma one_le (h : Sized δ G x) : 1 ≤ G :=
  (Nat.one_le_cast.mpr h.1).trans h.2.1
lemma mono (h : Sized δ G x) (hG : G ≤ G') : Sized δ G' x :=
  ⟨h.1, h.2.1.trans hG, h.2.2.1, h.2.2.2.trans hG⟩
lemma norm_le (h : Sized δ G x) (σ : K →+* ℂ) : ‖σ x‖ ≤ G := by
  have h1 := (norm_embedding_le_house ((δ : K) * x) σ).trans h.2.2.2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr h.1)).trans h1
lemma house_le (h : Sized δ G x) : house x ≤ G :=
  house_le_of (zero_le_one.trans h.one_le) h.norm_le
theorem logHeight₁_le (h : Sized δ G x) : logHeight₁ x ≤ 2 * finrank ℚ K * log G := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have e : x = ((δ : K) * x) * (δ : K)⁻¹ := by field_simp
  have h1 := logHeight₁_le_of_isIntegral h.2.2.1 h.one_le h.2.2.2
  have h2 := logHeight₁_natCast_le (K := K) δ
  rw [totalWeight_eq_finrank] at h2
  have h3 : log δ ≤ log G := log_le_log (Nat.cast_pos.mpr h.1) h.2.1
  have h4 : (finrank ℚ K : ℝ) * log δ ≤ finrank ℚ K * log G :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  calc logHeight₁ x = logHeight₁ (((δ : K) * x) * (δ : K)⁻¹) := by rw [← e]
    _ ≤ logHeight₁ ((δ : K) * x) + logHeight₁ ((δ : K)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((δ : K) * x) + logHeight₁ (δ : K) := by rw [logHeight₁_inv]
    _ ≤ 2 * finrank ℚ K * log G := by linarith
lemma zero : Sized 1 1 (0 : K) :=
  ⟨one_pos, by simp, by simpa using isIntegral_zero, by
    have := house_intCast (K := K) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp [this]⟩
lemma intCast (z : ℤ) : Sized 1 (max 1 |(z : ℝ)|) (z : K) := by
  refine ⟨one_pos, by simp, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]; exact isIntegral_intCast z
  · rw [Nat.cast_one, one_mul, house_intCast]
    push_cast
    exact le_max_right _ _
lemma one : Sized 1 1 (1 : K) := by
  simpa using intCast (K := K) 1
lemma natCast (n : ℕ) : Sized 1 (max 1 n) (n : K) := by
  simpa using intCast (K := K) n
lemma neg (h : Sized δ G x) : Sized δ G (-x) :=
  ⟨h.1, h.2.1, by rw [mul_neg]; exact h.2.2.1.neg, by rw [mul_neg, house_neg']; exact h.2.2.2⟩
lemma den_mul (h : Sized δ G x) (hc : 0 < c) (hcG : (c : ℝ) ≤ Gc) :
    Sized (c * δ) (Gc * G) x := by
  have hGc : 1 ≤ Gc := (Nat.one_le_cast.mpr hc).trans hcG
  have e : ((c * δ : ℕ) : K) * x = (c : K) * ((δ : K) * x) := by push_cast; ring
  refine ⟨Nat.mul_pos hc h.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hcG h.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact (isIntegral_natCast c).mul h.2.2.1
  · rw [e, house_nat_mul]
    exact mul_le_mul hcG h.2.2.2 (house_nonneg _) (by linarith)
lemma add_same (h₁ : Sized δ G₁ x) (h₂ : Sized δ G₂ y) : Sized δ (G₁ + G₂) (x + y) := by
  have hG₂ := h₂.one_le
  refine ⟨h₁.1, by linarith [h₁.2.1], ?_, ?_⟩
  · rw [mul_add]; exact h₁.2.2.1.add h₂.2.2.1
  · rw [mul_add]; exact (house_add_le _ _).trans (add_le_add h₁.2.2.2 h₂.2.2.2)
lemma add (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x + y) := by
  have a := h₁.den_mul h₂.1 h₂.2.1
  have b := h₂.den_mul h₁.1 h₁.2.1
  rw [mul_comm δ₂ δ₁, mul_comm G₂ G₁] at a
  refine (a.add_same b).mono (le_of_eq ?_)
  ring
lemma sub (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x - y) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
lemma mul (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (G₁ * G₂) (x * y) := by
  have e : ((δ₁ * δ₂ : ℕ) : K) * (x * y) = ((δ₁ : K) * x) * ((δ₂ : K) * y) := by push_cast; ring
  have hG₁ := h₁.one_le
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h₁.2.1 h₂.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact h₁.2.2.1.mul h₂.2.2.1
  · rw [e]
    exact (house_mul_le _ _).trans
      (mul_le_mul h₁.2.2.2 h₂.2.2.2 (house_nonneg _) (by linarith))
lemma intCast_mul (h : Sized δ G x) (z : ℤ) : Sized δ (max 1 |(z : ℝ)| * G) ((z : K) * x) := by
  simpa only [one_mul] using (intCast (K := K) z).mul h
theorem inv (h : Sized δ G x) (hx : x ≠ 0) : ∃ δ' : ℕ, Sized δ' (G ^ finrank ℚ K) x⁻¹ := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hy0 : (δ : K) * x ≠ 0 := mul_ne_zero hδ hx
  have hG := h.one_le
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  obtain ⟨N, z, hN0, hNz, hz, hzh, hNh⟩ := exists_int_eq_mul h.2.2.1 hy0
  have hhy := h.2.2.2
  have key : (N : K) * x⁻¹ = (δ : K) * z := by
    rw [hNz]; field_simp
  have hGD : G ^ (finrank ℚ K - 1) * G = G ^ finrank ℚ K := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have hzG : house z ≤ G ^ (finrank ℚ K - 1) :=
    hzh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  have hδz : house ((δ : K) * z) ≤ G ^ finrank ℚ K := by
    rw [house_nat_mul, ← hGD, mul_comm]
    exact mul_le_mul hzG h.2.1 (Nat.cast_nonneg _) (by positivity)
  refine ⟨N.natAbs, Int.natAbs_pos.mpr hN0, ?_, ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    exact hNh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact (isIntegral_natCast δ).mul hz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key]
      exact ((isIntegral_natCast δ).mul hz).neg
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact hδz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key, house_neg']
      exact hδz
end Sized
theorem exists_sized (x : K) : ∃ (δ : ℕ) (G : ℝ), Sized δ G x := by
  have halg : IsAlgebraic ℤ x := IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ x)
  obtain ⟨m, s, hm, hs⟩ := halg.exists_nsmul_eq (𝓞 K)
  have hmx : (m : K) * x = (s : K) := by rw [← nsmul_eq_mul]; exact hs
  refine ⟨m, max m (house ((m : K) * x)), Nat.pos_of_ne_zero hm, le_max_left _ _, ?_,
    le_max_right _ _⟩
  rw [hmx]; exact s.isIntegral_coe
theorem exists_sized_finset {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ (δ : ℕ) (G : ℝ), 0 < δ ∧ (δ : ℝ) ≤ G ∧ ∀ i ∈ s, Sized δ G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, G, hδ, hδG, hs⟩ := ih
    obtain ⟨δa, Ga, hfa⟩ := exists_sized (f a)
    refine ⟨δa * δ, Ga * G, Nat.mul_pos hfa.1 hδ, ?_, fun i hi ↦ ?_⟩
    · push_cast
      exact mul_le_mul hfa.2.1 hδG (Nat.cast_nonneg _) (zero_le_one.trans hfa.one_le)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · have := hfa.den_mul hδ hδG
        rwa [mul_comm δ δa, mul_comm G Ga] at this
      · exact (hs i hi).den_mul hfa.1 hfa.2.1
end Matveev
end
section
open Real Finset Height NumberField
namespace Matveev.Baker
variable {K : Type*} [Field K] [NumberField K]
set_option maxHeartbeats 1000000 in
theorem main_step {N : ℕ} (σ : K →+* ℂ) {α : Fin N → K} {αn : K} {ℓ : Fin N → ℂ} {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (α r)) (hℓn : Complex.exp ℓn = σ αn)
    (hℓ0 : ∀ r, ℓ r ≠ 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ L₀ : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin N → K),
      Sized δ B β₀ → (∀ r, Sized δ B (β r)) →
      ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ B ^ (-C₁) →
      ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L₀) ∧
        |bn| ≤ L₀ ∧ ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  classical
  set D := Module.finrank ℚ K with hD
  set E : ℝ := 1 + ∑ r, ‖ℓ r‖ with hE
  set Bℓ : ℝ := ‖ℓn‖ + 1 + ∑ r, ‖ℓ r‖ with hBℓ
  set Bd : ℝ := ∑ r, |log ‖ℓ r‖| with hBd
  set Hα : ℝ := logHeight₁ αn + ∑ r, logHeight₁ (α r) with hHα
  set g : ℝ := 2 * D + 1 with hg
  have hsum0 : 0 ≤ ∑ r, ‖ℓ r‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE1 : 1 ≤ E := le_add_of_nonneg_right hsum0
  have hℓE : ∀ r, ‖ℓ r‖ ≤ E := fun r ↦ by
    have := single_le_sum (f := fun r ↦ ‖ℓ r‖) (fun _ _ ↦ norm_nonneg _) (mem_univ r)
    linarith only [this, hE]
  have hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ := fun r ↦ by
    linarith only [hℓE r, norm_nonneg ℓn, hE, hBℓ]
  have hℓnB : ‖ℓn‖ ≤ Bℓ := by linarith only [hBℓ, hsum0]
  have hBd0 : 0 ≤ Bd := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd := fun r ↦
    single_le_sum (f := fun r ↦ |log ‖ℓ r‖|) (fun _ _ ↦ abs_nonneg _) (mem_univ r)
  have hg1 : 1 ≤ g := by rw [hg]; have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith only [this]
  obtain ⟨δa, Ga, hδa, hδGa, hsz⟩ :=
    exists_sized_finset Finset.univ (Fin.cons αn α : Fin (N + 1) → K)
  have sα : ∀ r, Sized δa Ga (α r) := fun r ↦ by
    have := hsz r.succ (mem_univ _); rwa [Fin.cons_succ] at this
  have sαn : Sized δa Ga αn := by
    have := hsz 0 (mem_univ _); rwa [Fin.cons_zero] at this
  have hGa : 1 ≤ Ga := sαn.one_le
  set CK := siegelConst K with hCK
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa
  set m := 4 * D + 5 with hm
  set M := mexp N m with hM
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_a (M * (2 * N + 3) + 2)
    (2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα)) (2 * (7 + (N + 1) * Bℓ))
    (C9 N D M g cP Ga)
  set Jmax := a * (m - 1) with hJ
  set L := 2 ^ (a * (M - 2 * m)) with hL
  set Yc := (L + 1) ^ (N + 1) * (L + 2) with hYc
  obtain ⟨ha, hm2, hJ1, hJle, HN1, hYcb, HN9, hsmall⟩ := params_ok (N := N) (D := D) (a := a)
    (m := m) (Jmax := Jmax) (Yc := Yc) (CK := CK) (Ga := Ga) (g := g) (Bℓ := Bℓ) (Bd := Bd)
    (Hα := Hα) hGa (by linarith only [hg1]) hcP rfl rfl rfl ha1 ha2 ha3 ha4
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = 2 ^ (a * Jmax) * 2 ^ (a * M) * Cδ6 N m a CK Ga g Bℓ :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x =
      Z9 N ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) (a * M : ℕ) (L : ℕ) Yc
          (2 ^ (a * M) : ℕ) g cP Ga +
        CE9 N (L : ℕ) (2 ^ (a * M - Jmax) : ℕ) ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * M) : ℕ)
          g cP Bℓ +
        CF9 N (L : ℕ) Yc (2 ^ (a * M) : ℕ) g cP Bℓ + 4 := ⟨_, rfl⟩
  set Kst : ℝ := |X1| + |X2| with hKst
  have hK0 : 0 ≤ Kst := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hX1K : X1 ≤ Kst := by linarith only [le_abs_self X1, abs_nonneg X2, hKst]
  have hX2K : X2 ≤ Kst := by linarith only [le_abs_self X2, abs_nonneg X1, hKst]
  set c0 : ℝ := ((a * M : ℕ) : ℝ) * log 2 + log E with hc0
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith only [this]
  have hlogE : 0 ≤ log E := log_nonneg hE1
  have haM : (0 : ℝ) ≤ ((a * M : ℕ) : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl2])
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith only [haM, hlogE]
  refine ⟨Kst * (2 * (c0 + 1) + 1), mul_nonneg hK0 (by linarith only [hc00]), L, ?_⟩
  intro B hB δ β₀ β sβ₀ sβ hΛ
  have hB1 : 1 ≤ B := by linarith only [hB]
  have hB0 : 0 < B := by linarith only [hB]
  have hlogB : 1 / 2 ≤ log B := hl2.trans (log_le_log (by norm_num) hB)
  have hΛ1 : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ 1 :=
    hΛ.trans (Real.rpow_le_one_of_one_le_of_nonpos hB1
      (neg_nonpos.mpr (mul_nonneg hK0 (by linarith only [hc00]))))
  set h : ℕ := ⌈c0 + log B⌉₊ with hhdef
  have hh_ge : c0 + log B ≤ h := Nat.le_ceil _
  have hh_lt : (h : ℝ) < c0 + log B + 1 := Nat.ceil_lt_add_one (by linarith only [hc00, hlogB])
  have hh1 : 1 ≤ h := Nat.ceil_pos.mpr (by linarith only [hc00, hlogB])
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  set δ' : ℝ := exp (-((h : ℝ) * Kst)) with hδ'
  have hδ0 : 0 < δ' := exp_pos _
  have hΛδ : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ δ' := by
    refine hΛ.trans ?_
    rw [Real.rpow_def_of_pos hB0, hδ']
    refine exp_le_exp.mpr ?_
    have h1 : (h : ℝ) * Kst ≤ (c0 + log B + 1) * Kst :=
      mul_le_mul_of_nonneg_right hh_lt.le hK0
    have h2 : Kst * ((c0 + 1) * 1) ≤ Kst * ((c0 + 1) * (2 * log B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hlogB]) (by linarith only [hc00])) hK0
    have h3 : (c0 + log B + 1) * Kst ≤ Kst * (2 * (c0 + 1) + 1) * log B := by
      linear_combination h2
    linarith only [h1, h3]
  have hlogδ : log δ' = -((h : ℝ) * Kst) := by rw [hδ', log_exp]
  have hBc : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le hB1 hE1
  have hβc : ∀ r, ‖σ (β r)‖ ≤ B * E := fun r ↦
    ((sβ r).norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hβ₀c : ‖σ β₀‖ ≤ B * E := (sβ₀.norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hℓc : ∀ r, ‖ℓ r‖ ≤ B * E := fun r ↦
    (hℓE r).trans (le_mul_of_one_le_left (by linarith only [hE1]) hB1)
  have hlt : ‖σ β₀ + ∑ r, σ (β r) * ℓ r‖ ≤ Bℓ := by
    have := norm_sub_norm_le (σ β₀ + ∑ r, σ (β r) * ℓ r) ℓn
    linarith only [this, hΛ1, hBℓ, hsum0]
  have hkh : ((a * M : ℕ) : ℝ) * log 2 ≤ h := by
    linarith only [hh_ge, hc0, hlogE, hlogB]
  have hBcg : log (B * E) ≤ g * h := by
    rw [log_mul hB0.ne' (ne_of_gt (by linarith only [hE1]))]
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc0, haM]
  have hGbg : log B ≤ g * h := by
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc00]
  have hHβg : 2 * (D : ℝ) * log B ≤ g * h := by
    have e : g * h = 2 * (D : ℝ) * h + h := by rw [hg]; ring
    have : 2 * (D : ℝ) * log B ≤ 2 * (D : ℝ) * h :=
      mul_le_mul_of_nonneg_left (by linarith only [hh_ge, hc00]) (by positivity)
    linarith only [e, this, hh0]
  have Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
    have e : (h : ℝ) * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ
        = h * X1 := by rw [hX1]; ring
    rw [e, hlogδ]
    have := mul_le_mul_of_nonneg_left hX1K hh0
    linarith only [this]
  have Hδ9 : log δ' + h * X2 ≤ 0 := by
    rw [hlogδ]
    have := mul_le_mul_of_nonneg_left hX2K hh0
    linarith only [this]
  rw [hX2] at Hδ9
  let A : AlgData K N := ⟨α, αn, β, β₀⟩
  obtain ⟨p, P, hp0, -, -, -, -, hvan⟩ := AlgData.lemma7 (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn)
    (Bc := B * E) (Bℓ := Bℓ) (Bd := Bd) (Hα := Hα) (Hβ := 2 * D * log B) (g := g) (δ' := δ')
    (δa := δa) (δb := δ) (Ga := Ga) (Gb := B) (a := a) (m := m) (h := h) (Jmax := Jmax)
    (Yc := Yc) hℓ hℓn hBc hβc hβ₀c hℓc hℓB hℓnB hlt hBd0 hℓ0 hlog le_rfl
    sβ₀.logHeight₁_le (fun r ↦ (sβ r).logHeight₁_le) hΛδ hδ0 hδa sβ₀.1 hGa hδGa hB1 sβ₀.2.1
    (fun r ↦ (sα r).2.2.1) sαn.2.2.1 (fun r ↦ (sβ r).2.2.1) sβ₀.2.2.1
    (fun r ↦ (sα r).2.2.2) sαn.2.2.2 (fun r ↦ (sβ r).2.2.2) sβ₀.2.2.2
    ha hm2 hh1 hJ1 hJle hkh hg1 hBcg hGbg hHβg HN1 Hδ hYcb HN9 Hδ9
  have hr := lrange_ok (N := N) (L := L) hh1
  exact exists_int_relation (La := h - 1) (by omega) (Nat.two_pow_pos _) p hp0 hℓB hℓnB hsmall
    fun l hl ↦ hvan l (Nat.lt_of_lt_of_le hl hr).le
end Matveev.Baker
end
section
open Finset Module NumberField
namespace Matveev
variable {K : Type*} [Field K] [NumberField K]
namespace Sized
theorem one_le_norm_mul_pow {δ : ℕ} {G : ℝ} {x : K} (h : Sized δ G x) (hx : x ≠ 0)
    (σ : K →+* ℂ) : 1 ≤ ‖σ x‖ * G ^ finrank ℚ K := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  have h1 := one_le_norm_mul_house_pow σ h.2.2.1 (mul_ne_zero hδ hx)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  have hG := h.one_le
  have h2 : house ((δ : K) * x) ^ (finrank ℚ K - 1) ≤ G ^ (finrank ℚ K - 1) :=
    pow_le_pow_left₀ (house_nonneg _) h.2.2.2 _
  calc (1 : ℝ) ≤ δ * ‖σ x‖ * house ((δ : K) * x) ^ (finrank ℚ K - 1) := h1
    _ ≤ G * ‖σ x‖ * G ^ (finrank ℚ K - 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)) h2
          (pow_nonneg (house_nonneg _) _) (by positivity)
    _ = ‖σ x‖ * G ^ finrank ℚ K := by
        rw [show finrank ℚ K = finrank ℚ K - 1 + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
end Sized
namespace Baker
theorem normalize {n : ℕ} (σ : K →+* ℂ) (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {δ : ℕ} {B : ℝ}
    {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀) (sβ : ∀ i, Sized δ B (β i))
    (hj : β j ≠ 0) :
    ∃ (δ' : ℕ) (β₀' : K) (β' : Fin n → K), Sized δ' (B ^ (finrank ℚ K + 1)) β₀' ∧
      (∀ k, Sized δ' (B ^ (finrank ℚ K + 1)) (β' k)) ∧
      σ β₀ + ∑ i, σ (β i) * ℓ i =
        σ (-β j) * ((σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j) := by
  have hnj : -β j ≠ 0 := neg_ne_zero.mpr hj
  obtain ⟨δi, hinv⟩ := (sβ j).neg.inv hnj
  have hpow : B ^ (finrank ℚ K + 1) = B * B ^ finrank ℚ K := pow_succ' _ _
  refine ⟨δ * δi, β₀ * (-β j)⁻¹, fun k ↦ β (j.succAbove k) * (-β j)⁻¹, ?_, fun k ↦ ?_, ?_⟩
  · rw [hpow]; exact sβ₀.mul hinv
  · rw [hpow]; exact (sβ _).mul hinv
  · have hu : σ (-β j) ≠ 0 := (map_ne_zero σ).mpr hnj
    have e : ∀ x : K, σ (-β j) * σ (x * (-β j)⁻¹) = σ x := fun x ↦ by
      rw [map_mul, map_inv₀]; field_simp
    rw [Fin.sum_univ_succAbove _ j, mul_sub, mul_add, e, mul_sum]
    have e2 : ∑ k, σ (-β j) * (σ (β (j.succAbove k) * (-β j)⁻¹) * ℓ (j.succAbove k)) =
        ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) :=
      sum_congr rfl fun k _ ↦ by rw [← mul_assoc, e]
    rw [e2, map_neg]
    ring
lemma relation_insertNth {n : ℕ} (ℓ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) {L₀ : ℕ}
    (b : Fin n → ℤ) (bn : ℤ) (hne : (∃ r, b r ≠ 0) ∨ bn ≠ 0) (hb : ∀ r, |b r| ≤ L₀)
    (hbn : |bn| ≤ L₀) (hrel : ∑ r, (b r : ℂ) * ℓ (j.succAbove r) + (bn : ℂ) * ℓ j = 0) :
    ∃ c : Fin (n + 1) → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ L₀) ∧ ∑ i, (c i : ℂ) * ℓ i = 0 := by
  refine ⟨Fin.insertNth j bn b, ?_, fun i ↦ ?_, ?_⟩
  · rcases hne with ⟨r, hr⟩ | h
    · exact ⟨j.succAbove r, by rwa [Fin.insertNth_apply_succAbove]⟩
    · exact ⟨j, by rwa [Fin.insertNth_apply_same]⟩
  · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rwa [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]; exact hb k
  · rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    rw [← hrel]; ring
theorem eliminate {n : ℕ} (σ : K →+* ℂ) {ℓ : Fin (n + 1) → ℂ} {c : Fin (n + 1) → ℤ}
    {L₀ : ℕ} (hc : ∀ i, |c i| ≤ L₀) (hrel : ∑ i, (c i : ℂ) * ℓ i = 0) (j : Fin (n + 1))
    {δ : ℕ} {B : ℝ} {β₀ : K} {β : Fin (n + 1) → K} (sβ₀ : Sized δ B β₀)
    (sβ : ∀ i, Sized δ B (β i)) :
    ∃ (β₀' : K) (β' : Fin n → K), Sized δ (2 * max 1 (L₀ : ℝ) * B) β₀' ∧
      (∀ k, Sized δ (2 * max 1 (L₀ : ℝ) * B) (β' k)) ∧
      σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k) = (c j : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := by
  have hB := sβ₀.one_le
  have hcm : ∀ i, max 1 |((c i : ℤ) : ℝ)| ≤ max 1 (L₀ : ℝ) := fun i ↦
    max_le_max le_rfl (by exact_mod_cast hc i)
  have hm1 : (1 : ℝ) ≤ max 1 (L₀ : ℝ) := le_max_left _ _
  have sm : ∀ (i : Fin (n + 1)) {x : K}, Sized δ B x →
      Sized δ (max 1 (L₀ : ℝ) * B) ((c i : K) * x) := fun i x hx ↦
    (hx.intCast_mul (c i)).mono (mul_le_mul_of_nonneg_right (hcm i) (by linarith))
  have hle : max 1 (L₀ : ℝ) * B ≤ 2 * max 1 (L₀ : ℝ) * B := by nlinarith
  refine ⟨(c j : K) * β₀,
    fun k ↦ (c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j,
    (sm j sβ₀).mono hle, fun k ↦ ?_, ?_⟩
  · have := (sm j (sβ (j.succAbove k))).add_same (sm (j.succAbove k) (sβ j)).neg
    rw [← sub_eq_add_neg] at this
    exact this.mono (le_of_eq (by ring))
  · have e : ∑ k, σ ((c j : K) * β (j.succAbove k) - (c (j.succAbove k) : K) * β j) *
          ℓ (j.succAbove k) =
        (c j : ℂ) * ∑ k, σ (β (j.succAbove k)) * ℓ (j.succAbove k) -
          σ (β j) * ∑ k, (c (j.succAbove k) : ℂ) * ℓ (j.succAbove k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [map_sub, map_mul, map_intCast]
      ring
    rw [e, Fin.sum_univ_succAbove _ j]
    rw [Fin.sum_univ_succAbove _ j] at hrel
    simp only [map_mul, map_intCast]
    linear_combination (-(σ (β j))) * hrel
end Baker
end Matveev
end
section
open Real Finset Module NumberField
namespace Matveev.Baker
variable {K : Type*} [Field K] [NumberField K]
lemma one_le_mul_pow_of_rpow_lt {X B c : ℝ} (hB : 1 ≤ B) (h : B ^ (-c) < X) :
    1 ≤ X * B ^ ⌈c⌉₊ := by
  have hpos : 0 < B ^ ⌈c⌉₊ := pow_pos (by linarith) _
  have h1 : B ^ (-(⌈c⌉₊ : ℝ)) ≤ B ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (Nat.le_ceil c))
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at h1
  have := mul_lt_mul_of_pos_right (h1.trans_lt h) hpos
  rw [inv_mul_cancel₀ hpos.ne'] at this
  exact this.le
lemma const_case (σ : K →+* ℂ) {δ : ℕ} {B : ℝ} {β₀ : K} (s : Sized δ B β₀) :
    σ β₀ = 0 ∨ 1 ≤ ‖σ β₀‖ * B ^ finrank ℚ K := by
  by_cases h : β₀ = 0
  · left; simp [h]
  · right; exact s.one_le_norm_mul_pow h σ
set_option maxHeartbeats 1000000 in
theorem baker_core (σ : K →+* ℂ) : ∀ (n : ℕ) (α : Fin n → K) (ℓ : Fin n → ℂ),
    (∀ i, Complex.exp (ℓ i) = σ (α i)) →
    ∃ C : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin n → K),
      Sized δ B β₀ → (∀ i, Sized δ B (β i)) →
      σ β₀ + ∑ i, σ (β i) * ℓ i = 0 ∨ 1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ C := by
  classical
  intro n
  induction n with
  | zero =>
    intro α ℓ hℓ
    refine ⟨finrank ℚ K, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    simp only [Fin.sum_univ_zero, add_zero]
    exact const_case σ sβ₀
  | succ n ih =>
    intro α ℓ hℓ
    by_cases hz : ∃ i₀, ℓ i₀ = 0
    ·
      obtain ⟨i₀, hi₀⟩ := hz
      obtain ⟨C, hC⟩ := ih (α ∘ i₀.succAbove) (ℓ ∘ i₀.succAbove) (fun k ↦ hℓ _)
      refine ⟨C, fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i =
          σ β₀ + ∑ k, σ ((β ∘ i₀.succAbove) k) * (ℓ ∘ i₀.succAbove) k := by
        rw [Fin.sum_univ_succAbove _ i₀, hi₀, mul_zero, zero_add]; rfl
      rw [e]
      exact hC B hB δ β₀ _ sβ₀ fun k ↦ sβ _
    push Not at hz
    choose C' hC' using fun j : Fin (n + 1) ↦
      ih (α ∘ j.succAbove) (ℓ ∘ j.succAbove) (fun k ↦ hℓ _)
    choose C₁ hC₁0 L₀ hms using fun j : Fin (n + 1) ↦
      main_step (N := n) σ (α := α ∘ j.succAbove) (αn := α j) (ℓ := ℓ ∘ j.succAbove)
        (ℓn := ℓ j) (fun r ↦ hℓ _) (hℓ j) (fun r ↦ hz _)
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = univ.sup L₀ := ⟨_, rfl⟩
    obtain ⟨Cm, hCm⟩ : ∃ Cm : ℕ, Cm = univ.sup fun j ↦ ⌈C₁ j⌉₊ := ⟨_, rfl⟩
    obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ, Cs = univ.sup C' := ⟨_, rfl⟩
    have hL1 : (1 : ℝ) ≤ max 1 (L : ℝ) := le_max_left _ _
    have h2L1 : (1 : ℝ) ≤ 2 * max 1 (L : ℝ) := by linarith
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs), fun B hB δ β₀ β sβ₀ sβ ↦ ?_⟩
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hB0 : (0 : ℝ) ≤ B := by linarith
    have key : ∀ e : ℕ, e ≤ finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs) →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ e →
        1 ≤ ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ * B ^ (finrank ℚ K + (finrank ℚ K + 1) * Cm + (m + Cs)) :=
      fun e he h ↦ h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 he) (norm_nonneg _))
    by_cases hβ : ∀ i, β i = 0
    ·
      have e : σ β₀ + ∑ i, σ (β i) * ℓ i = σ β₀ := by simp [hβ]
      rcases const_case σ sβ₀ with h | h
      · left; rw [e]; exact h
      · right; rw [← e] at h; exact key _ (by omega) h
    push Not at hβ
    obtain ⟨j, hj⟩ := hβ
    obtain ⟨δ', β₀', β', s₀, s', hnorm⟩ := normalize σ ℓ j sβ₀ sβ hj
    have hB' : 2 ≤ B ^ (finrank ℚ K + 1) := hB.trans (le_self_pow₀ hB1 (by omega))
    by_cases hsmall : ‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ ≤
        (B ^ (finrank ℚ K + 1)) ^ (-C₁ j)
    ·
      obtain ⟨b, bn, hne, hb, hbn, hrel⟩ :=
        hms j (B ^ (finrank ℚ K + 1)) hB' δ' β₀' β' s₀ s' hsmall
      obtain ⟨c, ⟨i₁, hi₁⟩, hcL, hcrel⟩ := relation_insertNth ℓ j b bn hne hb hbn hrel
      have hLj : L₀ j ≤ L := hL ▸ Finset.le_sup (f := L₀) (mem_univ j)
      have hcL' : ∀ i, |c i| ≤ (L : ℤ) := fun i ↦ (hcL i).trans (by exact_mod_cast hLj)
      obtain ⟨β₀'', β'', s₀'', s'', hE⟩ := eliminate σ hcL' hcrel i₁ sβ₀ sβ
      have hB'' : 2 ≤ 2 * max 1 (L : ℝ) * B := by nlinarith
      have hE' : σ β₀'' + ∑ k, σ (β'' k) * (ℓ ∘ i₁.succAbove) k =
          (c i₁ : ℂ) * (σ β₀ + ∑ i, σ (β i) * ℓ i) := hE
      rcases hC' i₁ (2 * max 1 (L : ℝ) * B) hB'' δ β₀'' β'' s₀'' s'' with h0 | h1
      · left
        rw [hE'] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hi₁)
      · right
        rw [hE', norm_mul] at h1
        set X := ‖σ β₀ + ∑ i, σ (β i) * ℓ i‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have hcn : ‖(c i₁ : ℂ)‖ ≤ max 1 (L : ℝ) := by
          rw [Complex.norm_intCast]
          exact (by exact_mod_cast hcL' i₁ : |((c i₁ : ℤ) : ℝ)| ≤ L).trans (le_max_right _ _)
        have hCi : C' i₁ ≤ Cs := hCs ▸ Finset.le_sup (f := C') (mem_univ i₁)
        have hP0 : (0 : ℝ) ≤ (2 * max 1 (L : ℝ)) ^ Cs := pow_nonneg (by linarith) _
        have hBC0 : (0 : ℝ) ≤ B ^ Cs := pow_nonneg hB0 _
        have h2m : (2 : ℝ) ^ m ≤ B ^ m := pow_le_pow_left₀ (by norm_num) hB m
        refine key (m + Cs) (by omega) ?_
        calc (1 : ℝ) ≤ ‖(c i₁ : ℂ)‖ * X * (2 * max 1 (L : ℝ) * B) ^ C' i₁ := h1
          _ ≤ max 1 (L : ℝ) * X * ((2 * max 1 (L : ℝ)) ^ Cs * B ^ Cs) := by
              rw [mul_pow]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hcn hX0)
                (mul_le_mul (pow_le_pow_right₀ h2L1 hCi) (pow_le_pow_right₀ hB1 hCi)
                  (pow_nonneg hB0 _) hP0)
                (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hB0 _))
                (mul_nonneg (by linarith) hX0)
          _ = X * (max 1 (L : ℝ) * (2 * max 1 (L : ℝ)) ^ Cs) * B ^ Cs := by ring
          _ ≤ X * 2 ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le hX0) hBC0
          _ ≤ X * B ^ m * B ^ Cs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m hX0) hBC0
          _ = X * B ^ (m + Cs) := by rw [pow_add]; ring
    ·
      right
      push Not at hsmall
      have h2 := one_le_mul_pow_of_rpow_lt (by linarith) hsmall
      have h1 := (sβ j).one_le_norm_mul_pow hj σ
      have hCj : ⌈C₁ j⌉₊ ≤ Cm := hCm ▸ Finset.le_sup (f := fun j ↦ ⌈C₁ j⌉₊) (mem_univ j)
      refine key (finrank ℚ K + (finrank ℚ K + 1) * ⌈C₁ j⌉₊) (by nlinarith) ?_
      calc (1 : ℝ) ≤ (‖σ (β j)‖ * B ^ finrank ℚ K) *
            (‖(σ β₀' + ∑ k, σ (β' k) * ℓ (j.succAbove k)) - ℓ j‖ *
              (B ^ (finrank ℚ K + 1)) ^ ⌈C₁ j⌉₊) := one_le_mul_of_one_le_of_one_le h1 h2
        _ = _ := by
            rw [hnorm, norm_mul, map_neg, norm_neg, ← pow_mul, pow_add]
            ring
end Matveev.Baker
end

/- 证明思路
将线性式的系数除以公因数后，把所得本原线性式取作第二坐标 v。
第一坐标与 v 互素，故 v 整除变换后四次式的首项系数。此系数非零，
所以只需对每个固定的 v 证明一元无平方因子四次式取平方值的整点有限。

在分裂域中选三个不同的根。平方类下降把问题化为有限多个联立方程
x² - y² = A 和 x² - z² = B，其中 A、B 非零且不同。在使 |x| 最大的嵌入处
选取 y、z 的符号，则 (x+y)/(x+z) 逼近 1。这个比值是有限多个常数之一
乘以单位。Baker 下界迫使充分大的解满足 y = z，和 A ≠ B 矛盾。 -/
namespace Quartic
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Real
open scoped Topology
variable {K : Type} [Field K] [NumberField K]

def LB (σ : K →+* ℂ) : Prop :=
  ∀ (n : ℕ) (α : Fin n → K) (l : Fin n → ℂ), (∀ i, Complex.exp (l i) = σ (α i)) →
    ∃ C : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ f : Fin n → ℤ, (∀ i, |(f i : ℝ)| ≤ B) →
      (∑ i, (f i : ℂ) * l i) = 0 ∨ 1 ≤ ‖∑ i, (f i : ℂ) * l i‖ * B ^ C

variable (σ : K →+* ℂ)

lemma gap (hb : LB σ) {n : ℕ} (α : Fin n → K) (ha : ∀ i, α i ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ f : Fin n → ℤ, (∀ i, |(f i : ℝ)| ≤ t^2) →
      ∀ z : K, z = ∏ i, α i ^ f i → ‖σ z - 1‖ ≤ exp (-t) → z = 1 := by
  let l := fun i => Complex.log (σ (α i))
  have hl (i) : Complex.exp (l i) = σ (α i) := Complex.exp_log ((map_ne_zero σ).mpr (ha i))
  let p : ℂ := 2 * Real.pi * Complex.I
  obtain ⟨C,hC⟩ := hb (n+1) (Fin.cons 1 α) (Fin.cons p l) (by
    intro i
    cases i using Fin.cases
    · simp [p, Complex.exp_two_pi_mul_I]
    · simp [hl])
  have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (3*C)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop ((∑ i, ‖l i‖) + 1), lim]
    with t ht ht' htC f hf z hz hsmall
  change t ^ (3*C) * exp (-t) < 1/2 at htC
  have h2 : 2 ≤ t^2 := by nlinarith
  have h3 : t^2 ≤ t^3 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t-1 by linarith)]
  let L := ∑ i, (f i : ℂ) * l i
  have hL : Complex.exp L = σ z := by
    simp only [L, Complex.exp_sum, Complex.exp_int_mul, hl, hz, map_prod, map_zpow₀]
  have hs : exp (-t) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp t])
  have hn := Complex.norm_log_one_add_half_le_self (hsmall.trans hs)
  rw [add_sub_cancel] at hn
  obtain ⟨m,hm⟩ := Complex.log_exp_exists L
  rw [hL] at hm
  have hln : ‖L‖ ≤ t^2 * ∑ i, ‖l i‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_intCast]
      gcongr
      simpa using hf i
  have hmn : |(m:ℝ)| ≤ t^3 := by
    have hp : 1 ≤ ‖p‖ := by
      simp [p, abs_of_pos Real.pi_pos]
      all_goals linarith [Real.pi_gt_three]
    have h := norm_sub_le (Complex.log (σ z)) L
    rw [hm, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at h
    rw [hm] at hn
    change ‖(m:ℝ)‖ * ‖p‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t),
      le_mul_of_one_le_right (abs_nonneg (m:ℝ)) hp]
  have h := hC (t^3) (h2.trans h3) (Fin.cons m f) (by
    intro i
    cases i using Fin.cases
    · simpa using hmn
    · simpa using (hf _).trans h3)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
  change (m:ℂ) * p + L = 0 ∨ 1 ≤ ‖(m:ℂ) * p + L‖ * (t^3)^C at h
  rw [add_comm, show L + (m:ℂ) * p = Complex.log (σ z) from hm.symm, ← pow_mul] at h
  rcases h with h | h
  · apply σ.injective
    rw [map_one, ← hL, ← Complex.exp_log (Complex.exp_ne_zero L), hL, h, Complex.exp_zero]
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hsmall
      (by norm_num))) (show 0 ≤ t^(3*C) by positivity)]

lemma coords :
    ∀ᶠ t : ℝ in atTop, ∀ (u : (𝓞 K)ˣ) (ζ : torsion K) (f : Fin (rank K) → ℤ),
      u = ζ.val * ∏ i, fundSystem K i ^ f i →
      (∀ w : InfinitePlace K, w (u:K) ≤ exp (8*t) ∧ w ((u:K)⁻¹) ≤ exp (8*t)) →
      ∀ i, |(f i : ℝ)| ≤ t^2 := by
  classical
  let b := basisOfIsMaxRank (isMaxRank_fundSystem K)
  let T := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [eventually_ge_atTop (16 * ‖T‖)] with t ht u ζ f hu h i
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hx : ‖logEmbedding K (Additive.ofMul u)‖ ≤ 16*t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    have h₁ := Real.log_le_log (pos_at_place u w.val) (h w.val).1
    have h₂ := (h w.val).2
    rw [map_inv₀] at h₂
    have h₃ := Real.log_le_log (inv_pos.mpr (pos_at_place u w.val)) h₂
    rw [Real.log_inv, log_exp] at h₃
    rw [log_exp] at h₁
    rw [logEmbedding_component, Real.norm_eq_abs, abs_le]
    unfold InfinitePlace.mult
    split <;> norm_num <;> constructor <;> linarith
  have hy : logEmbedding K (Additive.ofMul u) = ∑ i, (f i : ℝ) • b i := by
    rw [hu, ofMul_mul, map_add, (logEmbedding_eq_zero_iff.mpr ζ.property), zero_add,
      ofMul_prod, map_sum]
    simp only [b, ofMul_zpow, map_zsmul, basisOfIsMaxRank_apply, Int.cast_smul_eq_zsmul]
  have hi := (norm_le_pi_norm (T (logEmbedding K (Additive.ofMul u))) i).trans
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  rw [hy] at hi
  change ‖b.equivFun (∑ i, (f i : ℝ) • b i) i‖ ≤ _ at hi
  rw [b.equivFun_apply, b.repr_sum_self (fun j => (f j : ℝ)), Real.norm_eq_abs] at hi
  nlinarith

lemma unit_gap (hb : LB σ) (c : K) (hc : c ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ u : (𝓞 K)ˣ,
      (∀ w : InfinitePlace K, w (u:K) ≤ exp (8*t) ∧ w ((u:K)⁻¹) ≤ exp (8*t)) →
      ‖σ (c * (u:K)) - 1‖ ≤ exp (-t) → c * (u:K) = 1 := by
  let a (ζ : torsion K) : Fin (rank K + 1) → K :=
    Fin.cons (c * (ζ.val : K)) (fun i => (fundSystem K i : K))
  have h (ζ : torsion K) := gap σ hb (a ζ) (by
    intro i
    cases i using Fin.cases
    · exact mul_ne_zero hc (coe_ne_zero ζ.val)
    · exact coe_ne_zero _)
  filter_upwards [eventually_all.2 h, coords (K:=K), eventually_ge_atTop (1:ℝ)]
    with t ht ht' ht1 u hu hsmall
  obtain ⟨⟨ζ,f⟩,he,-⟩ := exist_unique_eq_mul_prod K u
  have hf := ht' u ζ f he hu
  refine ht ζ (Fin.cons 1 f) ?_ _ ?_ hsmall
  · intro i
    cases i using Fin.cases
    · simp only [Fin.cons_zero, Int.cast_one, abs_one]
      nlinarith
    · exact hf _
  · change u = ζ.val * ∏ i, fundSystem K i ^ f i at he
    rw [he, Fin.prod_univ_succ]
    simp only [a, Fin.cons_succ, Fin.cons_zero, zpow_one, NumberField.Units.coe_mul, mul_assoc]
    congr 1
    congr 1
    rw [show (↑(∏ i, fundSystem K i ^ f i) : 𝓞 K) = ∏ i, (↑(fundSystem K i ^ f i) : 𝓞 K) from map_prod (_root_.Units.coeHom (𝓞 K)) _ _, map_prod]
    exact Finset.prod_congr rfl fun i _ => NumberField.Units.coe_zpow _ _

open Ideal in
lemma reps (A : 𝓞 K) (hA : A ≠ 0) :
    ∃ S : Set K, S.Finite ∧ (∀ r ∈ S, r ≠ 0) ∧
      ∀ a : 𝓞 K, a ∣ A → ∃ r ∈ S, ∃ u : (𝓞 K)ˣ, (a:K) = r * (u:K) := by
  classical
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd (span {A}) (by simpa using hA)
  let g (a : {a : 𝓞 K // a ∣ A}) : {I : Ideal (𝓞 K) // I ∣ span {A}} :=
    ⟨span {a.val}, by
      obtain ⟨b,hb⟩ := a.property
      exact ⟨span {b}, by rw [span_singleton_mul_span_singleton, ← hb]⟩⟩
  obtain ⟨Z,-,hZ,h⟩ := Set.Finite.exists_subset_finite_image_eq
    (f:=g) (s:=Set.univ) (Set.toFinite _) le_rfl
  refine ⟨(fun a => (a.val:K)) '' Z,hZ.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_dvd_ne_zero hA a.property)
  · intro a ha
    obtain ⟨b,hb,he⟩ := h.ge ⟨⟨a,ha⟩,trivial,rfl⟩
    have he' : span {b.val} = span {a} := congrArg Subtype.val he
    obtain ⟨u,hu⟩ := span_singleton_eq_span_singleton.mp he'
    refine ⟨_,⟨b,hb,rfl⟩,u,?_⟩
    rw [← hu]
    exact map_mul (algebraMap (𝓞 K) K) _ _

lemma choose_sign {x y A : 𝓞 K} (h : x^2-y^2=A) :
    ∃ z : 𝓞 K, x^2-z^2=A ∧ ‖σ x‖ ≤ ‖σ x + σ z‖ := by
  by_cases hl : ‖σ x‖ ≤ ‖σ x + σ y‖
  · exact ⟨y,h,hl⟩
  refine ⟨-y,by rwa [neg_sq],?_⟩
  have hh := norm_add_le (σ x + σ y) (σ x - σ y)
  rw [show σ x + σ y + (σ x - σ y) = 2 * σ x by ring, norm_mul, Complex.norm_two] at hh
  rw [show ((-y : 𝓞 K):K) = -(y:K) from map_neg (algebraMap _ K) y, map_neg, ← sub_eq_add_neg]
  linarith

lemma part_bound (A : 𝓞 K) (ha : A ≠ 0) (r : K) (hr : r ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ x y : 𝓞 K, ∀ u : (𝓞 K)ˣ, x^2-y^2=A →
      (x:K)+y = r * (u:K) → house (x:K) = exp t → exp t ≤ ‖σ x + σ y‖ →
      ‖σ x - σ y‖ ≤ 1/2 ∧
      ∀ τ : K →+* ℂ, ‖τ u‖ ≤ exp (4*t) ∧ ‖τ ((u:K)⁻¹)‖ ≤ exp (4*t) := by
  have ha' : (A:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (2*house (A:K))),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (house r⁻¹)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (house (r / (A:K))))]
    with t ht hA h₁ h₂ x y u h hu hx hs
  have he : (x:K)^2-(y:K)^2=A := by exact_mod_cast h
  have hp : ((x:K)+y)*((x:K)-y) = A := by rw [← he]; ring
  constructor
  · have h' := norm_embedding_le_house (A:K) σ
    rw [← hp, map_mul, map_add, map_sub, norm_mul, hp] at h'
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg (σ x - σ y))
    nlinarith
  intro τ
  have hxx := (norm_embedding_le_house (x:K) τ).trans hx.le
  have hyy : ‖τ y‖ ≤ 2 * exp t := by
    have hy := norm_sub_le (τ ((x:K)^2)) (τ A)
    rw [← map_sub, show (x:K)^2-A=(y:K)^2 by linear_combination he,
      map_pow, map_pow, norm_pow, norm_pow] at hy
    nlinarith [norm_embedding_le_house (A:K) τ, norm_nonneg (τ x), norm_nonneg (τ y)]
  have hu' : (u:K) = ((x:K)+y) * r⁻¹ := by rw [hu, mul_comm r]; field
  have hv : (u:K)⁻¹ = ((x:K)-y) * (r / (A:K)) := by
    apply inv_eq_of_mul_eq_one_right
    field_simp
    linear_combination (x - (y:K)) * (-hu) + hp
  have h4 : exp (4*t) = (exp t)^4 := by simpa using exp_nat_mul t 4
  rw [h4]
  constructor
  · rw [hu', map_mul, map_add, norm_mul]
    calc
      _ ≤ (3 * exp t) * exp t := mul_le_mul
        ((norm_add_le _ _).trans (by linarith)) ((norm_embedding_le_house _ _).trans h₁)
          (norm_nonneg _) (by positivity)
      _ ≤ (exp t)^4 := by nlinarith [mul_nonneg (sq_nonneg (exp t)) (show 0 ≤ exp t ^2 - 3 by nlinarith)]
  · rw [hv, map_mul, map_sub, norm_mul]
    calc
      _ ≤ (3 * exp t) * exp t := mul_le_mul
        ((norm_sub_le _ _).trans (by linarith)) ((norm_embedding_le_house _ _).trans h₂)
          (norm_nonneg _) (by positivity)
      _ ≤ (exp t)^4 := by nlinarith [mul_nonneg (sq_nonneg (exp t)) (show 0 ≤ exp t ^2 - 3 by nlinarith)]

set_option maxHeartbeats 800000 in
lemma no_large (hb : LB σ) (A B : 𝓞 K) (ha : A ≠ 0) (hb' : B ≠ 0) (hab : A ≠ B) :
    ∀ᶠ t : ℝ in atTop, ∀ x y z : 𝓞 K, x^2-y^2=A → x^2-z^2=B →
      house (x:K) = exp t → ‖σ x‖ = exp t → False := by
  obtain ⟨S,hS,hs,hs'⟩ := reps A ha
  obtain ⟨T,hT,ht,ht'⟩ := reps B hb'
  have G := hS.eventually_all.mpr fun r hr => hT.eventually_all.mpr fun s hs₁ =>
    unit_gap σ hb (r/s) (div_ne_zero (hs r hr) (ht s hs₁))
  filter_upwards [G,hS.eventually_all.mpr (fun r hr => part_bound σ A ha r (hs r hr)),
    hT.eventually_all.mpr (fun s h => part_bound σ B hb' s (ht s h))]
    with t hg h₁ h₂ x y₀ z₀ hy₀ hz₀ hx hx'
  obtain ⟨y,hy,hy'⟩ := choose_sign σ hy₀
  obtain ⟨z,hz,hz'⟩ := choose_sign σ hz₀
  rw [hx'] at hy' hz'
  obtain ⟨r,hr,u,hu⟩ := hs' (x+y) ⟨x-y,by rw [← hy]; ring⟩
  obtain ⟨s,hs₁,v,hv⟩ := ht' (x+z) ⟨x-z,by rw [← hz]; ring⟩
  rw [RingOfIntegers.coe_eq_algebraMap, map_add] at hu hv
  obtain ⟨dy,bu⟩ := h₁ r hr x y u hy hu hx hy'
  obtain ⟨dz,bv⟩ := h₂ s hs₁ x z v hz hv hx hz'
  have hdiv : ((u / v : (𝓞 K)ˣ) : K) = (u:K)/(v:K) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, NumberField.Units.coe_mul]
    congr 1
    simpa using NumberField.Units.coe_zpow v (-1)
  have he : r/s * ((u/v : (𝓞 K)ˣ):K) = ((x:K)+y)/((x:K)+z) := by
    rw [hdiv, hu, hv, div_mul_div_comm]
  have hh := hg r hr s hs₁ (u/v)
  rw [he] at hh
  have hne : (x:K)+z ≠ 0 := by rw [hv]; exact mul_ne_zero (ht _ hs₁) (coe_ne_zero _)
  suffices ((x:K)+y)/((x:K)+z) = 1 by
    have : y = z := RingOfIntegers.ext (add_left_cancel ((div_eq_one_iff_eq hne).mp this))
    exact hab (by rwa [← hy, this])
  apply hh
  · intro w
    let τ := w.embedding
    rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, hdiv, div_eq_mul_inv, mul_inv,
        inv_inv, map_mul, map_mul, norm_mul, norm_mul, show 8*t = 4*t+4*t by ring, exp_add]
    exact ⟨mul_le_mul (bu τ).1 (bv τ).2 (norm_nonneg _) (exp_pos _).le,
      mul_le_mul (bu τ).2 (bv τ).1 (norm_nonneg _) (exp_pos _).le⟩
  · rw [map_div₀, div_sub_one ((map_ne_zero σ).mpr hne), map_add, map_add, norm_div, exp_neg, ← one_div]
    apply div_le_div₀ zero_le_one ?_ (exp_pos t) hz'
    rw [show σ x + σ y - (σ x + σ z) = (σ x - σ z) - (σ x - σ y) by ring]
    exact (norm_sub_le _ _).trans (by linarith)

lemma finite_three (hb : ∀ τ : K →+* ℂ, LB τ)
    (A B : 𝓞 K) (ha : A ≠ 0) (hb' : B ≠ 0) (hab : A ≠ B) :
    {x : 𝓞 K | ∃ y z : 𝓞 K, x^2-y^2=A ∧ x^2-z^2=B}.Finite := by
  classical
  obtain ⟨t,ht⟩ := eventually_atTop.1 (eventually_all.2
    (fun τ => no_large τ (hb τ) A B ha hb' hab))
  refine ((Embeddings.finite_of_norm_le K ℂ (exp t)).preimage
    RingOfIntegers.coe_injective.injOn).subset ?_
  rintro x ⟨y,z,hy,hz⟩
  refine ⟨x.isIntegral_coe,fun φ => (norm_embedding_le_house _ φ).trans ?_⟩
  by_contra! h
  have hp := (exp_pos t).trans h
  obtain ⟨τ,-,hτ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ψ : K →+* ℂ => ‖ψ (x:K)‖₊)
  apply ht (log (house (x:K))) ((lt_log_iff_exp_lt hp).2 h).le τ x y z hy hz (exp_log hp).symm
  rw [exp_log hp, house_eq_sup', hτ]
  rfl
/- 以下平方类引理改编自 lsernau/abc-lean (6b1a33c, Apache-2.0)
   src/Theorems/Bridge/SiegelDescent.lean，删去了 S-整数和升次部分。 -/
open NumberField IsDedekindDomain Polynomial Ideal nonZeroDivisors

namespace Descent

lemma exists_sq_mul_squarefree {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (x : R) : ∃ m i, x = m^2 * i ∧ Squarefree i := by
  classical
  induction x using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨0,1,by simp,squarefree_one⟩
  | unit u hu => exact ⟨1,u,by simp,squarefree_one.squarefree_of_dvd hu.dvd⟩
  | mul z p _ hp ih =>
    obtain ⟨m,i,rfl,hi⟩ := ih
    by_cases h : p ∣ i
    · obtain ⟨j,rfl⟩ := h
      exact ⟨p*m,j,by rw [mul_pow, sq p]; ac_rfl,hi.squarefree_of_dvd (dvd_mul_left _ _)⟩
    exact ⟨m,p*i,by ac_rfl,squarefree_mul_iff.mpr ⟨hp.isRelPrime_iff_not_dvd.mpr h,hp.squarefree,hi⟩⟩



theorem span_mul_span_eq_sq {R : Type*} [CommRing R] {z q D y : R} (hy : z * (z * q + D) = y * y) :
    span {z} * span {z, y, D} = span {z, y} ^ 2 := by
  
  have hyy : y * y = z * D + q * (z * z) := by linear_combination -hy
  calc span {z} * span {z, y, D}
    _ = span {z * y} ⊔ span {z * z, z * D} := by
      simp only [span_insert, Ideal.mul_sup, span_singleton_mul_span_singleton, sup_left_comm]
    _ = span {z * y} ⊔ span {z * z, y * y} := by rw [hyy, span_pair_add_mul_left]
    _ = span {z, y} ^ 2 := by
      rw [sq, span_pair_mul_span_pair]
      simp [span_insert, mul_comm y z, sup_left_comm]


theorem exists_finite_isSquare_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Finite (ClassGroup R)] [Group.FG Rˣ] {D : R} (hD : D ≠ 0) :
    ∃ A : Set R, A.Finite ∧ 0 ∉ A ∧ ∀ (z q c : R) (N : ℕ), z ≠ 0 → c ∣ D ^ N →
      IsSquare (z * (z * q + c)) → ∃ a ∈ A, IsSquare (a * z) := by
  
  
  have factor (z : {z : R // z ≠ 0 ∧
      ∃ (q c : R) (N : ℕ), c ∣ D ^ N ∧ IsSquare (z * (z * q + c))}) :
      ∃ (I : {I // I ∣ span {D}}) (L : (Ideal R)⁰), span {z.1} * I.1 = L.1 ^ 2 := by
    obtain ⟨z, hz, q, c, N, hc, y, hy⟩ := z
    
    obtain ⟨M, I, hI, squarefree⟩ := exists_sq_mul_squarefree (span {z, y, c})
    have square : M ^ 2 * (span {z} * I) = span {z, y} ^ 2 := by
      rw [mul_left_comm, ← hI, span_mul_span_eq_sq hy]
    obtain ⟨L, hL⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, square.symm⟩
    have ne_zero : M * L ≠ 0 := by simp [← hL, hz]
    refine ⟨⟨I, squarefree.isRadical N _ ?_⟩,
      ⟨L, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ne_zero)⟩,
      mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul ne_zero)) (by rw [square, hL, mul_pow])⟩
    rw [span_singleton_pow]
    have mem : D ^ N ∈ span {z, y, c} := mem_of_dvd _ hc (subset_span (by simp))
    exact (Dvd.intro_left _ hI.symm).trans (dvd_span_singleton.2 mem)
  choose I L factor using factor
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd (span {D}) (by simpa using hD)
  obtain ⟨Z, -, Z_finite, hZ⟩ := Set.Finite.exists_subset_finite_image_eq
    (f := fun z ↦ (I z, ClassGroup.mk0 (L z))) (s := .univ) (Set.toFinite _) le_rfl
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ two_ne_zero
  let squareClass := Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range
  refine ⟨Set.image2 (fun (c : squareClass) w ↦ c.out * w.1) .univ Z,
    Set.finite_univ.image2 _ Z_finite, ?_, fun z q c N hz hc hzq ↦ ?_⟩
  · rintro ⟨c, -, w, -, hw⟩
    exact mul_ne_zero c.out.ne_zero w.2.1 hw
  obtain ⟨w, hw, same⟩ := hZ.ge ⟨⟨z, hz, q, c, N, hc, hzq⟩, trivial, rfl⟩
  obtain ⟨same_I, same_class⟩ := Prod.ext_iff.1 same
  obtain ⟨α, β, hα, -, hαβ⟩ := ClassGroup.mk0_eq_mk0_iff.1 same_class.symm
  have associated : Associated (β ^ 2 * w.1) (α ^ 2 * z) := by
    have hI : (I w).1 ≠ 0 := ne_zero_of_dvd_ne_zero (by simpa using hD) (I w).2
    rw [← span_singleton_eq_span_singleton, ← mul_left_inj' hI,
      ← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton, mul_assoc,
      mul_assoc, factor, show I w = I _ from same_I, factor ⟨z, hz, q, c, N, hc, hzq⟩,
      ← span_singleton_pow, ← span_singleton_pow, ← mul_pow, ← mul_pow, hαβ]
  obtain ⟨u, hu⟩ := associated
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom 2 : Rˣ →* Rˣ).range u
  refine ⟨_, ⟨(u : squareClass), trivial, w, hw, rfl⟩, ?_⟩
  have square : (u * s * β * w.1) ^ 2 = α ^ 2 * ((u : squareClass).out * w.1 * z) := by
    rw [hs]
    push_cast [powMonoidHom_apply]
    linear_combination u * s ^ 2 * w.1 * hu
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, square⟩
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero 2 hα) (by rw [← square, ht]; ring)⟩

variable {K : Type} [Field K] [NumberField K] {p : ℕ}


theorem exists_finite_eq_add_sq_div (hp : p ≠ 0) {r : K} {h : K[X]} (hr : h.eval r ≠ 0) :
    ∃ E : Set K, E.Finite ∧ 0 ∉ E ∧ ∀ x : K, (∃ N : ℕ, IsIntegral ℤ (p ^ N * x)) → x ≠ r →
      IsSquare ((x - r) * h.eval x) →
      ∃ e ∈ E, ∃ u : K, (∃ N : ℕ, IsIntegral ℤ (p ^ N * u)) ∧ x = r + e⁻¹ * u ^ 2 := by
  
  
  obtain ⟨ρ, d, hd, rfl⟩ : ∃ ρ d : 𝓞 K, d ∈ (𝓞 K)⁰ ∧ (ρ / d : K) = r := by
    simpa using IsFractionRing.div_surjective (A := 𝓞 K) r
  have hd : (d : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hd
  obtain ⟨G, b, hb, hG⟩ : ∃ G : (𝓞 K)[X], ∃ b ∈ (𝓞 K)⁰, G.map (algebraMap _ K) =
      b • (C (d : K)⁻¹ * h.comp (C (ρ / d : K) + C (d : K)⁻¹ * X)) :=
    ⟨_, IsLocalization.integerNormalization_spec _ _⟩
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have split (t : K) :
      t * aeval t G.divX + G.coeff 0 = b * ((d : K)⁻¹ * h.eval (ρ / d + (d : K)⁻¹ * t)) := by
    have := congrArg (eval t) hG
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply _ K, eval_map_algebraMap,
      ← G.X_mul_divX_add] at this
    simpa [-X_mul_divX_add] using this
  have hG₀ : G.coeff 0 ≠ 0 := fun h₀ ↦ by simpa [h₀, hb, hd, hr] using split 0
  haveI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  obtain ⟨A, A_finite, hA, square⟩ :=
    exists_finite_isSquare_mul (mul_ne_zero (mul_ne_zero hb hG₀) (Nat.cast_ne_zero.2 hp))
  refine ⟨(fun a : 𝓞 K ↦ (a * d : K)) '' A, A_finite.image _, ?_, fun x ⟨N, hN⟩ hx ⟨y, hy⟩ ↦ ?_⟩
  · rintro ⟨a, ha, h₀⟩
    obtain rfl : a = 0 := by simpa [hd] using h₀
    exact hA ha
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨ξ, hξ⟩ : ∃ ξ : 𝓞 K, ξ = p ^ N * x := ⟨⟨_, hN⟩, rfl⟩
  obtain ⟨t, ζ, ht, hζ⟩ : ∃ (t : K) (ζ : 𝓞 K), x = ρ / d + (d : K)⁻¹ * t ∧ ζ = p ^ N * t :=
    ⟨d * x - ρ, d * ξ - p ^ N * ρ, by field, by push_cast [hξ]; ring⟩
  obtain ⟨M, z, q, hz, hq⟩ : ∃ (M : ℕ) (z q : 𝓞 K),
      z = (p ^ M) ^ 2 * t ∧ (q : K) = (p ^ M) ^ 2 * aeval t G.divX := by
    refine ⟨N * (G.divX.natDegree + 1), (p ^ N) ^ (2 * G.divX.natDegree + 1) * ζ,
      (p ^ N) ^ (G.divX.natDegree + 2) * (G.divX.scaleRoots (p ^ N)).eval ζ, ?_, ?_⟩
    · push_cast [hζ]
      ring
    · have := scaleRoots_eval₂_mul (p := G.divX) (algebraMap (𝓞 K) K) t (p ^ N)
      rw [map_pow, map_natCast, ← hζ, eval₂_at_apply, ← aeval_def] at this
      push_cast [this]
      ring
  have hz₀ : z ≠ 0 := fun h₀ ↦ hx (by simp_all)
  have integral :
      ((p ^ M) ^ 3 * b * y : K) ^ 2 = (z * (z * (b * q) + (p ^ M) ^ 4 * b * G.coeff 0) : 𝓞 K) := by
    have value := split t
    rw [← ht] at value
    push_cast [hz, hq]
    linear_combination (p ^ M) ^ 6 * b * (-b * hy + b * h.eval x * ht - t * value)
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := 𝓞 K)
    two_pos (by rw [integral]; exact isIntegral_algebraMap)
  obtain ⟨a, ha, u, hu⟩ := square z (b * q) ((p ^ M) ^ 4 * b * G.coeff 0) (M * 4 + 1) hz₀
    ⟨(b * G.coeff 0) ^ (M * 4) * p, by ring⟩
    ⟨w, RingOfIntegers.ext (by simp [← integral, ← hw, sq])⟩
  have ha₀ : (a : K) ≠ 0 := by simpa using ne_of_mem_of_not_mem ha hA
  have hu : (u : K) ^ 2 = a * z := by exact_mod_cast (hu.trans (sq u).symm).symm
  refine ⟨_, ⟨a, ha, rfl⟩, u / p ^ M, ⟨M, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero M hp)]
    exact u.isIntegral_coe
  · rw [ht, div_pow, hu, hz]
    field


end Descent

def Bounds := ∀ (L : Type) [Field L] [NumberField L] (τ : L →+* ℂ), LB τ

lemma three_sq (hb : Bounds) {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    {x : K | IsIntegral ℤ x ∧ IsSquare (x-a) ∧ IsSquare (x-b) ∧ IsSquare (x-c)}.Finite := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰ ({a,b,c} : Finset K)
  let D : K := d.val
  have dn : D ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero d.property)
  have clear (r : K) (hr : r ∈ ({a,b,c} : Finset K)) : IsIntegral ℤ (D^2*r) := by
    obtain ⟨z,hz⟩ := hd r hr
    rw [Algebra.smul_def] at hz
    rw [sq, mul_assoc]
    exact d.val.isIntegral_coe.mul (show IsIntegral ℤ (D*r) from hz ▸ z.isIntegral_coe)
  have ha := clear a (by simp)
  have hb₁ := clear b (by simp)
  have hc := clear c (by simp)
  let A : 𝓞 K := ⟨D^2*b-D^2*a,hb₁.sub ha⟩
  let B : 𝓞 K := ⟨D^2*c-D^2*a,hc.sub ha⟩
  have hA : A ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (show D^2*b-D^2*a ≠ 0 by rw [← mul_sub]; exact mul_ne_zero (pow_ne_zero _ dn) (sub_ne_zero.mpr ab.symm))
  have hB : B ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (show D^2*c-D^2*a ≠ 0 by rw [← mul_sub]; exact mul_ne_zero (pow_ne_zero _ dn) (sub_ne_zero.mpr ac.symm))
  have hAB : A ≠ B := fun h => bc (mul_left_cancel₀ (pow_ne_zero 2 dn)
    (sub_left_inj.mp (congrArg (fun q : 𝓞 K => (q : K)) h)))
  refine ((finite_three (hb K) A B hA hB hAB).image (fun u : 𝓞 K => (u:K)^2 / D^2 + a)).subset ?_
  rintro x ⟨hx,xa,xb,xc⟩
  have aux (r : K) (hr : IsIntegral ℤ (D^2*r)) (h : IsSquare (x-r)) :
      ∃ u : 𝓞 K, (u:K)^2 = D^2*x-D^2*r := by
    obtain ⟨u,hu⟩ := h
    have he : (D*u)^2 = D^2*x-D^2*r := by rw [← mul_sub, hu]; ring
    exact ⟨⟨D*u, IsIntegral.of_pow two_pos (he.symm ▸
      (((d.val.isIntegral_coe.pow 2).mul hx).sub hr))⟩,he⟩
  obtain ⟨u,hu⟩ := aux a ha xa
  obtain ⟨v,hv⟩ := aux b hb₁ xb
  obtain ⟨w,hw⟩ := aux c hc xc
  refine ⟨u,⟨v,w,?_,?_⟩,?_⟩
  · apply RingOfIntegers.ext
    push_cast
    change (u:K)^2-(v:K)^2 = D^2*b-D^2*a
    rw [hu,hv]; ring
  · apply RingOfIntegers.ext
    push_cast
    change (u:K)^2-(w:K)^2 = D^2*c-D^2*a
    rw [hu,hw]; ring
  · dsimp only; rw [hu]; field

lemma three_twist (hb : Bounds) {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e f g : K) :
    {x : K | IsIntegral ℤ x ∧ (∃ u, x=a+e*u^2) ∧ (∃ v, x=b+f*v^2) ∧
      (∃ w, x=c+g*w^2)}.Finite := by
  classical
  let M := AlgebraicClosure K
  obtain ⟨E,hE⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K M e) two_pos
  obtain ⟨F,hF⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K M f) two_pos
  obtain ⟨G,hG⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K M g) two_pos
  let L := IntermediateField.adjoin K ({E,F,G} : Set M)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : NumberField L := .of_module_finite K L
  let i := algebraMap K L
  have hi : Function.Injective i := i.injective
  have aux {x r d u : K} {v : M} (hv : v ∈ ({E,F,G} : Set M))
      (hv' : v^2 = algebraMap K M d) (hx : x=r+d*u^2) : IsSquare (i x - i r) := by
    let V : L := ⟨v,IntermediateField.subset_adjoin K _ hv⟩
    have hV : V^2 = i d := by apply Subtype.ext; exact hv'
    refine ⟨V * i u,?_⟩
    rw [hx, map_add, map_mul, map_pow, ← hV]
    ring
  refine ((three_sq hb (hi.ne ab) (hi.ne ac) (hi.ne bc)).preimage hi.injOn).subset ?_
  rintro x ⟨hx,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
  exact ⟨map_isIntegral_int i hx,aux (by simp) hE hu,aux (by simp) hF hv,aux (by simp) hG hw⟩

lemma twists {p : K[X]} (hp : p.Separable) {a : K} (ha : a ∈ p.roots) :
    ∃ E : Set K, E.Finite ∧ ∀ x : K, IsIntegral ℤ x → IsSquare (p.eval x) →
      ∃ e ∈ E, ∃ u, x = a + e*u^2 := by
  obtain ⟨h,he⟩ := dvd_iff_isRoot.2 (mem_roots'.mp ha).2
  rw [he] at hp
  have hne : h.eval a ≠ 0 := fun h₀ ↦ by
    have coprime := hp.isCoprime.map (evalRingHom a)
    simp [h₀] at coprime
  obtain ⟨E,hE,_,hh⟩ := Descent.exists_finite_eq_add_sq_div one_ne_zero hne
  refine ⟨insert 0 (Inv.inv '' E), (hE.image _).insert _,fun x hx hs => ?_⟩
  by_cases hxa : x = a
  · exact ⟨0,Set.mem_insert _ _,0,by simpa⟩
  rw [he, eval_mul, eval_sub, eval_X, eval_C] at hs
  obtain ⟨e,he',u,_,hu⟩ := hh x ⟨0,by simpa⟩ hxa hs
  exact ⟨e⁻¹,Set.mem_insert_of_mem _ ⟨e,he',rfl⟩,u,hu⟩

lemma siegel (hb : Bounds) {p : ℚ[X]} (hp : Squarefree p) (hd : p.natDegree = 4) :
    {n : ℤ | IsSquare (p.eval (n:ℚ))}.Finite := by
  classical
  let L := p.SplittingField
  haveI : NumberField L := .of_module_finite ℚ L
  let q := p.map (algebraMap ℚ L)
  have hq : q.Separable := (PerfectField.separable_iff_squarefree.2 hp).map
  have hs : q.Splits := SplittingField.splits p
  have hh : 2 < q.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hq), ← hs.natDegree_eq_card_roots,
        show q.natDegree = p.natDegree from natDegree_map _, hd]
    decide
  obtain ⟨a,b,c,ha,hb₁,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp hh
  obtain ⟨E,hE,e⟩ := twists hq (Multiset.mem_toFinset.mp ha)
  obtain ⟨F,hF,f⟩ := twists hq (Multiset.mem_toFinset.mp hb₁)
  obtain ⟨G,hG,g⟩ := twists hq (Multiset.mem_toFinset.mp hc)
  refine ((hE.biUnion fun i _ => hF.biUnion fun j _ => hG.biUnion fun k _ =>
    three_twist hb ab ac bc i j k).preimage (Int.cast_injective (α:=L)).injOn).subset ?_
  intro n hn
  have hn' : IsSquare (q.eval (n:L)) := by
    have h' := IsSquare.map (algebraMap ℚ L) (show IsSquare (p.eval (n:ℚ)) from hn)
    rw [← eval_map_apply, map_intCast] at h'
    exact h'
  obtain ⟨i,hi,u⟩ := e n (isIntegral_intCast _) hn'
  obtain ⟨j,hj,v⟩ := f n (isIntegral_intCast _) hn'
  obtain ⟨k,hk,w⟩ := g n (isIntegral_intCast _) hn'
  exact Set.mem_biUnion hi (Set.mem_biUnion hj (Set.mem_biUnion hk ⟨isIntegral_intCast _,u,v,w⟩))

lemma rat_sq {p : ℤ[X]} (h : Squarefree p) : Squarefree (p.map (algebraMap ℤ ℚ)) := by
  letI : Algebra ℤ[X] ℚ[X] := Polynomial.algebra ℤ ℚ
  letI := Polynomial.isLocalization ℤ⁰ ℚ
  have hr := (isRadical_iff_span_singleton.mp h.isRadical).radical
  have hm := IsLocalization.map_radical (ℤ⁰.map (C : ℤ →+* ℤ[X])) ℚ[X] (Ideal.span {p})
  rw [hr, Ideal.map_span, Set.image_singleton] at hm
  have hr' := isRadical_iff_span_singleton.mpr (Ideal.radical_eq_iff.mp hm.symm)
  apply hr'.squarefree
  change p.map (algebraMap ℤ ℚ) ≠ 0
  exact (Polynomial.map_ne_zero_iff (Int.cast_injective (α:=ℚ))).mpr h.ne_zero

lemma scaled_sq {p : ℚ[X]} (h : Squarefree p) {v : ℚ} (hv : v ≠ 0) :
    Squarefree (p.comp (C v⁻¹ * X)) := by
  let f := compRingHom (C v⁻¹ * X)
  let g := compRingHom (C v * X)
  have left (r : ℚ[X]) : g (f r) = r := by
    simp [f,g,comp_assoc, mul_comp, ← mul_assoc, ← C_mul,hv]
  have right (r : ℚ[X]) : f (g r) = r := by
    simp [f,g,comp_assoc, mul_comp, ← mul_assoc, ← C_mul,hv]
  intro r hr
  have hd := map_dvd g (show r*r ∣ f p from hr)
  rw [map_mul, left] at hd
  exact right r ▸ (h _ hd).map f

abbrev Form := MvPolynomial (Fin 2) ℤ

lemma dehom {F : Form} (hf : F.IsHomogeneous 4) (hs : Squarefree F)
    (hx : ¬ MvPolynomial.X 1 ∣ F) :
    ∃ p : ℤ[X], p.natDegree = 4 ∧ p.homogenize 4 = F ∧ Squarefree p := by
  let p : ℤ[X] := MvPolynomial.aeval ![X,1] F
  have he : p.homogenize 4 = F := homogenize_eq_of_isHomogeneous hf rfl
  have hu : p.natDegree ≤ 4 := by
    unfold p
    rw [F.as_sum, MvPolynomial.aeval_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm' : m.weight 1 = 4 := hf (by simpa using hm)
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] at hm'
    rw [MvPolynomial.aeval_monomial]
    simp [Finsupp.prod_fintype, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one, ← C_eq_algebraMap]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have hd : p.natDegree = 4 := by
    by_contra h
    have h1 := homogenize_mul p 1 (show p.natDegree ≤ 3 by omega) (show (1:ℤ[X]).natDegree ≤ 1 by simp)
    rw [mul_one,show 3+1=4 by rfl,he,homogenize_one,pow_one] at h1
    exact hx ⟨_,h1.trans (mul_comm _ _)⟩
  refine ⟨p,hd,he,fun q hq => ?_⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; simp [hq] at hd
  have hh := homogenize_dvd hq
  rw [hd,he,natDegree_mul hq0 hq0,homogenize_mul _ _ le_rfl le_rfl] at hh
  have := (hs _ hh).map (MvPolynomial.aeval ![X,1] : Form →ₐ[ℤ] ℤ[X])
  rwa [aeval_homogenize_X_one _ le_rfl] at this

lemma divides {p : ℤ[X]} (hd : p.natDegree = 4) {u v : ℤ} (hc : IsCoprime u v)
    (h : v ∣ MvPolynomial.eval ![u,v] (p.homogenize 4)) : v ∣ p.leadingCoeff := by
  have hl : p.eraseLead.natDegree ≤ 3 := by
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
    · omega
    · simp [h]
  have he := homogenize_mul p.eraseLead 1 hl (show (1:ℤ[X]).natDegree ≤ 1 by simp)
  rw [mul_one,show 3+1=4 by rfl,homogenize_one,pow_one] at he
  have hp := p.eraseLead_add_C_mul_X_pow
  rw [hd] at hp
  rw [← hp, homogenize_add, he, homogenize_C_mul, homogenize_X_pow le_rfl] at h
  simp only [tsub_self,pow_zero,mul_one,map_add,map_mul,map_pow,MvPolynomial.eval_X,
    MvPolynomial.eval_C,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact (hc.symm.pow_right (n:=4)).dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_left v _)).mp h)

lemma fibers (hb : Bounds) {p : ℤ[X]} (hd : p.natDegree = 4) (hs : Squarefree p)
    (k v : ℤ) (hv : v ≠ 0) :
    {u : ℤ | ∃ z : ℤ, MvPolynomial.eval ![u,v] (p.homogenize 4) = k * z^2}.Finite := by
  let q := p.map (algebraMap ℤ ℚ)
  have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv
  let r := q.comp (C (v:ℚ)⁻¹ * X)
  have hq : q.natDegree = 4 := (natDegree_map_eq_of_injective (f:=algebraMap ℤ ℚ) Int.cast_injective p).trans hd
  have hr : r.natDegree = 4 := by
    rw [show r = q.comp (C (v:ℚ)⁻¹ * X) from rfl, natDegree_comp, hq, natDegree_C_mul (inv_ne_zero hv'), natDegree_X]
  have hrs : Squarefree r := scaled_sq (rat_sq hs) hv'
  let m : ℚ := if k = 0 then 1 else k
  have hm : m ≠ 0 := by unfold m; split <;> simp_all
  have hsq : Squarefree (C m * r) := hrs.squarefree_of_dvd
    (by simpa using mul_dvd_mul ((isUnit_C.mpr hm.isUnit).dvd : C m ∣ (1:ℚ[X])) (dvd_refl r))
  refine (siegel hb hsq (by rw [natDegree_C_mul hm,hr])).subset ?_
  rintro u ⟨z,hz⟩
  have h := congrArg (algebraMap ℤ ℚ) hz
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_eq_eval_map, ← homogenize_map,
    eval_homogenize hq.le _ (by simpa using hv')] at h
  simp only [Function.comp_apply, Matrix.cons_val_zero,Matrix.cons_val_one,
    map_mul,map_pow] at h
  change q.eval ((u:ℚ)/v) * (v:ℚ)^4 = (k:ℚ)*z^2 at h
  change IsSquare ((C m * r).eval (u:ℚ))
  rw [eval_mul, eval_C,show r = q.comp _ from rfl,eval_comp,eval_mul,eval_C,eval_X,
    mul_comm (v:ℚ)⁻¹, ← div_eq_mul_inv]
  refine ⟨(k:ℚ)*z/(v:ℚ)^2,?_⟩
  field_simp
  unfold m
  split
  · rename_i hk
    subst k
    norm_num at h ⊢
    grind
  · linear_combination (k:ℚ) * h

end Quartic
namespace Quartic
open MvPolynomial OMA.S_mo_474396

lemma transform (F : Form) (hf : F.IsHomogeneous 4) (hs : Squarefree F)
    (a b s t d : ℤ) (h : a*s+b*t=1)
    (hr : IsRelPrime F (C (d*a) * X 0 + C (d*b) * X 1)) :
    ∃ P : Form, P.IsHomogeneous 4 ∧ Squarefree P ∧ ¬ X 1 ∣ P ∧
    ∀ u v : ℤ, eval ![u,v] P = eval ![b*u+s*v, -a*u+t*v] F := by
  let f : Fin 2 → Form := ![C b*X 0+C s*X 1,C (-a)*X 0+C t*X 1]
  let g : Fin 2 → Form := ![C t*X 0+C (-s)*X 1,C a*X 0+C b*X 1]
  have hh : (a : Form) * ↑s + ↑b * ↑t = 1 := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_one] using
      congrArg (fun n : ℤ => (n : Form)) h
  have left (P : Form) : bind₁ g (bind₁ f P) = P := by
    rw [bind₁_bind₁, show (fun i => bind₁ g (f i)) = X by
      funext i
      fin_cases i <;> simp [f,g]
      · linear_combination X 0 * hh
      · linear_combination X 1 * hh, bind₁_X_left]
    rfl
  have right (P : Form) : bind₁ f (bind₁ g P) = P := by
    rw [bind₁_bind₁, show (fun i => bind₁ f (g i)) = X by
      funext i
      fin_cases i <;> simp [f,g]
      · linear_combination X 0 * hh
      · linear_combination X 1 * hh, bind₁_X_left]
    rfl
  refine ⟨bind₁ f F,?_,?_,?_,?_⟩
  · exact hf.aeval (n:=1) f (by
      intro i
      fin_cases i <;> exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  · intro r hq
    have he := map_dvd (bind₁ g) hq
    rw [map_mul,left] at he
    have := (hs _ he).map (bind₁ f)
    rwa [right] at this
  · intro hq
    have he := map_dvd (bind₁ g) hq
    rw [bind₁_X_right,left] at he
    have hu := hr he (by
      refine ⟨C d,?_⟩
      simp [g]; ring)
    have := hu.map (bind₁ f)
    rw [← bind₁_X_right g (1 : Fin 2)] at this
    rw [right] at this
    exact X_prime.not_isUnit this
  · intro u v
    change aeval ![u,v] (bind₁ f F) = aeval ![b*u+s*v,-a*u+t*v] F
    rw [aeval_bind₁]
    congr 2
    funext i
    fin_cases i <;> simp [f]

set_option maxHeartbeats 800000 in
theorem impossible (hb : Bounds) : ¬ (type_of% @OMA.S_mo_474396.main) := by
  rintro ⟨F,A,B,k,hf,-,hs,hn,hr,hi⟩
  let d : ℤ := Int.gcd A B
  have hd : d ≠ 0 := by
    intro hd
    have ha : d ∣ A := Int.gcd_dvd_left _ _
    have hb : d ∣ B := Int.gcd_dvd_right _ _
    simp [hd] at ha hb
    tauto
  obtain ⟨a,ha⟩ : d ∣ A := Int.gcd_dvd_left _ _
  obtain ⟨b,hb'⟩ : d ∣ B := Int.gcd_dvd_right _ _
  let s := Int.gcdA A B
  let t := Int.gcdB A B
  have h : a*s+b*t=1 := by
    apply mul_left_cancel₀ hd
    calc
      _ = A*s+B*t := by rw [ha,hb']; ring
      _ = d*1 := by rw [mul_one]; exact (Int.gcd_eq_gcd_ab A B).symm
  rw [ha,hb'] at hr
  obtain ⟨P,hP,hS,hX,he⟩ := transform F hf hs a b s t d h hr
  obtain ⟨p,hp,hq,hps⟩ := dehom hP hS hX
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hps.ne_zero
  have fin : {v : ℤ | v ∣ p.leadingCoeff}.Finite := Set.finite_def.mpr
    ⟨UniqueFactorizationMonoid.fintypeSubtypeDvd _ hl⟩
  apply hi
  refine (fin.biUnion fun v hv =>
    (fibers hb hp hps k v (ne_zero_of_dvd_ne_zero hl hv)).image
      (fun u => (b*u+s*v,-a*u+t*v))).subset ?_
  rintro ⟨x,y⟩ ⟨⟨z,hz⟩,hg⟩
  change eval ![x,y] F = k * (A*x+B*y)^2 * z^2 at hz
  let u := t*x-s*y
  let v := a*x+b*y
  have hx : b*u+s*v = x := by unfold u v; linear_combination x*h
  have hy : -a*u+t*v = y := by unfold u v; linear_combination y*h
  have hc : IsCoprime u v := by
    obtain ⟨l,r,hlr⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (show Int.gcd x y = 1 from hg)
    refine ⟨l*b-r*a,l*s+r*t,?_⟩
    linear_combination l*hx+r*hy+hlr
  have eq : eval ![u,v] (p.homogenize 4) = k*(d*v*z)^2 := by
    rw [hq,he,hx,hy,hz,ha,hb']
    unfold v
    ring
  have hv := divides hp hc (by rw [eq]; exact ⟨k*d^2*v*z^2,by ring⟩)
  exact Set.mem_biUnion hv ⟨u,⟨d*v*z,eq⟩,Prod.ext hx hy⟩

theorem bounds_proof : Bounds := by
  intro L _ _ τ n α l hl
  obtain ⟨C,hC⟩ := Matveev.Baker.baker_core τ n α l hl
  refine ⟨C,fun B hB f hf => ?_⟩
  have h := hC B hB 1 0 (fun i => (f i:L))
    (Matveev.Sized.zero.mono (by linarith)) (fun i =>
      (Matveev.Sized.intCast _).mono (max_le (by linarith) (hf i)))
  simpa only [map_zero, zero_add, map_intCast] using h

end Quartic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474396.main) :=
  Quartic.impossible Quartic.bounds_proof
