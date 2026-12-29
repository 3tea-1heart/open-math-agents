import OMAReductions.R_mo_385398_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

-- uses note #2657230
-- uses note #2657244
-- uses note #2657869

/-!
Adapted from @Ho2ru's permanent certificate for MO 385398 and
the symmetrization argument in the cited LTS desk notes.
The new weighted complex pairing and character orthogonality
give an exact identity for a coefficient of the original determinant.
-/

namespace Mo385398Path
noncomputable section
open MvPolynomial Matrix OMA.S_mo_385398
open Finset hiding diffs
open scoped ComplexConjugate

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ} {ζ : ℂ}

def ones (ι : Type) [Fintype ι] : ι →₀ ℕ := ∑ i, .single i 1
def lin (a : ι → ℂ) : MvPolynomial ι ℂ := ∑ i, a i • X i

lemma lin_sub (a b : ι → ℂ) : lin (fun i => a i - b i) = lin a - lin b := by
  simp only [lin, sub_smul, sum_sub_distrib]

lemma coeff_perm (A : Matrix ι ι ℂ) : coeff (ones ι) (∏ i, lin fun j => A j i) = A.permanent := by
  unfold lin permanent
  rw [Fintype.prod_sum, coeff_sum]
  refine (Fintype.sum_of_injective _ Equiv.coe_fn_injective _ _ (fun f hf => ?_) fun e => ?_).symm <;>
    simp only [prod_smul, X, ← monomial_sum_one, coeff_smul, coeff_monomial]
  · rw [if_neg, smul_zero]
    refine fun h => hf ⟨.ofBijective f (Finite.surjective_iff_bijective.mp fun j => ?_), rfl⟩
    by_contra! hj
    simpa [ones, Finsupp.single_apply, hj] using congr($h j)
  · rw [Equiv.sum_comp e (Finsupp.single · 1), ← ones, if_pos rfl, smul_eq_mul, mul_one]

abbrev E (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j}
abbrev S (n : ℕ) := Equiv.Perm (Fin n)

lemma edgeProd {R} [CommRing R] (x : Fin n → R) :
    ∏ e : E n, (x e.2.val - x e.1) = (vandermonde x).det := by
  rw [det_vandermonde, Fintype.prod_sigma]
  exact prod_congr rfl fun i _ => (prod_subtype _ (fun _ => mem_Ioi) fun j => x j - x i).symm

def β (i k : Fin n) : ℂ := (if k.val = i.val then 1 else 0) - if k.val + 1 = i.val then 1 else 0
def T (k : Fin n) (e : E n) : ℂ := β e.2.val k - β e.1 k
def M (σ : S n) : Matrix (E n) (E n) ℂ :=
  of fun f e => T (σ.symm f.2.val) e - T (σ.symm f.1) e

def incidence (k : Fin n) : MvPolynomial (E n) ℂ :=
  lin fun f => (if f.2.val = k then 1 else 0) - if f.1 = k then 1 else 0

lemma perm0 (h : D n = 0) : (M (1 : S n)).permanent = 0 := by
  have dual (σ : S n) : (M σ).permanent =
      (σ.sign : ℤ) • coeff (ones (E n)) (vandermonde fun i => lin (T i)).det := by
    rw [← permanent_transpose, ← coeff_perm, ← coeff_smul, zsmul_eq_mul, ← σ.sign_symm,
      ← det_permute]
    simp only [transpose_apply, M, of_apply, lin_sub]
    exact congrArg _ (edgeProd fun i => lin (T (σ.symm i)))
  have entry (σ : S n) (i : Fin n) : aeval incidence (diffs n σ i) =
      lin fun f => β i (σ.symm f.2.val) - β i (σ.symm f.1) := by
    obtain ⟨_ | m, hi⟩ := i <;>
      simp [diffs, incidence, ← lin_sub, β, ← Equiv.symm_apply_eq, Fin.ext_iff, sub_sub_sub_comm]
  have key (σ : S n) :
      coeff (ones (E n)) (aeval incidence (vandermonde (diffs n σ)).det) = (M σ).permanent := by
    rw [← coeff_perm, ← edgeProd, map_prod]
    simp only [map_sub, entry, ← lin_sub, M, T, of_apply, sub_sub_sub_comm]
  have t : coeff (ones (E n)) (aeval incidence (D n)) = 0 := by simp [h]
  simp only [D, map_sum, coeff_sum, ← zsmul_eq_mul, map_zsmul, coeff_smul,
    key, dual, smul_smul, Int.units_coe_mul_self, one_smul, sum_const] at t
  rw [dual, (smul_eq_zero.mp t).resolve_left Fintype.card_ne_zero, smul_zero]

-- Weighted complex form of @Ho2ru's pairing trick in the MO 385398 desk notes.
def sym (R : ι → κ → ℂ) (f : ι → κ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∏ i, R (σ i) (f i)

def kernel (R : ι → κ → ℂ) (u : κ → ℂ) : Matrix ι ι ℂ :=
  of fun i j => ∑ r, R i r * conj (R j r) * u r

lemma weighted (R : ι → κ → ℂ) (u : κ → ℂ) :
    (∑ f, sym R f * conj (sym R f) * ∏ i, u (f i)) =
      (Fintype.card (Equiv.Perm ι) : ℂ) * (kernel R u).permanent := by
  have pair (τ : Equiv.Perm ι) :
      (∑ f : ι → κ, sym R f * (∏ i, conj (R (τ i) (f i))) * ∏ i, u (f i)) =
        (kernel R u).permanent := by
    simp only [sym, sum_mul, ← prod_mul_distrib]
    rw [sum_comm, ← permanent_permute_rows τ]
    simp only [permanent, kernel, submatrix_apply, of_apply, id, Fintype.prod_sum]
  simp_rw [show ∀ f, conj (sym R f) = ∑ τ : Equiv.Perm ι, ∏ i, conj (R (τ i) (f i)) from
    fun f => by simp only [sym, map_sum, map_prod], mul_sum, sum_mul]
  rw [sum_comm]
  simp [pair]

def edge (ζ : ℂ) (e : E n) (r : Fin (n+1)) : ℂ :=
  (ζ^e.2.val.val)^r.val - (ζ^e.1.val)^r.val

def diffWeight (ζ : ℂ) (r : Fin (n+1)) : ℂ := 1 - ζ^r.val

lemma char_sum (hζ : IsPrimitiveRoot ζ (n+1)) (i j : ℕ) (hi : i < n+1) (hj : j < n+1) :
    (∑ r : Fin (n+1), (ζ^i / ζ^j)^r.val) = if i = j then (n+1 : ℂ) else 0 := by
  have h0 : ζ ≠ 0 := hζ.ne_zero n.succ_ne_zero
  rw [Fin.sum_univ_eq_sum_range ((ζ^i / ζ^j)^·)]
  split_ifs with h
  · simp [h, h0]
  · rw [geom_sum_eq, div_pow, pow_right_comm, pow_right_comm ζ j, hζ.pow_eq_one]
    · simp
    · exact fun H => h (hζ.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ h0)).mp H))

lemma shift_row (hζ : IsPrimitiveRoot ζ (n+1)) (i j : Fin n) :
    ∑ r : Fin (n+1), (ζ^i.val)^r.val * conj ((ζ^j.val)^r.val) * diffWeight ζ r =
      (n+1 : ℂ) * β j i := by
  have f (r : ℕ) : (ζ^i.val)^r * conj ((ζ^j.val)^r) * (1 - ζ^r) =
      (ζ^i.val / ζ^j.val)^r - (ζ^(i.val+1) / ζ^j.val)^r := by
    rw [map_pow, map_pow, ← Complex.inv_eq_conj (hζ.norm'_eq_one n.succ_ne_zero), pow_succ]
    simp only [div_eq_mul_inv, mul_pow, inv_pow]
    ring
  simp only [diffWeight, f, sum_sub_distrib]
  rw [char_sum hζ _ _ (by omega) (by omega), char_sum hζ _ _ (by omega) (by omega)]
  simp [β, mul_sub]

lemma kernel_path (hζ : IsPrimitiveRoot ζ (n+1)) :
    kernel (edge (n := n) ζ) (diffWeight ζ) = (n+1 : ℂ) • M (1 : S n) := by
  ext f e
  change _ = (n+1 : ℂ) * (T f.2.val e - T f.1 e)
  simp only [kernel, edge, of_apply, map_sub, sub_mul, mul_sub, sum_sub_distrib, shift_row hζ, T]
  ring

end
end Mo385398Path

theorem OMA.solution : OMA.R_mo_385398_R1_H1_R1.H1 := by
  intro n ζ hζ hz
  have h := Mo385398Path.weighted (Mo385398Path.edge (n := n) ζ) (Mo385398Path.diffWeight ζ)
  rw [Mo385398Path.kernel_path hζ, Matrix.permanent_smul, Mo385398Path.perm0 hz, mul_zero,
    mul_zero] at h
  have t := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul] at t
  exact t
