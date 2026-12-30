import OMAReductions.R_mo_385398_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

-- uses note #2657230
-- uses note #2657869

/-!
The squarefree coefficient and symmetrization arguments adapt @Ho2ru's
MO 385398 desk notes. The entries of one row of the adjugate of a Vandermonde
matrix of linear forms give the permanents for the point sets omitting one vertex.
Their sum vanishes, which kills the zero residue. They agree away from one vertex
because permutations fixing it act transitively on the rest, so Fourier inversion
gives equal masses.
-/

namespace Mo385398
open Finset Matrix MvPolynomial Equiv
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

abbrev E (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j}

def row (ζ : ℂ) (k r : Fin (n+1)) : ℂ := (ζ^k.1)^r.1

def B (ζ : ℂ) : Matrix (E n) (Fin (n+1)) ℂ :=
  of fun e => row ζ e.2.1.castSucc - row ζ e.1.castSucc

def ind (j : Fin (n+1)) (f : E n) : ℂ :=
  (if j = f.2.1.castSucc then 1 else 0) - if j = f.1.castSucc then 1 else 0

def form (j : Fin (n+1)) : MvPolynomial (E n) ℂ := ∑ f, monomial (.single f 1) (ind j f)

def overlap (σ : Perm (Fin (n+1))) : Matrix (E n) (E n) ℂ :=
  of fun f e => ind (σ e.2.1.castSucc) f - ind (σ e.1.castSucc) f

def cof (a : Fin (n+1)) : ℂ :=
  coeff (∑ i, .single i 1) ((vandermonde (form (n := n))).adjugate (.last n) a)

def sym {ι κ : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι κ ℂ) (f : ι → κ) : ℂ :=
  ∑ σ : Perm ι, ∏ i, R (σ i) (f i)

def res (f : E n → Fin (n+1)) : Fin (n+1) := ⟨(∑ e, (f e).1) % (n+1), Nat.mod_lt _ n.succ_pos⟩

def mass (ζ : ℂ) (a : Fin (n+1)) : ℝ := ∑ f, if res f = a then ‖sym (B (n := n) ζ) f‖^2 else 0

-- Weighted form of @Ho2ru's pairing trick.
lemma pair {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (R S : Matrix ι κ ℂ)
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j = ∑ r, R i r * S j r) :
    ∑ f, sym R f * sym S f = Fintype.card (Perm ι) * M.permanent := by
  have h (σ : Perm ι) : ∑ f : ι → κ, ∑ τ : Perm ι, ∏ i, R (σ i) (f i) * S (τ i) (f i) =
      M.permanent := by
    rw [sum_comm, ← permanent_transpose, ← permanent_permute_rows σ]
    exact sum_congr rfl fun τ _ => by simp [hM, Fintype.prod_sum]
  simp_rw [sym, sum_mul_sum, ← prod_mul_distrib]
  rw [sum_comm]
  simp [h]

lemma plane (hζ : IsPrimitiveRoot ζ (n+1)) (k a l : Fin (n+1)) :
    ∑ r, conj (row ζ l r) * row ζ a r * row ζ k r = ((n+1 : ℕ) : ℂ) * if k + a = l then 1 else 0 := by
  have h : ζ^a.1 * ζ^k.1 = ζ^(k+a).1 := by
    rw [← pow_add, add_comm, Fin.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one]
  have c : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one n.succ_ne_zero)).symm
  simp_rw [row, mul_assoc, ← mul_pow, h, map_pow, c, ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range ((ζ⁻¹^l.1 * ζ^(k+a).1) ^ ·)]
  have e : ζ⁻¹^l.1 * ζ^(k+a).1 = 1 ↔ k + a = l := by
    rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ (hζ.ne_zero n.succ_ne_zero)), Fin.ext_iff, eq_comm]
    exact ⟨hζ.pow_inj (k+a).2 l.2, congrArg _⟩
  split_ifs with q
  · rw [e.2 q]
    simp
  · rw [geom_sum_eq (mt e.1 q)]
    simp [mul_pow, pow_right_comm _ _ (n+1), hζ.pow_eq_one]

lemma coeff_perm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    coeff (∑ i, .single i 1) (∏ i, ∑ j, monomial (.single j 1) (M j i)) = M.permanent := by
  simp only [Fintype.prod_sum, coeff_sum, ← monomial_sum_prod, coeff_monomial, ← sum_filter]
  refine (sum_bij (fun (σ : Perm ι) _ => ⇑σ) (fun σ _ => ?_) (fun _ _ _ _ h => DFunLike.coe_injective h)
    (fun f hf => ?_) fun _ _ => rfl).symm
  · simp [Equiv.sum_comp σ fun i => Finsupp.single i 1]
  · refine ⟨ofBijective f (Finite.surjective_iff_bijective.mp fun j => ?_), mem_univ _, rfl⟩
    by_contra h
    have := DFunLike.congr_fun (mem_filter.mp hf).2 j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, not_exists.mp h] at this

lemma key (σ : Perm (Fin (n+1))) :
    (overlap σ).permanent = (Perm.sign σ : ℤ) * cof (n := n) (σ (.last n)) := by
  have h : ∏ e : E n, (form (σ e.2.1.castSucc) - form (σ e.1.castSucc)) =
      (Perm.sign σ : ℤ) * (vandermonde (form (n := n))).adjugate (.last n) (σ (.last n)) := by
    have d : ∏ e : E n, (form (σ e.2.1.castSucc) - form (σ e.1.castSucc)) =
        (vandermonde fun i : Fin n => form (n := n) (σ i.castSucc)).det := by
      rw [det_vandermonde, Fintype.prod_sigma]
      exact prod_congr rfl fun i _ => (prod_subtype (Ioi i) (fun _ => mem_Ioi)
        fun j => form (σ j.castSucc) - form (σ i.castSucc)).symm
    have := adjugate_fin_succ_eq_det_submatrix
      ((vandermonde (form (n := n))).submatrix σ (Equiv.refl _)) (.last n) (.last n)
    rw [adjugate_apply, updateRow_submatrix_equiv] at this
    rw [d, adjugate_apply, ← det_permute]
    simp [← two_mul, pow_mul] at this
    exact this.symm
  have e (e : E n) : ∑ f, monomial (.single f 1) (overlap σ f e) =
      form (σ e.2.1.castSucc) - form (σ e.1.castSucc) := by
    simp [form, overlap]
  rw [← coeff_perm]
  simp only [e, h]
  rw [← zsmul_eq_mul, coeff_smul, zsmul_eq_mul]
  rfl

lemma inv_cof (σ : Perm (Fin (n+1))) : cof (n := n) (σ⁻¹ (.last n)) = cof (σ (.last n)) := by
  have h : overlap (n := n) σ⁻¹ = (overlap σ)ᵀ := by
    ext f e
    simp only [overlap, ind, transpose_apply, of_apply, Perm.inv_def, σ.symm_apply_eq,
      eq_comm (b := σ _)]
    ring
  have := congrArg permanent h
  rw [permanent_transpose, key, key, Perm.sign_inv] at this
  exact mul_left_cancel₀ (by simp) this

lemma const (a b : Fin (n+1)) (ha : a ≠ .last n) (hb : b ≠ .last n) : cof (n := n) a = cof b := by
  have h := inv_cof (n := n) (swap a b * swap (.last n) a)
  simpa [swap_apply_of_ne_of_ne ha.symm hb.symm] using h

lemma sum_cof (hp : 0 < n) : ∑ a, cof (n := n) a = 0 := by
  have h := congrFun₂ (adjugate_mul (vandermonde (form (n := n)))) (.last n) 0
  simp [mul_apply, hp.ne'] at h
  unfold cof
  rw [← coeff_sum, h, coeff_zero]

lemma value (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1)) (a : Fin (n+1)) :
    ∑ f : E n → Fin (n+1), (‖sym (B ζ) f‖ : ℂ)^2 * (ζ^a.1)^(∑ e, (f e).1) =
      Fintype.card (Perm (E n)) * ((n+1 : ℕ) : ℂ)^Fintype.card (E n) * cof (n := n) (.last n + a) := by
  let R : Matrix (E n) (Fin (n+1)) ℂ := of fun e r => conj (B ζ e r) * row ζ a r
  have h (f : E n → Fin (n+1)) : (‖sym (B ζ) f‖ : ℂ)^2 * (ζ^a.1)^(∑ e, (f e).1) =
      sym R f * sym (B ζ) f := by
    rw [← Complex.conj_mul', mul_right_comm]
    simp [sym, R, row, prod_mul_distrib, sum_mul, prod_pow_eq_pow_sum]
  have k (e f) : (((n+1 : ℕ) : ℂ) • overlap (.addRight a)) e f = ∑ r, R e r * B ζ f r := by
    simp only [R, B, of_apply, Pi.sub_apply, map_sub, sub_mul, mul_sub,
      sum_sub_distrib, plane hζ, Matrix.smul_apply, smul_eq_mul, overlap, ind, Equiv.coe_addRight]
    rfl
  have s : Perm.sign (Equiv.addRight a) = 1 := by
    have h : Equiv.addRight a ^ (n+1) = 1 := by
      ext x
      simp [show (n+1) • a = 0 by simpa using card_nsmul_eq_zero (x := a)]
    replace h := congrArg Perm.sign h
    rwa [map_pow, map_one, Int.units_pow_eq_pow_mod_two, Nat.odd_iff.mp hn.add_one, pow_one] at h
  rw [sum_congr rfl fun f _ => h f, pair _ _ _ k, permanent_smul, key, s]
  simp [mul_assoc]

lemma invert (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1)) (a : Fin (n+1)) :
    ((n+1 : ℕ) : ℂ) * mass (n := n) ζ a =
      Fintype.card (Perm (E n)) * ((n+1 : ℕ) : ℂ)^Fintype.card (E n) *
        ∑ t, cof (n := n) (.last n + t) * conj (row ζ a t) := by
  simp_rw [mul_sum, ← mul_assoc, ← value hn hζ, sum_mul]
  rw [sum_comm]
  simp only [mass, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have h : ∑ t : Fin (n+1), (ζ^t.1)^(∑ e, (f e).1) * conj (row ζ a t) =
      ((n+1 : ℕ) : ℂ) * if res f = a then 1 else 0 := by
    rw [← add_zero (res f), ← plane hζ]
    refine sum_congr rfl fun t _ => ?_
    simp only [row, res, Fin.val_zero, pow_zero, one_pow, mul_one, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    rw [pow_right_comm, mul_comm]
  simp_rw [mul_assoc, ← mul_sum, h]
  split <;> simp [mul_comm]

end
end Mo385398

open Mo385398 Finset ComplexConjugate in
theorem OMA.solution : OMA.R_mo_385398_R1_H1_R1.H2 := by
  intro n ζ hn hp hζ
  have inv := invert hn hζ
  refine ⟨fun f h => ?_, fun a b ha hb => ?_⟩
  · rcases h with h | ⟨e, he⟩
    · have s : ∑ t, cof (n := n) (.last n + t) = 0 :=
        (Equiv.sum_comp (Equiv.addLeft (Fin.last n)) cof).trans (sum_cof hp)
      have m : mass ζ (0 : Fin (n+1)) = 0 := by
        have := inv 0
        simpa [row, s, Nat.cast_add_one_ne_zero] using this
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => by split <;> positivity).1 m f (mem_univ _)
      exact (show sym (B ζ) f = 0 by simpa [res, Nat.mod_eq_zero_of_dvd h] using this)
    · exact sum_eq_zero fun σ _ => prod_eq_zero (mem_univ e) (by simp [he])
  · have z (c : Fin (n+1)) (hc : c ≠ 0) : ∑ t, conj (row ζ c t) = 0 := by
      simpa [row, hc.symm] using plane hζ 0 0 c
    show mass ζ a = mass ζ b
    refine Complex.ofReal_injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero) ?_)
    rw [inv, inv]
    congr 1
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    trans ∑ t, cof (n := n) (.last n + a) * (conj (row ζ a t) - conj (row ζ b t))
    · refine sum_congr rfl fun t _ => ?_
      by_cases ht : t = 0
      · simp [ht, row]
      · rw [const (Fin.last n + t) (Fin.last n + a) (by simpa) (by simpa)]
    · rw [← mul_sum, sum_sub_distrib, z a ha, z b hb, sub_self, mul_zero]
