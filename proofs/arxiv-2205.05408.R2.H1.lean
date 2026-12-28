import OMAReductions.R_arxiv_2205_05408_R2

section Arxiv220505408R2H1

open MvPolynomial Finset
open OMA.S_arxiv_2205_05408

private def multFact {n : ℕ} (e : Fin n →₀ ℕ) : ℚ :=
  ∏ i : Fin n, ((e i).factorial : ℚ)

private lemma multFact_pos {n : ℕ} (e : Fin n →₀ ℕ) : 0 < multFact e := by
  unfold multFact
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Nat.factorial_pos (e i)

private lemma multFact_ne_zero {n : ℕ} (e : Fin n →₀ ℕ) : multFact e ≠ 0 :=
  (multFact_pos e).ne'

private noncomputable def permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => e (σ.symm i))

private lemma permExp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) (i : Fin n) :
    permExp σ e i = e (σ.symm i) := rfl

private lemma multFact_permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) :
    multFact (permExp σ e) = multFact e := by
  unfold multFact
  exact Equiv.prod_comp σ.symm (fun i => ((e i).factorial : ℚ))

private lemma coeff_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : R n) (e : Fin n →₀ ℕ) :
    coeff e (rename σ p) = coeff (permExp σ.symm e) p := by
  have h2 : ∀ (d : Fin n →₀ ℕ), Finsupp.mapDomain σ d = permExp σ d := by
    intro d
    ext i
    rw [Finsupp.mapDomain_equiv_apply, permExp_apply]
  have h3 : Finsupp.mapDomain σ (permExp σ.symm e) = e := by
    rw [h2]
    ext i
    simp [permExp_apply]
  rw [← coeff_rename_mapDomain σ σ.injective p (permExp σ.symm e), h3]

private lemma rename_monomial_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) (c : ℚ) :
    rename σ (monomial e c : R n) = monomial (permExp σ e) c := by
  rw [rename_monomial]
  apply congrArg (fun d => (monomial d c : R n))
  ext i
  rw [Finsupp.mapDomain_equiv_apply, permExp_apply]

/-! ### Apolar inner product and formal differential operator -/

private noncomputable def apolar {n : ℕ} (p q : R n) : ℚ :=
  ∑ e ∈ p.support, multFact e * coeff e p * coeff e q

private lemma apolar_eq_sum_of_subset {n : ℕ} {S : Finset (Fin n →₀ ℕ)} (p q : R n)
    (hS : p.support ⊆ S) :
    apolar p q = ∑ e ∈ S, multFact e * coeff e p * coeff e q := by
  unfold apolar
  apply Finset.sum_subset hS
  intro e _ he
  have h0 : coeff e p = 0 := notMem_support_iff.mp he
  simp [h0]

private lemma apolar_symm {n : ℕ} (p q : R n) : apolar p q = apolar q p := by
  rw [apolar_eq_sum_of_subset p q Finset.subset_union_left,
    apolar_eq_sum_of_subset q p Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro e _
  ring

private lemma apolar_add_left {n : ℕ} (p₁ p₂ q : R n) :
    apolar (p₁ + p₂) q = apolar p₁ q + apolar p₂ q := by
  have hsub : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := support_add
  rw [apolar_eq_sum_of_subset (p₁ + p₂) q hsub,
    apolar_eq_sum_of_subset p₁ q Finset.subset_union_left,
    apolar_eq_sum_of_subset p₂ q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [coeff_add]
  ring

private lemma apolar_smul_left {n : ℕ} (c : ℚ) (p q : R n) :
    apolar (c • p) q = c * apolar p q := by
  rw [apolar_eq_sum_of_subset (c • p) q support_smul]
  unfold apolar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [coeff_smul, smul_eq_mul]
  ring

private lemma apolar_zero_left {n : ℕ} (q : R n) : apolar (0 : R n) q = 0 := by
  simp [apolar]

private lemma apolar_zero_right {n : ℕ} (p : R n) : apolar p (0 : R n) = 0 := by
  rw [apolar_symm, apolar_zero_left]

private lemma apolar_add_right {n : ℕ} (p q₁ q₂ : R n) :
    apolar p (q₁ + q₂) = apolar p q₁ + apolar p q₂ := by
  rw [apolar_symm, apolar_add_left, apolar_symm, apolar_symm q₂ p]

private lemma apolar_smul_right {n : ℕ} (c : ℚ) (p q : R n) :
    apolar p (c • q) = c * apolar p q := by
  rw [apolar_symm, apolar_smul_left, apolar_symm]

private lemma apolar_monomial_left {n : ℕ} (e : Fin n →₀ ℕ) (c : ℚ) (q : R n) :
    apolar (monomial e c) q = c * multFact e * coeff e q := by
  rw [apolar_eq_sum_of_subset (monomial e c) q (by
    intro x hx
    exact Finset.mem_singleton.mpr (by
      by_contra hne
      have : coeff x (monomial e c) = 0 := by rw [coeff_monomial, if_neg (Ne.symm hne)]
      exact notMem_support_iff.mpr this hx))]
  simp only [Finset.sum_singleton, coeff_monomial, ↓reduceIte]
  ring

private lemma apolar_self_eq_zero {n : ℕ} {p : R n} (h : apolar p p = 0) : p = 0 := by
  by_contra hp
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro hempty
    exact hp (MvPolynomial.support_eq_empty.mp hempty))
  obtain ⟨e₀, he₀⟩ := hne
  have hpos : 0 < multFact e₀ * coeff e₀ p * coeff e₀ p := by
    have hc : coeff e₀ p ≠ 0 := mem_support_iff.mp he₀
    have hsq : 0 < coeff e₀ p * coeff e₀ p := mul_self_pos.mpr hc
    have hf : 0 < multFact e₀ := multFact_pos e₀
    nlinarith
  have hnn : ∀ e ∈ p.support, 0 ≤ multFact e * coeff e p * coeff e p := by
    intro e _
    have hsq : 0 ≤ coeff e p * coeff e p := mul_self_nonneg (coeff e p)
    have hf : 0 ≤ multFact e := (multFact_pos e).le
    nlinarith
  have hsum_pos : 0 < apolar p p := by
    unfold apolar
    exact Finset.sum_pos' hnn ⟨e₀, he₀, hpos⟩
  linarith

private noncomputable def diffOp {n : ℕ} (p q : R n) : R n :=
  ∑ α ∈ p.support, ∑ β ∈ q.support,
    if α ≤ β then
      monomial (β - α) (coeff α p * coeff β q * (multFact β / multFact (β - α)))
    else 0

private lemma coeff_diffOp {n : ℕ} (p q : R n) (γ : Fin n →₀ ℕ) :
    coeff γ (diffOp p q) =
      ∑ α ∈ p.support, coeff α p * coeff (α + γ) q * (multFact (α + γ) / multFact γ) := by
  unfold diffOp
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_sum]
  have hterm : ∀ β ∈ q.support,
      coeff γ (if α ≤ β then
        monomial (β - α) (coeff α p * coeff β q * (multFact β / multFact (β - α)))
      else 0) =
      if β = α + γ then
        coeff α p * coeff (α + γ) q * (multFact (α + γ) / multFact γ)
      else 0 := by
    intro β _
    by_cases hle : α ≤ β
    · rw [if_pos hle, coeff_monomial]
      by_cases heq : β - α = γ
      · have hβ : β = α + γ := by
          rw [← heq, add_tsub_cancel_of_le hle]
        rw [if_pos heq, if_pos hβ, hβ, add_tsub_cancel_left]
      · have hβ : β ≠ α + γ := fun h => heq (by rw [h, add_tsub_cancel_left])
        rw [if_neg heq, if_neg hβ]
    · have hβ : β ≠ α + γ := fun h => hle (by rw [h]; exact le_self_add)
      rw [if_neg hle, coeff_zero, if_neg hβ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : α + γ ∈ q.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    have h0 : coeff (α + γ) q = 0 := notMem_support_iff.mp hmem
    simp [h0]

private lemma diffOp_add_left {n : ℕ} (p₁ p₂ q : R n) :
    diffOp (p₁ + p₂) q = diffOp p₁ q + diffOp p₂ q := by
  ext γ
  rw [coeff_add, coeff_diffOp, coeff_diffOp, coeff_diffOp]
  have hsum : ∀ (p : R n) {S : Finset (Fin n →₀ ℕ)}, p.support ⊆ S →
      ∑ α ∈ p.support, coeff α p * coeff (α + γ) q * (multFact (α + γ) / multFact γ) =
      ∑ α ∈ S, coeff α p * coeff (α + γ) q * (multFact (α + γ) / multFact γ) := by
    intro p S hS
    apply Finset.sum_subset hS
    intro α _ hα
    simp [notMem_support_iff.mp hα]
  rw [hsum (p₁ + p₂) support_add,
    hsum p₁ Finset.subset_union_left,
    hsum p₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_add]
  ring

private lemma diffOp_smul_left {n : ℕ} (c : ℚ) (p q : R n) :
    diffOp (c • p) q = c • diffOp p q := by
  ext γ
  rw [coeff_smul, smul_eq_mul, coeff_diffOp, coeff_diffOp, Finset.mul_sum]
  have hsum : ∑ α ∈ (c • p).support,
      coeff α (c • p) * coeff (α + γ) q * (multFact (α + γ) / multFact γ) =
      ∑ α ∈ p.support, coeff α (c • p) * coeff (α + γ) q * (multFact (α + γ) / multFact γ) := by
    apply Finset.sum_subset support_smul
    intro α _ hα
    simp [notMem_support_iff.mp hα]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_smul, smul_eq_mul]
  ring

private lemma diffOp_zero_left {n : ℕ} (q : R n) : diffOp (0 : R n) q = 0 := by
  ext γ; simp [coeff_diffOp]

private lemma diffOp_zero_right {n : ℕ} (p : R n) : diffOp p (0 : R n) = 0 := by
  ext γ; simp [coeff_diffOp]

private lemma diffOp_add_right {n : ℕ} (p q₁ q₂ : R n) :
    diffOp p (q₁ + q₂) = diffOp p q₁ + diffOp p q₂ := by
  ext γ
  rw [coeff_add, coeff_diffOp, coeff_diffOp, coeff_diffOp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_add]
  ring

private lemma diffOp_smul_right {n : ℕ} (c : ℚ) (p q : R n) :
    diffOp p (c • q) = c • diffOp p q := by
  ext γ
  rw [coeff_smul, smul_eq_mul, coeff_diffOp, coeff_diffOp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_smul, smul_eq_mul]
  ring

private lemma coeff_diffOp_monomial_left {n : ℕ} (α : Fin n →₀ ℕ) (c : ℚ) (q : R n)
    (γ : Fin n →₀ ℕ) :
    coeff γ (diffOp (monomial α c) q) =
      c * coeff (α + γ) q * (multFact (α + γ) / multFact γ) := by
  rw [coeff_diffOp]
  have hsub : (monomial α c : R n).support ⊆ {α} := by
    intro x hx
    exact Finset.mem_singleton.mpr (by
      by_contra hne
      have : coeff x (monomial α c) = 0 := by rw [coeff_monomial, if_neg (Ne.symm hne)]
      exact notMem_support_iff.mpr this hx)
  rw [Finset.sum_subset hsub (fun x _ hx => by simp [notMem_support_iff.mp hx])]
  simp [coeff_monomial]

private lemma diffOp_sub_left {n : ℕ} (p₁ p₂ q : R n) :
    diffOp (p₁ - p₂) q = diffOp p₁ q - diffOp p₂ q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ p₂, diffOp_add_left, diffOp_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

private lemma diffOp_mul {n : ℕ} (p r q : R n) :
    diffOp (p * r) q = diffOp p (diffOp r q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    induction r using MvPolynomial.induction_on' with
    | monomial β b =>
      rw [monomial_mul]
      ext γ
      rw [coeff_diffOp_monomial_left, coeff_diffOp_monomial_left, coeff_diffOp_monomial_left]
      have hne : multFact (α + γ) ≠ 0 := multFact_ne_zero (α + γ)
      have hadd : β + (α + γ) = α + β + γ := by abel
      rw [hadd]
      field_simp [hne, multFact_ne_zero γ]
    | add r₁ r₂ ih₁ ih₂ =>
      rw [mul_add, diffOp_add_left, diffOp_add_left, diffOp_add_right, ih₁, ih₂]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, diffOp_add_left, diffOp_add_left, ih₁, ih₂]

private lemma apolar_mul_left {n : ℕ} (p r q : R n) :
    apolar (p * r) q = apolar r (diffOp p q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    induction r using MvPolynomial.induction_on' with
    | monomial β b =>
      rw [monomial_mul, apolar_monomial_left, apolar_monomial_left, coeff_diffOp_monomial_left]
      have hne : multFact β ≠ 0 := multFact_ne_zero β
      field_simp [hne]
    | add r₁ r₂ ih₁ ih₂ =>
      rw [mul_add, apolar_add_left, apolar_add_left, ih₁, ih₂]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, apolar_add_left, diffOp_add_left, apolar_add_right, ih₁, ih₂]

private lemma diffOp_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : R n) :
    rename σ (diffOp p q) = diffOp (rename σ p) (rename σ q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    ext γ
    rw [coeff_rename_perm, coeff_diffOp_monomial_left, rename_monomial_perm,
      coeff_diffOp_monomial_left, coeff_rename_perm]
    have hadd : permExp σ.symm (permExp σ α + γ) = α + permExp σ.symm γ := by
      ext i
      simp [permExp_apply]
    have hfact1 : multFact (permExp σ α + γ) = multFact (α + permExp σ.symm γ) := by
      rw [← hadd, multFact_permExp]
    have hfact2 : multFact (permExp σ.symm γ) = multFact γ := multFact_permExp σ.symm γ
    rw [hadd, hfact1, hfact2]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [diffOp_add_left, map_add, map_add, diffOp_add_left, ih₁, ih₂]

private lemma weight_one_eq_sum {n : ℕ} (e : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) e = ∑ i : Fin n, e i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

private lemma diffOp_homogeneous {n a b : ℕ} {p q : R n}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℚ a)
    (hq : q ∈ homogeneousSubmodule (Fin n) ℚ b)
    (hab : a ≤ b) :
    diffOp p q ∈ homogeneousSubmodule (Fin n) ℚ (b - a) := by
  intro γ hγ
  rw [coeff_diffOp] at hγ
  have hex : ∃ α ∈ p.support,
      coeff α p * coeff (α + γ) q * (multFact (α + γ) / multFact γ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hγ (Finset.sum_eq_zero hall)
  obtain ⟨α, hα, hterm⟩ := hex
  have hα_ne : coeff α p ≠ 0 := mem_support_iff.mp hα
  have hαγ_ne : coeff (α + γ) q ≠ 0 := by
    intro h0
    apply hterm
    simp [h0]
  have hda : ∑ i : Fin n, α i = a := by rw [← weight_one_eq_sum]; exact hp hα_ne
  have hdb : ∑ i : Fin n, (α + γ) i = b := by rw [← weight_one_eq_sum]; exact hq hαγ_ne
  rw [weight_one_eq_sum]
  have hadd : ∑ i : Fin n, (α + γ) i = (∑ i : Fin n, α i) + ∑ i : Fin n, γ i := by
    rw [← Finset.sum_add_distrib]
    rfl
  omega

/-! ### Vandermonde polynomial and annihilation by `I n` -/

private noncomputable def deltaExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (σ.symm i : ℕ))

private lemma deltaExp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    deltaExp σ i = (σ.symm i : ℕ) := rfl

private lemma deltaExp_one_apply {n : ℕ} (i : Fin n) :
    deltaExp (1 : Equiv.Perm (Fin n)) i = i.val := rfl

private lemma permExp_deltaExp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permExp σ (deltaExp τ) = deltaExp (σ * τ) := by
  ext i
  simp [permExp_apply, deltaExp_apply]
  rfl

private lemma sum_fin_val (n : ℕ) : (∑ i : Fin n, (i : ℕ)) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * m / 2 + (m + 1) = (m + 2) * (m + 1) / 2 := by
        have heven : Even ((m + 1) * m) := by
          rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨(r + r + 1) * r, by ring⟩
          · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
        obtain ⟨t, ht⟩ := heven
        have ht2 : (m + 2) * (m + 1) = 2 * (t + m + 1) := by linarith
        rw [ht, ht2]
        omega
      simpa using h1

private lemma deltaExp_degree {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finsupp.weight (1 : Fin n → ℕ) (deltaExp σ) = n * (n - 1) / 2 := by
  rw [weight_one_eq_sum]
  simp only [deltaExp_apply]
  rw [Equiv.sum_comp σ.symm (fun i : Fin n => (i : ℕ))]
  exact sum_fin_val n

private noncomputable def vandermonde (n : ℕ) : R n :=
  ∑ σ : Equiv.Perm (Fin n), monomial (deltaExp σ) ((Equiv.Perm.sign σ : ℤ) : ℚ)

private lemma coeff_vandermonde {n : ℕ} (e : Fin n →₀ ℕ) :
    coeff e (vandermonde n) =
      ∑ σ : Equiv.Perm (Fin n), if deltaExp σ = e then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0 := by
  unfold vandermonde
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_monomial]

private lemma deltaExp_injective {n : ℕ} : Function.Injective (deltaExp (n := n)) := by
  intro σ τ h
  have hsymm : σ.symm = τ.symm := by
    ext i
    have hi : deltaExp σ i = deltaExp τ i := congrFun (congrArg DFunLike.coe h) i
    simpa [deltaExp_apply] using hi
  exact Equiv.symm_bijective.injective hsymm

private lemma coeff_vandermonde_deltaExp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    coeff (deltaExp σ) (vandermonde n) = ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
  rw [coeff_vandermonde]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne
    rw [if_neg (fun h => hne (deltaExp_injective h))]
  · intro h
    exact absurd (Finset.mem_univ σ) h

private lemma vandermonde_homogeneous (n : ℕ) :
    vandermonde n ∈ homogeneousSubmodule (Fin n) ℚ (n * (n - 1) / 2) := by
  unfold vandermonde
  apply Submodule.sum_mem
  intro σ _ e he
  rw [coeff_monomial] at he
  split_ifs at he with h
  · rw [← h]; exact deltaExp_degree σ
  · exact absurd rfl he

private lemma rename_vandermonde {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (vandermonde n) = ((Equiv.Perm.sign σ : ℤ) : ℚ) • vandermonde n := by
  unfold vandermonde
  rw [map_sum, Finset.smul_sum]
  have h1 : ∀ τ : Equiv.Perm (Fin n),
      rename σ (monomial (deltaExp τ) ((Equiv.Perm.sign τ : ℤ) : ℚ)) =
        monomial (deltaExp (σ * τ)) ((Equiv.Perm.sign τ : ℤ) : ℚ) := fun τ => by
    rw [rename_monomial_perm, permExp_deltaExp]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ)]
  refine Finset.sum_bij (fun τ _ => σ * τ) (fun _ _ => Finset.mem_univ _)
    (fun τ₁ _ τ₂ _ h => mul_left_cancel h)
    (fun τ _ => ⟨σ⁻¹ * τ, Finset.mem_univ _, mul_inv_cancel_left σ τ⟩) ?_
  intro τ _
  rw [smul_monomial, smul_eq_mul]
  congr 1
  rw [map_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

private lemma sum_ge_of_injective_fin {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    n * (n - 1) / 2 ≤ ∑ i : Fin n, f i := by
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hsum_eq : ∑ i : Fin n, f i = ∑ x ∈ Finset.univ.image f, x := by
    rw [Finset.sum_image (fun a _ b _ h => hf h)]
  rw [hsum_eq]
  have hgeneral : ∀ (k : ℕ) (S : Finset ℕ), S.card = k → k * (k - 1) / 2 ≤ ∑ x ∈ S, x := by
    intro k
    induction k with
    | zero => intro S _; simp
    | succ m ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M := S.max' hne
      have hM : M ∈ S := Finset.max'_mem S hne
      have hcard' : (S.erase M).card = m := by
        have := Finset.card_erase_add_one hM
        omega
      have hsub_range : S.erase M ⊆ Finset.range M := by
        intro x hx
        rw [Finset.mem_range]
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hne' : x ≠ M := (Finset.mem_erase.mp hx).1
        exact lt_of_le_of_ne (Finset.le_max' S x hxS) hne'
      have hm_le_M : m ≤ M := by
        have hle := Finset.card_le_card hsub_range
        rw [hcard', Finset.card_range] at hle
        exact hle
      have hih := ih (S.erase M) hcard'
      have hsplit : ∑ x ∈ S, x = M + ∑ x ∈ S.erase M, x := (Finset.add_sum_erase S id hM).symm
      rw [hsplit]
      have hstep : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
        cases m with
        | zero => simp
        | succ k =>
          have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          have hev : 2 ∣ (k + 1) * k := by
            rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨(r + r + 1) * r, by ring⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
          obtain ⟨t, ht⟩ := hev
          have ht2 : (k + 2) * (k + 1) = 2 * (t + (k + 1)) := by linarith
          simp only [Nat.add_sub_cancel]
          rw [ht, ht2]
          omega
      simp only [Nat.add_sub_cancel]
      omega
  exact hgeneral n (Finset.univ.image f) hcard

private lemma alternating_eq_zero_of_deg_lt {n : ℕ} {g : R n}
    (halt : ∀ σ : Equiv.Perm (Fin n), rename σ g = ((Equiv.Perm.sign σ : ℤ) : ℚ) • g)
    (hdeg : ∀ e ∈ g.support, ∑ i : Fin n, e i < n * (n - 1) / 2) :
    g = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hempty =>
    hne (MvPolynomial.support_eq_empty.mp hempty))
  have hinj : Function.Injective (fun i : Fin n => e i) := by
    intro i j hij
    by_contra hneq
    let τ : Equiv.Perm (Fin n) := Equiv.swap i j
    have hperm : permExp τ.symm e = e := by
      ext k
      rw [permExp_apply]
      have hτ : τ.symm = τ := Equiv.symm_swap i j
      rw [hτ]
      by_cases hki : k = i
      · subst hki; simp [τ, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [τ, hij]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hcoeff : coeff e (rename τ g) = coeff e g := by
      rw [coeff_rename_perm, hperm]
    have hsign : ((Equiv.Perm.sign τ : ℤ) : ℚ) = -1 := by
      have hs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hneq
      rw [hs]
      norm_num
    rw [halt τ, coeff_smul, smul_eq_mul, hsign] at hcoeff
    have hc0 : coeff e g = 0 := by linarith
    exact mem_support_iff.mp he hc0
  have hge := sum_ge_of_injective_fin (fun i => e i) hinj
  have hlt := hdeg e he
  omega

private lemma diffOp_vandermonde_eq_zero_of_symm {n : ℕ} {f : R n}
    (hsym : f.IsSymmetric) (hconst : constantCoeff f = 0) :
    diffOp f (vandermonde n) = 0 := by
  apply alternating_eq_zero_of_deg_lt
  · intro σ
    rw [diffOp_rename, hsym σ, rename_vandermonde, diffOp_smul_right]
  · intro γ hγ
    have hc : coeff γ (diffOp f (vandermonde n)) ≠ 0 := mem_support_iff.mp hγ
    rw [coeff_diffOp] at hc
    have hex : ∃ α ∈ f.support,
        coeff α f * coeff (α + γ) (vandermonde n) * (multFact (α + γ) / multFact γ) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (Finset.sum_eq_zero hall)
    obtain ⟨α, hα, hterm⟩ := hex
    have hα_ne0 : α ≠ 0 := by
      intro h0
      subst h0
      have hcz : coeff 0 f = 0 := by simpa [constantCoeff_eq] using hconst
      exact mem_support_iff.mp hα hcz
    have hα_pos : 0 < ∑ i : Fin n, α i := by
      have hex_i : ∃ i : Fin n, α i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hα_ne0 (by ext i; exact hall i)
      obtain ⟨i, hi⟩ := hex_i
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
    have hv_ne : coeff (α + γ) (vandermonde n) ≠ 0 := by
      intro h0; apply hterm; simp [h0]
    have hdeg_v : ∑ i : Fin n, (α + γ) i = n * (n - 1) / 2 := by
      rw [← weight_one_eq_sum]
      exact vandermonde_homogeneous n hv_ne
    have hsum_eq : ∑ i : Fin n, (α + γ) i = (∑ i : Fin n, α i) + ∑ i : Fin n, γ i := by
      rw [← Finset.sum_add_distrib]
      rfl
    omega

private lemma diffOp_vandermonde_eq_zero_of_mem_I {n : ℕ} {p : R n} (hp : p ∈ I n) :
    diffOp p (vandermonde n) = 0 := by
  let J : Ideal (R n) :=
    { carrier := {q : R n | diffOp q (vandermonde n) = 0}
      add_mem' := fun {a b} ha hb => by
        change diffOp (a + b) (vandermonde n) = 0
        rw [diffOp_add_left, ha, hb, add_zero]
      zero_mem' := diffOp_zero_left (vandermonde n)
      smul_mem' := fun r {a} ha => by
        change diffOp (r * a) (vandermonde n) = 0
        rw [diffOp_mul, ha, diffOp_zero_right] }
  have hsub : I n ≤ J := by
    unfold I
    rw [Ideal.span_le]
    intro f hf
    exact diffOp_vandermonde_eq_zero_of_symm hf.1 hf.2
  exact hsub hp

/-! ### Artin spanning set modulo `I n` via complete homogeneous symmetric polynomials -/

private noncomputable def hSym {n : ℕ} (S : Finset (Fin n)) (d : ℕ) : R n :=
  ∑ e ∈ (Finset.univ.filter fun f : Fin n → Fin (d + 1) =>
      (∑ r : Fin n, (f r : ℕ)) = d ∧ ∀ r : Fin n, r ∉ S → (f r : ℕ) = 0),
    ∏ r : Fin n, (X r : R n) ^ (e r : ℕ)

private lemma coeff_zero_prod_X {n : ℕ} (f : Fin n → ℕ) (hf : (∑ r : Fin n, f r) ≠ 0) :
    constantCoeff (∏ r : Fin n, (X r : R n) ^ f r) = 0 := by
  rw [map_prod]
  have hex : ∃ r : Fin n, f r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (Finset.sum_eq_zero fun r _ => hall r)
  obtain ⟨r, hr⟩ := hex
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  rw [map_pow, constantCoeff_X, zero_pow hr]

private lemma hSym_univ_mem_I {n d : ℕ} (hd : 1 ≤ d) :
    hSym (Finset.univ : Finset (Fin n)) d ∈ I n := by
  apply Ideal.subset_span
  refine ⟨?_, ?_⟩
  · intro σ
    unfold hSym
    rw [map_sum]
    let T := Finset.univ.filter (fun f : Fin n → Fin (d + 1) =>
      (∑ r : Fin n, (f r : ℕ)) = d ∧ ∀ r : Fin n, r ∉ (Finset.univ : Finset (Fin n)) → (f r : ℕ) = 0)
    have hperm : ∀ e ∈ T,
        rename σ (∏ r : Fin n, (X r : R n) ^ (e r : ℕ)) =
          ∏ r : Fin n, (X r : R n) ^ ((e ∘ σ.symm) r : ℕ) := by
      intro e _
      rw [map_prod]
      simp_rw [map_pow, rename_X]
      calc ∏ x : Fin n, (X (σ x) : R n) ^ (e x : ℕ)
          = ∏ x : Fin n, (X (σ x) : R n) ^ (e (σ.symm (σ x)) : ℕ) := by
              congr 1; ext x; simp
        _ = ∏ r : Fin n, (X r : R n) ^ ((e ∘ σ.symm) r : ℕ) :=
              Equiv.prod_comp σ (fun r : Fin n => (X r : R n) ^ (e (σ.symm r) : ℕ))
    rw [Finset.sum_congr rfl hperm]
    refine Finset.sum_bij (fun e _ => e ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro e he
      have hsum : (∑ r : Fin n, (e r : ℕ)) = d := (Finset.mem_filter.mp he).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r hr => absurd (Finset.mem_univ r) hr⟩
      exact (Equiv.sum_comp σ.symm (fun r : Fin n => (e r : ℕ))).trans hsum
    · intro e1 _ e2 _ h
      funext r
      have := congrFun h (σ r)
      simpa [Function.comp] using this
    · intro e he
      have hsum : (∑ r : Fin n, (e r : ℕ)) = d := (Finset.mem_filter.mp he).2.1
      refine ⟨e ∘ σ, ?_, by funext r; simp [Function.comp]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r hr => absurd (Finset.mem_univ r) hr⟩
      exact (Equiv.sum_comp σ (fun r : Fin n => (e r : ℕ))).trans hsum
    · intro e _; rfl
  · unfold hSym
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e he
    have hsum : (∑ r : Fin n, (e r : ℕ)) = d := (Finset.mem_filter.mp he).2.1
    exact coeff_zero_prod_X (fun r => (e r : ℕ)) (by omega)

private lemma hSym_insert {n : ℕ} (S : Finset (Fin n)) (t : Fin n) (ht : t ∉ S) (d : ℕ) :
    hSym (insert t S) (d + 1) = hSym S (d + 1) + X t * hSym (insert t S) d := by
  unfold hSym
  rw [Finset.mul_sum]
  let A := Finset.univ.filter (fun f : Fin n → Fin (d + 2) =>
    (∑ r : Fin n, (f r : ℕ)) = d + 1 ∧ ∀ r : Fin n, r ∉ insert t S → (f r : ℕ) = 0)
  let B := Finset.univ.filter (fun f : Fin n → Fin (d + 2) =>
    (∑ r : Fin n, (f r : ℕ)) = d + 1 ∧ ∀ r : Fin n, r ∉ S → (f r : ℕ) = 0)
  let C := Finset.univ.filter (fun f : Fin n → Fin (d + 1) =>
    (∑ r : Fin n, (f r : ℕ)) = d ∧ ∀ r : Fin n, r ∉ insert t S → (f r : ℕ) = 0)
  let A0 := A.filter fun f => (f t : ℕ) = 0
  let A1 := A.filter fun f => (f t : ℕ) ≠ 0
  have hsplit : ∑ e ∈ A, ∏ r : Fin n, (X r : R n) ^ (e r : ℕ) =
      (∑ e ∈ A0, ∏ r : Fin n, (X r : R n) ^ (e r : ℕ)) +
      (∑ e ∈ A1, ∏ r : Fin n, (X r : R n) ^ (e r : ℕ)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun f => (f t : ℕ) = 0) _).symm
  have hA0B : A0 = B := by
    ext f
    simp only [A0, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hs, hzero⟩, hft⟩
      refine ⟨hs, fun r hr => ?_⟩
      by_cases hrt : r = t
      · subst hrt; exact hft
      · exact hzero r (fun h => h.elim hrt hr)
    · rintro ⟨hs, hzero⟩
      exact ⟨⟨hs, fun r hr => hzero r (fun h => hr (Or.inr h))⟩, hzero t ht⟩
  have hA1C : ∑ e ∈ A1, ∏ r : Fin n, (X r : R n) ^ (e r : ℕ) =
      ∑ e ∈ C, (X t : R n) * ∏ r : Fin n, (X r : R n) ^ (e r : ℕ) := by
    let dec (f : Fin n → Fin (d + 2)) (hf : f ∈ A1) : Fin n → Fin (d + 1) := fun r =>
      if hrt : r = t then ⟨(f r : ℕ) - 1, by
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
        have hle : (f r : ℕ) ≤ d + 1 := by
          calc (f r : ℕ) ≤ ∑ x : Fin n, (f x : ℕ) :=
                Finset.single_le_sum (f := fun x => (f x : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            _ = d + 1 := hsum
        have hpos : 0 < (f t : ℕ) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2
        omega⟩
      else ⟨(f r : ℕ), by
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
        have hpos : 0 < (f t : ℕ) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2
        have hpair : (f r : ℕ) + (f t : ℕ) ≤ ∑ x : Fin n, (f x : ℕ) :=
          Finset.add_le_sum (s := Finset.univ) (f := fun x => (f x : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r) (Finset.mem_univ t) hrt
        omega⟩
    have hdec_val : ∀ (f : Fin n → Fin (d + 2)) (hf : f ∈ A1) (r : Fin n),
        (dec f hf r : ℕ) = if r = t then (f r : ℕ) - 1 else (f r : ℕ) := by
      intro f hf r
      dsimp only [dec]
      split_ifs <;> rfl
    refine Finset.sum_bij dec ?_ ?_ ?_ ?_
    · intro f hf
      have hfA := (Finset.mem_filter.mp hf).1
      have hft : (f t : ℕ) ≠ 0 := (Finset.mem_filter.mp hf).2
      have hsum := (Finset.mem_filter.mp hfA).2.1
      have hzero := (Finset.mem_filter.mp hfA).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp_rw [hdec_val f hf]
        have hsplit_s : (∑ r : Fin n, (if r = t then (f r : ℕ) - 1 else (f r : ℕ))) + 1 =
            ∑ r : Fin n, (f r : ℕ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
            ← Finset.add_sum_erase _ (fun r => (f r : ℕ)) (Finset.mem_univ t)]
          simp only [↓reduceIte]
          have heq : ∑ x ∈ Finset.univ.erase t, (if x = t then (f x : ℕ) - 1 else (f x : ℕ)) =
              ∑ x ∈ Finset.univ.erase t, (f x : ℕ) :=
            Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
          rw [heq]
          omega
        omega
      · intro r hr
        rw [hdec_val f hf]
        have hrt : r ≠ t := fun h => hr (h ▸ Finset.mem_insert_self t S)
        simp [hrt, hzero r hr]
    · intro f₁ hf₁ f₂ hf₂ heq
      have hft₁ : (f₁ t : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₁).2
      have hft₂ : (f₂ t : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₂).2
      funext r
      have hr := congrArg Fin.val (congrFun heq r)
      rw [hdec_val f₁ hf₁, hdec_val f₂ hf₂] at hr
      by_cases hrt : r = t
      · subst hrt
        simp only [↓reduceIte] at hr
        ext
        omega
      · simp only [hrt, ↓reduceIte] at hr
        ext
        exact hr
    · intro g hg
      have hsum := (Finset.mem_filter.mp hg).2.1
      have hzero := (Finset.mem_filter.mp hg).2.2
      let f : Fin n → Fin (d + 2) := fun r =>
        if r = t then ⟨(g r : ℕ) + 1, by omega⟩ else ⟨(g r : ℕ), by omega⟩
      have hf_sum : ∑ r : Fin n, (f r : ℕ) = d + 1 := by
        rw [← Finset.add_sum_erase _ (fun r => (f r : ℕ)) (Finset.mem_univ t)]
        rw [← Finset.add_sum_erase _ (fun r => (g r : ℕ)) (Finset.mem_univ t)] at hsum
        have heq : ∑ x ∈ Finset.univ.erase t, (f x : ℕ) =
            ∑ x ∈ Finset.univ.erase t, (g x : ℕ) :=
          Finset.sum_congr rfl fun x hx => by simp [f, (Finset.mem_erase.mp hx).1]
        have hft : (f t : ℕ) = (g t : ℕ) + 1 := by simp [f]
        omega
      have hfA1 : f ∈ A1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sum, ?_⟩, ?_⟩
        · intro r hr
          have hrt : r ≠ t := fun h => hr (h ▸ Finset.mem_insert_self t S)
          simp [f, hrt, hzero r hr]
        · simp [f]
      refine ⟨f, hfA1, ?_⟩
      funext r
      ext
      rw [hdec_val f hfA1]
      by_cases hrt : r = t
      · subst hrt; simp [f]
      · simp [f, hrt]
    · intro f hf
      have hft : (f t : ℕ) ≠ 0 := (Finset.mem_filter.mp hf).2
      simp_rw [hdec_val f hf]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ
          (fun r : Fin n => (X r : R n) ^ (if r = t then (f r : ℕ) - 1 else (f r : ℕ)))
          (Finset.mem_univ t)]
      have hprod_eq : ∏ x ∈ Finset.univ.erase t, (X x : R n) ^ (f x : ℕ) =
          ∏ x ∈ Finset.univ.erase t,
            (X x : R n) ^ (if x = t then (f x : ℕ) - 1 else (f x : ℕ)) :=
        Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [← hprod_eq, if_pos rfl, ← mul_assoc]
      congr 1
      have hpow : (f t : ℕ) = ((f t : ℕ) - 1) + 1 := by omega
      conv_lhs => rw [hpow, pow_succ']
  rw [hsplit, hA0B, hA1C]

private lemma hSym_mem_I {n : ℕ} (S : Finset (Fin n)) :
    ∀ d : ℕ, n - S.card + 1 ≤ d → hSym S d ∈ I n := by
  induction hn : n - S.card generalizing S with
  | zero =>
    intro d hd
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by
      have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      rw [Fintype.card_fin]
      omega)
    rw [hS]
    exact hSym_univ_mem_I (by omega)
  | succ m ih =>
    intro d hd
    have hne : S ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hn
      omega
    obtain ⟨t, ht⟩ : ∃ t : Fin n, t ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem ht
    have hsub : n - (insert t S).card = m := by omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have h1 : hSym (insert t S) (d' + 1) ∈ I n := ih (insert t S) hsub (d' + 1) (by omega)
    have h2 : hSym (insert t S) d' ∈ I n := ih (insert t S) hsub d' (by omega)
    have heq := hSym_insert S t ht d'
    have hrel : hSym S (d' + 1) = hSym (insert t S) (d' + 1) - X t * hSym (insert t S) d' := by
      linear_combination -heq
    rw [hrel]
    exact (I n).sub_mem h1 ((I n).mul_mem_left (X t) h2)

private noncomputable def ArtinSet (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun i : Fin n => Finset.range (i.val + 1)).image
    (fun f => Finsupp.equivFunOnFinite.symm f)

private lemma mem_ArtinSet {n : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ ArtinSet n ↔ ∀ i : Fin n, e i ≤ i.val := by
  unfold ArtinSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    have hi := Fintype.mem_piFinset.mp hf i
    rw [Finset.mem_range] at hi
    change f i ≤ i.val
    omega
  · intro h
    refine ⟨fun i => e i, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (by
      have := h i; omega)), ?_⟩
    ext i
    rfl

private def monWeight {n : ℕ} (e : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, i.val * e i

private lemma monomial_eq_prod_X {n : ℕ} (e : Fin n →₀ ℕ) :
    (monomial e (1 : ℚ) : R n) = ∏ r : Fin n, (X r : R n) ^ e r := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  intro i _
  simp

private lemma monWeight_le {n : ℕ} (e : Fin n →₀ ℕ) :
    monWeight e ≤ (n - 1) * ∑ i : Fin n, e i := by
  unfold monWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)

private lemma artin_span_submodule (n : ℕ) :
    ∀ p : R n, p ∈ (I n).restrictScalars ℚ ⊔
      Submodule.span ℚ ((ArtinSet n).image (fun e => (monomial e (1 : ℚ) : R n)) : Set (R n)) := by
  let M : Submodule ℚ (R n) :=
    (I n).restrictScalars ℚ ⊔
      Submodule.span ℚ ((ArtinSet n).image (fun e => (monomial e (1 : ℚ) : R n)) : Set (R n))
  have hmon : ∀ (d : ℕ) (e : Fin n →₀ ℕ), (∑ i : Fin n, e i) = d → (monomial e (1 : ℚ) : R n) ∈ M := by
    intro d
    suffices hwf : ∀ (rem : ℕ) (e : Fin n →₀ ℕ),
        (∑ i : Fin n, e i) = d → (n - 1) * d - monWeight e = rem →
        (monomial e (1 : ℚ) : R n) ∈ M by
      intro e hdeg
      exact hwf ((n - 1) * d - monWeight e) e hdeg rfl
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro e hdeg hrem
      by_cases hart : ∀ i : Fin n, e i ≤ i.val
      · apply Submodule.mem_sup_right
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, mem_ArtinSet.mpr hart, rfl⟩)
      · push Not at hart
        obtain ⟨k, hk⟩ := hart
        let Sk : Finset (Fin n) := Finset.univ.filter fun r : Fin n => k ≤ r
        have hSk_card : n - Sk.card = k.val := by
          have hcompl : Skᶜ = Finset.univ.filter fun r : Fin n => r < k := by
            ext r
            simp [Sk, not_le]
          have hlt_card : (Finset.univ.filter fun r : Fin n => r < k).card = k.val := by
            have hbij : (Finset.univ.filter fun r : Fin n => r < k).card =
                (Finset.range k.val).card := by
              refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
              · intro r hr
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
              · intro r₁ _ r₂ _ h
                exact Fin.ext h
              · intro m hm
                rw [Finset.mem_range] at hm
                exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have hc := Finset.card_compl Sk
          rw [Fintype.card_fin, hcompl, hlt_card] at hc
          exact hc.symm
        have hIn : hSym Sk (k.val + 1) ∈ I n := hSym_mem_I Sk (k.val + 1) (by omega)
        let e₀ : Fin n →₀ ℕ := e - (k.val + 1) • Finsupp.single k 1
        have hle_k : (k.val + 1) • Finsupp.single k 1 ≤ e := by
          intro i
          simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          by_cases hik : k = i
          · subst hik; simp; omega
          · simp [hik]
        let T := Finset.univ.filter (fun f : Fin n → Fin (k.val + 2) =>
          (∑ r : Fin n, (f r : ℕ)) = k.val + 1 ∧ ∀ r : Fin n, r ∉ Sk → (f r : ℕ) = 0)
        let f₀ : Fin n → Fin (k.val + 2) := fun r =>
          if r = k then ⟨k.val + 1, by omega⟩ else ⟨0, by omega⟩
        have hf₀_mem : f₀ ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
            have hz : ∑ x ∈ Finset.univ.erase k, (f₀ x : ℕ) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [f₀, (Finset.mem_erase.mp hx).1]
            simp [f₀]
          · intro r hr
            have hrk : r ≠ k := fun h => hr (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
            simp [f₀, hrk]
        have hprod_f₀ : (monomial e₀ (1 : ℚ) : R n) * ∏ r : Fin n, (X r : R n) ^ (f₀ r : ℕ) =
            monomial e (1 : ℚ) := by
          have hf₀_exp : (∏ r : Fin n, (X r : R n) ^ (f₀ r : ℕ)) =
              monomial ((k.val + 1) • Finsupp.single k 1) (1 : ℚ) := by
            rw [monomial_eq_prod_X]
            apply Finset.prod_congr rfl
            intro r _
            simp only [f₀, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
            by_cases hrk : r = k
            · subst hrk; simp
            · simp [hrk, Ne.symm hrk]
          rw [hf₀_exp, monomial_mul, one_mul, tsub_add_cancel_of_le hle_k]
        have hmul_in_I : (monomial e₀ (1 : ℚ) : R n) * hSym Sk (k.val + 1) ∈ I n :=
          (I n).mul_mem_left _ hIn
        have hsum_split : (monomial e₀ (1 : ℚ) : R n) * hSym Sk (k.val + 1) =
            monomial e (1 : ℚ) +
            ∑ f ∈ T.erase f₀, (monomial e₀ (1 : ℚ) : R n) * ∏ r : Fin n, (X r : R n) ^ (f r : ℕ) := by
          unfold hSym
          change (monomial e₀ (1 : ℚ) : R n) * ∑ f ∈ T, ∏ r : Fin n, (X r : R n) ^ (f r : ℕ) = _
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hf₀_mem, hprod_f₀]
        have hrest_mem : ∑ f ∈ T.erase f₀,
            (monomial e₀ (1 : ℚ) : R n) * ∏ r : Fin n, (X r : R n) ^ (f r : ℕ) ∈ M := by
          apply Submodule.sum_mem
          intro f hf
          have hne : f ≠ f₀ := (Finset.mem_erase.mp hf).1
          have hfT : f ∈ T := Finset.mem_of_mem_erase hf
          have hf_sum : ∑ r : Fin n, (f r : ℕ) = k.val + 1 := (Finset.mem_filter.mp hfT).2.1
          have hf_zero : ∀ r : Fin n, r ∉ Sk → (f r : ℕ) = 0 := (Finset.mem_filter.mp hfT).2.2
          let ef : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun r => (f r : ℕ))
          have hterm_eq : (monomial e₀ (1 : ℚ) : R n) * ∏ r : Fin n, (X r : R n) ^ (f r : ℕ) =
              monomial (e₀ + ef) (1 : ℚ) := by
            have : (∏ r : Fin n, (X r : R n) ^ (f r : ℕ)) = monomial ef (1 : ℚ) := by
              rw [monomial_eq_prod_X]; rfl
            rw [this, monomial_mul, one_mul]
          rw [hterm_eq]
          have hdeg_e' : ∑ i : Fin n, (e₀ + ef) i = d := by
            have he0_add : ∑ i : Fin n, e₀ i + (k.val + 1) = d := by
              have hsum_single : ∑ i : Fin n, ((k.val + 1) • Finsupp.single k 1) i = k.val + 1 := by
                rw [Finset.sum_eq_single k]
                · simp
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact absurd (Finset.mem_univ k) h
              have hadd_e : ∑ i : Fin n, e₀ i + ∑ i : Fin n, ((k.val + 1) • Finsupp.single k 1) i =
                  ∑ i : Fin n, e i := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i _
                exact tsub_add_cancel_of_le (hle_k i)
              omega
            have hsum_ef : ∑ i : Fin n, ef i = k.val + 1 := hf_sum
            have hadd_sum : ∑ i : Fin n, (e₀ + ef) i = (∑ i : Fin n, e₀ i) + ∑ i : Fin n, ef i := by
              rw [← Finset.sum_add_distrib]; rfl
            omega
          have hgt_r : ∃ r : Fin n, k < r ∧ 0 < (f r : ℕ) := by
            by_contra hall
            push Not at hall
            have hzero_ne : ∀ r : Fin n, r ≠ k → (f r : ℕ) = 0 := by
              intro r hrk
              by_cases hlt : r < k
              · exact hf_zero r (by simp [Sk, not_le.mpr hlt])
              · have hgt : k < r := lt_of_le_of_ne (not_lt.mp hlt) hrk.symm
                have := hall r hgt
                omega
            have hfk : (f k : ℕ) = k.val + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hf_sum
              have hz : ∑ x ∈ Finset.univ.erase k, (f x : ℕ) = 0 :=
                Finset.sum_eq_zero fun x hx => hzero_ne x (Finset.mem_erase.mp hx).1
              omega
            apply hne
            funext r
            by_cases hrk : r = k
            · subst hrk; ext; simp [f₀, hfk]
            · ext; simp [f₀, hrk, hzero_ne r hrk]
          obtain ⟨r₀, hr₀_gt, hr₀_pos⟩ := hgt_r
          have hW_ef_gt : k.val * (k.val + 1) < monWeight ef := by
            unfold monWeight
            have hle_all : ∀ i : Fin n, k.val * ef i ≤ i.val * ef i := by
              intro i
              by_cases hi : k ≤ i
              · exact Nat.mul_le_mul_right _ hi
              · have h0 : ef i = 0 := hf_zero i (by simp [Sk, hi])
                simp [h0]
            have hlt_r0 : k.val * ef r₀ < r₀.val * ef r₀ :=
              Nat.mul_lt_mul_of_pos_right hr₀_gt hr₀_pos
            calc k.val * (k.val + 1)
                = k.val * ∑ i : Fin n, ef i := by rw [show ∑ i : Fin n, ef i = k.val + 1 from hf_sum]
              _ = ∑ i : Fin n, k.val * ef i := Finset.mul_sum _ _ _
              _ < ∑ i : Fin n, i.val * ef i :=
                  Finset.sum_lt_sum (fun i _ => hle_all i) ⟨r₀, Finset.mem_univ r₀, hlt_r0⟩
          have hW_e' : monWeight e < monWeight (e₀ + ef) := by
            have hW_e0_add : monWeight e₀ + k.val * (k.val + 1) = monWeight e := by
              unfold monWeight
              have hsum_single : ∑ i : Fin n, i.val * ((k.val + 1) • Finsupp.single k 1) i =
                  k.val * (k.val + 1) := by
                rw [Finset.sum_eq_single k]
                · simp
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact absurd (Finset.mem_univ k) h
              rw [← hsum_single, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Nat.mul_add]
              change i.val * (e i - ((k.val + 1) • Finsupp.single k 1) i +
                ((k.val + 1) • Finsupp.single k 1) i) = i.val * e i
              rw [tsub_add_cancel_of_le (hle_k i)]
            have hW_add : monWeight (e₀ + ef) = monWeight e₀ + monWeight ef := by
              unfold monWeight
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i _
              change i.val * (e₀ i + ef i) = i.val * e₀ i + i.val * ef i
              ring
            omega
          have hW_le : monWeight (e₀ + ef) ≤ (n - 1) * d := by
            rw [← hdeg_e']
            exact monWeight_le (e₀ + ef)
          have hrem_lt : (n - 1) * d - monWeight (e₀ + ef) < rem := by omega
          exact ih ((n - 1) * d - monWeight (e₀ + ef)) hrem_lt (e₀ + ef) hdeg_e' rfl
        have hrel : (monomial e (1 : ℚ) : R n) =
            (monomial e₀ (1 : ℚ) : R n) * hSym Sk (k.val + 1) -
            ∑ f ∈ T.erase f₀, (monomial e₀ (1 : ℚ) : R n) * ∏ r : Fin n, (X r : R n) ^ (f r : ℕ) := by
          linear_combination -hsum_split
        rw [hrel]
        exact M.sub_mem (Submodule.mem_sup_left hmul_in_I) hrest_mem
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hsmul : (monomial e c : R n) = c • (monomial e (1 : ℚ) : R n) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact M.smul_mem c (hmon (∑ i : Fin n, e i) e rfl)
  | add p₁ p₂ ih₁ ih₂ =>
    exact M.add_mem ih₁ ih₂

/-! ### Reverse lexicographic order and linear independence of `{ diffOp (X^α) Δ | α ∈ ArtinSet n }` -/

private def rlexLt {n : ℕ} (a b : Fin n →₀ ℕ) : Prop :=
  ∃ k : Fin n, a k < b k ∧ ∀ i : Fin n, k < i → a i = b i

private lemma rlexLt_irrefl {n : ℕ} (a : Fin n →₀ ℕ) : ¬ rlexLt a a := by
  rintro ⟨k, hk, _⟩
  exact lt_irrefl _ hk

private lemma rlexLt_trans {n : ℕ} {a b c : Fin n →₀ ℕ}
    (hab : rlexLt a b) (hbc : rlexLt b c) : rlexLt a c := by
  obtain ⟨k₁, hlt₁, heq₁⟩ := hab
  obtain ⟨k₂, hlt₂, heq₂⟩ := hbc
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₂, ?_, fun i hi => (heq₁ i (lt_trans hlt hi)).trans (heq₂ i hi)⟩
    rw [heq₁ k₂ hlt]
    exact hlt₂
  · exact ⟨k₁, lt_trans hlt₁ hlt₂, fun i hi => (heq₁ i hi).trans (heq₂ i hi)⟩
  · refine ⟨k₁, ?_, fun i hi => (heq₁ i hi).trans (heq₂ i (lt_trans hgt hi))⟩
    rw [← heq₂ k₁ hgt]
    exact hlt₁

private lemma rlexLt_trichotomy {n : ℕ} (a b : Fin n →₀ ℕ) :
    rlexLt a b ∨ a = b ∨ rlexLt b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hne : (Finset.univ.filter fun i : Fin n => a i ≠ b i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hab
      ext i
      by_contra hi
      have : i ∈ Finset.univ.filter (fun j : Fin n => a j ≠ b j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    let k := (Finset.univ.filter fun i : Fin n => a i ≠ b i).max' hne
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin n => a i ≠ b i := Finset.max'_mem _ hne
    have hk_ne : a k ≠ b k := (Finset.mem_filter.mp hk_mem).2
    have hgt_eq : ∀ i : Fin n, k < i → a i = b i := by
      intro i hi
      by_contra hne_i
      have hle : i ≤ k :=
        Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
      exact not_lt.mpr hle hi
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hlt, hgt_eq⟩
    · exact Or.inr (Or.inr ⟨k, hgt, fun i hi => (hgt_eq i hi).symm⟩)

private lemma exists_rlex_max {n : ℕ} {S : Finset (Fin n →₀ ℕ)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x = m ∨ rlexLt x m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases rlexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inr hlt
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmax x hxs with rfl | hxm
          · exact Or.inr hgt
          · exact Or.inr (rlexLt_trans hxm hgt)

private lemma deltaExp_rlexLt_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    rlexLt (deltaExp σ) (deltaExp 1) := by
  have hne : (Finset.univ.filter fun i : Fin n => σ.symm i ≠ i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hσ
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    change σ.symm i = i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun j : Fin n => σ.symm j ≠ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hempty] at this
    exact Finset.notMem_empty i this
  let k := (Finset.univ.filter fun i : Fin n => σ.symm i ≠ i).max' hne
  have hk_ne : σ.symm k ≠ k := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hgt_eq : ∀ i : Fin n, k < i → σ.symm i = i := by
    intro i hi
    by_contra hne_i
    have hle : i ≤ k := Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
    exact not_lt.mpr hle hi
  have hk_lt : σ.symm k < k := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact hlt
    · exfalso
      have hfix : σ.symm (σ.symm k) = σ.symm k := hgt_eq (σ.symm k) hgt
      exact hk_ne (σ.symm.injective hfix)
  refine ⟨k, ?_, fun i hi => ?_⟩
  · rw [deltaExp_apply, deltaExp_one_apply]
    exact hk_lt
  · rw [deltaExp_apply, deltaExp_one_apply, hgt_eq i hi]

private lemma coeff_diffOp_artin_top {n : ℕ} {α : Fin n →₀ ℕ} (hα : α ∈ ArtinSet n) :
    coeff (deltaExp 1 - α) (diffOp (monomial α (1 : ℚ)) (vandermonde n)) ≠ 0 := by
  rw [coeff_diffOp_monomial_left]
  have hle : α ≤ deltaExp 1 := fun i => by
    rw [deltaExp_one_apply]
    exact mem_ArtinSet.mp hα i
  have hadd : α + (deltaExp 1 - α) = deltaExp 1 := add_tsub_cancel_of_le hle
  rw [hadd, coeff_vandermonde_deltaExp, map_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  exact div_ne_zero (multFact_ne_zero _) (multFact_ne_zero _)

private lemma diffOp_artin_support_le {n : ℕ} {α γ : Fin n →₀ ℕ} (_hα : α ∈ ArtinSet n)
    (hγ : coeff γ (diffOp (monomial α (1 : ℚ)) (vandermonde n)) ≠ 0) :
    γ = deltaExp 1 - α ∨ rlexLt γ (deltaExp 1 - α) := by
  rw [coeff_diffOp_monomial_left] at hγ
  have hv : coeff (α + γ) (vandermonde n) ≠ 0 := by
    intro h0; apply hγ; simp [h0]
  rw [coeff_vandermonde] at hv
  have hex : ∃ σ : Equiv.Perm (Fin n), deltaExp σ = α + γ := by
    by_contra hall
    push Not at hall
    apply hv
    exact Finset.sum_eq_zero fun σ _ => if_neg (hall σ)
  obtain ⟨σ, hσ⟩ := hex
  have hγ_eq : γ = deltaExp σ - α := by
    rw [hσ, add_tsub_cancel_left]
  by_cases h1 : σ = 1
  · subst h1; exact Or.inl hγ_eq
  · right
    obtain ⟨k, hlt, heq⟩ := deltaExp_rlexLt_one h1
    refine ⟨k, ?_, fun i hi => ?_⟩
    · rw [hγ_eq]
      change deltaExp σ k - α k < deltaExp 1 k - α k
      have hα_le : α k ≤ deltaExp σ k := by
        rw [hσ]; exact Nat.le_add_right _ _
      omega
    · rw [hγ_eq]
      change deltaExp σ i - α i = deltaExp 1 i - α i
      rw [heq i hi]

private lemma diffOp_vandermonde_eq_zero_iff_mem_I {n : ℕ} (p : R n) :
    diffOp p (vandermonde n) = 0 ↔ p ∈ I n := by
  constructor
  · intro hzero
    have hspan := artin_span_submodule n p
    rw [Submodule.mem_sup] at hspan
    obtain ⟨u, hu, v, hv, hpuv⟩ := hspan
    rw [Submodule.mem_span_finset] at hv
    obtain ⟨c_raw, hsupp, hv_eq⟩ := hv
    let c : (Fin n →₀ ℕ) → ℚ := fun α => c_raw (monomial α 1)
    have hv_sum : v = ∑ α ∈ ArtinSet n, c α • (monomial α (1 : ℚ) : R n) := by
      rw [← hv_eq]
      symm
      refine Finset.sum_bij (fun α _ => (monomial α (1 : ℚ) : R n)) ?_ ?_ ?_ ?_
      · intro α hα
        exact Finset.mem_image.mpr ⟨α, hα, rfl⟩
      · intro α₁ _ α₂ _ heq
        have h1 : coeff α₁ (monomial α₁ (1 : ℚ) : R n) = coeff α₁ (monomial α₂ (1 : ℚ) : R n) :=
          congrArg (coeff α₁) heq
        simp only [coeff_monomial, ↓reduceIte] at h1
        by_contra hne
        rw [if_neg (Ne.symm hne)] at h1
        norm_num at h1
      · intro y hy
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨α, hα, rfl⟩
      · intro α _; rfl
    have hu_zero : diffOp u (vandermonde n) = 0 := diffOp_vandermonde_eq_zero_of_mem_I hu
    have hv_zero : diffOp v (vandermonde n) = 0 := by
      rw [← hpuv, diffOp_add_left, hu_zero, zero_add] at hzero
      exact hzero
    have hc_zero : ∀ α ∈ ArtinSet n, c α = 0 := by
      by_contra hall
      push Not at hall
      let S := (ArtinSet n).filter fun α => c α ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨α, hα, hne⟩ := hall
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩⟩
      let Mset := S.image fun α => deltaExp 1 - α
      obtain ⟨m, hm, hmax⟩ := exists_rlex_max (hSne.image (fun α => deltaExp 1 - α))
      obtain ⟨α₀, hα₀S, rfl⟩ := Finset.mem_image.mp hm
      have hα₀ : α₀ ∈ ArtinSet n := (Finset.mem_filter.mp hα₀S).1
      have hc₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀S).2
      have hdiff_sum : diffOp v (vandermonde n) =
          ∑ α ∈ ArtinSet n, c α • diffOp (monomial α (1 : ℚ)) (vandermonde n) := by
        rw [hv_sum]
        clear hv_sum hv_zero hzero hpuv
        induction (ArtinSet n) using Finset.induction_on with
        | empty => simp [diffOp_zero_left]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, diffOp_add_left, diffOp_smul_left, ih]
      have hcoeff0 : coeff (deltaExp 1 - α₀) (diffOp v (vandermonde n)) = 0 := by
        rw [hv_zero, coeff_zero]
      rw [hdiff_sum, coeff_sum] at hcoeff0
      have hother : ∀ α ∈ ArtinSet n, α ≠ α₀ →
          coeff (deltaExp 1 - α₀) (c α • diffOp (monomial α (1 : ℚ)) (vandermonde n)) = 0 := by
        intro α hα hne
        by_cases hcα : c α = 0
        · simp [hcα]
        · rw [coeff_smul, smul_eq_mul]
          have hαS : α ∈ S := Finset.mem_filter.mpr ⟨hα, hcα⟩
          have hmα : deltaExp 1 - α ∈ Mset := Finset.mem_image.mpr ⟨α, hαS, rfl⟩
          have hneq_top : deltaExp 1 - α ≠ deltaExp 1 - α₀ := by
            intro heq
            apply hne
            have hle1 : α ≤ deltaExp 1 := fun i => by rw [deltaExp_one_apply]; exact mem_ArtinSet.mp hα i
            have hle2 : α₀ ≤ deltaExp 1 := fun i => by rw [deltaExp_one_apply]; exact mem_ArtinSet.mp hα₀ i
            ext i
            have hi := congrFun (congrArg DFunLike.coe heq) i
            change deltaExp 1 i - α i = deltaExp 1 i - α₀ i at hi
            have h1 := hle1 i
            have h2 := hle2 i
            omega
          have hlt_top : rlexLt (deltaExp 1 - α) (deltaExp 1 - α₀) :=
            (hmax _ hmα).resolve_left hneq_top
          suffices h0 : coeff (deltaExp 1 - α₀) (diffOp (monomial α (1 : ℚ)) (vandermonde n)) = 0 by
            rw [h0, mul_zero]
          by_contra hnz
          rcases diffOp_artin_support_le hα hnz with heq | hlt
          · exact hneq_top heq.symm
          · exact rlexLt_irrefl _ (rlexLt_trans hlt hlt_top)
      rw [Finset.sum_eq_single α₀ hother (fun h => absurd hα₀ h), coeff_smul, smul_eq_mul] at hcoeff0
      exact mul_ne_zero hc₀ (coeff_diffOp_artin_top hα₀) hcoeff0
    have hv0 : v = 0 := by
      rw [hv_sum]
      exact Finset.sum_eq_zero fun α hα => by rw [hc_zero α hα, zero_smul]
    rw [← hpuv, hv0, add_zero]
    exact hu
  · exact diffOp_vandermonde_eq_zero_of_mem_I

/-! ### Finite dimensionality of `H n j` and the equivariant Poincaré duality isomorphism -/

private lemma finite_coinv (n : ℕ) : Module.Finite ℚ (Coinv n) := by
  classical
  rw [Module.finite_def]
  refine ⟨(ArtinSet n).image (fun e => Ideal.Quotient.mk (I n) (monomial e (1 : ℚ))), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hspan := artin_span_submodule n p
  rw [Submodule.mem_sup] at hspan
  obtain ⟨u, hu, v, hv, hpuv⟩ := hspan
  have hmk_eq : Ideal.Quotient.mk (I n) p = Ideal.Quotient.mk (I n) v := by
    rw [← hpuv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
  rw [hmk_eq]
  rw [Submodule.mem_span_finset] at hv
  obtain ⟨c, _, rfl⟩ := hv
  rw [map_sum]
  apply Submodule.sum_mem
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  change Ideal.Quotient.mk (I n) (c (monomial e 1) • monomial e 1) ∈ _
  have hsmul : Ideal.Quotient.mk (I n) (c (monomial e 1) • monomial e 1) =
      c (monomial e 1) • Ideal.Quotient.mk (I n) (monomial e 1) :=
    map_smul (Ideal.Quotient.mkₐ ℚ (I n)) _ _
  rw [hsmul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩)

private lemma finite_H (n j : ℕ) : Module.Finite ℚ (H n j) := by
  have : Module.Finite ℚ (Coinv n) := finite_coinv n
  infer_instance

private lemma exists_homog_lift {n j : ℕ} (x : H n j) :
    ∃ p : R n, p ∈ homogeneousSubmodule (Fin n) ℚ j ∧ Ideal.Quotient.mk (I n) p = (x : Coinv n) := by
  obtain ⟨p, hp, hpx⟩ := x.2
  exact ⟨p, hp, hpx⟩

private noncomputable def poincareMap (n j : ℕ) (hj : j ≤ n * (n - 1) / 2) :
    H n (n * (n - 1) / 2 - j) →ₗ[ℚ] H n j :=
  { toFun := fun x =>
      let p := Classical.choose (exists_homog_lift x)
      let hp := (Classical.choose_spec (exists_homog_lift x)).1
      ⟨Ideal.Quotient.mk (I n) (diffOp p (vandermonde n)), by
        have hhom : diffOp p (vandermonde n) ∈ homogeneousSubmodule (Fin n) ℚ j := by
          have h := diffOp_homogeneous hp (vandermonde_homogeneous n) (Nat.sub_le _ _)
          rwa [Nat.sub_sub_self hj] at h
        exact ⟨diffOp p (vandermonde n), hhom, rfl⟩⟩
    map_add' := fun x y => by
      apply Subtype.ext
      dsimp only
      let px := Classical.choose (exists_homog_lift x)
      let py := Classical.choose (exists_homog_lift y)
      let pxy := Classical.choose (exists_homog_lift (x + y))
      have hpx : Ideal.Quotient.mk (I n) px = (x : Coinv n) :=
        (Classical.choose_spec (exists_homog_lift x)).2
      have hpy : Ideal.Quotient.mk (I n) py = (y : Coinv n) :=
        (Classical.choose_spec (exists_homog_lift y)).2
      have hpxy : Ideal.Quotient.mk (I n) pxy = ((x + y : H n (n * (n - 1) / 2 - j)) : Coinv n) :=
        (Classical.choose_spec (exists_homog_lift (x + y))).2
      have hmem : pxy - (px + py) ∈ I n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hpxy, hpx, hpy]
        simp
      have hdiff : diffOp (pxy - (px + py)) (vandermonde n) = 0 :=
        diffOp_vandermonde_eq_zero_of_mem_I hmem
      have heq : diffOp pxy (vandermonde n) =
          diffOp px (vandermonde n) + diffOp py (vandermonde n) := by
        rw [diffOp_sub_left, diffOp_add_left] at hdiff
        exact sub_eq_zero.mp hdiff
      change Ideal.Quotient.mk (I n) (diffOp pxy (vandermonde n)) =
        Ideal.Quotient.mk (I n) (diffOp px (vandermonde n)) +
          Ideal.Quotient.mk (I n) (diffOp py (vandermonde n))
      rw [heq, map_add]
    map_smul' := fun c x => by
      apply Subtype.ext
      dsimp only
      let px := Classical.choose (exists_homog_lift x)
      let pcx := Classical.choose (exists_homog_lift (c • x))
      have hpx : Ideal.Quotient.mk (I n) px = (x : Coinv n) :=
        (Classical.choose_spec (exists_homog_lift x)).2
      have hpcx : Ideal.Quotient.mk (I n) pcx = ((c • x : H n (n * (n - 1) / 2 - j)) : Coinv n) :=
        (Classical.choose_spec (exists_homog_lift (c • x))).2
      have hmem : pcx - c • px ∈ I n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          show Ideal.Quotient.mk (I n) (c • px) = c • Ideal.Quotient.mk (I n) px from
            map_smul (Ideal.Quotient.mkₐ ℚ (I n)) c px, hpcx, hpx]
        simp
      have hdiff : diffOp (pcx - c • px) (vandermonde n) = 0 :=
        diffOp_vandermonde_eq_zero_of_mem_I hmem
      have heq : diffOp pcx (vandermonde n) = c • diffOp px (vandermonde n) := by
        rw [diffOp_sub_left, diffOp_smul_left] at hdiff
        exact sub_eq_zero.mp hdiff
      change Ideal.Quotient.mk (I n) (diffOp pcx (vandermonde n)) =
        c • Ideal.Quotient.mk (I n) (diffOp px (vandermonde n))
      rw [heq]
      exact map_smul (Ideal.Quotient.mkₐ ℚ (I n)) c _ }

private lemma poincareMap_apply {n j : ℕ} (hj : j ≤ n * (n - 1) / 2)
    (x : H n (n * (n - 1) / 2 - j)) (p : R n)
    (hpx : Ideal.Quotient.mk (I n) p = (x : Coinv n)) :
    ((poincareMap n j hj x : H n j) : Coinv n) =
      Ideal.Quotient.mk (I n) (diffOp p (vandermonde n)) := by
  dsimp only [poincareMap, LinearMap.coe_mk, AddHom.coe_mk]
  let px := Classical.choose (exists_homog_lift x)
  have hpx' : Ideal.Quotient.mk (I n) px = (x : Coinv n) :=
    (Classical.choose_spec (exists_homog_lift x)).2
  have hmem : px - p ∈ I n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hpx', hpx, sub_self]
  have hdiff : diffOp (px - p) (vandermonde n) = 0 :=
    diffOp_vandermonde_eq_zero_of_mem_I hmem
  have heq : diffOp px (vandermonde n) = diffOp p (vandermonde n) := by
    rw [diffOp_sub_left] at hdiff
    exact sub_eq_zero.mp hdiff
  rw [heq]

private lemma poincareMap_injective (n j : ℕ) (hj : j ≤ n * (n - 1) / 2) :
    Function.Injective (poincareMap n j hj) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, _, hpx⟩ := exists_homog_lift x
  have hmk : Ideal.Quotient.mk (I n) (diffOp p (vandermonde n)) = 0 := by
    rw [← poincareMap_apply hj x p hpx, hx]
    rfl
  have hqI : diffOp p (vandermonde n) ∈ I n := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hap : apolar (diffOp p (vandermonde n)) (diffOp p (vandermonde n)) = 0 := by
    rw [← apolar_mul_left, mul_comm, apolar_mul_left,
      diffOp_vandermonde_eq_zero_of_mem_I hqI, apolar_zero_right]
  have hdiff0 : diffOp p (vandermonde n) = 0 := apolar_self_eq_zero hap
  have hpI : p ∈ I n := (diffOp_vandermonde_eq_zero_iff_mem_I p).mp hdiff0
  apply Subtype.ext
  change (x : Coinv n) = 0
  rw [← hpx]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpI

private lemma poincareMap_bijective (n j : ℕ) (hj : j ≤ n * (n - 1) / 2) :
    Function.Bijective (poincareMap n j hj) := by
  have : Module.Finite ℚ (H n j) := finite_H n j
  have : Module.Finite ℚ (H n (n * (n - 1) / 2 - j)) := finite_H n (n * (n - 1) / 2 - j)
  have hle1 : Module.finrank ℚ (H n (n * (n - 1) / 2 - j)) ≤ Module.finrank ℚ (H n j) :=
    LinearMap.finrank_le_finrank_of_injective (poincareMap_injective n j hj)
  have hle2 : Module.finrank ℚ (H n j) ≤ Module.finrank ℚ (H n (n * (n - 1) / 2 - j)) := by
    have hinj := poincareMap_injective n (n * (n - 1) / 2 - j) (Nat.sub_le _ _)
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Nat.sub_sub_self hj] at hrank
  have heq : Module.finrank ℚ (H n (n * (n - 1) / 2 - j)) = Module.finrank ℚ (H n j) :=
    le_antisymm hle1 hle2
  have hinj := poincareMap_injective n j hj
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

theorem OMA.solution : OMA.R_arxiv_2205_05408_R2.H1 := by
  intro n _ act hact j hj
  let e : H n (n * (n - 1) / 2 - j) ≃ₗ[ℚ] H n j :=
    LinearEquiv.ofBijective (poincareMap n j hj) (poincareMap_bijective n j hj)
  refine ⟨e, ?_⟩
  intro σ x
  apply Subtype.ext
  obtain ⟨p, hp, hpx⟩ := exists_homog_lift x
  have hact_x : ((act (n * (n - 1) / 2 - j) σ x : H n (n * (n - 1) / 2 - j)) : Coinv n) =
      Ideal.Quotient.mk (I n) (rename σ p) := hact (n * (n - 1) / 2 - j) σ x p hp hpx
  have hlhs : ((e (act (n * (n - 1) / 2 - j) σ x) : H n j) : Coinv n) =
      Ideal.Quotient.mk (I n) (diffOp (rename σ p) (vandermonde n)) :=
    poincareMap_apply hj (act (n * (n - 1) / 2 - j) σ x) (rename σ p) hact_x.symm
  have hq_hom : diffOp p (vandermonde n) ∈ homogeneousSubmodule (Fin n) ℚ j := by
    have h := diffOp_homogeneous hp (vandermonde_homogeneous n) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at h
  have hex : ((e x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (diffOp p (vandermonde n)) :=
    poincareMap_apply hj x p hpx
  have hact_ex : ((act j σ (e x) : H n j) : Coinv n) =
      Ideal.Quotient.mk (I n) (rename σ (diffOp p (vandermonde n))) :=
    hact j σ (e x) (diffOp p (vandermonde n)) hq_hom hex.symm
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hdiff_eq : diffOp (rename σ p) (vandermonde n) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • rename σ (diffOp p (vandermonde n)) := by
    rw [diffOp_rename, rename_vandermonde, diffOp_smul_right, smul_smul, hsign_sq, one_smul]
  change ((e (act (n * (n - 1) / 2 - j) σ x) : H n j) : Coinv n) =
    ((Equiv.Perm.sign σ : ℤ) : ℚ) • ((act j σ (e x) : H n j) : Coinv n)
  rw [hlhs, hdiff_eq, hact_ex]
  exact map_smul (Ideal.Quotient.mkₐ ℚ (I n)) _ _

end Arxiv220505408R2H1
