import OMAStatements.S_mo_59855

namespace OMA.Minors59855

open MvPolynomial
open scoped BigOperators Matrix
open OMA.S_mo_59855

noncomputable section

def A : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then -1 else 0
def C : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0
def D : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 2 ∧ j.val = 0 then -1 else 0

abbrev Col := Fin 3 ⊕ Fin 3
def M : Matrix (Fin 3) Col S := Block A 0 C D
def J : Ideal S := MinorIdeal A 0 C D

def k₁ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1
def k₂ : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2

lemma M_hom (i : Fin 3) (j : Col) : (M i j).IsHomogeneous 1 := by
  have hX := isHomogeneous_X ℂ (σ := Fin 4)
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [M, Block, A, C, D] <;>
    first | exact isHomogeneous_zero _ _ _ | exact hX _ | exact (hX _).neg

lemma minor_hom (e : Fin 3 → Col) : ((M.submatrix id e).det).IsHomogeneous 3 := by
  rw [Matrix.det_fin_three]
  have h (a b c : Fin 3) : (M 0 (e a) * M 1 (e b) * M 2 (e c)).IsHomogeneous 3 :=
    ((M_hom 0 (e a)).mul (M_hom 1 (e b))).mul (M_hom 2 (e c))
  exact (((((h 0 1 2).sub (h 0 2 1)).sub (h 1 0 2)).add (h 1 2 0)).add (h 2 0 1)).sub (h 2 1 0)

lemma mul_coeff_deg {f : S} (hf : f.IsHomogeneous 3) (p : S) {k : Fin 4 →₀ ℕ} (hk : k.degree = 3) :
    coeff k (p * f) = coeff 0 p * coeff k f := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (0, k) (fun ⟨a, b⟩ hab hne => ?_) (by simp)
  rcases eq_or_ne (coeff b f) 0 with h | h
  · simp [h]
  · have hb : b.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hf h
    have hs : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by
      have := congrArg Finsupp.degree hs; rw [map_add] at this; omega)
    exact (hne (by simpa [ha] using hs)).elim

lemma M_val (i : Fin 3) (j : Col) :
    M i j = match i, j with
      | 0, .inl 0 => X 0 | 0, .inl 1 => X 2 | 0, .inr 0 => X 1 | 0, .inr 2 => -X 2
      | 1, .inl 1 => X 0 | 1, .inr 0 => -X 2 | 1, .inr 1 => X 1
      | 2, .inl 2 => X 0 | 2, .inr 0 => X 3 | 2, .inr 2 => X 1
      | _, _ => 0 := by
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [M, Block, A, C, D]

lemma coeff_X3 (k : Fin 4 →₀ ℕ) (p q r : Fin 4) :
    coeff k ((X p : S) * X q * X r) =
      if ∀ i : Fin 4, (if p = i then 1 else 0) + (if q = i then 1 else 0) + (if r = i then 1 else 0) = k i
      then 1 else 0 := by
  simp only [MvPolynomial.X, monomial_mul, coeff_monomial, mul_one, Finsupp.ext_iff,
    Finsupp.add_apply, Finsupp.single_apply]

lemma coeff_triple_k1 {a b c : Col} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coeff k₁ (M 0 a * M 1 b * M 2 c) = if a = .inr 2 ∧ b = .inl 1 ∧ c = .inr 0 then -1 else 0 := by
  have hd : ∀ p q r : Fin 4, p ≠ 3 → q ≠ 3 → r ≠ 2 →
      ((∀ i : Fin 4, (if p = i then 1 else 0) + (if q = i then 1 else 0) + (if r = i then 1 else 0) =
        (if (0 : Fin 4) = i then 1 else 0) + (if (2 : Fin 4) = i then 1 else 0) + (if (3 : Fin 4) = i then 1 else 0)) ↔
      (p = 0 ∧ q = 2 ∧ r = 3) ∨ (p = 2 ∧ q = 0 ∧ r = 3)) := by decide
  have hk (p q r : Fin 4) (hp : p ≠ 3) (hq : q ≠ 3) (hr : r ≠ 2) :
      coeff k₁ ((X p : S) * X q * X r) =
        if (p = 0 ∧ q = 2 ∧ r = 3) ∨ (p = 2 ∧ q = 0 ∧ r = 3) then 1 else 0 := by
    rw [coeff_X3]; simp only [k₁, Finsupp.add_apply, Finsupp.single_apply, hd p q r hp hq hr]
  rcases c with c | c <;> fin_cases c <;> rcases b with b | b <;> fin_cases b <;>
    rcases a with a | a <;> fin_cases a <;> simp [M_val, hk] at hab hac hbc ⊢

lemma coeff_triple_k2 {a b c : Col} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coeff k₂ (M 0 a * M 1 b * M 2 c) = if a = .inl 1 ∧ b = .inr 0 ∧ c = .inr 2 then -1 else 0 := by
  have hd : ∀ p q r : Fin 4, p ≠ 3 → q ≠ 3 → r ≠ 2 →
      ((∀ i : Fin 4, (if p = i then 1 else 0) + (if q = i then 1 else 0) + (if r = i then 1 else 0) =
        (if (1 : Fin 4) = i then 1 else 0) + (if (2 : Fin 4) = i then 2 else 0)) ↔
      p = 2 ∧ q = 2 ∧ r = 1) := by decide
  have hk (p q r : Fin 4) (hp : p ≠ 3) (hq : q ≠ 3) (hr : r ≠ 2) :
      coeff k₂ ((X p : S) * X q * X r) = if p = 2 ∧ q = 2 ∧ r = 1 then 1 else 0 := by
    rw [coeff_X3]; simp only [k₂, Finsupp.add_apply, Finsupp.single_apply, hd p q r hp hq hr]
  rcases c with c | c <;> fin_cases c <;> rcases b with b | b <;> fin_cases b <;>
    rcases a with a | a <;> fin_cases a <;> simp [M_val, hk] at hab hac hbc ⊢

lemma minor_eq_coeff (e : Fin 3 → Col) :
    coeff k₁ (M.submatrix id e).det = coeff k₂ (M.submatrix id e).det := by
  by_cases he : Function.Injective e
  · have hdet (k : Fin 4 →₀ ℕ) : coeff k (M.submatrix id e).det =
        ∑ σ : Equiv.Perm (Fin 3),
          Equiv.Perm.sign σ • coeff k (M 0 (e (σ 0)) * M 1 (e (σ 1)) * M 2 (e (σ 2))) := by
      rw [← Matrix.det_transpose, Matrix.det_apply, coeff_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.prod_univ_three, coeff_smul]
      simp [Units.smul_def, zsmul_eq_mul, mul_assoc]
    let τ : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
    have hτ : Equiv.Perm.sign τ = 1 := by decide
    rw [hdet k₁, hdet k₂, ← Equiv.sum_comp (Equiv.mulRight τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hi (i j : Fin 3) (h : i ≠ j) : e (σ i) ≠ e (σ j) := fun hc => h (σ.injective (he hc))
    change Equiv.Perm.sign (σ * τ) •
      coeff k₁ (M 0 (e (σ 2)) * M 1 (e (σ 0)) * M 2 (e (σ 1))) = _
    rw [coeff_triple_k1 (hi 2 0 (by decide)) (hi 2 1 (by decide)) (hi 0 1 (by decide)),
      coeff_triple_k2 (hi 0 1 (by decide)) (hi 0 2 (by decide)) (hi 1 2 (by decide)),
      Equiv.Perm.sign_mul, hτ, mul_one]
    simp only [and_assoc, and_comm]
  · simp only [Function.Injective, not_forall] at he
    obtain ⟨i, j, hij, hne⟩ := he
    rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hij])]; simp

lemma ideal_eq_coeff {p : S} (hp : p ∈ J) : ∀ r : S, coeff k₁ (r * p) = coeff k₂ (r * p) := by
  change p ∈ Ideal.span (Set.range fun e : Fin 3 → Col => (M.submatrix id e).det) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨e, rfl⟩ := hp; intro r
    rw [mul_coeff_deg (minor_hom e) r (by simp [k₁, map_add]),
      mul_coeff_deg (minor_hom e) r (by simp [k₂, map_add]), minor_eq_coeff]
  | zero => simp
  | add _ _ _ _ hp hq => intro r; simp [mul_add, hp r, hq r]
  | smul a _ _ hp => intro r; simpa [smul_eq_mul, mul_assoc] using hp (r * a)

abbrev witness : S := X 0 * X 2 * X 3

lemma witness_not_mem : witness ∉ J := fun h => by
  have he := ideal_eq_coeff h 1
  have hne : k₁ ≠ k₂ := fun hc => by
    have := congrArg (· 0) hc; simp [k₁, k₂] at this
  have hw : witness = monomial k₁ (1 : ℂ) := by
    simp only [witness, k₁, MvPolynomial.X, monomial_mul, mul_one]
  simp [hw, coeff_monomial, hne] at he

lemma product_mem (i : Fin 4) : X i * witness ∈ J := by
  have hm (a b c : Col) {p : S} (h : (M.submatrix id ![a, b, c]).det = p) : p ∈ J :=
    h ▸ Ideal.subset_span ⟨![a, b, c], rfl⟩
  have h1 := hm (.inl 0) (.inl 2) (.inr 0) (p := X 0 * X 0 * X 2) (by simp [Matrix.det_fin_three, M_val]; ring)
  have h2 := hm (.inl 0) (.inr 0) (.inr 2) (p := -(X 0 * X 1 * X 2)) (by simp [Matrix.det_fin_three, M_val]; ring)
  have h3 := hm (.inl 2) (.inr 0) (.inr 2) (p := -(X 0 * X 2 * X 2)) (by simp [Matrix.det_fin_three, M_val]; ring)
  have h4 := hm (.inl 1) (.inr 0) (.inr 1) (p := -(X 1 * X 2 * X 3)) (by simp [Matrix.det_fin_three, M_val]; ring)
  have h5 := hm (.inl 0) (.inr 1) (.inr 2) (p := X 0 * X 1 * X 1) (by simp [Matrix.det_fin_three, M_val])
  have h6 := hm (.inl 1) (.inr 0) (.inr 2) (p := -(X 1 * X 2 * X 2 + X 0 * X 1 * X 1 + witness))
    (by simp [Matrix.det_fin_three, M_val]; ring)
  have h7 : -(X 1 * X 2 * X 2 + witness) ∈ J := by convert J.add_mem h6 h5 using 1; ring
  match i with
  | 0 => convert J.mul_mem_left (X 3) h1 using 1; ring
  | 1 => convert J.mul_mem_left (-X 3) h2 using 1; ring
  | 2 => convert J.mul_mem_left (-X 3) h3 using 1; ring
  | 3 => convert J.sub_mem (J.mul_mem_left (X 2) h4) (J.mul_mem_left (X 3) h7) using 1; ring

def cocycle : Finset (Fin 4) → K := fun _ => algebraMap S K witness

lemma is_cycle : CechCycle J 3 1 cocycle := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ht
    refine ⟨1, X i * witness, product_mem i, ?_, ?_⟩
    · simpa using (isHomogeneous_X ℂ i).mul
        (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3))
    · simp [cocycle, mul_comm]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht
    rcases lt_or_gt_of_ne hab with h | h <;>
      simp [CechD, cocycle, Finset.filter_insert, Finset.filter_singleton, hab, h, not_lt_of_ge h.le]

lemma not_boundary : ¬ CechBoundary J 3 1 cocycle := fun h => by
  simp only [CechBoundary, one_ne_zero, if_false, Nat.sub_self] at h
  obtain ⟨u, hu, hu'⟩ := h
  have he' : u ∅ = algebraMap S K witness := by simpa [CechD, cocycle] using hu' {0} (by simp)
  obtain ⟨k, b, hb, _, hfrac⟩ := hu ∅ (by simp)
  exact witness_not_mem ((IsFractionRing.injective S K
    (by simpa only [he', Finset.prod_empty, map_one, one_pow, div_one] using hfrac)) ▸ hb)

end

end OMA.Minors59855

open OMA.Minors59855 OMA.S_mo_59855 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59855.main) := fun h =>
  not_boundary ((h 3 (by decide) A 0 C D).1 1 (by decide) 3 (by norm_num) cocycle is_cycle)
