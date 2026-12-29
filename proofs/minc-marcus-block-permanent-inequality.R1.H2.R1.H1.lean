import OMAReductions.R_minc_marcus_block_permanent_inequality_R1_H2_R1

/-!
# Marcus's block-permanent inequality for four `2 × 2` blocks (`m = 4, k = 2`)

We prove `OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1.H1`: for every `8 × 8`
Hermitian positive semidefinite matrix `A` partitioned into four `2 × 2` blocks,
`(Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re`, and when every
diagonal block `A_{i,i}` is positive definite, equality holds if and only if `A` is
block-diagonal.

The proof formalizes the certificate-free four-quadratic-packets theorem of Tubbenhauer
(arXiv:2611.22058, Theorem 4.1) on concrete symmetric tensors over `ℂ⁸`, together with a
strict equality analysis extracting the vanishing of the 1-cap contraction `V₁` and
applying polynomial factorization to conclude block-diagonality.
-/

namespace OMA.Minc42

open OMA.S_minc_marcus_block_permanent_inequality
open OMA.R_minc_marcus_block_permanent_inequality_R1
open OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1
open Matrix Finset Equiv
open scoped ComplexOrder BigOperators InnerProductSpace

/-! ## Section 1: Concrete finite-dimensional tensors, symmetrizers, and Bent Schur cuts -/

abbrev Vec : Type := Fin 8 → ℂ
abbrev Tensor (n : ℕ) : Type := (Fin n → Fin 8) → ℂ

def vecIP (u w : Vec) : ℂ := ∑ c : Fin 8, u c * star (w c)
noncomputable def vecNormSq (u : Vec) : ℝ := ∑ c : Fin 8, Complex.normSq (u c)

def ip {α : Type*} [Fintype α] (F G : α → ℂ) : ℂ := ∑ i : α, F i * star (G i)
noncomputable def normSq {α : Type*} [Fintype α] (F : α → ℂ) : ℝ :=
  ∑ i : α, Complex.normSq (F i)

lemma ip_self {α : Type*} [Fintype α] (F : α → ℂ) : ip F F = (normSq F : ℂ) := by
  simp only [ip, normSq, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj]

lemma ip_self_re {α : Type*} [Fintype α] (F : α → ℂ) : (ip F F).re = normSq F := by
  rw [ip_self, Complex.ofReal_re]

lemma normSq_nonneg {α : Type*} [Fintype α] (F : α → ℂ) : 0 ≤ normSq F :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma normSq_eq_zero {α : Type*} [Fintype α] (F : α → ℂ) : normSq F = 0 ↔ F = 0 := by
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (F j))).mp h i
        (Finset.mem_univ i))
  · rintro rfl; simp [normSq]

lemma ip_conj {α : Type*} [Fintype α] (F G : α → ℂ) : ip G F = star (ip F G) := by
  simp only [ip, star_sum, star_mul', star_star, mul_comm]

lemma ip_add_left {α : Type*} [Fintype α] (F₁ F₂ G : α → ℂ) :
    ip (F₁ + F₂) G = ip F₁ G + ip F₂ G := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma ip_add_right {α : Type*} [Fintype α] (F G₁ G₂ : α → ℂ) :
    ip F (G₁ + G₂) = ip F G₁ + ip F G₂ := by
  simp only [ip, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

lemma ip_sub_left {α : Type*} [Fintype α] (F₁ F₂ G : α → ℂ) :
    ip (F₁ - F₂) G = ip F₁ G - ip F₂ G := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ip_sub_right {α : Type*} [Fintype α] (F G₁ G₂ : α → ℂ) :
    ip F (G₁ - G₂) = ip F G₁ - ip F G₂ := by
  simp only [ip, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

lemma ip_smul_left {α : Type*} [Fintype α] (c : ℂ) (F G : α → ℂ) :
    ip (c • F) G = c * ip F G := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma ip_smul_right {α : Type*} [Fintype α] (c : ℂ) (F G : α → ℂ) :
    ip F (c • G) = star c * ip F G := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ip_sum_left {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℂ) (G : α → ℂ) :
    ip (∑ i ∈ s, f i) G = ∑ i ∈ s, ip (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, ip_add_left, ih, Finset.sum_insert ha]

lemma ip_sum_right {α ι : Type*} [Fintype α] (s : Finset ι) (F : α → ℂ) (g : ι → α → ℂ) :
    ip F (∑ i ∈ s, g i) = ∑ i ∈ s, ip F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, ip_add_right, ih, Finset.sum_insert ha]

lemma normSq_smul {α : Type*} [Fintype α] (c : ℂ) (F : α → ℂ) :
    normSq (c • F) = Complex.normSq c * normSq F := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]

lemma normSq_add {α : Type*} [Fintype α] (F G : α → ℂ) :
    normSq (F + G) = normSq F + normSq G + 2 * (ip F G).re := by
  have h : ip (F + G) (F + G) = ip F F + ip G G + ip F G + star (ip F G) := by
    rw [ip_add_left, ip_add_right, ip_add_right, ip_conj F G]; ring
  have hre := congrArg Complex.re h
  simp only [ip_self_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

lemma normSq_sub {α : Type*} [Fintype α] (F G : α → ℂ) :
    normSq (F - G) = normSq F + normSq G - 2 * (ip F G).re := by
  have h : ip (F - G) (F - G) = ip F F + ip G G - ip F G - star (ip F G) := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_conj F G]; ring
  have hre := congrArg Complex.re h
  simp only [ip_self_re, Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hre
  linarith

lemma ip_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (F G : β → ℂ) :
    ip (F ∘ e) (G ∘ e) = ip F G :=
  Equiv.sum_comp e (fun b => F b * star (G b))

lemma normSq_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (F : β → ℂ) :
    normSq (F ∘ e) = normSq F :=
  Equiv.sum_comp e (fun b => Complex.normSq (F b))

def IsSym {n : ℕ} (F : Tensor n) : Prop :=
  ∀ (σ : Perm (Fin n)) (i : Fin n → Fin 8), F (i ∘ σ) = F i

noncomputable def symP {n : ℕ} (F : Tensor n) : Tensor n :=
  fun i => ((Nat.factorial n : ℝ) : ℂ)⁻¹ * ∑ σ : Perm (Fin n), F (i ∘ σ)

lemma symP_isSym {n : ℕ} (F : Tensor n) : IsSym (symP F) := by
  intro ρ i
  unfold symP
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft ρ) (fun σ => F (i ∘ σ))]
  exact Finset.sum_congr rfl fun σ _ => rfl

lemma symP_of_isSym {n : ℕ} {F : Tensor n} (hF : IsSym F) : symP F = F := by
  funext i
  unfold symP
  have hsum : ∑ σ : Perm (Fin n), F (i ∘ σ) = ((Nat.factorial n : ℝ) : ℂ) * F i := by
    simp_rw [hF _ i, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, Complex.ofReal_natCast]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))), one_mul]

lemma symP_idem {n : ℕ} (F : Tensor n) : symP (symP F) = symP F :=
  symP_of_isSym (symP_isSym F)

lemma ip_perm_right {n : ℕ} (σ : Perm (Fin n)) (F G : Tensor n) :
    ip F (fun i => G (i ∘ σ)) = ip (fun i => F (i ∘ σ.symm)) G := by
  let e : (Fin n → Fin 8) ≃ (Fin n → Fin 8) :=
    { toFun := fun i => i ∘ σ
      invFun := fun i => i ∘ σ.symm
      left_inv := fun i => by funext r; simp
      right_inv := fun i => by funext r; simp }
  unfold ip
  rw [← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun i _ => by
    change F (i ∘ σ.symm) * star (G ((i ∘ σ.symm) ∘ σ)) = F (i ∘ σ.symm) * star (G i)
    have : (i ∘ σ.symm) ∘ σ = i := by funext r; simp
    rw [this]

lemma ip_symP_right {n : ℕ} (F G : Tensor n) :
    ip F (symP G) = ip (symP F) G := by
  have hfac : star (((Nat.factorial n : ℝ) : ℂ)⁻¹) = ((Nat.factorial n : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  unfold ip symP
  calc ∑ i : Fin n → Fin 8, F i * star (((Nat.factorial n : ℝ) : ℂ)⁻¹ * ∑ σ : Perm (Fin n), G (i ∘ σ))
      = ∑ i : Fin n → Fin 8, ∑ σ : Perm (Fin n),
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (F i * star (G (i ∘ σ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul', hfac, star_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ σ : Perm (Fin n), ∑ i : Fin n → Fin 8,
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (F i * star (G (i ∘ σ))) := Finset.sum_comm
    _ = ∑ σ : Perm (Fin n), ∑ i : Fin n → Fin 8,
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (F (i ∘ σ.symm) * star (G i)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        exact ip_perm_right σ F G
    _ = ∑ σ : Perm (Fin n), ∑ i : Fin n → Fin 8,
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (F (i ∘ σ) * star (G i)) := by
        rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin n)))]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Equiv.inv_apply, Equiv.symm_symm]
        rfl
    _ = ∑ i : Fin n → Fin 8, ∑ σ : Perm (Fin n),
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (F (i ∘ σ) * star (G i)) := Finset.sum_comm
    _ = ∑ i : Fin n → Fin 8, (((Nat.factorial n : ℝ) : ℂ)⁻¹ * ∑ σ : Perm (Fin n), F (i ∘ σ)) * star (G i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by ring

lemma normSq_symP_eq_ip {n : ℕ} (F : Tensor n) :
    (normSq (symP F) : ℂ) = ip F (symP F) := by
  rw [← ip_self, ip_symP_right, symP_idem, ← ip_symP_right]

lemma normSq_symP_decomp {n : ℕ} (F : Tensor n) :
    normSq F = normSq (symP F) + normSq (F - symP F) := by
  have h1 : (ip F (symP F)).re = normSq (symP F) := by
    rw [← normSq_symP_eq_ip, Complex.ofReal_re]
  rw [normSq_sub, h1]; ring

/-! ### General Bent Schur relation for `(p, 2)` -/

/-- Concatenate `i : Fin p → Fin 8` and `j : Fin 2 → Fin 8` into `Fin (p + 2) → Fin 8`. -/
def append2 {p : ℕ} (i : Fin p → Fin 8) (j : Fin 2 → Fin 8) : Fin (p + 2) → Fin 8 :=
  fun k => if h : k.val < p then i ⟨k.val, h⟩ else j ⟨k.val - p, by omega⟩

/-- Tensor product of a `p`-tensor `A` and a `2`-tensor `D`. -/
def tProd2 {p : ℕ} (A : Tensor p) (D : Tensor 2) : Tensor (p + 2) :=
  fun idx =>
    A (fun k => idx ⟨k.val, by omega⟩) *
    D ![idx ⟨p, by omega⟩, idx ⟨p + 1, by omega⟩]

/-- 1-strand contraction `c₁(A, D)` of `A : Tensor (q + 1)` with `D : Tensor 2`. -/
def c1 {q : ℕ} (A : Tensor (q + 1)) (D : Tensor 2) : Tensor (q + 1) :=
  fun idx => ∑ a : Fin 8, A (Fin.cons a (fun r : Fin q => idx r.castSucc)) * star (D ![a, idx (Fin.last q)])

/-- 2-strand contraction `c₂(A, D)` of `A : Tensor (q + 2)` with `D : Tensor 2`. -/
def c2 {q : ℕ} (A : Tensor (q + 2)) (D : Tensor 2) : Tensor q :=
  fun idx => ∑ a : Fin 8, ∑ b : Fin 8, A (Fin.cons a (Fin.cons b idx)) * star (D ![a, b])

private def finProdSplit {p : ℕ} :
    (Fin (p + 2) → Fin 8) ≃ (Fin p → Fin 8) × (Fin 2 → Fin 8) where
  toFun := fun idx => (fun k => idx ⟨k.val, by omega⟩, ![idx ⟨p, by omega⟩, idx ⟨p + 1, by omega⟩])
  invFun := fun ⟨i, j⟩ => append2 i j
  left_inv := fun idx => by
    funext k
    dsimp only [append2]
    have hklt := k.isLt
    split_ifs with h
    · rfl
    · have hk : k.val = p ∨ k.val = p + 1 := by omega
      rcases hk with hk | hk
      · have h0 : (⟨k.val - p, by omega⟩ : Fin 2) = 0 := by ext; simp; omega
        rw [h0]; simp; congr 1; ext; exact hk.symm
      · have h1 : (⟨k.val - p, by omega⟩ : Fin 2) = 1 := by ext; simp; omega
        rw [h1]; simp; congr 1; ext; exact hk.symm
  right_inv := fun ⟨i, j⟩ => by
    ext k
    · simp [append2, k.isLt]
    · fin_cases k
      · simp [append2]
      · simp [append2]

private lemma ip_tProd2_self {p : ℕ} (A : Tensor p) (D : Tensor 2) :
    ip (tProd2 A D) (tProd2 A D) = (normSq A : ℂ) * (normSq D : ℂ) := by
  rw [← ip_self, ← ip_self]
  unfold ip tProd2
  rw [← Equiv.sum_comp finProdSplit.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun k : Fin p => finProdSplit.symm (i, j) ⟨k.val, by omega⟩) = i := by
    funext k; simp [finProdSplit, append2, k.isLt]
  have h2 : ![finProdSplit.symm (i, j) ⟨p, by omega⟩, finProdSplit.symm (i, j) ⟨p + 1, by omega⟩] = j := by
    funext r; fin_cases r <;> simp [finProdSplit, append2]
  rw [h1, h2, star_mul']; ring

private lemma ip_tProd2_swap1 {q : ℕ} {A : Tensor (q + 1)} (hA : IsSym A)
    {D : Tensor 2} (hD : IsSym D) :
    let σ : Perm (Fin (q + 1 + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨q + 1, by omega⟩
    ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ)) = (normSq (c1 A D) : ℂ) := by
  intro σ
  -- Split `Fin (q + 3) → Fin 8` into `(a, b, tail : Fin q → Fin 8, h)`
  -- where `a = idx 0`, `b = idx (q+1)`, `tail r = idx (r+1)`, `h = idx (q+2)`.
  let e : ((Fin 8 × Fin 8) × (Fin (q + 1) → Fin 8)) ≃ (Fin (q + 1 + 2) → Fin 8) :=
    { toFun := fun ⟨⟨a, b⟩, rest⟩ k =>
        if h0 : k.val = 0 then a
        else if h1 : k.val < q + 1 then rest ⟨k.val - 1, by omega⟩
        else if h2 : k.val = q + 1 then b
        else rest (Fin.last q)
      invFun := fun idx =>
        ((idx ⟨0, by omega⟩, idx ⟨q + 1, by omega⟩),
         fun r => if hr : r.val < q then idx ⟨r.val + 1, by omega⟩ else idx ⟨q + 2, by omega⟩)
      left_inv := fun ⟨⟨a, b⟩, rest⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        funext r
        dsimp only
        have hrlt := r.isLt
        by_cases hr : r.val < q
        · rw [dif_pos hr]
          have h0 : ¬ ((⟨r.val + 1, by omega⟩ : Fin (q + 1 + 2)).val = 0) := by dsimp; omega
          have h1 : (⟨r.val + 1, by omega⟩ : Fin (q + 1 + 2)).val < q + 1 := by dsimp; omega
          rw [dif_neg h0, dif_pos h1]
          exact congrArg rest (Fin.ext (by simp))
        · rw [dif_neg hr]
          have h0 : ¬ ((⟨q + 2, by omega⟩ : Fin (q + 1 + 2)).val = 0) := by dsimp; omega
          have h1 : ¬ ((⟨q + 2, by omega⟩ : Fin (q + 1 + 2)).val < q + 1) := by dsimp; omega
          have h2 : ¬ ((⟨q + 2, by omega⟩ : Fin (q + 1 + 2)).val = q + 1) := by dsimp; omega
          rw [dif_neg h0, dif_neg h1, dif_neg h2]
          congr 1; ext; simp [Fin.last]; omega
      right_inv := fun idx => by
        funext k
        dsimp only
        have hklt := k.isLt
        by_cases h0 : k.val = 0
        · rw [dif_pos h0]; congr 1; ext; dsimp; omega
        · rw [dif_neg h0]
          by_cases h1 : k.val < q + 1
          · rw [dif_pos h1]
            have hr : (⟨k.val - 1, by omega⟩ : Fin (q + 1)).val < q := by dsimp; omega
            rw [dif_pos hr]; congr 1; ext; dsimp; omega
          · rw [dif_neg h1]
            by_cases h2 : k.val = q + 1
            · rw [dif_pos h2]; congr 1; ext; dsimp; omega
            · rw [dif_neg h2]
              have hr : ¬ ((Fin.last q).val < q) := by simp [Fin.last]
              rw [dif_neg hr]; congr 1; ext; dsimp; omega }
  rw [← ip_self]
  unfold ip
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun rest _ => ?_
  rw [Fintype.sum_prod_type]
  unfold c1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold tProd2
  have hL1 : (fun k : Fin (q + 1) => e ((a, b), rest) ⟨k.val, by omega⟩) =
      Fin.cons a (fun r : Fin q => rest r.castSucc) := by
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
    · simp [e]
    · simp only [Fin.cons_succ, Fin.val_succ, e, Equiv.coe_fn_mk, Fin.castSucc_mk]
      have h1 : ¬ (r.val + 1 = 0) := by omega
      have h2 : r.val + 1 < q + 1 := by omega
      rw [dif_neg h1, dif_pos h2]
      exact congrArg rest (Fin.ext (by simp))
  have hL2 : ![e ((a, b), rest) ⟨q + 1, by omega⟩, e ((a, b), rest) ⟨q + 1 + 1, by omega⟩] =
      ![b, rest (Fin.last q)] := by
    funext r; fin_cases r
    · simp [e]
    · have h1 : ¬ (q + 1 + 1 = 0) := by omega
      have h2 : ¬ (q + 1 + 1 < q + 1) := by omega
      have h3 : ¬ (q + 1 + 1 = q + 1) := by omega
      simp [e, h1, h2, h3]
  have hR1 : (fun k : Fin (q + 1) => e ((a, b), rest) (σ ⟨k.val, by omega⟩)) =
      Fin.cons b (fun r : Fin q => rest r.castSucc) := by
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
    · simp [σ, e]
    · have hrlt := r.isLt
      have hne0 : (⟨r.val + 1, by omega⟩ : Fin (q + 1 + 2)) ≠ ⟨0, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      have hneq : (⟨r.val + 1, by omega⟩ : Fin (q + 1 + 2)) ≠ ⟨q + 1, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      simp only [Fin.cons_succ, Fin.val_succ, σ, Equiv.swap_apply_of_ne_of_ne hne0 hneq, e,
        Equiv.coe_fn_mk, Fin.castSucc_mk]
      have h1 : ¬ (r.val + 1 = 0) := by omega
      have h2 : r.val + 1 < q + 1 := by omega
      rw [dif_neg h1, dif_pos h2]
      exact congrArg rest (Fin.ext (by simp))
  have hR2 : ![e ((a, b), rest) (σ ⟨q + 1, by omega⟩), e ((a, b), rest) (σ ⟨q + 1 + 1, by omega⟩)] =
      ![a, rest (Fin.last q)] := by
    funext r; fin_cases r
    · simp [σ, e]
    · have hne0 : (⟨q + 1 + 1, by omega⟩ : Fin (q + 1 + 2)) ≠ ⟨0, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      have hneq : (⟨q + 1 + 1, by omega⟩ : Fin (q + 1 + 2)) ≠ ⟨q + 1, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      simp only [Matrix.cons_val_one, σ, Equiv.swap_apply_of_ne_of_ne hne0 hneq, e]
      have h1 : ¬ (q + 1 + 1 = 0) := by omega
      have h2 : ¬ (q + 1 + 1 < q + 1) := by omega
      have h3 : ¬ (q + 1 + 1 = q + 1) := by omega
      simp [h1, h2, h3]
  change (A (fun k => e ((a, b), rest) ⟨k.val, by omega⟩) *
      D ![e ((a, b), rest) ⟨q + 1, by omega⟩, e ((a, b), rest) ⟨q + 1 + 1, by omega⟩]) *
    star (A (fun k => e ((a, b), rest) (σ ⟨k.val, by omega⟩)) *
      D ![e ((a, b), rest) (σ ⟨q + 1, by omega⟩), e ((a, b), rest) (σ ⟨q + 1 + 1, by omega⟩)]) = _
  rw [hL1, hL2, hR1, hR2]
  simp only [star_mul', star_star]
  ring

private lemma fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq => h (Fin.mk.inj heq)

private lemma ip_tProd2_swap2 {q : ℕ} (A : Tensor (q + 2)) (D : Tensor 2) :
    let σ : Perm (Fin (q + 2 + 2)) :=
      Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨q + 3, by omega⟩
    ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ)) = (normSq (c2 A D) : ℂ) := by
  intro σ
  let e : (((Fin 8 × Fin 8) × (Fin 8 × Fin 8)) × (Fin q → Fin 8)) ≃ (Fin (q + 2 + 2) → Fin 8) :=
    { toFun := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, rest⟩ k =>
        if h0 : k.val = 0 then a
        else if h1 : k.val = 1 then b
        else if h2 : k.val < q + 2 then rest ⟨k.val - 2, by omega⟩
        else if h3 : k.val = q + 2 then c
        else d
      invFun := fun idx =>
        (((idx ⟨0, by omega⟩, idx ⟨1, by omega⟩),
          (idx ⟨q + 2, by omega⟩, idx ⟨q + 3, by omega⟩)),
         fun r => idx ⟨r.val + 2, by omega⟩)
      left_inv := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, rest⟩ => by
        refine Prod.ext (Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))) ?_
        funext r
        dsimp only
        have hrlt := r.isLt
        have h0 : ¬ ((⟨r.val + 2, by omega⟩ : Fin (q + 2 + 2)).val = 0) := by dsimp; omega
        have h1 : ¬ ((⟨r.val + 2, by omega⟩ : Fin (q + 2 + 2)).val = 1) := by dsimp; omega
        have h2 : (⟨r.val + 2, by omega⟩ : Fin (q + 2 + 2)).val < q + 2 := by dsimp; omega
        rw [dif_neg h0, dif_neg h1, dif_pos h2]
        exact congrArg rest (Fin.ext (by dsimp; omega))
      right_inv := fun idx => by
        funext k
        dsimp only
        have hklt := k.isLt
        by_cases h0 : k.val = 0
        · rw [dif_pos h0]; exact congrArg idx (Fin.ext h0.symm)
        · rw [dif_neg h0]
          by_cases h1 : k.val = 1
          · rw [dif_pos h1]; exact congrArg idx (Fin.ext h1.symm)
          · rw [dif_neg h1]
            by_cases h2 : k.val < q + 2
            · rw [dif_pos h2]; exact congrArg idx (Fin.ext (by dsimp; omega))
            · rw [dif_neg h2]
              by_cases h3 : k.val = q + 2
              · rw [dif_pos h3]; exact congrArg idx (Fin.ext h3.symm)
              · rw [dif_neg h3]; exact congrArg idx (Fin.ext (by dsimp; omega)) }
  rw [← ip_self]
  unfold ip
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun rest _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold c2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold tProd2
  have hL1 : (fun k : Fin (q + 2) => e (((a, b), (c, d)), rest) ⟨k.val, by omega⟩) =
      Fin.cons a (Fin.cons b rest) := by
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp [e]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨r, rfl⟩
      · simp [e]
      · simp only [Fin.cons_succ, Fin.val_succ, e, Equiv.coe_fn_mk]
        have hrlt := r.isLt
        have h0 : ¬ ((⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val = 0) := by dsimp; omega
        have h1 : ¬ ((⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val = 1) := by dsimp; omega
        have h2 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val < q + 2 := by dsimp; omega
        rw [dif_neg h0, dif_neg h1, dif_pos h2]
        exact congrArg rest (Fin.ext (by dsimp; omega))
  have hL2 : ![e (((a, b), (c, d)), rest) ⟨q + 2, by omega⟩,
               e (((a, b), (c, d)), rest) ⟨q + 2 + 1, by omega⟩] = ![c, d] := by
    funext r; fin_cases r
    · simp [e]
    · change e (((a, b), (c, d)), rest) ⟨q + 2 + 1, by omega⟩ = d
      simp only [e, Equiv.coe_fn_mk]
      have h0 : ¬ (q + 2 + 1 = 0) := by omega
      have h1 : ¬ (q + 2 + 1 = 1) := by omega
      have h2 : ¬ (q + 2 + 1 < q + 2) := by omega
      have h3 : ¬ (q + 2 + 1 = q + 2) := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3]
  have hσ0 : σ ⟨0, by omega⟩ = ⟨q + 2, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    have h1 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    have h2 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
  have hσ1 : σ ⟨1, by omega⟩ = ⟨q + 3, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have h1 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    have h2 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hσp : σ ⟨q + 2, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    have h1 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    have h2 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
  have hσp1 : σ ⟨q + 2 + 1, by omega⟩ = ⟨1, by omega⟩ := by
    have heq : (⟨q + 2 + 1, by omega⟩ : Fin (q + 2 + 2)) = ⟨q + 3, by omega⟩ := by ext; simp
    rw [heq]
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have h1 : (⟨1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    have h2 : (⟨1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hR1 : (fun k : Fin (q + 2) => e (((a, b), (c, d)), rest) (σ ⟨k.val, by omega⟩)) =
      Fin.cons c (Fin.cons d rest) := by
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp only [Fin.cons_zero, Fin.val_zero, hσ0, e, Equiv.coe_fn_mk]
      have h0 : ¬ (q + 2 = 0) := by omega
      have h1 : ¬ (q + 2 = 1) := by omega
      have h2 : ¬ (q + 2 < q + 2) := by omega
      simp [h0, h1, h2]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨r, rfl⟩
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, Nat.zero_add, hσ1, e, Equiv.coe_fn_mk]
        have h0 : ¬ ((⟨q + 3, by omega⟩ : Fin (q + 2 + 2)).val = 0) := by dsimp; omega
        have h1 : ¬ ((⟨q + 3, by omega⟩ : Fin (q + 2 + 2)).val = 1) := by dsimp; omega
        have h2 : ¬ ((⟨q + 3, by omega⟩ : Fin (q + 2 + 2)).val < q + 2) := by dsimp; omega
        have h3 : ¬ ((⟨q + 3, by omega⟩ : Fin (q + 2 + 2)).val = q + 2) := by dsimp; omega
        rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3]
      · have hrlt := r.isLt
        simp only [Fin.cons_succ, Fin.val_succ, σ, Equiv.Perm.mul_apply]
        have hne1 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        have hne3 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        have hne0 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        have hne2 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne3, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
        simp only [e, Equiv.coe_fn_mk]
        have h0 : ¬ ((⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val = 0) := by dsimp; omega
        have h1 : ¬ ((⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val = 1) := by dsimp; omega
        have h2 : (⟨r.val + 1 + 1, by omega⟩ : Fin (q + 2 + 2)).val < q + 2 := by dsimp; omega
        rw [dif_neg h0, dif_neg h1, dif_pos h2]
        exact congrArg rest (Fin.ext (by dsimp; omega))
  have hR2 : ![e (((a, b), (c, d)), rest) (σ ⟨q + 2, by omega⟩),
               e (((a, b), (c, d)), rest) (σ ⟨q + 2 + 1, by omega⟩)] = ![a, b] := by
    funext r; fin_cases r
    · simp [hσp, e]
    · simp [hσp1, e]
  change (A (fun k => e (((a, b), (c, d)), rest) ⟨k.val, by omega⟩) *
      D ![e (((a, b), (c, d)), rest) ⟨q + 2, by omega⟩,
          e (((a, b), (c, d)), rest) ⟨q + 2 + 1, by omega⟩]) *
    star (A (fun k => e (((a, b), (c, d)), rest) (σ ⟨k.val, by omega⟩)) *
      D ![e (((a, b), (c, d)), rest) (σ ⟨q + 2, by omega⟩),
          e (((a, b), (c, d)), rest) (σ ⟨q + 2 + 1, by omega⟩)]) = _
  rw [hL1, hL2, hR1, hR2]
  simp only [star_mul', star_star]
  ring

/-- Two permutations with the same pair `(σ p, σ (p+1))` act identically on `tProd2 A D`
when `A` is symmetric. -/
private lemma tProd2_comp_eq_of_pair {p : ℕ} {A : Tensor p} (hA : IsSym A) (D : Tensor 2)
    (σ₁ σ₂ : Perm (Fin (p + 2)))
    (h0 : σ₁ ⟨p, by omega⟩ = σ₂ ⟨p, by omega⟩)
    (h1 : σ₁ ⟨p + 1, by omega⟩ = σ₂ ⟨p + 1, by omega⟩) :
    (fun idx => tProd2 A D (idx ∘ σ₁)) = (fun idx => tProd2 A D (idx ∘ σ₂)) := by
  let τ : Perm (Fin (p + 2)) := σ₂.symm * σ₁
  have hτp : τ ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
    simp [τ, h0]
  have hτp1 : τ ⟨p + 1, by omega⟩ = ⟨p + 1, by omega⟩ := by
    simp [τ, h1]
  have hlt : ∀ k : Fin p, (τ ⟨k.val, by omega⟩).val < p := by
    intro k
    have hklt := k.isLt
    by_contra hge
    have hτlt := (τ ⟨k.val, by omega⟩).isLt
    have hor : τ ⟨k.val, by omega⟩ = ⟨p, by omega⟩ ∨ τ ⟨k.val, by omega⟩ = ⟨p + 1, by omega⟩ := by
      rcases (by omega : (τ ⟨k.val, by omega⟩).val = p ∨ (τ ⟨k.val, by omega⟩).val = p + 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hor with heq | heq
    · have := Fin.mk.inj (τ.injective (heq.trans hτp.symm)); omega
    · have := Fin.mk.inj (τ.injective (heq.trans hτp1.symm)); omega
  have hlt_inv : ∀ k : Fin p, (τ.symm ⟨k.val, by omega⟩).val < p := by
    intro k
    have hklt := k.isLt
    by_contra hge
    have hτlt := (τ.symm ⟨k.val, by omega⟩).isLt
    have hor : τ.symm ⟨k.val, by omega⟩ = ⟨p, by omega⟩ ∨ τ.symm ⟨k.val, by omega⟩ = ⟨p + 1, by omega⟩ := by
      rcases (by omega : (τ.symm ⟨k.val, by omega⟩).val = p ∨ (τ.symm ⟨k.val, by omega⟩).val = p + 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hor with heq | heq
    · have := congrArg τ heq; rw [τ.apply_symm_apply, hτp] at this
      have := Fin.mk.inj this; omega
    · have := congrArg τ heq; rw [τ.apply_symm_apply, hτp1] at this
      have := Fin.mk.inj this; omega
  let ρ : Perm (Fin p) :=
    { toFun := fun k => ⟨(τ ⟨k.val, by omega⟩).val, hlt k⟩
      invFun := fun k => ⟨(τ.symm ⟨k.val, by omega⟩).val, hlt_inv k⟩
      left_inv := fun k => by ext; simp
      right_inv := fun k => by ext; simp }
  funext idx
  unfold tProd2
  have hcomp : (fun k : Fin p => idx (σ₁ ⟨k.val, by omega⟩)) =
      (fun k : Fin p => idx (σ₂ ⟨k.val, by omega⟩)) ∘ ρ := by
    funext k
    change idx (σ₁ ⟨k.val, by omega⟩) = idx (σ₂ (τ ⟨k.val, by omega⟩))
    simp [τ]
  simp only [Function.comp_apply, h0, h1]
  rw [hcomp, hA ρ]

/-- Every permutation `σ` with `(σ p, σ (p+1)) = (u, v)` has the same `ip` with `tProd2 A D`
depending only on whether `u < p` and `v < p`. -/
private lemma ip_tProd2_perm_classify {q : ℕ} {A : Tensor (q + 2)} (hA : IsSym A)
    {D : Tensor 2} (hD : IsSym D) (σ : Perm (Fin (q + 2 + 2))) :
    ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ)) =
      if (σ ⟨q + 2, by omega⟩).val < q + 2 ∧ (σ ⟨q + 3, by omega⟩).val < q + 2 then
        (normSq (c2 A D) : ℂ)
      else if (σ ⟨q + 2, by omega⟩).val < q + 2 ∨ (σ ⟨q + 3, by omega⟩).val < q + 2 then
        (normSq (c1 A D) : ℂ)
      else
        (normSq A : ℂ) * (normSq D : ℂ) := by
  set u := σ ⟨q + 2, by omega⟩
  set v := σ ⟨q + 3, by omega⟩
  have huv : u ≠ v := fun h => by
    have := Fin.mk.inj (σ.injective h); omega
  have hq3_eq : (⟨q + 2 + 1, by omega⟩ : Fin (q + 2 + 2)) = ⟨q + 3, by omega⟩ := by ext; simp
  have hDswap : ∀ τ : Perm (Fin (q + 2 + 2)),
      (fun idx : Fin (q + 2 + 2) → Fin 8 =>
        tProd2 A D (idx ∘ ⇑(τ * Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩))) =
      (fun idx => tProd2 A D (idx ∘ ⇑τ)) := by
    intro τ; funext idx; simp only [Function.comp_apply, tProd2]
    congr 1
    · congr 1; funext k
      have hklt := k.isLt
      have h1 : (⟨k.val, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      have h2 : (⟨k.val, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have hs := hD (Equiv.swap 0 1) ![idx (τ ⟨q + 2, by omega⟩), idx (τ ⟨q + 3, by omega⟩)]
      have heq : (![idx (τ ⟨q + 2, by omega⟩), idx (τ ⟨q + 3, by omega⟩)] ∘ Equiv.swap 0 1) =
          ![idx (τ ⟨q + 3, by omega⟩), idx (τ ⟨q + 2, by omega⟩)] := by
        funext r; fin_cases r <;> rfl
      rw [heq] at hs
      have harg : ![idx ((τ * Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩) ⟨q + 2, by omega⟩),
                    idx ((τ * Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩) ⟨q + 2 + 1, by omega⟩)] =
          ![idx (τ ⟨q + 3, by omega⟩), idx (τ ⟨q + 2, by omega⟩)] := by
        funext r; fin_cases r
        · simp [Equiv.Perm.mul_apply]
        · simp [hq3_eq, Equiv.Perm.mul_apply]
      have harg2 : ![idx (τ ⟨q + 2, by omega⟩), idx (τ ⟨q + 2 + 1, by omega⟩)] =
          ![idx (τ ⟨q + 2, by omega⟩), idx (τ ⟨q + 3, by omega⟩)] := by
        funext r; fin_cases r <;> simp [hq3_eq]
      rw [harg, harg2]
      exact hs
  have hconj_gen : ∀ (σ' π : Perm (Fin (q + 2 + 2))),
      π ⟨q + 2, by omega⟩ = ⟨q + 2, by omega⟩ →
      π ⟨q + 3, by omega⟩ = ⟨q + 3, by omega⟩ →
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑(π * σ'))) =
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑σ')) := by
    intro σ' π hπ1 hπ2
    have hfix : (fun idx => tProd2 A D (idx ∘ ⇑π.symm)) = tProd2 A D := by
      have h1 : π.symm ⟨q + 2, by omega⟩ = (1 : Perm (Fin (q + 2 + 2))) ⟨q + 2, by omega⟩ := by
        apply π.injective; rw [π.apply_symm_apply]; exact hπ1.symm
      have h2 : π.symm ⟨q + 2 + 1, by omega⟩ = (1 : Perm (Fin (q + 2 + 2))) ⟨q + 2 + 1, by omega⟩ := by
        rw [hq3_eq]; apply π.injective; rw [π.apply_symm_apply]; exact hπ2.symm
      exact tProd2_comp_eq_of_pair hA D π.symm 1 h1 h2
    calc ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑(π * σ')))
        = ip (tProd2 A D) (fun idx => (fun j => tProd2 A D (j ∘ ⇑σ')) (idx ∘ ⇑π)) := rfl
      _ = ip (fun idx => tProd2 A D (idx ∘ ⇑π.symm)) (fun j => tProd2 A D (j ∘ ⇑σ')) :=
          ip_perm_right π (tProd2 A D) (fun j => tProd2 A D (j ∘ ⇑σ'))
      _ = ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑σ')) := by rw [hfix]
  have hswap_both : ∀ σ' : Perm (Fin (q + 2 + 2)),
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑(Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ * σ'))) =
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑σ')) := by
    intro σ'
    let s : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨q + 2, by omega⟩ ⟨q + 3, by omega⟩
    have hs2 : (fun idx => tProd2 A D (idx ∘ ⇑s.symm)) = tProd2 A D := by
      have : s.symm = 1 * s := by simp [s]
      rw [this]; exact hDswap 1
    calc ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑(s * σ')))
        = ip (tProd2 A D) (fun idx => (fun j => tProd2 A D (j ∘ ⇑σ')) (idx ∘ ⇑s)) := rfl
      _ = ip (fun idx => tProd2 A D (idx ∘ ⇑s.symm)) (fun j => tProd2 A D (j ∘ ⇑σ')) :=
          ip_perm_right s (tProd2 A D) (fun j => tProd2 A D (j ∘ ⇑σ'))
      _ = ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ ⇑σ')) := by rw [hs2]
  have hpair_ip : ∀ σ₁ σ₂ : Perm (Fin (q + 2 + 2)),
      σ₁ ⟨q + 2, by omega⟩ = σ₂ ⟨q + 2, by omega⟩ →
      σ₁ ⟨q + 2 + 1, by omega⟩ = σ₂ ⟨q + 2 + 1, by omega⟩ →
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ₁)) =
      ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ₂)) := by
    intro σ₁ σ₂ h0 h1
    rw [tProd2_comp_eq_of_pair hA D σ₁ σ₂ h0 h1]
  split_ifs with hboth hone
  · let u0 : Fin (q + 2 + 2) := ⟨0, by omega⟩
    let u1 : Fin (q + 2 + 2) := ⟨1, by omega⟩
    let π₁ : Perm (Fin (q + 2 + 2)) := Equiv.swap u u0
    let v' : Fin (q + 2 + 2) := π₁ v
    have hv'0 : v' ≠ u0 := by
      intro h; exact huv (π₁.injective (h.trans (Equiv.swap_apply_left u u0).symm)).symm
    have hv'lt : v'.val < q + 2 := by
      dsimp only [v', π₁]
      by_cases hvu : v = u0
      · rw [hvu, Equiv.swap_apply_right]; exact hboth.1
      · rw [Equiv.swap_apply_of_ne_of_ne huv.symm hvu]; exact hboth.2
    let π₂ : Perm (Fin (q + 2 + 2)) := Equiv.swap v' u1
    let π : Perm (Fin (q + 2 + 2)) := π₂ * π₁
    have hπp : π ⟨q + 2, by omega⟩ = ⟨q + 2, by omega⟩ := by
      have ha : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ u := fun h => by
        have : q + 2 = u.val := congrArg Fin.val h; omega
      have hb : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ u0 := fun h => by have := Fin.mk.inj h; omega
      have hc : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ v' := fun h => by
        have : q + 2 = v'.val := congrArg Fin.val h; omega
      have hd : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ u1 := fun h => by have := Fin.mk.inj h; omega
      simp [π, π₁, π₂, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]
    have hπp1 : π ⟨q + 3, by omega⟩ = ⟨q + 3, by omega⟩ := by
      have ha : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ u := fun h => by
        have : q + 3 = u.val := congrArg Fin.val h; omega
      have hb : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ u0 := fun h => by have := Fin.mk.inj h; omega
      have hc : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ v' := fun h => by
        have : q + 3 = v'.val := congrArg Fin.val h; omega
      have hd : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ u1 := fun h => by have := Fin.mk.inj h; omega
      simp [π, π₁, π₂, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]
    rw [← hconj_gen σ π hπp hπp1]
    let σ₀ : Perm (Fin (q + 2 + 2)) :=
      Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨q + 3, by omega⟩
    have h0 : (π * σ) ⟨q + 2, by omega⟩ = σ₀ ⟨q + 2, by omega⟩ := by
      have h10 : u0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
      have hp1 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      have hp3 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      simp only [Equiv.Perm.mul_apply, π, π₁, π₂, σ₀, u, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hv'0.symm h10,
        Equiv.swap_apply_of_ne_of_ne hp1 hp3, Equiv.swap_apply_right, u0]
    have h1 : (π * σ) ⟨q + 2 + 1, by omega⟩ = σ₀ ⟨q + 2 + 1, by omega⟩ := by
      rw [hq3_eq]
      have h10 : (⟨1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      have h12 : (⟨1, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      simp only [Equiv.Perm.mul_apply, π, π₂, σ₀]
      change Equiv.swap v' u1 v' = Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩ (Equiv.swap ⟨1, by omega⟩ ⟨q + 3, by omega⟩ ⟨q + 3, by omega⟩)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12]
    rw [hpair_ip (π * σ) σ₀ h0 h1]
    exact ip_tProd2_swap2 A D
  · rcases hone with hu | hv
    · have hvge : ¬ v.val < q + 2 := fun h => hboth ⟨hu, h⟩
      have hvlt := v.isLt
      have hv_cases : v = ⟨q + 2, by omega⟩ ∨ v = ⟨q + 3, by omega⟩ := by
        rcases (by omega : v.val = q + 2 ∨ v.val = q + 3) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      let π : Perm (Fin (q + 2 + 2)) := Equiv.swap u ⟨0, by omega⟩
      have hπp : π ⟨q + 2, by omega⟩ = ⟨q + 2, by omega⟩ := by
        have h1 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ u := fun h => by
          have : q + 2 = u.val := congrArg Fin.val h; omega
        have h2 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hπp1 : π ⟨q + 3, by omega⟩ = ⟨q + 3, by omega⟩ := by
        have h1 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ u := fun h => by
          have : q + 3 = u.val := congrArg Fin.val h; omega
        have h2 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      rw [← hconj_gen σ π hπp hπp1]
      rcases hv_cases with hv2 | hv3
      · rw [← hswap_both (π * σ)]
        let σ₁ : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩
        have h0 : (Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ * (π * σ)) ⟨q + 2, by omega⟩ =
            σ₁ ⟨q + 2, by omega⟩ := by
          have h02 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h03 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, π, σ₁, u, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_right]
        have h1 : (Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ * (π * σ)) ⟨q + 2 + 1, by omega⟩ =
            σ₁ ⟨q + 2 + 1, by omega⟩ := by
          rw [hq3_eq]
          have h30 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h32 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, σ₁]
          change Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ (π v) = _
          rw [hv2, hπp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h30 h32]
        rw [hpair_ip _ σ₁ h0 h1]
        exact ip_tProd2_swap1 hA hD
      · let σ₁ : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩
        have h0 : (π * σ) ⟨q + 2, by omega⟩ = σ₁ ⟨q + 2, by omega⟩ := by
          simp only [Equiv.Perm.mul_apply, π, σ₁, u, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have h1 : (π * σ) ⟨q + 2 + 1, by omega⟩ = σ₁ ⟨q + 2 + 1, by omega⟩ := by
          rw [hq3_eq]
          have h30 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h32 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, σ₁]
          change π v = _
          rw [hv3, hπp1, Equiv.swap_apply_of_ne_of_ne h30 h32]
        rw [hpair_ip _ σ₁ h0 h1]
        exact ip_tProd2_swap1 hA hD
    · have huge : ¬ u.val < q + 2 := fun h => hboth ⟨h, hv⟩
      have hult := u.isLt
      have hu_cases : u = ⟨q + 2, by omega⟩ ∨ u = ⟨q + 3, by omega⟩ := by
        rcases (by omega : u.val = q + 2 ∨ u.val = q + 3) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      let σ' : Perm (Fin (q + 2 + 2)) := σ * Equiv.swap ⟨q + 2, by omega⟩ ⟨q + 3, by omega⟩
      have hσ' : ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ)) =
          ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ')) := by
        rw [(hDswap σ).symm]
      rw [hσ']
      let π : Perm (Fin (q + 2 + 2)) := Equiv.swap v ⟨0, by omega⟩
      have hπp : π ⟨q + 2, by omega⟩ = ⟨q + 2, by omega⟩ := by
        have h1 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ v := fun h => by
          have : q + 2 = v.val := congrArg Fin.val h; omega
        have h2 : (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hπp1 : π ⟨q + 3, by omega⟩ = ⟨q + 3, by omega⟩ := by
        have h1 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ v := fun h => by
          have : q + 3 = v.val := congrArg Fin.val h; omega
        have h2 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      rw [← hconj_gen σ' π hπp hπp1]
      rcases hu_cases with hu2 | hu3
      · rw [← hswap_both (π * σ')]
        let σ₁ : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩
        have h0 : (Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ * (π * σ')) ⟨q + 2, by omega⟩ =
            σ₁ ⟨q + 2, by omega⟩ := by
          have h02 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h03 : (⟨0, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 3, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, σ', π, σ₁, Equiv.swap_apply_left]
          change Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ (Equiv.swap v ⟨0, by omega⟩ v) = _
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_right]
        have h1 : (Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ * (π * σ')) ⟨q + 2 + 1, by omega⟩ =
            σ₁ ⟨q + 2 + 1, by omega⟩ := by
          rw [hq3_eq]
          have h30 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h32 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, σ', σ₁, Equiv.swap_apply_right]
          change Equiv.swap (⟨q + 2, by omega⟩ : Fin (q + 2 + 2)) ⟨q + 3, by omega⟩ (π u) = _
          rw [hu2, hπp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h30 h32]
        rw [hpair_ip _ σ₁ h0 h1]
        exact ip_tProd2_swap1 hA hD
      · let σ₁ : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨q + 2, by omega⟩
        have h0 : (π * σ') ⟨q + 2, by omega⟩ = σ₁ ⟨q + 2, by omega⟩ := by
          simp only [Equiv.Perm.mul_apply, σ', π, σ₁, Equiv.swap_apply_left]
          change Equiv.swap v ⟨0, by omega⟩ v = _
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        have h1 : (π * σ') ⟨q + 2 + 1, by omega⟩ = σ₁ ⟨q + 2 + 1, by omega⟩ := by
          rw [hq3_eq]
          have h30 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          have h32 : (⟨q + 3, by omega⟩ : Fin (q + 2 + 2)) ≠ ⟨q + 2, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
          simp only [Equiv.Perm.mul_apply, σ', σ₁, Equiv.swap_apply_right]
          change π u = _
          rw [hu3, hπp1, Equiv.swap_apply_of_ne_of_ne h30 h32]
        rw [hpair_ip _ σ₁ h0 h1]
        exact ip_tProd2_swap1 hA hD
  · have hult := u.isLt
    have hvlt := v.isLt
    have hor : (u = ⟨q + 2, by omega⟩ ∧ v = ⟨q + 3, by omega⟩) ∨
        (u = ⟨q + 3, by omega⟩ ∧ v = ⟨q + 2, by omega⟩) := by
      have hu1 : u.val = q + 2 ∨ u.val = q + 3 := by
        push Not at hone; omega
      have hv1 : v.val = q + 2 ∨ v.val = q + 3 := by
        push Not at hone; omega
      rcases hu1 with hu1 | hu1 <;> rcases hv1 with hv1 | hv1
      · exact absurd (Fin.ext (hu1.trans hv1.symm)) huv
      · exact Or.inl ⟨Fin.ext hu1, Fin.ext hv1⟩
      · exact Or.inr ⟨Fin.ext hu1, Fin.ext hv1⟩
      · exact absurd (Fin.ext (hu1.trans hv1.symm)) huv
    rcases hor with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
    · have hv3' : σ ⟨q + 2 + 1, by omega⟩ = (1 : Perm (Fin (q + 2 + 2))) ⟨q + 2 + 1, by omega⟩ := by
        rw [hq3_eq]; exact hv3
      rw [hpair_ip σ 1 hu2 hv3']
      exact ip_tProd2_self A D
    · let s : Perm (Fin (q + 2 + 2)) := Equiv.swap ⟨q + 2, by omega⟩ ⟨q + 3, by omega⟩
      have h0 : σ ⟨q + 2, by omega⟩ = s ⟨q + 2, by omega⟩ := by
        change u = _; rw [hu3]; simp [s]
      have h1 : σ ⟨q + 2 + 1, by omega⟩ = s ⟨q + 2 + 1, by omega⟩ := by
        rw [hq3_eq]; change v = _; rw [hv2]; simp [s]
      rw [hpair_ip σ s h0 h1]
      have hs : (fun idx => tProd2 A D (idx ∘ ⇑s)) = tProd2 A D := by
        have h1 := hDswap 1
        rw [one_mul] at h1
        exact h1
      rw [hs]
      exact ip_tProd2_self A D

/-- The Bent Schur cut identity for `(q + 2, 2)`:
`((q + 4) * (q + 3) / 2) * ‖P_{q+4}(A ⊗ D)‖² = ‖A‖² ‖D‖² + 2(q+2) ‖c₁(A, D)‖² + ((q+2)(q+1)/2) ‖c₂(A, D)‖²`. -/
lemma bent_schur_2 {q : ℕ} {A : Tensor (q + 2)} (hA : IsSym A)
    {D : Tensor 2} (hD : IsSym D) :
    (((q + 4) * (q + 3) : ℝ) / 2) * normSq (symP (tProd2 A D)) =
      normSq A * normSq D +
      2 * ((q + 2 : ℕ) : ℝ) * normSq (c1 A D) +
      (((q + 2) * (q + 1) : ℝ) / 2) * normSq (c2 A D) := by
  have h1 : (normSq (symP (tProd2 A D)) : ℂ) =
      ((Nat.factorial (q + 4) : ℝ) : ℂ)⁻¹ *
      ∑ σ : Perm (Fin (q + 2 + 2)), ip (tProd2 A D) (fun idx => tProd2 A D (idx ∘ σ)) := by
    rw [normSq_symP_eq_ip]
    unfold ip symP
    have hfac : star (((Nat.factorial (q + 2 + 2) : ℝ) : ℂ)⁻¹) =
        ((Nat.factorial (q + 4) : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    calc ∑ i : Fin (q + 2 + 2) → Fin 8,
            tProd2 A D i * star (((Nat.factorial (q + 2 + 2) : ℝ) : ℂ)⁻¹ *
              ∑ σ : Perm (Fin (q + 2 + 2)), tProd2 A D (i ∘ σ))
        = ∑ i : Fin (q + 2 + 2) → Fin 8, ∑ σ : Perm (Fin (q + 2 + 2)),
            ((Nat.factorial (q + 4) : ℝ) : ℂ)⁻¹ * (tProd2 A D i * star (tProd2 A D (i ∘ σ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul', hfac, star_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ σ : Perm (Fin (q + 2 + 2)), ∑ i : Fin (q + 2 + 2) → Fin 8,
            ((Nat.factorial (q + 4) : ℝ) : ℂ)⁻¹ * (tProd2 A D i * star (tProd2 A D (i ∘ σ))) :=
          Finset.sum_comm
      _ = ((Nat.factorial (q + 4) : ℝ) : ℂ)⁻¹ *
            ∑ σ : Perm (Fin (q + 2 + 2)), ∑ i : Fin (q + 2 + 2) → Fin 8,
              tProd2 A D i * star (tProd2 A D (i ∘ σ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  simp_rw [ip_tProd2_perm_classify hA hD] at h1
  let p := q + 2
  let P2 : Finset (Perm (Fin (p + 2))) := Finset.univ.filter fun σ =>
    (σ ⟨p, by omega⟩).val < p ∧ (σ ⟨p + 1, by omega⟩).val < p
  let P1 : Finset (Perm (Fin (p + 2))) := Finset.univ.filter fun σ =>
    ¬ ((σ ⟨p, by omega⟩).val < p ∧ (σ ⟨p + 1, by omega⟩).val < p) ∧
    ((σ ⟨p, by omega⟩).val < p ∨ (σ ⟨p + 1, by omega⟩).val < p)
  let P0 : Finset (Perm (Fin (p + 2))) := Finset.univ.filter fun σ =>
    ¬ ((σ ⟨p, by omega⟩).val < p ∨ (σ ⟨p + 1, by omega⟩).val < p)
  -- For any fixed distinct (u, v), exact fiber cardinality is p!
  have hfiber : ∀ u v : Fin (p + 2), u ≠ v →
      (Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
        σ ⟨p, by omega⟩ = u ∧ σ ⟨p + 1, by omega⟩ = v).card = Nat.factorial p := by
    intro u v huv
    -- Map to `Perm (Fin p)` using an explicit permutation `σ0` sending `p ↦ u, p+1 ↦ v`
    have hex : ∃ σ0 : Perm (Fin (p + 2)), σ0 ⟨p, by omega⟩ = u ∧ σ0 ⟨p + 1, by omega⟩ = v := by
      let π1 : Perm (Fin (p + 2)) := Equiv.swap ⟨p, by omega⟩ u
      let v' : Fin (p + 2) := π1.symm v
      have hv' : v' ≠ ⟨p, by omega⟩ := fun h => by
        have := congrArg π1 h; rw [π1.apply_symm_apply] at this
        exact huv (by simpa [π1] using this.symm)
      let π2 : Perm (Fin (p + 2)) := Equiv.swap ⟨p + 1, by omega⟩ v'
      refine ⟨π1 * π2, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, π2]
        have hpne : (⟨p, by omega⟩ : Fin (p + 2)) ≠ ⟨p + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hpne hv'.symm]
        simp [π1]
      · simp [π1, π2, v']
    obtain ⟨σ0, hσ0u, hσ0v⟩ := hex
    have hcard : (Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
          σ ⟨p, by omega⟩ = u ∧ σ ⟨p + 1, by omega⟩ = v).card =
        (Finset.univ.filter fun τ : Perm (Fin (p + 2)) =>
          τ ⟨p, by omega⟩ = ⟨p, by omega⟩ ∧ τ ⟨p + 1, by omega⟩ = ⟨p + 1, by omega⟩).card := by
      refine Finset.card_bij (fun σ _ => σ0.symm * σ) ?_ ?_ ?_
      · intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [h1, ← hσ0u]
        · simp [h2, ← hσ0v]
      · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
      · intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨h1, h2⟩
        refine ⟨σ0 * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, hσ0u], by simp [h2, hσ0v]⟩, ?_⟩
        ext x; simp
    rw [hcard]
    have hcard_p : (Finset.univ.filter fun τ : Perm (Fin (p + 2)) =>
          τ ⟨p, by omega⟩ = ⟨p, by omega⟩ ∧ τ ⟨p + 1, by omega⟩ = ⟨p + 1, by omega⟩).card =
        (Finset.univ : Finset (Perm (Fin p))).card := by
      refine Finset.card_bij
        (fun (τ : Perm (Fin (p + 2))) hτ =>
          have hfix := (Finset.mem_filter.mp hτ).2
          have hlt : ∀ k : Fin p, (τ ⟨k.val, by omega⟩).val < p := fun k => by
            have hklt := k.isLt
            by_contra hge
            have hτlt := (τ ⟨k.val, by omega⟩).isLt
            rcases (by omega : (τ ⟨k.val, by omega⟩).val = p ∨ (τ ⟨k.val, by omega⟩).val = p + 1) with h | h
            · have := Fin.mk.inj (τ.injective ((Fin.ext h).trans hfix.1.symm)); omega
            · have := Fin.mk.inj (τ.injective ((Fin.ext h).trans hfix.2.symm)); omega
          have hlt' : ∀ k : Fin p, (τ.symm ⟨k.val, by omega⟩).val < p := fun k => by
            have hklt := k.isLt
            by_contra hge
            have hτlt := (τ.symm ⟨k.val, by omega⟩).isLt
            rcases (by omega : (τ.symm ⟨k.val, by omega⟩).val = p ∨ (τ.symm ⟨k.val, by omega⟩).val = p + 1) with h | h
            · have h' := congrArg τ (Fin.ext h : τ.symm ⟨k.val, by omega⟩ = ⟨p, by omega⟩)
              rw [τ.apply_symm_apply, hfix.1] at h'
              have := Fin.mk.inj h'; omega
            · have h' := congrArg τ (Fin.ext h : τ.symm ⟨k.val, by omega⟩ = ⟨p + 1, by omega⟩)
              rw [τ.apply_symm_apply, hfix.2] at h'
              have := Fin.mk.inj h'; omega
          ({ toFun := fun k => ⟨(τ ⟨k.val, by omega⟩).val, hlt k⟩
             invFun := fun k => ⟨(τ.symm ⟨k.val, by omega⟩).val, hlt' k⟩
             left_inv := fun k => by ext; simp
             right_inv := fun k => by ext; simp } : Perm (Fin p)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro τ₁ hτ₁ τ₂ hτ₂ h
        have h1 := (Finset.mem_filter.mp hτ₁).2
        have h2 := (Finset.mem_filter.mp hτ₂).2
        ext x
        have hxlt := x.isLt
        by_cases hx : x.val < p
        · exact congrArg (fun ρ : Perm (Fin p) => (ρ ⟨x.val, hx⟩).val) h
        · rcases (by omega : x.val = p ∨ x.val = p + 1) with hxp | hxp
          · have : x = ⟨p, by omega⟩ := Fin.ext hxp; rw [this, h1.1, h2.1]
          · have : x = ⟨p + 1, by omega⟩ := Fin.ext hxp; rw [this, h1.2, h2.2]
      · intro ρ _
        let τ : Perm (Fin (p + 2)) :=
          { toFun := fun x => if hx : x.val < p then ⟨(ρ ⟨x.val, hx⟩).val, by omega⟩ else x
            invFun := fun x => if hx : x.val < p then ⟨(ρ.symm ⟨x.val, hx⟩).val, by omega⟩ else x
            left_inv := fun x => by
              dsimp only
              by_cases hx : x.val < p
              · rw [dif_pos hx]
                have hlt : (⟨(ρ ⟨x.val, hx⟩).val, by omega⟩ : Fin (p + 2)).val < p := (ρ ⟨x.val, hx⟩).isLt
                rw [dif_pos hlt]; ext; simp
              · rw [dif_neg hx, dif_neg hx]
            right_inv := fun x => by
              dsimp only
              by_cases hx : x.val < p
              · rw [dif_pos hx]
                have hlt : (⟨(ρ.symm ⟨x.val, hx⟩).val, by omega⟩ : Fin (p + 2)).val < p := (ρ.symm ⟨x.val, hx⟩).isLt
                rw [dif_pos hlt]; ext; simp
              · rw [dif_neg hx, dif_neg hx] }
        refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ], by simp [τ]⟩, ?_⟩
        ext k; simp [τ]
    rw [hcard_p, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- Count fibers over ordered distinct pairs (u, v) in each class!
  have hcount : ∀ S : Finset (Fin (p + 2) × Fin (p + 2)),
      (∀ uv ∈ S, uv.1 ≠ uv.2) →
      (Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
        (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S).card = S.card * Nat.factorial p := by
    intro S hS
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Perm (Fin (p + 2)) => (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩))
      (t := S) (fun σ hσ => (Finset.mem_filter.mp hσ).2)]
    have heq : ∀ uv ∈ S,
        (∑ σ ∈ (Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
          (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S).filter
          (fun σ => (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) = uv), (1 : ℕ)) = Nat.factorial p := by
      intro uv huv
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hflt : (Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
          (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S).filter
          (fun σ => (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) = uv) =
          Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
            σ ⟨p, by omega⟩ = uv.1 ∧ σ ⟨p + 1, by omega⟩ = uv.2 := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => Prod.ext_iff.mp h.2,
          fun h =>
            have hp : (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) = uv := Prod.ext h.1 h.2
            ⟨hp ▸ huv, hp⟩⟩
      rw [hflt]
      exact hfiber uv.1 uv.2 (hS uv huv)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
  let S2 : Finset (Fin (p + 2) × Fin (p + 2)) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ uv.1.val < p ∧ uv.2.val < p
  let S1 : Finset (Fin (p + 2) × Fin (p + 2)) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧
      ¬ (uv.1.val < p ∧ uv.2.val < p) ∧ (uv.1.val < p ∨ uv.2.val < p)
  let S0 : Finset (Fin (p + 2) × Fin (p + 2)) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ ¬ (uv.1.val < p ∨ uv.2.val < p)
  have hP2_eq : P2 = Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
      (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S2 := by
    ext σ; simp only [P2, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨fun heq => by have := Fin.mk.inj (σ.injective heq); omega, h⟩, fun h => h.2⟩
  have hP1_eq : P1 = Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
      (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S1 := by
    ext σ; simp only [P1, S1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨fun heq => by have := Fin.mk.inj (σ.injective heq); omega, h⟩, fun h => h.2⟩
  have hP0_eq : P0 = Finset.univ.filter fun σ : Perm (Fin (p + 2)) =>
      (σ ⟨p, by omega⟩, σ ⟨p + 1, by omega⟩) ∈ S0 := by
    ext σ; simp only [P0, S0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨fun heq => by have := Fin.mk.inj (σ.injective heq); omega, h⟩, fun h => h.2⟩
  have hS2_card : S2.card = p * (p - 1) := by
    have hbij : S2.card = (Finset.univ.filter fun uv : Fin p × Fin p => uv.1 ≠ uv.2).card := by
      refine Finset.card_bij (fun uv huv =>
        have h := (Finset.mem_filter.mp huv).2
        (⟨uv.1.val, h.2.1⟩, ⟨uv.2.val, h.2.2⟩)) ?_ ?_ ?_
      · intro uv huv; have h := (Finset.mem_filter.mp huv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => h.1 (Fin.ext (Fin.mk.inj heq))⟩
      · intro a _ b _ h; exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h))
          (Fin.ext (congrArg (fun x => x.2.val) h))
      · intro uv huv; have h := (Finset.mem_filter.mp huv).2
        refine ⟨(⟨uv.1.val, by omega⟩, ⟨uv.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => h (Fin.ext (Fin.mk.inj heq)), uv.1.isLt, uv.2.isLt⟩, rfl⟩
    rw [hbij]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p × Fin p)))
      (p := fun uv => uv.1 = uv.2)
    have hdiag : (Finset.univ.filter fun uv : Fin p × Fin p => uv.1 = uv.2).card = p := by
      refine (Finset.card_bij (fun uv _ => uv.1) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro a ha b hb h; exact Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2))
      · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have huniv : (Finset.univ : Finset (Fin p × Fin p)).card = p * p := by simp
    have hneq_eq : (Finset.univ.filter fun uv : Fin p × Fin p => uv.1 ≠ uv.2) =
        (Finset.univ.filter fun uv : Fin p × Fin p => ¬ (uv.1 = uv.2)) := rfl
    have : p * p = p + p * (p - 1) := by
      cases p with
      | zero => simp
      | succ m => simp [Nat.mul_succ]; ring
    rw [hneq_eq]; omega
  have hS0_card : S0.card = 2 := by
    have hset : S0 = {(⟨p, by omega⟩, ⟨p + 1, by omega⟩), (⟨p + 1, by omega⟩, ⟨p, by omega⟩)} := by
      ext ⟨u, v⟩; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · intro ⟨hne, hnot⟩
        push Not at hnot
        have hult := u.isLt; have hvlt := v.isLt
        have hu : u.val = p ∨ u.val = p + 1 := by omega
        have hv : v.val = p ∨ v.val = p + 1 := by omega
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (Fin.ext (hu.trans hv.symm)) hne
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact absurd (Fin.ext (hu.trans hv.symm)) hne
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · refine ⟨fun h => by have := congrArg Fin.val h; omega, by omega⟩
        · refine ⟨fun h => by have := congrArg Fin.val h; omega, by omega⟩
    rw [hset, Finset.card_pair]
    intro h; have := Fin.mk.inj (congrArg Prod.fst h); dsimp at this; omega
  have hS1_card : S1.card = 4 * p := by
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => h0.2 h1.2.2
    have hdisj02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => h0.2 (Or.inl h2.2.1)
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2.1 h2.2
    have hunion : S0 ∪ S1 ∪ S2 = Finset.univ.filter fun uv : Fin (p + 2) × Fin (p + 2) => uv.1 ≠ uv.2 := by
      ext uv; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have htot : (Finset.univ.filter fun uv : Fin (p + 2) × Fin (p + 2) => uv.1 ≠ uv.2).card =
        (p + 2) * (p + 1) := by
      have ht := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (p + 2) × Fin (p + 2)))) (p := fun uv => uv.1 = uv.2)
      have hd : (Finset.univ.filter fun uv : Fin (p + 2) × Fin (p + 2) => uv.1 = uv.2).card = p + 2 := by
        refine (Finset.card_bij (fun uv _ => uv.1) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
        · intro a ha b hb h; exact Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2))
        · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hu : (Finset.univ : Finset (Fin (p + 2) × Fin (p + 2))).card = (p + 2) * (p + 2) := by simp
      have hneq_eq : (Finset.univ.filter fun uv : Fin (p + 2) × Fin (p + 2) => uv.1 ≠ uv.2) =
          (Finset.univ.filter fun uv : Fin (p + 2) × Fin (p + 2) => ¬ (uv.1 = uv.2)) := rfl
      have : (p + 2) * (p + 2) = (p + 2) + (p + 2) * (p + 1) := by ring
      rw [hneq_eq]; omega
    have hsum : (S0 ∪ S1 ∪ S2).card = S0.card + S1.card + S2.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
          Finset.card_union_of_disjoint hdisj01]
    rw [hunion, htot, hS0_card, hS2_card] at hsum
    have hp1 : p - 1 + 1 = p := by omega
    nlinarith
  have hP2_card : P2.card = p * (p - 1) * Nat.factorial p := by
    rw [hP2_eq, hcount S2 (fun _ h => (Finset.mem_filter.mp h).2.1), hS2_card]
  have hP1_card : P1.card = 4 * p * Nat.factorial p := by
    rw [hP1_eq, hcount S1 (fun _ h => (Finset.mem_filter.mp h).2.1), hS1_card]
  have hP0_card : P0.card = 2 * Nat.factorial p := by
    rw [hP0_eq, hcount S0 (fun _ h => (Finset.mem_filter.mp h).2.1), hS0_card]
  have hsum_split :
      (∑ σ : Perm (Fin (q + 2 + 2)),
        if (σ ⟨q + 2, by omega⟩).val < q + 2 ∧ (σ ⟨q + 3, by omega⟩).val < q + 2 then (normSq (c2 A D) : ℂ)
        else if (σ ⟨q + 2, by omega⟩).val < q + 2 ∨ (σ ⟨q + 3, by omega⟩).val < q + 2 then (normSq (c1 A D) : ℂ)
        else (normSq A : ℂ) * (normSq D : ℂ)) =
      (P2.card : ℂ) * (normSq (c2 A D) : ℂ) +
      (P1.card : ℂ) * (normSq (c1 A D) : ℂ) +
      (P0.card : ℂ) * ((normSq A : ℂ) * (normSq D : ℂ)) := by
    have hd01 : Disjoint P0 P1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => h0 h1.2
    have hd02 : Disjoint P0 P2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => h0 (Or.inl h2.1)
    have hd12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2
    have hu : P2 ∪ P1 ∪ P0 = Finset.univ := by
      ext σ; simp only [P2, P1, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02.symm, hd01.symm⟩),
        Finset.sum_union hd12.symm]
    congr 1
    · congr 1
      · calc ∑ σ ∈ P2, _ = ∑ _σ ∈ P2, (normSq (c2 A D) : ℂ) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              have h := (Finset.mem_filter.mp hσ).2
              exact if_pos h
          _ = (P2.card : ℂ) * (normSq (c2 A D) : ℂ) := by simp
      · calc ∑ σ ∈ P1, _ = ∑ _σ ∈ P1, (normSq (c1 A D) : ℂ) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              have h := (Finset.mem_filter.mp hσ).2
              rw [if_neg h.1, if_pos h.2]
          _ = (P1.card : ℂ) * (normSq (c1 A D) : ℂ) := by simp
    · calc ∑ σ ∈ P0, _ = ∑ _σ ∈ P0, ((normSq A : ℂ) * (normSq D : ℂ)) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have h := (Finset.mem_filter.mp hσ).2
            have h1' : ¬ ((σ ⟨q + 2, by omega⟩).val < q + 2 ∧ (σ ⟨q + 3, by omega⟩).val < q + 2) :=
              fun hb => h (Or.inl hb.1)
            rw [if_neg h1', if_neg h]
        _ = (P0.card : ℂ) * ((normSq A : ℂ) * (normSq D : ℂ)) := by simp
  rw [hsum_split, hP2_card, hP1_card, hP0_card] at h1
  have hre := congrArg Complex.re h1
  have hfac_rel : (Nat.factorial (q + 4) : ℝ) = ((q + 4) * (q + 3) : ℝ) * (Nat.factorial p : ℝ) := by
    have h1' : Nat.factorial (q + 4) = (q + 4) * ((q + 3) * Nat.factorial (q + 2)) := by
      rw [show q + 4 = (q + 3) + 1 by omega, Nat.factorial_succ,
          show q + 3 = (q + 2) + 1 by omega, Nat.factorial_succ]
    have h2' : (Nat.factorial (q + 4) : ℝ) = ((q + 4) * ((q + 3) * Nat.factorial (q + 2)) : ℕ) := by
      exact_mod_cast h1'
    rw [h2']; push_cast; ring
  have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq43_ne : ((q + 4) * (q + 3) : ℝ) ≠ 0 := by positivity
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (q + 1 : ℝ) := by
    have : p - 1 = q + 1 := by omega
    rw [this]; push_cast; rfl
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.add_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero] at hre
  have hre' : normSq (symP (tProd2 A D)) =
      (Nat.factorial (q + 4) : ℝ)⁻¹ *
        ((p * (p - 1) * Nat.factorial p : ℕ) * normSq (c2 A D) +
         (4 * p * Nat.factorial p : ℕ) * normSq (c1 A D) +
         (2 * Nat.factorial p : ℕ) * (normSq A * normSq D)) := by
    simpa [Nat.cast_mul] using hre
  rw [hre', hfac_rel]
  push_cast
  rw [hp1_cast]
  have hp_cast : (p : ℝ) = (q : ℝ) + 2 := by push_cast [p]; ring
  rw [hp_cast]
  field_simp [hfp_ne, hq43_ne]
  ring

lemma bent_schur_2_spectator {α : Type*} [Fintype α] {q : ℕ}
    (A : α → Tensor (q + 2)) (hA : ∀ s, IsSym (A s))
    {D : Tensor 2} (hD : IsSym D) :
    (((q + 4) * (q + 3) : ℝ) / 2) * ∑ s : α, normSq (symP (tProd2 (A s) D)) =
      (∑ s : α, normSq (A s)) * normSq D +
      2 * ((q + 2 : ℕ) : ℝ) * ∑ s : α, normSq (c1 (A s) D) +
      (((q + 2) * (q + 1) : ℝ) / 2) * ∑ s : α, normSq (c2 (A s) D) := by
  rw [Finset.mul_sum]
  simp_rw [bent_schur_2 (hA _) hD, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-! ## Section 2: Four-packet operators and `[Q] = X₄` transfer identity -/

abbrev Pkt4 : Type := (Fin 4 → Fin 2 → Fin 8) → ℂ
abbrev Pkt3 : Type := (Fin 3 → Fin 2 → Fin 8) → ℂ

def pktAct (π : Perm (Fin 4)) (Φ : Pkt4) : Pkt4 := fun idx => Φ (idx ∘ ⇑π)

lemma pktAct_one (Φ : Pkt4) : pktAct 1 Φ = Φ := rfl

lemma pktAct_mul (π₁ π₂ : Perm (Fin 4)) (Φ : Pkt4) :
    pktAct (π₁ * π₂) Φ = pktAct π₁ (pktAct π₂ Φ) := rfl

lemma pktAct_add (π : Perm (Fin 4)) (Φ Ψ : Pkt4) :
    pktAct π (Φ + Ψ) = pktAct π Φ + pktAct π Ψ := rfl

lemma pktAct_sub (π : Perm (Fin 4)) (Φ Ψ : Pkt4) :
    pktAct π (Φ - Ψ) = pktAct π Φ - pktAct π Ψ := rfl

lemma pktAct_smul (π : Perm (Fin 4)) (c : ℂ) (Φ : Pkt4) :
    pktAct π (c • Φ) = c • pktAct π Φ := rfl

lemma pktAct_sum {ι : Type*} (s : Finset ι) (π : Perm (Fin 4)) (f : ι → Pkt4) :
    pktAct π (∑ i ∈ s, f i) = ∑ i ∈ s, pktAct π (f i) := by
  funext idx; simp [pktAct]

lemma ip_pktAct (π : Perm (Fin 4)) (Φ Ψ : Pkt4) :
    ip (pktAct π Φ) (pktAct π Ψ) = ip Φ Ψ := by
  let e : (Fin 4 → Fin 2 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
    { toFun := fun idx => idx ∘ ⇑π
      invFun := fun idx => idx ∘ ⇑π.symm
      left_inv := fun idx => by funext p; simp
      right_inv := fun idx => by funext p; simp }
  exact ip_comp_equiv e Φ Ψ

lemma ip_pktAct_right (π : Perm (Fin 4)) (Φ Ψ : Pkt4) :
    ip Φ (pktAct π Ψ) = ip (pktAct π.symm Φ) Ψ := by
  have h1 : pktAct π.symm (pktAct π Ψ) = Ψ := by
    rw [← pktAct_mul]
    have hmul : π.symm * π = 1 := by ext x; simp
    rw [hmul, pktAct_one]
  rw [← ip_pktAct π.symm Φ (pktAct π Ψ), h1]

/-- Average of `⟨π T, Op (π T)⟩` over all `π ∈ S₄`. -/
noncomputable def avg4 (Op : Pkt4 → Pkt4) (T : Pkt4) : ℂ :=
  (24 : ℂ)⁻¹ * ∑ π : Perm (Fin 4), ip (pktAct π T) (Op (pktAct π T))

lemma avg4_add (A B : Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => A Φ + B Φ) T = avg4 A T + avg4 B T := by
  unfold avg4; simp_rw [ip_add_right, Finset.sum_add_distrib, mul_add]

lemma avg4_sub (A B : Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => A Φ - B Φ) T = avg4 A T - avg4 B T := by
  unfold avg4; simp_rw [ip_sub_right, Finset.sum_sub_distrib, mul_sub]

lemma avg4_smul (c : ℂ) (A : Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => c • A Φ) T = star c * avg4 A T := by
  unfold avg4; simp_rw [ip_smul_right, ← Finset.mul_sum]; ring

lemma avg4_sum {ι : Type*} (s : Finset ι) (f : ι → Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => ∑ i ∈ s, f i Φ) T = ∑ i ∈ s, avg4 (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg4, ip]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [avg4_add, ih]

lemma avg4_conj (τ : Perm (Fin 4)) (Op : Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => pktAct τ (Op (pktAct τ.symm Φ))) T = avg4 Op T := by
  unfold avg4
  apply congrArg ((24 : ℂ)⁻¹ * ·)
  calc ∑ π : Perm (Fin 4), ip (pktAct π T) (pktAct τ (Op (pktAct τ.symm (pktAct π T))))
      = ∑ π : Perm (Fin 4), ip (pktAct (τ.symm * π) T) (Op (pktAct (τ.symm * π) T)) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [ip_pktAct_right τ (pktAct π T)]
          simp only [← pktAct_mul]
    _ = ∑ π : Perm (Fin 4), ip (pktAct π T) (Op (pktAct π T)) :=
          Equiv.sum_comp (Equiv.mulLeft τ.symm) (fun π => ip (pktAct π T) (Op (pktAct π T)))

lemma avg4_pktAct_left (ρ : Perm (Fin 4)) (Op : Pkt4 → Pkt4) (T : Pkt4) :
    avg4 (fun Φ => pktAct ρ (Op Φ)) T = avg4 (fun Φ => Op (pktAct ρ Φ)) T := by
  unfold avg4
  apply congrArg ((24 : ℂ)⁻¹ * ·)
  calc ∑ π : Perm (Fin 4), ip (pktAct π T) (pktAct ρ (Op (pktAct π T)))
      = ∑ π : Perm (Fin 4), ip (pktAct (ρ.symm * π) T) (Op (pktAct π T)) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [ip_pktAct_right ρ (pktAct π T), ← pktAct_mul]
    _ = ∑ π : Perm (Fin 4), ip (pktAct π T) (Op (pktAct (ρ * π) T)) := by
          rw [← Equiv.sum_comp (Equiv.mulLeft ρ) (fun π => ip (pktAct (ρ.symm * π) T) (Op (pktAct π T)))]
          refine Finset.sum_congr rfl fun π _ => ?_
          have hmul : ρ.symm * (ρ * π) = π := by ext x; simp
          change ip (pktAct (ρ.symm * (ρ * π)) T) (Op (pktAct (ρ * π) T)) =
            ip (pktAct π T) (Op (pktAct (ρ * π) T))
          rw [hmul]
    _ = ∑ π : Perm (Fin 4), ip (pktAct π T) (Op (pktAct ρ (pktAct π T))) := by
          refine Finset.sum_congr rfl fun π _ => by rw [pktAct_mul]

/-- Canonical bijections between packet-indexed tuples and flat `Fin (2*m) → Fin 8` tuples. -/
def e8 : (Fin 4 → Fin 2 → Fin 8) ≃ (Fin 8 → Fin 8) where
  toFun := fun idx k => idx ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
  invFun := fun j p r => j ⟨2 * p.val + r.val, by omega⟩
  left_inv := fun idx => by
    funext p r; dsimp only
    have hp := p.isLt; have hr := r.isLt
    have h1 : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * p.val + r.val) % 2, by omega⟩ : Fin 2) = r := Fin.ext (by dsimp; omega)
    rw [h1, h2]
  right_inv := fun j => by
    funext k; dsimp only
    exact congrArg j (Fin.ext (by dsimp; omega))

def e6 : (Fin 3 → Fin 2 → Fin 8) ≃ (Fin 6 → Fin 8) where
  toFun := fun idx k => idx ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
  invFun := fun j p r => j ⟨2 * p.val + r.val, by omega⟩
  left_inv := fun idx => by
    funext p r; dsimp only
    have hp := p.isLt; have hr := r.isLt
    have h1 : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 3) = p := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * p.val + r.val) % 2, by omega⟩ : Fin 2) = r := Fin.ext (by dsimp; omega)
    rw [h1, h2]
  right_inv := fun j => by
    funext k; dsimp only
    exact congrArg j (Fin.ext (by dsimp; omega))

def e4 : (Fin 2 → Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) where
  toFun := fun idx k => idx ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
  invFun := fun j p r => j ⟨2 * p.val + r.val, by omega⟩
  left_inv := fun idx => by
    funext p r; dsimp only
    have hp := p.isLt; have hr := r.isLt
    have h1 : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 2) = p := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * p.val + r.val) % 2, by omega⟩ : Fin 2) = r := Fin.ext (by dsimp; omega)
    rw [h1, h2]
  right_inv := fun j => by
    funext k; dsimp only
    exact congrArg j (Fin.ext (by dsimp; omega))

def eSplit31 : (Fin 4 → Fin 2 → Fin 8) ≃ (Fin 3 → Fin 2 → Fin 8) × (Fin 2 → Fin 8) where
  toFun := fun idx => (fun p => idx p.castSucc, idx 3)
  invFun := fun ⟨f, d⟩ p => if h : p.val < 3 then f ⟨p.val, h⟩ else d
  left_inv := fun idx => by
    funext p r; dsimp only; have hp := p.isLt
    by_cases h : p.val < 3
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]; have : p = 3 := Fin.ext (by omega); subst this; rfl
  right_inv := fun ⟨f, d⟩ => by
    refine Prod.ext ?_ ?_
    · funext p r; simp [Fin.castSucc, p.isLt]
    · funext r; simp

def eSplit22 : (Fin 4 → Fin 2 → Fin 8) ≃ (Fin 2 → Fin 2 → Fin 8) × (Fin 2 → Fin 2 → Fin 8) where
  toFun := fun idx => (fun p => idx ⟨p.val, by omega⟩, fun p => idx ⟨p.val + 2, by omega⟩)
  invFun := fun ⟨f, g⟩ p => if h : p.val < 2 then f ⟨p.val, h⟩ else g ⟨p.val - 2, by omega⟩
  left_inv := fun idx => by
    funext p r; dsimp only; have hp := p.isLt
    by_cases h : p.val < 2
    · rw [dif_pos h]
    · rw [dif_neg h]
      have hp' : (⟨p.val - 2 + 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp; omega)
      rw [hp']
  right_inv := fun ⟨f, g⟩ => by
    refine Prod.ext ?_ ?_
    · funext p r; simp [p.isLt]
    · funext p r; dsimp only
      have h : ¬ (p.val + 2 < 2) := by omega
      rw [dif_neg h]
      have hp' : (⟨p.val + 2 - 2, by omega⟩ : Fin 2) = p := Fin.ext (by dsimp; omega)
      rw [hp']

/-- Embed `S₃` into `S₄` fixing packet `3`. -/
def embed3 (ρ : Perm (Fin 3)) : Perm (Fin 4) where
  toFun := fun p => if h : p.val < 3 then ⟨(ρ ⟨p.val, h⟩).val, by omega⟩ else 3
  invFun := fun p => if h : p.val < 3 then ⟨(ρ.symm ⟨p.val, h⟩).val, by omega⟩ else 3
  left_inv := fun p => by
    dsimp only; have hp := p.isLt
    by_cases h : p.val < 3
    · rw [dif_pos h]
      have h' : (⟨(ρ ⟨p.val, h⟩).val, by omega⟩ : Fin 4).val < 3 := (ρ ⟨p.val, h⟩).isLt
      rw [dif_pos h']; ext; simp
    · rw [dif_neg h]; simp; ext; omega
  right_inv := fun p => by
    dsimp only; have hp := p.isLt
    by_cases h : p.val < 3
    · rw [dif_pos h]
      have h' : (⟨(ρ.symm ⟨p.val, h⟩).val, by omega⟩ : Fin 4).val < 3 := (ρ.symm ⟨p.val, h⟩).isLt
      rw [dif_pos h']; ext; simp
    · rw [dif_neg h]; simp; ext; omega

lemma embed3_mul (ρ₁ ρ₂ : Perm (Fin 3)) : embed3 (ρ₁ * ρ₂) = embed3 ρ₁ * embed3 ρ₂ := by
  ext p; have hp := p.isLt
  by_cases h : p.val < 3
  · simp only [embed3, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, dif_pos h]
    have h' : (ρ₂ ⟨p.val, h⟩).val < 3 := (ρ₂ ⟨p.val, h⟩).isLt
    simp [h']
  · simp [embed3, h]

lemma embed3_one : embed3 1 = 1 := by
  ext p; have hp := p.isLt
  by_cases h : p.val < 3 <;> simp [embed3, h] <;> omega

def s01 : Perm (Fin 4) := Equiv.swap 0 1
def s12 : Perm (Fin 4) := Equiv.swap 1 2
def s02 : Perm (Fin 4) := Equiv.swap 0 2
def s23 : Perm (Fin 4) := Equiv.swap 2 3
def s03 : Perm (Fin 4) := Equiv.swap 0 3
def s13 : Perm (Fin 4) := Equiv.swap 1 3

/-- Core operators on `Pkt4`. -/
noncomputable def R4 (Φ : Pkt4) : Pkt4 :=
  (24 : ℂ)⁻¹ • ∑ π : Perm (Fin 4), pktAct π Φ

noncomputable def E4 (Φ : Pkt4) : Pkt4 :=
  (symP (Φ ∘ e8.symm)) ∘ e8

noncomputable def Fop (Φ : Pkt4) : Pkt4 :=
  (6 : ℂ)⁻¹ • ∑ ρ : Perm (Fin 3), pktAct (embed3 ρ) Φ

noncomputable def Hop (Φ : Pkt4) : Pkt4 :=
  (2 : ℂ)⁻¹ • (Φ + pktAct s01 Φ)

noncomputable def gop (Φ : Pkt4) : Pkt4 :=
  (2 : ℂ)⁻¹ • (Φ + pktAct s12 Φ)

noncomputable def Jop (Φ : Pkt4) : Pkt4 := Hop Φ - Fop Φ

noncomputable def E3 (Φ : Pkt4) : Pkt4 :=
  fun idx => symP (fun j : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j, idx 3)))
    (e6 (fun p => idx p.castSucc))

noncomputable def Pop (Φ : Pkt4) : Pkt4 :=
  fun idx => symP (fun j : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩)))
    (e4 (fun p => idx ⟨p.val, by omega⟩))

noncomputable def P'op (Φ : Pkt4) : Pkt4 :=
  pktAct s02 (Pop (pktAct s02 Φ))

noncomputable def X4 (Φ : Pkt4) : Pkt4 := (2520 : ℂ) • E4 Φ - (24 : ℂ) • R4 Φ
noncomputable def X3 (Φ : Pkt4) : Pkt4 := (90 : ℂ) • E3 Φ - (6 : ℂ) • Fop Φ

noncomputable def DeltaOp (Φ : Pkt4) : Pkt4 :=
  (2 : ℂ) • Hop (P'op (Hop Φ)) - Pop (gop (Hop Φ)) - Hop (gop (Pop Φ))

noncomputable def Bop (Φ : Pkt4) : Pkt4 := X3 Φ + (6 : ℂ) • DeltaOp Φ
noncomputable def Cop (Φ : Pkt4) : Pkt4 := (2 : ℂ) • Bop Φ - X3 Φ

noncomputable def Qop (Φ : Pkt4) : Pkt4 :=
  X4 Φ - X3 Φ +
  (3 : ℂ) • Fop (pktAct s23 (Bop (pktAct s23 (Fop Φ)))) -
  Fop (Cop (pktAct s03 (Fop Φ)) + pktAct s03 (Cop (Fop Φ)))

/-! ### Linearity, commutation, and `[Q] = X₄` transfer identity -/

lemma R4_pktAct (π : Perm (Fin 4)) (Φ : Pkt4) : R4 (pktAct π Φ) = R4 Φ := by
  unfold R4; congr 1
  simp_rw [← pktAct_mul]
  exact Equiv.sum_comp (Equiv.mulRight π) (fun τ => pktAct τ Φ)

lemma pktAct_R4 (π : Perm (Fin 4)) (Φ : Pkt4) : pktAct π (R4 Φ) = R4 Φ := by
  unfold R4; rw [pktAct_smul, pktAct_sum]; congr 1
  simp_rw [← pktAct_mul]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => pktAct τ Φ)

lemma E4_pktAct (π : Perm (Fin 4)) (Φ : Pkt4) : E4 (pktAct π Φ) = E4 Φ := by
  let σ : Perm (Fin 8) :=
    { toFun := fun k => ⟨2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      invFun := fun k => ⟨2 * (π.symm ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      left_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 4) =
            π ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, π.symm_apply_apply]; dsimp; omega
      right_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (π.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 4) =
            π.symm ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, π.apply_symm_apply]; dsimp; omega }
  have hcomp : (pktAct π Φ) ∘ e8.symm = fun j => (Φ ∘ e8.symm) (j ∘ ⇑σ) := by
    funext j; simp only [Function.comp_apply, pktAct]
    congr 1; funext p r
    simp only [e8, Equiv.coe_fn_symm_mk, Function.comp_apply, σ, Equiv.coe_fn_mk]
    have hp := p.isLt; have hr := r.isLt
    have hp' : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp; omega)
    congr 1; ext; dsimp only; rw [hp']; omega
  funext idx
  simp only [E4, Function.comp_apply, hcomp, symP]
  congr 1
  calc ∑ τ : Perm (Fin 8), (Φ ∘ e8.symm) ((e8 idx ∘ ⇑τ) ∘ ⇑σ)
      = ∑ τ : Perm (Fin 8), (Φ ∘ e8.symm) (e8 idx ∘ ⇑(τ * σ)) := rfl
    _ = ∑ τ : Perm (Fin 8), (Φ ∘ e8.symm) (e8 idx ∘ ⇑τ) :=
        Equiv.sum_comp (Equiv.mulRight σ) (fun τ => (Φ ∘ e8.symm) (e8 idx ∘ ⇑τ))

lemma pktAct_E4 (π : Perm (Fin 4)) (Φ : Pkt4) : pktAct π (E4 Φ) = E4 Φ := by
  let σ : Perm (Fin 8) :=
    { toFun := fun k => ⟨2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      invFun := fun k => ⟨2 * (π.symm ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      left_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 4) =
            π ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, π.symm_apply_apply]; dsimp; omega
      right_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (π.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 4) =
            π.symm ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, π.apply_symm_apply]; dsimp; omega }
  funext idx
  simp only [pktAct, E4, Function.comp_apply]
  have he : e8 (idx ∘ ⇑π) = e8 idx ∘ ⇑σ := by
    funext k
    simp only [e8, Equiv.coe_fn_mk, Function.comp_apply, σ]
    have hk := k.isLt
    have hdiv : (2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2 = (π ⟨k.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
    have h1 : (⟨(2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 4) = π ⟨k.val / 2, by omega⟩ :=
      Fin.ext hdiv
    have h2 : (⟨(2 * (π ⟨k.val / 2, by omega⟩).val + k.val % 2) % 2, by omega⟩ : Fin 2) = ⟨k.val % 2, by omega⟩ :=
      Fin.ext hmod
    rw [h1, h2]
  rw [he, symP_isSym _ σ]

lemma avg4_X4 (T : Pkt4) : avg4 X4 T = ip T (X4 T) := by
  unfold avg4 X4
  have hterm : ∀ π : Perm (Fin 4),
      ip (pktAct π T) ((2520 : ℂ) • E4 (pktAct π T) - (24 : ℂ) • R4 (pktAct π T)) =
      ip T ((2520 : ℂ) • E4 T - (24 : ℂ) • R4 T) := fun π => by
    have hinv : pktAct π ((2520 : ℂ) • E4 T - (24 : ℂ) • R4 T) =
        (2520 : ℂ) • E4 T - (24 : ℂ) • R4 T := by
      rw [pktAct_sub, pktAct_smul, pktAct_smul, pktAct_E4, pktAct_R4]
    calc ip (pktAct π T) ((2520 : ℂ) • E4 (pktAct π T) - (24 : ℂ) • R4 (pktAct π T))
        = ip (pktAct π T) (pktAct π ((2520 : ℂ) • E4 T - (24 : ℂ) • R4 T)) := by
            rw [E4_pktAct, R4_pktAct, hinv]
      _ = ip T ((2520 : ℂ) • E4 T - (24 : ℂ) • R4 T) := ip_pktAct π _ _
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num [Nat.factorial]; ring

lemma Fop_add (Φ Ψ : Pkt4) : Fop (Φ + Ψ) = Fop Φ + Fop Ψ := by
  unfold Fop; simp_rw [pktAct_add, Finset.sum_add_distrib, smul_add]
lemma Fop_sub (Φ Ψ : Pkt4) : Fop (Φ - Ψ) = Fop Φ - Fop Ψ := by
  unfold Fop; simp_rw [pktAct_sub, Finset.sum_sub_distrib, smul_sub]
lemma Fop_smul (c : ℂ) (Φ : Pkt4) : Fop (c • Φ) = c • Fop Φ := by
  unfold Fop; simp_rw [pktAct_smul]; rw [← Finset.smul_sum, smul_comm]

lemma Hop_add (Φ Ψ : Pkt4) : Hop (Φ + Ψ) = Hop Φ + Hop Ψ := by
  unfold Hop; funext idx; simp [pktAct]; ring
lemma Hop_sub (Φ Ψ : Pkt4) : Hop (Φ - Ψ) = Hop Φ - Hop Ψ := by
  unfold Hop; funext idx; simp [pktAct]; ring
lemma Hop_smul (c : ℂ) (Φ : Pkt4) : Hop (c • Φ) = c • Hop Φ := by
  unfold Hop; funext idx; simp [pktAct]; ring

lemma gop_add (Φ Ψ : Pkt4) : gop (Φ + Ψ) = gop Φ + gop Ψ := by
  unfold gop; funext idx; simp [pktAct]; ring
lemma gop_sub (Φ Ψ : Pkt4) : gop (Φ - Ψ) = gop Φ - gop Ψ := by
  unfold gop; funext idx; simp [pktAct]; ring
lemma gop_smul (c : ℂ) (Φ : Pkt4) : gop (c • Φ) = c • gop Φ := by
  unfold gop; funext idx; simp [pktAct]; ring

lemma symP_add {n : ℕ} (F G : Tensor n) : symP (F + G) = symP F + symP G := by
  funext i; unfold symP; simp [Finset.sum_add_distrib, mul_add]
lemma symP_sub {n : ℕ} (F G : Tensor n) : symP (F - G) = symP F - symP G := by
  funext i; unfold symP; simp [Finset.sum_sub_distrib, mul_sub]
lemma symP_smul {n : ℕ} (c : ℂ) (F : Tensor n) : symP (c • F) = c • symP F := by
  funext i; unfold symP; simp [← Finset.mul_sum]; ring

lemma Pop_add (Φ Ψ : Pkt4) : Pop (Φ + Ψ) = Pop Φ + Pop Ψ := by
  funext idx; unfold Pop
  change symP ((fun j : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩))) +
               (fun j : Fin 4 → Fin 8 => Ψ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩)))) _ = _
  rw [symP_add]; rfl
lemma Pop_sub (Φ Ψ : Pkt4) : Pop (Φ - Ψ) = Pop Φ - Pop Ψ := by
  funext idx; unfold Pop
  change symP ((fun j : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩))) -
               (fun j : Fin 4 → Fin 8 => Ψ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩)))) _ = _
  rw [symP_sub]; rfl
lemma Pop_smul (c : ℂ) (Φ : Pkt4) : Pop (c • Φ) = c • Pop Φ := by
  funext idx; unfold Pop
  change symP (c • (fun j : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩)))) _ = _
  rw [symP_smul]; rfl

lemma E3_add (Φ Ψ : Pkt4) : E3 (Φ + Ψ) = E3 Φ + E3 Ψ := by
  funext idx; unfold E3
  change symP ((fun j : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j, idx 3))) +
               (fun j : Fin 6 → Fin 8 => Ψ (eSplit31.symm (e6.symm j, idx 3)))) _ = _
  rw [symP_add]; rfl
lemma E3_sub (Φ Ψ : Pkt4) : E3 (Φ - Ψ) = E3 Φ - E3 Ψ := by
  funext idx; unfold E3
  change symP ((fun j : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j, idx 3))) -
               (fun j : Fin 6 → Fin 8 => Ψ (eSplit31.symm (e6.symm j, idx 3)))) _ = _
  rw [symP_sub]; rfl
lemma E3_smul (c : ℂ) (Φ : Pkt4) : E3 (c • Φ) = c • E3 Φ := by
  funext idx; unfold E3
  change symP (c • (fun j : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j, idx 3)))) _ = _
  rw [symP_smul]; rfl

lemma Bop_add (Φ Ψ : Pkt4) : Bop (Φ + Ψ) = Bop Φ + Bop Ψ := by
  unfold Bop X3 DeltaOp P'op
  simp only [E3_add, Fop_add, Hop_add, gop_add, Pop_add, pktAct_add]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Bop_smul (c : ℂ) (Φ : Pkt4) : Bop (c • Φ) = c • Bop Φ := by
  unfold Bop X3 DeltaOp P'op
  simp only [E3_smul, Fop_smul, Hop_smul, gop_smul, Pop_smul, pktAct_smul]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Cop_add (Φ Ψ : Pkt4) : Cop (Φ + Ψ) = Cop Φ + Cop Ψ := by
  unfold Cop X3; simp only [Bop_add, E3_add, Fop_add]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Cop_smul (c : ℂ) (Φ : Pkt4) : Cop (c • Φ) = c • Cop Φ := by
  unfold Cop X3; simp only [Bop_smul, E3_smul, Fop_smul]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma avg4_Fop_left {Op : Pkt4 → Pkt4}
    (hadd : ∀ a b, Op (a + b) = Op a + Op b)
    (hsmul : ∀ (c : ℂ) a, Op (c • a) = c • Op a) (T : Pkt4) :
    avg4 (fun Φ => Fop (Op Φ)) T = avg4 (fun Φ => Op (Fop Φ)) T := by
  have hsum : ∀ (s : Finset (Perm (Fin 3))) (f : Perm (Fin 3) → Pkt4),
      Op (∑ i ∈ s, f i) = ∑ i ∈ s, Op (f i) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty =>
        have h0 : Op 0 = 0 := by simpa using hsmul 0 0
        simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  calc avg4 (fun Φ => Fop (Op Φ)) T
      = star ((6 : ℂ)⁻¹) * ∑ ρ : Perm (Fin 3), avg4 (fun Φ => pktAct (embed3 ρ) (Op Φ)) T := by
          unfold Fop; rw [avg4_smul, avg4_sum (Finset.univ : Finset (Perm (Fin 3)))]
    _ = star ((6 : ℂ)⁻¹) * ∑ ρ : Perm (Fin 3), avg4 (fun Φ => Op (pktAct (embed3 ρ) Φ)) T := by
          apply congrArg (star ((6 : ℂ)⁻¹) * ·)
          exact Finset.sum_congr rfl fun ρ _ => avg4_pktAct_left (embed3 ρ) Op T
    _ = avg4 (fun Φ => (6 : ℂ)⁻¹ • ∑ ρ : Perm (Fin 3), Op (pktAct (embed3 ρ) Φ)) T := by
          rw [avg4_smul, avg4_sum (Finset.univ : Finset (Perm (Fin 3)))]
    _ = avg4 (fun Φ => Op (Fop Φ)) T := by
          have hfn : (fun Φ => (6 : ℂ)⁻¹ • ∑ ρ : Perm (Fin 3), Op (pktAct (embed3 ρ) Φ)) =
              (fun Φ => Op (Fop Φ)) := by
            funext Φ; unfold Fop; rw [hsmul, hsum]
          rw [hfn]

lemma Fop_pktAct_embed3 (ρ : Perm (Fin 3)) (Φ : Pkt4) :
    Fop (pktAct (embed3 ρ) Φ) = Fop Φ := by
  unfold Fop; congr 1
  simp_rw [← pktAct_mul, ← embed3_mul]
  exact Equiv.sum_comp (Equiv.mulRight ρ) (fun τ => pktAct (embed3 τ) Φ)

lemma pktAct_embed3_Fop (ρ : Perm (Fin 3)) (Φ : Pkt4) :
    pktAct (embed3 ρ) (Fop Φ) = Fop Φ := by
  unfold Fop; rw [pktAct_smul, pktAct_sum]; congr 1
  simp_rw [← pktAct_mul, ← embed3_mul]
  exact Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ => pktAct (embed3 τ) Φ)

lemma Fop_idem (Φ : Pkt4) : Fop (Fop Φ) = Fop Φ := by
  conv_lhs => arg 1; unfold Fop
  rw [Fop_smul]
  have hs : Fop (∑ ρ : Perm (Fin 3), pktAct (embed3 ρ) Φ) =
      ∑ ρ : Perm (Fin 3), Fop (pktAct (embed3 ρ) Φ) := by
    funext idx; simp [Fop, pktAct_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hs]
  simp_rw [Fop_pktAct_embed3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring

lemma s01_eq_embed3 : s01 = embed3 (Equiv.swap 0 1) := by ext p; fin_cases p <;> decide
lemma s12_eq_embed3 : s12 = embed3 (Equiv.swap 1 2) := by ext p; fin_cases p <;> decide
lemma s02_eq_embed3 : s02 = embed3 (Equiv.swap 0 2) := by ext p; fin_cases p <;> decide

lemma Fop_Hop (Φ : Pkt4) : Fop (Hop Φ) = Fop Φ := by
  unfold Hop; rw [Fop_smul, Fop_add, s01_eq_embed3, Fop_pktAct_embed3]
  funext idx; simp; ring

lemma Hop_Fop (Φ : Pkt4) : Hop (Fop Φ) = Fop Φ := by
  unfold Hop; rw [s01_eq_embed3, pktAct_embed3_Fop]
  funext idx; simp; ring

lemma Hop_idem (Φ : Pkt4) : Hop (Hop Φ) = Hop Φ := by
  unfold Hop; rw [pktAct_smul, pktAct_add, ← pktAct_mul]
  have hs : s01 * s01 = 1 := by decide
  rw [hs, pktAct_one]
  funext idx; simp; ring

lemma Pop_pktAct_s01 (Φ : Pkt4) : Pop (pktAct s01 Φ) = Pop Φ := by
  let σ : Perm (Fin 4) :=
    { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1],
      left_inv := fun k => by fin_cases k <;> rfl,
      right_inv := fun k => by fin_cases k <;> rfl }
  have hs01 : ∀ x : Fin 4, s01 x = ![1, 0, 2, 3] x := fun x => by fin_cases x <;> decide
  funext idx; unfold Pop symP; congr 1
  calc ∑ τ : Perm (Fin 4),
          pktAct s01 Φ (eSplit22.symm (e4.symm (e4 (fun p => idx ⟨p.val, by omega⟩) ∘ ⇑τ),
            fun p => idx ⟨p.val + 2, by omega⟩))
      = ∑ τ : Perm (Fin 4),
          Φ (eSplit22.symm (e4.symm (e4 (fun p => idx ⟨p.val, by omega⟩) ∘ ⇑(τ * σ)),
            fun p => idx ⟨p.val + 2, by omega⟩)) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [pktAct]; congr 1; funext p r
          fin_cases p <;> fin_cases r <;> simp [eSplit22, e4, hs01, σ]
    _ = ∑ τ : Perm (Fin 4),
          Φ (eSplit22.symm (e4.symm (e4 (fun p => idx ⟨p.val, by omega⟩) ∘ ⇑τ),
            fun p => idx ⟨p.val + 2, by omega⟩)) :=
        Equiv.sum_comp (Equiv.mulRight σ) (fun τ =>
          Φ (eSplit22.symm (e4.symm (e4 (fun p => idx ⟨p.val, by omega⟩) ∘ ⇑τ),
            fun p => idx ⟨p.val + 2, by omega⟩)))

lemma pktAct_s01_Pop (Φ : Pkt4) : pktAct s01 (Pop Φ) = Pop Φ := by
  let σ : Perm (Fin 4) :=
    { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1],
      left_inv := fun k => by fin_cases k <;> rfl,
      right_inv := fun k => by fin_cases k <;> rfl }
  have hs01 : ∀ x : Fin 4, s01 x = ![1, 0, 2, 3] x := fun x => by fin_cases x <;> decide
  funext idx; simp only [pktAct, Pop]
  have htail : (fun p : Fin 2 => (idx ∘ ⇑s01) ⟨p.val + 2, by omega⟩) =
      fun p : Fin 2 => idx ⟨p.val + 2, by omega⟩ := by
    funext p; fin_cases p <;> simp [hs01]
  have hhead : e4 (fun p : Fin 2 => (idx ∘ ⇑s01) ⟨p.val, by omega⟩) =
      e4 (fun p : Fin 2 => idx ⟨p.val, by omega⟩) ∘ ⇑σ := by
    funext k; fin_cases k <;> simp [e4, hs01, σ]
  rw [htail, hhead, symP_isSym _ σ]

lemma Pop_Hop (Φ : Pkt4) : Pop (Hop Φ) = Pop Φ := by
  unfold Hop; rw [Pop_smul, Pop_add, Pop_pktAct_s01]
  funext idx; simp; ring

lemma Hop_Pop (Φ : Pkt4) : Hop (Pop Φ) = Pop Φ := by
  unfold Hop; rw [pktAct_s01_Pop]
  funext idx; simp; ring

lemma E3_pktAct_embed3 (ρ : Perm (Fin 3)) (Φ : Pkt4) : E3 (pktAct (embed3 ρ) Φ) = E3 Φ := by
  let σ : Perm (Fin 6) :=
    { toFun := fun k => ⟨2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      invFun := fun k => ⟨2 * (ρ.symm ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      left_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 3) =
            ρ ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, ρ.symm_apply_apply]; dsimp; omega
      right_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (ρ.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 3) =
            ρ.symm ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, ρ.apply_symm_apply]; dsimp; omega }
  funext idx; unfold E3 symP; congr 1
  calc ∑ τ : Perm (Fin 6),
          pktAct (embed3 ρ) Φ (eSplit31.symm (e6.symm (e6 (fun p => idx p.castSucc) ∘ ⇑τ), idx 3))
      = ∑ τ : Perm (Fin 6),
          Φ (eSplit31.symm (e6.symm (e6 (fun p => idx p.castSucc) ∘ ⇑(τ * σ)), idx 3)) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [pktAct]; congr 1; funext p r
          have hp := p.isLt; have hr := r.isLt
          by_cases h3 : p.val < 3
          · have heq : embed3 ρ p = ⟨(ρ ⟨p.val, h3⟩).val, by omega⟩ := by
              simp [embed3, h3]
            have hlt : (ρ ⟨p.val, h3⟩).val < 3 := (ρ ⟨p.val, h3⟩).isLt
            simp only [Function.comp_apply, heq, eSplit31, Equiv.coe_fn_symm_mk, dif_pos hlt, dif_pos h3,
              e6, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, σ]
            have hp' : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 3) = ⟨p.val, h3⟩ :=
              Fin.ext (by dsimp; omega)
            have harg : (⟨2 * (ρ ⟨p.val, h3⟩).val + r.val, by omega⟩ : Fin 6) =
                ⟨2 * (ρ ⟨(2 * p.val + r.val) / 2, by omega⟩).val + (2 * p.val + r.val) % 2, by omega⟩ :=
              Fin.ext (by dsimp only; rw [hp']; omega)
            exact congrArg (fun k => e6 (fun q => idx q.castSucc) (τ k)) harg
          · have hp3 : p = 3 := Fin.ext (by omega)
            subst hp3
            have he3 : embed3 ρ 3 = 3 := by simp [embed3]
            simp [Function.comp_apply, he3, eSplit31]
    _ = ∑ τ : Perm (Fin 6),
          Φ (eSplit31.symm (e6.symm (e6 (fun p => idx p.castSucc) ∘ ⇑τ), idx 3)) :=
        Equiv.sum_comp (Equiv.mulRight σ) (fun τ =>
          Φ (eSplit31.symm (e6.symm (e6 (fun p => idx p.castSucc) ∘ ⇑τ), idx 3)))

lemma pktAct_embed3_E3 (ρ : Perm (Fin 3)) (Φ : Pkt4) : pktAct (embed3 ρ) (E3 Φ) = E3 Φ := by
  let σ : Perm (Fin 6) :=
    { toFun := fun k => ⟨2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      invFun := fun k => ⟨2 * (ρ.symm ⟨k.val / 2, by omega⟩).val + k.val % 2, by omega⟩
      left_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (ρ ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 3) =
            ρ ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, ρ.symm_apply_apply]; dsimp; omega
      right_inv := fun k => by
        have hk := k.isLt
        have heq : (⟨(2 * (ρ.symm ⟨k.val / 2, by omega⟩).val + k.val % 2) / 2, by omega⟩ : Fin 3) =
            ρ.symm ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        ext; dsimp only; rw [heq, ρ.apply_symm_apply]; dsimp; omega }
  funext idx; simp only [pktAct, E3]
  have h3 : (idx ∘ ⇑(embed3 ρ)) 3 = idx 3 := by simp [embed3]
  have hhead : e6 (fun p : Fin 3 => (idx ∘ ⇑(embed3 ρ)) p.castSucc) =
      e6 (fun p : Fin 3 => idx p.castSucc) ∘ ⇑σ := by
    funext k; have hk := k.isLt
    simp only [e6, Equiv.coe_fn_mk, Function.comp_apply, σ, embed3, Fin.val_castSucc]
    have hlt : k.val / 2 < 3 := by omega
    simp only [dif_pos hlt]
    have hdiv : (2 * (ρ ⟨k.val / 2, hlt⟩).val + k.val % 2) / 2 = (ρ ⟨k.val / 2, hlt⟩).val := by omega
    have hmod : (2 * (ρ ⟨k.val / 2, hlt⟩).val + k.val % 2) % 2 = k.val % 2 := by omega
    have h1 : (⟨(2 * (ρ ⟨k.val / 2, hlt⟩).val + k.val % 2) / 2, by omega⟩ : Fin 3).castSucc =
        ⟨(ρ ⟨k.val / 2, hlt⟩).val, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * (ρ ⟨k.val / 2, hlt⟩).val + k.val % 2) % 2, by omega⟩ : Fin 2) = ⟨k.val % 2, by omega⟩ :=
      Fin.ext hmod
    rw [h1, h2]
  rw [h3, hhead, symP_isSym _ σ]

lemma E3_Fop (Φ : Pkt4) : E3 (Fop Φ) = E3 Φ := by
  unfold Fop; rw [E3_smul]
  have hs : E3 (∑ ρ : Perm (Fin 3), pktAct (embed3 ρ) Φ) =
      ∑ ρ : Perm (Fin 3), E3 (pktAct (embed3 ρ) Φ) := by
    funext idx; simp [E3, symP, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hs]; simp_rw [E3_pktAct_embed3, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring

lemma Fop_E3 (Φ : Pkt4) : Fop (E3 Φ) = E3 Φ := by
  unfold Fop
  simp_rw [pktAct_embed3_E3, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring

lemma X3_Fop (Φ : Pkt4) : X3 (Fop Φ) = X3 Φ := by
  unfold X3; rw [E3_Fop, Fop_idem]

lemma Fop_X3 (Φ : Pkt4) : Fop (X3 Φ) = X3 Φ := by
  unfold X3; rw [Fop_sub, Fop_smul, Fop_smul, Fop_E3, Fop_idem]

lemma sum_S3_pktAct (Φ : Pkt4) :
    (∑ ρ : Perm (Fin 3), pktAct (embed3 ρ) Φ) =
      Φ + pktAct s01 Φ + pktAct s02 Φ + pktAct s12 Φ +
      pktAct (s01 * s02) Φ + pktAct (s02 * s01) Φ := by
  have hS3 : (Finset.univ : Finset (Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by decide
  rw [hS3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [embed3_one, embed3_mul, embed3_mul, ← s01_eq_embed3, ← s02_eq_embed3, ← s12_eq_embed3,
      pktAct_one]
  abel

/-- Key `S₃` group-algebra identities: `H (02) H = F - J/2` and `H g H = F + J/4`. -/
lemma Hop_s02_Hop (Φ : Pkt4) :
    Hop (pktAct s02 (Hop Φ)) = Fop Φ - (2 : ℂ)⁻¹ • Jop Φ := by
  unfold Jop Fop Hop
  rw [sum_S3_pktAct]
  have h7 : s01 * s02 * s01 = s12 := by decide
  simp only [pktAct_smul, pktAct_add, ← pktAct_mul, ← mul_assoc]
  rw [h7]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Hop_s12_Hop (Φ : Pkt4) :
    Hop (pktAct s12 (Hop Φ)) = Fop Φ - (2 : ℂ)⁻¹ • Jop Φ := by
  have hs : s01 * s02 * s01 = s12 := by decide
  rw [← hs, pktAct_mul, pktAct_mul]
  have h3 : pktAct s01 (Hop Φ) = Hop Φ := by
    unfold Hop; rw [pktAct_smul, pktAct_add, ← pktAct_mul]
    have : s01 * s01 = 1 := by decide
    rw [this, pktAct_one, add_comm]
  have h4 : ∀ Ψ : Pkt4, Hop (pktAct s01 Ψ) = Hop Ψ := fun Ψ => by
    unfold Hop; rw [← pktAct_mul]
    have : s01 * s01 = 1 := by decide
    rw [this, pktAct_one, add_comm]
  rw [h3, h4]
  exact Hop_s02_Hop Φ

lemma Hop_gop_Hop (Φ : Pkt4) :
    Hop (gop (Hop Φ)) = Fop Φ + (4 : ℂ)⁻¹ • Jop Φ := by
  unfold gop; rw [Hop_smul, Hop_add, Hop_idem, Hop_s12_Hop]
  have hH : Hop Φ = Fop Φ + Jop Φ := by unfold Jop; abel
  rw [hH]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Block form of `DeltaOp`: `Δ = -(9/4)(F P J + J P F)`. -/
lemma DeltaOp_eq_FJ (Φ : Pkt4) :
    DeltaOp Φ = -((9 : ℂ) / 4) • (Fop (Pop (Jop Φ)) + Jop (Pop (Fop Φ))) := by
  have hA : Hop (P'op (Hop Φ)) = Hop (pktAct s02 (Hop (Pop (Hop (pktAct s02 (Hop Φ)))))) := by
    unfold P'op; rw [Hop_Pop, Pop_Hop]
  have hP1 : Pop (gop (Hop Φ)) = Hop (Pop (Hop (gop (Hop Φ)))) := by
    rw [Hop_Pop, Pop_Hop]
  have hP2 : Hop (gop (Pop Φ)) = Hop (gop (Hop (Pop (Hop Φ)))) := by
    rw [Hop_Pop, Pop_Hop]
  unfold DeltaOp
  rw [hA, hP1, hP2, Hop_s02_Hop, Hop_gop_Hop]
  have hH1 : Hop Φ = Fop Φ + Jop Φ := by unfold Jop; abel
  rw [Hop_s02_Hop, Hop_gop_Hop, hH1]
  simp only [Pop_add, Pop_sub, Pop_smul, Fop_add, Fop_sub, Fop_smul, Jop,
    Hop_add, Hop_sub, Hop_smul]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Fop_Jop (Φ : Pkt4) : Fop (Jop Φ) = 0 := by
  unfold Jop; rw [Fop_sub, Fop_Hop, Fop_idem, sub_self]

lemma Jop_Fop (Φ : Pkt4) : Jop (Fop Φ) = 0 := by
  unfold Jop; rw [Hop_Fop, Fop_idem, sub_self]

lemma Fop_DeltaOp_add (Φ : Pkt4) :
    Fop (DeltaOp Φ) + DeltaOp (Fop Φ) = DeltaOp Φ := by
  rw [DeltaOp_eq_FJ Φ, DeltaOp_eq_FJ (Fop Φ)]
  rw [Fop_smul, Fop_add, Fop_idem, Fop_Jop, add_zero, Jop_Fop]
  have hPop0 : Pop 0 = 0 := by funext idx; simp [Pop, symP]
  have hFop0 : Fop 0 = 0 := by funext idx; simp [Fop, pktAct]
  rw [hPop0, hFop0, zero_add, Fop_idem]
  funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Fop_Cop_add (Φ : Pkt4) :
    Fop (Cop Φ) + Cop (Fop Φ) = (2 : ℂ) • Bop Φ := by
  unfold Cop Bop
  rw [Fop_sub, Fop_smul, Fop_add, Fop_smul, Fop_X3, X3_Fop]
  have h := Fop_DeltaOp_add Φ
  funext idx
  have hi := congrFun h idx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination (12 : ℂ) * hi

lemma Cop_Fop (Φ : Pkt4) :
    Cop (Fop Φ) = X3 (Fop Φ) - (27 : ℂ) • Jop (Pop (Fop Φ)) := by
  unfold Cop Bop
  rw [DeltaOp_eq_FJ (Fop Φ), Jop_Fop]
  have hPop0 : Pop 0 = 0 := by funext idx; simp [Pop, symP]
  have hFop0 : Fop 0 = 0 := by funext idx; simp [Fop, pktAct]
  rw [hPop0, hFop0, zero_add, Fop_idem]
  funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Bop_pktAct_s01 (Φ : Pkt4) : Bop (pktAct s01 Φ) = Bop Φ := by
  have hHop : Hop (pktAct s01 Φ) = Hop Φ := by
    unfold Hop; rw [← pktAct_mul]
    have : s01 * s01 = 1 := by decide
    rw [this, pktAct_one, add_comm]
  have hFop : Fop (pktAct s01 Φ) = Fop Φ := by rw [s01_eq_embed3, Fop_pktAct_embed3]
  have hE3 : E3 (pktAct s01 Φ) = E3 Φ := by rw [s01_eq_embed3, E3_pktAct_embed3]
  have hJop : Jop (pktAct s01 Φ) = Jop Φ := by unfold Jop; rw [hHop, hFop]
  unfold Bop X3; rw [hE3, hFop, DeltaOp_eq_FJ, DeltaOp_eq_FJ, hJop, hFop]

lemma pktAct_s01_Bop (Φ : Pkt4) : pktAct s01 (Bop Φ) = Bop Φ := by
  have hHop : ∀ Ψ, pktAct s01 (Hop Ψ) = Hop Ψ := fun Ψ => by
    unfold Hop; rw [pktAct_smul, pktAct_add, ← pktAct_mul]
    have : s01 * s01 = 1 := by decide
    rw [this, pktAct_one, add_comm]
  have hFop : ∀ Ψ, pktAct s01 (Fop Ψ) = Fop Ψ := fun Ψ => by rw [s01_eq_embed3, pktAct_embed3_Fop]
  have hE3 : ∀ Ψ, pktAct s01 (E3 Ψ) = E3 Ψ := fun Ψ => by rw [s01_eq_embed3, pktAct_embed3_E3]
  have hJop : ∀ Ψ, pktAct s01 (Jop Ψ) = Jop Ψ := fun Ψ => by unfold Jop; rw [pktAct_sub, hHop, hFop]
  unfold Bop X3
  rw [pktAct_add, pktAct_sub, pktAct_smul, pktAct_smul, pktAct_smul, hE3, hFop,
      DeltaOp_eq_FJ, pktAct_smul, pktAct_add, hFop, hJop]

lemma Bop_Hop (Φ : Pkt4) : Bop (Hop Φ) = Bop Φ := by
  unfold Hop; rw [Bop_smul, Bop_add, Bop_pktAct_s01]
  funext idx; simp; ring

lemma avg4_DeltaOp (T : Pkt4) : avg4 DeltaOp T = 0 := by
  have hHs02 : ∀ Φ, Hop (pktAct s02 Φ) = pktAct s02 (gop Φ) := fun Φ => by
    unfold Hop gop; rw [pktAct_smul, pktAct_add, ← pktAct_mul, ← pktAct_mul]
    have : s01 * s02 = s02 * s12 := by decide
    rw [this]
  have hP' : ∀ Φ, Hop (P'op (Hop Φ)) = pktAct s02 (gop (Pop (gop (pktAct s02 Φ)))) := fun Φ => by
    unfold P'op
    have h1 : s02 * s02 = 1 := by decide
    have h2 : Hop Φ = pktAct s02 (gop (pktAct s02 Φ)) := by
      rw [← hHs02, ← pktAct_mul, h1, pktAct_one]
    rw [h2, ← pktAct_mul, h1, pktAct_one, hHs02]
  have hs02_symm : s02.symm = s02 := by decide
  have h1 : avg4 (fun Φ => Hop (P'op (Hop Φ))) T = avg4 (fun Φ => gop (Pop (gop Φ))) T := by
    simp_rw [hP']
    have := avg4_conj s02 (fun Φ => gop (Pop (gop Φ))) T
    rwa [hs02_symm] at this
  have hgg : ∀ Φ, (2 : ℂ) • gop (Pop (gop Φ)) =
      (2 : ℂ)⁻¹ • (Pop Φ + pktAct s12 (Pop Φ) + Pop (pktAct s12 Φ) + pktAct s12 (Pop (pktAct s12 Φ))) := fun Φ => by
    unfold gop; simp only [Pop_smul, Pop_add, pktAct_smul, pktAct_add]
    funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hPgH : ∀ Φ, Pop (gop (Hop Φ)) =
      (4 : ℂ)⁻¹ • ((2 : ℂ) • Pop Φ + Pop (pktAct s12 Φ) + Pop (pktAct (s12 * s01) Φ)) := fun Φ => by
    unfold gop Hop
    simp only [pktAct_smul, pktAct_add, Pop_smul, Pop_add, ← pktAct_mul, Pop_pktAct_s01]
    funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hHgP : ∀ Φ, Hop (gop (Pop Φ)) =
      (4 : ℂ)⁻¹ • ((2 : ℂ) • Pop Φ + pktAct s12 (Pop Φ) + pktAct (s01 * s12) (Pop Φ)) := fun Φ => by
    unfold gop Hop
    simp only [pktAct_smul, pktAct_add, ← pktAct_mul, pktAct_s01_Pop]
    funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hs12_symm : s12.symm = s12 := by decide
  have hs01_symm : s01.symm = s01 := by decide
  have hc1 : avg4 (fun Φ => pktAct s12 (Pop (pktAct s12 Φ))) T = avg4 Pop T := by
    have := avg4_conj s12 Pop T; rwa [hs12_symm] at this
  have hc2 : avg4 (fun Φ => Pop (pktAct (s12 * s01) Φ)) T = avg4 (fun Φ => Pop (pktAct s12 Φ)) T := by
    have := avg4_conj s01 (fun Φ => Pop (pktAct (s12 * s01) Φ)) T
    rw [hs01_symm] at this
    have heq : (fun Φ => pktAct s01 (Pop (pktAct (s12 * s01) (pktAct s01 Φ)))) =
        (fun Φ => Pop (pktAct s12 Φ)) := by
      funext Φ
      rw [pktAct_s01_Pop, ← pktAct_mul]
      have hmul : s12 * s01 * s01 = s12 := by decide
      rw [hmul]
    rw [heq] at this; exact this.symm
  have hc3 : avg4 (fun Φ => pktAct (s01 * s12) (Pop Φ)) T = avg4 (fun Φ => pktAct s12 (Pop Φ)) T := by
    have := avg4_conj s01 (fun Φ => pktAct (s01 * s12) (Pop Φ)) T
    rw [hs01_symm] at this
    have heq : (fun Φ => pktAct s01 (pktAct (s01 * s12) (Pop (pktAct s01 Φ)))) =
        (fun Φ => pktAct s12 (Pop Φ)) := by
      funext Φ
      rw [Pop_pktAct_s01, ← pktAct_mul]
      have hmul : s01 * (s01 * s12) = s12 := by decide
      rw [hmul]
    rw [heq] at this; exact this.symm
  unfold DeltaOp
  rw [avg4_sub, avg4_sub, avg4_smul, h1, ← avg4_smul]
  simp_rw [hgg, hPgH, hHgP]
  simp only [avg4_smul, avg4_add, hc1, hc2, hc3, Complex.star_def, map_inv₀, map_ofNat]
  ring

lemma avg4_Bop (T : Pkt4) : avg4 Bop T = avg4 X3 T := by
  unfold Bop; rw [avg4_add, avg4_smul, avg4_DeltaOp, mul_zero, add_zero]

lemma avg4_moved_Bop (T : Pkt4) :
    avg4 (fun Φ => (3 : ℂ) • Fop (pktAct s23 (Bop (pktAct s23 (Fop Φ))))) T =
      avg4 Bop T + (2 : ℂ) * avg4 (fun Φ => Bop (pktAct s03 Φ)) T := by
  have hs23_symm : s23.symm = s23 := by decide
  have hs01_symm : s01.symm = s01 := by decide
  have hstep1 : avg4 (fun Φ => Fop (pktAct s23 (Bop (pktAct s23 (Fop Φ))))) T =
      avg4 (fun Φ => Bop (pktAct s23 (Fop (pktAct s23 Φ)))) T := by
    have hlin1 : ∀ a b, pktAct s23 (Bop (pktAct s23 (Fop (a + b)))) =
        pktAct s23 (Bop (pktAct s23 (Fop a))) + pktAct s23 (Bop (pktAct s23 (Fop b))) := fun a b => by
      rw [Fop_add, pktAct_add, Bop_add, pktAct_add]
    have hsm1 : ∀ c a, pktAct s23 (Bop (pktAct s23 (Fop (c • a)))) =
        c • pktAct s23 (Bop (pktAct s23 (Fop a))) := fun c a => by
      rw [Fop_smul, pktAct_smul, Bop_smul, pktAct_smul]
    rw [avg4_Fop_left hlin1 hsm1]
    simp_rw [Fop_idem]
    have hc := avg4_conj s23 (fun Φ => Bop (pktAct s23 (Fop (pktAct s23 Φ)))) T
    rw [hs23_symm] at hc
    have heq : (fun Φ => pktAct s23 (Bop (pktAct s23 (Fop (pktAct s23 (pktAct s23 Φ)))))) =
        (fun Φ => pktAct s23 (Bop (pktAct s23 (Fop Φ)))) := by
      funext Φ; rw [← pktAct_mul]; have : s23 * s23 = 1 := by decide
      rw [this, pktAct_one]
    rw [heq] at hc
    exact hc
  have h3F : ∀ Φ, (3 : ℂ) • pktAct s23 (Fop (pktAct s23 Φ)) =
      Hop Φ + Hop (pktAct s03 Φ) + Hop (pktAct s13 Φ) := fun Φ => by
    unfold Fop Hop
    rw [sum_S3_pktAct, pktAct_smul]
    simp only [pktAct_add, ← pktAct_mul, ← mul_assoc]
    have e1 : s23 * s23 = 1 := by decide
    have e2 : s23 * s01 * s23 = s01 := by decide
    have e3 : s23 * s02 * s23 = s03 := by decide
    have e4 : s23 * s12 * s23 = s13 := by decide
    have e5 : s23 * s01 * s02 * s23 = s01 * s03 := by decide
    have e6 : s23 * s02 * s01 * s23 = s01 * s13 := by decide
    rw [e1, e2, e3, e4, e5, e6, pktAct_one]
    funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h13_eq_03 : avg4 (fun Φ => Bop (pktAct s13 Φ)) T = avg4 (fun Φ => Bop (pktAct s03 Φ)) T := by
    have hc := avg4_conj s01 (fun Φ => Bop (pktAct s13 Φ)) T
    rw [hs01_symm] at hc
    have heq : (fun Φ => pktAct s01 (Bop (pktAct s13 (pktAct s01 Φ)))) =
        (fun Φ => Bop (pktAct s03 Φ)) := by
      funext Φ
      rw [pktAct_s01_Bop, ← pktAct_mul]
      have hmul : s13 * s01 = s01 * s03 := by decide
      rw [hmul, pktAct_mul, Bop_pktAct_s01]
    rw [heq] at hc
    exact hc.symm
  rw [avg4_smul, hstep1, ← avg4_smul]
  have hB3 : (fun Φ => (3 : ℂ) • Bop (pktAct s23 (Fop (pktAct s23 Φ)))) =
      (fun Φ => Bop Φ + Bop (pktAct s03 Φ) + Bop (pktAct s13 Φ)) := by
    funext Φ
    rw [← Bop_smul, h3F, Bop_add, Bop_add, Bop_Hop, Bop_Hop, Bop_Hop]
  rw [hB3, avg4_add, avg4_add, h13_eq_03]
  ring

lemma avg4_cross_Cop (T : Pkt4) :
    avg4 (fun Φ => Fop (Cop (pktAct s03 (Fop Φ)) + pktAct s03 (Cop (Fop Φ)))) T =
      (2 : ℂ) * avg4 (fun Φ => Bop (pktAct s03 Φ)) T := by
  have h1 : avg4 (fun Φ => Fop (Cop (pktAct s03 (Fop Φ)))) T =
      avg4 (fun Φ => Fop (Cop (pktAct s03 Φ))) T := by
    have hlin : ∀ a b, Fop (Cop (pktAct s03 (a + b))) =
        Fop (Cop (pktAct s03 a)) + Fop (Cop (pktAct s03 b)) := fun a b => by
      rw [pktAct_add, Cop_add, Fop_add]
    have hsm : ∀ c a, Fop (Cop (pktAct s03 (c • a))) = c • Fop (Cop (pktAct s03 a)) := fun c a => by
      rw [pktAct_smul, Cop_smul, Fop_smul]
    have h := avg4_Fop_left (Op := fun Φ => Fop (Cop (pktAct s03 Φ))) hlin hsm T
    simp_rw [Fop_idem] at h
    exact h.symm
  have h2 : avg4 (fun Φ => Fop (pktAct s03 (Cop (Fop Φ)))) T =
      avg4 (fun Φ => Cop (Fop (pktAct s03 Φ))) T := by
    have hlin : ∀ a b, pktAct s03 (Cop (Fop (a + b))) =
        pktAct s03 (Cop (Fop a)) + pktAct s03 (Cop (Fop b)) := fun a b => by
      rw [Fop_add, Cop_add, pktAct_add]
    have hsm : ∀ c a, pktAct s03 (Cop (Fop (c • a))) = c • pktAct s03 (Cop (Fop a)) := fun c a => by
      rw [Fop_smul, Cop_smul, pktAct_smul]
    rw [avg4_Fop_left hlin hsm]
    simp_rw [Fop_idem]
    exact avg4_pktAct_left s03 (fun Φ => Cop (Fop Φ)) T
  simp_rw [Fop_add]
  rw [avg4_add, h1, h2, ← avg4_add]
  have hsum : (fun Φ => Fop (Cop (pktAct s03 Φ)) + Cop (Fop (pktAct s03 Φ))) =
      (fun Φ => (2 : ℂ) • Bop (pktAct s03 Φ)) := by
    funext Φ; exact Fop_Cop_add (pktAct s03 Φ)
  rw [hsum, avg4_smul]
  simp

/-- The main packet-transfer identity: `[Q] = X₄` averaged over `S₄`. -/
lemma avg4_Qop (T : Pkt4) : avg4 Qop T = ip T (X4 T) := by
  unfold Qop
  rw [avg4_sub, avg4_add, avg4_sub, avg4_X4, avg4_moved_Bop, avg4_cross_Cop, avg4_Bop]
  ring

/-! ## Section 2B: Self-adjointness, Permanent Bridge, and the 7-Term Cut Identity -/

lemma ip_Fop_right (Φ Ψ : Pkt4) : ip Φ (Fop Ψ) = ip (Fop Φ) Ψ := by
  have h6 : star ((6 : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by simp
  unfold Fop
  rw [ip_smul_right, ip_smul_left, h6, ip_sum_right, ip_sum_left]
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  calc ∑ ρ : Perm (Fin 3), ip Φ (pktAct (embed3 ρ) Ψ)
      = ∑ ρ : Perm (Fin 3), ip (pktAct (embed3 ρ.symm) Φ) Ψ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [ip_pktAct_right]
          have hsym : (embed3 ρ).symm = embed3 ρ.symm := by
            ext p; have hp := p.isLt
            by_cases h : p.val < 3 <;> simp [embed3, h]
          rw [hsym]
    _ = ∑ ρ : Perm (Fin 3), ip (pktAct (embed3 ρ) Φ) Ψ := by
          rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin 3))) (fun ρ => ip (pktAct (embed3 ρ) Φ) Ψ)]
          rfl

lemma ip_Hop_right (Φ Ψ : Pkt4) : ip Φ (Hop Ψ) = ip (Hop Φ) Ψ := by
  have hs : s01.symm = s01 := by decide
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  unfold Hop
  rw [ip_smul_right, ip_smul_left, h2, ip_add_right, ip_add_left, ip_pktAct_right, hs]

lemma ip_gop_right (Φ Ψ : Pkt4) : ip Φ (gop Ψ) = ip (gop Φ) Ψ := by
  have hs : s12.symm = s12 := by decide
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  unfold gop
  rw [ip_smul_right, ip_smul_left, h2, ip_add_right, ip_add_left, ip_pktAct_right, hs]

lemma ip_E4_right (Φ Ψ : Pkt4) : ip Φ (E4 Ψ) = ip (E4 Φ) Ψ := by
  unfold E4
  calc ip Φ ((symP (Ψ ∘ e8.symm)) ∘ e8)
      = ip ((Φ ∘ e8.symm) ∘ e8) ((symP (Ψ ∘ e8.symm)) ∘ e8) := by
          congr 1; funext idx; simp
    _ = ip (Φ ∘ e8.symm) (symP (Ψ ∘ e8.symm)) := ip_comp_equiv e8 _ _
    _ = ip (symP (Φ ∘ e8.symm)) (Ψ ∘ e8.symm) := ip_symP_right _ _
    _ = ip ((symP (Φ ∘ e8.symm)) ∘ e8) ((Ψ ∘ e8.symm) ∘ e8) := (ip_comp_equiv e8 _ _).symm
    _ = ip ((symP (Φ ∘ e8.symm)) ∘ e8) Ψ := by congr 1; funext idx; simp

lemma E4_idem (Φ : Pkt4) : E4 (E4 Φ) = E4 Φ := by
  unfold E4
  have h : ((symP (Φ ∘ e8.symm)) ∘ e8) ∘ e8.symm = symP (Φ ∘ e8.symm) := by funext j; simp
  rw [h, symP_idem]

lemma ip_E4_self (Φ : Pkt4) : ip Φ (E4 Φ) = (normSq (E4 Φ) : ℂ) := by
  rw [← ip_self, ← ip_E4_right, E4_idem]

lemma ip_R4_right (Φ Ψ : Pkt4) : ip Φ (R4 Ψ) = ip (R4 Φ) Ψ := by
  have h24 : star ((24 : ℂ)⁻¹) = (24 : ℂ)⁻¹ := by simp
  unfold R4
  rw [ip_smul_right, ip_smul_left, h24, ip_sum_right, ip_sum_left]
  apply congrArg ((24 : ℂ)⁻¹ * ·)
  calc ∑ π : Perm (Fin 4), ip Φ (pktAct π Ψ)
      = ∑ π : Perm (Fin 4), ip (pktAct π.symm Φ) Ψ :=
          Finset.sum_congr rfl fun π _ => ip_pktAct_right π Φ Ψ
    _ = ∑ π : Perm (Fin 4), ip (pktAct π Φ) Ψ := by
          rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin 4))) (fun π => ip (pktAct π Φ) Ψ)]
          rfl

lemma ip_E3_right (Φ Ψ : Pkt4) : ip Φ (E3 Ψ) = ip (E3 Φ) Ψ := by
  let e : (Fin 6 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
    (e6.symm.prodCongr (Equiv.refl _)).trans eSplit31.symm
  have he_apply : ∀ (j : Fin 6 → Fin 8) (d : Fin 2 → Fin 8),
      e (j, d) = eSplit31.symm (e6.symm j, d) := fun _ _ => rfl
  have hE3_e : ∀ (Θ : Pkt4) (d : Fin 2 → Fin 8),
      (fun j : Fin 6 → Fin 8 => E3 Θ (e (j, d))) = symP (fun j : Fin 6 → Fin 8 => Θ (e (j, d))) := fun Θ d => by
    funext j
    simp only [he_apply, E3]
    have h3 : eSplit31.symm (e6.symm j, d) 3 = d := by simp [eSplit31]
    have hh : (fun p : Fin 3 => eSplit31.symm (e6.symm j, d) p.castSucc) = e6.symm j := by
      funext p r; simp [eSplit31, Fin.castSucc, p.isLt]
    rw [h3, hh, e6.apply_symm_apply]
  unfold ip
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  change ip (fun j => Φ (e (j, d))) (fun j => E3 Ψ (e (j, d))) =
    ip (fun j => E3 Φ (e (j, d))) (fun j => Ψ (e (j, d)))
  rw [hE3_e Ψ d, hE3_e Φ d, ip_symP_right]

lemma E3_idem (Φ : Pkt4) : E3 (E3 Φ) = E3 Φ := by
  funext idx; unfold E3
  have h : (fun j : Fin 6 → Fin 8 =>
      symP (fun j' : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j',
        eSplit31.symm (e6.symm j, idx 3) 3))) (e6 fun p => eSplit31.symm (e6.symm j, idx 3) p.castSucc)) =
      symP (fun j' : Fin 6 → Fin 8 => Φ (eSplit31.symm (e6.symm j', idx 3))) := by
    funext j
    have h3 : eSplit31.symm (e6.symm j, idx 3) 3 = idx 3 := by simp [eSplit31]
    have hhead : (fun p : Fin 3 => eSplit31.symm (e6.symm j, idx 3) p.castSucc) = e6.symm j := by
      funext p r; simp [eSplit31, Fin.castSucc, p.isLt]
    rw [h3, hhead, e6.apply_symm_apply]
  rw [h, symP_idem]

lemma ip_E3_self (Φ : Pkt4) : ip Φ (E3 Φ) = (normSq (E3 Φ) : ℂ) := by
  rw [← ip_self, ← ip_E3_right, E3_idem]

lemma ip_Pop_right (Φ Ψ : Pkt4) : ip Φ (Pop Ψ) = ip (Pop Φ) Ψ := by
  let e : (Fin 4 → Fin 8) × (Fin 2 → Fin 2 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
    (e4.symm.prodCongr (Equiv.refl _)).trans eSplit22.symm
  have he_apply : ∀ (j : Fin 4 → Fin 8) (t : Fin 2 → Fin 2 → Fin 8),
      e (j, t) = eSplit22.symm (e4.symm j, t) := fun _ _ => rfl
  have hPop_e : ∀ (Θ : Pkt4) (t : Fin 2 → Fin 2 → Fin 8),
      (fun j : Fin 4 → Fin 8 => Pop Θ (e (j, t))) = symP (fun j : Fin 4 → Fin 8 => Θ (e (j, t))) := fun Θ t => by
    funext j
    simp only [he_apply, Pop]
    have ht : (fun p : Fin 2 => eSplit22.symm (e4.symm j, t) ⟨p.val + 2, by omega⟩) = t := by
      funext p r; simp only [eSplit22, Equiv.coe_fn_symm_mk]
      have h : ¬ (p.val + 2 < 2) := by omega
      rw [dif_neg h]
      have hp : (⟨p.val + 2 - 2, by omega⟩ : Fin 2) = p := Fin.ext (by dsimp; omega)
      rw [hp]
    have hh : (fun p : Fin 2 => eSplit22.symm (e4.symm j, t) ⟨p.val, by omega⟩) = e4.symm j := by
      funext p r; simp only [eSplit22, Equiv.coe_fn_symm_mk, dif_pos p.isLt]
    rw [ht, hh, e4.apply_symm_apply]
  unfold ip
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ip (fun j => Φ (e (j, t))) (fun j => Pop Ψ (e (j, t))) =
    ip (fun j => Pop Φ (e (j, t))) (fun j => Ψ (e (j, t)))
  rw [hPop_e Ψ t, hPop_e Φ t, ip_symP_right]

lemma Pop_idem (Φ : Pkt4) : Pop (Pop Φ) = Pop Φ := by
  funext idx; unfold Pop
  have h : (fun j : Fin 4 → Fin 8 =>
      symP (fun j' : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j',
        fun p => eSplit22.symm (e4.symm j, fun q => idx ⟨q.val + 2, by omega⟩) ⟨p.val + 2, by omega⟩)))
        (e4 fun p => eSplit22.symm (e4.symm j, fun q => idx ⟨q.val + 2, by omega⟩) ⟨p.val, by omega⟩)) =
      symP (fun j' : Fin 4 → Fin 8 => Φ (eSplit22.symm (e4.symm j', fun q => idx ⟨q.val + 2, by omega⟩))) := by
    funext j
    have ht : (fun p : Fin 2 => eSplit22.symm (e4.symm j, fun q => idx ⟨q.val + 2, by omega⟩)
        ⟨p.val + 2, by omega⟩) = fun q => idx ⟨q.val + 2, by omega⟩ := by
      funext p r; simp only [eSplit22, Equiv.coe_fn_symm_mk]
      have h2 : ¬ (p.val + 2 < 2) := by omega
      rw [dif_neg h2]
      have hp' : (⟨p.val + 2 - 2 + 2, by omega⟩ : Fin 4) = ⟨p.val + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hp']
    have hh : (fun p : Fin 2 => eSplit22.symm (e4.symm j, fun q => idx ⟨q.val + 2, by omega⟩)
        ⟨p.val, by omega⟩) = e4.symm j := by
      funext p r; simp only [eSplit22, Equiv.coe_fn_symm_mk, dif_pos p.isLt]
    rw [ht, hh, e4.apply_symm_apply]
  rw [h, symP_idem]

lemma ip_Pop_self (Φ : Pkt4) : ip Φ (Pop Φ) = (normSq (Pop Φ) : ℂ) := by
  rw [← ip_self, ← ip_Pop_right, Pop_idem]

lemma ip_P'op_right (Φ Ψ : Pkt4) : ip Φ (P'op Ψ) = ip (P'op Φ) Ψ := by
  have hs : s02.symm = s02 := by decide
  unfold P'op
  rw [ip_pktAct_right, hs, ip_Pop_right, ip_pktAct_right, hs]

lemma ip_X3_right (Φ Ψ : Pkt4) : ip Φ (X3 Ψ) = ip (X3 Φ) Ψ := by
  unfold X3
  rw [ip_sub_right, ip_sub_left, ip_smul_right, ip_smul_right, ip_smul_left, ip_smul_left,
      ip_E3_right, ip_Fop_right]
  simp

lemma ip_DeltaOp_right (Φ Ψ : Pkt4) : ip Φ (DeltaOp Ψ) = ip (DeltaOp Φ) Ψ := by
  unfold DeltaOp
  rw [ip_sub_right, ip_sub_right, ip_sub_left, ip_sub_left, ip_smul_right, ip_smul_left,
      ip_Hop_right, ip_P'op_right, ip_Hop_right,
      ip_Pop_right, ip_gop_right, ip_Hop_right,
      ip_Hop_right, ip_gop_right, ip_Pop_right]
  simp; ring

lemma ip_Bop_right (Φ Ψ : Pkt4) : ip Φ (Bop Ψ) = ip (Bop Φ) Ψ := by
  unfold Bop
  rw [ip_add_right, ip_add_left, ip_smul_right, ip_smul_left, ip_X3_right, ip_DeltaOp_right]
  simp

lemma ip_Cop_right (Φ Ψ : Pkt4) : ip Φ (Cop Ψ) = ip (Cop Φ) Ψ := by
  unfold Cop
  rw [ip_sub_right, ip_sub_left, ip_smul_right, ip_smul_left, ip_Bop_right, ip_X3_right]
  simp

def liftPerm6 (ρ : Perm (Fin 6)) : Perm (Fin 8) where
  toFun := fun k => if hk : k.val < 6 then ⟨(ρ ⟨k.val, hk⟩).val, by omega⟩ else k
  invFun := fun k => if hk : k.val < 6 then ⟨(ρ.symm ⟨k.val, hk⟩).val, by omega⟩ else k
  left_inv := fun k => by
    dsimp only; by_cases hk : k.val < 6
    · rw [dif_pos hk]; rw [dif_pos (ρ ⟨k.val, hk⟩).isLt]; ext; simp
    · rw [dif_neg hk, dif_neg hk]
  right_inv := fun k => by
    dsimp only; by_cases hk : k.val < 6
    · rw [dif_pos hk]; rw [dif_pos (ρ.symm ⟨k.val, hk⟩).isLt]; ext; simp
    · rw [dif_neg hk, dif_neg hk]

def liftPerm4 (ρ : Perm (Fin 4)) : Perm (Fin 6) where
  toFun := fun k => if hk : k.val < 4 then ⟨(ρ ⟨k.val, hk⟩).val, by omega⟩ else k
  invFun := fun k => if hk : k.val < 4 then ⟨(ρ.symm ⟨k.val, hk⟩).val, by omega⟩ else k
  left_inv := fun k => by
    dsimp only; by_cases hk : k.val < 4
    · rw [dif_pos hk]; rw [dif_pos (ρ ⟨k.val, hk⟩).isLt]; ext; simp
    · rw [dif_neg hk, dif_neg hk]
  right_inv := fun k => by
    dsimp only; by_cases hk : k.val < 4
    · rw [dif_pos hk]; rw [dif_pos (ρ.symm ⟨k.val, hk⟩).isLt]; ext; simp
    · rw [dif_neg hk, dif_neg hk]

lemma E4_E3 (Φ : Pkt4) : E4 (E3 Φ) = E4 Φ := by
  funext idx; unfold E4 E3 symP
  simp only [Function.comp_apply]
  have hinner : ∀ τ : Perm (Fin 8),
      ((Nat.factorial 6 : ℝ) : ℂ)⁻¹ *
        ∑ ρ : Perm (Fin 6), Φ (eSplit31.symm (e6.symm (e6 (fun p => e8.symm (e8 idx ∘ ⇑τ) p.castSucc) ∘ ⇑ρ),
          e8.symm (e8 idx ∘ ⇑τ) 3)) =
      ((Nat.factorial 6 : ℝ) : ℂ)⁻¹ *
        ∑ ρ : Perm (Fin 6), (Φ ∘ e8.symm) (e8 idx ∘ ⇑(τ * liftPerm6 ρ)) := fun τ => by
    apply congrArg (((Nat.factorial 6 : ℝ) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Function.comp_apply]; congr 1; funext p r
    have hp := p.isLt; have hr := r.isLt
    by_cases h3 : p.val < 3
    · have hlt : 2 * p.val + r.val < 6 := by omega
      have hρ := (ρ ⟨2 * p.val + r.val, hlt⟩).isLt
      simp only [eSplit31, Equiv.coe_fn_symm_mk, dif_pos h3, e6, e8, Equiv.coe_fn_mk,
        Function.comp_apply, Equiv.Perm.mul_apply, liftPerm6, dif_pos hlt]
      have harg : (⟨2 * (⟨(ρ ⟨2 * p.val + r.val, hlt⟩).val / 2, by omega⟩ : Fin 3).castSucc.val +
          (ρ ⟨2 * p.val + r.val, hlt⟩).val % 2, by omega⟩ : Fin 8) =
          ⟨(ρ ⟨2 * p.val + r.val, hlt⟩).val, by omega⟩ := Fin.ext (by dsimp; omega)
      exact congrArg (fun k => e8 idx (τ k)) harg
    · have hp3 : p = 3 := Fin.ext (by omega)
      subst hp3
      have hge : ¬ (2 * (3 : Fin 4).val + r.val < 6) := by simp
      have h3not : ¬ ((3 : Fin 4).val < 3) := by simp
      simp only [eSplit31, Equiv.coe_fn_symm_mk, dif_neg h3not, e8, Equiv.coe_fn_mk,
        Function.comp_apply, Equiv.Perm.mul_apply, liftPerm6, dif_neg hge]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_eq : ∀ ρ : Perm (Fin 6),
      (∑ τ : Perm (Fin 8), (Φ ∘ e8.symm) (e8 idx ∘ ⇑(τ * liftPerm6 ρ))) =
      ∑ τ : Perm (Fin 8), (Φ ∘ e8.symm) (e8 idx ∘ ⇑τ) := fun ρ =>
    Equiv.sum_comp (Equiv.mulRight (liftPerm6 ρ)) (fun τ => (Φ ∘ e8.symm) (e8 idx ∘ ⇑τ))
  simp_rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Complex.ofReal_natCast]
  have hne : ((Nat.factorial 6 : ℝ) : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  field_simp [hne]; rfl

lemma E3_Pop (Φ : Pkt4) : E3 (Pop Φ) = E3 Φ := by
  funext idx; unfold E3 Pop symP
  have hinner : ∀ τ : Perm (Fin 6),
      ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
        ∑ ρ : Perm (Fin 4), Φ (eSplit22.symm (e4.symm (e4 (fun p => eSplit31.symm
          (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑τ), idx 3) ⟨p.val, by omega⟩) ∘ ⇑ρ),
          fun p => eSplit31.symm (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑τ), idx 3) ⟨p.val + 2, by omega⟩)) =
      ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
        ∑ ρ : Perm (Fin 4), Φ (eSplit31.symm (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑(τ * liftPerm4 ρ)), idx 3)) := fun τ => by
    apply congrArg (((Nat.factorial 4 : ℝ) : ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun ρ _ => ?_
    congr 1; funext p r
    have hp := p.isLt; have hr := r.isLt
    by_cases h2 : p.val < 2
    · have h3 : p.val < 3 := by omega
      have h4 : 2 * p.val + r.val < 4 := by omega
      have hρ := (ρ ⟨2 * p.val + r.val, h4⟩).isLt
      have hρlt : (ρ ⟨2 * p.val + r.val, h4⟩).val / 2 < 3 := by omega
      simp only [eSplit22, eSplit31, e4, e6, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
        dif_pos h2, dif_pos h3, dif_pos h4, dif_pos hρlt, Function.comp_apply,
        Equiv.Perm.mul_apply, liftPerm4]
      have harg : (⟨2 * ((ρ ⟨2 * p.val + r.val, h4⟩).val / 2) + (ρ ⟨2 * p.val + r.val, h4⟩).val % 2,
          by omega⟩ : Fin 6) = ⟨(ρ ⟨2 * p.val + r.val, h4⟩).val, by omega⟩ := Fin.ext (by dsimp; omega)
      exact congrArg (fun k => e6 (fun q => idx q.castSucc) (τ k)) harg
    · by_cases h3 : p.val < 3
      · have h4 : ¬ (2 * p.val + r.val < 4) := by omega
        have hlt3 : (p.val - 2 + 2) < 3 := by omega
        simp only [eSplit22, eSplit31, e6, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
          dif_neg h2, dif_pos h3, dif_neg h4, dif_pos hlt3, Function.comp_apply,
          Equiv.Perm.mul_apply, liftPerm4]
        have harg : (⟨2 * (p.val - 2 + 2) + r.val, by omega⟩ : Fin 6) =
            ⟨2 * p.val + r.val, by omega⟩ := Fin.ext (by dsimp; omega)
        exact congrArg (fun k => e6 (fun q => idx q.castSucc) (τ k)) harg
      · have hge3 : ¬ (p.val - 2 + 2 < 3) := by omega
        simp only [eSplit22, eSplit31, Equiv.coe_fn_symm_mk, dif_neg h2, dif_neg h3, dif_neg hge3]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_eq : ∀ ρ : Perm (Fin 4),
      (∑ τ : Perm (Fin 6), Φ (eSplit31.symm (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑(τ * liftPerm4 ρ)), idx 3))) =
      ∑ τ : Perm (Fin 6), Φ (eSplit31.symm (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑τ), idx 3)) := fun ρ =>
    Equiv.sum_comp (Equiv.mulRight (liftPerm4 ρ)) (fun τ =>
      Φ (eSplit31.symm (e6.symm (e6 (fun q => idx q.castSucc) ∘ ⇑τ), idx 3)))
  simp_rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Complex.ofReal_natCast]
  have hne : ((Nat.factorial 4 : ℝ) : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  field_simp [hne]

lemma Qop_Fop (Φ : Pkt4) : Qop (Fop Φ) = Qop Φ := by
  unfold Qop X4
  have hE4 : E4 (Fop Φ) = E4 Φ := by
    unfold Fop; simp only [E4]
    have hlin : ∀ (s : Finset (Perm (Fin 3))) (f : Perm (Fin 3) → Pkt4),
        E4 (∑ i ∈ s, f i) = ∑ i ∈ s, E4 (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => funext idx; simp [E4, symP]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          funext idx; unfold E4
          change symP ((f a ∘ e8.symm) + ((∑ x ∈ s, f x) ∘ e8.symm)) _ = _
          rw [symP_add]; rfl
    have hsm : ∀ (c : ℂ) (Ψ : Pkt4), E4 (c • Ψ) = c • E4 Ψ := fun c Ψ => by
      funext idx; unfold E4
      change symP (c • (Ψ ∘ e8.symm)) _ = _
      rw [symP_smul]; rfl
    change E4 ((6 : ℂ)⁻¹ • ∑ ρ : Perm (Fin 3), pktAct (embed3 ρ) Φ) = E4 Φ
    rw [hsm, hlin]
    simp_rw [E4_pktAct, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring
  have hR4 : R4 (Fop Φ) = R4 Φ := by
    unfold Fop
    have hlin : ∀ (s : Finset (Perm (Fin 3))) (f : Perm (Fin 3) → Pkt4),
        R4 (∑ i ∈ s, f i) = ∑ i ∈ s, R4 (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => funext idx; simp [R4, pktAct]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          unfold R4; simp_rw [pktAct_add, Finset.sum_add_distrib, smul_add]
    have hsm : ∀ (c : ℂ) (Ψ : Pkt4), R4 (c • Ψ) = c • R4 Ψ := fun c Ψ => by
      unfold R4; simp_rw [pktAct_smul]; rw [← Finset.smul_sum, smul_comm]
    rw [hsm, hlin]
    simp_rw [R4_pktAct, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring
  rw [hE4, hR4, X3_Fop, Fop_idem]

lemma Fop_Qop (Φ : Pkt4) : Fop (Qop Φ) = Qop Φ := by
  have hFE4 : Fop (E4 Φ) = E4 Φ := by
    unfold Fop; simp_rw [pktAct_E4, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring
  have hFR4 : Fop (R4 Φ) = R4 Φ := by
    unfold Fop; simp_rw [pktAct_R4, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring
  unfold Qop X4
  rw [Fop_sub, Fop_add, Fop_sub, Fop_sub, Fop_smul, Fop_smul, Fop_smul,
      hFE4, hFR4, Fop_X3, Fop_idem, Fop_idem]

lemma ip_Qop_Fop (Φ : Pkt4) : ip Φ (Qop Φ) = ip (Fop Φ) (Qop (Fop Φ)) := by
  rw [Qop_Fop, ← ip_Fop_right, Fop_Qop]

/-! ### Permanent Bridge (`pktProd4` and `X4`) -/

def symProd2 (u v : Vec) : Tensor 2 := fun j => u (j 0) * v (j 1) + v (j 0) * u (j 1)

lemma symProd2_isSym (u v : Vec) : IsSym (symProd2 u v) := by
  intro σ j
  have hS2 : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    have : σ ∈ ({1, Equiv.swap 0 1} : Finset (Perm (Fin 2))) := by
      have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [← h]; exact Finset.mem_univ σ
    simpa using this
  rcases hS2 with rfl | rfl
  · rfl
  · simp [symProd2]; ring

def pktProd4 (F : Fin 4 → Tensor 2) : Pkt4 := fun idx => ∏ p : Fin 4, F p (idx p)

lemma ip_pktProd4 (F G : Fin 4 → Tensor 2) :
    ip (pktProd4 F) (pktProd4 G) = ∏ p : Fin 4, ip (F p) (G p) := by
  unfold ip pktProd4
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun p j => F p j * star (G p j))).symm

lemma pktAct_pktProd4 (π : Perm (Fin 4)) (F : Fin 4 → Tensor 2) :
    pktAct π (pktProd4 F) = pktProd4 (F ∘ ⇑π.symm) := by
  funext idx; unfold pktAct pktProd4
  simpa using (Equiv.prod_comp π (fun p => F (π.symm p) (idx p)))

lemma ip_symProd2 (u₁ v₁ u₂ v₂ : Vec) :
    ip (symProd2 u₁ v₁) (symProd2 u₂ v₂) =
      2 * (vecIP u₁ u₂ * vecIP v₁ v₂ + vecIP u₁ v₂ * vecIP v₁ u₂) := by
  let e : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
    { toFun := fun ⟨a, b⟩ => ![a, b]
      invFun := fun j => (j 0, j 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun j => by funext r; fin_cases r <;> rfl }
  unfold ip
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hexp : ∀ a b : Fin 8,
      symProd2 u₁ v₁ (e (a, b)) * star (symProd2 u₂ v₂ (e (a, b))) =
      (u₁ a * star (u₂ a)) * (v₁ b * star (v₂ b)) +
      (u₁ a * star (v₂ a)) * (v₁ b * star (u₂ b)) +
      (v₁ a * star (u₂ a)) * (u₁ b * star (v₂ b)) +
      (v₁ a * star (v₂ a)) * (u₁ b * star (u₂ b)) := fun a b => by
    simp only [symProd2, e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, star_add, star_mul']
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  unfold vecIP
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma ip_symProd2_gram (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (w : Fin 4 → Fin 2 → Vec)
    (hA : ∀ (p q : Fin 4) (r s : Fin 2), vecIP (w p r) (w q s) = A (p, r) (q, s))
    (p q : Fin 4) :
    ip (symProd2 (w p 0) (w p 1)) (symProd2 (w q 0) (w q 1)) =
      2 * blockPermanentMatrix A p q := by
  rw [ip_symProd2, hA, hA, hA, hA]
  unfold blockPermanentMatrix Matrix.permanent block
  have hS2 : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hS2, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

lemma ip_R4_pktProd4 (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (w : Fin 4 → Fin 2 → Vec)
    (hA : ∀ (p q : Fin 4) (r s : Fin 2), vecIP (w p r) (w q s) = A (p, r) (q, s)) :
    let F : Fin 4 → Tensor 2 := fun p => symProd2 (w p 0) (w p 1)
    (24 : ℂ) * ip (pktProd4 F) (R4 (pktProd4 F)) = 16 * Matrix.permanent (blockPermanentMatrix A) := by
  intro F
  unfold R4
  rw [ip_smul_right, ip_sum_right]
  have h24 : (24 : ℂ) * star ((24 : ℂ)⁻¹) = 1 := by simp
  rw [← mul_assoc, h24, one_mul]
  simp_rw [pktAct_pktProd4, ip_pktProd4, Function.comp_apply, F, ip_symProd2_gram A w hA,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum]
  have hpow : (2 : ℂ) ^ 4 = 16 := by norm_num
  rw [hpow]; congr 1
  unfold Matrix.permanent
  refine Finset.sum_congr rfl fun π _ => ?_
  simpa using (Equiv.prod_comp π (fun p => blockPermanentMatrix A p (π.symm p))).symm

lemma ip_E4_pktProd4 (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (w : Fin 4 → Fin 2 → Vec)
    (hA : ∀ (p q : Fin 4) (r s : Fin 2), vecIP (w p r) (w q s) = A (p, r) (q, s)) :
    let F : Fin 4 → Tensor 2 := fun p => symProd2 (w p 0) (w p 1)
    (2520 : ℂ) * ip (pktProd4 F) (E4 (pktProd4 F)) = 16 * Matrix.permanent A := by
  intro F
  let u : Fin 8 → Vec := fun k => w ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
  let tU : Tensor 8 := fun j => ∏ k : Fin 8, u k (j k)
  have hdecomp : (pktProd4 F) ∘ e8.symm =
      ∑ τ : Fin 4 → Perm (Fin 2),
        fun j : Fin 8 → Fin 8 =>
          ∏ k : Fin 8, u ⟨2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val, by omega⟩ (j k) := by
    funext j
    simp only [Function.comp_apply, pktProd4, F, symProd2, Finset.sum_apply]
    have hfac : ∀ p : Fin 4,
        w p 0 (e8.symm j p 0) * w p 1 (e8.symm j p 1) +
        w p 1 (e8.symm j p 0) * w p 0 (e8.symm j p 1) =
        ∑ s : Perm (Fin 2), ∏ r : Fin 2, w p (s r) (e8.symm j p r) := fun p => by
      have hS2 : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [hS2, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Fin.prod_univ_two]
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    let eidx : Fin 4 × Fin 2 ≃ Fin 8 :=
      { toFun := fun ⟨p, r⟩ => ⟨2 * p.val + r.val, by omega⟩
        invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
        left_inv := fun ⟨p, r⟩ => by
          have hp := p.isLt; have hr := r.isLt
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun k => Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp eidx]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun r _ => ?_
    have hp := p.isLt; have hr := r.isLt
    have h1 : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * p.val + r.val) % 2, by omega⟩ : Fin 2) = r := Fin.ext (by dsimp; omega)
    have ht := (τ p r).isLt
    simp only [eidx, Equiv.coe_fn_mk, e8, Equiv.coe_fn_symm_mk, u]
    have h1' : (⟨(2 * ((2 * p.val + r.val) / 2) + (τ ⟨(2 * p.val + r.val) / 2, by omega⟩
        ⟨(2 * p.val + r.val) % 2, by omega⟩).val) / 2, by omega⟩ : Fin 4) = p := by
      ext; dsimp only; rw [h1, h2]; omega
    have h2' : (⟨(2 * ((2 * p.val + r.val) / 2) + (τ ⟨(2 * p.val + r.val) / 2, by omega⟩
        ⟨(2 * p.val + r.val) % 2, by omega⟩).val) % 2, by omega⟩ : Fin 2) = τ p r := by
      ext; dsimp only; rw [h1, h2]; omega
    rw [h1', h2']
  have hsym_eq : symP ((pktProd4 F) ∘ e8.symm) = (16 : ℂ) • symP tU := by
    rw [hdecomp]
    have hsum : ∀ (s : Finset (Fin 4 → Perm (Fin 2))) (f : (Fin 4 → Perm (Fin 2)) → Tensor 8),
        symP (∑ i ∈ s, f i) = ∑ i ∈ s, symP (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => funext j; simp [symP]
      | insert a s ha ih => rw [Finset.sum_insert ha, symP_add, ih, Finset.sum_insert ha]
    rw [hsum]
    have hterm : ∀ τ : Fin 4 → Perm (Fin 2),
        symP (fun j : Fin 8 → Fin 8 =>
          ∏ k : Fin 8, u ⟨2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val, by omega⟩ (j k)) =
        symP tU := fun τ => by
      let γ : Perm (Fin 8) :=
        { toFun := fun k => ⟨2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val, by omega⟩
          invFun := fun k => ⟨2 * (k.val / 2) + ((τ ⟨k.val / 2, by omega⟩).symm ⟨k.val % 2, by omega⟩).val, by omega⟩
          left_inv := fun k => by
            have hk := k.isLt; have ht := (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).isLt
            have h1 : (⟨(2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val) / 2, by omega⟩ : Fin 4) =
                ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨(2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val) % 2, by omega⟩ : Fin 2) =
                τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩ := Fin.ext (by dsimp; omega)
            ext; dsimp only; rw [h1, h2, Equiv.symm_apply_apply]; dsimp; omega
          right_inv := fun k => by
            have hk := k.isLt; have ht := ((τ ⟨k.val / 2, by omega⟩).symm ⟨k.val % 2, by omega⟩).isLt
            have h1 : (⟨(2 * (k.val / 2) + ((τ ⟨k.val / 2, by omega⟩).symm ⟨k.val % 2, by omega⟩).val) / 2, by omega⟩ : Fin 4) =
                ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨(2 * (k.val / 2) + ((τ ⟨k.val / 2, by omega⟩).symm ⟨k.val % 2, by omega⟩).val) % 2, by omega⟩ : Fin 2) =
                (τ ⟨k.val / 2, by omega⟩).symm ⟨k.val % 2, by omega⟩ := Fin.ext (by dsimp; omega)
            ext; dsimp only; rw [h1, h2, Equiv.apply_symm_apply]; dsimp; omega }
      have hfn : (fun j : Fin 8 → Fin 8 =>
          ∏ k : Fin 8, u ⟨2 * (k.val / 2) + (τ ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩).val, by omega⟩ (j k)) =
          fun j => tU (j ∘ ⇑γ.symm) := by
        funext j; dsimp only [tU, Function.comp_apply]
        calc ∏ k : Fin 8, u (γ k) (j k)
            = ∏ k : Fin 8, u (γ k) (j (γ.symm (γ k))) :=
                Finset.prod_congr rfl fun k _ => by rw [γ.symm_apply_apply]
          _ = ∏ k : Fin 8, u k (j (γ.symm k)) :=
                Equiv.prod_comp γ (fun k => u k (j (γ.symm k)))
      rw [hfn]
      funext j; unfold symP; congr 1
      exact Equiv.sum_comp (Equiv.mulRight γ.symm) (fun σ => tU (j ∘ ⇑σ))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_perm,
      Fintype.card_fin]
    funext j; simp only [nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]
  have hip_tU : ip tU (symP tU) = ((Nat.factorial 8 : ℝ) : ℂ)⁻¹ * Matrix.permanent A := by
    have hfac : star (((Nat.factorial 8 : ℝ) : ℂ)⁻¹) = ((Nat.factorial 8 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hsym_smul : symP tU = ((Nat.factorial 8 : ℝ) : ℂ)⁻¹ • (fun j => ∑ σ : Perm (Fin 8), tU (j ∘ ⇑σ)) := rfl
    rw [hsym_smul, ip_smul_right, hfac]
    have hsum : ip tU (fun j => ∑ σ : Perm (Fin 8), tU (j ∘ ⇑σ)) =
        ∑ σ : Perm (Fin 8), ip tU (fun j => tU (j ∘ ⇑σ)) := by
      unfold ip; simp_rw [star_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsum]; congr 1
    have hterm : ∀ σ : Perm (Fin 8), ip tU (fun j => tU (j ∘ ⇑σ)) =
        ∏ k : Fin 8, vecIP (u k) (u (σ.symm k)) := fun σ => by
      unfold ip tU
      have hre : ∀ j : Fin 8 → Fin 8,
          (∏ k : Fin 8, u k (j k)) * star (∏ k : Fin 8, u k (j (σ k))) =
          ∏ k : Fin 8, (u k (j k) * star (u (σ.symm k) (j k))) := fun j => by
        rw [star_prod]
        have hcomp : (∏ k : Fin 8, star (u k (j (σ k)))) =
            ∏ k : Fin 8, star (u (σ.symm k) (j k)) := by
          calc ∏ k : Fin 8, star (u k (j (σ k)))
              = ∏ k : Fin 8, star (u (σ.symm (σ k)) (j (σ k))) :=
                  Finset.prod_congr rfl fun k _ => by rw [σ.symm_apply_apply]
            _ = ∏ k : Fin 8, star (u (σ.symm k) (j k)) :=
                  Equiv.prod_comp σ (fun k => star (u (σ.symm k) (j k)))
        rw [hcomp, ← Finset.prod_mul_distrib]
      exact (Finset.sum_congr rfl fun j _ => hre j).trans
        (Fintype.prod_sum (fun k c => u k c * star (u (σ.symm k) c))).symm
    simp_rw [hterm]
    let eidx : Fin 4 × Fin 2 ≃ Fin 8 :=
      { toFun := fun ⟨p, r⟩ => ⟨2 * p.val + r.val, by omega⟩
        invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
        left_inv := fun ⟨p, r⟩ => by
          have hp := p.isLt; have hr := r.isLt
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun k => Fin.ext (by dsimp; omega) }
    unfold Matrix.permanent
    rw [← Equiv.sum_comp (Equiv.permCongr eidx)
      (fun σ : Perm (Fin 8) => ∏ k : Fin 8, vecIP (u k) (u (σ.symm k)))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.prod_comp eidx]
    have hprod : (∏ x : Fin 4 × Fin 2, vecIP (u (eidx x)) (u (((Equiv.permCongr eidx) τ).symm (eidx x)))) =
        ∏ x : Fin 4 × Fin 2, A x (τ.symm x) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rcases x with ⟨p, r⟩
      have hinv : ((Equiv.permCongr eidx) τ).symm (eidx (p, r)) = eidx (τ.symm (p, r)) := by
        change eidx (τ.symm (eidx.symm (eidx (p, r)))) = eidx (τ.symm (p, r))
        rw [eidx.symm_apply_apply]
      rw [hinv]
      have hu_eq : ∀ q s, u (eidx (q, s)) = w q s := fun q s => by
        have hq := q.isLt; have hs := s.isLt
        simp only [u, eidx, Equiv.coe_fn_mk]
        have h1 : (⟨(2 * q.val + s.val) / 2, by omega⟩ : Fin 4) = q := Fin.ext (by dsimp; omega)
        have h2 : (⟨(2 * q.val + s.val) % 2, by omega⟩ : Fin 2) = s := Fin.ext (by dsimp; omega)
        rw [h1, h2]
      rcases hτ : τ.symm (p, r) with ⟨q, s⟩
      rw [hu_eq p r, hu_eq q s, hA]
    rw [hprod]
    simpa using (Equiv.prod_comp τ (fun x => A x (τ.symm x))).symm
  calc (2520 : ℂ) * ip (pktProd4 F) (E4 (pktProd4 F))
      = (2520 : ℂ) * ip ((pktProd4 F) ∘ e8.symm) (symP ((pktProd4 F) ∘ e8.symm)) := by
          apply congrArg ((2520 : ℂ) * ·)
          unfold E4
          have h1 : pktProd4 F = ((pktProd4 F) ∘ e8.symm) ∘ e8 := by funext idx; simp
          conv_lhs => rw [h1]
          exact ip_comp_equiv e8 _ _
    _ = (2520 : ℂ) * ip (symP ((pktProd4 F) ∘ e8.symm)) (symP ((pktProd4 F) ∘ e8.symm)) := by
          rw [← ip_symP_right, symP_idem]
    _ = (2520 : ℂ) * ((16 : ℂ) * star (16 : ℂ) * ip (symP tU) (symP tU)) := by
          rw [hsym_eq, ip_smul_left, ip_smul_right]; ring
    _ = (2520 : ℂ) * (256 * ip tU (symP tU)) := by
          rw [← ip_symP_right, symP_idem]
          have h16 : (16 : ℂ) * star (16 : ℂ) = 256 := by norm_num
          rw [h16]
    _ = 16 * Matrix.permanent A := by
          rw [hip_tU]; norm_num [Nat.factorial]; ring

lemma ip_X4_pktProd4 (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (w : Fin 4 → Fin 2 → Vec)
    (hA : ∀ (p q : Fin 4) (r s : Fin 2), vecIP (w p r) (w q s) = A (p, r) (q, s)) :
    let F : Fin 4 → Tensor 2 := fun p => symProd2 (w p 0) (w p 1)
    ip (pktProd4 F) (X4 (pktProd4 F)) =
      16 * (Matrix.permanent A - Matrix.permanent (blockPermanentMatrix A)) := by
  intro F
  unfold X4
  rw [ip_sub_right, ip_smul_right, ip_smul_right]
  have h1 : star (2520 : ℂ) = 2520 := by simp
  have h2 : star (24 : ℂ) = 24 := by simp
  rw [h1, h2, ip_E4_pktProd4 A w hA, ip_R4_pktProd4 A w hA]
  ring

/-! ### The 7-Term Cut Identity for `Q` on `F`-invariant factored tensors `Ψ ⊗ D` -/

def mkPkt4 (Ψ : Pkt3) (D : Tensor 2) : Pkt4 :=
  fun idx => Ψ (fun p => idx p.castSucc) * D (idx 3)

def IsPkt3Sym (Ψ : Pkt3) : Prop :=
  (∀ (ρ : Perm (Fin 3)) (f : Fin 3 → Fin 2 → Fin 8), Ψ (f ∘ ⇑ρ) = Ψ f) ∧
  (∀ (p : Fin 3) (σ : Perm (Fin 2)) (f : Fin 3 → Fin 2 → Fin 8),
    Ψ (fun q => if q = p then f q ∘ ⇑σ else f q) = Ψ f)

def swap22 : Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv := fun k => by fin_cases k <;> rfl
  right_inv := fun k => by fin_cases k <;> rfl

lemma pktAct_embed3_mkPkt4 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) (ρ : Perm (Fin 3)) :
    pktAct (embed3 ρ) (mkPkt4 Ψ D) = mkPkt4 Ψ D := by
  funext idx; simp only [pktAct, mkPkt4, Function.comp_apply]
  have h3 : embed3 ρ 3 = 3 := by simp [embed3]
  have hhead : (fun p : Fin 3 => idx (embed3 ρ p.castSucc)) = (fun p : Fin 3 => idx p.castSucc) ∘ ⇑ρ := by
    funext p
    simp only [embed3, Equiv.coe_fn_mk, Fin.val_castSucc, dif_pos p.isLt, Function.comp_apply]
    rfl
  rw [h3, hhead, hΨ.1 ρ]

lemma Fop_mkPkt4 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) :
    Fop (mkPkt4 Ψ D) = mkPkt4 Ψ D := by
  unfold Fop
  simp_rw [pktAct_embed3_mkPkt4 hΨ D, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  funext idx; simp only [Pi.smul_apply, smul_eq_mul]; norm_num [Nat.factorial]; ring

lemma normSq_mkPkt4 (Ψ : Pkt3) (D : Tensor 2) :
    normSq (mkPkt4 Ψ D) = normSq Ψ * normSq D := by
  unfold normSq mkPkt4
  rw [← Equiv.sum_comp eSplit31.symm, Fintype.sum_prod_type]
  have hterm : ∀ (f : Fin 3 → Fin 2 → Fin 8) (d : Fin 2 → Fin 8),
      Complex.normSq (Ψ (fun p => eSplit31.symm (f, d) p.castSucc) * D (eSplit31.symm (f, d) 3)) =
      Complex.normSq (Ψ f) * Complex.normSq (D d) := fun f d => by
    have h1 : (fun p : Fin 3 => eSplit31.symm (f, d) p.castSucc) = f := by
      funext p r; simp [eSplit31, Fin.castSucc, p.isLt]
    have h2 : eSplit31.symm (f, d) 3 = d := by simp [eSplit31]
    rw [h1, h2, Complex.normSq_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

noncomputable def A3of (Ψ : Pkt3) : Tensor 6 := symP (Ψ ∘ e6.symm)

noncomputable def A2of (Ψ : Pkt3) (s : Fin 2 → Fin 8) : Tensor 4 :=
  symP (fun j : Fin 4 → Fin 8 => Ψ (fun p : Fin 3 =>
    if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else s))

def A1of (Ψ : Pkt3) (i₀ s : Fin 2 → Fin 8) : Tensor 2 :=
  fun j => Ψ (fun p : Fin 3 => if p = 0 then i₀ else if p = 1 then j else s)

lemma A1of_isSym {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (i₀ s : Fin 2 → Fin 8) :
    IsSym (A1of Ψ i₀ s) := by
  intro σ j; unfold A1of
  have h := hΨ.2 1 σ (fun p : Fin 3 => if p = 0 then i₀ else if p = 1 then j else s)
  convert h using 2
  funext q; fin_cases q <;> rfl

noncomputable def V1of (Ψ : Pkt3) (D : Tensor 2) : Tensor 6 := c1 (A3of Ψ) D
noncomputable def vof (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 := c2 (A3of Ψ) D

noncomputable def W1of (Ψ : Pkt3) (D : Tensor 2) : (Fin 2 → Fin 8) × (Fin 4 → Fin 8) → ℂ :=
  fun ⟨s, j⟩ => c1 (A2of Ψ s) D j

noncomputable def wof (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 :=
  fun j => c2 (A2of Ψ (e4.symm j 1)) D (e4.symm j 0)

noncomputable def U1of (Ψ : Pkt3) (D : Tensor 2) : (Fin 4 → Fin 8) × (Fin 8 × Fin 8) → ℂ :=
  fun ⟨k4, r, d⟩ => c1 (A1of Ψ (e4.symm k4 0) (e4.symm k4 1)) D ![r, d]

def uof (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 :=
  fun j => ∑ a : Fin 8, ∑ b : Fin 8,
    Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm j 0 else e4.symm j 1) *
      star (D ![a, b])

noncomputable def puof (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 := symP (uof Ψ D)
noncomputable def pwof (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 := symP (wof Ψ D)

lemma vof_isSym (Ψ : Pkt3) (D : Tensor 2) : IsSym (vof Ψ D) := by
  intro σ idx; unfold vof c2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  let τ : Perm (Fin 6) :=
    { toFun := fun k => if h0 : k.val = 0 then 0 else if h1 : k.val = 1 then 1
        else ⟨(σ ⟨k.val - 2, by omega⟩).val + 2, by omega⟩
      invFun := fun k => if h0 : k.val = 0 then 0 else if h1 : k.val = 1 then 1
        else ⟨(σ.symm ⟨k.val - 2, by omega⟩).val + 2, by omega⟩
      left_inv := fun k => by
        dsimp only; have hk := k.isLt
        by_cases h0 : k.val = 0
        · rw [dif_pos h0]; ext; simp [h0]
        · rw [dif_neg h0]
          by_cases h1 : k.val = 1
          · rw [dif_pos h1]; ext; simp [h1]
          · rw [dif_neg h1]
            have hσ := (σ ⟨k.val - 2, by omega⟩).isLt
            have h0' : ¬ ((σ ⟨k.val - 2, by omega⟩).val + 2 = 0) := by omega
            have h1' : ¬ ((σ ⟨k.val - 2, by omega⟩).val + 2 = 1) := by omega
            simp only [dif_neg h0', dif_neg h1']
            have heq : (⟨(σ ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) =
                σ ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            ext; dsimp only; rw [heq, σ.symm_apply_apply]; dsimp; omega
      right_inv := fun k => by
        dsimp only; have hk := k.isLt
        by_cases h0 : k.val = 0
        · rw [dif_pos h0]; ext; simp [h0]
        · rw [dif_neg h0]
          by_cases h1 : k.val = 1
          · rw [dif_pos h1]; ext; simp [h1]
          · rw [dif_neg h1]
            have hσ := (σ.symm ⟨k.val - 2, by omega⟩).isLt
            have h0' : ¬ ((σ.symm ⟨k.val - 2, by omega⟩).val + 2 = 0) := by omega
            have h1' : ¬ ((σ.symm ⟨k.val - 2, by omega⟩).val + 2 = 1) := by omega
            simp only [dif_neg h0', dif_neg h1']
            have heq : (⟨(σ.symm ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) =
                σ.symm ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            ext; dsimp only; rw [heq, σ.apply_symm_apply]; dsimp; omega }
  have hcomp : Fin.cons a (Fin.cons b (idx ∘ ⇑σ)) = (Fin.cons a (Fin.cons b idx)) ∘ ⇑τ := by
    funext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp [τ]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨r, rfl⟩
      · simp [τ]
      · simp only [Fin.cons_succ, Function.comp_apply, τ, Equiv.coe_fn_mk, Fin.val_succ]
        have h0 : ¬ (r.val + 1 + 1 = 0) := by omega
        have h1 : ¬ (r.val + 1 + 1 = 1) := by omega
        rw [dif_neg h0, dif_neg h1]
        have hsr := (σ r).isLt
        have hs : (⟨(σ ⟨r.val + 1 + 1 - 2, by omega⟩).val + 2, by omega⟩ : Fin 6) = (σ r).succ.succ := by
          ext; dsimp only
          have harg : (⟨r.val + 1 + 1 - 2, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
          rw [harg]; simp
        rw [hs, Fin.cons_succ, Fin.cons_succ]
  rw [hcomp]
  exact symP_isSym _ τ _

lemma ip_mkPkt4_s03 (Ψ : Pkt3) (D : Tensor 2) :
    ip (mkPkt4 Ψ D) (pktAct s03 (mkPkt4 Ψ D)) = (normSq (uof Ψ D) : ℂ) := by
  let e : ((Fin 2 → Fin 8) × (Fin 2 → Fin 8)) × (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
    { toFun := fun ⟨⟨d0, d3⟩, j⟩ p =>
        if p = 0 then d0 else if p = 1 then e4.symm j 0 else if p = 2 then e4.symm j 1 else d3
      invFun := fun idx => ((idx 0, idx 3), e4 (fun p => if p = 0 then idx 1 else idx 2))
      left_inv := fun ⟨⟨d0, d3⟩, j⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        have h : (fun p : Fin 2 => if p = 0 then e4.symm j 0 else e4.symm j 1) = e4.symm j := by
          funext p; fin_cases p <;> rfl
        simp [h]
      right_inv := fun idx => by
        funext p r; fin_cases p <;> fin_cases r <;> rfl }
  let e2 : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
    { toFun := fun ⟨a, b⟩ => ![a, b]
      invFun := fun d => (d 0, d 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun d => by funext r; fin_cases r <;> rfl }
  rw [← ip_self]; unfold ip
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp e2]
  simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  unfold uof
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs03 : ∀ p : Fin 4, s03 p = ![3, 1, 2, 0] p := fun p => by fin_cases p <;> decide
  have h1 : (fun p : Fin 3 => e ((![a, b], ![c, d]), j) p.castSucc) =
      fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm j 0 else e4.symm j 1 := by
    funext p; fin_cases p <;> rfl
  have h2 : (fun p : Fin 3 => (e ((![a, b], ![c, d]), j) ∘ ⇑s03) p.castSucc) =
      fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1 := by
    funext p; fin_cases p <;> simp [e, hs03]
  have h3 : e ((![a, b], ![c, d]), j) 3 = ![c, d] := rfl
  have h4 : (e ((![a, b], ![c, d]), j) ∘ ⇑s03) 3 = ![a, b] := by simp [e, hs03]
  simp only [e2, Equiv.coe_fn_mk, mkPkt4, pktAct, h1, h2, h3, h4, star_mul', star_star]
  ring

lemma ip_E4_sub_E3_mkPkt4 {Ψ : Pkt3} {D : Tensor 2} (hD : IsSym D) :
    let T := mkPkt4 Ψ D
    2520 * normSq (E4 T) - 90 * normSq (E3 T) =
      1080 * normSq (V1of Ψ D) + 1350 * normSq (vof Ψ D) := by
  intro T
  have hE3 : E3 T = mkPkt4 (A3of Ψ ∘ e6) D := by
    funext idx; unfold E3 mkPkt4 A3of; dsimp only [T, mkPkt4]
    have hfun : (fun j : Fin 6 → Fin 8 =>
        Ψ (fun p => eSplit31.symm (e6.symm j, idx 3) p.castSucc) * D (eSplit31.symm (e6.symm j, idx 3) 3)) =
        D (idx 3) • (Ψ ∘ e6.symm) := by
      funext j
      have h1 : (fun p : Fin 3 => eSplit31.symm (e6.symm j, idx 3) p.castSucc) = e6.symm j := by
        funext p r; simp [eSplit31, Fin.castSucc, p.isLt]
      have h2 : eSplit31.symm (e6.symm j, idx 3) 3 = idx 3 := by simp [eSplit31]
      simp [h1, h2, mul_comm]
    rw [hfun, symP_smul]; simp [mul_comm]
  have hE4_eq : normSq (E4 T) = normSq (symP (tProd2 (A3of Ψ) D)) := by
    rw [← E4_E3 T, hE3]
    unfold E4
    rw [normSq_comp_equiv e8]
    congr 2; funext j
    simp only [Function.comp_apply, mkPkt4, tProd2]
    have h1 : e6 (fun p : Fin 3 => e8.symm j p.castSucc) = fun k : Fin 6 => j ⟨k.val, by omega⟩ := by
      funext k; have hk := k.isLt
      simp only [e6, e8, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.val_castSucc]
      exact congrArg j (Fin.ext (by dsimp; omega))
    have h2 : e8.symm j 3 = ![j ⟨6, by omega⟩, j ⟨7, by omega⟩] := by
      funext r; fin_cases r <;> rfl
    rw [h1, h2]
  have hE3_ns : normSq (E3 T) = normSq (A3of Ψ) * normSq D := by
    rw [hE3, normSq_mkPkt4, normSq_comp_equiv e6]
  have hbs := bent_schur_2 (q := 4) (symP_isSym (Ψ ∘ e6.symm)) hD
  change (((4 + 4) * (4 + 3) : ℝ) / 2) * normSq (symP (tProd2 (A3of Ψ) D)) =
    normSq (A3of Ψ) * normSq D + 2 * ((4 + 2 : ℕ) : ℝ) * normSq (V1of Ψ D) +
    (((4 + 2) * (4 + 1) : ℝ) / 2) * normSq (vof Ψ D) at hbs
  rw [hE4_eq, hE3_ns]
  linarith

lemma ip_R4_sub_Fop_mkPkt4 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) :
    let T := mkPkt4 Ψ D
    (24 : ℂ) * ip T (R4 T) - (6 : ℂ) * ip T (Fop T) = 18 * (normSq (uof Ψ D) : ℂ) := by
  intro T
  have hF : Fop T = T := Fop_mkPkt4 hΨ D
  unfold R4
  rw [ip_smul_right, ip_sum_right, hF]
  have h24 : (24 : ℂ) * star ((24 : ℂ)⁻¹) = 1 := by simp
  rw [← mul_assoc, h24, one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin 4) => π 3 = 3)]
  have hfix : ∀ π : Perm (Fin 4), π 3 = 3 → ip T (pktAct π T) = ip T T := fun π hπ => by
    let ρ : Perm (Fin 3) :=
      { toFun := fun p => ⟨(π p.castSucc).val, by
            have hne : π p.castSucc ≠ 3 := by intro h; have := π.injective (h.trans hπ.symm); exact absurd (congrArg Fin.val this) (by have := p.isLt; simp; omega)
            have := (π p.castSucc).isLt; omega⟩
        invFun := fun p => ⟨(π.symm p.castSucc).val, by
            have hπs : π.symm 3 = 3 := by conv_lhs => rw [← hπ]; exact π.symm_apply_apply 3
            have hne : π.symm p.castSucc ≠ 3 := by intro h; have := π.symm.injective (h.trans hπs.symm); exact absurd (congrArg Fin.val this) (by have := p.isLt; simp; omega)
            have := (π.symm p.castSucc).isLt; omega⟩
        left_inv := fun p => by
          ext; dsimp only
          change (π.symm (π p.castSucc)).val = p.val; rw [π.symm_apply_apply]; rfl
        right_inv := fun p => by
          ext; dsimp only
          change (π (π.symm p.castSucc)).val = p.val; rw [π.apply_symm_apply]; rfl }
    have hpeq : π = embed3 ρ := by
      ext p; have hp := p.isLt
      by_cases h3 : p.val < 3
      · simp [embed3, h3, ρ]
      · have hp3 : p = 3 := Fin.ext (by omega)
        subst hp3; simp [embed3, hπ]
    rw [hpeq, pktAct_embed3_mkPkt4 hΨ D]
  have hmove : ∀ π : Perm (Fin 4), π 3 ≠ 3 → ip T (pktAct π T) = (normSq (uof Ψ D) : ℂ) := fun π hπ => by
    have hlt : (π 3).val < 3 := by have := (π 3).isLt; omega
    let ρ₁ : Perm (Fin 3) := Equiv.swap 0 ⟨(π 3).val, hlt⟩
    let σ : Perm (Fin 4) := s03 * (embed3 ρ₁).symm * π
    have hσ3 : σ 3 = 3 := by
      simp only [σ, Equiv.Perm.mul_apply]
      have h1 : (embed3 ρ₁).symm (π 3) = 0 := by
        apply (embed3 ρ₁).injective; rw [(embed3 ρ₁).apply_symm_apply]
        ext; simp [embed3, ρ₁, Equiv.swap_apply_left]
      rw [h1]; decide
    let ρ₂ : Perm (Fin 3) :=
      { toFun := fun p => ⟨(σ p.castSucc).val, by
            have hne : σ p.castSucc ≠ 3 := by intro h; have := σ.injective (h.trans hσ3.symm); exact absurd (congrArg Fin.val this) (by have := p.isLt; simp; omega)
            have := (σ p.castSucc).isLt; omega⟩
        invFun := fun p => ⟨(σ.symm p.castSucc).val, by
            have hσs : σ.symm 3 = 3 := by conv_lhs => rw [← hσ3]; exact σ.symm_apply_apply 3
            have hne : σ.symm p.castSucc ≠ 3 := by intro h; have := σ.symm.injective (h.trans hσs.symm); exact absurd (congrArg Fin.val this) (by have := p.isLt; simp; omega)
            have := (σ.symm p.castSucc).isLt; omega⟩
        left_inv := fun p => by
          ext; change (σ.symm (σ p.castSucc)).val = p.val; rw [σ.symm_apply_apply]; rfl
        right_inv := fun p => by
          ext; change (σ (σ.symm p.castSucc)).val = p.val; rw [σ.apply_symm_apply]; rfl }
    have hσeq : σ = embed3 ρ₂ := by
      ext p; have hp := p.isLt
      by_cases h3 : p.val < 3
      · simp [embed3, h3, ρ₂]
      · have hp3 : p = 3 := Fin.ext (by omega)
        subst hp3; simp [embed3, hσ3]
    have hπeq : π = embed3 ρ₁ * s03 * embed3 ρ₂ := by
      rw [← hσeq]; ext x
      simp only [σ, Equiv.Perm.mul_apply]
      have hs : s03 (s03 ((embed3 ρ₁).symm (π x))) = (embed3 ρ₁).symm (π x) := by
        have : s03 * s03 = 1 := by decide
        exact congrFun (congrArg DFunLike.coe this) _
      rw [hs, (embed3 ρ₁).apply_symm_apply]
    rw [hπeq, pktAct_mul, pktAct_mul, pktAct_embed3_mkPkt4 hΨ D, ip_pktAct_right]
    have hsym : (embed3 ρ₁).symm = embed3 ρ₁.symm := by
      ext p; by_cases h : p.val < 3 <;> simp [embed3, h]
    rw [hsym, pktAct_embed3_mkPkt4 hΨ D, ip_mkPkt4_s03]
  have hsum1 : ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin 4) => π 3 = 3), ip T (pktAct π T) = 6 * ip T T := by
    rw [Finset.sum_congr rfl fun π hπ => hfix π (Finset.mem_filter.mp hπ).2, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun π : Perm (Fin 4) => π 3 = 3)).card = 6 := by decide
    rw [hc]; norm_num
  have hsum2 : ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin 4) => ¬ π 3 = 3), ip T (pktAct π T) =
      18 * (normSq (uof Ψ D) : ℂ) := by
    rw [Finset.sum_congr rfl fun π hπ => hmove π (Finset.mem_filter.mp hπ).2, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun π : Perm (Fin 4) => ¬ π 3 = 3)).card = 18 := by decide
    rw [hc]; norm_num
  rw [hsum1, hsum2]; ring

lemma ip_s23_Bop_mkPkt4 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hD : IsSym D) :
    let Φ := pktAct s23 (mkPkt4 Ψ D)
    (ip Φ (Bop Φ)).re =
      8 * normSq (U1of Ψ D) + 48 * normSq (W1of Ψ D) + 36 * normSq (wof Ψ D) -
      2 * normSq (uof Ψ D) - 6 * (ip (wof Ψ D) (uof Ψ D)).re := by
  intro Φ
  let T := mkPkt4 Ψ D
  have hs23 : s23 * s23 = 1 := by decide
  have hs01_23 : s01 * s23 = s23 * s01 := by decide
  have hs01_Φ : pktAct s01 Φ = Φ := by
    change pktAct s01 (pktAct s23 T) = pktAct s23 T
    rw [← pktAct_mul, hs01_23, pktAct_mul, s01_eq_embed3, pktAct_embed3_mkPkt4 hΨ D]
  have hHop_Φ : Hop Φ = Φ := by
    unfold Hop; rw [hs01_Φ]; funext idx; simp; ring
  have hPop_Φ : ∀ idx, Pop Φ idx = A2of Ψ (idx 3) (e4 (fun p => idx ⟨p.val, by omega⟩)) * D (idx 2) := fun idx => by
    unfold Pop A2of
    have hfun : (fun j : Fin 4 → Fin 8 =>
        Φ (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩))) =
        D (idx 2) • (fun j : Fin 4 → Fin 8 => Ψ (fun p : Fin 3 =>
          if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else idx 3)) := by
      funext j
      have hs23_app : ∀ p : Fin 4, s23 p = ![0, 1, 3, 2] p := fun p => by fin_cases p <;> decide
      simp only [Φ, pktAct, mkPkt4, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩) (s23 3) = idx 2 := by
        rw [hs23_app 3]; simp [eSplit22]
      have hhead : (fun p : Fin 3 => eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩) (s23 p.castSucc)) =
          (fun p : Fin 3 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else idx 3) := by
        funext p; fin_cases p <;> simp [hs23_app, eSplit22]
      rw [h3, hhead]; ring
    rw [hfun, symP_smul]; simp [mul_comm]
  have hPop_ns : normSq (Pop Φ) = (∑ s : Fin 2 → Fin 8, normSq (A2of Ψ s)) * normSq D := by
    let e : ((Fin 4 → Fin 8) × (Fin 2 → Fin 8)) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
      { toFun := fun ⟨⟨j, d2⟩, s⟩ p =>
          if p = 0 then e4.symm j 0 else if p = 1 then e4.symm j 1 else if p = 2 then d2 else s
        invFun := fun idx => ((e4 (fun p => idx ⟨p.val, by omega⟩), idx 2), idx 3)
        left_inv := fun ⟨⟨j, d2⟩, s⟩ => by
          refine Prod.ext (Prod.ext ?_ rfl) rfl
          have : (fun p : Fin 2 => (if (⟨p.val, by omega⟩ : Fin 4) = 0 then e4.symm j 0 else if (⟨p.val, by omega⟩ : Fin 4) = 1 then e4.symm j 1 else if (⟨p.val, by omega⟩ : Fin 4) = 2 then d2 else s)) = e4.symm j := by
            funext p; fin_cases p <;> rfl
          change e4 (fun p : Fin 2 => if (⟨p.val, by omega⟩ : Fin 4) = 0 then e4.symm j 0 else if (⟨p.val, by omega⟩ : Fin 4) = 1 then e4.symm j 1 else if (⟨p.val, by omega⟩ : Fin 4) = 2 then d2 else s) = j
          rw [this, e4.apply_symm_apply]
        right_inv := fun idx => by funext p r; fin_cases p <;> fin_cases r <;> rfl }
    unfold normSq
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type, hPop_Φ]
    have hterm : ∀ s j d2,
        Complex.normSq (A2of Ψ (e ((j, d2), s) 3) (e4 fun p => e ((j, d2), s) ⟨p.val, by omega⟩) * D (e ((j, d2), s) 2)) =
        Complex.normSq (A2of Ψ s j) * Complex.normSq (D d2) := fun s j d2 => by
      have h3 : e ((j, d2), s) 3 = s := rfl
      have h2 : e ((j, d2), s) 2 = d2 := rfl
      have hh : e4 (fun p : Fin 2 => e ((j, d2), s) ⟨p.val, by omega⟩) = j := by
        have : (fun p : Fin 2 => e ((j, d2), s) ⟨p.val, by omega⟩) = e4.symm j := by
          funext p; fin_cases p <;> rfl
        rw [this, e4.apply_symm_apply]
      rw [h3, h2, hh, Complex.normSq_mul]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hE3_eq : normSq (E3 Φ) = ∑ s : Fin 2 → Fin 8, normSq (symP (tProd2 (A2of Ψ s) D)) := by
    rw [← E3_Pop Φ]
    let e : (Fin 6 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
      (e6.symm.prodCongr (Equiv.refl _)).trans eSplit31.symm
    unfold normSq
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    apply congrArg Complex.normSq; unfold E3
    have h3 : e (j, s) 3 = s := by simp [e, eSplit31]
    have hh : e6 (fun p : Fin 3 => e (j, s) p.castSucc) = j := by
      have : (fun p : Fin 3 => e (j, s) p.castSucc) = e6.symm j := by
        funext p r; simp [e, eSplit31, Fin.castSucc, p.isLt]
      rw [this, e6.apply_symm_apply]
    have hfn : (fun j' : Fin 6 → Fin 8 => Pop Φ (eSplit31.symm (e6.symm j', s))) = tProd2 (A2of Ψ s) D := by
      funext j'; rw [hPop_Φ]; unfold tProd2
      have h3' : eSplit31.symm (e6.symm j', s) 3 = s := by simp [eSplit31]
      have h2' : eSplit31.symm (e6.symm j', s) 2 = ![j' ⟨4, by omega⟩, j' ⟨5, by omega⟩] := by
        funext r; fin_cases r <;> simp [eSplit31, e6]
      have h01' : e4 (fun p : Fin 2 => eSplit31.symm (e6.symm j', s) ⟨p.val, by omega⟩) =
          fun k : Fin 4 => j' ⟨k.val, by omega⟩ := by
        funext k; fin_cases k <;> simp [e4, eSplit31, e6]
      rw [h3', h2', h01']
    rw [h3, hh, hfn]
  have hW1_ns : normSq (W1of Ψ D) = ∑ s : Fin 2 → Fin 8, normSq (c1 (A2of Ψ s) D) := by
    unfold normSq W1of; rw [Fintype.sum_prod_type]
  have hw_ns : normSq (wof Ψ D) = ∑ s : Fin 2 → Fin 8, normSq (c2 (A2of Ψ s) D) := by
    unfold normSq wof
    rw [← Equiv.sum_comp e4]
    let eswap : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 2 → Fin 2 → Fin 8) :=
      { toFun := fun ⟨s, i0⟩ p => if p = 0 then i0 else s
        invFun := fun f => (f 1, f 0)
        left_inv := fun ⟨s, i0⟩ => rfl
        right_inv := fun f => by funext p; fin_cases p <;> rfl }
    rw [← Equiv.sum_comp eswap, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i0 _ => by simp [eswap]
  have hterm1 : 90 * normSq (E3 Φ) =
      6 * normSq (Pop Φ) + 48 * normSq (W1of Ψ D) + 36 * normSq (wof Ψ D) := by
    have hbs := bent_schur_2_spectator (q := 2) (fun s => A2of Ψ s) (fun s => symP_isSym _) hD
    rw [← hE3_eq, ← hPop_ns, ← hW1_ns, ← hw_ns] at hbs
    linarith
  have hP'_eq : normSq (Pop (pktAct s02 Φ)) =
      ∑ p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8), normSq (symP (tProd2 (A1of Ψ p.1 p.2) D)) := by
    let e : (Fin 4 → Fin 8) × ((Fin 2 → Fin 8) × (Fin 2 → Fin 8)) ≃ (Fin 4 → Fin 2 → Fin 8) :=
      { toFun := fun ⟨j, i0, s⟩ p =>
          if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else if p = 2 then i0 else s
        invFun := fun idx => (e4 (fun p => idx ⟨p.val, by omega⟩), (idx 2, idx 3))
        left_inv := fun ⟨j, i0, s⟩ => by
          refine Prod.ext ?_ (Prod.ext rfl rfl)
          have : (fun p : Fin 2 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else if (⟨p.val, by omega⟩ : Fin 4) = 2 then i0 else s) = e4.symm j := by
            funext p; fin_cases p <;> rfl
          change e4 (fun p : Fin 2 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else if (⟨p.val, by omega⟩ : Fin 4) = 2 then i0 else s) = j
          rw [this, e4.apply_symm_apply]
        right_inv := fun idx => by funext p r; fin_cases p <;> fin_cases r <;> rfl }
    unfold normSq
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨i0, s⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    apply congrArg Complex.normSq; unfold Pop
    have hs02_23 : ∀ p : Fin 4, (s02 * s23) p = ![2, 1, 3, 0] p := fun p => by fin_cases p <;> decide
    have htail : (fun p : Fin 2 => e (j, i0, s) ⟨p.val + 2, by omega⟩) = fun p => if p = 0 then i0 else s := by
      funext p; fin_cases p <;> rfl
    have hhead : e4 (fun p : Fin 2 => e (j, i0, s) ⟨p.val, by omega⟩) = j := by
      have : (fun p : Fin 2 => e (j, i0, s) ⟨p.val, by omega⟩) = e4.symm j := by
        funext p; fin_cases p <;> rfl
      rw [this, e4.apply_symm_apply]
    rw [htail, hhead]
    have hfn : (fun j' : Fin 4 → Fin 8 =>
        pktAct s02 Φ (eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s))) =
        fun j' => tProd2 (A1of Ψ i0 s) D (j' ∘ ⇑swap22) := by
      funext j'
      change Ψ (fun p : Fin 3 => eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) p.castSucc)) *
        D (eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) 3)) =
        tProd2 (A1of Ψ i0 s) D (j' ∘ ⇑swap22)
      have h3 : eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) 3) = e4.symm j' 0 := by
        rw [hs02_23 3]; rfl
      have h3' : e4.symm j' 0 = ![(j' ∘ ⇑swap22) ⟨2, by omega⟩, (j' ∘ ⇑swap22) ⟨3, by omega⟩] := by
        funext r; fin_cases r <;> rfl
      have hhead' : (fun p : Fin 3 => eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) p.castSucc)) =
          fun p : Fin 3 => if p = 0 then i0 else if p = 1 then (fun k : Fin 2 => (j' ∘ ⇑swap22) ⟨k.val, by omega⟩) else s := by
        funext p; fin_cases p
        · change eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) 0) = i0
          rw [hs02_23 0]; rfl
        · change eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) 1) =
            fun k : Fin 2 => (j' ∘ ⇑swap22) ⟨k.val, by omega⟩
          rw [hs02_23 1]; funext r; fin_cases r <;> rfl
        · change eSplit22.symm (e4.symm j', fun p => if p = 0 then i0 else s) ((s02 * s23) 2) = s
          rw [hs02_23 2]; rfl
      rw [h3, h3', hhead']; rfl
    rw [hfn]
    unfold symP
    apply congrArg (((Nat.factorial 4 : ℝ) : ℂ)⁻¹ * ·)
    change ∑ τ : Perm (Fin 4), tProd2 (A1of Ψ i0 s) D (j ∘ ⇑(τ * swap22)) =
      ∑ τ : Perm (Fin 4), tProd2 (A1of Ψ i0 s) D (j ∘ ⇑τ)
    exact Equiv.sum_comp (Equiv.mulRight swap22) (fun τ => tProd2 (A1of Ψ i0 s) D (j ∘ ⇑τ))
  have hA1_ns : (∑ p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8), normSq (A1of Ψ p.1 p.2)) * normSq D = normSq T := by
    rw [normSq_mkPkt4]; apply congrArg (· * normSq D)
    let e3 : ((Fin 2 → Fin 8) × (Fin 2 → Fin 8)) × (Fin 2 → Fin 8) ≃ (Fin 3 → Fin 2 → Fin 8) :=
      { toFun := fun ⟨⟨i0, s⟩, j⟩ p => if p = 0 then i0 else if p = 1 then j else s
        invFun := fun f => ((f 0, f 2), f 1)
        left_inv := fun ⟨⟨i0, s⟩, j⟩ => rfl
        right_inv := fun f => by funext p; fin_cases p <;> rfl }
    unfold normSq A1of
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  have hU1_ns : normSq (U1of Ψ D) =
      ∑ p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8), normSq (c1 (A1of Ψ p.1 p.2) D) := by
    let e2 : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
      { toFun := fun ⟨r, d⟩ => ![r, d], invFun := fun j => (j 0, j 1),
        left_inv := fun ⟨r, d⟩ => rfl, right_inv := fun j => by funext k; fin_cases k <;> rfl }
    let e22 : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun ⟨i0, s⟩ => e4 (fun p => if p = 0 then i0 else s)
        invFun := fun k4 => (e4.symm k4 0, e4.symm k4 1)
        left_inv := fun ⟨i0, s⟩ => by simp
        right_inv := fun k4 => by
          have : (fun p : Fin 2 => if p = 0 then e4.symm k4 0 else e4.symm k4 1) = e4.symm k4 := by
            funext p; fin_cases p <;> rfl
          simp [this] }
    unfold normSq U1of
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e22]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨i0, s⟩
    rw [← Equiv.sum_comp e2.symm]
    refine Finset.sum_congr rfl fun j _ => by
      have h0 : e4.symm (e22 (i0, s)) 0 = i0 := by simp [e22]
      have h1 : e4.symm (e22 (i0, s)) 1 = s := by simp [e22]
      have hj : ![j 0, j 1] = j := by funext r; fin_cases r <;> rfl
      simp [e2, h0, h1, hj]
  have hu_c2_ns : normSq (uof Ψ D) =
      ∑ p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8), normSq (c2 (A1of Ψ p.1 p.2) D) := by
    let e22 : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun ⟨i0, s⟩ => e4 (fun p => if p = 0 then i0 else s)
        invFun := fun k4 => (e4.symm k4 0, e4.symm k4 1)
        left_inv := fun ⟨i0, s⟩ => by simp
        right_inv := fun k4 => by
          have : (fun p : Fin 2 => if p = 0 then e4.symm k4 0 else e4.symm k4 1) = e4.symm k4 := by
            funext p; fin_cases p <;> rfl
          simp [this] }
    unfold normSq
    rw [← Equiv.sum_comp e22]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨i0, s⟩
    rw [Fintype.sum_unique]
    apply congrArg Complex.normSq; unfold uof c2 A1of
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    apply congrArg (· * star (D ![a, b]))
    have h0 : e4.symm (e22 (i0, s)) 0 = i0 := by simp [e22]
    have h1 : e4.symm (e22 (i0, s)) 1 = s := by simp [e22]
    have hcons : ∀ f : Fin 0 → Fin 8, Fin.cons a (Fin.cons b f) = ![a, b] := fun f => by
      funext r; fin_cases r <;> rfl
    rw [h0, h1, hcons]
    have hswap : (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then i0 else s) =
        (fun p : Fin 3 => if p = 0 then i0 else if p = 1 then ![a, b] else s) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) := by
      funext p; fin_cases p <;> rfl
    rw [hswap, hΨ.1]
  have hterm2 : 12 * normSq (Pop (pktAct s02 Φ)) =
      2 * normSq T + 8 * normSq (U1of Ψ D) + 2 * normSq (uof Ψ D) := by
    have hbs := bent_schur_2_spectator (q := 0) (fun p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) => A1of Ψ p.1 p.2)
      (fun p => A1of_isSym hΨ p.1 p.2) hD
    rw [← hP'_eq, hA1_ns, ← hU1_ns, ← hu_c2_ns] at hbs
    linarith
  have hterm3 : (6 : ℂ) * ip Φ (Fop Φ) = 2 * (normSq T : ℂ) + 4 * (normSq (uof Ψ D) : ℂ) := by
    have h6 : (6 : ℂ) * star ((6 : ℂ)⁻¹) = 1 := by simp
    unfold Fop; rw [ip_smul_right, ← mul_assoc, h6, one_mul, sum_S3_pktAct]
    simp only [ip_add_right]
    have hconj : ∀ π : Perm (Fin 4), ip Φ (pktAct π Φ) = ip T (pktAct (s23 * π * s23) T) := fun π => by
      change ip (pktAct s23 T) (pktAct π (pktAct s23 T)) = _
      have hs : s23.symm = s23 := by decide
      rw [← ip_pktAct s23, ← pktAct_mul, ← pktAct_mul, ← pktAct_mul, hs23, pktAct_one, mul_assoc]
    have h1 : ip Φ Φ = (normSq T : ℂ) := by
      rw [← ip_self, ip_pktAct]
    have h2 : ip Φ (pktAct s01 Φ) = (normSq T : ℂ) := by rw [hs01_Φ, h1]
    have h3 : ip Φ (pktAct s02 Φ) = (normSq (uof Ψ D) : ℂ) := by
      rw [hconj]; have : s23 * s02 * s23 = s03 := by decide
      rw [this, ip_mkPkt4_s03]
    have h4 : ip Φ (pktAct s12 Φ) = (normSq (uof Ψ D) : ℂ) := by
      rw [hconj]; have : s23 * s12 * s23 = s01 * s03 * s01 := by decide
      rw [this, pktAct_mul, pktAct_mul, s01_eq_embed3, pktAct_embed3_mkPkt4 hΨ D,
          ip_pktAct_right, ← s01_eq_embed3]
      have hs01 : s01.symm = s01 := by decide
      rw [hs01, s01_eq_embed3, pktAct_embed3_mkPkt4 hΨ D, ip_mkPkt4_s03]
    have h5 : ip Φ (pktAct (s01 * s02) Φ) = (normSq (uof Ψ D) : ℂ) := by
      rw [hconj]; have : s23 * (s01 * s02) * s23 = s01 * s03 := by decide
      rw [this, pktAct_mul, ip_pktAct_right]
      have hs01 : s01.symm = s01 := by decide
      rw [hs01, s01_eq_embed3, pktAct_embed3_mkPkt4 hΨ D, ip_mkPkt4_s03]
    have h6' : ip Φ (pktAct (s02 * s01) Φ) = (normSq (uof Ψ D) : ℂ) := by
      rw [hconj]; have : s23 * (s02 * s01) * s23 = s03 * s01 := by decide
      rw [this, pktAct_mul, s01_eq_embed3, pktAct_embed3_mkPkt4 hΨ D, ip_mkPkt4_s03]
    rw [h1, h2, h3, h4, h5, h6']; ring
  have hterm4_s12 : ip (Pop Φ) (pktAct s12 Φ) = ip (wof Ψ D) (uof Ψ D) := by
    let e : ((Fin 2 → Fin 8) × (Fin 2 → Fin 8)) × (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
      { toFun := fun ⟨⟨d1, d2⟩, j⟩ p =>
          if p = 0 then e4.symm j 0 else if p = 1 then d1 else if p = 2 then d2 else e4.symm j 1
        invFun := fun idx => ((idx 1, idx 2), e4 (fun p => if p = 0 then idx 0 else idx 3))
        left_inv := fun ⟨⟨d1, d2⟩, j⟩ => by
          refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
          have : (fun p : Fin 2 => if p = 0 then e4.symm j 0 else e4.symm j 1) = e4.symm j := by
            funext p; fin_cases p <;> rfl
          simp [this]
        right_inv := fun idx => by funext p r; fin_cases p <;> fin_cases r <;> rfl }
    let e2 : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
      { toFun := fun ⟨a, b⟩ => ![a, b], invFun := fun d => (d 0, d 1),
        left_inv := fun ⟨a, b⟩ => rfl, right_inv := fun d => by funext r; fin_cases r <;> rfl }
    unfold ip
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e2]
    simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    unfold wof c2 uof
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hPop_Φ]
    have h3 : e ((![a, b], ![c, d]), j) 3 = e4.symm j 1 := rfl
    have h2 : e ((![a, b], ![c, d]), j) 2 = ![c, d] := rfl
    have h01 : e4 (fun p : Fin 2 => e ((![a, b], ![c, d]), j) ⟨p.val, by omega⟩) =
        Fin.cons a (Fin.cons b (e4.symm j 0)) ∘ ⇑swap22 := by
      funext k; fin_cases k <;> rfl
    have hA2 : A2of Ψ (e4.symm j 1) (e4 fun p : Fin 2 => e ((![a, b], ![c, d]), j) ⟨p.val, by omega⟩) =
        A2of Ψ (e4.symm j 1) (Fin.cons a (Fin.cons b (e4.symm j 0))) := by
      rw [h01]; exact symP_isSym _ swap22 _
    have hs12_23 : ∀ p : Fin 4, (s12 * s23) p = ![0, 2, 3, 1] p := fun p => by fin_cases p <;> decide
    have hR : pktAct s12 Φ (e ((![a, b], ![c, d]), j)) =
        Ψ (fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1) * D ![a, b] := by
      change Ψ (fun p : Fin 3 => e ((![a, b], ![c, d]), j) ((s12 * s23) p.castSucc)) *
        D (e ((![a, b], ![c, d]), j) ((s12 * s23) 3)) = _
      have hd : e ((![a, b], ![c, d]), j) ((s12 * s23) 3) = ![a, b] := by rw [hs12_23 3]; rfl
      have hψ : (fun p : Fin 3 => e ((![a, b], ![c, d]), j) ((s12 * s23) p.castSucc)) =
          (fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1) ∘
            ⇑(Equiv.swap (0 : Fin 3) 1) := by
        funext p; fin_cases p
        · change e ((![a, b], ![c, d]), j) ((s12 * s23) 0) = e4.symm j 0; rw [hs12_23 0]; rfl
        · change e ((![a, b], ![c, d]), j) ((s12 * s23) 1) = ![c, d]; rw [hs12_23 1]; rfl
        · change e ((![a, b], ![c, d]), j) ((s12 * s23) 2) = e4.symm j 1; rw [hs12_23 2]; rfl
      rw [hd, hψ, hΨ.1]
    simp only [e2, Equiv.coe_fn_mk, h3, h2, hA2, hR, star_mul', star_star]
    ring
  -- Combine all 4 terms of `Bop Φ`
  unfold Bop X3 DeltaOp P'op
  simp only [hHop_Φ, ip_add_right, ip_sub_right, ip_smul_right, star_ofNat]
  have h1 : ip Φ (E3 Φ) = (normSq (E3 Φ) : ℂ) := ip_E3_self Φ
  have h2 : ip Φ (Hop (pktAct s02 (Pop (pktAct s02 Φ)))) = (normSq (Pop (pktAct s02 Φ)) : ℂ) := by
    rw [ip_Hop_right, hHop_Φ, ip_pktAct_right]
    have hs02 : s02.symm = s02 := by decide
    rw [hs02, ip_Pop_self]
  have h3 : ip Φ (Pop (gop Φ)) = (2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + ip (wof Ψ D) (uof Ψ D)) := by
    rw [ip_Pop_right]; unfold gop
    rw [ip_smul_right, ip_add_right, hterm4_s12]
    have hPself : ip (Pop Φ) Φ = (normSq (Pop Φ) : ℂ) := by
      rw [← ip_Pop_right, ip_Pop_self]
    rw [hPself]; simp
  have h4 : ip Φ (Hop (gop (Pop Φ))) = star (ip Φ (Pop (gop Φ))) := by
    rw [ip_Hop_right, hHop_Φ, ip_gop_right, ip_Pop_right, ip_conj]
  rw [h1, h2, h4, h3]
  have hre3 : ((6 : ℂ) * ip Φ (Fop Φ)).re = 2 * normSq T + 4 * normSq (uof Ψ D) := by
    rw [hterm3]; simp
  have hre_delta : ((6 : ℂ) * ((2 : ℂ) * (normSq (Pop (pktAct s02 Φ)) : ℂ) -
      (2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + ip (wof Ψ D) (uof Ψ D)) -
      star ((2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + ip (wof Ψ D) (uof Ψ D))))).re =
      12 * normSq (Pop (pktAct s02 Φ)) - 6 * normSq (Pop Φ) - 6 * (ip (wof Ψ D) (uof Ψ D)).re := by
    have hst : star ((2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + ip (wof Ψ D) (uof Ψ D))) =
        (2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + star (ip (wof Ψ D) (uof Ψ D))) := by
      simp [star_add, star_mul']
    rw [hst]
    have hlin : (6 : ℂ) * ((2 : ℂ) * (normSq (Pop (pktAct s02 Φ)) : ℂ) -
        (2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + ip (wof Ψ D) (uof Ψ D)) -
        (2 : ℂ)⁻¹ * ((normSq (Pop Φ) : ℂ) + star (ip (wof Ψ D) (uof Ψ D)))) =
        (12 : ℂ) * (normSq (Pop (pktAct s02 Φ)) : ℂ) - (6 : ℂ) * (normSq (Pop Φ) : ℂ) -
        (3 : ℂ) * ip (wof Ψ D) (uof Ψ D) - (3 : ℂ) * star (ip (wof Ψ D) (uof Ψ D)) := by ring
    rw [hlin]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re,
      mul_zero, sub_zero, zero_mul]
    ring
  simp only [Complex.add_re, Complex.sub_re, hre_delta, hre3]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, sub_zero, zero_mul]
  linarith

lemma ip_Cop_s03_mkPkt4 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) :
    let T := mkPkt4 Ψ D
    ip (Cop T) (pktAct s03 T) =
      90 * ip (vof Ψ D) (puof Ψ D) - 6 * (normSq (uof Ψ D) : ℂ) -
      9 * ip (wof Ψ D) (uof Ψ D) + 9 * (normSq (puof Ψ D) : ℂ) := by
  intro T
  have hF : Fop T = T := Fop_mkPkt4 hΨ D
  have hCop : Cop T = (90 : ℂ) • E3 T - (6 : ℂ) • T - (27 : ℂ) • (Pop T - Fop (Pop T)) := by
    have h1 := Cop_Fop T
    rw [hF] at h1
    rw [h1]; unfold X3 Jop; rw [hF, Hop_Pop]
  let e : ((Fin 2 → Fin 8) × (Fin 2 → Fin 8)) × (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 2 → Fin 8) :=
    { toFun := fun ⟨⟨d0, d3⟩, j⟩ p =>
        if p = 0 then d0 else if p = 1 then e4.symm j 0 else if p = 2 then e4.symm j 1 else d3
      invFun := fun idx => ((idx 0, idx 3), e4 (fun p => if p = 0 then idx 1 else idx 2))
      left_inv := fun ⟨⟨d0, d3⟩, j⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        have : (fun p : Fin 2 => if p = 0 then e4.symm j 0 else e4.symm j 1) = e4.symm j := by
          funext p; fin_cases p <;> rfl
        simp [this]
      right_inv := fun idx => by funext p r; fin_cases p <;> fin_cases r <;> rfl }
  let e2 : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
    { toFun := fun ⟨a, b⟩ => ![a, b], invFun := fun d => (d 0, d 1),
      left_inv := fun ⟨a, b⟩ => rfl, right_inv := fun d => by funext r; fin_cases r <;> rfl }
  have hs03 : ∀ p : Fin 4, s03 p = ![3, 1, 2, 0] p := fun p => by fin_cases p <;> decide
  have hE3_s03 : ip (E3 T) (pktAct s03 T) = ip (vof Ψ D) (puof Ψ D) := by
    have hv : ip (vof Ψ D) (uof Ψ D) = ip (vof Ψ D) (puof Ψ D) := by
      unfold puof; rw [ip_symP_right, symP_of_isSym (vof_isSym Ψ D)]
    rw [← hv]
    have hE3 : E3 T = mkPkt4 (A3of Ψ ∘ e6) D := by
      funext idx; unfold E3 mkPkt4 A3of; dsimp only [T, mkPkt4]
      have hfun : (fun j : Fin 6 → Fin 8 =>
          Ψ (fun p => eSplit31.symm (e6.symm j, idx 3) p.castSucc) * D (eSplit31.symm (e6.symm j, idx 3) 3)) =
          D (idx 3) • (Ψ ∘ e6.symm) := by
        funext j
        have h1 : (fun p : Fin 3 => eSplit31.symm (e6.symm j, idx 3) p.castSucc) = e6.symm j := by
          funext p r; simp [eSplit31, Fin.castSucc, p.isLt]
        have h2 : eSplit31.symm (e6.symm j, idx 3) 3 = idx 3 := by simp [eSplit31]
        simp [h1, h2, mul_comm]
      rw [hfun, symP_smul]; simp [mul_comm]
    rw [hE3]; unfold ip
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e2]
    simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    unfold vof c2 uof
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    have hL : e6 (fun p : Fin 3 => e ((![a, b], ![c, d]), j) p.castSucc) = Fin.cons a (Fin.cons b j) := by
      funext k; fin_cases k <;> rfl
    have hR : (fun p : Fin 3 => e ((![a, b], ![c, d]), j) (s03 p.castSucc)) =
        fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1 := by
      funext p; fin_cases p
      · change e ((![a, b], ![c, d]), j) (s03 0) = ![c, d]; rw [hs03 0]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 1) = e4.symm j 0; rw [hs03 1]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 2) = e4.symm j 1; rw [hs03 2]; rfl
    have hd1 : e ((![a, b], ![c, d]), j) 3 = ![c, d] := rfl
    have hd2 : e ((![a, b], ![c, d]), j) (s03 3) = ![a, b] := by rw [hs03 3]; rfl
    simp only [e2, Equiv.coe_fn_mk, T, mkPkt4, pktAct, Function.comp_apply, hL, hR, hd1, hd2,
      star_mul', star_star]
    ring
  have hPop_T : ∀ idx, Pop T idx = A2of Ψ (idx 2) (e4 (fun p => idx ⟨p.val, by omega⟩)) * D (idx 3) := fun idx => by
    unfold Pop A2of
    have hfun : (fun j : Fin 4 → Fin 8 =>
        T (eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩))) =
        D (idx 3) • (fun j : Fin 4 → Fin 8 => Ψ (fun p : Fin 3 =>
          if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else idx 2)) := by
      funext j
      simp only [T, mkPkt4, Pi.smul_apply, smul_eq_mul]
      have h3 : eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩) 3 = idx 3 := by simp [eSplit22]
      have hh : (fun p : Fin 3 => eSplit22.symm (e4.symm j, fun p => idx ⟨p.val + 2, by omega⟩) p.castSucc) =
          fun p : Fin 3 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else idx 2 := by
        funext p; fin_cases p <;> simp [eSplit22]
      rw [h3, hh]; ring
    rw [hfun, symP_smul]; simp [mul_comm]
  have hPop_s03 : ip (Pop T) (pktAct s03 T) = ip (wof Ψ D) (uof Ψ D) := by
    unfold ip
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e2]
    simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    unfold wof c2 uof
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [hPop_T]
    have h2 : e ((![a, b], ![c, d]), j) 2 = e4.symm j 1 := rfl
    have h3 : e ((![a, b], ![c, d]), j) 3 = ![c, d] := rfl
    have h01 : e4 (fun p : Fin 2 => e ((![a, b], ![c, d]), j) ⟨p.val, by omega⟩) =
        Fin.cons a (Fin.cons b (e4.symm j 0)) := by funext k; fin_cases k <;> rfl
    have hR : (fun p : Fin 3 => e ((![a, b], ![c, d]), j) (s03 p.castSucc)) =
        fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1 := by
      funext p; fin_cases p
      · change e ((![a, b], ![c, d]), j) (s03 0) = ![c, d]; rw [hs03 0]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 1) = e4.symm j 0; rw [hs03 1]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 2) = e4.symm j 1; rw [hs03 2]; rfl
    have hd2 : e ((![a, b], ![c, d]), j) (s03 3) = ![a, b] := by rw [hs03 3]; rfl
    simp only [e2, Equiv.coe_fn_mk, T, mkPkt4, pktAct, Function.comp_apply, h2, h3, h01, hR, hd2,
      star_mul', star_star]
    ring
  have hs12_Pop_s03 : ip (pktAct s12 (Pop T)) (pktAct s03 T) = ip (wof Ψ D) (uof Ψ D) := by
    have h12 : s12.symm = s12 := by decide
    have h12_03 : s12 * s03 = s03 * s12 := by decide
    rw [← ip_pktAct s12, ← pktAct_mul, ← pktAct_mul]
    have hsq : s12 * s12 = 1 := by decide
    rw [hsq, pktAct_one, h12_03, pktAct_mul, s12_eq_embed3, pktAct_embed3_mkPkt4 hΨ D, hPop_s03]
  have hs02_Pop_s03 : ip (pktAct s02 (Pop T)) (pktAct s03 T) = (normSq (puof Ψ D) : ℂ) := by
    unfold puof
    rw [normSq_symP_eq_ip (uof Ψ D), ip_symP_right]
    unfold ip
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp e2]
    simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    have hsum_L : (∑ a : Fin 8, ∑ b : Fin 8,
        A2of Ψ ![a, b] (e4 fun p : Fin 2 => (e ((![a, b], ![0, 0]), j) ∘ ⇑s02) ⟨p.val, by omega⟩) *
          star (D ![a, b])) = symP (uof Ψ D) j := by
      have hs02 : ∀ p : Fin 4, s02 p = ![2, 1, 0, 3] p := fun p => by fin_cases p <;> decide
      have harg_indep : ∀ a b : Fin 8,
          e4 (fun p : Fin 2 => (e ((![a, b], ![0, 0]), j) ∘ ⇑s02) ⟨p.val, by omega⟩) =
          j ∘ ⇑swap22 := fun a b => by
        funext k; fin_cases k <;> simp [e4, e, hs02, swap22]
      simp_rw [harg_indep]
      have hA2_swap : ∀ a b : Fin 8, A2of Ψ ![a, b] (j ∘ ⇑swap22) = A2of Ψ ![a, b] j := fun a b =>
        symP_isSym _ swap22 j
      simp_rw [hA2_swap]
      unfold A2of symP uof
      calc ∑ a : Fin 8, ∑ b : Fin 8,
            (((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
              ∑ σ : Perm (Fin 4), Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![a, b])) *
            star (D ![a, b])
          = ∑ a : Fin 8, ∑ b : Fin 8, ∑ σ : Perm (Fin 4),
              ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
                (Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![a, b]) * star (D ![a, b])) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun σ _ => by ring
        _ = ∑ a : Fin 8, ∑ σ : Perm (Fin 4), ∑ b : Fin 8,
              ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
                (Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![a, b]) * star (D ![a, b])) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ σ : Perm (Fin 4), ∑ a : Fin 8, ∑ b : Fin 8,
              ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ *
                (Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![a, b]) * star (D ![a, b])) :=
              Finset.sum_comm
        _ = ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ * ∑ σ : Perm (Fin 4), ∑ a : Fin 8, ∑ b : Fin 8,
              Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (j ∘ ⇑σ) 0 else e4.symm (j ∘ ⇑σ) 1) *
                star (D ![a, b]) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              apply congrArg (((Nat.factorial 4 : ℝ) : ℂ)⁻¹ * ·)
              apply congrArg (· * star (D ![a, b]))
              let ρcyc : Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1
              have hψeq : (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![a, b]) =
                  (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (j ∘ ⇑σ) 0 else e4.symm (j ∘ ⇑σ) 1) ∘
                    ⇑ρcyc := by
                funext p; fin_cases p <;> rfl
              rw [hψeq, hΨ.1]
    rw [← hsum_L, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    unfold uof
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    have hs02 : ∀ p : Fin 4, s02 p = ![2, 1, 0, 3] p := fun p => by fin_cases p <;> decide
    simp only [e2, Equiv.coe_fn_mk, pktAct, hPop_T, T, mkPkt4, Function.comp_apply]
    have h2 : e ((![a, b], ![c, d]), j) (s02 2) = ![a, b] := by rw [hs02 2]; rfl
    have h3 : e ((![a, b], ![c, d]), j) (s02 3) = ![c, d] := by rw [hs02 3]; rfl
    have h01 : (fun p : Fin 2 => e ((![a, b], ![c, d]), j) (s02 ⟨p.val, by omega⟩)) =
        fun p : Fin 2 => e ((![a, b], ![0, 0]), j) (s02 ⟨p.val, by omega⟩) := by
      funext p; fin_cases p
      · change e ((![a, b], ![c, d]), j) (s02 0) = e ((![a, b], ![0, 0]), j) (s02 0); rw [hs02 0]; rfl
      · change e ((![a, b], ![c, d]), j) (s02 1) = e ((![a, b], ![0, 0]), j) (s02 1); rw [hs02 1]; rfl
    have hR : (fun p : Fin 3 => e ((![a, b], ![c, d]), j) (s03 p.castSucc)) =
        fun p : Fin 3 => if p = 0 then ![c, d] else if p = 1 then e4.symm j 0 else e4.symm j 1 := by
      funext p; fin_cases p
      · change e ((![a, b], ![c, d]), j) (s03 0) = ![c, d]; rw [hs03 0]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 1) = e4.symm j 0; rw [hs03 1]; rfl
      · change e ((![a, b], ![c, d]), j) (s03 2) = e4.symm j 1; rw [hs03 2]; rfl
    have hd2 : e ((![a, b], ![c, d]), j) (s03 3) = ![a, b] := by rw [hs03 3]; rfl
    rw [h2, h3, h01, hR, hd2]; simp only [star_mul', star_star]; ring
  have hFop_Pop_s03 : ip (Fop (Pop T)) (pktAct s03 T) =
      ((2 : ℂ) / 3) * ip (wof Ψ D) (uof Ψ D) + ((1 : ℂ) / 3) * (normSq (puof Ψ D) : ℂ) := by
    unfold Fop; rw [ip_smul_left, sum_S3_pktAct]
    have h1 : pktAct s01 (Pop T) = Pop T := pktAct_s01_Pop T
    have h2 : pktAct (s01 * s02) (Pop T) = pktAct s12 (Pop T) := by
      have hm : s01 * s02 = s12 * s01 := by decide
      rw [hm, pktAct_mul, pktAct_s01_Pop]
    have h3 : pktAct (s02 * s01) (Pop T) = pktAct s02 (Pop T) := by
      rw [pktAct_mul, pktAct_s01_Pop]
    rw [h1, h2, h3]
    simp only [ip_add_left, hPop_s03, hs12_Pop_s03, hs02_Pop_s03]
    ring
  rw [hCop]
  simp only [ip_sub_left, ip_smul_left, hE3_s03, hPop_s03, hFop_Pop_s03]
  have hT_s03 : ip T (pktAct s03 T) = (normSq (uof Ψ D) : ℂ) := ip_mkPkt4_s03 Ψ D
  rw [hT_s03]
  ring

/-- The 7-term cut identity for `Q` evaluated on a symmetric factored tensor `Ψ ⊗ D`. -/
lemma cut_identity_Qop {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hD : IsSym D) :
    let T := mkPkt4 Ψ D
    (ip T (Qop T)).re =
      24 * normSq (U1of Ψ D) + 144 * normSq (W1of Ψ D) + 1080 * normSq (V1of Ψ D) +
      1350 * normSq (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D) + 108 * normSq (wof Ψ D) -
      12 * normSq (uof Ψ D) - 24 * normSq (puof Ψ D) := by
  intro T
  have hF : Fop T = T := Fop_mkPkt4 hΨ D
  have hQ : ip T (Qop T) =
      (2520 : ℂ) * (normSq (E4 T) : ℂ) - (90 : ℂ) * (normSq (E3 T) : ℂ) -
      ((24 : ℂ) * ip T (R4 T) - (6 : ℂ) * ip T (Fop T)) +
      (3 : ℂ) * ip (pktAct s23 T) (Bop (pktAct s23 T)) -
      (ip (Cop T) (pktAct s03 T) + star (ip (Cop T) (pktAct s03 T))) := by
    unfold Qop X4 X3
    simp only [hF, ip_sub_right, ip_add_right, ip_smul_right, star_ofNat]
    have hE4s : ip T (E4 T) = (normSq (E4 T) : ℂ) := ip_E4_self T
    have hE3s : ip T (E3 T) = (normSq (E3 T) : ℂ) := ip_E3_self T
    have hB : ip T (Fop (pktAct s23 (Bop (pktAct s23 T)))) =
        ip (pktAct s23 T) (Bop (pktAct s23 T)) := by
      rw [ip_Fop_right, hF, ip_pktAct_right]
      have hs : s23.symm = s23 := by decide
      rw [hs]
    have hC : ip T (Fop (Cop (pktAct s03 T) + pktAct s03 (Cop T))) =
        ip (Cop T) (pktAct s03 T) + star (ip (Cop T) (pktAct s03 T)) := by
      rw [ip_Fop_right, hF, ip_add_right]
      have hc1 : ip T (Cop (pktAct s03 T)) = ip (Cop T) (pktAct s03 T) := ip_Cop_right T _
      have hc2 : ip T (pktAct s03 (Cop T)) = star (ip (Cop T) (pktAct s03 T)) := by
        rw [ip_pktAct_right]
        have hs : s03.symm = s03 := by decide
        rw [hs, ip_conj (Cop T) (pktAct s03 T)]
      rw [hc1, hc2]
    rw [hE4s, hE3s, hB, hC]; ring
  have hre := congrArg Complex.re hQ
  have h1 := ip_E4_sub_E3_mkPkt4 (Ψ := Ψ) hD
  have h2 := congrArg Complex.re (ip_R4_sub_Fop_mkPkt4 hΨ D)
  have h3 := ip_s23_Bop_mkPkt4 hΨ hD
  have h4 := congrArg Complex.re (ip_Cop_s03_mkPkt4 hΨ D)
  have hsq : normSq (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D) =
      normSq (vof Ψ D) + (225 : ℝ)⁻¹ * normSq (puof Ψ D) -
      (2 / 15 : ℝ) * (ip (vof Ψ D) (puof Ψ D)).re := by
    rw [normSq_sub, normSq_smul, ip_smul_right]
    have h15 : Complex.normSq ((15 : ℂ)⁻¹) = (225 : ℝ)⁻¹ := by
      rw [map_inv₀]; norm_num [Complex.normSq_ofNat]
    have hst : star ((15 : ℂ)⁻¹) = (((15 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]; simp
    rw [h15, hst, Complex.re_ofReal_mul]; ring
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re,
    mul_zero, sub_zero, zero_mul] at hre h2 h4
  linarith

-- ## Section 3: Supported `S = {0, 1}` Last-Cap Bounds and 5-Sector Positivity

/-- Support of a 2-tensor inside the 2-dimensional subspace `S = {0, 1}`. -/
def IsSuppS (D : Tensor 2) : Prop :=
  ∀ j : Fin 2 → Fin 8, (2 ≤ (j 0).val ∨ 2 ≤ (j 1).val) → D j = 0

lemma IsSuppS.apply_pair {D : Tensor 2} (hSupp : IsSuppS D) {a b : Fin 8}
    (h : 2 ≤ a.val ∨ 2 ≤ b.val) : D ![a, b] = 0 :=
  hSupp ![a, b] h

/-- Number of coordinates in `S = {0, 1}`. -/
def degS {n : ℕ} (idx : Fin n → Fin 8) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => (idx k).val < 2)).card

lemma degS_comp_perm {n : ℕ} (idx : Fin n → Fin 8) (σ : Perm (Fin n)) :
    degS (idx ∘ σ) = degS idx := by
  unfold degS
  refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro k hk
    refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    rwa [σ.apply_symm_apply]

lemma degS_le {n : ℕ} (idx : Fin n → Fin 8) : degS idx ≤ n := by
  unfold degS
  calc (Finset.univ.filter (fun k : Fin n => (idx k).val < 2)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- Sector projection of a 4-tensor onto `S`-degree `l ∈ {0, 1, 2, 3, 4}`. -/
def sec (l : Fin 5) (X : Tensor 4) : Tensor 4 :=
  fun idx => if degS idx = l.val then X idx else 0

lemma sec_isSym {l : Fin 5} {X : Tensor 4} (hX : IsSym X) : IsSym (sec l X) := by
  intro σ idx; unfold sec
  rw [degS_comp_perm, hX σ idx]

lemma sec_add (l : Fin 5) (X Y : Tensor 4) : sec l (X + Y) = sec l X + sec l Y := by
  funext idx; simp only [sec, Pi.add_apply]; split_ifs <;> simp

lemma sec_sub (l : Fin 5) (X Y : Tensor 4) : sec l (X - Y) = sec l X - sec l Y := by
  funext idx; simp only [sec, Pi.sub_apply]; split_ifs <;> simp

lemma sec_smul (l : Fin 5) (c : ℂ) (X : Tensor 4) : sec l (c • X) = c • sec l X := by
  funext idx; simp only [sec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma sum_sec (X : Tensor 4) : ∑ l : Fin 5, sec l X = X := by
  funext idx
  simp only [Finset.sum_apply, sec]
  have hlt : degS idx < 5 := Nat.lt_succ_of_le (degS_le idx)
  rw [Finset.sum_eq_single ⟨degS idx, hlt⟩]
  · simp
  · intro l _ hne; rw [if_neg]; intro heq; exact hne (Fin.ext heq.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ip_sec_ne {l₁ l₂ : Fin 5} (hne : l₁ ≠ l₂) (X Y : Tensor 4) :
    ip (sec l₁ X) (sec l₂ Y) = 0 := by
  unfold ip sec
  refine Finset.sum_eq_zero fun idx _ => ?_
  by_cases h1 : degS idx = l₁.val
  · have h2 : degS idx ≠ l₂.val := fun h => hne (Fin.ext (h1.symm.trans h))
    rw [if_pos h1, if_neg h2, star_zero, mul_zero]
  · rw [if_neg h1, zero_mul]

lemma ip_sec_left (l : Fin 5) (X Y : Tensor 4) :
    ip (sec l X) Y = ip (sec l X) (sec l Y) := by
  unfold ip sec
  refine Finset.sum_congr rfl fun idx _ => ?_
  split_ifs <;> simp

lemma ip_sec_right (l : Fin 5) (X Y : Tensor 4) :
    ip X (sec l Y) = ip (sec l X) (sec l Y) := by
  unfold ip sec
  refine Finset.sum_congr rfl fun idx _ => ?_
  split_ifs <;> simp

lemma ip_sum_sec (X Y : Tensor 4) : ip X Y = ∑ l : Fin 5, ip (sec l X) (sec l Y) := by
  conv_lhs => rw [← sum_sec X]
  rw [ip_sum_left]
  exact Finset.sum_congr rfl fun l _ => ip_sec_left l X Y

lemma normSq_sum_sec (X : Tensor 4) : normSq X = ∑ l : Fin 5, normSq (sec l X) := by
  have h := congrArg Complex.re (ip_sum_sec X X)
  simp only [ip_self_re, Complex.re_sum] at h
  exact h

lemma sum_ite_degS_slot (l : Fin 5) {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) (p : Fin 4) :
    ∑ k4 : Fin 4 → Fin 8, (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) =
      ((l.val : ℂ) / 4) * ip (sec l z₁) (sec l z₂) := by
  have hconst : ∀ q : Fin 4,
      ∑ k4 : Fin 4 → Fin 8, (if (k4 q).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) =
      ∑ k4 : Fin 4 → Fin 8, (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) := by
    intro q
    let σ : Perm (Fin 4) := Equiv.swap q p
    let e : (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun k => k ∘ σ
        invFun := fun k => k ∘ σ
        left_inv := fun k => by funext r; simp [σ]
        right_inv := fun k => by funext r; simp [σ] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (if (k (σ q)).val < 2 then sec l z₁ (k ∘ σ) * star (sec l z₂ (k ∘ σ)) else 0) = _
    have hσq : σ q = p := Equiv.swap_apply_left q p
    rw [hσq, sec_isSym h1 σ k, sec_isSym h2 σ k]
  have h4 : (4 : ℂ) * ∑ k4 : Fin 4 → Fin 8,
        (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) =
      (l.val : ℂ) * ip (sec l z₁) (sec l z₂) := by
    calc (4 : ℂ) * ∑ k4 : Fin 4 → Fin 8,
            (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0)
        = ∑ q : Fin 4, ∑ k4 : Fin 4 → Fin 8,
            (if (k4 q).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) := by
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ = ∑ k4 : Fin 4 → Fin 8, ∑ q : Fin 4,
            (if (k4 q).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0) := Finset.sum_comm
      _ = ∑ k4 : Fin 4 → Fin 8, (degS k4 : ℂ) * (sec l z₁ k4 * star (sec l z₂ k4)) := by
          refine Finset.sum_congr rfl fun k4 _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ∑ k4 : Fin 4 → Fin 8, (l.val : ℂ) * (sec l z₁ k4 * star (sec l z₂ k4)) := by
          refine Finset.sum_congr rfl fun k4 _ => ?_
          unfold sec
          by_cases h : degS k4 = l.val
          · simp [h]
          · simp [h]
      _ = (l.val : ℂ) * ip (sec l z₁) (sec l z₂) := by
          rw [← Finset.mul_sum]; rfl
  have hne : (4 : ℂ) ≠ 0 := by norm_num
  calc ∑ k4 : Fin 4 → Fin 8, (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0)
      = (4 : ℂ)⁻¹ * ((4 : ℂ) * ∑ k4 : Fin 4 → Fin 8,
          (if (k4 p).val < 2 then sec l z₁ k4 * star (sec l z₂ k4) else 0)) := by field_simp
    _ = ((l.val : ℂ) / 4) * ip (sec l z₁) (sec l z₂) := by rw [h4]; ring

lemma sum_ite_degS_weighted (l : Fin 5) (X Y : Tensor 4) :
    ∑ k4 : Fin 4 → Fin 8, (degS k4 : ℂ) * (X k4 * star (sec l Y k4)) =
      (l.val : ℂ) * ip X (sec l Y) := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k4 _ => ?_
  unfold sec
  by_cases h : degS k4 = l.val
  · simp [h]
  · simp [h]

-- ### Trace identities for `wof`, `vof`, and `trU1`

/-- Cross-packet contraction of `Ψ` with `D` across packets 0 and 1. -/
def trU1 (Ψ : Pkt3) (D : Tensor 2) : Tensor 4 :=
  fun k => ∑ a : Fin 8, ∑ b : Fin 8,
    Ψ (fun p : Fin 3 => if p = 0 then ![a, k 0] else if p = 1 then ![b, k 1] else ![k 2, k 3]) *
      star (D ![a, b])

lemma isPkt3Sym_flip {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (p : Fin 3) (f : Fin 3 → Fin 2 → Fin 8) :
    Ψ (fun q => if q = p then ![f q 1, f q 0] else f q) = Ψ f := by
  have h := hΨ.2 p (Equiv.swap 0 1) f
  convert h using 2
  funext q r
  by_cases hq : q = p
  · subst hq; fin_cases r <;> simp
  · simp [hq]

/-- Packet-preserving permutation of `Fin 6` built from a 3-packet perm `ρ` and 3 within-packet flips. -/
def mkPktPerm (ρ : Perm (Fin 3)) (b : Fin 3 → Bool) : Perm (Fin 6) where
  toFun := fun i =>
    let p : Fin 3 := ⟨i.val / 2, by omega⟩
    let r : Fin 2 := ⟨i.val % 2, by omega⟩
    let r' : Fin 2 := if b p then 1 - r else r
    ⟨2 * (ρ p).val + r'.val, by omega⟩
  invFun := fun j =>
    let q : Fin 3 := ⟨j.val / 2, by omega⟩
    let s : Fin 2 := ⟨j.val % 2, by omega⟩
    let p : Fin 3 := ρ.symm q
    let r : Fin 2 := if b p then 1 - s else s
    ⟨2 * p.val + r.val, by omega⟩
  left_inv := fun i => by
    ext
    dsimp only
    have hi := i.isLt
    have hρ := (ρ ⟨i.val / 2, by omega⟩).isLt
    by_cases hb : b ⟨i.val / 2, by omega⟩ = true
    · simp only [hb, ↓reduceIte]
      have hr' : (1 - (⟨i.val % 2, by omega⟩ : Fin 2)).val < 2 := Fin.isLt _
      have hdiv : (⟨(2 * (ρ ⟨i.val / 2, by omega⟩).val + (1 - (⟨i.val % 2, by omega⟩ : Fin 2)).val) / 2, by omega⟩ : Fin 3) =
          ρ ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hmod : (⟨(2 * (ρ ⟨i.val / 2, by omega⟩).val + (1 - (⟨i.val % 2, by omega⟩ : Fin 2)).val) % 2, by omega⟩ : Fin 2) =
          1 - (⟨i.val % 2, by omega⟩ : Fin 2) := Fin.ext (by dsimp only; omega)
      simp only [hdiv, ρ.symm_apply_apply, hb, ↓reduceIte, hmod]
      have h11 : ∀ r : Fin 2, (1 - (1 - r) : Fin 2) = r := fun r => by fin_cases r <;> rfl
      rw [h11]; dsimp only; omega
    · have hbf : b ⟨i.val / 2, by omega⟩ = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (⟨(2 * (ρ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin 3) =
          ρ ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hmod : (2 * (ρ ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
      simp only [hdiv, ρ.symm_apply_apply, hbf, Bool.false_eq_true, ↓reduceIte, hmod]
      omega
  right_inv := fun j => by
    ext
    dsimp only
    have hj := j.isLt
    have hp := (ρ.symm ⟨j.val / 2, by omega⟩).isLt
    by_cases hb : b (ρ.symm ⟨j.val / 2, by omega⟩) = true
    · simp only [hb, ↓reduceIte]
      have hs' : (1 - (⟨j.val % 2, by omega⟩ : Fin 2)).val < 2 := Fin.isLt _
      have hp' : (⟨(2 * (ρ.symm ⟨j.val / 2, by omega⟩).val + (1 - (⟨j.val % 2, by omega⟩ : Fin 2)).val) / 2, by omega⟩ : Fin 3) =
          ρ.symm ⟨j.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hs'' : (⟨(2 * (ρ.symm ⟨j.val / 2, by omega⟩).val + (1 - (⟨j.val % 2, by omega⟩ : Fin 2)).val) % 2, by omega⟩ : Fin 2) =
          1 - (⟨j.val % 2, by omega⟩ : Fin 2) := Fin.ext (by dsimp only; omega)
      simp only [hp', hb, ↓reduceIte, ρ.apply_symm_apply, hs'']
      have h11 : ∀ s : Fin 2, (1 - (1 - s) : Fin 2) = s := fun s => by fin_cases s <;> rfl
      rw [h11]; dsimp only; omega
    · have hbf : b (ρ.symm ⟨j.val / 2, by omega⟩) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hp' : (⟨(2 * (ρ.symm ⟨j.val / 2, by omega⟩).val + j.val % 2) / 2, by omega⟩ : Fin 3) =
          ρ.symm ⟨j.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hmod : (2 * (ρ.symm ⟨j.val / 2, by omega⟩).val + j.val % 2) % 2 = j.val % 2 := by omega
      simp only [hp', hbf, Bool.false_eq_true, ↓reduceIte, hmod, ρ.apply_symm_apply]
      omega

lemma isPkt3Sym_comp_mkPktPerm {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (ρ : Perm (Fin 3)) (b : Fin 3 → Bool)
    (w : Fin 6 → Fin 8) :
    Ψ (e6.symm (w ∘ ⇑(mkPktPerm ρ b))) = Ψ (e6.symm w) := by
  let f : Fin 3 → Fin 2 → Fin 8 := e6.symm w
  have h1 : ∀ (g : Fin 3 → Fin 2 → Fin 8) (b0 b1 b2 : Bool),
      Ψ (fun p : Fin 3 =>
        let r_flip : Bool := if p = 0 then b0 else if p = 1 then b1 else b2
        if r_flip then (g p) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g p) = Ψ g := by
    intro g b0 b1 b2
    have step0 : ∀ g' : Fin 3 → Fin 2 → Fin 8,
        Ψ (fun p : Fin 3 => if p = 0 then (if b0 then g' p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g' p) else g' p) = Ψ g' := by
      intro g'
      cases b0
      · simp
      · simpa using hΨ.2 0 (Equiv.swap 0 1) g'
    have step1 : ∀ g' : Fin 3 → Fin 2 → Fin 8,
        Ψ (fun p : Fin 3 => if p = 1 then (if b1 then g' p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g' p) else g' p) = Ψ g' := by
      intro g'
      cases b1
      · simp
      · simpa using hΨ.2 1 (Equiv.swap 0 1) g'
    have step2 : ∀ g' : Fin 3 → Fin 2 → Fin 8,
        Ψ (fun p : Fin 3 => if p = 2 then (if b2 then g' p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g' p) else g' p) = Ψ g' := by
      intro g'
      cases b2
      · simp
      · simpa using hΨ.2 2 (Equiv.swap 0 1) g'
    let g1 := fun p : Fin 3 => if p = 2 then (if b2 then g p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g p) else g p
    let g2 := fun p : Fin 3 => if p = 1 then (if b1 then g1 p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g1 p) else g1 p
    let g3 := fun p : Fin 3 => if p = 0 then (if b0 then g2 p ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g2 p) else g2 p
    have heq : (fun p : Fin 3 =>
        let r_flip : Bool := if p = 0 then b0 else if p = 1 then b1 else b2
        if r_flip then (g p) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else g p) = g3 := by
      funext p; fin_cases p <;> simp [g3, g2, g1]
    rw [heq, step0 g2, step1 g1, step2 g]
  have h2 : e6.symm (w ∘ ⇑(mkPktPerm ρ b)) =
      (fun p : Fin 3 =>
        let r_flip : Bool := if p = 0 then b 0 else if p = 1 then b 1 else b 2
        if r_flip then ((f ∘ ⇑ρ) p) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) else (f ∘ ⇑ρ) p) := by
    funext p r
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2' : b 2 <;>
      fin_cases p <;> fin_cases r <;>
      simp [e6, mkPktPerm, f, h0, h1, h2']
  rw [h2, h1 (f ∘ ⇑ρ) (b 0) (b 1) (b 2), hΨ.1 ρ f]

lemma isPkt3Sym_comp_mkPktPerm_symm {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (ρ : Perm (Fin 3)) (b : Fin 3 → Bool)
    (w : Fin 6 → Fin 8) :
    Ψ (e6.symm (w ∘ ⇑(mkPktPerm ρ b).symm)) = Ψ (e6.symm w) := by
  have h := isPkt3Sym_comp_mkPktPerm hΨ ρ b (w ∘ ⇑(mkPktPerm ρ b).symm)
  have hid : (w ∘ ⇑(mkPktPerm ρ b).symm) ∘ ⇑(mkPktPerm ρ b) = w := by
    funext i; simp
  rw [hid] at h
  exact h.symm

/-- Packet-preserving subgroup of `Perm (Fin 4)` (acting on packets 0 and 1). -/
def mkPktPerm4 (sw : Bool) (b0 b1 : Bool) : Perm (Fin 4) where
  toFun := fun i =>
    let p : Fin 2 := ⟨i.val / 2, by omega⟩
    let r : Fin 2 := ⟨i.val % 2, by omega⟩
    let p' : Fin 2 := if sw then 1 - p else p
    let r' : Fin 2 := if (if p = 0 then b0 else b1) then 1 - r else r
    ⟨2 * p'.val + r'.val, by omega⟩
  invFun := fun j =>
    let q : Fin 2 := ⟨j.val / 2, by omega⟩
    let s : Fin 2 := ⟨j.val % 2, by omega⟩
    let p : Fin 2 := if sw then 1 - q else q
    let r : Fin 2 := if (if p = 0 then b0 else b1) then 1 - s else s
    ⟨2 * p.val + r.val, by omega⟩
  left_inv := fun i => by
    fin_cases i <;> cases sw <;> cases b0 <;> cases b1 <;> rfl
  right_inv := fun j => by
    fin_cases j <;> cases sw <;> cases b0 <;> cases b1 <;> rfl

lemma isPkt3Sym_A2_comp {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (sw b0 b1 : Bool)
    (j : Fin 4 → Fin 8) (s : Fin 2 → Fin 8) :
    Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑(mkPktPerm4 sw b0 b1)) ⟨p.val, h⟩ else s) =
    Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else s) := by
  let w : Fin 6 → Fin 8 := fun k => if h : k.val < 4 then j ⟨k.val, h⟩ else s ⟨k.val - 4, by omega⟩
  let ρ : Perm (Fin 3) := if sw then Equiv.swap 0 1 else 1
  let b : Fin 3 → Bool := fun p => if p = 0 then b0 else if p = 1 then b1 else false
  have h1 : (fun p : Fin 3 => if h : p.val < 2 then e4.symm j ⟨p.val, h⟩ else s) = e6.symm w := by
    funext p r; fin_cases p <;> fin_cases r <;> rfl
  have h2 : (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑(mkPktPerm4 sw b0 b1)) ⟨p.val, h⟩ else s) =
      e6.symm (w ∘ ⇑(mkPktPerm ρ b)) := by
    funext p r
    fin_cases p <;> fin_cases r <;> cases sw <;> cases b0 <;> cases b1 <;> rfl
  rw [h1, h2, isPkt3Sym_comp_mkPktPerm hΨ ρ b w]

/-- Every permutation `σ : Perm (Fin 4)` factors uniquely into a `mkPktPerm4` times a representative
chosen by which element `{1, 2, 3}` is paired with `0`. -/
lemma wof_eq_uof_add_trU1 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) (k : Fin 4 → Fin 8) :
    wof Ψ D k = (3 : ℂ)⁻¹ * (uof Ψ D k + trU1 Ψ D k + trU1 Ψ D (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) := by
  unfold wof c2 A2of uof trU1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← add_mul, ← mul_assoc]
  congr 1
  -- Show `(24 : ℂ)⁻¹ * ∑ σ : Perm (Fin 4), Ψ (...) = 3⁻¹ * (term0 + term1 + term2)`.
  let j : Fin 4 → Fin 8 := Fin.cons a (Fin.cons b (e4.symm k 0))
  let s : Fin 2 → Fin 8 := e4.symm k 1
  let F : Perm (Fin 4) → ℂ := fun σ =>
    Ψ (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else s)
  let rep : Fin 3 → Perm (Fin 4) := ![1, Equiv.swap 1 2, Equiv.swap 1 3]
  -- Bijection `(Fin 3 × Bool × Bool × Bool) ≃ Perm (Fin 4)` via `(r, sw, b0, b1) ↦ rep r * mkPktPerm4 sw b0 b1`
  let φ : Fin 3 × Bool × Bool × Bool → Perm (Fin 4) :=
    fun ⟨r, sw, b0, b1⟩ => rep r * mkPktPerm4 sw b0 b1
  have hφ_inj : Function.Injective φ := by
    decide
  have hφ_surj : Function.Surjective φ := by
    have hcard : Fintype.card (Fin 3 × Bool × Bool × Bool) = Fintype.card (Perm (Fin 4)) := by decide
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩ |>.2
  let eφ : (Fin 3 × Bool × Bool × Bool) ≃ Perm (Fin 4) := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hsum : ∑ σ : Perm (Fin 4), F σ = (8 : ℂ) * (F (rep 0) + F (rep 1) + F (rep 2)) := by
    rw [← Equiv.sum_comp eφ]
    have hval : ∀ x : Fin 3 × Bool × Bool × Bool, F (eφ x) = F (rep x.1) := fun ⟨r, sw, b0, b1⟩ => by
      dsimp only [eφ, Equiv.ofBijective_apply, φ, F]
      exact isPkt3Sym_A2_comp hΨ sw b0 b1 (j ∘ ⇑(rep r)) s
    simp_rw [hval, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Fin.sum_univ_three]
    ring
  have hf0 : F (rep 0) =
      Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm k 0 else e4.symm k 1) := by
    dsimp only [F, rep]; congr 1; funext p r; fin_cases p <;> fin_cases r <;> rfl
  have hf1 : F (rep 1) =
      Ψ (fun p : Fin 3 => if p = 0 then ![a, k 0] else if p = 1 then ![b, k 1] else ![k 2, k 3]) := by
    dsimp only [F, rep]; congr 1; funext p r; fin_cases p <;> fin_cases r <;> rfl
  have hf2 : F (rep 2) =
      Ψ (fun p : Fin 3 => if p = 0 then ![a, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 0]
        else if p = 1 then ![b, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1]
        else ![(k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 2, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3]) := by
    have hflip := isPkt3Sym_flip hΨ 1 (fun p : Fin 3 =>
      if p = 0 then ![a, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 0]
      else if p = 1 then ![b, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1]
      else ![(k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 2, (k ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3])
    rw [← hflip]
    dsimp only [F, rep]; congr 1; funext p r
    fin_cases p <;> fin_cases r <;> rfl
  change ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ * ∑ σ : Perm (Fin 4), F σ = _
  rw [hsum, hf0, hf1, hf2]
  norm_num [Nat.factorial]; ring

lemma symP_trU1_eq {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) :
    symP (trU1 Ψ D) = (3 / 2 : ℂ) • pwof Ψ D - (1 / 2 : ℂ) • puof Ψ D := by
  have h1 : ∀ k, symP (wof Ψ D) k =
      (3 : ℂ)⁻¹ * (symP (uof Ψ D) k + symP (trU1 Ψ D) k + symP (trU1 Ψ D) k) := by
    intro k
    unfold symP
    simp_rw [wof_eq_uof_add_trU1 hΨ D, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsw : ∑ σ : Perm (Fin 4), trU1 Ψ D ((k ∘ ⇑σ) ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) =
        ∑ σ : Perm (Fin 4), trU1 Ψ D (k ∘ ⇑σ) := by
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1))]
      refine Finset.sum_congr rfl fun σ _ => rfl
    rw [hsw]; ring
  funext k
  have hk := h1 k
  simp only [pwof, puof, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(3 / 2 : ℂ) * hk

/-- Lift `ρ : Perm (Fin 4)` to `Perm (Fin 6)` fixing `0` and `1` and permuting `2, 3, 4, 5`. -/
def lift4Same (ρ : Perm (Fin 4)) : Perm (Fin 6) where
  toFun := fun i => if h : i.val < 2 then i else ⟨(ρ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  invFun := fun i => if h : i.val < 2 then i else ⟨(ρ.symm ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  left_inv := fun i => by
    dsimp only; by_cases h : i.val < 2
    · rw [dif_pos h, dif_pos h]
    · have hρ := (ρ ⟨i.val - 2, by omega⟩).isLt
      have hge : ¬ ((ρ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      rw [dif_neg h, dif_neg hge]
      ext; dsimp only
      have : (⟨(ρ ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) = ρ ⟨i.val - 2, by omega⟩ := by
        ext; simp
      rw [this, ρ.symm_apply_apply]; dsimp only; omega
  right_inv := fun i => by
    dsimp only; by_cases h : i.val < 2
    · rw [dif_pos h, dif_pos h]
    · have hρ := (ρ.symm ⟨i.val - 2, by omega⟩).isLt
      have hge : ¬ ((ρ.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      rw [dif_neg h, dif_neg hge]
      ext; dsimp only
      have : (⟨(ρ.symm ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) = ρ.symm ⟨i.val - 2, by omega⟩ := by
        ext; simp
      rw [this, ρ.apply_symm_apply]; dsimp only; omega

/-- Fixed permutation of `Fin 6` swapping `1` and `2`, so `0 ↦ 0, 2 ↦ 1, (1,3,4,5) ↦ (2,3,4,5)`. -/
def swap12_6 : Perm (Fin 6) := Equiv.swap 1 2

/-- For any distinct `i, j : Fin 6`, choose a packet-preserving perm sending `(0, 1) ↦ (i, j)`
(if same packet) or `(0, 2) ↦ (i, j)` (if different packets). -/
def pktRep (i j : Fin 6) : Perm (Fin 6) :=
  let p : Fin 3 := ⟨i.val / 2, by omega⟩
  let q : Fin 3 := ⟨j.val / 2, by omega⟩
  let bi : Bool := decide (i.val % 2 = 1)
  let bj : Bool := decide (j.val % 2 = 1)
  if p = q then
    mkPktPerm (Equiv.swap 0 p) (fun r => if r = 0 then bi else false)
  else
    let ρ1 : Perm (Fin 3) := Equiv.swap 0 p
    let ρ2 : Perm (Fin 3) := Equiv.swap 1 (ρ1.symm q)
    mkPktPerm (ρ1 * ρ2) (fun r => if r = 0 then bi else if r = 1 then bj else false)

lemma pktRep_same {i j : Fin 6} (hne : i ≠ j) (hs : i.val / 2 = j.val / 2) :
    pktRep i j 0 = i ∧ pktRep i j 1 = j := by
  revert hne hs; revert i j; decide

lemma pktRep_diff {i j : Fin 6} (hd : i.val / 2 ≠ j.val / 2) :
    pktRep i j 0 = i ∧ pktRep i j 2 = j := by
  revert hd; revert i j; decide

lemma isPkt3Sym_comp_pktRep_symm {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (i j : Fin 6) (w : Fin 6 → Fin 8) :
    Ψ (e6.symm (w ∘ ⇑(pktRep i j).symm)) = Ψ (e6.symm w) := by
  unfold pktRep
  dsimp only
  split_ifs
  · exact isPkt3Sym_comp_mkPktPerm_symm hΨ _ _ w
  · exact isPkt3Sym_comp_mkPktPerm_symm hΨ _ _ w

lemma vof_eq_puof_add_symP_trU1 {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) (k : Fin 4 → Fin 8) :
    vof Ψ D k = (5 : ℂ)⁻¹ * puof Ψ D k + (4 / 5 : ℂ) * symP (trU1 Ψ D) k := by
  unfold vof c2 A3of puof symP uof trU1
  have hfac6 : ((Nat.factorial 6 : ℝ) : ℂ) = 720 := by norm_num [Nat.factorial]
  have hfac4 : ((Nat.factorial 4 : ℝ) : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [hfac6, hfac4]
  -- Move the `∑ a, ∑ b` inside both sides!
  have hrhs1 : (5 : ℂ)⁻¹ * ((24 : ℂ)⁻¹ * ∑ ρ : Perm (Fin 4),
      ∑ a : Fin 8, ∑ b : Fin 8,
        Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (k ∘ ⇑ρ) 0 else e4.symm (k ∘ ⇑ρ) 1) *
          star (D ![a, b])) =
      ∑ a : Fin 8, ∑ b : Fin 8,
        ((720 : ℂ)⁻¹ * (6 * ∑ ρ : Perm (Fin 4),
          Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (k ∘ ⇑ρ) 0 else e4.symm (k ∘ ⇑ρ) 1))) *
          star (D ![a, b]) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin 4))))]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; ring
  have hrhs2 : (4 / 5 : ℂ) * ((24 : ℂ)⁻¹ * ∑ ρ : Perm (Fin 4),
      ∑ a : Fin 8, ∑ b : Fin 8,
        Ψ (fun p : Fin 3 => if p = 0 then ![a, (k ∘ ⇑ρ) 0] else if p = 1 then ![b, (k ∘ ⇑ρ) 1] else ![(k ∘ ⇑ρ) 2, (k ∘ ⇑ρ) 3]) *
          star (D ![a, b])) =
      ∑ a : Fin 8, ∑ b : Fin 8,
        ((720 : ℂ)⁻¹ * (24 * ∑ ρ : Perm (Fin 4),
          Ψ (fun p : Fin 3 => if p = 0 then ![a, (k ∘ ⇑ρ) 0] else if p = 1 then ![b, (k ∘ ⇑ρ) 1] else ![(k ∘ ⇑ρ) 2, (k ∘ ⇑ρ) 3]))) *
          star (D ![a, b]) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin 4))))]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [hrhs1, hrhs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_mul]
  congr 1
  rw [← mul_add]
  congr 1
  -- Now prove the `Perm (Fin 6)` sum equals `6 * sum_same + 24 * sum_diff`!
  let v : Fin 6 → Fin 8 := Fin.cons a (Fin.cons b k)
  let Pairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun pq : Fin 6 × Fin 6 => pq.1 ≠ pq.2)
  let SameP : Finset (Fin 6 × Fin 6) := Pairs.filter (fun pq => pq.1.val / 2 = pq.2.val / 2)
  let DiffP : Finset (Fin 6 × Fin 6) := Pairs.filter (fun pq => pq.1.val / 2 ≠ pq.2.val / 2)
  have hSameCard : SameP.card = 6 := by decide
  have hDiffCard : DiffP.card = 24 := by decide
  let φ : {pq : Fin 6 × Fin 6 // pq ∈ Pairs} × Perm (Fin 4) → Perm (Fin 6) :=
    fun ⟨⟨⟨i, j⟩, _⟩, ρ⟩ =>
      if i.val / 2 = j.val / 2 then lift4Same ρ * (pktRep i j).symm
      else (lift4Same ρ * swap12_6) * (pktRep i j).symm
  have hφ_symm01 : ∀ (pq : {pq : Fin 6 × Fin 6 // pq ∈ Pairs}) (ρ : Perm (Fin 4)),
      (φ (pq, ρ)).symm 0 = pq.1.1 ∧ (φ (pq, ρ)).symm 1 = pq.1.2 := by
    intro ⟨⟨i, j⟩, hij⟩ ρ
    have hne : i ≠ j := (Finset.mem_filter.mp hij).2
    dsimp only [φ]
    split_ifs with hs
    · have ⟨h0, h1⟩ := pktRep_same hne hs
      have hl0 : (lift4Same ρ).symm 0 = 0 := by simp [lift4Same]
      have hl1 : (lift4Same ρ).symm 1 = 1 := by simp [lift4Same]
      have hmul : (lift4Same ρ * (pktRep i j).symm).symm = pktRep i j * (lift4Same ρ).symm := by
        rw [← Equiv.Perm.inv_def, _root_.mul_inv_rev]; simp [Equiv.Perm.inv_def]
      rw [hmul]; simp [Equiv.Perm.mul_apply, hl0, hl1, h0, h1]
    · have ⟨h0, h2⟩ := pktRep_diff hs
      have hl0 : (lift4Same ρ).symm 0 = 0 := by simp [lift4Same]
      have hl1 : (lift4Same ρ).symm 1 = 1 := by simp [lift4Same]
      have hs0 : swap12_6.symm 0 = 0 := by decide
      have hs1 : swap12_6.symm 1 = 2 := by decide
      have hmul : (lift4Same ρ * swap12_6 * (pktRep i j).symm).symm =
          pktRep i j * (swap12_6.symm * (lift4Same ρ).symm) := by
        rw [← Equiv.Perm.inv_def, _root_.mul_inv_rev, _root_.mul_inv_rev]; simp [Equiv.Perm.inv_def, mul_assoc]
      rw [hmul]; simp [Equiv.Perm.mul_apply, hl0, hl1, hs0, hs1, h0, h2]
  have hφ_inj : Function.Injective φ := by
    intro ⟨pq₁, ρ₁⟩ ⟨pq₂, ρ₂⟩ heq
    have h01₁ := hφ_symm01 pq₁ ρ₁
    have h01₂ := hφ_symm01 pq₂ ρ₂
    rw [heq] at h01₁
    have hpq : pq₁ = pq₂ := Subtype.ext (Prod.ext (h01₁.1.symm.trans h01₂.1) (h01₁.2.symm.trans h01₂.2))
    subst hpq
    congr 1
    dsimp only [φ] at heq
    have hlift_inj : ∀ r₁ r₂ : Perm (Fin 4), lift4Same r₁ = lift4Same r₂ → r₁ = r₂ := by
      intro r₁ r₂ hlift; ext r
      have hr := congrArg (fun τ : Perm (Fin 6) => (τ ⟨r.val + 2, by omega⟩).val) hlift
      simp only [lift4Same, Equiv.coe_fn_mk] at hr
      have hge : ¬ (r.val + 2 < 2) := by omega
      rw [dif_neg hge, dif_neg hge] at hr
      have hsub : (⟨r.val + 2 - 2, by omega⟩ : Fin 4) = r := by ext; simp
      have hval : (r₁ ⟨r.val + 2 - 2, by omega⟩).val + 2 = (r₂ ⟨r.val + 2 - 2, by omega⟩).val + 2 := hr
      rw [hsub] at hval; omega
    split_ifs at heq with hs
    · exact hlift_inj ρ₁ ρ₂ (mul_right_cancel heq)
    · exact hlift_inj ρ₁ ρ₂ (mul_right_cancel (mul_right_cancel heq))
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    have hp : Fintype.card {pq : Fin 6 × Fin 6 // pq ∈ Pairs} = 30 := by
      rw [Fintype.card_coe]; decide
    rw [Fintype.card_prod, hp, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    norm_num [Nat.factorial]
  let eφ := Equiv.ofBijective φ hφ_bij
  rw [← Equiv.sum_comp eφ, Fintype.sum_prod_type]
  -- Evaluate each fiber sum over `ρ : Perm (Fin 4)`!
  have hfiber : ∀ pq : {pq : Fin 6 × Fin 6 // pq ∈ Pairs},
      ∑ ρ : Perm (Fin 4), Ψ (e6.symm (v ∘ ⇑(eφ (pq, ρ)))) =
        if pq.1.1.val / 2 = pq.1.2.val / 2 then
          ∑ ρ : Perm (Fin 4),
            Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (k ∘ ⇑ρ) 0 else e4.symm (k ∘ ⇑ρ) 1)
        else
          ∑ ρ : Perm (Fin 4),
            Ψ (fun p : Fin 3 => if p = 0 then ![a, (k ∘ ⇑ρ) 0] else if p = 1 then ![b, (k ∘ ⇑ρ) 1] else ![(k ∘ ⇑ρ) 2, (k ∘ ⇑ρ) 3]) := by
    intro ⟨⟨i, j⟩, hij⟩
    by_cases hs : i.val / 2 = j.val / 2
    · rw [if_pos hs]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have heval : eφ (⟨(i, j), hij⟩, ρ) = lift4Same ρ * (pktRep i j).symm := by
        simp [eφ, φ, hs]
      rw [heval]
      have hcomp : v ∘ ⇑(lift4Same ρ * (pktRep i j).symm) = (v ∘ ⇑(lift4Same ρ)) ∘ ⇑(pktRep i j).symm := rfl
      rw [hcomp, isPkt3Sym_comp_pktRep_symm hΨ i j]
      congr 1; funext p r
      have hv_lift : ∀ q : Fin 4, v (lift4Same ρ ⟨q.val + 2, by omega⟩) = k (ρ q) := fun q => by
        have hge : ¬ (q.val + 2 < 2) := by omega
        have hsub : (⟨q.val + 2 - 2, by omega⟩ : Fin 4) = q := by ext; simp
        simp only [lift4Same, Equiv.coe_fn_mk, dif_neg hge, hsub, v]
        have hss : (⟨(ρ q).val + 2, by omega⟩ : Fin 6) = (ρ q).succ.succ := by ext; simp
        rw [hss]; simp
      fin_cases p <;> fin_cases r
      · simp [e6, v, lift4Same]
      · simp [e6, v, lift4Same]
      · simpa [e6, e4] using hv_lift 0
      · simpa [e6, e4] using hv_lift 1
      · simpa [e6, e4] using hv_lift 2
      · simpa [e6, e4] using hv_lift 3
    · rw [if_neg hs]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have heval : eφ (⟨(i, j), hij⟩, ρ) = (lift4Same ρ * swap12_6) * (pktRep i j).symm := by
        simp [eφ, φ, hs]
      rw [heval]
      have hcomp : v ∘ ⇑(lift4Same ρ * swap12_6 * (pktRep i j).symm) =
          (v ∘ ⇑(lift4Same ρ * swap12_6)) ∘ ⇑(pktRep i j).symm := rfl
      rw [hcomp, isPkt3Sym_comp_pktRep_symm hΨ i j]
      congr 1; funext p r
      have hv_lift : ∀ q : Fin 4, v (lift4Same ρ ⟨q.val + 2, by omega⟩) = k (ρ q) := fun q => by
        have hge : ¬ (q.val + 2 < 2) := by omega
        have hsub : (⟨q.val + 2 - 2, by omega⟩ : Fin 4) = q := by ext; simp
        simp only [lift4Same, Equiv.coe_fn_mk, dif_neg hge, hsub, v]
        have hss : (⟨(ρ q).val + 2, by omega⟩ : Fin 6) = (ρ q).succ.succ := by ext; simp
        rw [hss]; simp
      have hs0 : swap12_6 0 = 0 := by decide
      have hs1 : swap12_6 1 = 2 := by decide
      have hs2 : swap12_6 2 = 1 := by decide
      have hs3 : swap12_6 3 = 3 := by decide
      have hs4 : swap12_6 4 = 4 := by decide
      have hs5 : swap12_6 5 = 5 := by decide
      fin_cases p <;> fin_cases r
      · simp [e6, v, lift4Same, Equiv.Perm.mul_apply, hs0]
      · simp only [e6, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.Perm.mul_apply,
          Fin.val_zero, Fin.val_one, mul_zero, zero_add]
        change v (lift4Same ρ (swap12_6 1)) = k (ρ 0)
        rw [hs1]; exact hv_lift 0
      · simp [e6, v, lift4Same, Equiv.Perm.mul_apply, hs2]
      · simp only [e6, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.Perm.mul_apply,
          Fin.val_one, mul_one]
        change v (lift4Same ρ (swap12_6 3)) = k (ρ 1)
        rw [hs3]; exact hv_lift 1
      · simp only [e6, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.Perm.mul_apply]
        change v (lift4Same ρ (swap12_6 4)) = k (ρ 2)
        rw [hs4]; exact hv_lift 2
      · simp only [e6, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.Perm.mul_apply]
        change v (lift4Same ρ (swap12_6 5)) = k (ρ 3)
        rw [hs5]; exact hv_lift 3
  change ∑ pq : {pq : Fin 6 × Fin 6 // pq ∈ Pairs},
      ∑ ρ : Perm (Fin 4), Ψ (e6.symm (v ∘ ⇑(eφ (pq, ρ)))) = _
  simp_rw [hfiber]
  rw [Finset.sum_coe_sort Pairs (fun pq =>
    if pq.1.val / 2 = pq.2.val / 2 then
      ∑ ρ : Perm (Fin 4),
        Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm (k ∘ ⇑ρ) 0 else e4.symm (k ∘ ⇑ρ) 1)
    else
      ∑ ρ : Perm (Fin 4),
        Ψ (fun p : Fin 3 => if p = 0 then ![a, (k ∘ ⇑ρ) 0] else if p = 1 then ![b, (k ∘ ⇑ρ) 1] else ![(k ∘ ⇑ρ) 2, (k ∘ ⇑ρ) 3]))]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  change SameP.card • _ + DiffP.card • _ = _
  rw [hSameCard, hDiffCard, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

lemma vof_eq_pwof_sub_puof {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) (D : Tensor 2) :
    vof Ψ D = (6 / 5 : ℂ) • pwof Ψ D - (1 / 5 : ℂ) • puof Ψ D := by
  funext k
  rw [vof_eq_puof_add_symP_trU1 hΨ D k, symP_trU1_eq hΨ D]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

-- ### The 5 Creation Operators and their Exact Inner Products / Gram Matrices

/-- Creation operator `ιUa` inserting `(r = d)` with `d ∈ S = {0, 1}`. -/
def ιUa (z : Tensor 4) : (Fin 4 → Fin 8) × (Fin 8 × Fin 8) → ℂ :=
  fun ⟨k4, r, d⟩ => if d.val < 2 ∧ r = d then z k4 else 0

/-- Creation operator `ιUb` inserting `d ∈ S = {0, 1}` into one of the 4 slots of `k4`. -/
noncomputable def ιUb (z : Tensor 4) : (Fin 4 → Fin 8) × (Fin 8 × Fin 8) → ℂ :=
  fun ⟨k4, r, d⟩ =>
    if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m : Fin 4, if k4 m = d then z (Function.update k4 m r) else 0
    else 0

/-- Creation operator `ιWa` inserting `d = j 3 ∈ S` into one of the 3 slots `j 0, j 1, j 2`. -/
noncomputable def ιWa (z : Tensor 4) : (Fin 2 → Fin 8) × (Fin 4 → Fin 8) → ℂ :=
  fun ⟨s, j⟩ =>
    if (j 3).val < 2 then
      (3 : ℂ)⁻¹ * ∑ m : Fin 3,
        if j m.castSucc = j 3 then z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s) else 0
    else 0

/-- Creation operator `ιWb` inserting `d = j 3 ∈ S` into one of the 2 slots of `s`. -/
noncomputable def ιWb (z : Tensor 4) : (Fin 2 → Fin 8) × (Fin 4 → Fin 8) → ℂ :=
  fun ⟨s, j⟩ =>
    if (j 3).val < 2 then
      (2 : ℂ)⁻¹ * ∑ r : Fin 2,
        if s r = j 3 then z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) else 0
    else 0

/-- Creation operator `ιV` inserting `d = j 5 ∈ S` into one of the 5 slots `j 0 .. j 4`. -/
noncomputable def ιV (z : Tensor 4) : Tensor 6 :=
  fun j =>
    if (j 5).val < 2 then
      (5 : ℂ)⁻¹ * ∑ m : Fin 5,
        if j m.castSucc = j 5 then z (fun r : Fin 4 => j (m.succAbove r).castSucc) else 0
    else 0

lemma ip_U1_ιUa {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D) (z : Tensor 4) :
    ip (U1of Ψ D) (ιUa z) = ip (uof Ψ D) z := by
  unfold ip ιUa U1of uof c1 A1of
  have hvec : ∀ a r d : Fin 8,
      Fin.cons a (fun q : Fin 1 => (![r, d] : Fin 2 → Fin 8) q.castSucc) = ![a, r] :=
    fun a r d => by funext q; fin_cases q <;> rfl
  have hlast : ∀ r d : Fin 8, (![r, d] : Fin 2 → Fin 8) (Fin.last 1) = d := fun _ _ => rfl
  simp_rw [hvec, hlast]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k4 _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∑ r : Fin 8, ∑ d : Fin 8,
      (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
        star (D ![a, d])) * star (if d.val < 2 ∧ r = d then z k4 else 0) =
      (∑ a : Fin 8, ∑ b : Fin 8,
        Ψ (fun p : Fin 3 => if p = 0 then ![a, b] else if p = 1 then e4.symm k4 0 else e4.symm k4 1) *
          star (D ![a, b])) * star (z k4) := by
    rw [Finset.sum_comm]
    have hd : ∀ d : Fin 8,
        ∑ r : Fin 8,
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
            star (D ![a, d])) * star (if d.val < 2 ∧ r = d then z k4 else 0) =
        (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then ![a, d] else if p = 1 then e4.symm k4 0 else e4.symm k4 1) *
          star (D ![a, d])) * star (z k4) := by
      intro d
      by_cases hlt : d.val < 2
      · rw [Finset.sum_eq_single d]
        · simp only [hlt, true_and, ↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          have hsw := hΨ.1 (Equiv.swap (0 : Fin 3) 1)
            (fun p : Fin 3 => if p = 0 then ![a, d] else if p = 1 then e4.symm k4 0 else e4.symm k4 1)
          convert hsw using 2
          funext p; fin_cases p <;> rfl
        · intro r _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hge : 2 ≤ d.val := by omega
        have hz : ∀ a : Fin 8, D ![a, d] = 0 := fun a => hSupp.apply_pair (Or.inr hge)
        simp [hlt, hz]
    simp_rw [hd, ← Finset.sum_mul]
    congr 1; exact Finset.sum_comm
  exact hinner

lemma ip_U1_ιUb {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D)
    {z : Tensor 4} (hz : IsSym z) :
    ip (U1of Ψ D) (ιUb z) = ip (symP (trU1 Ψ D)) z := by
  rw [← ip_symP_right, symP_of_isSym hz]
  unfold ip ιUb U1of trU1 c1 A1of
  have hvec : ∀ a r d : Fin 8,
      Fin.cons a (fun q : Fin 1 => (![r, d] : Fin 2 → Fin 8) q.castSucc) = ![a, r] :=
    fun a r d => by funext q; fin_cases q <;> rfl
  have hlast : ∀ r d : Fin 8, (![r, d] : Fin 2 → Fin 8) (Fin.last 1) = d := fun _ _ => rfl
  simp_rw [hvec, hlast]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
  have hslot : ∀ m : Fin 4,
      ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
        (if d.val < 2 then
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
            star (D ![a, d])) * (if k4 m = d then star (z (Function.update k4 m r)) else 0)
        else 0) =
      ∑ k4 : Fin 4 → Fin 8,
        (∑ a : Fin 8, ∑ b : Fin 8,
          Ψ (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![b, k4 1] else ![k4 2, k4 3]) *
            star (D ![a, b])) * star (z k4) := by
    intro m
    let eR : ((Fin 4 → Fin 8) × Fin 8) ≃ ((Fin 4 → Fin 8) × Fin 8) :=
      { toFun := fun ⟨k4, r⟩ => (Function.update k4 m r, k4 m)
        invFun := fun ⟨k4', d'⟩ => (Function.update k4' m d', k4' m)
        left_inv := fun ⟨k4, r⟩ => Prod.ext (funext fun x => by by_cases hx : x = m <;> simp [hx]) (by simp)
        right_inv := fun ⟨k4', d'⟩ => Prod.ext (funext fun x => by by_cases hx : x = m <;> simp [hx]) (by simp) }
    have hstep1 :
        ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
          (if d.val < 2 then
            (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
              star (D ![a, d])) * (if k4 m = d then star (z (Function.update k4 m r)) else 0)
          else 0) =
        ∑ k4' : Fin 4 → Fin 8, ∑ d : Fin 8,
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm (Function.update k4' m d) 0
              else if p = 1 then ![a, k4' m] else e4.symm (Function.update k4' m d) 1) *
            star (D ![a, d])) * star (z k4') := by
      rw [← Fintype.sum_prod_type (f := fun p : (Fin 4 → Fin 8) × Fin 8 =>
        ∑ d : Fin 8, (if d.val < 2 then
          (∑ a : Fin 8, Ψ (fun q : Fin 3 => if q = 0 then e4.symm p.1 0 else if q = 1 then ![a, p.2] else e4.symm p.1 1) *
            star (D ![a, d])) * (if p.1 m = d then star (z (Function.update p.1 m p.2)) else 0)
        else 0))]
      rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k4' _ => ?_
      have hmid : ∀ d' : Fin 8,
          ∑ d : Fin 8,
            (if d.val < 2 then
              (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm (Function.update k4' m d') 0
                else if p = 1 then ![a, k4' m] else e4.symm (Function.update k4' m d') 1) *
                star (D ![a, d])) * (if d' = d then star (z k4') else 0)
            else 0) =
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm (Function.update k4' m d') 0
              else if p = 1 then ![a, k4' m] else e4.symm (Function.update k4' m d') 1) *
            star (D ![a, d'])) * star (z k4') := by
        intro d'
        rw [Finset.sum_eq_single d']
        · by_cases hlt : d'.val < 2
          · simp [hlt]
          · have hge : 2 ≤ d'.val := by omega
            have hdz : ∀ a : Fin 8, D ![a, d'] = 0 := fun a => hSupp.apply_pair (Or.inr hge)
            simp [hlt, hdz]
        · intro d _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Finset.sum_congr rfl fun d' _ => ?_
      have hu1 : (eR.symm (k4', d')).1 = Function.update k4' m d' := rfl
      have hu2 : (eR.symm (k4', d')).2 = k4' m := rfl
      have hu3 : Function.update (Function.update k4' m d') m (k4' m) = k4' := by
        funext x; by_cases hx : x = m <;> simp [hx]
      have hu4 : (Function.update k4' m d') m = d' := by simp
      simpa only [hu1, hu2, hu3, hu4] using hmid d'
    rw [hstep1]
    let π : Perm (Fin 4) := match m with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => Equiv.swap 0 1
      | ⟨2, _⟩ => { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1], left_inv := by decide, right_inv := by decide }
      | ⟨3, _⟩ => { toFun := ![3, 2, 0, 1], invFun := ![2, 3, 1, 0], left_inv := by decide, right_inv := by decide }
    let eπ : (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun k => k ∘ π.symm
        invFun := fun k => k ∘ π
        left_inv := fun k => by funext r; simp
        right_inv := fun k => by funext r; simp }
    rw [← Equiv.sum_comp eπ]
    refine Finset.sum_congr rfl fun k4 _ => ?_
    have hzπ : z (eπ k4) = z k4 := hz π.symm k4
    rw [hzπ, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1
    fin_cases m
    · have hsw := hΨ.1 (Equiv.swap (0 : Fin 3) 1)
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3])
      convert hsw using 2; funext p r; fin_cases p <;> fin_cases r <;> rfl
    · have h1 := isPkt3Sym_flip hΨ 0
        (fun p : Fin 3 => if p = 0 then ![d, k4 1] else if p = 1 then ![a, k4 0] else ![k4 2, k4 3])
      have h2 := hΨ.1 (Equiv.swap (0 : Fin 3) 1)
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3])
      have hlhs : (fun p : Fin 3 => if p = 0 then e4.symm (Function.update (eπ k4) 1 d) 0
          else if p = 1 then ![a, (eπ k4) 1] else e4.symm (Function.update (eπ k4) 1 d) 1) =
        (fun p : Fin 3 => if p = 0 then ![(![d, k4 1]) 1, (![d, k4 1]) 0]
          else if p = 1 then ![a, k4 0] else ![k4 2, k4 3]) := by
        funext p r; fin_cases p <;> fin_cases r <;>
          simp [e4, eπ, π, Function.update, Equiv.swap_apply_def]
      have hmid : (fun p : Fin 3 => if p = 0 then ![d, k4 1] else if p = 1 then ![a, k4 0] else ![k4 2, k4 3]) =
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3]) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) := by
        funext p r; fin_cases p <;> fin_cases r <;> rfl
      change Ψ (fun p : Fin 3 => if p = 0 then e4.symm (Function.update (eπ k4) 1 d) 0
          else if p = 1 then ![a, (eπ k4) 1] else e4.symm (Function.update (eπ k4) 1 d) 1) = _
      rw [hlhs]
      have h1' : Ψ (fun p : Fin 3 => if p = 0 then ![(![d, k4 1]) 1, (![d, k4 1]) 0]
          else if p = 1 then ![a, k4 0] else ![k4 2, k4 3]) =
          Ψ (fun p : Fin 3 => if p = 0 then ![d, k4 1] else if p = 1 then ![a, k4 0] else ![k4 2, k4 3]) := by
        convert h1 using 2; funext p r; fin_cases p <;> fin_cases r <;> rfl
      rw [h1', hmid]; exact h2
    · let ρ3 : Perm (Fin 3) := { toFun := ![2, 0, 1], invFun := ![1, 2, 0], left_inv := by decide, right_inv := by decide }
      have hsw := hΨ.1 ρ3
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3])
      convert hsw using 2; funext p r; fin_cases p <;> fin_cases r <;> simp [e4, eπ, π, ρ3]
    · have h1 := isPkt3Sym_flip hΨ 2
        (fun p : Fin 3 => if p = 0 then ![k4 2, k4 3] else if p = 1 then ![a, k4 0] else ![d, k4 1])
      let ρ3 : Perm (Fin 3) := { toFun := ![2, 0, 1], invFun := ![1, 2, 0], left_inv := by decide, right_inv := by decide }
      have h2 := hΨ.1 ρ3
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3])
      have hlhs : (fun p : Fin 3 => if p = 0 then e4.symm (Function.update (eπ k4) 3 d) 0
          else if p = 1 then ![a, (eπ k4) 3] else e4.symm (Function.update (eπ k4) 3 d) 1) =
        (fun p : Fin 3 => if p = 2 then ![(![d, k4 1]) 1, (![d, k4 1]) 0]
          else if p = 0 then ![k4 2, k4 3] else ![a, k4 0]) := by
        funext p r; fin_cases p <;> fin_cases r <;> simp [e4, eπ, π, Function.update]
      have hmid : (fun p : Fin 3 => if p = 0 then ![k4 2, k4 3] else if p = 1 then ![a, k4 0] else ![d, k4 1]) =
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3]) ∘ ⇑ρ3 := by
        funext p r; fin_cases p <;> fin_cases r <;> rfl
      change Ψ (fun p : Fin 3 => if p = 0 then e4.symm (Function.update (eπ k4) 3 d) 0
          else if p = 1 then ![a, (eπ k4) 3] else e4.symm (Function.update (eπ k4) 3 d) 1) = _
      rw [hlhs]
      have h1' : Ψ (fun p : Fin 3 => if p = 2 then ![(![d, k4 1]) 1, (![d, k4 1]) 0]
          else if p = 0 then ![k4 2, k4 3] else ![a, k4 0]) =
          Ψ (fun p : Fin 3 => if p = 0 then ![k4 2, k4 3] else if p = 1 then ![a, k4 0] else ![d, k4 1]) := by
        convert h1 using 2; funext p r; fin_cases p <;> fin_cases r <;> rfl
      rw [h1', hmid]; exact h2
  have hcomb : ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
      (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
        star (D ![a, d])) *
        star (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m : Fin 4, if k4 m = d then z (Function.update k4 m r) else 0 else 0) =
      (4 : ℂ)⁻¹ * ∑ m : Fin 4, ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
        (if d.val < 2 then
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
            star (D ![a, d])) * (if k4 m = d then star (z (Function.update k4 m r)) else 0)
        else 0) := by
    have hpull : ∀ k4 r d,
        (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
          star (D ![a, d])) *
          star (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m : Fin 4, if k4 m = d then z (Function.update k4 m r) else 0 else 0) =
        ∑ m : Fin 4, (4 : ℂ)⁻¹ * (if d.val < 2 then
          (∑ a : Fin 8, Ψ (fun p : Fin 3 => if p = 0 then e4.symm k4 0 else if p = 1 then ![a, r] else e4.symm k4 1) *
            star (D ![a, d])) * (if k4 m = d then star (z (Function.update k4 m r)) else 0)
        else 0) := fun k4 r d => by
      by_cases hlt : d.val < 2
      · simp only [hlt, ↓reduceIte, star_mul', h4, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp <;> ring
      · simp [hlt]
    simp_rw [hpull]
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k4 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  rw [hcomb]
  simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma ip_W1_ιWa {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D)
    {z : Tensor 4} (hz : IsSym z) :
    ip (W1of Ψ D) (ιWa z) = ip (pwof Ψ D) z := by
  unfold pwof
  rw [← ip_symP_right, symP_of_isSym hz]
  unfold ip ιWa W1of wof c1 c2
  rw [Fintype.sum_prod_type]
  have h3 : star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by simp
  have hslot : ∀ m : Fin 3,
      ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (if (j 3).val < 2 then
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun r : Fin 3 => j r.castSucc)) * star (D ![a, j 3])) *
            (if j m.castSucc = j 3 then star (z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s)) else 0)
        else 0) =
      ∑ k4 : Fin 4 → Fin 8,
        (∑ a : Fin 8, ∑ b : Fin 8, A2of Ψ (e4.symm k4 1) (Fin.cons a (Fin.cons b (e4.symm k4 0))) *
          star (D ![a, b])) * star (z k4) := by
    intro m
    have hsplit :
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 then
            (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun r : Fin 3 => j r.castSucc)) * star (D ![a, j 3])) *
              (if j m.castSucc = j 3 then star (z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s)) else 0)
          else 0) =
        ∑ s : Fin 2 → Fin 8, ∑ u : Fin 2 → Fin 8, ∑ d : Fin 8,
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (Fin.cons d u)) * star (D ![a, d])) *
            star (z (append2 u s)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      let eM : ((Fin 2 → Fin 8) × Fin 8 × Fin 8) ≃ (Fin 4 → Fin 8) :=
        match m with
        | ⟨0, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![x, u 0, u 1, d], invFun := fun j => (![j 1, j 2], j 0, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨1, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, x, u 1, d], invFun := fun j => (![j 0, j 2], j 1, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨2, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, u 1, x, d], invFun := fun j => (![j 0, j 1], j 2, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hA2sym : IsSym (A2of Ψ s) := symP_isSym _
      have h1 : ∀ x : Fin 8, eM (u, x, d) 3 = d ∧ eM (u, x, d) m.castSucc = x ∧
          (fun r : Fin 2 => eM (u, x, d) (m.succAbove r).castSucc) = u := fun x => by
        fin_cases m <;> refine ⟨rfl, rfl, by funext r; fin_cases r <;> rfl⟩
      rw [Finset.sum_eq_single d]
      · obtain ⟨hd3, hdm, hdu⟩ := h1 d
        rw [hd3, hdm, hdu]
        by_cases hlt : d.val < 2
        · simp only [hlt, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          -- `A2of Ψ s` is `IsSym`, so permute `d` to position 1!
          fin_cases m
          · congr 1; funext k; fin_cases k <;> rfl
          · have h := hA2sym (Equiv.swap 1 2) (Fin.cons a (Fin.cons d u))
            convert h using 2; funext k; fin_cases k <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![0, 2, 3, 1], invFun := ![0, 3, 1, 2], left_inv := by decide, right_inv := by decide }
            have h := hA2sym σ (Fin.cons a (Fin.cons d u))
            convert h using 2; funext k; fin_cases k <;> rfl
        · have hge : 2 ≤ d.val := by omega
          have hdz : ∀ a : Fin 8, D ![a, d] = 0 := fun a => hSupp.apply_pair (Or.inr hge)
          simp [hlt, hdz]
      · intro x _ hne
        obtain ⟨hd3, hdm, _⟩ := h1 x
        rw [hd3, hdm]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, Finset.sum_comm]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) =>
      ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ p.2 (Fin.cons a (Fin.cons d p.1)) * star (D ![a, d])) *
        star (z (append2 p.1 p.2)))]
    -- Reindex `(u, s)` to `k4 = append2 u s` via `e4`!
    let eUS : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun ⟨u, s⟩ => append2 u s
        invFun := fun k4 => (e4.symm k4 0, e4.symm k4 1)
        left_inv := fun ⟨u, s⟩ => by ext r <;> fin_cases r <;> rfl
        right_inv := fun k4 => by funext k; fin_cases k <;> rfl }
    rw [← Equiv.sum_comp eUS.symm]
    refine Finset.sum_congr rfl fun k4 _ => ?_
    change ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ (e4.symm k4 1) (Fin.cons a (Fin.cons d (e4.symm k4 0))) *
        star (D ![a, d])) * star (z (append2 (e4.symm k4 0) (e4.symm k4 1))) = _
    have happ : append2 (e4.symm k4 0) (e4.symm k4 1) = k4 := eUS.apply_symm_apply k4
    rw [happ, ← Finset.sum_mul, Finset.sum_comm]
  have hcomb :
      ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun r : Fin 3 => j r.castSucc)) * star (D ![a, j 3])) *
          star (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m : Fin 3,
            if j m.castSucc = j 3 then z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s) else 0 else 0) =
      (3 : ℂ)⁻¹ * ∑ m : Fin 3, ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (if (j 3).val < 2 then
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun r : Fin 3 => j r.castSucc)) * star (D ![a, j 3])) *
            (if j m.castSucc = j 3 then star (z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s)) else 0)
        else 0) := by
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : (j 3).val < 2
    · simp only [hlt, ↓reduceIte, star_mul', h3, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp <;> ring
    · simp [hlt]
  change ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
      (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun r : Fin 3 => j r.castSucc)) * star (D ![a, j 3])) *
        star (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m : Fin 3,
          if j m.castSucc = j 3 then z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s) else 0 else 0) = _
  rw [hcomb]
  simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma ip_W1_ιWb {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D)
    {z : Tensor 4} (hz : IsSym z) :
    ip (W1of Ψ D) (ιWb z) = ip (symP (trU1 Ψ D)) z := by
  rw [← ip_symP_right, symP_of_isSym hz]
  unfold ip ιWb W1of trU1 c1
  rw [Fintype.sum_prod_type]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  -- Both `r = 0` and `r = 1` give the same sum (since `A2of Ψ ![d, k0] = A2of Ψ ![k0, d]`)!
  have hA2_swap : ∀ (x y : Fin 8), A2of Ψ ![y, x] = A2of Ψ ![x, y] := fun x y => by
    funext j; unfold A2of symP
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have h := isPkt3Sym_flip hΨ 2
      (fun p : Fin 3 => if h : p.val < 2 then e4.symm (j ∘ ⇑σ) ⟨p.val, h⟩ else ![x, y])
    convert h using 2; funext p r; fin_cases p <;> fin_cases r <;> rfl
  have hslot : ∀ r : Fin 2,
      ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (if (j 3).val < 2 then
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
            (if s r = j 3 then star (z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc))) else 0)
        else 0) =
      ∑ k4 : Fin 4 → Fin 8,
        (∑ a : Fin 8, ∑ b : Fin 8,
          Ψ (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![b, k4 1] else ![k4 2, k4 3]) *
            star (D ![a, b])) * star (z k4) := by
    intro r
    let eS : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
      { toFun := fun ⟨x, y⟩ => if r = 0 then ![x, y] else ![y, x]
        invFun := fun s => (s r, s (1 - r))
        left_inv := fun ⟨x, y⟩ => by fin_cases r <;> rfl
        right_inv := fun s => by funext q; fin_cases r <;> fin_cases q <;> rfl }
    let eJ : ((Fin 3 → Fin 8) × Fin 8) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun ⟨u, d⟩ => ![u 0, u 1, u 2, d]
        invFun := fun j => (fun m : Fin 3 => j m.castSucc, j 3)
        left_inv := fun ⟨u, d⟩ => Prod.ext (funext fun m => by fin_cases m <;> rfl) rfl
        right_inv := fun j => by funext k; fin_cases k <;> rfl }
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
    have hreJ : ∀ x y : Fin 8,
        (∑ j : Fin 4 → Fin 8,
          if (j 3).val < 2 then
            (∑ a : Fin 8, A2of Ψ (eS (x, y)) (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
              (if eS (x, y) r = j 3 then star (z (Fin.cons (eS (x, y) (1 - r)) (fun m : Fin 3 => j m.castSucc))) else 0)
          else 0) =
        ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          if (eJ (u, d) 3).val < 2 then
            (∑ a : Fin 8, A2of Ψ (eS (x, y)) (Fin.cons a (fun m : Fin 3 => eJ (u, d) m.castSucc)) * star (D ![a, eJ (u, d) 3])) *
              (if eS (x, y) r = eJ (u, d) 3 then star (z (Fin.cons (eS (x, y) (1 - r)) (fun m : Fin 3 => eJ (u, d) m.castSucc))) else 0)
          else 0 := fun x y => by rw [← Equiv.sum_comp eJ, Fintype.sum_prod_type]
    simp_rw [hreJ]
    have hstep :
        ∑ x : Fin 8, ∑ y : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          (if d.val < 2 then
            (∑ a : Fin 8, A2of Ψ (eS (x, y)) (Fin.cons a u) * star (D ![a, d])) *
              (if x = d then star (z (Fin.cons y u)) else 0)
          else 0) =
        ∑ y : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          (∑ a : Fin 8, A2of Ψ ![d, y] (Fin.cons a u) * star (D ![a, d])) * star (z (Fin.cons y u)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single d]
      · by_cases hlt : d.val < 2
        · simp only [hlt, ↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          fin_cases r
          · rfl
          · exact congrFun (hA2_swap d y) _
        · have hge : 2 ≤ d.val := by omega
          have hdz : ∀ a : Fin 8, D ![a, d] = 0 := fun a => hSupp.apply_pair (Or.inr hge)
          simp [hlt, hdz]
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsimp :
        ∑ x : Fin 8, ∑ y : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          (if (eJ (u, d) 3).val < 2 then
            (∑ a : Fin 8, A2of Ψ (eS (x, y)) (Fin.cons a (fun m : Fin 3 => eJ (u, d) m.castSucc)) *
              star (D ![a, eJ (u, d) 3])) *
              (if eS (x, y) r = eJ (u, d) 3 then
                star (z (Fin.cons (eS (x, y) (1 - r)) (fun m : Fin 3 => eJ (u, d) m.castSucc))) else 0)
          else 0) =
        ∑ x : Fin 8, ∑ y : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          (if d.val < 2 then
            (∑ a : Fin 8, A2of Ψ (eS (x, y)) (Fin.cons a u) * star (D ![a, d])) *
              (if x = d then star (z (Fin.cons y u)) else 0)
          else 0) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ => ?_
      have he1 : eJ (u, d) 3 = d := rfl
      have he2 : (fun m : Fin 3 => eJ (u, d) m.castSucc) = u := funext fun m => by fin_cases m <;> rfl
      have he3 : eS (x, y) r = x := by fin_cases r <;> rfl
      have he4 : eS (x, y) (1 - r) = y := by fin_cases r <;> rfl
      rw [he1, he2, he3, he4]
    rw [hsimp, hstep]
    let eK : (Fin 8 × (Fin 3 → Fin 8)) ≃ (Fin 4 → Fin 8) :=
      { toFun := fun ⟨y, u⟩ => Fin.cons y u
        invFun := fun k => (k 0, fun m => k m.succ)
        left_inv := fun ⟨y, u⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun k => by funext m; fin_cases m <;> rfl }
    rw [← Fintype.sum_prod_type (f := fun p : Fin 8 × (Fin 3 → Fin 8) =>
      ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ ![d, p.1] (Fin.cons a p.2) * star (D ![a, d])) *
        star (z (Fin.cons p.1 p.2))), ← Equiv.sum_comp eK.symm]
    have hA2_exp : ∀ k4 : Fin 4 → Fin 8,
        ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ ![d, k4 0] (Fin.cons a (fun m : Fin 3 => k4 m.succ)) *
          star (D ![a, d])) * star (z k4) =
        (24 : ℂ)⁻¹ * ∑ σ : Perm (Fin 4),
          (∑ a : Fin 8, ∑ d : Fin 8,
            Ψ (fun p : Fin 3 => if h : p.val < 2 then
              e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0]) *
            star (D ![a, d])) * star (z k4) := fun k4 => by
      unfold A2of symP
      have hfac4 : ((Nat.factorial 4 : ℝ) : ℂ) = 24 := by norm_num [Nat.factorial]
      rw [hfac4, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      have hmid : ∑ a : Fin 8, ∑ d : Fin 8,
          ((24 : ℂ)⁻¹ * ∑ σ : Perm (Fin 4),
            Ψ (fun p : Fin 3 => if h : p.val < 2 then
              e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0])) *
          star (D ![a, d]) =
        ∑ σ : Perm (Fin 4), (24 : ℂ)⁻¹ * ∑ a : Fin 8, ∑ d : Fin 8,
          Ψ (fun p : Fin 3 => if h : p.val < 2 then
            e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0]) *
          star (D ![a, d]) := by
        have hstep1 : ∀ a d : Fin 8,
            ((24 : ℂ)⁻¹ * ∑ σ : Perm (Fin 4),
              Ψ (fun p : Fin 3 => if h : p.val < 2 then
                e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0])) *
            star (D ![a, d]) =
            ∑ σ : Perm (Fin 4), (24 : ℂ)⁻¹ *
              (Ψ (fun p : Fin 3 => if h : p.val < 2 then
                e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0]) *
              star (D ![a, d])) := fun a d => by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        simp_rw [hstep1]
        trans (∑ a : Fin 8, ∑ σ : Perm (Fin 4), ∑ d : Fin 8,
            (24 : ℂ)⁻¹ * (Ψ (fun p : Fin 3 => if h : p.val < 2 then
              e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0]) *
            star (D ![a, d])))
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
      rw [hmid, ← Finset.mul_sum]
    have heK_simp : ∀ k4 : Fin 4 → Fin 8,
        ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ ![d, (eK.symm k4).1] (Fin.cons a (eK.symm k4).2) *
          star (D ![a, d])) * star (z (Fin.cons (eK.symm k4).1 (eK.symm k4).2)) =
        ∑ d : Fin 8, (∑ a : Fin 8, A2of Ψ ![d, k4 0] (Fin.cons a (fun m : Fin 3 => k4 m.succ)) *
          star (D ![a, d])) * star (z k4) := fun k4 => by
      have hcons : Fin.cons (eK.symm k4).1 (eK.symm k4).2 = k4 := eK.apply_symm_apply k4
      rw [hcons]; rfl
    simp_rw [heK_simp, hA2_exp]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hperσ : ∀ σ : Perm (Fin 4),
        ∑ k4 : Fin 4 → Fin 8,
          (∑ a : Fin 8, ∑ d : Fin 8,
            Ψ (fun p : Fin 3 => if h : p.val < 2 then
              e4.symm (Fin.cons a (fun m : Fin 3 => k4 m.succ) ∘ ⇑σ) ⟨p.val, h⟩ else ![d, k4 0]) *
            star (D ![a, d])) * star (z k4) =
        ∑ k4 : Fin 4 → Fin 8,
          (∑ a : Fin 8, ∑ d : Fin 8,
            Ψ (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3]) *
            star (D ![a, d])) * star (z k4) := by
      intro σ
      let q : Fin 4 := σ.symm 0
      let sw : Bool := decide (2 ≤ q.val)
      let b0 : Bool := decide (q.val % 2 = 1)
      let τpkt : Perm (Fin 4) := mkPktPerm4 sw b0 false
      have hτ0_all : ∀ q' : Fin 4,
          mkPktPerm4 (decide (2 ≤ q'.val)) (decide (q'.val % 2 = 1)) false 0 = q' := by decide
      have hτ0 : τpkt 0 = q := hτ0_all q
      let ρ4 : Perm (Fin 4) := σ * τpkt
      have hρ4_0 : ρ4 0 = 0 := by simp [ρ4, hτ0, q]
      let π : Perm (Fin 4) :=
        { toFun := ![ρ4 1, 0, ρ4 2, ρ4 3]
          invFun := fun i =>
            if i = 0 then 1
            else if ρ4.symm i = 1 then 0
            else if ρ4.symm i = 2 then 2
            else 3
          left_inv := fun i => by
            have h1 : ρ4 1 ≠ 0 := by intro h; have := ρ4.injective (h.trans hρ4_0.symm); exact absurd this (by decide)
            have h2 : ρ4 2 ≠ 0 := by intro h; have := ρ4.injective (h.trans hρ4_0.symm); exact absurd this (by decide)
            have h3 : ρ4 3 ≠ 0 := by intro h; have := ρ4.injective (h.trans hρ4_0.symm); exact absurd this (by decide)
            fin_cases i <;> simp [h1, h2, h3]
          right_inv := fun i => by
            dsimp only
            by_cases hi0 : i = 0
            · simp [hi0]
            · have hne0 : ρ4.symm i ≠ 0 := by
                intro h; apply hi0
                calc i = ρ4 (ρ4.symm i) := (ρ4.apply_symm_apply i).symm
                  _ = ρ4 0 := congrArg ρ4 h
                  _ = 0 := hρ4_0
              have hcases : ρ4.symm i = 1 ∨ ρ4.symm i = 2 ∨ ρ4.symm i = 3 := by
                have := (ρ4.symm i).isLt; omega
              rcases hcases with h1 | h2 | h3
              · simp only [hi0, h1, ↓reduceIte, Matrix.cons_val_zero]; rw [← h1, ρ4.apply_symm_apply]
              · simp only [hi0, h2, Fin.reduceEq, ↓reduceIte, Matrix.cons_val]; rw [← h2, ρ4.apply_symm_apply]
              · simp only [hi0, h3, Fin.reduceEq, ↓reduceIte, Matrix.cons_val]; rw [← h3, ρ4.apply_symm_apply] }
      let eπ : (Fin 4 → Fin 8) ≃ (Fin 4 → Fin 8) :=
        { toFun := fun k => k ∘ π.symm
          invFun := fun k => k ∘ π
          left_inv := fun k => by funext i; simp
          right_inv := fun k => by funext i; simp }
      rw [← Equiv.sum_comp eπ]
      refine Finset.sum_congr rfl fun k4 _ => ?_
      change _ * star (z (k4 ∘ ⇑π.symm)) = _
      rw [hz π.symm k4]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      congr 1
      have hσ_eq : Fin.cons a (fun m : Fin 3 => (eπ k4) m.succ) ∘ ⇑σ =
          (Fin.cons a (fun m : Fin 3 => (eπ k4) m.succ) ∘ ⇑ρ4) ∘ ⇑τpkt.symm := by
        funext x; simp [ρ4]
      -- Use `isPkt3Sym_A2_comp` in reverse (`τpkt` is `mkPktPerm4`)!
      have hstepA2 := isPkt3Sym_A2_comp hΨ sw b0 false
        (Fin.cons a (fun m : Fin 3 => (eπ k4) m.succ) ∘ ⇑σ) ![d, (eπ k4) 0]
      have hcomp_eq : (Fin.cons a (fun m : Fin 3 => (eπ k4) m.succ) ∘ ⇑σ) ∘ ⇑τpkt =
          Fin.cons a (fun m : Fin 3 => (eπ k4) m.succ) ∘ ⇑ρ4 := by
        funext x; rfl
      rw [← hstepA2, hcomp_eq]
      -- Now evaluate `Fin.cons a (...) ∘ ρ4`: at 0 it's `a`, at 1 it's `k4 0`, at 2 it's `k4 2`, at 3 it's `k4 3`, and `(eπ k4) 0 = k4 1`!
      have hπ0 : (eπ k4) 0 = k4 1 := rfl
      have hv_apply : ∀ t : Fin 3,
          Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 t.succ) =
            if t = 0 then k4 0 else if t = 1 then k4 2 else k4 3 := by
        intro t
        have hne0 : ρ4 t.succ ≠ 0 := by
          intro h; have := ρ4.injective (h.trans hρ4_0.symm); exact Fin.succ_ne_zero t this
        have hval : Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 t.succ) = (eπ k4) (ρ4 t.succ) := by
          obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr hne0
          rw [← hm]; rfl
        rw [hval]
        change k4 (π.symm (ρ4 t.succ)) = _
        fin_cases t
        · have : π.symm (ρ4 1) = 0 := by apply π.injective; rw [π.apply_symm_apply]; rfl
          simp [this]
        · have : π.symm (ρ4 2) = 2 := by apply π.injective; rw [π.apply_symm_apply]; rfl
          simp [this]
        · have : π.symm (ρ4 3) = 3 := by apply π.injective; rw [π.apply_symm_apply]; rfl
          simp [this]
      have hsw12 := hΨ.1 (Equiv.swap (1 : Fin 3) 2)
        (fun p : Fin 3 => if p = 0 then ![a, k4 0] else if p = 1 then ![d, k4 1] else ![k4 2, k4 3])
      convert hsw12 using 2
      funext p s'
      fin_cases p <;> fin_cases s'
      · change Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 0) = a
        rw [hρ4_0]; rfl
      · change Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 1) = k4 0
        exact hv_apply 0
      · change Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 2) = k4 2
        exact hv_apply 1
      · change Fin.cons (α := fun _ => Fin 8) a (fun m : Fin 3 => (eπ k4) m.succ) (ρ4 3) = k4 3
        exact hv_apply 2
      · rfl
      · exact hπ0
    simp_rw [hperσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    have hfac : (24 : ℂ)⁻¹ * (Nat.factorial 4 : ℂ) = 1 := by norm_num [Nat.factorial]
    rw [hfac, one_mul]
  have hcomb :
      ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r : Fin 2,
            if s r = j 3 then z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) =
      (2 : ℂ)⁻¹ * ∑ r : Fin 2, ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
        (if (j 3).val < 2 then
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
            (if s r = j 3 then star (z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc))) else 0)
        else 0) := by
    have hpull : ∀ (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8),
        (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r : Fin 2,
            if s r = j 3 then z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) =
        ∑ r : Fin 2, (2 : ℂ)⁻¹ * (if (j 3).val < 2 then
          (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
            (if s r = j 3 then star (z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc))) else 0)
        else 0) := fun s j => by
      by_cases hlt : (j 3).val < 2
      · simp only [hlt, ↓reduceIte, star_mul', h2, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp <;> ring
      · simp [hlt]
    simp_rw [hpull]
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
  change ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
      (∑ a : Fin 8, A2of Ψ s (Fin.cons a (fun m : Fin 3 => j m.castSucc)) * star (D ![a, j 3])) *
        star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r : Fin 2,
          if s r = j 3 then z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) = _
  rw [hcomb]
  simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma succAbove_undo (m : Fin 5) (r : Fin 4) :
    (if hlt : (m.succAbove r).val < m.val then (⟨(m.succAbove r).val, by omega⟩ : Fin 4)
     else ⟨(m.succAbove r).val - 1, by
       have hne : (m.succAbove r).val ≠ m.val := fun h => Fin.succAbove_ne m r (Fin.ext h)
       have := (m.succAbove r).isLt; omega⟩) = r := by
  by_cases h : r.castSucc < m
  · have hval : (m.succAbove r).val = r.val := by simp [Fin.succAbove, h]
    have hlt : (m.succAbove r).val < m.val := by rw [hval]; exact h
    rw [dif_pos hlt]; exact Fin.ext hval
  · have hval : (m.succAbove r).val = r.val + 1 := by simp [Fin.succAbove, h]
    have hge : ¬ ((m.succAbove r).val < m.val) := by
      rw [hval]; simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
    rw [dif_neg hge]; exact Fin.ext (by dsimp only; omega)

private def succAboveInv (m q : Fin 5) (hq : q ≠ m) : Fin 4 :=
  if hlt : q.val < m.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by have : q.val ≠ m.val := fun h => hq (Fin.ext h); have := q.isLt; omega⟩

private lemma succAboveInv_succAbove (m : Fin 5) (r : Fin 4) :
    succAboveInv m (m.succAbove r) (Fin.succAbove_ne m r) = r :=
  succAbove_undo m r

private lemma succAbove_succAboveInv (m q : Fin 5) (hq : q ≠ m) :
    m.succAbove (succAboveInv m q hq) = q := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
  rw [succAboveInv_succAbove]

private lemma succAboveInv_eq_of_succAbove (m : Fin 5) {q : Fin 5} {hq : q ≠ m} {r : Fin 4}
    (heq : m.succAbove r = q) : succAboveInv m q hq = r := by
  subst heq; exact succAboveInv_succAbove m r

private def rotTo0 (m : Fin 5) : Perm (Fin 5) where
  toFun i := if h : i = 0 then m else m.succAbove ⟨i.val - 1, by omega⟩
  invFun i :=
    if h : i = m then 0
    else if hlt : i.val < m.val then ⟨i.val + 1, by omega⟩
    else ⟨i.val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [dif_neg h0]
      have hne : m.succAbove ⟨i.val - 1, by omega⟩ ≠ m := Fin.succAbove_ne m _
      rw [dif_neg hne]
      have hr := succAbove_undo m ⟨i.val - 1, by omega⟩
      by_cases hlt : (m.succAbove ⟨i.val - 1, by omega⟩).val < m.val
      · rw [dif_pos hlt]; rw [dif_pos hlt] at hr
        have hv := congrArg Fin.val hr; dsimp only at hv
        exact Fin.ext (by dsimp only; have : i.val ≠ 0 := fun h => h0 (Fin.ext h); omega)
      · rw [dif_neg hlt]; rw [dif_neg hlt] at hr
        have hv := congrArg Fin.val hr; dsimp only at hv
        exact Fin.ext (by dsimp only; have : i.val ≠ 0 := fun h => h0 (Fin.ext h); omega)
  right_inv i := by
    dsimp only
    by_cases hm : i = m
    · subst hm; simp
    · rw [dif_neg hm]
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hm
      rw [← hr]
      have hne : (m.succAbove r).val ≠ m.val := fun h => hm (hr ▸ Fin.ext h)
      have hundo := succAbove_undo m r
      by_cases hlt : (m.succAbove r).val < m.val
      · rw [dif_pos hlt]; rw [dif_pos hlt] at hundo
        have hne0 : (⟨(m.succAbove r).val + 1, by omega⟩ : Fin 5) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_neg hne0]
        congr 1
      · rw [dif_neg hlt]; rw [dif_neg hlt] at hundo
        have hne0 : (⟨(m.succAbove r).val, by omega⟩ : Fin 5) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_neg hne0]
        congr 1

private def liftFin5 (τ : Perm (Fin 5)) : Perm (Fin 6) where
  toFun i := if h : i = 0 then 0 else (τ ⟨i.val - 1, by omega⟩).succ
  invFun i := if h : i = 0 then 0 else (τ.symm ⟨i.val - 1, by omega⟩).succ
  left_inv i := by
    dsimp only
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [dif_neg h0, dif_neg (Fin.succ_ne_zero _)]
      have hsub : (⟨(τ ⟨i.val - 1, by omega⟩).succ.val - 1, by omega⟩ : Fin 5) = τ ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hsub, τ.symm_apply_apply]
      exact Fin.ext (by simp; have : i.val ≠ 0 := fun h => h0 (Fin.ext h); omega)
  right_inv i := by
    dsimp only
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [dif_neg h0, dif_neg (Fin.succ_ne_zero _)]
      have hsub : (⟨(τ.symm ⟨i.val - 1, by omega⟩).succ.val - 1, by omega⟩ : Fin 5) = τ.symm ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hsub, τ.apply_symm_apply]
      exact Fin.ext (by simp; have : i.val ≠ 0 := fun h => h0 (Fin.ext h); omega)

private def succAbovePerm (m₁ m₂ : Fin 5) (hne : m₁ ≠ m₂) : Perm (Fin 4) where
  toFun r :=
    if h : m₂.succAbove r = m₁ then succAboveInv m₁ m₂ (Ne.symm hne)
    else succAboveInv m₁ (m₂.succAbove r) h
  invFun r :=
    if h : m₁.succAbove r = m₂ then succAboveInv m₂ m₁ hne
    else succAboveInv m₂ (m₁.succAbove r) h
  left_inv r := by
    dsimp only
    by_cases h : m₂.succAbove r = m₁
    · rw [dif_pos h, succAbove_succAboveInv, dif_pos rfl]
      exact succAboveInv_eq_of_succAbove m₂ h
    · rw [dif_neg h, succAbove_succAboveInv, dif_neg (Fin.succAbove_ne m₂ r), succAboveInv_succAbove]
  right_inv r := by
    dsimp only
    by_cases h : m₁.succAbove r = m₂
    · rw [dif_pos h, succAbove_succAboveInv, dif_pos rfl]
      exact succAboveInv_eq_of_succAbove m₁ h
    · rw [dif_neg h, succAbove_succAboveInv, dif_neg (Fin.succAbove_ne m₁ r), succAboveInv_succAbove]

lemma ip_V1_ιV {Ψ : Pkt3} {D : Tensor 2} (hSupp : IsSuppS D) (z : Tensor 4) :
    ip (V1of Ψ D) (ιV z) = ip (vof Ψ D) z := by
  unfold ip ιV V1of vof c1 c2
  have h5 : star ((5 : ℂ)⁻¹) = (5 : ℂ)⁻¹ := by simp
  have hA3sym : IsSym (A3of Ψ) := symP_isSym _
  have hslot : ∀ m : Fin 5,
      ∑ j : Fin 6 → Fin 8,
        (if (j 5).val < 2 then
          (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
            (if j m.castSucc = j 5 then star (z (fun r : Fin 4 => j (m.succAbove r).castSucc)) else 0)
        else 0) =
      ∑ k4 : Fin 4 → Fin 8,
        (∑ a : Fin 8, ∑ b : Fin 8, A3of Ψ (Fin.cons a (Fin.cons b k4)) * star (D ![a, b])) * star (z k4) := by
    intro m
    let eM : ((Fin 4 → Fin 8) × Fin 8 × Fin 8) ≃ (Fin 6 → Fin 8) :=
      { toFun := fun ⟨k4, x, d⟩ k =>
          if hk : k = 5 then d
          else
            let k5 : Fin 5 := ⟨k.val, by omega⟩
            if hkm : k5 = m then x
            else k4 (succAboveInv m k5 hkm)
        invFun := fun j => (fun r : Fin 4 => j (m.succAbove r).castSucc, j m.castSucc, j 5)
        left_inv := fun ⟨k4, x, d⟩ => Prod.ext (funext fun r => by
          dsimp only
          have hm1 : (m.succAbove r).castSucc ≠ (5 : Fin 6) := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hm2 : (⟨(m.succAbove r).castSucc.val, by simp⟩ : Fin 5) ≠ m := by
            intro h; exact Fin.succAbove_ne m r (Fin.ext (congrArg Fin.val h))
          rw [dif_neg hm1, dif_neg hm2]
          congr 1; exact succAboveInv_eq_of_succAbove m (Fin.ext rfl)) (Prod.ext (by
          dsimp only
          have hm1 : m.castSucc ≠ (5 : Fin 6) := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hmlt : m.castSucc.val < 5 := by simp [m.isLt]
          have hm0 : (⟨m.castSucc.val, hmlt⟩ : Fin 5) = m := Fin.ext rfl
          rw [dif_neg hm1, dif_pos hm0]) (by simp))
        right_inv := fun j => by
          funext k; dsimp only
          by_cases hk : k = 5
          · rw [dif_pos hk, hk]
          · rw [dif_neg hk]
            by_cases hkm : (⟨k.val, by omega⟩ : Fin 5) = m
            · rw [dif_pos hkm]
              congr 1; ext; exact (congrArg Fin.val hkm).symm
            · rw [dif_neg hkm, succAbove_succAboveInv]
              congr 1 }
    rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k4 _ => ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ d : Fin 8,
        ∑ x : Fin 8,
          (if (eM (k4, x, d) 5).val < 2 then
            (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => eM (k4, x, d) r.castSucc)) *
              star (D ![a, eM (k4, x, d) 5])) *
              (if eM (k4, x, d) m.castSucc = eM (k4, x, d) 5 then
                star (z (fun r : Fin 4 => eM (k4, x, d) (m.succAbove r).castSucc)) else 0)
          else 0) =
        (∑ a : Fin 8, A3of Ψ (Fin.cons a (Fin.cons d k4)) * star (D ![a, d])) * star (z k4) := by
      intro d
      have hprop : ∀ x : Fin 8, eM (k4, x, d) 5 = d ∧ eM (k4, x, d) m.castSucc = x ∧
          (fun r : Fin 4 => eM (k4, x, d) (m.succAbove r).castSucc) = k4 := fun x => by
        have hl := eM.left_inv (k4, x, d)
        exact ⟨congrArg (fun t => t.2.2) hl, congrArg (fun t => t.2.1) hl, congrArg (fun t => t.1) hl⟩
      rw [Finset.sum_eq_single d]
      · obtain ⟨h5', hm', hk'⟩ := hprop d
        rw [h5', hm', hk']
        by_cases hlt : d.val < 2
        · simp only [hlt, ↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          let σ5 : Perm (Fin 5) := rotTo0 m
          let σ6 : Perm (Fin 6) := liftFin5 σ5
          have hsym := hA3sym σ6.symm (Fin.cons a (Fin.cons d k4))
          rw [← hsym]
          congr 1; funext k
          obtain ⟨_, hm'', hk''⟩ := hprop d
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
          · simp [σ6, liftFin5]
          · simp only [Fin.cons_succ, Function.comp_apply]
            have hσ6 : σ6.symm k'.succ = (σ5.symm k').succ := by
              have hksub : (⟨k'.succ.val - 1, by omega⟩ : Fin 5) = k' := Fin.ext (by simp)
              dsimp only [σ6, liftFin5, Equiv.coe_fn_symm_mk]
              rw [dif_neg (Fin.succ_ne_zero k'), hksub]
            rw [hσ6, Fin.cons_succ]
            by_cases hkm : k' = m
            · subst hkm
              have hσ5 : σ5.symm k' = 0 := by simp [σ5, rotTo0]
              rw [hσ5, Fin.cons_zero, hm'']
            · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hkm
              have hσ5 : σ5.symm k' = r.succ := by
                apply σ5.injective
                rw [σ5.apply_symm_apply]
                have hrsub : (⟨r.succ.val - 1, by omega⟩ : Fin 4) = r := Fin.ext (by simp)
                dsimp only [σ5, rotTo0, Equiv.coe_fn_mk]
                rw [dif_neg (Fin.succ_ne_zero r), hrsub]
                exact hr.symm
              rw [hσ5, Fin.cons_succ, ← hr]
              exact congrFun hk'' r
        · have hge : 2 ≤ d.val := by omega
          have hdz : ∀ a : Fin 8, D ![a, d] = 0 := fun a => hSupp.apply_pair (Or.inr hge)
          rw [if_neg hlt]; simp [hdz]
      · intro x _ hne
        obtain ⟨h5', hm', _⟩ := hprop x
        rw [h5', hm']; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_comm]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcomb :
      ∑ j : Fin 6 → Fin 8,
        (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
          star (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m : Fin 5,
            if j m.castSucc = j 5 then z (fun r : Fin 4 => j (m.succAbove r).castSucc) else 0 else 0) =
      (5 : ℂ)⁻¹ * ∑ m : Fin 5, ∑ j : Fin 6 → Fin 8,
        (if (j 5).val < 2 then
          (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
            (if j m.castSucc = j 5 then star (z (fun r : Fin 4 => j (m.succAbove r).castSucc)) else 0)
        else 0) := by
    have hpull : ∀ j : Fin 6 → Fin 8,
        (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
          star (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m : Fin 5,
            if j m.castSucc = j 5 then z (fun r : Fin 4 => j (m.succAbove r).castSucc) else 0 else 0) =
        ∑ m : Fin 5, (5 : ℂ)⁻¹ * (if (j 5).val < 2 then
          (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
            (if j m.castSucc = j 5 then star (z (fun r : Fin 4 => j (m.succAbove r).castSucc)) else 0)
        else 0) := fun j => by
      by_cases hlt : (j 5).val < 2
      · simp only [hlt, ↓reduceIte, star_mul', h5, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp <;> ring
      · simp [hlt]
    simp_rw [hpull]
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  change ∑ j : Fin 6 → Fin 8,
      (∑ a : Fin 8, A3of Ψ (Fin.cons a (fun r : Fin 5 => j r.castSucc)) * star (D ![a, j 5])) *
        star (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m : Fin 5,
          if j m.castSucc = j 5 then z (fun r : Fin 4 => j (m.succAbove r).castSucc) else 0 else 0) = _
  rw [hcomb]
  simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

-- ### Gram matrices of the 5 creation operators

lemma ip_ιUa_ιUa (z₁ z₂ : Tensor 4) : ip (ιUa z₁) (ιUa z₂) = (2 : ℂ) * ip z₁ z₂ := by
  unfold ip ιUa
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k4 _ => ?_
  rw [Fintype.sum_prod_type]
  have h2 : (∑ r : Fin 8, ∑ d : Fin 8,
      (if d.val < 2 ∧ r = d then z₁ k4 else 0) * star (if d.val < 2 ∧ r = d then z₂ k4 else 0)) =
      2 * (z₁ k4 * star (z₂ k4)) := by
    rw [Finset.sum_comm]
    have hd : ∀ d : Fin 8,
        ∑ r : Fin 8, (if d.val < 2 ∧ r = d then z₁ k4 else 0) * star (if d.val < 2 ∧ r = d then z₂ k4 else 0) =
        if d.val < 2 then z₁ k4 * star (z₂ k4) else 0 := fun d => by
      by_cases h : d.val < 2
      · rw [Finset.sum_eq_single d]
        · simp [h]
        · intro r _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [h]
    simp_rw [hd, ← Finset.sum_filter, Finset.sum_const]
    have hc : (Finset.univ.filter (fun d : Fin 8 => d.val < 2)).card = 2 := by decide
    rw [hc, nsmul_eq_mul]; norm_num
  exact h2

lemma ip_ιUa_ιUb_sec (z₁ : Tensor 4) (l : Fin 5) (z₂ : Tensor 4) :
    ip (ιUa z₁) (ιUb (sec l z₂)) = ((l.val : ℂ) / 4) * ip z₁ (sec l z₂) := by
  unfold ip ιUa ιUb
  rw [Fintype.sum_prod_type]
  have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
  have hsum : ∀ k4 : Fin 4 → Fin 8,
      ∑ x : Fin 8 × Fin 8,
        (if x.2.val < 2 ∧ x.1 = x.2 then z₁ k4 else 0) *
          star (if x.2.val < 2 then (4 : ℂ)⁻¹ * ∑ m : Fin 4,
            if k4 m = x.2 then sec l z₂ (Function.update k4 m x.1) else 0 else 0) =
      (4 : ℂ)⁻¹ * ((degS k4 : ℂ) * (z₁ k4 * star (sec l z₂ k4))) := fun k4 => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hd : ∀ d : Fin 8,
        ∑ r : Fin 8,
          (if d.val < 2 ∧ r = d then z₁ k4 else 0) *
            star (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m : Fin 4,
              if k4 m = d then sec l z₂ (Function.update k4 m r) else 0 else 0) =
        if d.val < 2 then
          (4 : ℂ)⁻¹ * (∑ m : Fin 4, if k4 m = d then (1 : ℂ) else 0) * (z₁ k4 * star (sec l z₂ k4))
        else 0 := fun d => by
      by_cases h : d.val < 2
      · rw [Finset.sum_eq_single d]
        · simp only [h, true_and, ↓reduceIte, star_mul', h4, star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : k4 m = d
          · have hupd : Function.update k4 m d = k4 := by
              funext q; by_cases hq : q = m <;> simp [hq, hm]
            simp only [hm, ↓reduceIte, hupd]; ring
          · simp [hm]
        · intro r _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [h]
    simp_rw [hd]
    have hcnt : ∑ d : Fin 8, (if d.val < 2 then ∑ m : Fin 4, (if k4 m = d then (1 : ℂ) else 0) else 0) =
        (degS k4 : ℂ) := by
      have : ∑ d : Fin 8, (if d.val < 2 then ∑ m : Fin 4, (if k4 m = d then (1 : ℂ) else 0) else 0) =
          ∑ m : Fin 4, ∑ d : Fin 8, (if d.val < 2 ∧ k4 m = d then (1 : ℂ) else 0) := by
        have h1 : ∀ d : Fin 8,
            (if d.val < 2 then ∑ m : Fin 4, (if k4 m = d then (1 : ℂ) else 0) else 0) =
            ∑ m : Fin 4, (if d.val < 2 ∧ k4 m = d then (1 : ℂ) else 0) := fun d => by
          by_cases hd' : d.val < 2 <;> simp [hd']
        simp_rw [h1]
        exact Finset.sum_comm
      rw [this]
      have hm : ∀ m : Fin 4, ∑ d : Fin 8, (if d.val < 2 ∧ k4 m = d then (1 : ℂ) else 0) =
          if (k4 m).val < 2 then 1 else 0 := fun m => by
        rw [Finset.sum_eq_single (k4 m)]
        · simp
        · intro d _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    calc ∑ d : Fin 8, (if d.val < 2 then
            (4 : ℂ)⁻¹ * (∑ m : Fin 4, if k4 m = d then (1 : ℂ) else 0) * (z₁ k4 * star (sec l z₂ k4)) else 0)
        = (4 : ℂ)⁻¹ * (∑ d : Fin 8, if d.val < 2 then ∑ m : Fin 4, if k4 m = d then (1 : ℂ) else 0 else 0) *
            (z₁ k4 * star (sec l z₂ k4)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      _ = (4 : ℂ)⁻¹ * ((degS k4 : ℂ) * (z₁ k4 * star (sec l z₂ k4))) := by rw [hcnt]; ring
  simp_rw [hsum, ← Finset.mul_sum]
  rw [sum_ite_degS_weighted l z₁ z₂]; unfold ip; ring

lemma ip_ιUb_sec_ιUb_sec {l₁ l₂ : Fin 5} {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) :
    ip (ιUb (sec l₁ z₁)) (ιUb (sec l₂ z₂)) =
      if l₁ = l₂ then ((8 + 3 * (l₁.val : ℂ)) / 16) * ip (sec l₁ z₁) (sec l₁ z₂) else 0 := by
  -- Notice `ιUb (sec l z) (k4, r, d)` is nonzero only when `degS k4 + (if r < 2 then 1 else 0) = l + 1`!
  have hdeg : ∀ (l : Fin 5) (z : Tensor 4) (k4 : Fin 4 → Fin 8) (r d : Fin 8),
      degS k4 + (if r.val < 2 then 1 else 0) ≠ l.val + 1 → ιUb (sec l z) (k4, r, d) = 0 := by
    intro l z k4 r d hne
    unfold ιUb; dsimp only
    by_cases hlt : d.val < 2
    · rw [if_pos hlt]
      have h0 : ∑ m : Fin 4, (if k4 m = d then sec l z (Function.update k4 m r) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : k4 m = d
        · rw [if_pos hm]; unfold sec; rw [if_neg]
          intro heq; apply hne
          -- Updating slot `m` from `d` (`< 2`) to `r` changes `degS` by `(if r < 2 then 0 else -1)`!
          have hupd_deg : degS (Function.update k4 m r) + 1 = degS k4 + (if r.val < 2 then 1 else 0) := by
            unfold degS
            have hmem : m ∈ Finset.univ.filter (fun q : Fin 4 => (k4 q).val < 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm]; exact hlt⟩
            have herase_filt : ∀ (P : Fin 4 → Prop) [DecidablePred P],
                (Finset.univ.filter P).erase m = (Finset.univ.erase m).filter P := fun P _ => by
              ext q; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            have h1 : (Finset.univ.filter (fun q : Fin 4 => (k4 q).val < 2)).card =
                ((Finset.univ.erase m).filter (fun q : Fin 4 => (k4 q).val < 2)).card + 1 := by
              rw [← Finset.card_erase_add_one hmem, herase_filt]
            have h2 : (Finset.univ.filter (fun q : Fin 4 => (Function.update k4 m r q).val < 2)).card =
                ((Finset.univ.erase m).filter (fun q : Fin 4 => (k4 q).val < 2)).card +
                  (if r.val < 2 then 1 else 0) := by
              have hfilt : (Finset.univ.erase m).filter (fun q : Fin 4 => (Function.update k4 m r q).val < 2) =
                  (Finset.univ.erase m).filter (fun q : Fin 4 => (k4 q).val < 2) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
                exact and_congr_right fun hq => by simp [hq]
              by_cases hr : r.val < 2
              · have hmem' : m ∈ Finset.univ.filter (fun q : Fin 4 => (Function.update k4 m r q).val < 2) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩
                rw [if_pos hr, ← Finset.card_erase_add_one hmem', herase_filt, hfilt]
              · have hnm' : m ∉ Finset.univ.filter (fun q : Fin 4 => (Function.update k4 m r q).val < 2) := by
                  rw [Finset.mem_filter]; simp [hr]
                rw [if_neg hr, add_zero, ← Finset.erase_eq_of_notMem hnm', herase_filt, hfilt]
            omega
          omega
        · rw [if_neg hm]
      rw [h0, mul_zero]
    · rw [if_neg hlt]
  by_cases hl : l₁ = l₂
  · subst hl
    rw [if_pos rfl]
    unfold ip ιUb
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
    -- Expand product of two `∑ m : Fin 4` sums into 16 pairs `(m₁, m₂)`!
    have hexp :
        ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
          (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m₁ : Fin 4, if k4 m₁ = d then sec l₁ z₁ (Function.update k4 m₁ r) else 0 else 0) *
          star (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m₂ : Fin 4, if k4 m₂ = d then sec l₁ z₂ (Function.update k4 m₂ r) else 0 else 0) =
        (16 : ℂ)⁻¹ * ∑ m₁ : Fin 4, ∑ m₂ : Fin 4,
          ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
            if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
              sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r))
            else 0 := by
      have hswap : ∀ (k4 : Fin 4 → Fin 8) (r d : Fin 8),
          (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m₁ : Fin 4, if k4 m₁ = d then sec l₁ z₁ (Function.update k4 m₁ r) else 0 else 0) *
          star (if d.val < 2 then (4 : ℂ)⁻¹ * ∑ m₂ : Fin 4, if k4 m₂ = d then sec l₁ z₂ (Function.update k4 m₂ r) else 0 else 0) =
          ∑ m₁ : Fin 4, ∑ m₂ : Fin 4,
            (16 : ℂ)⁻¹ * (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
              sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0) := fun k4 r d => by
        by_cases hlt : d.val < 2
        · simp only [hlt, true_and, ↓reduceIte, star_mul', h4, star_sum]
          calc ((4 : ℂ)⁻¹ * ∑ m₁ : Fin 4, if k4 m₁ = d then sec l₁ z₁ (Function.update k4 m₁ r) else 0) *
              ((4 : ℂ)⁻¹ * ∑ m₂ : Fin 4, star (if k4 m₂ = d then sec l₁ z₂ (Function.update k4 m₂ r) else 0))
            = (16 : ℂ)⁻¹ * ((∑ m₁ : Fin 4, if k4 m₁ = d then sec l₁ z₁ (Function.update k4 m₁ r) else 0) *
                (∑ m₂ : Fin 4, star (if k4 m₂ = d then sec l₁ z₂ (Function.update k4 m₂ r) else 0))) := by ring
            _ = ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, (16 : ℂ)⁻¹ *
                ((if k4 m₁ = d then sec l₁ z₁ (Function.update k4 m₁ r) else 0) *
                 star (if k4 m₂ = d then sec l₁ z₂ (Function.update k4 m₂ r) else 0)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
              by_cases hm1 : k4 m₁ = d <;> by_cases hm2 : k4 m₂ = d <;> simp [hm1, hm2]
        · simp [hlt]
      simp_rw [hswap]
      have hrhs_pull : (16 : ℂ)⁻¹ * ∑ m₁ : Fin 4, ∑ m₂ : Fin 4,
          ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
            (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
              sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0) =
          ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
            (16 : ℂ)⁻¹ * (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
              sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0) := by
        simp_rw [Finset.mul_sum]
      rw [hrhs_pull]
      symm
      trans (∑ m₁ : Fin 4, ∑ k4 : Fin 4 → Fin 8, ∑ m₂ : Fin 4, ∑ r : Fin 8, ∑ d : Fin 8,
          (16 : ℂ)⁻¹ * (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
            sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0))
      · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k4 _ => ?_
        trans (∑ m₁ : Fin 4, ∑ r : Fin 8, ∑ m₂ : Fin 4, ∑ d : Fin 8,
            (16 : ℂ)⁻¹ * (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
              sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0))
        · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          trans (∑ m₁ : Fin 4, ∑ d : Fin 8, ∑ m₂ : Fin 4,
              (16 : ℂ)⁻¹ * (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
                sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r)) else 0))
          · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
    rw [hexp]
    have hpair : ∀ m₁ m₂ : Fin 4,
        ∑ k4 : Fin 4 → Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
          (if d.val < 2 ∧ k4 m₁ = d ∧ k4 m₂ = d then
            sec l₁ z₁ (Function.update k4 m₁ r) * star (sec l₁ z₂ (Function.update k4 m₂ r))
          else 0) =
        if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
        else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      intro m₁ m₂
      let eR : ((Fin 4 → Fin 8) × Fin 8) ≃ ((Fin 4 → Fin 8) × Fin 8) :=
        { toFun := fun ⟨k4, r⟩ => (Function.update k4 m₁ r, k4 m₁)
          invFun := fun ⟨k4', x⟩ => (Function.update k4' m₁ x, k4' m₁)
          left_inv := fun ⟨k4, r⟩ => Prod.ext (funext fun q => by by_cases hq : q = m₁ <;> simp [hq]) (by simp)
          right_inv := fun ⟨k4', x⟩ => Prod.ext (funext fun q => by by_cases hq : q = m₁ <;> simp [hq]) (by simp) }
      rw [← Fintype.sum_prod_type (f := fun p : (Fin 4 → Fin 8) × Fin 8 =>
        ∑ d : Fin 8, (if d.val < 2 ∧ p.1 m₁ = d ∧ p.1 m₂ = d then
          sec l₁ z₁ (Function.update p.1 m₁ p.2) * star (sec l₁ z₂ (Function.update p.1 m₂ p.2)) else 0)),
        ← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
      by_cases heq : m₁ = m₂
      · subst heq; rw [if_pos rfl]
        have hinner : ∀ k4' : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8,
              (if d.val < 2 ∧ (eR.symm (k4', x)).1 m₁ = d ∧ (eR.symm (k4', x)).1 m₁ = d then
                sec l₁ z₁ (Function.update (eR.symm (k4', x)).1 m₁ (eR.symm (k4', x)).2) *
                star (sec l₁ z₂ (Function.update (eR.symm (k4', x)).1 m₁ (eR.symm (k4', x)).2))
              else 0) =
            (2 : ℂ) * (sec l₁ z₁ k4' * star (sec l₁ z₂ k4')) := fun k4' => by
          have hu1 : ∀ x : Fin 8, (eR.symm (k4', x)).1 m₁ = x := fun x => by simp [eR]
          have hu2 : ∀ x : Fin 8, Function.update (eR.symm (k4', x)).1 m₁ (eR.symm (k4', x)).2 = k4' := fun x => by
            funext q; by_cases hq : q = m₁ <;> simp [eR, hq]
          simp_rw [hu1, hu2]
          have hx : ∀ x : Fin 8,
              ∑ d : Fin 8, (if d.val < 2 ∧ x = d ∧ x = d then sec l₁ z₁ k4' * star (sec l₁ z₂ k4') else 0) =
              if x.val < 2 then sec l₁ z₁ k4' * star (sec l₁ z₂ k4') else 0 := fun x => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro d _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hx, ← Finset.sum_filter, Finset.sum_const]
          have hc : (Finset.univ.filter (fun x : Fin 8 => x.val < 2)).card = 2 := by decide
          rw [hc, nsmul_eq_mul]; norm_num
        simp_rw [hinner, ← Finset.mul_sum]; rfl
      · rw [if_neg heq]
        have hinner : ∀ k4' : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8,
              (if d.val < 2 ∧ (eR.symm (k4', x)).1 m₁ = d ∧ (eR.symm (k4', x)).1 m₂ = d then
                sec l₁ z₁ (Function.update (eR.symm (k4', x)).1 m₁ (eR.symm (k4', x)).2) *
                star (sec l₁ z₂ (Function.update (eR.symm (k4', x)).1 m₂ (eR.symm (k4', x)).2))
              else 0) =
            if (k4' m₂).val < 2 then sec l₁ z₁ k4' * star (sec l₁ z₂ k4') else 0 := fun k4' => by
          have hu1 : ∀ x : Fin 8, (eR.symm (k4', x)).1 m₁ = x := fun x => by simp [eR]
          have hu2 : ∀ x : Fin 8, (eR.symm (k4', x)).1 m₂ = k4' m₂ := fun x => by simp [eR, Ne.symm heq]
          have hu3 : ∀ x : Fin 8, Function.update (eR.symm (k4', x)).1 m₁ (eR.symm (k4', x)).2 = k4' := fun x => by
            funext q; by_cases hq : q = m₁ <;> simp [eR, hq]
          have hu4 : Function.update (eR.symm (k4', k4' m₂)).1 m₂ (eR.symm (k4', k4' m₂)).2 =
              k4' ∘ ⇑(Equiv.swap m₁ m₂) := by
            funext q
            by_cases hq2 : q = m₂
            · subst hq2; simp [eR]
            · by_cases hq1 : q = m₁
              · subst hq1; simp [eR, heq]
              · simp [eR, hq1, hq2, Equiv.swap_apply_of_ne_of_ne hq1 hq2]
          rw [Finset.sum_eq_single (k4' m₂)]
          · rw [Finset.sum_eq_single (k4' m₂)]
            · rw [hu1, hu2, hu3, hu4, sec_isSym h2 (Equiv.swap m₁ m₂) k4']; simp
            · intro d _ hne; rw [hu1]; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [hu1, hu2]
            have : ¬ (x = d ∧ k4' m₂ = d) := fun ⟨h1', h2'⟩ => hne (h1'.trans h2'.symm)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hinner]
        exact sum_ite_degS_slot l₁ h1 h2 m₂
    simp_rw [hpair]
    -- Sum `4` diagonal terms (`2`) + `12` off-diagonal terms (`l₁ / 4`):
    have hdiag : ∑ m₁ : Fin 4, ∑ m₂ : Fin 4,
        (if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
         else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂)) =
        (8 + 3 * (l₁.val : ℂ)) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      simp [Fin.sum_univ_four]; ring
    rw [hdiag]; unfold ip; ring
  · rw [if_neg hl]
    unfold ip
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨k4, r, d⟩
    by_cases h : degS k4 + (if r.val < 2 then 1 else 0) = l₁.val + 1
    · have hne2 : degS k4 + (if r.val < 2 then 1 else 0) ≠ l₂.val + 1 := by
        intro h2'; exact hl (Fin.ext (by omega))
      rw [hdeg l₂ z₂ k4 r d hne2, star_zero, mul_zero]
    · rw [hdeg l₁ z₁ k4 r d h, zero_mul]

/-- Helper: total `S`-degree of `(s, j.init)` in `W1`'s space. -/
def degSW (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8) : ℕ :=
  degS s + degS (fun m : Fin 3 => j m.castSucc)

lemma ιWa_sec_support (l : Fin 5) (z : Tensor 4) (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8)
    (hne : degSW s j ≠ l.val + 1) : ιWa (sec l z) (s, j) = 0 := by
  unfold ιWa; dsimp only
  by_cases hlt : (j 3).val < 2
  · rw [if_pos hlt]
    have h0 : ∑ m : Fin 3, (if j m.castSucc = j 3 then
        sec l z (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : j m.castSucc = j 3
      · rw [if_pos hm]; unfold sec; rw [if_neg]
        intro heq; apply hne
        have hdeg : degS (append2 (fun r : Fin 2 => j (m.succAbove r).castSucc) s) + 1 = degSW s j := by
          unfold degSW degS append2
          have hadd : (Finset.univ.filter (fun k : Fin 4 =>
              (if h : k.val < 2 then j (m.succAbove ⟨k.val, h⟩).castSucc else s ⟨k.val - 2, by omega⟩).val < 2)).card =
            (Finset.univ.filter (fun r : Fin 2 => (j (m.succAbove r).castSucc).val < 2)).card +
            (Finset.univ.filter (fun r : Fin 2 => (s r).val < 2)).card := by
            rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            change (if (j (m.succAbove 0).castSucc).val < 2 then 1 else 0) +
              (if (j (m.succAbove 1).castSucc).val < 2 then 1 else 0) +
              (if (s 0).val < 2 then 1 else 0) +
              (if (s 1).val < 2 then 1 else 0) = _
            omega
          have h3 : (Finset.univ.filter (fun r : Fin 2 => (j (m.succAbove r).castSucc).val < 2)).card + 1 =
              (Finset.univ.filter (fun q : Fin 3 => (j q.castSucc).val < 2)).card := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_two]
            have hjm : (j m.castSucc).val < 2 := by rw [hm]; exact hlt
            fin_cases m
            · change (if (j (1 : Fin 3).castSucc).val < 2 then 1 else 0) +
                (if (j (2 : Fin 3).castSucc).val < 2 then 1 else 0) + 1 = _
              have h0 : (j (0 : Fin 3).castSucc).val < 2 := hjm
              simp only [h0, ↓reduceIte]; omega
            · change (if (j (0 : Fin 3).castSucc).val < 2 then 1 else 0) +
                (if (j (2 : Fin 3).castSucc).val < 2 then 1 else 0) + 1 = _
              have h1 : (j (1 : Fin 3).castSucc).val < 2 := hjm
              simp only [h1, ↓reduceIte]; omega
            · change (if (j (0 : Fin 3).castSucc).val < 2 then 1 else 0) +
                (if (j (1 : Fin 3).castSucc).val < 2 then 1 else 0) + 1 = _
              have h2 : (j (2 : Fin 3).castSucc).val < 2 := hjm
              simp only [h2, ↓reduceIte]
          rw [hadd, ← h3]; ring
        omega
      · rw [if_neg hm]
    rw [h0, mul_zero]
  · rw [if_neg hlt]

lemma ιWb_sec_support (l : Fin 5) (z : Tensor 4) (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8)
    (hne : degSW s j ≠ l.val + 1) : ιWb (sec l z) (s, j) = 0 := by
  unfold ιWb; dsimp only
  by_cases hlt : (j 3).val < 2
  · rw [if_pos hlt]
    have h0 : ∑ r : Fin 2, (if s r = j 3 then
        sec l z (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : s r = j 3
      · rw [if_pos hr]; unfold sec; rw [if_neg]
        intro heq; apply hne
        have hdeg : degS (Fin.cons (s (1 - r)) (fun m : Fin 3 => j m.castSucc)) + 1 = degSW s j := by
          unfold degSW degS
          have h4 : (Finset.univ.filter (fun k : Fin 4 =>
              (Fin.cons (α := fun _ => Fin 8) (s (1 - r)) (fun m : Fin 3 => j m.castSucc) k).val < 2)).card =
            (if (s (1 - r)).val < 2 then 1 else 0) +
            (Finset.univ.filter (fun m : Fin 3 => (j m.castSucc).val < 2)).card := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_three]
            change (if (s (1 - r)).val < 2 then 1 else 0) +
              (if (j (0 : Fin 3).castSucc).val < 2 then 1 else 0) +
              (if (j (1 : Fin 3).castSucc).val < 2 then 1 else 0) +
              (if (j (2 : Fin 3).castSucc).val < 2 then 1 else 0) = _
            omega
          have h2 : (Finset.univ.filter (fun q : Fin 2 => (s q).val < 2)).card =
            (if (s (1 - r)).val < 2 then 1 else 0) + 1 := by
            rw [Finset.card_filter, Fin.sum_univ_two]
            have hsr : (s r).val < 2 := by rw [hr]; exact hlt
            fin_cases r
            · have h0 : (s 0).val < 2 := hsr
              change (if (s 0).val < 2 then 1 else 0) + (if (s 1).val < 2 then 1 else 0) =
                (if (s 1).val < 2 then 1 else 0) + 1
              simp only [h0, ↓reduceIte]; omega
            · have h1 : (s 1).val < 2 := hsr
              change (if (s 0).val < 2 then 1 else 0) + (if (s 1).val < 2 then 1 else 0) =
                (if (s 0).val < 2 then 1 else 0) + 1
              simp only [h1, ↓reduceIte]
          rw [h4, h2]; ring
        omega
      · rw [if_neg hr]
    rw [h0, mul_zero]
  · rw [if_neg hlt]

lemma ip_ιWa_sec_ιWa_sec {l₁ l₂ : Fin 5} {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) :
    ip (ιWa (sec l₁ z₁)) (ιWa (sec l₂ z₂)) =
      if l₁ = l₂ then ((4 + (l₁.val : ℂ)) / 6) * ip (sec l₁ z₁) (sec l₁ z₂) else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl; rw [if_pos rfl]
    unfold ip ιWa
    rw [Fintype.sum_prod_type]
    have h3 : star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by simp
    have hexp :
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m₁ : Fin 3,
            if j m₁.castSucc = j 3 then sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) else 0 else 0) *
          star (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m₂ : Fin 3,
            if j m₂.castSucc = j 3 then sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s) else 0 else 0) =
        (9 : ℂ)⁻¹ * ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
          ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
            if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
              sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
              star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s))
            else 0 := by
      have hterm : ∀ (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8),
          (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m₁ : Fin 3,
            if j m₁.castSucc = j 3 then sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) else 0 else 0) *
          star (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m₂ : Fin 3,
            if j m₂.castSucc = j 3 then sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s) else 0 else 0) =
          ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, (9 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
              sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
              star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s))
            else 0) := fun s j => by
        by_cases hlt : (j 3).val < 2
        · simp only [hlt, true_and, ↓reduceIte, star_mul', h3, star_sum]
          calc ((3 : ℂ)⁻¹ * ∑ m₁ : Fin 3, if j m₁.castSucc = j 3 then sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) else 0) *
              ((3 : ℂ)⁻¹ * ∑ m₂ : Fin 3, star (if j m₂.castSucc = j 3 then sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s) else 0))
            = (9 : ℂ)⁻¹ * ((∑ m₁ : Fin 3, if j m₁.castSucc = j 3 then sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) else 0) *
                (∑ m₂ : Fin 3, star (if j m₂.castSucc = j 3 then sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s) else 0))) := by ring
            _ = ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, (9 : ℂ)⁻¹ *
                ((if j m₁.castSucc = j 3 then sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) else 0) *
                 star (if j m₂.castSucc = j 3 then sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s) else 0)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
              by_cases hm1 : j m₁.castSucc = j 3 <;> by_cases hm2 : j m₂.castSucc = j 3 <;> simp [hm1, hm2]
        · simp [hlt]
      simp_rw [hterm, Finset.mul_sum]
      trans (∑ m₁ : Fin 3, ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8, ∑ m₂ : Fin 3, (9 : ℂ)⁻¹ *
          (if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
            sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
            star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s)) else 0))
      · trans (∑ s : Fin 2 → Fin 8, ∑ m₁ : Fin 3, ∑ j : Fin 4 → Fin 8, ∑ m₂ : Fin 3, (9 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
              sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
              star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s)) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m₁ _ => ?_
        trans (∑ s : Fin 2 → Fin 8, ∑ m₂ : Fin 3, ∑ j : Fin 4 → Fin 8, (9 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
              sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
              star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s)) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hexp]
    -- Each `(m₁, m₂)` pair: `2 * ip` if `m₁ = m₂`, `(l₁ / 4) * ip` if `m₁ ≠ m₂`!
    have hpair : ∀ m₁ m₂ : Fin 3,
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 ∧ j m₁.castSucc = j 3 ∧ j m₂.castSucc = j 3 then
            sec l₁ z₁ (append2 (fun r : Fin 2 => j (m₁.succAbove r).castSucc) s) *
            star (sec l₁ z₂ (append2 (fun r : Fin 2 => j (m₂.succAbove r).castSucc) s))
          else 0) =
        if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
        else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      intro m₁ m₂
      let eM : ((Fin 2 → Fin 8) × Fin 8 × Fin 8) ≃ (Fin 4 → Fin 8) :=
        match m₁ with
        | ⟨0, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![x, u 0, u 1, d], invFun := fun j => (![j 1, j 2], j 0, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨1, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, x, u 1, d], invFun := fun j => (![j 0, j 2], j 1, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨2, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, u 1, x, d], invFun := fun j => (![j 0, j 1], j 2, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun r => by fin_cases r <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
      let eUS : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) :=
        { toFun := fun ⟨u, s⟩ => append2 u s
          invFun := fun k4 => (e4.symm k4 0, e4.symm k4 1)
          left_inv := fun ⟨u, s⟩ => by ext r <;> fin_cases r <;> rfl
          right_inv := fun k4 => by funext k; fin_cases k <;> rfl }
      simp_rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type (f := fun p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) =>
        ∑ x : Fin 8, ∑ d : Fin 8,
          (if (eM (p.1, x, d) 3).val < 2 ∧
              eM (p.1, x, d) m₁.castSucc = eM (p.1, x, d) 3 ∧
              eM (p.1, x, d) m₂.castSucc = eM (p.1, x, d) 3 then
            sec l₁ z₁ (append2 (fun r : Fin 2 => eM (p.1, x, d) (m₁.succAbove r).castSucc) p.2) *
            star (sec l₁ z₂ (append2 (fun r : Fin 2 => eM (p.1, x, d) (m₂.succAbove r).castSucc) p.2))
          else 0)), ← Equiv.sum_comp eUS.symm]
      by_cases heq : m₁ = m₂
      · subst heq; rw [if_pos rfl]
        have hinner : ∀ k4 : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8,
              (if (eM (e4.symm k4 0, x, d) 3).val < 2 ∧
                  eM (e4.symm k4 0, x, d) m₁.castSucc = eM (e4.symm k4 0, x, d) 3 ∧
                  eM (e4.symm k4 0, x, d) m₁.castSucc = eM (e4.symm k4 0, x, d) 3 then
                sec l₁ z₁ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1)) *
                star (sec l₁ z₂ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1)))
              else 0) =
            (2 : ℂ) * (sec l₁ z₁ k4 * star (sec l₁ z₂ k4)) := fun k4 => by
          have hp : ∀ x d, eM (e4.symm k4 0, x, d) 3 = d ∧ eM (e4.symm k4 0, x, d) m₁.castSucc = x ∧
              append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1) = k4 := by
            intro x d; fin_cases m₁ <;> refine ⟨rfl, rfl, by funext q; fin_cases q <;> rfl⟩
          have hx : ∀ x : Fin 8,
              ∑ d : Fin 8, (if d.val < 2 ∧ x = d ∧ x = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0) =
              if x.val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun x => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro d _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrew : ∀ x d,
              (if (eM (e4.symm k4 0, x, d) 3).val < 2 ∧
                  eM (e4.symm k4 0, x, d) m₁.castSucc = eM (e4.symm k4 0, x, d) 3 ∧
                  eM (e4.symm k4 0, x, d) m₁.castSucc = eM (e4.symm k4 0, x, d) 3 then
                sec l₁ z₁ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1)) *
                star (sec l₁ z₂ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1)))
              else 0) =
              if d.val < 2 ∧ x = d ∧ x = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun x d => by
            obtain ⟨h1', h2', h3'⟩ := hp x d; rw [h1', h2', h3']
          simp_rw [hrew, hx, ← Finset.sum_filter, Finset.sum_const]
          have hc : (Finset.univ.filter (fun x : Fin 8 => x.val < 2)).card = 2 := by decide
          rw [hc, nsmul_eq_mul]; norm_num
        simp_rw [eUS, Equiv.coe_fn_symm_mk, hinner, ← Finset.mul_sum]; rfl
      · rw [if_neg heq]
        -- For `m₁ ≠ m₂`, `j m₂ = u r₀` (`k4 0` or `k4 1`), and when `x = d = u r₀`, the two `append2` tensors agree up to `Equiv.swap 0 1`!
        let r₀ : Fin 4 := if (m₁.val = 0 ∧ m₂.val = 1) ∨ (m₁.val = 1 ∧ m₂.val = 0) ∨ (m₁.val = 2 ∧ m₂.val = 0) then 0 else 1
        have hinner : ∀ k4 : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8,
              (if (eM (e4.symm k4 0, x, d) 3).val < 2 ∧
                  eM (e4.symm k4 0, x, d) m₁.castSucc = eM (e4.symm k4 0, x, d) 3 ∧
                  eM (e4.symm k4 0, x, d) m₂.castSucc = eM (e4.symm k4 0, x, d) 3 then
                sec l₁ z₁ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1)) *
                star (sec l₁ z₂ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₂.succAbove r).castSucc) (e4.symm k4 1)))
              else 0) =
            if (k4 r₀).val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun k4 => by
          have hprop : ∀ x d,
              eM (e4.symm k4 0, x, d) 3 = d ∧
              eM (e4.symm k4 0, x, d) m₁.castSucc = x ∧
              eM (e4.symm k4 0, x, d) m₂.castSucc = k4 r₀ ∧
              append2 (fun r : Fin 2 => eM (e4.symm k4 0, x, d) (m₁.succAbove r).castSucc) (e4.symm k4 1) = k4 := fun x d => by
            fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl heq |
              refine ⟨rfl, rfl, rfl, by funext q; fin_cases q <;> rfl⟩
          have hsym2 : ∀ d,
              sec l₁ z₂ (append2 (fun r : Fin 2 => eM (e4.symm k4 0, k4 r₀, d) (m₂.succAbove r).castSucc) (e4.symm k4 1)) =
              sec l₁ z₂ k4 := fun d => by
            fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl heq |
              (first
                | (congr 1; funext q; fin_cases q <;> rfl)
                | (rw [← sec_isSym h2 (Equiv.swap 0 1) k4]; congr 1; funext q; fin_cases q <;> rfl))
          rw [Finset.sum_eq_single (k4 r₀)]
          · rw [Finset.sum_eq_single (k4 r₀)]
            · obtain ⟨h1', h2', h3', h4'⟩ := hprop (k4 r₀) (k4 r₀)
              rw [h1', h2', h3', h4', hsym2]; simp
            · intro d _ hne
              obtain ⟨h1', h2', _, _⟩ := hprop (k4 r₀) d
              rw [h1', h2']; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne
            refine Finset.sum_eq_zero fun d _ => ?_
            obtain ⟨h1', h2', h3', _⟩ := hprop x d
            rw [h1', h2', h3']
            have : ¬ (x = d ∧ k4 r₀ = d) := fun ⟨a, b⟩ => hne (a.trans b.symm)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [eUS, Equiv.coe_fn_symm_mk, hinner]
        exact sum_ite_degS_slot l₁ h1 h2 r₀
    simp_rw [hpair]
    have hdiag : ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
        (if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
         else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂)) =
        (6 + (3 / 2 : ℂ) * (l₁.val : ℂ)) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      simp [Fin.sum_univ_three]; ring
    rw [hdiag]; unfold ip; ring
  · rw [if_neg hl]
    unfold ip
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨s, j⟩
    by_cases h : degSW s j = l₁.val + 1
    · have hne2 : degSW s j ≠ l₂.val + 1 := fun h2' => hl (Fin.ext (by omega))
      rw [ιWa_sec_support l₂ z₂ s j hne2, star_zero, mul_zero]
    · rw [ιWa_sec_support l₁ z₁ s j h, zero_mul]

lemma ip_ιWa_sec_ιWb_sec {l₁ l₂ : Fin 5} {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) :
    ip (ιWa (sec l₁ z₁)) (ιWb (sec l₂ z₂)) =
      if l₁ = l₂ then ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl; rw [if_pos rfl]
    unfold ip ιWa ιWb
    rw [Fintype.sum_prod_type]
    have h2' : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    have hexp :
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m : Fin 3,
            if j m.castSucc = j 3 then sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) else 0 else 0) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r : Fin 2,
            if s r = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)) else 0 else 0) =
        (6 : ℂ)⁻¹ * ∑ m : Fin 3, ∑ r : Fin 2,
          ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
            if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
              sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)))
            else 0 := by
      have hterm : ∀ (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8),
          (if (j 3).val < 2 then (3 : ℂ)⁻¹ * ∑ m : Fin 3,
            if j m.castSucc = j 3 then sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) else 0 else 0) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r : Fin 2,
            if s r = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)) else 0 else 0) =
          ∑ m : Fin 3, ∑ r : Fin 2, (6 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
              sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)))
            else 0) := fun s j => by
        by_cases hlt : (j 3).val < 2
        · simp only [hlt, true_and, ↓reduceIte, star_mul', h2', star_sum]
          calc ((3 : ℂ)⁻¹ * ∑ m : Fin 3, if j m.castSucc = j 3 then sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) else 0) *
              ((2 : ℂ)⁻¹ * ∑ r : Fin 2, star (if s r = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)) else 0))
            = (6 : ℂ)⁻¹ * ((∑ m : Fin 3, if j m.castSucc = j 3 then sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) else 0) *
                (∑ r : Fin 2, star (if s r = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)) else 0))) := by ring
            _ = ∑ m : Fin 3, ∑ r : Fin 2, (6 : ℂ)⁻¹ *
                ((if j m.castSucc = j 3 then sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) else 0) *
                 star (if s r = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)) else 0)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
              by_cases hm : j m.castSucc = j 3 <;> by_cases hr : s r = j 3 <;> simp [hm, hr]
        · simp [hlt]
      simp_rw [hterm, Finset.mul_sum]
      trans (∑ m : Fin 3, ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8, ∑ r : Fin 2, (6 : ℂ)⁻¹ *
          (if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
            sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
            star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc))) else 0))
      · trans (∑ s : Fin 2 → Fin 8, ∑ m : Fin 3, ∑ j : Fin 4 → Fin 8, ∑ r : Fin 2, (6 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
              sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc))) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m _ => ?_
        trans (∑ s : Fin 2 → Fin 8, ∑ r : Fin 2, ∑ j : Fin 4 → Fin 8, (6 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
              sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc))) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hexp]
    have hpair : ∀ (m : Fin 3) (r : Fin 2),
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 ∧ j m.castSucc = j 3 ∧ s r = j 3 then
            sec l₁ z₁ (append2 (fun r' : Fin 2 => j (m.succAbove r').castSucc) s) *
            star (sec l₁ z₂ (Fin.cons (s (1 - r)) (fun m' : Fin 3 => j m'.castSucc)))
          else 0) =
        ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      intro m r
      let eM : ((Fin 2 → Fin 8) × Fin 8 × Fin 8) ≃ (Fin 4 → Fin 8) :=
        match m with
        | ⟨0, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![x, u 0, u 1, d], invFun := fun j => (![j 1, j 2], j 0, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun q => by fin_cases q <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨1, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, x, u 1, d], invFun := fun j => (![j 0, j 2], j 1, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun q => by fin_cases q <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
        | ⟨2, _⟩ => { toFun := fun ⟨u, x, d⟩ => ![u 0, u 1, x, d], invFun := fun j => (![j 0, j 1], j 2, j 3),
                      left_inv := fun ⟨u, x, d⟩ => Prod.ext (funext fun q => by fin_cases q <;> rfl) (Prod.ext rfl rfl),
                      right_inv := fun j => by funext k; fin_cases k <;> rfl }
      let eUS : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) ≃ (Fin 4 → Fin 8) :=
        { toFun := fun ⟨u, s⟩ => append2 u s
          invFun := fun k4 => (e4.symm k4 0, e4.symm k4 1)
          left_inv := fun ⟨u, s⟩ => by ext q <;> fin_cases q <;> rfl
          right_inv := fun k4 => by funext k; fin_cases k <;> rfl }
      simp_rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type (f := fun p : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) =>
        ∑ x : Fin 8, ∑ d : Fin 8,
          (if (eM (p.1, x, d) 3).val < 2 ∧
              eM (p.1, x, d) m.castSucc = eM (p.1, x, d) 3 ∧
              p.2 r = eM (p.1, x, d) 3 then
            sec l₁ z₁ (append2 (fun r' : Fin 2 => eM (p.1, x, d) (m.succAbove r').castSucc) p.2) *
            star (sec l₁ z₂ (Fin.cons (p.2 (1 - r)) (fun m' : Fin 3 => eM (p.1, x, d) m'.castSucc)))
          else 0)), ← Equiv.sum_comp eUS.symm]
      let p₀ : Fin 4 := if r = 0 then 2 else 3
      have hinner : ∀ k4 : Fin 4 → Fin 8,
          ∑ x : Fin 8, ∑ d : Fin 8,
            (if (eM (e4.symm k4 0, x, d) 3).val < 2 ∧
                eM (e4.symm k4 0, x, d) m.castSucc = eM (e4.symm k4 0, x, d) 3 ∧
                e4.symm k4 1 r = eM (e4.symm k4 0, x, d) 3 then
              sec l₁ z₁ (append2 (fun r' : Fin 2 => eM (e4.symm k4 0, x, d) (m.succAbove r').castSucc) (e4.symm k4 1)) *
              star (sec l₁ z₂ (Fin.cons (e4.symm k4 1 (1 - r)) (fun m' : Fin 3 => eM (e4.symm k4 0, x, d) m'.castSucc)))
            else 0) =
          if (k4 p₀).val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun k4 => by
        have hprop : ∀ x d,
            eM (e4.symm k4 0, x, d) 3 = d ∧
            eM (e4.symm k4 0, x, d) m.castSucc = x ∧
            e4.symm k4 1 r = k4 p₀ ∧
            append2 (fun r' : Fin 2 => eM (e4.symm k4 0, x, d) (m.succAbove r').castSucc) (e4.symm k4 1) = k4 := fun x d => by
          fin_cases m <;> fin_cases r <;> refine ⟨rfl, rfl, rfl, by funext q; fin_cases q <;> rfl⟩
        have hsym2 : ∀ d,
            sec l₁ z₂ (Fin.cons (e4.symm k4 1 (1 - r)) (fun m' : Fin 3 => eM (e4.symm k4 0, k4 p₀, d) m'.castSucc)) =
            sec l₁ z₂ k4 := fun d => by
          fin_cases m <;> fin_cases r
          · let σ : Perm (Fin 4) := { toFun := ![3, 2, 0, 1], invFun := ![2, 3, 1, 0], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![3, 0, 2, 1], invFun := ![1, 3, 2, 0], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![2, 0, 3, 1], invFun := ![1, 3, 0, 2], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![3, 0, 1, 2], invFun := ![1, 2, 3, 0], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
          · let σ : Perm (Fin 4) := { toFun := ![2, 0, 1, 3], invFun := ![1, 2, 0, 3], left_inv := by decide, right_inv := by decide }
            rw [← sec_isSym h2 σ k4]; congr 1; funext q; fin_cases q <;> rfl
        rw [Finset.sum_eq_single (k4 p₀)]
        · rw [Finset.sum_eq_single (k4 p₀)]
          · obtain ⟨h1', h2', h3', h4'⟩ := hprop (k4 p₀) (k4 p₀)
            rw [h1', h2', h3', h4', hsym2]; simp
          · intro d _ hne
            obtain ⟨h1', h2', _, _⟩ := hprop (k4 p₀) d
            rw [h1', h2']; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne
          refine Finset.sum_eq_zero fun d _ => ?_
          obtain ⟨h1', h2', h3', _⟩ := hprop x d
          rw [h1', h2', h3']
          have : ¬ (x = d ∧ k4 p₀ = d) := fun ⟨a, b⟩ => hne (a.trans b.symm)
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [eUS, Equiv.coe_fn_symm_mk, hinner]
      exact sum_ite_degS_slot l₁ h1 h2 p₀
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold ip; ring
  · rw [if_neg hl]
    unfold ip
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨s, j⟩
    by_cases h : degSW s j = l₁.val + 1
    · have hne2 : degSW s j ≠ l₂.val + 1 := fun h2' => hl (Fin.ext (by omega))
      rw [ιWb_sec_support l₂ z₂ s j hne2, star_zero, mul_zero]
    · rw [ιWa_sec_support l₁ z₁ s j h, zero_mul]

lemma ip_ιWb_sec_ιWb_sec {l₁ l₂ : Fin 5} {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) :
    ip (ιWb (sec l₁ z₁)) (ιWb (sec l₂ z₂)) =
      if l₁ = l₂ then ((8 + (l₁.val : ℂ)) / 8) * ip (sec l₁ z₁) (sec l₁ z₂) else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl; rw [if_pos rfl]
    unfold ip ιWb
    rw [Fintype.sum_prod_type]
    have h2' : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    have hexp :
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r₁ : Fin 2,
            if s r₁ = j 3 then sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r₂ : Fin 2,
            if s r₂ = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) =
        (4 : ℂ)⁻¹ * ∑ r₁ : Fin 2, ∑ r₂ : Fin 2,
          ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
            if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
              sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)))
            else 0 := by
      have hterm : ∀ (s : Fin 2 → Fin 8) (j : Fin 4 → Fin 8),
          (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r₁ : Fin 2,
            if s r₁ = j 3 then sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) *
          star (if (j 3).val < 2 then (2 : ℂ)⁻¹ * ∑ r₂ : Fin 2,
            if s r₂ = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)) else 0 else 0) =
          ∑ r₁ : Fin 2, ∑ r₂ : Fin 2, (4 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
              sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)))
            else 0) := fun s j => by
        by_cases hlt : (j 3).val < 2
        · simp only [hlt, true_and, ↓reduceIte, star_mul', h2', star_sum]
          calc ((2 : ℂ)⁻¹ * ∑ r₁ : Fin 2, if s r₁ = j 3 then sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) else 0) *
              ((2 : ℂ)⁻¹ * ∑ r₂ : Fin 2, star (if s r₂ = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)) else 0))
            = (4 : ℂ)⁻¹ * ((∑ r₁ : Fin 2, if s r₁ = j 3 then sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) else 0) *
                (∑ r₂ : Fin 2, star (if s r₂ = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)) else 0))) := by ring
            _ = ∑ r₁ : Fin 2, ∑ r₂ : Fin 2, (4 : ℂ)⁻¹ *
                ((if s r₁ = j 3 then sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) else 0) *
                 star (if s r₂ = j 3 then sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)) else 0)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
              by_cases hr1 : s r₁ = j 3 <;> by_cases hr2 : s r₂ = j 3 <;> simp [hr1, hr2]
        · simp [hlt]
      simp_rw [hterm, Finset.mul_sum]
      trans (∑ r₁ : Fin 2, ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8, ∑ r₂ : Fin 2, (4 : ℂ)⁻¹ *
          (if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
            sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
            star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc))) else 0))
      · trans (∑ s : Fin 2 → Fin 8, ∑ r₁ : Fin 2, ∑ j : Fin 4 → Fin 8, ∑ r₂ : Fin 2, (4 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
              sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc))) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r₁ _ => ?_
        trans (∑ s : Fin 2 → Fin 8, ∑ r₂ : Fin 2, ∑ j : Fin 4 → Fin 8, (4 : ℂ)⁻¹ *
            (if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
              sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
              star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc))) else 0))
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hexp]
    have hpair : ∀ r₁ r₂ : Fin 2,
        ∑ s : Fin 2 → Fin 8, ∑ j : Fin 4 → Fin 8,
          (if (j 3).val < 2 ∧ s r₁ = j 3 ∧ s r₂ = j 3 then
            sec l₁ z₁ (Fin.cons (s (1 - r₁)) (fun m : Fin 3 => j m.castSucc)) *
            star (sec l₁ z₂ (Fin.cons (s (1 - r₂)) (fun m : Fin 3 => j m.castSucc)))
          else 0) =
        if r₁ = r₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
        else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      intro r₁ r₂
      let eS : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) :=
        { toFun := fun ⟨x, y⟩ => if r₁ = 0 then ![x, y] else ![y, x]
          invFun := fun s => (s r₁, s (1 - r₁))
          left_inv := fun ⟨x, y⟩ => by fin_cases r₁ <;> rfl
          right_inv := fun s => by funext q; fin_cases r₁ <;> fin_cases q <;> rfl }
      let eJ : ((Fin 3 → Fin 8) × Fin 8) ≃ (Fin 4 → Fin 8) :=
        { toFun := fun ⟨u, d⟩ => ![u 0, u 1, u 2, d]
          invFun := fun j => (fun m : Fin 3 => j m.castSucc, j 3)
          left_inv := fun ⟨u, d⟩ => Prod.ext (funext fun m => by fin_cases m <;> rfl) rfl
          right_inv := fun j => by funext k; fin_cases k <;> rfl }
      let eK : (Fin 8 × (Fin 3 → Fin 8)) ≃ (Fin 4 → Fin 8) :=
        { toFun := fun ⟨y, u⟩ => Fin.cons y u
          invFun := fun k => (k 0, fun m => k m.succ)
          left_inv := fun ⟨y, u⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun k => by funext m; fin_cases m <;> rfl }
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp eJ, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hre : ∑ y : Fin 8, ∑ x : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
          (if (eJ (u, d) 3).val < 2 ∧ eS (x, y) r₁ = eJ (u, d) 3 ∧ eS (x, y) r₂ = eJ (u, d) 3 then
            sec l₁ z₁ (Fin.cons (eS (x, y) (1 - r₁)) (fun m : Fin 3 => eJ (u, d) m.castSucc)) *
            star (sec l₁ z₂ (Fin.cons (eS (x, y) (1 - r₂)) (fun m : Fin 3 => eJ (u, d) m.castSucc)))
          else 0) =
        ∑ k4 : Fin 4 → Fin 8, ∑ x : Fin 8, ∑ d : Fin 8,
          if r₁ = r₂ then
            (if d.val < 2 ∧ x = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0)
          else
            (if d.val < 2 ∧ x = d ∧ k4 0 = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0) := by
        have hswap : ∀ y : Fin 8,
            ∑ x : Fin 8, ∑ u : Fin 3 → Fin 8, ∑ d : Fin 8,
              (if (eJ (u, d) 3).val < 2 ∧ eS (x, y) r₁ = eJ (u, d) 3 ∧ eS (x, y) r₂ = eJ (u, d) 3 then
                sec l₁ z₁ (Fin.cons (eS (x, y) (1 - r₁)) (fun m : Fin 3 => eJ (u, d) m.castSucc)) *
                star (sec l₁ z₂ (Fin.cons (eS (x, y) (1 - r₂)) (fun m : Fin 3 => eJ (u, d) m.castSucc)))
              else 0) =
            ∑ u : Fin 3 → Fin 8, ∑ x : Fin 8, ∑ d : Fin 8,
              (if r₁ = r₂ then
                (if d.val < 2 ∧ x = d then sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons y u)) else 0)
              else
                (if d.val < 2 ∧ x = d ∧ y = d then sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons y u)) else 0)) := fun y => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
          have hj3 : eJ (u, d) 3 = d := rfl
          have hjm : (fun m : Fin 3 => eJ (u, d) m.castSucc) = u := funext fun m => by fin_cases m <;> rfl
          rw [hj3, hjm]
          fin_cases r₁ <;> fin_cases r₂
          · simp [eS]
          · change (if d.val < 2 ∧ x = d ∧ y = d then
                sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons x u)) else 0) =
              (if d.val < 2 ∧ x = d ∧ y = d then
                sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons y u)) else 0)
            by_cases h : d.val < 2 ∧ x = d ∧ y = d
            · rcases h with ⟨h1', rfl, rfl⟩; simp [h1']
            · rw [if_neg h, if_neg h]
          · change (if d.val < 2 ∧ x = d ∧ y = d then
                sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons x u)) else 0) =
              (if d.val < 2 ∧ x = d ∧ y = d then
                sec l₁ z₁ (Fin.cons y u) * star (sec l₁ z₂ (Fin.cons y u)) else 0)
            by_cases h : d.val < 2 ∧ x = d ∧ y = d
            · rcases h with ⟨h1', rfl, rfl⟩; simp [h1']
            · rw [if_neg h, if_neg h]
          · simp [eS]
        simp_rw [hswap]
        rw [← Fintype.sum_prod_type (f := fun p : Fin 8 × (Fin 3 → Fin 8) =>
          ∑ x : Fin 8, ∑ d : Fin 8,
            if r₁ = r₂ then
              (if d.val < 2 ∧ x = d then sec l₁ z₁ (Fin.cons p.1 p.2) * star (sec l₁ z₂ (Fin.cons p.1 p.2)) else 0)
            else
              (if d.val < 2 ∧ x = d ∧ p.1 = d then sec l₁ z₁ (Fin.cons p.1 p.2) * star (sec l₁ z₂ (Fin.cons p.1 p.2)) else 0)),
          ← Equiv.sum_comp eK.symm]
        refine Finset.sum_congr rfl fun k4 _ => ?_
        have hk : Fin.cons (eK.symm k4).1 (eK.symm k4).2 = k4 := eK.apply_symm_apply k4
        have hk0 : (eK.symm k4).1 = k4 0 := rfl
        rw [hk, hk0]
      rw [hre]
      by_cases heq : r₁ = r₂
      · simp_rw [if_pos heq]
        have hx : ∀ k4 : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8, (if d.val < 2 ∧ x = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0) =
            (2 : ℂ) * (sec l₁ z₁ k4 * star (sec l₁ z₂ k4)) := fun k4 => by
          have h1' : ∀ x : Fin 8,
              ∑ d : Fin 8, (if d.val < 2 ∧ x = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0) =
              if x.val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun x => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro d _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1', ← Finset.sum_filter, Finset.sum_const]
          have hc : (Finset.univ.filter (fun x : Fin 8 => x.val < 2)).card = 2 := by decide
          rw [hc, nsmul_eq_mul]; norm_num
        simp_rw [hx, ← Finset.mul_sum]; rfl
      · simp_rw [if_neg heq]
        have hx : ∀ k4 : Fin 4 → Fin 8,
            ∑ x : Fin 8, ∑ d : Fin 8, (if d.val < 2 ∧ x = d ∧ k4 0 = d then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0) =
            if (k4 0).val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun k4 => by
          rw [Finset.sum_eq_single (k4 0)]
          · rw [Finset.sum_eq_single (k4 0)]
            · simp
            · intro d _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hne; refine Finset.sum_eq_zero fun d _ => ?_
            have : ¬ (x = d ∧ k4 0 = d) := fun ⟨a, b⟩ => hne (a.trans b.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hx]
        exact sum_ite_degS_slot l₁ h1 h2 0
    simp_rw [hpair]
    have hdiag : ∑ r₁ : Fin 2, ∑ r₂ : Fin 2,
        (if r₁ = r₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
         else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂)) =
        (4 + (l₁.val : ℂ) / 2) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      simp [Fin.sum_univ_two]; ring
    rw [hdiag]; unfold ip; ring
  · rw [if_neg hl]
    unfold ip
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨s, j⟩
    by_cases h : degSW s j = l₁.val + 1
    · have hne2 : degSW s j ≠ l₂.val + 1 := fun h2' => hl (Fin.ext (by omega))
      rw [ιWb_sec_support l₂ z₂ s j hne2, star_zero, mul_zero]
    · rw [ιWb_sec_support l₁ z₁ s j h, zero_mul]

lemma ιV_sec_support (l : Fin 5) (z : Tensor 4) (j : Fin 6 → Fin 8)
    (hne : degS (fun m : Fin 5 => j m.castSucc) ≠ l.val + 1) : ιV (sec l z) j = 0 := by
  unfold ιV
  by_cases hlt : (j 5).val < 2
  · rw [if_pos hlt]
    have h0 : ∑ m : Fin 5, (if j m.castSucc = j 5 then
        sec l z (fun r : Fin 4 => j (m.succAbove r).castSucc) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : j m.castSucc = j 5
      · rw [if_pos hm]; unfold sec; rw [if_neg]
        intro heq; apply hne
        have hdeg : degS (fun r : Fin 4 => j (m.succAbove r).castSucc) + 1 =
            degS (fun q : Fin 5 => j q.castSucc) := by
          unfold degS
          have hmem : m ∈ Finset.univ.filter (fun q : Fin 5 => (j q.castSucc).val < 2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm]; exact hlt⟩
          rw [← Finset.card_erase_add_one hmem]
          congr 1
          refine Finset.card_bij (fun r _ => m.succAbove r) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
            exact ⟨Fin.succAbove_ne m r, hr⟩
          · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
          · intro q hq
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hq.1
            refine ⟨r, ?_, hr⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]
            exact hq.2
        omega
      · rw [if_neg hm]
    rw [h0, mul_zero]
  · rw [if_neg hlt]

lemma ip_ιV_sec_ιV_sec {l₁ l₂ : Fin 5} {z₁ z₂ : Tensor 4} (h1 : IsSym z₁) (h2 : IsSym z₂) :
    ip (ιV (sec l₁ z₁)) (ιV (sec l₂ z₂)) =
      if l₁ = l₂ then ((2 + (l₁.val : ℂ)) / 5) * ip (sec l₁ z₁) (sec l₁ z₂) else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl; rw [if_pos rfl]
    unfold ip ιV
    have h5 : star ((5 : ℂ)⁻¹) = (5 : ℂ)⁻¹ := by simp
    have hexp :
        ∑ j : Fin 6 → Fin 8,
          (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m₁ : Fin 5,
            if j m₁.castSucc = j 5 then sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) else 0 else 0) *
          star (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m₂ : Fin 5,
            if j m₂.castSucc = j 5 then sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc) else 0 else 0) =
        (25 : ℂ)⁻¹ * ∑ m₁ : Fin 5, ∑ m₂ : Fin 5,
          ∑ j : Fin 6 → Fin 8,
            if (j 5).val < 2 ∧ j m₁.castSucc = j 5 ∧ j m₂.castSucc = j 5 then
              sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) *
              star (sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc))
            else 0 := by
      have hterm : ∀ (j : Fin 6 → Fin 8),
          (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m₁ : Fin 5,
            if j m₁.castSucc = j 5 then sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) else 0 else 0) *
          star (if (j 5).val < 2 then (5 : ℂ)⁻¹ * ∑ m₂ : Fin 5,
            if j m₂.castSucc = j 5 then sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc) else 0 else 0) =
          ∑ m₁ : Fin 5, ∑ m₂ : Fin 5, (25 : ℂ)⁻¹ *
            (if (j 5).val < 2 ∧ j m₁.castSucc = j 5 ∧ j m₂.castSucc = j 5 then
              sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) *
              star (sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc))
            else 0) := fun j => by
        by_cases hlt : (j 5).val < 2
        · simp only [hlt, true_and, ↓reduceIte, star_mul', h5, star_sum]
          calc ((5 : ℂ)⁻¹ * ∑ m₁ : Fin 5, if j m₁.castSucc = j 5 then sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) else 0) *
              ((5 : ℂ)⁻¹ * ∑ m₂ : Fin 5, star (if j m₂.castSucc = j 5 then sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc) else 0))
            = (25 : ℂ)⁻¹ * ((∑ m₁ : Fin 5, if j m₁.castSucc = j 5 then sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) else 0) *
                (∑ m₂ : Fin 5, star (if j m₂.castSucc = j 5 then sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc) else 0))) := by ring
            _ = ∑ m₁ : Fin 5, ∑ m₂ : Fin 5, (25 : ℂ)⁻¹ *
                ((if j m₁.castSucc = j 5 then sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) else 0) *
                 star (if j m₂.castSucc = j 5 then sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc) else 0)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
              by_cases hm1 : j m₁.castSucc = j 5 <;> by_cases hm2 : j m₂.castSucc = j 5 <;> simp [hm1, hm2]
        · simp [hlt]
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
    rw [hexp]
    have hpair : ∀ m₁ m₂ : Fin 5,
        ∑ j : Fin 6 → Fin 8,
          (if (j 5).val < 2 ∧ j m₁.castSucc = j 5 ∧ j m₂.castSucc = j 5 then
            sec l₁ z₁ (fun r : Fin 4 => j (m₁.succAbove r).castSucc) *
            star (sec l₁ z₂ (fun r : Fin 4 => j (m₂.succAbove r).castSucc))
          else 0) =
        if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
        else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      intro m₁ m₂
      let eM : ((Fin 4 → Fin 8) × Fin 8 × Fin 8) ≃ (Fin 6 → Fin 8) :=
        { toFun := fun ⟨k4, x, d⟩ k =>
            if hk : k = 5 then d
            else
              let k5 : Fin 5 := ⟨k.val, by omega⟩
              if hkm : k5 = m₁ then x
              else k4 (succAboveInv m₁ k5 hkm)
          invFun := fun j => (fun r : Fin 4 => j (m₁.succAbove r).castSucc, j m₁.castSucc, j 5)
          left_inv := fun ⟨k4, x, d⟩ => Prod.ext (funext fun r => by
            dsimp only
            have hm1 : (m₁.succAbove r).castSucc ≠ (5 : Fin 6) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hm2 : (⟨(m₁.succAbove r).castSucc.val, by simp⟩ : Fin 5) ≠ m₁ := by
              intro h; exact Fin.succAbove_ne m₁ r (Fin.ext (congrArg Fin.val h))
            rw [dif_neg hm1, dif_neg hm2]
            congr 1; exact succAboveInv_eq_of_succAbove m₁ (Fin.ext rfl)) (Prod.ext (by
            dsimp only
            have hm1 : m₁.castSucc ≠ (5 : Fin 6) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hmlt : m₁.castSucc.val < 5 := by simp [m₁.isLt]
            have hm0 : (⟨m₁.castSucc.val, hmlt⟩ : Fin 5) = m₁ := Fin.ext rfl
            rw [dif_neg hm1, dif_pos hm0]) (by simp))
          right_inv := fun j => by
            funext k; dsimp only
            by_cases hk : k = 5
            · rw [dif_pos hk, hk]
            · rw [dif_neg hk]
              by_cases hkm : (⟨k.val, by omega⟩ : Fin 5) = m₁
              · rw [dif_pos hkm]; congr 1; ext; exact (congrArg Fin.val hkm).symm
              · rw [dif_neg hkm, succAbove_succAboveInv]
                congr 1 }
      rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
      have hprop : ∀ (k4 : Fin 4 → Fin 8) (x d : Fin 8),
          eM (k4, x, d) 5 = d ∧ eM (k4, x, d) m₁.castSucc = x ∧
          (fun r : Fin 4 => eM (k4, x, d) (m₁.succAbove r).castSucc) = k4 := fun k4 x d => by
        have hl' := eM.left_inv (k4, x, d)
        exact ⟨congrArg (fun t => t.2.2) hl', congrArg (fun t => t.2.1) hl', congrArg (fun t => t.1) hl'⟩
      by_cases heq : m₁ = m₂
      · subst heq; rw [if_pos rfl]
        have hinner : ∀ k4 : Fin 4 → Fin 8,
            ∑ xd : Fin 8 × Fin 8,
              (if (eM (k4, xd) 5).val < 2 ∧ eM (k4, xd) m₁.castSucc = eM (k4, xd) 5 ∧
                  eM (k4, xd) m₁.castSucc = eM (k4, xd) 5 then
                sec l₁ z₁ (fun r : Fin 4 => eM (k4, xd) (m₁.succAbove r).castSucc) *
                star (sec l₁ z₂ (fun r : Fin 4 => eM (k4, xd) (m₁.succAbove r).castSucc))
              else 0) =
            (2 : ℂ) * (sec l₁ z₁ k4 * star (sec l₁ z₂ k4)) := fun k4 => by
          rw [Fintype.sum_prod_type]
          have hx : ∀ x : Fin 8,
              ∑ d : Fin 8,
                (if (eM (k4, x, d) 5).val < 2 ∧ eM (k4, x, d) m₁.castSucc = eM (k4, x, d) 5 ∧
                    eM (k4, x, d) m₁.castSucc = eM (k4, x, d) 5 then
                  sec l₁ z₁ (fun r : Fin 4 => eM (k4, x, d) (m₁.succAbove r).castSucc) *
                  star (sec l₁ z₂ (fun r : Fin 4 => eM (k4, x, d) (m₁.succAbove r).castSucc))
                else 0) =
              if x.val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun x => by
            rw [Finset.sum_eq_single x]
            · obtain ⟨h5', hm', hk'⟩ := hprop k4 x x
              rw [h5', hm', hk']; simp
            · intro d _ hne
              obtain ⟨h5', hm', _⟩ := hprop k4 x d
              rw [h5', hm']; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hx, ← Finset.sum_filter, Finset.sum_const]
          have hc : (Finset.univ.filter (fun x : Fin 8 => x.val < 2)).card = 2 := by decide
          rw [hc, nsmul_eq_mul]; norm_num
        simp_rw [hinner, ← Finset.mul_sum]; rfl
      · rw [if_neg heq]
        let r₀ : Fin 4 := succAboveInv m₁ m₂ (Ne.symm heq)
        have hr₀ : m₁.succAbove r₀ = m₂ := succAbove_succAboveInv m₁ m₂ (Ne.symm heq)
        let σ : Perm (Fin 4) := succAbovePerm m₁ m₂ heq
        have hinner : ∀ k4 : Fin 4 → Fin 8,
            ∑ xd : Fin 8 × Fin 8,
              (if (eM (k4, xd) 5).val < 2 ∧ eM (k4, xd) m₁.castSucc = eM (k4, xd) 5 ∧
                  eM (k4, xd) m₂.castSucc = eM (k4, xd) 5 then
                sec l₁ z₁ (fun r : Fin 4 => eM (k4, xd) (m₁.succAbove r).castSucc) *
                star (sec l₁ z₂ (fun r : Fin 4 => eM (k4, xd) (m₂.succAbove r).castSucc))
              else 0) =
            if (k4 r₀).val < 2 then sec l₁ z₁ k4 * star (sec l₁ z₂ k4) else 0 := fun k4 => by
          rw [Fintype.sum_prod_type]
          have hm2val : ∀ x d, eM (k4, x, d) m₂.castSucc = k4 r₀ := fun x d => by
            rw [← hr₀]; exact congrFun (hprop k4 x d).2.2 r₀
          have hm2vec : ∀ d, (fun r : Fin 4 => eM (k4, k4 r₀, d) (m₂.succAbove r).castSucc) = k4 ∘ ⇑σ := fun d => by
            funext r
            dsimp only [Function.comp_apply, σ, succAbovePerm, Equiv.coe_fn_mk]
            by_cases hq : m₂.succAbove r = m₁
            · rw [dif_pos hq, hq]; exact (hprop k4 (k4 r₀) d).2.1
            · rw [dif_neg hq]
              have hr' := succAbove_succAboveInv m₁ (m₂.succAbove r) hq
              conv_lhs => rw [← hr']
              exact congrFun (hprop k4 (k4 r₀) d).2.2 (succAboveInv m₁ (m₂.succAbove r) hq)
          rw [Finset.sum_eq_single (k4 r₀)]
          · rw [Finset.sum_eq_single (k4 r₀)]
            · obtain ⟨h5', hm1', hk'⟩ := hprop k4 (k4 r₀) (k4 r₀)
              rw [h5', hm1', hm2val, hk', hm2vec, sec_isSym h2 σ k4]; simp
            · intro d _ hne
              obtain ⟨h5', hm1', _⟩ := hprop k4 (k4 r₀) d
              rw [h5', hm1']; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne
            refine Finset.sum_eq_zero fun d _ => ?_
            obtain ⟨h5', hm1', _⟩ := hprop k4 x d
            rw [h5', hm1', hm2val]
            have : ¬ (x = d ∧ k4 r₀ = d) := fun ⟨a, b⟩ => hne (a.trans b.symm)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hinner]
        exact sum_ite_degS_slot l₁ h1 h2 r₀
    simp_rw [hpair]
    have hdiag : ∑ m₁ : Fin 5, ∑ m₂ : Fin 5,
        (if m₁ = m₂ then (2 : ℂ) * ip (sec l₁ z₁) (sec l₁ z₂)
         else ((l₁.val : ℂ) / 4) * ip (sec l₁ z₁) (sec l₁ z₂)) =
        (10 + 5 * (l₁.val : ℂ)) * ip (sec l₁ z₁) (sec l₁ z₂) := by
      simp [Fin.sum_univ_five]; ring
    rw [hdiag]; unfold ip; ring
  · rw [if_neg hl]
    unfold ip
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : degS (fun m : Fin 5 => j m.castSucc) = l₁.val + 1
    · have hne2 : degS (fun m : Fin 5 => j m.castSucc) ≠ l₂.val + 1 := fun h2' => hl (Fin.ext (by omega))
      rw [ιV_sec_support l₂ z₂ j hne2, star_zero, mul_zero]
    · rw [ιV_sec_support l₁ z₁ j h, zero_mul]

-- ### Linearity helpers for creation operators (for expanding the sum-of-squares projection!)

lemma ιUa_add (z₁ z₂ : Tensor 4) : ιUa (z₁ + z₂) = ιUa z₁ + ιUa z₂ := by
  funext ⟨k4, r, d⟩; simp only [ιUa, Pi.add_apply]; split_ifs <;> simp
lemma ιUa_smul (c : ℂ) (z : Tensor 4) : ιUa (c • z) = c • ιUa z := by
  funext ⟨k4, r, d⟩; simp only [ιUa, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
lemma ιUb_add (z₁ z₂ : Tensor 4) : ιUb (z₁ + z₂) = ιUb z₁ + ιUb z₂ := by
  funext ⟨k4, r, d⟩; simp only [ιUb, Pi.add_apply]; split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · simp
lemma ιUb_smul (c : ℂ) (z : Tensor 4) : ιUb (c • z) = c • ιUb z := by
  funext ⟨k4, r, d⟩; simp only [ιUb, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  · simp
lemma ιWa_add (z₁ z₂ : Tensor 4) : ιWa (z₁ + z₂) = ιWa z₁ + ιWa z₂ := by
  funext ⟨s, j⟩; simp only [ιWa, Pi.add_apply]; split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · simp
lemma ιWa_smul (c : ℂ) (z : Tensor 4) : ιWa (c • z) = c • ιWa z := by
  funext ⟨s, j⟩; simp only [ιWa, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  · simp
lemma ιWb_add (z₁ z₂ : Tensor 4) : ιWb (z₁ + z₂) = ιWb z₁ + ιWb z₂ := by
  funext ⟨s, j⟩; simp only [ιWb, Pi.add_apply]; split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · simp
lemma ιWb_smul (c : ℂ) (z : Tensor 4) : ιWb (c • z) = c • ιWb z := by
  funext ⟨s, j⟩; simp only [ιWb, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  · simp
lemma ιV_add (z₁ z₂ : Tensor 4) : ιV (z₁ + z₂) = ιV z₁ + ιV z₂ := by
  funext j; simp only [ιV, Pi.add_apply]; split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · simp
lemma ιV_smul (c : ℂ) (z : Tensor 4) : ιV (c • z) = c • ιV z := by
  funext j; simp only [ιV, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  · simp

/-- Explicit rational projection coefficients for each sector `l ∈ Fin 5`. -/
noncomputable def cU00 : Fin 5 → ℝ := ![1/2, 13/21, 3/4, 23/25, 7/6]
noncomputable def cU01 : Fin 5 → ℝ := ![0, -2/7, -1/2, -18/25, -1]
noncomputable def cU10 : Fin 5 → ℝ := ![-1, -20/21, -1, -28/25, -4/3]
noncomputable def cU11 : Fin 5 → ℝ := ![3, 16/7, 2, 48/25, 2]

noncomputable def cW00 : Fin 5 → ℝ := ![0, 1/7, 1/4, 9/25, 1/2]
noncomputable def cW01 : Fin 5 → ℝ := ![3/2, 6/7, 1/2, 6/25, 0]
noncomputable def cW10 : Fin 5 → ℝ := ![-1/2, -10/21, -1/2, -14/25, -2/3]
noncomputable def cW11 : Fin 5 → ℝ := ![3/2, 8/7, 1, 24/25, 1]

noncomputable def cV0 : Fin 5 → ℝ := ![-1/2, -1/3, -1/4, -1/5, -1/6]
noncomputable def cV1 : Fin 5 → ℝ := ![3, 2, 3/2, 6/5, 1]

noncomputable def d0M : Fin 5 → ℝ := ![228, 1348/7, 180, 4476/25, 188]
noncomputable def alphaM : Fin 5 → ℝ := ![-102/19, -1716/337, -24/5, -1668/373, -192/47]
noncomputable def d1M : Fin 5 → ℝ := ![324/19, 34884/337, 1044/5, 126036/373, 23436/47]

lemma d0M_pos (l : Fin 5) : 0 < d0M l := by fin_cases l <;> norm_num [d0M]
lemma d1M_pos (l : Fin 5) : 0 < d1M l := by fin_cases l <;> norm_num [d1M]

lemma normSq_sum_orth {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℂ) (horth : ∀ i j : ι, i ≠ j → ip (f i) (f j) = 0) :
    normSq (∑ i : ι, f i) = ∑ i : ι, normSq (f i) := by
  have h : ip (∑ i : ι, f i) (∑ i : ι, f i) = ∑ i : ι, (normSq (f i) : ℂ) := by
    rw [ip_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ip_sum_right, Finset.sum_eq_single i]
    · exact ip_self (f i)
    · intro j _ hne; exact horth i j (Ne.symm hne)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hre := congrArg Complex.re h
  simp only [ip_self_re, Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- Auxiliary algebraic lemma: expanding `2 Re⟨X, P⟩ - ‖P‖²` from `‖X‖² = ‖X - P‖² + 2 Re⟨X, P⟩ - ‖P‖²`. -/
lemma normSq_eq_sub_add {α : Type*} [Fintype α] (X P : α → ℂ) :
    normSq X = normSq (X - P) + 2 * (ip X P).re - normSq P := by
  rw [normSq_sub]; ring

/-- Helper for real-scalar linear combination norms in a Hilbert space. -/
lemma ip_lin2_re {α : Type*} [Fintype α] (a b : ℝ) (x y : α → ℂ) :
    normSq ((a : ℂ) • x + (b : ℂ) • y) =
      a ^ 2 * normSq x + 2 * a * b * (ip x y).re + b ^ 2 * normSq y := by
  rw [normSq_add, normSq_smul, normSq_smul, ip_smul_left, ip_smul_right,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hst : star (b : ℂ) = (b : ℂ) := by simp
  rw [hst, show (a : ℂ) * ((b : ℂ) * ip x y) = (((a * b : ℝ) : ℂ) * ip x y) by push_cast; ring,
    Complex.re_ofReal_mul]
  ring

private lemma sector_quad_id (l : Fin 5) (X XY Y : ℝ) :
    24 * (2 * ((cU00 l - (1/2) * cU10 l) * X +
        (cU01 l + (3/2) * cU10 l - (1/2) * cU11 l) * XY +
        ((3/2) * cU11 l) * Y) -
      (2 * (cU00 l ^ 2 * X + 2 * cU00 l * cU01 l * XY + cU01 l ^ 2 * Y) +
        ((l.val : ℝ) / 2) * ((cU00 l * cU10 l) * X + (cU00 l * cU11 l + cU01 l * cU10 l) * XY + (cU01 l * cU11 l) * Y) +
        ((8 + 3 * (l.val : ℝ)) / 16) * (cU10 l ^ 2 * X + 2 * cU10 l * cU11 l * XY + cU11 l ^ 2 * Y))) +
    144 * (2 * ((-(1/2) * cW10 l) * X +
        (cW00 l + (3/2) * cW10 l - (1/2) * cW11 l) * XY +
        (cW01 l + (3/2) * cW11 l) * Y) -
      (((4 + (l.val : ℝ)) / 6) * (cW00 l ^ 2 * X + 2 * cW00 l * cW01 l * XY + cW01 l ^ 2 * Y) +
        ((l.val : ℝ) / 2) * ((cW00 l * cW10 l) * X + (cW00 l * cW11 l + cW01 l * cW10 l) * XY + (cW01 l * cW11 l) * Y) +
        ((8 + (l.val : ℝ)) / 8) * (cW10 l ^ 2 * X + 2 * cW10 l * cW11 l * XY + cW11 l ^ 2 * Y))) +
    1080 * (2 * ((-(1/5) * cV0 l) * X +
        (-(1/5) * cV1 l + (6/5) * cV0 l) * XY +
        ((6/5) * cV1 l) * Y) -
      (((2 + (l.val : ℝ)) / 5) * (cV0 l ^ 2 * X + 2 * cV0 l * cV1 l * XY + cV1 l ^ 2 * Y))) +
    1350 * ((16 / 225 : ℝ) * X - (16 / 25 : ℝ) * XY + (36 / 25 : ℝ) * Y) +
    108 * Y - 36 * X =
    d0M l * (X + 2 * alphaM l * XY + alphaM l ^ 2 * Y) + d1M l * Y := by
  fin_cases l <;>
    norm_num [cU00, cU01, cU10, cU11, cW00, cW01, cW10, cW11, cV0, cV1, d0M, alphaM, d1M] <;>
    ring

private noncomputable def secX (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 := sec l (puof Ψ D)
private noncomputable def secY (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 := sec l (pwof Ψ D)
private noncomputable def secZUa (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 :=
  (cU00 l : ℂ) • secX Ψ D l + (cU01 l : ℂ) • secY Ψ D l
private noncomputable def secZUb (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 :=
  (cU10 l : ℂ) • secX Ψ D l + (cU11 l : ℂ) • secY Ψ D l
private noncomputable def secZWa (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 :=
  (cW00 l : ℂ) • secX Ψ D l + (cW01 l : ℂ) • secY Ψ D l
private noncomputable def secZWb (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 :=
  (cW10 l : ℂ) • secX Ψ D l + (cW11 l : ℂ) • secY Ψ D l
private noncomputable def secZV (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 4 :=
  (cV0 l : ℂ) • secX Ψ D l + (cV1 l : ℂ) • secY Ψ D l
private noncomputable def secPU (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    (Fin 4 → Fin 8) × (Fin 8 × Fin 8) → ℂ := ιUa (secZUa Ψ D l) + ιUb (secZUb Ψ D l)
private noncomputable def secPW (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    (Fin 2 → Fin 8) × (Fin 4 → Fin 8) → ℂ := ιWa (secZWa Ψ D l) + ιWb (secZWb Ψ D l)
private noncomputable def secPV (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) : Tensor 6 := ιV (secZV Ψ D l)
private noncomputable def totPU (Ψ : Pkt3) (D : Tensor 2) :
    (Fin 4 → Fin 8) × (Fin 8 × Fin 8) → ℂ :=
  (2 : ℂ)⁻¹ • ιUa (uof Ψ D - puof Ψ D) + ∑ l : Fin 5, secPU Ψ D l
private noncomputable def totPW (Ψ : Pkt3) (D : Tensor 2) :
    (Fin 2 → Fin 8) × (Fin 4 → Fin 8) → ℂ := ∑ l : Fin 5, secPW Ψ D l
private noncomputable def totPV (Ψ : Pkt3) (D : Tensor 2) : Tensor 6 := ∑ l : Fin 5, secPV Ψ D l

private lemma hlin_sym_pu_pw (Ψ : Pkt3) (D : Tensor 2) (a b : ℝ) :
    IsSym ((a : ℂ) • puof Ψ D + (b : ℂ) • pwof Ψ D) := fun σ k => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, puof, pwof,
    symP_isSym (uof Ψ D) σ k, symP_isSym (wof Ψ D) σ k]

private lemma secZUa_eq (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    secZUa Ψ D l = sec l ((cU00 l : ℂ) • puof Ψ D + (cU01 l : ℂ) • pwof Ψ D) := by
  unfold secZUa secX secY; rw [sec_add, sec_smul, sec_smul]
private lemma secZUb_eq (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    secZUb Ψ D l = sec l ((cU10 l : ℂ) • puof Ψ D + (cU11 l : ℂ) • pwof Ψ D) := by
  unfold secZUb secX secY; rw [sec_add, sec_smul, sec_smul]
private lemma secZWa_eq (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    secZWa Ψ D l = sec l ((cW00 l : ℂ) • puof Ψ D + (cW01 l : ℂ) • pwof Ψ D) := by
  unfold secZWa secX secY; rw [sec_add, sec_smul, sec_smul]
private lemma secZWb_eq (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    secZWb Ψ D l = sec l ((cW10 l : ℂ) • puof Ψ D + (cW11 l : ℂ) • pwof Ψ D) := by
  unfold secZWb secX secY; rw [sec_add, sec_smul, sec_smul]
private lemma secZV_eq (Ψ : Pkt3) (D : Tensor 2) (l : Fin 5) :
    secZV Ψ D l = sec l ((cV0 l : ℂ) • puof Ψ D + (cV1 l : ℂ) • pwof Ψ D) := by
  unfold secZV secX secY; rw [sec_add, sec_smul, sec_smul]

private lemma ip_lin2_cross_re {α : Type*} [Fintype α] (x y : α → ℂ) (a b c d : ℝ) :
    (ip ((a : ℂ) • x + (b : ℂ) • y) ((c : ℂ) • x + (d : ℂ) • y)).re =
      (a * c) * normSq x + (a * d + b * c) * (ip x y).re + (b * d) * normSq y := by
  rw [ip_add_left, ip_add_right, ip_add_right]
  simp only [ip_smul_left, ip_smul_right, ip_self, Complex.star_def, Complex.conj_ofReal]
  rw [ip_conj x y]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, zero_mul, sub_zero]
  ring

set_option maxRecDepth 2000 in
private lemma cut_proj_U {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D) :
    normSq (totPU Ψ D) = (2 : ℝ)⁻¹ * normSq (uof Ψ D - puof Ψ D) + ∑ l : Fin 5, normSq (secPU Ψ D l) ∧
    (ip (U1of Ψ D) (totPU Ψ D)).re =
      (2 : ℝ)⁻¹ * normSq (uof Ψ D - puof Ψ D) + ∑ l : Fin 5, (ip (U1of Ψ D) (secPU Ψ D l)).re := by
  have huPerp_orth : ∀ {z : Tensor 4}, IsSym z → ip (uof Ψ D - puof Ψ D) z = 0 := fun {z} hz => by
    unfold puof
    rw [ip_sub_left, ← symP_of_isSym hz, ip_symP_right (uof Ψ D), symP_of_isSym hz, sub_self]
  have hU_cross : ∀ l : Fin 5, ip ((2 : ℂ)⁻¹ • ιUa (uof Ψ D - puof Ψ D)) (secPU Ψ D l) = 0 := fun l => by
    unfold secPU
    rw [ip_smul_left, ip_add_right, ip_ιUa_ιUa, secZUb_eq, ip_ιUa_ιUb_sec]
    have h1 : ip (uof Ψ D - puof Ψ D) (secZUa Ψ D l) = 0 :=
      huPerp_orth (by rw [secZUa_eq]; exact sec_isSym (hlin_sym_pu_pw Ψ D _ _))
    have h2 : ip (uof Ψ D - puof Ψ D) (sec l ((cU10 l : ℂ) • puof Ψ D + (cU11 l : ℂ) • pwof Ψ D)) = 0 :=
      huPerp_orth (sec_isSym (hlin_sym_pu_pw Ψ D _ _))
    rw [h1, h2]; ring
  have hPU_orth : ∀ l₁ l₂ : Fin 5, l₁ ≠ l₂ → ip (secPU Ψ D l₁) (secPU Ψ D l₂) = 0 := fun l₁ l₂ hne => by
    unfold secPU
    rw [ip_add_left, ip_add_right, ip_add_right, secZUa_eq, secZUa_eq, secZUb_eq, secZUb_eq]
    have h11 : ∀ a b : Tensor 4, ip (ιUa (sec l₁ a)) (ιUa (sec l₂ b)) = 0 := fun a b => by
      rw [ip_ιUa_ιUa, ip_sec_ne hne]; ring
    have h12 : ∀ a b : Tensor 4, ip (ιUa (sec l₁ a)) (ιUb (sec l₂ b)) = 0 := fun a b => by
      rw [ip_ιUa_ιUb_sec, ip_sec_ne hne]; ring
    have h21 : ∀ a b : Tensor 4, ip (ιUb (sec l₁ a)) (ιUa (sec l₂ b)) = 0 := fun a b => by
      rw [ip_conj, ip_ιUa_ιUb_sec, ip_sec_ne hne.symm]; simp
    have h22 : ∀ (a b : Tensor 4), IsSym a → IsSym b → ip (ιUb (sec l₁ a)) (ιUb (sec l₂ b)) = 0 := fun a b ha hb => by
      rw [ip_ιUb_sec_ιUb_sec ha hb, if_neg hne]
    rw [h11, h12, h21, h22 _ _ (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _)]; ring
  constructor
  · unfold totPU
    rw [normSq_add, ip_sum_right]
    simp_rw [hU_cross, Finset.sum_const_zero, Complex.zero_re, mul_zero, add_zero]
    rw [normSq_sum_orth (secPU Ψ D) hPU_orth, normSq_smul]
    have h2 : Complex.normSq ((2 : ℂ)⁻¹) = (4 : ℝ)⁻¹ := by rw [map_inv₀]; norm_num [Complex.normSq_ofNat]
    have hia : normSq (ιUa (uof Ψ D - puof Ψ D)) = 2 * normSq (uof Ψ D - puof Ψ D) := by
      have h := congrArg Complex.re (ip_ιUa_ιUa (uof Ψ D - puof Ψ D) (uof Ψ D - puof Ψ D))
      simp only [ip_self_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
      exact h
    rw [h2, hia]; ring
  · unfold totPU
    rw [ip_add_right, ip_smul_right, ip_sum_right, ip_U1_ιUa hΨ hSupp (uof Ψ D - puof Ψ D)]
    have hu : ip (uof Ψ D) (uof Ψ D - puof Ψ D) = (normSq (uof Ψ D - puof Ψ D) : ℂ) := by
      have hu_eq : uof Ψ D = (uof Ψ D - puof Ψ D) + puof Ψ D := by simp
      have h1 : ip (uof Ψ D) (uof Ψ D - puof Ψ D) =
          ip (uof Ψ D - puof Ψ D) (uof Ψ D - puof Ψ D) + ip (puof Ψ D) (uof Ψ D - puof Ψ D) :=
        (congrArg (fun f => ip f (uof Ψ D - puof Ψ D)) hu_eq).trans (ip_add_left _ _ _)
      have h2 : ip (puof Ψ D) (uof Ψ D - puof Ψ D) = 0 := by
        have hpsym : IsSym (puof Ψ D) := symP_isSym (uof Ψ D)
        rw [ip_conj, huPerp_orth hpsym, star_zero]
      rw [h1, h2, add_zero, ip_self]
    have hst : star ((2 : ℂ)⁻¹) = ((2 : ℝ)⁻¹ : ℂ) := by simp
    rw [hu, hst, Complex.add_re, Complex.re_sum]
    have : (((2 : ℝ)⁻¹ : ℂ) * (normSq (uof Ψ D - puof Ψ D) : ℂ)).re = (2 : ℝ)⁻¹ * normSq (uof Ψ D - puof Ψ D) := by
      simp [Complex.mul_re]
    rw [this]

private lemma cut_proj_W (Ψ : Pkt3) (D : Tensor 2) :
    normSq (totPW Ψ D) = ∑ l : Fin 5, normSq (secPW Ψ D l) ∧
    (ip (W1of Ψ D) (totPW Ψ D)).re = ∑ l : Fin 5, (ip (W1of Ψ D) (secPW Ψ D l)).re := by
  have hPW_orth : ∀ l₁ l₂ : Fin 5, l₁ ≠ l₂ → ip (secPW Ψ D l₁) (secPW Ψ D l₂) = 0 := fun l₁ l₂ hne => by
    unfold secPW
    rw [ip_add_left, ip_add_right, ip_add_right, secZWa_eq, secZWa_eq, secZWb_eq, secZWb_eq]
    have h21 : ∀ (a b : Tensor 4), IsSym a → IsSym b → ip (ιWb (sec l₁ a)) (ιWa (sec l₂ b)) = 0 := fun a b ha hb => by
      rw [ip_conj, ip_ιWa_sec_ιWb_sec hb ha, if_neg hne.symm]; simp
    rw [ip_ιWa_sec_ιWa_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_neg hne,
      ip_ιWa_sec_ιWb_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_neg hne,
      h21 _ _ (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _),
      ip_ιWb_sec_ιWb_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_neg hne]
    ring
  exact ⟨normSq_sum_orth (secPW Ψ D) hPW_orth, by unfold totPW; rw [ip_sum_right, Complex.re_sum]⟩

private lemma cut_proj_V (Ψ : Pkt3) (D : Tensor 2) :
    normSq (totPV Ψ D) = ∑ l : Fin 5, normSq (secPV Ψ D l) ∧
    (ip (V1of Ψ D) (totPV Ψ D)).re = ∑ l : Fin 5, (ip (V1of Ψ D) (secPV Ψ D l)).re := by
  have hPV_orth : ∀ l₁ l₂ : Fin 5, l₁ ≠ l₂ → ip (secPV Ψ D l₁) (secPV Ψ D l₂) = 0 := fun l₁ l₂ hne => by
    unfold secPV; rw [secZV_eq, secZV_eq, ip_ιV_sec_ιV_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_neg hne]
  exact ⟨normSq_sum_orth (secPV Ψ D) hPV_orth, by unfold totPV; rw [ip_sum_right, Complex.re_sum]⟩

private lemma cut_sector_id {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ) {D : Tensor 2} (hSupp : IsSuppS D) (l : Fin 5) :
    24 * (2 * (ip (U1of Ψ D) (secPU Ψ D l)).re - normSq (secPU Ψ D l)) +
    144 * (2 * (ip (W1of Ψ D) (secPW Ψ D l)).re - normSq (secPW Ψ D l)) +
    1080 * (2 * (ip (V1of Ψ D) (secPV Ψ D l)).re - normSq (secPV Ψ D l)) +
    1350 * normSq (sec l (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D)) +
    108 * normSq (secY Ψ D l) - 36 * normSq (secX Ψ D l) =
    d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) + d1M l * normSq (secY Ψ D l) := by
  have hU_ip : (ip (U1of Ψ D) (secPU Ψ D l)).re =
      (cU00 l - (1/2) * cU10 l) * normSq (secX Ψ D l) +
      (cU01 l + (3/2) * cU10 l - (1/2) * cU11 l) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      ((3/2) * cU11 l) * normSq (secY Ψ D l) := by
    unfold secPU
    rw [ip_add_right, ip_U1_ιUa hΨ hSupp (secZUa Ψ D l),
        ip_U1_ιUb hΨ hSupp (by rw [secZUb_eq]; exact sec_isSym (hlin_sym_pu_pw Ψ D _ _)),
        symP_trU1_eq hΨ D]
    have hu1 : ip (uof Ψ D) (secZUa Ψ D l) = ip (secX Ψ D l) (secZUa Ψ D l) := by
      have hzsym : IsSym (secZUa Ψ D l) := by rw [secZUa_eq]; exact sec_isSym (hlin_sym_pu_pw Ψ D _ _)
      rw [← symP_of_isSym hzsym, ip_symP_right, symP_of_isSym hzsym]
      change ip (puof Ψ D) (secZUa Ψ D l) = ip (secX Ψ D l) (secZUa Ψ D l)
      rw [secZUa_eq, ip_sec_right]; rfl
    have hu2 : ip ((3 / 2 : ℂ) • pwof Ψ D - (1 / 2 : ℂ) • puof Ψ D) (secZUb Ψ D l) =
        ip (((-1 / 2 : ℝ) : ℂ) • secX Ψ D l + ((3 / 2 : ℝ) : ℂ) • secY Ψ D l) (secZUb Ψ D l) := by
      rw [secZUb_eq, ip_sec_right, ← secZUb_eq]
      have harg : sec l ((3 / 2 : ℂ) • pwof Ψ D - (1 / 2 : ℂ) • puof Ψ D) =
          (((-1 / 2 : ℝ) : ℂ) • secX Ψ D l + ((3 / 2 : ℝ) : ℂ) • secY Ψ D l) := by
        funext k; simp only [secX, secY, sec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      rw [harg]
    rw [hu1, hu2, Complex.add_re]
    have h1' : ip (secX Ψ D l) (secZUa Ψ D l) =
        ip (((1 : ℝ) : ℂ) • secX Ψ D l + ((0 : ℝ) : ℂ) • secY Ψ D l) (secZUa Ψ D l) := by
      have harg : secX Ψ D l = ((1 : ℝ) : ℂ) • secX Ψ D l + ((0 : ℝ) : ℂ) • secY Ψ D l := by funext k; simp
      rw [← harg]
    rw [h1']
    unfold secZUa secZUb
    rw [ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) 1 0 (cU00 l) (cU01 l),
      ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) (-1/2) (3/2) (cU10 l) (cU11 l)]; ring
  have hU_sq : normSq (secPU Ψ D l) =
      2 * normSq (secZUa Ψ D l) + ((l.val : ℝ) / 2) * (ip (secZUa Ψ D l) (secZUb Ψ D l)).re +
      ((8 + 3 * (l.val : ℝ)) / 16) * normSq (secZUb Ψ D l) := by
    unfold secPU
    rw [normSq_add]
    have h1 : normSq (ιUa (secZUa Ψ D l)) = 2 * normSq (secZUa Ψ D l) := by
      have h := congrArg Complex.re (ip_ιUa_ιUa (secZUa Ψ D l) (secZUa Ψ D l))
      simp only [ip_self_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
      exact h
    have h2 : (ip (ιUa (secZUa Ψ D l)) (ιUb (secZUb Ψ D l))).re =
        ((l.val : ℝ) / 4) * (ip (secZUa Ψ D l) (secZUb Ψ D l)).re := by
      rw [secZUb_eq, ip_ιUa_ιUb_sec, ← secZUb_eq]
      have hcast : ((l.val : ℂ) / 4) = (((l.val : ℝ) / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    have h3 : normSq (ιUb (secZUb Ψ D l)) = ((8 + 3 * (l.val : ℝ)) / 16) * normSq (secZUb Ψ D l) := by
      have hc : ip (ιUb (secZUb Ψ D l)) (ιUb (secZUb Ψ D l)) =
          ((8 + 3 * (l.val : ℂ)) / 16) * ip (secZUb Ψ D l) (secZUb Ψ D l) := by
        rw [secZUb_eq, ip_ιUb_sec_ιUb_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_pos rfl]
      have h := congrArg Complex.re hc
      have hcast : ((8 + 3 * (l.val : ℂ)) / 16) = (((8 + 3 * (l.val : ℝ)) / 16 : ℝ) : ℂ) := by push_cast; rfl
      rw [ip_self_re, hcast, Complex.re_ofReal_mul, ip_self_re] at h
      exact h
    rw [h1, h2, h3]; ring
  have hW_ip : (ip (W1of Ψ D) (secPW Ψ D l)).re =
      (-(1/2) * cW10 l) * normSq (secX Ψ D l) +
      (cW00 l + (3/2) * cW10 l - (1/2) * cW11 l) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      (cW01 l + (3/2) * cW11 l) * normSq (secY Ψ D l) := by
    unfold secPW
    rw [ip_add_right,
        ip_W1_ιWa hΨ hSupp (by rw [secZWa_eq]; exact sec_isSym (hlin_sym_pu_pw Ψ D _ _)),
        ip_W1_ιWb hΨ hSupp (by rw [secZWb_eq]; exact sec_isSym (hlin_sym_pu_pw Ψ D _ _)),
        symP_trU1_eq hΨ D]
    have hw1 : ip (pwof Ψ D) (secZWa Ψ D l) =
        ip (((0 : ℝ) : ℂ) • secX Ψ D l + ((1 : ℝ) : ℂ) • secY Ψ D l) (secZWa Ψ D l) := by
      rw [secZWa_eq, ip_sec_right, ← secZWa_eq]
      have harg : sec l (pwof Ψ D) = ((0 : ℝ) : ℂ) • secX Ψ D l + ((1 : ℝ) : ℂ) • secY Ψ D l := by
        funext k; simp [secY]
      rw [harg]
    have hw2 : ip ((3 / 2 : ℂ) • pwof Ψ D - (1 / 2 : ℂ) • puof Ψ D) (secZWb Ψ D l) =
        ip (((-1 / 2 : ℝ) : ℂ) • secX Ψ D l + ((3 / 2 : ℝ) : ℂ) • secY Ψ D l) (secZWb Ψ D l) := by
      rw [secZWb_eq, ip_sec_right, ← secZWb_eq]
      have harg : sec l ((3 / 2 : ℂ) • pwof Ψ D - (1 / 2 : ℂ) • puof Ψ D) =
          (((-1 / 2 : ℝ) : ℂ) • secX Ψ D l + ((3 / 2 : ℝ) : ℂ) • secY Ψ D l) := by
        funext k; simp only [secX, secY, sec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      rw [harg]
    rw [hw1, hw2, Complex.add_re]
    unfold secZWa secZWb
    rw [ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) 0 1 (cW00 l) (cW01 l),
      ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) (-1/2) (3/2) (cW10 l) (cW11 l)]
    ring
  have hW_sq : normSq (secPW Ψ D l) =
      ((4 + (l.val : ℝ)) / 6) * normSq (secZWa Ψ D l) + ((l.val : ℝ) / 2) * (ip (secZWa Ψ D l) (secZWb Ψ D l)).re +
      ((8 + (l.val : ℝ)) / 8) * normSq (secZWb Ψ D l) := by
    unfold secPW
    rw [normSq_add]
    have h1 : normSq (ιWa (secZWa Ψ D l)) = ((4 + (l.val : ℝ)) / 6) * normSq (secZWa Ψ D l) := by
      have hc : ip (ιWa (secZWa Ψ D l)) (ιWa (secZWa Ψ D l)) =
          ((4 + (l.val : ℂ)) / 6) * ip (secZWa Ψ D l) (secZWa Ψ D l) := by
        rw [secZWa_eq, ip_ιWa_sec_ιWa_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_pos rfl]
      have h := congrArg Complex.re hc
      have hcast : ((4 + (l.val : ℂ)) / 6) = (((4 + (l.val : ℝ)) / 6 : ℝ) : ℂ) := by push_cast; rfl
      rw [ip_self_re, hcast, Complex.re_ofReal_mul, ip_self_re] at h; exact h
    have h2 : (ip (ιWa (secZWa Ψ D l)) (ιWb (secZWb Ψ D l))).re =
        ((l.val : ℝ) / 4) * (ip (secZWa Ψ D l) (secZWb Ψ D l)).re := by
      have hc : ip (ιWa (secZWa Ψ D l)) (ιWb (secZWb Ψ D l)) =
          ((l.val : ℂ) / 4) * ip (secZWa Ψ D l) (secZWb Ψ D l) := by
        rw [secZWa_eq, secZWb_eq, ip_ιWa_sec_ιWb_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_pos rfl]
      have h := congrArg Complex.re hc
      have hcast : ((l.val : ℂ) / 4) = (((l.val : ℝ) / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul] at h; exact h
    have h3 : normSq (ιWb (secZWb Ψ D l)) = ((8 + (l.val : ℝ)) / 8) * normSq (secZWb Ψ D l) := by
      have hc : ip (ιWb (secZWb Ψ D l)) (ιWb (secZWb Ψ D l)) =
          ((8 + (l.val : ℂ)) / 8) * ip (secZWb Ψ D l) (secZWb Ψ D l) := by
        rw [secZWb_eq, ip_ιWb_sec_ιWb_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_pos rfl]
      have h := congrArg Complex.re hc
      have hcast : ((8 + (l.val : ℂ)) / 8) = (((8 + (l.val : ℝ)) / 8 : ℝ) : ℂ) := by push_cast; rfl
      rw [ip_self_re, hcast, Complex.re_ofReal_mul, ip_self_re] at h; exact h
    rw [h1, h2, h3]; ring
  have hV_ip : (ip (V1of Ψ D) (secPV Ψ D l)).re =
      (-(1/5) * cV0 l) * normSq (secX Ψ D l) +
      (-(1/5) * cV1 l + (6/5) * cV0 l) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      ((6/5) * cV1 l) * normSq (secY Ψ D l) := by
    unfold secPV
    rw [ip_V1_ιV hSupp, vof_eq_pwof_sub_puof hΨ D]
    have hv1 : ip ((6 / 5 : ℂ) • pwof Ψ D - (1 / 5 : ℂ) • puof Ψ D) (secZV Ψ D l) =
        ip (((-1 / 5 : ℝ) : ℂ) • secX Ψ D l + ((6 / 5 : ℝ) : ℂ) • secY Ψ D l) (secZV Ψ D l) := by
      rw [secZV_eq, ip_sec_right, ← secZV_eq]
      have harg : sec l ((6 / 5 : ℂ) • pwof Ψ D - (1 / 5 : ℂ) • puof Ψ D) =
          (((-1 / 5 : ℝ) : ℂ) • secX Ψ D l + ((6 / 5 : ℝ) : ℂ) • secY Ψ D l) := by
        funext k; simp only [secX, secY, sec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      rw [harg]
    rw [hv1]; unfold secZV
    rw [ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) (-1/5) (6/5) (cV0 l) (cV1 l)]; ring
  have hV_sq : normSq (secPV Ψ D l) = ((2 + (l.val : ℝ)) / 5) * normSq (secZV Ψ D l) := by
    unfold secPV
    have hc : ip (ιV (secZV Ψ D l)) (ιV (secZV Ψ D l)) =
        ((2 + (l.val : ℂ)) / 5) * ip (secZV Ψ D l) (secZV Ψ D l) := by
      rw [secZV_eq, ip_ιV_sec_ιV_sec (hlin_sym_pu_pw Ψ D _ _) (hlin_sym_pu_pw Ψ D _ _), if_pos rfl]
    have h := congrArg Complex.re hc
    have hcast : ((2 + (l.val : ℂ)) / 5) = (((2 + (l.val : ℝ)) / 5 : ℝ) : ℂ) := by push_cast; rfl
    rw [ip_self_re, hcast, Complex.re_ofReal_mul, ip_self_re] at h; exact h
  have hv_sub : normSq (sec l (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D)) =
      (16 / 225 : ℝ) * normSq (secX Ψ D l) - (16 / 25 : ℝ) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      (36 / 25 : ℝ) * normSq (secY Ψ D l) := by
    have heq : sec l (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D) =
        (((-4 / 15 : ℝ) : ℂ) • secX Ψ D l + ((6 / 5 : ℝ) : ℂ) • secY Ψ D l) := by
      rw [vof_eq_pwof_sub_puof hΨ D]
      funext k; simp only [secX, secY, sec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [heq, ip_lin2_re]; ring
  rw [hU_ip, hU_sq, hW_ip, hW_sq, hV_ip, hV_sq, hv_sub]
  have hUa_sq : normSq (secZUa Ψ D l) =
      cU00 l ^ 2 * normSq (secX Ψ D l) + 2 * cU00 l * cU01 l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      cU01 l ^ 2 * normSq (secY Ψ D l) := ip_lin2_re (cU00 l) (cU01 l) (secX Ψ D l) (secY Ψ D l)
  have hUb_sq : normSq (secZUb Ψ D l) =
      cU10 l ^ 2 * normSq (secX Ψ D l) + 2 * cU10 l * cU11 l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      cU11 l ^ 2 * normSq (secY Ψ D l) := ip_lin2_re (cU10 l) (cU11 l) (secX Ψ D l) (secY Ψ D l)
  have hUab_ip : (ip (secZUa Ψ D l) (secZUb Ψ D l)).re =
      (cU00 l * cU10 l) * normSq (secX Ψ D l) +
      (cU00 l * cU11 l + cU01 l * cU10 l) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      (cU01 l * cU11 l) * normSq (secY Ψ D l) :=
    ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) (cU00 l) (cU01 l) (cU10 l) (cU11 l)
  have hWa_sq : normSq (secZWa Ψ D l) =
      cW00 l ^ 2 * normSq (secX Ψ D l) + 2 * cW00 l * cW01 l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      cW01 l ^ 2 * normSq (secY Ψ D l) := ip_lin2_re (cW00 l) (cW01 l) (secX Ψ D l) (secY Ψ D l)
  have hWb_sq : normSq (secZWb Ψ D l) =
      cW10 l ^ 2 * normSq (secX Ψ D l) + 2 * cW10 l * cW11 l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      cW11 l ^ 2 * normSq (secY Ψ D l) := ip_lin2_re (cW10 l) (cW11 l) (secX Ψ D l) (secY Ψ D l)
  have hWab_ip : (ip (secZWa Ψ D l) (secZWb Ψ D l)).re =
      (cW00 l * cW10 l) * normSq (secX Ψ D l) +
      (cW00 l * cW11 l + cW01 l * cW10 l) * (ip (secX Ψ D l) (secY Ψ D l)).re +
      (cW01 l * cW11 l) * normSq (secY Ψ D l) :=
    ip_lin2_cross_re (secX Ψ D l) (secY Ψ D l) (cW00 l) (cW01 l) (cW10 l) (cW11 l)
  have hV_sq' : normSq (secZV Ψ D l) =
      cV0 l ^ 2 * normSq (secX Ψ D l) + 2 * cV0 l * cV1 l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      cV1 l ^ 2 * normSq (secY Ψ D l) := ip_lin2_re (cV0 l) (cV1 l) (secX Ψ D l) (secY Ψ D l)
  have hrhs_sq : normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) =
      normSq (secX Ψ D l) + 2 * alphaM l * (ip (secX Ψ D l) (secY Ψ D l)).re +
      alphaM l ^ 2 * normSq (secY Ψ D l) := by
    have := ip_lin2_re 1 (alphaM l) (secX Ψ D l) (secY Ψ D l)
    simpa using this
  rw [hUa_sq, hUb_sq, hUab_ip, hWa_sq, hWb_sq, hWab_ip, hV_sq', hrhs_sq]
  exact sector_quad_id l (normSq (secX Ψ D l)) (ip (secX Ψ D l) (secY Ψ D l)).re (normSq (secY Ψ D l))

/-- Master Section 3 theorem: when `D` is symmetric and supported on `S = {0, 1}`,
`(ip (mkPkt4 Ψ D) (Qop (mkPkt4 Ψ D))).re` is a strict sum of squares, hence `≥ 0`,
and equality to `0` forces `V1of Ψ D = 0`. -/
theorem cut_nonneg_and_V1_zero_of_isSuppS {Ψ : Pkt3} (hΨ : IsPkt3Sym Ψ)
    {D : Tensor 2} (hD : IsSym D) (hSupp : IsSuppS D) :
    let T := mkPkt4 Ψ D
    0 ≤ (ip T (Qop T)).re ∧ ((ip T (Qop T)).re = 0 → V1of Ψ D = 0) := by
  intro T
  obtain ⟨hnormPU, hip_U1_PU⟩ := cut_proj_U hΨ hSupp
  obtain ⟨hnormPW, hip_W1_PW⟩ := cut_proj_W Ψ D
  obtain ⟨hnormPV, hip_V1_PV⟩ := cut_proj_V Ψ D
  have hSOS :
      (ip T (Qop T)).re =
        24 * normSq (U1of Ψ D - totPU Ψ D) + 144 * normSq (W1of Ψ D - totPW Ψ D) +
        1080 * normSq (V1of Ψ D - totPV Ψ D) + 108 * normSq (wof Ψ D - pwof Ψ D) +
        ∑ l : Fin 5, (d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) +
          d1M l * normSq (secY Ψ D l)) := by
    rw [cut_identity_Qop hΨ hD]
    rw [normSq_eq_sub_add (U1of Ψ D) (totPU Ψ D), normSq_eq_sub_add (W1of Ψ D) (totPW Ψ D),
      normSq_eq_sub_add (V1of Ψ D) (totPV Ψ D)]
    rw [hip_U1_PU, hnormPU, hip_W1_PW, hnormPW, hip_V1_PV, hnormPV]
    have hu_dec : normSq (uof Ψ D) = normSq (puof Ψ D) + normSq (uof Ψ D - puof Ψ D) := normSq_symP_decomp (uof Ψ D)
    have hw_dec : normSq (wof Ψ D) = normSq (pwof Ψ D) + normSq (wof Ψ D - pwof Ψ D) := normSq_symP_decomp (wof Ψ D)
    rw [hu_dec, hw_dec]
    rw [normSq_sum_sec (puof Ψ D), normSq_sum_sec (pwof Ψ D), normSq_sum_sec (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D)]
    have hsum_eq :
        24 * (2 * ∑ l : Fin 5, (ip (U1of Ψ D) (secPU Ψ D l)).re - ∑ l : Fin 5, normSq (secPU Ψ D l)) +
        144 * (2 * ∑ l : Fin 5, (ip (W1of Ψ D) (secPW Ψ D l)).re - ∑ l : Fin 5, normSq (secPW Ψ D l)) +
        1080 * (2 * ∑ l : Fin 5, (ip (V1of Ψ D) (secPV Ψ D l)).re - ∑ l : Fin 5, normSq (secPV Ψ D l)) +
        1350 * ∑ l : Fin 5, normSq (sec l (vof Ψ D - (15 : ℂ)⁻¹ • puof Ψ D)) +
        108 * ∑ l : Fin 5, normSq (secY Ψ D l) - 36 * ∑ l : Fin 5, normSq (secX Ψ D l) =
        ∑ l : Fin 5, (d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) +
          d1M l * normSq (secY Ψ D l)) := by
      simp_rw [← cut_sector_id hΨ hSupp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = _
    have hx_sum : ∑ l : Fin 5, normSq (sec l (puof Ψ D)) = ∑ l : Fin 5, normSq (secX Ψ D l) := rfl
    have hy_sum : ∑ l : Fin 5, normSq (sec l (pwof Ψ D)) = ∑ l : Fin 5, normSq (secY Ψ D l) := rfl
    rw [hx_sum, hy_sum]
    linarith [hsum_eq]
  have hsum_nn : 0 ≤ ∑ l : Fin 5, (d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) +
      d1M l * normSq (secY Ψ D l)) :=
    Finset.sum_nonneg fun l _ => add_nonneg
      (mul_nonneg (d0M_pos l).le (normSq_nonneg _))
      (mul_nonneg (d1M_pos l).le (normSq_nonneg _))
  constructor
  · rw [hSOS]
    have h1 := normSq_nonneg (U1of Ψ D - totPU Ψ D)
    have h2 := normSq_nonneg (W1of Ψ D - totPW Ψ D)
    have h3 := normSq_nonneg (V1of Ψ D - totPV Ψ D)
    have h4 := normSq_nonneg (wof Ψ D - pwof Ψ D)
    linarith
  · intro hzero
    rw [hSOS] at hzero
    have h1 := normSq_nonneg (U1of Ψ D - totPU Ψ D)
    have h2 := normSq_nonneg (W1of Ψ D - totPW Ψ D)
    have h3 := normSq_nonneg (V1of Ψ D - totPV Ψ D)
    have h4 := normSq_nonneg (wof Ψ D - pwof Ψ D)
    have hV_sub_z : normSq (V1of Ψ D - totPV Ψ D) = 0 := by linarith
    have hsum_z : ∑ l : Fin 5, (d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) +
        d1M l * normSq (secY Ψ D l)) = 0 := by linarith
    have hterm_z : ∀ l : Fin 5,
        d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) + d1M l * normSq (secY Ψ D l) = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg fun l' _ =>
        add_nonneg (mul_nonneg (d0M_pos l').le (normSq_nonneg _))
          (mul_nonneg (d1M_pos l').le (normSq_nonneg _))).mp hsum_z l (Finset.mem_univ l)
    have hPV_z : totPV Ψ D = 0 := by
      have hsec_z : ∀ l : Fin 5, secZV Ψ D l = 0 := fun l => by
        have ht := hterm_z l
        have hy_ns : normSq (secY Ψ D l) = 0 := by
          have hA := mul_nonneg (d0M_pos l).le (normSq_nonneg (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l))
          have hB := mul_nonneg (d1M_pos l).le (normSq_nonneg (secY Ψ D l))
          have hBy : d1M l * normSq (secY Ψ D l) = 0 := by linarith
          exact (mul_eq_zero.mp hBy).resolve_left (d1M_pos l).ne'
        have hy_z : secY Ψ D l = 0 := (normSq_eq_zero _).mp hy_ns
        have hx_ns : normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) = 0 := by
          have hAx : d0M l * normSq (secX Ψ D l + (alphaM l : ℂ) • secY Ψ D l) = 0 := by
            rw [hy_ns, mul_zero, add_zero] at ht; exact ht
          exact (mul_eq_zero.mp hAx).resolve_left (d0M_pos l).ne'
        have hx_z : secX Ψ D l = 0 := by
          have hsum := (normSq_eq_zero _).mp hx_ns
          rw [hy_z, smul_zero, add_zero] at hsum; exact hsum
        simp [secZV, hx_z, hy_z]
      unfold totPV secPV
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hsec_z l]
      funext j; unfold ιV; split_ifs <;> simp
    have hV_eq : V1of Ψ D - totPV Ψ D = 0 := (normSq_eq_zero _).mp hV_sub_z
    rw [hPV_z, sub_zero] at hV_eq
    exact hV_eq

end OMA.Minc42


/-! ## Section 4: Gram factorization, unitary invariance of `Qop`, equality clause, and `m = 4, k = 2` -/

namespace OMA.Minc42

open OMA.S_minc_marcus_block_permanent_inequality
open OMA.R_minc_marcus_block_permanent_inequality_R1
open OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1
open Matrix Finset Equiv Polynomial
open scoped ComplexOrder BigOperators InnerProductSpace

private lemma vecIP_self (u : Vec) : vecIP u u = (vecNormSq u : ℂ) := by
  simp only [vecIP, vecNormSq, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj]

private lemma vecIP_conj (u w : Vec) : vecIP w u = star (vecIP u w) := by
  simp only [vecIP, star_sum, star_mul', star_star, mul_comm]

private lemma vecNormSq_nonneg (u : Vec) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma vecNormSq_eq_zero (u : Vec) : vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext c
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i))).mp h c
        (Finset.mem_univ c))
  · rintro rfl; simp [vecNormSq]

private lemma vecIP_add_left (u₁ u₂ w : Vec) : vecIP (u₁ + u₂) w = vecIP u₁ w + vecIP u₂ w := by
  simp only [vecIP, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma vecIP_sub_left (u₁ u₂ w : Vec) : vecIP (u₁ - u₂) w = vecIP u₁ w - vecIP u₂ w := by
  simp only [vecIP, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma vecIP_smul_left (c : ℂ) (u w : Vec) : vecIP (c • u) w = c * vecIP u w := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma vecIP_smul_right (c : ℂ) (u w : Vec) : vecIP u (c • w) = star c * vecIP u w := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma vecNormSq_smul (c : ℂ) (u : Vec) : vecNormSq (c • u) = Complex.normSq c * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

private lemma posSemidef_of_isHermitianPSD {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitianPSD A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1, fun x => ?_⟩
  rw [Complex.le_def]
  constructor
  · simpa [dotProduct, Matrix.mulVec] using hA.2 x
  · have hstar : star (dotProduct (star x) (A *ᵥ x)) = dotProduct (star x) (A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA.1.apply i j]
      change star (star (x j)) * (A i j * star (x i)) = star (x i) * (A i j * x j)
      rw [star_star]; ring
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.zero_im]; linarith

private lemma exists_gram_of_psd (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (hA : IsHermitianPSD A) :
    ∃ v : Fin 4 → Fin 2 → Vec,
      ∀ (i j : Fin 4) (r s : Fin 2), vecIP (v i r) (v j s) = A (i, r) (j, s) := by
  have hPSD := posSemidef_of_isHermitianPSD hA
  let e : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv
  let U : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ := hA.1.eigenvectorUnitary
  let ev : Fin 4 × Fin 2 → ℝ := hA.1.eigenvalues
  have hev : ∀ c, 0 ≤ ev c := hPSD.eigenvalues_nonneg
  let v : Fin 4 → Fin 2 → Vec := fun i r c =>
    U (i, r) (e.symm c) * (Real.sqrt (ev (e.symm c)) : ℂ)
  refine ⟨v, fun i j r s => ?_⟩
  unfold vecIP
  rw [← Equiv.sum_comp e]
  have hspec := hA.1.spectral_theorem
  have hentry : A (i, r) (j, s) =
      ∑ c : Fin 4 × Fin 2, U (i, r) c * (ev c : ℂ) * star (U (j, s) c) := by
    have := congrFun (congrFun hspec (i, r)) (j, s)
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [ev, U, Finset.sum_ite_eq']
  rw [hentry]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [v, e.symm_apply_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (ev c) : ℂ) * (Real.sqrt (ev c) : ℂ)) = (ev c : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hev c)
  calc U (i, r) c * (Real.sqrt (ev c) : ℂ) * ((starRingEnd ℂ) (U (j, s) c) * (Real.sqrt (ev c) : ℂ))
      = U (i, r) c * ((Real.sqrt (ev c) : ℂ) * (Real.sqrt (ev c) : ℂ)) * (starRingEnd ℂ) (U (j, s) c) := by ring
    _ = U (i, r) c * (ev c : ℂ) * (starRingEnd ℂ) (U (j, s) c) := by rw [hsq]

private lemma vecIP_onb (b : OrthonormalBasis (Fin 8) ℂ (EuclideanSpace ℂ (Fin 8)))
    (x y : Vec) :
    vecIP (fun k => ⟪b k, WithLp.toLp 2 x⟫_ℂ) (fun k => ⟪b k, WithLp.toLp 2 y⟫_ℂ) = vecIP x y := by
  unfold vecIP
  have h1 : ∑ k : Fin 8, ⟪b k, WithLp.toLp 2 x⟫_ℂ * star ⟪b k, WithLp.toLp 2 y⟫_ℂ =
      ∑ k : Fin 8, ⟪WithLp.toLp 2 y, b k⟫_ℂ * ⟪b k, WithLp.toLp 2 x⟫_ℂ :=
    Finset.sum_congr rfl fun k _ => by
      rw [mul_comm]; congr 1
      change (starRingEnd ℂ) ⟪b k, WithLp.toLp 2 y⟫_ℂ = ⟪WithLp.toLp 2 y, b k⟫_ℂ
      exact inner_conj_symm _ _
  rw [h1, b.sum_inner_mul_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm]

private lemma exists_unitary_pair (u w : Vec) :
    ∃ U : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ a c : Fin 8, ∑ k : Fin 8, U k a * star (U k c) = if a = c then 1 else 0) ∧
      (∀ x y : Vec, vecIP (U *ᵥ x) (U *ᵥ y) = vecIP x y) ∧
      (∀ k : Fin 8, 2 ≤ k.val → (U *ᵥ u) k = 0 ∧ (U *ᵥ w) k = 0) ∧
      (U *ᵥ u) 1 = 0 ∧
      (u ≠ 0 → (U *ᵥ u) 0 ≠ 0) ∧
      (u ≠ 0 → (∀ c : ℂ, w ≠ c • u) → (U *ᵥ w) 1 ≠ 0) := by
  have hinner_lp : ∀ x y : Vec, ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = vecIP y x := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, vecIP]
  have hrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin 8)) = Fintype.card (Fin 8) := by
    simp [finrank_euclideanSpace]
  have mkU : ∀ b : OrthonormalBasis (Fin 8) ℂ (EuclideanSpace ℂ (Fin 8)),
      ∃ U : Matrix (Fin 8) (Fin 8) ℂ,
        (∀ x : Vec, ∀ k : Fin 8, (U *ᵥ x) k = ⟪b k, WithLp.toLp 2 x⟫_ℂ) ∧
        (∀ a c : Fin 8, ∑ k : Fin 8, U k a * star (U k c) = if a = c then 1 else 0) ∧
        (∀ x y : Vec, vecIP (U *ᵥ x) (U *ᵥ y) = vecIP x y) := fun b => by
    let U : Matrix (Fin 8) (Fin 8) ℂ := fun k c => star ((b k).ofLp c)
    have hmul : ∀ x : Vec, ∀ k : Fin 8, (U *ᵥ x) k = ⟪b k, WithLp.toLp 2 x⟫_ℂ := fun x k => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.mulVec, dotProduct, U, Pi.star_apply, mul_comm]
    have hip : ∀ x y : Vec, vecIP (U *ᵥ x) (U *ᵥ y) = vecIP x y := fun x y => by
      have hx : U *ᵥ x = fun k => ⟪b k, WithLp.toLp 2 x⟫_ℂ := funext (hmul x)
      have hy : U *ᵥ y = fun k => ⟪b k, WithLp.toLp 2 y⟫_ℂ := funext (hmul y)
      rw [hx, hy, vecIP_onb]
    refine ⟨U, hmul, fun a c => ?_, hip⟩
    have h := hip (Pi.single a 1) (Pi.single c 1)
    have hU : ∀ d k, (U *ᵥ (Pi.single d 1 : Vec)) k = U k d := fun d k => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ d) h
    have hL : vecIP (U *ᵥ Pi.single a 1) (U *ᵥ Pi.single c 1) = ∑ k : Fin 8, U k a * star (U k c) := by
      unfold vecIP; refine Finset.sum_congr rfl fun k _ => by rw [hU, hU]
    have hR : vecIP (Pi.single a 1) (Pi.single c 1) = if a = c then 1 else 0 := by
      unfold vecIP
      rw [Finset.sum_eq_single a]
      · by_cases hac : a = c
        · subst hac; simp
        · simp [hac, Pi.single_eq_of_ne hac]
      · intro i _ hia; simp [Pi.single_eq_of_ne hia]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [← hL, h, hR]
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · obtain ⟨U, hmul, hunit, hip⟩ := mkU (EuclideanSpace.basisFun (Fin 8) ℂ)
      refine ⟨U, hunit, hip, ?_, ?_, ?_, ?_⟩
      · intro k _; simp [hmul, hu, hw]
      · simp [hmul, hu]
      · intro h; exact absurd hu h
      · intro h _; exact absurd hu h
    · have hwn : 0 < vecNormSq w :=
        lt_of_le_of_ne (vecNormSq_nonneg w) (Ne.symm (mt (vecNormSq_eq_zero w).mp hw))
      let nw : ℝ := Real.sqrt (vecNormSq w)
      have hnw : 0 < nw := Real.sqrt_pos.mpr hwn
      let e0v : Vec := ((nw⁻¹ : ℝ) : ℂ) • w
      have he0n : vecIP e0v e0v = 1 := by
        rw [vecIP_self, vecNormSq_smul, Complex.normSq_ofReal]
        have hsq : nw * nw = vecNormSq w := Real.mul_self_sqrt hwn.le
        exact_mod_cast (by field_simp [hnw.ne']; linarith : nw⁻¹ * nw⁻¹ * vecNormSq w = 1)
      let e0 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 e0v
      have horth : Orthonormal ℂ (({0} : Set (Fin 8)).domRestrict (fun _ : Fin 8 => e0)) := by
        rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
        simp only [Set.mem_singleton_iff] at ha hc; subst ha; subst hc
        have h1 : ⟪e0, e0⟫_ℂ = 1 := by rw [hinner_lp, he0n]
        simpa [Set.domRestrict_apply] using h1
      obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hrank
      have hb0 : b 0 = e0 := by simpa using hb 0 (by simp)
      have hw_eq : w = (nw : ℂ) • e0v := by
        funext c; simp only [e0v, Pi.smul_apply, smul_eq_mul]
        have : (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw.ne'
        rw [← mul_assoc, this, one_mul]
      obtain ⟨U, hmul, hunit, hip⟩ := mkU b
      refine ⟨U, hunit, hip, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
        refine ⟨by simp [hmul, hu], ?_⟩
        rw [hmul, hw_eq, WithLp.toLp_smul, inner_smul_right]
        change (nw : ℂ) * ⟪b k, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
      · simp [hmul, hu]
      · intro h; exact absurd hu h
      · intro h _; exact absurd hu h
  · have hun : 0 < vecNormSq u :=
      lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt (vecNormSq_eq_zero u).mp hu))
    let nu : ℝ := Real.sqrt (vecNormSq u)
    have hnu : 0 < nu := Real.sqrt_pos.mpr hun
    let e0v : Vec := ((nu⁻¹ : ℝ) : ℂ) • u
    have he0n : vecIP e0v e0v = 1 := by
      rw [vecIP_self, vecNormSq_smul, Complex.normSq_ofReal]
      have hsq : nu * nu = vecNormSq u := Real.mul_self_sqrt hun.le
      exact_mod_cast (by field_simp [hnu.ne']; linarith : nu⁻¹ * nu⁻¹ * vecNormSq u = 1)
    have hu_eq : u = (nu : ℂ) • e0v := by
      funext c; simp only [e0v, Pi.smul_apply, smul_eq_mul]
      have : (nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnu.ne'
      rw [← mul_assoc, this, one_mul]
    let α : ℂ := vecIP w e0v
    let w' : Vec := w - α • e0v
    have hw'_orth : vecIP w' e0v = 0 := by
      dsimp only [w', α]
      rw [vecIP_sub_left, vecIP_smul_left, he0n, mul_one, sub_self]
    by_cases hw' : w' = 0
    · let e0 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 e0v
      have horth : Orthonormal ℂ (({0} : Set (Fin 8)).domRestrict (fun _ : Fin 8 => e0)) := by
        rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
        simp only [Set.mem_singleton_iff] at ha hc; subst ha; subst hc
        have h1 : ⟪e0, e0⟫_ℂ = 1 := by rw [hinner_lp, he0n]
        simpa [Set.domRestrict_apply] using h1
      obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hrank
      have hb0 : b 0 = e0 := by simpa using hb 0 (by simp)
      have hw_eq : w = α • e0v := sub_eq_zero.mp hw'
      obtain ⟨U, hmul, hunit, hip⟩ := mkU b
      refine ⟨U, hunit, hip, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
        constructor
        · rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
          change (nu : ℂ) * ⟪b k, e0⟫_ℂ = 0
          rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
        · rw [hmul, hw_eq, WithLp.toLp_smul, inner_smul_right]
          change α * ⟪b k, e0⟫_ℂ = 0
          rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
      · rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
        change (nu : ℂ) * ⟪b 1, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg (by decide), mul_zero]
      · intro _
        rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
        change (nu : ℂ) * ⟪b 0, e0⟫_ℂ ≠ 0
        rw [← hb0, b.inner_eq_ite, if_pos rfl, mul_one]
        exact Complex.ofReal_ne_zero.mpr hnu.ne'
      · intro _ hindep
        exfalso
        apply hindep (α * ((nu⁻¹ : ℝ) : ℂ))
        rw [hw_eq, smul_smul]
    · have hw'n : 0 < vecNormSq w' :=
        lt_of_le_of_ne (vecNormSq_nonneg w') (Ne.symm (mt (vecNormSq_eq_zero w').mp hw'))
      let nw' : ℝ := Real.sqrt (vecNormSq w')
      have hnw' : 0 < nw' := Real.sqrt_pos.mpr hw'n
      let e1v : Vec := ((nw'⁻¹ : ℝ) : ℂ) • w'
      have he1n : vecIP e1v e1v = 1 := by
        rw [vecIP_self, vecNormSq_smul, Complex.normSq_ofReal]
        have hsq : nw' * nw' = vecNormSq w' := Real.mul_self_sqrt hw'n.le
        exact_mod_cast (by field_simp [hnw'.ne']; linarith : nw'⁻¹ * nw'⁻¹ * vecNormSq w' = 1)
      have he10 : vecIP e1v e0v = 0 := by
        dsimp only [e1v]; rw [vecIP_smul_left, hw'_orth, mul_zero]
      have he01 : vecIP e0v e1v = 0 := by rw [vecIP_conj e1v e0v, he10, star_zero]
      have hw_eq : w = α • e0v + (nw' : ℂ) • e1v := by
        funext c; simp only [e1v, w', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have : (nw' : ℂ) * ((nw'⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw'.ne'
        calc w c = α * e0v c + 1 * (w c - α * e0v c) := by ring
          _ = α * e0v c + ((nw' : ℂ) * ((nw'⁻¹ : ℝ) : ℂ)) * (w c - α * e0v c) := by rw [this]
          _ = α * e0v c + (nw' : ℂ) * (((nw'⁻¹ : ℝ) : ℂ) * (w c - α * e0v c)) := by ring
      let e0 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 e0v
      let e1 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 e1v
      let ev : Fin 8 → EuclideanSpace ℂ (Fin 8) := fun j => if j = 0 then e0 else e1
      have horth : Orthonormal ℂ (({0, 1} : Set (Fin 8)).domRestrict ev) := by
        rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
        have hnorm1 : ∀ x : Vec, vecIP x x = 1 → ⟪WithLp.toLp 2 x, WithLp.toLp 2 x⟫_ℂ = 1 :=
          fun x hx => by rw [hinner_lp, hx]
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        · simpa [Set.domRestrict_apply, ev, e0] using hnorm1 e0v he0n
        · simp [Set.domRestrict_apply, ev, e0, e1, hinner_lp, he10]
        · simp [Set.domRestrict_apply, ev, e0, e1, hinner_lp, he01]
        · simpa [Set.domRestrict_apply, ev, e1] using hnorm1 e1v he1n
      obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hrank
      have hb0 : b 0 = e0 := by simpa [ev] using hb 0 (by simp)
      have hb1 : b 1 = e1 := by simpa [ev] using hb 1 (by simp)
      obtain ⟨U, hmul, hunit, hip⟩ := mkU b
      refine ⟨U, hunit, hip, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
        have hk1 : k ≠ 1 := fun h => by subst h; simp at hk
        constructor
        · rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
          change (nu : ℂ) * ⟪b k, e0⟫_ℂ = 0
          rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
        · have hto : WithLp.toLp 2 w = α • e0 + (nw' : ℂ) • e1 := by
            rw [hw_eq, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]; rfl
          have hbe0 : ⟪b k, e0⟫_ℂ = 0 := by rw [← hb0, b.inner_eq_ite, if_neg hk0]
          have hbe1 : ⟪b k, e1⟫_ℂ = 0 := by rw [← hb1, b.inner_eq_ite, if_neg hk1]
          rw [hmul, hto, inner_add_right, inner_smul_right, inner_smul_right, hbe0, hbe1]; simp
      · rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
        change (nu : ℂ) * ⟪b 1, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg (by decide), mul_zero]
      · intro _
        rw [hmul, hu_eq, WithLp.toLp_smul, inner_smul_right]
        change (nu : ℂ) * ⟪b 0, e0⟫_ℂ ≠ 0
        rw [← hb0, b.inner_eq_ite, if_pos rfl, mul_one]
        exact Complex.ofReal_ne_zero.mpr hnu.ne'
      · intro _ _
        have hto : WithLp.toLp 2 w = α • e0 + (nw' : ℂ) • e1 := by
          rw [hw_eq, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]; rfl
        have hbe0 : ⟪b 1, e0⟫_ℂ = 0 := by rw [← hb0, b.inner_eq_ite, if_neg (by decide)]
        have hbe1 : ⟪b 1, e1⟫_ℂ = 1 := by rw [← hb1, b.inner_eq_ite, if_pos rfl]
        rw [hmul, hto, inner_add_right, inner_smul_right, inner_smul_right, hbe0, hbe1]
        simp [Complex.ofReal_ne_zero.mpr hnw'.ne']

/-! ### Unitary action on `Tensor n` and `Pkt4` commuting with `Qop` -/

private def actU {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (F : Tensor n) : Tensor n :=
  fun idx => ∑ j : Fin n → Fin 8, (∏ r : Fin n, U (idx r) (j r)) * F j

private lemma actU_add {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (F G : Tensor n) :
    actU U (F + G) = actU U F + actU U G := by
  funext idx; simp only [actU, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma actU_sub {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (F G : Tensor n) :
    actU U (F - G) = actU U F - actU U G := by
  funext idx; simp only [actU, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma actU_smul {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (c : ℂ) (F : Tensor n) :
    actU U (c • F) = c • actU U F := by
  funext idx; simp only [actU, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma actU_sum {n : ℕ} {ι : Type*} (U : Matrix (Fin 8) (Fin 8) ℂ)
    (s : Finset ι) (f : ι → Tensor n) :
    actU U (∑ i ∈ s, f i) = ∑ i ∈ s, actU U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext idx; simp [actU]
  | insert a s ha ih => rw [Finset.sum_insert ha, actU_add, ih, Finset.sum_insert ha]

private lemma actU_comp_perm {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (σ : Perm (Fin n)) (F : Tensor n) :
    actU U (fun idx => F (idx ∘ ⇑σ)) = fun idx => actU U F (idx ∘ ⇑σ) := by
  funext idx
  unfold actU
  let e : (Fin n → Fin 8) ≃ (Fin n → Fin 8) :=
    { toFun := fun j => j ∘ ⇑σ
      invFun := fun j => j ∘ ⇑σ.symm
      left_inv := fun j => by funext r; simp
      right_inv := fun j => by funext r; simp }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [e, Equiv.coe_fn_symm_mk, Function.comp_apply]
  have hf : (j ∘ ⇑σ.symm) ∘ ⇑σ = j := funext fun r => by simp
  rw [hf]
  congr 1
  rw [← Equiv.prod_comp σ (fun r => U (idx r) (j (σ.symm r)))]
  refine Finset.prod_congr rfl fun r _ => by simp

private lemma actU_ip {n : ℕ} {U : Matrix (Fin 8) (Fin 8) ℂ}
    (hU : ∀ a c : Fin 8, ∑ k : Fin 8, U k a * star (U k c) = if a = c then 1 else 0)
    (F G : Tensor n) :
    ip (actU U F) (actU U G) = ip F G := by
  unfold ip actU
  have hexp : ∀ idx : Fin n → Fin 8,
      (∑ j, (∏ r, U (idx r) (j r)) * F j) * star (∑ j', (∏ r, U (idx r) (j' r)) * G j') =
      ∑ j, ∑ j', (F j * star (G j')) * (∏ r, U (idx r) (j r) * star (U (idx r) (j' r))) := fun idx => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [star_mul']
    simp only [Complex.star_def, map_prod]
    rw [show ((∏ r, U (idx r) (j r)) * F j) * ((∏ r, (starRingEnd ℂ) (U (idx r) (j' r))) * (starRingEnd ℂ) (G j')) =
      (F j * (starRingEnd ℂ) (G j')) * ((∏ r, U (idx r) (j r)) * ∏ r, (starRingEnd ℂ) (U (idx r) (j' r))) by ring]
    rw [← Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j' : Fin n → Fin 8,
      ∑ idx : Fin n → Fin 8, (F j * star (G j')) * (∏ r, U (idx r) (j r) * star (U (idx r) (j' r))) =
      if j = j' then F j * star (G j') else 0 := fun j' => by
    rw [← Finset.mul_sum]
    have hprod : ∑ idx : Fin n → Fin 8, ∏ r : Fin n, U (idx r) (j r) * star (U (idx r) (j' r)) =
        ∏ r : Fin n, ∑ k : Fin 8, U k (j r) * star (U k (j' r)) :=
      (Fintype.prod_sum (fun r k => U k (j r) * star (U k (j' r)))).symm
    rw [hprod]
    simp_rw [hU]
    by_cases hjj : j = j'
    · subst hjj; simp
    · rw [if_neg hjj]
      have hex : ∃ r : Fin n, j r ≠ j' r := by
        by_contra h; push Not at h; exact hjj (funext h)
      obtain ⟨r, hr⟩ := hex
      have hp0 : (∏ s : Fin n, (if j s = j' s then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
      rw [hp0, mul_zero]
  simp_rw [hinner]
  simp

private def actU4 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) : Pkt4 :=
  (actU U (Φ ∘ e8.symm)) ∘ e8

private def perm4 (σ : Perm (Fin 8)) (Φ : Pkt4) : Pkt4 :=
  fun idx => Φ (e8.symm (e8 idx ∘ ⇑σ))

private lemma actU4_add (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ Ψ : Pkt4) :
    actU4 U (Φ + Ψ) = actU4 U Φ + actU4 U Ψ := by
  funext idx; unfold actU4; simp only [Function.comp_apply]
  have : (Φ + Ψ) ∘ e8.symm = Φ ∘ e8.symm + Ψ ∘ e8.symm := rfl
  rw [this, actU_add]; rfl

private lemma actU4_sub (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ Ψ : Pkt4) :
    actU4 U (Φ - Ψ) = actU4 U Φ - actU4 U Ψ := by
  funext idx; unfold actU4; simp only [Function.comp_apply]
  have : (Φ - Ψ) ∘ e8.symm = Φ ∘ e8.symm - Ψ ∘ e8.symm := rfl
  rw [this, actU_sub]; rfl

private lemma actU4_smul (U : Matrix (Fin 8) (Fin 8) ℂ) (c : ℂ) (Φ : Pkt4) :
    actU4 U (c • Φ) = c • actU4 U Φ := by
  funext idx; unfold actU4; simp only [Function.comp_apply]
  have : (c • Φ) ∘ e8.symm = c • (Φ ∘ e8.symm) := rfl
  rw [this, actU_smul]; rfl

private lemma actU4_sum {ι : Type*} (U : Matrix (Fin 8) (Fin 8) ℂ) (s : Finset ι) (f : ι → Pkt4) :
    actU4 U (∑ i ∈ s, f i) = ∑ i ∈ s, actU4 U (f i) := by
  funext idx; unfold actU4
  have hcomp : (∑ i ∈ s, f i) ∘ e8.symm = ∑ i ∈ s, (f i ∘ e8.symm) := by
    funext j; simp [Finset.sum_apply]
  simp only [Function.comp_apply, Finset.sum_apply, hcomp, actU_sum]

private lemma actU4_ip {U : Matrix (Fin 8) (Fin 8) ℂ}
    (hU : ∀ a c : Fin 8, ∑ k : Fin 8, U k a * star (U k c) = if a = c then 1 else 0)
    (Φ Ψ : Pkt4) :
    ip (actU4 U Φ) (actU4 U Ψ) = ip Φ Ψ := by
  unfold actU4
  rw [ip_comp_equiv e8, actU_ip hU, ip_comp_equiv e8.symm]

private lemma actU4_perm4 (U : Matrix (Fin 8) (Fin 8) ℂ) (σ : Perm (Fin 8)) (Φ : Pkt4) :
    actU4 U (perm4 σ Φ) = perm4 σ (actU4 U Φ) := by
  funext idx
  unfold actU4 perm4
  simp only [Function.comp_apply]
  have h1 : (fun j : Fin 8 → Fin 8 => Φ (e8.symm (e8 (e8.symm j) ∘ ⇑σ))) =
      fun j => (Φ ∘ e8.symm) (j ∘ ⇑σ) := by
    funext j; simp
  have h2 : actU U (fun j => (Φ ∘ e8.symm) (j ∘ ⇑σ)) (e8 idx) =
      actU U (Φ ∘ e8.symm) (e8 idx ∘ ⇑σ) :=
    congrFun (actU_comp_perm U σ (Φ ∘ e8.symm)) (e8 idx)
  change actU U (fun j => Φ (e8.symm (e8 (e8.symm j) ∘ ⇑σ))) (e8 idx) =
    actU U (Φ ∘ e8.symm) (e8 (e8.symm (e8 idx ∘ ⇑σ)))
  rw [h1, h2, e8.apply_symm_apply]

private def liftPkt (π : Perm (Fin 4)) : Perm (Fin 8) where
  toFun := fun k => ⟨(π ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2, by
    have := (π ⟨k.val / 2, by omega⟩).isLt; omega⟩
  invFun := fun k => ⟨(π.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2, by
    have := (π.symm ⟨k.val / 2, by omega⟩).isLt; omega⟩
  left_inv := fun k => by
    ext; dsimp only
    have h1 : ((π ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2 = (π ⟨k.val / 2, by omega⟩).val := by omega
    have h2 : ((π ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) % 2 = k.val % 2 := by omega
    have hfin : (⟨((π ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2, by omega⟩ : Fin 4) =
        π ⟨k.val / 2, by omega⟩ := Fin.ext h1
    rw [hfin, π.symm_apply_apply, h2]; dsimp; omega
  right_inv := fun k => by
    ext; dsimp only
    have h1 : ((π.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2 = (π.symm ⟨k.val / 2, by omega⟩).val := by omega
    have h2 : ((π.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) % 2 = k.val % 2 := by omega
    have hfin : (⟨((π.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2, by omega⟩ : Fin 4) =
        π.symm ⟨k.val / 2, by omega⟩ := Fin.ext h1
    rw [hfin, π.apply_symm_apply, h2]; dsimp; omega

private lemma pktAct_eq_perm4 (π : Perm (Fin 4)) (Φ : Pkt4) :
    pktAct π Φ = perm4 (liftPkt π) Φ := by
  funext idx; unfold pktAct perm4
  congr 1; funext p r
  have hp := p.isLt; have hr := r.isLt
  have hdiv : (⟨(2 * p.val + r.val) / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp only; omega)
  have hmod : (2 * p.val + r.val) % 2 = r.val := by omega
  simp only [Function.comp_apply, e8, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, liftPkt, hdiv, hmod]
  have hπlt := (π p).isLt
  congr 1
  · ext; dsimp only; omega
  · ext; dsimp only; omega

private lemma E4_eq_sum_perm4 (Φ : Pkt4) :
    E4 Φ = ((Nat.factorial 8 : ℝ) : ℂ)⁻¹ • ∑ σ : Perm (Fin 8), perm4 σ Φ := by
  funext idx; unfold E4 symP perm4
  simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

private lemma E3_eq_sum_perm4 (Φ : Pkt4) :
    E3 Φ = ((Nat.factorial 6 : ℝ) : ℂ)⁻¹ • ∑ ρ : Perm (Fin 6), perm4 (liftPerm6 ρ) Φ := by
  funext idx; unfold E3 symP perm4
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1; funext p r
  have hp := p.isLt; have hr := r.isLt
  by_cases hp3 : p.val < 3
  · have hlt : 2 * p.val + r.val < 6 := by omega
    simp only [eSplit31, e6, e8, liftPerm6, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      dif_pos hp3, dif_pos hlt, Function.comp_apply]
    congr 1
  · have hpv : p.val = 3 := by omega
    have hge : ¬ (2 * p.val + r.val < 6) := by omega
    simp only [eSplit31, e8, liftPerm6, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      dif_neg hp3, dif_neg hge, Function.comp_apply]
    congr 1
    · ext; dsimp only; omega
    · ext; dsimp only; omega

private lemma Pop_eq_sum_perm4 (Φ : Pkt4) :
    Pop Φ = ((Nat.factorial 4 : ℝ) : ℂ)⁻¹ • ∑ ρ : Perm (Fin 4), perm4 (liftPerm6 (liftPerm4 ρ)) Φ := by
  funext idx; unfold Pop symP perm4
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1; funext p r
  have hp := p.isLt; have hr := r.isLt
  by_cases hp2 : p.val < 2
  · have hlt4 : 2 * p.val + r.val < 4 := by omega
    have hlt6 : 2 * p.val + r.val < 6 := by omega
    simp only [eSplit22, e4, e8, liftPerm6, liftPerm4, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      dif_pos hp2, dif_pos hlt4, dif_pos hlt6, Function.comp_apply]
  · have hge4 : ¬ (2 * p.val + r.val < 4) := by omega
    by_cases hp3 : p.val < 3
    · have hlt6 : 2 * p.val + r.val < 6 := by omega
      simp only [eSplit22, e8, liftPerm6, liftPerm4, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
        dif_neg hp2, dif_pos hlt6, dif_neg hge4, Function.comp_apply]
      congr 1
      · ext; dsimp only; omega
      · ext; dsimp only; omega
    · have hge6 : ¬ (2 * p.val + r.val < 6) := by omega
      simp only [eSplit22, e8, liftPerm6, liftPerm4, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
        dif_neg hp2, dif_neg hge6, Function.comp_apply]
      congr 1
      · ext; dsimp only; omega
      · ext; dsimp only; omega

private lemma actU4_pktAct (U : Matrix (Fin 8) (Fin 8) ℂ) (π : Perm (Fin 4)) (Φ : Pkt4) :
    actU4 U (pktAct π Φ) = pktAct π (actU4 U Φ) := by
  rw [pktAct_eq_perm4, pktAct_eq_perm4, actU4_perm4]

private lemma actU4_R4 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (R4 Φ) = R4 (actU4 U Φ) := by
  unfold R4; rw [actU4_smul, actU4_sum]; simp_rw [actU4_pktAct]

private lemma actU4_E4 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (E4 Φ) = E4 (actU4 U Φ) := by
  rw [E4_eq_sum_perm4, E4_eq_sum_perm4, actU4_smul, actU4_sum]; simp_rw [actU4_perm4]

private lemma actU4_Fop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Fop Φ) = Fop (actU4 U Φ) := by
  unfold Fop; rw [actU4_smul, actU4_sum]; simp_rw [actU4_pktAct]

private lemma actU4_Hop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Hop Φ) = Hop (actU4 U Φ) := by
  unfold Hop; rw [actU4_smul, actU4_add, actU4_pktAct]

private lemma actU4_gop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (gop Φ) = gop (actU4 U Φ) := by
  unfold gop; rw [actU4_smul, actU4_add, actU4_pktAct]

private lemma actU4_E3 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (E3 Φ) = E3 (actU4 U Φ) := by
  rw [E3_eq_sum_perm4, E3_eq_sum_perm4, actU4_smul, actU4_sum]; simp_rw [actU4_perm4]

private lemma actU4_Pop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Pop Φ) = Pop (actU4 U Φ) := by
  rw [Pop_eq_sum_perm4, Pop_eq_sum_perm4, actU4_smul, actU4_sum]; simp_rw [actU4_perm4]

private lemma actU4_P'op (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (P'op Φ) = P'op (actU4 U Φ) := by
  unfold P'op; rw [actU4_pktAct, actU4_Pop, actU4_pktAct]

private lemma actU4_X4 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (X4 Φ) = X4 (actU4 U Φ) := by
  unfold X4; rw [actU4_sub, actU4_smul, actU4_smul, actU4_E4, actU4_R4]

private lemma actU4_X3 (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (X3 Φ) = X3 (actU4 U Φ) := by
  unfold X3; rw [actU4_sub, actU4_smul, actU4_smul, actU4_E3, actU4_Fop]

private lemma actU4_DeltaOp (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (DeltaOp Φ) = DeltaOp (actU4 U Φ) := by
  unfold DeltaOp
  rw [actU4_sub, actU4_sub, actU4_smul, actU4_Hop, actU4_P'op, actU4_Hop,
    actU4_Pop, actU4_gop, actU4_Hop, actU4_Hop, actU4_gop, actU4_Pop]

private lemma actU4_Bop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Bop Φ) = Bop (actU4 U Φ) := by
  unfold Bop; rw [actU4_add, actU4_X3, actU4_smul, actU4_DeltaOp]

private lemma actU4_Cop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Cop Φ) = Cop (actU4 U Φ) := by
  unfold Cop; rw [actU4_sub, actU4_smul, actU4_Bop, actU4_X3]

private lemma actU4_Qop (U : Matrix (Fin 8) (Fin 8) ℂ) (Φ : Pkt4) :
    actU4 U (Qop Φ) = Qop (actU4 U Φ) := by
  unfold Qop
  rw [actU4_sub, actU4_add, actU4_sub, actU4_X4, actU4_X3, actU4_smul,
    actU4_Fop, actU4_pktAct, actU4_Bop, actU4_pktAct, actU4_Fop,
    actU4_Fop, actU4_add, actU4_Cop, actU4_pktAct, actU4_Fop, actU4_pktAct, actU4_Cop, actU4_Fop]

private lemma actU_prodVec {n : ℕ} (U : Matrix (Fin 8) (Fin 8) ℂ) (x : Fin n → Vec) :
    actU U (fun idx => ∏ r : Fin n, x r (idx r)) =
      fun idx => ∏ r : Fin n, (U *ᵥ x r) (idx r) := by
  funext idx; unfold actU
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin n) (k : Fin 8) => U (idx r) k * x r k)).symm

private lemma actU4_pktProd4 (U : Matrix (Fin 8) (Fin 8) ℂ) (v : Fin 4 → Fin 2 → Vec) :
    actU4 U (pktProd4 (fun p => symProd2 (v p 0) (v p 1))) =
      pktProd4 (fun p => symProd2 (U *ᵥ v p 0) (U *ᵥ v p 1)) := by
  have hexpand : ∀ (w : Fin 4 → Fin 2 → Vec),
      (pktProd4 (fun p => symProd2 (w p 0) (w p 1))) ∘ e8.symm =
        ∑ b : Fin 4 → Bool, fun idx : Fin 8 → Fin 8 =>
          ∏ k : Fin 8, w ⟨k.val / 2, by omega⟩
            (if b ⟨k.val / 2, by omega⟩ then (if k.val % 2 = 0 then 1 else 0)
             else ⟨k.val % 2, by omega⟩) (idx k) := fun w => by
    funext idx
    simp only [Function.comp_apply, pktProd4, symProd2, Finset.sum_apply]
    have hpair : ∀ p : Fin 4,
        w p 0 (e8.symm idx p 0) * w p 1 (e8.symm idx p 1) +
        w p 1 (e8.symm idx p 0) * w p 0 (e8.symm idx p 1) =
        ∑ b : Bool, (if b then w p 1 (e8.symm idx p 0) * w p 0 (e8.symm idx p 1)
                     else w p 0 (e8.symm idx p 0) * w p 1 (e8.symm idx p 1)) := fun p => by
      simp [add_comm]
    simp_rw [hpair]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    let e : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_two]
    have h0 : (e (p, 0)).val = p.val * 2 := by fin_cases p <;> decide
    have h1 : (e (p, 1)).val = p.val * 2 + 1 := by fin_cases p <;> decide
    have hp := p.isLt
    have hdiv0 : (⟨(e (p, 0)).val / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp only; rw [h0]; omega)
    have hdiv1 : (⟨(e (p, 1)).val / 2, by omega⟩ : Fin 4) = p := Fin.ext (by dsimp only; rw [h1]; omega)
    have hmod0 : (e (p, 0)).val % 2 = 0 := by rw [h0]; omega
    have hmod1 : (e (p, 1)).val % 2 = 1 := by rw [h1]; omega
    have hfin0 : (⟨(e (p, 0)).val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp only; exact hmod0)
    have hfin1 : (⟨(e (p, 1)).val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp only; exact hmod1)
    have he0 : e8.symm idx p 0 = idx (e (p, 0)) := by
      simp only [e8, Equiv.coe_fn_symm_mk]; congr 1; apply Fin.ext; dsimp only; rw [h0]; omega
    have he1 : e8.symm idx p 1 = idx (e (p, 1)) := by
      simp only [e8, Equiv.coe_fn_symm_mk]; congr 1; apply Fin.ext; dsimp only; rw [h1]; omega
    cases hb : b p
    · simp [hb, hdiv0, hdiv1, hfin0, hfin1, he0, he1]
    · simp [hb, hdiv0, hdiv1, hmod0, hmod1, he0, he1]
  unfold actU4
  rw [hexpand v, actU_sum]
  have hterm : ∀ b : Fin 4 → Bool,
      actU U (fun idx : Fin 8 → Fin 8 =>
        ∏ k : Fin 8, v ⟨k.val / 2, by omega⟩
          (if b ⟨k.val / 2, by omega⟩ then (if k.val % 2 = 0 then 1 else 0)
           else ⟨k.val % 2, by omega⟩) (idx k)) =
      fun idx : Fin 8 → Fin 8 =>
        ∏ k : Fin 8, (U *ᵥ v ⟨k.val / 2, by omega⟩
          (if b ⟨k.val / 2, by omega⟩ then (if k.val % 2 = 0 then 1 else 0)
           else ⟨k.val % 2, by omega⟩)) (idx k) := fun b =>
    actU_prodVec U _
  simp_rw [hterm]
  funext idx
  have hR := congrFun (hexpand (fun p r => U *ᵥ v p r)) (e8 idx)
  simp only [Function.comp_apply, e8.symm_apply_apply] at hR
  rw [hR]
  simp only [Function.comp_apply, Finset.sum_apply]

/-! ### Polynomial vanishing from `V1of Ψ D = 0` -/

private lemma coord_zero_of_symP_prod_zero (x : Fin 6 → Vec) (hx : ∀ r, x r ≠ 0) (c : Fin 8)
    (hzero : ∀ rest : Fin 5 → Fin 8,
      symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) (Fin.cons c rest) = 0) :
    ∀ r : Fin 6, x r c = 0 := by
  have hall_zero : ∀ idx : Fin 6 → Fin 8, (∃ r : Fin 6, idx r = c) →
      symP (fun i : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (i r)) idx = 0 := by
    intro idx ⟨r, hr⟩
    let σ : Perm (Fin 6) := Equiv.swap 0 r
    have hsym := symP_isSym (fun i : Fin 6 → Fin 8 => ∏ s : Fin 6, x s (i s)) σ idx
    rw [← hsym]
    have hcons : idx ∘ ⇑σ = Fin.cons c (fun k : Fin 5 => idx (σ k.succ)) := by
      funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp [σ, hr]
      · simp
    rw [hcons]
    exact hzero _
  -- Evaluate `∑ idx, symP(∏ x_r) idx * ∏ z(idx r) = ∏ r, ∑ k, x r k * z k`
  have heval_sym : ∀ z : Vec,
      ∑ idx : Fin 6 → Fin 8,
        symP (fun i : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (i r)) idx * (∏ r : Fin 6, z (idx r)) =
      ∏ r : Fin 6, ∑ k : Fin 8, x r k * z k := fun z => by
    unfold symP
    simp_rw [Function.comp_apply, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hperm : ∀ σ : Perm (Fin 6),
        ∑ idx : Fin 6 → Fin 8, (∏ r : Fin 6, x r (idx (σ r))) * (∏ r : Fin 6, z (idx r)) =
        ∏ r : Fin 6, ∑ k : Fin 8, x r k * z k := fun σ => by
      let e : (Fin 6 → Fin 8) ≃ (Fin 6 → Fin 8) :=
        { toFun := fun idx => idx ∘ ⇑σ
          invFun := fun idx => idx ∘ ⇑σ.symm
          left_inv := fun idx => by funext r; simp
          right_inv := fun idx => by funext r; simp }
      rw [← Equiv.sum_comp e.symm]
      have hterm : ∀ idx : Fin 6 → Fin 8,
          (∏ r : Fin 6, x r (e.symm idx (σ r))) * (∏ r : Fin 6, z (e.symm idx r)) =
          ∏ r : Fin 6, x r (idx r) * z (idx r) := fun idx => by
        have h1 : (∏ r : Fin 6, x r (e.symm idx (σ r))) = ∏ r : Fin 6, x r (idx r) :=
          Finset.prod_congr rfl fun r _ => by simp [e]
        have h2 : (∏ r : Fin 6, z (e.symm idx r)) = ∏ r : Fin 6, z (idx r) :=
          Equiv.prod_comp σ.symm (fun r => z (idx r))
        rw [h1, h2, ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum (fun r k => x r k * z k)).symm
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfac : ((Nat.factorial 6 : ℝ) : ℂ) ≠ 0 := by norm_num [Nat.factorial]
    have hcast : ((Nat.factorial 6 : ℕ) : ℂ) = ((Nat.factorial 6 : ℝ) : ℂ) := by norm_num
    rw [hcast, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  -- Pick `z₀ : Vec` with `z₀ c = 0` so that `∑_{k ≠ c} x r k * z₀ k ≠ 0` whenever `x r c = 0`.
  let S0 : Finset (Fin 6) := Finset.univ.filter (fun r => x r c = 0)
  let Rpoly : Polynomial ℂ := ∏ r ∈ S0, ∑ k ∈ Finset.univ.erase c, Polynomial.C (x r k) * Polynomial.X ^ k.val
  have hR_ne : Rpoly ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hrc : x r c = 0 := (Finset.mem_filter.mp hr).2
    have hex : ∃ k : Fin 8, k ≠ c ∧ x r k ≠ 0 := by
      by_contra h; push Not at h
      apply hx r; funext k
      by_cases hkc : k = c
      · exact hkc ▸ hrc
      · exact h k hkc
    obtain ⟨k₀, hk₀c, hxk₀⟩ := hex
    intro h0
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff k₀.val) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    have hsingle : ∑ k ∈ Finset.univ.erase c, (Polynomial.C (x r k) * Polynomial.X ^ k.val).coeff k₀.val =
        x r k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hkk₀
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [if_neg (fun h => hkk₀ (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hk₀c, Finset.mem_univ k₀⟩) h
    rw [hsingle] at hcoeff
    exact hxk₀ hcoeff
  -- Since `ℂ` is infinite, find `s : ℂ` with `Rpoly.eval s ≠ 0`.
  have hex_s : ∃ s : ℂ, Rpoly.eval s ≠ 0 := by
    by_contra h; push Not at h
    have h0 : Rpoly = 0 := Polynomial.funext fun s => by simpa using h s
    exact hR_ne h0
  obtain ⟨s, hs⟩ := hex_s
  let z₀ : Vec := fun k => if k = c then 0 else s ^ k.val
  let L : Fin 6 → Polynomial ℂ := fun r =>
    Polynomial.C (∑ k ∈ Finset.univ.erase c, x r k * z₀ k) + Polynomial.C (x r c) * Polynomial.X
  let Qpoly : Polynomial ℂ := ∏ r : Fin 6, L r
  have hQ_const : ∀ t : ℂ, Qpoly.eval t = Qpoly.eval 0 := fun t => by
    let zt : Vec := fun k => if k = c then t else z₀ k
    have hev : ∀ u : ℂ, Qpoly.eval u =
        ∏ r : Fin 6, ∑ k : Fin 8, x r k * (if k = c then u else z₀ k) := fun u => by
      simp only [Qpoly, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 8 => x r k * (if k = c then u else z₀ k)) (Finset.mem_univ c)]
      rw [if_pos rfl, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_erase.mp hk).1]
    rw [hev t, hev 0, ← heval_sym, ← heval_sym]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hit : ∃ r : Fin 6, idx r = c
    · rw [hall_zero idx hit, zero_mul, zero_mul]
    · push Not at hit
      congr 1
      refine Finset.prod_congr rfl fun r _ => by rw [if_neg (hit r), if_neg (hit r)]
  have hQ_eq_C : Qpoly = Polynomial.C (Qpoly.eval 0) :=
    Polynomial.funext fun t => by rw [hQ_const t, Polynomial.eval_C]
  have hL_ne : ∀ r : Fin 6, L r ≠ 0 := fun r => by
    by_cases hrc : x r c = 0
    · intro h0
      have hev0 := congrArg (Polynomial.eval 0) h0
      simp only [L, hrc, map_zero, zero_mul, add_zero, Polynomial.eval_C, Polynomial.eval_zero] at hev0
      have hrS0 : r ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrc⟩
      have hprod0 : Rpoly.eval s = 0 := by
        rw [show Rpoly.eval s = ∏ r' ∈ S0, ∑ k ∈ Finset.univ.erase c, x r' k * s ^ k.val by
          simp [Rpoly, Polynomial.eval_prod, Polynomial.eval_finsetSum]]
        refine Finset.prod_eq_zero hrS0 ?_
        have hsum_eq : ∑ k ∈ Finset.univ.erase c, x r k * s ^ k.val =
            ∑ k ∈ Finset.univ.erase c, x r k * z₀ k :=
          Finset.sum_congr rfl fun k hk => by simp [z₀, (Finset.mem_erase.mp hk).1]
        rw [hsum_eq]; exact hev0
      exact hs hprod0
    · intro h0
      have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
      simp [L] at h1
      exact hrc h1
  have hQ_deg : Qpoly.natDegree = ∑ r : Fin 6, (L r).natDegree :=
    Polynomial.natDegree_prod Finset.univ L (fun r _ => hL_ne r)
  have hQ_deg0 : Qpoly.natDegree = 0 := by rw [hQ_eq_C, Polynomial.natDegree_C]
  rw [hQ_deg0] at hQ_deg
  intro r
  by_contra hrc
  have hLr_deg : (L r).natDegree = 1 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)
      · exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    · exact Polynomial.le_natDegree_of_ne_zero (by simp [L, hrc])
  have hge : 1 ≤ ∑ r' : Fin 6, (L r').natDegree := by
    calc 1 = (L r).natDegree := hLr_deg.symm
      _ ≤ ∑ r' : Fin 6, (L r').natDegree :=
        Finset.single_le_sum (f := fun r' : Fin 6 => (L r').natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

private lemma symP_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Tensor n) :
    symP (∑ i ∈ s, f i) = ∑ i ∈ s, symP (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext idx; simp [symP]
  | insert a s ha ih => rw [Finset.sum_insert ha, symP_add, ih, Finset.sum_insert ha]

private lemma A3of_eq_eight_symP (v : Fin 4 → Fin 2 → Vec) :
    let F : Fin 4 → Tensor 2 := fun p => symProd2 (v p 0) (v p 1)
    let Ψ : Pkt3 := fun f => (6 : ℂ)⁻¹ * ∑ ρ : Perm (Fin 3), ∏ p : Fin 3, F (ρ p).castSucc (f p)
    let x : Fin 6 → Vec := fun k => v ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
    A3of Ψ = (8 : ℂ) • symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) := by
  intro F Ψ x
  unfold A3of
  have hΨ_eq : Ψ ∘ e6.symm = (6 : ℂ)⁻¹ • ∑ ρ : Perm (Fin 3),
      fun idx : Fin 6 → Fin 8 => ∏ p : Fin 3, F (ρ p).castSucc (e6.symm idx p) := by
    funext idx; simp [Ψ, Finset.sum_apply]
  rw [hΨ_eq, symP_smul, symP_sum]
  have hρ_eq : ∀ ρ : Perm (Fin 3),
      symP (fun idx : Fin 6 → Fin 8 => ∏ p : Fin 3, F (ρ p).castSucc (e6.symm idx p)) =
      symP (fun idx : Fin 6 → Fin 8 => ∏ p : Fin 3, F p.castSucc (e6.symm idx p)) := fun ρ => by
    let σ : Perm (Fin 6) :=
      { toFun := fun k => ⟨(ρ.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2, by
          have := (ρ.symm ⟨k.val / 2, by omega⟩).isLt; omega⟩
        invFun := fun k => ⟨(ρ ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2, by
          have := (ρ ⟨k.val / 2, by omega⟩).isLt; omega⟩
        left_inv := fun k => by
          ext; dsimp only
          have h1 : ((ρ.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2 =
              (ρ.symm ⟨k.val / 2, by omega⟩).val := by omega
          have h2 : ((ρ.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) % 2 = k.val % 2 := by omega
          have hf : (⟨((ρ.symm ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2, by omega⟩ : Fin 3) =
              ρ.symm ⟨k.val / 2, by omega⟩ := Fin.ext h1
          rw [hf, ρ.apply_symm_apply, h2]; dsimp; omega
        right_inv := fun k => by
          ext; dsimp only
          have h1 : ((ρ ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2 =
              (ρ ⟨k.val / 2, by omega⟩).val := by omega
          have h2 : ((ρ ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) % 2 = k.val % 2 := by omega
          have hf : (⟨((ρ ⟨k.val / 2, by omega⟩).val * 2 + k.val % 2) / 2, by omega⟩ : Fin 3) =
              ρ ⟨k.val / 2, by omega⟩ := Fin.ext h1
          rw [hf, ρ.symm_apply_apply, h2]; dsimp; omega }
    have hcomp : (fun idx : Fin 6 → Fin 8 => ∏ p : Fin 3, F (ρ p).castSucc (e6.symm idx p)) =
        fun idx => (fun j : Fin 6 → Fin 8 => ∏ p : Fin 3, F p.castSucc (e6.symm j p)) (idx ∘ ⇑σ) := by
      funext idx
      dsimp only
      rw [← Equiv.prod_comp ρ (fun q => F q.castSucc (e6.symm (idx ∘ ⇑σ) q))]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1; funext r
      have hp := p.isLt; have hr := r.isLt
      simp only [e6, Equiv.coe_fn_symm_mk, Function.comp_apply, σ, Equiv.coe_fn_mk]
      congr 1; ext; dsimp only
      have hdiv : (⟨(2 * (ρ p).val + r.val) / 2, by omega⟩ : Fin 3) = ρ p := Fin.ext (by dsimp only; omega)
      rw [hdiv, ρ.symm_apply_apply]; omega
    rw [hcomp]
    funext idx; unfold symP
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Perm (Fin 6) =>
      ∏ p : Fin 3, F p.castSucc (e6.symm (idx ∘ ⇑τ) p))
  simp_rw [hρ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h6 : ((6 : ℂ)⁻¹ * ((Nat.factorial 3 : ℕ) : ℂ)) = 1 := by norm_num [Nat.factorial]
  rw [h6, one_smul]
  have hexp : (fun idx : Fin 6 → Fin 8 => ∏ p : Fin 3, F p.castSucc (e6.symm idx p)) =
      ∑ b : Fin 3 → Bool, fun idx : Fin 6 → Fin 8 =>
        ∏ r : Fin 6, x r (idx (if b ⟨r.val / 2, by omega⟩ then
          ⟨(r.val / 2) * 2 + (1 - r.val % 2), by omega⟩ else r)) := by
    funext idx
    simp only [F, symProd2, Finset.sum_apply]
    have hpair : ∀ p : Fin 3,
        v p.castSucc 0 (e6.symm idx p 0) * v p.castSucc 1 (e6.symm idx p 1) +
        v p.castSucc 1 (e6.symm idx p 0) * v p.castSucc 0 (e6.symm idx p 1) =
        ∑ b : Bool, (if b then v p.castSucc 0 (e6.symm idx p 1) * v p.castSucc 1 (e6.symm idx p 0)
                     else v p.castSucc 0 (e6.symm idx p 0) * v p.castSucc 1 (e6.symm idx p 1)) := fun p => by
      simp [add_comm, mul_comm]
    simp_rw [hpair]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    let e : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_two]
    have h0 : (e (p, 0)).val = p.val * 2 := by fin_cases p <;> decide
    have h1 : (e (p, 1)).val = p.val * 2 + 1 := by fin_cases p <;> decide
    have hp := p.isLt
    have hx0 : x (e (p, 0)) = v p.castSucc 0 := by
      dsimp only [x]
      have ha : (⟨(e (p, 0)).val / 2, by omega⟩ : Fin 4) = p.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; rw [h0]; omega)
      have hb : (⟨(e (p, 0)).val % 2, by omega⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp only; rw [h0]; omega)
      rw [ha, hb]
    have hx1 : x (e (p, 1)) = v p.castSucc 1 := by
      dsimp only [x]
      have ha : (⟨(e (p, 1)).val / 2, by omega⟩ : Fin 4) = p.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; rw [h1]; omega)
      have hb : (⟨(e (p, 1)).val % 2, by omega⟩ : Fin 2) = 1 :=
        Fin.ext (by dsimp only; rw [h1]; omega)
      rw [ha, hb]
    have hdiv0 : (⟨(e (p, 0)).val / 2, by omega⟩ : Fin 3) = p := Fin.ext (by dsimp only; rw [h0]; omega)
    have hdiv1 : (⟨(e (p, 1)).val / 2, by omega⟩ : Fin 3) = p := Fin.ext (by dsimp only; rw [h1]; omega)
    have he0 : e6.symm idx p 0 = idx (e (p, 0)) := by
      simp only [e6, Equiv.coe_fn_symm_mk]; congr 1; apply Fin.ext; dsimp only; rw [h0]; omega
    have he1 : e6.symm idx p 1 = idx (e (p, 1)) := by
      simp only [e6, Equiv.coe_fn_symm_mk]; congr 1; apply Fin.ext; dsimp only; rw [h1]; omega
    have hf0 : (⟨(e (p, 0)).val / 2 * 2 + (1 - (e (p, 0)).val % 2), by omega⟩ : Fin 6) = e (p, 1) := by
      apply Fin.ext; dsimp only; rw [h0, h1]; omega
    have hf1 : (⟨(e (p, 1)).val / 2 * 2 + (1 - (e (p, 1)).val % 2), by omega⟩ : Fin 6) = e (p, 0) := by
      apply Fin.ext; dsimp only; rw [h0, h1]; omega
    rw [hx0, hx1, hdiv0, hdiv1]
    cases hb : b p <;> simp [he0, he1, hf0, hf1]
  rw [hexp, symP_sum]
  have hb_eq : ∀ b : Fin 3 → Bool,
      symP (fun idx : Fin 6 → Fin 8 =>
        ∏ r : Fin 6, x r (idx (if b ⟨r.val / 2, by omega⟩ then
          ⟨(r.val / 2) * 2 + (1 - r.val % 2), by omega⟩ else r))) =
      symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) := fun b => by
    let σ : Perm (Fin 6) :=
      { toFun := fun r => if b ⟨r.val / 2, by omega⟩ then
          ⟨(r.val / 2) * 2 + (1 - r.val % 2), by omega⟩ else r
        invFun := fun r => if b ⟨r.val / 2, by omega⟩ then
          ⟨(r.val / 2) * 2 + (1 - r.val % 2), by omega⟩ else r
        left_inv := fun r => by
          dsimp only
          by_cases h1 : b ⟨r.val / 2, by omega⟩ = true
          · have hdiv : (⟨((r.val / 2) * 2 + (1 - r.val % 2)) / 2, by omega⟩ : Fin 3) = ⟨r.val / 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [h1, ↓reduceIte, hdiv]
            apply Fin.ext; dsimp only; omega
          · simp [h1]
        right_inv := fun r => by
          dsimp only
          by_cases h1 : b ⟨r.val / 2, by omega⟩ = true
          · have hdiv : (⟨((r.val / 2) * 2 + (1 - r.val % 2)) / 2, by omega⟩ : Fin 3) = ⟨r.val / 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [h1, ↓reduceIte, hdiv]
            apply Fin.ext; dsimp only; omega
          · simp [h1] }
    funext idx; unfold symP
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Perm (Fin 6) => ∏ r : Fin 6, x r (idx (τ r)))
  simp_rw [hb_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

private lemma ip_Qop_pktProd4_nonneg_and_orth (v : Fin 4 → Fin 2 → Vec) :
    let F : Fin 4 → Tensor 2 := fun p => symProd2 (v p 0) (v p 1)
    0 ≤ (ip (pktProd4 F) (Qop (pktProd4 F))).re ∧
    ((ip (pktProd4 F) (Qop (pktProd4 F))).re = 0 →
      (∀ p r, v p r ≠ 0) →
      (∀ c : ℂ, v 3 1 ≠ c • v 3 0) →
      ∀ p : Fin 4, p ≠ 3 → ∀ r s : Fin 2, vecIP (v 3 r) (v p s) = 0) := by
  intro F
  obtain ⟨U, hunit, hipU, hsupp, hu1, hu0, hw1⟩ := exists_unitary_pair (v 3 0) (v 3 1)
  let v' : Fin 4 → Fin 2 → Vec := fun p r => U *ᵥ v p r
  let F' : Fin 4 → Tensor 2 := fun p => symProd2 (v' p 0) (v' p 1)
  have hQ_eq : ip (pktProd4 F) (Qop (pktProd4 F)) = ip (pktProd4 F') (Qop (pktProd4 F')) := by
    rw [← actU4_ip hunit (pktProd4 F) (Qop (pktProd4 F)), actU4_Qop, actU4_pktProd4]
  let Ψ : Pkt3 := fun f => (6 : ℂ)⁻¹ * ∑ ρ : Perm (Fin 3), ∏ p : Fin 3, F' (ρ p).castSucc (f p)
  let D : Tensor 2 := F' 3
  have hFop_eq : Fop (pktProd4 F') = mkPkt4 Ψ D := by
    funext idx
    unfold Fop mkPkt4 pktAct pktProd4 Ψ D
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Function.comp_apply]
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((6 : ℂ)⁻¹ * ·) ?_
    rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin 3)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Equiv.inv_apply]
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Equiv.prod_comp ρ (fun p : Fin 3 => F' p.castSucc (idx (embed3 ρ⁻¹ p.castSucc)))]
      refine Finset.prod_congr rfl fun p _ => ?_
      have he : embed3 ρ⁻¹ (ρ p).castSucc = p.castSucc := by
        have h1 : embed3 ρ⁻¹ (ρ p).castSucc = (ρ.symm (ρ p)).castSucc := by
          simp [embed3, (ρ p).isLt]; rfl
        rw [h1, ρ.symm_apply_apply]
      rw [he]
    · change F' 3 (idx (embed3 ρ⁻¹ 3)) = F' 3 (idx 3)
      have h3 : embed3 ρ⁻¹ 3 = 3 := by simp [embed3]
      rw [h3]
  have hΨ : IsPkt3Sym Ψ := by
    constructor
    · intro τ f; unfold Ψ
      refine congrArg ((6 : ℂ)⁻¹ * ·) ?_
      rw [← Equiv.sum_comp (Equiv.mulRight τ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      exact Equiv.prod_comp τ (fun p => F' (ρ p).castSucc (f p))
    · intro p σ f; unfold Ψ
      refine congrArg ((6 : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun ρ _ => Finset.prod_congr rfl fun q _ => ?_)
      dsimp only
      by_cases hqp : q = p
      · subst hqp; rw [if_pos rfl]; exact symProd2_isSym _ _ σ _
      · rw [if_neg hqp]
  have hD : IsSym D := symProd2_isSym _ _
  have hSupp : IsSuppS D := by
    intro j hj
    unfold D F' symProd2; dsimp only [v']
    rcases hj with h0 | h1
    · rw [(hsupp (j 0) h0).1, (hsupp (j 0) h0).2]; ring
    · rw [(hsupp (j 1) h1).1, (hsupp (j 1) h1).2]; ring
  have hcut := cut_nonneg_and_V1_zero_of_isSuppS hΨ hD hSupp
  have hip_eq : ip (pktProd4 F) (Qop (pktProd4 F)) = ip (mkPkt4 Ψ D) (Qop (mkPkt4 Ψ D)) := by
    rw [hQ_eq, ip_Qop_Fop, hFop_eq]
  rw [hip_eq]
  refine ⟨hcut.1, fun hzero hnz hindep => ?_⟩
  have hV1 : V1of Ψ D = 0 := hcut.2 hzero
  have hu0' : v' 3 0 0 ≠ 0 := hu0 (hnz 3 0)
  have hw1' : v' 3 1 1 ≠ 0 := hw1 (hnz 3 0) hindep
  have hD01 : D ![0, 1] = v' 3 0 0 * v' 3 1 1 := by
    unfold D F' symProd2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v', hu1, mul_zero, add_zero]
  have hD01_ne : star (D ![0, 1]) ≠ 0 := by
    rw [hD01, star_mul']
    exact mul_ne_zero (star_ne_zero.mpr hu0') (star_ne_zero.mpr hw1')
  have hA3_0 : ∀ rest : Fin 5 → Fin 8, A3of Ψ (Fin.cons 0 rest) = 0 := fun rest => by
    let idx : Fin 6 → Fin 8 := fun k => if hk : k.val < 5 then rest ⟨k.val, hk⟩ else 1
    have hv := congrFun hV1 idx
    unfold V1of c1 at hv
    have hrest : (fun r : Fin 5 => idx r.castSucc) = rest := by
      funext r; simp [idx, r.isLt]
    have hlast : idx (Fin.last 5) = 1 := by simp [idx, Fin.last]
    rw [hrest, hlast] at hv
    have hsingle : ∑ a : Fin 8, A3of Ψ (Fin.cons a rest) * star (D ![a, 1]) =
        A3of Ψ (Fin.cons 0 rest) * star (D ![0, 1]) := by
      rw [Finset.sum_eq_single (0 : Fin 8)]
      · intro a _ ha0
        by_cases ha1 : a = 1
        · subst ha1
          have hD11 : D ![1, 1] = 0 := by
            unfold D F' symProd2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v', hu1, zero_mul, mul_zero, add_zero]
          rw [hD11, star_zero, mul_zero]
        · have ha2 : 2 ≤ a.val := by
            have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            have : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
            omega
          rw [hSupp.apply_pair (Or.inl ha2), star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsingle] at hv
    exact (mul_eq_zero.mp hv).resolve_right hD01_ne
  have hA3_1 : ∀ rest : Fin 5 → Fin 8, A3of Ψ (Fin.cons 1 rest) = 0 := fun rest => by
    let idx : Fin 6 → Fin 8 := fun k => if hk : k.val < 5 then rest ⟨k.val, hk⟩ else 0
    have hv := congrFun hV1 idx
    unfold V1of c1 at hv
    have hrest : (fun r : Fin 5 => idx r.castSucc) = rest := by
      funext r; simp [idx, r.isLt]
    have hlast : idx (Fin.last 5) = 0 := by simp [idx, Fin.last]
    rw [hrest, hlast] at hv
    have hsingle : ∑ a : Fin 8, A3of Ψ (Fin.cons a rest) * star (D ![a, 0]) =
        A3of Ψ (Fin.cons 1 rest) * star (D ![1, 0]) := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · intro a _ ha1
        by_cases ha0 : a = 0
        · subst ha0; rw [hA3_0 rest, zero_mul]
        · have ha2 : 2 ≤ a.val := by
            have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            have : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
            omega
          rw [hSupp.apply_pair (Or.inl ha2), star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    rw [hsingle] at hv
    have hD10 : D ![1, 0] = D ![0, 1] := by
      rw [← hD (Equiv.swap 0 1) ![0, 1]]
      refine congrArg D ?_
      funext r; fin_cases r <;> rfl
    rw [hD10] at hv
    exact (mul_eq_zero.mp hv).resolve_right hD01_ne
  let x : Fin 6 → Vec := fun k => v' ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
  have hA3_eq : A3of Ψ = (8 : ℂ) • symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) :=
    A3of_eq_eight_symP v'
  have hx_nz : ∀ r : Fin 6, x r ≠ 0 := fun r h0 => by
    have hnorm : vecNormSq (v ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩) = 0 := by
      have := hipU (v ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩)
        (v ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩)
      rw [vecIP_self, vecIP_self] at this
      have h0' : vecNormSq (v' ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩) = 0 := by
        change vecNormSq (x r) = 0; rw [h0]; simp [vecNormSq]
      rw [h0'] at this; exact_mod_cast this.symm
    exact hnz _ _ ((vecNormSq_eq_zero _).mp hnorm)
  have hsym0 : ∀ rest : Fin 5 → Fin 8,
      symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) (Fin.cons 0 rest) = 0 := fun rest => by
    have h := hA3_0 rest
    rw [hA3_eq, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hsym1 : ∀ rest : Fin 5 → Fin 8,
      symP (fun idx : Fin 6 → Fin 8 => ∏ r : Fin 6, x r (idx r)) (Fin.cons 1 rest) = 0 := fun rest => by
    have h := hA3_1 rest
    rw [hA3_eq, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hx0 := coord_zero_of_symP_prod_zero x hx_nz 0 hsym0
  have hx1 := coord_zero_of_symP_prod_zero x hx_nz 1 hsym1
  intro p hp r s
  rw [← hipU]
  unfold vecIP
  refine Finset.sum_eq_zero fun k _ => ?_
  have hp3 : p.val < 3 := by
    have := p.isLt; have : p.val ≠ 3 := fun h => hp (Fin.ext h); omega
  let idx6 : Fin 6 := ⟨p.val * 2 + s.val, by have := s.isLt; omega⟩
  have hv'_eq : U *ᵥ v p s = x idx6 := by
    dsimp only [x, idx6, v']
    have h1 : (⟨(p.val * 2 + s.val) / 2, by have := s.isLt; omega⟩ : Fin 4) = p :=
      Fin.ext (by dsimp only; have := s.isLt; omega)
    have h2 : (⟨(p.val * 2 + s.val) % 2, by omega⟩ : Fin 2) = s :=
      Fin.ext (by dsimp only; have := s.isLt; omega)
    rw [h1, h2]
  by_cases hk0 : k = 0
  · subst hk0; rw [hv'_eq, hx0 idx6, star_zero, mul_zero]
  · by_cases hk1 : k = 1
    · subst hk1; rw [hv'_eq, hx1 idx6, star_zero, mul_zero]
    · have hk2 : 2 ≤ k.val := by
        have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        omega
      fin_cases r
      · change (U *ᵥ v 3 0) k * _ = 0; rw [(hsupp k hk2).1, zero_mul]
      · change (U *ᵥ v 3 1) k * _ = 0; rw [(hsupp k hk2).2, zero_mul]

private lemma marcus42_of_blockDiag (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (hbd : ∀ i j : Fin 4, i ≠ j → block A i j = 0) :
    Matrix.permanent A = Matrix.permanent (blockPermanentMatrix A) := by
  have hdiag : ∀ i j : Fin 4, i ≠ j → ∀ r s : Fin 2, A (i, r) (j, s) = 0 := fun i j hij r s =>
    congrFun (congrFun (hbd i j hij) r) s
  have hG_bd : ∀ i j : Fin 4, i ≠ j → blockPermanentMatrix A i j = 0 := fun i j hij => by
    unfold blockPermanentMatrix Matrix.permanent
    exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
      (hdiag i j hij (σ 0) 0)
  have hperG : Matrix.permanent (blockPermanentMatrix A) =
      ∏ i : Fin 4, Matrix.permanent (block A i i) := by
    unfold Matrix.permanent
    rw [Finset.sum_eq_single (1 : Perm (Fin 4))]
    · rfl
    · intro σ _ hne
      have hex : ∃ i : Fin 4, σ i ≠ i := by
        by_contra h; push Not at h; exact hne (Equiv.ext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hG_bd (σ i) i hi)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hperG]
  unfold Matrix.permanent
  have hfilt : ∑ σ : Perm (Fin 4 × Fin 2), ∏ p : Fin 4 × Fin 2, A (σ p) p =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4 × Fin 2) => ∀ p : Fin 4 × Fin 2, (σ p).1 = p.1),
        ∏ p : Fin 4 × Fin 2, A (σ p) p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Perm (Fin 4 × Fin 2) => ∀ p : Fin 4 × Fin 2, (σ p).1 = p.1)]
    have hz : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4 × Fin 2) => ¬ ∀ p, (σ p).1 = p.1),
        ∏ p : Fin 4 × Fin 2, A (σ p) p = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hnot := (Finset.mem_filter.mp hσ).2; push Not at hnot
      obtain ⟨p, hp⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ p) (hdiag (σ p).1 p.1 hp (σ p).2 p.2)
    rw [hz, add_zero]
  rw [hfilt, Fintype.prod_sum]
  refine (Finset.sum_bij (fun τ _ =>
    { toFun := fun ⟨i, r⟩ => (i, τ i r),
      invFun := fun ⟨i, r⟩ => (i, (τ i).symm r),
      left_inv := fun ⟨i, r⟩ => by simp,
      right_inv := fun ⟨i, r⟩ => by simp }) ?_ ?_ ?_ ?_).symm
  · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  · intro τ₁ _ τ₂ _ h; funext i; ext r
    exact congrArg (fun σ : Perm (Fin 4 × Fin 2) => (σ (i, r)).2.val) h
  · intro σ hσ
    have hfst := (Finset.mem_filter.mp hσ).2
    let τ : Fin 4 → Perm (Fin 2) := fun i =>
      { toFun := fun r => (σ (i, r)).2,
        invFun := fun r => (σ.symm (i, r)).2,
        left_inv := fun r => by
          dsimp only
          have : (σ (i, r)).1 = i := hfst (i, r)
          have hpair : σ (i, r) = (i, (σ (i, r)).2) := Prod.ext this rfl
          rw [← hpair, σ.symm_apply_apply],
        right_inv := fun r => by
          dsimp only
          have h1 : (σ (σ.symm (i, r))).1 = (σ.symm (i, r)).1 := hfst _
          rw [σ.apply_symm_apply] at h1
          have hpair : σ.symm (i, r) = (i, (σ.symm (i, r)).2) := Prod.ext h1.symm rfl
          rw [← hpair, σ.apply_symm_apply] }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext ⟨i, r⟩ <;> simp [τ, hfst (i, r)]
  · intro τ _
    rw [Fintype.prod_prod_type]
    rfl

private lemma marcus42 (A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) (hA : IsHermitianPSD A) :
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin 4, IsHermitianPD (block A i i)) →
      ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
        ∀ i j : Fin 4, i ≠ j → block A i j = 0)) := by
  obtain ⟨v, hv⟩ := exists_gram_of_psd A hA
  let F : Fin 4 → Tensor 2 := fun p => symProd2 (v p 0) (v p 1)
  have hX4 : ip (pktProd4 F) (X4 (pktProd4 F)) =
      16 * (Matrix.permanent A - Matrix.permanent (blockPermanentMatrix A)) :=
    ip_X4_pktProd4 A v hv
  rw [← avg4_Qop] at hX4
  have hre : 16 * ((Matrix.permanent A).re - (Matrix.permanent (blockPermanentMatrix A)).re) =
      (24 : ℝ)⁻¹ * ∑ π : Perm (Fin 4),
        (ip (pktAct π (pktProd4 F)) (Qop (pktAct π (pktProd4 F)))).re := by
    have h := congrArg Complex.re hX4
    unfold avg4 at h
    have h24 : ((24 : ℂ)⁻¹) = (((24 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h24, Complex.re_ofReal_mul, Complex.re_sum] at h
    have h16 : (16 * (Matrix.permanent A - Matrix.permanent (blockPermanentMatrix A))).re =
        16 * ((Matrix.permanent A).re - (Matrix.permanent (blockPermanentMatrix A)).re) := by
      simp [Complex.mul_re]
    rw [h16] at h
    exact h.symm
  have hterm_nn : ∀ π : Perm (Fin 4),
      0 ≤ (ip (pktAct π (pktProd4 F)) (Qop (pktAct π (pktProd4 F)))).re := fun π => by
    rw [pktAct_pktProd4]
    exact (ip_Qop_pktProd4_nonneg_and_orth (fun p => v (π.symm p))).1
  have hsum_nn : 0 ≤ ∑ π : Perm (Fin 4),
      (ip (pktAct π (pktProd4 F)) (Qop (pktAct π (pktProd4 F)))).re :=
    Finset.sum_nonneg fun π _ => hterm_nn π
  refine ⟨by linarith, fun hPD => ⟨fun heq => ?_, fun hbd => congrArg Complex.re (marcus42_of_blockDiag A hbd)⟩⟩
  have hsum0 : ∑ π : Perm (Fin 4),
      (ip (pktAct π (pktProd4 F)) (Qop (pktAct π (pktProd4 F)))).re = 0 := by
    linarith
  have hterm0 : ∀ π : Perm (Fin 4),
      (ip (pktAct π (pktProd4 F)) (Qop (pktAct π (pktProd4 F)))).re = 0 := fun π =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun π' _ => hterm_nn π')).mp hsum0 π (Finset.mem_univ π)
  have hv_nz : ∀ p : Fin 4, ∀ r : Fin 2, v p r ≠ 0 := fun p r h0 => by
    have hpos := (hPD p).2 (fun x => if x = r then 1 else 0) (fun h => by
      have := congrFun h r; simp at this)
    simp only [block] at hpos
    have hsum : (∑ a : Fin 2, star (if a = r then (1 : ℂ) else 0) *
        ∑ b : Fin 2, A (p, a) (p, b) * (if b = r then 1 else 0)).re = (A (p, r) (p, r)).re := by
      simp
    rw [hsum, ← hv, vecIP_self, Complex.ofReal_re, h0] at hpos
    simp [vecNormSq] at hpos
  have hv_indep : ∀ p : Fin 4, ∀ c : ℂ, v p 1 ≠ c • v p 0 := fun p c hdep => by
    let y : Fin 2 → ℂ := ![-star c, 1]
    have hy_ne : y ≠ 0 := fun h => by
      have := congrFun h 1; simp [y] at this
    have hpos := (hPD p).2 y hy_ne
    have hq : ∑ a : Fin 2, star (y a) * ∑ b : Fin 2, block A p p a b * y b =
        vecIP (v p 1 - c • v p 0) (v p 1 - c • v p 0) := by
      have hvec_sub_right : ∀ a b d : Vec, vecIP a (b - d) = vecIP a b - vecIP a d := fun a b d => by
        simp only [vecIP, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]
      simp only [Fin.sum_univ_two, block, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star, star_one, one_mul, mul_one, ← hv]
      rw [vecIP_sub_left, hvec_sub_right, hvec_sub_right, vecIP_smul_left, vecIP_smul_left,
        vecIP_smul_right, vecIP_smul_right]
      ring
    rw [hq, hdep, sub_self] at hpos
    simp [vecIP] at hpos
  intro i j hij
  let π : Perm (Fin 4) := Equiv.swap i 3
  have hπ3 : π 3 = i := Equiv.swap_apply_right i 3
  have hπj : π.symm j ≠ 3 := by
    intro h
    have : j = π 3 := (Equiv.symm_apply_eq π).mp h
    rw [hπ3] at this
    exact hij this.symm
  have horth := (ip_Qop_pktProd4_nonneg_and_orth (fun p => v (π p))).2
    (by
      have hFπ : (fun p => symProd2 (v (π p) 0) (v (π p) 1)) = F ∘ ⇑π.symm.symm := rfl
      rw [hFπ, ← pktAct_pktProd4]
      exact hterm0 π.symm)
    (fun p r => hv_nz (π p) r)
    (fun c => hv_indep (π 3) c)
    (π.symm j) hπj
  funext r s
  change A (i, r) (j, s) = 0
  rw [← hv, ← hπ3, show j = π (π.symm j) from (π.apply_symm_apply j).symm]
  exact horth r s

end OMA.Minc42

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1.H1 :=
  fun A hA => OMA.Minc42.marcus42 A hA
