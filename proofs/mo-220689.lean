import OMAStatements.S_mo_220689
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_220689

abbrev Vars := Fin 3 ⊕ Fin 3
abbrev S := MvPolynomial Vars ℂ

noncomputable def xVar (i : Fin 3) : S := MvPolynomial.X (Sum.inl i)
noncomputable def yVar (i : Fin 3) : S := MvPolynomial.X (Sum.inr i)

noncomputable def Lpoly : S :=
  xVar 0 * yVar 0 + xVar 1 * yVar 1 + xVar 2 * yVar 2

def xdeg (m : Vars →₀ ℕ) : ℕ :=
  m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2)

def ydeg (m : Vars →₀ ℕ) : ℕ :=
  m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2)

def IsBiHom (a b : ℕ) (f : S) : Prop :=
  ∀ m ∈ f.support, xdeg m = a ∧ ydeg m = b

namespace Alg

open MvPolynomial Ideal Submodule

lemma xdeg_add (m n : Vars →₀ ℕ) : xdeg (m + n) = xdeg m + xdeg n := by
  simp only [xdeg, Finsupp.add_apply]; omega

lemma ydeg_add (m n : Vars →₀ ℕ) : ydeg (m + n) = ydeg m + ydeg n := by
  simp only [ydeg, Finsupp.add_apply]; omega

lemma xdeg_zero : xdeg 0 = 0 := by simp [xdeg]
lemma ydeg_zero : ydeg 0 = 0 := by simp [ydeg]


noncomputable def bihomPart (a b : ℕ) (f : S) : S :=
  ∑ m ∈ f.support.filter (fun m => xdeg m = a ∧ ydeg m = b),
    MvPolynomial.monomial m (f.coeff m)

lemma coeff_bihomPart (a b : ℕ) (f : S) (m : Vars →₀ ℕ) :
    (bihomPart a b f).coeff m = if xdeg m = a ∧ ydeg m = b then f.coeff m else 0 := by
  classical
  unfold bihomPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : xdeg m = a ∧ ydeg m = b
  · rw [if_pos h]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; exact if_neg hkm
      · intro hnm; exact absurd (Finset.mem_filter.mpr ⟨hm, h⟩) hnm
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro k hk
        have hkm : k ≠ m := fun h' => hm (h' ▸ (Finset.mem_filter.mp hk).1)
        exact if_neg hkm
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact if_neg (fun hkm : k = m => h (hkm ▸ hk'))

lemma isBiHom_bihomPart (a b : ℕ) (f : S) : IsBiHom a b (bihomPart a b f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_bihomPart] at hm
  by_contra h
  rw [if_neg h] at hm
  exact hm rfl

lemma isBiHom_iff_bihomPart (a b : ℕ) (f : S) : IsBiHom a b f ↔ bihomPart a b f = f := by
  constructor
  · intro h
    ext m
    rw [coeff_bihomPart]
    split_ifs with hdeg
    · rfl
    · symm
      rw [← MvPolynomial.notMem_support_iff]
      intro hm
      exact hdeg (h m hm)
  · intro h
    rw [← h]
    exact isBiHom_bihomPart a b f

lemma isBiHom_zero (a b : ℕ) : IsBiHom a b 0 := by
  intro m hm; simp at hm

lemma isBiHom_add {a b : ℕ} {f g : S} (hf : IsBiHom a b f) (hg : IsBiHom a b g) :
    IsBiHom a b (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma isBiHom_smul {a b : ℕ} (c : ℂ) {f : S} (hf : IsBiHom a b f) :
    IsBiHom a b (c • f) := by
  intro m hm
  exact hf m (MvPolynomial.support_smul hm)

lemma isBiHom_mul {a1 b1 a2 b2 : ℕ} {f g : S} (hf : IsBiHom a1 b1 f) (hg : IsBiHom a2 b2 g) :
    IsBiHom (a1 + a2) (b1 + b2) (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1 := hf m1 hm1
  have h2 := hg m2 hm2
  exact ⟨by rw [xdeg_add, h1.1, h2.1], by rw [ydeg_add, h1.2, h2.2]⟩

lemma isBiHom_xVar (i : Fin 3) : IsBiHom 1 0 (xVar i) := by
  intro m hm
  have h : m = Finsupp.single (Sum.inl i) 1 := by
    simpa [xVar, MvPolynomial.support_X] using hm
  subst h
  fin_cases i <;> simp [xdeg, ydeg]

lemma isBiHom_yVar (i : Fin 3) : IsBiHom 0 1 (yVar i) := by
  intro m hm
  have h : m = Finsupp.single (Sum.inr i) 1 := by
    simpa [yVar, MvPolynomial.support_X] using hm
  subst h
  fin_cases i <;> simp [xdeg, ydeg]

lemma isBiHom_Lpoly : IsBiHom 1 1 Lpoly := by
  unfold Lpoly
  refine isBiHom_add (isBiHom_add ?_ ?_) ?_
  · exact isBiHom_mul (isBiHom_xVar 0) (isBiHom_yVar 0)
  · exact isBiHom_mul (isBiHom_xVar 1) (isBiHom_yVar 1)
  · exact isBiHom_mul (isBiHom_xVar 2) (isBiHom_yVar 2)

lemma sum_bihomPart (f : S) :
    ∑ d ∈ f.support.image (fun m => (xdeg m, ydeg m)), bihomPart d.1 d.2 f = f := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_bihomPart]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single (xdeg m, ydeg m)]
    · simp
    · intro d _ hd
      rw [if_neg]
      intro ⟨h1, h2⟩
      exact hd (Prod.ext h1.symm h2.symm)
    · intro hnm
      exact absurd (Finset.mem_image.mpr ⟨m, hm, rfl⟩) hnm
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hm).symm
    · intro d _
      split_ifs
      · exact MvPolynomial.notMem_support_iff.mp hm
      · rfl

lemma bihomPart_add (a b : ℕ) (f g : S) :
    bihomPart a b (f + g) = bihomPart a b f + bihomPart a b g := by
  ext m
  simp only [MvPolynomial.coeff_add, coeff_bihomPart]
  split_ifs <;> ring

lemma bihomPart_sum {ι : Type*} (s : Finset ι) (a b : ℕ) (h : ι → S) :
    bihomPart a b (∑ i ∈ s, h i) = ∑ i ∈ s, bihomPart a b (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; simp [coeff_bihomPart]
  | insert d s hd ih => rw [Finset.sum_insert hd, bihomPart_add, ih, Finset.sum_insert hd]

lemma bihomPart_mul_isBiHom {a b p q : ℕ} {g : S} (hg : IsBiHom p q g) (f : S) :
    bihomPart (a + p) (b + q) (f * g) = bihomPart a b f * g := by
  have hf := sum_bihomPart f
  conv_lhs => rw [← hf, Finset.sum_mul, bihomPart_sum]
  by_cases hmem : (a, b) ∈ f.support.image (fun m => (xdeg m, ydeg m))
  · rw [Finset.sum_eq_single (a, b)]
    · exact (isBiHom_iff_bihomPart _ _ _).mp (isBiHom_mul (isBiHom_bihomPart a b f) hg)
    · intro d _ hd
      ext m
      rw [coeff_bihomPart, MvPolynomial.coeff_zero]
      split_ifs with hdeg
      · rw [← MvPolynomial.notMem_support_iff]
        intro hm
        have h' := isBiHom_mul (isBiHom_bihomPart d.1 d.2 f) hg m hm
        exact hd (Prod.ext (by omega) (by omega))
      · rfl
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have h0 : bihomPart a b f = 0 := by
        ext m
        rw [coeff_bihomPart, MvPolynomial.coeff_zero]
        split_ifs with hdeg
        · rw [← MvPolynomial.notMem_support_iff]
          intro hm
          exact hmem (Finset.mem_image.mpr ⟨m, hm, Prod.ext hdeg.1 hdeg.2⟩)
        · rfl
      rw [h0, zero_mul]
    · intro d hd
      have hne : d ≠ (a, b) := fun h => hmem (h ▸ hd)
      ext m
      rw [coeff_bihomPart, MvPolynomial.coeff_zero]
      split_ifs with hdeg
      · rw [← MvPolynomial.notMem_support_iff]
        intro hm
        have h' := isBiHom_mul (isBiHom_bihomPart d.1 d.2 f) hg m hm
        exact hne (Prod.ext (by omega) (by omega))
      · rfl

lemma bihomPart_mul_isBiHom_lt {a b p q : ℕ} {g : S} (hg : IsBiHom p q g)
    (hlt : ¬ (p ≤ a ∧ q ≤ b)) (f : S) :
    bihomPart a b (f * g) = 0 := by
  ext m
  rw [coeff_bihomPart, MvPolynomial.coeff_zero]
  split_ifs with hdeg
  · rw [← MvPolynomial.notMem_support_iff]
    intro hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m1, _, m2, hm2, rfl⟩
    have h2 := hg m2 hm2
    rw [xdeg_add, ydeg_add] at hdeg
    exact hlt ⟨by omega, by omega⟩
  · rfl

def S_deg (a b : ℕ) : Submodule ℂ S where
  carrier := { f : S | IsBiHom a b f }
  add_mem' hf hg := isBiHom_add hf hg
  zero_mem' := isBiHom_zero a b
  smul_mem' c _ hf := isBiHom_smul c hf

noncomputable def monSet (a b : ℕ) : Finset (Vars →₀ ℕ) :=
  ((Finset.range (a + 1) ×ˢ Finset.range (a + 1)).filter (fun p => p.1 + p.2 ≤ a) ×ˢ
   (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 ≤ b)).image
    (fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ =>
      Finsupp.single (Sum.inl 0) i + Finsupp.single (Sum.inl 1) j +
      Finsupp.single (Sum.inl 2) (a - i - j) +
      Finsupp.single (Sum.inr 0) k + Finsupp.single (Sum.inr 1) l +
      Finsupp.single (Sum.inr 2) (b - k - l))

lemma mem_monSet_iff (a b : ℕ) (m : Vars →₀ ℕ) :
    m ∈ monSet a b ↔ xdeg m = a ∧ ydeg m = b := by
  unfold monSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, hmem, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨⟨_, _⟩, hij⟩, ⟨⟨_, _⟩, hkl⟩⟩
    constructor <;> simp [xdeg, ydeg] <;> omega
  · rintro ⟨hx, hy⟩
    refine ⟨⟨⟨m (Sum.inl 0), m (Sum.inl 1)⟩, ⟨m (Sum.inr 0), m (Sum.inr 1)⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      unfold xdeg at hx; unfold ydeg at hy
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    · ext v
      rcases v with i | j
      · fin_cases i <;> simp [xdeg, ydeg] at hx hy ⊢ <;> omega
      · fin_cases j <;> simp [xdeg, ydeg] at hx hy ⊢ <;> omega

lemma card_tri (n : ℕ) :
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)).card =
      (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit :
        (Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun p => p.1 + p.2 ≤ n + 1) =
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n) ∪
        (Finset.range (n + 2)).image (fun i => (i, n + 1 - i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases h : i + j ≤ n
        · left; exact ⟨⟨by omega, by omega⟩, h⟩
        · right; exact ⟨i, hi, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨hk, by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n))
        ((Finset.range (n + 2)).image (fun i => (i, n + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨k, hk, rfl, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih]
    have himg : ((Finset.range (n + 2)).image (fun i => (i, n + 1 - i))).card = n + 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact congrArg Prod.fst hab
    rw [himg]
    have hmul : 2 * ((n + 1) * (n + 2) / 2 + (n + 2)) = 2 * ((n + 1 + 1) * (n + 1 + 2) / 2) := by
      have h1 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
      have h2 : 2 * ((n + 1 + 1) * (n + 1 + 2) / 2) = (n + 1 + 1) * (n + 1 + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1 + 1)).two_dvd
      linarith
    omega

lemma card_monSet (a b : ℕ) :
    (monSet a b).card = ((a + 1) * (a + 2) / 2) * ((b + 1) * (b + 2) / 2) := by
  unfold monSet
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, card_tri, card_tri]
  · intro p1 _ p2 _ heq
    rcases p1 with ⟨⟨i1, j1⟩, ⟨k1, l1⟩⟩
    rcases p2 with ⟨⟨i2, j2⟩, ⟨k2, l2⟩⟩
    have h1 := congrArg (fun f => f (Sum.inl 0)) heq
    have h2 := congrArg (fun f => f (Sum.inl 1)) heq
    have h3 := congrArg (fun f => f (Sum.inr 0)) heq
    have h4 := congrArg (fun f => f (Sum.inr 1)) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl

noncomputable def S_deg_equiv (a b : ℕ) : S_deg a b ≃ₗ[ℂ] (monSet a b → ℂ) where
  toFun f m := f.1.coeff m.1
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp
  invFun v := ⟨∑ m ∈ monSet a b, MvPolynomial.monomial m (if h : m ∈ monSet a b then v ⟨m, h⟩ else 0), by
    intro m hm
    have := MvPolynomial.support_sum hm
    rcases Finset.mem_biUnion.mp this with ⟨k, hk, hmk⟩
    have hkm : m = k := by
      have := MvPolynomial.support_monomial_subset hmk
      simpa using this
    subst hkm
    exact (mem_monSet_iff a b m).mp hk⟩
  left_inv f := by
    apply Subtype.ext
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ monSet a b
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro k _ hkm; exact if_neg hkm
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · symm
        rw [← MvPolynomial.notMem_support_iff]
        intro hsup
        exact hm ((mem_monSet_iff a b m).mpr (f.2 m hsup))
      · intro k hk
        exact if_neg (fun hkm : k = m => hm (hkm ▸ hk))
  right_inv v := by
    ext ⟨m, hm⟩
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro k _ hkm; exact if_neg hkm
    · intro h; exact absurd hm h

lemma finrank_S_deg (a b : ℕ) :
    Module.finrank ℂ (S_deg a b) = ((a + 1) * (a + 2) / 2) * ((b + 1) * (b + 2) / 2) := by
  rw [(S_deg_equiv a b).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_monSet]

lemma finrank_S_deg_int (a b : ℕ) :
    4 * (Module.finrank ℂ (S_deg a b) : ℤ) =
      ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((b : ℤ) + 1) * ((b : ℤ) + 2) := by
  rw [finrank_S_deg]
  have h1 : 2 * (((a + 1) * (a + 2) / 2 : ℕ) : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self (a + 1)).two_dvd
  have h2 : 2 * (((b + 1) * (b + 2) / 2 : ℕ) : ℤ) = ((b : ℤ) + 1) * ((b : ℤ) + 2) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self (b + 1)).two_dvd
  rw [Nat.cast_mul]
  calc 4 * ((((a + 1) * (a + 2) / 2 : ℕ) : ℤ) * (((b + 1) * (b + 2) / 2 : ℕ) : ℤ))
      = (2 * (((a + 1) * (a + 2) / 2 : ℕ) : ℤ)) * (2 * (((b + 1) * (b + 2) / 2 : ℕ) : ℤ)) := by ring
    _ = (((a : ℤ) + 1) * ((a : ℤ) + 2)) * (((b : ℤ) + 1) * ((b : ℤ) + 2)) := by rw [h1, h2]
    _ = ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((b : ℤ) + 1) * ((b : ℤ) + 2) := by ring

instance instFiniteDimensional_S_deg (a b : ℕ) : FiniteDimensional ℂ (S_deg a b) :=
  (S_deg_equiv a b).symm.finiteDimensional

/-! Bigraded Ideals and Prime Chains -/

def IsBiHomIdeal (I : Ideal S) : Prop :=
  ∀ f ∈ I, ∀ a b, bihomPart a b f ∈ I

def I_deg (I : Ideal S) (a b : ℕ) : Submodule ℂ (S_deg a b) where
  carrier := { f : S_deg a b | f.1 ∈ I }
  add_mem' hf hg := I.add_mem hf hg
  zero_mem' := I.zero_mem
  smul_mem' c f hf := by
    change (c • f.1) ∈ I
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ hf

noncomputable def dimQuot (I : Ideal S) (a b : ℕ) : ℕ :=
  Module.finrank ℂ (S_deg a b) - Module.finrank ℂ (I_deg I a b)

lemma dimQuot_eq_finrank_quot (I : Ideal S) (a b : ℕ) :
    dimQuot I a b = Module.finrank ℂ (S_deg a b ⧸ I_deg I a b) := by
  have h := Submodule.finrank_quotient_add_finrank (I_deg I a b)
  unfold dimQuot
  omega

lemma dimQuot_mono {I J : Ideal S} (hIJ : I ≤ J) (a b : ℕ) :
    dimQuot J a b ≤ dimQuot I a b := by
  have hsub : I_deg I a b ≤ I_deg J a b := fun f hf => hIJ hf
  have hle := Submodule.finrank_mono hsub
  unfold dimQuot
  omega

lemma dimQuot_top (a b : ℕ) : dimQuot ⊤ a b = 0 := by
  have htop : I_deg ⊤ a b = ⊤ := by ext f; simp [I_deg]
  rw [dimQuot, htop, finrank_top, Nat.sub_self]

lemma isBiHomIdeal_span {s : Set S} (hs : ∀ g ∈ s, ∃ a b, IsBiHom a b g) :
    IsBiHomIdeal (Ideal.span s) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    intro a b
    rcases hs g hg with ⟨p, q, hgpq⟩
    by_cases h : p = a ∧ q = b
    · rcases h with ⟨rfl, rfl⟩
      rw [(isBiHom_iff_bihomPart p q g).mp hgpq]
      exact Ideal.subset_span hg
    · have h0 : bihomPart a b g = 0 := by
        ext m
        rw [coeff_bihomPart, MvPolynomial.coeff_zero]
        split_ifs with hdeg
        · rw [← MvPolynomial.notMem_support_iff]
          intro hm
          have := hgpq m hm
          exact h ⟨by omega, by omega⟩
        · rfl
      rw [h0]; exact Ideal.zero_mem _
  | zero =>
    intro a b
    have h0 : bihomPart a b 0 = 0 := by ext m; simp [coeff_bihomPart]
    rw [h0]; exact Ideal.zero_mem _
  | add x y _ _ ihx ihy =>
    intro a b
    rw [bihomPart_add]; exact Ideal.add_mem _ (ihx a b) (ihy a b)
  | smul r x _ ihx =>
    intro a b
    have hr := sum_bihomPart r
    have hx := sum_bihomPart x
    change bihomPart a b (r * x) ∈ Ideal.span s
    rw [← hr, ← hx, Finset.sum_mul, bihomPart_sum]
    apply Ideal.sum_mem
    intro d1 _
    rw [Finset.mul_sum, bihomPart_sum]
    apply Ideal.sum_mem
    intro d2 _
    by_cases h : d1.1 + d2.1 = a ∧ d1.2 + d2.2 = b
    · have hmul : IsBiHom a b (bihomPart d1.1 d1.2 r * bihomPart d2.1 d2.2 x) := by
        rcases h with ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact isBiHom_mul (isBiHom_bihomPart d1.1 d1.2 r) (isBiHom_bihomPart d2.1 d2.2 x)
      rw [(isBiHom_iff_bihomPart a b _).mp hmul]
      exact Ideal.mul_mem_left _ _ (ihx d2.1 d2.2)
    · have h0 : bihomPart a b (bihomPart d1.1 d1.2 r * bihomPart d2.1 d2.2 x) = 0 := by
        ext m
        rw [coeff_bihomPart, MvPolynomial.coeff_zero]
        split_ifs with hdeg
        · rw [← MvPolynomial.notMem_support_iff]
          intro hm
          have h' := isBiHom_mul (isBiHom_bihomPart d1.1 d1.2 r) (isBiHom_bihomPart d2.1 d2.2 x) m hm
          exact h ⟨by omega, by omega⟩
        · rfl
      rw [h0]; exact Ideal.zero_mem _

lemma isBiHomIdeal_sup {I J : Ideal S} (hI : IsBiHomIdeal I) (hJ : IsBiHomIdeal J) :
    IsBiHomIdeal (I ⊔ J) := by
  intro f hf a b
  rcases Submodule.mem_sup.mp hf with ⟨x, hx, y, hy, rfl⟩
  rw [bihomPart_add]
  exact Submodule.add_mem_sup (hI x hx a b) (hJ y hy a b)

lemma mem_colon_span_singleton {I : Ideal S} {g f : S} :
    f ∈ I.colon (Ideal.span {g}) ↔ f * g ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h; simpa [smul_eq_mul] using h g (Ideal.subset_span rfl)
  · intro h p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    change f * (g * q) ∈ I
    rw [← mul_assoc]
    exact I.mul_mem_right q h

lemma isBiHomIdeal_colon_singleton {I : Ideal S} (hI : IsBiHomIdeal I)
    {u v : ℕ} {g : S} (hg : IsBiHom u v g) :
    IsBiHomIdeal (I.colon (Ideal.span {g})) := by
  intro f hf a b
  rw [mem_colon_span_singleton] at hf ⊢
  have h1 := hI (f * g) hf (a + u) (b + v)
  rwa [bihomPart_mul_isBiHom hg f] at h1

lemma isBiHomIdeal_colon_pow {I : Ideal S} (hI : IsBiHomIdeal I)
    {u v : ℕ} {g : S} (hg : IsBiHom u v g) (k : ℕ) :
    IsBiHomIdeal (I.colon (Ideal.span {g ^ k})) := by
  have hgk : IsBiHom (k * u) (k * v) (g ^ k) := by
    induction k with
    | zero =>
      simp only [pow_zero, zero_mul]
      intro m hm
      have h : m = 0 := by simpa [MvPolynomial.support_one] using hm
      subst h; exact ⟨xdeg_zero, ydeg_zero⟩
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact isBiHom_mul ih hg
  exact isBiHomIdeal_colon_singleton hI hgk

lemma dimQuot_step {I : Ideal S} (hI : IsBiHomIdeal I) {u v : ℕ} {g : S} (hg : IsBiHom u v g)
    (a b : ℕ) :
    dimQuot I a b = dimQuot (I ⊔ Ideal.span {g}) a b +
      if u ≤ a ∧ v ≤ b then dimQuot (I.colon (Ideal.span {g})) (a - u) (b - v) else 0 := by
  set J := I ⊔ Ideal.span {g}
  set P := I.colon (Ideal.span {g})
  have hIJ : I_deg I a b ≤ I_deg J a b := fun f hf => Ideal.mem_sup_left hf
  have hle1 : Module.finrank ℂ (I_deg I a b) ≤ Module.finrank ℂ (I_deg J a b) :=
    Submodule.finrank_mono hIJ
  have hle2 : Module.finrank ℂ (I_deg J a b) ≤ Module.finrank ℂ (S_deg a b) :=
    Submodule.finrank_le _
  by_cases huv : u ≤ a ∧ v ≤ b
  · rw [if_pos huv]
    have hau : a - u + u = a := Nat.sub_add_cancel huv.1
    have hbv : b - v + v = b := Nat.sub_add_cancel huv.2
    let ψ : S_deg (a - u) (b - v) →ₗ[ℂ] S_deg a b ⧸ I_deg I a b :=
      { toFun := fun h => Submodule.Quotient.mk ⟨h.1 * g, by
          have := isBiHom_mul h.2 hg
          rwa [hau, hbv] at this⟩
        map_add' := fun h1 h2 => by
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; exact add_mul h1.1 h2.1 g
        map_smul' := fun c h => by
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact smul_mul_assoc c h.1 g }
    have hker : LinearMap.ker ψ = I_deg P (a - u) (b - v) := by
      ext h
      change Submodule.Quotient.mk (p := I_deg I a b) ⟨h.1 * g, _⟩ = 0 ↔ h.1 ∈ P
      rw [Submodule.Quotient.mk_eq_zero]
      change h.1 * g ∈ I ↔ h.1 ∈ P
      exact (mem_colon_span_singleton).symm
    have hrange : LinearMap.range ψ = (I_deg J a b).map (I_deg I a b).mkQ := by
      ext q
      induction q using Submodule.Quotient.induction_on with
      | _ f =>
        simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply, ψ,
          LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.eq]
        constructor
        · rintro ⟨h, hdiff⟩
          refine ⟨f, ?_, by simp⟩
          have hmem : h.1 * g - f.1 ∈ I := hdiff
          have hgmem : h.1 * g ∈ J := Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have hsub : h.1 * g - (h.1 * g - f.1) ∈ J := Ideal.sub_mem J hgmem (Ideal.mem_sup_left hmem)
          change f.1 ∈ J
          simpa using hsub
        · rintro ⟨f', hf', hdiff⟩
          have hfJ : f.1 ∈ J := by
            have h1 : f'.1 - f.1 ∈ I := hdiff
            have h2 := Ideal.sub_mem J hf' (Ideal.mem_sup_left h1)
            simpa using h2
          rcases Submodule.mem_sup.mp hfJ with ⟨r, hr, s, hs, hsum⟩
          rcases Ideal.mem_span_singleton.mp hs with ⟨q0, rfl⟩
          have hfbihom := (isBiHom_iff_bihomPart a b f.1).mp f.2
          have hpart : bihomPart a b (r + g * q0) = f.1 := by rw [hsum, hfbihom]
          rw [bihomPart_add, mul_comm g q0] at hpart
          have hmulpart : bihomPart a b (q0 * g) = bihomPart (a - u) (b - v) q0 * g := by
            have := bihomPart_mul_isBiHom (a := a - u) (b := b - v) hg q0
            rwa [hau, hbv] at this
          rw [hmulpart] at hpart
          refine ⟨⟨bihomPart (a - u) (b - v) q0, isBiHom_bihomPart _ _ q0⟩, ?_⟩
          change bihomPart (a - u) (b - v) q0 * g - f.1 ∈ I
          have : bihomPart (a - u) (b - v) q0 * g - f.1 = -(bihomPart a b r) := by
            linear_combination hpart
          rw [this]
          exact I.neg_mem (hI r hr a b)
    have hfr := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker, hrange] at hfr
    have hmap : Module.finrank ℂ ((I_deg J a b).map (I_deg I a b).mkQ) +
        Module.finrank ℂ (I_deg I a b) = Module.finrank ℂ (I_deg J a b) := by
      have h1 := Submodule.finrank_quotient_add_finrank (I_deg I a b)
      have h2 := Submodule.finrank_quotient_add_finrank (I_deg J a b)
      have h3 := Submodule.finrank_quotient_add_finrank ((I_deg J a b).map (I_deg I a b).mkQ)
      have h4 : Module.finrank ℂ ((S_deg a b ⧸ I_deg I a b) ⧸ (I_deg J a b).map (I_deg I a b).mkQ) =
          Module.finrank ℂ (S_deg a b ⧸ I_deg J a b) :=
        (Submodule.quotientQuotientEquivQuotient (I_deg I a b) (I_deg J a b) hIJ).finrank_eq
      omega
    unfold dimQuot at *
    omega
  · rw [if_neg huv, add_zero]
    have heq : I_deg J a b = I_deg I a b := by
      apply le_antisymm _ hIJ
      intro f hf
      rcases Submodule.mem_sup.mp hf with ⟨r, hr, s, hs, hsum⟩
      rcases Ideal.mem_span_singleton.mp hs with ⟨q0, rfl⟩
      have hfbihom := (isBiHom_iff_bihomPart a b f.1).mp f.2
      have hpart : bihomPart a b (r + g * q0) = f.1 := by rw [hsum, hfbihom]
      rw [bihomPart_add, mul_comm g q0, bihomPart_mul_isBiHom_lt hg huv q0, add_zero] at hpart
      change f.1 ∈ I
      rw [← hpart]
      exact hI r hr a b
    unfold dimQuot
    rw [heq]

/-! Prime Filtration via Inductive PrimeChain -/

inductive PrimeChain : Ideal S → Ideal S → List (Ideal S × ℕ × ℕ) → Prop
  | nil {I : Ideal S} : PrimeChain I I []
  | cons {I J K P : Ideal S} {u v : ℕ} {g : S} {L : List (Ideal S × ℕ × ℕ)}
      (hI : IsBiHomIdeal I) (hg : g ∈ K) (hgb : IsBiHom u v g)
      (hP : P = I.colon (Ideal.span {g})) (hPprime : P.IsPrime)
      (hJ : J = I ⊔ Ideal.span {g}) (hrest : PrimeChain J K L) :
      PrimeChain I K ((P, u, v) :: L)

lemma PrimeChain.dimQuot_eq {I K : Ideal S} {L : List (Ideal S × ℕ × ℕ)}
    (hc : PrimeChain I K L) (a b : ℕ) :
    dimQuot I a b = dimQuot K a b +
      (L.map (fun t => if t.2.1 ≤ a ∧ t.2.2 ≤ b then dimQuot t.1 (a - t.2.1) (b - t.2.2) else 0)).sum := by
  induction hc with
  | nil => simp
  | cons hI hg hgb hP _ hJ _ ih =>
    have hstep := dimQuot_step hI hgb a b
    rw [← hJ, ← hP] at hstep
    simp only [List.map_cons, List.sum_cons]
    omega

lemma PrimeChain.mem_props {I K : Ideal S} {L : List (Ideal S × ℕ × ℕ)}
    (hc : PrimeChain I K L) :
    ∀ t ∈ L, t.1.IsPrime ∧ IsBiHomIdeal t.1 ∧ I.colon K ≤ t.1 ∧ I ≤ t.1 := by
  induction hc with
  | nil => intro t ht; simp at ht
  | @cons I J K P u v g L hI hg hgb hP hPprime hJ _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · refine ⟨hPprime, hP ▸ isBiHomIdeal_colon_singleton hI hgb, ?_, ?_⟩
      · intro x hx
        rw [hP, mem_colon_span_singleton]
        simpa [smul_eq_mul] using Submodule.mem_colon.mp hx g hg
      · intro x hx
        rw [hP, mem_colon_span_singleton]
        exact I.mul_mem_right g hx
    · rcases ih t ht' with ⟨hp, hb, hcol, hle⟩
      have hIJ : I ≤ J := hJ ▸ le_sup_left
      refine ⟨hp, hb, ?_, le_trans hIJ hle⟩
      intro x hx
      apply hcol
      rw [Submodule.mem_colon] at hx ⊢
      intro y hy
      exact hIJ (hx y hy)

lemma PrimeChain.exists_annihilator {I K Q : Ideal S} [Q.IsPrime] {L : List (Ideal S × ℕ × ℕ)}
    (hc : PrimeChain I K L) (havoid : ∀ t ∈ L, ¬ t.1 ≤ Q) :
    ∃ G : S, G ∉ Q ∧ ∀ x ∈ K, G * x ∈ I := by
  induction hc with
  | nil =>
    refine ⟨1, ?_, fun x hx => by simpa using hx⟩
    intro h1
    exact ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  | @cons I J K P u v g L hI hg hgb hP hPprime hJ _ ih =>
    have hhead : ¬ P ≤ Q := havoid _ List.mem_cons_self
    rcases SetLike.not_le_iff_exists.mp hhead with ⟨g1, hg1P, hg1Q⟩
    rcases ih (fun t ht => havoid t (List.mem_cons_of_mem _ ht)) with ⟨G2, hG2Q, hG2⟩
    refine ⟨g1 * G2, fun hmul => (‹Q.IsPrime›.mem_or_mem hmul).elim hg1Q hG2Q, ?_⟩
    intro x hx
    have hmemJ := hG2 x hx
    rw [hJ] at hmemJ
    rcases Submodule.mem_sup.mp hmemJ with ⟨r, hr, s, hs, hsum⟩
    rcases Ideal.mem_span_singleton.mp hs with ⟨q, rfl⟩
    rw [mul_assoc, ← hsum, mul_add]
    apply I.add_mem (I.mul_mem_left g1 hr)
    have hcol : g1 * g ∈ I := mem_colon_span_singleton.mp (hP ▸ hg1P)
    have : g1 * (g * q) = (g1 * g) * q := by ring
    rw [this]
    exact I.mul_mem_right q hcol

lemma lex_fst_le {x y : ℕ ×ₗ ℕ} (h : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma lex_snd_le {x y : ℕ ×ₗ ℕ} (h : x ≤ y) (h1 : (ofLex x).1 = (ofLex y).1) :
    (ofLex x).2 ≤ (ofLex y).2 := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨_, hle⟩
  · exact absurd h1 (ne_of_lt hlt)
  · exact hle

lemma isPrime_of_bihom {P : Ideal S} (hP : IsBiHomIdeal P) (hne : P ≠ ⊤)
    (hmul : ∀ {a1 b1 a2 b2 : ℕ} {f g : S}, IsBiHom a1 b1 f → IsBiHom a2 b2 g →
      f * g ∈ P → f ∈ P ∨ g ∈ P) : P.IsPrime := by
  classical
  refine ⟨hne, ?_⟩
  intro f g hfg
  by_contra h
  push Not at h
  rcases h with ⟨hf, hg⟩
  let sf := (f.support.image (fun m => (xdeg m, ydeg m))).filter (fun d => bihomPart d.1 d.2 f ∉ P)
  let sg := (g.support.image (fun m => (xdeg m, ydeg m))).filter (fun d => bihomPart d.1 d.2 g ∉ P)
  have hsf : sf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf
    rw [← sum_bihomPart f]
    apply Ideal.sum_mem
    intro d hd
    by_contra hnot
    have : d ∈ sf := Finset.mem_filter.mpr ⟨hd, hnot⟩
    rw [hemp] at this; simp at this
  have hsg : sg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hg
    rw [← sum_bihomPart g]
    apply Ideal.sum_mem
    intro d hd
    by_contra hnot
    have : d ∈ sg := Finset.mem_filter.mpr ⟨hd, hnot⟩
    rw [hemp] at this; simp at this
  let df : ℕ ×ₗ ℕ := (sf.image toLex).max' (hsf.image _)
  let dg : ℕ ×ₗ ℕ := (sg.image toLex).max' (hsg.image _)
  have hdf_mem : ofLex df ∈ sf := by
    have := Finset.max'_mem (sf.image toLex) (hsf.image _)
    rcases Finset.mem_image.mp this with ⟨d, hd, hdeq⟩
    simpa [df, ← hdeq] using hd
  have hdg_mem : ofLex dg ∈ sg := by
    have := Finset.max'_mem (sg.image toLex) (hsg.image _)
    rcases Finset.mem_image.mp this with ⟨d, hd, hdeq⟩
    simpa [dg, ← hdeq] using hd
  have hdf_not : bihomPart (ofLex df).1 (ofLex df).2 f ∉ P := (Finset.mem_filter.mp hdf_mem).2
  have hdg_not : bihomPart (ofLex dg).1 (ofLex dg).2 g ∉ P := (Finset.mem_filter.mp hdg_mem).2
  let a0 := (ofLex df).1 + (ofLex dg).1
  let b0 := (ofLex df).2 + (ofLex dg).2
  have hpart_in : bihomPart a0 b0 (f * g) ∈ P := hP (f * g) hfg a0 b0
  have hdecomp : bihomPart a0 b0 (f * g) =
      ∑ d1 ∈ f.support.image (fun m => (xdeg m, ydeg m)),
        ∑ d2 ∈ g.support.image (fun m => (xdeg m, ydeg m)),
          bihomPart a0 b0 (bihomPart d1.1 d1.2 f * bihomPart d2.1 d2.2 g) := by
    conv_lhs => rw [← sum_bihomPart f, ← sum_bihomPart g, Finset.sum_mul, bihomPart_sum]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.mul_sum, bihomPart_sum]
  rw [hdecomp] at hpart_in
  have hother : ∀ d1 ∈ f.support.image (fun m => (xdeg m, ydeg m)),
      ∀ d2 ∈ g.support.image (fun m => (xdeg m, ydeg m)),
      (d1, d2) ≠ (ofLex df, ofLex dg) →
      bihomPart a0 b0 (bihomPart d1.1 d1.2 f * bihomPart d2.1 d2.2 g) ∈ P := by
    intro d1 hd1 d2 hd2 hne
    by_cases hsum : d1.1 + d2.1 = a0 ∧ d1.2 + d2.2 = b0
    · have hmul_bi : IsBiHom a0 b0 (bihomPart d1.1 d1.2 f * bihomPart d2.1 d2.2 g) := by
        rw [← hsum.1, ← hsum.2]
        exact isBiHom_mul (isBiHom_bihomPart d1.1 d1.2 f) (isBiHom_bihomPart d2.1 d2.2 g)
      rw [(isBiHom_iff_bihomPart a0 b0 _).mp hmul_bi]
      by_cases h1 : bihomPart d1.1 d1.2 f ∈ P
      · exact P.mul_mem_right _ h1
      · by_cases h2 : bihomPart d2.1 d2.2 g ∈ P
        · exact P.mul_mem_left _ h2
        · exfalso
          have hle1 : toLex d1 ≤ df :=
            Finset.le_max' (sf.image toLex) (toLex d1) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd1, h1⟩))
          have hle2 : toLex d2 ≤ dg :=
            Finset.le_max' (sg.image toLex) (toLex d2) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd2, h2⟩))
          have h1' : d1.1 ≤ (ofLex df).1 := by simpa using lex_fst_le hle1
          have h2' : d2.1 ≤ (ofLex dg).1 := by simpa using lex_fst_le hle2
          dsimp only [a0, b0] at hsum
          have heq1 : d1.1 = (ofLex df).1 := by omega
          have heq2 : d2.1 = (ofLex dg).1 := by omega
          have h1'' : d1.2 ≤ (ofLex df).2 := by simpa using lex_snd_le hle1 (by simpa using heq1)
          have h2'' : d2.2 ≤ (ofLex dg).2 := by simpa using lex_snd_le hle2 (by simpa using heq2)
          have heq1' : d1.2 = (ofLex df).2 := by omega
          have heq2' : d2.2 = (ofLex dg).2 := by omega
          exact hne (Prod.ext (Prod.ext heq1 heq1') (Prod.ext heq2 heq2'))
    · have h0 : bihomPart a0 b0 (bihomPart d1.1 d1.2 f * bihomPart d2.1 d2.2 g) = 0 := by
        ext m
        rw [coeff_bihomPart, MvPolynomial.coeff_zero]
        split_ifs with hdeg
        · rw [← MvPolynomial.notMem_support_iff]
          intro hm
          have h' := isBiHom_mul (isBiHom_bihomPart d1.1 d1.2 f) (isBiHom_bihomPart d2.1 d2.2 g) m hm
          exact hsum ⟨by omega, by omega⟩
        · rfl
      rw [h0]; exact P.zero_mem
  have hprod_in : bihomPart (ofLex df).1 (ofLex df).2 f * bihomPart (ofLex dg).1 (ofLex dg).2 g ∈ P := by
    have hbi : IsBiHom a0 b0
        (bihomPart (ofLex df).1 (ofLex df).2 f * bihomPart (ofLex dg).1 (ofLex dg).2 g) :=
      isBiHom_mul (isBiHom_bihomPart _ _ f) (isBiHom_bihomPart _ _ g)
    rw [← (isBiHom_iff_bihomPart a0 b0 _).mp hbi]
    have hsf1 : ofLex df ∈ f.support.image (fun m => (xdeg m, ydeg m)) :=
      (Finset.mem_filter.mp hdf_mem).1
    have hsg1 : ofLex dg ∈ g.support.image (fun m => (xdeg m, ydeg m)) :=
      (Finset.mem_filter.mp hdg_mem).1
    have hsub : (∑ d1 ∈ f.support.image (fun m => (xdeg m, ydeg m)),
        ∑ d2 ∈ g.support.image (fun m => (xdeg m, ydeg m)),
          bihomPart a0 b0 (bihomPart d1.1 d1.2 f * bihomPart d2.1 d2.2 g)) -
        bihomPart a0 b0 (bihomPart (ofLex df).1 (ofLex df).2 f * bihomPart (ofLex dg).1 (ofLex dg).2 g) ∈ P := by
      rw [← Finset.sum_product']
      have hmem_prod : (ofLex df, ofLex dg) ∈
          (f.support.image (fun m => (xdeg m, ydeg m))) ×ˢ
          (g.support.image (fun m => (xdeg m, ydeg m))) :=
        Finset.mem_product.mpr ⟨hsf1, hsg1⟩
      rw [← Finset.sum_erase_add _ _ hmem_prod, add_sub_cancel_right]
      apply Ideal.sum_mem
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hne, hmem⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hd2⟩
      exact hother p.1 hd1 p.2 hd2 hne
    have hres := P.sub_mem hpart_in hsub
    simpa using hres
  exact (hmul (isBiHom_bihomPart _ _ f) (isBiHom_bihomPart _ _ g) hprod_in).elim hdf_not hdg_not

lemma exists_primeChain {I K : Ideal S} (hI : IsBiHomIdeal I) (hK : IsBiHomIdeal K) (hIK : I ≤ K) :
    ∃ L, PrimeChain I K L := by
  have hwf : WellFounded (fun (J1 J2 : Ideal S) => J2 < J1) :=
    IsNoetherian.wf (R := S) (M := S) inferInstance
  refine hwf.induction (C := fun I => IsBiHomIdeal I → I ≤ K → ∃ L, PrimeChain I K L) I ?_ hI hIK
  intro I ih hI hIK
  by_cases heq : I = K
  · subst heq; exact ⟨[], PrimeChain.nil⟩
  · let C : Set (Ideal S) :=
      { P | ∃ u v g, g ∈ K ∧ g ∉ I ∧ IsBiHom u v g ∧ P = I.colon (Ideal.span {g}) }
    have hCne : C.Nonempty := by
      have hnotle : ¬ K ≤ I := fun h => heq (le_antisymm hIK h)
      rcases SetLike.not_le_iff_exists.mp hnotle with ⟨f, hfK, hfI⟩
      have hex : ∃ d ∈ f.support.image (fun m => (xdeg m, ydeg m)), bihomPart d.1 d.2 f ∉ I := by
        by_contra hall
        push Not at hall
        apply hfI
        rw [← sum_bihomPart f]
        exact Ideal.sum_mem _ hall
      rcases hex with ⟨⟨u, v⟩, _, hnot⟩
      exact ⟨I.colon (Ideal.span {bihomPart u v f}), u, v, bihomPart u v f,
        hK f hfK u v, hnot, isBiHom_bihomPart u v f, rfl⟩
    rcases set_has_maximal_iff_noetherian.mpr inferInstance C hCne with ⟨P, ⟨u, v, g, hgK, hgI, hgb, rfl⟩, hmax⟩
    have hPbi : IsBiHomIdeal (I.colon (Ideal.span {g})) := isBiHomIdeal_colon_singleton hI hgb
    have hPprime : (I.colon (Ideal.span {g})).IsPrime := by
      apply isPrime_of_bihom hPbi
      · intro htop
        have h1 : (1 : S) ∈ I.colon (Ideal.span {g}) := htop ▸ Submodule.mem_top
        rw [mem_colon_span_singleton, one_mul] at h1
        exact hgI h1
      · intro a1 b1 a2 b2 f1 f2 hf1 hf2 hprod
        by_cases hf2P : f2 ∈ I.colon (Ideal.span {g})
        · exact Or.inr hf2P
        · left
          have hf2g_not : f2 * g ∉ I := by
            intro hmem; exact hf2P (mem_colon_span_singleton.mpr hmem)
          have hle : I.colon (Ideal.span {g}) ≤ I.colon (Ideal.span {f2 * g}) := by
            intro r hr
            rw [mem_colon_span_singleton] at hr ⊢
            have : r * (f2 * g) = f2 * (r * g) := by ring
            rw [this]
            exact I.mul_mem_left f2 hr
          have hmemC : I.colon (Ideal.span {f2 * g}) ∈ C :=
            ⟨a2 + u, b2 + v, f2 * g, K.mul_mem_left f2 hgK, hf2g_not, isBiHom_mul hf2 hgb, rfl⟩
          have heqP : I.colon (Ideal.span {g}) = I.colon (Ideal.span {f2 * g}) := by
            by_contra hne
            exact hmax _ hmemC (lt_of_le_of_ne hle hne)
          rw [heqP, mem_colon_span_singleton]
          have : f1 * (f2 * g) = (f1 * f2) * g := by ring
          rw [this]
          exact mem_colon_span_singleton.mp hprod
    let J := I ⊔ Ideal.span {g}
    have hIJ_lt : I < J := lt_of_le_of_ne le_sup_left (fun h => hgI (h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hJbi : IsBiHomIdeal J := isBiHomIdeal_sup hI (isBiHomIdeal_span (by rintro _ rfl; exact ⟨u, v, hgb⟩))
    have hJK : J ≤ K := sup_le hIK (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgK))
    rcases ih J hIJ_lt hJbi hJK with ⟨L, hL⟩
    exact ⟨(I.colon (Ideal.span {g}), u, v) :: L, PrimeChain.cons hI hgK hgb rfl hPprime rfl hL⟩

/-! Nagata UFD for A = S ⧸ (Lpoly) -/

lemma prime_C_mul_X_add_C {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b : R} (ha : Prime a) (hndvd : ¬ a ∣ b) :
    Prime (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  set f : Polynomial R := Polynomial.C a * Polynomial.X + Polynomial.C b
  have ha0 : a ≠ 0 := ha.ne_zero
  have hdeg : f.natDegree = 1 := by
    have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul_X _ ha0]
    have h2 : (Polynomial.C b).natDegree = 0 := Polynomial.natDegree_C b
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf0 : f ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hc1 : f.coeff 1 = a := by simp [f]
  have hc0 : f.coeff 0 = b := by simp [f]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h => hf0 (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hf0 (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    have aux : ∀ {u v : Polynomial R}, u ≠ 0 → v ≠ 0 → f = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v hu0 hv0 hfuv hudeg
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hudeg
      have h1 : a = c * v.coeff 1 := by
        rw [← hc1, hfuv, Polynomial.coeff_C_mul]
      have h0 : b = c * v.coeff 0 := by
        rw [← hc0, hfuv, Polynomial.coeff_C_mul]
      rcases ha.irreducible.isUnit_or_isUnit h1 with hc | hv1
      · exact hc.map Polynomial.C
      · exfalso
        apply hndvd
        obtain ⟨w, hw⟩ := hv1.exists_right_inv
        refine ⟨w * v.coeff 0, ?_⟩
        rw [h0, h1]
        calc c * v.coeff 0 = c * (1 * v.coeff 0) := by ring
          _ = c * ((v.coeff 1 * w) * v.coeff 0) := by rw [hw]
          _ = c * v.coeff 1 * (w * v.coeff 0) := by ring
    rcases (by omega : p.natDegree = 0 ∨ q.natDegree = 0) with hp | hq
    · exact Or.inl (aux hp0 hq0 hpq hp)
    · exact Or.inr (aux hq0 hp0 (by rw [hpq, mul_comm]) hq)

lemma ringEquiv_prime_iff {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R') (x : R) :
    Prime (e x) ↔ Prime x := by
  constructor
  · intro h
    refine ⟨fun h0 => h.ne_zero (by rw [h0, map_zero]), fun hu => h.not_unit (hu.map e), ?_⟩
    intro a b hab
    have h' : e x ∣ e a * e b := by
      rcases hab with ⟨c, hc⟩; exact ⟨e c, by rw [← map_mul, hc, map_mul]⟩
    rcases h.dvd_or_dvd h' with ⟨c, hc⟩ | ⟨c, hc⟩
    · left; refine ⟨e.symm c, e.injective ?_⟩; simp [hc]
    · right; refine ⟨e.symm c, e.injective ?_⟩; simp [hc]
  · intro h
    refine ⟨fun h0 => h.ne_zero (e.injective (by simpa using h0)),
      fun hu => h.not_unit (by simpa using hu.map e.symm), ?_⟩
    intro a b hab
    have h' : x ∣ e.symm a * e.symm b := by
      rcases hab with ⟨c, hc⟩
      exact ⟨e.symm c, e.injective (by simp [hc])⟩
    rcases h.dvd_or_dvd h' with ⟨c, hc⟩ | ⟨c, hc⟩
    · left; refine ⟨e c, e.symm.injective ?_⟩; simp [hc]
    · right; refine ⟨e c, e.symm.injective ?_⟩; simp [hc]

lemma prime_mvPolynomial_X {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    Prime (MvPolynomial.X i : MvPolynomial σ ℂ) := by
  let e : σ ≃ Option {j : σ // j ≠ i} :=
    (Equiv.optionSubtypeNe i).symm
  let equiv : MvPolynomial σ ℂ ≃+* Polynomial (MvPolynomial {j : σ // j ≠ i} ℂ) :=
    (MvPolynomial.renameEquiv ℂ e).toRingEquiv.trans
      (MvPolynomial.optionEquivLeft ℂ {j : σ // j ≠ i}).toRingEquiv
  have heq : equiv (MvPolynomial.X i) = Polynomial.X := by
    simp [equiv, e]
  rw [← ringEquiv_prime_iff equiv, heq]
  exact Polynomial.prime_X

def varsToOption : Vars ≃ Option (Fin 5) where
  toFun
    | Sum.inl 0 => none
    | Sum.inl 1 => some 0
    | Sum.inl 2 => some 1
    | Sum.inr 0 => some 2
    | Sum.inr 1 => some 3
    | Sum.inr 2 => some 4
  invFun
    | none => Sum.inl 0
    | some 0 => Sum.inl 1
    | some 1 => Sum.inl 2
    | some 2 => Sum.inr 0
    | some 3 => Sum.inr 1
    | some 4 => Sum.inr 2
  left_inv v := by rcases v with i | i <;> fin_cases i <;> rfl
  right_inv v := by rcases v with _ | i; rfl; fin_cases i <;> rfl

noncomputable def eS : S ≃+* Polynomial (MvPolynomial (Fin 5) ℂ) :=
  (MvPolynomial.renameEquiv ℂ varsToOption).toRingEquiv.trans
    (MvPolynomial.optionEquivLeft ℂ (Fin 5)).toRingEquiv

lemma eS_X (v : Vars) : eS (MvPolynomial.X v) =
    match varsToOption v with
    | none => Polynomial.X
    | some i => Polynomial.C (MvPolynomial.X i) := by
  change (MvPolynomial.optionEquivLeft ℂ (Fin 5)) (MvPolynomial.rename varsToOption (MvPolynomial.X v)) = _
  rw [MvPolynomial.rename_X]
  cases h : varsToOption v with
  | none => exact MvPolynomial.optionEquivLeft_X_none ℂ (Fin 5)
  | some i => exact MvPolynomial.optionEquivLeft_X_some ℂ (Fin 5) i

lemma eS_C (c : ℂ) : eS (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  change (MvPolynomial.optionEquivLeft ℂ (Fin 5)) (MvPolynomial.rename varsToOption (MvPolynomial.C c)) = _
  rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]

lemma prime_Lpoly : Prime Lpoly := by
  have hL : eS Lpoly =
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4) := by
    rw [Lpoly, xVar, xVar, xVar, yVar, yVar, yVar, map_add, map_add, map_mul, map_mul, map_mul,
      eS_X, eS_X, eS_X, eS_X, eS_X, eS_X]
    change Polynomial.X * Polynomial.C (MvPolynomial.X 2) +
        Polynomial.C (MvPolynomial.X 0) * Polynomial.C (MvPolynomial.X 3) +
        Polynomial.C (MvPolynomial.X 1) * Polynomial.C (MvPolynomial.X 4) = _
    simp only [map_add, map_mul]
    ring
  rw [← ringEquiv_prime_iff eS, hL]
  apply prime_C_mul_X_add_C (prime_mvPolynomial_X 2)
  intro ⟨q, hq⟩
  have heval := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = 0 ∨ k = 3 then (1 : ℂ) else 0)) hq
  simp at heval

def fin5ToOption : Fin 5 ≃ Option (Fin 4) where
  toFun
    | 0 => none
    | 1 => some 0
    | 2 => some 1
    | 3 => some 2
    | 4 => some 3
  invFun
    | none => 0
    | some 0 => 1
    | some 1 => 2
    | some 2 => 3
    | some 3 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by rcases v with _ | i; rfl; fin_cases i <;> rfl

noncomputable def e5 : MvPolynomial (Fin 5) ℂ ≃+* Polynomial (MvPolynomial (Fin 4) ℂ) :=
  (MvPolynomial.renameEquiv ℂ fin5ToOption).toRingEquiv.trans
    (MvPolynomial.optionEquivLeft ℂ (Fin 4)).toRingEquiv

lemma e5_X (i : Fin 5) : e5 (MvPolynomial.X i) =
    match fin5ToOption i with
    | none => Polynomial.X
    | some j => Polynomial.C (MvPolynomial.X j) := by
  change (MvPolynomial.optionEquivLeft ℂ (Fin 4)) (MvPolynomial.rename fin5ToOption (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]
  cases h : fin5ToOption i with
  | none => exact MvPolynomial.optionEquivLeft_X_none ℂ (Fin 4)
  | some j => exact MvPolynomial.optionEquivLeft_X_some ℂ (Fin 4) j

lemma prime_quad4 :
    Prime (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4 :
      MvPolynomial (Fin 5) ℂ) := by
  have hQ : e5 (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4) =
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 3) := by
    rw [map_add, map_mul, map_mul, e5_X, e5_X, e5_X, e5_X]
    change Polynomial.X * Polynomial.C (MvPolynomial.X 2) +
        Polynomial.C (MvPolynomial.X 0) * Polynomial.C (MvPolynomial.X 3) = _
    simp only [map_mul]
    ring
  rw [← ringEquiv_prime_iff e5, hQ]
  apply prime_C_mul_X_add_C (prime_mvPolynomial_X 2)
  intro ⟨q, hq⟩
  have heval := congrArg (MvPolynomial.eval (fun k : Fin 4 => if k = 0 ∨ k = 3 then (1 : ℂ) else 0)) hq
  simp at heval

abbrev A := S ⧸ Ideal.span {Lpoly}
noncomputable abbrev mkA : S →+* A := Ideal.Quotient.mk (Ideal.span {Lpoly})

instance instIsPrime_span_Lpoly : (Ideal.span {Lpoly}).IsPrime :=
  (Ideal.span_singleton_prime prime_Lpoly.ne_zero).mpr prime_Lpoly

instance instIsDomain_A : IsDomain A := Ideal.Quotient.isDomain (Ideal.span {Lpoly})

lemma prime_mkA_x0 : Prime (mkA (xVar 0)) := by
  have hne : mkA (xVar 0) ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have heval := congrArg (MvPolynomial.eval (fun v : Vars =>
      match v with | Sum.inl 0 => (1 : ℂ) | _ => 0)) hq
    simp [xVar, yVar, Lpoly] at heval
  rw [← Ideal.span_singleton_prime hne]
  let q4 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4
  let Q5 := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {q4}
  haveI : (Ideal.span {q4}).IsPrime :=
    (Ideal.span_singleton_prime prime_quad4.ne_zero).mpr prime_quad4
  haveI : IsDomain Q5 := Ideal.Quotient.isDomain _
  let φS : S →+* Q5 :=
    (Ideal.Quotient.mk _).comp (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
      match v with
      | Sum.inl 0 => 0
      | Sum.inl 1 => MvPolynomial.X 0
      | Sum.inl 2 => MvPolynomial.X 1
      | Sum.inr 0 => MvPolynomial.X 2
      | Sum.inr 1 => MvPolynomial.X 3
      | Sum.inr 2 => MvPolynomial.X 4))
  have hφL : φS Lpoly = 0 := by
    have hval : MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
        match v with
        | Sum.inl 0 => (0 : MvPolynomial (Fin 5) ℂ)
        | Sum.inl 1 => MvPolynomial.X 0
        | Sum.inl 2 => MvPolynomial.X 1
        | Sum.inr 0 => MvPolynomial.X 2
        | Sum.inr 1 => MvPolynomial.X 3
        | Sum.inr 2 => MvPolynomial.X 4) Lpoly = q4 := by
      simp only [Lpoly, xVar, yVar, q4, map_add, map_mul, MvPolynomial.eval₂Hom_X', zero_mul, zero_add]
    change Ideal.Quotient.mk (Ideal.span {q4}) _ = 0
    rw [hval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let φA : A →+* Q5 := Ideal.Quotient.lift (Ideal.span {Lpoly}) φS (fun a ha => by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    simp [hφL])
  have hker : RingHom.ker φA = Ideal.span {mkA (xVar 0)} := by
    apply le_antisymm
    · intro a ha
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hf : φS f = 0 := ha
      let p := eS f
      have hdecomp : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) := by
        simpa [mul_comm, add_comm] using (Polynomial.X_mul_divX_add p).symm
      let q := eS.symm p.divX
      let r := eS.symm (Polynomial.C (p.coeff 0))
      have hx0 : eS (xVar 0) = Polynomial.X := by rw [xVar, eS_X]; rfl
      have hfeq : f = xVar 0 * q + r := by
        apply eS.injective
        rw [map_add, map_mul, hx0, eS.apply_symm_apply, eS.apply_symm_apply]
        exact hdecomp
      have hφx0 : φS (xVar 0) = 0 := by simp [φS, xVar]
      have hφr : φS r = 0 := by
        rw [hfeq, map_add, map_mul, hφx0, zero_mul, zero_add] at hf
        exact hf
      have hcoeff : Ideal.Quotient.mk (Ideal.span {q4}) (p.coeff 0) = 0 := by
        have hcomp : ∀ g : MvPolynomial (Fin 5) ℂ,
            φS (eS.symm (Polynomial.C g)) = Ideal.Quotient.mk (Ideal.span {q4}) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c =>
            have hc : eS.symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
              apply eS.injective; rw [eS.apply_symm_apply, eS_C]
            rw [hc]; simp [φS]
          | add g1 g2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
          | mul_X g i ih =>
            rw [map_mul, map_mul, map_mul, map_mul, ih]
            congr 1
            have hXi : eS.symm (Polynomial.C (MvPolynomial.X i)) =
                MvPolynomial.X (varsToOption.symm (some i)) := by
              apply eS.injective
              rw [eS.apply_symm_apply, eS_X, varsToOption.apply_symm_apply]
            rw [hXi]
            fin_cases i <;> simp [φS, varsToOption]
        rw [← hcomp (p.coeff 0)]; exact hφr
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hcoeff
      rcases hcoeff with ⟨w, hw⟩
      have hr_in : r ∈ Ideal.span {Lpoly, xVar 0} := by
        have h1 : r = eS.symm (Polynomial.C q4) * eS.symm (Polynomial.C w) := by
          rw [← map_mul, ← map_mul, ← hw]
        have h2 : eS.symm (Polynomial.C q4) = Lpoly - xVar 0 * yVar 0 := by
          apply eS.injective
          rw [eS.apply_symm_apply]
          simp only [Lpoly, xVar, yVar, map_sub, map_add, map_mul, eS_X]
          change Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4) =
            Polynomial.X * Polynomial.C (MvPolynomial.X 2) +
            Polynomial.C (MvPolynomial.X 0) * Polynomial.C (MvPolynomial.X 3) +
            Polynomial.C (MvPolynomial.X 1) * Polynomial.C (MvPolynomial.X 4) -
            Polynomial.X * Polynomial.C (MvPolynomial.X 2)
          simp only [map_add, map_mul]
          ring
        rw [h1, h2]
        apply Ideal.mul_mem_right
        apply Ideal.sub_mem
        · exact Ideal.subset_span (Or.inl rfl)
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
      have hf_in : f ∈ Ideal.span {Lpoly, xVar 0} := by
        rw [hfeq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inr rfl))) hr_in
      rw [Ideal.mem_span_pair] at hf_in
      rcases hf_in with ⟨c1, c2, hcomb⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨mkA c2, ?_⟩
      rw [← hcomb, map_add, map_mul, map_mul]
      have hL0 : mkA Lpoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hL0, mul_zero, zero_add, mul_comm]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change φA (mkA (xVar 0)) = 0
      simp [φA, φS, xVar]
  have hker_prime : (RingHom.ker φA).IsPrime := RingHom.ker_isPrime φA
  rwa [hker] at hker_prime

instance instUniqueFactorizationMonoid_A : UniqueFactorizationMonoid A := by
  let B := MvPolynomial (Fin 5) ℂ
  let x0B : B := MvPolynomial.X 0
  let L_B := Localization.Away x0B
  haveI : UniqueFactorizationMonoid L_B := inferInstance
  -- Define ring iso Localization.Away (mkA (xVar 0)) ≃+* Localization.Away x0B
  -- Variables of B: 0 = x0, 1 = x1, 2 = x2, 3 = y1, 4 = y2
  let toL_B_S : S →+* L_B := MvPolynomial.eval₂Hom (algebraMap ℂ L_B) (fun v : Vars =>
    match v with
    | Sum.inl 0 => algebraMap B L_B (MvPolynomial.X 0)
    | Sum.inl 1 => algebraMap B L_B (MvPolynomial.X 1)
    | Sum.inl 2 => algebraMap B L_B (MvPolynomial.X 2)
    | Sum.inr 0 => -(algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
        IsLocalization.Away.invSelf x0B
    | Sum.inr 1 => algebraMap B L_B (MvPolynomial.X 3)
    | Sum.inr 2 => algebraMap B L_B (MvPolynomial.X 4))
  have hL0 : toL_B_S Lpoly = 0 := by
    have hinv : algebraMap B L_B x0B * IsLocalization.Away.invSelf x0B = 1 :=
      IsLocalization.Away.mul_invSelf x0B
    have hx0 : toL_B_S (xVar 0) = algebraMap B L_B x0B := by simp [toL_B_S, xVar, x0B]
    have hy0 : toL_B_S (yVar 0) = -(algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
        IsLocalization.Away.invSelf x0B := by simp [toL_B_S, yVar]
    have hx1 : toL_B_S (xVar 1) = algebraMap B L_B (MvPolynomial.X 1) := by simp [toL_B_S, xVar]
    have hx2 : toL_B_S (xVar 2) = algebraMap B L_B (MvPolynomial.X 2) := by simp [toL_B_S, xVar]
    have hy1 : toL_B_S (yVar 1) = algebraMap B L_B (MvPolynomial.X 3) := by simp [toL_B_S, yVar]
    have hy2 : toL_B_S (yVar 2) = algebraMap B L_B (MvPolynomial.X 4) := by simp [toL_B_S, yVar]
    rw [Lpoly, map_add, map_add, map_mul, map_mul, map_mul, hx0, hy0, hx1, hy1, hx2, hy2]
    have hsum : algebraMap B L_B (MvPolynomial.X 1) * algebraMap B L_B (MvPolynomial.X 3) +
        algebraMap B L_B (MvPolynomial.X 2) * algebraMap B L_B (MvPolynomial.X 4) =
        algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4) := by
      simp only [map_add, map_mul]
    calc algebraMap B L_B x0B *
          (-(algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
            IsLocalization.Away.invSelf x0B) +
          algebraMap B L_B (MvPolynomial.X 1) * algebraMap B L_B (MvPolynomial.X 3) +
          algebraMap B L_B (MvPolynomial.X 2) * algebraMap B L_B (MvPolynomial.X 4)
        = -(algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
            (algebraMap B L_B x0B * IsLocalization.Away.invSelf x0B) +
          (algebraMap B L_B (MvPolynomial.X 1) * algebraMap B L_B (MvPolynomial.X 3) +
           algebraMap B L_B (MvPolynomial.X 2) * algebraMap B L_B (MvPolynomial.X 4)) := by ring
      _ = 0 := by rw [hinv, hsum]; ring
  let toL_B_A : A →+* L_B := Ideal.Quotient.lift (Ideal.span {Lpoly}) toL_B_S (fun a ha => by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    simp [hL0])
  have hx0_eq : toL_B_A (mkA (xVar 0)) = algebraMap B L_B x0B := by
    simp [toL_B_A, toL_B_S, xVar, x0B]
  have hx0_unit : IsUnit (toL_B_A (mkA (xVar 0))) := by
    rw [hx0_eq]; exact IsLocalization.Away.algebraMap_isUnit x0B
  let fwd : Localization.Away (mkA (xVar 0)) →+* L_B :=
    IsLocalization.Away.lift (mkA (xVar 0)) hx0_unit
  let fromB : B →+* Localization.Away (mkA (xVar 0)) :=
    MvPolynomial.eval₂Hom ((algebraMap A _).comp (mkA.comp MvPolynomial.C)) (fun i : Fin 5 =>
      match i with
      | 0 => algebraMap A _ (mkA (xVar 0))
      | 1 => algebraMap A _ (mkA (xVar 1))
      | 2 => algebraMap A _ (mkA (xVar 2))
      | 3 => algebraMap A _ (mkA (yVar 1))
      | 4 => algebraMap A _ (mkA (yVar 2)))
  have hx0B_eq : fromB x0B = algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) :=
    MvPolynomial.eval₂Hom_X' _ _ 0
  have hx0B_unit : IsUnit (fromB x0B) := by
    rw [hx0B_eq]; exact IsLocalization.Away.algebraMap_isUnit (mkA (xVar 0))
  let bwd : L_B →+* Localization.Away (mkA (xVar 0)) :=
    IsLocalization.Away.lift x0B hx0B_unit
  have hfwd_mk : ∀ s : S, fwd (algebraMap A _ (mkA s)) = toL_B_S s := fun s => by
    change IsLocalization.Away.lift (mkA (xVar 0)) hx0_unit (algebraMap A _ (mkA s)) = toL_B_S s
    rw [IsLocalization.Away.lift_eq (mkA (xVar 0)) hx0_unit (mkA s)]
    rfl
  have hbwd_mk : ∀ p : B, bwd (algebraMap B L_B p) = fromB p := fun p =>
    IsLocalization.Away.lift_eq x0B hx0B_unit p
  have hbwd_inv : algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
      bwd (IsLocalization.Away.invSelf x0B) = 1 := by
    have h1 : bwd (algebraMap B L_B x0B * IsLocalization.Away.invSelf x0B) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, hbwd_mk, hx0B_eq] at h1
    exact h1
  have hbf : ∀ x, bwd (fwd x) = x := by
    have hhom : bwd.comp fwd = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (mkA (xVar 0)))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        change bwd (fwd (algebraMap A _ (mkA (MvPolynomial.C c)))) = algebraMap A _ (mkA (MvPolynomial.C c))
        rw [hfwd_mk]
        have h1 : toL_B_S (MvPolynomial.C c) = algebraMap B L_B (MvPolynomial.C c) := by
          rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, hbwd_mk, MvPolynomial.eval₂Hom_C]; rfl
      · intro v
        change bwd (fwd (algebraMap A _ (mkA (MvPolynomial.X v)))) = algebraMap A _ (mkA (MvPolynomial.X v))
        rw [hfwd_mk]
        have hX : toL_B_S (MvPolynomial.X v) =
            (match v with
            | Sum.inl 0 => algebraMap B L_B (MvPolynomial.X 0)
            | Sum.inl 1 => algebraMap B L_B (MvPolynomial.X 1)
            | Sum.inl 2 => algebraMap B L_B (MvPolynomial.X 2)
            | Sum.inr 0 => -(algebraMap B L_B (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
                IsLocalization.Away.invSelf x0B
            | Sum.inr 1 => algebraMap B L_B (MvPolynomial.X 3)
            | Sum.inr 2 => algebraMap B L_B (MvPolynomial.X 4)) :=
          MvPolynomial.eval₂Hom_X' _ _ v
        rw [hX]
        rcases v with i | j
        · fin_cases i
          · dsimp only; rw [hbwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ 0
          · dsimp only; rw [hbwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ 1
          · dsimp only; rw [hbwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ 2
        · fin_cases j
          · dsimp only
            rw [map_mul, map_neg, hbwd_mk]
            have hL_A : mkA (xVar 0) * mkA (yVar 0) + mkA (xVar 1) * mkA (yVar 1) +
                mkA (xVar 2) * mkA (yVar 2) = 0 := by
              have : mkA Lpoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              simpa [Lpoly, map_add, map_mul] using this
            have hmul : algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                (-(fromB (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) *
                  bwd (IsLocalization.Away.invSelf x0B)) =
                algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (yVar 0)) := by
              have h1 : -(fromB (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) =
                  algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0) * mkA (yVar 0)) := by
                have hf1 : fromB (MvPolynomial.X 1) = algebraMap A _ (mkA (xVar 1)) := MvPolynomial.eval₂Hom_X' _ _ 1
                have hf2 : fromB (MvPolynomial.X 2) = algebraMap A _ (mkA (xVar 2)) := MvPolynomial.eval₂Hom_X' _ _ 2
                have hf3 : fromB (MvPolynomial.X 3) = algebraMap A _ (mkA (yVar 1)) := MvPolynomial.eval₂Hom_X' _ _ 3
                have hf4 : fromB (MvPolynomial.X 4) = algebraMap A _ (mkA (yVar 2)) := MvPolynomial.eval₂Hom_X' _ _ 4
                rw [map_add, map_mul, map_mul, hf1, hf2, hf3, hf4,
                  ← map_mul (algebraMap A _), ← map_mul (algebraMap A _),
                  ← map_add (algebraMap A _), ← map_neg (algebraMap A _)]
                congr 1
                linear_combination -hL_A
              rw [h1, map_mul]
              calc algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                    (algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                      algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (yVar 0)) *
                      bwd (IsLocalization.Away.invSelf x0B))
                  = (algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                      bwd (IsLocalization.Away.invSelf x0B)) *
                    (algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                      algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (yVar 0))) := by ring
                _ = algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0)) *
                    algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (yVar 0)) := by rw [hbwd_inv, one_mul]
            have hunit : IsUnit (algebraMap A (Localization.Away (mkA (xVar 0))) (mkA (xVar 0))) :=
              IsLocalization.Away.algebraMap_isUnit (mkA (xVar 0))
            exact hunit.mul_left_cancel hmul
          · dsimp only; rw [hbwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ 3
          · dsimp only; rw [hbwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ 4
    intro x; exact RingHom.congr_fun hhom x
  have hfb : ∀ y, fwd (bwd y) = y := by
    have hhom : fwd.comp bwd = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers x0B)
      apply MvPolynomial.ringHom_ext
      · intro c
        change fwd (bwd (algebraMap B L_B (MvPolynomial.C c))) = algebraMap B L_B (MvPolynomial.C c)
        rw [hbwd_mk]
        have h1 : fromB (MvPolynomial.C c) = algebraMap A _ (mkA (MvPolynomial.C c)) :=
          MvPolynomial.eval₂Hom_C _ _ c
        rw [h1, hfwd_mk, MvPolynomial.eval₂Hom_C]; rfl
      · intro i
        change fwd (bwd (algebraMap B L_B (MvPolynomial.X i))) = algebraMap B L_B (MvPolynomial.X i)
        rw [hbwd_mk]
        have hXi : fromB (MvPolynomial.X i) =
            (match i with
            | 0 => algebraMap A _ (mkA (xVar 0))
            | 1 => algebraMap A _ (mkA (xVar 1))
            | 2 => algebraMap A _ (mkA (xVar 2))
            | 3 => algebraMap A _ (mkA (yVar 1))
            | 4 => algebraMap A _ (mkA (yVar 2))) :=
          MvPolynomial.eval₂Hom_X' _ _ i
        rw [hXi]
        fin_cases i
        · dsimp only; rw [hfwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
        · dsimp only; rw [hfwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
        · dsimp only; rw [hfwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
        · dsimp only; rw [hfwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr 1)
        · dsimp only; rw [hfwd_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr 2)
    intro y; exact RingHom.congr_fun hhom y
  let eLoc : Localization.Away (mkA (xVar 0)) ≃+* L_B :=
    { toFun := fwd, invFun := bwd, left_inv := hbf, right_inv := hfb,
      map_mul' := map_mul fwd, map_add' := map_add fwd }
  haveI : UniqueFactorizationMonoid (Localization.Away (mkA (xVar 0))) :=
    (eLoc.toMulEquiv.uniqueFactorizationMonoid_iff).mpr inferInstance
  exact (UniqueFactorizationMonoid.iff_localizationAway_of_prime prime_mkA_x0).mpr inferInstance

/-! Bihomogeneous Factorization in A = S ⧸ (Lpoly) -/

lemma isBiHom_dvd_in_A {u v : ℕ} {w : S} (hw : IsBiHom u v w) (hwA : mkA w ≠ 0)
    {a b : A} (hab : a * b = mkA w) :
    ∃ (u1 v1 u2 v2 : ℕ) (f g : S),
      IsBiHom u1 v1 f ∧ IsBiHom u2 v2 g ∧ a = mkA f ∧ b = mkA g := by
  classical
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g0, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hLbi : IsBiHomIdeal (Ideal.span {Lpoly}) :=
    isBiHomIdeal_span (by rintro _ rfl; exact ⟨1, 1, isBiHom_Lpoly⟩)
  let sf := (f0.support.image (fun m => (xdeg m, ydeg m))).filter
    (fun d => mkA (bihomPart d.1 d.2 f0) ≠ 0)
  let sg := (g0.support.image (fun m => (xdeg m, ydeg m))).filter
    (fun d => mkA (bihomPart d.1 d.2 g0) ≠ 0)
  have hsf : sf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hf0 : mkA f0 = 0 := by
      rw [← sum_bihomPart f0, map_sum]
      apply Finset.sum_eq_zero
      intro d hd
      by_contra hne
      have : d ∈ sf := Finset.mem_filter.mpr ⟨hd, hne⟩
      rw [hemp] at this; simp at this
    rw [hf0, zero_mul] at hab
    exact hwA hab.symm
  have hsg : sg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hg0 : mkA g0 = 0 := by
      rw [← sum_bihomPart g0, map_sum]
      apply Finset.sum_eq_zero
      intro d hd
      by_contra hne
      have : d ∈ sg := Finset.mem_filter.mpr ⟨hd, hne⟩
      rw [hemp] at this; simp at this
    rw [hg0, mul_zero] at hab
    exact hwA hab.symm
  let df_max : ℕ ×ₗ ℕ := (sf.image toLex).max' (hsf.image _)
  let df_min : ℕ ×ₗ ℕ := (sf.image toLex).min' (hsf.image _)
  let dg_max : ℕ ×ₗ ℕ := (sg.image toLex).max' (hsg.image _)
  let dg_min : ℕ ×ₗ ℕ := (sg.image toLex).min' (hsg.image _)
  have hmem_max_f : ofLex df_max ∈ sf := by
    rcases Finset.mem_image.mp (Finset.max'_mem (sf.image toLex) (hsf.image _)) with ⟨d, hd, hdeq⟩
    simpa [df_max, ← hdeq] using hd
  have hmem_min_f : ofLex df_min ∈ sf := by
    rcases Finset.mem_image.mp (Finset.min'_mem (sf.image toLex) (hsf.image _)) with ⟨d, hd, hdeq⟩
    simpa [df_min, ← hdeq] using hd
  have hmem_max_g : ofLex dg_max ∈ sg := by
    rcases Finset.mem_image.mp (Finset.max'_mem (sg.image toLex) (hsg.image _)) with ⟨d, hd, hdeq⟩
    simpa [dg_max, ← hdeq] using hd
  have hmem_min_g : ofLex dg_min ∈ sg := by
    rcases Finset.mem_image.mp (Finset.min'_mem (sg.image toLex) (hsg.image _)) with ⟨d, hd, hdeq⟩
    simpa [dg_min, ← hdeq] using hd
  have hdiff_in : f0 * g0 - w ∈ Ideal.span {Lpoly} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hab, sub_self]
  -- Helper: show (ofLex df_max + ofLex dg_max) = (u, v) and (ofLex df_min + ofLex dg_min) = (u, v)
  have hmax_eq : (ofLex df_max).1 + (ofLex dg_max).1 = u ∧ (ofLex df_max).2 + (ofLex dg_max).2 = v := by
    by_contra hne
    set a0 := (ofLex df_max).1 + (ofLex dg_max).1
    set b0 := (ofLex df_max).2 + (ofLex dg_max).2
    have hw0 : bihomPart a0 b0 w = 0 := by
      ext m; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
      split_ifs with hdeg
      · rw [← MvPolynomial.notMem_support_iff]; intro hm
        have := hw m hm; exact hne ⟨by omega, by omega⟩
      · rfl
    have hpart_in : bihomPart a0 b0 (f0 * g0) ∈ Ideal.span {Lpoly} := by
      have := hLbi (f0 * g0 - w) hdiff_in a0 b0
      have hsub : bihomPart a0 b0 (f0 * g0 - w) = bihomPart a0 b0 (f0 * g0) - bihomPart a0 b0 w := by
        ext m; simp [coeff_bihomPart]; split_ifs <;> ring
      rw [hsub, hw0, sub_zero] at this
      exact this
    have hmk0 : mkA (bihomPart a0 b0 (f0 * g0)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpart_in
    have hdecomp : mkA (bihomPart a0 b0 (f0 * g0)) =
        mkA (bihomPart (ofLex df_max).1 (ofLex df_max).2 f0) *
        mkA (bihomPart (ofLex dg_max).1 (ofLex dg_max).2 g0) := by
      conv_lhs => rw [← sum_bihomPart f0, ← sum_bihomPart g0, Finset.sum_mul, bihomPart_sum, map_sum]
      have h1 : ∀ d1 ∈ f0.support.image (fun m => (xdeg m, ydeg m)),
          mkA (bihomPart a0 b0 (bihomPart d1.1 d1.2 f0 * ∑ d2 ∈ g0.support.image (fun m => (xdeg m, ydeg m)), bihomPart d2.1 d2.2 g0)) =
          ∑ d2 ∈ g0.support.image (fun m => (xdeg m, ydeg m)),
            mkA (bihomPart a0 b0 (bihomPart d1.1 d1.2 f0 * bihomPart d2.1 d2.2 g0)) := by
        intro d1 _; rw [Finset.mul_sum, bihomPart_sum, map_sum]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
      rw [Finset.sum_eq_single (ofLex df_max, ofLex dg_max)]
      · have hbi : IsBiHom a0 b0 (bihomPart (ofLex df_max).1 (ofLex df_max).2 f0 *
            bihomPart (ofLex dg_max).1 (ofLex dg_max).2 g0) :=
          isBiHom_mul (isBiHom_bihomPart _ _ f0) (isBiHom_bihomPart _ _ g0)
        rw [(isBiHom_iff_bihomPart a0 b0 _).mp hbi, map_mul]
      · intro p hp hpne
        rcases Finset.mem_product.mp hp with ⟨hd1, hd2⟩
        by_cases hsum : p.1.1 + p.2.1 = a0 ∧ p.1.2 + p.2.2 = b0
        · have hbi : IsBiHom a0 b0 (bihomPart p.1.1 p.1.2 f0 * bihomPart p.2.1 p.2.2 g0) := by
            rw [← hsum.1, ← hsum.2]
            exact isBiHom_mul (isBiHom_bihomPart _ _ f0) (isBiHom_bihomPart _ _ g0)
          rw [(isBiHom_iff_bihomPart a0 b0 _).mp hbi, map_mul]
          by_cases hz1 : mkA (bihomPart p.1.1 p.1.2 f0) = 0
          · rw [hz1, zero_mul]
          · by_cases hz2 : mkA (bihomPart p.2.1 p.2.2 g0) = 0
            · rw [hz2, mul_zero]
            · exfalso
              have hle1 : toLex p.1 ≤ df_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd1, hz1⟩))
              have hle2 : toLex p.2 ≤ dg_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd2, hz2⟩))
              have h1' : p.1.1 ≤ (ofLex df_max).1 := by simpa using lex_fst_le hle1
              have h2' : p.2.1 ≤ (ofLex dg_max).1 := by simpa using lex_fst_le hle2
              dsimp only [a0, b0] at hsum
              have he1 : p.1.1 = (ofLex df_max).1 := by omega
              have he2 : p.2.1 = (ofLex dg_max).1 := by omega
              have h1'' : p.1.2 ≤ (ofLex df_max).2 := by simpa using lex_snd_le hle1 (by simpa using he1)
              have h2'' : p.2.2 ≤ (ofLex dg_max).2 := by simpa using lex_snd_le hle2 (by simpa using he2)
              have he1' : p.1.2 = (ofLex df_max).2 := by have := hsum.2; omega
              have he2' : p.2.2 = (ofLex dg_max).2 := by have := hsum.2; omega
              exact hpne (Prod.ext (Prod.ext he1 he1') (Prod.ext he2 he2'))
        · have h0 : bihomPart a0 b0 (bihomPart p.1.1 p.1.2 f0 * bihomPart p.2.1 p.2.2 g0) = 0 := by
            ext m; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
            split_ifs with hdeg
            · rw [← MvPolynomial.notMem_support_iff]; intro hm
              have := isBiHom_mul (isBiHom_bihomPart p.1.1 p.1.2 f0) (isBiHom_bihomPart p.2.1 p.2.2 g0) m hm
              exact hsum ⟨by omega, by omega⟩
            · rfl
          rw [h0, map_zero]
      · intro hnot
        exact absurd (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hmem_max_f).1, (Finset.mem_filter.mp hmem_max_g).1⟩) hnot
    rw [hdecomp] at hmk0
    exact (mul_eq_zero.mp hmk0).elim (Finset.mem_filter.mp hmem_max_f).2 (Finset.mem_filter.mp hmem_max_g).2
  have hmin_eq : (ofLex df_min).1 + (ofLex dg_min).1 = u ∧ (ofLex df_min).2 + (ofLex dg_min).2 = v := by
    by_contra hne
    set a0 := (ofLex df_min).1 + (ofLex dg_min).1
    set b0 := (ofLex df_min).2 + (ofLex dg_min).2
    have hw0 : bihomPart a0 b0 w = 0 := by
      ext m; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
      split_ifs with hdeg
      · rw [← MvPolynomial.notMem_support_iff]; intro hm
        have := hw m hm; exact hne ⟨by omega, by omega⟩
      · rfl
    have hpart_in : bihomPart a0 b0 (f0 * g0) ∈ Ideal.span {Lpoly} := by
      have := hLbi (f0 * g0 - w) hdiff_in a0 b0
      have hsub : bihomPart a0 b0 (f0 * g0 - w) = bihomPart a0 b0 (f0 * g0) - bihomPart a0 b0 w := by
        ext m; simp [coeff_bihomPart]; split_ifs <;> ring
      rw [hsub, hw0, sub_zero] at this
      exact this
    have hmk0 : mkA (bihomPart a0 b0 (f0 * g0)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpart_in
    have hdecomp : mkA (bihomPart a0 b0 (f0 * g0)) =
        mkA (bihomPart (ofLex df_min).1 (ofLex df_min).2 f0) *
        mkA (bihomPart (ofLex dg_min).1 (ofLex dg_min).2 g0) := by
      conv_lhs => rw [← sum_bihomPart f0, ← sum_bihomPart g0, Finset.sum_mul, bihomPart_sum, map_sum]
      have h1 : ∀ d1 ∈ f0.support.image (fun m => (xdeg m, ydeg m)),
          mkA (bihomPart a0 b0 (bihomPart d1.1 d1.2 f0 * ∑ d2 ∈ g0.support.image (fun m => (xdeg m, ydeg m)), bihomPart d2.1 d2.2 g0)) =
          ∑ d2 ∈ g0.support.image (fun m => (xdeg m, ydeg m)),
            mkA (bihomPart a0 b0 (bihomPart d1.1 d1.2 f0 * bihomPart d2.1 d2.2 g0)) := by
        intro d1 _; rw [Finset.mul_sum, bihomPart_sum, map_sum]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
      rw [Finset.sum_eq_single (ofLex df_min, ofLex dg_min)]
      · have hbi : IsBiHom a0 b0 (bihomPart (ofLex df_min).1 (ofLex df_min).2 f0 *
            bihomPart (ofLex dg_min).1 (ofLex dg_min).2 g0) :=
          isBiHom_mul (isBiHom_bihomPart _ _ f0) (isBiHom_bihomPart _ _ g0)
        rw [(isBiHom_iff_bihomPart a0 b0 _).mp hbi, map_mul]
      · intro p hp hpne
        rcases Finset.mem_product.mp hp with ⟨hd1, hd2⟩
        by_cases hsum : p.1.1 + p.2.1 = a0 ∧ p.1.2 + p.2.2 = b0
        · have hbi : IsBiHom a0 b0 (bihomPart p.1.1 p.1.2 f0 * bihomPart p.2.1 p.2.2 g0) := by
            rw [← hsum.1, ← hsum.2]
            exact isBiHom_mul (isBiHom_bihomPart _ _ f0) (isBiHom_bihomPart _ _ g0)
          rw [(isBiHom_iff_bihomPart a0 b0 _).mp hbi, map_mul]
          by_cases hz1 : mkA (bihomPart p.1.1 p.1.2 f0) = 0
          · rw [hz1, zero_mul]
          · by_cases hz2 : mkA (bihomPart p.2.1 p.2.2 g0) = 0
            · rw [hz2, mul_zero]
            · exfalso
              have hle1 : df_min ≤ toLex p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd1, hz1⟩))
              have hle2 : dg_min ≤ toLex p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd2, hz2⟩))
              have h1' : (ofLex df_min).1 ≤ p.1.1 := by simpa using lex_fst_le hle1
              have h2' : (ofLex dg_min).1 ≤ p.2.1 := by simpa using lex_fst_le hle2
              dsimp only [a0, b0] at hsum
              have he1 : p.1.1 = (ofLex df_min).1 := by omega
              have he2 : p.2.1 = (ofLex dg_min).1 := by omega
              have h1'' : (ofLex df_min).2 ≤ p.1.2 := by simpa using lex_snd_le hle1 (by simpa using he1.symm)
              have h2'' : (ofLex dg_min).2 ≤ p.2.2 := by simpa using lex_snd_le hle2 (by simpa using he2.symm)
              have he1' : p.1.2 = (ofLex df_min).2 := by have := hsum.2; omega
              have he2' : p.2.2 = (ofLex dg_min).2 := by have := hsum.2; omega
              exact hpne (Prod.ext (Prod.ext he1 he1') (Prod.ext he2 he2'))
        · have h0 : bihomPart a0 b0 (bihomPart p.1.1 p.1.2 f0 * bihomPart p.2.1 p.2.2 g0) = 0 := by
            ext m; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
            split_ifs with hdeg
            · rw [← MvPolynomial.notMem_support_iff]; intro hm
              have := isBiHom_mul (isBiHom_bihomPart p.1.1 p.1.2 f0) (isBiHom_bihomPart p.2.1 p.2.2 g0) m hm
              exact hsum ⟨by omega, by omega⟩
            · rfl
          rw [h0, map_zero]
      · intro hnot
        exact absurd (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hmem_min_f).1, (Finset.mem_filter.mp hmem_min_g).1⟩) hnot
    rw [hdecomp] at hmk0
    exact (mul_eq_zero.mp hmk0).elim (Finset.mem_filter.mp hmem_min_f).2 (Finset.mem_filter.mp hmem_min_g).2
  have hle_f : df_min ≤ df_max := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hle_g : dg_min ≤ dg_max := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hf1 : (ofLex df_min).1 ≤ (ofLex df_max).1 := lex_fst_le hle_f
  have hg1 : (ofLex dg_min).1 ≤ (ofLex dg_max).1 := lex_fst_le hle_g
  have hfe1 : (ofLex df_min).1 = (ofLex df_max).1 := by omega
  have hge1 : (ofLex dg_min).1 = (ofLex dg_max).1 := by omega
  have hf2 : (ofLex df_min).2 ≤ (ofLex df_max).2 := lex_snd_le hle_f hfe1
  have hg2 : (ofLex dg_min).2 ≤ (ofLex dg_max).2 := lex_snd_le hle_g hge1
  have hfe2 : (ofLex df_min).2 = (ofLex df_max).2 := by have := hmax_eq.2; have := hmin_eq.2; omega
  have hge2 : (ofLex dg_min).2 = (ofLex dg_max).2 := by have := hmax_eq.2; have := hmin_eq.2; omega
  have hfeq : df_min = df_max := ofLex.injective (Prod.ext hfe1 hfe2)
  have hgeq : dg_min = dg_max := ofLex.injective (Prod.ext hge1 hge2)
  refine ⟨(ofLex df_max).1, (ofLex df_max).2, (ofLex dg_max).1, (ofLex dg_max).2,
    bihomPart (ofLex df_max).1 (ofLex df_max).2 f0,
    bihomPart (ofLex dg_max).1 (ofLex dg_max).2 g0,
    isBiHom_bihomPart _ _ f0, isBiHom_bihomPart _ _ g0, ?_, ?_⟩
  · conv_lhs => rw [← sum_bihomPart f0, map_sum]
    rw [Finset.sum_eq_single (ofLex df_max)]
    · intro d hd hne
      by_contra hnz
      have h1 : df_min ≤ toLex d := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd, hnz⟩))
      have h2 : toLex d ≤ df_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd, hnz⟩))
      rw [hfeq] at h1
      exact hne (congrArg ofLex (le_antisymm h2 h1))
    · intro h; exact absurd (Finset.mem_filter.mp hmem_max_f).1 h
  · conv_lhs => rw [← sum_bihomPart g0, map_sum]
    rw [Finset.sum_eq_single (ofLex dg_max)]
    · intro d hd hne
      by_contra hnz
      have h1 : dg_min ≤ toLex d := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd, hnz⟩))
      have h2 : toLex d ≤ dg_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd, hnz⟩))
      rw [hgeq] at h1
      exact hne (congrArg ofLex (le_antisymm h2 h1))
    · intro h; exact absurd (Finset.mem_filter.mp hmem_max_g).1 h

lemma exists_bihom_prime_in_A {P : Ideal S} (hPprime : P.IsPrime) (hPbi : IsBiHomIdeal P)
    (hLP : Lpoly ∈ P) (hPne : P ≠ Ideal.span {Lpoly}) :
    ∃ (p q : ℕ) (g : S), IsBiHom p q g ∧ g ∈ P ∧ Prime (mkA g) := by
  have hnotle : ¬ P ≤ Ideal.span {Lpoly} := fun h =>
    hPne (le_antisymm h (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP)))
  rcases SetLike.not_le_iff_exists.mp hnotle with ⟨f, hfP, hfL⟩
  have hex : ∃ d ∈ f.support.image (fun m => (xdeg m, ydeg m)),
      bihomPart d.1 d.2 f ∉ Ideal.span {Lpoly} := by
    by_contra hall; push Not at hall
    apply hfL; rw [← sum_bihomPart f]; exact Ideal.sum_mem _ hall
  rcases hex with ⟨⟨u, v⟩, _, hnotL⟩
  set w := bihomPart u v f
  have hwP : w ∈ P := hPbi f hfP u v
  have hwbi : IsBiHom u v w := isBiHom_bihomPart u v f
  have hwA : mkA w ≠ 0 := by
    intro h; exact hnotL (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hwu : ¬ IsUnit (mkA w) := by
    intro hu
    rcases hu.exists_right_inv with ⟨b, hb⟩
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : w * b0 - 1 ∈ Ideal.span {Lpoly} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, map_one, sub_self]
    have h1P : (1 : S) ∈ P := by
      have hwb : w * b0 ∈ P := P.mul_mem_right b0 hwP
      have hsub : w * b0 - (w * b0 - 1) ∈ P := P.sub_mem hwb (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP) h1)
      simpa using hsub
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  -- Factor mkA w into irreducibles in UFD A
  have hfac := UniqueFactorizationMonoid.factors_prod hwA
  -- Some factor in factors (mkA w) lies in P.map mkA
  have hmem_fac : ∃ q ∈ UniqueFactorizationMonoid.factors (mkA w),
      ∃ g0 : S, mkA g0 = q ∧ g0 ∈ P := by
    by_contra hall; push Not at hall
    have hprod_not : ∀ (m : Multiset A),
        (∀ q ∈ m, ∀ g0 : S, mkA g0 = q → g0 ∉ P) →
        ∀ g0 : S, mkA g0 = m.prod → g0 ∉ P := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _ g0 hg0 hg0P
        have h1 : g0 - 1 ∈ Ideal.span {Lpoly} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hg0, Multiset.prod_zero, map_one, sub_self]
        have h1P : (1 : S) ∈ P := by
          have := P.sub_mem hg0P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP) h1)
          simpa using this
        exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
      | cons a s ih =>
        intro hcond g0 hg0 hg0P
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective s.prod
        have hdiff : g0 - a0 * s0 ∈ Ideal.span {Lpoly} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hg0, Multiset.prod_cons, hs0, sub_self]
        have hprodP : a0 * s0 ∈ P := by
          have := P.sub_mem hg0P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP) hdiff)
          simpa using this
        rcases hPprime.mem_or_mem hprodP with ha0 | hs0P
        · exact hcond (mkA a0) (Multiset.mem_cons_self _ _) a0 rfl ha0
        · exact ih (fun q hq => hcond q (Multiset.mem_cons_of_mem hq)) s0 hs0 hs0P
    obtain ⟨u_unit, hu_eq⟩ := hfac
    have hprod_eq : mkA w = (UniqueFactorizationMonoid.factors (mkA w)).prod * ↑u_unit := hu_eq.symm
    obtain ⟨u0, hu0⟩ := Ideal.Quotient.mk_surjective (↑(u_unit⁻¹) : A)
    have hwu0 : mkA (w * u0) = (UniqueFactorizationMonoid.factors (mkA w)).prod := by
      calc mkA (w * u0)
          = mkA w * mkA u0 := map_mul mkA w u0
        _ = ((UniqueFactorizationMonoid.factors (mkA w)).prod * ↑u_unit) * ↑u_unit⁻¹ :=
            congrArg₂ (· * ·) hprod_eq hu0
        _ = (UniqueFactorizationMonoid.factors (mkA w)).prod * (↑u_unit * ↑u_unit⁻¹) := mul_assoc _ _ _
        _ = (UniqueFactorizationMonoid.factors (mkA w)).prod := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    exact hprod_not _ hall (w * u0) hwu0 (P.mul_mem_right u0 hwP)
  rcases hmem_fac with ⟨q, hq_mem, g0, hg0_eq, hg0_P⟩
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd : q ∣ mkA w := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
  rcases hq_dvd with ⟨b, hb⟩
  rcases isBiHom_dvd_in_A hwbi hwA hb.symm with ⟨p1, q1, _, _, g1, _, hg1bi, _, hq_eq, _⟩
  refine ⟨p1, q1, g1, hg1bi, ?_, hq_eq ▸ hq_prime⟩
  have hdiff : g1 - g0 ∈ Ideal.span {Lpoly} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hq_eq, hg0_eq, sub_self]
  have := P.add_mem (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP) hdiff) hg0_P
  simpa using this

/-! Exact Koszul & Quotient Dimension Bounds -/

lemma dimQuot_span_singleton {u v : ℕ} {g : S} (hg : IsBiHom u v g) (hg0 : g ≠ 0) (a b : ℕ) :
    dimQuot (Ideal.span {g}) a b =
      Module.finrank ℂ (S_deg a b) -
        if u ≤ a ∧ v ≤ b then Module.finrank ℂ (S_deg (a - u) (b - v)) else 0 := by
  have hstep := dimQuot_step (I := ⊥) (by intro f hf _ _; simp at hf; subst hf; ext m; simp [coeff_bihomPart]) hg a b
  have hbot : dimQuot ⊥ a b = Module.finrank ℂ (S_deg a b) := by
    have : I_deg ⊥ a b = ⊥ := by ext f; simp [I_deg]
    rw [dimQuot, this, finrank_bot, Nat.sub_zero]
  have hcol : (⊥ : Ideal S).colon (Ideal.span {g}) = ⊥ := by
    ext f
    rw [mem_colon_span_singleton, Ideal.mem_bot, Ideal.mem_bot]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_right hg0, fun h => by rw [h, zero_mul]⟩
  rw [bot_sup_eq, hbot, hcol] at hstep
  have hbot2 : ∀ x y, dimQuot ⊥ x y = Module.finrank ℂ (S_deg x y) := fun x y => by
    have : I_deg ⊥ x y = ⊥ := by ext f; simp [I_deg]
    rw [dimQuot, this, finrank_bot, Nat.sub_zero]
  split_ifs at hstep ⊢ with h
  · rw [hbot2] at hstep; omega
  · omega

lemma dimQuot_span_pair_coprime {u1 v1 u2 v2 : ℕ} {f1 f2 : S}
    (hf1 : IsBiHom u1 v1 f1) (hf2 : IsBiHom u2 v2 f2)
    (hf10 : f1 ≠ 0) (hcop : ∀ r s : S, r * f2 = s * f1 → f1 ∣ r)
    {a b : ℕ} (ha : u1 + u2 ≤ a) (hb : v1 + v2 ≤ b) :
    (dimQuot (Ideal.span {f1, f2}) a b : ℤ) =
      (Module.finrank ℂ (S_deg a b) : ℤ) -
      (Module.finrank ℂ (S_deg (a - u1) (b - v1)) : ℤ) -
      (Module.finrank ℂ (S_deg (a - u2) (b - v2)) : ℤ) +
      (Module.finrank ℂ (S_deg (a - u1 - u2) (b - v1 - v2)) : ℤ) := by
  have hIbi : IsBiHomIdeal (Ideal.span {f1}) :=
    isBiHomIdeal_span (by rintro _ rfl; exact ⟨u1, v1, hf1⟩)
  have hstep := dimQuot_step hIbi hf2 a b
  have hsup : Ideal.span {f1} ⊔ Ideal.span {f2} = Ideal.span {f1, f2} := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hcol : (Ideal.span {f1}).colon (Ideal.span {f2}) = Ideal.span {f1} := by
    ext r
    rw [mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩; exact hcop r s (by rw [hs, mul_comm])
    · rintro ⟨s, rfl⟩; exact ⟨s * f2, by ring⟩
  rw [hsup, hcol, if_pos ⟨by omega, by omega⟩] at hstep
  have h1 := dimQuot_span_singleton hf1 hf10 a b
  rw [if_pos ⟨by omega, by omega⟩] at h1
  have h2 := dimQuot_span_singleton hf1 hf10 (a - u2) (b - v2)
  rw [if_pos ⟨by omega, by omega⟩] at h2
  have hsub1 : a - u2 - u1 = a - u1 - u2 := by omega
  have hsub2 : b - v2 - v1 = b - v1 - v2 := by omega
  rw [hsub1, hsub2] at h2
  have hle1 : Module.finrank ℂ (S_deg (a - u1) (b - v1)) ≤ Module.finrank ℂ (S_deg a b) := by
    rw [finrank_S_deg, finrank_S_deg]
    exact Nat.mul_le_mul (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  have hle2 : Module.finrank ℂ (S_deg (a - u1 - u2) (b - v1 - v2)) ≤
      Module.finrank ℂ (S_deg (a - u2) (b - v2)) := by
    rw [finrank_S_deg, finrank_S_deg]
    exact Nat.mul_le_mul (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  omega

lemma dimQuot_span_L_P1_P2 {p1 q1 p2 q2 : ℕ} {g1 g2 : S}
    (hg1 : IsBiHom p1 q1 g1) (hg2 : IsBiHom p2 q2 g2)
    (hp1 : Prime (mkA g1)) (hndvd : ¬ mkA g1 ∣ mkA g2)
    {a b : ℕ} (ha : 1 + p1 + p2 ≤ a) (hb : 1 + q1 + q2 ≤ b) :
    (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) =
      (dimQuot (Ideal.span {Lpoly, g1}) a b : ℤ) -
      (dimQuot (Ideal.span {Lpoly, g1}) (a - p2) (b - q2) : ℤ) := by
  have hIbi : IsBiHomIdeal (Ideal.span {Lpoly, g1}) :=
    isBiHomIdeal_span (by rintro _ (rfl | rfl); exact ⟨1, 1, isBiHom_Lpoly⟩; exact ⟨p1, q1, hg1⟩)
  have hstep := dimQuot_step hIbi hg2 a b
  have hsup : Ideal.span {Lpoly, g1} ⊔ Ideal.span {g2} = Ideal.span {Lpoly, g1, g2} := by
    rw [← Ideal.span_union]
    congr 1; ext x; simp [or_comm, or_left_comm]
  have hcol : (Ideal.span {Lpoly, g1}).colon (Ideal.span {g2}) = Ideal.span {Lpoly, g1} := by
    ext r
    rw [mem_colon_span_singleton]
    constructor
    · intro hr
      have hrA : mkA g1 ∣ mkA r * mkA g2 := by
        rw [Ideal.mem_span_pair] at hr
        rcases hr with ⟨c1, c2, hcomb⟩
        refine ⟨mkA c2, ?_⟩
        have h1 : mkA (r * g2) = mkA (c1 * Lpoly + c2 * g1) := congrArg mkA hcomb.symm
        have hL0 : mkA Lpoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simpa [map_add, map_mul, hL0, mul_comm] using h1
      have hdvd : mkA g1 ∣ mkA r := (hp1.dvd_or_dvd hrA).resolve_right hndvd
      rcases hdvd with ⟨qA, hqA⟩
      obtain ⟨q0, rfl⟩ := Ideal.Quotient.mk_surjective qA
      have hdiff : r - g1 * q0 ∈ Ideal.span {Lpoly} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hqA, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨c, hc⟩
      rw [Ideal.mem_span_pair]
      exact ⟨c, q0, by linear_combination -hc⟩
    · intro hr; exact Ideal.mul_mem_right g2 _ hr
  rw [hsup, hcol, if_pos ⟨by omega, by omega⟩] at hstep
  omega

lemma dimQuot_x0_y0 (a b : ℕ) :
    dimQuot (Ideal.span {xVar 0, yVar 0}) a b = (a + 1) * (b + 1) := by
  have hcop : ∀ r s : S, r * yVar 0 = s * xVar 0 → xVar 0 ∣ r := by
    intro r s hrs
    have hp := prime_mvPolynomial_X (Sum.inl 0 : Vars)
    have hdvd : xVar 0 ∣ r * yVar 0 := ⟨s, by rw [hrs, mul_comm]⟩
    refine (hp.dvd_or_dvd hdvd).resolve_right ?_
    intro ⟨q, hq⟩
    have heval := congrArg (MvPolynomial.eval (fun v : Vars =>
      match v with | Sum.inr 0 => (1 : ℂ) | _ => 0)) hq
    simp [xVar, yVar] at heval
  by_cases h : 1 ≤ a ∧ 1 ≤ b
  · have hd := dimQuot_span_pair_coprime (isBiHom_xVar 0) (isBiHom_yVar 0)
      (prime_mvPolynomial_X (Sum.inl 0 : Vars)).ne_zero hcop (a := a) (b := b) (by omega) (by omega)
    simp only [Nat.sub_zero] at hd
    have hmul4 : 4 * (dimQuot (Ideal.span {xVar 0, yVar 0}) a b : ℤ) = 4 * (((a : ℤ) + 1) * ((b : ℤ) + 1)) := by
      have h1 : 4 * (dimQuot (Ideal.span {xVar 0, yVar 0}) a b : ℤ) =
          4 * (Module.finrank ℂ (S_deg a b) : ℤ) -
          4 * (Module.finrank ℂ (S_deg (a - 1) b) : ℤ) -
          4 * (Module.finrank ℂ (S_deg a (b - 1)) : ℤ) +
          4 * (Module.finrank ℂ (S_deg (a - 1) (b - 1)) : ℤ) := by linarith
      rw [h1, finrank_S_deg_int, finrank_S_deg_int, finrank_S_deg_int, finrank_S_deg_int]
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by omega)
      have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [ha1, hb1]
      ring
    have heq : (dimQuot (Ideal.span {xVar 0, yVar 0}) a b : ℤ) = ((a + 1) * (b + 1) : ℕ) := by
      push_cast; linarith
    exact Nat.cast_injective heq
  · rcases (by omega : a = 0 ∨ b = 0) with rfl | rfl
    · have h1 := dimQuot_step (I := ⊥) (by intro f hf _ _; simp at hf; subst hf; ext m; simp [coeff_bihomPart]) (isBiHom_xVar 0) 0 b
      have h2 := dimQuot_step (isBiHomIdeal_span (by rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨1, 0, isBiHom_xVar 0⟩)) (isBiHom_yVar 0) 0 b
      have hsup : Ideal.span {xVar 0} ⊔ Ideal.span {yVar 0} = Ideal.span {xVar 0, yVar 0} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [bot_sup_eq, if_neg (by omega), add_zero] at h1
      have hbot : ∀ y, dimQuot ⊥ 0 y = Module.finrank ℂ (S_deg 0 y) := fun y => by
        have : I_deg ⊥ 0 y = ⊥ := by ext f; simp [I_deg]
        rw [dimQuot, this, finrank_bot, Nat.sub_zero]
      rw [hbot] at h1
      have hcol : (Ideal.span {xVar 0}).colon (Ideal.span {yVar 0}) = Ideal.span {xVar 0} := by
        ext r; rw [mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        exact ⟨fun ⟨s, hs⟩ => hcop r s (by rw [hs, mul_comm]), fun ⟨s, hs⟩ => ⟨s * yVar 0, by rw [hs]; ring⟩⟩
      rw [hsup, hcol] at h2
      by_cases hb0 : b = 0
      · subst hb0
        rw [if_neg (by omega), add_zero] at h2
        rw [← h2, ← h1, finrank_S_deg]
      · rw [if_pos ⟨by omega, by omega⟩] at h2
        have h1' := dimQuot_step (I := ⊥) (by intro f hf _ _; simp at hf; subst hf; ext m; simp [coeff_bihomPart]) (isBiHom_xVar 0) 0 (b - 1)
        rw [bot_sup_eq, if_neg (by omega), add_zero, hbot] at h1'
        rw [← h1, ← h1', finrank_S_deg, finrank_S_deg] at h2
        have h4 : 2 * ((b + 1) * (b + 2) / 2) = (b + 1) * (b + 2) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self (b + 1)).two_dvd
        have h4' : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
        have hb1 : b - 1 + 1 = b := by omega
        have hb2 : b - 1 + 2 = b + 1 := by omega
        simp only [Nat.sub_zero, zero_add, Nat.reduceMul, Nat.reduceDiv, one_mul, hb1, hb2] at h2
        nlinarith
    · have h1 := dimQuot_step (I := ⊥) (by intro f hf _ _; simp at hf; subst hf; ext m; simp [coeff_bihomPart]) (isBiHom_xVar 0) a 0
      have h2 := dimQuot_step (isBiHomIdeal_span (by rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨1, 0, isBiHom_xVar 0⟩)) (isBiHom_yVar 0) a 0
      have hsup : Ideal.span {xVar 0} ⊔ Ideal.span {yVar 0} = Ideal.span {xVar 0, yVar 0} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hsup, if_neg (by omega), add_zero] at h2
      rw [← h2]
      have hbot : ∀ x, dimQuot ⊥ x 0 = Module.finrank ℂ (S_deg x 0) := fun x => by
        have : I_deg ⊥ x 0 = ⊥ := by ext f; simp [I_deg]
        rw [dimQuot, this, finrank_bot, Nat.sub_zero]
      have hcol : (⊥ : Ideal S).colon (Ideal.span {xVar 0}) = ⊥ := by
        ext r; rw [mem_colon_span_singleton, Ideal.mem_bot, Ideal.mem_bot]
        exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (prime_mvPolynomial_X (Sum.inl 0 : Vars)).ne_zero,
          fun h => by rw [h, zero_mul]⟩
      rw [bot_sup_eq, hcol] at h1
      by_cases ha0 : a = 0
      · subst ha0
        rw [if_neg (by omega), add_zero, hbot, finrank_S_deg] at h1
        simpa using h1.symm
      · rw [if_pos ⟨by omega, by omega⟩, hbot, hbot, finrank_S_deg, finrank_S_deg] at h1
        have h4 : 2 * ((a + 1) * (a + 2) / 2) = (a + 1) * (a + 2) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self (a + 1)).two_dvd
        have h4' : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
        have ha1 : a - 1 + 1 = a := by omega
        have ha2 : a - 1 + 2 = a + 1 := by omega
        simp only [Nat.sub_zero, zero_add, Nat.reduceMul, Nat.reduceDiv, mul_one, ha1, ha2] at h1
        nlinarith

lemma isPrime_span_x0_y0 : (Ideal.span {xVar 0, yVar 0}).IsPrime := by
  let φ : S →+* MvPolynomial (Fin 4) ℂ := MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
    match v with
    | Sum.inl 0 => 0
    | Sum.inl 1 => MvPolynomial.X 0
    | Sum.inl 2 => MvPolynomial.X 1
    | Sum.inr 0 => 0
    | Sum.inr 1 => MvPolynomial.X 2
    | Sum.inr 2 => MvPolynomial.X 3)
  have hker : RingHom.ker φ = Ideal.span {xVar 0, yVar 0} := by
    apply le_antisymm
    · intro f hf
      have hf0 : φ f = 0 := hf
      have hsum : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := f.as_sum
      rw [hsum]
      apply Ideal.sum_mem
      intro m hm
      by_cases h0 : m (Sum.inl 0) ≠ 0 ∨ m (Sum.inr 0) ≠ 0
      · rcases h0 with hx | hy
        · have hdvd : xVar 0 ∣ MvPolynomial.monomial m (f.coeff m) := by
            refine ⟨MvPolynomial.monomial (m - Finsupp.single (Sum.inl 0) 1) (f.coeff m), ?_⟩
            rw [xVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            rw [show Finsupp.single (Sum.inl 0) 1 + (m - Finsupp.single (Sum.inl 0) 1) = m by
              ext v
              by_cases hv : v = (Sum.inl 0 : Vars)
              · subst hv; simp; omega
              · simp [hv]]
          rcases hdvd with ⟨q, hq⟩
          rw [hq]; exact Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inl rfl))
        · have hdvd : yVar 0 ∣ MvPolynomial.monomial m (f.coeff m) := by
            refine ⟨MvPolynomial.monomial (m - Finsupp.single (Sum.inr 0) 1) (f.coeff m), ?_⟩
            rw [yVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            rw [show Finsupp.single (Sum.inr 0) 1 + (m - Finsupp.single (Sum.inr 0) 1) = m by
              ext v
              by_cases hv : v = (Sum.inr 0 : Vars)
              · subst hv; simp; omega
              · simp [hv]]
          rcases hdvd with ⟨q, hq⟩
          rw [hq]; exact Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inr rfl))
      · exfalso
        push Not at h0
        rcases h0 with ⟨hx0, hy0⟩
        -- The image of m under φ has distinct monomial from all other terms without x0, y0
        let m4 : Fin 4 →₀ ℕ :=
          Finsupp.single 0 (m (Sum.inl 1)) + Finsupp.single 1 (m (Sum.inl 2)) +
          Finsupp.single 2 (m (Sum.inr 1)) + Finsupp.single 3 (m (Sum.inr 2))
        have hcoeff : (φ f).coeff m4 = f.coeff m := by
          conv_lhs => rw [hsum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial]
            have hprod : m.prod (fun v k => (match v with
                | Sum.inl 0 => (0 : MvPolynomial (Fin 4) ℂ)
                | Sum.inl 1 => MvPolynomial.X 0
                | Sum.inl 2 => MvPolynomial.X 1
                | Sum.inr 0 => 0
                | Sum.inr 1 => MvPolynomial.X 2
                | Sum.inr 2 => MvPolynomial.X 3) ^ k) = MvPolynomial.monomial m4 1 := by
              rw [Finsupp.prod_fintype m _ (fun _ => pow_zero _)]
              simp only [Fintype.prod_sum_type, Fin.prod_univ_three,
                hx0, hy0, pow_zero, one_mul, m4]
              simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul,
                Finsupp.smul_single, smul_eq_mul, mul_one]
              rw [← add_assoc]
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro k hk hkm
            simp only [φ, MvPolynomial.eval₂Hom_monomial]
            by_cases hk0 : k (Sum.inl 0) ≠ 0 ∨ k (Sum.inr 0) ≠ 0
            · have hzero : k.prod (fun v n => (match v with
                  | Sum.inl 0 => (0 : MvPolynomial (Fin 4) ℂ)
                  | Sum.inl 1 => MvPolynomial.X 0
                  | Sum.inl 2 => MvPolynomial.X 1
                  | Sum.inr 0 => 0
                  | Sum.inr 1 => MvPolynomial.X 2
                  | Sum.inr 2 => MvPolynomial.X 3) ^ n) = 0 := by
                rw [Finsupp.prod_fintype k _ (fun _ => pow_zero _)]
                simp only [Fintype.prod_sum_type, Fin.prod_univ_three]
                rcases hk0 with h | h <;> simp [zero_pow h]
              rw [hzero, mul_zero, MvPolynomial.coeff_zero]
            · push Not at hk0
              rcases hk0 with ⟨hkx, hky⟩
              let k4 : Fin 4 →₀ ℕ :=
                Finsupp.single 0 (k (Sum.inl 1)) + Finsupp.single 1 (k (Sum.inl 2)) +
                Finsupp.single 2 (k (Sum.inr 1)) + Finsupp.single 3 (k (Sum.inr 2))
              have hprod : k.prod (fun v n => (match v with
                  | Sum.inl 0 => (0 : MvPolynomial (Fin 4) ℂ)
                  | Sum.inl 1 => MvPolynomial.X 0
                  | Sum.inl 2 => MvPolynomial.X 1
                  | Sum.inr 0 => 0
                  | Sum.inr 1 => MvPolynomial.X 2
                  | Sum.inr 2 => MvPolynomial.X 3) ^ n) = MvPolynomial.monomial k4 1 := by
                rw [Finsupp.prod_fintype k _ (fun _ => pow_zero _)]
                simp only [Fintype.prod_sum_type, Fin.prod_univ_three, hkx, hky, pow_zero, one_mul, k4]
                simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul,
                  Finsupp.smul_single, smul_eq_mul, mul_one]
                rw [← add_assoc]
              rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq4
              apply hkm
              ext v
              rcases v with i | j
              · fin_cases i
                · exact hkx.trans hx0.symm
                · have := congrArg (fun f => f 0) heq4; simpa [k4, m4] using this
                · have := congrArg (fun f => f 1) heq4; simpa [k4, m4] using this
              · fin_cases j
                · exact hky.trans hy0.symm
                · have := congrArg (fun f => f 2) heq4; simpa [k4, m4] using this
                · have := congrArg (fun f => f 3) heq4; simpa [k4, m4] using this
          · intro h; exact absurd hm h
        rw [hf0, MvPolynomial.coeff_zero] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [φ, xVar, yVar]
  have hp := RingHom.ker_isPrime φ
  rwa [hker] at hp

/-! Asymptotic Linear Functional Psi and Core Algebraic Contradiction -/

def Psi (f : ℕ → ℕ → ℕ) (t : ℕ) : ℤ :=
  3 * (f (2 * t) t : ℤ) + 3 * (f t (2 * t) : ℤ) - 13 * (f t t : ℤ)

def IsLinearBound (g : ℕ → ℤ) : Prop :=
  ∃ C D T : ℕ, ∀ t ≥ T, |g t| ≤ (C : ℤ) * t + D

lemma isLinearBound_zero : IsLinearBound (fun _ => 0) :=
  ⟨0, 0, 0, fun _ _ => by simp⟩

lemma isLinearBound_add {g1 g2 : ℕ → ℤ} (h1 : IsLinearBound g1) (h2 : IsLinearBound g2) :
    IsLinearBound (fun t => g1 t + g2 t) := by
  rcases h1 with ⟨C1, D1, T1, h1⟩
  rcases h2 with ⟨C2, D2, T2, h2⟩
  refine ⟨C1 + C2, D1 + D2, max T1 T2, fun t ht => ?_⟩
  have a1 := h1 t (le_trans (le_max_left _ _) ht)
  have a2 := h2 t (le_trans (le_max_right _ _) ht)
  have htri := abs_add_le (g1 t) (g2 t)
  push_cast; linarith

lemma isLinearBound_of_nat_linear {f : ℕ → ℕ → ℕ} {u v : ℕ}
    (hf : ∃ C D T : ℕ, ∀ a b, T ≤ a → T ≤ b → (f a b : ℤ) ≤ (C : ℤ) * (a + b) + D) :
    IsLinearBound (fun t => Psi (fun a b => if u ≤ a ∧ v ≤ b then f (a - u) (b - v) else 0) t) := by
  rcases hf with ⟨C, D, T, hf⟩
  refine ⟨57 * C, 19 * D, T + u + v, fun t ht => ?_⟩
  unfold Psi
  dsimp only
  have h1 : u ≤ 2 * t ∧ v ≤ t := ⟨by omega, by omega⟩
  have h2 : u ≤ t ∧ v ≤ 2 * t := ⟨by omega, by omega⟩
  have h3 : u ≤ t ∧ v ≤ t := ⟨by omega, by omega⟩
  rw [if_pos h1, if_pos h2, if_pos h3]
  have b1 := hf (2 * t - u) (t - v) (by omega) (by omega)
  have b2 := hf (t - u) (2 * t - v) (by omega) (by omega)
  have b3 := hf (t - u) (t - v) (by omega) (by omega)
  have z1 : (0 : ℤ) ≤ (f (2 * t - u) (t - v) : ℤ) := Nat.cast_nonneg _
  have z2 : (0 : ℤ) ≤ (f (t - u) (2 * t - v) : ℤ) := Nat.cast_nonneg _
  have z3 : (0 : ℤ) ≤ (f (t - u) (t - v) : ℤ) := Nat.cast_nonneg _
  have le1 : ((2 * t - u : ℕ) : ℤ) + ((t - v : ℕ) : ℤ) ≤ 3 * (t : ℤ) := by omega
  have le2 : ((t - u : ℕ) : ℤ) + ((2 * t - v : ℕ) : ℤ) ≤ 3 * (t : ℤ) := by omega
  have le3 : ((t - u : ℕ) : ℤ) + ((t - v : ℕ) : ℤ) ≤ 3 * (t : ℤ) := by omega
  have hC : (0 : ℤ) ≤ C := Nat.cast_nonneg _
  have m1 : (C : ℤ) * (((2 * t - u : ℕ) : ℤ) + ((t - v : ℕ) : ℤ)) ≤ (C : ℤ) * (3 * (t : ℤ)) :=
    mul_le_mul_of_nonneg_left le1 hC
  have m2 : (C : ℤ) * (((t - u : ℕ) : ℤ) + ((2 * t - v : ℕ) : ℤ)) ≤ (C : ℤ) * (3 * (t : ℤ)) :=
    mul_le_mul_of_nonneg_left le2 hC
  have m3 : (C : ℤ) * (((t - u : ℕ) : ℤ) + ((t - v : ℕ) : ℤ)) ≤ (C : ℤ) * (3 * (t : ℤ)) :=
    mul_le_mul_of_nonneg_left le3 hC
  rw [abs_le]
  push_cast
  constructor <;> linarith

def polyP (a b : ℤ) : ℤ := (a + 1) * (a + 2) * (b + 1) * (b + 2)

lemma psi_span_F1_F2_linear {d1 d2 : ℕ} {F1 F2 : S}
    (hF1 : IsBiHom d1 d1 F1) (hF2 : IsBiHom d2 d2 F2)
    (hF10 : F1 ≠ 0) (hcop : ∀ r s : S, r * F2 = s * F1 → F1 ∣ r) :
    IsLinearBound (Psi (dimQuot (Ideal.span {F1, F2}))) := by
  let c1 : ℤ := 48 * (d1 : ℤ) ^ 2 * d2 + 48 * d1 * d2 ^ 2 - 144 * d1 * d2
  let c0 : ℤ := -28 * (d1 : ℤ) ^ 3 * d2 - 42 * d1 ^ 2 * d2 ^ 2 + 126 * d1 ^ 2 * d2 -
    28 * d1 * d2 ^ 3 + 126 * d1 * d2 ^ 2 - 182 * d1 * d2
  refine ⟨c1.natAbs, c0.natAbs, d1 + d2, fun t ht => ?_⟩
  have eq1 := dimQuot_span_pair_coprime hF1 hF2 hF10 hcop (a := 2 * t) (b := t) (by omega) (by omega)
  have eq2 := dimQuot_span_pair_coprime hF1 hF2 hF10 hcop (a := t) (b := 2 * t) (by omega) (by omega)
  have eq3 := dimQuot_span_pair_coprime hF1 hF2 hF10 hcop (a := t) (b := t) (by omega) (by omega)
  have h4 : 4 * Psi (dimQuot (Ideal.span {F1, F2})) t = c1 * (t : ℤ) + c0 := by
    unfold Psi
    have hmul : 4 * (3 * (dimQuot (Ideal.span {F1, F2}) (2 * t) t : ℤ) +
        3 * (dimQuot (Ideal.span {F1, F2}) t (2 * t) : ℤ) -
        13 * (dimQuot (Ideal.span {F1, F2}) t t : ℤ)) =
        3 * (4 * (dimQuot (Ideal.span {F1, F2}) (2 * t) t : ℤ)) +
        3 * (4 * (dimQuot (Ideal.span {F1, F2}) t (2 * t) : ℤ)) -
        13 * (4 * (dimQuot (Ideal.span {F1, F2}) t t : ℤ)) := by ring
    rw [hmul, eq1, eq2, eq3]
    simp only [mul_add, mul_sub, finrank_S_deg_int]
    have hcast : ∀ n k : ℕ, k ≤ n → ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := fun n k h => Nat.cast_sub h
    simp only [hcast t d1 (by omega),
      hcast (2 * t) d2 (by omega), hcast t d2 (by omega),
      hcast (2 * t - d1) d2 (by omega), hcast (t - d1) d2 (by omega),
      hcast (2 * t) d1 (by omega), Nat.cast_mul, Nat.cast_ofNat]
    simp only [c1, c0]
    ring
  have hle1 : |c1| ≤ (c1.natAbs : ℤ) := by simp
  have hle0 : |c0| ≤ (c0.natAbs : ℤ) := by simp
  have habs : |4 * Psi (dimQuot (Ideal.span {F1, F2})) t| ≤ (c1.natAbs : ℤ) * t + c0.natAbs := by
    rw [h4]
    have ht0 : |(t : ℤ)| = (t : ℤ) := abs_of_nonneg (Nat.cast_nonneg t)
    calc |c1 * (t : ℤ) + c0| ≤ |c1 * (t : ℤ)| + |c0| := abs_add_le _ _
      _ = |c1| * |(t : ℤ)| + |c0| := by rw [abs_mul]
      _ = |c1| * (t : ℤ) + |c0| := by rw [ht0]
      _ ≤ (c1.natAbs : ℤ) * (t : ℤ) + c0.natAbs := by nlinarith
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)] at habs
  have hnonneg : (0 : ℤ) ≤ |Psi (dimQuot (Ideal.span {F1, F2})) t| := abs_nonneg _
  linarith

lemma psi_shifted_L_P1_linear {p q u v : ℕ} {g : S}
    (hg : IsBiHom p q g) (hndvd : ¬ Lpoly ∣ g) :
    IsLinearBound (fun t => Psi (fun a b =>
      if u ≤ a ∧ v ≤ b then dimQuot (Ideal.span {Lpoly, g}) (a - u) (b - v) else 0) t) := by
  have hcop : ∀ r s : S, r * g = s * Lpoly → Lpoly ∣ r := fun r s hrs =>
    (prime_Lpoly.dvd_or_dvd ⟨s, by rw [hrs, mul_comm]⟩).resolve_right hndvd
  let c1 : ℤ := 8 * (p : ℤ) ^ 2 + 32 * p * q + 16 * p * u + 32 * p * v - 48 * p +
    8 * q ^ 2 + 32 * q * u + 16 * q * v - 48 * q
  let c0 : ℤ := -14 * (p : ℤ) ^ 2 * q - 14 * p ^ 2 * v + 14 * p ^ 2 - 14 * p * q ^ 2 -
    28 * p * q * u - 28 * p * q * v + 56 * p * q - 28 * p * u * v + 28 * p * u -
    14 * p * v ^ 2 + 56 * p * v - 42 * p - 14 * q ^ 2 * u + 14 * q ^ 2 -
    14 * q * u ^ 2 - 28 * q * u * v + 56 * q * u + 28 * q * v - 42 * q
  refine ⟨c1.natAbs, c0.natAbs, 1 + p + q + u + v, fun t ht => ?_⟩
  have eq1 := dimQuot_span_pair_coprime isBiHom_Lpoly hg prime_Lpoly.ne_zero hcop
    (a := 2 * t - u) (b := t - v) (by omega) (by omega)
  have eq2 := dimQuot_span_pair_coprime isBiHom_Lpoly hg prime_Lpoly.ne_zero hcop
    (a := t - u) (b := 2 * t - v) (by omega) (by omega)
  have eq3 := dimQuot_span_pair_coprime isBiHom_Lpoly hg prime_Lpoly.ne_zero hcop
    (a := t - u) (b := t - v) (by omega) (by omega)
  have h4 : 4 * Psi (fun a b =>
      if u ≤ a ∧ v ≤ b then dimQuot (Ideal.span {Lpoly, g}) (a - u) (b - v) else 0) t =
      c1 * (t : ℤ) + c0 := by
    unfold Psi
    dsimp only
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
    have hmul : 4 * (3 * (dimQuot (Ideal.span {Lpoly, g}) (2 * t - u) (t - v) : ℤ) +
        3 * (dimQuot (Ideal.span {Lpoly, g}) (t - u) (2 * t - v) : ℤ) -
        13 * (dimQuot (Ideal.span {Lpoly, g}) (t - u) (t - v) : ℤ)) =
        3 * (4 * (dimQuot (Ideal.span {Lpoly, g}) (2 * t - u) (t - v) : ℤ)) +
        3 * (4 * (dimQuot (Ideal.span {Lpoly, g}) (t - u) (2 * t - v) : ℤ)) -
        13 * (4 * (dimQuot (Ideal.span {Lpoly, g}) (t - u) (t - v) : ℤ)) := by ring
    rw [hmul, eq1, eq2, eq3]
    simp only [mul_add, mul_sub, finrank_S_deg_int]
    have hcast : ∀ n k : ℕ, k ≤ n → ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := fun n k h => Nat.cast_sub h
    simp only [hcast (2 * t - u) 1 (by omega), hcast (t - v) 1 (by omega),
      hcast (t - u) 1 (by omega), hcast (2 * t - v) 1 (by omega),
      hcast (2 * t - u) p (by omega), hcast (t - v) q (by omega),
      hcast (t - u) p (by omega), hcast (2 * t - v) q (by omega),
      hcast (2 * t - u - 1) p (by omega), hcast (t - v - 1) q (by omega),
      hcast (t - u - 1) p (by omega), hcast (2 * t - v - 1) q (by omega),
      hcast (2 * t) u (by omega), hcast t v (by omega),
      hcast t u (by omega), hcast (2 * t) v (by omega),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp only [c1, c0]
    ring
  have habs : |4 * Psi (fun a b =>
      if u ≤ a ∧ v ≤ b then dimQuot (Ideal.span {Lpoly, g}) (a - u) (b - v) else 0) t| ≤
      (c1.natAbs : ℤ) * t + c0.natAbs := by
    rw [h4]
    calc |c1 * (t : ℤ) + c0| ≤ |c1 * (t : ℤ)| + |c0| := abs_add_le _ _
      _ = |c1| * (t : ℤ) + |c0| := by
        have ht0 : |(t : ℤ)| = (t : ℤ) := abs_of_nonneg (Nat.cast_nonneg t)
        rw [abs_mul, ht0]
      _ ≤ (c1.natAbs : ℤ) * (t : ℤ) + c0.natAbs := by
        have h1 : |c1| ≤ (c1.natAbs : ℤ) := by simp
        have h2 : |c0| ≤ (c0.natAbs : ℤ) := by simp
        nlinarith
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)] at habs
  have hnonneg : (0 : ℤ) ≤ |Psi (fun a b => if u ≤ a ∧ v ≤ b then dimQuot (Ideal.span {Lpoly, g}) (a - u) (b - v) else 0) t| := abs_nonneg _
  dsimp only
  linarith

lemma dimQuot_L_P1_P2_linear {p1 q1 p2 q2 : ℕ} {g1 g2 : S}
    (hg1 : IsBiHom p1 q1 g1) (hg2 : IsBiHom p2 q2 g2)
    (hp1 : Prime (mkA g1)) (hndvd : ¬ mkA g1 ∣ mkA g2) :
    ∃ C D T : ℕ, ∀ a b, T ≤ a → T ≤ b →
      (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) ≤ (C : ℤ) * (a + b) + D := by
  have hndvdL : ¬ Lpoly ∣ g1 := by
    intro h
    have : mkA g1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    exact hp1.ne_zero this
  have hcop : ∀ r s : S, r * g1 = s * Lpoly → Lpoly ∣ r := fun r s hrs =>
    (prime_Lpoly.dvd_or_dvd ⟨s, by rw [hrs, mul_comm]⟩).resolve_right hndvdL
  let cA : ℤ := 4 * (p1 : ℤ) * q2 + 4 * p2 * q1 + 4 * q1 * q2
  let cB : ℤ := 4 * (p1 : ℤ) * p2 + 4 * p1 * q2 + 4 * p2 * q1
  let c0 : ℤ := -2 * (p1 : ℤ) ^ 2 * q2 - 4 * p1 * p2 * q1 - 4 * p1 * p2 * q2 + 4 * p1 * p2 -
    4 * p1 * q1 * q2 - 2 * p1 * q2 ^ 2 + 8 * p1 * q2 - 2 * p2 ^ 2 * q1 -
    2 * p2 * q1 ^ 2 - 4 * p2 * q1 * q2 + 8 * p2 * q1 + 4 * q1 * q2
  refine ⟨cA.natAbs + cB.natAbs, c0.natAbs, 1 + p1 + q1 + p2 + q2, fun a b ha hb => ?_⟩
  have hstep := dimQuot_span_L_P1_P2 hg1 hg2 hp1 hndvd (a := a) (b := b) (by omega) (by omega)
  have eq1 := dimQuot_span_pair_coprime isBiHom_Lpoly hg1 prime_Lpoly.ne_zero hcop
    (a := a) (b := b) (by omega) (by omega)
  have eq2 := dimQuot_span_pair_coprime isBiHom_Lpoly hg1 prime_Lpoly.ne_zero hcop
    (a := a - p2) (b := b - q2) (by omega) (by omega)
  have h4 : 4 * (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) =
      cA * (a : ℤ) + cB * (b : ℤ) + c0 := by
    have : 4 * (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) =
        4 * (dimQuot (Ideal.span {Lpoly, g1}) a b : ℤ) -
        4 * (dimQuot (Ideal.span {Lpoly, g1}) (a - p2) (b - q2) : ℤ) := by omega
    rw [this, eq1, eq2]
    simp only [mul_add, mul_sub, finrank_S_deg_int]
    have hcast : ∀ n k : ℕ, k ≤ n → ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := fun n k h => Nat.cast_sub h
    simp only [hcast a 1 (by omega), hcast b 1 (by omega),
      hcast a p1 (by omega), hcast b q1 (by omega),
      hcast (a - 1) p1 (by omega), hcast (b - 1) q1 (by omega),
      hcast (a - p2) 1 (by omega), hcast (b - q2) 1 (by omega),
      hcast (a - p2) p1 (by omega), hcast (b - q2) q1 (by omega),
      hcast (a - p2 - 1) p1 (by omega), hcast (b - q2 - 1) q1 (by omega),
      hcast a p2 (by omega), hcast b q2 (by omega), Nat.cast_one]
    simp only [cA, cB, c0]
    ring
  have hnonneg : (0 : ℤ) ≤ (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) := Nat.cast_nonneg _
  have hleA : cA ≤ (cA.natAbs : ℤ) := Int.le_natAbs
  have hleB : cB ≤ (cB.natAbs : ℤ) := Int.le_natAbs
  have hle0 : c0 ≤ (c0.natAbs : ℤ) := Int.le_natAbs
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hbound_int : cA * (a : ℤ) + cB * (b : ℤ) + c0 ≤
      ((cA.natAbs : ℤ) + (cB.natAbs : ℤ)) * ((a : ℤ) + (b : ℤ)) + (c0.natAbs : ℤ) := by
    nlinarith
  have hgoal4 : 4 * (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) ≤
      4 * (((cA.natAbs + cB.natAbs : ℕ) : ℤ) * ((a : ℤ) + (b : ℤ)) + (c0.natAbs : ℤ)) := by
    rw [h4]
    have hnn : (0 : ℤ) ≤ ((cA.natAbs : ℤ) + (cB.natAbs : ℤ)) * ((a : ℤ) + (b : ℤ)) + (c0.natAbs : ℤ) := by
      positivity
    have hcast_ab : ((cA.natAbs + cB.natAbs : ℕ) : ℤ) = (cA.natAbs : ℤ) + (cB.natAbs : ℤ) := Nat.cast_add _ _
    rw [hcast_ab]
    linarith
  linarith

lemma psi_prime_containing_L_linear {P : Ideal S} (hPprime : P.IsPrime) (hPbi : IsBiHomIdeal P)
    (hLP : Lpoly ∈ P) (hPne : P ≠ Ideal.span {Lpoly}) (u v : ℕ) :
    IsLinearBound (fun t => Psi (fun a b =>
      if u ≤ a ∧ v ≤ b then dimQuot P (a - u) (b - v) else 0) t) := by
  rcases exists_bihom_prime_in_A hPprime hPbi hLP hPne with ⟨p1, q1, g1, hg1, hg1P, hp1⟩
  have hsub : Ideal.span {Lpoly, g1} ≤ P := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl); exact hLP; exact hg1P
  by_cases heq : P = Ideal.span {Lpoly, g1}
  · rw [heq]
    have hndvdL : ¬ Lpoly ∣ g1 := fun h =>
      hp1.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
    exact psi_shifted_L_P1_linear hg1 hndvdL
  · have hnotle : ¬ P ≤ Ideal.span {Lpoly, g1} := fun h => heq (le_antisymm h hsub)
    rcases SetLike.not_le_iff_exists.mp hnotle with ⟨f, hfP, hfnot⟩
    have hex : ∃ d ∈ f.support.image (fun m => (xdeg m, ydeg m)),
        bihomPart d.1 d.2 f ∉ Ideal.span {Lpoly, g1} := by
      by_contra hall; push Not at hall
      apply hfnot; rw [← sum_bihomPart f]; exact Ideal.sum_mem _ hall
    rcases hex with ⟨⟨p2, q2⟩, _, hg2not⟩
    set g2 := bihomPart p2 q2 f
    have hg2P : g2 ∈ P := hPbi f hfP p2 q2
    have hg2bi : IsBiHom p2 q2 g2 := isBiHom_bihomPart p2 q2 f
    have hndvd : ¬ mkA g1 ∣ mkA g2 := by
      rintro ⟨qA, hqA⟩
      obtain ⟨q0, rfl⟩ := Ideal.Quotient.mk_surjective qA
      have hdiff : g2 - g1 * q0 ∈ Ideal.span {Lpoly} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hqA, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨c, hc⟩
      apply hg2not
      rw [Ideal.mem_span_pair]
      exact ⟨c, q0, by linear_combination -hc⟩
    have hsub3 : Ideal.span {Lpoly, g1, g2} ≤ P := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact hLP
      · exact hg1P
      · exact hg2P
    rcases dimQuot_L_P1_P2_linear hg1 hg2bi hp1 hndvd with ⟨C, D, T, hbound⟩
    apply isLinearBound_of_nat_linear
    refine ⟨C, D, T, fun a b ha hb => ?_⟩
    have hmono : (dimQuot P a b : ℤ) ≤ (dimQuot (Ideal.span {Lpoly, g1, g2}) a b : ℤ) :=
      Nat.cast_le.mpr (dimQuot_mono hsub3 a b)
    exact le_trans hmono (hbound a b ha hb)

lemma psi_prime_strict_above_x0_y0_linear {P : Ideal S} (hPbi : IsBiHomIdeal P)
    (hxy : Ideal.span {xVar 0, yVar 0} ≤ P) (hne : P ≠ Ideal.span {xVar 0, yVar 0}) (u v : ℕ) :
    IsLinearBound (fun t => Psi (fun a b =>
      if u ≤ a ∧ v ≤ b then dimQuot P (a - u) (b - v) else 0) t) := by
  have hnotle : ¬ P ≤ Ideal.span {xVar 0, yVar 0} := fun h => hne (le_antisymm h hxy)
  rcases SetLike.not_le_iff_exists.mp hnotle with ⟨f, hfP, hfnot⟩
  have hex : ∃ d ∈ f.support.image (fun m => (xdeg m, ydeg m)),
      bihomPart d.1 d.2 f ∉ Ideal.span {xVar 0, yVar 0} := by
    by_contra hall; push Not at hall
    apply hfnot; rw [← sum_bihomPart f]; exact Ideal.sum_mem _ hall
  rcases hex with ⟨⟨r, s⟩, _, hgnot⟩
  set g := bihomPart r s f
  have hgP : g ∈ P := hPbi f hfP r s
  have hgbi : IsBiHom r s g := isBiHom_bihomPart r s f
  have hsub : Ideal.span {xVar 0, yVar 0} ⊔ Ideal.span {g} ≤ P :=
    sup_le hxy (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgP))
  have hIbi : IsBiHomIdeal (Ideal.span {xVar 0, yVar 0}) :=
    isBiHomIdeal_span (by rintro _ (rfl | rfl); exact ⟨1, 0, isBiHom_xVar 0⟩; exact ⟨0, 1, isBiHom_yVar 0⟩)
  have hcol : (Ideal.span {xVar 0, yVar 0}).colon (Ideal.span {g}) = Ideal.span {xVar 0, yVar 0} := by
    ext q
    rw [mem_colon_span_singleton]
    exact ⟨fun h => (isPrime_span_x0_y0.mem_or_mem h).resolve_right hgnot,
      fun h => Ideal.mul_mem_right g _ h⟩
  apply isLinearBound_of_nat_linear
  refine ⟨r + s, r + s + 1, r + s, fun a b ha hb => ?_⟩
  have hstep := dimQuot_step hIbi hgbi a b
  rw [hcol, if_pos ⟨by omega, by omega⟩, dimQuot_x0_y0, dimQuot_x0_y0] at hstep
  have hmono : dimQuot P a b ≤ dimQuot (Ideal.span {xVar 0, yVar 0} ⊔ Ideal.span {g}) a b :=
    dimQuot_mono hsub a b
  have hle : (dimQuot (Ideal.span {xVar 0, yVar 0} ⊔ Ideal.span {g}) a b : ℤ) =
      ((a : ℤ) + 1) * ((b : ℤ) + 1) - ((a : ℤ) - r + 1) * ((b : ℤ) - s + 1) := by
    have hcast1 : ((a - r : ℕ) : ℤ) = (a : ℤ) - r := Nat.cast_sub (by omega)
    have hcast2 : ((b - s : ℕ) : ℤ) = (b : ℤ) - s := Nat.cast_sub (by omega)
    zify [hcast1, hcast2] at hstep
    linarith
  have hdiff : ((a : ℤ) + 1) * ((b : ℤ) + 1) - ((a : ℤ) - r + 1) * ((b : ℤ) - s + 1) ≤
      ((r + s : ℕ) : ℤ) * ((a : ℤ) + b) + ((r + s + 1 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have hm : (dimQuot P a b : ℤ) ≤ _ := Nat.cast_le.mpr hmono
  linarith

lemma psi_shifted_x0_y0 (u v : ℕ) :
    ∃ C D T : ℕ, ∀ t ≥ T,
      Psi (fun a b => if u ≤ a ∧ v ≤ b then dimQuot (Ideal.span {xVar 0, yVar 0}) (a - u) (b - v) else 0) t
        ≤ -(t : ℤ) ^ 2 + (C : ℤ) * t + D := by
  let c1 : ℤ := 4 * (u : ℤ) + 4 * v - 8
  let c0 : ℤ := -7 * (u : ℤ) * v + 7 * u + 7 * v - 7
  refine ⟨c1.natAbs, c0.natAbs, u + v, fun t ht => ?_⟩
  unfold Psi
  dsimp only
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
    dimQuot_x0_y0, dimQuot_x0_y0, dimQuot_x0_y0]
  have hcast : ∀ n k : ℕ, k ≤ n → ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := fun n k h => Nat.cast_sub h
  have heq : 3 * (((2 * t - u + 1) * (t - v + 1) : ℕ) : ℤ) +
      3 * (((t - u + 1) * (2 * t - v + 1) : ℕ) : ℤ) -
      13 * (((t - u + 1) * (t - v + 1) : ℕ) : ℤ) = -(t : ℤ) ^ 2 + c1 * (t : ℤ) + c0 := by
    push_cast
    rw [hcast (2 * t) u (by omega), hcast t v (by omega), hcast t u (by omega), hcast (2 * t) v (by omega)]
    simp only [c1, c0]
    push_cast
    ring
  rw [heq]
  have h1 : c1 ≤ (c1.natAbs : ℤ) := Int.le_natAbs
  have h2 : c0 ≤ (c0.natAbs : ℤ) := Int.le_natAbs
  nlinarith

lemma psi_list_sum (L : List (Ideal S × ℕ × ℕ)) (t : ℕ) :
    Psi (fun a b => (L.map (fun p => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0)).sum) t =
    (L.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum := by
  induction L with
  | nil => simp [Psi]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    unfold Psi
    push_cast
    ring

/-! The Core Algebraic Contradiction -/

theorem core_alg_contradiction {d1 d2 : ℕ} {F1 F2 : S}
    (hF1 : IsBiHom d1 d1 F1) (hF2 : IsBiHom d2 d2 F2)
    (hF10 : F1 ≠ 0) (hL1 : ¬ Lpoly ∣ F1)
    (hcop : ∀ r s : S, r * F2 = s * F1 → F1 ∣ r)
    (hF1_in : F1 ∈ Ideal.span {xVar 0, yVar 0})
    (hF2_in : F2 ∈ Ideal.span {xVar 0, yVar 0})
    (hpow : ∃ k : ℕ, Lpoly ^ k * xVar 0 ^ k ∈ Ideal.span {F1, F2} ∧
                     Lpoly ^ k * yVar 0 ^ k ∈ Ideal.span {F1, F2}) : False := by
  set I0 := Ideal.span {F1, F2}
  have hI0bi : IsBiHomIdeal I0 :=
    isBiHomIdeal_span (by rintro _ (rfl | rfl); exact ⟨d1, d1, hF1⟩; exact ⟨d2, d2, hF2⟩)
  -- Stabilize ascending chain I_n = I0.colon (span {Lpoly ^ n})
  let chain : ℕ → Ideal S := fun n => I0.colon (Ideal.span {Lpoly ^ n})
  have hmono : Monotone chain := by
    intro m n hmn f hf
    rw [mem_colon_span_singleton] at hf ⊢
    have hpow_eq : Lpoly ^ n = Lpoly ^ m * Lpoly ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [hpow_eq, ← mul_assoc]
    exact I0.mul_mem_right _ hf
  -- By Noetherianity, chain stabilizes at some c
  have hstab : ∃ c : ℕ, ∀ n ≥ c, chain n = chain c := by
    let C : Set (Ideal S) := Set.range chain
    rcases set_has_maximal_iff_noetherian.mpr inferInstance C ⟨chain 0, 0, rfl⟩ with ⟨M, ⟨c, rfl⟩, hmax⟩
    refine ⟨c, fun n hn => ?_⟩
    by_contra hne
    exact hmax (chain n) ⟨n, rfl⟩ (lt_of_le_of_ne (hmono hn) (Ne.symm hne))
  rcases hstab with ⟨c, hc⟩
  rcases hpow with ⟨k, hkx, hky⟩
  set N := max c k
  have hN_bi : IsBiHomIdeal (chain N) := isBiHomIdeal_colon_pow hI0bi isBiHom_Lpoly N
  -- Build PrimeChain from I0 to chain N, and from chain N to ⊤
  have hI0_le_N : I0 ≤ chain N := fun f hf => by
    rw [mem_colon_span_singleton]; exact I0.mul_mem_right _ hf
  -- Step-by-step prime chains from chain j to chain (j+1) for 0 ≤ j < N so every prime contains Lpoly!
  have hchain_L : ∀ j : ℕ, ∃ L : List (Ideal S × ℕ × ℕ), PrimeChain (chain 0) (chain j) L ∧
      ∀ t ∈ L, t.1.IsPrime ∧ IsBiHomIdeal t.1 ∧ Lpoly ∈ t.1 ∧ t.1 ≠ Ideal.span {Lpoly} := by
    intro j
    induction j with
    | zero => exact ⟨[], PrimeChain.nil, fun t ht => by simp at ht⟩
    | succ j ih =>
      rcases ih with ⟨L1, hpc1, hprops1⟩
      have hle : chain j ≤ chain (j + 1) := hmono (Nat.le_succ j)
      have hbi_j : IsBiHomIdeal (chain j) := isBiHomIdeal_colon_pow hI0bi isBiHom_Lpoly j
      have hbi_j1 : IsBiHomIdeal (chain (j + 1)) := isBiHomIdeal_colon_pow hI0bi isBiHom_Lpoly (j + 1)
      rcases exists_primeChain hbi_j hbi_j1 hle with ⟨L2, hpc2⟩
      -- Concatenate PrimeChain (chain 0) (chain j) L1 and PrimeChain (chain j) (chain (j+1)) L2
      have hconcat : ∀ {A1 A2 A3 : Ideal S} {M1 M2 : List (Ideal S × ℕ × ℕ)},
          PrimeChain A1 A2 M1 → PrimeChain A2 A3 M2 → PrimeChain A1 A3 (M1 ++ M2) := by
        intro A1 A2 A3 M1 M2 h1 h2
        induction h1 with
        | nil => simpa using h2
        | cons hI hg hgb hP hPp hJ _ ih1 =>
          have hle23 : ∀ {X Y : Ideal S} {M : List (Ideal S × ℕ × ℕ)}, PrimeChain X Y M → X ≤ Y := by
            intro X Y M hc; induction hc with
            | nil => exact le_rfl
            | cons _ _ _ _ _ hJ _ ihc => exact le_trans (hJ ▸ le_sup_left) ihc
          exact PrimeChain.cons hI (hle23 h2 hg) hgb hP hPp hJ (ih1 h2)
      refine ⟨L1 ++ L2, hconcat hpc1 hpc2, ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact hprops1 t ht1
      · rcases hpc2.mem_props t ht2 with ⟨hp, hbi, hcol, hleP⟩
        have hL_in : Lpoly ∈ t.1 := by
          apply hcol
          rw [Submodule.mem_colon]
          intro x hx
          change Lpoly * x ∈ chain j
          change x ∈ chain (j + 1) at hx
          dsimp only [chain] at hx ⊢
          rw [mem_colon_span_singleton] at hx ⊢
          have : (Lpoly * x) * Lpoly ^ j = x * Lpoly ^ (j + 1) := by ring
          rw [this]; exact hx
        have hF1_in_P : F1 ∈ t.1 := by
          apply hleP
          dsimp only [chain]
          rw [mem_colon_span_singleton]
          exact I0.mul_mem_right _ (Ideal.subset_span (Set.mem_insert F1 {F2}))
        have hne : t.1 ≠ Ideal.span {Lpoly} := by
          intro heq
          rw [heq, Ideal.mem_span_singleton] at hF1_in_P
          exact hL1 hF1_in_P
        exact ⟨hp, hbi, hL_in, hne⟩
  rcases hchain_L N with ⟨L1, hpc1, hprops1⟩
  have hchain0 : chain 0 = I0 := by
    ext f; simp [chain]
  rw [hchain0] at hpc1
  -- PrimeChain from chain N to ⊤
  have htop_bi : IsBiHomIdeal ⊤ := fun _ _ _ _ => Submodule.mem_top
  rcases exists_primeChain hN_bi htop_bi le_top with ⟨L2, hpc2⟩
  -- Every prime in L2 contains (xVar 0, yVar 0)
  have hL2_xy : ∀ t ∈ L2, t.1.IsPrime ∧ IsBiHomIdeal t.1 ∧ Ideal.span {xVar 0, yVar 0} ≤ t.1 := by
    intro t ht
    rcases hpc2.mem_props t ht with ⟨hp, hbi, _, hle⟩
    refine ⟨hp, hbi, ?_⟩
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · apply hp.mem_of_pow_mem k
      apply hle
      rw [mem_colon_span_singleton]
      have hpow_eq : Lpoly ^ N = Lpoly ^ k * Lpoly ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_max_right c k)]
      rw [hpow_eq]
      have : xVar 0 ^ k * (Lpoly ^ k * Lpoly ^ (N - k)) = (Lpoly ^ k * xVar 0 ^ k) * Lpoly ^ (N - k) := by ring
      rw [this]; exact I0.mul_mem_right _ hkx
    · apply hp.mem_of_pow_mem k
      apply hle
      rw [mem_colon_span_singleton]
      have hpow_eq : Lpoly ^ N = Lpoly ^ k * Lpoly ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_max_right c k)]
      rw [hpow_eq]
      have : yVar 0 ^ k * (Lpoly ^ k * Lpoly ^ (N - k)) = (Lpoly ^ k * yVar 0 ^ k) * Lpoly ^ (N - k) := by ring
      rw [this]; exact I0.mul_mem_right _ hky
  -- At least one prime in L2 EQUALS Ideal.span {xVar 0, yVar 0}
  have hex_xy : ∃ t ∈ L2, t.1 = Ideal.span {xVar 0, yVar 0} := by
    by_contra hall
    push Not at hall
    have havoid : ∀ t ∈ L2, ¬ t.1 ≤ Ideal.span {xVar 0, yVar 0} := by
      intro t ht hle
      exact hall t ht (le_antisymm hle (hL2_xy t ht).2.2)
    have : (Ideal.span {xVar 0, yVar 0}).IsPrime := isPrime_span_x0_y0
    rcases hpc2.exists_annihilator havoid with ⟨G, hGnot, hGann⟩
    have hG_in : G ∈ chain N := by simpa using hGann 1 Submodule.mem_top
    rw [mem_colon_span_singleton] at hG_in
    have hI0_le_xy : I0 ≤ Ideal.span {xVar 0, yVar 0} := by
      rw [Ideal.span_le]; rintro _ (rfl | rfl); exact hF1_in; exact hF2_in
    have hGL_in : G * Lpoly ^ N ∈ Ideal.span {xVar 0, yVar 0} := hI0_le_xy hG_in
    have hL_not : Lpoly ∉ Ideal.span {xVar 0, yVar 0} := by
      intro hmem
      rw [Ideal.mem_span_pair] at hmem
      rcases hmem with ⟨c1, c2, hc⟩
      have heval := congrArg (MvPolynomial.eval (fun v : Vars =>
        match v with | Sum.inl 1 => (1 : ℂ) | Sum.inr 1 => 1 | _ => 0)) hc
      simp [Lpoly, xVar, yVar] at heval
    have hLN_not : Lpoly ^ N ∉ Ideal.span {xVar 0, yVar 0} := fun h =>
      hL_not (isPrime_span_x0_y0.mem_of_pow_mem N h)
    exact (isPrime_span_x0_y0.mem_or_mem hGL_in).elim hGnot hLN_not
  -- Now compare Psi on both sides!
  have hPsi_eq : ∀ t : ℕ,
      Psi (dimQuot I0) t =
      (L1.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum +
      (L2.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum := by
    intro t
    have heq : ∀ a b, dimQuot I0 a b =
        (L1.map (fun p => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0)).sum +
        (L2.map (fun p => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0)).sum := by
      intro a b
      have h1 := hpc1.dimQuot_eq a b
      have h2 := hpc2.dimQuot_eq a b
      rw [dimQuot_top, zero_add] at h2
      omega
    rw [← psi_list_sum, ← psi_list_sum]
    unfold Psi
    simp only [heq]
    push_cast
    ring
  -- L1 sum is linearly bounded
  have hL1_lin : IsLinearBound (fun t =>
      (L1.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum) := by
    clear hpc1 hPsi_eq
    induction L1 with
    | nil => simpa using isLinearBound_zero
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases hprops1 p List.mem_cons_self with ⟨hp, hbi, hLp, hne⟩
      exact isLinearBound_add (psi_prime_containing_L_linear hp hbi hLp hne p.2.1 p.2.2)
        (ih (fun q hq => hprops1 q (List.mem_cons_of_mem _ hq)))
  -- L2 sum is ≤ -t^2 + O(t) because every term is ≤ O(t) and at least one is ≤ -t^2 + O(t)
  have hL2_upper : ∃ C D T : ℕ, ∀ t ≥ T,
      (L2.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum
        ≤ -(t : ℤ) ^ 2 + (C : ℤ) * t + D := by
    have hall_upper : ∀ (M : List (Ideal S × ℕ × ℕ)),
        (∀ p ∈ M, IsBiHomIdeal p.1 ∧ Ideal.span {xVar 0, yVar 0} ≤ p.1) →
        ∃ C D T : ℕ, ∀ t ≥ T,
          (M.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum
            ≤ (C : ℤ) * t + D := by
      intro M hM
      induction M with
      | nil => exact ⟨0, 0, 0, fun _ _ => by simp⟩
      | cons p rest ih =>
        rcases hM p List.mem_cons_self with ⟨hbi, hxy⟩
        rcases ih (fun q hq => hM q (List.mem_cons_of_mem _ hq)) with ⟨C2, D2, T2, h2⟩
        by_cases heq : p.1 = Ideal.span {xVar 0, yVar 0}
        · rcases psi_shifted_x0_y0 p.2.1 p.2.2 with ⟨C1, D1, T1, h1⟩
          refine ⟨C1 + C2, D1 + D2, max T1 T2, fun t ht => ?_⟩
          simp only [List.map_cons, List.sum_cons, heq]
          have a1 := h1 t (le_trans (le_max_left _ _) ht)
          have a2 := h2 t (le_trans (le_max_right _ _) ht)
          push_cast; nlinarith
        · rcases psi_prime_strict_above_x0_y0_linear hbi hxy heq p.2.1 p.2.2 with ⟨C1, D1, T1, h1⟩
          refine ⟨C1 + C2, D1 + D2, max T1 T2, fun t ht => ?_⟩
          simp only [List.map_cons, List.sum_cons]
          have a1 := (abs_le.mp (h1 t (le_trans (le_max_left _ _) ht))).2
          have a2 := h2 t (le_trans (le_max_right _ _) ht)
          push_cast; linarith
    rcases hex_xy with ⟨t0, ht0_mem, ht0_eq⟩
    rcases List.append_of_mem ht0_mem with ⟨M1, M2, hL2eq⟩
    have hM1 : ∀ p ∈ M1, IsBiHomIdeal p.1 ∧ Ideal.span {xVar 0, yVar 0} ≤ p.1 := fun p hp => by
      have := hL2_xy p (hL2eq ▸ List.mem_append_left _ hp); exact ⟨this.2.1, this.2.2⟩
    have hM2 : ∀ p ∈ M2, IsBiHomIdeal p.1 ∧ Ideal.span {xVar 0, yVar 0} ≤ p.1 := fun p hp => by
      have := hL2_xy p (hL2eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp)); exact ⟨this.2.1, this.2.2⟩
    rcases hall_upper M1 hM1 with ⟨C1, D1, T1, h1⟩
    rcases hall_upper M2 hM2 with ⟨C2, D2, T2, h2⟩
    rcases psi_shifted_x0_y0 t0.2.1 t0.2.2 with ⟨C0, D0, T0, h0⟩
    refine ⟨C1 + C0 + C2, D1 + D0 + D2, max (max T1 T0) T2, fun t ht => ?_⟩
    rw [hL2eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ht0_eq]
    have a1 := h1 t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
    have a0 := h0 t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
    have a2 := h2 t (le_trans (le_max_right _ _) ht)
    push_cast; linarith
  rcases psi_span_F1_F2_linear hF1 hF2 hF10 hcop with ⟨C0, D0, T0, h0⟩
  rcases hL1_lin with ⟨C1, D1, T1, h1⟩
  rcases hL2_upper with ⟨C2, D2, T2, h2⟩
  set t : ℕ := max (max T0 T1) T2 + C0 + C1 + C2 + D0 + D1 + D2 + 10
  have a0 : -((C0 : ℤ) * t + D0) ≤ Psi (dimQuot I0) t := (abs_le.mp (h0 t (by omega))).1
  have a1 : (L1.map (fun p => Psi (fun a b => if p.2.1 ≤ a ∧ p.2.2 ≤ b then dimQuot p.1 (a - p.2.1) (b - p.2.2) else 0) t)).sum ≤ (C1 : ℤ) * t + D1 :=
    (abs_le.mp (h1 t (by omega))).2
  have a2 := h2 t (by omega)
  have heq := hPsi_eq t
  have ht_ge : (C0 : ℤ) + C1 + C2 + D0 + D1 + D2 + 10 ≤ (t : ℤ) := by omega
  nlinarith


end Alg

namespace Geom

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Ideal Opposite

/-! Milestone 2: Ring R, Involution, Schemes X, Q, Yaff, Y -/

abbrev T := Localization.Away Lpoly

noncomputable def uGen (i j : Fin 3) : T :=
  algebraMap S T (xVar i * yVar j) * IsLocalization.Away.invSelf Lpoly

noncomputable def Rsub : Subalgebra ℂ T :=
  Algebra.adjoin ℂ (Set.range (fun p : Fin 3 × Fin 3 => uGen p.1 p.2))

abbrev R := ↥Rsub

noncomputable def uR (i j : Fin 3) : R :=
  ⟨uGen i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩

lemma uR_trace : uR 0 0 + uR 1 1 + uR 2 2 = 1 := by
  apply Subtype.ext
  change uGen 0 0 + uGen 1 1 + uGen 2 2 = 1
  unfold uGen
  rw [← add_mul, ← add_mul, ← map_add, ← map_add]
  exact IsLocalization.Away.mul_invSelf Lpoly

lemma uR_minor (i j k l : Fin 3) : uR i j * uR k l = uR i l * uR k j := by
  apply Subtype.ext
  change uGen i j * uGen k l = uGen i l * uGen k j
  unfold uGen
  have h : (xVar i * yVar j) * (xVar k * yVar l) = (xVar i * yVar l) * (xVar k * yVar j) := by ring
  calc algebraMap S T (xVar i * yVar j) * IsLocalization.Away.invSelf Lpoly *
        (algebraMap S T (xVar k * yVar l) * IsLocalization.Away.invSelf Lpoly)
      = (algebraMap S T (xVar i * yVar j) * algebraMap S T (xVar k * yVar l)) *
        (IsLocalization.Away.invSelf Lpoly * IsLocalization.Away.invSelf Lpoly) := by ring
    _ = algebraMap S T ((xVar i * yVar j) * (xVar k * yVar l)) *
        (IsLocalization.Away.invSelf Lpoly * IsLocalization.Away.invSelf Lpoly) := by rw [← map_mul]
    _ = algebraMap S T ((xVar i * yVar l) * (xVar k * yVar j)) *
        (IsLocalization.Away.invSelf Lpoly * IsLocalization.Away.invSelf Lpoly) := by rw [h]
    _ = (algebraMap S T (xVar i * yVar l) * algebraMap S T (xVar k * yVar j)) *
        (IsLocalization.Away.invSelf Lpoly * IsLocalization.Away.invSelf Lpoly) := by rw [map_mul]
    _ = algebraMap S T (xVar i * yVar l) * IsLocalization.Away.invSelf Lpoly *
        (algebraMap S T (xVar k * yVar j) * IsLocalization.Away.invSelf Lpoly) := by ring

noncomputable def swapS : S ≃ₐ[ℂ] S :=
  MvPolynomial.renameEquiv ℂ (Equiv.sumComm (Fin 3) (Fin 3))

lemma swapS_xVar (i : Fin 3) : swapS (xVar i) = yVar i := by
  simp [swapS, xVar, yVar]

lemma swapS_yVar (i : Fin 3) : swapS (yVar i) = xVar i := by
  simp [swapS, xVar, yVar]

lemma swapS_Lpoly : swapS Lpoly = Lpoly := by
  simp only [Lpoly, map_add, map_mul, swapS_xVar, swapS_yVar]
  ring

lemma swapS_invol (f : S) : swapS (swapS f) = f := by
  change MvPolynomial.rename (Equiv.sumComm (Fin 3) (Fin 3))
      (MvPolynomial.rename (Equiv.sumComm (Fin 3) (Fin 3)) f) = f
  rw [MvPolynomial.rename_rename]
  have hcomp : (Equiv.sumComm (Fin 3) (Fin 3) ∘ Equiv.sumComm (Fin 3) (Fin 3)) = id := by
    ext v; rcases v with i | j <;> rfl
  rw [hcomp, MvPolynomial.rename_id]
  rfl

lemma swapT_Lpoly_unit : IsUnit (((algebraMap S T).comp swapS.toRingHom) Lpoly) := by
  change IsUnit (algebraMap S T (swapS Lpoly))
  rw [swapS_Lpoly]
  exact IsLocalization.Away.algebraMap_isUnit Lpoly

noncomputable def swapT_hom : T →+* T :=
  IsLocalization.Away.lift Lpoly swapT_Lpoly_unit

lemma swapT_hom_algebraMap (f : S) :
    swapT_hom (algebraMap S T f) = algebraMap S T (swapS f) :=
  IsLocalization.Away.lift_eq Lpoly swapT_Lpoly_unit f

lemma swapT_hom_invSelf :
    swapT_hom (IsLocalization.Away.invSelf Lpoly) = IsLocalization.Away.invSelf Lpoly := by
  have h1 : swapT_hom (algebraMap S T Lpoly * IsLocalization.Away.invSelf Lpoly) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, swapT_hom_algebraMap, swapS_Lpoly] at h1
  have hu : IsUnit (algebraMap S T Lpoly) := IsLocalization.Away.algebraMap_isUnit Lpoly
  exact hu.mul_left_cancel (h1.trans (IsLocalization.Away.mul_invSelf Lpoly).symm)

lemma swapT_hom_invol (t : T) : swapT_hom (swapT_hom t) = t := by
  obtain ⟨⟨f, ⟨s, ⟨n, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Lpoly) t
  have hu : IsUnit (algebraMap S T (Lpoly ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit Lpoly).pow n
  apply hu.mul_left_cancel
  have h1 : algebraMap S T (Lpoly ^ n) * IsLocalization.mk' T f (⟨Lpoly ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers Lpoly) = algebraMap S T f :=
    IsLocalization.mk'_spec' T f (⟨Lpoly ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers Lpoly)
  have h2 := congrArg (fun z => swapT_hom (swapT_hom z)) h1
  simp only [map_mul, swapT_hom_algebraMap, swapS_invol] at h2
  rw [h2, h1]

lemma swapT_hom_uGen (i j : Fin 3) : swapT_hom (uGen i j) = uGen j i := by
  unfold uGen
  rw [map_mul, swapT_hom_algebraMap, swapT_hom_invSelf, map_mul, swapS_xVar, swapS_yVar, mul_comm (yVar i) (xVar j)]

lemma swapT_hom_C (c : ℂ) : swapT_hom (algebraMap ℂ T c) = algebraMap ℂ T c := by
  have h : algebraMap ℂ T c = algebraMap S T (MvPolynomial.C c) := rfl
  rw [h, swapT_hom_algebraMap]
  change algebraMap S T (MvPolynomial.rename _ (MvPolynomial.C c)) = algebraMap S T (MvPolynomial.C c)
  rw [MvPolynomial.rename_C]

lemma swapT_mem_Rsub {t : T} (ht : t ∈ Rsub) : swapT_hom t ∈ Rsub := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    rw [swapT_hom_uGen]
    exact Algebra.subset_adjoin ⟨(j, i), rfl⟩
  | algebraMap c =>
    rw [swapT_hom_C]
    exact Rsub.algebraMap_mem c
  | add x y _ _ ihx ihy => rw [map_add]; exact Rsub.add_mem ihx ihy
  | mul x y _ _ ihx ihy => rw [map_mul]; exact Rsub.mul_mem ihx ihy

noncomputable def swapR : R ≃+* R where
  toFun r := ⟨swapT_hom r.1, swapT_mem_Rsub r.2⟩
  invFun r := ⟨swapT_hom r.1, swapT_mem_Rsub r.2⟩
  left_inv r := Subtype.ext (swapT_hom_invol r.1)
  right_inv r := Subtype.ext (swapT_hom_invol r.1)
  map_mul' r1 r2 := Subtype.ext (map_mul swapT_hom r1.1 r2.1)
  map_add' r1 r2 := Subtype.ext (map_add swapT_hom r1.1 r2.1)

lemma swapR_uR (i j : Fin 3) : swapR (uR i j) = uR j i :=
  Subtype.ext (swapT_hom_uGen i j)

lemma swapR_algebraMap (c : ℂ) : swapR (algebraMap ℂ R c) = algebraMap ℂ R c :=
  Subtype.ext (swapT_hom_C c)

lemma swapR_invol (r : R) : swapR (swapR r) = r :=
  Subtype.ext (swapT_hom_invol r.1)

-- Invariant subalgebra RG
noncomputable def RGsub : Subalgebra ℂ R where
  carrier := { r : R | swapR r = r }
  mul_mem' {a b} ha hb := by change swapR (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one swapR
  add_mem' {a b} ha hb := by change swapR (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero swapR
  algebraMap_mem' c := swapR_algebraMap c

abbrev RG := ↥RGsub

noncomputable def h0 : RG := ⟨uR 0 0, swapR_uR 0 0⟩
noncomputable def h1 : RG := ⟨uR 0 1 + uR 1 0, by
  change swapR (uR 0 1 + uR 1 0) = uR 0 1 + uR 1 0
  rw [map_add, swapR_uR, swapR_uR, add_comm]⟩
noncomputable def h2 : RG := ⟨uR 0 2 + uR 2 0, by
  change swapR (uR 0 2 + uR 2 0) = uR 0 2 + uR 2 0
  rw [map_add, swapR_uR, swapR_uR, add_comm]⟩

-- Schemes
noncomputable abbrev Base := OMA.S_mo_220689.Base
noncomputable abbrev X : Scheme.{0} := Spec (CommRingCat.of R)
noncomputable abbrev Yaff : Scheme.{0} := Spec (CommRingCat.of RG)
noncomputable abbrev X_T : Scheme.{0} := Spec (CommRingCat.of T)

noncomputable def pX : X ⟶ Base := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
noncomputable def qYaff : Yaff ⟶ Base := Spec.map (CommRingCat.ofHom (algebraMap ℂ RG))
noncomputable def πAff : X ⟶ Yaff := Spec.map (CommRingCat.ofHom RGsub.val.toRingHom)
noncomputable def qTX : X_T ⟶ X := Spec.map (CommRingCat.ofHom Rsub.val.toRingHom)

noncomputable def U1_open : X.Opens :=
  PrimeSpectrum.basicOpen (uR 0 0) ⊔ PrimeSpectrum.basicOpen (uR 0 1) ⊔ PrimeSpectrum.basicOpen (uR 0 2)
noncomputable def U2_open : X.Opens :=
  PrimeSpectrum.basicOpen (uR 0 0) ⊔ PrimeSpectrum.basicOpen (uR 1 0) ⊔ PrimeSpectrum.basicOpen (uR 2 0)
noncomputable def Q_open : X.Opens := U1_open ⊔ U2_open
noncomputable abbrev Q : Scheme.{0} := Q_open.toScheme
noncomputable def pQ : Q ⟶ Base := Q_open.ι ≫ pX

noncomputable def Y_open : Yaff.Opens :=
  PrimeSpectrum.basicOpen h0 ⊔ PrimeSpectrum.basicOpen h1 ⊔ PrimeSpectrum.basicOpen h2
noncomputable abbrev Y : Scheme.{0} := Y_open.toScheme
noncomputable def qY : Y ⟶ Base := Y_open.ι ≫ qYaff

lemma preimage_Y_open_eq_Q_open : πAff ⁻¹ᵁ Y_open = Q_open := by
  ext x
  change ((h0 ∉ (PrimeSpectrum.comap RGsub.val.toRingHom x).asIdeal ∨
      h1 ∉ (PrimeSpectrum.comap RGsub.val.toRingHom x).asIdeal) ∨
      h2 ∉ (PrimeSpectrum.comap RGsub.val.toRingHom x).asIdeal) ↔
    ((uR 0 0 ∉ x.asIdeal ∨ uR 0 1 ∉ x.asIdeal) ∨ uR 0 2 ∉ x.asIdeal) ∨
    ((uR 0 0 ∉ x.asIdeal ∨ uR 1 0 ∉ x.asIdeal) ∨ uR 2 0 ∉ x.asIdeal)
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.coe_toRingHom, Subalgebra.coe_val]
  constructor
  · rintro ((hh0 | hh1) | hh2)
    · exact Or.inl (Or.inl (Or.inl hh0))
    · by_contra hall; push Not at hall
      exact hh1 (x.asIdeal.add_mem hall.1.1.2 hall.2.1.2)
    · by_contra hall; push Not at hall
      exact hh2 (x.asIdeal.add_mem hall.1.2 hall.2.2)
  · intro h
    by_contra hall; push Not at hall
    rcases hall with ⟨⟨m0, m1⟩, m2⟩
    have hm01 : uR 0 1 * uR 1 0 ∈ x.asIdeal := by
      rw [uR_minor 0 1 1 0]; exact x.asIdeal.mul_mem_right _ m0
    have hm02 : uR 0 2 * uR 2 0 ∈ x.asIdeal := by
      rw [uR_minor 0 2 2 0]; exact x.asIdeal.mul_mem_right _ m0
    have hu01 : uR 0 1 ∈ x.asIdeal := by
      apply x.isPrime.mem_of_pow_mem 2
      have : uR 0 1 ^ 2 = uR 0 1 * h1.1 - uR 0 1 * uR 1 0 := by simp [h1]; ring
      rw [this]; exact x.asIdeal.sub_mem (x.asIdeal.mul_mem_left _ m1) hm01
    have hu10 : uR 1 0 ∈ x.asIdeal := by
      have : uR 1 0 = h1.1 - uR 0 1 := by simp [h1]
      rw [this]; exact x.asIdeal.sub_mem m1 hu01
    have hu02 : uR 0 2 ∈ x.asIdeal := by
      apply x.isPrime.mem_of_pow_mem 2
      have : uR 0 2 ^ 2 = uR 0 2 * h2.1 - uR 0 2 * uR 2 0 := by simp [h2]; ring
      rw [this]; exact x.asIdeal.sub_mem (x.asIdeal.mul_mem_left _ m2) hm02
    have hu20 : uR 2 0 ∈ x.asIdeal := by
      have : uR 2 0 = h2.1 - uR 0 2 := by simp [h2]
      rw [this]; exact x.asIdeal.sub_mem m2 hu02
    rcases h with ((h0' | h01') | h02') | ((h0' | h10') | h20')
    · exact h0' m0
    · exact h01' hu01
    · exact h02' hu02
    · exact h0' m0
    · exact h10' hu10
    · exact h20' hu20

noncomputable def πQ : Q ⟶ Y :=
  IsOpenImmersion.lift Y_open.ι (Q_open.ι ≫ πAff) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : Q_open.ι x ∈ (πAff ⁻¹ᵁ Y_open : Set X) := by
      rw [preimage_Y_open_eq_Q_open]
      exact x.2
    exact hx)

lemma πQ_comp_ι : πQ ≫ Y_open.ι = Q_open.ι ≫ πAff :=
  IsOpenImmersion.lift_fac _ _ _

lemma πQ_comp_qY : πQ ≫ qY = pQ := by
  rw [qY, ← Category.assoc, πQ_comp_ι, Category.assoc, pQ]
  congr 1
  rw [πAff, qYaff, pX, ← Spec.map_comp]
  rfl

-- IsReduced Q
lemma isReduced_Q : AlgebraicGeometry.IsReduced Q := by
  haveI : AlgebraicGeometry.IsReduced X := inferInstance
  exact isReduced_of_isOpenImmersion Q_open.ι

/-! QuasiProjective pQ -/

lemma quasiProjective_pQ : OMA.S_mo_220689.QuasiProjective pQ := by
  refine ⟨9, ?_⟩
  let A9 := homogeneousSubmodule (Fin 10) ℂ
  letI : GradedAlgebra A9 := MvPolynomial.gradedAlgebra
  let X0 : MvPolynomial (Fin 10) ℂ := MvPolynomial.X 0
  have hX0_deg : X0 ∈ A9 1 := MvPolynomial.isHomogeneous_X ℂ 0
  -- Define ring hom ψ9 : MvPolynomial (Fin 10) ℂ →+* R
  let ψ9 : MvPolynomial (Fin 10) ℂ →+* R :=
    MvPolynomial.eval₂Hom (algebraMap ℂ R) (fun k : Fin 10 =>
      match k with
      | 0 => 1
      | 1 => uR 0 0
      | 2 => uR 0 1
      | 3 => uR 0 2
      | 4 => uR 1 0
      | 5 => uR 1 1
      | 6 => uR 1 2
      | 7 => uR 2 0
      | 8 => uR 2 1
      | 9 => uR 2 2)
  have hX0_unit : IsUnit (ψ9 X0) := by simp [ψ9, X0]
  let ψ9Loc : Localization.Away X0 →+* R := IsLocalization.Away.lift X0 hX0_unit
  let φ9 : HomogeneousLocalization.Away A9 X0 →+* R :=
    { toFun := fun z => ψ9Loc z.val
      map_one' := by rw [HomogeneousLocalization.val_one, map_one]
      map_mul' := fun x y => by rw [HomogeneousLocalization.val_mul, map_mul]
      map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
      map_add' := fun x y => by rw [HomogeneousLocalization.val_add, map_add] }
  have hφ9_surj : Function.Surjective φ9 := by
    intro r
    -- Every element of R is in Algebra.adjoin ℂ (Set.range uGen)
    -- Show every element in range φ9 forms a ℂ-subalgebra containing all uR i j
    have hmem : ∀ t : T, (ht : t ∈ Rsub) → ⟨t, ht⟩ ∈ Set.range φ9 := by
      intro t ht
      induction ht using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨⟨i, j⟩, rfl⟩
        -- Find index k in Fin 10 with ψ9 (X k) = uR i j
        have hex : ∃ k : Fin 10, ψ9 (MvPolynomial.X k) = uR i j := by
          fin_cases i <;> fin_cases j
          · exact ⟨1, by simp [ψ9]⟩
          · exact ⟨2, by simp [ψ9]⟩
          · exact ⟨3, by simp [ψ9]⟩
          · exact ⟨4, by simp [ψ9]⟩
          · exact ⟨5, by simp [ψ9]⟩
          · exact ⟨6, by simp [ψ9]⟩
          · exact ⟨7, by simp [ψ9]⟩
          · exact ⟨8, by simp [ψ9]⟩
          · exact ⟨9, by simp [ψ9]⟩
        rcases hex with ⟨k, hk⟩
        refine ⟨HomogeneousLocalization.Away.mk A9 hX0_deg 1 (MvPolynomial.X k)
          (by simpa [A9, MvPolynomial.mem_homogeneousSubmodule] using MvPolynomial.isHomogeneous_X ℂ k), ?_⟩
        change ψ9Loc (HomogeneousLocalization.Away.mk A9 hX0_deg 1 (MvPolynomial.X k) _).val = uR i j
        rw [HomogeneousLocalization.Away.val_mk]
        have hloc : Localization.mk (MvPolynomial.X k) (⟨X0 ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers X0) =
            algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k) *
            IsLocalization.Away.invSelf X0 := by
          have hu : IsUnit (algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) X0) :=
            IsLocalization.Away.algebraMap_isUnit X0
          apply hu.mul_left_cancel
          have hL : algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) X0 *
              Localization.mk (MvPolynomial.X k) (⟨X0 ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers X0) =
              algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k) := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp [pow_one, mul_comm]⟩
          rw [hL]
          calc algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k)
              = algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k) * 1 := (mul_one _).symm
            _ = algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k) *
                (algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) X0 * IsLocalization.Away.invSelf X0) := by
                rw [IsLocalization.Away.mul_invSelf]
            _ = algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) X0 *
                (algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.X k) *
                  IsLocalization.Away.invSelf X0) := by ring
        rw [hloc, map_mul, IsLocalization.Away.lift_eq, hk]
        have hinv1 : ψ9Loc (IsLocalization.Away.invSelf X0) = 1 := by
          have h1 : ψ9Loc (algebraMap _ _ X0 * IsLocalization.Away.invSelf X0) = 1 := by
            rw [IsLocalization.Away.mul_invSelf, map_one]
          rw [map_mul, IsLocalization.Away.lift_eq] at h1
          have hX01 : ψ9 X0 = 1 := by simp [ψ9, X0]
          rwa [hX01, one_mul] at h1
        rw [hinv1, mul_one]
      | algebraMap c =>
        refine ⟨HomogeneousLocalization.fromZeroRingHom A9 _ ⟨MvPolynomial.C c,
          MvPolynomial.isHomogeneous_C (Fin 10) c⟩, ?_⟩
        change ψ9Loc (algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]
        simp [ψ9]
        rfl
      | add x y hx hy ihx ihy =>
        rcases ihx with ⟨ax, hax⟩
        rcases ihy with ⟨ay, hay⟩
        exact ⟨ax + ay, by rw [map_add, hax, hay]; rfl⟩
      | mul x y hx hy ihx ihy =>
        rcases ihx with ⟨ax, hax⟩
        rcases ihy with ⟨ay, hay⟩
        exact ⟨ax * ay, by rw [map_mul, hax, hay]; rfl⟩
    exact hmem r.1 r.2
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ9)) :=
    IsClosedImmersion.spec_of_surjective _ hφ9_surj
  let j : Q ⟶ Proj A9 :=
    Q_open.ι ≫ Spec.map (CommRingCat.ofHom φ9) ≫ Proj.awayι A9 X0 hX0_deg Nat.zero_lt_one
  refine ⟨j, ?_, ?_⟩
  · haveI : IsImmersion Q_open.ι := inferInstance
    haveI : IsImmersion (Spec.map (CommRingCat.ofHom φ9)) := inferInstance
    haveI : IsImmersion (Proj.awayι A9 X0 hX0_deg Nat.zero_lt_one) := inferInstance
    exact inferInstance
  · dsimp only [j]
    rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rw [pQ, pX]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change ψ9Loc (HomogeneousLocalization.fromZeroRingHom A9 (Submonoid.powers X0) (algebraMap ℂ ↥(A9 0) c)).val = algebraMap ℂ R c
    have hval : (HomogeneousLocalization.fromZeroRingHom A9 (Submonoid.powers X0) (algebraMap ℂ ↥(A9 0) c)).val =
        algebraMap (MvPolynomial (Fin 10) ℂ) (Localization.Away X0) (MvPolynomial.C c) := rfl
    rw [hval, IsLocalization.Away.lift_eq]
    simp [ψ9]

/-! HasAffineCover Q 2 -/

abbrev A1 := MvPolynomial (Fin 4) ℂ

noncomputable def ψ1S : S →+* A1 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
    match v with
    | Sum.inl 0 => 1
    | Sum.inl 1 => MvPolynomial.X 0
    | Sum.inl 2 => MvPolynomial.X 1
    | Sum.inr 0 => 1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3
    | Sum.inr 1 => MvPolynomial.X 2
    | Sum.inr 2 => MvPolynomial.X 3)

lemma ψ1S_Lpoly : ψ1S Lpoly = 1 := by
  simp only [ψ1S, Lpoly, xVar, yVar, map_add, map_mul, eval₂Hom_X']
  ring

lemma ψ1S_Lpoly_unit : IsUnit (ψ1S Lpoly) := by
  rw [ψ1S_Lpoly]; exact isUnit_one

noncomputable def ψ1T : T →+* A1 :=
  IsLocalization.Away.lift Lpoly ψ1S_Lpoly_unit

lemma ψ1T_algebraMap (f : S) : ψ1T (algebraMap S T f) = ψ1S f :=
  IsLocalization.Away.lift_eq Lpoly ψ1S_Lpoly_unit f

lemma ψ1T_invSelf : ψ1T (IsLocalization.Away.invSelf Lpoly) = 1 := by
  have h1 : ψ1T (algebraMap S T Lpoly * IsLocalization.Away.invSelf Lpoly) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, ψ1T_algebraMap, ψ1S_Lpoly, one_mul] at h1
  exact h1

noncomputable def ψ1 : R →+* A1 := ψ1T.comp Rsub.val.toRingHom

lemma ψ1_uR_00 : ψ1 (uR 0 0) = 1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3 := by
  change ψ1T (uGen 0 0) = _
  unfold uGen
  rw [map_mul, ψ1T_algebraMap, ψ1T_invSelf, mul_one]
  simp [ψ1S, xVar, yVar]

lemma ψ1_uR_01 : ψ1 (uR 0 1) = MvPolynomial.X 2 := by
  change ψ1T (uGen 0 1) = _
  unfold uGen
  rw [map_mul, ψ1T_algebraMap, ψ1T_invSelf, mul_one]
  simp [ψ1S, xVar, yVar]

lemma ψ1_uR_02 : ψ1 (uR 0 2) = MvPolynomial.X 3 := by
  change ψ1T (uGen 0 2) = _
  unfold uGen
  rw [map_mul, ψ1T_algebraMap, ψ1T_invSelf, mul_one]
  simp [ψ1S, xVar, yVar]

lemma ψ1_uR_1j (j : Fin 3) : ψ1 (uR 1 j) = MvPolynomial.X 0 * ψ1 (uR 0 j) := by
  change ψ1T (uGen 1 j) = MvPolynomial.X 0 * ψ1T (uGen 0 j)
  unfold uGen
  simp only [map_mul, ψ1T_algebraMap, ψ1T_invSelf, mul_one, ψ1S, xVar, yVar, eval₂Hom_X']
  ring

lemma ψ1_uR_2j (j : Fin 3) : ψ1 (uR 2 j) = MvPolynomial.X 1 * ψ1 (uR 0 j) := by
  change ψ1T (uGen 2 j) = MvPolynomial.X 1 * ψ1T (uGen 0 j)
  unfold uGen
  simp only [map_mul, ψ1T_algebraMap, ψ1T_invSelf, mul_one, ψ1S, xVar, yVar, eval₂Hom_X']
  ring

lemma ψ1_unit_comb :
    1 * ψ1 (uR 0 0) + MvPolynomial.X 0 * ψ1 (uR 0 1) + MvPolynomial.X 1 * ψ1 (uR 0 2) = 1 := by
  rw [ψ1_uR_00, ψ1_uR_01, ψ1_uR_02]; ring

-- Explicit inverse ring hom A1 →+* Localization.Away (uR 0 j) for each j : Fin 3
noncomputable def φ1_j (j : Fin 3) : A1 →+* Localization.Away (uR 0 j) :=
  MvPolynomial.eval₂Hom ((algebraMap R _).comp (algebraMap ℂ R)) (fun k : Fin 4 =>
    match k with
    | 0 => algebraMap R _ (uR 1 j) * IsLocalization.Away.invSelf (uR 0 j)
    | 1 => algebraMap R _ (uR 2 j) * IsLocalization.Away.invSelf (uR 0 j)
    | 2 => algebraMap R _ (uR 0 1)
    | 3 => algebraMap R _ (uR 0 2))

lemma φ1_j_ψ1 (j : Fin 3) : (φ1_j j).comp ψ1 = algebraMap R (Localization.Away (uR 0 j)) := by
  let L := Localization.Away (uR 0 j)
  let a : R →+* L := algebraMap R L
  let inv : L := IsLocalization.Away.invSelf (uR 0 j)
  have hinv : a (uR 0 j) * inv = 1 := IsLocalization.Away.mul_invSelf (uR 0 j)
  have hmul_inv : ∀ (i k : Fin 3), a (uR i j) * inv * a (uR 0 k) = a (uR i k) := fun i k => by
    calc a (uR i j) * inv * a (uR 0 k)
        = (a (uR i j) * a (uR 0 k)) * inv := by ring
      _ = a (uR i j * uR 0 k) * inv := by rw [← map_mul]
      _ = a (uR i k * uR 0 j) * inv := by rw [uR_minor i j 0 k]
      _ = a (uR i k) * (a (uR 0 j) * inv) := by rw [map_mul]; ring
      _ = a (uR i k) := by rw [hinv, mul_one]
  ext ⟨t, ht⟩
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, k⟩, rfl⟩
    change φ1_j j (ψ1 (uR i k)) = a (uR i k)
    have h0k : ∀ k : Fin 3, φ1_j j (ψ1 (uR 0 k)) = a (uR 0 k) := by
      intro k
      match k with
      | 0 =>
        rw [ψ1_uR_00]
        simp only [φ1_j, map_sub, map_one, map_mul, eval₂Hom_X']
        change 1 - (a (uR 1 j) * inv * a (uR 0 1)) - (a (uR 2 j) * inv * a (uR 0 2)) = a (uR 0 0)
        rw [hmul_inv 1 1, hmul_inv 2 2]
        have htr := congrArg a uR_trace
        simp only [map_add, map_one] at htr
        linear_combination -htr
      | 1 => rw [ψ1_uR_01]; simp [φ1_j, a]; rfl
      | 2 => rw [ψ1_uR_02]; simp [φ1_j, a]; rfl
    match i with
    | 0 => exact h0k k
    | 1 =>
      rw [ψ1_uR_1j, map_mul, h0k k]
      have hX0 : φ1_j j (MvPolynomial.X 0) = a (uR 1 j) * inv := by
        unfold φ1_j; rw [MvPolynomial.eval₂Hom_X']
      rw [hX0]
      exact hmul_inv 1 k
    | 2 =>
      rw [ψ1_uR_2j, map_mul, h0k k]
      have hX1 : φ1_j j (MvPolynomial.X 1) = a (uR 2 j) * inv := by
        unfold φ1_j; rw [MvPolynomial.eval₂Hom_X']
      rw [hX1]
      exact hmul_inv 2 k
  | algebraMap c =>
    change φ1_j j (ψ1 (algebraMap ℂ R c)) = a (algebraMap ℂ R c)
    have hc : ψ1 (algebraMap ℂ R c) = MvPolynomial.C c := by
      change ψ1T (algebraMap S T (MvPolynomial.C c)) = MvPolynomial.C c
      rw [ψ1T_algebraMap]; simp [ψ1S]
    rw [hc]; simp [φ1_j, a]; rfl
  | add x y hx hy ihx ihy =>
    change φ1_j j (ψ1 (⟨x, hx⟩ + ⟨y, hy⟩)) = a (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) ihx ihy
  | mul x y hx hy ihx ihy =>
    change φ1_j j (ψ1 (⟨x, hx⟩ * ⟨y, hy⟩)) = a (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, map_mul]; exact congrArg₂ (· * ·) ihx ihy

noncomputable abbrev specBasicOpen {A : Type} [CommRing A] (f : A) : (Spec (.of A)).Opens :=
  PrimeSpectrum.basicOpen f

noncomputable def specIsoOfRingEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (.of B) ≅ Spec (.of A) :=
  { hom := Spec.map (CommRingCat.ofHom e.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    hom_inv_id := by
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext
      intro b; exact e.apply_symm_apply b
    inv_hom_id := by
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext
      intro a; exact e.symm_apply_apply a }

lemma isAffineOpen_U1_ring_compat (j k : Fin 3)
    (loc_j : Localization.Away (uR 0 j) →+* Localization.Away (uR 0 j * uR 0 k))
    (loc_k : Localization.Away (uR 0 k) →+* Localization.Away (uR 0 j * uR 0 k))
    (hloc_j_eq : ∀ r : R, loc_j (algebraMap R _ r) = algebraMap R _ r)
    (hloc_k_eq : ∀ r : R, loc_k (algebraMap R _ r) = algebraMap R _ r) :
    loc_j.comp (φ1_j j) = loc_k.comp (φ1_j k) := by
  let L := Localization.Away (uR 0 j * uR 0 k)
  let a : R →+* L := algebraMap R L
  have hinvj : a (uR 0 j) * loc_j (IsLocalization.Away.invSelf (uR 0 j)) = 1 := by
    have h1 : loc_j (algebraMap R _ (uR 0 j) * IsLocalization.Away.invSelf (uR 0 j)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rwa [map_mul, hloc_j_eq] at h1
  have hinvk : a (uR 0 k) * loc_k (IsLocalization.Away.invSelf (uR 0 k)) = 1 := by
    have h1 : loc_k (algebraMap R _ (uR 0 k) * IsLocalization.Away.invSelf (uR 0 k)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rwa [map_mul, hloc_k_eq] at h1
  have hujk : IsUnit (a (uR 0 j * uR 0 k)) := IsLocalization.Away.algebraMap_isUnit (uR 0 j * uR 0 k)
  apply MvPolynomial.ringHom_ext
  · intro c
    change loc_j (φ1_j j (MvPolynomial.C c)) = loc_k (φ1_j k (MvPolynomial.C c))
    simp only [φ1_j, eval₂Hom_C, RingHom.comp_apply, hloc_j_eq, hloc_k_eq]
  · intro idx
    change loc_j (φ1_j j (MvPolynomial.X idx)) = loc_k (φ1_j k (MvPolynomial.X idx))
    fin_cases idx
    · simp only [φ1_j, eval₂Hom_X', map_mul, hloc_j_eq, hloc_k_eq]
      apply hujk.mul_left_cancel
      rw [map_mul]
      calc a (uR 0 j) * a (uR 0 k) * (a (uR 1 j) * loc_j (IsLocalization.Away.invSelf (uR 0 j)))
          = (a (uR 0 j) * loc_j (IsLocalization.Away.invSelf (uR 0 j))) * a (uR 1 j * uR 0 k) := by rw [map_mul]; ring
        _ = a (uR 1 k * uR 0 j) := by rw [hinvj, one_mul, uR_minor 1 j 0 k]
        _ = (a (uR 0 k) * loc_k (IsLocalization.Away.invSelf (uR 0 k))) * a (uR 1 k * uR 0 j) := by rw [hinvk, one_mul]
        _ = a (uR 0 j) * a (uR 0 k) * (a (uR 1 k) * loc_k (IsLocalization.Away.invSelf (uR 0 k))) := by rw [map_mul]; ring
    · simp only [φ1_j, eval₂Hom_X', map_mul, hloc_j_eq, hloc_k_eq]
      apply hujk.mul_left_cancel
      rw [map_mul]
      calc a (uR 0 j) * a (uR 0 k) * (a (uR 2 j) * loc_j (IsLocalization.Away.invSelf (uR 0 j)))
          = (a (uR 0 j) * loc_j (IsLocalization.Away.invSelf (uR 0 j))) * a (uR 2 j * uR 0 k) := by rw [map_mul]; ring
        _ = a (uR 2 k * uR 0 j) := by rw [hinvj, one_mul, uR_minor 2 j 0 k]
        _ = (a (uR 0 k) * loc_k (IsLocalization.Away.invSelf (uR 0 k))) * a (uR 2 k * uR 0 j) := by rw [hinvk, one_mul]
        _ = a (uR 0 j) * a (uR 0 k) * (a (uR 2 k) * loc_k (IsLocalization.Away.invSelf (uR 0 k))) := by rw [map_mul]; ring
    · simp only [φ1_j, eval₂Hom_X', hloc_j_eq, hloc_k_eq]
    · simp only [φ1_j, eval₂Hom_X', hloc_j_eq, hloc_k_eq]

lemma isAffineOpen_U1_ring_hfg (j : Fin 3)
    (ψ1_loc : Localization.Away (uR 0 j) →+* Localization.Away (ψ1 (uR 0 j)))
    (hψ1_loc_eq : ∀ r : R, ψ1_loc (algebraMap R _ r) = algebraMap A1 _ (ψ1 r)) :
    ψ1_loc.comp (φ1_j j) = algebraMap A1 (Localization.Away (ψ1 (uR 0 j))) := by
  let LA := Localization.Away (ψ1 (uR 0 j))
  let aA : A1 →+* LA := algebraMap A1 LA
  have hinv : aA (ψ1 (uR 0 j)) * ψ1_loc (IsLocalization.Away.invSelf (uR 0 j)) = 1 := by
    have h1 := congrArg ψ1_loc (IsLocalization.Away.mul_invSelf (uR 0 j))
    rw [map_mul, map_one, hψ1_loc_eq] at h1
    exact h1
  apply MvPolynomial.ringHom_ext
  · intro c
    change ψ1_loc (φ1_j j (MvPolynomial.C c)) = aA (MvPolynomial.C c)
    simp only [φ1_j, eval₂Hom_C, RingHom.comp_apply, hψ1_loc_eq]
    have hc : ψ1 (algebraMap ℂ R c) = MvPolynomial.C c := by
      change ψ1T (algebraMap S T (MvPolynomial.C c)) = MvPolynomial.C c
      rw [ψ1T_algebraMap]; simp [ψ1S]
    rw [hc]
  · intro idx
    change ψ1_loc (φ1_j j (MvPolynomial.X idx)) = aA (MvPolynomial.X idx)
    fin_cases idx
    · simp only [φ1_j, eval₂Hom_X', map_mul, hψ1_loc_eq]
      rw [ψ1_uR_1j, map_mul]
      calc aA (MvPolynomial.X 0) * aA (ψ1 (uR 0 j)) * ψ1_loc (IsLocalization.Away.invSelf (uR 0 j))
          = aA (MvPolynomial.X 0) * (aA (ψ1 (uR 0 j)) * ψ1_loc (IsLocalization.Away.invSelf (uR 0 j))) := by ring
        _ = aA (MvPolynomial.X 0) := by rw [hinv, mul_one]
    · simp only [φ1_j, eval₂Hom_X', map_mul, hψ1_loc_eq]
      rw [ψ1_uR_2j, map_mul]
      calc aA (MvPolynomial.X 1) * aA (ψ1 (uR 0 j)) * ψ1_loc (IsLocalization.Away.invSelf (uR 0 j))
          = aA (MvPolynomial.X 1) * (aA (ψ1 (uR 0 j)) * ψ1_loc (IsLocalization.Away.invSelf (uR 0 j))) := by ring
        _ = aA (MvPolynomial.X 1) := by rw [hinv, mul_one]
    · simp only [φ1_j, eval₂Hom_X', hψ1_loc_eq, ψ1_uR_01]; rfl
    · simp only [φ1_j, eval₂Hom_X', hψ1_loc_eq, ψ1_uR_02]; rfl

lemma isAffineOpen_U1 : IsAffineOpen U1_open := by
  let f1 : Spec (.of A1) ⟶ X := Spec.map (CommRingCat.ofHom ψ1)
  have hrange : Set.range f1 ⊆ Set.range U1_open.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (uR 0 0 ∉ (PrimeSpectrum.comap ψ1 x).asIdeal ∨
      uR 0 1 ∉ (PrimeSpectrum.comap ψ1 x).asIdeal) ∨
      uR 0 2 ∉ (PrimeSpectrum.comap ψ1 x).asIdeal
    by_contra hall; push Not at hall
    rcases hall with ⟨⟨m0, m1⟩, m2⟩
    have h1 : (1 : A1) ∈ x.asIdeal := by
      rw [← ψ1_unit_comb]
      exact x.asIdeal.add_mem (x.asIdeal.add_mem (x.asIdeal.mul_mem_left _ m0) (x.asIdeal.mul_mem_left _ m1))
        (x.asIdeal.mul_mem_left _ m2)
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let f1' : Spec (.of A1) ⟶ U1_open := IsOpenImmersion.lift U1_open.ι f1 hrange
  have hf1'_ι : f1' ≫ U1_open.ι = f1 := IsOpenImmersion.lift_fac _ _ _
  let V : Fin 3 → U1_open.toScheme.Opens := fun j => U1_open.ι ⁻¹ᵁ specBasicOpen (uR 0 j)
  have hVcov : TopologicalSpace.IsOpenCover V := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    rintro ⟨x, hx⟩ _
    change (⟨x, hx⟩ : U1_open.toScheme) ∈ ((⨆ j, V j : TopologicalSpace.Opens U1_open.toScheme) : Set U1_open.toScheme)
    rw [TopologicalSpace.Opens.coe_iSup]
    apply Set.mem_iUnion.mpr
    rcases hx with (h0' | h1') | h2'
    · exact ⟨0, h0'⟩
    · exact ⟨1, h1'⟩
    · exact ⟨2, h2'⟩
  let 𝒰 := U1_open.toScheme.openCoverOfIsOpenCover V hVcov
  have hleV : ∀ j : Fin 3, specBasicOpen (uR 0 j) ≤ U1_open := fun j => by
    fin_cases j
    · exact le_trans le_sup_left le_sup_left
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right
  let isoVj : ∀ j : Fin 3, (V j).toScheme ≅ Spec (.of (Localization.Away (uR 0 j))) := fun j =>
    (IsOpenImmersion.isoOfRangeEq ((V j).ι ≫ U1_open.ι) (specBasicOpen (uR 0 j)).ι (by
      ext x
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
      change x ∈ (Subtype.val '' ((U1_open.ι ⁻¹ᵁ specBasicOpen (uR 0 j)) : Set U1_open.toScheme)) ↔
        x ∈ (specBasicOpen (uR 0 j) : Set X)
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hleV j hx⟩, hx, rfl⟩)).trans (basicOpenIsoSpecAway (R := CommRingCat.of R) (uR 0 j))
  have hisoVj_ι : ∀ j : Fin 3, (isoVj j).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))) =
      (V j).ι ≫ U1_open.ι := by
    intro j
    dsimp only [isoVj]
    rw [Iso.trans_hom, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap, IsOpenImmersion.isoOfRangeEq_hom_fac]
  let g_j : ∀ j : Fin 3, (V j).toScheme ⟶ Spec (.of A1) := fun j =>
    (isoVj j).hom ≫ Spec.map (CommRingCat.ofHom (φ1_j j))
  have hg_compat : ∀ j k : Fin 3,
      pullback.fst (𝒰.f j) (𝒰.f k) ≫ g_j j = pullback.snd (𝒰.f j) (𝒰.f k) ≫ g_j k := by
    intro j k
    let Pjk := pullback (𝒰.f j) (𝒰.f k)
    let toX : Pjk ⟶ X := pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j ≫ U1_open.ι
    have htoX_snd : pullback.snd (𝒰.f j) (𝒰.f k) ≫ 𝒰.f k ≫ U1_open.ι = toX := by
      dsimp only [toX]
      rw [← Category.assoc (pullback.snd (𝒰.f j) (𝒰.f k)), ← Category.assoc (pullback.fst (𝒰.f j) (𝒰.f k)),
        pullback.condition]
    haveI : IsOpenImmersion (𝒰.f j) := 𝒰.map_prop j
    haveI : IsOpenImmersion (𝒰.f k) := 𝒰.map_prop k
    haveI : IsOpenImmersion (pullback.fst (𝒰.f j) (𝒰.f k)) := inferInstance
    haveI : IsOpenImmersion (𝒰.f j ≫ U1_open.ι) := IsOpenImmersion.comp (𝒰.f j) U1_open.ι
    haveI : IsOpenImmersion toX := IsOpenImmersion.comp (pullback.fst (𝒰.f j) (𝒰.f k)) (𝒰.f j ≫ U1_open.ι)
    have htoX_range : Set.range toX = (specBasicOpen (uR 0 j * uR 0 k) : Set X) := by
      ext x
      change x ∈ Set.range toX ↔ x ∈ (PrimeSpectrum.basicOpen (uR 0 j * uR 0 k) : Set (PrimeSpectrum R))
      rw [PrimeSpectrum.basicOpen_mul]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨?_, ?_⟩
        · exact (pullback.fst (𝒰.f j) (𝒰.f k) z).2
        · have hz : toX z = U1_open.ι ((V k).ι (pullback.snd (𝒰.f j) (𝒰.f k) z)) := by
            rw [← htoX_snd]; rfl
          rw [hz]; exact (pullback.snd (𝒰.f j) (𝒰.f k) z).2
      · rintro ⟨hxj, hxk⟩
        have hxU : x ∈ U1_open := hleV j hxj
        let yj : (V j).toScheme := ⟨⟨x, hxU⟩, hxj⟩
        let yk : (V k).toScheme := ⟨⟨x, hxU⟩, hxk⟩
        have heq : 𝒰.f j yj = 𝒰.f k yk := rfl
        rcases Scheme.Pullback.exists_preimage_pullback yj yk heq with ⟨z, hzj, _⟩
        refine ⟨z, ?_⟩
        exact congrArg (fun u => U1_open.ι ((V j).ι u)) hzj
    let isoPjk : Pjk ≅ Spec (.of (Localization.Away (uR 0 j * uR 0 k))) :=
      (IsOpenImmersion.isoOfRangeEq toX (specBasicOpen (uR 0 j * uR 0 k)).ι
        (by rw [htoX_range, Scheme.Opens.range_ι])).trans
        (basicOpenIsoSpecAway (R := CommRingCat.of R) (uR 0 j * uR 0 k))
    have hisoPjk_hom : isoPjk.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j * uR 0 k)))) = toX := by
      dsimp only [isoPjk]
      rw [Iso.trans_hom, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap, IsOpenImmersion.isoOfRangeEq_hom_fac]
    rw [← cancel_epi isoPjk.inv]
    have hunit_j : IsUnit (algebraMap R (Localization.Away (uR 0 j * uR 0 k)) (uR 0 j)) :=
      isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (uR 0 j * uR 0 k))
    have hunit_k : IsUnit (algebraMap R (Localization.Away (uR 0 j * uR 0 k)) (uR 0 k)) :=
      isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (uR 0 j * uR 0 k))
    let loc_j : Localization.Away (uR 0 j) →+* Localization.Away (uR 0 j * uR 0 k) :=
      IsLocalization.Away.lift (uR 0 j) hunit_j
    let loc_k : Localization.Away (uR 0 k) →+* Localization.Away (uR 0 j * uR 0 k) :=
      IsLocalization.Away.lift (uR 0 k) hunit_k
    have hloc_j_eq : ∀ r : R, loc_j (algebraMap R _ r) = algebraMap R _ r :=
      IsLocalization.Away.lift_eq (uR 0 j) hunit_j
    have hloc_k_eq : ∀ r : R, loc_k (algebraMap R _ r) = algebraMap R _ r :=
      IsLocalization.Away.lift_eq (uR 0 k) hunit_k
    have hleft_fac : isoPjk.inv ≫ pullback.fst (𝒰.f j) (𝒰.f k) ≫ (isoVj j).hom =
        Spec.map (CommRingCat.ofHom loc_j) := by
      let pf : Pjk ⟶ (V j).toScheme := pullback.fst (𝒰.f j) (𝒰.f k)
      change isoPjk.inv ≫ pf ≫ (isoVj j).hom = Spec.map (CommRingCat.ofHom loc_j)
      have hmono : Mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j))))) := by
        have h2 : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))) =
            (isoVj j).inv ≫ ((V j).ι ≫ U1_open.ι) := by rw [← hisoVj_ι j, Iso.inv_hom_id_assoc]
        rw [h2]; infer_instance
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))))]
      have hL1 : (isoPjk.inv ≫ pf ≫ (isoVj j).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))) =
          isoPjk.inv ≫ toX := by
        rw [Category.assoc, Category.assoc, hisoVj_ι j]; rfl
      rw [hL1, ← Spec.map_comp]
      have hcomp : (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j))) ≫
          CommRingCat.ofHom loc_j) = CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j * uR 0 k))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact hloc_j_eq r
      rw [hcomp, ← cancel_epi isoPjk.hom, Iso.hom_inv_id_assoc, hisoPjk_hom]
    have hright_fac : isoPjk.inv ≫ pullback.snd (𝒰.f j) (𝒰.f k) ≫ (isoVj k).hom =
        Spec.map (CommRingCat.ofHom loc_k) := by
      let ps : Pjk ⟶ (V k).toScheme := pullback.snd (𝒰.f j) (𝒰.f k)
      change isoPjk.inv ≫ ps ≫ (isoVj k).hom = Spec.map (CommRingCat.ofHom loc_k)
      have hmono : Mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k))))) := by
        have h2 : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k)))) =
            (isoVj k).inv ≫ ((V k).ι ≫ U1_open.ι) := by rw [← hisoVj_ι k, Iso.inv_hom_id_assoc]
        rw [h2]; infer_instance
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k)))))]
      have hR1 : (isoPjk.inv ≫ ps ≫ (isoVj k).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k)))) =
          isoPjk.inv ≫ toX := by
        have h1 : (isoPjk.inv ≫ ps ≫ (isoVj k).hom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k)))) =
            isoPjk.inv ≫ pullback.snd (𝒰.f j) (𝒰.f k) ≫ 𝒰.f k ≫ U1_open.ι := by
          rw [Category.assoc, Category.assoc, hisoVj_ι k]; rfl
        rw [h1, htoX_snd]
      rw [hR1, ← Spec.map_comp]
      have hcomp : (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 k))) ≫
          CommRingCat.ofHom loc_k) = CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j * uR 0 k))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact hloc_k_eq r
      rw [hcomp, ← cancel_epi isoPjk.hom, Iso.hom_inv_id_assoc, hisoPjk_hom]
    have hL2 : isoPjk.inv ≫ pullback.fst (𝒰.f j) (𝒰.f k) ≫ g_j j =
        (isoPjk.inv ≫ pullback.fst (𝒰.f j) (𝒰.f k) ≫ (isoVj j).hom) ≫ Spec.map (CommRingCat.ofHom (φ1_j j)) := by
      let pf : Pjk ⟶ (V j).toScheme := pullback.fst (𝒰.f j) (𝒰.f k)
      change isoPjk.inv ≫ pf ≫ (isoVj j).hom ≫ Spec.map (CommRingCat.ofHom (φ1_j j)) =
        (isoPjk.inv ≫ pf ≫ (isoVj j).hom) ≫ Spec.map (CommRingCat.ofHom (φ1_j j))
      simp only [Category.assoc]
    have hR2 : isoPjk.inv ≫ pullback.snd (𝒰.f j) (𝒰.f k) ≫ g_j k =
        (isoPjk.inv ≫ pullback.snd (𝒰.f j) (𝒰.f k) ≫ (isoVj k).hom) ≫ Spec.map (CommRingCat.ofHom (φ1_j k)) := by
      let ps : Pjk ⟶ (V k).toScheme := pullback.snd (𝒰.f j) (𝒰.f k)
      change isoPjk.inv ≫ ps ≫ (isoVj k).hom ≫ Spec.map (CommRingCat.ofHom (φ1_j k)) =
        (isoPjk.inv ≫ ps ≫ (isoVj k).hom) ≫ Spec.map (CommRingCat.ofHom (φ1_j k))
      simp only [Category.assoc]
    rw [hL2, hR2, hleft_fac, hright_fac, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (isAffineOpen_U1_ring_compat j k loc_j loc_k hloc_j_eq hloc_k_eq)
  let g1' : U1_open.toScheme ⟶ Spec (.of A1) := 𝒰.glueMorphisms g_j hg_compat
  have hg1'_f : ∀ j : Fin 3, (V j).ι ≫ g1' = g_j j := fun j => 𝒰.ι_glueMorphisms g_j hg_compat j
  have hgf : g1' ≫ f1' = 𝟙 U1_open.toScheme := by
    apply 𝒰.hom_ext
    intro j
    change (V j).ι ≫ g1' ≫ f1' = (V j).ι ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, hg1'_f j]
    rw [← cancel_mono U1_open.ι, Category.assoc, hf1'_ι]
    dsimp only [g_j, f1]
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom ψ1 ≫ CommRingCat.ofHom (φ1_j j) =
        CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j))) :=
      CommRingCat.hom_ext (φ1_j_ψ1 j)
    rw [hcomp, hisoVj_ι j]
  have hfg : f1' ≫ g1' = 𝟙 (Spec (.of A1)) := by
    let W : Fin 3 → (Spec (.of A1)).Opens := fun j => specBasicOpen (ψ1 (uR 0 j))
    have hWcov : TopologicalSpace.IsOpenCover W := by
      rw [TopologicalSpace.IsOpenCover, eq_top_iff]
      intro x _
      change x ∈ ((⨆ j, W j : TopologicalSpace.Opens (Spec (.of A1))) : Set (Spec (.of A1)))
      rw [TopologicalSpace.Opens.coe_iSup]
      apply Set.mem_iUnion.mpr
      by_contra hall
      have hmem : ∀ j : Fin 3, ψ1 (uR 0 j) ∈ x.asIdeal := fun j => by
        by_contra hj; exact hall ⟨j, hj⟩
      have h1 : (1 : A1) ∈ x.asIdeal := by
        rw [← ψ1_unit_comb]
        exact x.asIdeal.add_mem (x.asIdeal.add_mem (x.asIdeal.mul_mem_left _ (hmem 0))
          (x.asIdeal.mul_mem_left _ (hmem 1))) (x.asIdeal.mul_mem_left _ (hmem 2))
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    let 𝒲 := (Spec (.of A1)).openCoverOfIsOpenCover W hWcov
    apply 𝒲.hom_ext
    intro j
    change (W j).ι ≫ f1' ≫ g1' = (W j).ι ≫ 𝟙 _
    rw [Category.comp_id]
    have hpre : Set.range ((W j).ι ≫ f1') ⊆ Set.range (V j).ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change U1_open.ι (f1' ((W j).ι z)) ∈ PrimeSpectrum.basicOpen (uR 0 j)
      have h1 : U1_open.ι (f1' ((W j).ι z)) = f1 ((W j).ι z) := by
        rw [← hf1'_ι]; rfl
      rw [h1]
      exact z.2
    let lift_j : (W j).toScheme ⟶ (V j).toScheme := IsOpenImmersion.lift (V j).ι ((W j).ι ≫ f1') hpre
    have hlift_j : lift_j ≫ (V j).ι = (W j).ι ≫ f1' := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc, ← hlift_j, Category.assoc, hg1'_f j]
    let isoWj := basicOpenIsoSpecAway (R := CommRingCat.of A1) (ψ1 (uR 0 j))
    rw [← cancel_epi isoWj.inv]
    have hψ1_unit : IsUnit (((algebraMap A1 (Localization.Away (ψ1 (uR 0 j)))).comp ψ1) (uR 0 j)) :=
      IsLocalization.Away.algebraMap_isUnit (ψ1 (uR 0 j))
    let ψ1_loc : Localization.Away (uR 0 j) →+* Localization.Away (ψ1 (uR 0 j)) :=
      IsLocalization.Away.lift (uR 0 j) hψ1_unit
    have hψ1_loc_eq : ∀ r : R, ψ1_loc (algebraMap R _ r) = algebraMap A1 _ (ψ1 r) :=
      IsLocalization.Away.lift_eq (uR 0 j) hψ1_unit
    have hwi : isoWj.inv ≫ (W j).ι = Spec.map (CommRingCat.ofHom (algebraMap A1 (Localization.Away (ψ1 (uR 0 j))))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A1) (ψ1 (uR 0 j)), Iso.inv_hom_id_assoc]
    have hfac : isoWj.inv ≫ lift_j ≫ (isoVj j).hom = Spec.map (CommRingCat.ofHom ψ1_loc) := by
      have hmono : Mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j))))) := by
        have h2 : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))) =
            (isoVj j).inv ≫ ((V j).ι ≫ U1_open.ι) := by rw [← hisoVj_ι j, Iso.inv_hom_id_assoc]
        rw [h2]; infer_instance
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))))]
      have hL : (isoWj.inv ≫ lift_j ≫ (isoVj j).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (uR 0 j)))) =
          (isoWj.inv ≫ (W j).ι) ≫ f1 := by
        simp only [Category.assoc, hisoVj_ι j]
        rw [← Category.assoc lift_j, hlift_j, Category.assoc, hf1'_ι, ← Category.assoc isoWj.inv]
      rw [hL, hwi]; dsimp only [f1]
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (hψ1_loc_eq r).symm
    dsimp only [g_j]
    have hL2 : isoWj.inv ≫ lift_j ≫ (isoVj j).hom ≫ Spec.map (CommRingCat.ofHom (φ1_j j)) =
        (isoWj.inv ≫ lift_j ≫ (isoVj j).hom) ≫ Spec.map (CommRingCat.ofHom (φ1_j j)) := by
      simp only [Category.assoc]
    rw [hL2, hfac, ← Spec.map_comp, hwi]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (isAffineOpen_U1_ring_hfg j ψ1_loc hψ1_loc_eq)
  let e : Spec (.of A1) ≅ U1_open.toScheme := ⟨f1', g1', hfg, hgf⟩
  exact @IsAffine.of_isIso U1_open.toScheme (Spec (.of A1)) e.inv (Iso.isIso_inv e) inferInstance

/-! Milestone 3: HasAffineCover Q 2, Action ρ, and IsQuotientOver -/

noncomputable def swapX_hom : X ⟶ X := Spec.map (CommRingCat.ofHom swapR.toRingHom)

lemma swapX_invol : swapX_hom ≫ swapX_hom = 𝟙 X := by
  rw [swapX_hom, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r; exact swapR_invol r

lemma swapX_preimage_U1 : swapX_hom ⁻¹ᵁ U1_open = U2_open := by
  ext x
  change ((uR 0 0 ∉ (PrimeSpectrum.comap swapR.toRingHom x).asIdeal ∨
    uR 0 1 ∉ (PrimeSpectrum.comap swapR.toRingHom x).asIdeal) ∨
    uR 0 2 ∉ (PrimeSpectrum.comap swapR.toRingHom x).asIdeal) ↔
    ((uR 0 0 ∉ x.asIdeal ∨ uR 1 0 ∉ x.asIdeal) ∨ uR 2 0 ∉ x.asIdeal)
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ((swapR (uR 0 0) ∉ x.asIdeal ∨ swapR (uR 0 1) ∉ x.asIdeal) ∨ swapR (uR 0 2) ∉ x.asIdeal) ↔ _
  simp only [swapR_uR]

lemma isAffineOpen_U2 : IsAffineOpen U2_open := by
  rw [← swapX_preimage_U1]
  haveI : IsAffineHom swapX_hom := inferInstance
  exact IsAffineHom.isAffine_preimage U1_open isAffineOpen_U1

lemma hasAffineCover_Q : OMA.S_mo_220689.HasAffineCover Q 2 := by
  let U : Fin 2 → Q.Opens := fun i =>
    match i with
    | 0 => Q_open.ι ⁻¹ᵁ U1_open
    | 1 => Q_open.ι ⁻¹ᵁ U2_open
  refine ⟨2, le_rfl, U, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hiso : (U 0).toScheme ≅ U1_open.toScheme :=
        IsOpenImmersion.isoOfRangeEq ((U 0).ι ≫ Q_open.ι) U1_open.ι (by
          ext x
          simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
          change x ∈ Subtype.val '' ((Q_open.ι ⁻¹ᵁ U1_open : Q.Opens) : Set Q) ↔ x ∈ (U1_open : Set X)
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, Or.inl hx⟩, hx, rfl⟩)
      exact @IsAffine.of_isIso (U 0).toScheme U1_open.toScheme hiso.hom (Iso.isIso_hom hiso) isAffineOpen_U1
    · have hiso : (U 1).toScheme ≅ U2_open.toScheme :=
        IsOpenImmersion.isoOfRangeEq ((U 1).ι ≫ Q_open.ι) U2_open.ι (by
          ext x
          simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
          change x ∈ Subtype.val '' ((Q_open.ι ⁻¹ᵁ U2_open : Q.Opens) : Set Q) ↔ x ∈ (U2_open : Set X)
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, Or.inr hx⟩, hx, rfl⟩)
      exact @IsAffine.of_isIso (U 1).toScheme U2_open.toScheme hiso.hom (Iso.isIso_hom hiso) isAffineOpen_U2
  · intro x
    rcases x.2 with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩

-- Action of G = Equiv.Perm (Fin 2) on Q
abbrev G := Equiv.Perm (Fin 2)

lemma swapX_preimage_Q : swapX_hom ⁻¹ᵁ Q_open = Q_open := by
  have h2 : swapX_hom ⁻¹ᵁ U2_open = U1_open := by
    rw [← swapX_preimage_U1, ← Scheme.Hom.comp_preimage, swapX_invol]
    rfl
  change swapX_hom ⁻¹ᵁ (U1_open ⊔ U2_open) = U1_open ⊔ U2_open
  rw [Scheme.Hom.preimage_sup, swapX_preimage_U1, h2, sup_comm]

noncomputable def swapQ_hom : Q ⟶ Q :=
  IsOpenImmersion.lift Q_open.ι (Q_open.ι ≫ swapX_hom) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : Q_open.ι x ∈ (swapX_hom ⁻¹ᵁ Q_open : Set X) := by
      rw [swapX_preimage_Q]; exact x.2
    exact hx)

lemma swapQ_hom_ι : swapQ_hom ≫ Q_open.ι = Q_open.ι ≫ swapX_hom :=
  IsOpenImmersion.lift_fac _ _ _

lemma swapQ_invol : swapQ_hom ≫ swapQ_hom = 𝟙 Q := by
  rw [← cancel_mono Q_open.ι, Category.assoc, swapQ_hom_ι, ← Category.assoc, swapQ_hom_ι,
    Category.assoc, swapX_invol, Category.comp_id, Category.id_comp]

noncomputable def swapQ : Aut Q := ⟨swapQ_hom, swapQ_hom, swapQ_invol, swapQ_invol⟩

lemma perm_fin2_cases (g : G) : g = 1 ∨ g = Equiv.swap 0 1 := by
  have fin2_eq : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  by_cases h : g 0 = 0
  · left
    apply Equiv.ext
    intro i; fin_cases i
    · exact h
    · have h1 : g 1 ≠ g 0 := g.injective.ne (by decide)
      rw [h] at h1
      exact (fin2_eq (g 1)).resolve_left h1
  · right
    have h0 : g 0 = 1 := (fin2_eq (g 0)).resolve_left h
    apply Equiv.ext
    intro i; fin_cases i
    · exact h0
    · have h1 : g 1 ≠ g 0 := g.injective.ne (by decide)
      rw [h0] at h1
      exact (fin2_eq (g 1)).resolve_right h1

noncomputable def ρQ : G →* Aut Q where
  toFun g := if g = 1 then 1 else swapQ
  map_one' := if_pos rfl
  map_mul' g1 g2 := by
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
      intro h; have := Equiv.congr_fun h 0; simp at this
    rcases perm_fin2_cases g1 with rfl | rfl <;> rcases perm_fin2_cases g2 with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · have hsq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
      simp only [hsq, ↓reduceIte, hne]
      ext
      exact swapQ_invol.symm

lemma ρQ_over_Base (g : G) : (ρQ g).hom ≫ pQ = pQ := by
  rcases perm_fin2_cases g with rfl | rfl
  · simp only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte]; exact Category.id_comp pQ
  · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
      intro h; have := Equiv.congr_fun h 0; simp at this
    simp only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, swapQ]
    rw [pQ, ← Category.assoc, swapQ_hom_ι, Category.assoc, swapX_hom, pX, ← Spec.map_comp]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c; exact swapR_algebraMap c

lemma ρQ_πQ (g : G) : (ρQ g).hom ≫ πQ = πQ := by
  rcases perm_fin2_cases g with rfl | rfl
  · simp only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte]; exact Category.id_comp πQ
  · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
      intro h; have := Equiv.congr_fun h 0; simp at this
    simp only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, swapQ]
    rw [← cancel_mono Y_open.ι, Category.assoc, πQ_comp_ι, ← Category.assoc, swapQ_hom_ι,
      Category.assoc, swapX_hom, πAff, ← Spec.map_comp]
    congr 1
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b; exact b.2

/-! General Affine Involution Quotient Property -/

lemma isIntegral_of_involution {A : Type} [CommRing A]
    (σ : A ≃+* A) (hσ : ∀ a, σ (σ a) = a)
    {B : Subring A} (hB : ∀ a, a ∈ B ↔ σ a = a) :
    letI : Algebra ↥B A := B.subtype.toAlgebra
    Algebra.IsIntegral ↥B A := by
  letI : Algebra ↥B A := B.subtype.toAlgebra
  refine ⟨fun a => ?_⟩
  by_cases hnt : Nontrivial ↥B
  · let s1 : ↥B := ⟨a + σ a, (hB _).mpr (by rw [map_add, hσ, add_comm])⟩
    let s2 : ↥B := ⟨a * σ a, (hB _).mpr (by rw [map_mul, hσ, mul_comm])⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2, ?_, ?_⟩
    · have hlt1 : (Polynomial.C s1 * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial ↥B).degree := by
        calc (Polynomial.C s1 * Polynomial.X).degree ≤ (Polynomial.C s1).degree + Polynomial.X.degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 : Polynomial ↥B).degree := by rw [Polynomial.degree_X_pow]; rfl
      apply Polynomial.Monic.add_of_left
      · exact (Polynomial.monic_X_pow 2).sub_of_left hlt1
      · calc (Polynomial.C s2).degree ≤ 0 := Polynomial.degree_C_le
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X : Polynomial ↥B).degree := by
              rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt1, Polynomial.degree_X_pow]; rfl
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change a ^ 2 - (a + σ a) * a + a * σ a = 0
      ring
  · have hsub : Subsingleton ↥B := not_nontrivial_iff_subsingleton.mp hnt
    have h10 : (1 : A) = 0 := congrArg Subtype.val (Subsingleton.elim (1 : ↥B) 0)
    have hsubA : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    exact ⟨Polynomial.X, Polynomial.monic_X, Subsingleton.elim _ _⟩

lemma affine_involution_uniq {A' : Type} [CommRing A']
    (σ' : A' ≃+* A') (hσ' : ∀ a, σ' (σ' a) = a)
    {B' : Subring A'} (hB' : ∀ a, a ∈ B' ↔ σ' a = a)
    (Z : Scheme.{0}) (g1 g2 : Spec (.of ↥B') ⟶ Z)
    (hEq : Spec.map (CommRingCat.ofHom B'.subtype) ≫ g1 = Spec.map (CommRingCat.ofHom B'.subtype) ≫ g2) :
    g1 = g2 := by
  letI : Algebra ↥B' A' := B'.subtype.toAlgebra
  haveI : Algebra.IsIntegral ↥B' A' := isIntegral_of_involution σ' hσ' hB'
  have hsurj' : Function.Surjective (Spec.map (CommRingCat.ofHom B'.subtype)) := by
    intro y
    haveI : y.asIdeal.IsPrime := y.isPrime
    have hbot' : (⊥ : Ideal A').comap (algebraMap ↥B' A') ≤ y.asIdeal := by
      intro b hb; rw [Ideal.mem_comap, Ideal.mem_bot] at hb
      have : b = 0 := Subtype.ext hb
      rw [this]; exact y.asIdeal.zero_mem
    rcases Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal (⊥ : Ideal A') hbot' with ⟨P, _, hP, hPo⟩
    exact ⟨⟨P, hP⟩, PrimeSpectrum.ext hPo⟩
  have hpts : ∀ y : Spec (.of ↥B'), g1 y = g2 y := by
    intro y
    rcases hsurj' y with ⟨x, rfl⟩
    have := congrArg (fun φ : Spec (.of A') ⟶ Z => φ x) hEq
    exact this
  have hex_nbhd : ∀ y : Spec (.of ↥B'), ∃ (b : ↥B') (W : Z.Opens),
      IsAffineOpen W ∧ y ∈ PrimeSpectrum.basicOpen b ∧
      PrimeSpectrum.basicOpen b ≤ g1 ⁻¹ᵁ W := by
    intro y
    let U_aff := Z.affineCover.f (Z.affineCover.idx (g1 y))
    let W : Z.Opens := U_aff.opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange U_aff
    have hyW : y ∈ g1 ⁻¹ᵁ W := Z.affineCover.covers (g1 y)
    have hopen : IsOpen ((g1 ⁻¹ᵁ W).1 : Set (PrimeSpectrum ↥B')) := (g1 ⁻¹ᵁ W).isOpen
    rcases PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyW hopen with ⟨_, ⟨b, rfl⟩, hyb, hsub⟩
    exact ⟨b, W, hW, hyb, hsub⟩
  choose bOf WOf hWaff hbmem hble using hex_nbhd
  let V : Spec (.of ↥B') → (Spec (.of ↥B')).Opens := fun y => specBasicOpen (bOf y)
  have hVcov : TopologicalSpace.IsOpenCover V := by
    change ⨆ y, V y = ⊤
    ext y
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    exact ⟨y, hbmem y⟩
  let 𝒰 := (Spec (.of ↥B')).openCoverOfIsOpenCover V hVcov
  apply 𝒰.hom_ext
  intro y
  change (V y).ι ≫ g1 = (V y).ι ≫ g2
  have hle2 : V y ≤ g2 ⁻¹ᵁ WOf y := by
    intro z hz
    change g2 z ∈ (WOf y : Set Z)
    rw [← hpts z]
    exact hble y hz
  let g1_y : (V y).toScheme ⟶ (WOf y).toScheme :=
    IsOpenImmersion.lift (WOf y).ι ((V y).ι ≫ g1) (by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hble y z.2)
  let g2_y : (V y).toScheme ⟶ (WOf y).toScheme :=
    IsOpenImmersion.lift (WOf y).ι ((V y).ι ≫ g2) (by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hle2 z.2)
  have hg1_y : g1_y ≫ (WOf y).ι = (V y).ι ≫ g1 := IsOpenImmersion.lift_fac _ _ _
  have hg2_y : g2_y ≫ (WOf y).ι = (V y).ι ≫ g2 := IsOpenImmersion.lift_fac _ _ _
  rw [← hg1_y, ← hg2_y]
  congr 1
  let isoB := basicOpenIsoSpecAway (R := CommRingCat.of ↥B') (bOf y)
  let isoA := basicOpenIsoSpecAway (R := CommRingCat.of A') (bOf y).1
  letI : IsAffine (WOf y).toScheme := hWaff y
  let isoW := (WOf y).toScheme.isoSpec
  rw [← cancel_epi isoB.inv, ← cancel_mono isoW.hom]
  have hby_unit : IsUnit (((algebraMap A' (Localization.Away (bOf y).1)).comp B'.subtype) (bOf y)) :=
    IsLocalization.Away.algebraMap_isUnit (bOf y).1
  let ιby : Localization.Away (bOf y) →+* Localization.Away (bOf y).1 :=
    IsLocalization.Away.lift (bOf y) hby_unit
  have hιby_eq : ∀ w : ↥B', ιby (algebraMap ↥B' _ w) = algebraMap A' _ w.1 :=
    IsLocalization.Away.lift_eq (bOf y) hby_unit
  have hring_eq : ∀ φ1 φ2 : Spec (.of (Localization.Away (bOf y))) ⟶ Spec Γ((WOf y).toScheme, ⊤),
      Spec.map (CommRingCat.ofHom ιby) ≫ φ1 = Spec.map (CommRingCat.ofHom ιby) ≫ φ2 → φ1 = φ2 := by
    intro φ1 φ2 hcomp
    obtain ⟨r1, rfl⟩ := Spec.map_surjective φ1
    obtain ⟨r2, rfl⟩ := Spec.map_surjective φ2
    rw [← Spec.map_comp, ← Spec.map_comp] at hcomp
    have hrm := Spec.map_injective hcomp
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have hx : ιby (r1.hom x) = ιby (r2.hom x) := congrArg (fun f => f x) hrm
    have hinj : Function.Injective ιby := by
      intro u1 u2 hu
      obtain ⟨⟨x1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (bOf y)) u1
      obtain ⟨⟨x2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (bOf y)) u2
      rcases s1 with ⟨s1v, ⟨n1, rfl⟩⟩
      rcases s2 with ⟨s2v, ⟨n2, rfl⟩⟩
      have hlift_mk : ∀ (x : ↥B') (n : ℕ),
          ιby (IsLocalization.mk' (Localization.Away (bOf y)) x (⟨(bOf y) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y))) =
          IsLocalization.mk' (Localization.Away (bOf y).1) x.1 (⟨(bOf y).1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y).1) := by
        intro x n
        have h1 : algebraMap A' (Localization.Away (bOf y).1) ((bOf y).1 ^ n) *
            ιby (IsLocalization.mk' (Localization.Away (bOf y)) x (⟨(bOf y) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y))) =
            algebraMap A' (Localization.Away (bOf y).1) x.1 := by
          have heq : algebraMap ↥B' (Localization.Away (bOf y)) ((bOf y) ^ n) *
              IsLocalization.mk' (Localization.Away (bOf y)) x (⟨(bOf y) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y)) =
              algebraMap ↥B' (Localization.Away (bOf y)) x :=
            IsLocalization.mk'_spec' (Localization.Away (bOf y)) x (⟨(bOf y) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y))
          have hmap := congrArg ιby heq
          rw [map_mul, hιby_eq, hιby_eq] at hmap
          exact hmap
        have h2 : algebraMap A' (Localization.Away (bOf y).1) ((bOf y).1 ^ n) *
            IsLocalization.mk' (Localization.Away (bOf y).1) x.1 (⟨(bOf y).1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y).1) =
            algebraMap A' (Localization.Away (bOf y).1) x.1 :=
          IsLocalization.mk'_spec' (Localization.Away (bOf y).1) x.1 (⟨(bOf y).1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (bOf y).1)
        have hu_pow : IsUnit (algebraMap A' (Localization.Away (bOf y).1) ((bOf y).1 ^ n)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (bOf y).1).pow n
        exact hu_pow.mul_left_cancel (h1.trans h2.symm)
      rw [hlift_mk, hlift_mk, IsLocalization.mk'_eq_iff_eq,
        IsLocalization.eq_iff_exists (Submonoid.powers (bOf y).1)] at hu
      rcases hu with ⟨⟨cv, ⟨k, rfl⟩⟩, hce⟩
      rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers (bOf y))]
      refine ⟨⟨(bOf y) ^ k, ⟨k, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      simpa using hce
    exact hinj hx
  apply hring_eq
  have hcomm : Spec.map (CommRingCat.ofHom ιby) ≫ isoB.inv ≫ (V y).ι =
      isoA.inv ≫ (specBasicOpen (bOf y).1).ι ≫
        Spec.map (CommRingCat.ofHom B'.subtype) := by
    have hB : isoB.inv ≫ (V y).ι = Spec.map (CommRingCat.ofHom (algebraMap ↥B' (Localization.Away (bOf y)))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of ↥B') (bOf y), Iso.inv_hom_id_assoc]
    have hA : isoA.inv ≫ (specBasicOpen (bOf y).1).ι =
        Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (bOf y).1))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A') (bOf y).1, Iso.inv_hom_id_assoc]
    rw [hB, ← Category.assoc isoA.inv, hA, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact hιby_eq b
  rw [← cancel_mono isoW.inv, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono (WOf y).ι]
  have hL1 : ((Spec.map (CommRingCat.ofHom ιby) ≫ isoB.inv ≫ g1_y) ≫ (WOf y).ι) =
      (Spec.map (CommRingCat.ofHom ιby) ≫ isoB.inv ≫ (V y).ι) ≫ g1 := by
    simp only [Category.assoc, hg1_y]
  have hL2 : ((Spec.map (CommRingCat.ofHom ιby) ≫ isoB.inv ≫ g2_y) ≫ (WOf y).ι) =
      (Spec.map (CommRingCat.ofHom ιby) ≫ isoB.inv ≫ (V y).ι) ≫ g2 := by
    simp only [Category.assoc, hg2_y]
  rw [hL1, hL2, hcomm]
  simp only [Category.assoc, hEq]

lemma affine_involution_loc_inv {A : Type} [CommRing A]
    (σ : A ≃+* A) (hσ : ∀ a, σ (σ a) = a)
    (B : Subring A) (hB : ∀ a, a ∈ B ↔ σ a = a) (b : ↥B) :
    let hσu : IsUnit (((algebraMap A (Localization.Away b.1)).comp σ.toRingHom) b.1) := by
      change IsUnit (algebraMap A (Localization.Away b.1) (σ b.1))
      rw [(hB b.1).mp b.2]; exact IsLocalization.Away.algebraMap_isUnit b.1
    let hιu : IsUnit (((algebraMap A (Localization.Away b.1)).comp B.subtype) b) :=
      IsLocalization.Away.algebraMap_isUnit b.1
    let σb : Localization.Away b.1 →+* Localization.Away b.1 :=
      IsLocalization.Away.lift b.1 hσu
    let ιb : Localization.Away b →+* Localization.Away b.1 :=
      IsLocalization.Away.lift b hιu
    (∀ z : Localization.Away b.1, σb z = z ↔ ∃ w : Localization.Away b, ιb w = z) ∧
    Function.Injective ιb := by
  intro hσu hιu σb ιb
  have hb_fix : σ b.1 = b.1 := (hB b.1).mp b.2
  have hσb_eq : ∀ a : A, σb (algebraMap A _ a) = algebraMap A _ (σ a) :=
    IsLocalization.Away.lift_eq b.1 hσu
  have hιb_eq : ∀ w : ↥B, ιb (algebraMap ↥B _ w) = algebraMap A _ w.1 :=
    IsLocalization.Away.lift_eq b hιu
  have hιb_mk : ∀ (x : ↥B) (n : ℕ),
      ιb (IsLocalization.mk' (Localization.Away b) x (⟨b ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b)) =
      IsLocalization.mk' (Localization.Away b.1) x.1 (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1) := by
    intro x n
    have hu : IsUnit (algebraMap A (Localization.Away b.1) (b.1 ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit b.1).pow n
    apply hu.mul_left_cancel
    have h1 := congrArg ιb (IsLocalization.mk'_spec' (Localization.Away b) x (⟨b ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b))
    rw [map_mul, hιb_eq, hιb_eq] at h1
    exact h1.trans (IsLocalization.mk'_spec' (Localization.Away b.1) x.1 (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)).symm
  have hσb_mk : ∀ (a : A) (n : ℕ),
      σb (IsLocalization.mk' (Localization.Away b.1) a (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)) =
      IsLocalization.mk' (Localization.Away b.1) (σ a) (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1) := by
    intro a n
    have hu : IsUnit (algebraMap A (Localization.Away b.1) (b.1 ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit b.1).pow n
    apply hu.mul_left_cancel
    have h1 := congrArg σb (IsLocalization.mk'_spec' (Localization.Away b.1) a (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1))
    rw [map_mul, hσb_eq, hσb_eq, map_pow, hb_fix] at h1
    exact h1.trans (IsLocalization.mk'_spec' (Localization.Away b.1) (σ a) (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)).symm
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨⟨a, ⟨s, ⟨n, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b.1) z
      rw [hσb_mk, IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers b.1)] at hz
      rcases hz with ⟨⟨c, ⟨k, rfl⟩⟩, hce⟩
      have hinv : σ (b.1 ^ (k + n) * a) = b.1 ^ (k + n) * a := by
        rw [map_mul, map_pow, hb_fix, pow_add, mul_assoc, mul_assoc]
        simpa using hce
      let xB : ↥B := ⟨b.1 ^ (k + n) * a, (hB _).mpr hinv⟩
      refine ⟨IsLocalization.mk' (Localization.Away b) xB (⟨b ^ (k + n + n), ⟨k + n + n, rfl⟩⟩ : Submonoid.powers b), ?_⟩
      rw [hιb_mk, IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers b.1)]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, xB, pow_add]
      ring
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨x, ⟨s, ⟨n, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) w
      rw [hιb_mk, hσb_mk, (hB x.1).mp x.2]
  · intro u1 u2 hu
    obtain ⟨⟨x1, ⟨s1, ⟨n1, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) u1
    obtain ⟨⟨x2, ⟨s2, ⟨n2, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) u2
    rw [hιb_mk, hιb_mk, IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers b.1)] at hu
    rcases hu with ⟨⟨c, ⟨k, rfl⟩⟩, hce⟩
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers b)]
    refine ⟨⟨b ^ k, ⟨k, rfl⟩⟩, Subtype.ext (by simpa using hce)⟩

lemma affine_involution_quotient_aux {A : Type} [CommRing A]
    (σ : A ≃+* A) (hσ : ∀ a, σ (σ a) = a) :
    let B : Subring A :=
      { carrier := { a : A | σ a = a }
        mul_mem' := fun {x y} hx hy => by change σ (x * y) = x * y; rw [map_mul, hx, hy]
        one_mem' := map_one σ
        add_mem' := fun {x y} hx hy => by change σ (x + y) = x + y; rw [map_add, hx, hy]
        zero_mem' := map_zero σ
        neg_mem' := fun {x} hx => by change σ (-x) = -x; rw [map_neg, hx] }
    let πA : Spec (.of A) ⟶ Spec (.of ↥B) := Spec.map (CommRingCat.ofHom B.subtype)
    let σSpec : Spec (.of A) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom σ.toRingHom)
    ∀ (Z : Scheme.{0}) (f : Spec (.of A) ⟶ Z),
      σSpec ≫ f = f → ∃! g : Spec (.of ↥B) ⟶ Z, πA ≫ g = f := by
  intro B πA σSpec
  letI : Algebra ↥B A := B.subtype.toAlgebra
  haveI : Algebra.IsIntegral ↥B A := isIntegral_of_involution σ hσ (fun _ => Iff.rfl)
  have hπA_surj : Function.Surjective πA := by
    intro y
    haveI : y.asIdeal.IsPrime := y.isPrime
    have hbot : (⊥ : Ideal A).comap (algebraMap ↥B A) ≤ y.asIdeal := by
      intro b hb; rw [Ideal.mem_comap, Ideal.mem_bot] at hb
      have : b = 0 := Subtype.ext hb
      rw [this]; exact y.asIdeal.zero_mem
    rcases Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal ⊥ hbot with ⟨P, _, hPprime, hPover⟩
    exact ⟨⟨P, hPprime⟩, PrimeSpectrum.ext hPover⟩
  intro Z f hf
  -- For each y : Spec B, find b : B and affine open W ⊆ Z with y ∈ D(b) and D_A(b) ≤ f⁻¹ W
  have hex_bW : ∀ y : Spec (.of ↥B), ∃ (b : ↥B) (W : Z.Opens),
      IsAffineOpen W ∧ y ∈ PrimeSpectrum.basicOpen b ∧
      PrimeSpectrum.basicOpen b.1 ≤ f ⁻¹ᵁ W := by
    intro y
    rcases hπA_surj y with ⟨x, hxy⟩
    let U_aff := Z.affineCover.f (Z.affineCover.idx (f x))
    let W : Z.Opens := U_aff.opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange U_aff
    have hxW : x ∈ f ⁻¹ᵁ W := Z.affineCover.covers (f x)
    have hσxW : σSpec x ∈ f ⁻¹ᵁ W := by
      change f (σSpec x) ∈ (W : Set Z)
      have : f (σSpec x) = (σSpec ≫ f) x := rfl
      rw [this, hf]; exact hxW
    have hopen : IsOpen ((f ⁻¹ᵁ W).1 : Set (PrimeSpectrum A)) := (f ⁻¹ᵁ W).isOpen
    rcases PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxW hopen with ⟨_, ⟨a1, rfl⟩, hxa1, hsub1⟩
    by_cases hfix : σSpec x = x
    · let b : ↥B := ⟨a1 * σ a1, by change σ (a1 * σ a1) = a1 * σ a1; rw [map_mul, hσ, mul_comm]⟩
      refine ⟨b, W, hW, ?_, ?_⟩
      · rw [← hxy]
        change a1 * σ a1 ∉ x.asIdeal
        have hσa1 : σ a1 ∉ x.asIdeal := by
          have : σ a1 ∈ x.asIdeal ↔ a1 ∈ (σSpec x).asIdeal := Iff.rfl
          rw [this, hfix]; exact hxa1
        exact fun h => (x.isPrime.mem_or_mem h).elim hxa1 hσa1
      · intro z hz
        have hza1 : a1 ∉ z.asIdeal := fun h => hz (z.asIdeal.mul_mem_right (σ a1) h)
        exact hsub1 hza1
    · have hnotle : ¬ (σSpec x).asIdeal ≤ x.asIdeal := by
        intro hle
        apply hfix
        apply PrimeSpectrum.ext
        apply le_antisymm hle
        intro r hr
        have h1 : σ r ∈ (σSpec x).asIdeal := by
          change σ (σ r) ∈ x.asIdeal; rwa [hσ]
        exact hle h1
      rcases SetLike.not_le_iff_exists.mp hnotle with ⟨c, hcσ, hcx⟩
      let a' : A := a1 * c
      have ha'x : a' ∉ x.asIdeal := fun h => (x.isPrime.mem_or_mem h).elim hxa1 hcx
      have hσa'x : σ a' ∈ x.asIdeal := by
        change a' ∈ (σSpec x).asIdeal
        exact (σSpec x).asIdeal.mul_mem_left a1 hcσ
      let b : ↥B := ⟨a' + σ a', by change σ (a' + σ a') = a' + σ a'; rw [map_add, hσ, add_comm]⟩
      refine ⟨b, W, hW, ?_, ?_⟩
      · rw [← hxy]
        change a' + σ a' ∉ x.asIdeal
        intro hadd
        have : a' = (a' + σ a') - σ a' := by ring
        rw [this] at ha'x
        exact ha'x (x.asIdeal.sub_mem hadd hσa'x)
      · intro z hz
        change a' + σ a' ∉ z.asIdeal at hz
        by_cases hza' : a' ∉ z.asIdeal
        · have hza1 : a1 ∉ z.asIdeal := fun h => hza' (z.asIdeal.mul_mem_right c h)
          exact hsub1 hza1
        · push Not at hza'
          have hzσ : σ a' ∉ z.asIdeal := fun h => hz (z.asIdeal.add_mem hza' h)
          have hσz_a1 : a1 ∉ (σSpec z).asIdeal := by
            change σ a1 ∉ z.asIdeal
            intro h
            have : σ a' = σ a1 * σ c := map_mul σ a1 c
            exact hzσ (this ▸ z.asIdeal.mul_mem_right (σ c) h)
          have hmem : σSpec z ∈ f ⁻¹ᵁ W := hsub1 hσz_a1
          change f z ∈ (W : Set Z)
          have hfeq : f (σSpec z) = f z := by
            have : f (σSpec z) = (σSpec ≫ f) z := rfl
            rw [this, hf]
          rw [← hfeq]; exact hmem
  choose bOf WOf hWaff hbmem hble using hex_bW
  let V : Spec (.of ↥B) → (Spec (.of ↥B)).Opens := fun y => specBasicOpen (bOf y)
  have hVcov : TopologicalSpace.IsOpenCover V := by
    change ⨆ y, V y = ⊤
    ext y
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    exact ⟨y, hbmem y⟩
  let 𝒰 := (Spec (.of ↥B)).openCoverOfIsOpenCover V hVcov
  have hlocal : ∀ y : Spec (.of ↥B), ∃ gy : (V y).toScheme ⟶ Z,
      (specBasicOpen (bOf y).1).ι ≫ f =
      IsOpenImmersion.lift (V y).ι ((specBasicOpen (bOf y).1).ι ≫ πA) (by
        rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2) ≫ gy := by
    intro y
    let b := bOf y
    let W := WOf y
    letI : IsAffine W.toScheme := hWaff y
    let isoB := basicOpenIsoSpecAway (R := CommRingCat.of ↥B) b
    let isoA := basicOpenIsoSpecAway (R := CommRingCat.of A) b.1
    let isoW := W.toScheme.isoSpec
    let fW : (specBasicOpen b.1).toScheme ⟶ W.toScheme :=
      IsOpenImmersion.lift W.ι ((specBasicOpen b.1).ι ≫ f) (by
        rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hble y z.2)
    have hfW : fW ≫ W.ι = (specBasicOpen b.1).ι ≫ f :=
      IsOpenImmersion.lift_fac _ _ _
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (isoA.inv ≫ fW ≫ isoW.hom)
    have hσu : IsUnit (((algebraMap A (Localization.Away b.1)).comp σ.toRingHom) b.1) := by
      change IsUnit (algebraMap A (Localization.Away b.1) (σ b.1))
      rw [b.2]; exact IsLocalization.Away.algebraMap_isUnit b.1
    have hιu : IsUnit (((algebraMap A (Localization.Away b.1)).comp B.subtype) b) :=
      IsLocalization.Away.algebraMap_isUnit b.1
    let σb : Localization.Away b.1 →+* Localization.Away b.1 :=
      IsLocalization.Away.lift b.1 hσu
    let ιb : Localization.Away b →+* Localization.Away b.1 :=
      IsLocalization.Away.lift b hιu
    have hσb_comm : Spec.map (CommRingCat.ofHom σb) ≫ isoA.inv ≫ (specBasicOpen b.1).ι =
        isoA.inv ≫ (specBasicOpen b.1).ι ≫ σSpec := by
      have hA : isoA.inv ≫ (specBasicOpen b.1).ι =
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b.1))) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) b.1, Iso.inv_hom_id_assoc]
      rw [hA, ← Category.assoc isoA.inv, hA, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change σb (algebraMap A _ a) = algebraMap A _ (σ a)
      exact IsLocalization.Away.lift_eq b.1 hσu a
    have hφ_inv : ∀ s : Γ(W.toScheme, ⊤), σb (φ.hom s) = φ.hom s := by
      have hspec : Spec.map (CommRingCat.ofHom σb) ≫ Spec.map φ = Spec.map φ := by
        rw [hφ, ← cancel_mono isoW.inv]
        have h1 : (Spec.map (CommRingCat.ofHom σb) ≫ isoA.inv ≫ fW ≫ isoW.hom) ≫ isoW.inv =
            Spec.map (CommRingCat.ofHom σb) ≫ isoA.inv ≫ fW := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have h2 : (isoA.inv ≫ fW ≫ isoW.hom) ≫ isoW.inv = isoA.inv ≫ fW := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [h1, h2, ← cancel_mono W.ι]
        have hL : (Spec.map (CommRingCat.ofHom σb) ≫ isoA.inv ≫ fW) ≫ W.ι =
            (Spec.map (CommRingCat.ofHom σb) ≫ isoA.inv ≫ (specBasicOpen b.1).ι) ≫ f := by
          simp only [Category.assoc, hfW]
        have hR : (isoA.inv ≫ fW) ≫ W.ι = isoA.inv ≫ (specBasicOpen b.1).ι ≫ f := by
          simp only [Category.assoc, hfW]
        rw [hL, hR, hσb_comm]
        simp only [Category.assoc, hf]
      rw [← Spec.map_comp] at hspec
      have hring := Spec.map_injective hspec
      intro s; exact congrArg (fun m => m s) hring
    rcases affine_involution_loc_inv σ hσ B (fun _ => Iff.rfl) b with ⟨hinv_iff, hιb_inj⟩
    have hlift_ex : ∀ s : Γ(W.toScheme, ⊤), ∃ w : Localization.Away b, ιb w = φ.hom s :=
      fun s => (hinv_iff (φ.hom s)).mp (hφ_inv s)
    choose ψfun hψfun using hlift_ex
    let ψ : Γ(W.toScheme, ⊤) →+* Localization.Away b :=
      { toFun := ψfun
        map_one' := hιb_inj (by rw [hψfun 1, map_one, map_one])
        map_mul' := fun s1 s2 => hιb_inj (by rw [hψfun (s1 * s2), map_mul, map_mul, hψfun s1, hψfun s2])
        map_zero' := hιb_inj (by rw [hψfun 0, map_zero, map_zero])
        map_add' := fun s1 s2 => hιb_inj (by rw [hψfun (s1 + s2), map_add, map_add, hψfun s1, hψfun s2]) }
    let gy : (V y).toScheme ⟶ Z := isoB.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ isoW.inv ≫ W.ι
    refine ⟨gy, ?_⟩
    have hι_comm : isoA.inv ≫ IsOpenImmersion.lift (V y).ι
        ((specBasicOpen b.1).ι ≫ πA) (by
          rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2) ≫ isoB.hom =
        Spec.map (CommRingCat.ofHom ιb) := by
      have hB : isoB.inv ≫ (V y).ι = Spec.map (CommRingCat.ofHom (algebraMap ↥B (Localization.Away b))) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of ↥B) b, Iso.inv_hom_id_assoc]
      have hA : isoA.inv ≫ (specBasicOpen b.1).ι =
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b.1))) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) b.1, Iso.inv_hom_id_assoc]
      have hmono : Mono (Spec.map (CommRingCat.ofHom (algebraMap ↥B (Localization.Away b)))) := by
        rw [← hB]; infer_instance
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap ↥B (Localization.Away b)))),
        ← Spec.map_comp]
      have hcomp : CommRingCat.ofHom (algebraMap ↥B (Localization.Away b)) ≫ CommRingCat.ofHom ιb =
          CommRingCat.ofHom B.subtype ≫ CommRingCat.ofHom (algebraMap A (Localization.Away b.1)) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro w
        change ιb (algebraMap ↥B _ w) = algebraMap A _ w.1
        exact IsLocalization.Away.lift_eq b hιu w
      rw [hcomp, Spec.map_comp, ← hA, ← hB]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (isoA.inv ≫ ·) (IsOpenImmersion.lift_fac _ _ _)
    rw [← cancel_epi isoA.inv, ← hfW]
    dsimp only [gy]
    have hL : isoA.inv ≫
        IsOpenImmersion.lift (V y).ι ((specBasicOpen b.1).ι ≫ πA) (by
          rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2) ≫
        isoB.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ isoW.inv ≫ W.ι =
        (isoA.inv ≫
          IsOpenImmersion.lift (V y).ι ((specBasicOpen b.1).ι ≫ πA) (by
            rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2) ≫ isoB.hom) ≫
        Spec.map (CommRingCat.ofHom ψ) ≫ isoW.inv ≫ W.ι := by
      simp only [Category.assoc]
    rw [hL, hι_comm, ← Category.assoc (Spec.map (CommRingCat.ofHom ιb)), ← Spec.map_comp]
    have hψ_comp : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom ιb = φ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s; exact hψfun s
    rw [hψ_comp, hφ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  choose gy hgy using hlocal
  have hcompat : ∀ y1 y2 : Spec (.of ↥B),
      pullback.fst (𝒰.f y1) (𝒰.f y2) ≫ gy y1 = pullback.snd (𝒰.f y1) (𝒰.f y2) ≫ gy y2 := by
    intro y1 y2
    let b12 : ↥B := bOf y1 * bOf y2
    let P12 := pullback (𝒰.f y1) (𝒰.f y2)
    let toB : P12 ⟶ Spec (.of ↥B) := pullback.fst (𝒰.f y1) (𝒰.f y2) ≫ 𝒰.f y1
    have htoB_snd : pullback.snd (𝒰.f y1) (𝒰.f y2) ≫ 𝒰.f y2 = toB := by
      exact (pullback.condition (f := 𝒰.f y1) (g := 𝒰.f y2)).symm
    haveI : IsOpenImmersion (𝒰.f y1) := 𝒰.map_prop y1
    haveI : IsOpenImmersion (𝒰.f y2) := 𝒰.map_prop y2
    haveI : IsOpenImmersion (pullback.fst (𝒰.f y1) (𝒰.f y2)) := inferInstance
    haveI : IsOpenImmersion toB := IsOpenImmersion.comp (pullback.fst (𝒰.f y1) (𝒰.f y2)) (𝒰.f y1)
    have htoB_range : Set.range toB = (specBasicOpen b12 : Set (Spec (.of ↥B))) := by
      ext z
      change z ∈ Set.range toB ↔ z ∈ (PrimeSpectrum.basicOpen b12 : Set (PrimeSpectrum ↥B))
      rw [PrimeSpectrum.basicOpen_mul]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨(pullback.fst (𝒰.f y1) (𝒰.f y2) w).2, ?_⟩
        have : toB w = (V y2).ι (pullback.snd (𝒰.f y1) (𝒰.f y2) w) := by rw [← htoB_snd]; rfl
        rw [this]; exact (pullback.snd (𝒰.f y1) (𝒰.f y2) w).2
      · rintro ⟨h1, h2⟩
        let w1 : 𝒰.X y1 := ⟨z, h1⟩
        let w2 : 𝒰.X y2 := ⟨z, h2⟩
        have heq : 𝒰.f y1 w1 = 𝒰.f y2 w2 := rfl
        rcases Scheme.Pullback.exists_preimage_pullback w1 w2 heq with ⟨w, hw1, _⟩
        exact ⟨w, congrArg (𝒰.f y1) hw1⟩
    let isoP12 : P12 ≅ Spec (.of (Localization.Away b12)) :=
      (IsOpenImmersion.isoOfRangeEq toB (specBasicOpen b12).ι
        (by rw [htoB_range, Scheme.Opens.range_ι])).trans
        (basicOpenIsoSpecAway (R := CommRingCat.of ↥B) b12)
    rw [← cancel_epi isoP12.inv]
    have hσ12u : IsUnit (((algebraMap A (Localization.Away b12.1)).comp σ.toRingHom) b12.1) := by
      change IsUnit (algebraMap A (Localization.Away b12.1) (σ b12.1))
      rw [b12.2]; exact IsLocalization.Away.algebraMap_isUnit b12.1
    have hι12u : IsUnit (((algebraMap A (Localization.Away b12.1)).comp B.subtype) b12) :=
      IsLocalization.Away.algebraMap_isUnit b12.1
    let σ12_hom : Localization.Away b12.1 →+* Localization.Away b12.1 :=
      IsLocalization.Away.lift b12.1 hσ12u
    have hσ12_invol : ∀ x, σ12_hom (σ12_hom x) = x := by
      have h : σ12_hom.comp σ12_hom = RingHom.id _ := by
        apply IsLocalization.ringHom_ext (Submonoid.powers b12.1)
        ext a
        change σ12_hom (σ12_hom (algebraMap A _ a)) = algebraMap A _ a
        rw [IsLocalization.Away.lift_eq b12.1 hσ12u]
        change σ12_hom (algebraMap A _ (σ a)) = algebraMap A _ a
        rw [IsLocalization.Away.lift_eq b12.1 hσ12u]
        change algebraMap A _ (σ (σ a)) = algebraMap A _ a
        rw [hσ]
      exact RingHom.congr_fun h
    let σ12 : Localization.Away b12.1 ≃+* Localization.Away b12.1 :=
      { toFun := σ12_hom, invFun := σ12_hom, left_inv := hσ12_invol, right_inv := hσ12_invol,
        map_mul' := map_mul σ12_hom, map_add' := map_add σ12_hom }
    let ι12 : Localization.Away b12 →+* Localization.Away b12.1 :=
      IsLocalization.Away.lift b12 hι12u
    rcases affine_involution_loc_inv σ hσ B (fun _ => Iff.rfl) b12 with ⟨hinv12, hι12_inj⟩
    let eB12 : Localization.Away b12 ≃+* ↥ι12.range :=
      RingEquiv.ofBijective ι12.rangeRestrict ⟨fun x y h => hι12_inj (congrArg Subtype.val h),
        fun ⟨z, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have hB12_char : ∀ z : Localization.Away b12.1, z ∈ ι12.range ↔ σ12 z = z :=
      fun z => (hinv12 z).symm
    let isoEB12 : Spec (.of ↥ι12.range) ≅ Spec (.of (Localization.Away b12)) :=
      specIsoOfRingEquiv eB12
    rw [← cancel_epi isoEB12.hom]
    apply affine_involution_uniq σ12 hσ12_invol hB12_char Z
    let isoA12 := basicOpenIsoSpecAway (R := CommRingCat.of A) b12.1
    have hspec_ι12 : Spec.map (CommRingCat.ofHom ι12.range.subtype) ≫ isoEB12.hom =
        Spec.map (CommRingCat.ofHom ι12) := by
      dsimp only [isoEB12, specIsoOfRingEquiv]
      rw [← Spec.map_comp]
      rfl
    have hisoP12_toB : isoP12.inv ≫ toB = Spec.map (CommRingCat.ofHom (algebraMap ↥B (Localization.Away b12))) := by
      dsimp only [isoP12]
      rw [Iso.trans_inv, Category.assoc]
      have h1 : (IsOpenImmersion.isoOfRangeEq toB (specBasicOpen b12).ι
          (by rw [htoB_range, Scheme.Opens.range_ι])).inv ≫ toB = (specBasicOpen b12).ι :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      rw [h1, ← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of ↥B) b12, Iso.inv_hom_id_assoc]
    have hA12_comm : Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ toB =
        isoA12.inv ≫ (specBasicOpen b12.1).ι ≫ πA := by
      have hA : isoA12.inv ≫ (specBasicOpen b12.1).ι =
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b12.1))) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) b12.1, Iso.inv_hom_id_assoc]
      rw [hisoP12_toB, ← Category.assoc isoA12.inv, hA, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro w
      change ι12 (algebraMap ↥B _ w) = algebraMap A _ w.1
      exact IsLocalization.Away.lift_eq b12 hι12u w
    have hside : ∀ (yi : Spec (.of ↥B)) (proj : P12 ⟶ (V yi).toScheme) (hproj : proj ≫ (V yi).ι = toB)
        (hle : specBasicOpen b12.1 ≤ specBasicOpen (bOf yi).1),
        Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ proj ≫ gy yi =
        isoA12.inv ≫ (specBasicOpen b12.1).ι ≫ f := by
      intro yi proj hproj hle
      let lift_i := IsOpenImmersion.lift (V yi).ι
        ((specBasicOpen (bOf yi).1).ι ≫ πA) (by
          rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2)
      have hinc : isoA12.inv ≫ (Spec (.of A)).homOfLE hle ≫ lift_i =
          Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ proj := by
        rw [← cancel_mono (V yi).ι]
        have hL : (isoA12.inv ≫ (Spec (.of A)).homOfLE hle ≫ lift_i) ≫ (V yi).ι =
            isoA12.inv ≫ (specBasicOpen b12.1).ι ≫ πA := by
          have hlift : lift_i ≫ (V yi).ι = (specBasicOpen (bOf yi).1).ι ≫ πA :=
            IsOpenImmersion.lift_fac _ _ _
          have h1 : ((Spec (.of A)).homOfLE hle ≫ lift_i) ≫ (V yi).ι = (specBasicOpen b12.1).ι ≫ πA := by
            rw [Category.assoc, hlift, ← Category.assoc, Scheme.homOfLE_ι]
          rw [Category.assoc, h1]
        have hR : (Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ proj) ≫ (V yi).ι =
            isoA12.inv ≫ (specBasicOpen b12.1).ι ≫ πA := by
          rw [Category.assoc, Category.assoc, hproj, hA12_comm]
        exact hL.trans hR.symm
      have h1 : Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ proj ≫ gy yi =
          (Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ proj) ≫ gy yi := by
        simp only [Category.assoc]
      have h2 : ((Spec (.of A)).homOfLE hle ≫ lift_i) ≫ gy yi = (specBasicOpen b12.1).ι ≫ f := by
        rw [Category.assoc, ← hgy yi, ← Category.assoc, Scheme.homOfLE_ι]
      rw [h1, ← hinc, Category.assoc, h2]
    rw [← Category.assoc _ isoEB12.hom, hspec_ι12, ← Category.assoc _ isoEB12.hom, hspec_ι12]
    have hle1 : specBasicOpen b12.1 ≤ specBasicOpen (bOf y1).1 := by
      intro z hz; exact fun h => hz (z.asIdeal.mul_mem_right (bOf y2).1 h)
    have hle2 : specBasicOpen b12.1 ≤ specBasicOpen (bOf y2).1 := by
      intro z hz; exact fun h => hz (z.asIdeal.mul_mem_left (bOf y1).1 h)
    let pf : P12 ⟶ (V y1).toScheme := pullback.fst (𝒰.f y1) (𝒰.f y2)
    let ps : P12 ⟶ (V y2).toScheme := pullback.snd (𝒰.f y1) (𝒰.f y2)
    change Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ pf ≫ gy y1 =
      Spec.map (CommRingCat.ofHom ι12) ≫ isoP12.inv ≫ ps ≫ gy y2
    exact (hside y1 pf rfl hle1).trans (hside y2 ps htoB_snd hle2).symm
  let g : Spec (.of ↥B) ⟶ Z := 𝒰.glueMorphisms gy hcompat
  have hg_eq : πA ≫ g = f := by
    let VA : Spec (.of ↥B) → (Spec (.of A)).Opens := fun y => specBasicOpen (bOf y).1
    have hVAcov : TopologicalSpace.IsOpenCover VA := by
      change ⨆ y, VA y = ⊤
      ext x
      simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
        Set.mem_univ, iff_true]
      exact ⟨πA x, hbmem (πA x)⟩
    let 𝒰A := (Spec (.of A)).openCoverOfIsOpenCover VA hVAcov
    apply 𝒰A.hom_ext
    intro y
    change (VA y).ι ≫ πA ≫ g = (VA y).ι ≫ f
    let lift_y := IsOpenImmersion.lift (V y).ι ((VA y).ι ≫ πA) (by
      rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact z.2)
    have hly : lift_y ≫ (V y).ι = (VA y).ι ≫ πA := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc, ← hly, Category.assoc]
    have hglue : (V y).ι ≫ g = gy y := 𝒰.ι_glueMorphisms gy hcompat y
    rw [hglue, ← hgy y]
  exact ⟨g, hg_eq, fun g' hg' =>
    affine_involution_uniq σ hσ (fun _ => Iff.rfl) Z g' g (hg'.trans hg_eq.symm)⟩

/-! Localized Involution Quotient & IsQuotientOver πQ -/

lemma affine_involution_quotient_away {A : Type} [CommRing A]
    (σ : A ≃+* A) (hσ : ∀ a, σ (σ a) = a)
    (B : Subring A) (hB : ∀ a, a ∈ B ↔ σ a = a) (b : ↥B) :
    let hσu : IsUnit (((algebraMap A (Localization.Away b.1)).comp σ.toRingHom) b.1) := by
      change IsUnit (algebraMap A (Localization.Away b.1) (σ b.1))
      rw [(hB b.1).mp b.2]; exact IsLocalization.Away.algebraMap_isUnit b.1
    let hιu : IsUnit (((algebraMap A (Localization.Away b.1)).comp B.subtype) b) :=
      IsLocalization.Away.algebraMap_isUnit b.1
    let σb : Localization.Away b.1 →+* Localization.Away b.1 := IsLocalization.Away.lift b.1 hσu
    let ιb : Localization.Away b →+* Localization.Away b.1 := IsLocalization.Away.lift b hιu
    ∀ (Z : Scheme.{0}) (f : Spec (.of (Localization.Away b.1)) ⟶ Z),
      Spec.map (CommRingCat.ofHom σb) ≫ f = f →
      ∃! g : Spec (.of (Localization.Away b)) ⟶ Z, Spec.map (CommRingCat.ofHom ιb) ≫ g = f := by
  intro hσu hιu σb ιb Z f hf
  have hb_fix : σ b.1 = b.1 := (hB b.1).mp b.2
  have hσb_eq : ∀ a : A, σb (algebraMap A _ a) = algebraMap A _ (σ a) :=
    IsLocalization.Away.lift_eq b.1 hσu
  have hιb_eq : ∀ w : ↥B, ιb (algebraMap ↥B _ w) = algebraMap A _ w.1 :=
    IsLocalization.Away.lift_eq b hιu
  have hσb_invol : ∀ z, σb (σb z) = z := by
    have h : σb.comp σb = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers b.1)
      apply RingHom.ext; intro a
      change σb (σb (algebraMap A _ a)) = algebraMap A _ a
      rw [hσb_eq, hσb_eq, hσ]
    exact RingHom.congr_fun h
  let σe : Localization.Away b.1 ≃+* Localization.Away b.1 :=
    { toFun := σb, invFun := σb, left_inv := hσb_invol, right_inv := hσb_invol,
      map_mul' := map_mul σb, map_add' := map_add σb }
  have hιb_mk : ∀ (x : ↥B) (n : ℕ),
      ιb (IsLocalization.mk' (Localization.Away b) x (⟨b ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b)) =
      IsLocalization.mk' (Localization.Away b.1) x.1 (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1) := by
    intro x n
    have hu : IsUnit (algebraMap A (Localization.Away b.1) (b.1 ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit b.1).pow n
    apply hu.mul_left_cancel
    have h1 := congrArg ιb (IsLocalization.mk'_spec' (Localization.Away b) x (⟨b ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b))
    rw [map_mul, hιb_eq, hιb_eq] at h1
    exact h1.trans (IsLocalization.mk'_spec' (Localization.Away b.1) x.1 (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)).symm
  have hσb_mk : ∀ (a : A) (n : ℕ),
      σb (IsLocalization.mk' (Localization.Away b.1) a (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)) =
      IsLocalization.mk' (Localization.Away b.1) (σ a) (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1) := by
    intro a n
    have hu : IsUnit (algebraMap A (Localization.Away b.1) (b.1 ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit b.1).pow n
    apply hu.mul_left_cancel
    have h1 := congrArg σb (IsLocalization.mk'_spec' (Localization.Away b.1) a (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1))
    rw [map_mul, hσb_eq, hσb_eq, map_pow, hb_fix] at h1
    exact h1.trans (IsLocalization.mk'_spec' (Localization.Away b.1) (σ a) (⟨b.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers b.1)).symm
  rcases affine_involution_loc_inv σ hσ B hB b with ⟨hinv_iff, hιb_inj⟩
  let B' : Subring (Localization.Away b.1) :=
    { carrier := { z | σe z = z }
      mul_mem' := fun {x y} hx hy => by change σe (x * y) = x * y; rw [map_mul, hx, hy]
      one_mem' := map_one σe
      add_mem' := fun {x y} hx hy => by change σe (x + y) = x + y; rw [map_add, hx, hy]
      zero_mem' := map_zero σe
      neg_mem' := fun {x} hx => by change σe (-x) = -x; rw [map_neg, hx] }
  have hιb_mem : ∀ w : Localization.Away b, ιb w ∈ B' := fun w => (hinv_iff (ιb w)).mpr ⟨w, rfl⟩
  let eB : Localization.Away b ≃+* ↥B' :=
    RingEquiv.ofBijective (ιb.codRestrict B' hιb_mem)
      ⟨fun u1 u2 h => hιb_inj (congrArg Subtype.val h),
       fun ⟨z, hz⟩ => by rcases (hinv_iff z).mp hz with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩⟩
  let isoE : Spec (.of ↥B') ≅ Spec (.of (Localization.Away b)) :=
    specIsoOfRingEquiv eB
  have hspec_ι : Spec.map (CommRingCat.ofHom B'.subtype) ≫ isoE.hom = Spec.map (CommRingCat.ofHom ιb) := by
    dsimp only [isoE, specIsoOfRingEquiv]; rw [← Spec.map_comp]; rfl
  rcases affine_involution_quotient_aux σe hσb_invol Z f hf with ⟨g', hg', huniq'⟩
  refine ⟨isoE.inv ≫ g', ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom ιb) ≫ isoE.inv ≫ g' = f
    rw [← hspec_ι, Category.assoc, Iso.hom_inv_id_assoc, hg']
  · intro g hg
    change g = isoE.inv ≫ g'
    have h1 : isoE.hom ≫ g = g' := huniq' (isoE.hom ≫ g) (by
      change Spec.map (CommRingCat.ofHom B'.subtype) ≫ isoE.hom ≫ g = f
      rw [← Category.assoc, hspec_ι]; exact hg)
    rw [← h1, Iso.inv_hom_id_assoc]

lemma Y_open_πQ (x : Q) : Y_open.ι (πQ x) = πAff (Q_open.ι x) :=
  congrArg (fun φ : Q ⟶ Yaff => φ x) πQ_comp_ι

lemma Q_open_swapQ (x : Q) : Q_open.ι (swapQ_hom x) = swapX_hom (Q_open.ι x) :=
  congrArg (fun φ : Q ⟶ X => φ x) swapQ_hom_ι

noncomputable def πLocal (b : RG) :
    (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).toScheme ⟶ (Y_open.ι ⁻¹ᵁ specBasicOpen b).toScheme :=
  IsOpenImmersion.lift (Y_open.ι ⁻¹ᵁ specBasicOpen b).ι
    ((Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι ≫ πQ) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change Y_open.ι (πQ ((Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι z)) ∈ specBasicOpen b
      rw [Y_open_πQ]
      exact z.2)

noncomputable def swapLocal (b : RG) :
    (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).toScheme ⟶ (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).toScheme :=
  IsOpenImmersion.lift (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι
    ((Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι ≫ swapQ_hom) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change Q_open.ι (swapQ_hom ((Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι z)) ∈ specBasicOpen b.1
      rw [Q_open_swapQ]
      change swapR b.1 ∉ (Q_open.ι ((Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι z)).asIdeal
      rw [b.2]; exact z.2)

lemma πLocal_ι (b : RG) :
    πLocal b ≫ (Y_open.ι ⁻¹ᵁ specBasicOpen b).ι = (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι ≫ πQ :=
  IsOpenImmersion.lift_fac _ _ _

lemma swapLocal_ι (b : RG) :
    swapLocal b ≫ (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι = (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).ι ≫ swapQ_hom :=
  IsOpenImmersion.lift_fac _ _ _

lemma local_quotient_on_basicOpen (b : RG) (hbY : specBasicOpen b ≤ Y_open)
    (Z' : Scheme.{0}) (f' : (Q_open.ι ⁻¹ᵁ specBasicOpen b.1).toScheme ⟶ Z')
    (hf' : swapLocal b ≫ f' = f') :
    ∃! gb : (Y_open.ι ⁻¹ᵁ specBasicOpen b).toScheme ⟶ Z', πLocal b ≫ gb = f' := by
  let Vb : Y.Opens := Y_open.ι ⁻¹ᵁ specBasicOpen b
  let Ub : Q.Opens := Q_open.ι ⁻¹ᵁ specBasicOpen b.1
  have hbQ : specBasicOpen b.1 ≤ Q_open := fun x hx => preimage_Y_open_eq_Q_open ▸ hbY hx
  have : IsOpenImmersion (Vb.ι ≫ Y_open.ι) := IsOpenImmersion.comp Vb.ι Y_open.ι
  have : IsOpenImmersion (Ub.ι ≫ Q_open.ι) := IsOpenImmersion.comp Ub.ι Q_open.ι
  let isoVb : Vb.toScheme ≅ Spec (.of (Localization.Away b)) :=
    (IsOpenImmersion.isoOfRangeEq (Vb.ι ≫ Y_open.ι) (specBasicOpen b).ι (by
      ext y; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
      change y ∈ Subtype.val '' (Vb : Set Y) ↔ y ∈ (specBasicOpen b : Set Yaff)
      exact ⟨fun ⟨w, hw, hwy⟩ => hwy ▸ hw, fun hy => ⟨⟨y, hbY hy⟩, hy, rfl⟩⟩)).trans
      (basicOpenIsoSpecAway (R := CommRingCat.of RG) b)
  let isoUb : Ub.toScheme ≅ Spec (.of (Localization.Away b.1)) :=
    (IsOpenImmersion.isoOfRangeEq (Ub.ι ≫ Q_open.ι) (specBasicOpen b.1).ι (by
      ext x; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
      change x ∈ Subtype.val '' (Ub : Set Q) ↔ x ∈ (specBasicOpen b.1 : Set X)
      exact ⟨fun ⟨w, hw, hwx⟩ => hwx ▸ hw, fun hx => ⟨⟨x, hbQ hx⟩, hx, rfl⟩⟩)).trans
      (basicOpenIsoSpecAway (R := CommRingCat.of R) b.1)
  have hisoVb : isoVb.inv ≫ Vb.ι ≫ Y_open.ι =
      Spec.map (CommRingCat.ofHom (algebraMap RG (Localization.Away b))) := by
    dsimp only [isoVb]
    rw [Iso.trans_inv, Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac,
      ← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of RG) b, Iso.inv_hom_id_assoc]
  have hisoUb : isoUb.inv ≫ Ub.ι ≫ Q_open.ι =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b.1))) := by
    dsimp only [isoUb]
    rw [Iso.trans_inv, Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac,
      ← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) b.1, Iso.inv_hom_id_assoc]
  have hσu : IsUnit (((algebraMap R (Localization.Away b.1)).comp swapR.toRingHom) b.1) := by
    change IsUnit (algebraMap R (Localization.Away b.1) (swapR b.1))
    rw [b.2]; exact IsLocalization.Away.algebraMap_isUnit b.1
  have hιu : IsUnit (((algebraMap R (Localization.Away b.1)).comp RGsub.toSubring.subtype) b) :=
    IsLocalization.Away.algebraMap_isUnit b.1
  let σb : Localization.Away b.1 →+* Localization.Away b.1 := IsLocalization.Away.lift b.1 hσu
  let ιb : Localization.Away b →+* Localization.Away b.1 := IsLocalization.Away.lift b hιu
  have hπ_eq : isoUb.inv ≫ πLocal b ≫ isoVb.hom = Spec.map (CommRingCat.ofHom ιb) := by
    have hmono : Mono (isoVb.inv ≫ Vb.ι ≫ Y_open.ι) := inferInstance
    rw [← cancel_mono (isoVb.inv ≫ Vb.ι ≫ Y_open.ι)]
    have hL : (isoUb.inv ≫ πLocal b ≫ isoVb.hom) ≫ (isoVb.inv ≫ Vb.ι ≫ Y_open.ι) =
        (isoUb.inv ≫ Ub.ι ≫ Q_open.ι) ≫ πAff := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (πLocal b), πLocal_ι b, Category.assoc, πQ_comp_ι]
    rw [hL, hisoVb, hisoUb, πAff, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro w
    change algebraMap R _ w.1 = ιb (algebraMap RG _ w)
    exact (IsLocalization.Away.lift_eq b hιu w).symm
  have hsw_eq : isoUb.inv ≫ swapLocal b ≫ isoUb.hom = Spec.map (CommRingCat.ofHom σb) := by
    have hmono : Mono (isoUb.inv ≫ Ub.ι ≫ Q_open.ι) := inferInstance
    rw [← cancel_mono (isoUb.inv ≫ Ub.ι ≫ Q_open.ι)]
    have hL : (isoUb.inv ≫ swapLocal b ≫ isoUb.hom) ≫ (isoUb.inv ≫ Ub.ι ≫ Q_open.ι) =
        (isoUb.inv ≫ Ub.ι ≫ Q_open.ι) ≫ swapX_hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (swapLocal b), swapLocal_ι b, Category.assoc, swapQ_hom_ι]
    rw [hL, hisoUb, swapX_hom, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change algebraMap R _ (swapR a) = σb (algebraMap R _ a)
    exact (IsLocalization.Away.lift_eq b.1 hσu a).symm
  have hf'_inv : Spec.map (CommRingCat.ofHom σb) ≫ (isoUb.inv ≫ f') = isoUb.inv ≫ f' := by
    rw [← hsw_eq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hf']
  rcases affine_involution_quotient_away swapR swapR_invol RGsub.toSubring (fun _ => Iff.rfl) b Z'
    (isoUb.inv ≫ f') hf'_inv with ⟨g0, hg0, huniq0⟩
  refine ⟨isoVb.hom ≫ g0, ?_, ?_⟩
  · change πLocal b ≫ isoVb.hom ≫ g0 = f'
    rw [← cancel_epi isoUb.inv, ← Category.assoc, ← Category.assoc, Category.assoc isoUb.inv, hπ_eq, hg0]
  · intro gb hgb
    change gb = isoVb.hom ≫ g0
    have h1 : isoVb.inv ≫ gb = g0 := huniq0 (isoVb.inv ≫ gb) (by
      change Spec.map (CommRingCat.ofHom ιb) ≫ isoVb.inv ≫ gb = isoUb.inv ≫ f'
      rw [← hπ_eq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]; exact congrArg (isoUb.inv ≫ ·) hgb)
    rw [← h1, Iso.hom_inv_id_assoc]

lemma isQuotientOver_πQ : OMA.S_mo_220689.IsQuotientOver pQ ρQ qY πQ := by
  refine ⟨πQ_comp_qY, ρQ_πQ, ?_⟩
  intro Z r f hf_base hf_inv
  have hswap_f : swapQ_hom ≫ f = f := by
    have h := hf_inv (Equiv.swap 0 1)
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
      intro h0; have := Equiv.congr_fun h0 0; simp at this
    simpa only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, swapQ] using h
  have hswap_πQ : swapQ_hom ≫ πQ = πQ := by
    have h' := ρQ_πQ (Equiv.swap 0 1)
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
      intro h0; have := Equiv.congr_fun h0 0; simp at this
    simpa only [ρQ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, swapQ] using h'
  let hElem : Fin 3 → RG := fun k => match k with | 0 => h0 | 1 => h1 | 2 => h2
  have hElem_leY : ∀ k : Fin 3, specBasicOpen (hElem k) ≤ Y_open := fun k => by
    fin_cases k
    · exact le_trans le_sup_left le_sup_left
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right
  let VY : Fin 3 → Y.Opens := fun k => Y_open.ι ⁻¹ᵁ specBasicOpen (hElem k)
  have hVYcov : TopologicalSpace.IsOpenCover VY := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    rintro ⟨y, hy⟩ _
    change (⟨y, hy⟩ : Y) ∈ ((⨆ k, VY k : TopologicalSpace.Opens Y) : Set Y)
    rw [TopologicalSpace.Opens.coe_iSup]
    apply Set.mem_iUnion.mpr
    rcases hy with (h0' | h1') | h2'
    · exact ⟨0, h0'⟩
    · exact ⟨1, h1'⟩
    · exact ⟨2, h2'⟩
  let 𝒰Y := Y.openCoverOfIsOpenCover VY hVYcov
  let UQ : Fin 3 → Q.Opens := fun k => Q_open.ι ⁻¹ᵁ specBasicOpen (hElem k).1
  have hUQcov : TopologicalSpace.IsOpenCover UQ := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    rintro ⟨x, hx⟩ _
    change (⟨x, hx⟩ : Q) ∈ ((⨆ k, UQ k : TopologicalSpace.Opens Q) : Set Q)
    rw [TopologicalSpace.Opens.coe_iSup]
    apply Set.mem_iUnion.mpr
    have hmem : πAff x ∈ Y_open := by
      change x ∈ πAff ⁻¹ᵁ Y_open
      rw [preimage_Y_open_eq_Q_open]; exact hx
    rcases hmem with (h0' | h1') | h2'
    · exact ⟨0, h0'⟩
    · exact ⟨1, h1'⟩
    · exact ⟨2, h2'⟩
  let 𝒰Q := Q.openCoverOfIsOpenCover UQ hUQcov
  have hex_k : ∀ k : Fin 3, ∃ gk : (VY k).toScheme ⟶ Z, πLocal (hElem k) ≫ gk = (UQ k).ι ≫ f := by
    intro k
    have hinv_k : swapLocal (hElem k) ≫ ((UQ k).ι ≫ f) = (UQ k).ι ≫ f := by
      rw [← Category.assoc, swapLocal_ι (hElem k), Category.assoc, hswap_f]
    rcases local_quotient_on_basicOpen (hElem k) (hElem_leY k) Z ((UQ k).ι ≫ f) hinv_k with ⟨gk, hgk, _⟩
    exact ⟨gk, hgk⟩
  choose gk hgk using hex_k
  have hcompat : ∀ j k : Fin 3,
      pullback.fst (𝒰Y.f j) (𝒰Y.f k) ≫ gk j = pullback.snd (𝒰Y.f j) (𝒰Y.f k) ≫ gk k := by
    intro j k
    let bjk : RG := hElem j * hElem k
    have hbjkY : specBasicOpen bjk ≤ Y_open := fun y hy =>
      hElem_leY j (fun h => hy (y.asIdeal.mul_mem_right (hElem k) h))
    let Vjk : Y.Opens := Y_open.ι ⁻¹ᵁ specBasicOpen bjk
    let Ujk : Q.Opens := Q_open.ι ⁻¹ᵁ specBasicOpen bjk.1
    let Pjk := pullback (𝒰Y.f j) (𝒰Y.f k)
    let toY : Pjk ⟶ Y := pullback.fst (𝒰Y.f j) (𝒰Y.f k) ≫ 𝒰Y.f j
    have htoY_snd : pullback.snd (𝒰Y.f j) (𝒰Y.f k) ≫ 𝒰Y.f k = toY :=
      (pullback.condition (f := 𝒰Y.f j) (g := 𝒰Y.f k)).symm
    haveI : IsOpenImmersion (𝒰Y.f j) := 𝒰Y.map_prop j
    haveI : IsOpenImmersion (𝒰Y.f k) := 𝒰Y.map_prop k
    haveI : IsOpenImmersion (pullback.fst (𝒰Y.f j) (𝒰Y.f k)) := inferInstance
    haveI : IsOpenImmersion toY := IsOpenImmersion.comp (pullback.fst (𝒰Y.f j) (𝒰Y.f k)) (𝒰Y.f j)
    have htoY_range : Set.range toY = Set.range Vjk.ι := by
      ext y
      rw [Scheme.Opens.range_ι]
      change y ∈ Set.range toY ↔ Y_open.ι y ∈ PrimeSpectrum.basicOpen (hElem j * hElem k)
      rw [PrimeSpectrum.basicOpen_mul]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨(pullback.fst (𝒰Y.f j) (𝒰Y.f k) w).2, ?_⟩
        have : toY w = (VY k).ι (pullback.snd (𝒰Y.f j) (𝒰Y.f k) w) := by rw [← htoY_snd]; rfl
        rw [this]; exact (pullback.snd (𝒰Y.f j) (𝒰Y.f k) w).2
      · rintro ⟨hj, hk⟩
        let wj : 𝒰Y.X j := ⟨y, hj⟩
        let wk : 𝒰Y.X k := ⟨y, hk⟩
        have heq : 𝒰Y.f j wj = 𝒰Y.f k wk := rfl
        rcases Scheme.Pullback.exists_preimage_pullback wj wk heq with ⟨w, hwj, _⟩
        exact ⟨w, congrArg (𝒰Y.f j) hwj⟩
    let isoP : Pjk ≅ Vjk.toScheme := IsOpenImmersion.isoOfRangeEq toY Vjk.ι htoY_range
    rw [← cancel_epi isoP.inv]
    have hinv_jk : swapLocal bjk ≫ (Ujk.ι ≫ f) = Ujk.ι ≫ f := by
      rw [← Category.assoc, swapLocal_ι bjk, Category.assoc, hswap_f]
    rcases local_quotient_on_basicOpen bjk hbjkY Z (Ujk.ι ≫ f) hinv_jk with ⟨g0, _, huniq0⟩
    have hside : ∀ (l : Fin 3) (proj : Pjk ⟶ (VY l).toScheme) (hproj : proj ≫ (VY l).ι = toY)
        (hle : Ujk ≤ UQ l),
        isoP.inv ≫ proj ≫ gk l = g0 := by
      intro l proj hproj hle
      apply huniq0
      have hcomm : πLocal bjk ≫ isoP.inv ≫ proj = Q.homOfLE hle ≫ πLocal (hElem l) := by
        rw [← cancel_mono (VY l).ι]
        have hL : (πLocal bjk ≫ isoP.inv ≫ proj) ≫ (VY l).ι = Ujk.ι ≫ πQ := by
          rw [Category.assoc, Category.assoc, hproj]
          change πLocal bjk ≫ (isoP.inv ≫ toY) = Ujk.ι ≫ πQ
          rw [IsOpenImmersion.isoOfRangeEq_inv_fac, πLocal_ι bjk]
        have hR : (Q.homOfLE hle ≫ πLocal (hElem l)) ≫ (VY l).ι = Ujk.ι ≫ πQ := by
          rw [Category.assoc, πLocal_ι (hElem l), ← Category.assoc (Q.homOfLE hle), Scheme.homOfLE_ι]
        exact hL.trans hR.symm
      have hL2 : πLocal bjk ≫ isoP.inv ≫ proj ≫ gk l = (πLocal bjk ≫ isoP.inv ≫ proj) ≫ gk l := by
        simp only [Category.assoc]
      rw [hL2, hcomm, Category.assoc, hgk l, ← Category.assoc, Scheme.homOfLE_ι]
    have hle_j : Ujk ≤ UQ j := fun x hx h => hx (x.1.asIdeal.mul_mem_right (hElem k).1 h)
    have hle_k : Ujk ≤ UQ k := fun x hx h => hx (x.1.asIdeal.mul_mem_left (hElem j).1 h)
    exact (hside j (pullback.fst (𝒰Y.f j) (𝒰Y.f k)) rfl hle_j).trans
      (hside k (pullback.snd (𝒰Y.f j) (𝒰Y.f k)) htoY_snd hle_k).symm
  let h : Y ⟶ Z := 𝒰Y.glueMorphisms gk hcompat
  have hπh : πQ ≫ h = f := by
    apply 𝒰Q.hom_ext
    change ∀ k : Fin 3, (UQ k).ι ≫ πQ ≫ h = (UQ k).ι ≫ f
    intro k
    have hπk : πLocal (hElem k) ≫ (VY k).ι = (UQ k).ι ≫ πQ := πLocal_ι (hElem k)
    have hglue : (VY k).ι ≫ h = gk k := 𝒰Y.ι_glueMorphisms gk hcompat k
    rw [← Category.assoc, ← hπk, Category.assoc, hglue, hgk k]
  have huniq_any : ∀ (Z' : Scheme.{0}) (h1 h2 : Y ⟶ Z'), πQ ≫ h1 = πQ ≫ h2 → h1 = h2 := by
    intro Z' h1 h2 hEq
    apply 𝒰Y.hom_ext
    intro k
    change (VY k).ι ≫ h1 = (VY k).ι ≫ h2
    have hinv_k : swapLocal (hElem k) ≫ ((UQ k).ι ≫ πQ ≫ h1) = (UQ k).ι ≫ πQ ≫ h1 := by
      rw [← Category.assoc, swapLocal_ι (hElem k), Category.assoc, ← Category.assoc swapQ_hom, hswap_πQ]
    rcases local_quotient_on_basicOpen (hElem k) (hElem_leY k) Z' ((UQ k).ι ≫ πQ ≫ h1) hinv_k with
      ⟨g0, _, huniq0⟩
    have heq1 : (VY k).ι ≫ h1 = g0 := huniq0 ((VY k).ι ≫ h1) (by
      change πLocal (hElem k) ≫ (VY k).ι ≫ h1 = (UQ k).ι ≫ πQ ≫ h1
      rw [← Category.assoc, πLocal_ι (hElem k), Category.assoc])
    have heq2 : (VY k).ι ≫ h2 = g0 := huniq0 ((VY k).ι ≫ h2) (by
      change πLocal (hElem k) ≫ (VY k).ι ≫ h2 = (UQ k).ι ≫ πQ ≫ h1
      rw [← Category.assoc, πLocal_ι (hElem k), Category.assoc, hEq])
    exact heq1.trans heq2.symm
  refine ⟨h, ⟨?_, hπh⟩, ?_⟩
  · exact huniq_any Base (h ≫ r) qY (by rw [← Category.assoc, hπh, hf_base, πQ_comp_qY])
  · rintro h' ⟨_, hπh'⟩
    exact huniq_any Z h' h (hπh'.trans hπh.symm)

/-! Milestone 4: Affine Opens in UFD Spec(T) are Principal, Invariance, and ¬ HasAffineCover Y 2 -/

lemma ufd_coprime_frac {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (x : FractionRing A) :
    ∃ (a b : A) (hb : b ≠ 0),
      x = IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ ∧
      ∀ π : A, Prime π → π ∣ b → ¬ π ∣ a := by
  obtain ⟨⟨a0, ⟨b0, hb0⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
  suffices h : ∀ n : ℕ, ∀ (a b : A) (hb : b ≠ 0),
      (UniqueFactorizationMonoid.factors b).card ≤ n →
      ∃ (a' b' : A) (hb' : b' ≠ 0),
        IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ =
        IsLocalization.mk' (FractionRing A) a' ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩ ∧
        ∀ π : A, Prime π → π ∣ b' → ¬ π ∣ a' by
    rcases h (UniqueFactorizationMonoid.factors b0).card a0 b0 hb0_ne le_rfl with ⟨a', b', hb', heq, hcop⟩
    exact ⟨a', b', hb', heq, hcop⟩
  intro n
  induction n with
  | zero =>
    intro a b hb hcard
    have h0 : UniqueFactorizationMonoid.factors b = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hbu : IsUnit b := by
      rcases UniqueFactorizationMonoid.factors_prod hb with ⟨u, hu⟩
      rw [h0, Multiset.prod_zero, one_mul] at hu
      exact hu ▸ u.isUnit
    refine ⟨a, b, hb, rfl, fun π hπ hπb _ => hπ.not_unit (isUnit_of_dvd_unit hπb hbu)⟩
  | succ m ih =>
    intro a b hb hcard
    by_cases hcop : ∀ π : A, Prime π → π ∣ b → ¬ π ∣ a
    · exact ⟨a, b, hb, rfl, hcop⟩
    · push Not at hcop
      rcases hcop with ⟨π, hπ, ⟨b1, hb1⟩, ⟨a1, ha1⟩⟩
      have hb1_ne : b1 ≠ 0 := fun h0 => hb (by rw [hb1, h0, mul_zero])
      have hπ_ne : π ≠ 0 := hπ.ne_zero
      have hcard_lt : (UniqueFactorizationMonoid.factors b1).card < (UniqueFactorizationMonoid.factors b).card := by
        have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors b)
            (π ::ₘ UniqueFactorizationMonoid.factors b1) := by
          apply UniqueFactorizationMonoid.factors_unique
          · exact fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
          · intro q hq
            rcases Multiset.mem_cons.mp hq with rfl | hq1
            · exact hπ.irreducible
            · exact UniqueFactorizationMonoid.irreducible_of_factor q hq1
          · rw [Multiset.prod_cons]
            exact (UniqueFactorizationMonoid.factors_prod hb).trans
              (hb1 ▸ Associated.mul_left π (UniqueFactorizationMonoid.factors_prod hb1_ne).symm)
        have hcard_rel : ∀ {s t : Multiset A}, Multiset.Rel Associated s t → s.card = t.card := by
          intro s t h; induction h with | zero => rfl | cons _ _ ih => simp [ih]
        have heq_card : (UniqueFactorizationMonoid.factors b).card =
            (UniqueFactorizationMonoid.factors b1).card + 1 := by
          simpa using hcard_rel hrel
        omega
      have hle_m : (UniqueFactorizationMonoid.factors b1).card ≤ m := by omega
      rcases ih a1 b1 hb1_ne hle_m with ⟨a', b', hb', heq, hcop'⟩
      refine ⟨a', b', hb', ?_, hcop'⟩
      trans (IsLocalization.mk' (FractionRing A) a1 ⟨b1, mem_nonZeroDivisors_of_ne_zero hb1_ne⟩)
      · rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (nonZeroDivisors A)]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, ha1, hb1]
        ring
      · exact heq

lemma ufd_dvd_pow_of_prime_dvd {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {b F : A} (hb : b ≠ 0) (h : ∀ π : A, Prime π → π ∣ b → π ∣ F) :
    ∃ m : ℕ, b ∣ F ^ m := by
  have hprod := UniqueFactorizationMonoid.factors_prod hb
  have hdvd_prod : (UniqueFactorizationMonoid.factors b).prod ∣
      F ^ (UniqueFactorizationMonoid.factors b).card := by
    have hall : ∀ q ∈ UniqueFactorizationMonoid.factors b, q ∣ F := by
      intro q hq
      have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
      have hq_pr : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_dvd : q ∣ b := (Multiset.dvd_prod hq).trans hprod.dvd
      exact h q hq_pr hq_dvd
    have hgen : ∀ s : Multiset A, (∀ q ∈ s, q ∣ F) → s.prod ∣ F ^ s.card := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons q t ih =>
        intro ht
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (ht q (Multiset.mem_cons_self q t))
          (ih (fun r hr => ht r (Multiset.mem_cons_of_mem hr)))
    exact hgen (UniqueFactorizationMonoid.factors b) hall
  exact ⟨(UniqueFactorizationMonoid.factors b).card, hprod.symm.dvd.trans hdvd_prod⟩

lemma affine_open_of_UFD_is_principal {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (W : (Spec (.of A)).Opens) (hW : IsAffineOpen W) :
    ∃ F : A, W = specBasicOpen F := by
  classical
  by_cases hbot : W = ⊥
  · refine ⟨0, ?_⟩
    rw [hbot]; exact PrimeSpectrum.basicOpen_zero.symm
  have hW_ne : (W.1 : Set (PrimeSpectrum A)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hbot (TopologicalSpace.Opens.ext hne)
  have hclosed : IsClosed (W.1 : Set (PrimeSpectrum A))ᶜ := W.isOpen.isClosed_compl
  rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed with ⟨I, hI⟩
  have hmemW : ∀ x : PrimeSpectrum A, x ∈ W ↔ ¬ (I ≤ x.asIdeal) := by
    intro x
    have h1 : x ∈ (W.1 : Set (PrimeSpectrum A))ᶜ ↔ I ≤ x.asIdeal := by
      rw [hI]; rfl
    constructor
    · intro hx hle; exact (h1.mpr hle) hx
    · intro h; by_contra hx; exact h (h1.mp hx)
  have hI_ne : I ≠ ⊥ := by
    intro h0
    rcases hW_ne with ⟨x0, hx0⟩
    exact (hmemW x0).mp hx0 (h0 ▸ bot_le)
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
  let H1 : Finset (Ideal A) := hfin.toFinset.filter (fun p => ∃ π : A, Prime π ∧ p = Ideal.span {π})
  let gen : Ideal A → A := fun p =>
    if hp : ∃ π : A, Prime π ∧ p = Ideal.span {π} then hp.choose else 1
  have hgen_prime : ∀ p ∈ H1, Prime (gen p) := by
    intro p hp
    have hex : ∃ π : A, Prime π ∧ p = Ideal.span {π} := (Finset.mem_filter.mp hp).2
    simpa only [gen, dif_pos hex] using hex.choose_spec.1
  have hgen_span : ∀ p ∈ H1, p = Ideal.span {gen p} := by
    intro p hp
    have hex : ∃ π : A, Prime π ∧ p = Ideal.span {π} := (Finset.mem_filter.mp hp).2
    simpa only [gen, dif_pos hex] using hex.choose_spec.2
  let F : A := ∏ p ∈ H1, gen p
  have hF_ne : F ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hgen_prime p hp).ne_zero
  have hle : W ≤ specBasicOpen F := by
    intro x hx
    change F ∉ x.asIdeal
    intro hFx
    haveI : x.asIdeal.IsPrime := x.isPrime
    rcases Ideal.IsPrime.prod_mem_iff.mp hFx with ⟨p, hp, hpx⟩
    have hp_le : p ≤ x.asIdeal := by
      rw [hgen_span p hp, Ideal.span_singleton_le_iff_mem]
      exact hpx
    have hp_min : p ∈ I.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    exact (hmemW x).mp hx (le_trans hp_min.1.2 hp_le)
  -- Show j : W.toScheme ⟶ (specBasicOpen F).toScheme is an isomorphism
  let j : W.toScheme ⟶ (specBasicOpen F).toScheme := (Spec (.of A)).homOfLE hle
  let isoG : ∀ g : A, (specBasicOpen g).toScheme ≅ Spec (.of (Localization.Away g)) :=
    fun g => basicOpenIsoSpecAway (R := CommRingCat.of A) g
  let isoF : (specBasicOpen F).toScheme ≅ Spec (.of (Localization.Away F)) := isoG F
  letI : IsAffine W.toScheme := hW
  let isoW := W.toScheme.isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (isoW.inv ≫ j ≫ isoF.hom)
  -- Define injective embeddings toFrac g : Localization.Away g →+* FractionRing A for g ≠ 0
  let toFrac : ∀ (g : A), g ≠ 0 → Localization.Away g →+* FractionRing A := fun g hg =>
    IsLocalization.Away.lift g (IsLocalization.map_units (FractionRing A) ⟨g, mem_nonZeroDivisors_of_ne_zero hg⟩)
  have htoFrac_eq : ∀ (g : A) (hg : g ≠ 0) (a : A),
      toFrac g hg (algebraMap A _ a) = algebraMap A (FractionRing A) a := fun g hg =>
    IsLocalization.Away.lift_eq g (IsLocalization.map_units (FractionRing A) ⟨g, mem_nonZeroDivisors_of_ne_zero hg⟩)
  have htoFrac_mk : ∀ (g : A) (hg : g ≠ 0) (a : A) (n : ℕ),
      toFrac g hg (IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g)) =
      IsLocalization.mk' (FractionRing A) a ⟨g ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg)⟩ := by
    intro g hg a n
    have hu : IsUnit (algebraMap A (FractionRing A) (g ^ n)) := by
      rw [map_pow]; exact (IsLocalization.map_units (FractionRing A) ⟨g, mem_nonZeroDivisors_of_ne_zero hg⟩).pow n
    apply hu.mul_left_cancel
    have h1 := congrArg (toFrac g hg) (IsLocalization.mk'_spec' (Localization.Away g) a (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g))
    rw [map_mul, htoFrac_eq g hg, htoFrac_eq g hg] at h1
    exact h1.trans (IsLocalization.mk'_spec' (FractionRing A) a
      ⟨g ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg)⟩).symm
  have htoFrac_inj : ∀ (g : A) (hg : g ≠ 0), Function.Injective (toFrac g hg) := by
    intro g hg u1 u2 hu
    obtain ⟨⟨a1, ⟨s1, ⟨n1, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) u1
    obtain ⟨⟨a2, ⟨s2, ⟨n2, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) u2
    rw [htoFrac_mk g hg, htoFrac_mk g hg, IsLocalization.mk'_eq_iff_eq,
      IsLocalization.eq_iff_exists (nonZeroDivisors A)] at hu
    rcases hu with ⟨⟨c, hc⟩, hce⟩
    have hce' : g ^ n2 * a1 = g ^ n1 * a2 := mul_left_cancel₀ (nonZeroDivisors.ne_zero hc) hce
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers g)]
    exact ⟨1, by simpa using hce'⟩
  -- For any g with specBasicOpen g ≤ W, get restriction ring hom ρ g : Γ(W, ⊤) →+* Localization.Away g
  have hρ_ex : ∀ (g : A) (hgW : specBasicOpen g ≤ W),
      ∃ ρg : Γ(W.toScheme, ⊤) ⟶ CommRingCat.of (Localization.Away g),
        Spec.map ρg = (isoG g).inv ≫
          (Spec (.of A)).homOfLE hgW ≫ isoW.hom := fun g hgW =>
    Spec.map_surjective _
  let ρM : ∀ (g : A), specBasicOpen g ≤ W → (Γ(W.toScheme, ⊤) ⟶ CommRingCat.of (Localization.Away g)) :=
    fun g hgW => (hρ_ex g hgW).choose
  let ρ : ∀ (g : A), specBasicOpen g ≤ W → Γ(W.toScheme, ⊤) →+* Localization.Away g :=
    fun g hgW => (ρM g hgW).hom
  have hρ_spec : ∀ (g : A) (hgW : specBasicOpen g ≤ W),
      Spec.map (ρM g hgW) =
        (isoG g).inv ≫
          (Spec (.of A)).homOfLE hgW ≫ isoW.hom := fun g hgW =>
    (hρ_ex g hgW).choose_spec
  -- Helper: restriction between basic opens D(g1) ≤ D(g2) corresponds to localization lift
  have hbasic_le_lift : ∀ (g1 g2 : A) (hg12 : specBasicOpen g1 ≤ specBasicOpen g2),
      ∃ (hu : IsUnit (algebraMap A (Localization.Away g1) g2)),
        (isoG g1).inv ≫ (Spec (.of A)).homOfLE hg12 ≫ (isoG g2).hom =
        Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift g2 hu :
          Localization.Away g2 →+* Localization.Away g1)) := by
    intro g1 g2 hg12
    have hrad : g1 ∈ (Ideal.span ({g2} : Set A)).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      intro P ⟨hP_ge, hP_pr⟩
      by_contra hg1P
      have hmem : (⟨P, hP_pr⟩ : PrimeSpectrum A) ∈ specBasicOpen g1 := hg1P
      have hmem2 : g2 ∉ P := hg12 hmem
      exact hmem2 (hP_ge (Ideal.subset_span rfl))
    rcases Ideal.mem_radical_iff.mp hrad with ⟨k, hk⟩
    rcases Ideal.mem_span_singleton.mp hk with ⟨q, hq⟩
    have hu : IsUnit (algebraMap A (Localization.Away g1) g2) := by
      apply isUnit_of_mul_isUnit_left (y := algebraMap A (Localization.Away g1) q)
      rw [← map_mul, ← hq, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit g1).pow k
    refine ⟨hu, ?_⟩
    have h2 : (isoG g2).inv ≫ (specBasicOpen g2).ι =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g2))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) g2, Iso.inv_hom_id_assoc]
    have h1 : (isoG g1).inv ≫ (specBasicOpen g1).ι =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g1))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) g1, Iso.inv_hom_id_assoc]
    have hmono : Mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g2)))) := by
      rw [← h2]; infer_instance
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g2)))),
      ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap A (Localization.Away g2)) ≫
        CommRingCat.ofHom (IsLocalization.Away.lift g2 hu : Localization.Away g2 →+* Localization.Away g1) =
        CommRingCat.ofHom (algebraMap A (Localization.Away g1)) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change (IsLocalization.Away.lift g2 hu : Localization.Away g2 →+* Localization.Away g1) (algebraMap A _ a) =
        algebraMap A _ a
      exact IsLocalization.Away.lift_eq g2 hu a
    rw [hcomp, ← h1, ← h2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg ((isoG g1).inv ≫ ·) (Scheme.homOfLE_ι (X := Spec (.of A)) hg12)
  have hle_comp : ∀ {U1 U2 U3 : (Spec (.of A)).Opens} (h12 : U1 ≤ U2) (h23 : U2 ≤ U3),
      (Spec (.of A)).homOfLE h12 ≫ (Spec (.of A)).homOfLE h23 = (Spec (.of A)).homOfLE (h12.trans h23) := by
    intro U1 U2 U3 h12 h23
    rw [← cancel_mono U3.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  -- Compatibility of toFrac ∘ ρ across all g ≠ 0 with D(g) ≤ W
  have hcompat_ρ : ∀ (g1 g2 : A) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0)
      (hg1W : specBasicOpen g1 ≤ W) (hg2W : specBasicOpen g2 ≤ W),
      (toFrac g1 hg1).comp (ρ g1 hg1W) = (toFrac g2 hg2).comp (ρ g2 hg2W) := by
    intro g1 g2 hg1 hg2 hg1W hg2W
    have hside : ∀ (ga gb : A) (hga : ga ≠ 0) (hgb : gb ≠ 0) (hgaW : specBasicOpen ga ≤ W)
        (hle_ab : specBasicOpen (ga * gb) ≤ specBasicOpen ga),
        (toFrac ga hga).comp (ρ ga hgaW) =
        (toFrac (ga * gb) (mul_ne_zero hga hgb)).comp (ρ (ga * gb) (hle_ab.trans hgaW)) := by
      intro ga gb hga hgb hgaW hle_ab
      rcases hbasic_le_lift (ga * gb) ga hle_ab with ⟨hu, hlift_spec⟩
      let loc := (IsLocalization.Away.lift ga hu : Localization.Away ga →+* Localization.Away (ga * gb))
      have hρ_comp : loc.comp (ρ ga hgaW) = ρ (ga * gb) (hle_ab.trans hgaW) := by
        have hsp : Spec.map (ρM ga hgaW ≫ CommRingCat.ofHom loc) =
            Spec.map (ρM (ga * gb) (hle_ab.trans hgaW)) := by
          rw [Spec.map_comp, ← hlift_spec, hρ_spec ga hgaW, hρ_spec (ga * gb) (hle_ab.trans hgaW)]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          have hmid : (Spec (.of A)).homOfLE hle_ab ≫ (Spec (.of A)).homOfLE hgaW ≫ isoW.hom =
              (Spec (.of A)).homOfLE (hle_ab.trans hgaW) ≫ isoW.hom := by
            rw [← Category.assoc, hle_comp]
          exact congrArg ((isoG (ga * gb)).inv ≫ ·) hmid
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective hsp)
      have hfrac_comp : (toFrac (ga * gb) (mul_ne_zero hga hgb)).comp loc = toFrac ga hga := by
        apply IsLocalization.ringHom_ext (Submonoid.powers ga)
        apply RingHom.ext; intro a
        change toFrac (ga * gb) (mul_ne_zero hga hgb) (loc (algebraMap A _ a)) = toFrac ga hga (algebraMap A _ a)
        rw [IsLocalization.Away.lift_eq ga hu, htoFrac_eq (ga * gb) (mul_ne_zero hga hgb), htoFrac_eq ga hga]
      rw [← hρ_comp, ← RingHom.comp_assoc, hfrac_comp]
    have hle1 : specBasicOpen (g1 * g2) ≤ specBasicOpen g1 := fun x hx h => hx (x.asIdeal.mul_mem_right g2 h)
    have hle2 : specBasicOpen (g1 * g2) ≤ specBasicOpen g2 := fun x hx h => hx (x.asIdeal.mul_mem_left g1 h)
    have h1 := hside g1 g2 hg1 hg2 hg1W hle1
    have h2 := hside g2 g1 hg2 hg1 hg2W (by rw [mul_comm]; exact hle2)
    have hcongr : ∀ (a b : A) (hab : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
        (haW : specBasicOpen a ≤ W) (hbW : specBasicOpen b ≤ W),
        (toFrac a ha).comp (ρ a haW) = (toFrac b hb).comp (ρ b hbW) := by
      intro a b hab; subst hab; intros; rfl
    exact h1.trans ((hcongr (g1 * g2) (g2 * g1) (mul_comm g1 g2) (mul_ne_zero hg1 hg2) (mul_ne_zero hg2 hg1) _ _).trans h2.symm)
  -- Pick base g0 ≠ 0 with D(g0) ≤ W
  rcases hW_ne with ⟨x0, hx0⟩
  rcases PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx0 W.isOpen with
    ⟨_, ⟨g0, rfl⟩, hx0g0, hg0W_set⟩
  have hg0W : specBasicOpen g0 ≤ W := hg0W_set
  have hg0_ne : g0 ≠ 0 := fun h0 => hx0g0 (h0 ▸ x0.asIdeal.zero_mem)
  let emb : Γ(W.toScheme, ⊤) →+* FractionRing A := (toFrac g0 hg0_ne).comp (ρ g0 hg0W)
  have hemb_eq : ∀ (g : A) (hg : g ≠ 0) (hgW : specBasicOpen g ≤ W),
      (toFrac g hg).comp (ρ g hgW) = emb := fun g hg hgW => hcompat_ρ g g0 hg hg0_ne hgW hg0W
  -- Claim: emb is injective!
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 hs
    have hρ_eq : ∀ (g : A) (hg : g ≠ 0) (hgW : specBasicOpen g ≤ W), ρ g hgW s1 = ρ g hgW s2 := by
      intro g hg hgW
      apply htoFrac_inj g hg
      have h1 := RingHom.congr_fun (hemb_eq g hg hgW) s1
      have h2 := RingHom.congr_fun (hemb_eq g hg hgW) s2
      exact h1.trans (hs.trans h2.symm)
    let ev1 : CommRingCat.of (Polynomial ℤ) ⟶ Γ(W.toScheme, ⊤) :=
      ConcreteCategory.ofHom (C := CommRingCat) (Polynomial.eval₂RingHom (Int.castRingHom (Γ(W.toScheme, ⊤))) s1)
    let ev2 : CommRingCat.of (Polynomial ℤ) ⟶ Γ(W.toScheme, ⊤) :=
      ConcreteCategory.ofHom (C := CommRingCat) (Polynomial.eval₂RingHom (Int.castRingHom (Γ(W.toScheme, ⊤))) s2)
    have hex_g : ∀ w : W.toScheme, ∃ g : A, w.1 ∈ specBasicOpen g ∧ specBasicOpen g ≤ W := fun w => by
      rcases PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open w.2 W.isOpen with
        ⟨_, ⟨g, rfl⟩, hwg, hgW⟩
      exact ⟨g, hwg, hgW⟩
    choose gOf hmemOf hleOf using hex_g
    let Vcov : W.toScheme → W.toScheme.Opens := fun w => W.ι ⁻¹ᵁ specBasicOpen (gOf w)
    have hVcov : TopologicalSpace.IsOpenCover Vcov := by
      rw [TopologicalSpace.IsOpenCover, eq_top_iff]
      intro w _
      change w ∈ ((⨆ u, Vcov u : TopologicalSpace.Opens W.toScheme) : Set W.toScheme)
      rw [TopologicalSpace.Opens.coe_iSup]
      apply Set.mem_iUnion.mpr
      exact ⟨w, hmemOf w⟩
    let 𝒰W := W.toScheme.openCoverOfIsOpenCover Vcov hVcov
    have hspec_ev : isoW.hom ≫ Spec.map ev1 = isoW.hom ≫ Spec.map ev2 := by
      apply 𝒰W.hom_ext
      change ∀ w : W.toScheme, (Vcov w).ι ≫ isoW.hom ≫ Spec.map ev1 = (Vcov w).ι ≫ isoW.hom ≫ Spec.map ev2
      intro w
      haveI : IsOpenImmersion (Vcov w).ι := 𝒰W.map_prop w
      haveI : IsOpenImmersion ((Vcov w).ι ≫ W.ι) := IsOpenImmersion.comp (Vcov w).ι W.ι
      let isoVw : (Vcov w).toScheme ≅ (specBasicOpen (gOf w)).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((Vcov w).ι ≫ W.ι) (specBasicOpen (gOf w)).ι (by
          ext z; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
          change z ∈ Subtype.val '' (Vcov w : Set W.toScheme) ↔ z ∈ (specBasicOpen (gOf w) : Set (Spec (.of A)))
          exact ⟨fun ⟨u, hu, huz⟩ => huz ▸ hu, fun hz => ⟨⟨z, hleOf w hz⟩, hz, rfl⟩⟩)
      have hisoVw_hom : isoVw.inv ≫ (Vcov w).ι = (Spec (.of A)).homOfLE (hleOf w) := by
        rw [← cancel_mono W.ι, Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac, Scheme.homOfLE_ι]
      let isoGw := isoG (gOf w)
      rw [← cancel_epi (isoGw.inv ≫ isoVw.inv)]
      have hLHS : (isoGw.inv ≫ isoVw.inv) ≫ (Vcov w).ι ≫ isoW.hom ≫ Spec.map ev1 =
          Spec.map (ev1 ≫ ρM (gOf w) (hleOf w)) := by
        rw [Spec.map_comp, hρ_spec (gOf w) (hleOf w)]
        simp only [Category.assoc, ← Category.assoc isoVw.inv, hisoVw_hom]; rfl
      have hRHS : (isoGw.inv ≫ isoVw.inv) ≫ (Vcov w).ι ≫ isoW.hom ≫ Spec.map ev2 =
          Spec.map (ev2 ≫ ρM (gOf w) (hleOf w)) := by
        rw [Spec.map_comp, hρ_spec (gOf w) (hleOf w)]
        simp only [Category.assoc, ← Category.assoc isoVw.inv, hisoVw_hom]; rfl
      rw [hLHS, hRHS]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro z
        change ρ (gOf w) (hleOf w) (Polynomial.eval₂ (Int.castRingHom _) s1 (Polynomial.C z)) =
          ρ (gOf w) (hleOf w) (Polynomial.eval₂ (Int.castRingHom _) s2 (Polynomial.C z))
        rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
      · have hgw_ne : gOf w ≠ 0 := fun h0 => hmemOf w (h0 ▸ w.1.asIdeal.zero_mem)
        change ρ (gOf w) (hleOf w) (Polynomial.eval₂ (Int.castRingHom _) s1 Polynomial.X) =
          ρ (gOf w) (hleOf w) (Polynomial.eval₂ (Int.castRingHom _) s2 Polynomial.X)
        rw [Polynomial.eval₂_X, Polynomial.eval₂_X]
        exact hρ_eq (gOf w) hgw_ne (hleOf w)
    have hspec_eq : Spec.map ev1 = Spec.map ev2 := (cancel_epi isoW.hom).mp hspec_ev
    have hev_eq := Spec.map_injective hspec_eq
    have hx : ev1.hom Polynomial.X = ev2.hom Polynomial.X := congrArg (fun m => m.hom Polynomial.X) hev_eq
    change Polynomial.eval₂ (Int.castRingHom _) s1 Polynomial.X =
      Polynomial.eval₂ (Int.castRingHom _) s2 Polynomial.X at hx
    rwa [Polynomial.eval₂_X, Polynomial.eval₂_X] at hx
  -- Claim: emb ∘ φ.hom = toFrac F hF_ne
  have hemb_φ : emb.comp φ.hom = toFrac F hF_ne := by
    rcases hbasic_le_lift g0 F (hg0W.trans hle) with ⟨huF, hliftF⟩
    let locF := (IsLocalization.Away.lift F huF : Localization.Away F →+* Localization.Away g0)
    have hρ_φ : (ρ g0 hg0W).comp φ.hom = locF := by
      have hsp : Spec.map (φ ≫ ρM g0 hg0W) = Spec.map (CommRingCat.ofHom locF) := by
        rw [Spec.map_comp, hρ_spec g0 hg0W, hφ, ← hliftF]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, j]
        have hmid : (Spec (.of A)).homOfLE hg0W ≫ (Spec (.of A)).homOfLE hle ≫ isoF.hom =
            (Spec (.of A)).homOfLE (hg0W.trans hle) ≫ (isoG F).hom := by
          rw [← Category.assoc, hle_comp]
        exact congrArg ((isoG g0).inv ≫ ·) hmid
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hsp)
    calc emb.comp φ.hom = (toFrac g0 hg0_ne).comp ((ρ g0 hg0W).comp φ.hom) := RingHom.comp_assoc _ _ _
      _ = (toFrac g0 hg0_ne).comp locF := by rw [hρ_φ]
      _ = toFrac F hF_ne := by
          apply IsLocalization.ringHom_ext (Submonoid.powers F)
          apply RingHom.ext; intro a
          change toFrac g0 hg0_ne (locF (algebraMap A _ a)) = toFrac F hF_ne (algebraMap A _ a)
          rw [IsLocalization.Away.lift_eq F huF, htoFrac_eq g0 hg0_ne, htoFrac_eq F hF_ne]
  -- Claim: φ.hom is bijective!
  have hφ_bij : Function.Bijective φ.hom := by
    constructor
    · intro u1 u2 hu
      apply htoFrac_inj F hF_ne
      rw [← hemb_φ]; exact congrArg emb hu
    · intro s
      rcases ufd_coprime_frac (emb s) with ⟨a, b, hb_ne, hab_eq, hcop⟩
      have hprime_dvd : ∀ π : A, Prime π → π ∣ b → π ∣ F := by
        intro π hπ hπb
        by_contra hπF
        have hP_prime : (Ideal.span ({π} : Set A)).IsPrime :=
          (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
        let P : PrimeSpectrum A := ⟨Ideal.span {π}, hP_prime⟩
        have hPW : P ∈ W := by
          rw [hmemW P]
          intro hIP
          rcases Ideal.exists_minimalPrimes_le hIP with ⟨p, hp_min, hp_le⟩
          have hp_pr : p.IsPrime := hp_min.1.1
          have hp_ne_bot : p ≠ ⊥ := fun h0 => hI_ne (le_bot_iff.mp (h0 ▸ hp_min.1.2))
          obtain ⟨z, hzp, hz0⟩ : ∃ z ∈ p, z ≠ 0 := by
            by_contra hall; push Not at hall
            exact hp_ne_bot (le_bot_iff.mp fun z hz => hall z hz)
          have hzu : ¬ IsUnit z := fun hu => hp_pr.ne_top (Ideal.eq_top_of_isUnit_mem p hzp hu)
          have hprod := UniqueFactorizationMonoid.factors_prod hz0
          have hprod_mem : (UniqueFactorizationMonoid.factors z).prod ∈ p := by
            rcases hprod with ⟨u, hu⟩
            have h1 : (UniqueFactorizationMonoid.factors z).prod = z * ((u⁻¹ : Aˣ) : A) := by
              calc (UniqueFactorizationMonoid.factors z).prod
                  = (UniqueFactorizationMonoid.factors z).prod * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
                      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
                _ = ((UniqueFactorizationMonoid.factors z).prod * (u : A)) * ((u⁻¹ : Aˣ) : A) := by ring
                _ = z * ((u⁻¹ : Aˣ) : A) := by rw [hu]
            rw [h1]; exact p.mul_mem_right _ hzp
          have hex_q : ∃ q ∈ UniqueFactorizationMonoid.factors z, q ∈ p := by
            have hgen : ∀ s : Multiset A, s.prod ∈ p → ∃ q ∈ s, q ∈ p := by
              intro s
              induction s using Multiset.induction with
              | empty =>
                intro h1
                exfalso
                rw [Multiset.prod_zero] at h1
                exact hp_pr.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
              | cons q t ih =>
                intro hqt
                rw [Multiset.prod_cons] at hqt
                rcases hp_pr.mem_or_mem hqt with hqp | htp
                · exact ⟨q, Multiset.mem_cons_self q t, hqp⟩
                · rcases ih htp with ⟨r, hrt, hrp⟩
                  exact ⟨r, Multiset.mem_cons_of_mem hrt, hrp⟩
            exact hgen (UniqueFactorizationMonoid.factors z) hprod_mem
          rcases hex_q with ⟨q, hqf, hqp⟩
          have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hqf
          have hπ_dvd_q : π ∣ q := Ideal.mem_span_singleton.mp (hp_le hqp)
          have hassoc : Associated π q := hπ.irreducible.associated_of_dvd hq_irr hπ_dvd_q
          have hp_eq : p = Ideal.span {π} := le_antisymm hp_le (by
            rw [Ideal.span_singleton_le_iff_mem]
            rcases hassoc.symm with ⟨u, hu⟩
            rw [← hu]; exact p.mul_mem_right _ hqp)
          have hp_H1 : p ∈ H1 := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hp_min, ⟨π, hπ, hp_eq⟩⟩
          have hgen_dvd : gen p ∣ F := Finset.dvd_prod_of_mem gen hp_H1
          have hπ_dvd_gen : π ∣ gen p := by
            have hspan : Ideal.span {gen p} = Ideal.span {π} := (hgen_span p hp_H1).symm.trans hp_eq
            exact Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span rfl)
          exact hπF (hπ_dvd_gen.trans hgen_dvd)
        rcases PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPW W.isOpen with
          ⟨_, ⟨g, rfl⟩, hPg, hgW⟩
        have hπ_ndvd_g : ¬ π ∣ g := fun hd => hPg (Ideal.mem_span_singleton.mpr hd)
        have hg_ne : g ≠ 0 := fun h0 => hπ_ndvd_g (h0 ▸ dvd_zero π)
        obtain ⟨⟨c, sg⟩, hρg⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) (ρ g hgW s)
        rcases sg with ⟨sgv, ⟨k, rfl⟩⟩
        dsimp only at hρg
        have heq_frac : IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb_ne⟩ =
            IsLocalization.mk' (FractionRing A) c ⟨g ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hg_ne)⟩ := by
          rw [← hab_eq, ← RingHom.congr_fun (hemb_eq g hg_ne hgW) s]
          change toFrac g hg_ne (ρ g hgW s) = _
          rw [← hρg, htoFrac_mk g hg_ne]
        rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (nonZeroDivisors A)] at heq_frac
        rcases heq_frac with ⟨⟨d, hd⟩, hde⟩
        have hmul : g ^ k * a = b * c := mul_left_cancel₀ (nonZeroDivisors.ne_zero hd) hde
        have hπ_dvd_prod : π ∣ g ^ k * a := by
          rw [hmul]; exact dvd_mul_of_dvd_left hπb c
        rcases hπ.dvd_or_dvd hπ_dvd_prod with hπg | hπa
        · exact hπ_ndvd_g (hπ.dvd_of_dvd_pow hπg)
        · exact hcop π hπ hπb hπa
      rcases ufd_dvd_pow_of_prime_dvd hb_ne hprime_dvd with ⟨m, ⟨q, hq⟩⟩
      let w : Localization.Away F := IsLocalization.mk' (Localization.Away F) (a * q) (⟨F ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers F)
      refine ⟨w, hemb_inj ?_⟩
      change (emb.comp φ.hom) w = emb s
      rw [hemb_φ, htoFrac_mk F hF_ne, hab_eq, IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (nonZeroDivisors A)]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, hq]
      ring
  -- Conclude j is an isomorphism, hence W = specBasicOpen F
  let eφ : Localization.Away F ≃+* Γ(W.toScheme, ⊤) := RingEquiv.ofBijective φ.hom hφ_bij
  let φinv : Γ(W.toScheme, ⊤) ⟶ CommRingCat.of (Localization.Away F) :=
    ConcreteCategory.ofHom (C := CommRingCat) eφ.symm.toRingHom
  have hφ_inv1 : φ ≫ φinv = 𝟙 _ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact eφ.symm_apply_apply x
  have hφ_inv2 : φinv ≫ φ = 𝟙 _ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro y; exact eφ.apply_symm_apply y
  let isoφ : Spec Γ(W.toScheme, ⊤) ≅ Spec (.of (Localization.Away F)) :=
    { hom := Spec.map φ
      inv := Spec.map φinv
      hom_inv_id := by rw [← Spec.map_comp, hφ_inv2, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, hφ_inv1, Spec.map_id] }
  let isoJ : W.toScheme ≅ (specBasicOpen F).toScheme :=
    isoW.trans (isoφ.trans isoF.symm)
  have hj_eq : j = isoJ.hom := by
    change j = isoW.hom ≫ Spec.map φ ≫ isoF.inv
    rw [hφ]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨F, le_antisymm hle ?_⟩
  intro x hx
  let y : (specBasicOpen F).toScheme := ⟨x, hx⟩
  let z : W.toScheme := isoJ.inv y
  have hzy : j z = y := by
    rw [hj_eq]
    exact congrArg (fun ψ : (specBasicOpen F).toScheme ⟶ (specBasicOpen F).toScheme => ψ y)
      isoJ.inv_hom_id
  have hz_eq : W.ι z = x := by
    have h1 := congrArg (fun ψ : W.toScheme ⟶ Spec (.of A) => ψ z) (Scheme.homOfLE_ι (X := Spec (.of A)) hle)
    change (specBasicOpen F).ι (j z) = W.ι z at h1
    rw [← h1, hzy]
    rfl
  exact hz_eq ▸ z.2

/-! Torus Scaling, Invariance, and Not HasAffineCover Y 2 -/

noncomputable def scale23S_hom : S →+* S :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
    match v with
    | Sum.inl i => MvPolynomial.C (2 : ℂ) * MvPolynomial.X (Sum.inl i)
    | Sum.inr j => MvPolynomial.C (3 : ℂ) * MvPolynomial.X (Sum.inr j))

noncomputable def scale23S_inv_hom : S →+* S :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
    match v with
    | Sum.inl i => MvPolynomial.C ((2 : ℂ)⁻¹) * MvPolynomial.X (Sum.inl i)
    | Sum.inr j => MvPolynomial.C ((3 : ℂ)⁻¹) * MvPolynomial.X (Sum.inr j))

lemma scale23S_left_inv (f : S) : scale23S_inv_hom (scale23S_hom f) = f := by
  have h : scale23S_inv_hom.comp scale23S_hom = RingHom.id S := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scale23S_hom, scale23S_inv_hom]
    · intro v; cases v with
      | inl i =>
        simp only [RingHom.comp_apply, scale23S_hom, scale23S_inv_hom, eval₂Hom_X', map_mul, eval₂Hom_C,
          RingHom.id_apply]
        rw [← mul_assoc, ← map_mul]
        norm_num
      | inr j =>
        simp only [RingHom.comp_apply, scale23S_hom, scale23S_inv_hom, eval₂Hom_X', map_mul, eval₂Hom_C,
          RingHom.id_apply]
        rw [← mul_assoc, ← map_mul]
        norm_num
  exact RingHom.congr_fun h f

lemma scale23S_right_inv (f : S) : scale23S_hom (scale23S_inv_hom f) = f := by
  have h : scale23S_hom.comp scale23S_inv_hom = RingHom.id S := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scale23S_hom, scale23S_inv_hom]
    · intro v; cases v with
      | inl i =>
        simp only [RingHom.comp_apply, scale23S_hom, scale23S_inv_hom, eval₂Hom_X', map_mul, eval₂Hom_C,
          RingHom.id_apply]
        rw [← mul_assoc, ← map_mul]
        norm_num
      | inr j =>
        simp only [RingHom.comp_apply, scale23S_hom, scale23S_inv_hom, eval₂Hom_X', map_mul, eval₂Hom_C,
          RingHom.id_apply]
        rw [← mul_assoc, ← map_mul]
        norm_num
  exact RingHom.congr_fun h f

noncomputable def scale23S : S ≃+* S :=
  { toFun := scale23S_hom, invFun := scale23S_inv_hom,
    left_inv := scale23S_left_inv, right_inv := scale23S_right_inv,
    map_mul' := map_mul scale23S_hom, map_add' := map_add scale23S_hom }

lemma scale23S_Lpoly : scale23S Lpoly = MvPolynomial.C 6 * Lpoly := by
  change scale23S_hom (xVar 0 * yVar 0 + xVar 1 * yVar 1 + xVar 2 * yVar 2) = _
  simp only [Lpoly, xVar, yVar, scale23S_hom, map_add, map_mul, eval₂Hom_X']
  have h6 : (MvPolynomial.C (2 : ℂ) : S) * MvPolynomial.C 3 = MvPolynomial.C 6 := by
    rw [← map_mul]; norm_num
  linear_combination (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr 2)) * h6

lemma scale23S_monomial (m : Vars →₀ ℕ) (c : ℂ) :
    scale23S (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m ((2 : ℂ) ^ xdeg m * (3 : ℂ) ^ ydeg m * c) := by
  change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.monomial m c) = _
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : m.prod (fun v k => (match v with
      | Sum.inl i => MvPolynomial.C (2 : ℂ) * MvPolynomial.X (Sum.inl i)
      | Sum.inr j => MvPolynomial.C (3 : ℂ) * MvPolynomial.X (Sum.inr j)) ^ k) =
      MvPolynomial.monomial m ((2 : ℂ) ^ xdeg m * (3 : ℂ) ^ ydeg m) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
    have hmul : ∀ v : Vars, (match v with
        | Sum.inl i => MvPolynomial.C (2 : ℂ) * MvPolynomial.X (Sum.inl i)
        | Sum.inr j => MvPolynomial.C (3 : ℂ) * MvPolynomial.X (Sum.inr j)) ^ m v =
        MvPolynomial.C ((match v with | Sum.inl _ => (2 : ℂ) | Sum.inr _ => 3) ^ m v) *
          (MvPolynomial.X v) ^ m v := by
      intro v; cases v <;> rw [mul_pow, ← map_pow]
    simp_rw [hmul, Finset.prod_mul_distrib, ← map_prod]
    have hX : ∏ v : Vars, (MvPolynomial.X v : S) ^ m v = MvPolynomial.monomial m (1 : ℂ) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
    have hC : (∏ v : Vars, (match v with | Sum.inl _ => (2 : ℂ) | Sum.inr _ => 3) ^ m v) =
        (2 : ℂ) ^ xdeg m * (3 : ℂ) ^ ydeg m := by
      rw [Fintype.prod_sum_type]
      simp only [xdeg, ydeg, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_three]
    rw [hX, hC, MvPolynomial.C_mul_monomial, mul_one]
  rw [hprod, MvPolynomial.C_mul_monomial, mul_comm c]

lemma scale23S_coeff (f : S) (m : Vars →₀ ℕ) :
    (scale23S f).coeff m = (2 : ℂ) ^ xdeg m * (3 : ℂ) ^ ydeg m * f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [scale23S_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · ring
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]; ring

lemma scale23T_Lpoly_unit : IsUnit (((algebraMap S T).comp scale23S.toRingHom) Lpoly) := by
  change IsUnit (algebraMap S T (scale23S Lpoly))
  rw [scale23S_Lpoly, map_mul]
  have h6 : IsUnit (algebraMap S T (MvPolynomial.C (6 : ℂ))) := by
    have hne : (6 : ℂ) ≠ 0 := by norm_num
    exact (IsUnit.mk0 (6 : ℂ) hne).map ((algebraMap S T).comp MvPolynomial.C)
  exact h6.mul (IsLocalization.Away.algebraMap_isUnit Lpoly)

noncomputable def scale23T_hom : T →+* T :=
  IsLocalization.Away.lift Lpoly scale23T_Lpoly_unit

lemma scale23T_hom_algebraMap (f : S) :
    scale23T_hom (algebraMap S T f) = algebraMap S T (scale23S f) :=
  IsLocalization.Away.lift_eq Lpoly scale23T_Lpoly_unit f

lemma scale23T_hom_uGen (i j : Fin 3) : scale23T_hom (uGen i j) = uGen i j := by
  have hu : IsUnit (algebraMap S T (scale23S Lpoly)) := by
    rw [scale23S_Lpoly, map_mul]
    have h6 : IsUnit (algebraMap S T (MvPolynomial.C (6 : ℂ))) :=
      (IsUnit.mk0 (6 : ℂ) (by norm_num)).map ((algebraMap S T).comp MvPolynomial.C)
    exact h6.mul (IsLocalization.Away.algebraMap_isUnit Lpoly)
  apply hu.mul_left_cancel
  have h1 : algebraMap S T Lpoly * uGen i j = algebraMap S T (xVar i * yVar j) := by
    unfold uGen
    calc algebraMap S T Lpoly * (algebraMap S T (xVar i * yVar j) * IsLocalization.Away.invSelf Lpoly)
        = algebraMap S T (xVar i * yVar j) * (algebraMap S T Lpoly * IsLocalization.Away.invSelf Lpoly) := by ring
      _ = algebraMap S T (xVar i * yVar j) := by rw [IsLocalization.Away.mul_invSelf, mul_one]
  have h2 := congrArg scale23T_hom h1
  rw [map_mul, scale23T_hom_algebraMap, scale23T_hom_algebraMap] at h2
  have hxy : scale23S (xVar i * yVar j) = MvPolynomial.C 6 * (xVar i * yVar j) := by
    change scale23S_hom (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) = _
    simp only [scale23S_hom, map_mul, eval₂Hom_X', xVar, yVar]
    have h6 : (MvPolynomial.C (2 : ℂ) : S) * MvPolynomial.C 3 = MvPolynomial.C 6 := by
      rw [← map_mul]; norm_num
    linear_combination MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) * h6
  rw [h2, hxy, scale23S_Lpoly, map_mul (algebraMap S T) (MvPolynomial.C 6),
    map_mul (algebraMap S T) (MvPolynomial.C 6), ← h1]; ring

lemma scale23T_hom_fixes_R (r : R) : scale23T_hom r.1 = r.1 := by
  rcases r with ⟨t, ht⟩
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    exact scale23T_hom_uGen i j
  | algebraMap c =>
    change scale23T_hom (algebraMap S T (MvPolynomial.C c)) = algebraMap S T (MvPolynomial.C c)
    rw [scale23T_hom_algebraMap]
    change algebraMap S T (scale23S_hom (MvPolynomial.C c)) = _
    simp [scale23S_hom]
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
  | mul x y _ _ ihx ihy => rw [map_mul, ihx, ihy]

noncomputable def pTot : Spec (.of T) ⟶ Yaff :=
  Spec.map (CommRingCat.ofHom (Rsub.subtype.comp RGsub.subtype))

lemma scale23T_pTot : Spec.map (CommRingCat.ofHom scale23T_hom) ≫ pTot = pTot := by
  rw [pTot, ← Spec.map_comp]
  apply congrArg Spec.map; apply CommRingCat.hom_ext; ext b
  exact scale23T_hom_fixes_R b.1

lemma swapT_pTot : Spec.map (CommRingCat.ofHom swapT_hom) ≫ pTot = pTot := by
  rw [pTot, ← Spec.map_comp]
  apply congrArg Spec.map; apply CommRingCat.hom_ext; ext b
  exact congrArg Subtype.val b.2

lemma swapS_coeff (f : S) (m : Vars →₀ ℕ) :
    (swapS f).coeff m = f.coeff (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) := by
  change (MvPolynomial.rename (Equiv.sumComm (Fin 3) (Fin 3)) f).coeff m = _
  have hm : m = (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))).mapDomain (Equiv.sumComm (Fin 3) (Fin 3)) := by
    ext v
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
    cases v <;> rfl
  conv_lhs => rw [hm]
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.sumComm (Fin 3) (Fin 3)).injective]

lemma xdeg_swap (m : Vars →₀ ℕ) : xdeg (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) = ydeg m := by
  unfold xdeg ydeg
  have h0 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inl 0) = m (Sum.inr 0) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inr 0)
  have h1 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inl 1) = m (Sum.inr 1) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inr 1)
  have h2 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inl 2) = m (Sum.inr 2) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inr 2)
  rw [h0, h1, h2]

lemma ydeg_swap (m : Vars →₀ ℕ) : ydeg (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) = xdeg m := by
  unfold xdeg ydeg
  have h0 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inr 0) = m (Sum.inl 0) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inl 0)
  have h1 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inr 1) = m (Sum.inl 1) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inl 1)
  have h2 : (m.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) (Sum.inr 2) = m (Sum.inl 2) :=
    Finsupp.mapDomain_apply (Equiv.sumComm (Fin 3) (Fin 3)).injective m (Sum.inl 2)
  rw [h0, h1, h2]

lemma Lpoly_ne_zero : Lpoly ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.eval (fun v : Vars =>
    match v with | Sum.inl 0 => (1 : ℂ) | Sum.inr 0 => 1 | _ => 0)) h
  simp [Lpoly, xVar, yVar] at hc

instance : IsDomain T :=
  IsLocalization.isDomain_localization (M := Submonoid.powers Lpoly) (by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Lpoly_ne_zero))

instance : IsNoetherianRing T :=
  IsLocalization.isNoetherianRing (Submonoid.powers Lpoly) T inferInstance

lemma algebraMap_S_T_inj : Function.Injective (algebraMap S T) :=
  IsLocalization.injective T (by
    intro x hx
    change x ∈ Submonoid.powers Lpoly at hx
    rcases hx with ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Lpoly_ne_zero))

lemma invariant_affine_open_eq_bihom
    (hUFD_T : UniqueFactorizationMonoid T) (hLprime : Prime Lpoly)
    (V : Yaff.Opens) (hWaff : IsAffineOpen (pTot ⁻¹ᵁ V)) (hne : pTot ⁻¹ᵁ V ≠ ⊥) :
    ∃ (d : ℕ) (F : S), IsBiHom d d F ∧ F ≠ 0 ∧ ¬ Lpoly ∣ F ∧
      pTot ⁻¹ᵁ V = specBasicOpen (algebraMap S T F) := by
  classical
  letI : UniqueFactorizationMonoid T := hUFD_T
  let W := pTot ⁻¹ᵁ V
  rcases affine_open_of_UFD_is_principal W hWaff with ⟨t, hWt⟩
  have ht_ne : t ≠ 0 := by
    intro h0; apply hne
    change W = ⊥
    rw [hWt, h0]
    exact PrimeSpectrum.basicOpen_zero
  obtain ⟨⟨f0, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Lpoly) t
  rcases s with ⟨sv, ⟨k, rfl⟩⟩
  dsimp only at hWt ht_ne
  have hf0_ne : f0 ≠ 0 := by
    intro h0; apply ht_ne; rw [h0, IsLocalization.mk'_zero]
  have hWt_f0 : W = specBasicOpen (algebraMap S T f0) := by
    rw [hWt]; ext Q
    change IsLocalization.mk' T f0 (⟨Lpoly ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers Lpoly) ∉ Q.asIdeal ↔ algebraMap S T f0 ∉ Q.asIdeal
    have hsp := IsLocalization.mk'_spec' T f0 (⟨Lpoly ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers Lpoly)
    have hu : IsUnit (algebraMap S T (Lpoly ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit Lpoly).pow k
    constructor
    · intro h hm
      apply h
      rcases hu.exists_right_inv with ⟨uinv, huinv⟩
      have heq : IsLocalization.mk' T f0 (⟨Lpoly ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers Lpoly) = algebraMap S T f0 * uinv := by
        rw [← hsp, mul_comm, ← mul_assoc, mul_comm uinv, huinv, one_mul]
      rw [heq]; exact Q.asIdeal.mul_mem_right uinv hm
    · intro h hm
      apply h; rw [← hsp]; exact Q.asIdeal.mul_mem_left _ hm
  -- Build squarefree Lpoly-free F ∈ S with same basicOpen in T
  let Iset : Finset (Ideal S) :=
    ((UniqueFactorizationMonoid.factors f0).map (fun p => Ideal.span {p})).toFinset.filter
      (fun J => J ≠ Ideal.span {Lpoly})
  let pickP : Ideal S → S := fun J =>
    if h : ∃ p : S, Prime p ∧ J = Ideal.span {p} then h.choose else 1
  have hpick_ex : ∀ J ∈ Iset, ∃ p : S, Prime p ∧ J = Ideal.span {p} := by
    intro J hJ
    have hmem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hJ).1
    rcases Multiset.mem_map.mp hmem with ⟨p, hpf, rfl⟩
    exact ⟨p, UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (UniqueFactorizationMonoid.irreducible_of_factor p hpf), rfl⟩
  have hpick_prime : ∀ J ∈ Iset, Prime (pickP J) := fun J hJ => by
    have h := hpick_ex J hJ; simpa only [pickP, dif_pos h] using h.choose_spec.1
  have hpick_span : ∀ J ∈ Iset, J = Ideal.span {pickP J} := fun J hJ => by
    have h := hpick_ex J hJ; simpa only [pickP, dif_pos h] using h.choose_spec.2
  let F : S := ∏ J ∈ Iset, pickP J
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun J hJ => (hpick_prime J hJ).ne_zero
  have hL_ndvd_F : ¬ Lpoly ∣ F := by
    intro hLF
    rcases (hLprime.dvd_finsetProd_iff pickP).mp hLF with ⟨J, hJ, hLJ⟩
    have hassoc : Associated Lpoly (pickP J) :=
      hLprime.irreducible.associated_of_dvd (hpick_prime J hJ).irreducible hLJ
    have hJe : J = Ideal.span {Lpoly} := by
      rw [hpick_span J hJ]; exact Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm
    exact (Finset.mem_filter.mp hJ).2 hJe
  have hW_F : W = specBasicOpen (algebraMap S T F) := by
    rw [hWt_f0]; ext Q
    change algebraMap S T f0 ∉ Q.asIdeal ↔ algebraMap S T F ∉ Q.asIdeal
    have hprod_f0 := UniqueFactorizationMonoid.factors_prod hf0_ne
    have hf0_iff : algebraMap S T f0 ∈ Q.asIdeal ↔
        ∃ p ∈ UniqueFactorizationMonoid.factors f0, algebraMap S T p ∈ Q.asIdeal := by
      rcases hprod_f0 with ⟨u, hu⟩
      have h1 : algebraMap S T f0 ∈ Q.asIdeal ↔
          algebraMap S T (UniqueFactorizationMonoid.factors f0).prod ∈ Q.asIdeal := by
        constructor
        · intro hm
          have h2 : algebraMap S T (UniqueFactorizationMonoid.factors f0).prod =
              algebraMap S T f0 * algebraMap S T ((u⁻¹ : Sˣ) : S) := by
            rw [← map_mul]
            apply congrArg (algebraMap S T)
            calc (UniqueFactorizationMonoid.factors f0).prod
                = (UniqueFactorizationMonoid.factors f0).prod * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by
                    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
              _ = ((UniqueFactorizationMonoid.factors f0).prod * (u : S)) * ((u⁻¹ : Sˣ) : S) := by ring
              _ = f0 * ((u⁻¹ : Sˣ) : S) := by rw [hu]
          rw [h2]; exact Q.asIdeal.mul_mem_right _ hm
        · intro hm; rw [← hu, map_mul]; exact Q.asIdeal.mul_mem_right _ hm
      rw [h1, map_multiset_prod, Q.isPrime.multiset_prod_mem_iff_exists_mem]
      constructor
      · rintro ⟨_, hm, hQ⟩; rcases Multiset.mem_map.mp hm with ⟨p, hp, rfl⟩; exact ⟨p, hp, hQ⟩
      · rintro ⟨p, hp, hQ⟩; exact ⟨_, Multiset.mem_map.mpr ⟨p, hp, rfl⟩, hQ⟩
    have hF_iff : algebraMap S T F ∈ Q.asIdeal ↔ ∃ J ∈ Iset, algebraMap S T (pickP J) ∈ Q.asIdeal := by
      haveI : Q.asIdeal.IsPrime := Q.isPrime
      rw [map_prod, Ideal.IsPrime.prod_mem_iff]
    rw [not_iff_not, hf0_iff, hF_iff]
    constructor
    · rintro ⟨p, hpf, hpQ⟩
      have hneL : Ideal.span ({p} : Set S) ≠ Ideal.span {Lpoly} := by
        intro heq
        have hLp : Lpoly ∣ p := Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span rfl)
        rcases hLp with ⟨q, hq⟩
        have hLQ : algebraMap S T Lpoly ∈ Q.asIdeal := by
          have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hpf
          have hqu : IsUnit q := by
            rcases hp_irr.isUnit_or_isUnit hq with hLu | hqu
            · exact absurd hLu hLprime.not_unit
            · exact hqu
          rcases hqu.exists_right_inv with ⟨qi, hqi⟩
          have hL : algebraMap S T Lpoly = algebraMap S T p * algebraMap S T qi := by
            rw [← map_mul]; exact congrArg (algebraMap S T) (by rw [hq, mul_assoc, hqi, mul_one])
          rw [hL]; exact Q.asIdeal.mul_mem_right _ hpQ
        exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hLQ (IsLocalization.Away.algebraMap_isUnit Lpoly))
      have hJ : Ideal.span ({p} : Set S) ∈ Iset :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨p, hpf, rfl⟩), hneL⟩
      refine ⟨Ideal.span {p}, hJ, ?_⟩
      have hdvd : p ∣ pickP (Ideal.span {p}) := by
        have hmem : pickP (Ideal.span {p}) ∈ Ideal.span {p} := by
          have hs := hpick_span _ hJ
          exact hs.ge (Ideal.subset_span rfl)
        exact Ideal.mem_span_singleton.mp hmem
      rcases hdvd with ⟨r, hr⟩
      rw [hr, map_mul]; exact Q.asIdeal.mul_mem_right _ hpQ
    · rintro ⟨J, hJ, hpQ⟩
      have hmem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hJ).1
      rcases Multiset.mem_map.mp hmem with ⟨p, hpf, rfl⟩
      refine ⟨p, hpf, ?_⟩
      have hdvd : pickP (Ideal.span {p}) ∣ p := by
        have hmem : p ∈ Ideal.span {pickP (Ideal.span {p})} := (hpick_span _ hJ) ▸ Ideal.subset_span rfl
        exact Ideal.mem_span_singleton.mp hmem
      rcases hdvd with ⟨r, hr⟩
      rw [hr, map_mul]; exact Q.asIdeal.mul_mem_right _ hpQ
  -- Helper: if specBasicOpen (algebraMap S T F) = specBasicOpen (algebraMap S T G), then F ∣ G in S!
  have hF_dvd_of_eq : ∀ G : S, specBasicOpen (algebraMap S T F) = specBasicOpen (algebraMap S T G) → F ∣ G := by
    intro G hFG
    have hfactor_dvd : ∀ J ∈ Iset, pickP J ∣ G := by
      intro J hJ
      have hp := hpick_prime J hJ
      have hndvd_L : ¬ pickP J ∣ Lpoly := by
        intro h
        have hassoc := hp.irreducible.associated_of_dvd hLprime.irreducible h
        exact (Finset.mem_filter.mp hJ).2 ((hpick_span J hJ).trans
          (Ideal.span_singleton_eq_span_singleton.mpr hassoc))
      have hdisj : Disjoint (Submonoid.powers Lpoly : Set S) (Ideal.span {pickP J} : Set S) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hmem
        exact hndvd_L (hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hmem))
      have hP_prime : (Ideal.map (algebraMap S T) (Ideal.span {pickP J})).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Lpoly) T _
          ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hdisj
      let P : PrimeSpectrum T := ⟨Ideal.map (algebraMap S T) (Ideal.span {pickP J}), hP_prime⟩
      have hFP : P ∉ specBasicOpen (algebraMap S T F) := by
        change ¬ (algebraMap S T F ∉ P.asIdeal)
        push Not
        have hdvd : pickP J ∣ F := Finset.dvd_prod_of_mem pickP hJ
        rcases hdvd with ⟨r, hr⟩
        rw [hr, map_mul]
        exact P.asIdeal.mul_mem_right _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
      have hGP : algebraMap S T G ∈ P.asIdeal := by
        by_contra hnot
        exact hFP (hFG.symm ▸ hnot)
      have hG_comap : G ∈ (Ideal.map (algebraMap S T) (Ideal.span {pickP J})).under S := hGP
      rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T
        ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hdisj] at hG_comap
      exact Ideal.mem_span_singleton.mp hG_comap
    -- Since the pickP J are pairwise non-associated primes, their product F divides G!
    have hprod_dvd : ∀ s : Finset (Ideal S), s ⊆ Iset → (∏ J ∈ s, pickP J) ∣ G := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert J s hJs ih =>
        intro hsub
        rw [Finset.prod_insert hJs]
        have hJ_in : J ∈ Iset := hsub (Finset.mem_insert_self J s)
        have hs_in : s ⊆ Iset := fun K hK => hsub (Finset.mem_insert_of_mem hK)
        rcases ih hs_in with ⟨q, hq⟩
        have hJ_dvd : pickP J ∣ (∏ K ∈ s, pickP K) * q := hq ▸ hfactor_dvd J hJ_in
        rcases (hpick_prime J hJ_in).dvd_or_dvd hJ_dvd with hJ_prod | hJ_q
        · exfalso
          rcases ((hpick_prime J hJ_in).dvd_finsetProd_iff pickP).mp hJ_prod with ⟨K, hKs, hJK⟩
          have hK_in : K ∈ Iset := hs_in hKs
          have hassoc := (hpick_prime J hJ_in).irreducible.associated_of_dvd
            (hpick_prime K hK_in).irreducible hJK
          have hJK_eq : J = K := by
            rw [hpick_span J hJ_in, hpick_span K hK_in]
            exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
          exact hJs (hJK_eq ▸ hKs)
        · rcases hJ_q with ⟨r, hr⟩
          exact ⟨r, by rw [hq, hr]; ring⟩
    exact hprod_dvd Iset (Finset.Subset.refl Iset)
  -- Helper: if F ∣ φ F and F ∣ φ.symm F, then ∃ c : ℂ, c ≠ 0 ∧ φ F = C c * F
  have hunit_of_dvd_both : ∀ (φ : S ≃+* S), F ∣ φ F → F ∣ φ.symm F →
      ∃ c : ℂ, c ≠ 0 ∧ φ F = MvPolynomial.C c * F := by
    intro φ ⟨q1, hq1⟩ ⟨q2, hq2⟩
    have hq2' : φ F * φ q2 = F := by rw [← map_mul, ← hq2, RingEquiv.apply_symm_apply]
    have h1 : F * (q1 * φ q2) = F * 1 := by
      rw [← mul_assoc, ← hq1, hq2', mul_one]
    have hq1_unit : IsUnit q1 := isUnit_iff_exists_inv.mpr ⟨φ q2, mul_left_cancel₀ hF_ne h1⟩
    rcases (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hq1_unit with ⟨c, hcu, rfl⟩
    exact ⟨c, hcu.ne_zero, by rw [hq1, mul_comm]⟩
  -- Scale invariance: W = Spec(scale23T)⁻¹ W
  have hscale_eq : specBasicOpen (algebraMap S T F) = specBasicOpen (algebraMap S T (scale23S F)) := by
    have hW_inv : Spec.map (CommRingCat.ofHom scale23T_hom) ⁻¹ᵁ W = W := by
      change Spec.map (CommRingCat.ofHom scale23T_hom) ⁻¹ᵁ (pTot ⁻¹ᵁ V) = pTot ⁻¹ᵁ V
      rw [← Scheme.Hom.comp_preimage, scale23T_pTot]
    have hpre : Spec.map (CommRingCat.ofHom scale23T_hom) ⁻¹ᵁ specBasicOpen (algebraMap S T F) =
        specBasicOpen (algebraMap S T (scale23S F)) := by
      ext Q
      change scale23T_hom (algebraMap S T F) ∉ Q.asIdeal ↔ algebraMap S T (scale23S F) ∉ Q.asIdeal
      rw [scale23T_hom_algebraMap]
    rw [← hW_F, ← hW_inv, hW_F, hpre]
  -- Also inverse scale invariance
  have hsc_inv_u : IsUnit (((algebraMap S T).comp scale23S.symm.toRingHom) Lpoly) := by
    change IsUnit (algebraMap S T (scale23S.symm Lpoly))
    have hL : scale23S.symm Lpoly = MvPolynomial.C (6 : ℂ)⁻¹ * Lpoly := by
      apply scale23S.injective
      rw [RingEquiv.apply_symm_apply, map_mul, scale23S_Lpoly]
      have hC : scale23S (MvPolynomial.C (6 : ℂ)⁻¹) = MvPolynomial.C (6 : ℂ)⁻¹ := by
        change scale23S_hom (MvPolynomial.C (6 : ℂ)⁻¹) = _; simp [scale23S_hom]
      rw [hC, ← mul_assoc, ← map_mul]; norm_num
    rw [hL, map_mul]
    have h6 : IsUnit (algebraMap S T (MvPolynomial.C (6 : ℂ)⁻¹)) :=
      (IsUnit.mk0 (6 : ℂ)⁻¹ (by norm_num)).map ((algebraMap S T).comp MvPolynomial.C)
    exact h6.mul (IsLocalization.Away.algebraMap_isUnit Lpoly)
  let scale23T_inv_hom : T →+* T := IsLocalization.Away.lift Lpoly hsc_inv_u
  have hscale_inv_comp : scale23T_inv_hom.comp scale23T_hom = RingHom.id T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers Lpoly)
    apply RingHom.ext
    intro f
    change scale23T_inv_hom (scale23T_hom (algebraMap S T f)) = algebraMap S T f
    rw [scale23T_hom_algebraMap, IsLocalization.Away.lift_eq Lpoly hsc_inv_u]
    change algebraMap S T (scale23S.symm (scale23S f)) = algebraMap S T f
    rw [RingEquiv.symm_apply_apply]
  have hscale_inv_pTot : Spec.map (CommRingCat.ofHom scale23T_inv_hom) ≫ pTot = pTot := by
    conv_lhs => rw [← scale23T_pTot]
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom scale23T_hom ≫ CommRingCat.ofHom scale23T_inv_hom = 𝟙 (CommRingCat.of T) := by
      apply CommRingCat.hom_ext; exact hscale_inv_comp
    rw [hcomp, Spec.map_id, Category.id_comp]
  have hscale_inv_eq : specBasicOpen (algebraMap S T F) = specBasicOpen (algebraMap S T (scale23S.symm F)) := by
    have hW_inv : Spec.map (CommRingCat.ofHom scale23T_inv_hom) ⁻¹ᵁ W = W := by
      change Spec.map (CommRingCat.ofHom scale23T_inv_hom) ⁻¹ᵁ (pTot ⁻¹ᵁ V) = pTot ⁻¹ᵁ V
      rw [← Scheme.Hom.comp_preimage, hscale_inv_pTot]
    have hpre : Spec.map (CommRingCat.ofHom scale23T_inv_hom) ⁻¹ᵁ specBasicOpen (algebraMap S T F) =
        specBasicOpen (algebraMap S T (scale23S.symm F)) := by
      ext Q
      change scale23T_inv_hom (algebraMap S T F) ∉ Q.asIdeal ↔ algebraMap S T (scale23S.symm F) ∉ Q.asIdeal
      rw [IsLocalization.Away.lift_eq Lpoly hsc_inv_u]; rfl
    rw [← hW_F, ← hW_inv, hW_F, hpre]
  rcases hunit_of_dvd_both scale23S (hF_dvd_of_eq _ hscale_eq) (hF_dvd_of_eq _ hscale_inv_eq) with
    ⟨cScale, hcScale_ne, hF_scale⟩
  -- Swap invariance
  have hswap_eq : specBasicOpen (algebraMap S T F) = specBasicOpen (algebraMap S T (swapS F)) := by
    have hW_inv : Spec.map (CommRingCat.ofHom swapT_hom) ⁻¹ᵁ W = W := by
      change Spec.map (CommRingCat.ofHom swapT_hom) ⁻¹ᵁ (pTot ⁻¹ᵁ V) = pTot ⁻¹ᵁ V
      rw [← Scheme.Hom.comp_preimage, swapT_pTot]
    have hpre : Spec.map (CommRingCat.ofHom swapT_hom) ⁻¹ᵁ specBasicOpen (algebraMap S T F) =
        specBasicOpen (algebraMap S T (swapS F)) := by
      ext Q
      change swapT_hom (algebraMap S T F) ∉ Q.asIdeal ↔ algebraMap S T (swapS F) ∉ Q.asIdeal
      rw [swapT_hom_algebraMap]
    rw [← hW_F, ← hW_inv, hW_F, hpre]
  let swapSe : S ≃+* S :=
    { toFun := swapS, invFun := swapS, left_inv := swapS_invol, right_inv := swapS_invol,
      map_mul' := map_mul swapS, map_add' := map_add swapS }
  rcases hunit_of_dvd_both swapSe (hF_dvd_of_eq _ hswap_eq) (hF_dvd_of_eq _ hswap_eq) with
    ⟨cSwap, hcSwap_ne, hF_swap⟩
  -- Deduce F is bihomogeneous of bidegree (p, q)
  have hsupp_ne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_ne
  rcases hsupp_ne with ⟨m0, hm0⟩
  have hbihom_pq : IsBiHom (xdeg m0) (ydeg m0) F := by
    intro m hm
    have hcoef : ∀ n ∈ F.support, (2 : ℂ) ^ xdeg n * (3 : ℂ) ^ ydeg n = cScale := by
      intro n hn
      have h1 := congrArg (MvPolynomial.coeff n) hF_scale
      rw [scale23S_coeff, MvPolynomial.coeff_C_mul] at h1
      exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hn) h1
    have heqC : (2 : ℂ) ^ xdeg m * (3 : ℂ) ^ ydeg m = (2 : ℂ) ^ xdeg m0 * (3 : ℂ) ^ ydeg m0 :=
      (hcoef m hm).trans (hcoef m0 hm0).symm
    have heqN : 2 ^ xdeg m * 3 ^ ydeg m = 2 ^ xdeg m0 * 3 ^ ydeg m0 := by
      exact_mod_cast heqC
    have h2eq : xdeg m = xdeg m0 := by
      have hle : ∀ a1 b1 a2 b2 : ℕ, 2 ^ a1 * 3 ^ b1 = 2 ^ a2 * 3 ^ b2 → a1 ≤ a2 := by
        intro a1 b1 a2 b2 he
        by_contra hlt; push Not at hlt
        have hdvd : 2 ^ (a2 + 1) ∣ 2 ^ a2 * 3 ^ b2 := by
          rw [← he]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hlt) _
        rw [pow_succ] at hdvd
        have h2_dvd : 2 ∣ 3 ^ b2 := (mul_dvd_mul_iff_left (pow_ne_zero a2 (by decide))).mp hdvd
        have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2_dvd
        omega
      exact le_antisymm (hle _ _ _ _ heqN) (hle _ _ _ _ heqN.symm)
    have h3eq : ydeg m = ydeg m0 := by
      rw [h2eq] at heqN
      have h3 : 3 ^ ydeg m = 3 ^ ydeg m0 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heqN
      exact Nat.pow_right_injective (by decide) h3
    exact ⟨h2eq, h3eq⟩
  -- Deduce xdeg m0 = ydeg m0 from swap invariance
  have hxy_eq : xdeg m0 = ydeg m0 := by
    have h1 := congrArg (MvPolynomial.coeff (m0.mapDomain (Equiv.sumComm (Fin 3) (Fin 3)))) hF_swap
    change (swapS F).coeff (m0.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) =
      (MvPolynomial.C cSwap * F).coeff (m0.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))) at h1
    rw [swapS_coeff, MvPolynomial.coeff_C_mul] at h1
    have hmm : (m0.mapDomain (Equiv.sumComm (Fin 3) (Fin 3))).mapDomain (Equiv.sumComm (Fin 3) (Fin 3)) = m0 := by
      ext v
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
      cases v <;> rfl
    rw [hmm] at h1
    have hmem_sw : m0.mapDomain (Equiv.sumComm (Fin 3) (Fin 3)) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0; rw [h0, mul_zero] at h1
      exact MvPolynomial.mem_support_iff.mp hm0 h1
    rcases hbihom_pq _ hmem_sw with ⟨hx, _⟩
    rw [xdeg_swap] at hx
    exact hx.symm
  refine ⟨xdeg m0, F, ?_, hF_ne, hL_ndvd_F, hW_F⟩
  rw [← hxy_eq] at hbihom_pq
  exact hbihom_pq

lemma pTot_preimage_Y :
    pTot ⁻¹ᵁ Y_open = specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
  have hpTot_eq : pTot = Spec.map (CommRingCat.ofHom Rsub.subtype) ≫ πAff := by
    rw [pTot, πAff, ← Spec.map_comp]; rfl
  rw [hpTot_eq, Scheme.Hom.comp_preimage, preimage_Y_open_eq_Q_open]
  ext Q
  change ((uGen 0 0 ∉ Q.asIdeal ∨ uGen 0 1 ∉ Q.asIdeal) ∨ uGen 0 2 ∉ Q.asIdeal) ∨
    ((uGen 0 0 ∉ Q.asIdeal ∨ uGen 1 0 ∉ Q.asIdeal) ∨ uGen 2 0 ∉ Q.asIdeal) ↔
    algebraMap S T (xVar 0) ∉ Q.asIdeal ∨ algebraMap S T (yVar 0) ∉ Q.asIdeal
  have huGen_iff : ∀ i j : Fin 3, uGen i j ∉ Q.asIdeal ↔
      algebraMap S T (xVar i) ∉ Q.asIdeal ∧ algebraMap S T (yVar j) ∉ Q.asIdeal := by
    intro i j
    have h1 : algebraMap S T Lpoly * uGen i j = algebraMap S T (xVar i) * algebraMap S T (yVar j) := by
      unfold uGen
      rw [map_mul]
      calc algebraMap S T Lpoly * (algebraMap S T (xVar i) * algebraMap S T (yVar j) * IsLocalization.Away.invSelf Lpoly)
          = algebraMap S T (xVar i) * algebraMap S T (yVar j) * (algebraMap S T Lpoly * IsLocalization.Away.invSelf Lpoly) := by ring
        _ = algebraMap S T (xVar i) * algebraMap S T (yVar j) := by rw [IsLocalization.Away.mul_invSelf, mul_one]
    have hL_not : algebraMap S T Lpoly ∉ Q.asIdeal := fun h =>
      Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit Lpoly))
    constructor
    · intro hu
      constructor
      · intro hx; apply hu
        have hmem : algebraMap S T Lpoly * uGen i j ∈ Q.asIdeal := by
          rw [h1]; exact Q.asIdeal.mul_mem_right _ hx
        exact (Q.isPrime.mem_or_mem hmem).resolve_left hL_not
      · intro hy; apply hu
        have hmem : algebraMap S T Lpoly * uGen i j ∈ Q.asIdeal := by
          rw [h1]; exact Q.asIdeal.mul_mem_left _ hy
        exact (Q.isPrime.mem_or_mem hmem).resolve_left hL_not
    · rintro ⟨hx, hy⟩ hu
      have hmem : algebraMap S T (xVar i) * algebraMap S T (yVar j) ∈ Q.asIdeal := by
        rw [← h1]; exact Q.asIdeal.mul_mem_left _ hu
      exact (Q.isPrime.mem_or_mem hmem).elim hx hy
  have hL_not : algebraMap S T Lpoly ∉ Q.asIdeal := fun h =>
    Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit Lpoly))
  constructor
  · intro h
    rcases h with ((h00 | h01) | h02) | ((h00 | h10) | h20)
    · exact Or.inl ((huGen_iff 0 0).mp h00).1
    · exact Or.inl ((huGen_iff 0 1).mp h01).1
    · exact Or.inl ((huGen_iff 0 2).mp h02).1
    · exact Or.inr ((huGen_iff 0 0).mp h00).2
    · exact Or.inr ((huGen_iff 1 0).mp h10).2
    · exact Or.inr ((huGen_iff 2 0).mp h20).2
  · rintro (hx0 | hy0)
    · by_contra hall; push Not at hall
      have hy0m : algebraMap S T (yVar 0) ∈ Q.asIdeal := by
        by_contra hy; exact ((huGen_iff 0 0).mpr ⟨hx0, hy⟩) hall.1.1.1
      have hy1m : algebraMap S T (yVar 1) ∈ Q.asIdeal := by
        by_contra hy; exact ((huGen_iff 0 1).mpr ⟨hx0, hy⟩) hall.1.1.2
      have hy2m : algebraMap S T (yVar 2) ∈ Q.asIdeal := by
        by_contra hy; exact ((huGen_iff 0 2).mpr ⟨hx0, hy⟩) hall.1.2
      apply hL_not
      simp only [Lpoly, map_add, map_mul]
      exact Q.asIdeal.add_mem (Q.asIdeal.add_mem (Q.asIdeal.mul_mem_left _ hy0m)
        (Q.asIdeal.mul_mem_left _ hy1m)) (Q.asIdeal.mul_mem_left _ hy2m)
    · by_contra hall; push Not at hall
      have hx0m : algebraMap S T (xVar 0) ∈ Q.asIdeal := by
        by_contra hx; exact ((huGen_iff 0 0).mpr ⟨hx, hy0⟩) hall.2.1.1
      have hx1m : algebraMap S T (xVar 1) ∈ Q.asIdeal := by
        by_contra hx; exact ((huGen_iff 1 0).mpr ⟨hx, hy0⟩) hall.2.1.2
      have hx2m : algebraMap S T (xVar 2) ∈ Q.asIdeal := by
        by_contra hx; exact ((huGen_iff 2 0).mpr ⟨hx, hy0⟩) hall.2.2
      apply hL_not
      simp only [Lpoly, map_add, map_mul]
      exact Q.asIdeal.add_mem (Q.asIdeal.add_mem (Q.asIdeal.mul_mem_right _ hx0m)
        (Q.asIdeal.mul_mem_right _ hx1m)) (Q.asIdeal.mul_mem_right _ hx2m)

lemma xVar0_prime : Prime (xVar 0) := by
  have hx0_ne : xVar 0 ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : Vars => (1 : ℂ))) h0
    simp [xVar] at this
  rw [← Ideal.span_singleton_prime hx0_ne]
  let ev : S →+* MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
      match v with
      | Sum.inl 0 => 0
      | Sum.inl 1 => MvPolynomial.X 0
      | Sum.inl 2 => MvPolynomial.X 1
      | Sum.inr 0 => MvPolynomial.X 2
      | Sum.inr 1 => MvPolynomial.X 3
      | Sum.inr 2 => MvPolynomial.X 4)
  have hker : RingHom.ker ev = Ideal.span ({xVar 0} : Set S) := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      let f0 : S := ∑ m ∈ f.support.filter (fun m => m (Sum.inl 0) = 0), MvPolynomial.monomial m (f.coeff m)
      have hdiff : f - f0 ∈ Ideal.span ({xVar 0} : Set S) := by
        have hsplit : f - f0 = ∑ m ∈ f.support.filter (fun m => ¬ (m (Sum.inl 0) = 0)),
            MvPolynomial.monomial m (f.coeff m) := by
          conv_lhs => rw [MvPolynomial.as_sum f]
          dsimp only [f0]
          rw [← Finset.sum_filter_add_sum_filter_not f.support (fun m => m (Sum.inl 0) = 0)]
          ring
        rw [hsplit]
        apply (Ideal.span _).sum_mem
        intro m hm
        have hx : m (Sum.inl 0) ≠ 0 := (Finset.mem_filter.mp hm).2
        have hm_eq : m = Finsupp.single (Sum.inl 0) 1 + (m - Finsupp.single (Sum.inl 0) 1) := by
          ext v
          by_cases hv : v = Sum.inl 0
          · subst hv; simp; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hv),
              zero_add, Nat.sub_zero]
        have hmon : MvPolynomial.monomial m (f.coeff m) =
            xVar 0 * MvPolynomial.monomial (m - Finsupp.single (Sum.inl 0) 1) (f.coeff m) := by
          have hX : xVar 0 = MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 1) (1 : ℂ) := rfl
          rw [hX, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
        rw [hmon]; exact (Ideal.span _).mul_mem_right _ (Ideal.subset_span rfl)
      have hev_diff : ev (f - f0) = 0 := by
        rcases Ideal.mem_span_singleton.mp hdiff with ⟨q, hq⟩
        rw [hq, map_mul]; simp [ev, xVar]
      have hf0_zero : ev f0 = 0 := by
        rw [map_sub, hf, zero_sub, neg_eq_zero] at hev_diff; exact hev_diff
      let sect : MvPolynomial (Fin 5) ℂ →+* S :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 5 =>
          match i with | 0 => xVar 1 | 1 => xVar 2 | 2 => yVar 0 | 3 => yVar 1 | 4 => yVar 2)
      have hsect_ev : sect (ev f0) = f0 := by
        dsimp only [f0]; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hx0 := (Finset.mem_filter.mp hm).2
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        congr 1
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [map_pow, map_pow]
        rcases v with i | j
        · fin_cases i <;> simp [ev, sect, xVar, yVar, hx0]
        · fin_cases j <;> simp [ev, sect, xVar, yVar]
      have hf0_eq : f0 = 0 := by rw [← hsect_ev, hf0_zero, map_zero]
      rwa [hf0_eq, sub_zero] at hdiff
    · rw [Ideal.span_le]; rintro _ rfl; simp [RingHom.mem_ker, ev, xVar]
  rw [← hker]
  exact RingHom.ker_isPrime ev

lemma not_xVar0_dvd_yVar0 : ¬ xVar 0 ∣ yVar 0 := by
  rintro ⟨q, hq⟩
  let ev : S →+* ℂ := MvPolynomial.eval (fun v : Vars =>
    match v with | Sum.inl _ => 0 | Sum.inr _ => 1)
  have h1 := congrArg ev hq
  simp [ev, xVar, yVar] at h1

lemma Ixy_prime_and_Lpoly_not_mem :
    let Ixy : Ideal S := Ideal.span ({xVar 0, yVar 0} : Set S)
    Ixy.IsPrime ∧ Lpoly ∉ Ixy := by
  intro Ixy
  let ev : S →+* MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun v : Vars =>
      match v with
      | Sum.inl 0 => 0
      | Sum.inl 1 => MvPolynomial.X 0
      | Sum.inl 2 => MvPolynomial.X 1
      | Sum.inr 0 => 0
      | Sum.inr 1 => MvPolynomial.X 2
      | Sum.inr 2 => MvPolynomial.X 3)
  have hker : RingHom.ker ev = Ixy := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hf_eq : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
        MvPolynomial.as_sum f
      let f0 : S := ∑ m ∈ f.support.filter (fun m => m (Sum.inl 0) = 0 ∧ m (Sum.inr 0) = 0),
        MvPolynomial.monomial m (f.coeff m)
      have hdiff : f - f0 ∈ Ixy := by
        rw [hf_eq]
        have hsplit : (∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m)) - f0 =
            ∑ m ∈ f.support.filter (fun m => ¬ (m (Sum.inl 0) = 0 ∧ m (Sum.inr 0) = 0)),
              MvPolynomial.monomial m (f.coeff m) := by
          dsimp only [f0]
          rw [← Finset.sum_filter_add_sum_filter_not f.support (fun m => m (Sum.inl 0) = 0 ∧ m (Sum.inr 0) = 0)]
          ring
        rw [hsplit]
        apply Ixy.sum_mem
        intro m hm
        have hnot : m (Sum.inl 0) ≠ 0 ∨ m (Sum.inr 0) ≠ 0 := by
          have := (Finset.mem_filter.mp hm).2; tauto
        rcases hnot with hx | hy
        · have hm_eq : m = Finsupp.single (Sum.inl 0) 1 + (m - Finsupp.single (Sum.inl 0) 1) := by
            ext v
            by_cases hv : v = Sum.inl 0
            · subst hv; simp; omega
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hv),
                zero_add, Nat.sub_zero]
          have hmon : MvPolynomial.monomial m (f.coeff m) =
              xVar 0 * MvPolynomial.monomial (m - Finsupp.single (Sum.inl 0) 1) (f.coeff m) := by
            have hX : xVar 0 = MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 1) (1 : ℂ) := rfl
            rw [hX, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
          rw [hmon]
          exact Ixy.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
        · have hm_eq : m = Finsupp.single (Sum.inr 0) 1 + (m - Finsupp.single (Sum.inr 0) 1) := by
            ext v
            by_cases hv : v = Sum.inr 0
            · subst hv; simp; omega
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hv),
                zero_add, Nat.sub_zero]
          have hmon : MvPolynomial.monomial m (f.coeff m) =
              yVar 0 * MvPolynomial.monomial (m - Finsupp.single (Sum.inr 0) 1) (f.coeff m) := by
            have hY : yVar 0 = MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1) (1 : ℂ) := rfl
            rw [hY, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
          rw [hmon]
          exact Ixy.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hev_Ixy : ∀ g ∈ Ixy, ev g = 0 := by
        intro g hg
        refine Submodule.span_induction ?_ (map_zero ev) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg
        intro u hu
        rcases hu with rfl | rfl <;> simp [ev, xVar, yVar]
      have hf0_zero : ev f0 = 0 := by
        have h1 : ev (f - f0) = 0 := hev_Ixy _ hdiff
        rw [map_sub, hf, zero_sub, neg_eq_zero] at h1
        exact h1
      -- Show f0 = 0 using section sect : MvPolynomial (Fin 4) ℂ →+* S
      let sect : MvPolynomial (Fin 4) ℂ →+* S :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 4 =>
          match i with | 0 => xVar 1 | 1 => xVar 2 | 2 => yVar 1 | 3 => yVar 2)
      have hsect_ev : sect (ev f0) = f0 := by
        dsimp only [f0]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases (Finset.mem_filter.mp hm).2 with ⟨hx0, hy0⟩
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        congr 1
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [map_pow, map_pow]
        rcases v with i | j
        · fin_cases i <;> simp [ev, sect, xVar, yVar, hx0]
        · fin_cases j <;> simp [ev, sect, xVar, yVar, hy0]
      have hf0_eq : f0 = 0 := by rw [← hsect_ev, hf0_zero, map_zero]
      rwa [hf0_eq, sub_zero] at hdiff
    · rw [Ideal.span_le]
      intro u hu
      rcases hu with rfl | rfl <;> simp [RingHom.mem_ker, ev, xVar, yVar]
  constructor
  · rw [← hker]
    exact RingHom.ker_isPrime ev
  · intro hL
    rw [← hker, RingHom.mem_ker] at hL
    have hLval : ev Lpoly = MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3 := by
      simp [Lpoly, xVar, yVar, ev]
    rw [hLval] at hL
    have hc := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 0 ∨ i = 2 then (1 : ℂ) else 0)) hL
    simp at hc

lemma not_single_principal (hLprime : Prime Lpoly) (F : S) (hF_ne : F ≠ 0) (hL_ndvd : ¬ Lpoly ∣ F)
    (heq : specBasicOpen (algebraMap S T F) =
      specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0))) :
    False := by
  let Ixy : Ideal S := Ideal.span ({xVar 0, yVar 0} : Set S)
  rcases Ixy_prime_and_Lpoly_not_mem with ⟨hIxy_pr, hL_not_Ixy⟩
  have hdisj : Disjoint (Submonoid.powers Lpoly : Set S) (Ixy : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hL_not_Ixy (hIxy_pr.mem_of_pow_mem n hmem)
  have hP_pr : (Ideal.map (algebraMap S T) Ixy).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Lpoly) T Ixy hIxy_pr hdisj
  let P : PrimeSpectrum T := ⟨Ideal.map (algebraMap S T) Ixy, hP_pr⟩
  have hP_not : P ∉ specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
    rintro (hx | hy)
    · exact hx (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))
    · exact hy (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hFP : algebraMap S T F ∈ P.asIdeal := by
    by_contra hnot; exact hP_not (heq ▸ hnot)
  have hF_Ixy : F ∈ Ixy := by
    have h1 : F ∈ (Ideal.map (algebraMap S T) Ixy).under S := hFP
    rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T hIxy_pr hdisj] at h1
  have hF_not_unit : ¬ IsUnit F := fun hu => hIxy_pr.ne_top (Ideal.eq_top_of_isUnit_mem Ixy hF_Ixy hu)
  -- Pick a prime factor p of F in S
  have hfactors_ne : UniqueFactorizationMonoid.factors F ≠ 0 := by
    intro h0
    rcases UniqueFactorizationMonoid.factors_prod hF_ne with ⟨u, hu⟩
    rw [h0, Multiset.prod_zero, one_mul] at hu
    exact hF_not_unit (hu ▸ u.isUnit)
  rcases Multiset.exists_mem_of_ne_zero hfactors_ne with ⟨p, hpf⟩
  have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hpf
  have hp_pr : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_dvd_F : p ∣ F := (Multiset.dvd_prod hpf).trans (UniqueFactorizationMonoid.factors_prod hF_ne).dvd
  have hp_ndvd_L : ¬ p ∣ Lpoly := by
    intro h
    have hassoc := hp_irr.associated_of_dvd hLprime.irreducible h
    exact hL_ndvd (hassoc.symm.dvd.trans hp_dvd_F)
  -- Show p ∣ xVar 0 and p ∣ yVar 0 via prime ideal (p)T
  have hdisj_p : Disjoint (Submonoid.powers Lpoly : Set S) (Ideal.span {p} : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hp_ndvd_L (hp_pr.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hmem))
  have hPp_pr : (Ideal.map (algebraMap S T) (Ideal.span {p})).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Lpoly) T _
      ((Ideal.span_singleton_prime hp_pr.ne_zero).mpr hp_pr) hdisj_p
  let Pp : PrimeSpectrum T := ⟨Ideal.map (algebraMap S T) (Ideal.span {p}), hPp_pr⟩
  have hPp_not_F : Pp ∉ specBasicOpen (algebraMap S T F) := by
    change ¬ (algebraMap S T F ∉ Pp.asIdeal); push Not
    rcases hp_dvd_F with ⟨r, hr⟩
    rw [hr, map_mul]
    exact Pp.asIdeal.mul_mem_right _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  have hPp_x : algebraMap S T (xVar 0) ∈ Pp.asIdeal := by
    by_contra hx; exact hPp_not_F (heq.symm ▸ Or.inl hx)
  have hPp_y : algebraMap S T (yVar 0) ∈ Pp.asIdeal := by
    by_contra hy; exact hPp_not_F (heq.symm ▸ Or.inr hy)
  have hp_dvd_x : p ∣ xVar 0 := by
    have h1 : xVar 0 ∈ (Ideal.map (algebraMap S T) (Ideal.span {p})).under S := hPp_x
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T
      ((Ideal.span_singleton_prime hp_pr.ne_zero).mpr hp_pr) hdisj_p] at h1
    exact Ideal.mem_span_singleton.mp h1
  have hp_dvd_y : p ∣ yVar 0 := by
    have h1 : yVar 0 ∈ (Ideal.map (algebraMap S T) (Ideal.span {p})).under S := hPp_y
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T
      ((Ideal.span_singleton_prime hp_pr.ne_zero).mpr hp_pr) hdisj_p] at h1
    exact Ideal.mem_span_singleton.mp h1
  have hassoc_x : Associated p (xVar 0) :=
    hp_irr.associated_of_dvd xVar0_prime.irreducible hp_dvd_x
  exact not_xVar0_dvd_yVar0 (hassoc_x.symm.dvd.trans hp_dvd_y)

lemma not_hasAffineCover_Y
    (hLprime : Prime Lpoly)
    (hUFD_T : UniqueFactorizationMonoid T)
    (hcore : ∀ (d1 d2 : ℕ) (F1 F2 : S),
      IsBiHom d1 d1 F1 → IsBiHom d2 d2 F2 → F1 ≠ 0 → ¬ Lpoly ∣ F1 →
      (∀ r s : S, r * F2 = s * F1 → F1 ∣ r) →
      F1 ∈ Ideal.span ({xVar 0, yVar 0} : Set S) →
      F2 ∈ Ideal.span ({xVar 0, yVar 0} : Set S) →
      (∃ k : ℕ, Lpoly ^ k * xVar 0 ^ k ∈ Ideal.span ({F1, F2} : Set S) ∧
        Lpoly ^ k * yVar 0 ^ k ∈ Ideal.span ({F1, F2} : Set S)) → False) :
    ¬ OMA.S_mo_220689.HasAffineCover Y 2 := by
  rintro ⟨r, hr, V, hVaff, hVcov⟩
  -- Lift each V i : Y.Opens to V' i : Yaff.Opens via Y_open.ι
  let V' : Fin r → Yaff.Opens := fun i => ((V i).ι ≫ Y_open.ι).opensRange
  have hV'_aff : ∀ i : Fin r, IsAffineOpen (V' i) := by
    intro i
    haveI : IsOpenImmersion ((V i).ι ≫ Y_open.ι) := IsOpenImmersion.comp (V i).ι Y_open.ι
    haveI : IsAffine (V i).toScheme := hVaff i
    exact isAffineOpen_opensRange ((V i).ι ≫ Y_open.ι)
  let W : Fin r → (Spec (.of T)).Opens := fun i => pTot ⁻¹ᵁ V' i
  have hW_aff : ∀ i : Fin r, IsAffineOpen (W i) := fun i =>
    IsAffineHom.isAffine_preimage (V' i) (hV'_aff i)
  have hW_sup : ⨆ i : Fin r, W i =
      specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
    rw [← pTot_preimage_Y]
    ext Q
    change Q ∈ ((⨆ i, W i : (Spec (.of T)).Opens) : Set (Spec (.of T))) ↔ pTot Q ∈ Y_open
    rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with ⟨z, hz⟩
      rw [← hz]; exact ((V i).ι z).2
    · intro hY
      rcases hVcov ⟨pTot Q, hY⟩ with ⟨i, hi⟩
      refine ⟨i, ⟨⟨⟨pTot Q, hY⟩, hi⟩, rfl⟩⟩
  have hxy_ne_bot : specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) ≠ ⊥ := by
    intro h0
    let Q0 : PrimeSpectrum T := ⟨⊥, Ideal.isPrime_bot⟩
    have hx_ne : algebraMap S T (xVar 0) ≠ 0 := by
      intro hx0
      have h1 : xVar 0 = 0 := algebraMap_S_T_inj (hx0.trans (map_zero _).symm)
      exact xVar0_prime.ne_zero h1
    have hmem : Q0 ∈ specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) :=
      Or.inl hx_ne
    rw [h0] at hmem
    exact hmem
  have hr_pos : 0 < r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h0
    subst hr0
    apply hxy_ne_bot
    rw [← hW_sup]
    ext Q; simp
  have hr_cases : r = 1 ∨ r = 2 := by omega
  -- Reduce to W1, W2 affine opens covering D(x0) ⊔ D(y0)
  rcases hr_cases with rfl | rfl
  · have hW0 : W 0 = specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
      rw [← hW_sup]; ext Q
      change Q ∈ W 0 ↔ Q ∈ ((⨆ i : Fin 1, W i : (Spec (.of T)).Opens) : Set (Spec (.of T)))
      rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by fin_cases i; exact hi⟩
    have hW0_ne : W 0 ≠ ⊥ := hW0 ▸ hxy_ne_bot
    rcases invariant_affine_open_eq_bihom hUFD_T hLprime (V' 0) (hW_aff 0) hW0_ne with
      ⟨d, F, _, hF_ne, hL_ndvd, hWF⟩
    exact not_single_principal hLprime F hF_ne hL_ndvd (hWF.symm.trans hW0)
  · have hW01 : W 0 ⊔ W 1 = specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
      rw [← hW_sup]; ext Q
      change Q ∈ W 0 ∨ Q ∈ W 1 ↔ Q ∈ ((⨆ i : Fin 2, W i : (Spec (.of T)).Opens) : Set (Spec (.of T)))
      rw [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion]
      constructor
      · rintro (h0 | h1); exact ⟨0, h0⟩; exact ⟨1, h1⟩
      · rintro ⟨i, hi⟩; fin_cases i; exact Or.inl hi; exact Or.inr hi
    by_cases h0bot : W 0 = ⊥
    · have hW1 : W 1 = specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
        simpa [h0bot] using hW01
      have hW1_ne : pTot ⁻¹ᵁ V' 1 ≠ ⊥ := show W 1 ≠ ⊥ from hW1 ▸ hxy_ne_bot
      rcases invariant_affine_open_eq_bihom hUFD_T hLprime (V' 1) (hW_aff 1) hW1_ne with
        ⟨d, F, _, hF_ne, hL_ndvd, hWF⟩
      exact not_single_principal hLprime F hF_ne hL_ndvd (hWF.symm.trans hW1)
    by_cases h1bot : W 1 = ⊥
    · have hW0 : W 0 = specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
        simpa [h1bot] using hW01
      have hW0_ne : pTot ⁻¹ᵁ V' 0 ≠ ⊥ := show W 0 ≠ ⊥ from hW0 ▸ hxy_ne_bot
      rcases invariant_affine_open_eq_bihom hUFD_T hLprime (V' 0) (hW_aff 0) hW0_ne with
        ⟨d, F, _, hF_ne, hL_ndvd, hWF⟩
      exact not_single_principal hLprime F hF_ne hL_ndvd (hWF.symm.trans hW0)
    rcases invariant_affine_open_eq_bihom hUFD_T hLprime (V' 0) (hW_aff 0) h0bot with
      ⟨d1, F1, hF1_bh, hF1_ne, hL_ndvd_F1, hWF1⟩
    rcases invariant_affine_open_eq_bihom hUFD_T hLprime (V' 1) (hW_aff 1) h1bot with
      ⟨d2, F2, hF2_bh, hF2_ne, hL_ndvd_F2, hWF2⟩
    have hD_eq : specBasicOpen (algebraMap S T F1) ⊔ specBasicOpen (algebraMap S T F2) =
        specBasicOpen (algebraMap S T (xVar 0)) ⊔ specBasicOpen (algebraMap S T (yVar 0)) := by
      rw [← hWF1, ← hWF2, hW01]
    -- Verify F1, F2 ∈ Ideal.span {xVar 0, yVar 0}
    let Ixy : Ideal S := Ideal.span ({xVar 0, yVar 0} : Set S)
    rcases Ixy_prime_and_Lpoly_not_mem with ⟨hIxy_pr, hL_not_Ixy⟩
    have hdisj : Disjoint (Submonoid.powers Lpoly : Set S) (Ixy : Set S) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem; exact hL_not_Ixy (hIxy_pr.mem_of_pow_mem n hmem)
    have hP_pr : (Ideal.map (algebraMap S T) Ixy).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Lpoly) T Ixy hIxy_pr hdisj
    let P : PrimeSpectrum T := ⟨Ideal.map (algebraMap S T) Ixy, hP_pr⟩
    have hP_not : P ∉ specBasicOpen (algebraMap S T F1) ⊔ specBasicOpen (algebraMap S T F2) := by
      rw [hD_eq]
      rintro (hx | hy)
      · exact hx (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))
      · exact hy (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hF1_Ixy : F1 ∈ Ixy := by
      have h1 : algebraMap S T F1 ∈ P.asIdeal := by by_contra h; exact hP_not (Or.inl h)
      have h2 : F1 ∈ (Ideal.map (algebraMap S T) Ixy).under S := h1
      rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T hIxy_pr hdisj] at h2
    have hF2_Ixy : F2 ∈ Ixy := by
      have h1 : algebraMap S T F2 ∈ P.asIdeal := by by_contra h; exact hP_not (Or.inr h)
      have h2 : F2 ∈ (Ideal.map (algebraMap S T) Ixy).under S := h1
      rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T hIxy_pr hdisj] at h2
    -- Verify coprimality: ∀ r s, r * F2 = s * F1 → F1 ∣ r
    have hno_common : ∀ p : S, Prime p → p ∣ F1 → ¬ p ∣ F2 := by
      intro p hp hp1 hp2
      have hp_ndvd_L : ¬ p ∣ Lpoly := by
        intro h
        have hassoc := hp.irreducible.associated_of_dvd hLprime.irreducible h
        exact hL_ndvd_F1 (hassoc.symm.dvd.trans hp1)
      have hdisj_p : Disjoint (Submonoid.powers Lpoly : Set S) (Ideal.span {p} : Set S) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hmem
        exact hp_ndvd_L (hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hmem))
      have hPp_pr : (Ideal.map (algebraMap S T) (Ideal.span {p})).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Lpoly) T _
          ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hdisj_p
      let Pp : PrimeSpectrum T := ⟨Ideal.map (algebraMap S T) (Ideal.span {p}), hPp_pr⟩
      have hPp_not : Pp ∉ specBasicOpen (algebraMap S T F1) ⊔ specBasicOpen (algebraMap S T F2) := by
        rintro (h1 | h2)
        · rcases hp1 with ⟨q, hq⟩
          exact h1 (by rw [hq, map_mul]; exact Pp.asIdeal.mul_mem_right _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
        · rcases hp2 with ⟨q, hq⟩
          exact h2 (by rw [hq, map_mul]; exact Pp.asIdeal.mul_mem_right _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
      rw [hD_eq] at hPp_not
      have hx : p ∣ xVar 0 := by
        have h1 : xVar 0 ∈ (Ideal.map (algebraMap S T) (Ideal.span {p})).under S := by by_contra h; exact hPp_not (Or.inl h)
        rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T
          ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hdisj_p] at h1
        exact Ideal.mem_span_singleton.mp h1
      have hy : p ∣ yVar 0 := by
        have h1 : yVar 0 ∈ (Ideal.map (algebraMap S T) (Ideal.span {p})).under S := by by_contra h; exact hPp_not (Or.inr h)
        rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers Lpoly) T
          ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hdisj_p] at h1
        exact Ideal.mem_span_singleton.mp h1
      have hassoc_x := hp.irreducible.associated_of_dvd xVar0_prime.irreducible hx
      exact not_xVar0_dvd_yVar0 (hassoc_x.symm.dvd.trans hy)
    have hcop : ∀ r s : S, r * F2 = s * F1 → F1 ∣ r := by
      have hprod := UniqueFactorizationMonoid.factors_prod hF1_ne
      have hgen : ∀ (m : Multiset S), (∀ p ∈ m, Prime p ∧ ¬ p ∣ F2) →
          ∀ r s : S, r * F2 = s * m.prod → m.prod ∣ r := by
        intro m
        induction m using Multiset.induction with
        | empty => intro _ r _ _; simp
        | cons p t ih =>
          intro hm r s hrs
          rw [Multiset.prod_cons] at hrs ⊢
          rcases hm p (Multiset.mem_cons_self p t) with ⟨hp, hpF2⟩
          have hp_dvd : p ∣ r * F2 := ⟨s * t.prod, by rw [hrs]; ring⟩
          have hp_r : p ∣ r := (hp.dvd_or_dvd hp_dvd).resolve_right hpF2
          rcases hp_r with ⟨r', hr'⟩
          have hrs' : r' * F2 = s * t.prod := by
            apply mul_left_cancel₀ hp.ne_zero
            calc p * (r' * F2) = r * F2 := by rw [hr']; ring
              _ = s * (p * t.prod) := hrs
              _ = p * (s * t.prod) := by ring
          have ht_r' : t.prod ∣ r' := ih (fun q hq => hm q (Multiset.mem_cons_of_mem hq)) r' s hrs'
          rcases ht_r' with ⟨u, hu⟩
          exact ⟨u, by rw [hr', hu]; ring⟩
      intro r s hrs
      have hprod_dvd1 : (UniqueFactorizationMonoid.factors F1).prod ∣ F1 := hprod.dvd
      have hprod_dvd2 : F1 ∣ (UniqueFactorizationMonoid.factors F1).prod := hprod.symm.dvd
      rcases hprod with ⟨u, hu⟩
      have hrs' : r * F2 = (s * (u : S)) * (UniqueFactorizationMonoid.factors F1).prod := by
        calc r * F2 = s * F1 := hrs
          _ = s * ((UniqueFactorizationMonoid.factors F1).prod * (u : S)) := by rw [hu]
          _ = (s * (u : S)) * (UniqueFactorizationMonoid.factors F1).prod := by ring
      have hdvd_prod := hgen (UniqueFactorizationMonoid.factors F1) (fun p hpf => by
        have hp_pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_factor p hpf)
        exact ⟨hp_pr, hno_common p hp_pr ((Multiset.dvd_prod hpf).trans hprod_dvd1)⟩) r (s * (u : S)) hrs'
      exact hprod_dvd2.trans hdvd_prod
    -- Verify radical containment: ∃ k, Lpoly^k * xVar 0^k ∈ (F1, F2) ∧ Lpoly^k * yVar 0^k ∈ (F1, F2)
    have hrad_mem : ∀ z : S, specBasicOpen (algebraMap S T z) ≤
        specBasicOpen (algebraMap S T F1) ⊔ specBasicOpen (algebraMap S T F2) →
        ∃ m k : ℕ, Lpoly ^ k * z ^ m ∈ Ideal.span ({F1, F2} : Set S) := by
      intro z hzle
      have hrad : algebraMap S T z ∈ (Ideal.span ({algebraMap S T F1, algebraMap S T F2} : Set T)).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        intro Q ⟨hQ_ge, hQ_pr⟩
        by_contra hzQ
        have hmem : (⟨Q, hQ_pr⟩ : PrimeSpectrum T) ∈ specBasicOpen (algebraMap S T z) := hzQ
        rcases hzle hmem with h1 | h2
        · exact h1 (hQ_ge (Ideal.subset_span (Set.mem_insert _ _)))
        · exact h2 (hQ_ge (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      rcases Ideal.mem_radical_iff.mp hrad with ⟨m, hm⟩
      rw [Ideal.mem_span_pair] at hm
      rcases hm with ⟨t1, t2, ht⟩
      obtain ⟨⟨a1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Lpoly) t1
      rcases s1 with ⟨s1v, ⟨k1, rfl⟩⟩
      obtain ⟨⟨a2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Lpoly) t2
      rcases s2 with ⟨s2v, ⟨k2, rfl⟩⟩
      dsimp only at ht
      refine ⟨m, k1 + k2, ?_⟩
      rw [Ideal.mem_span_pair]
      refine ⟨a1 * Lpoly ^ k2, a2 * Lpoly ^ k1, ?_⟩
      apply algebraMap_S_T_inj
      have h1 : algebraMap S T (Lpoly ^ k1) *
          IsLocalization.mk' T a1 (⟨Lpoly ^ k1, ⟨k1, rfl⟩⟩ : Submonoid.powers Lpoly) = algebraMap S T a1 :=
        IsLocalization.mk'_spec' T a1 (⟨Lpoly ^ k1, ⟨k1, rfl⟩⟩ : Submonoid.powers Lpoly)
      have h2 : algebraMap S T (Lpoly ^ k2) *
          IsLocalization.mk' T a2 (⟨Lpoly ^ k2, ⟨k2, rfl⟩⟩ : Submonoid.powers Lpoly) = algebraMap S T a2 :=
        IsLocalization.mk'_spec' T a2 (⟨Lpoly ^ k2, ⟨k2, rfl⟩⟩ : Submonoid.powers Lpoly)
      have hmul := congrArg (fun w => algebraMap S T (Lpoly ^ k1) * algebraMap S T (Lpoly ^ k2) * w) ht
      simp only [map_add, map_mul, map_pow, pow_add] at hmul ⊢
      calc algebraMap S T a1 * algebraMap S T Lpoly ^ k2 * algebraMap S T F1 +
            algebraMap S T a2 * algebraMap S T Lpoly ^ k1 * algebraMap S T F2
          = algebraMap S T Lpoly ^ k1 * algebraMap S T Lpoly ^ k2 *
              (IsLocalization.mk' T a1 (⟨Lpoly ^ k1, ⟨k1, rfl⟩⟩ : Submonoid.powers Lpoly) * algebraMap S T F1 +
               IsLocalization.mk' T a2 (⟨Lpoly ^ k2, ⟨k2, rfl⟩⟩ : Submonoid.powers Lpoly) * algebraMap S T F2) := by
              have h1' : algebraMap S T Lpoly ^ k1 *
                  IsLocalization.mk' T a1 (⟨Lpoly ^ k1, ⟨k1, rfl⟩⟩ : Submonoid.powers Lpoly) =
                  algebraMap S T a1 := by simpa [map_pow] using h1
              have h2' : algebraMap S T Lpoly ^ k2 *
                  IsLocalization.mk' T a2 (⟨Lpoly ^ k2, ⟨k2, rfl⟩⟩ : Submonoid.powers Lpoly) =
                  algebraMap S T a2 := by simpa [map_pow] using h2
              linear_combination -(algebraMap S T Lpoly ^ k2 * algebraMap S T F1) * h1' -
                (algebraMap S T Lpoly ^ k1 * algebraMap S T F2) * h2'
        _ = algebraMap S T Lpoly ^ k1 * algebraMap S T Lpoly ^ k2 * algebraMap S T z ^ m := by
              simpa [map_pow] using hmul
    rcases hrad_mem (xVar 0) (by rw [hD_eq]; exact le_sup_left) with ⟨mx, kx, hxm⟩
    rcases hrad_mem (yVar 0) (by rw [hD_eq]; exact le_sup_right) with ⟨my, ky, hym⟩
    let k : ℕ := max (max mx kx) (max my ky)
    have hk_x : Lpoly ^ k * xVar 0 ^ k ∈ Ideal.span ({F1, F2} : Set S) := by
      have heq : Lpoly ^ k * xVar 0 ^ k =
          (Lpoly ^ (k - kx) * xVar 0 ^ (k - mx)) * (Lpoly ^ kx * xVar 0 ^ mx) := by
        calc Lpoly ^ k * xVar 0 ^ k
            = Lpoly ^ (k - kx + kx) * xVar 0 ^ (k - mx + mx) := by
                rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
          _ = (Lpoly ^ (k - kx) * xVar 0 ^ (k - mx)) * (Lpoly ^ kx * xVar 0 ^ mx) := by
                rw [pow_add, pow_add]; ring
      rw [heq]; exact (Ideal.span _).mul_mem_left _ hxm
    have hk_y : Lpoly ^ k * yVar 0 ^ k ∈ Ideal.span ({F1, F2} : Set S) := by
      have heq : Lpoly ^ k * yVar 0 ^ k =
          (Lpoly ^ (k - ky) * yVar 0 ^ (k - my)) * (Lpoly ^ ky * yVar 0 ^ my) := by
        calc Lpoly ^ k * yVar 0 ^ k
            = Lpoly ^ (k - ky + ky) * yVar 0 ^ (k - my + my) := by
                rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
          _ = (Lpoly ^ (k - ky) * yVar 0 ^ (k - my)) * (Lpoly ^ ky * yVar 0 ^ my) := by
                rw [pow_add, pow_add]; ring
      rw [heq]; exact (Ideal.span _).mul_mem_left _ hym
    exact hcore d1 d2 F1 F2 hF1_bh hF2_bh hF1_ne hL_ndvd_F1 hcop hF1_Ixy hF2_Ixy ⟨k, hk_x, hk_y⟩


end Geom

lemma ufd_T : UniqueFactorizationMonoid Geom.T :=
  (UniqueFactorizationMonoid.iff_localizationAway_of_prime Alg.prime_Lpoly).mp inferInstance

end OMA.P_mo_220689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220689.main) := by
  intro hmain
  exact OMA.P_mo_220689.Geom.not_hasAffineCover_Y
    OMA.P_mo_220689.Alg.prime_Lpoly
    OMA.P_mo_220689.ufd_T
    (fun _ _ _ _ => OMA.P_mo_220689.Alg.core_alg_contradiction)
    (hmain 2 OMA.P_mo_220689.Geom.Q OMA.P_mo_220689.Geom.pQ
      OMA.P_mo_220689.Geom.isReduced_Q
      OMA.P_mo_220689.Geom.quasiProjective_pQ
      OMA.P_mo_220689.Geom.G
      OMA.P_mo_220689.Geom.ρQ
      OMA.P_mo_220689.Geom.ρQ_over_Base
      OMA.P_mo_220689.Geom.hasAffineCover_Q
      OMA.P_mo_220689.Geom.Y OMA.P_mo_220689.Geom.qY OMA.P_mo_220689.Geom.πQ
      OMA.P_mo_220689.Geom.isQuotientOver_πQ)
