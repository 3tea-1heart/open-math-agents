import OMAStatements.S_mo_448220_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_448220_c2

section ExactOddWrap
open Finset
namespace OMA.P_mo_448220_c2.ExactOdd

section RingShift

variable {k : Type} [Field k] {q : ℕ}

abbrev RAlg (k : Type) (q : ℕ) [Field k] := AddMonoidAlgebra k (ZMod q)

noncomputable def rShift (k : Type) [Field k] {q : ℕ} (r : ZMod q) : RAlg k q :=
  AddMonoidAlgebra.single (-r) (1 : k)

lemma rShift_zero : rShift k (q := q) 0 = 1 := by
  simp [rShift, AddMonoidAlgebra.one_def]

lemma rShift_add (r₁ r₂ : ZMod q) :
    rShift k r₁ * rShift k r₂ = rShift k (r₁ + r₂) := by
  simp [rShift, AddMonoidAlgebra.single_mul_single, neg_add_rev, add_comm]

lemma rShift_mul_coeff (r : ZMod q) (x : RAlg k q) (v : ZMod q) :
    (rShift k r * x).coeff v = x.coeff (v + r) := by
  dsimp [rShift]
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := v + r)]
  · simp
  · intro a _
    constructor <;> intro h <;> linear_combination h

noncomputable def rT (k : Type) [Field k] (q : ℕ) : RAlg k q :=
  rShift k (1 : ZMod q)

lemma rT_pow (j : ℕ) : (rT k q) ^ j = rShift k (j : ZMod q) := by
  induction j with
  | zero => simp [rShift_zero]
  | succ j ih =>
    rw [pow_succ, ih, rT, rShift_add]
    push_cast
    rfl

lemma rT_pow_q [NeZero q] : (rT k q) ^ q = 1 := by
  rw [rT_pow, ZMod.natCast_self, rShift_zero]

noncomputable def rN (k : Type) [Field k] (q : ℕ) [NeZero q] : RAlg k q :=
  ∑ u : ZMod q, AddMonoidAlgebra.single u (1 : k)

lemma rN_coeff [NeZero q] (v : ZMod q) : (rN k q).coeff v = 1 := by
  rw [rN]
  change (AddMonoidAlgebra.coeffAddEquiv (∑ u : ZMod q, AddMonoidAlgebra.single u (1 : k))) v = 1
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
  · simp [AddMonoidAlgebra.coeffAddEquiv]
  · intro u _ huv
    change (AddMonoidAlgebra.single u (1 : k)).coeff v = 0
    simp [Finsupp.single_eq_of_ne huv.symm]
  · intro hv; exact absurd (Finset.mem_univ v) hv

lemma rN_eq_sum_pow [NeZero q] : rN k q = ∑ j ∈ range q, (rT k q) ^ j := by
  dsimp [rN]
  symm
  refine Finset.sum_bij (fun j _ => -(j : ZMod q)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    have h' : (j₁ : ZMod q) = (j₂ : ZMod q) := neg_inj.mp h
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
    exact hv
  · intro u _
    refine ⟨(-u).val, Finset.mem_range.mpr (ZMod.val_lt (-u)), ?_⟩
    rw [ZMod.natCast_zmod_val, neg_neg]
  · intro j _
    rw [rT_pow, rShift]

lemma rN_mul_coeff [NeZero q] (x : RAlg k q) (v : ZMod q) :
    (rN k q * x).coeff v = ∑ u : ZMod q, x.coeff u := by
  rw [rN, Finset.sum_mul]
  change (AddMonoidAlgebra.coeffAddEquiv (∑ u : ZMod q, AddMonoidAlgebra.single u (1 : k) * x)) v = _
  rw [map_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ u : ZMod q,
      (AddMonoidAlgebra.coeffAddEquiv (AddMonoidAlgebra.single u (1 : k) * x)) v = x.coeff (v - u) := by
    intro u
    have := rShift_mul_coeff (-u) x v
    simpa [rShift, sub_eq_add_neg] using this
  simp_rw [h1]
  refine Fintype.sum_equiv (Equiv.subLeft v) _ _ (fun u => rfl)

lemma rU_m_sub_one {m : ℕ} [NeZero q] (hmq : 2 ^ m = q + 1) :
    (∑ j ∈ range (2 ^ m), (rT k q) ^ j) - 1 = rN k q := by
  rw [hmq, Finset.sum_range_succ, rT_pow_q, add_sub_cancel_right, rN_eq_sum_pow]

noncomputable def rH0 [NeZero q] (x : RAlg k q) : RAlg k q :=
  AddMonoidAlgebra.coeffEquiv.symm <| Finsupp.equivFunOnFinite.symm fun v : ZMod q =>
    ∑ j ∈ range v.val, x.coeff (j : ZMod q)

lemma rH0_coeff [NeZero q] (x : RAlg k q) (v : ZMod q) :
    (rH0 x).coeff v = ∑ j ∈ range v.val, x.coeff (j : ZMod q) := by
  dsimp [rH0]
  change (AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.coeffEquiv.symm _)) v = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma rH0_zero [NeZero q] : rH0 (0 : RAlg k q) = 0 := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v; simp [rH0_coeff]

lemma rH0_add [NeZero q] (x y : RAlg k q) : rH0 (x + y) = rH0 x + rH0 y := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v
  change (rH0 (x + y)).coeff v = (rH0 x).coeff v + (rH0 y).coeff v
  simp [rH0_coeff, Finset.sum_add_distrib]

lemma rH0_smul [NeZero q] (c : k) (x : RAlg k q) : rH0 (c • x) = c • rH0 x := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v
  change (rH0 (c • x)).coeff v = c * (rH0 x).coeff v
  simp [rH0_coeff, Finset.mul_sum]

lemma coeff_sub_eq (x y : RAlg k q) (v : ZMod q) :
    (x - y).coeff v = x.coeff v - y.coeff v := by
  change (AddMonoidAlgebra.coeffAddEquiv (x - y)) v = _
  rw [map_sub, Finsupp.sub_apply]
  rfl

lemma rH0_mul_T_sub_one [NeZero q] (x : RAlg k q) :
    rH0 ((rT k q - 1) * x) = x - (x.coeff 0) • rN k q := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v
  change (rH0 ((rT k q - 1) * x)).coeff v = x.coeff v - x.coeff 0 * (rN k q).coeff v
  rw [rH0_coeff, rN_coeff, mul_one]
  have hterm : ∀ j : ℕ, ((rT k q - 1) * x).coeff (j : ZMod q) =
      x.coeff ((j + 1 : ℕ) : ZMod q) - x.coeff (j : ZMod q) := by
    intro j
    rw [sub_mul, one_mul, coeff_sub_eq, rT, rShift_mul_coeff]
    push_cast; rfl
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun j => x.coeff (j : ZMod q)) v.val, ZMod.natCast_zmod_val, Nat.cast_zero]

lemma T_sub_one_mul_rH0 [NeZero q] (x : RAlg k q) :
    (rT k q - 1) * rH0 x =
      x - (∑ u : ZMod q, x.coeff u) • AddMonoidAlgebra.single (-1 : ZMod q) (1 : k) := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v
  change ((rT k q - 1) * rH0 x).coeff v =
    x.coeff v - (∑ u : ZMod q, x.coeff u) * (AddMonoidAlgebra.single (-1 : ZMod q) (1 : k)).coeff v
  rw [sub_mul, one_mul, coeff_sub_eq, rT, rShift_mul_coeff, rH0_coeff, rH0_coeff]
  have hvlt : v.val < q := ZMod.val_lt v
  by_cases hlast : v.val + 1 < q
  · have hval : (v + 1).val = v.val + 1 := by
      have h1 : (v + 1 : ZMod q) = ((v.val + 1 : ℕ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlast]
    have hne : v ≠ -1 := by
      intro heq
      have h0 : v + 1 = 0 := by rw [heq, neg_add_cancel]
      have := congrArg ZMod.val h0
      rw [hval, ZMod.val_zero] at this
      omega
    rw [hval, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]
    have hs : (AddMonoidAlgebra.single (-1 : ZMod q) (1 : k)).coeff v = 0 := by
      simp [Finsupp.single_eq_of_ne hne]
    rw [hs, mul_zero, sub_zero]
  · have hvq : v.val + 1 = q := by omega
    have h0 : v + 1 = 0 := by
      have h1 : (v + 1 : ZMod q) = ((v.val + 1 : ℕ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, hvq, ZMod.natCast_self]
    have heq : v = -1 := eq_neg_of_add_eq_zero_left h0
    have hs : (AddMonoidAlgebra.single (-1 : ZMod q) (1 : k)).coeff v = 1 := by
      rw [heq]; simp
    rw [h0, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_sub, hs, mul_one]
    have hsum : ∑ u : ZMod q, x.coeff u = (∑ j ∈ range v.val, x.coeff (j : ZMod q)) + x.coeff v := by
      have hbij : ∑ u : ZMod q, x.coeff u = ∑ j ∈ range q, x.coeff (j : ZMod q) := by
        symm
        refine Finset.sum_bij (fun j _ => (j : ZMod q)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at this
        · intro u _; exact ⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u), ZMod.natCast_zmod_val u⟩
        · intro j _; rfl
      rw [hbij, show range q = range (v.val + 1) from congrArg range hvq.symm,
        Finset.sum_range_succ, ZMod.natCast_zmod_val]
    rw [hsum]; ring

lemma rN_mul_single_neg_one [NeZero q] (c : k) :
    rN k q * (c • AddMonoidAlgebra.single (-1 : ZMod q) (1 : k)) = c • rN k q := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext v
  change (rN k q * (c • AddMonoidAlgebra.single (-1 : ZMod q) (1 : k))).coeff v =
    c * (rN k q).coeff v
  rw [rN_mul_coeff, rN_coeff, mul_one]
  rw [Finset.sum_eq_single (-1 : ZMod q)]
  · simp
  · intro u _ hu; simp [Finsupp.single_eq_of_ne hu]
  · intro h; exact absurd (Finset.mem_univ _) h

end RingShift

section KComplex

variable {k : Type} [Field k] {m q : ℕ} [NeZero m] [NeZero q]

abbrev PAlg (k : Type) (m q : ℕ) [Field k] := MvPolynomial (Fin m) (RAlg k q)
abbrev KSpace (k : Type) (m q : ℕ) [Field k] := (Fin m → Bool) → PAlg k m q

def extDeg (I : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if I i then 1 else 0

def extPrefix (I : Fin m → Bool) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if j < i ∧ I j = true then 1 else 0

lemma extPrefix_update_eq (I : Fin m → Bool) (i : Fin m) (b : Bool) :
    extPrefix (Function.update I i b) i = extPrefix I i := by
  dsimp [extPrefix]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j < i
  · rw [Function.update_of_ne (ne_of_lt hji)]
  · simp [hji]

lemma extPrefix_update_of_lt (I : Fin m → Bool) {i j : Fin m} (hij : i < j) :
    (if I i = true then
      extPrefix (Function.update I i false) j + 1 = extPrefix I j
    else
      extPrefix (Function.update I i true) j = extPrefix I j + 1) := by
  split_ifs with hi
  · dsimp [extPrefix]
    have hsplit : ∀ f : Fin m → ℕ, ∑ l : Fin m, f l = f i + ∑ l ∈ univ.erase i, f l :=
      fun f => (Finset.add_sum_erase univ f (mem_univ i)).symm
    rw [hsplit, hsplit]
    have hrest : ∑ l ∈ univ.erase i, (if l < j ∧ Function.update I i false l = true then 1 else 0) =
        ∑ l ∈ univ.erase i, (if l < j ∧ I l = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hrest, Function.update_self]
    simp [hij, hi]
    omega
  · dsimp [extPrefix]
    have hsplit : ∀ f : Fin m → ℕ, ∑ l : Fin m, f l = f i + ∑ l ∈ univ.erase i, f l :=
      fun f => (Finset.add_sum_erase univ f (mem_univ i)).symm
    rw [hsplit, hsplit]
    have hrest : ∑ l ∈ univ.erase i, (if l < j ∧ Function.update I i true l = true then 1 else 0) =
        ∑ l ∈ univ.erase i, (if l < j ∧ I l = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hrest, Function.update_self]
    simp [hij, hi]
    omega

def KHomog (n : ℕ) (x : KSpace k m q) : Prop :=
  ∀ I : Fin m → Bool, ∀ c ∈ (x I).support, 2 * c.degree + extDeg I = n

noncomputable def kSingle (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q) : KSpace k m q :=
  fun J => if J = I then MvPolynomial.monomial c r else 0

lemma kSingle_zero (I : Fin m → Bool) (c : Fin m →₀ ℕ) :
    kSingle (k := k) (m := m) (q := q) I c 0 = 0 := by
  funext J; simp [kSingle]

lemma kSingle_add (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r₁ r₂ : RAlg k q) :
    kSingle (k := k) (m := m) (q := q) I c (r₁ + r₂) = kSingle I c r₁ + kSingle I c r₂ := by
  funext J; dsimp [kSingle]; split_ifs <;> simp [map_add]

lemma kSpace_eq_sum (x : KSpace k m q) :
    x = ∑ I : Fin m → Bool, (AddMonoidAlgebra.coeffEquiv (x I)).sum fun c r => kSingle I c r := by
  funext J
  rw [Finset.sum_apply, Finset.sum_eq_single J]
  · simp only [Finsupp.sum, Finset.sum_apply, kSingle, ↓reduceIte]
    exact MvPolynomial.as_sum (x J)
  · intro I _ hIJ
    simp only [Finsupp.sum, Finset.sum_apply, kSingle, if_neg hIJ.symm, Finset.sum_const_zero]
  · intro h; exact absurd (mem_univ J) h

noncomputable def dK (x : KSpace k m q) : KSpace k m q := fun J =>
  (if J 0 = true then
    MvPolynomial.C (rT k q - 1) * x (Function.update J 0 false)
  else
    MvPolynomial.C (rN k q) * MvPolynomial.X 0 * x (Function.update J 0 true)) +
  ∑ i : Fin m,
    if 0 < i.val ∧ J i = false then
      (-1 : PAlg k m q) ^ extPrefix J i * MvPolynomial.X i * x (Function.update J i true)
    else 0

lemma dK_zero : dK (0 : KSpace k m q) = 0 := by
  funext J; simp [dK]

lemma dK_add (x y : KSpace k m q) : dK (x + y) = dK x + dK y := by
  funext J
  dsimp [dK]
  have hsum : ∑ i : Fin m,
      (if 0 < i.val ∧ J i = false then
        (-1 : PAlg k m q) ^ extPrefix J i * MvPolynomial.X i * (x (Function.update J i true) + y (Function.update J i true))
      else 0) =
      (∑ i : Fin m, if 0 < i.val ∧ J i = false then
        (-1 : PAlg k m q) ^ extPrefix J i * MvPolynomial.X i * x (Function.update J i true) else 0) +
      (∑ i : Fin m, if 0 < i.val ∧ J i = false then
        (-1 : PAlg k m q) ^ extPrefix J i * MvPolynomial.X i * y (Function.update J i true) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hsum]
  split_ifs <;> ring

lemma dK_neg (x : KSpace k m q) : dK (-x) = -dK x := by
  have h := dK_add x (-x)
  rw [add_neg_cancel, dK_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma dK_zsmul (z : ℤ) (x : KSpace k m q) : dK (z • x) = z • dK x := by
  let f : KSpace k m q →+ KSpace k m q := ⟨⟨dK, dK_zero⟩, dK_add⟩
  exact map_zsmul f z x

lemma dK_kSingle (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q) :
    dK (kSingle I c r) =
      (if I 0 = false then
        kSingle (Function.update I 0 true) c ((rT k q - 1) * r)
      else
        kSingle (Function.update I 0 false) (c + Finsupp.single 0 1) (rN k q * r)) +
      ∑ i : Fin m,
        if 0 < i.val ∧ I i = true then
          ((-1 : ℤ) ^ extPrefix I i) •
            kSingle (Function.update I i false) (c + Finsupp.single i 1) r
        else 0 := by
  funext J
  simp only [dK, Pi.add_apply, Finset.sum_apply, kSingle, apply_ite (fun f : KSpace k m q => f J),
    Pi.zero_apply, Pi.smul_apply]
  congr 1
  · by_cases hI0 : I 0 = false
    · rw [if_pos hI0]
      by_cases hJ0 : J 0 = true
      · rw [if_pos hJ0]
        by_cases hJI : J = Function.update I 0 true
        · rw [if_pos hJI]
          have hupd : Function.update J 0 false = I := by
            ext l; by_cases hl : l = 0
            · subst hl; simp [hI0]
            · rw [Function.update_of_ne hl, hJI, Function.update_of_ne hl]
          rw [if_pos hupd, MvPolynomial.C_mul_monomial]
        · rw [if_neg hJI]
          have hne : Function.update J 0 false ≠ I := by
            intro heq
            apply hJI
            ext l; by_cases hl : l = 0
            · subst hl; simp [hJ0]
            · rw [Function.update_of_ne hl, ← heq, Function.update_of_ne hl]
          rw [if_neg hne, mul_zero]
      · rw [if_neg hJ0]
        have hJne : J ≠ Function.update I 0 true := by
          intro h; apply hJ0; rw [h, Function.update_self]
        rw [if_neg hJne]
        have hne : Function.update J 0 true ≠ I := by
          intro h
          have := congrFun h 0
          simp [hI0] at this
        rw [if_neg hne, mul_zero]
    · have hI0' : I 0 = true := Bool.eq_true_of_not_eq_false hI0
      rw [if_neg hI0]
      by_cases hJ0 : J 0 = true
      · rw [if_pos hJ0]
        have hJne : J ≠ Function.update I 0 false := by
          intro h
          have := congrFun h 0
          simp [hJ0] at this
        rw [if_neg hJne]
        have hne : Function.update J 0 false ≠ I := by
          intro h
          have := congrFun h 0
          simp [hI0'] at this
        rw [if_neg hne, mul_zero]
      · have hJ0' : J 0 = false := Bool.eq_false_of_not_eq_true hJ0
        rw [if_neg hJ0]
        by_cases hJI : J = Function.update I 0 false
        · rw [if_pos hJI]
          have hupd : Function.update J 0 true = I := by
            ext l; by_cases hl : l = 0
            · subst hl; simp [hI0']
            · rw [Function.update_of_ne hl, hJI, Function.update_of_ne hl]
          rw [if_pos hupd, mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul,
            MvPolynomial.C_mul_monomial, one_mul, add_comm (Finsupp.single 0 1) c]
        · rw [if_neg hJI]
          have hne : Function.update J 0 true ≠ I := by
            intro heq
            apply hJI
            ext l; by_cases hl : l = 0
            · subst hl; simp [hJ0']
            · rw [Function.update_of_ne hl, ← heq, Function.update_of_ne hl]
          rw [if_neg hne, mul_zero]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < i.val
    · by_cases hJi : J i = false
      · by_cases hIi : I i = true
        · by_cases hJI : J = Function.update I i false
          · subst hJI
            have hupd : Function.update (Function.update I i false) i true = I := by
              ext l; by_cases hl : l = i
              · subst hl; simp [hIi]
              · simp [Function.update_of_ne hl]
            simp only [hi, hIi, hupd, Function.update_self, and_self, ↓reduceIte, extPrefix_update_eq]
            rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
              add_comm (Finsupp.single i 1) c]
            change _ = ((-1 : ℤ) ^ extPrefix I i) • MvPolynomial.monomial (c + Finsupp.single i 1) r
            rw [zsmul_eq_mul]
            simp
          · have hne : Function.update J i true ≠ I := by
              intro heq; apply hJI
              ext l; by_cases hl : l = i
              · subst hl; simp [hJi]
              · rw [Function.update_of_ne hl, ← heq, Function.update_of_ne hl]
            simp [hi, hJi, hIi, hJI, hne]
        · have hne : Function.update J i true ≠ I := by
            intro h; apply hIi; rw [← h, Function.update_self]
          simp [hi, hJi, hIi, hne]
      · have hJne : J ≠ Function.update I i false := by
          intro h; apply hJi; rw [h, Function.update_self]
        simp [hi, hJi, hJne]
    · simp [hi]

def activeTail (c : Fin m →₀ ℕ) (I : Fin m → Bool) : WithBot (Fin m) :=
  (Finset.univ.filter fun i : Fin m => 0 < i.val ∧ (0 < c i ∨ I i = true)).max

lemma activeTail_eq_some_iff (c : Fin m →₀ ℕ) (I : Fin m → Bool) (j : Fin m) :
    activeTail c I = (j : WithBot (Fin m)) ↔
      (0 < j.val ∧ (0 < c j ∨ I j = true)) ∧
      (∀ i : Fin m, j < i → c i = 0 ∧ I i = false) := by
  let s := Finset.univ.filter fun i : Fin m => 0 < i.val ∧ (0 < c i ∨ I i = true)
  change s.max = ↑j ↔ _
  constructor
  · intro h
    have hj_mem : j ∈ s := Finset.mem_of_max h
    have hj := (Finset.mem_filter.mp hj_mem).2
    refine ⟨hj, fun i hji => ?_⟩
    have hnot : i ∉ s := by
      intro hi
      have hle : (i : WithBot (Fin m)) ≤ (j : WithBot (Fin m)) := h ▸ Finset.le_max hi
      exact not_le_of_gt hji (WithBot.coe_le_coe.mp hle)
    have hi0 : 0 < i.val := lt_trans hj.1 hji
    constructor
    · by_contra hci
      exact hnot (Finset.mem_filter.mpr ⟨mem_univ i, hi0, Or.inl (Nat.pos_of_ne_zero hci)⟩)
    · cases hIi : I i
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨mem_univ i, hi0, Or.inr hIi⟩) hnot
  · rintro ⟨hj, hall⟩
    apply le_antisymm
    · rw [Finset.max_le_iff]
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [WithBot.coe_le_coe]
      by_contra hlt
      have hji : j < i := lt_of_not_ge hlt
      have ⟨hc0, hIf⟩ := hall i hji
      rcases hi'.2 with hcp | hIt
      · omega
      · rw [hIf] at hIt; cases hIt
    · exact Finset.le_max (Finset.mem_filter.mpr ⟨mem_univ j, hj⟩)

lemma activeTail_eq_none_iff (c : Fin m →₀ ℕ) (I : Fin m → Bool) :
    activeTail c I = ⊥ ↔ ∀ i : Fin m, 0 < i.val → c i = 0 ∧ I i = false := by
  dsimp [activeTail]
  rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi
    have hnot := h (mem_univ i)
    constructor
    · by_contra hci
      exact hnot ⟨hi, Or.inl (Nat.pos_of_ne_zero hci)⟩
    · cases hIi : I i
      · rfl
      · exact absurd ⟨hi, Or.inr hIi⟩ hnot
  · intro h i _ hi
    have ⟨hc0, hIf⟩ := h i hi.1
    rcases hi.2 with hcp | hIt
    · omega
    · rw [hIf] at hIt; cases hIt

noncomputable def rEval0Single (r : RAlg k q) : RAlg k q :=
  (r.coeff 0) • AddMonoidAlgebra.single (-1 : ZMod q) (1 : k)

lemma rEval0Single_zero : rEval0Single (k := k) (q := q) 0 = 0 := by
  simp [rEval0Single]

lemma rEval0Single_add (r₁ r₂ : RAlg k q) :
    rEval0Single (r₁ + r₂) = rEval0Single r₁ + rEval0Single r₂ := by
  simp [rEval0Single, add_smul]

noncomputable def hKMono (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q) : KSpace k m q :=
  match activeTail c I with
  | (j : Fin m) =>
      if I j = true then 0
      else
        ((-1 : ℤ) ^ extPrefix I j) • kSingle (Function.update I j true) (c - Finsupp.single j 1) r
  | ⊥ =>
      if I 0 = true then
        kSingle (Function.update I 0 false) c (rH0 r)
      else if 0 < c 0 then
        kSingle (Function.update I 0 true) (c - Finsupp.single 0 1) (rEval0Single r)
      else 0

lemma hKMono_zero (I : Fin m → Bool) (c : Fin m →₀ ℕ) :
    hKMono (k := k) (m := m) (q := q) I c 0 = 0 := by
  dsimp [hKMono]
  cases activeTail c I with
  | bot => simp [rH0_zero, rEval0Single_zero, kSingle_zero]
  | coe j => split_ifs <;> simp [kSingle_zero]

lemma hKMono_add (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r₁ r₂ : RAlg k q) :
    hKMono (k := k) (m := m) (q := q) I c (r₁ + r₂) = hKMono I c r₁ + hKMono I c r₂ := by
  dsimp [hKMono]
  cases activeTail c I with
  | bot =>
    split_ifs <;> simp [rH0_add, rEval0Single_add, kSingle_add]
  | coe j =>
    dsimp only
    split_ifs <;> simp [kSingle_add, smul_add]

noncomputable def hK (x : KSpace k m q) : KSpace k m q :=
  ∑ I : Fin m → Bool, (AddMonoidAlgebra.coeffEquiv (x I)).sum fun c r => hKMono I c r

lemma hK_zero : hK (0 : KSpace k m q) = 0 := by
  dsimp [hK]
  apply Finset.sum_eq_zero
  intro I _
  change (AddMonoidAlgebra.coeffAddEquiv (0 : PAlg k m q)).sum _ = 0
  rw [map_zero, Finsupp.sum_zero_index]

lemma hK_add (x y : KSpace k m q) : hK (x + y) = hK x + hK y := by
  dsimp [hK]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  change (AddMonoidAlgebra.coeffAddEquiv (x I + y I)).sum _ = _
  rw [map_add]
  exact Finsupp.sum_add_index' (fun c => hKMono_zero I c) (fun c r₁ r₂ => hKMono_add I c r₁ r₂)

lemma hK_zsmul (z : ℤ) (x : KSpace k m q) : hK (z • x) = z • hK x := by
  let f : KSpace k m q →+ KSpace k m q := ⟨⟨hK, hK_zero⟩, hK_add⟩
  exact map_zsmul f z x

lemma hK_kSingle (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q) :
    hK (kSingle I c r) = hKMono I c r := by
  dsimp [hK]
  rw [Finset.sum_eq_single I]
  · simp only [kSingle, ↓reduceIte]
    have hce : AddMonoidAlgebra.coeffEquiv (MvPolynomial.monomial c r) = Finsupp.single c r := by
      refine Finsupp.ext fun d => ?_
      change MvPolynomial.coeff d (MvPolynomial.monomial c r) = Finsupp.single c r d
      rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    rw [hce]
    exact Finsupp.sum_single_index (hKMono_zero I c)
  · intro J _ hJI
    simp only [kSingle, if_neg hJI]
    change (AddMonoidAlgebra.coeffAddEquiv (0 : PAlg k m q)).sum _ = 0
    rw [map_zero, Finsupp.sum_zero_index]
  · intro h; exact absurd (mem_univ I) h

lemma zsmul_neg_one_pow_cancel {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ n) • ((-1 : ℤ) ^ n) • x = x := by
  rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_zsmul]

lemma zsmul_neg_one_pow_succ_cancel {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ n) • x + ((-1 : ℤ) ^ (n + 1)) • x = 0 := by
  rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

lemma dK_hK_add_hK_dK_kSingle (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q) :
    dK (hK (kSingle I c r)) + hK (dK (kSingle I c r)) =
      if c = 0 ∧ I = fun _ => false then
        kSingle I c (r - (r.coeff 0) • rN k q)
      else
        kSingle I c r := by
  rw [hK_kSingle, dK_kSingle, hK_add]
  cases hact : activeTail c I with
  | coe j =>
    have hj := (activeTail_eq_some_iff c I j).mp hact
    have hnot0 : ¬ (c = 0 ∧ I = fun _ => false) := by
      rintro ⟨hc0, hI0⟩
      rcases hj.1.2 with hcp | hIt
      · rw [hc0] at hcp; simp at hcp
      · rw [hI0] at hIt; cases hIt
    rw [if_neg hnot0]
    by_cases hIj : I j = true
    · -- Case 1: activeTail = (j : WithBot (Fin m)), I j = true
      have hh0 : hKMono I c r = 0 := by simp [hKMono, hact, hIj]
      rw [hh0, dK_zero, zero_add]
      have h0term : hK (if I 0 = false then
          kSingle (Function.update I 0 true) c ((rT k q - 1) * r)
        else
          kSingle (Function.update I 0 false) (c + Finsupp.single 0 1) (rN k q * r)) = 0 := by
        split_ifs with hI0
        · rw [hK_kSingle]
          have hact' : activeTail c (Function.update I 0 true) = (j : WithBot (Fin m)) := by
            rw [activeTail_eq_some_iff]
            refine ⟨⟨hj.1.1, Or.inr (by rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < j from hj.1.1))]; exact hIj)⟩,
              fun i hji => ?_⟩
            have hi := hj.2 i hji
            exact ⟨hi.1, by rw [Function.update_of_ne (Fin.ne_of_gt (lt_trans (show (0 : Fin m) < j from hj.1.1) hji))]; exact hi.2⟩
          simp [hKMono, hact', Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < j from hj.1.1)), hIj]
        · rw [hK_kSingle]
          have hact' : activeTail (c + Finsupp.single 0 1) (Function.update I 0 false) = (j : WithBot (Fin m)) := by
            rw [activeTail_eq_some_iff]
            refine ⟨⟨hj.1.1, Or.inr (by rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < j from hj.1.1))]; exact hIj)⟩,
              fun i hji => ?_⟩
            have hi := hj.2 i hji
            have hne : i ≠ 0 := Fin.ne_of_gt (lt_trans (show (0 : Fin m) < j from hj.1.1) hji)
            exact ⟨by simp [Finsupp.single_eq_of_ne hne, hi.1],
              by rw [Function.update_of_ne hne]; exact hi.2⟩
          simp [hKMono, hact', Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < j from hj.1.1)), hIj]
      rw [h0term, zero_add]
      have hsum : hK (∑ i : Fin m, if 0 < i.val ∧ I i = true then
          ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
          else 0) =
          ∑ i : Fin m, hK (if 0 < i.val ∧ I i = true then
          ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
          else 0) := by
        let f : KSpace k m q →+ KSpace k m q := ⟨⟨hK, hK_zero⟩, hK_add⟩
        exact map_sum f _ _
      rw [hsum, Finset.sum_eq_single j]
      · rw [if_pos ⟨hj.1.1, hIj⟩, hK_zsmul, hK_kSingle]
        have hact' : activeTail (c + Finsupp.single j 1) (Function.update I j false) = (j : WithBot (Fin m)) := by
          rw [activeTail_eq_some_iff]
          refine ⟨⟨hj.1.1, Or.inl (by simp)⟩, fun i hji => ?_⟩
          have hi := hj.2 i hji
          exact ⟨by simp [Finsupp.single_eq_of_ne (ne_of_gt hji), hi.1],
            by rw [Function.update_of_ne (ne_of_gt hji)]; exact hi.2⟩
        simp only [hKMono, hact', Function.update_self, Bool.false_eq_true, ↓reduceIte,
          extPrefix_update_eq]
        have hupd : Function.update (Function.update I j false) j true = I := by
          ext l; by_cases hl : l = j
          · subst hl; simp [hIj]
          · simp [Function.update_of_ne hl]
        have hcsub : c + Finsupp.single j 1 - Finsupp.single j 1 = c := add_tsub_cancel_right c _
        rw [hupd, hcsub, zsmul_neg_one_pow_cancel]
      · intro i _ hij
        split_ifs with hi
        · rw [hK_zsmul, hK_kSingle]
          have hilt : i < j := by
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exact hlt
            · exact absurd heq hij
            · have := (hj.2 i hgt).2; rw [this] at hi; cases hi.2
          have hact' : activeTail (c + Finsupp.single i 1) (Function.update I i false) = (j : WithBot (Fin m)) := by
            rw [activeTail_eq_some_iff]
            refine ⟨⟨hj.1.1, Or.inr (by rw [Function.update_of_ne (ne_of_gt hilt)]; exact hIj)⟩,
              fun l hjl => ?_⟩
            have hl := hj.2 l hjl
            exact ⟨by simp [Finsupp.single_eq_of_ne (ne_of_gt (lt_trans hilt hjl)), hl.1],
              by rw [Function.update_of_ne (ne_of_gt (lt_trans hilt hjl))]; exact hl.2⟩
          simp [hKMono, hact', Function.update_of_ne (ne_of_gt hilt), hIj]
        · exact hK_zero
      · intro h; exact absurd (mem_univ j) h
    · -- Case 2: activeTail = (j : WithBot (Fin m)), I j = false, so 0 < c j
      have hcj : 0 < c j := by
        rcases hj.1.2 with hcp | hIt
        · exact hcp
        · exact absurd hIt hIj
      have hIj' : I j = false := Bool.eq_false_of_not_eq_true hIj
      have hsub_add : c - Finsupp.single j 1 + Finsupp.single j 1 = c := by
        ext l; by_cases hl : l = j
        · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hl]
      have hh : hKMono I c r =
          ((-1 : ℤ) ^ extPrefix I j) •
            kSingle (Function.update I j true) (c - Finsupp.single j 1) r := by
        simp [hKMono, hact, hIj]
      rw [hh, dK_zsmul, dK_kSingle, smul_add]
      have hsum_hK : hK (∑ i : Fin m, if 0 < i.val ∧ I i = true then
          ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
          else 0) =
          ∑ i : Fin m, hK (if 0 < i.val ∧ I i = true then
          ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
          else 0) := by
        let f : KSpace k m q →+ KSpace k m q := ⟨⟨hK, hK_zero⟩, hK_add⟩
        exact map_sum f _ _
      rw [hsum_hK, Finset.smul_sum]
      -- Match 0-term cancellation
      have hcancel0 :
          ((-1 : ℤ) ^ extPrefix I j) •
            (if Function.update I j true 0 = false then
              kSingle (Function.update (Function.update I j true) 0 true) (c - Finsupp.single j 1) ((rT k q - 1) * r)
            else
              kSingle (Function.update (Function.update I j true) 0 false) (c - Finsupp.single j 1 + Finsupp.single 0 1) (rN k q * r)) +
          hK (if I 0 = false then
              kSingle (Function.update I 0 true) c ((rT k q - 1) * r)
            else
              kSingle (Function.update I 0 false) (c + Finsupp.single 0 1) (rN k q * r)) = 0 := by
        have hj0 : (0 : Fin m) < j := hj.1.1
        rw [Function.update_of_ne (Fin.ne_of_gt hj0).symm]
        by_cases hI0 : I 0 = false
        · rw [if_pos hI0, if_pos hI0, hK_kSingle]
          have hact' : activeTail c (Function.update I 0 true) = (j : WithBot (Fin m)) := by
            rw [activeTail_eq_some_iff]
            refine ⟨⟨hj0, Or.inl hcj⟩, fun i hji => ?_⟩
            have hi := hj.2 i hji
            exact ⟨hi.1, by rw [Function.update_of_ne (Fin.ne_of_gt (lt_trans hj0 hji))]; exact hi.2⟩
          have hpref : extPrefix (Function.update I 0 true) j = extPrefix I j + 1 := by
            have := extPrefix_update_of_lt I hj0
            simpa [hI0] using this
          have hcomm : Function.update (Function.update I j true) 0 true =
              Function.update (Function.update I 0 true) j true :=
            Function.update_comm (Fin.ne_of_gt hj0) true true I
          simp only [hKMono, hact', Function.update_of_ne (Fin.ne_of_gt hj0), hIj', Bool.false_eq_true,
            ↓reduceIte, hpref, hcomm]
          exact zsmul_neg_one_pow_succ_cancel _ _
        · have hI0' : I 0 = true := Bool.eq_true_of_not_eq_false hI0
          rw [if_neg hI0, if_neg hI0, hK_kSingle]
          have hact' : activeTail (c + Finsupp.single 0 1) (Function.update I 0 false) = (j : WithBot (Fin m)) := by
            rw [activeTail_eq_some_iff]
            refine ⟨⟨hj0, Or.inl (by simp [Finsupp.single_eq_of_ne (Fin.ne_of_gt hj0), hcj])⟩,
              fun i hji => ?_⟩
            have hi := hj.2 i hji
            have hne : i ≠ 0 := Fin.ne_of_gt (lt_trans hj0 hji)
            exact ⟨by simp [Finsupp.single_eq_of_ne hne, hi.1],
              by rw [Function.update_of_ne hne]; exact hi.2⟩
          have hpref : extPrefix (Function.update I 0 false) j + 1 = extPrefix I j := by
            have := extPrefix_update_of_lt I hj0
            simpa [hI0'] using this
          have hcomm : Function.update (Function.update I j true) 0 false =
              Function.update (Function.update I 0 false) j true :=
            Function.update_comm (Fin.ne_of_gt hj0) true false I
          have hcs : c - Finsupp.single j 1 + Finsupp.single 0 1 =
              c + Finsupp.single 0 1 - Finsupp.single j 1 := by
            ext l; by_cases hl : l = j
            · subst hl
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.ne_of_gt hj0)]; omega
            · by_cases hl0 : l = 0
              · subst hl0; simp [Finsupp.single_eq_of_ne (Fin.ne_of_gt hj0).symm]
              · simp [Finsupp.single_eq_of_ne hl, Finsupp.single_eq_of_ne hl0]
          simp only [hKMono, hact', Function.update_of_ne (Fin.ne_of_gt hj0), hIj', Bool.false_eq_true,
            ↓reduceIte, hcomm, hcs, ← hpref]
          rw [add_comm]
          exact zsmul_neg_one_pow_succ_cancel _ _
      -- Match sum terms: j gives kSingle I c r, all i ≠ j cancel!
      have hsums :
          (∑ i : Fin m, ((-1 : ℤ) ^ extPrefix I j) •
            (if 0 < i.val ∧ Function.update I j true i = true then
              ((-1 : ℤ) ^ extPrefix (Function.update I j true) i) •
                kSingle (Function.update (Function.update I j true) i false) (c - Finsupp.single j 1 + Finsupp.single i 1) r
            else 0)) +
          (∑ i : Fin m, hK (if 0 < i.val ∧ I i = true then
              ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
            else 0)) = kSingle I c r := by
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
        · rw [if_pos ⟨hj.1.1, Function.update_self j true I⟩, if_neg (by simp [hIj]), hK_zero, add_zero,
            extPrefix_update_eq, hsub_add]
          have hupd : Function.update (Function.update I j true) j false = I := by
            ext l; by_cases hl : l = j
            · subst hl; simp [hIj']
            · simp [Function.update_of_ne hl]
          rw [hupd, zsmul_neg_one_pow_cancel]
        · intro i _ hij
          rw [Function.update_of_ne hij]
          by_cases hi : 0 < i.val ∧ I i = true
          · have hilt : i < j := by
              rcases lt_trichotomy i j with hlt | heq | hgt
              · exact hlt
              · exact absurd heq hij
              · have := (hj.2 i hgt).2; rw [this] at hi; cases hi.2
            rw [if_pos hi, if_pos hi, hK_zsmul, hK_kSingle]
            have hact' : activeTail (c + Finsupp.single i 1) (Function.update I i false) = (j : WithBot (Fin m)) := by
              rw [activeTail_eq_some_iff]
              refine ⟨⟨hj.1.1, Or.inl (by simp [Finsupp.single_eq_of_ne (ne_of_gt hilt), hcj])⟩,
                fun l hjl => ?_⟩
              have hl := hj.2 l hjl
              exact ⟨by simp [Finsupp.single_eq_of_ne (ne_of_gt (lt_trans hilt hjl)), hl.1],
                by rw [Function.update_of_ne (ne_of_gt (lt_trans hilt hjl))]; exact hl.2⟩
            have hpref1 : extPrefix (Function.update I j true) i = extPrefix I i := by
              dsimp [extPrefix]
              apply Finset.sum_congr rfl
              intro l _
              by_cases hli : l < i
              · rw [Function.update_of_ne (ne_of_lt (lt_trans hli hilt))]
              · simp [hli]
            have hpref2 : extPrefix (Function.update I i false) j + 1 = extPrefix I j := by
              have := extPrefix_update_of_lt I hilt
              simpa [hi.2] using this
            have hcomm : Function.update (Function.update I j true) i false =
                Function.update (Function.update I i false) j true :=
              Function.update_comm (ne_of_gt hilt) true false I
            have hcs : c - Finsupp.single j 1 + Finsupp.single i 1 =
                c + Finsupp.single i 1 - Finsupp.single j 1 := by
              ext l; by_cases hlj : l = j
              · subst hlj
                simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_gt hilt)]; omega
              · by_cases hli : l = i
                · subst hli; simp [Finsupp.single_eq_of_ne (ne_of_lt hilt)]
                · simp [Finsupp.single_eq_of_ne hlj, Finsupp.single_eq_of_ne hli]
            simp only [hKMono, hact', Function.update_of_ne (ne_of_gt hilt), hIj', Bool.false_eq_true,
              ↓reduceIte, hpref1, hcomm, hcs, ← hpref2]
            rw [smul_comm ((-1 : ℤ) ^ extPrefix I i), add_comm]
            exact zsmul_neg_one_pow_succ_cancel _ _
          · rw [if_neg hi, if_neg hi, smul_zero, hK_zero, add_zero]
        · intro h; exact absurd (mem_univ j) h
      calc
        _ = (
              ((-1 : ℤ) ^ extPrefix I j) •
                (if Function.update I j true 0 = false then
                  kSingle (Function.update (Function.update I j true) 0 true) (c - Finsupp.single j 1) ((rT k q - 1) * r)
                else
                  kSingle (Function.update (Function.update I j true) 0 false) (c - Finsupp.single j 1 + Finsupp.single 0 1) (rN k q * r)) +
              hK (if I 0 = false then
                  kSingle (Function.update I 0 true) c ((rT k q - 1) * r)
                else
                  kSingle (Function.update I 0 false) (c + Finsupp.single 0 1) (rN k q * r))
            ) + (
              (∑ i : Fin m, ((-1 : ℤ) ^ extPrefix I j) •
                (if 0 < i.val ∧ Function.update I j true i = true then
                  ((-1 : ℤ) ^ extPrefix (Function.update I j true) i) •
                    kSingle (Function.update (Function.update I j true) i false) (c - Finsupp.single j 1 + Finsupp.single i 1) r
                else 0)) +
              (∑ i : Fin m, hK (if 0 < i.val ∧ I i = true then
                  ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
                else 0))
            ) := by abel
        _ = 0 + kSingle I c r := by rw [hcancel0, hsums]
        _ = kSingle I c r := zero_add _
  | bot =>
    -- Case 3: activeTail = ⊥ (all i > 0 have c i = 0 and I i = false)
    have hnone := (activeTail_eq_none_iff c I).mp hact
    have hsum0 : ∑ i : Fin m, (if 0 < i.val ∧ I i = true then
        ((-1 : ℤ) ^ extPrefix I i) • kSingle (Function.update I i false) (c + Finsupp.single i 1) r
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : 0 < i.val
      · rw [if_neg (by simp [(hnone i hi).2])]
      · rw [if_neg (by tauto)]
    rw [hsum0, hK_zero, add_zero]
    by_cases hI0 : I 0 = true
    · have hnot0 : ¬ (c = 0 ∧ I = fun _ => false) := by
        rintro ⟨_, hIf⟩; rw [hIf] at hI0; cases hI0
      rw [if_neg hnot0]
      have hI0f : ¬ I 0 = false := by simp [hI0]
      rw [if_neg hI0f, hK_kSingle]
      have hh : hKMono I c r = kSingle (Function.update I 0 false) c (rH0 r) := by
        simp [hKMono, hact, hI0]
      rw [hh, dK_kSingle]
      have hsum0' : ∑ i : Fin m, (if 0 < i.val ∧ Function.update I 0 false i = true then
          ((-1 : ℤ) ^ extPrefix (Function.update I 0 false) i) •
            kSingle (Function.update (Function.update I 0 false) i false) (c + Finsupp.single i 1) (rH0 r)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : 0 < i.val
        · rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi)), if_neg (by simp [(hnone i hi).2])]
        · rw [if_neg (by tauto)]
      rw [hsum0', add_zero, if_pos (Function.update_self 0 false I)]
      have hupd : Function.update (Function.update I 0 false) 0 true = I := by
        ext l; by_cases hl : l = 0
        · subst hl; simp [hI0]
        · simp [Function.update_of_ne hl]
      have hact' : activeTail (c + Finsupp.single 0 1) (Function.update I 0 false) = ⊥ := by
        rw [activeTail_eq_none_iff]
        intro i hi
        exact ⟨by simp [Finsupp.single_eq_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi)), (hnone i hi).1],
          by rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi))]; exact (hnone i hi).2⟩
      have hpos : 0 < (c + Finsupp.single (0 : Fin m) (1 : ℕ)) (0 : Fin m) := by simp
      have hcsub : c + Finsupp.single (0 : Fin m) (1 : ℕ) - Finsupp.single (0 : Fin m) (1 : ℕ) = c :=
        add_tsub_cancel_right c _
      simp only [hKMono, hact', Function.update_self, Bool.false_eq_true, ↓reduceIte, hpos, hupd, hcsub]
      rw [← kSingle_add]
      congr 1
      rw [T_sub_one_mul_rH0, rEval0Single, rN_mul_coeff]
      abel
    · have hI0f : I 0 = false := Bool.eq_false_of_not_eq_true hI0
      rw [if_pos hI0f, hK_kSingle]
      by_cases hc0 : 0 < c 0
      · have hnot0 : ¬ (c = 0 ∧ I = fun _ => false) := by
          rintro ⟨hc, _⟩; rw [hc] at hc0; simp at hc0
        rw [if_neg hnot0]
        have hh : hKMono I c r =
            kSingle (Function.update I 0 true) (c - Finsupp.single 0 1) (rEval0Single r) := by
          simp [hKMono, hact, hI0, hc0]
        rw [hh, dK_kSingle]
        have hsum0' : ∑ i : Fin m, (if 0 < i.val ∧ Function.update I 0 true i = true then
            ((-1 : ℤ) ^ extPrefix (Function.update I 0 true) i) •
              kSingle (Function.update (Function.update I 0 true) i false)
                (c - Finsupp.single 0 1 + Finsupp.single i 1) (rEval0Single r)
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : 0 < i.val
          · rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi)), if_neg (by simp [(hnone i hi).2])]
          · rw [if_neg (by tauto)]
        rw [hsum0', add_zero, if_neg (by simp)]
        have hupd : Function.update (Function.update I 0 true) 0 false = I := by
          ext l; by_cases hl : l = 0
          · subst hl; simp [hI0f]
          · simp [Function.update_of_ne hl]
        have hcsub : c - Finsupp.single 0 1 + Finsupp.single 0 1 = c := by
          ext l; by_cases hl : l = 0
          · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hl]
        have hact' : activeTail c (Function.update I 0 true) = ⊥ := by
          rw [activeTail_eq_none_iff]
          intro i hi
          exact ⟨(hnone i hi).1, by rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi))]; exact (hnone i hi).2⟩
        simp only [hKMono, hact', Function.update_self, ↓reduceIte, hupd, hcsub]
        rw [← kSingle_add]
        congr 1
        rw [rEval0Single, rN_mul_single_neg_one, rH0_mul_T_sub_one]
        abel
      · have hc0' : c 0 = 0 := Nat.eq_zero_of_not_pos hc0
        have hc_eq : c = 0 := by
          ext i; by_cases hi : 0 < i.val
          · exact (hnone i hi).1
          · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            rw [hi0, hc0']; rfl
        have hI_eq : I = fun _ => false := by
          ext i; by_cases hi : 0 < i.val
          · exact (hnone i hi).2
          · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            rw [hi0, hI0f]
        rw [if_pos ⟨hc_eq, hI_eq⟩]
        have hh : hKMono I c r = 0 := by simp [hKMono, hact, hI0, hc0]
        rw [hh, dK_zero, zero_add]
        have hact' : activeTail c (Function.update I 0 true) = ⊥ := by
          rw [activeTail_eq_none_iff]
          intro i hi
          exact ⟨(hnone i hi).1, by rw [Function.update_of_ne (Fin.ne_of_gt (show (0 : Fin m) < i from hi))]; exact (hnone i hi).2⟩
        have hupd : Function.update (Function.update I 0 true) 0 false = I := by
          ext l; by_cases hl : l = 0
          · subst hl; simp [hI0f]
          · simp [Function.update_of_ne hl]
        simp only [hKMono, hact', Function.update_self, ↓reduceIte, hupd]
        rw [rH0_mul_T_sub_one]

lemma dK_hK_add_hK_dK (x : KSpace k m q) :
    dK (hK x) + hK (dK x) =
      x - kSingle (fun _ => false) 0 (((x (fun _ => false)).coeff 0).coeff 0 • rN k q) := by
  have hgen : ∀ (I : Fin m → Bool) (p : PAlg k m q),
      dK (hK (fun J => if J = I then p else 0)) + hK (dK (fun J => if J = I then p else 0)) =
        (fun J => if J = I then p else 0) -
          if I = fun _ => false then
            kSingle (fun _ => false) 0 ((p.coeff 0).coeff 0 • rN k q)
          else 0 := by
    intro I p
    let eI : PAlg k m q →+ KSpace k m q :=
      { toFun := fun p J => if J = I then p else 0
        map_zero' := by funext J; simp
        map_add' := fun p₁ p₂ => by funext J; simp only [Pi.add_apply]; split_ifs <;> simp }
    have hp : p = ∑ c ∈ p.support, MvPolynomial.monomial c (p.coeff c) := MvPolynomial.as_sum p
    have he : (fun J => if J = I then p else 0) =
        ∑ c ∈ p.support, kSingle I c (p.coeff c) := by
      have := map_sum eI (fun c => MvPolynomial.monomial c (p.coeff c)) p.support
      rw [← hp] at this
      exact this
    let fK : KSpace k m q →+ KSpace k m q :=
      { toFun := fun y => dK (hK y) + hK (dK y)
        map_zero' := by simp [hK_zero, dK_zero]
        map_add' := fun y₁ y₂ => by rw [hK_add, dK_add, dK_add, hK_add]; abel }
    change fK (fun J => if J = I then p else 0) = _
    rw [he, map_sum]
    have hterm : ∀ c ∈ p.support,
        fK (kSingle I c (p.coeff c)) =
          kSingle I c (p.coeff c) -
            if c = 0 ∧ I = fun _ => false then
              kSingle I c (((p.coeff c).coeff 0) • rN k q)
            else 0 := by
      intro c _
      dsimp [fK]
      rw [dK_hK_add_hK_dK_kSingle]
      split_ifs
      · funext J; dsimp [kSingle]; split_ifs <;> simp [map_sub]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← he]
    congr 1
    by_cases hI : I = fun _ => false
    · rw [if_pos hI]
      by_cases h0 : (0 : Fin m →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single (0 : Fin m →₀ ℕ)]
        · simp [hI]
        · intro c _ hc0; simp [hc0]
        · intro h; exact absurd h0 h
      · have hp0 : p.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
        rw [hp0]
        have hzero : ∑ c ∈ p.support,
            (if c = 0 ∧ I = fun _ => false then
              kSingle I c (((p.coeff c).coeff 0) • rN k q) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro c hc
          have hc0 : c ≠ 0 := fun h => h0 (h ▸ hc)
          simp [hc0]
        rw [hzero]
        simp [kSingle_zero]
    · rw [if_neg hI]
      apply Finset.sum_eq_zero
      intro c _; simp [hI]
  have hx : x = ∑ I : Fin m → Bool, fun J => if J = I then x I else 0 := by
    funext J; rw [Finset.sum_apply, Finset.sum_eq_single J]
    · simp
    · intro I _ hIJ; simp [hIJ.symm]
    · intro h; exact absurd (mem_univ J) h
  let fK : KSpace k m q →+ KSpace k m q :=
    { toFun := fun y => dK (hK y) + hK (dK y)
      map_zero' := by simp [hK_zero, dK_zero]
      map_add' := fun y₁ y₂ => by rw [hK_add, dK_add, dK_add, hK_add]; abel }
  change fK x = _
  conv_lhs => rw [hx]
  rw [map_sum]
  have hsum := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun I _ => hgen I (x I))
  dsimp [fK] at hsum ⊢
  rw [hsum, Finset.sum_sub_distrib, ← hx]
  congr 1
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (mem_univ _) h

lemma extDeg_update_true (I : Fin m → Bool) (i : Fin m) (h : I i = false) :
    extDeg (Function.update I i true) = extDeg I + 1 := by
  dsimp [extDeg]
  have hsplit : ∀ f : Fin m → ℕ, ∑ l : Fin m, f l = f i + ∑ l ∈ univ.erase i, f l :=
    fun f => (Finset.add_sum_erase univ f (mem_univ i)).symm
  rw [hsplit, hsplit]
  have hrest : ∑ l ∈ univ.erase i, (if Function.update I i true l = true then 1 else 0) =
      ∑ l ∈ univ.erase i, (if I l = true then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro l hl; rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self, h]; simp; omega

lemma extDeg_update_false (I : Fin m → Bool) (i : Fin m) (h : I i = true) :
    extDeg (Function.update I i false) + 1 = extDeg I := by
  have h1 := extDeg_update_true (Function.update I i false) i (Function.update_self i false I)
  have h2 : Function.update (Function.update I i false) i true = I := by
    ext l; by_cases hl : l = i
    · subst hl; simp [h]
    · simp [Function.update_of_ne hl]
  rw [h2] at h1
  exact h1.symm

lemma hK_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog (n + 1) x) :
    KHomog n (hK x) := by
  have hmono : ∀ (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : RAlg k q),
      2 * c.degree + extDeg I = n + 1 → KHomog n (hKMono I c r) := by
    intro I c r hdeg
    dsimp [hKMono]
    cases hact : activeTail c I with
    | coe j =>
      dsimp only
      split_ifs with hIj
      · intro J d hd; simp at hd
      · have hIj' : I j = false := Bool.eq_false_of_not_eq_true hIj
        have hj := (activeTail_eq_some_iff c I j).mp hact
        have hcj : 0 < c j := by rcases hj.1.2 with h | h; exact h; exact absurd h hIj
        intro J d hd
        by_cases hJI : J = Function.update I j true
        · subst hJI
          simp only [Pi.smul_apply, kSingle, ↓reduceIte] at hd
          have hd' : d = c - Finsupp.single j 1 := by
            by_contra hne
            have h0 : ((((-1 : ℤ) ^ extPrefix I j) • MvPolynomial.monomial (c - Finsupp.single j 1) r).coeff d) = 0 := by
              change MvPolynomial.lcoeff (RAlg k q) d (((-1 : ℤ) ^ extPrefix I j) • MvPolynomial.monomial (c - Finsupp.single j 1) r) = 0
              rw [map_zsmul]
              change ((-1 : ℤ) ^ extPrefix I j) • MvPolynomial.coeff d (MvPolynomial.monomial (c - Finsupp.single j 1) r) = 0
              rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne), zsmul_zero]
            exact (MvPolynomial.mem_support_iff.mp hd) h0
          subst hd'
          have hsub : (c - Finsupp.single j 1).degree + 1 = c.degree := by
            have heq : (c - Finsupp.single j 1) + Finsupp.single j 1 = c := by
              ext l; by_cases hl : l = j
              · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_same]; omega
              · simp [Finsupp.single_eq_of_ne hl]
            have := congrArg Finsupp.degree heq
            rw [map_add, Finsupp.degree_single] at this
            exact this
          rw [extDeg_update_true I j hIj']
          omega
        · simp [kSingle, hJI] at hd
    | bot =>
      dsimp only
      split_ifs with hI0 hc0
      · intro J d hd
        by_cases hJI : J = Function.update I 0 false
        · subst hJI
          simp only [kSingle, ↓reduceIte] at hd
          have hd' : d = c := by
            by_contra hne
            have h0 : (MvPolynomial.monomial c (rH0 r)).coeff d = 0 := by
              rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
            exact (MvPolynomial.mem_support_iff.mp hd) h0
          subst hd'
          have := extDeg_update_false I 0 hI0
          omega
        · simp [kSingle, hJI] at hd
      · have hI0' : I 0 = false := Bool.eq_false_of_not_eq_true hI0
        intro J d hd
        by_cases hJI : J = Function.update I 0 true
        · subst hJI
          simp only [kSingle, ↓reduceIte] at hd
          have hd' : d = c - Finsupp.single 0 1 := by
            by_contra hne
            have h0 : (MvPolynomial.monomial (c - Finsupp.single 0 1) (rEval0Single r)).coeff d = 0 := by
              rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
            exact (MvPolynomial.mem_support_iff.mp hd) h0
          subst hd'
          have hsub : (c - Finsupp.single (0 : Fin m) 1).degree + 1 = c.degree := by
            have heq : (c - Finsupp.single (0 : Fin m) 1) + Finsupp.single 0 1 = c := by
              ext l; by_cases hl : l = 0
              · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_same]; omega
              · simp [Finsupp.single_eq_of_ne hl]
            have := congrArg Finsupp.degree heq
            rw [map_add, Finsupp.degree_single] at this
            exact this
          rw [extDeg_update_true I 0 hI0']
          omega
        · simp [kSingle, hJI] at hd
      · intro J d hd; simp at hd
  have hKHomog_sum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → KSpace k m q),
      (∀ a ∈ s, KHomog n (f a)) → KHomog n (∑ a ∈ s, f a) := by
    intro α _ s f hf
    induction s using Finset.induction with
    | empty => intro J d hd; simp at hd
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro J d hd
      rw [Pi.add_apply] at hd
      have hmem := MvPolynomial.support_add (p := f a J) (q := (∑ b ∈ s, f b) J) hd
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hf a (mem_insert_self a s) J d h1
      · exact ih (fun b hb => hf b (mem_insert_of_mem hb)) J d h2
  dsimp [hK]
  apply hKHomog_sum
  intro I _
  dsimp [Finsupp.sum]
  apply hKHomog_sum
  intro c hc
  have hc' : c ∈ (x I).support := hc
  exact hmono I c _ (hx I c hc')

end KComplex

section CoordChange

variable {k : Type} [Field k] {m q : ℕ} [NeZero m] [NeZero q]

noncomputable def rTi (k : Type) [Field k] {m q : ℕ} (i : Fin m) : RAlg k q :=
  (rT k q) ^ (2 ^ i.val)

noncomputable def rUi (k : Type) [Field k] (q : ℕ) (i : ℕ) : RAlg k q :=
  ∑ j ∈ range (2 ^ i), (rT k q) ^ j

lemma rUi_zero : rUi k q 0 = 1 := by
  simp [rUi]

lemma rUi_succ (i : ℕ) : rUi k q (i + 1) = rUi k q i * ((rT k q) ^ (2 ^ i) + 1) := by
  dsimp [rUi]
  rw [pow_succ, mul_two, sum_range_add]
  simp_rw [pow_add, ← mul_sum]
  ring

lemma rT_sub_one_mul_rUi (i : ℕ) :
    (rT k q - 1) * rUi k q i = (rT k q) ^ (2 ^ i) - 1 := by
  dsimp [rUi]
  rw [mul_comm, geom_sum_mul]

noncomputable def wPoly (k : Type) [Field k] {m q : ℕ} [NeZero m] (i : Fin m) : PAlg k m q :=
  MvPolynomial.C (rTi k i + 1) * MvPolynomial.X i - MvPolynomial.X (i - 1)

lemma fin_sub_one_zero {m : ℕ} [NeZero m] :
    ((0 : Fin m) - 1 : Fin m) = ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := by
  have hmpos : 0 < m := NeZero.pos m
  apply Fin.ext
  simp only [Fin.sub_def, Fin.val_zero, add_zero]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]

lemma fin_sub_one_pos {m : ℕ} [NeZero m] (i : Fin m) (hi : 0 < i.val) :
    (i - 1 : Fin m) = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  have hm2 : 2 ≤ m := by have := i.isLt; omega
  apply Fin.ext
  simp only [Fin.sub_def]
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hlt : i.val - 1 < m := by have := i.isLt; omega
  have : m - 1 + i.val = (i.val - 1) + m := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private noncomputable def teleB (k : Type) [Field k] {m q : ℕ} [NeZero m] (n : ℕ) : PAlg k m q :=
  if n = 0 then MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩
  else if hlt : n - 1 < m then MvPolynomial.X ⟨n - 1, hlt⟩
  else MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩

private lemma wPoly_tele_step (k : Type) [Field k] {m q : ℕ} [NeZero m] [NeZero q] (n : ℕ) (hn : n < m) :
    MvPolynomial.C (rUi k q n) * wPoly k (q := q) ⟨n, hn⟩ =
      MvPolynomial.C (rUi k q (n + 1)) * teleB k (m := m) (q := q) (n + 1) -
        MvPolynomial.C (rUi k q n) * teleB k (m := m) (q := q) n := by
  have hbn1 : teleB k (m := m) (q := q) (n + 1) = MvPolynomial.X ⟨n, hn⟩ := by
    dsimp only [teleB]
    have hlt : n + 1 - 1 < m := by omega
    rw [if_neg (Nat.succ_ne_zero n), dif_pos hlt]
    apply congrArg MvPolynomial.X
    apply Fin.ext; exact Nat.add_sub_cancel n 1
  have hbn : teleB k (m := m) (q := q) n = MvPolynomial.X ((⟨n, hn⟩ : Fin m) - 1) := by
    dsimp only [teleB]
    by_cases h0 : n = 0
    · subst h0
      rw [if_pos rfl]
      apply congrArg MvPolynomial.X
      exact (fin_sub_one_zero (m := m)).symm
    · have hlt : n - 1 < m := by omega
      rw [if_neg h0, dif_pos hlt]
      apply congrArg MvPolynomial.X
      exact (fin_sub_one_pos (⟨n, hn⟩ : Fin m) (Nat.pos_of_ne_zero h0)).symm
  rw [hbn1, hbn, wPoly, rUi_succ, map_mul, mul_sub, ← mul_assoc]
  rfl

lemma wPoly_telescoping (hmq : 2 ^ m = q + 1) :
    ∑ i : Fin m, MvPolynomial.C (rUi k q i.val) * wPoly k (q := q) i =
      MvPolynomial.C (rN k q) * MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := by
  have hind (n : ℕ) (hn : n ≤ m) :
      ∑ j ∈ range n, (if h : j < m then MvPolynomial.C (rUi k q j) * wPoly k (q := q) ⟨j, h⟩ else 0) =
        MvPolynomial.C (rUi k q n) * teleB k (m := m) (q := q) n -
          MvPolynomial.C (rUi k q 0) * teleB k (m := m) (q := q) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih (by omega), dif_pos (by omega : n < m), wPoly_tele_step k n (by omega)]
      abel
  have hsum : ∑ i : Fin m, MvPolynomial.C (rUi k q i.val) * wPoly k (q := q) i =
      ∑ j ∈ range m, (if h : j < m then MvPolynomial.C (rUi k q j) * wPoly k (q := q) ⟨j, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then MvPolynomial.C (rUi k q j) * wPoly k (q := q) ⟨j, h⟩ else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.isLt]
  rw [hsum, hind m (le_refl m)]
  have hbm : teleB k (m := m) (q := q) m = MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := by
    dsimp only [teleB]
    rw [if_neg (NeZero.ne m), dif_pos (Nat.sub_lt (NeZero.pos m) one_pos)]
  have hb0 : teleB k (m := m) (q := q) 0 = MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := by
    dsimp only [teleB]
    rw [if_pos rfl]
  rw [hbm, hb0, rUi_zero, ← sub_mul, ← map_sub]
  have hr : rUi k q m - 1 = rN k q := rU_m_sub_one hmq
  rw [hr]

noncomputable def phiPGen (k : Type) [Field k] {m q : ℕ} [NeZero m] (i : Fin m) : PAlg k m q :=
  if i.val = 0 then MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩
  else wPoly k (q := q) i

noncomputable def phiP (k : Type) [Field k] {m q : ℕ} [NeZero m] :
    PAlg k m q →ₐ[RAlg k q] PAlg k m q :=
  MvPolynomial.aeval (phiPGen k (m := m) (q := q))

noncomputable def psiPRev (k : Type) [Field k] {m q : ℕ} [NeZero m] :
    (d : ℕ) → d < m → PAlg k m q
  | 0, _ => MvPolynomial.X 0
  | d + 1, hd =>
      MvPolynomial.C (rTi k (m := m) (q := q) ⟨m - 1 - d, by omega⟩ + 1) * psiPRev k d (by omega) -
        MvPolynomial.X ⟨m - 1 - d, by omega⟩

noncomputable def psiPGen (k : Type) [Field k] {m q : ℕ} [NeZero m] (i : Fin m) : PAlg k m q :=
  psiPRev k (m := m) (q := q) (m - 1 - i.val) (by have := i.isLt; omega)

noncomputable def psiP (k : Type) [Field k] {m q : ℕ} [NeZero m] :
    PAlg k m q →ₐ[RAlg k q] PAlg k m q :=
  MvPolynomial.aeval (psiPGen k (m := m) (q := q))

lemma phiP_psiPRev (hm : 2 ≤ m) :
    ∀ (d : ℕ) (hd : d < m),
      phiP k (m := m) (q := q) (psiPRev k d hd) = MvPolynomial.X ⟨m - 1 - d, by omega⟩
  | 0, _ => by
    simp [psiPRev, phiP, phiPGen]
  | d + 1, hd => by
    dsimp [psiPRev]
    rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      phiP_psiPRev hm d (by omega)]
    have hpos : (⟨m - 1 - d, by omega⟩ : Fin m).val ≠ 0 := by dsimp; omega
    have hphi : phiP k (m := m) (q := q) (MvPolynomial.X ⟨m - 1 - d, by omega⟩) =
        wPoly k (q := q) ⟨m - 1 - d, by omega⟩ := by
      simp [phiP, phiPGen, hpos]
    rw [hphi, wPoly]
    have hsub : (⟨m - 1 - d, by omega⟩ : Fin m) - 1 = ⟨m - 1 - (d + 1), by omega⟩ := by
      rw [fin_sub_one_pos ⟨m - 1 - d, by omega⟩ (by dsimp; omega)]
      ext; dsimp; omega
    rw [hsub]
    ring

lemma phiP_comp_psiP (hm : 2 ≤ m) :
    (phiP k (m := m) (q := q)).comp (psiP k (m := m) (q := q)) = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, psiP, MvPolynomial.aeval_X, psiPGen]
  rw [phiP_psiPRev hm (m - 1 - i.val) (by have := i.isLt; omega)]
  apply congrArg MvPolynomial.X
  apply Fin.ext; dsimp; have := i.isLt; omega

lemma psiP_comp_phiP (hm : 2 ≤ m) :
    (psiP k (m := m) (q := q)).comp (phiP k (m := m) (q := q)) = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, phiP, MvPolynomial.aeval_X, phiPGen]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0]
    simp only [psiP, MvPolynomial.aeval_X, psiPGen]
    have hi_eq : i = 0 := Fin.ext hi0
    rw [hi_eq]
    have hrev0 : ∀ d (hd : d < m), d = 0 → psiPRev k (m := m) (q := q) d hd = MvPolynomial.X 0 := by
      rintro _ _ rfl; rfl
    exact hrev0 _ _ (Nat.sub_self _)
  · rw [if_neg hi0, wPoly, map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq]
    simp only [psiP, MvPolynomial.aeval_X, psiPGen]
    have hisub : (i - 1).val = i.val - 1 := by
      rw [fin_sub_one_pos i (Nat.pos_of_ne_zero hi0)]
    have hsucc : m - 1 - (i - 1).val = (m - 1 - i.val) + 1 := by
      rw [hisub]; have := i.isLt; omega
    have hrev : psiPRev k (m := m) (q := q) (m - 1 - (i - 1).val) (by have := (i - 1).isLt; omega) =
        MvPolynomial.C (rTi k i + 1) * psiPRev k (m - 1 - i.val) (by have := i.isLt; omega) -
          MvPolynomial.X i := by
      have hgen : ∀ d (hd : d < m) (hd' : d = (m - 1 - i.val) + 1),
          psiPRev k (m := m) (q := q) d hd =
            MvPolynomial.C (rTi k i + 1) * psiPRev k (m - 1 - i.val) (by have := i.isLt; omega) -
              MvPolynomial.X i := by
        intro d hd hd'
        subst hd'
        dsimp [psiPRev]
        have hi_eq : (⟨m - 1 - (m - 1 - i.val), by have := i.isLt; omega⟩ : Fin m) = i := by
          ext; dsimp; have := i.isLt; omega
        rw [hi_eq]
      exact hgen _ _ hsucc
    rw [hrev]
    ring

lemma aeval_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    (f : σ → MvPolynomial σ R) (hf : ∀ i, (f i).IsHomogeneous 1)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval f p).IsHomogeneous d := by
  rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro c hc
  have hdeg : ∑ i ∈ c.support, c i = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hc)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hC : (MvPolynomial.C (σ := σ) (MvPolynomial.coeff c p)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C σ _
  have hP : (∏ i ∈ c.support, (MvPolynomial.aeval f) ((MvPolynomial.X (R := R) i) ^ c i)).IsHomogeneous
      (∑ i ∈ c.support, c i) := by
    refine MvPolynomial.IsHomogeneous.prod (s := c.support)
      (φ := fun i => (MvPolynomial.aeval f) ((MvPolynomial.X (R := R) i) ^ c i))
      (n := fun i => c i) (fun i _ => ?_)
    rw [map_pow, MvPolynomial.aeval_X]
    simpa [mul_one] using (hf i).pow (c i)
  rw [← zero_add d, ← hdeg]
  exact hC.mul hP

lemma phiP_isHomogeneous {d : ℕ} {p : PAlg k m q} (hp : p.IsHomogeneous d) :
    (phiP k (m := m) (q := q) p).IsHomogeneous d := by
  refine aeval_isHomogeneous _ (fun i => ?_) hp
  dsimp [phiPGen, wPoly]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · have h1 := (MvPolynomial.isHomogeneous_C (Fin m) (rTi k (q := q) i + 1)).mul
      (MvPolynomial.isHomogeneous_X (RAlg k q) i)
    rw [zero_add] at h1
    exact h1.sub (MvPolynomial.isHomogeneous_X _ _)

lemma psiPRev_isHomogeneous : ∀ (d : ℕ) (hd : d < m),
    (psiPRev k (m := m) (q := q) d hd).IsHomogeneous 1
  | 0, _ => MvPolynomial.isHomogeneous_X _ _
  | d + 1, hd => by
    dsimp [psiPRev]
    have h1 := (MvPolynomial.isHomogeneous_C (Fin m)
        (rTi k (m := m) (q := q) ⟨m - 1 - d, by omega⟩ + 1)).mul
      (psiPRev_isHomogeneous d (by omega))
    rw [zero_add] at h1
    exact h1.sub (MvPolynomial.isHomogeneous_X _ _)

lemma psiP_isHomogeneous {d : ℕ} {p : PAlg k m q} (hp : p.IsHomogeneous d) :
    (psiP k (m := m) (q := q) p).IsHomogeneous d :=
  aeval_isHomogeneous _ (fun i => psiPRev_isHomogeneous _ _) hp

noncomputable def phiPK (x : KSpace k m q) : KSpace k m q :=
  fun J => phiP k (x J)

noncomputable def psiPK (x : KSpace k m q) : KSpace k m q :=
  fun J => psiP k (x J)

noncomputable def phiE (x : KSpace k m q) : KSpace k m q := fun J =>
  x J +
    if J 0 = false then
      ∑ i : Fin m, if 0 < i.val ∧ J i = true then
        ((-1 : ℤ) ^ extPrefix J i) •
          (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
      else 0
    else 0

noncomputable def psiE (x : KSpace k m q) : KSpace k m q := fun J =>
  x J -
    if J 0 = false then
      ∑ i : Fin m, if 0 < i.val ∧ J i = true then
        ((-1 : ℤ) ^ extPrefix J i) •
          (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
      else 0
    else 0

lemma phiE_of_zero_true (x : KSpace k m q) {J : Fin m → Bool} (hJ0 : J 0 = true) :
    phiE x J = x J := by
  simp [phiE, hJ0]

lemma psiE_of_zero_true (x : KSpace k m q) {J : Fin m → Bool} (hJ0 : J 0 = true) :
    psiE x J = x J := by
  simp [psiE, hJ0]

lemma phiE_psiE (x : KSpace k m q) : phiE (psiE x) = x := by
  funext J
  by_cases hJ0 : J 0 = false
  · dsimp [phiE]
    rw [if_pos hJ0]
    have hsum : ∀ i : Fin m,
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) *
              psiE x (Function.update (Function.update J i false) 0 true))
        else 0) =
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
        else 0) := by
      intro i
      rw [psiE_of_zero_true x (Function.update_self (0 : Fin m) true (Function.update J i false))]
    rw [Finset.sum_congr rfl (fun i _ => hsum i)]
    dsimp [psiE]
    rw [if_pos hJ0, sub_add_cancel]
  · have hJ0t : J 0 = true := Bool.eq_true_of_not_eq_false hJ0
    rw [phiE_of_zero_true _ hJ0t, psiE_of_zero_true _ hJ0t]

lemma psiE_phiE (x : KSpace k m q) : psiE (phiE x) = x := by
  funext J
  by_cases hJ0 : J 0 = false
  · dsimp [psiE]
    rw [if_pos hJ0]
    have hsum : ∀ i : Fin m,
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) *
              phiE x (Function.update (Function.update J i false) 0 true))
        else 0) =
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
        else 0) := by
      intro i
      rw [phiE_of_zero_true x (Function.update_self (0 : Fin m) true (Function.update J i false))]
    rw [Finset.sum_congr rfl (fun i _ => hsum i)]
    dsimp [phiE]
    rw [if_pos hJ0, add_sub_cancel_right]
  · have hJ0t : J 0 = true := Bool.eq_true_of_not_eq_false hJ0
    rw [psiE_of_zero_true _ hJ0t, phiE_of_zero_true _ hJ0t]

noncomputable def dA1K (x : KSpace k m q) : KSpace k m q := fun J =>
  ∑ i : Fin m,
    if J i = true then
      ((-1 : ℤ) ^ extPrefix J i) •
        (MvPolynomial.C (rTi k i - 1) * x (Function.update J i false))
    else
      ((-1 : ℤ) ^ extPrefix J i) •
        (wPoly k (q := q) i * x (Function.update J i true))

noncomputable def dKPhiP (y : KSpace k m q) : KSpace k m q := fun J =>
  (if J 0 = true then
    MvPolynomial.C (rT k q - 1) * y (Function.update J 0 false)
  else
    MvPolynomial.C (rN k q) * MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ *
      y (Function.update J 0 true)) +
  ∑ i : Fin m,
    if 0 < i.val ∧ J i = false then
      ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * y (Function.update J i true))
    else 0

lemma phiPK_dK (x : KSpace k m q) :
    phiPK (dK x) = dKPhiP (phiPK x) := by
  funext J
  dsimp [phiPK, dK, dKPhiP]
  rw [map_add, map_sum]
  congr 1
  · split_ifs
    · rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      simp [phiP, phiPGen]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rw [map_mul, map_mul, map_pow, map_neg, map_one]
      have hphi : phiP k (m := m) (q := q) (MvPolynomial.X i) = wPoly k (q := q) i := by
        have hne : i.val ≠ 0 := Nat.ne_of_gt hi.1
        simp [phiP, phiPGen, hne]
      rw [hphi, zsmul_eq_mul]
      simp [mul_assoc]
    · exact map_zero _

lemma extPrefix_zero (J : Fin m → Bool) : extPrefix J 0 = 0 := by
  dsimp [extPrefix]
  apply Finset.sum_eq_zero
  intro j _
  have hnot : ¬ j < (0 : Fin m) := Fin.not_lt_zero j
  simp [hnot]

lemma extPrefix_update_of_gt (J : Fin m → Bool) {i j : Fin m} (hij : j < i) (b : Bool) :
    extPrefix (Function.update J i b) j = extPrefix J j := by
  dsimp [extPrefix]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hlj : l < j
  · rw [Function.update_of_ne (ne_of_lt (lt_trans hlj hij))]
  · simp [hlj]

lemma zsmul_neg_one_pow_mul {R : Type*} [Ring R] (a b : ℕ) (x : R) :
    ((-1 : ℤ) ^ a) • (((-1 : ℤ) ^ b) • x) = ((-1 : ℤ) ^ (a + b)) • x := by
  rw [smul_smul, ← pow_add]

lemma neg_one_pow_sign_swap_false_true (J : Fin m → Bool) {i l : Fin m}
    (hJ0 : J 0 = false) (hi0 : 0 < i.val) (hl0 : 0 < l.val) (hil : i ≠ l)
    (hJi : J i = false) (hJl : J l = true) :
    ((-1 : ℤ) ^ (extPrefix J l + extPrefix (Function.update (Function.update J l false) 0 true) i)) =
      ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i true) l)) := by
  have hi0' : (0 : Fin m) < i := hi0
  have hl0' : (0 : Fin m) < l := hl0
  have h1 : extPrefix (Function.update (Function.update J l false) 0 true) i =
      extPrefix (Function.update J l false) i + 1 := by
    have h := extPrefix_update_of_lt (Function.update J l false) hi0'
    rw [Function.update_of_ne (Fin.ne_of_gt hl0').symm, hJ0] at h
    simpa using h
  rcases lt_trichotomy i l with hilt | heq | hlti
  · have h2 : extPrefix (Function.update J l false) i = extPrefix J i :=
      extPrefix_update_of_gt J hilt false
    have h3 : extPrefix (Function.update J i true) l = extPrefix J l + 1 := by
      have h := extPrefix_update_of_lt J hilt
      simpa [hJi] using h
    rw [h1, h2, h3]
    congr 1; omega
  · exact absurd heq hil
  · have h2 : extPrefix (Function.update J l false) i + 1 = extPrefix J i := by
      have h := extPrefix_update_of_lt J hlti
      simpa [hJl] using h
    have h3 : extPrefix (Function.update J i true) l = extPrefix J l :=
      extPrefix_update_of_gt J hlti true
    rw [h1, h2, h3, add_comm]

lemma neg_one_pow_sign_antisym (J : Fin m → Bool) {i l : Fin m}
    (hil : i ≠ l) (hJi : J i = true) (hJl : J l = true) :
    ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i false) l)) +
      ((-1 : ℤ) ^ (extPrefix J l + extPrefix (Function.update J l false) i)) = 0 := by
  rcases lt_trichotomy i l with hilt | heq | hlti
  · have h1 : extPrefix (Function.update J i false) l + 1 = extPrefix J l := by
      have h := extPrefix_update_of_lt J hilt
      simpa [hJi] using h
    have h2 : extPrefix (Function.update J l false) i = extPrefix J i :=
      extPrefix_update_of_gt J hilt false
    rw [h2, ← h1]
    have : extPrefix J i + extPrefix (Function.update J i false) l + 1 =
        extPrefix (Function.update J i false) l + 1 + extPrefix J i := by omega
    rw [← this, pow_succ]
    ring
  · exact absurd heq hil
  · have h1 : extPrefix (Function.update J l false) i + 1 = extPrefix J i := by
      have h := extPrefix_update_of_lt J hlti
      simpa [hJl] using h
    have h2 : extPrefix (Function.update J i false) l = extPrefix J l :=
      extPrefix_update_of_gt J hlti false
    rw [h2, ← h1]
    have : extPrefix J l + extPrefix (Function.update J l false) i + 1 =
        extPrefix (Function.update J l false) i + 1 + extPrefix J l := by omega
    rw [← this, pow_succ]
    ring

private lemma dA1K_phiE_true (y : KSpace k m q) (J : Fin m → Bool) (hJ0 : J 0 = true) :
    dA1K (phiE y) J = phiE (dKPhiP y) J := by
  have hTi_sub (i : Fin m) : rTi k (q := q) i - 1 = (rT k q - 1) * rUi k q i.val :=
    (rT_sub_one_mul_rUi i.val).symm
  have hTi0 : rTi k (q := q) (0 : Fin m) = rT k q := by simp [rTi]
  have hsplit0 : ∀ f : Fin m → PAlg k m q,
      ∑ i : Fin m, f i = f 0 + ∑ i : Fin m, if 0 < i.val then f i else 0 := by
    intro f
    rw [← Finset.add_sum_erase univ f (mem_univ (0 : Fin m))]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
      constructor
      · intro h; exact Nat.pos_of_ne_zero (fun hv => h (Fin.ext hv))
      · intro h heq; subst heq; simp at h
    · intro _ _; rfl
  have hJ0f : ¬ J 0 = false := by simp [hJ0]
  rw [phiE_of_zero_true _ hJ0]
  dsimp [dA1K, dKPhiP]
  rw [if_pos hJ0, hsplit0]
  simp only [hJ0, ↓reduceIte, extPrefix_zero, pow_zero, one_zsmul, hTi0]
  have hphi0 : phiE y (Function.update J 0 false) =
      y (Function.update J 0 false) +
        ∑ i : Fin m, if 0 < i.val ∧ Function.update J 0 false i = true then
          ((-1 : ℤ) ^ extPrefix (Function.update J 0 false) i) •
            (MvPolynomial.C (rUi k q i.val) *
              y (Function.update (Function.update (Function.update J 0 false) i false) 0 true))
        else 0 := by
    simp [phiE, Function.update_self]
  rw [hphi0, mul_add, Finset.mul_sum]
  have h1 : ∀ i : Fin m,
      (if 0 < i.val then
        if J i = true then
          ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) * phiE y (Function.update J i false))
        else
          ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * phiE y (Function.update J i true))
      else 0) =
      (if 0 < i.val ∧ J i = true then
        ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) * y (Function.update J i false))
      else 0) +
      (if 0 < i.val ∧ J i = false then
        ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * y (Function.update J i true))
      else 0) := by
    intro i
    by_cases hi : 0 < i.val
    · have hne : (0 : Fin m) ≠ i := (Fin.ne_of_gt (show (0 : Fin m) < i from hi)).symm
      rw [if_pos hi,
        phiE_of_zero_true y (by rw [Function.update_of_ne hne]; exact hJ0),
        phiE_of_zero_true y (by rw [Function.update_of_ne hne]; exact hJ0)]
      cases hJi : J i <;> simp [hi]
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin m, MvPolynomial.C (rT k q - 1) *
        (if 0 < i.val ∧ Function.update J 0 false i = true then
          ((-1 : ℤ) ^ extPrefix (Function.update J 0 false) i) •
            (MvPolynomial.C (rUi k q i.val) *
              y (Function.update (Function.update (Function.update J 0 false) i false) 0 true))
        else 0)) +
      (∑ i : Fin m, if 0 < i.val ∧ J i = true then
        ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) * y (Function.update J i false))
      else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 0 < i.val
    · have hne : i ≠ 0 := Fin.ne_of_gt (show (0 : Fin m) < i from hi)
      rw [Function.update_of_ne hne]
      by_cases hJi : J i = true
      · rw [if_pos ⟨hi, hJi⟩, if_pos ⟨hi, hJi⟩]
        have hupd : Function.update (Function.update (Function.update J 0 false) i false) 0 true =
            Function.update J i false := by
          ext l
          by_cases hl0 : l = 0
          · subst hl0; simp [hne.symm, hJ0]
          · by_cases hli : l = i
            · subst hli; simp [hne]
            · simp [Function.update_of_ne hl0, Function.update_of_ne hli]
        have hpref : extPrefix (Function.update J 0 false) i + 1 = extPrefix J i := by
          have := extPrefix_update_of_lt J (show (0 : Fin m) < i from hi)
          simpa [hJ0] using this
        rw [hupd, mul_smul_comm, ← mul_assoc, ← map_mul, ← hTi_sub, ← hpref]
        exact zsmul_neg_one_pow_succ_cancel _ _
      · rw [if_neg (by tauto), if_neg (by tauto), mul_zero, add_zero]
    · rw [if_neg (by tauto), if_neg (by tauto), mul_zero, add_zero]
  calc
    _ = MvPolynomial.C (rT k q - 1) * y (Function.update J 0 false) +
          ((∑ i : Fin m, MvPolynomial.C (rT k q - 1) *
            (if 0 < i.val ∧ Function.update J 0 false i = true then
              ((-1 : ℤ) ^ extPrefix (Function.update J 0 false) i) •
                (MvPolynomial.C (rUi k q i.val) *
                  y (Function.update (Function.update (Function.update J 0 false) i false) 0 true))
            else 0)) +
          (∑ i : Fin m, if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) * y (Function.update J i false))
          else 0)) +
          (∑ i : Fin m, if 0 < i.val ∧ J i = false then
            ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * y (Function.update J i true))
          else 0) := by abel
    _ = _ := by rw [hcancel, add_zero]

private lemma dA1K_phiE_false (hmq : 2 ^ m = q + 1) (y : KSpace k m q) (J : Fin m → Bool)
    (hJ0f : J 0 = false) :
    dA1K (phiE y) J = phiE (dKPhiP y) J := by
  have hJ0 : ¬ J 0 = true := by simp [hJ0f]
  have hTi_sub (i : Fin m) : rTi k (q := q) i - 1 = (rT k q - 1) * rUi k q i.val :=
    (rT_sub_one_mul_rUi i.val).symm
  have hsplit0 : ∀ f : Fin m → PAlg k m q,
      ∑ i : Fin m, f i = f 0 + ∑ i : Fin m, if 0 < i.val then f i else 0 := by
    intro f
    rw [← Finset.add_sum_erase univ f (mem_univ (0 : Fin m))]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
      constructor
      · intro h; exact Nat.pos_of_ne_zero (fun hv => h (Fin.ext hv))
      · intro h heq; subst heq; simp at h
    · intro _ _; rfl
  dsimp [dA1K, phiE]
  rw [if_pos hJ0f, hsplit0]
  simp only [hJ0, ↓reduceIte, extPrefix_zero, pow_zero, one_zsmul, Function.update_self,
    Bool.true_eq_false, add_zero]
  have hdK0 : dKPhiP y J =
      MvPolynomial.C (rN k q) * MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ *
        y (Function.update J 0 true) +
      ∑ i : Fin m, if 0 < i.val ∧ J i = false then
        ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * y (Function.update J i true))
      else 0 := by
    dsimp [dKPhiP]; rw [if_neg hJ0]
  rw [hdK0]
  -- Expand LHS into 4 pieces: (wPoly 0 * y(J[0:=true])), (i>0, J i=true, base), (i>0, J i=true, double), (i>0, J i=false)
  have hLHS_split :
      (∑ i : Fin m, if 0 < i.val then
        if J i = true then
          ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) *
            (y (Function.update J i false) + if Function.update J i false 0 = false then
              ∑ l : Fin m, if 0 < l.val ∧ Function.update J i false l = true then
                ((-1 : ℤ) ^ extPrefix (Function.update J i false) l) •
                  (MvPolynomial.C (rUi k q l.val) *
                    y (Function.update (Function.update (Function.update J i false) l false) 0 true))
              else 0 else 0))
        else
          ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i *
            (y (Function.update J i true) + if Function.update J i true 0 = false then
              ∑ l : Fin m, if 0 < l.val ∧ Function.update J i true l = true then
                ((-1 : ℤ) ^ extPrefix (Function.update J i true) l) •
                  (MvPolynomial.C (rUi k q l.val) *
                    y (Function.update (Function.update (Function.update J i true) l false) 0 true))
              else 0 else 0))
      else 0) =
      (∑ i : Fin m, if 0 < i.val ∧ J i = true then
        ((-1 : ℤ) ^ extPrefix J i) • (MvPolynomial.C (rTi k i - 1) * y (Function.update J i false))
      else 0) +
      (∑ i : Fin m, ∑ l : Fin m,
        if 0 < i.val ∧ J i = true ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
          ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i false) l)) •
            (MvPolynomial.C (rT k q - 1) * MvPolynomial.C (rUi k q i.val) * MvPolynomial.C (rUi k q l.val) *
              y (Function.update (Function.update (Function.update J i false) l false) 0 true))
        else 0) +
      (∑ i : Fin m, if 0 < i.val ∧ J i = false then
        ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i * y (Function.update J i true))
      else 0) +
      (∑ i : Fin m, if 0 < i.val ∧ J i = false then
        MvPolynomial.C (rUi k q i.val) * wPoly k (q := q) i * y (Function.update J 0 true)
      else 0) +
      (∑ i : Fin m, ∑ l : Fin m,
        if 0 < i.val ∧ J i = false ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
          ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i true) l)) •
            (MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) i *
              y (Function.update (Function.update (Function.update J i true) l false) 0 true))
        else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < i.val
    · have hne0 : (0 : Fin m) ≠ i := (Fin.ne_of_gt (show (0 : Fin m) < i from hi)).symm
      rw [if_pos hi, Function.update_of_ne hne0, Function.update_of_ne hne0, if_pos hJ0f, if_pos hJ0f]
      by_cases hJi : J i = true
      · simp only [hi, hJi, Bool.true_eq_false, true_and, false_and, and_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        by_cases hli : l = i
        · subst hli; simp [Function.update_self]
        · rw [Function.update_of_ne hli]
          by_cases hl : 0 < l.val ∧ J l = true
          · simp only [hl.1, hl.2, hli, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            rw [mul_smul_comm, zsmul_neg_one_pow_mul, hTi_sub, map_mul]
            congr 1; ring
          · have hnot : ¬ (0 < l.val ∧ l ≠ i ∧ J l = true) := fun ⟨h1, _, h3⟩ => hl ⟨h1, h3⟩
            rw [if_neg hl, if_neg hnot, mul_zero, smul_zero]
      · have hJif : J i = false := Bool.eq_false_of_not_eq_true hJi
        simp only [hi, hJif, Bool.false_eq_true, true_and, false_and, and_false, ↓reduceIte,
          Finset.sum_const_zero, zero_add, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
        rw [add_assoc]
        congr 1
        -- Split the l-sum into l = i and l ≠ i
        rw [← Finset.add_sum_erase univ _ (mem_univ i)]
        have hli_term :
            ((-1 : ℤ) ^ extPrefix J i) • (wPoly k (q := q) i *
              (if 0 < i.val ∧ Function.update J i true i = true then
                ((-1 : ℤ) ^ extPrefix (Function.update J i true) i) •
                  (MvPolynomial.C (rUi k q i.val) *
                    y (Function.update (Function.update (Function.update J i true) i false) 0 true))
              else 0)) =
            MvPolynomial.C (rUi k q i.val) * wPoly k (q := q) i * y (Function.update J 0 true) := by
          rw [Function.update_self, if_pos ⟨hi, rfl⟩, extPrefix_update_eq, mul_smul_comm,
            zsmul_neg_one_pow_cancel]
          have hupd : Function.update (Function.update (Function.update J i true) i false) 0 true =
              Function.update J 0 true := by
            ext l
            by_cases hl0 : l = 0
            · subst hl0; simp
            · by_cases hli : l = i
              · subst hli; simp [hne0.symm, hJif]
              · simp [Function.update_of_ne hl0, Function.update_of_ne hli]
          rw [hupd]; ring
        rw [hli_term]
        congr 1
        rw [← Finset.sum_erase_add univ _ (mem_univ i)]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro l hl_mem
        have hli : l ≠ i := Finset.ne_of_mem_erase hl_mem
        rw [Function.update_of_ne hli]
        by_cases hl : 0 < l.val ∧ J l = true
        · simp only [hl.1, hl.2, hli, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          rw [mul_smul_comm, zsmul_neg_one_pow_mul]
          congr 1; ring
        · have hnot : ¬ (0 < l.val ∧ l ≠ i ∧ J l = true) := fun ⟨h1, _, h3⟩ => hl ⟨h1, h3⟩
          rw [if_neg hl, if_neg hnot, mul_zero, smul_zero]
    · simp [hi]
  -- The antisymmetric double sum vanishes!
  have hanti :
      (∑ i : Fin m, ∑ l : Fin m,
        if 0 < i.val ∧ J i = true ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
          ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i false) l)) •
            (MvPolynomial.C (rT k q - 1) * MvPolynomial.C (rUi k q i.val) * MvPolynomial.C (rUi k q l.val) *
              y (Function.update (Function.update (Function.update J i false) l false) 0 true))
        else 0) = 0 := by
    let F : Fin m → Fin m → PAlg k m q := fun i l =>
      if 0 < i.val ∧ J i = true ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
        ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i false) l)) •
          (MvPolynomial.C (rT k q - 1) * MvPolynomial.C (rUi k q i.val) * MvPolynomial.C (rUi k q l.val) *
            y (Function.update (Function.update (Function.update J i false) l false) 0 true))
      else 0
    change ∑ i : Fin m, ∑ l : Fin m, F i l = 0
    have hsym : ∀ i l : Fin m, F i l + F l i = 0 := by
      intro i l
      dsimp [F]
      by_cases h : 0 < i.val ∧ J i = true ∧ 0 < l.val ∧ l ≠ i ∧ J l = true
      · rcases h with ⟨hi, hJi, hl, hli, hJl⟩
        rw [if_pos ⟨hi, hJi, hl, hli, hJl⟩, if_pos ⟨hl, hJl, hi, hli.symm, hJi⟩]
        have hcomm : Function.update (Function.update J i false) l false =
            Function.update (Function.update J l false) i false :=
          Function.update_comm hli.symm false false J
        have hmul : (MvPolynomial.C (σ := Fin m) (rT k q - 1) * MvPolynomial.C (rUi k q l.val) * MvPolynomial.C (rUi k q i.val) : PAlg k m q) =
            MvPolynomial.C (rT k q - 1) * MvPolynomial.C (rUi k q i.val) * MvPolynomial.C (rUi k q l.val) := by
          ring
        rw [hcomm, hmul, ← add_zsmul, neg_one_pow_sign_antisym J hli.symm hJi hJl, zero_zsmul]
      · have h' : ¬ (0 < l.val ∧ J l = true ∧ 0 < i.val ∧ i ≠ l ∧ J i = true) := by
          rintro ⟨hl, hJl, hi, hil, hJi⟩
          exact h ⟨hi, hJi, hl, hil.symm, hJl⟩
        rw [if_neg h, if_neg h', add_zero]
    -- Wait: in char 2 we can't divide by 2! Pair (i < l) and (l < i) instead!
    have hdiag : ∀ i : Fin m, F i i = 0 := fun i => by simp [F]
    have hsplit_pair : ∑ i : Fin m, ∑ l : Fin m, F i l =
        (∑ i : Fin m, ∑ l : Fin m, if i < l then F i l else 0) +
        (∑ i : Fin m, ∑ l : Fin m, if l < i then F i l else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro l _
      rcases lt_trichotomy i l with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [hdiag]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]
    rw [hsplit_pair, Finset.sum_comm (f := fun i l => if l < i then F i l else 0)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro l _
    split_ifs
    · exact hsym i l
    · exact add_zero 0
  -- Expand RHS similarly
  have hRHS_split :
      (∑ l : Fin m, if 0 < l.val ∧ J l = true then
        ((-1 : ℤ) ^ extPrefix J l) • (MvPolynomial.C (rUi k q l.val) *
          dKPhiP y (Function.update (Function.update J l false) 0 true))
      else 0) =
      (∑ l : Fin m, if 0 < l.val ∧ J l = true then
        ((-1 : ℤ) ^ extPrefix J l) • (MvPolynomial.C (rTi k l - 1) * y (Function.update J l false))
      else 0) +
      (∑ l : Fin m, if 0 < l.val ∧ J l = true then
        -(MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) l * y (Function.update J 0 true))
      else 0) +
      (∑ l : Fin m, ∑ i : Fin m,
        if 0 < i.val ∧ J i = false ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
          ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i true) l)) •
            (MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) i *
              y (Function.update (Function.update (Function.update J i true) l false) 0 true))
        else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : 0 < l.val ∧ J l = true
    · rcases hl with ⟨hl0, hJl⟩
      have hne0 : l ≠ 0 := Fin.ne_of_gt (show (0 : Fin m) < l from hl0)
      dsimp [dKPhiP]
      simp only [hl0, hJl, and_self, ↓reduceIte, Function.update_self, mul_add, smul_add,
        Finset.mul_sum, Finset.smul_sum]
      rw [add_assoc]
      congr 1
      · have hupd : Function.update (Function.update (Function.update J l false) 0 true) 0 false =
            Function.update J l false := by
          ext r
          by_cases hr0 : r = 0
          · subst hr0; simp [hne0.symm, hJ0f]
          · by_cases hrl : r = l
            · subst hrl; simp [hne0]
            · simp [Function.update_of_ne hr0, Function.update_of_ne hrl]
        rw [hupd, ← mul_assoc, ← map_mul, mul_comm (rUi k q l.val), ← hTi_sub]
      · -- Split i-sum into i = l and i ≠ l
        rw [← Finset.add_sum_erase univ _ (mem_univ l)]
        have hil_term :
            ((-1 : ℤ) ^ extPrefix J l) • (MvPolynomial.C (rUi k q l.val) *
              (if 0 < l.val ∧ Function.update (Function.update J l false) 0 true l = false then
                ((-1 : ℤ) ^ extPrefix (Function.update (Function.update J l false) 0 true) l) •
                  (wPoly k (q := q) l * y (Function.update (Function.update (Function.update J l false) 0 true) l true))
              else 0)) =
            -(MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) l * y (Function.update J 0 true)) := by
          rw [Function.update_of_ne hne0, Function.update_self, if_pos ⟨hl0, rfl⟩]
          have hupd : Function.update (Function.update (Function.update J l false) 0 true) l true =
              Function.update J 0 true := by
            ext r
            by_cases hrl : r = l
            · subst hrl; simp [hne0, hJl]
            · by_cases hr0 : r = 0
              · subst hr0; simp [hne0.symm]
              · simp [Function.update_of_ne hrl, Function.update_of_ne hr0]
          have hpref : extPrefix (Function.update (Function.update J l false) 0 true) l =
              extPrefix J l + 1 := by
            have h := extPrefix_update_of_lt (Function.update J l false) (show (0 : Fin m) < l from hl0)
            rw [Function.update_of_ne hne0.symm, hJ0f] at h
            simpa [extPrefix_update_eq] using h
          rw [hupd, hpref, mul_smul_comm, zsmul_neg_one_pow_mul]
          have hexp : extPrefix J l + (extPrefix J l + 1) = 2 * extPrefix J l + 1 := by omega
          rw [hexp, pow_succ, Even.neg_one_pow (even_two_mul _), one_mul, neg_one_zsmul, mul_assoc]
        rw [hil_term]
        congr 1
        rw [← Finset.sum_erase_add univ _ (mem_univ l)]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro i hi_mem
        have hil : i ≠ l := Finset.ne_of_mem_erase hi_mem
        by_cases hi0 : 0 < i.val
        · have hine0 : i ≠ 0 := Fin.ne_of_gt (show (0 : Fin m) < i from hi0)
          rw [Function.update_of_ne hine0, Function.update_of_ne hil]
          by_cases hJi : J i = false
          · simp only [hi0, hJi, hl0, hJl, hil.symm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hupd : Function.update (Function.update (Function.update J l false) 0 true) i true =
                Function.update (Function.update (Function.update J i true) l false) 0 true := by
              ext r
              by_cases hr0 : r = 0
              · subst hr0; simp [hine0.symm, hne0.symm]
              · by_cases hri : r = i
                · subst hri; simp [hil, hine0]
                · by_cases hrl : r = l
                  · subst hrl; simp [hil.symm, hne0]
                  · simp [Function.update_of_ne hr0, Function.update_of_ne hri, Function.update_of_ne hrl]
            rw [hupd, mul_smul_comm, zsmul_neg_one_pow_mul,
              neg_one_pow_sign_swap_false_true J hJ0f hi0 hl0 hil hJi hJl, mul_assoc]
          · simp [hi0, hJi]
        · simp [hi0]
    · have hnot : ∀ i : Fin m, ¬ (0 < i.val ∧ J i = false ∧ 0 < l.val ∧ l ≠ i ∧ J l = true) := by
        intro i ⟨_, _, hl0, _, hJl⟩; exact hl ⟨hl0, hJl⟩
      simp only [hl, ↓reduceIte, hnot, Finset.sum_const_zero, add_zero]
  -- Combine telescoping identity!
  have htele :
      MvPolynomial.C (rN k q) * MvPolynomial.X ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ *
        y (Function.update J 0 true) +
      (∑ l : Fin m, if 0 < l.val ∧ J l = true then
        -(MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) l * y (Function.update J 0 true))
      else 0) =
      wPoly k (q := q) 0 * y (Function.update J 0 true) +
      (∑ i : Fin m, if 0 < i.val ∧ J i = false then
        MvPolynomial.C (rUi k q i.val) * wPoly k (q := q) i * y (Function.update J 0 true)
      else 0) := by
    rw [← wPoly_telescoping hmq, Finset.sum_mul, hsplit0]
    simp only [Fin.val_zero, rUi_zero, map_one, one_mul]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < i.val
    · cases hJi : J i <;> simp [hi]
    · simp [hi]
  rw [hLHS_split, hanti, add_zero, hRHS_split]
  rw [Finset.sum_comm (f := fun l i =>
    if 0 < i.val ∧ J i = false ∧ 0 < l.val ∧ l ≠ i ∧ J l = true then
      ((-1 : ℤ) ^ (extPrefix J i + extPrefix (Function.update J i true) l)) •
        (MvPolynomial.C (rUi k q l.val) * wPoly k (q := q) i *
          y (Function.update (Function.update (Function.update J i true) l false) 0 true))
    else 0)]
  have hab : ∀ (a t1 t3 t4 t5 f g : PAlg k m q),
      f + g = a + t4 →
      a + (t1 + t3 + t4 + t5) = (f + t3) + (t1 + g + t5) := by
    intro a t1 t3 t4 t5 f g h
    calc a + (t1 + t3 + t4 + t5)
        = (a + t4) + (t1 + t3 + t5) := by abel
      _ = (f + g) + (t1 + t3 + t5) := by rw [h]
      _ = (f + t3) + (t1 + g + t5) := by abel
  exact hab _ _ _ _ _ _ _ htele


lemma dA1K_phiE (hmq : 2 ^ m = q + 1) (y : KSpace k m q) :
    dA1K (phiE y) = phiE (dKPhiP y) := by
  funext J
  cases hJ0 : J 0
  · exact dA1K_phiE_false hmq y J hJ0
  · exact dA1K_phiE_true y J hJ0

lemma phiPK_psiPK (hm : 2 ≤ m) (x : KSpace k m q) : phiPK (psiPK x) = x := by
  funext J
  exact congrArg (fun f => f (x J)) (phiP_comp_psiP (k := k) (m := m) (q := q) hm)

lemma psiPK_phiPK (hm : 2 ≤ m) (x : KSpace k m q) : psiPK (phiPK x) = x := by
  funext J
  exact congrArg (fun f => f (x J)) (psiP_comp_phiP (k := k) (m := m) (q := q) hm)

lemma phiPK_add (x y : KSpace k m q) : phiPK (x + y) = phiPK x + phiPK y := by
  funext J; exact map_add _ _ _

lemma psiPK_add (x y : KSpace k m q) : psiPK (x + y) = psiPK x + psiPK y := by
  funext J; exact map_add _ _ _

lemma phiE_add (x y : KSpace k m q) : phiE (x + y) = phiE x + phiE y := by
  funext J
  dsimp [phiE]
  by_cases hJ0 : J 0 = false
  · simp only [hJ0, ↓reduceIte]
    have hsum : ∑ i : Fin m,
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) *
              (x (Function.update (Function.update J i false) 0 true) +
                y (Function.update (Function.update J i false) 0 true)))
        else 0) =
        (∑ i : Fin m,
          if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
          else 0) +
        (∑ i : Fin m,
          if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) * y (Function.update (Function.update J i false) 0 true))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      split_ifs
      · rw [mul_add, smul_add]
      · rw [add_zero]
    rw [hsum]
    have hab : ∀ a b c d : PAlg k m q, (a + b) + (c + d) = (a + c) + (b + d) :=
      fun _ _ _ _ => by abel
    exact hab _ _ _ _
  · simp [hJ0]

lemma psiE_add (x y : KSpace k m q) : psiE (x + y) = psiE x + psiE y := by
  funext J
  dsimp [psiE]
  by_cases hJ0 : J 0 = false
  · simp only [hJ0, ↓reduceIte]
    have hsum : ∑ i : Fin m,
        (if 0 < i.val ∧ J i = true then
          ((-1 : ℤ) ^ extPrefix J i) •
            (MvPolynomial.C (rUi k q i.val) *
              (x (Function.update (Function.update J i false) 0 true) +
                y (Function.update (Function.update J i false) 0 true)))
        else 0) =
        (∑ i : Fin m,
          if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
          else 0) +
        (∑ i : Fin m,
          if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) * y (Function.update (Function.update J i false) 0 true))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      split_ifs
      · rw [mul_add, smul_add]
      · rw [add_zero]
    rw [hsum]
    have hab : ∀ a b c d : PAlg k m q, (a + b) - (c + d) = (a - c) + (b - d) :=
      fun _ _ _ _ => by abel
    exact hab _ _ _ _
  · simp [hJ0]

lemma kHomog_iff_isHomogeneous {n : ℕ} {x : KSpace k m q} :
    KHomog n x ↔ ∀ J : Fin m → Bool,
      (x J = 0) ∨ (extDeg J ≤ n ∧ Even (n - extDeg J) ∧ (x J).IsHomogeneous ((n - extDeg J) / 2)) := by
  constructor
  · intro hx J
    by_cases h0 : x J = 0
    · exact Or.inl h0
    · right
      have hne : (x J).support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; apply h0
        exact MvPolynomial.support_eq_empty.mp hemp
      obtain ⟨c₀, hc₀⟩ := hne
      have hd₀ := hx J c₀ hc₀
      refine ⟨by omega, ⟨c₀.degree, by omega⟩, ?_⟩
      intro c hc
      have hdc := hx J c (MvPolynomial.mem_support_iff.mpr hc)
      have hdeg_eq : c.degree = (n - extDeg J) / 2 := by omega
      rw [Finsupp.degree_apply] at hdeg_eq
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg_eq
  · intro h J c hc
    rcases h J with h0 | ⟨hle, ⟨t, ht⟩, hhom⟩
    · rw [h0] at hc; simp at hc
    · have hdeg := hhom (MvPolynomial.mem_support_iff.mp hc)
      have hdeg' : c.degree = (n - extDeg J) / 2 := by
        rw [Finsupp.degree_apply]
        simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      omega

lemma phiPK_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog n x) : KHomog n (phiPK x) := by
  rw [kHomog_iff_isHomogeneous] at hx ⊢
  intro J
  rcases hx J with h0 | ⟨hle, hev, hhom⟩
  · left; simp [phiPK, h0]
  · right; exact ⟨hle, hev, phiP_isHomogeneous hhom⟩

lemma psiPK_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog n x) : KHomog n (psiPK x) := by
  rw [kHomog_iff_isHomogeneous] at hx ⊢
  intro J
  rcases hx J with h0 | ⟨hle, hev, hhom⟩
  · left; simp [psiPK, h0]
  · right; exact ⟨hle, hev, psiP_isHomogeneous hhom⟩

private lemma extDeg_swap_zero {J : Fin m → Bool} {i : Fin m}
    (hi : 0 < i.val) (hJ0 : J 0 = false) (hJi : J i = true) :
    extDeg (Function.update (Function.update J i false) 0 true) = extDeg J := by
  have hne : (0 : Fin m) ≠ i := (Fin.ne_of_gt (show (0 : Fin m) < i from hi)).symm
  have h1 := extDeg_update_true (Function.update J i false) 0 (by rw [Function.update_of_ne hne]; exact hJ0)
  have h2 := extDeg_update_false J i hJi
  omega

private lemma support_C_mul_subset (r : RAlg k q) (p : PAlg k m q) :
    (MvPolynomial.C r * p).support ⊆ p.support := by
  intro c hc
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hc
  rw [MvPolynomial.mem_support_iff]
  intro h0; apply hc; rw [h0, mul_zero]

private lemma mvPoly_support_sum {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → PAlg k m q) {c : Fin m →₀ ℕ} (hc : c ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, c ∈ (f i).support := by
  induction s using Finset.induction with
  | empty => simp at hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hc
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hci⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hci⟩

lemma phiE_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog n x) : KHomog n (phiE x) := by
  intro J c hc
  dsimp [phiE] at hc
  have hmem := Finsupp.support_add hc
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact hx J c h1
  · by_cases hJ0 : J 0 = false
    · rw [if_pos hJ0] at h2
      rcases mvPoly_support_sum Finset.univ _ h2 with ⟨i, _, hci⟩
      by_cases hi : 0 < i.val ∧ J i = true
      · rw [if_pos hi] at hci
        have hci1 : c ∈ (MvPolynomial.C (rUi k q i.val) *
            x (Function.update (Function.update J i false) 0 true)).support :=
          Finsupp.support_smul hci
        have hci2 := support_C_mul_subset _ _ hci1
        have hdeg := hx _ c hci2
        rwa [extDeg_swap_zero hi.1 hJ0 hi.2] at hdeg
      · rw [if_neg hi] at hci; simp at hci
    · rw [if_neg hJ0] at h2; simp at h2

lemma psiE_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog n x) : KHomog n (psiE x) := by
  intro J c hc
  dsimp [psiE] at hc
  have hmem := Finsupp.support_sub hc
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact hx J c h1
  · by_cases hJ0 : J 0 = false
    · rw [if_pos hJ0] at h2
      rcases mvPoly_support_sum Finset.univ _ h2 with ⟨i, _, hci⟩
      by_cases hi : 0 < i.val ∧ J i = true
      · rw [if_pos hi] at hci
        have hci1 : c ∈ (MvPolynomial.C (rUi k q i.val) *
            x (Function.update (Function.update J i false) 0 true)).support :=
          Finsupp.support_smul hci
        have hci2 := support_C_mul_subset _ _ hci1
        have hdeg := hx _ c hci2
        rwa [extDeg_swap_zero hi.1 hJ0 hi.2] at hdeg
      · rw [if_neg hi] at hci; simp at hci
    · rw [if_neg hJ0] at h2; simp at h2

noncomputable def hA1K (x : KSpace k m q) : KSpace k m q :=
  phiE (phiPK (hK (psiPK (psiE x))))

lemma hA1K_add (x y : KSpace k m q) : hA1K (x + y) = hA1K x + hA1K y := by
  dsimp [hA1K]
  rw [psiE_add, psiPK_add, hK_add, phiPK_add, phiE_add]

lemma hA1K_homog {n : ℕ} {x : KSpace k m q} (hx : KHomog (n + 1) x) :
    KHomog n (hA1K x) :=
  phiE_homog (phiPK_homog (hK_homog (psiPK_homog (psiE_homog hx))))

lemma dA1K_conj (hm : 2 ≤ m) (hmq : 2 ^ m = q + 1) (x : KSpace k m q) :
    dA1K x = phiE (phiPK (dK (psiPK (psiE x)))) := by
  calc
    dA1K x = dA1K (phiE (phiPK (psiPK (psiE x)))) := by rw [phiPK_psiPK hm, phiE_psiE]
    _ = phiE (dKPhiP (phiPK (psiPK (psiE x)))) := dA1K_phiE hmq _
    _ = phiE (phiPK (dK (psiPK (psiE x)))) := by rw [phiPK_dK]

lemma dA1K_hA1K_add_hA1K_dA1K_pos (hm : 2 ≤ m) (hmq : 2 ^ m = q + 1) {n : ℕ} {x : KSpace k m q}
    (hx : KHomog (n + 1) x) :
    dA1K (hA1K x) + hA1K (dA1K x) = x := by
  have hy : KHomog (n + 1) (psiPK (psiE x)) := psiPK_homog (psiE_homog hx)
  have h0 : ((psiPK (psiE x)) (fun _ => false)).coeff 0 = 0 := by
    by_contra hne
    have hmem : (0 : Fin m →₀ ℕ) ∈ ((psiPK (psiE x)) (fun _ => false)).support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hdeg := hy (fun _ => false) 0 hmem
    have hext : extDeg (fun _ : Fin m => false) = 0 := by simp [extDeg]
    rw [hext, map_zero] at hdeg
    omega
  have hdk := dK_hK_add_hK_dK (psiPK (psiE x))
  rw [h0] at hdk
  have hcoeff0 : ((0 : RAlg k q).coeff 0) = 0 := rfl
  rw [hcoeff0, zero_smul, kSingle_zero, sub_zero] at hdk
  calc
    dA1K (hA1K x) + hA1K (dA1K x)
        = phiE (phiPK (dK (psiPK (psiE (phiE (phiPK (hK (psiPK (psiE x))))))))) +
          phiE (phiPK (hK (psiPK (psiE (phiE (phiPK (dK (psiPK (psiE x))))))))) := by
          dsimp [hA1K]; rw [dA1K_conj hm hmq, dA1K_conj hm hmq]
    _ = phiE (phiPK (dK (hK (psiPK (psiE x))) + hK (dK (psiPK (psiE x))))) := by
          rw [psiE_phiE, psiPK_phiPK hm, psiE_phiE, psiPK_phiPK hm, ← phiE_add, ← phiPK_add]
    _ = phiE (phiPK (psiPK (psiE x))) := by rw [hdk]
    _ = x := by rw [phiPK_psiPK hm, phiE_psiE]

lemma hA1K_dA1K_zero (hm : 2 ≤ m) (hmq : 2 ^ m = q + 1) {x : KSpace k m q} (hx : KHomog 0 x) :
    hA1K (dA1K x) = x - kSingle (fun _ => false) 0 ((((x (fun _ => false)).coeff 0).coeff 0) • rN k q) := by
  have hpsiE : psiE x = x := by
    funext J
    dsimp [psiE]
    by_cases hJ0 : J 0 = false
    · rw [if_pos hJ0]
      have hzero : ∑ i : Fin m,
          (if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) * x (Function.update (Function.update J i false) 0 true))
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        split_ifs with hi
        · have hx0 : x (Function.update (Function.update J i false) 0 true) = 0 := by
            apply MvPolynomial.support_eq_empty.mp
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            have hdeg := hx _ c hc
            have h1 : 1 ≤ extDeg (Function.update (Function.update J i false) 0 true) := by
              rw [extDeg_swap_zero hi.1 hJ0 hi.2]
              dsimp [extDeg]
              have hmem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
              have := Finset.single_le_sum (f := fun l : Fin m => if J l = true then 1 else 0)
                (fun _ _ => Nat.zero_le _) hmem
              simpa [hi.2] using this
            omega
          rw [hx0, mul_zero, smul_zero]
        · rfl
      rw [hzero, sub_zero]
    · rw [if_neg hJ0, sub_zero]
  have hx_supp : ∀ J, J ≠ (fun _ => false) → x J = 0 := by
    intro J hJ
    apply MvPolynomial.support_eq_empty.mp
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hdeg := hx J c hc
    have hex : ∃ i : Fin m, J i = true := by
      by_contra hall
      push_neg at hall
      apply hJ; ext i; exact Bool.eq_false_of_not_eq_true (hall i)
    rcases hex with ⟨i, hi⟩
    have h1 : 1 ≤ extDeg J := by
      dsimp [extDeg]
      have := Finset.single_le_sum (f := fun l : Fin m => if J l = true then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [hi] using this
    omega
  have hx0_const : x (fun _ => false) = MvPolynomial.C ((x (fun _ => false)).coeff 0) := by
    apply MvPolynomial.ext
    intro c
    by_cases hc : c = 0
    · subst hc; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hc)]
      by_contra hne
      have hdeg := hx (fun _ => false) c (MvPolynomial.mem_support_iff.mpr hne)
      have hcpos : 0 < c.degree := by
        rw [Finsupp.degree_apply]
        have hne_s : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
        rcases hne_s with ⟨i, hi⟩
        have hpos : 0 < c i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have := Finset.single_le_sum (f := fun l => c l) (fun _ _ => Nat.zero_le _) hi
        omega
      omega
  have hpsiPK : psiPK x = x := by
    funext J
    by_cases hJ : J = (fun _ => false)
    · subst hJ
      dsimp [psiPK]
      rw [hx0_const, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · simp [psiPK, hx_supp J hJ]
  have hhK0 : hK x = 0 := by
    have hx_eq : x = kSingle (fun _ => false) 0 ((x (fun _ => false)).coeff 0) := by
      funext J
      by_cases hJ : J = (fun _ => false)
      · subst hJ
        dsimp [kSingle]
        rw [if_pos rfl]
        exact hx0_const
      · simp [kSingle, hJ, hx_supp J hJ]
    rw [hx_eq, hK_kSingle]
    have hact : activeTail (0 : Fin m →₀ ℕ) (fun _ => false) = ⊥ := by
      rw [activeTail_eq_none_iff]; intro i _; simp
    simp [hKMono, hact]
  have hdk := dK_hK_add_hK_dK x
  rw [hhK0, dK_zero, zero_add] at hdk
  have hfix : ∀ r : RAlg k q,
      phiE (phiPK (kSingle (k := k) (m := m) (q := q) (fun _ => false) 0 r)) =
        kSingle (k := k) (m := m) (q := q) (fun _ => false) 0 r := by
    intro r
    have h1 : phiPK (kSingle (k := k) (m := m) (q := q) (fun _ => false) 0 r) =
        kSingle (k := k) (m := m) (q := q) (fun _ => false) 0 r := by
      funext J
      dsimp [phiPK, kSingle]
      split_ifs
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      · exact map_zero _
    rw [h1]
    funext J
    dsimp [phiE]
    by_cases hJ0 : J 0 = false
    · rw [if_pos hJ0]
      have hsum : ∑ i : Fin m,
          (if 0 < i.val ∧ J i = true then
            ((-1 : ℤ) ^ extPrefix J i) •
              (MvPolynomial.C (rUi k q i.val) *
                kSingle (fun _ => false) 0 r (Function.update (Function.update J i false) 0 true))
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        split_ifs
        · have hne : Function.update (Function.update J i false) 0 true ≠ (fun _ => false) := by
            intro h
            have := congrFun h 0
            simp at this
          simp [kSingle, hne]
        · rfl
      rw [hsum, add_zero]
    · rw [if_neg hJ0, add_zero]
  calc
    hA1K (dA1K x) = phiE (phiPK (hK (psiPK (psiE (phiE (phiPK (dK (psiPK (psiE x))))))))) := by
      dsimp [hA1K]; rw [dA1K_conj hm hmq]
    _ = phiE (phiPK (hK (dK x))) := by rw [psiE_phiE, psiPK_phiPK hm, hpsiE, hpsiPK]
    _ = phiE (phiPK (x - kSingle (fun _ => false) 0 ((((x (fun _ => false)).coeff 0).coeff 0) • rN k q))) := by
      rw [hdk]
    _ = phiE (phiPK x) - phiE (phiPK (kSingle (fun _ => false) 0 ((((x (fun _ => false)).coeff 0).coeff 0) • rN k q))) := by
      have hsub_phiPK : ∀ a b : KSpace k m q, phiPK (a - b) = phiPK a - phiPK b := fun a b => by
        funext J; exact map_sub _ _ _
      have hsub_phiE : ∀ a b : KSpace k m q, phiE (a - b) = phiE a - phiE b := fun a b => by
        have := phiE_add (a - b) b
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      rw [hsub_phiPK, hsub_phiE]
    _ = x - kSingle (fun _ => false) 0 ((((x (fun _ => false)).coeff 0).coeff 0) • rN k q) := by
      have hfx : phiE (phiPK x) = x := by
        calc
          phiE (phiPK x) = phiE (phiPK (psiPK x)) := by rw [hpsiPK]
          _ = phiE x := by rw [phiPK_psiPK hm]
          _ = phiE (psiE x) := by rw [hpsiE]
          _ = x := phiE_psiE x
      rw [hfx, hfix]

noncomputable def kSmul (c : k) (x : KSpace k m q) : KSpace k m q :=
  fun J => MvPolynomial.C (c • (1 : RAlg k q)) * x J

lemma kSmul_zero (c : k) : kSmul c (0 : KSpace k m q) = 0 := by
  funext J; simp [kSmul]

lemma kSmul_add (c : k) (x y : KSpace k m q) :
    kSmul c (x + y) = kSmul c x + kSmul c y := by
  funext J; simp [kSmul, mul_add]

lemma kSmul_zsmul (c : k) (z : ℤ) (x : KSpace k m q) :
    kSmul c (z • x) = z • kSmul c x := by
  funext J; change MvPolynomial.C (c • (1 : RAlg k q)) * (z • x J) = z • (MvPolynomial.C (c • (1 : RAlg k q)) * x J)
  rw [mul_smul_comm]

lemma kSmul_sum {α : Type} (s : Finset α) (c : k) (F : α → KSpace k m q) :
    kSmul c (∑ a ∈ s, F a) = ∑ a ∈ s, kSmul c (F a) := by
  funext J
  change MvPolynomial.C (c • (1 : RAlg k q)) * (∑ a ∈ s, F a) J = (∑ a ∈ s, kSmul c (F a)) J
  simp [kSmul, Finset.sum_apply, Finset.mul_sum]

lemma rEval0Single_smul (c : k) (r : RAlg k q) :
    rEval0Single (c • r) = c • rEval0Single r := by
  dsimp [rEval0Single]
  exact mul_smul c (r.coeff 0) _

lemma kSingle_smul (I : Fin m → Bool) (d : Fin m →₀ ℕ) (c : k) (r : RAlg k q) :
    kSingle I d (c • r) = kSmul c (kSingle I d r) := by
  funext J
  dsimp [kSingle, kSmul]
  split_ifs
  · rw [MvPolynomial.C_mul_monomial, smul_mul_assoc, one_mul]
  · simp

lemma hKMono_smul (I : Fin m → Bool) (d : Fin m →₀ ℕ) (c : k) (r : RAlg k q) :
    hKMono I d (c • r) = kSmul c (hKMono I d r) := by
  dsimp [hKMono]
  cases activeTail d I with
  | bot =>
    split_ifs <;> simp [rH0_smul, rEval0Single_smul, kSingle_smul, kSmul_zero]
  | coe j =>
    dsimp only
    split_ifs
    · exact (kSmul_zero c).symm
    · rw [kSingle_smul, kSmul_zsmul]

lemma hK_kSmul (c : k) (x : KSpace k m q) :
    hK (kSmul c x) = kSmul c (hK x) := by
  dsimp [hK]
  rw [kSmul_sum]
  apply Finset.sum_congr rfl
  intro I _
  have hce : AddMonoidAlgebra.coeffEquiv (kSmul c x I) =
      (AddMonoidAlgebra.coeffEquiv (x I)).mapRange (fun r => c • r) (smul_zero c) := by
    refine Finsupp.ext fun d => ?_
    rw [Finsupp.mapRange_apply]
    change MvPolynomial.coeff d (MvPolynomial.C (c • (1 : RAlg k q)) * x I) =
      c • MvPolynomial.coeff d (x I)
    rw [MvPolynomial.coeff_C_mul, smul_mul_assoc, one_mul]
  rw [hce, Finsupp.sum_mapRange_index (fun _ => hKMono_zero I _)]
  rw [Finsupp.sum, Finsupp.sum, kSmul_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact hKMono_smul I d c _

lemma phiPK_kSmul (c : k) (x : KSpace k m q) :
    phiPK (kSmul c x) = kSmul c (phiPK x) := by
  funext J
  dsimp [phiPK, kSmul]
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

lemma psiPK_kSmul (c : k) (x : KSpace k m q) :
    psiPK (kSmul c x) = kSmul c (psiPK x) := by
  funext J
  dsimp [psiPK, kSmul]
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

lemma phiE_kSmul (c : k) (x : KSpace k m q) :
    phiE (kSmul c x) = kSmul c (phiE x) := by
  funext J
  dsimp [phiE, kSmul]
  rw [mul_add]
  congr 1
  by_cases hJ0 : J 0 = false
  · simp only [hJ0, ↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    split_ifs
    · rw [mul_smul_comm, mul_left_comm]
    · simp
  · simp [hJ0]

lemma psiE_kSmul (c : k) (x : KSpace k m q) :
    psiE (kSmul c x) = kSmul c (psiE x) := by
  funext J
  dsimp [psiE, kSmul]
  rw [mul_sub]
  congr 1
  by_cases hJ0 : J 0 = false
  · simp only [hJ0, ↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    split_ifs
    · rw [mul_smul_comm, mul_left_comm]
    · simp
  · simp [hJ0]

lemma hA1K_kSmul (c : k) (x : KSpace k m q) :
    hA1K (kSmul c x) = kSmul c (hA1K x) := by
  dsimp [hA1K]
  rw [psiE_kSmul, psiPK_kSmul, hK_kSmul, phiPK_kSmul, phiE_kSmul]

end CoordChange

end OMA.P_mo_448220_c2.ExactOdd
end ExactOddWrap

namespace OMA.P_mo_448220_c2

section AlgWrap
open Finset Module CategoryTheory
open scoped BigOperators
-- ============================================================================
-- Section 1: Proven algebraic, combinatorial, and representation helpers
-- ============================================================================

theorem cyclicSize (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ 2 ^ (p - 1) - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  exact Nat.pow_card_sub_one_sub_one_mod_card hp (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hodd))

section Telescoping
variable {R : Type*} [CommRing R]

private def geom (T : R) (i : ℕ) : R := ∑ j ∈ range (2 ^ i), T ^ j

private theorem geom_succ (T : R) (i : ℕ) :
    geom T (i + 1) = geom T i * (T ^ (2 ^ i) + 1) := by
  unfold geom
  rw [pow_succ, mul_two, sum_range_add]
  simp_rw [pow_add, ← mul_sum]
  ring

theorem norm_telescoping (T : R) (b : ℕ → R) (m : ℕ) (hb : b m = b 0) :
    (∑ i ∈ range m, geom T i * ((T ^ (2 ^ i) + 1) * b (i + 1) - b i)) =
      T * (∑ j ∈ range (2 ^ m - 1), T ^ j) * b 0 := by
  have telescopes (n : ℕ) :
      (∑ i ∈ range n, geom T i * ((T ^ (2 ^ i) + 1) * b (i + 1) - b i)) =
        geom T n * b n - b 0 := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      rw [sum_range_succ, ih, geom_succ]
      ring
  rw [telescopes, hb]
  have hn : 2 ^ m = 2 ^ m - 1 + 1 := by
    have : 0 < 2 ^ m := by positivity
    omega
  have hgeom : geom T m = T * (∑ j ∈ range (2 ^ m - 1), T ^ j) + 1 := by
    unfold geom
    conv_lhs => rw [hn, sum_range_succ']
    simp_rw [pow_succ, ← sum_mul, pow_zero, mul_comm]
  rw [hgeom]
  ring

theorem norm_rotation (T : R) (q : ℕ) (hq : T ^ q = 1) :
    T * (∑ j ∈ Finset.range q, T ^ j) = ∑ j ∈ Finset.range q, T ^ j := by
  have h := geom_sum_mul T q
  rw [hq, sub_self, mul_sub, mul_one, mul_comm _ T] at h
  exact sub_eq_zero.mp h

end Telescoping

section MonomialMul
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def cross (a b : ι → ℕ) : ℕ :=
  ∑ ij ∈ (univ : Finset (ι × ι)), if ij.2 < ij.1 then a ij.1 * b ij.2 else 0

theorem cross_add_left (a b c : ι → ℕ) :
    cross (a + b) c = cross a c + cross b c := by
  unfold cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ij _
  split_ifs <;> simp [add_mul]

theorem cross_add_right (a b c : ι → ℕ) :
    cross a (b + c) = cross a b + cross a c := by
  unfold cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ij _
  split_ifs <;> simp [mul_add]

theorem cross_assoc (a b c : ι → ℕ) :
    cross a b + cross (a + b) c = cross b c + cross a (b + c) := by
  rw [cross_add_left, cross_add_right]
  omega

theorem cross_zero_left (b : ι → ℕ) : cross 0 b = 0 := by
  simp [cross]

theorem cross_zero_right (a : ι → ℕ) : cross a 0 = 0 := by
  simp [cross]

variable {W V R : Type*} [AddCommGroup W] [AddAction W V] [CommRing R]

def weight (w : ι → W) (a : ι → ℕ) : W := ∑ i, a i • w i

omit [LinearOrder ι] [AddAction W V] [CommRing R] in
theorem weight_add (w : ι → W) (a b : ι → ℕ) :
    weight w (a + b) = weight w a + weight w b := by
  simp [weight, add_nsmul, Finset.sum_add_distrib]

omit [LinearOrder ι] [AddAction W V] [CommRing R] in
theorem weight_zero (w : ι → W) : weight w 0 = 0 := by
  simp [weight]

def vmonoMul (w : ι → W) (a b : ι → ℕ) (f g : V → R) : V → R :=
  fun v => (-1 : R) ^ cross a b * (f v * g (weight w a +ᵥ v))

theorem vmonoMul_assoc (w : ι → W) (a b c : ι → ℕ) (f g h : V → R) :
    vmonoMul w (a + b) c (vmonoMul w a b f g) h =
      vmonoMul w a (b + c) f (vmonoMul w b c g h) := by
  funext v
  unfold vmonoMul
  rw [weight_add, add_comm (weight w a) (weight w b), add_vadd]
  calc
    _ = (-1 : R) ^ (cross a b + cross (a + b) c) *
          (f v * g (weight w a +ᵥ v) * h (weight w b +ᵥ (weight w a +ᵥ v))) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [cross_assoc, pow_add]
      ring

theorem vmonoMul_left_unit (w : ι → W) (a : ι → ℕ) (f : V → R) :
    vmonoMul w 0 a (fun _ => 1) f = f := by
  ext v
  simp [vmonoMul, cross_zero_left, weight_zero]

theorem vmonoMul_right_unit (w : ι → W) (a : ι → ℕ) (f : V → R) :
    vmonoMul w a 0 f (fun _ => 1) = f := by
  ext v
  simp [vmonoMul, cross_zero_right]

abbrev DegreeBasis (ι : Type*) [Fintype ι] (n : ℕ) :=
  {a : ι → ℕ // ∑ i, a i = n}

noncomputable def degreeBasisEmbedding (n : ℕ) : DegreeBasis ι n ↪ (ι → Fin (n + 1)) where
  toFun a i := ⟨a.val i, by
    have h := Finset.single_le_sum (f := a.val) (fun i _ => Nat.zero_le (a.val i))
      (Finset.mem_univ i)
    rw [a.property] at h
    omega⟩
  inj' := fun a b h => Subtype.ext <| funext fun i =>
    congrArg Fin.val (congrFun h i)

theorem degreeBasis_card_le (n : ℕ) (A : Type*) [Fintype A] :
    Nat.card (A × DegreeBasis ι n) ≤ Fintype.card A * (n + 1) ^ Fintype.card ι := by
  classical
  let e := degreeBasisEmbedding (ι := ι) n
  have := Finite.of_injective e e.injective
  let := Fintype.ofFinite (DegreeBasis ι n)
  have h := Fintype.card_le_of_injective e e.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_prod]
  apply Nat.mul_le_mul_left
  simpa using h

end MonomialMul

section VertexAction
variable {G C : Type} [Group G] [Group C]
variable (H : Subgroup G) (χ : H →* C)

abbrev Covariant : Type := {f : G → C // ∀ (x : G) (h : H), f (x * h) = f x * χ h}

instance : MulAction G (Covariant H χ) where
  smul g f := ⟨fun x => f.val (g⁻¹ * x), fun x h => by
    dsimp only
    rw [← mul_assoc, f.property]⟩
  one_smul f := Subtype.ext <| funext fun x => by
    change f.val ((1 : G)⁻¹ * x) = f.val x
    simp
  mul_smul g h f := Subtype.ext <| funext fun x => by
    change f.val ((g * h)⁻¹ * x) = f.val (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

theorem covariant_smul_apply (g : G) (f : Covariant H χ) (x : G) :
    (g • f).val x = f.val (g⁻¹ * x) := rfl

theorem covariant_ne_of_mem (hχ : Function.Injective χ) (g : G) (hg : g ∈ H) (hne : g ≠ 1)
    (f : Covariant H χ) : g • f ≠ f := by
  intro h
  have hvalue := congrArg (fun v : Covariant H χ => v.val g) h
  have hχg : χ ⟨g, hg⟩ = 1 := by
    apply mul_left_cancel (a := f.val 1)
    calc
      f.val 1 * χ ⟨g, hg⟩ = f.val g := by
        simpa using (f.property 1 ⟨g, hg⟩).symm
      _ = f.val 1 * 1 := by simpa [covariant_smul_apply] using hvalue.symm
  exact hne (congrArg Subtype.val (hχ (hχg.trans χ.map_one.symm)))

noncomputable def covariantEquiv : Covariant H χ ≃ (G ⧸ H → C) := by
  classical
  let q : G → G ⧸ H := QuotientGroup.mk
  let r (x : G) := (q x).out
  have hr (x : G) : q (r x) = q x := Quotient.out_eq _
  let t (x : G) : H := ⟨(r x)⁻¹ * x, QuotientGroup.eq.mp (hr x)⟩
  have hq (x : G) (h : H) : q (x * h) = q x := by
    apply Eq.symm
    exact QuotientGroup.eq.mpr (by simp)
  have ht (x : G) (h : H) : t (x * h) = t x * h := by
    apply Subtype.ext
    change (r (x * h))⁻¹ * (x * h) = ((r x)⁻¹ * x) * h
    rw [show r (x * h) = r x from congrArg Quotient.out (hq x h), mul_assoc]
  refine
    { toFun := fun f a => f.val a.out
      invFun := fun v => ⟨fun x => v (q x) * χ (t x), fun x h => by
        dsimp only
        rw [hq, ht, map_mul, mul_assoc]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext x
    change f.val (r x) * χ (t x) = f.val x
    rw [← f.property]
    simp [t]
  · intro v
    funext a
    change v (q a.out) * χ (t a.out) = v a
    have ha : q a.out = a := Quotient.out_eq _
    have ht1 : t a.out = 1 := by
      apply Subtype.ext
      change (r a.out)⁻¹ * a.out = 1
      change ((q a.out).out)⁻¹ * a.out = 1
      rw [ha, inv_mul_cancel]
    rw [ht1, map_one, mul_one, ha]

variable (p : ℕ) [Fact p.Prime]
variable (embedding : ∀ g : {g : G // orderOf g = p}, Subgroup.zpowers g.val →* C)

def vertexSpace : Type := ∀ g : {g : G // orderOf g = p},
  Covariant (Subgroup.zpowers g.val) (embedding g)

instance : MulAction G (vertexSpace p embedding) :=
  inferInstanceAs <| MulAction G (∀ g : {g : G // orderOf g = p}, Covariant _ (embedding g))

theorem vertexSpace_ne (hχ : ∀ g, Function.Injective (embedding g)) (g : G)
    (hg : orderOf g = p) (f : vertexSpace p embedding) : g • f ≠ f := by
  intro h
  let j : {g : G // orderOf g = p} := ⟨g, hg⟩
  have hne : g ≠ 1 := by
    intro he
    apply (Fact.out : p.Prime).ne_one
    simpa [he] using hg.symm
  exact covariant_ne_of_mem _ _ (hχ j) g (Subgroup.mem_zpowers g) hne (f j)
    (congrFun h j)

theorem exists_cyclic_embeddings [Finite G] (q : ℕ) [NeZero q] (hpq : p ∣ q) :
    ∃ embedding : ∀ g : {g : G // orderOf g = p},
        Subgroup.zpowers g.val →* Multiplicative (ZMod q),
      ∀ g, Function.Injective (embedding g) := by
  classical
  have hcard : Nat.card (Multiplicative (ZMod q)) = q := by
    change Nat.card (ZMod q) = q
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative (ZMod q)) p
    (by simpa only [hcard] using hpq)
  let iso (g : {g : G // orderOf g = p}) :
      Subgroup.zpowers g.val ≃* Subgroup.zpowers y :=
    mulEquivOfPrimeCardEq (p := p)
      ((Nat.card_zpowers _).trans g.property) ((Nat.card_zpowers _).trans hy)
  exact ⟨fun g => (Subgroup.zpowers y).subtype.comp (iso g).toMonoidHom,
    fun g => Subtype.val_injective.comp (iso g).injective⟩

end VertexAction

section Projectivity
universe u

theorem projective_of_orbitWeights {k G ι : Type} [Field k] [Group G] [Fintype G]
    [MulAction G ι] (P : Rep.{u} k G) (b : Basis ι k P)
    (hρ : ∀ g i, ∃ c : k, P.ρ g (b i) = c • b (g • i))
    (w : ι → k) (hw : ∀ i, ∑ g : G, w (g⁻¹ • i) = 1) :
    Projective P := by
  classical
  constructor
  intro E X f e he
  have hs := (Rep.epi_iff_surjective e).mp he
  have hb : ∀ i : ι, ∃ x : E, e.hom x = f.hom (b i) :=
    fun i => hs (f.hom (b i))
  choose lift hlift using hb
  let L : P →ₗ[k] E := b.constr k fun i => w i • lift i
  let J (g : G) : P →ₗ[k] E := E.ρ g ∘ₗ L ∘ₗ P.ρ g⁻¹
  let S : P →ₗ[k] E := ∑ g, J g
  have ρ_mul (A : Rep.{u} k G) (g h : G) (v : A) :
      A.ρ (g * h) v = A.ρ g (A.ρ h v) := by
    simp
  have hS (g : G) (v : P) : S (P.ρ g v) = E.ρ g (S v) := by
    simp only [S, LinearMap.sum_apply, map_sum]
    symm
    apply Fintype.sum_bijective (fun h => g * h) (Group.mulLeft_bijective g)
    intro h
    simp only [J, LinearMap.comp_apply, ← ρ_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one]
  let s : P ⟶ E := Rep.ofHom (S.intertwiningMap_of_isIntertwiningMap P.ρ E.ρ hS)
  refine ⟨s, Rep.hom_ext (Representation.IntertwiningMap.ext ?_)⟩
  refine b.ext ?_
  intro i
  change e.hom (S (b i)) = f.hom (b i)
  have hJ (g : G) : e.hom (J g (b i)) = w (g⁻¹ • i) • f.hom (b i) := by
    obtain ⟨c, hc⟩ := hρ g⁻¹ i
    have hinv : c • P.ρ g (b (g⁻¹ • i)) = b i := by
      rw [← map_smul, ← hc, ← ρ_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [J, LinearMap.comp_apply, Rep.hom_comm_apply, hc, map_smul,
      L, Basis.constr_basis, hlift]
    rw [← Rep.hom_comm_apply f, smul_comm c (w (g⁻¹ • i)), ← map_smul f.hom c, hinv]
  rw [show e.hom (S (b i)) = ∑ g, e.hom (J g (b i)) by simp [S]]
  simp only [hJ]
  rw [← sum_smul, hw, one_smul]

theorem exists_orbitWeights {k G ι : Type} [Field k] [Group G] [Fintype G]
    [MulAction G ι]
    (hcard : ∀ i : ι, (Nat.card (MulAction.stabilizer G i) : k) ≠ 0) :
    ∃ w : ι → k, ∀ i, ∑ g : G, w (g⁻¹ • i) = 1 := by
  classical
  let orbitClass : ι → MulAction.orbitRel.Quotient G ι := fun i => Quotient.mk (MulAction.orbitRel G ι) i
  let rep (i : ι) : ι := (orbitClass i).out
  have rep_smul (g : G) (i : ι) : rep (g • i) = rep i :=
    congrArg Quotient.out MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨fun i => if i = rep i then (Nat.card (MulAction.stabilizer G i) : k)⁻¹ else 0, ?_⟩
  intro i
  let j := rep i
  have hq : orbitClass j = orbitClass i := Quotient.out_eq _
  have hrel : MulAction.orbitRel G ι i j :=
    Quotient.exact hq.symm
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hrel
  have hweight (g : G) :
      (if g⁻¹ • i = rep (g⁻¹ • i) then
        (Nat.card (MulAction.stabilizer G (g⁻¹ • i)) : k)⁻¹ else 0) =
      (if g⁻¹ • i = j then (Nat.card (MulAction.stabilizer G j) : k)⁻¹ else 0) := by
    rw [rep_smul]
    change (if g⁻¹ • i = j then _ else _) = _
    split_ifs with h <;> simp [h]
  simp only [hweight, ← sum_filter, sum_const, nsmul_eq_mul]
  let fiber : Type := {g : G // g⁻¹ • i = j}
  have equiv : MulAction.stabilizer G j ≃ fiber :=
    { toFun := fun h => ⟨a * h, by
        rw [mul_inv_rev, mul_smul, ← ha, inv_smul_smul]
        exact (MulAction.stabilizer G j).inv_mem h.property⟩
      invFun := fun g => ⟨a⁻¹ * g, by
        change (a⁻¹ * (g : G)) • j = j
        have hh : (g : G) • j = i := by
          calc
            (g : G) • j = (g : G) • ((g : G)⁻¹ • i) :=
              congrArg (fun x : ι => (g : G) • x) g.property.symm
            _ = i := smul_inv_smul _ _
        rw [mul_smul, hh, ← ha, inv_smul_smul]⟩
      left_inv := fun h => Subtype.ext (by simp)
      right_inv := fun g => Subtype.ext (by simp) }
  have hsize : (univ.filter fun g : G => g⁻¹ • i = j).card =
      Nat.card (MulAction.stabilizer G j) := by
    calc
      _ = Nat.card fiber := by simp [fiber, Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = Nat.card (MulAction.stabilizer G j) := Nat.card_congr equiv.symm
  rw [hsize, mul_inv_cancel₀ (hcard j)]

theorem projective_of_free_prime_order {k G ι : Type} [Field k] [Group G] [Fintype G]
    [MulAction G ι] (P : Rep.{u} k G) (b : Basis ι k P) (p : ℕ) [Fact p.Prime] [CharP k p]
    (hρ : ∀ g i, ∃ c : k, P.ρ g (b i) = c • b (g • i))
    (hfree : ∀ (g : G) (i : ι), orderOf g = p → g • i ≠ i) :
    Projective P := by
  classical
  have hcard (i : ι) : (Nat.card (MulAction.stabilizer G i) : k) ≠ 0 := by
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff k p _).mp hz
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer G i) p hdvd
    exact hfree g i ((Subgroup.orderOf_coe g).trans hg) g.property
  obtain ⟨w, hw⟩ := exists_orbitWeights hcard
  exact projective_of_orbitWeights P b hρ w hw

end Projectivity

section GradedDiff
variable {S : Type*} [Ring S]

def gradedDiff (θ : S) (δ : S →+ S) (even : Bool) (a : S) : S :=
  (if even then θ * a - a * θ else θ * a + a * θ) + δ a

theorem gradedDiff_mul (θ : S) (δ : S →+ S) (evenA evenB : Bool) (a b : S)
    (hδ : δ (a * b) = δ a * b + if evenA then a * δ b else -(a * δ b)) :
    gradedDiff θ δ (evenA == evenB) (a * b) =
      gradedDiff θ δ evenA a * b +
        if evenA then a * gradedDiff θ δ evenB b else -(a * gradedDiff θ δ evenB b) := by
  cases evenA <;> cases evenB <;> simp [gradedDiff, hδ] <;> noncomm_ring

theorem gradedDiff_sq (θ : S) (δ : S →+ S) (even : Bool) (a : S)
    (hleft : δ (θ * a) = δ θ * a - θ * δ a)
    (hright : δ (a * θ) = δ a * θ + if even then a * δ θ else -(a * δ θ))
    (hθ : δ θ = -(θ * θ)) (hδ : δ (δ a) = 0) :
    gradedDiff θ δ (!even) (gradedDiff θ δ even a) = 0 := by
  cases even <;> simp [gradedDiff, hleft, hright, hθ, hδ] <;> noncomm_ring

end GradedDiff


section TotalAlgSection

variable {ι W V k : Type} [Fintype ι] [LinearOrder ι]
  [AddCommGroup W] [AddAction W V] [Field k]

structure TotalAlg (w : ι → W) (V k : Type) [Zero k] where
  toFinsupp : (ι → ℕ) →₀ (V → k)

omit [Fintype ι] [LinearOrder ι] [AddCommGroup W] [AddAction W V] [Field k] in
lemma TotalAlg.ext [Zero k] {w : ι → W} {x y : TotalAlg w V k} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

noncomputable instance (w : ι → W) : AddCommGroup (TotalAlg w V k) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  add_assoc x y z := TotalAlg.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add x := TotalAlg.ext (zero_add _)
  add_zero x := TotalAlg.ext (add_zero _)
  neg x := ⟨-x.toFinsupp⟩
  neg_add_cancel x := TotalAlg.ext (neg_add_cancel _)
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  sub_eq_add_neg x y := TotalAlg.ext (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.toFinsupp⟩
  nsmul_zero x := TotalAlg.ext (zero_nsmul _)
  nsmul_succ n x := TotalAlg.ext (succ_nsmul _ _)
  zsmul n x := ⟨n • x.toFinsupp⟩
  zsmul_zero' x := TotalAlg.ext (zero_zsmul _)
  zsmul_succ' n x := TotalAlg.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := TotalAlg.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  add_comm x y := TotalAlg.ext (add_comm _ _)

noncomputable instance (w : ι → W) : Module k (TotalAlg w V k) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul x := TotalAlg.ext (one_smul _ _)
  mul_smul c d x := TotalAlg.ext (mul_smul _ _ _)
  smul_zero c := TotalAlg.ext (smul_zero _)
  smul_add c x y := TotalAlg.ext (smul_add _ _ _)
  add_smul c d x := TotalAlg.ext (add_smul _ _ _)
  zero_smul x := TotalAlg.ext (zero_smul k _)

noncomputable def TotalAlg.single (w : ι → W) (a : ι → ℕ) (f : V → k) : TotalAlg w V k :=
  ⟨Finsupp.single a f⟩

lemma TotalAlg.single_zero (w : ι → W) (a : ι → ℕ) : TotalAlg.single w a (0 : V → k) = 0 :=
  TotalAlg.ext (Finsupp.single_zero a)

lemma TotalAlg.single_add (w : ι → W) (a : ι → ℕ) (f g : V → k) :
    TotalAlg.single w a (f + g) = TotalAlg.single w a f + TotalAlg.single w a g :=
  TotalAlg.ext (Finsupp.single_add a f g)

lemma TotalAlg.single_smul (w : ι → W) (a : ι → ℕ) (c : k) (f : V → k) :
    TotalAlg.single w a (c • f) = c • TotalAlg.single w a f :=
  TotalAlg.ext (Finsupp.smul_single c a f).symm

noncomputable def TotalAlg.mulFun (w : ι → W) (x y : TotalAlg w V k) : TotalAlg w V k :=
  ⟨x.toFinsupp.sum fun a f => y.toFinsupp.sum fun b g =>
    Finsupp.single (a + b) (vmonoMul w a b f g)⟩

lemma TotalAlg.mulFun_single (w : ι → W) (a b : ι → ℕ) (f g : V → k) :
    TotalAlg.mulFun w (TotalAlg.single w a f) (TotalAlg.single w b g) =
      TotalAlg.single w (a + b) (vmonoMul w a b f g) := by
  apply TotalAlg.ext
  dsimp [TotalAlg.mulFun, TotalAlg.single]
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    have hv : vmonoMul w a b f 0 = 0 := by ext v; simp [vmonoMul]
    rw [hv, Finsupp.single_zero]
  · have hv : ∀ b g, vmonoMul w a b (0 : V → k) g = 0 := fun b g => by
      funext v; simp [vmonoMul]
    rw [Finsupp.sum_single_index]
    · rw [hv, Finsupp.single_zero]
    · rw [hv, Finsupp.single_zero]

lemma TotalAlg.mulFun_add_left (w : ι → W) (x₁ x₂ y : TotalAlg w V k) :
    TotalAlg.mulFun w (x₁ + x₂) y = TotalAlg.mulFun w x₁ y + TotalAlg.mulFun w x₂ y := by
  apply TotalAlg.ext
  change (x₁.toFinsupp + x₂.toFinsupp).sum (fun a f => y.toFinsupp.sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g)) =
    (x₁.toFinsupp.sum fun a f => y.toFinsupp.sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g)) +
    (x₂.toFinsupp.sum fun a f => y.toFinsupp.sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g))
  rw [Finsupp.sum_add_index']
  · intro a
    dsimp [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro b _
    have hv : vmonoMul w a b 0 (y.toFinsupp b) = 0 := by ext v; simp [vmonoMul]
    rw [hv, Finsupp.single_zero]
  · intro a f₁ f₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro b _
    rw [← Finsupp.single_add]
    congr 1
    ext v; simp [vmonoMul, add_mul, mul_add]

lemma TotalAlg.mulFun_add_right (w : ι → W) (x y₁ y₂ : TotalAlg w V k) :
    TotalAlg.mulFun w x (y₁ + y₂) = TotalAlg.mulFun w x y₁ + TotalAlg.mulFun w x y₂ := by
  apply TotalAlg.ext
  change x.toFinsupp.sum (fun a f => (y₁.toFinsupp + y₂.toFinsupp).sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g)) =
    (x.toFinsupp.sum fun a f => y₁.toFinsupp.sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g)) +
    (x.toFinsupp.sum fun a f => y₂.toFinsupp.sum fun b g =>
      Finsupp.single (a + b) (vmonoMul w a b f g))
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.sum_add_index']
  · intro b
    have hv : vmonoMul w a b (x.toFinsupp a) 0 = 0 := by ext v; simp [vmonoMul]
    rw [hv, Finsupp.single_zero]
  · intro b g₁ g₂
    rw [← Finsupp.single_add]
    congr 1
    ext v; simp [vmonoMul, mul_add]

lemma TotalAlg.mulFun_zero_left (w : ι → W) (y : TotalAlg w V k) :
    TotalAlg.mulFun w 0 y = 0 := by
  apply TotalAlg.ext
  change (0 : (ι → ℕ) →₀ (V → k)).sum (fun a f => y.toFinsupp.sum fun b g =>
    Finsupp.single (a + b) (vmonoMul w a b f g)) = 0
  exact Finsupp.sum_zero_index

lemma TotalAlg.mulFun_zero_right (w : ι → W) (x : TotalAlg w V k) :
    TotalAlg.mulFun w x 0 = 0 := by
  apply TotalAlg.ext
  change x.toFinsupp.sum (fun a f => (0 : (ι → ℕ) →₀ (V → k)).sum fun b g =>
    Finsupp.single (a + b) (vmonoMul w a b f g)) = 0
  simp [Finsupp.sum]

lemma TotalAlg.induction {w : ι → W} {P : TotalAlg w V k → Prop}
    (h0 : P 0) (hs : ∀ a f, P (TotalAlg.single w a f))
    (ha : ∀ x y, P x → P y → P (x + y)) (x : TotalAlg w V k) : P x := by
  rcases x with ⟨F⟩
  induction F using Finsupp.induction with
  | zero => exact h0
  | single_add a f F _ _ ih =>
    have h1 := hs a f
    have h2 : TotalAlg.mk (Finsupp.single a f + F) = TotalAlg.single w a f + TotalAlg.mk F := rfl
    rw [h2]
    exact ha _ _ h1 ih

lemma TotalAlg.mulFun_assoc (w : ι → W) (x y z : TotalAlg w V k) :
    TotalAlg.mulFun w (TotalAlg.mulFun w x y) z = TotalAlg.mulFun w x (TotalAlg.mulFun w y z) := by
  induction x using TotalAlg.induction with
  | h0 => simp only [TotalAlg.mulFun_zero_left]
  | ha x₁ x₂ ih₁ ih₂ => simp only [TotalAlg.mulFun_add_left, ih₁, ih₂]
  | hs a f =>
    induction y using TotalAlg.induction with
    | h0 => simp only [TotalAlg.mulFun_zero_left, TotalAlg.mulFun_zero_right]
    | ha y₁ y₂ ih₁ ih₂ => simp only [TotalAlg.mulFun_add_left, TotalAlg.mulFun_add_right, ih₁, ih₂]
    | hs b g =>
      induction z using TotalAlg.induction with
      | h0 => simp only [TotalAlg.mulFun_zero_right]
      | ha z₁ z₂ ih₁ ih₂ => simp only [TotalAlg.mulFun_add_right, ih₁, ih₂]
      | hs c h =>
        simp only [TotalAlg.mulFun_single, add_assoc, vmonoMul_assoc]

lemma TotalAlg.mulFun_one_left (w : ι → W) (x : TotalAlg w V k) :
    TotalAlg.mulFun w (TotalAlg.single w 0 (fun _ => 1)) x = x := by
  induction x using TotalAlg.induction with
  | h0 => exact TotalAlg.mulFun_zero_right w _
  | ha x₁ x₂ ih₁ ih₂ => rw [TotalAlg.mulFun_add_right, ih₁, ih₂]
  | hs a f => rw [TotalAlg.mulFun_single, zero_add, vmonoMul_left_unit]

lemma TotalAlg.mulFun_one_right (w : ι → W) (x : TotalAlg w V k) :
    TotalAlg.mulFun w x (TotalAlg.single w 0 (fun _ => 1)) = x := by
  induction x using TotalAlg.induction with
  | h0 => exact TotalAlg.mulFun_zero_left w _
  | ha x₁ x₂ ih₁ ih₂ => rw [TotalAlg.mulFun_add_left, ih₁, ih₂]
  | hs a f => rw [TotalAlg.mulFun_single, add_zero, vmonoMul_right_unit]

noncomputable instance (w : ι → W) : Ring (TotalAlg w V k) where
  mul := TotalAlg.mulFun w
  one := TotalAlg.single w 0 (fun _ => 1)
  left_distrib := TotalAlg.mulFun_add_right w
  right_distrib := TotalAlg.mulFun_add_left w
  zero_mul := TotalAlg.mulFun_zero_left w
  mul_zero := TotalAlg.mulFun_zero_right w
  mul_assoc := TotalAlg.mulFun_assoc w
  one_mul := TotalAlg.mulFun_one_left w
  mul_one := TotalAlg.mulFun_one_right w

lemma TotalAlg.smul_mul_assoc_aux (w : ι → W) (c : k) (x y : TotalAlg w V k) :
    (c • x) * y = c • (x * y) := by
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x₁ x₂ ih₁ ih₂ => simp [smul_add, add_mul, ih₁, ih₂]
  | hs a f =>
    induction y using TotalAlg.induction with
    | h0 => simp
    | ha y₁ y₂ ih₁ ih₂ => simp [mul_add, smul_add, ih₁, ih₂]
    | hs b g =>
      change TotalAlg.mulFun w (c • TotalAlg.single w a f) (TotalAlg.single w b g) =
        c • TotalAlg.mulFun w (TotalAlg.single w a f) (TotalAlg.single w b g)
      rw [← TotalAlg.single_smul, TotalAlg.mulFun_single, TotalAlg.mulFun_single,
        ← TotalAlg.single_smul]
      congr 1
      ext v
      dsimp [vmonoMul]
      ring

lemma TotalAlg.mul_smul_comm_aux (w : ι → W) (c : k) (x y : TotalAlg w V k) :
    x * (c • y) = c • (x * y) := by
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x₁ x₂ ih₁ ih₂ => simp [add_mul, smul_add, ih₁, ih₂]
  | hs a f =>
    induction y using TotalAlg.induction with
    | h0 => simp
    | ha y₁ y₂ ih₁ ih₂ => simp [smul_add, mul_add, ih₁, ih₂]
    | hs b g =>
      change TotalAlg.mulFun w (TotalAlg.single w a f) (c • TotalAlg.single w b g) =
        c • TotalAlg.mulFun w (TotalAlg.single w a f) (TotalAlg.single w b g)
      rw [← TotalAlg.single_smul, TotalAlg.mulFun_single, TotalAlg.mulFun_single,
        ← TotalAlg.single_smul]
      congr 1
      ext v
      simp [vmonoMul]
      ring

end TotalAlgSection

-- ============================================================================
-- Section 3b: GridIdx, Monomial Differential, and G-Action
-- ============================================================================

section GridSection

structure GridIdx (L m : ℕ) where
  fst : Fin L
  snd : Fin m
  deriving DecidableEq

instance (L m : ℕ) : Fintype (GridIdx L m) :=
  Fintype.ofEquiv (Fin L × Fin m)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.fst, p.snd)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma GridIdx.card (L m : ℕ) : Fintype.card (GridIdx L m) = L * m := by
  rw [Fintype.card_congr
    { toFun := fun p => (p.fst, p.snd)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }]
  simp

def GridIdx.code {L m : ℕ} (p : GridIdx L m) : ℕ := p.fst.val * m + p.snd.val

lemma GridIdx.code_injective (L m : ℕ) : Function.Injective (GridIdx.code (L := L) (m := m)) := by
  intro p q h
  dsimp [GridIdx.code] at h
  have hm : 0 < m := Nat.pos_of_ne_zero (Fin.pos p.snd).ne'
  have hfst : p.fst.val = q.fst.val := by
    have h1 := congrArg (· / m) h
    rw [add_comm (p.fst.val * m), add_comm (q.fst.val * m),
      Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt p.snd.isLt, Nat.div_eq_of_lt q.snd.isLt, zero_add, zero_add] at h1
    exact h1
  have hsnd : p.snd.val = q.snd.val := by
    rw [hfst] at h
    omega
  cases p; cases q
  congr <;> exact Fin.ext ‹_›

instance (L m : ℕ) : LinearOrder (GridIdx L m) :=
  LinearOrder.lift' GridIdx.code (GridIdx.code_injective L m)

lemma GridIdx.lt_iff {L m : ℕ} (p q : GridIdx L m) :
    p < q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd) := by
  change GridIdx.code p < GridIdx.code q ↔ _
  dsimp [GridIdx.code]
  constructor
  · intro h
    by_cases h1 : p.fst.val < q.fst.val
    · exact Or.inl h1
    · right
      have hle : q.fst.val ≤ p.fst.val := Nat.le_of_not_lt h1
      have heq : p.fst.val = q.fst.val := by
        by_contra hne
        have hgt : q.fst.val + 1 ≤ p.fst.val := by omega
        have hmul : q.fst.val * m + m ≤ p.fst.val * m := by
          nlinarith
        have hq := q.snd.isLt
        omega
      refine ⟨Fin.ext heq, ?_⟩
      change p.snd.val < q.snd.val
      rw [heq] at h
      omega
  · rintro (h | ⟨h1, h2⟩)
    · have h1' : p.fst.val + 1 ≤ q.fst.val := h
      have hmul : p.fst.val * m + m ≤ q.fst.val * m := by nlinarith
      have hp := p.snd.isLt
      omega
    · have h1' : p.fst.val = q.fst.val := congrArg Fin.val h1
      change p.snd.val < q.snd.val at h2
      rw [h1']
      omega

end GridSection

section DiffAlg

variable {L m q : ℕ} [NeZero m] [NeZero q]
variable {V k : Type} [AddAction (Fin L → ZMod q) V] [Field k]

def gridWeight (L m q : ℕ) (p : GridIdx L m) : Fin L → ZMod q :=
  Pi.single p.fst (2 ^ (p.snd : ℕ) : ZMod q)

def gridDeg (a : GridIdx L m → ℕ) : ℕ := ∑ p : GridIdx L m, a p

lemma gridDeg_add (a b : GridIdx L m → ℕ) :
    gridDeg (a + b) = gridDeg a + gridDeg b := by
  simp [gridDeg, Finset.sum_add_distrib]

lemma gridDeg_zero : gridDeg (0 : GridIdx L m → ℕ) = 0 := by
  simp [gridDeg]

lemma gridDeg_single (p : GridIdx L m) (c : ℕ) :
    gridDeg (Pi.single p c) = c := by
  simp [gridDeg, Pi.single_apply]

def gridEven (a : GridIdx L m → ℕ) : Bool := decide (Even (gridDeg a))

lemma gridEven_add (a b : GridIdx L m → ℕ) :
    gridEven (a + b) = (gridEven a == gridEven b) := by
  by_cases ha : Even (gridDeg a) <;> by_cases hb : Even (gridDeg b) <;>
    simp [gridEven, gridDeg_add, Nat.even_add, ha, hb]

lemma gridEven_zero : gridEven (0 : GridIdx L m → ℕ) = true := by
  simp [gridEven, gridDeg_zero]

lemma gridEven_single_one (p : GridIdx L m) :
    gridEven (Pi.single p 1 : GridIdx L m → ℕ) = false := by
  simp [gridEven, gridDeg_single]

def prefixDeg (a : GridIdx L m → ℕ) (p : GridIdx L m) : ℕ :=
  ∑ r : GridIdx L m, if r < p then a r else 0

lemma prefixDeg_add (a b : GridIdx L m → ℕ) (p : GridIdx L m) :
    prefixDeg (a + b) p = prefixDeg a p + prefixDeg b p := by
  simp only [prefixDeg, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

def prevGrid (p : GridIdx L m) : GridIdx L m := ⟨p.fst, p.snd - 1⟩

lemma prevGrid_bijective : Function.Bijective (prevGrid (L := L) (m := m)) := by
  refine ⟨fun a b h => ?_, fun b => ⟨⟨b.fst, b.snd + 1⟩, ?_⟩⟩
  · cases a; cases b
    dsimp [prevGrid] at h
    have h1 : (prevGrid ⟨_, _⟩).fst = (prevGrid ⟨_, _⟩).fst := congrArg GridIdx.fst h
    have h2 : (prevGrid ⟨_, _⟩).snd = (prevGrid ⟨_, _⟩).snd := congrArg GridIdx.snd h
    dsimp [prevGrid] at h1 h2
    congr
    exact sub_left_inj.mp h2
  · cases b; simp [prevGrid]

lemma prevGrid_ne_self (hm : 2 ≤ m) (p : GridIdx L m) : prevGrid p ≠ p := by
  intro h
  have h2 := congrArg GridIdx.snd h
  dsimp [prevGrid] at h2
  have h0 : (1 : Fin m) = 0 := sub_eq_self.mp h2
  have h1 : (1 : Fin m).val = (0 : Fin m).val := congrArg Fin.val h0
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Fin.val_zero] at h1
  omega

lemma weight_prev_step (hq : (2 ^ m : ZMod q) = 1) (a : GridIdx L m → ℕ)
    (p : GridIdx L m) (ha : 1 ≤ a p) :
    weight (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) =
      weight (gridWeight L m q) a := by
  have hsub : a = (a - Pi.single p 1) + Pi.single p 1 := by
    ext r
    by_cases hr : r = p
    · subst hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hr]
  calc
    weight (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1)
        = weight (gridWeight L m q) (a - Pi.single p 1) +
            2 • gridWeight L m q (prevGrid p) := by
          rw [weight_add]
          congr 1
          simp [weight, Pi.smul_apply, Pi.single_apply]
    _ = weight (gridWeight L m q) (a - Pi.single p 1) + gridWeight L m q p := by
          congr 1
          dsimp [gridWeight, prevGrid]
          rw [← Pi.single_smul, nsmul_eq_mul]
          congr 1
          by_cases h0 : p.snd.val = 0
          · have hp0 : p.snd = 0 := Fin.ext h0
            rw [hp0, Fin.val_zero, pow_zero]
            have hpred : ((0 : Fin m) - 1 : Fin m).val = m - 1 := by
              have hmpos : 0 < m := NeZero.pos m
              by_cases hm1 : m = 1
              · subst hm1; simp
              · simp only [Fin.sub_def, Fin.val_zero, add_zero]
                rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
            rw [hpred]
            calc
              ((2 : ℕ) : ZMod q) * 2 ^ (m - 1) = (2 : ZMod q) * 2 ^ (m - 1) := by norm_num
              _ = 2 ^ (m - 1 + 1) := by rw [pow_succ']
              _ = 2 ^ m := by
                have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
                rw [Nat.sub_add_cancel hm1]
              _ = 1 := hq
          · have hpos : 0 < p.snd.val := Nat.pos_of_ne_zero h0
            have hm2 : 2 ≤ m := by have := p.snd.isLt; omega
            have hpred : (p.snd - 1 : Fin m).val = p.snd.val - 1 := by
              simp only [Fin.sub_def]
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
              have hm : p.snd.val < m := p.snd.isLt
              have hmod : (m - 1 + p.snd.val) % m = p.snd.val - 1 := by
                rw [show m - 1 + p.snd.val = (p.snd.val - 1) + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              exact hmod
            rw [hpred, show ((2 : ℕ) : ZMod q) = 2 by norm_num, ← pow_succ', Nat.sub_add_cancel hpos]
    _ = weight (gridWeight L m q) a := by
          conv_rhs => rw [hsub]
          rw [weight_add]
          congr 1
          simp [weight, Pi.single_apply]

lemma cross_sub_single_left (a b : GridIdx L m → ℕ) (p : GridIdx L m) (ha : 1 ≤ a p) :
    cross (a - Pi.single p 1) b + prefixDeg b p = cross a b := by
  have hsub : a = (a - Pi.single p 1) + Pi.single p 1 := by
    ext r
    by_cases hr : r = p
    · subst hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hr]
  conv_rhs => rw [hsub, cross_add_left]
  congr 1
  dsimp [cross, prefixDeg]
  symm
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · simp [Pi.single_eq_same]
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

lemma cross_single_right_add (a : GridIdx L m → ℕ) (p : GridIdx L m) :
    cross a (Pi.single p 1) + a p + prefixDeg a p = gridDeg a := by
  have h1 : cross a (Pi.single p 1) = ∑ r : GridIdx L m, if p < r then a r else 0 := by
    dsimp [cross]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single p]
    · simp [Pi.single_eq_same]
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have h2 : a p = ∑ r : GridIdx L m, if r = p then a r else 0 := by
    simp
  rw [h1, h2]
  dsimp [prefixDeg, gridDeg]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rcases lt_trichotomy r p with hlt | heq | hgt
  · have h1' : ¬ (p < r) := not_lt.mpr (le_of_lt hlt)
    have h2' : r ≠ p := ne_of_lt hlt
    simp [hlt, h1', h2']
  · subst heq
    simp
  · have h1' : r ≠ p := ne_of_gt hgt
    have h2' : ¬ (r < p) := not_lt.mpr (le_of_lt hgt)
    simp [hgt, h1', h2']

lemma cross_sub_single_right (a b : GridIdx L m → ℕ) (p : GridIdx L m) (hb : 1 ≤ b p) :
    cross a (b - Pi.single p 1) + (gridDeg a - a p - prefixDeg a p) = cross a b := by
  have hsub : b = (b - Pi.single p 1) + Pi.single p 1 := by
    ext r
    by_cases hr : r = p
    · subst hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hr]
  conv_rhs => rw [hsub, cross_add_right]
  have hsum := cross_single_right_add a p
  omega

lemma cross_nsmul_left (c : ℕ) (a b : GridIdx L m → ℕ) :
    cross (c • a) b = c * cross a b := by
  simp [cross, Finset.mul_sum, mul_assoc]

lemma cross_nsmul_right (c : ℕ) (a b : GridIdx L m → ℕ) :
    cross a (c • b) = c * cross a b := by
  simp [cross, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  split_ifs <;> ring

lemma neg_one_pow_two_mul {R : Type*} [Ring R] (n : ℕ) : (-1 : R) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

noncomputable def θAlg (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] :
    TotalAlg (gridWeight L m q) V k :=
  ∑ p : GridIdx L m, TotalAlg.single (gridWeight L m q) (Pi.single p 1) (fun _ => 1)

noncomputable def δSingle (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k]
    (a : GridIdx L m → ℕ) (f : V → k) :
    TotalAlg (gridWeight L m q) V k :=
  - ∑ p : GridIdx L m,
    if Odd (a p) then
      (-1 : k) ^ prefixDeg a p •
        TotalAlg.single (gridWeight L m q)
          (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f
    else 0

lemma δSingle_zero (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] (a : GridIdx L m → ℕ) :
    δSingle L m q V k a 0 = 0 := by
  simp [δSingle, TotalAlg.single_zero]

lemma δSingle_add (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] (a : GridIdx L m → ℕ) (f g : V → k) :
    δSingle L m q V k a (f + g) = δSingle L m q V k a f + δSingle L m q V k a g := by
  simp only [δSingle, TotalAlg.single_add, smul_add]
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

lemma δSingle_smul (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] (a : GridIdx L m → ℕ) (c : k) (f : V → k) :
    δSingle L m q V k a (c • f) = c • δSingle L m q V k a f := by
  simp only [δSingle, TotalAlg.single_smul, smul_neg, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · rw [smul_comm]
  · simp

noncomputable def δAlg (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] :
    TotalAlg (gridWeight L m q) V k →+ TotalAlg (gridWeight L m q) V k where
  toFun x := x.toFinsupp.sum fun a f => δSingle L m q V k a f
  map_zero' := by
    change (0 : (GridIdx L m → ℕ) →₀ (V → k)).sum (fun a f => δSingle L m q V k a f) = 0
    exact Finsupp.sum_zero_index
  map_add' x y := by
    change (x.toFinsupp + y.toFinsupp).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro a; exact δSingle_zero L m q V k a
    · intro a f g; exact δSingle_add L m q V k a f g

lemma δAlg_single (a : GridIdx L m → ℕ) (f : V → k) :
    δAlg L m q V k (TotalAlg.single (gridWeight L m q) a f) = δSingle L m q V k a f := by
  change (Finsupp.single a f).sum _ = _
  rw [Finsupp.sum_single_index (δSingle_zero L m q V k a)]

lemma δAlg_smul (c : k) (x : TotalAlg (gridWeight L m q) V k) :
    δAlg L m q V k (c • x) = c • δAlg L m q V k x := by
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x y ih1 ih2 => simp [smul_add, ih1, ih2]
  | hs a f =>
    rw [← TotalAlg.single_smul, δAlg_single, δAlg_single, δSingle_smul]

lemma δAlg_mul_single (hq : (2 ^ m : ZMod q) = 1) (a b : GridIdx L m → ℕ) (f g : V → k) :
    δAlg L m q V k (TotalAlg.single (gridWeight L m q) a f *
        TotalAlg.single (gridWeight L m q) b g) =
      δAlg L m q V k (TotalAlg.single (gridWeight L m q) a f) *
          TotalAlg.single (gridWeight L m q) b g +
        if Even (gridDeg a) then
          TotalAlg.single (gridWeight L m q) a f *
            δAlg L m q V k (TotalAlg.single (gridWeight L m q) b g)
        else
          -(TotalAlg.single (gridWeight L m q) a f *
            δAlg L m q V k (TotalAlg.single (gridWeight L m q) b g)) := by
  change δAlg L m q V k (TotalAlg.mulFun (gridWeight L m q) _ _) = _
  rw [TotalAlg.mulFun_single, δAlg_single, δAlg_single, δAlg_single]
  dsimp [δSingle]
  have mul_left_sum (s : GridIdx L m → TotalAlg (gridWeight L m q) V k) :
      (-(∑ p : GridIdx L m, s p)) * TotalAlg.single (gridWeight L m q) b g =
        - ∑ p : GridIdx L m, s p * TotalAlg.single (gridWeight L m q) b g := by
    rw [neg_mul, Finset.sum_mul]
  have mul_right_sum (s : GridIdx L m → TotalAlg (gridWeight L m q) V k) :
      TotalAlg.single (gridWeight L m q) a f * (-(∑ p : GridIdx L m, s p)) =
        - ∑ p : GridIdx L m, TotalAlg.single (gridWeight L m q) a f * s p := by
    rw [mul_neg, Finset.mul_sum]
  rw [mul_left_sum, mul_right_sum]
  have hsign : ∀ p : GridIdx L m,
      (if Odd ((a + b) p) then
        (-1 : k) ^ prefixDeg (a + b) p •
          TotalAlg.single (gridWeight L m q)
            ((a + b) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1)
            (vmonoMul (gridWeight L m q) a b f g)
      else 0) =
      (if Odd (a p) then
        (-1 : k) ^ prefixDeg a p •
          (TotalAlg.single (gridWeight L m q)
            (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f *
            TotalAlg.single (gridWeight L m q) b g)
      else 0) +
      (if Even (gridDeg a) then (1 : k) else -1) •
        (if Odd (b p) then
          (-1 : k) ^ prefixDeg b p •
            (TotalAlg.single (gridWeight L m q) a f *
              TotalAlg.single (gridWeight L m q)
                (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) g)
        else 0) := by
    intro p
    have hpow_eq {x y : ℕ} (h : Even (x + y)) : (-1 : k) ^ x = (-1 : k) ^ y := by
      have h1 : (-1 : k) ^ (x + y) = 1 := h.neg_one_pow
      rw [pow_add] at h1
      calc
        (-1 : k) ^ x = (-1 : k) ^ x * ((-1 : k) ^ y * (-1 : k) ^ y) := by
          rw [← pow_add, ← two_mul, neg_one_pow_two_mul, mul_one]
        _ = ((-1 : k) ^ x * (-1 : k) ^ y) * (-1 : k) ^ y := by ring
        _ = (-1 : k) ^ y := by rw [h1, one_mul]
    have hterm1 (ha : Odd (a p)) :
        TotalAlg.single (gridWeight L m q)
            (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f *
            TotalAlg.single (gridWeight L m q) b g =
          (-1 : k) ^ prefixDeg b p •
            TotalAlg.single (gridWeight L m q)
              ((a + b) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1)
              (vmonoMul (gridWeight L m q) a b f g) := by
      have ha1 : 1 ≤ a p := by obtain ⟨t, ht⟩ := ha; omega
      change TotalAlg.mulFun _ _ _ = _
      rw [TotalAlg.mulFun_single, ← TotalAlg.single_smul]
      have hexp : a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 + b =
          (a + b) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 := by
        ext r
        by_cases hr : r = p
        · subst hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hr]; omega
      rw [hexp]
      congr 1
      ext v
      dsimp [vmonoMul]
      rw [weight_prev_step hq a p ha1]
      change (-1 : k) ^ cross (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) b *
          (f v * g (weight (gridWeight L m q) a +ᵥ v)) =
        (-1 : k) ^ prefixDeg b p * ((-1 : k) ^ cross a b * (f v * g (weight (gridWeight L m q) a +ᵥ v)))
      have hcr : (-1 : k) ^ cross (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) b =
          (-1 : k) ^ prefixDeg b p * (-1 : k) ^ cross a b := by
        rw [cross_add_left, cross_nsmul_left, pow_add, neg_one_pow_two_mul, mul_one, ← pow_add]
        apply hpow_eq
        have hs := cross_sub_single_left a b p ha1
        rw [← hs]
        use cross (a - Pi.single p 1) b + prefixDeg b p
        ring
      rw [hcr]
      ring
    have hterm2 (hb : Odd (b p)) :
        TotalAlg.single (gridWeight L m q) a f *
            TotalAlg.single (gridWeight L m q)
              (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) g =
          (-1 : k) ^ (gridDeg a + a p + prefixDeg a p) •
            TotalAlg.single (gridWeight L m q)
              ((a + b) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1)
              (vmonoMul (gridWeight L m q) a b f g) := by
      have hb1 : 1 ≤ b p := by obtain ⟨t, ht⟩ := hb; omega
      change TotalAlg.mulFun _ _ _ = _
      rw [TotalAlg.mulFun_single, ← TotalAlg.single_smul]
      have hexp : a + (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) =
          (a + b) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 := by
        ext r
        by_cases hr : r = p
        · subst hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hr]; omega
      rw [hexp]
      congr 1
      ext v
      dsimp [vmonoMul]
      change (-1 : k) ^ cross a (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) *
          (f v * g (weight (gridWeight L m q) a +ᵥ v)) =
        (-1 : k) ^ (gridDeg a + a p + prefixDeg a p) *
          ((-1 : k) ^ cross a b * (f v * g (weight (gridWeight L m q) a +ᵥ v)))
      have hcr : (-1 : k) ^ cross a (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) =
          (-1 : k) ^ (gridDeg a + a p + prefixDeg a p) * (-1 : k) ^ cross a b := by
        rw [cross_add_right, cross_nsmul_right, pow_add, neg_one_pow_two_mul, mul_one, ← pow_add]
        apply hpow_eq
        have hs := cross_sub_single_right a b p hb1
        have hle := cross_single_right_add a p
        rw [← hs]
        use cross a (b - Pi.single p 1) + (gridDeg a - a p - prefixDeg a p) + a p + prefixDeg a p
        omega
      rw [hcr]
      ring
    have hev : (if Even (gridDeg a) then (1 : k) else -1) = (-1 : k) ^ gridDeg a := by
      split_ifs with h
      · exact h.neg_one_pow.symm
      · exact (Nat.not_even_iff_odd.mp h).neg_one_pow.symm
    by_cases ha : Odd (a p) <;> by_cases hb : Odd (b p)
    · have hab : ¬ Odd ((a + b) p) := by
        rw [Pi.add_apply, Nat.not_odd_iff_even]
        exact ha.add_odd hb
      rw [if_neg hab, if_pos ha, if_pos hb, hterm1 ha, hterm2 hb, hev]
      simp only [smul_smul]
      rw [← add_smul]
      have hcoef : (-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg b p +
          (-1 : k) ^ gridDeg a * ((-1 : k) ^ prefixDeg b p * (-1 : k) ^ (gridDeg a + a p + prefixDeg a p)) = 0 := by
        have hga : (-1 : k) ^ gridDeg a * (-1 : k) ^ (gridDeg a + a p + prefixDeg a p) =
            (-1 : k) ^ a p * (-1 : k) ^ prefixDeg a p := by
          rw [pow_add, pow_add, ← mul_assoc ((-1 : k) ^ gridDeg a),
            ← mul_assoc ((-1 : k) ^ gridDeg a), ← pow_add, ← two_mul,
            neg_one_pow_two_mul, one_mul]
        rw [mul_left_comm ((-1 : k) ^ gridDeg a), hga, ha.neg_one_pow]
        ring
      rw [hcoef, zero_smul]
    · have hab : Odd ((a + b) p) := by
        rw [Pi.add_apply]
        exact ha.add_even (Nat.not_odd_iff_even.mp hb)
      rw [if_pos hab, if_pos ha, if_neg hb, hterm1 ha, smul_zero, add_zero, smul_smul,
        prefixDeg_add, pow_add]
    · have hab : Odd ((a + b) p) := by
        rw [Pi.add_apply]
        exact (Nat.not_odd_iff_even.mp ha).add_odd hb
      rw [if_pos hab, if_neg ha, if_pos hb, hterm2 hb, zero_add, hev, smul_smul, smul_smul,
        prefixDeg_add, pow_add]
      have hga : (-1 : k) ^ gridDeg a * (-1 : k) ^ prefixDeg b p * (-1 : k) ^ (gridDeg a + a p + prefixDeg a p) =
          (-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg b p := by
        rw [pow_add, pow_add, (Nat.not_odd_iff_even.mp ha).neg_one_pow, mul_one]
        calc
          (-1 : k) ^ gridDeg a * (-1 : k) ^ prefixDeg b p * ((-1 : k) ^ gridDeg a * (-1 : k) ^ prefixDeg a p)
              = ((-1 : k) ^ gridDeg a * (-1 : k) ^ gridDeg a) *
                  ((-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg b p) := by ring
          _ = _ := by rw [← pow_add, ← two_mul, neg_one_pow_two_mul, one_mul]
      rw [hga]
    · have hab : ¬ Odd ((a + b) p) := by
        rw [Pi.add_apply, Nat.not_odd_iff_even]
        exact (Nat.not_odd_iff_even.mp ha).add (Nat.not_odd_iff_even.mp hb)
      rw [if_neg hab, if_neg ha, if_neg hb, smul_zero, add_zero]
  have hsum :
      (∑ p : GridIdx L m,
        if Odd (a p + b p) then (-1 : k) ^ prefixDeg (a + b) p •
          TotalAlg.single (gridWeight L m q) (a + b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1)
            (vmonoMul (gridWeight L m q) a b f g)
        else 0) =
      (∑ p : GridIdx L m,
        (if Odd (a p) then (-1 : k) ^ prefixDeg a p •
          TotalAlg.single (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f
        else 0) * TotalAlg.single (gridWeight L m q) b g) +
      (if Even (gridDeg a) then (1 : k) else -1) •
      (∑ p : GridIdx L m,
        TotalAlg.single (gridWeight L m q) a f *
        (if Odd (b p) then (-1 : k) ^ prefixDeg b p •
          TotalAlg.single (gridWeight L m q) (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) g
        else 0)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hsign p
    have hL : (if Odd (a p) then (-1 : k) ^ prefixDeg a p •
          TotalAlg.single (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f
        else 0) * TotalAlg.single (gridWeight L m q) b g =
        if Odd (a p) then (-1 : k) ^ prefixDeg a p •
          (TotalAlg.single (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f *
            TotalAlg.single (gridWeight L m q) b g) else 0 := by
      split_ifs <;> simp [TotalAlg.smul_mul_assoc_aux]
    have hR : TotalAlg.single (gridWeight L m q) a f *
        (if Odd (b p) then (-1 : k) ^ prefixDeg b p •
          TotalAlg.single (gridWeight L m q) (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) g
        else 0) =
        if Odd (b p) then (-1 : k) ^ prefixDeg b p •
          (TotalAlg.single (gridWeight L m q) a f *
            TotalAlg.single (gridWeight L m q) (b - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) g) else 0 := by
      split_ifs <;> simp [TotalAlg.mul_smul_comm_aux]
    rw [hL, hR]
    exact hp
  rw [hsum, neg_add, ← smul_neg]
  split_ifs <;> simp

lemma δAlg_sq_single (hm : 2 ≤ m) (a : GridIdx L m → ℕ) (f : V → k) :
    δAlg L m q V k (δAlg L m q V k (TotalAlg.single (gridWeight L m q) a f)) = 0 := by
  rw [δAlg_single]
  dsimp [δSingle]
  rw [map_neg, map_sum, neg_eq_zero]
  have hterm (p : GridIdx L m) :
      δAlg L m q V k (if Odd (a p) then (-1 : k) ^ prefixDeg a p •
        TotalAlg.single (gridWeight L m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f else 0) =
      if Odd (a p) then
        - ∑ r : GridIdx L m, if r ≠ p ∧ Odd (a r) then
          ((-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r) •
            TotalAlg.single (gridWeight L m q)
              ((a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) f
        else 0
      else 0 := by
    split_ifs with hp
    · rw [δAlg_smul, δAlg_single]
      dsimp [δSingle]
      rw [smul_neg, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrp : r = p
      · subst hrp
        have heven : ¬ Odd (a r - (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) r + 2 * (Pi.single (prevGrid r) (1 : ℕ) : GridIdx L m → ℕ) r) := by
          rw [Nat.not_odd_iff_even, Pi.single_eq_same,
            Pi.single_eq_of_ne (prevGrid_ne_self hm r).symm, mul_zero, add_zero]
          obtain ⟨t, ht⟩ := hp
          rw [ht]
          exact ⟨t, by omega⟩
        rw [if_neg heven, smul_zero, if_neg (by simp)]
      · have hodd_iff : Odd (a r - (Pi.single p (1 : ℕ) : GridIdx L m → ℕ) r + 2 * (Pi.single (prevGrid p) (1 : ℕ) : GridIdx L m → ℕ) r) ↔ Odd (a r) := by
          rw [Pi.single_eq_of_ne hrp, Nat.sub_zero, Nat.odd_add]
          simp [even_two]
        by_cases har : Odd (a r)
        · rw [if_pos (hodd_iff.mpr har), if_pos ⟨hrp, har⟩, smul_smul]
        · rw [if_neg (mt hodd_iff.mp har), if_neg (by simp [har]), smul_zero]
    · simp
  simp_rw [hterm]
  have hpush : (∑ p : GridIdx L m, if Odd (a p) then
      - ∑ r : GridIdx L m, if r ≠ p ∧ Odd (a r) then
        ((-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r) •
          TotalAlg.single (gridWeight L m q)
            ((a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) f
      else 0 else 0) =
      - ∑ p : GridIdx L m, ∑ r : GridIdx L m,
        if p ≠ r ∧ Odd (a p) ∧ Odd (a r) then
          ((-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r) •
            TotalAlg.single (gridWeight L m q)
              ((a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) f
        else 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Odd (a p)
    · rw [if_pos hp]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrp : r = p
      · subst hrp; simp
      · have hne : p ≠ r := Ne.symm hrp
        simp [hrp, hne, hp]
    · rw [if_neg hp]
      symm
      rw [neg_eq_zero]
      apply Finset.sum_eq_zero
      intro r _
      simp [hp]
  rw [hpush, neg_eq_zero]
  let T (p r : GridIdx L m) : TotalAlg (gridWeight L m q) V k :=
    if p ≠ r ∧ Odd (a p) ∧ Odd (a r) then
      ((-1 : k) ^ prefixDeg a p * (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r) •
        TotalAlg.single (gridWeight L m q)
          ((a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) f
    else 0
  change ∑ p : GridIdx L m, ∑ r : GridIdx L m, T p r = 0
  have hT_lt (p r : GridIdx L m) (hlt : p < r) : T p r + T r p = 0 := by
    dsimp [T]
    have hne1 : p ≠ r := ne_of_lt hlt
    have hne2 : r ≠ p := ne_of_gt hlt
    by_cases hodd : Odd (a p) ∧ Odd (a r)
    · rw [if_pos ⟨hne1, hodd⟩, if_pos ⟨hne2, hodd.2, hodd.1⟩]
      have ha1 : 1 ≤ a p := by obtain ⟨t, ht⟩ := hodd.1; omega
      have hr1 : 1 ≤ a r := by obtain ⟨t, ht⟩ := hodd.2; omega
      have hexp :
          (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1 =
          (a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 := by
        ext s
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
        by_cases hsp : s = p <;> by_cases hsr : s = r <;> subst_vars <;> split_ifs <;> omega
      rw [hexp, ← add_smul]
      have hpr1 : prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r + 1 =
          prefixDeg a r + 2 * (if prevGrid p < r then 1 else 0) := by
        dsimp [prefixDeg]
        have ha1 : 1 ≤ a p := by obtain ⟨t, ht⟩ := hodd.1; omega
        calc
          (∑ s : GridIdx L m, if s < r then ((a - Pi.single p (1 : ℕ) + 2 • Pi.single (prevGrid p) (1 : ℕ)) : GridIdx L m → ℕ) s else 0) + 1
              = (∑ s : GridIdx L m, ((if s < r then ((a - Pi.single p (1 : ℕ)) : GridIdx L m → ℕ) s else 0) +
                  2 * (if s < r then (Pi.single (prevGrid p) (1 : ℕ) : GridIdx L m → ℕ) s else 0))) + 1 := by
                congr 1
                apply Finset.sum_congr rfl
                intro s _
                split_ifs <;> simp [Pi.add_apply, Pi.smul_apply]
          _ = (∑ s : GridIdx L m, if s < r then ((a - Pi.single p (1 : ℕ)) : GridIdx L m → ℕ) s else 0) + 1 +
                2 * (if prevGrid p < r then 1 else 0) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_right_comm]
                congr 2
                rw [Finset.sum_eq_single (prevGrid p)]
                · split_ifs <;> simp [Pi.single_eq_same]
                · intro s _ hs; split_ifs <;> simp [Pi.single_eq_of_ne hs]
                · intro hp'; exact absurd (Finset.mem_univ _) hp'
          _ = (∑ s : GridIdx L m, if s < r then a s else 0) + 2 * (if prevGrid p < r then 1 else 0) := by
                congr 1
                have hadd : (∑ s : GridIdx L m, if s < r then ((a - Pi.single p (1 : ℕ)) : GridIdx L m → ℕ) s else 0) + 1 =
                    ∑ s : GridIdx L m, ((if s < r then ((a - Pi.single p (1 : ℕ)) : GridIdx L m → ℕ) s else 0) +
                      if s = p then 1 else 0) := by
                  rw [Finset.sum_add_distrib]
                  simp
                rw [hadd]
                apply Finset.sum_congr rfl
                intro s _
                by_cases hsp : s = p
                · subst hsp; simp [hlt, Pi.sub_apply, Pi.single_eq_same]; omega
                · split_ifs <;> simp [Pi.sub_apply, Pi.single_eq_of_ne hsp]
      have hrp1 : prefixDeg (a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) p =
          prefixDeg a p + 2 * (if prevGrid r < p then 1 else 0) := by
        dsimp [prefixDeg]
        calc
          (∑ s : GridIdx L m, if s < p then ((a - Pi.single r (1 : ℕ) + 2 • Pi.single (prevGrid r) (1 : ℕ)) : GridIdx L m → ℕ) s else 0)
              = ∑ s : GridIdx L m, ((if s < p then ((a - Pi.single r (1 : ℕ)) : GridIdx L m → ℕ) s else 0) +
                  2 * (if s < p then (Pi.single (prevGrid r) (1 : ℕ) : GridIdx L m → ℕ) s else 0)) := by
                apply Finset.sum_congr rfl
                intro s _
                split_ifs <;> simp [Pi.add_apply, Pi.smul_apply]
          _ = (∑ s : GridIdx L m, if s < p then ((a - Pi.single r (1 : ℕ)) : GridIdx L m → ℕ) s else 0) +
                2 * (if prevGrid r < p then 1 else 0) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 2
                rw [Finset.sum_eq_single (prevGrid r)]
                · split_ifs <;> simp [Pi.single_eq_same]
                · intro s _ hs; split_ifs <;> simp [Pi.single_eq_of_ne hs]
                · intro hr'; exact absurd (Finset.mem_univ _) hr'
          _ = (∑ s : GridIdx L m, if s < p then a s else 0) + 2 * (if prevGrid r < p then 1 else 0) := by
                congr 1
                apply Finset.sum_congr rfl
                intro s _
                by_cases hsr : s = r
                · rw [hsr]
                  have hnot : ¬ (r < p) := not_lt.mpr (le_of_lt hlt)
                  simp [hnot]
                · split_ifs <;> simp [Pi.sub_apply, Pi.single_eq_of_ne hsr]
      have hpow_even {x y : ℕ} (h : Even (x + y)) : (-1 : k) ^ x = (-1 : k) ^ y := by
        have h1 : (-1 : k) ^ (x + y) = 1 := h.neg_one_pow
        rw [pow_add] at h1
        calc
          (-1 : k) ^ x = (-1 : k) ^ x * ((-1 : k) ^ y * (-1 : k) ^ y) := by
            rw [← pow_add, ← two_mul, neg_one_pow_two_mul, mul_one]
          _ = ((-1 : k) ^ x * (-1 : k) ^ y) * (-1 : k) ^ y := by ring
          _ = (-1 : k) ^ y := by rw [h1, one_mul]
      have hc1 : (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r =
          - (-1 : k) ^ prefixDeg a r := by
        have h' : (-1 : k) ^ (prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r + 1) =
            (-1 : k) ^ prefixDeg a r := by
          rw [hpr1, pow_add, neg_one_pow_two_mul, mul_one]
        rw [pow_succ] at h'
        calc
          (-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r
              = - ((-1 : k) ^ prefixDeg (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) r * (-1 : k)) := by ring
          _ = - (-1 : k) ^ prefixDeg a r := by rw [h']
      have hc2 : (-1 : k) ^ prefixDeg (a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) p =
          (-1 : k) ^ prefixDeg a p := by
        rw [hrp1, pow_add, neg_one_pow_two_mul, mul_one]
      rw [hc1, hc2]
      simp [mul_comm]
    · have h1 : ¬ (p ≠ r ∧ Odd (a p) ∧ Odd (a r)) := fun h => hodd ⟨h.2.1, h.2.2⟩
      have h2 : ¬ (r ≠ p ∧ Odd (a r) ∧ Odd (a p)) := fun h => hodd ⟨h.2.2, h.2.1⟩
      rw [if_neg h1, if_neg h2, add_zero]
  have hsplit : ∑ p : GridIdx L m, ∑ r : GridIdx L m, T p r =
      (∑ p : GridIdx L m, ∑ r : GridIdx L m, if p < r then T p r else 0) +
      (∑ p : GridIdx L m, ∑ r : GridIdx L m, if r < p then T p r else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rcases lt_trichotomy p r with hlt | heq | hgt
    · have hnot : ¬ (r < p) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · subst heq
      simp [T]
    · have hnot : ¬ (p < r) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  rw [hsplit]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun p r => if r < p then T p r else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with hlt
  · exact hT_lt p r hlt
  · simp

lemma δAlg_θAlg (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] :
    δAlg L m q V k (θAlg L m q V k) = -(θAlg L m q V k * θAlg L m q V k) := by
  dsimp [θAlg]
  rw [map_sum]
  have h1 (p : GridIdx L m) :
      δAlg L m q V k (TotalAlg.single (gridWeight L m q) (Pi.single p 1) (fun _ => 1)) =
        - TotalAlg.single (gridWeight L m q) (2 • Pi.single (prevGrid p) 1) (fun _ => 1) := by
    rw [δAlg_single]
    dsimp [δSingle]
    congr 1
    rw [Finset.sum_eq_single p]
    · have hodd : Odd ((Pi.single p 1 : GridIdx L m → ℕ) p) := by simp
      have hpref : prefixDeg (Pi.single p 1 : GridIdx L m → ℕ) p = 0 := by
        dsimp [prefixDeg]
        apply Finset.sum_eq_zero
        intro r _
        split_ifs with hr
        · simp [Pi.single_eq_of_ne (ne_of_lt hr)]
        · rfl
      have hexp : (Pi.single p 1 : GridIdx L m → ℕ) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 =
          2 • Pi.single (prevGrid p) 1 := by
        ext r; simp
      rw [if_pos hodd, hpref, pow_zero, one_smul, hexp]
    · intro r _ hr
      have hne : ¬ Odd ((Pi.single p 1 : GridIdx L m → ℕ) r) := by
        simp [Pi.single_eq_of_ne hr]
      rw [if_neg hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [h1, Finset.sum_neg_distrib]
  congr 1
  have hbij : ∑ p : GridIdx L m,
      TotalAlg.single (gridWeight L m q) (2 • Pi.single (prevGrid p) 1) (fun _ : V => (1 : k)) =
      ∑ p : GridIdx L m, TotalAlg.single (gridWeight L m q) (2 • Pi.single p 1) (fun _ : V => (1 : k)) :=
    Fintype.sum_bijective prevGrid prevGrid_bijective _ _ (fun _ => rfl)
  rw [hbij]
  symm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hmul (p r : GridIdx L m) :
      TotalAlg.single (gridWeight L m q) (Pi.single p 1) (fun _ : V => (1 : k)) *
        TotalAlg.single (gridWeight L m q) (Pi.single r 1) (fun _ : V => (1 : k)) =
      (if r < p then (-1 : k) else 1) •
        TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) := by
    change TotalAlg.mulFun _ _ _ = _
    rw [TotalAlg.mulFun_single, ← TotalAlg.single_smul]
    congr 1
    ext v
    dsimp [vmonoMul, cross]
    rw [Fintype.sum_prod_type]
    have hcr : (∑ a : GridIdx L m, ∑ b : GridIdx L m,
        if b < a then (Pi.single p (1 : ℕ) : GridIdx L m → ℕ) a * (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) b else 0) = if r < p then 1 else 0 := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single r]
        · simp [Pi.single_eq_same]
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [Pi.single_eq_of_ne ha]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hcr]
    split_ifs <;> simp
  simp_rw [hmul]
  have hsplit : ∑ p : GridIdx L m, ∑ r : GridIdx L m,
      (if r < p then (-1 : k) else 1) •
        TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) =
      (∑ p : GridIdx L m, TotalAlg.single (gridWeight L m q) (2 • Pi.single p 1) (fun _ : V => (1 : k))) +
      ((∑ p : GridIdx L m, ∑ r : GridIdx L m, if p < r then
        TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) else 0) +
      (∑ p : GridIdx L m, ∑ r : GridIdx L m, if r < p then
        (-1 : k) • TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) else 0)) := by
    have h1' : (∑ p : GridIdx L m, TotalAlg.single (gridWeight L m q) (2 • Pi.single p 1) (fun _ : V => (1 : k))) =
        ∑ p : GridIdx L m, ∑ r : GridIdx L m, if p = r then
          TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      symm
      rw [Finset.sum_eq_single p]
      · simp [two_smul]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [h1', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rcases lt_trichotomy p r with hlt | heq | hgt
    · have h1'' : ¬ (r < p) := not_lt.mpr (le_of_lt hlt)
      have h2'' : p ≠ r := ne_of_lt hlt
      simp [hlt, h1'', h2'']
    · subst heq; simp
    · have h1'' : ¬ (p < r) := not_lt.mpr (le_of_lt hgt)
      have h2'' : p ≠ r := ne_of_gt hgt
      simp [hgt, h1'', h2'']
  rw [hsplit]
  have hzero :
      (∑ p : GridIdx L m, ∑ r : GridIdx L m, if p < r then
        TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) else 0) +
      (∑ p : GridIdx L m, ∑ r : GridIdx L m, if r < p then
        (-1 : k) • TotalAlg.single (gridWeight L m q) (Pi.single p 1 + Pi.single r 1) (fun _ : V => (1 : k)) else 0) = 0 := by
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with hlt
    · rw [add_comm (Pi.single r 1) (Pi.single p 1), neg_one_smul, add_neg_cancel]
    · simp
  rw [hzero, add_zero]

def IsHomog (n : ℕ) (x : TotalAlg (gridWeight L m q) V k) : Prop :=
  ∀ a ∈ x.toFinsupp.support, gridDeg a = n

lemma isHomog_iff {n : ℕ} {x : TotalAlg (gridWeight L m q) V k} :
    IsHomog n x ↔ ∀ a ∈ x.toFinsupp.support, gridDeg a = n := Iff.rfl

lemma isHomog_zero (n : ℕ) : IsHomog (L := L) (m := m) (q := q) (V := V) (k := k) n 0 := by
  rw [isHomog_iff]
  intro a ha
  change a ∈ (0 : (GridIdx L m → ℕ) →₀ (V → k)).support at ha
  simp at ha

lemma isHomog_add {n : ℕ} {x y : TotalAlg (gridWeight L m q) V k}
    (hx : IsHomog n x) (hy : IsHomog n y) : IsHomog n (x + y) := by
  rw [isHomog_iff]
  intro a ha
  have hsub := Finsupp.support_add ha
  rcases Finset.mem_union.mp hsub with h | h
  · exact hx a h
  · exact hy a h

lemma isHomog_smul {n : ℕ} {c : k} {x : TotalAlg (gridWeight L m q) V k}
    (hx : IsHomog n x) : IsHomog n (c • x) := by
  rw [isHomog_iff]
  intro a ha
  exact hx a (Finsupp.support_smul ha)

lemma isHomog_single {n : ℕ} {a : GridIdx L m → ℕ} (ha : gridDeg a = n) (f : V → k) :
    IsHomog n (TotalAlg.single (gridWeight L m q) a f) := by
  rw [isHomog_iff]
  intro b hb
  have h := Finsupp.support_single_subset hb
  rw [Finset.mem_singleton] at h
  rw [h, ha]

lemma isHomog_mul {i j : ℕ} {x y : TotalAlg (gridWeight L m q) V k}
    (hx : IsHomog i x) (hy : IsHomog j y) : IsHomog (i + j) (x * y) := by
  rw [isHomog_iff]
  intro c hc
  rcases x with ⟨F⟩
  rcases y with ⟨G⟩
  change c ∈ (F.sum fun a f => G.sum fun b g =>
    Finsupp.single (a + b) (vmonoMul (gridWeight L m q) a b f g)).support at hc
  have hmem := Finsupp.support_sum (f := F) (g := fun a f => G.sum fun b g =>
    Finsupp.single (a + b) (vmonoMul (gridWeight L m q) a b f g))
  have hc' := hmem hc
  rw [Finset.mem_biUnion] at hc'
  rcases hc' with ⟨a, haF, hc1⟩
  have hc2 := Finsupp.support_sum hc1
  rw [Finset.mem_biUnion] at hc2
  rcases hc2 with ⟨b, hbG, hc3⟩
  have hc4 := Finsupp.support_single_subset hc3
  rw [Finset.mem_singleton] at hc4
  rw [hc4, gridDeg_add, hx a haF, hy b hbG]

lemma isHomog_θAlg : IsHomog 1 (θAlg L m q V k) := by
  dsimp [θAlg]
  induction (Finset.univ : Finset (GridIdx L m)) using Finset.induction with
  | empty => simp [isHomog_zero]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    exact isHomog_add (isHomog_single (gridDeg_single p 1) _) ih

lemma TotalAlg.toFinsupp_sum {ι W V k α : Type} [Fintype ι] [LinearOrder ι]
    [AddCommGroup W] [AddAction W V] [Field k] [DecidableEq α]
    {w : ι → W} (s : Finset α) (f : α → TotalAlg w V k) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (_ + ·) ih

lemma TotalAlg.eq_sum_support' {ι W V k : Type} [Fintype ι] [LinearOrder ι]
    [AddCommGroup W] [AddAction W V] [Field k]
    (w : ι → W) (x : TotalAlg w V k) :
    x = ∑ a ∈ x.toFinsupp.support, TotalAlg.single w a (x.toFinsupp a) := by
  apply TotalAlg.ext
  rw [TotalAlg.toFinsupp_sum]
  exact (Finsupp.sum_single x.toFinsupp).symm

lemma δAlg_isHomog {n : ℕ} {x : TotalAlg (gridWeight L m q) V k} (hx : IsHomog n x) :
    IsHomog (n + 1) (δAlg L m q V k x) := by
  have hgen : ∀ (s : Finset (GridIdx L m → ℕ)) (f : (GridIdx L m → ℕ) → (V → k)),
      (∀ a ∈ s, gridDeg a = n) →
      IsHomog (n + 1) (δAlg L m q V k (∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a))) := by
    intro s f hs
    induction s using Finset.induction with
    | empty => simp [isHomog_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add]
      refine isHomog_add ?_ (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      rw [δAlg_single]
      dsimp [δSingle]
      have ha_deg : gridDeg a = n := hs a (Finset.mem_insert_self a s)
      have hneg : ∀ y : TotalAlg (gridWeight L m q) V k, IsHomog (n + 1) y → IsHomog (n + 1) (-y) := by
        intro y hy
        rw [isHomog_iff]
        intro b hb
        have hb' : b ∈ (-y.toFinsupp).support := hb
        rw [Finsupp.support_neg] at hb'
        exact hy b hb'
      apply hneg
      clear hneg ih
      induction (Finset.univ : Finset (GridIdx L m)) using Finset.induction with
      | empty => simp [isHomog_zero]
      | insert p t hp ih2 =>
        rw [Finset.sum_insert hp]
        refine isHomog_add ?_ ih2
        split_ifs with hodd
        · refine isHomog_smul (isHomog_single ?_ _)
          have hp1 : 1 ≤ a p := by obtain ⟨u, hu⟩ := hodd; omega
          have hsum : gridDeg (a - Pi.single p (1 : ℕ) + 2 • Pi.single (prevGrid p) (1 : ℕ)) =
              gridDeg a + 1 := by
            dsimp [gridDeg]
            have h1 : ∀ r : GridIdx L m,
                ((a - Pi.single p (1 : ℕ) + 2 • Pi.single (prevGrid p) (1 : ℕ)) : GridIdx L m → ℕ) r +
                  (Pi.single p (1 : ℕ) : GridIdx L m → ℕ) r =
                a r + 2 * (Pi.single (prevGrid p) (1 : ℕ) : GridIdx L m → ℕ) r := by
              intro r
              by_cases hr : r = p
              · subst hr
                simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
                omega
              · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hr, Nat.sub_zero,
                  Pi.smul_apply, smul_eq_mul, add_zero]
            have h2 : ∑ r : GridIdx L m,
                (((a - Pi.single p (1 : ℕ) + 2 • Pi.single (prevGrid p) (1 : ℕ)) : GridIdx L m → ℕ) r +
                  (Pi.single p (1 : ℕ) : GridIdx L m → ℕ) r) =
                ∑ r : GridIdx L m, (a r + 2 * (Pi.single (prevGrid p) (1 : ℕ) : GridIdx L m → ℕ) r) :=
              Finset.sum_congr rfl fun r _ => h1 r
            have hsp (q₀ : GridIdx L m) : ∑ r : GridIdx L m, (Pi.single q₀ (1 : ℕ) : GridIdx L m → ℕ) r = 1 := by
              rw [Finset.sum_eq_single q₀]
              · simp
              · intro r _ hr; simp [Pi.single_eq_of_ne hr]
              · intro h; exact absurd (Finset.mem_univ q₀) h
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsp, hsp, mul_one] at h2
            have h3 : (∑ r : GridIdx L m, ((a - Pi.single p (1 : ℕ) + 2 • Pi.single (prevGrid p) (1 : ℕ)) : GridIdx L m → ℕ) r) =
                (∑ r : GridIdx L m, a r) + 1 := by omega
            exact h3
          omega
        · exact isHomog_zero _
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight L m q) x] at hres

lemma δAlg_mul_homog (hq : (2 ^ m : ZMod q) = 1) (n : ℕ)
    {x y : TotalAlg (gridWeight L m q) V k} (hx : IsHomog n x) :
    δAlg L m q V k (x * y) =
      δAlg L m q V k x * y +
        if Even n then x * δAlg L m q V k y else -(x * δAlg L m q V k y) := by
  have hgen : ∀ (s : Finset (GridIdx L m → ℕ)) (f : (GridIdx L m → ℕ) → (V → k)),
      (∀ a ∈ s, gridDeg a = n) →
      δAlg L m q V k ((∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a)) * y) =
        δAlg L m q V k (∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a)) * y +
          if Even n then
            (∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a)) * δAlg L m q V k y
          else
            -((∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a)) * δAlg L m q V k y) := by
    intro s f hs
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_mul, map_add, map_add, add_mul,
        ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))]
      have ha_deg : gridDeg a = n := hs a (Finset.mem_insert_self a s)
      have hy_gen : ∀ (t : Finset (GridIdx L m → ℕ)) (g : (GridIdx L m → ℕ) → (V → k)),
          δAlg L m q V k (TotalAlg.single (gridWeight L m q) a (f a) *
            ∑ b ∈ t, TotalAlg.single (gridWeight L m q) b (g b)) =
          δAlg L m q V k (TotalAlg.single (gridWeight L m q) a (f a)) *
            (∑ b ∈ t, TotalAlg.single (gridWeight L m q) b (g b)) +
          if Even n then
            TotalAlg.single (gridWeight L m q) a (f a) *
              δAlg L m q V k (∑ b ∈ t, TotalAlg.single (gridWeight L m q) b (g b))
          else
            -(TotalAlg.single (gridWeight L m q) a (f a) *
              δAlg L m q V k (∑ b ∈ t, TotalAlg.single (gridWeight L m q) b (g b))) := by
        intro t g
        induction t using Finset.induction with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.sum_insert hb, mul_add, map_add, map_add, mul_add, iht,
            δAlg_mul_single hq a b (f a) (g b), ha_deg]
          by_cases hn : Even n
          · simp only [if_pos hn, mul_add]; abel
          · simp only [if_neg hn, mul_add, neg_add]; abel
      have hy_eq := hy_gen y.toFinsupp.support y.toFinsupp
      rw [← TotalAlg.eq_sum_support' (gridWeight L m q) y] at hy_eq
      rw [hy_eq]
      by_cases hn : Even n
      · simp only [if_pos hn, add_mul]; abel
      · simp only [if_neg hn, add_mul, neg_add]; abel
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rw [← TotalAlg.eq_sum_support' (gridWeight L m q) x] at hres
  exact hres

lemma δAlg_sq (hm : 2 ≤ m) (x : TotalAlg (gridWeight L m q) V k) :
    δAlg L m q V k (δAlg L m q V k x) = 0 := by
  rw [TotalAlg.eq_sum_support' (gridWeight L m q) x, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  exact δAlg_sq_single hm a (x.toFinsupp a)

noncomputable def dAlgOdd (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k] (n : ℕ) (x : TotalAlg (gridWeight L m q) V k) :
    TotalAlg (gridWeight L m q) V k :=
  gradedDiff (θAlg L m q V k) (δAlg L m q V k) (decide (Even n)) x

lemma isHomog_sub {n : ℕ} {x y : TotalAlg (gridWeight L m q) V k}
    (hx : IsHomog n x) (hy : IsHomog n y) : IsHomog n (x - y) := by
  rw [isHomog_iff]
  intro b hb
  have hsub' : (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
  rw [hsub'] at hb
  rcases Finset.mem_union.mp (Finsupp.support_sub hb) with h | h
  · exact hx b h
  · exact hy b h

lemma dAlgOdd_isHomog (n : ℕ) {x : TotalAlg (gridWeight L m q) V k} (hx : IsHomog n x) :
    IsHomog (n + 1) (dAlgOdd L m q V k n x) := by
  dsimp [dAlgOdd, gradedDiff]
  refine isHomog_add ?_ (δAlg_isHomog hx)
  have h1 : IsHomog (n + 1) (θAlg L m q V k * x) := by
    rw [add_comm n 1]
    exact isHomog_mul isHomog_θAlg hx
  have h2 : IsHomog (n + 1) (x * θAlg L m q V k) :=
    isHomog_mul hx isHomog_θAlg
  split_ifs
  · exact isHomog_sub h1 h2
  · exact isHomog_add h1 h2

lemma dAlgOdd_mul (hq : (2 ^ m : ZMod q) = 1) (i j : ℕ)
    {x y : TotalAlg (gridWeight L m q) V k} (hx : IsHomog i x) :
    dAlgOdd L m q V k (i + j) (x * y) =
      dAlgOdd L m q V k i x * y +
        (-1 : ℤ) ^ i • (x * dAlgOdd L m q V k j y) := by
  have hev : decide (Even (i + j)) = (decide (Even i) == decide (Even j)) := by
    by_cases hi : Even i <;> by_cases hj : Even j <;> simp [Nat.even_add, hi, hj]
  have hδ : δAlg L m q V k (x * y) = δAlg L m q V k x * y +
      if decide (Even i) then x * δAlg L m q V k y else -(x * δAlg L m q V k y) := by
    simpa using δAlg_mul_homog hq i hx (y := y)
  dsimp [dAlgOdd]
  rw [hev, gradedDiff_mul _ _ _ _ _ _ hδ]
  congr 1
  by_cases hi : Even i
  · rw [if_pos (by simp [hi]), hi.neg_one_pow, one_zsmul]
  · have hodd : Odd i := Nat.not_even_iff_odd.mp hi
    rw [if_neg (by simp [hi]), hodd.neg_one_pow, neg_one_zsmul]

lemma dAlgOdd_sq (hm : 2 ≤ m) (hq : (2 ^ m : ZMod q) = 1) (n : ℕ)
    {x : TotalAlg (gridWeight L m q) V k} (hx : IsHomog n x) :
    dAlgOdd L m q V k (n + 1) (dAlgOdd L m q V k n x) = 0 := by
  have hnot : decide (Even (n + 1)) = !decide (Even n) := by
    by_cases h : Even n <;> simp [Nat.even_add_one, h]
  dsimp [dAlgOdd]
  rw [hnot]
  refine gradedDiff_sq (θAlg L m q V k) (δAlg L m q V k) (decide (Even n)) x ?_ ?_ ?_ (δAlg_sq hm x)
  · have h := δAlg_mul_homog (V := V) (k := k) hq 1 isHomog_θAlg (y := x)
    simpa [sub_eq_add_neg] using h
  · have h := δAlg_mul_homog (V := V) (k := k) hq n hx (y := θAlg L m q V k)
    by_cases hn : Even n <;> simp [hn] at h ⊢ <;> exact h
  · exact δAlg_θAlg L m q V k

-- Characteristic 2 differential (m = 1, q = 2, δ = 0)
noncomputable def dAlgTwo (L : ℕ) (V k : Type) [AddAction (Fin L → ZMod 2) V] [Field k]
    (n : ℕ) (x : TotalAlg (gridWeight L 1 2) V k) :
    TotalAlg (gridWeight L 1 2) V k :=
  gradedDiff (θAlg L 1 2 V k) 0 (decide (Even n)) x

lemma dAlgTwo_isHomog (n : ℕ) {x : TotalAlg (gridWeight L 1 2) V k}
    [AddAction (Fin L → ZMod 2) V] (hx : IsHomog n x) :
    IsHomog (n + 1) (dAlgTwo L V k n x) := by
  dsimp [dAlgTwo, gradedDiff]
  have h1 : IsHomog (n + 1) (θAlg L 1 2 V k * x) := by
    rw [add_comm n 1]
    exact isHomog_mul isHomog_θAlg hx
  have h2 : IsHomog (n + 1) (x * θAlg L 1 2 V k) :=
    isHomog_mul hx isHomog_θAlg
  split_ifs <;> simp [add_zero]
  · exact isHomog_sub h1 h2
  · exact isHomog_add h1 h2

lemma dAlgTwo_mul (i j : ℕ) {x y : TotalAlg (gridWeight L 1 2) V k}
    [AddAction (Fin L → ZMod 2) V] :
    dAlgTwo L V k (i + j) (x * y) =
      dAlgTwo L V k i x * y +
        (-1 : ℤ) ^ i • (x * dAlgTwo L V k j y) := by
  have hev : decide (Even (i + j)) = (decide (Even i) == decide (Even j)) := by
    by_cases hi : Even i <;> by_cases hj : Even j <;> simp [Nat.even_add, hi, hj]
  dsimp [dAlgTwo]
  rw [hev, gradedDiff_mul _ _ _ _ _ _ (by simp)]
  congr 1
  by_cases hi : Even i
  · rw [if_pos (by simp [hi]), hi.neg_one_pow, one_zsmul]
  · have hodd : Odd i := Nat.not_even_iff_odd.mp hi
    rw [if_neg (by simp [hi]), hodd.neg_one_pow, neg_one_zsmul]

lemma θAlg_sq_comm_two [AddAction (Fin L → ZMod 2) V] [CharP k 2]
    (x : TotalAlg (gridWeight L 1 2) V k) :
    θAlg L 1 2 V k * θAlg L 1 2 V k * x = x * (θAlg L 1 2 V k * θAlg L 1 2 V k) := by
  have hsq : θAlg L 1 2 V k * θAlg L 1 2 V k =
      ∑ p : GridIdx L 1, TotalAlg.single (gridWeight L 1 2) (2 • Pi.single p 1) (fun _ => 1) := by
    have h1 := δAlg_θAlg L 1 2 V k
    have h2 : δAlg L 1 2 V k (θAlg L 1 2 V k) =
        - ∑ p : GridIdx L 1, TotalAlg.single (gridWeight L 1 2) (2 • Pi.single (prevGrid p) 1) (fun _ => 1) := by
      dsimp [θAlg]
      rw [map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [δAlg_single]
      dsimp [δSingle]
      rw [Finset.sum_eq_single p]
      · have hodd : Odd ((Pi.single p 1 : GridIdx L 1 → ℕ) p) := by simp
        have hpref : prefixDeg (Pi.single p 1 : GridIdx L 1 → ℕ) p = 0 := by
          dsimp [prefixDeg]
          apply Finset.sum_eq_zero
          intro r _
          split_ifs with hr
          · simp [Pi.single_eq_of_ne (ne_of_lt hr)]
          · rfl
        have hexp : (Pi.single p 1 : GridIdx L 1 → ℕ) - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1 =
            2 • Pi.single (prevGrid p) 1 := by ext r; simp
        rw [if_pos hodd, hpref, pow_zero, one_smul, hexp]
      · intro r _ hr
        have hne : ¬ Odd ((Pi.single p 1 : GridIdx L 1 → ℕ) r) := by simp [Pi.single_eq_of_ne hr]
        rw [if_neg hne]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hbij : ∑ p : GridIdx L 1,
        TotalAlg.single (gridWeight L 1 2) (2 • Pi.single (prevGrid p) 1) (fun _ : V => (1 : k)) =
        ∑ p : GridIdx L 1, TotalAlg.single (gridWeight L 1 2) (2 • Pi.single p 1) (fun _ : V => (1 : k)) :=
      Fintype.sum_bijective prevGrid prevGrid_bijective _ _ (fun _ => rfl)
    rw [h2, hbij] at h1
    exact neg_inj.mp h1.symm
  rw [hsq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha a b ih1 ih2 => rw [mul_add, add_mul, ih1, ih2]
  | hs a f =>
    change TotalAlg.mulFun _ _ _ = TotalAlg.mulFun _ _ _
    rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single, add_comm (2 • Pi.single p 1) a]
    congr 1
    ext v
    dsimp [vmonoMul]
    rw [cross_nsmul_left, cross_nsmul_right, neg_one_pow_two_mul, neg_one_pow_two_mul]
    have hw : weight (gridWeight L 1 2) (2 • Pi.single p 1) = 0 := by
      ext y
      simp only [weight, gridWeight, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_eq_single p]
      · simp only [Pi.single_eq_same, mul_one]
        by_cases hy : y = p.fst
        · subst hy
          simp only [Fin.eq_zero p.snd, Fin.val_zero, pow_zero, Pi.mul_apply, Pi.single_eq_same, mul_one]
          change ((2 : ℕ) : ZMod 2) = 0
          decide
        · simp [Pi.single_eq_of_ne hy]
      · intro r _ hr
        simp [Pi.single_eq_of_ne hr]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hw, zero_vadd]
    ring

lemma dAlgTwo_sq [AddAction (Fin L → ZMod 2) V] [CharP k 2] (n : ℕ)
    (x : TotalAlg (gridWeight L 1 2) V k) :
    dAlgTwo L V k (n + 1) (dAlgTwo L V k n x) = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have h2x (y : TotalAlg (gridWeight L 1 2) V k) : y + y = 0 := by
    calc
      y + y = (1 : k) • y + (1 : k) • y := by simp
      _ = ((1 : k) + (1 : k)) • y := by rw [← add_smul]
      _ = (2 : k) • y := by norm_num
      _ = 0 := by rw [h2, zero_smul]
  have hneg (y : TotalAlg (gridWeight L 1 2) V k) : -y = y := by
    exact neg_eq_iff_add_eq_zero.mpr (h2x y)
  dsimp [dAlgTwo, gradedDiff]
  simp only [AddMonoidHom.zero_apply, add_zero, hneg]
  by_cases hn : Even n
  · simp only [hn, Nat.even_add_one, not_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      sub_eq_add_neg, hneg, mul_add, add_mul, ← mul_assoc]
    rw [θAlg_sq_comm_two, ← mul_assoc x]
    have hcomm : θAlg L 1 2 V k * x * θAlg L 1 2 V k + θAlg L 1 2 V k * x * θAlg L 1 2 V k = 0 :=
      h2x _
    calc
      _ = (x * θAlg L 1 2 V k * θAlg L 1 2 V k + x * θAlg L 1 2 V k * θAlg L 1 2 V k) +
            (θAlg L 1 2 V k * x * θAlg L 1 2 V k + θAlg L 1 2 V k * x * θAlg L 1 2 V k) := by
          abel
      _ = 0 + 0 := by rw [h2x, hcomm]
      _ = 0 := add_zero 0
  · simp only [hn, Nat.even_add_one, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, sub_eq_add_neg, hneg, mul_add, add_mul, ← mul_assoc]
    rw [θAlg_sq_comm_two, ← mul_assoc x]
    have hcomm : θAlg L 1 2 V k * x * θAlg L 1 2 V k + θAlg L 1 2 V k * x * θAlg L 1 2 V k = 0 :=
      h2x _
    calc
      _ = (x * θAlg L 1 2 V k * θAlg L 1 2 V k + x * θAlg L 1 2 V k * θAlg L 1 2 V k) +
            (θAlg L 1 2 V k * x * θAlg L 1 2 V k + θAlg L 1 2 V k * x * θAlg L 1 2 V k) := by
          abel
      _ = 0 + 0 := by rw [h2x, hcomm]
      _ = 0 := add_zero 0

end DiffAlg

-- ============================================================================
-- Section 3c: Group Action on TotalAlg and DegSpace -> ExactProjDGA
-- ============================================================================

section GAction

variable {G k : Type} [Group G] [Finite G] [Field k] (p : ℕ) [Fact p.Prime]

def modelM (p : ℕ) : ℕ := if p = 2 then 1 else p - 1
def modelQ (p : ℕ) : ℕ := if p = 2 then 2 else 2 ^ modelM p - 1

lemma modelM_pos (hp : p.Prime) : 0 < modelM p := by
  dsimp [modelM]
  split_ifs
  · omega
  · have := hp.two_le; omega

lemma modelQ_pos (hp : p.Prime) : 0 < modelQ p := by
  dsimp [modelQ, modelM]
  split_ifs with h
  · omega
  · have h2 : 2 ≤ p - 1 := by
      have := hp.two_le; omega
    have : 4 ≤ 2 ^ (p - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) h2
    omega

lemma p_dvd_modelQ (hp : p.Prime) : p ∣ modelQ p := by
  dsimp [modelQ, modelM]
  split_ifs with h
  · subst h; exact dvd_refl 2
  · exact cyclicSize p hp h

lemma two_pow_modelM_eq_one (hp : p.Prime) (hodd : p ≠ 2) :
    (2 ^ modelM p : ZMod (modelQ p)) = 1 := by
  have hm : modelM p = p - 1 := if_neg hodd
  have hq : modelQ p = 2 ^ (p - 1) - 1 := by simp [modelQ, modelM, hodd]
  generalize hm_eq : modelM p = m₀
  generalize hq_eq : modelQ p = q₀
  rw [hm] at hm_eq
  rw [hq] at hq_eq
  subst hm_eq
  subst hq_eq
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hq' : 2 ^ (p - 1) = (2 ^ (p - 1) - 1) + 1 := (Nat.sub_add_cancel h1).symm
  calc
    (2 ^ (p - 1) : ZMod (2 ^ (p - 1) - 1))
        = ((2 ^ (p - 1) - 1 + 1 : ℕ) : ZMod (2 ^ (p - 1) - 1)) := by rw [← hq']; push_cast; rfl
    _ = ((2 ^ (p - 1) - 1 : ℕ) : ZMod (2 ^ (p - 1) - 1)) + 1 := by push_cast; rfl
    _ = 0 + 1 := by rw [ZMod.natCast_self]
    _ = 1 := zero_add 1

section PermAction
variable {G : Type} [Group G] [Fintype G]
variable {p : ℕ} [Fact p.Prime]

abbrev PrimeElts (G : Type) [Group G] (p : ℕ) := {g : G // orderOf g = p}
abbrev FactorIdx (G : Type) [Group G] (p : ℕ) :=
  Σ g₀ : PrimeElts G p, G ⧸ Subgroup.zpowers g₀.val

noncomputable instance (G : Type) [Group G] [Fintype G] (p : ℕ) : Fintype (FactorIdx G p) :=
  inferInstanceAs (Fintype (Σ g₀ : {g : G // orderOf g = p}, G ⧸ Subgroup.zpowers g₀.val))

def factorSmul (g : G) (x : FactorIdx G p) : FactorIdx G p := ⟨x.1, g • x.2⟩

lemma factorSmul_one (x : FactorIdx G p) : factorSmul (1 : G) x = x := by
  rcases x with ⟨g₀, a⟩
  dsimp [factorSmul]
  rw [one_smul]

lemma factorSmul_mul (g₁ g₂ : G) (x : FactorIdx G p) :
    factorSmul (g₁ * g₂) x = factorSmul g₁ (factorSmul g₂ x) := by
  rcases x with ⟨g₀, a⟩
  dsimp [factorSmul]
  congr 1
  exact mul_smul g₁ g₂ a

def gPerm {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (x : Fin L) : Fin L :=
  eI (factorSmul g (eI.symm x))

lemma gPerm_one {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (x : Fin L) :
    gPerm eI 1 x = x := by
  simp [gPerm, factorSmul_one]

lemma gPerm_mul {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (g₁ g₂ : G) (x : Fin L) :
    gPerm eI (g₁ * g₂) x = gPerm eI g₁ (gPerm eI g₂ x) := by
  simp [gPerm, factorSmul_mul]

lemma gPerm_inv_cancel {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (x : Fin L) :
    gPerm eI g⁻¹ (gPerm eI g x) = x := by
  rw [← gPerm_mul, inv_mul_cancel, gPerm_one]

lemma gPerm_cancel_inv {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (x : Fin L) :
    gPerm eI g (gPerm eI g⁻¹ x) = x := by
  rw [← gPerm_mul, mul_inv_cancel, gPerm_one]

lemma gPerm_bijective {L : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) :
    Function.Bijective (gPerm eI g) :=
  ⟨fun x y h => by simpa [gPerm_inv_cancel] using congrArg (gPerm eI g⁻¹) h,
   fun y => ⟨gPerm eI g⁻¹ y, gPerm_cancel_inv eI g y⟩⟩

def actExp {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ) :
    GridIdx L m → ℕ :=
  fun r => a ⟨gPerm eI g⁻¹ r.fst, r.snd⟩

lemma actExp_one {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (a : GridIdx L m → ℕ) :
    actExp eI 1 a = a := by
  ext r; simp [actExp, gPerm_one]

lemma actExp_mul {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g₁ g₂ : G) (a : GridIdx L m → ℕ) :
    actExp eI (g₁ * g₂) a = actExp eI g₁ (actExp eI g₂ a) := by
  ext r
  simp [actExp, mul_inv_rev, gPerm_mul]

lemma actExp_add {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a b : GridIdx L m → ℕ) :
    actExp eI g (a + b) = actExp eI g a + actExp eI g b := rfl

lemma gridDeg_actExp {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ) :
    gridDeg (actExp eI g a) = gridDeg a := by
  dsimp [gridDeg, actExp]
  let φ : GridIdx L m ≃ GridIdx L m :=
    { toFun := fun r => ⟨gPerm eI g⁻¹ r.fst, r.snd⟩
      invFun := fun r => ⟨gPerm eI g r.fst, r.snd⟩
      left_inv := fun r => by cases r; simp [gPerm_cancel_inv]
      right_inv := fun r => by cases r; simp [gPerm_inv_cancel] }
  exact Fintype.sum_bijective φ φ.bijective _ _ (fun _ => rfl)

def degF {L m : ℕ} (a : GridIdx L m → ℕ) (x : Fin L) : ℕ :=
  ∑ i : Fin m, a ⟨x, i⟩

lemma degF_add {L m : ℕ} (a b : GridIdx L m → ℕ) (x : Fin L) :
    degF (a + b) x = degF a x + degF b x := by
  simp [degF, Finset.sum_add_distrib]

lemma degF_actExp {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ) (x : Fin L) :
    degF (actExp eI g a) x = degF a (gPerm eI g⁻¹ x) := rfl

def permSign {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ) : ℕ :=
  ∑ xy ∈ (Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)),
    if gPerm eI g xy.2 < gPerm eI g xy.1 then degF a xy.1 * degF a xy.2 else 0

lemma permSign_one {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (a : GridIdx L m → ℕ) :
    permSign eI 1 a = 0 := by
  dsimp [permSign]
  apply Finset.sum_eq_zero
  intro xy hxy
  rw [Finset.mem_filter] at hxy
  simp only [gPerm_one]
  rw [if_neg (not_lt.mpr (le_of_lt hxy.2))]

lemma neg_one_pow_permSign {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ)
    (k : Type) [Field k] :
    (-1 : k) ^ permSign eI g a =
      ∏ xy ∈ (Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)),
        if gPerm eI g xy.2 < gPerm eI g xy.1 then (-1 : k) ^ (degF a xy.1 * degF a xy.2) else 1 := by
  dsimp [permSign]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro xy _
  split_ifs <;> simp

lemma permSign_mul {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g₁ g₂ : G) (a : GridIdx L m → ℕ)
    (k : Type) [Field k] :
    (-1 : k) ^ permSign eI (g₁ * g₂) a =
      (-1 : k) ^ permSign eI g₂ a * (-1 : k) ^ permSign eI g₁ (actExp eI g₂ a) := by
  rw [neg_one_pow_permSign, neg_one_pow_permSign, neg_one_pow_permSign]
  let S := Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)
  let σ : Fin L × Fin L → Fin L × Fin L := fun xy =>
    if gPerm eI g₂ xy.1 < gPerm eI g₂ xy.2 then
      (gPerm eI g₂ xy.1, gPerm eI g₂ xy.2)
    else
      (gPerm eI g₂ xy.2, gPerm eI g₂ xy.1)
  have hbij : ∏ uv ∈ S, (if gPerm eI g₁ uv.2 < gPerm eI g₁ uv.1 then
        (-1 : k) ^ (degF (actExp eI g₂ a) uv.1 * degF (actExp eI g₂ a) uv.2) else 1) =
      ∏ xy ∈ S, (if gPerm eI g₂ xy.1 < gPerm eI g₂ xy.2 then
        (if gPerm eI (g₁ * g₂) xy.2 < gPerm eI (g₁ * g₂) xy.1 then
          (-1 : k) ^ (degF a xy.1 * degF a xy.2) else 1)
      else
        (if gPerm eI (g₁ * g₂) xy.1 < gPerm eI (g₁ * g₂) xy.2 then
          (-1 : k) ^ (degF a xy.1 * degF a xy.2) else 1)) := by
    symm
    refine Finset.prod_bij (fun xy _ => σ xy) ?_ ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_filter] at hxy ⊢
      have hne : gPerm eI g₂ xy.1 ≠ gPerm eI g₂ xy.2 :=
        fun h => ne_of_lt hxy.2 ((gPerm_bijective eI g₂).injective h)
      dsimp [σ]
      split_ifs with h
      · exact ⟨Finset.mem_univ _, h⟩
      · exact ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ hσ
      rw [Finset.mem_filter] at hxy₁ hxy₂
      have hinj := (gPerm_bijective eI g₂).injective
      dsimp [σ] at hσ
      split_ifs at hσ with h1 h2
      · have e1 := hinj (Prod.ext_iff.mp hσ).1
        have e2 := hinj (Prod.ext_iff.mp hσ).2
        exact Prod.ext e1 e2
      · have e1 := hinj (Prod.ext_iff.mp hσ).1
        have e2 := hinj (Prod.ext_iff.mp hσ).2
        omega
      · have e1 := hinj (Prod.ext_iff.mp hσ).1
        have e2 := hinj (Prod.ext_iff.mp hσ).2
        omega
      · have e1 := hinj (Prod.ext_iff.mp hσ).2
        have e2 := hinj (Prod.ext_iff.mp hσ).1
        exact Prod.ext e1 e2
    · intro uv huv
      rcases uv with ⟨u, v⟩
      rw [Finset.mem_filter] at huv
      let x := gPerm eI g₂⁻¹ u
      let y := gPerm eI g₂⁻¹ v
      have hne : x ≠ y := fun h => ne_of_lt huv.2 (by
        have := congrArg (gPerm eI g₂) h
        simpa [x, y, gPerm_cancel_inv] using this)
      rcases lt_trichotomy x y with hlt | heq | hgt
      · refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        have hlt2 : gPerm eI g₂ x < gPerm eI g₂ y := by
          simpa [x, y, gPerm_cancel_inv] using huv.2
        dsimp [σ]
        rw [if_pos hlt2]
        simp [x, y, gPerm_cancel_inv]
      · exact absurd heq hne
      · refine ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        have hlt2 : ¬ gPerm eI g₂ y < gPerm eI g₂ x := by
          simpa [x, y, gPerm_cancel_inv] using not_lt.mpr (le_of_lt huv.2)
        dsimp [σ]
        rw [if_neg hlt2]
        simp [x, y, gPerm_cancel_inv]
    · intro xy _
      dsimp [σ]
      by_cases h1 : gPerm eI g₂ xy.1 < gPerm eI g₂ xy.2
      · rw [if_pos h1, if_pos h1]
        by_cases h2 : gPerm eI (g₁ * g₂) xy.2 < gPerm eI (g₁ * g₂) xy.1
        · have h2' : gPerm eI g₁ (gPerm eI g₂ xy.2) < gPerm eI g₁ (gPerm eI g₂ xy.1) := by
            simpa [gPerm_mul] using h2
          simp [h2, h2', degF_actExp, gPerm_inv_cancel]
        · have h2' : ¬ gPerm eI g₁ (gPerm eI g₂ xy.2) < gPerm eI g₁ (gPerm eI g₂ xy.1) := by
            simpa [gPerm_mul] using h2
          simp [h2, h2']
      · rw [if_neg h1, if_neg h1]
        by_cases h3 : gPerm eI (g₁ * g₂) xy.1 < gPerm eI (g₁ * g₂) xy.2
        · have h3' : gPerm eI g₁ (gPerm eI g₂ xy.1) < gPerm eI g₁ (gPerm eI g₂ xy.2) := by
            simpa [gPerm_mul] using h3
          simp [h3, h3', degF_actExp, gPerm_inv_cancel, mul_comm (degF a xy.2)]
        · have h3' : ¬ gPerm eI g₁ (gPerm eI g₂ xy.1) < gPerm eI g₁ (gPerm eI g₂ xy.2) := by
            simpa [gPerm_mul] using h3
          simp [h3, h3']
  rw [hbij, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro xy hxy
  rw [Finset.mem_filter] at hxy
  have hne2 : gPerm eI g₂ xy.1 ≠ gPerm eI g₂ xy.2 :=
    fun h => ne_of_lt hxy.2 ((gPerm_bijective eI g₂).injective h)
  have hne12 : gPerm eI (g₁ * g₂) xy.1 ≠ gPerm eI (g₁ * g₂) xy.2 :=
    fun h => ne_of_lt hxy.2 ((gPerm_bijective eI (g₁ * g₂)).injective h)
  by_cases h2 : gPerm eI g₂ xy.1 < gPerm eI g₂ xy.2
  · have h2' : ¬ gPerm eI g₂ xy.2 < gPerm eI g₂ xy.1 := not_lt.mpr (le_of_lt h2)
    by_cases h12 : gPerm eI (g₁ * g₂) xy.2 < gPerm eI (g₁ * g₂) xy.1
    · simp [h2, h2', h12]
    · simp [h2, h2', h12]
  · have h2' : gPerm eI g₂ xy.2 < gPerm eI g₂ xy.1 :=
      lt_of_le_of_ne (not_lt.mp h2) hne2.symm
    by_cases h12 : gPerm eI (g₁ * g₂) xy.2 < gPerm eI (g₁ * g₂) xy.1
    · have h12' : ¬ gPerm eI (g₁ * g₂) xy.1 < gPerm eI (g₁ * g₂) xy.2 := not_lt.mpr (le_of_lt h12)
      simp [h2, h2', h12, h12']
    · have h12' : gPerm eI (g₁ * g₂) xy.1 < gPerm eI (g₁ * g₂) xy.2 :=
        lt_of_le_of_ne (not_lt.mp h12) hne12
      simp [h2, h2', h12, h12', ← pow_add, ← two_mul, neg_one_pow_two_mul]

lemma permSign_single {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (r : GridIdx L m) :
    permSign eI g (Pi.single r 1) = 0 := by
  dsimp [permSign]
  apply Finset.sum_eq_zero
  intro xy hxy
  rw [Finset.mem_filter] at hxy
  split_ifs with hlt
  · have hzero : degF (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) xy.1 *
        degF (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) xy.2 = 0 := by
      by_cases h1 : xy.1 = r.fst
      · have h2 : xy.2 ≠ r.fst := by intro h2; exact ne_of_lt hxy.2 (h1.trans h2.symm)
        have hd2 : degF (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) xy.2 = 0 := by
          dsimp [degF]
          apply Finset.sum_eq_zero; intro i _
          have hne : (⟨xy.2, i⟩ : GridIdx L m) ≠ r := fun h => h2 (congrArg (fun p : GridIdx L m => p.fst) h)
          exact Pi.single_eq_of_ne hne 1
        rw [hd2, mul_zero]
      · have hd1 : degF (Pi.single r (1 : ℕ) : GridIdx L m → ℕ) xy.1 = 0 := by
          dsimp [degF]
          apply Finset.sum_eq_zero; intro i _
          have hne : (⟨xy.1, i⟩ : GridIdx L m) ≠ r := fun h => h1 (congrArg (fun p : GridIdx L m => p.fst) h)
          exact Pi.single_eq_of_ne hne 1
        rw [hd1, zero_mul]
    exact hzero
  · rfl

lemma cross_decomp {L m : ℕ} (a b : GridIdx L m → ℕ) :
    cross a b =
      (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) +
      (∑ x : Fin L, ∑ y : Fin L, if y < x then degF a x * degF b y else 0) := by
  dsimp [cross, degF]
  rw [Fintype.sum_prod_type]
  let e : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun p => (p.fst, p.snd)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (∑ r : GridIdx L m, ∑ s : GridIdx L m, if s < r then a r * b s else 0) =
      ∑ x : Fin L, ∑ i : Fin m, ∑ y : Fin L, ∑ j : Fin m,
        if (⟨y, j⟩ : GridIdx L m) < ⟨x, i⟩ then a ⟨x, i⟩ * b ⟨y, j⟩ else 0 := by
    trans (∑ p : Fin L × Fin m, ∑ s : GridIdx L m, if s < ⟨p.1, p.2⟩ then a ⟨p.1, p.2⟩ * b s else 0)
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro i _
      trans (∑ q : Fin L × Fin m, if (⟨q.1, q.2⟩ : GridIdx L m) < ⟨x, i⟩ then a ⟨x, i⟩ * b ⟨q.1, q.2⟩ else 0)
      · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
  rw [h1]
  have h2 : (∑ x : Fin L, ∑ y : Fin L, if y < x then (∑ i : Fin m, a ⟨x, i⟩) * (∑ j : Fin m, b ⟨y, j⟩) else 0) =
      ∑ x : Fin L, ∑ i : Fin m, ∑ y : Fin L, ∑ j : Fin m,
        if y < x then a ⟨x, i⟩ * b ⟨y, j⟩ else 0 := by
    apply Finset.sum_congr rfl; intro x _
    have hinner : ∀ y : Fin L,
        (if y < x then (∑ i : Fin m, a ⟨x, i⟩) * (∑ j : Fin m, b ⟨y, j⟩) else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if y < x then a ⟨x, i⟩ * b ⟨y, j⟩ else 0 := by
      intro y
      by_cases hyx : y < x
      · simp only [hyx, ↓reduceIte, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
      · simp [hyx]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have h3 : (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) =
      ∑ x : Fin L, ∑ i : Fin m, ∑ y : Fin L, ∑ j : Fin m,
        if y = x ∧ j < i then a ⟨x, i⟩ * b ⟨y, j⟩ else 0 := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro i _
    symm
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; apply Finset.sum_eq_zero; intro j _; simp [hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have hlt_iff : ((⟨y, j⟩ : GridIdx L m) < ⟨x, i⟩) ↔ (y < x ∨ (y = x ∧ j < i)) :=
    GridIdx.lt_iff ⟨y, j⟩ ⟨x, i⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have hne : y ≠ x := ne_of_lt hlt
    simp [hlt_iff, hlt, hne]
  · subst heq
    simp [hlt_iff]
  · have hne : y ≠ x := ne_of_gt hgt
    have hnlt : ¬ (y < x) := not_lt.mpr (le_of_lt hgt)
    simp [hlt_iff, hnlt, hne]

lemma permSign_cross {L m : ℕ} (eI : FactorIdx G p ≃ Fin L) (g : G) (a b : GridIdx L m → ℕ)
    (k : Type) [Field k] :
    (-1 : k) ^ permSign eI g (a + b) * (-1 : k) ^ cross (actExp eI g a) (actExp eI g b) =
      (-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b * (-1 : k) ^ cross a b := by
  have hwithin :
      (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m,
        if j < i then actExp eI g a ⟨x, i⟩ * actExp eI g b ⟨x, j⟩ else 0) =
      (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) := by
    exact Fintype.sum_bijective (gPerm eI g⁻¹) (gPerm_bijective eI g⁻¹) _ _ (fun _ => rfl)
  have hbetween_g :
      (∑ u : Fin L, ∑ v : Fin L, if v < u then degF (actExp eI g a) u * degF (actExp eI g b) v else 0) =
      ∑ xy ∈ (Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)),
        if gPerm eI g xy.1 < gPerm eI g xy.2 then degF a xy.2 * degF b xy.1
        else degF a xy.1 * degF b xy.2 := by
    have hreidx : (∑ u : Fin L, ∑ v : Fin L, if v < u then degF (actExp eI g a) u * degF (actExp eI g b) v else 0) =
        ∑ x : Fin L, ∑ y : Fin L, if gPerm eI g y < gPerm eI g x then degF a x * degF b y else 0 := by
      symm
      refine Fintype.sum_bijective (gPerm eI g) (gPerm_bijective eI g) _ _ (fun x => ?_)
      refine Fintype.sum_bijective (gPerm eI g) (gPerm_bijective eI g) _ _ (fun y => ?_)
      simp [degF_actExp, gPerm_inv_cancel]
    rw [hreidx]
    let f : Fin L → Fin L → ℕ := fun x y => if gPerm eI g y < gPerm eI g x then degF a x * degF b y else 0
    change ∑ x : Fin L, ∑ y : Fin L, f x y = _
    have hsp : ∑ x : Fin L, ∑ y : Fin L, f x y =
        (∑ x : Fin L, ∑ y : Fin L, if x < y then f x y else 0) +
        (∑ x : Fin L, ∑ y : Fin L, if y < x then f x y else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [f]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]
    rw [hsp, Finset.sum_comm (f := fun x y => if y < x then f x y else 0), ← Finset.sum_add_distrib]
    have hprod : ∑ x : Fin L, ((∑ y : Fin L, if x < y then f x y else 0) + (∑ y : Fin L, if x < y then f y x else 0)) =
        ∑ xy : Fin L × Fin L, if xy.1 < xy.2 then f xy.1 xy.2 + f xy.2 xy.1 else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      split_ifs <;> simp
    rw [hprod, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    have hne : gPerm eI g xy.1 ≠ gPerm eI g xy.2 :=
      fun h => ne_of_lt hxy.2 ((gPerm_bijective eI g).injective h)
    dsimp [f]
    by_cases hlt : gPerm eI g xy.1 < gPerm eI g xy.2
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · have hgt : gPerm eI g xy.2 < gPerm eI g xy.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp [hlt, hgt]
  have hbetween_id :
      (∑ x : Fin L, ∑ y : Fin L, if y < x then degF a x * degF b y else 0) =
      ∑ xy ∈ (Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)),
        degF a xy.2 * degF b xy.1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [cross_decomp (actExp eI g a) (actExp eI g b), cross_decomp a b,
    hwithin, hbetween_g, hbetween_id, pow_add, pow_add]
  have hcancel : ∀ u v w : k, v = w → u * (v) = u * (w) := fun _ _ _ h => congrArg _ h
  calc
    (-1 : k) ^ permSign eI g (a + b) *
        ((-1 : k) ^ (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) *
          (-1 : k) ^ ∑ xy ∈ Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2),
            if gPerm eI g xy.1 < gPerm eI g xy.2 then degF a xy.2 * degF b xy.1 else degF a xy.1 * degF b xy.2)
        = (-1 : k) ^ (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) *
          ((-1 : k) ^ permSign eI g (a + b) *
            (-1 : k) ^ ∑ xy ∈ Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2),
              if gPerm eI g xy.1 < gPerm eI g xy.2 then degF a xy.2 * degF b xy.1 else degF a xy.1 * degF b xy.2) := by ring
    _ = (-1 : k) ^ (∑ x : Fin L, ∑ i : Fin m, ∑ j : Fin m, if j < i then a ⟨x, i⟩ * b ⟨x, j⟩ else 0) *
          ((-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b *
            (-1 : k) ^ ∑ xy ∈ Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2),
              degF a xy.2 * degF b xy.1) := by
          congr 1
          rw [neg_one_pow_permSign, neg_one_pow_permSign, neg_one_pow_permSign,
            ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro xy hxy
          rw [Finset.mem_filter] at hxy
          have hne : gPerm eI g xy.1 ≠ gPerm eI g xy.2 :=
            fun h => ne_of_lt hxy.2 ((gPerm_bijective eI g).injective h)
          by_cases hlt : gPerm eI g xy.1 < gPerm eI g xy.2
          · have hgt : ¬ gPerm eI g xy.2 < gPerm eI g xy.1 := not_lt.mpr (le_of_lt hlt)
            simp [hlt, hgt]
          · have hgt : gPerm eI g xy.2 < gPerm eI g xy.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            simp only [hlt, hgt, ↓reduceIte, degF_add, ← pow_add]
            have hexp : (degF a xy.1 + degF b xy.1) * (degF a xy.2 + degF b xy.2) + degF a xy.1 * degF b xy.2 =
                degF a xy.1 * degF a xy.2 + degF b xy.1 * degF b xy.2 + degF a xy.2 * degF b xy.1 +
                  2 * (degF a xy.1 * degF b xy.2) := by ring
            rw [hexp, pow_add, neg_one_pow_two_mul, mul_one]
    _ = _ := by ring

lemma permSign_prefixDeg {L m : ℕ} [NeZero m] (eI : FactorIdx G p ≃ Fin L) (g : G)
    (a : GridIdx L m → ℕ) (r : GridIdx L m) (hodd : Odd (a r)) (k : Type) [Field k] :
    (-1 : k) ^ permSign eI g (a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) *
        (-1 : k) ^ prefixDeg a r =
      (-1 : k) ^ permSign eI g a *
        (-1 : k) ^ prefixDeg (actExp eI g a) ⟨gPerm eI g r.fst, r.snd⟩ := by
  let a' : GridIdx L m → ℕ := a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1
  have hr1 : 1 ≤ a r := by obtain ⟨t, ht⟩ := hodd; omega
  have hdegF : ∀ x : Fin L, degF a' x = degF a x + if x = r.fst then 1 else 0 := by
    intro x
    dsimp [degF, a']
    by_cases hxr : x = r.fst
    · subst hxr
      rw [if_pos rfl]
      have hsum1 : ∀ i : Fin m,
          ((a - Pi.single r (1 : ℕ) + 2 • Pi.single (prevGrid r) (1 : ℕ)) : GridIdx L m → ℕ) ⟨r.fst, i⟩ +
            (if i = r.snd then 1 else 0) =
          a ⟨r.fst, i⟩ + 2 * (if i = (prevGrid r).snd then 1 else 0) := by
        intro i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hprev_fst : (prevGrid r).fst = r.fst := rfl
        have hgrid_ext : ∀ (p q : GridIdx L m), p.fst = q.fst → p.snd = q.snd → p = q := by
          intro p q h1 h2; cases p; cases q; simp only [GridIdx.mk.injEq]; exact ⟨h1, h2⟩
        by_cases hi1 : i = r.snd
        · have heq1 : (⟨r.fst, i⟩ : GridIdx L m) = r := hgrid_ext _ _ rfl hi1
          by_cases hi2 : i = (prevGrid r).snd
          · have heq2 : (⟨r.fst, i⟩ : GridIdx L m) = prevGrid r := hgrid_ext _ _ hprev_fst.symm hi2
            rw [if_pos heq1, if_pos heq2, if_pos hi1, if_pos hi2, heq1]; omega
          · have hne2 : (⟨r.fst, i⟩ : GridIdx L m) ≠ prevGrid r := fun h => hi2 (congrArg (fun q : GridIdx L m => q.snd) h)
            rw [if_pos heq1, if_neg hne2, if_pos hi1, if_neg hi2, heq1]; omega
        · have hne1 : (⟨r.fst, i⟩ : GridIdx L m) ≠ r := fun h => hi1 (congrArg (fun q : GridIdx L m => q.snd) h)
          by_cases hi2 : i = (prevGrid r).snd
          · have heq2 : (⟨r.fst, i⟩ : GridIdx L m) = prevGrid r := hgrid_ext _ _ hprev_fst.symm hi2
            rw [if_neg hne1, if_pos heq2, if_neg hi1, if_pos hi2]; omega
          · have hne2 : (⟨r.fst, i⟩ : GridIdx L m) ≠ prevGrid r := fun h => hi2 (congrArg (fun q : GridIdx L m => q.snd) h)
            rw [if_neg hne1, if_neg hne2, if_neg hi1, if_neg hi2]; omega
      have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hsum1 i)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at htot
      have hfin : (∑ i : Fin m, ((a - Pi.single r (1 : ℕ) + 2 • Pi.single (prevGrid r) (1 : ℕ)) : GridIdx L m → ℕ) ⟨r.fst, i⟩) =
        (∑ i : Fin m, a ⟨r.fst, i⟩) + 1 := by omega
      exact hfin
    · rw [if_neg hxr, add_zero]
      apply Finset.sum_congr rfl; intro i _
      have hne1 : (⟨x, i⟩ : GridIdx L m) ≠ r := fun h => hxr (congrArg (fun q : GridIdx L m => q.fst) h)
      have hne2 : (⟨x, i⟩ : GridIdx L m) ≠ prevGrid r := fun h => hxr (congrArg (fun q : GridIdx L m => q.fst) h)
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  have hpref_decomp : ∀ (b : GridIdx L m → ℕ) (q₀ : GridIdx L m),
      prefixDeg b q₀ = (∑ x : Fin L, if x < q₀.fst then degF b x else 0) +
        (∑ i : Fin m, if i < q₀.snd then b ⟨q₀.fst, i⟩ else 0) := by
    intro b q₀
    dsimp [prefixDeg, degF]
    let e : GridIdx L m ≃ Fin L × Fin m :=
      { toFun := fun p => (p.fst, p.snd)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsplit_sum : (∑ r : GridIdx L m, if r < q₀ then b r else 0) =
        ∑ x : Fin L, ∑ i : Fin m, if (⟨x, i⟩ : GridIdx L m) < q₀ then b ⟨x, i⟩ else 0 := by
      trans (∑ p : Fin L × Fin m, if (⟨p.1, p.2⟩ : GridIdx L m) < q₀ then b ⟨p.1, p.2⟩ else 0)
      · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
    rw [hsplit_sum]
    have h2 : (∑ i : Fin m, if i < q₀.snd then b ⟨q₀.fst, i⟩ else 0) =
        ∑ x : Fin L, if x = q₀.fst then ∑ i : Fin m, if i < q₀.snd then b ⟨x, i⟩ else 0 else 0 := by
      simp
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rcases lt_trichotomy x q₀.fst with hlt | heq | hgt
    · have hne : x ≠ q₀.fst := ne_of_lt hlt
      simp only [hlt, hne, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro i _
      have : (⟨x, i⟩ : GridIdx L m) < q₀ := (GridIdx.lt_iff ⟨x, i⟩ q₀).mpr (Or.inl hlt)
      simp [this]
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      apply Finset.sum_congr rfl; intro i _
      have : ((⟨q₀.fst, i⟩ : GridIdx L m) < q₀) ↔ i < q₀.snd := by
        rw [GridIdx.lt_iff]; simp
      simp [this]
    · have hne : x ≠ q₀.fst := ne_of_gt hgt
      have hnlt : ¬ x < q₀.fst := not_lt.mpr (le_of_lt hgt)
      simp only [hnlt, hne, ↓reduceIte, add_zero]
      apply Finset.sum_eq_zero; intro i _
      have : ¬ ((⟨x, i⟩ : GridIdx L m) < q₀) := by
        rw [GridIdx.lt_iff]
        rintro (h1 | ⟨h2, _⟩)
        · exact hnlt h1
        · exact hne h2
      simp [this]
  have hwithin_eq : (∑ i : Fin m, if i < r.snd then actExp eI g a ⟨gPerm eI g r.fst, i⟩ else 0) =
      ∑ i : Fin m, if i < r.snd then a ⟨r.fst, i⟩ else 0 := by
    apply Finset.sum_congr rfl; intro i _; simp [actExp, gPerm_inv_cancel]
  have hout_g : (∑ u : Fin L, if u < gPerm eI g r.fst then degF (actExp eI g a) u else 0) =
      ∑ x : Fin L, if gPerm eI g x < gPerm eI g r.fst then degF a x else 0 := by
    symm
    refine Fintype.sum_bijective (gPerm eI g) (gPerm_bijective eI g) _ _ (fun x => ?_)
    simp [degF_actExp, gPerm_inv_cancel]
  have hps_diff : (-1 : k) ^ permSign eI g a' =
      (-1 : k) ^ permSign eI g a *
        ∏ x : Fin L,
          if (x < r.fst ∧ gPerm eI g r.fst < gPerm eI g x) ∨
             (r.fst < x ∧ gPerm eI g x < gPerm eI g r.fst) then
            (-1 : k) ^ degF a x
          else 1 := by
    rw [neg_one_pow_permSign, neg_one_pow_permSign]
    let S := Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)
    have hprod_eq : ∏ xy ∈ S, (if gPerm eI g xy.2 < gPerm eI g xy.1 then (-1 : k) ^ (degF a' xy.1 * degF a' xy.2) else 1) =
        (∏ xy ∈ S, (if gPerm eI g xy.2 < gPerm eI g xy.1 then (-1 : k) ^ (degF a xy.1 * degF a xy.2) else 1)) *
        (∏ xy ∈ S, (if gPerm eI g xy.2 < gPerm eI g xy.1 then
          (-1 : k) ^ ((if xy.1 = r.fst then degF a xy.2 else 0) + (if xy.2 = r.fst then degF a xy.1 else 0)) else 1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro xy hxy
      rw [Finset.mem_filter] at hxy
      by_cases hlt : gPerm eI g xy.2 < gPerm eI g xy.1
      · simp only [hlt, ↓reduceIte, ← pow_add, hdegF xy.1, hdegF xy.2]
        have hexp : (degF a xy.1 + if xy.1 = r.fst then 1 else 0) * (degF a xy.2 + if xy.2 = r.fst then 1 else 0) =
            degF a xy.1 * degF a xy.2 +
              ((if xy.1 = r.fst then degF a xy.2 else 0) + (if xy.2 = r.fst then degF a xy.1 else 0)) := by
          by_cases h1 : xy.1 = r.fst
          · have h2 : xy.2 ≠ r.fst := fun h2 => ne_of_lt hxy.2 (h1.trans h2.symm)
            simp only [h1, h2, ↓reduceIte, add_zero]; ring
          · by_cases h2 : xy.2 = r.fst
            · simp only [h1, h2, ↓reduceIte, add_zero, zero_add]; ring
            · simp [h1, h2]
        rw [hexp]
      · simp [hlt]
    rw [hprod_eq]
    congr 1
    have hsplit_S :
        (∏ xy ∈ S, (if gPerm eI g xy.2 < gPerm eI g xy.1 then
          (-1 : k) ^ ((if xy.1 = r.fst then degF a xy.2 else 0) + (if xy.2 = r.fst then degF a xy.1 else 0)) else 1)) =
        (∏ x : Fin L, if r.fst < x ∧ gPerm eI g x < gPerm eI g r.fst then (-1 : k) ^ degF a x else 1) *
        (∏ x : Fin L, if x < r.fst ∧ gPerm eI g r.fst < gPerm eI g x then (-1 : k) ^ degF a x else 1) := by
      have hfactor : ∀ xy ∈ S,
          (if gPerm eI g xy.2 < gPerm eI g xy.1 then
            (-1 : k) ^ ((if xy.1 = r.fst then degF a xy.2 else 0) + (if xy.2 = r.fst then degF a xy.1 else 0)) else 1) =
          (if xy.1 = r.fst ∧ gPerm eI g xy.2 < gPerm eI g xy.1 then (-1 : k) ^ degF a xy.2 else 1) *
          (if xy.2 = r.fst ∧ gPerm eI g xy.2 < gPerm eI g xy.1 then (-1 : k) ^ degF a xy.1 else 1) := by
        intro xy hxy
        rw [Finset.mem_filter] at hxy
        by_cases hlt : gPerm eI g xy.2 < gPerm eI g xy.1
        · by_cases h1 : xy.1 = r.fst
          · have h2 : xy.2 ≠ r.fst := fun h2 => ne_of_lt hxy.2 (h1.trans h2.symm)
            simp [hlt, h1, h2]
          · by_cases h2 : xy.2 = r.fst
            · simp [hlt, h1, h2]
            · simp [hlt, h1, h2]
        · simp [hlt]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_filter, Fintype.prod_prod_type]
        rw [Finset.prod_eq_single r.fst]
        · apply Finset.prod_congr rfl; intro y _
          by_cases hlt : r.fst < y <;> simp [hlt]
        · intro x _ hx; apply Finset.prod_eq_one; intro y _; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_comm]
        rw [Finset.prod_eq_single r.fst]
        · apply Finset.prod_congr rfl; intro x _
          by_cases hlt : x < r.fst <;> simp [hlt]
        · intro y _ hy; apply Finset.prod_eq_one; intro x _; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit_S, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro x _
    rcases lt_trichotomy x r.fst with hlt | rfl | hgt
    · have hngt : ¬ r.fst < x := not_lt.mpr (le_of_lt hlt)
      by_cases hg : gPerm eI g r.fst < gPerm eI g x <;> simp [hlt, hngt, hg]
    · simp
    · have hnlt : ¬ x < r.fst := not_lt.mpr (le_of_lt hgt)
      by_cases hg : gPerm eI g x < gPerm eI g r.fst <;> simp [hgt, hnlt, hg]
  rw [hpref_decomp a r, hpref_decomp (actExp eI g a) ⟨gPerm eI g r.fst, r.snd⟩,
    hwithin_eq, hout_g, pow_add, pow_add, hps_diff]
  have hprod_match :
      (∏ x : Fin L, if (x < r.fst ∧ gPerm eI g r.fst < gPerm eI g x) ∨ (r.fst < x ∧ gPerm eI g x < gPerm eI g r.fst)
          then (-1 : k) ^ degF a x else 1) *
        (-1 : k) ^ (∑ x : Fin L, if x < r.fst then degF a x else 0) =
      (-1 : k) ^ (∑ x : Fin L, if gPerm eI g x < gPerm eI g r.fst then degF a x else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro x _
    rcases lt_trichotomy x r.fst with hlt | rfl | hgt
    · have hne : gPerm eI g x ≠ gPerm eI g r.fst := fun h => ne_of_lt hlt ((gPerm_bijective eI g).injective h)
      have hngt : ¬ r.fst < x := not_lt.mpr (le_of_lt hlt)
      by_cases hg : gPerm eI g x < gPerm eI g r.fst
      · have hg' : ¬ gPerm eI g r.fst < gPerm eI g x := not_lt.mpr (le_of_lt hg)
        simp [hlt, hngt, hg, hg']
      · have hg' : gPerm eI g r.fst < gPerm eI g x := lt_of_le_of_ne (not_lt.mp hg) hne.symm
        simp [hlt, hngt, hg, hg', ← pow_add, ← two_mul, neg_one_pow_two_mul]
    · simp
    · have hne : gPerm eI g x ≠ gPerm eI g r.fst := fun h => ne_of_gt hgt ((gPerm_bijective eI g).injective h)
      have hnlt : ¬ x < r.fst := not_lt.mpr (le_of_lt hgt)
      by_cases hg : gPerm eI g x < gPerm eI g r.fst
      · simp [hgt, hnlt, hg]
      · simp [hgt, hnlt, hg]
  calc
    ((-1 : k) ^ permSign eI g a *
        ∏ x : Fin L, if (x < r.fst ∧ gPerm eI g r.fst < gPerm eI g x) ∨ (r.fst < x ∧ gPerm eI g x < gPerm eI g r.fst)
          then (-1 : k) ^ degF a x else 1) *
        ((-1 : k) ^ (∑ x : Fin L, if x < r.fst then degF a x else 0) *
          (-1 : k) ^ (∑ i : Fin m, if i < r.snd then a ⟨r.fst, i⟩ else 0))
        = (-1 : k) ^ permSign eI g a *
          (((∏ x : Fin L, if (x < r.fst ∧ gPerm eI g r.fst < gPerm eI g x) ∨ (r.fst < x ∧ gPerm eI g x < gPerm eI g r.fst)
              then (-1 : k) ^ degF a x else 1) *
            (-1 : k) ^ (∑ x : Fin L, if x < r.fst then degF a x else 0)) *
          (-1 : k) ^ (∑ i : Fin m, if i < r.snd then a ⟨r.fst, i⟩ else 0)) := by ring
    _ = _ := by rw [hprod_match]

-- Vertex AddAction, Torsor Equivalence, and Group Action on TotalAlg

section VertexTorsor

variable {L m q : ℕ} [NeZero m] [NeZero q]
variable {embedding : ∀ g : PrimeElts G p, Subgroup.zpowers g.val →* Multiplicative (ZMod q)}

def vaddVertex (eI : FactorIdx G p ≃ Fin L) (t : Fin L → ZMod q)
    (v : vertexSpace p embedding) : vertexSpace p embedding :=
  fun g₀ =>
    ⟨fun x => Multiplicative.ofAdd (t (eI ⟨g₀, QuotientGroup.mk x⟩)) * (v g₀).val x,
     fun x h => by
       have hq : QuotientGroup.mk (s := Subgroup.zpowers g₀.val) (x * h.val) = QuotientGroup.mk x :=
         (QuotientGroup.eq.mpr (by simp)).symm
       show Multiplicative.ofAdd (t (eI ⟨g₀, QuotientGroup.mk (x * h.val)⟩)) * (v g₀).val (x * h.val) = _
       rw [hq, (v g₀).property x h, mul_assoc]⟩

def instAddActionVertex (eI : FactorIdx G p ≃ Fin L) :
    AddAction (Fin L → ZMod q) (vertexSpace p embedding) where
  vadd := vaddVertex eI
  zero_vadd v := by
    funext g₀; apply Subtype.ext; funext x
    change Multiplicative.ofAdd ((0 : Fin L → ZMod q) _) * (v g₀).val x = (v g₀).val x
    simp
  add_vadd t₁ t₂ v := by
    funext g₀; apply Subtype.ext; funext x
    change Multiplicative.ofAdd ((t₁ + t₂) _) * (v g₀).val x =
      Multiplicative.ofAdd (t₁ _) * (Multiplicative.ofAdd (t₂ _) * (v g₀).val x)
    simp [ofAdd_add, mul_assoc]

lemma vaddVertex_smul (eI : FactorIdx G p ≃ Fin L) (g : G) (t : Fin L → ZMod q)
    (v : vertexSpace p embedding) :
    g • vaddVertex eI t v = vaddVertex eI (fun x => t (gPerm eI g⁻¹ x)) (g • v) := by
  funext g₀; apply Subtype.ext; funext x
  change Multiplicative.ofAdd (t (eI ⟨g₀, QuotientGroup.mk (g⁻¹ * x)⟩)) * (v g₀).val (g⁻¹ * x) =
    Multiplicative.ofAdd (t (gPerm eI g⁻¹ (eI ⟨g₀, QuotientGroup.mk x⟩))) * (v g₀).val (g⁻¹ * x)
  have hg : gPerm eI g⁻¹ (eI ⟨g₀, QuotientGroup.mk x⟩) = eI ⟨g₀, QuotientGroup.mk (g⁻¹ * x)⟩ := by
    dsimp [gPerm, factorSmul]
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hg]

noncomputable def vertexEquiv (eI : FactorIdx G p ≃ Fin L) :
    vertexSpace p embedding ≃ (Fin L → ZMod q) where
  toFun v x := Multiplicative.toAdd
    (covariantEquiv (Subgroup.zpowers (eI.symm x).1.val) (embedding (eI.symm x).1) (v (eI.symm x).1) (eI.symm x).2)
  invFun w g₀ := (covariantEquiv (Subgroup.zpowers g₀.val) (embedding g₀)).symm
    (fun a => Multiplicative.ofAdd (w (eI ⟨g₀, a⟩)))
  left_inv v := by
    funext g₀
    apply (covariantEquiv (Subgroup.zpowers g₀.val) (embedding g₀)).injective
    rw [Equiv.apply_symm_apply]
    funext a
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp
  right_inv w := by
    funext x
    simp only [Equiv.apply_symm_apply, Sigma.eta, toAdd_ofAdd]

lemma vertexEquiv_vadd (eI : FactorIdx G p ≃ Fin L) (t : Fin L → ZMod q)
    (v : vertexSpace p embedding) :
    vertexEquiv eI (vaddVertex eI t v) = t + vertexEquiv eI v := by
  funext x
  change Multiplicative.toAdd
      (Multiplicative.ofAdd (t (eI ⟨(eI.symm x).1, QuotientGroup.mk (eI.symm x).2.out⟩)) *
        (v (eI.symm x).1).val (eI.symm x).2.out) =
    t x + Multiplicative.toAdd ((v (eI.symm x).1).val (eI.symm x).2.out)
  have hmk : QuotientGroup.mk (s := Subgroup.zpowers (eI.symm x).1.val) (eI.symm x).2.out = (eI.symm x).2 :=
    Quotient.out_eq _
  rw [hmk, Sigma.eta, Equiv.apply_symm_apply, toAdd_mul, toAdd_ofAdd]

lemma weight_actExp (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ) (x : Fin L) :
    weight (gridWeight L m q) (actExp eI g a) x =
      weight (gridWeight L m q) a (gPerm eI g⁻¹ x) := by
  dsimp [weight, actExp]
  let φ : GridIdx L m ≃ GridIdx L m :=
    { toFun := fun r => ⟨gPerm eI g⁻¹ r.fst, r.snd⟩
      invFun := fun r => ⟨gPerm eI g r.fst, r.snd⟩
      left_inv := fun r => by cases r; simp [gPerm_cancel_inv]
      right_inv := fun r => by cases r; simp [gPerm_inv_cancel] }
  have hsum : (∑ r : GridIdx L m, a ⟨gPerm eI g⁻¹ r.fst, r.snd⟩ • gridWeight L m q r) x =
      ∑ r : GridIdx L m, a ⟨gPerm eI g⁻¹ r.fst, r.snd⟩ • gridWeight L m q r x := by
    simp [Finset.sum_apply]
  have hsum2 : (∑ r : GridIdx L m, a r • gridWeight L m q r) (gPerm eI g⁻¹ x) =
      ∑ r : GridIdx L m, a r • gridWeight L m q r (gPerm eI g⁻¹ x) := by
    simp [Finset.sum_apply]
  rw [hsum, hsum2]
  refine Fintype.sum_bijective φ φ.bijective _ _ (fun r => ?_)
  dsimp [φ, gridWeight]
  congr 1
  by_cases h : x = r.fst
  · subst h; simp [Pi.single_eq_same]
  · have h' : gPerm eI g⁻¹ x ≠ gPerm eI g⁻¹ r.fst :=
      fun heq => h ((gPerm_bijective eI g⁻¹).injective heq)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

lemma smul_vadd_weight (eI : FactorIdx G p ≃ Fin L) (g : G) (a : GridIdx L m → ℕ)
    (v : vertexSpace p embedding) :
    letI := instAddActionVertex (embedding := embedding) eI
    g • (weight (gridWeight L m q) a +ᵥ v) =
      weight (gridWeight L m q) (actExp eI g a) +ᵥ (g • v) := by
  letI := instAddActionVertex (embedding := embedding) eI
  change g • vaddVertex eI (weight (gridWeight L m q) a) v =
    vaddVertex eI (weight (gridWeight L m q) (actExp eI g a)) (g • v)
  rw [vaddVertex_smul]
  congr 1
  funext x
  exact (weight_actExp eI g a x).symm

-- Group action on TotalAlg (gridWeight L m q) (vertexSpace p embedding) k

noncomputable def gActSingle (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k]
    (g : G) (a : GridIdx L m → ℕ) (f : vertexSpace p embedding → k) :
    letI := instAddActionVertex (embedding := embedding) eI
    TotalAlg (gridWeight L m q) (vertexSpace p embedding) k :=
  letI := instAddActionVertex (embedding := embedding) eI
  (-1 : k) ^ permSign eI g a •
    TotalAlg.single (gridWeight L m q) (actExp eI g a) (fun v => f (g⁻¹ • v))

noncomputable def gAct (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) :
    letI := instAddActionVertex (embedding := embedding) eI
    TotalAlg (gridWeight L m q) (vertexSpace p embedding) k →ₗ[k]
    TotalAlg (gridWeight L m q) (vertexSpace p embedding) k :=
  letI := instAddActionVertex (embedding := embedding) eI
  { toFun := fun x => x.toFinsupp.sum (gActSingle (m := m) (q := q) eI k g)
    map_add' := fun x y => by
      apply Finsupp.sum_add_index
      · intro a _
        change (-1 : k) ^ permSign eI g a • TotalAlg.single (gridWeight L m q) (actExp eI g a) 0 = 0
        rw [TotalAlg.single_zero, smul_zero]
      · intro a _ f₁ f₂; dsimp [gActSingle]
        rw [← smul_add]; congr 1
        exact TotalAlg.ext (Finsupp.single_add (actExp eI g a)
          (fun v => f₁ (g⁻¹ • v)) (fun v => f₂ (g⁻¹ • v)))
    map_smul' := fun c x => by
      dsimp only [RingHom.id_apply]
      have h0 : ∀ a, gActSingle (m := m) (q := q) (embedding := embedding) eI k g a 0 = 0 := fun a => by
        change (-1 : k) ^ permSign eI g a • TotalAlg.single (gridWeight L m q) (actExp eI g a) 0 = 0
        rw [TotalAlg.single_zero, smul_zero]
      have hadd : ∀ a f₁ f₂,
          gActSingle (m := m) (q := q) (embedding := embedding) eI k g a (f₁ + f₂) =
            gActSingle (m := m) (q := q) (embedding := embedding) eI k g a f₁ +
            gActSingle (m := m) (q := q) (embedding := embedding) eI k g a f₂ := fun a f₁ f₂ => by
        dsimp [gActSingle]; rw [← smul_add]; congr 1
        exact TotalAlg.ext (Finsupp.single_add (actExp eI g a)
          (fun v => f₁ (g⁻¹ • v)) (fun v => f₂ (g⁻¹ • v)))
      rcases x with ⟨F⟩
      change (c • F).sum (gActSingle (m := m) (q := q) eI k g) =
        c • F.sum (gActSingle (m := m) (q := q) eI k g)
      induction F using Finsupp.induction with
      | zero => simp [Finsupp.sum_zero_index]
      | single_add a f F ha hf ih =>
        rw [smul_add, Finsupp.sum_add_index (fun a' _ => h0 a') (fun a' _ => hadd a'),
          Finsupp.sum_add_index (fun a' _ => h0 a') (fun a' _ => hadd a'), smul_add, ih]
        congr 1
        rw [Finsupp.smul_single, Finsupp.sum_single_index (h0 a), Finsupp.sum_single_index (h0 a)]
        dsimp [gActSingle]
        rw [smul_comm]
        congr 1
        exact TotalAlg.single_smul (gridWeight L m q) (actExp eI g a) c (fun v => f (g⁻¹ • v)) }

lemma gAct_single (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k]
    (g : G) (a : GridIdx L m → ℕ) (f : vertexSpace p embedding → k) :
    letI := instAddActionVertex (embedding := embedding) eI
    gAct (m := m) (q := q) (embedding := embedding) eI k g
      (TotalAlg.single (gridWeight L m q) a f) =
    (-1 : k) ^ permSign eI g a •
      TotalAlg.single (gridWeight L m q) (actExp eI g a) (fun v => f (g⁻¹ • v)) := by
  letI := instAddActionVertex (embedding := embedding) eI
  change (Finsupp.single a f).sum (gActSingle (m := m) (q := q) eI k g) = _
  rw [Finsupp.sum_single_index (by
    change (-1 : k) ^ permSign eI g a • TotalAlg.single (gridWeight L m q) (actExp eI g a) 0 = 0
    rw [TotalAlg.single_zero, smul_zero])]
  rfl

lemma gAct_one (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ x : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k,
      gAct (m := m) (q := q) (embedding := embedding) eI k 1 x = x := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x
  induction x using TotalAlg.induction with
  | h0 => exact map_zero _
  | ha x y ih1 ih2 => rw [map_add, ih1, ih2]
  | hs a f =>
    rw [gAct_single, permSign_one, pow_zero, one_smul, actExp_one]
    congr 1; funext v; simp

lemma gAct_comp (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g₁ g₂ : G) :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ x : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k,
      gAct (m := m) (q := q) (embedding := embedding) eI k (g₁ * g₂) x =
      gAct (m := m) (q := q) (embedding := embedding) eI k g₁
        (gAct (m := m) (q := q) (embedding := embedding) eI k g₂ x) := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x y ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  | hs a f =>
    rw [gAct_single, gAct_single, map_smul, gAct_single, smul_smul,
      permSign_mul eI g₁ g₂ a k, actExp_mul]
    congr 2; funext v; simp [mul_inv_rev, mul_smul]

lemma gAct_mul (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ x y : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k,
      gAct (m := m) (q := q) (embedding := embedding) eI k g (x * y) =
      gAct (m := m) (q := q) (embedding := embedding) eI k g x *
      gAct (m := m) (q := q) (embedding := embedding) eI k g y := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x y
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x₁ x₂ ih1 ih2 => rw [add_mul, map_add, map_add, add_mul, ih1, ih2]
  | hs a f =>
    induction y using TotalAlg.induction with
    | h0 => simp
    | ha y₁ y₂ ih1 ih2 => rw [mul_add, map_add, map_add, mul_add, ih1, ih2]
    | hs b h =>
      change gAct (m := m) (q := q) eI k g (TotalAlg.mulFun _ _ _) = _
      rw [TotalAlg.mulFun_single, gAct_single, gAct_single, gAct_single,
        TotalAlg.smul_mul_assoc_aux, TotalAlg.mul_smul_comm_aux, smul_smul]
      change _ = _ • TotalAlg.mulFun _ _ _
      rw [TotalAlg.mulFun_single, actExp_add, ← TotalAlg.single_smul, ← TotalAlg.single_smul]
      congr 1
      funext v
      dsimp [vmonoMul]
      have hvw : weight (gridWeight L m q) (actExp eI g a) +ᵥ v =
          g • (weight (gridWeight L m q) a +ᵥ (g⁻¹ • v)) := by
        rw [smul_vadd_weight, smul_inv_smul]
      have hvw' : g⁻¹ • (weight (gridWeight L m q) (actExp eI g a) +ᵥ v) =
          weight (gridWeight L m q) a +ᵥ (g⁻¹ • v) := by
        rw [hvw, inv_smul_smul]
      change (-1 : k) ^ permSign eI g (a + b) * ((-1 : k) ^ cross a b * (f (g⁻¹ • v) * h (weight (gridWeight L m q) a +ᵥ (g⁻¹ • v)))) =
        ((-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b) *
          ((-1 : k) ^ cross (actExp eI g a) (actExp eI g b) *
            (f (g⁻¹ • v) * h (g⁻¹ • (weight (gridWeight L m q) (actExp eI g a) +ᵥ v))))
      rw [hvw']
      have hps := permSign_cross eI g a b k
      have hps' : (-1 : k) ^ permSign eI g (a + b) * (-1 : k) ^ cross a b =
          (-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b *
            (-1 : k) ^ cross (actExp eI g a) (actExp eI g b) := by
        have hc : (-1 : k) ^ cross (actExp eI g a) (actExp eI g b) * (-1 : k) ^ cross (actExp eI g a) (actExp eI g b) = 1 := by
          rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
        have hc2 : (-1 : k) ^ cross a b * (-1 : k) ^ cross a b = 1 := by
          rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
        calc
          (-1 : k) ^ permSign eI g (a + b) * (-1 : k) ^ cross a b
              = ((-1 : k) ^ permSign eI g (a + b) * (-1 : k) ^ cross (actExp eI g a) (actExp eI g b)) *
                  ((-1 : k) ^ cross (actExp eI g a) (actExp eI g b) * (-1 : k) ^ cross a b) := by
                rw [mul_assoc, ← mul_assoc ((-1 : k) ^ cross (actExp eI g a) (actExp eI g b)), hc, one_mul]
          _ = ((-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b * (-1 : k) ^ cross a b) *
                ((-1 : k) ^ cross (actExp eI g a) (actExp eI g b) * (-1 : k) ^ cross a b) := by rw [hps]
          _ = (-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b *
                (-1 : k) ^ cross (actExp eI g a) (actExp eI g b) * ((-1 : k) ^ cross a b * (-1 : k) ^ cross a b) := by ring
          _ = _ := by rw [hc2, mul_one]
      calc
        (-1 : k) ^ permSign eI g (a + b) * ((-1 : k) ^ cross a b * (f (g⁻¹ • v) * h (weight (gridWeight L m q) a +ᵥ (g⁻¹ • v))))
            = ((-1 : k) ^ permSign eI g (a + b) * (-1 : k) ^ cross a b) * (f (g⁻¹ • v) * h (weight (gridWeight L m q) a +ᵥ (g⁻¹ • v))) := by ring
        _ = ((-1 : k) ^ permSign eI g a * (-1 : k) ^ permSign eI g b * (-1 : k) ^ cross (actExp eI g a) (actExp eI g b)) *
              (f (g⁻¹ • v) * h (weight (gridWeight L m q) a +ᵥ (g⁻¹ • v))) := by rw [hps']
        _ = _ := by ring

lemma gAct_θAlg (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) :
    letI := instAddActionVertex (embedding := embedding) eI
    gAct (m := m) (q := q) (embedding := embedding) eI k g
      (θAlg L m q (vertexSpace p embedding) k) =
    θAlg L m q (vertexSpace p embedding) k := by
  letI := instAddActionVertex (embedding := embedding) eI
  dsimp [θAlg]
  rw [map_sum]
  let φ : GridIdx L m ≃ GridIdx L m :=
    { toFun := fun r => ⟨gPerm eI g r.fst, r.snd⟩
      invFun := fun r => ⟨gPerm eI g⁻¹ r.fst, r.snd⟩
      left_inv := fun r => by cases r; simp [gPerm_inv_cancel]
      right_inv := fun r => by cases r; simp [gPerm_cancel_inv] }
  refine Fintype.sum_bijective φ φ.bijective _ _ (fun r => ?_)
  rw [gAct_single, permSign_single, pow_zero, one_smul]
  congr 1
  ext s
  dsimp [actExp, φ]
  by_cases hs : s = ⟨gPerm eI g r.fst, r.snd⟩
  · subst hs; simp [gPerm_inv_cancel]
  · have hs' : (⟨gPerm eI g⁻¹ s.fst, s.snd⟩ : GridIdx L m) ≠ r := by
      intro heq; apply hs
      cases s; cases r; simp only [GridIdx.mk.injEq] at heq ⊢
      exact ⟨by rw [← heq.1, gPerm_cancel_inv], heq.2⟩
    simp [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hs']

lemma gAct_δAlg (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ x : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k,
      gAct (m := m) (q := q) (embedding := embedding) eI k g (δAlg L m q (vertexSpace p embedding) k x) =
      δAlg L m q (vertexSpace p embedding) k (gAct (m := m) (q := q) (embedding := embedding) eI k g x) := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x
  induction x using TotalAlg.induction with
  | h0 => simp
  | ha x y ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
  | hs a f =>
    rw [δAlg_single, gAct_single, δAlg_smul, δAlg_single]
    dsimp [δSingle]
    rw [map_neg, map_sum, smul_neg, Finset.smul_sum]
    congr 1
    let φ : GridIdx L m ≃ GridIdx L m :=
      { toFun := fun r => ⟨gPerm eI g r.fst, r.snd⟩
        invFun := fun r => ⟨gPerm eI g⁻¹ r.fst, r.snd⟩
        left_inv := fun r => by cases r; simp [gPerm_inv_cancel]
        right_inv := fun r => by cases r; simp [gPerm_cancel_inv] }
    refine Fintype.sum_bijective φ φ.bijective _ _ (fun r => ?_)
    have ha_eq : actExp eI g a (φ r) = a r := by simp [actExp, φ, gPerm_inv_cancel]
    rw [ha_eq]
    by_cases hodd : Odd (a r)
    · rw [if_pos hodd, if_pos hodd, map_smul, gAct_single, smul_smul, smul_smul]
      have hexp : actExp eI g (a - Pi.single r 1 + 2 • Pi.single (prevGrid r) 1) =
          actExp eI g a - Pi.single (φ r) 1 + 2 • Pi.single (prevGrid (φ r)) 1 := by
        ext s
        simp only [actExp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, φ]
        have h1 : ((⟨gPerm eI g⁻¹ s.fst, s.snd⟩ : GridIdx L m) = r) ↔ (s = ⟨gPerm eI g r.fst, r.snd⟩) := by
          cases s; cases r; simp only [GridIdx.mk.injEq]
          exact ⟨fun ⟨hf, hs2⟩ => ⟨by rw [← hf, gPerm_cancel_inv], hs2⟩,
                 fun ⟨hf, hs2⟩ => ⟨by rw [hf, gPerm_inv_cancel], hs2⟩⟩
        have h2 : ((⟨gPerm eI g⁻¹ s.fst, s.snd⟩ : GridIdx L m) = prevGrid r) ↔
            (s = prevGrid ⟨gPerm eI g r.fst, r.snd⟩) := by
          cases s; cases r; dsimp [prevGrid]; simp only [GridIdx.mk.injEq]
          exact ⟨fun ⟨hf, hs2⟩ => ⟨by rw [← hf, gPerm_cancel_inv], hs2⟩,
                 fun ⟨hf, hs2⟩ => ⟨by rw [hf, gPerm_inv_cancel], hs2⟩⟩
        simp [h1, h2]
      rw [hexp]
      congr 1
      rw [mul_comm ((-1 : k) ^ prefixDeg a r)]
      exact permSign_prefixDeg eI g a r hodd k
    · rw [if_neg hodd, if_neg hodd, map_zero, smul_zero]

lemma gAct_dAlgOdd (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) (n : ℕ) :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ x : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k,
      gAct (m := m) (q := q) (embedding := embedding) eI k g (dAlgOdd L m q (vertexSpace p embedding) k n x) =
      dAlgOdd L m q (vertexSpace p embedding) k n (gAct (m := m) (q := q) (embedding := embedding) eI k g x) := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x
  dsimp [dAlgOdd, gradedDiff]
  rw [map_add, gAct_δAlg]
  congr 1
  split_ifs
  · rw [map_sub, gAct_mul, gAct_mul, gAct_θAlg]
  · rw [map_add, gAct_mul, gAct_mul, gAct_θAlg]

lemma gAct_dAlgTwo (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) (n : ℕ)
    {emb2 : ∀ g : PrimeElts G p, Subgroup.zpowers g.val →* Multiplicative (ZMod 2)} :
    letI := instAddActionVertex (embedding := emb2) eI
    ∀ x : TotalAlg (gridWeight L 1 2) (vertexSpace p emb2) k,
      gAct (m := 1) (q := 2) (embedding := emb2) eI k g (dAlgTwo L (vertexSpace p emb2) k n x) =
      dAlgTwo L (vertexSpace p emb2) k n (gAct (m := 1) (q := 2) (embedding := emb2) eI k g x) := by
  letI := instAddActionVertex (embedding := emb2) eI
  intro x
  dsimp [dAlgTwo, gradedDiff]
  simp only [AddMonoidHom.zero_apply, add_zero]
  split_ifs
  · rw [map_sub, gAct_mul, gAct_mul, gAct_θAlg]
  · rw [map_add, gAct_mul, gAct_mul, gAct_θAlg]

lemma gAct_isHomog (eI : FactorIdx G p ≃ Fin L) (k : Type) [Field k] (g : G) (n : ℕ) :
    letI := instAddActionVertex (embedding := embedding) eI
    ∀ {x : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k},
      IsHomog n x → IsHomog n (gAct (m := m) (q := q) (embedding := embedding) eI k g x) := by
  letI := instAddActionVertex (embedding := embedding) eI
  intro x hx
  have hgen : ∀ (s : Finset (GridIdx L m → ℕ)) (f : (GridIdx L m → ℕ) → (vertexSpace p embedding → k)),
      (∀ a ∈ s, gridDeg a = n) →
      IsHomog n (gAct (m := m) (q := q) (embedding := embedding) eI k g
        (∑ a ∈ s, TotalAlg.single (gridWeight L m q) a (f a))) := by
    intro s f hs
    induction s using Finset.induction with
    | empty => simp [isHomog_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add]
      refine isHomog_add ?_ (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      rw [gAct_single]
      exact isHomog_smul (isHomog_single ((gridDeg_actExp eI g a).trans (hs a (Finset.mem_insert_self a s))) _)
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight L m q) x] at hres

end VertexTorsor

end PermAction

end GAction

-- ============================================================================
-- Section 4: Exactness Witness (ExactWit), Transport, Base Cases (L=0, p=2)
-- ============================================================================

section ExactWitSection

structure ExactWit (L m q : ℕ) (V k : Type) [NeZero m] [NeZero q]
    [AddAction (Fin L → ZMod q) V] [Field k]
    (d : ℕ → TotalAlg (gridWeight L m q) V k → TotalAlg (gridWeight L m q) V k) where
  h : ℕ → TotalAlg (gridWeight L m q) V k → TotalAlg (gridWeight L m q) V k
  h_zero_val : ∀ n, h n 0 = 0
  h_add : ∀ n x y, h n (x + y) = h n x + h n y
  h_smul : ∀ n (c : k) x, h n (c • x) = c • h n x
  h_homog : ∀ n {x}, IsHomog (n + 1) x → IsHomog n (h n x)
  h_exact : ∀ n {x}, IsHomog (n + 1) x → d n (h n x) + h (n + 1) (d (n + 1) x) = x
  v0 : V
  h_deg0 : ∀ {x}, IsHomog 0 x →
    h 0 (d 0 x) = x - TotalAlg.single (gridWeight L m q) 0 (fun _ => x.toFinsupp 0 v0)

section MapV

variable {L m q : ℕ} [NeZero m] [NeZero q]
variable {V V' k : Type} [AddAction (Fin L → ZMod q) V] [AddAction (Fin L → ZMod q) V'] [Field k]

noncomputable def mapV (e : V ≃ V') (x : TotalAlg (gridWeight L m q) V k) :
    TotalAlg (gridWeight L m q) V' k :=
  ⟨x.toFinsupp.mapRange (fun f v' => f (e.symm v')) (by funext v'; rfl)⟩

lemma mapV_single (e : V ≃ V') (a : GridIdx L m → ℕ) (f : V → k) :
    mapV (m := m) (q := q) e (TotalAlg.single (gridWeight L m q) a f) =
      TotalAlg.single (gridWeight L m q) a (fun v' => f (e.symm v')) := by
  apply TotalAlg.ext
  exact Finsupp.mapRange_single (hf := by funext v'; rfl)

lemma mapV_zero (e : V ≃ V') :
    mapV (L := L) (m := m) (q := q) (k := k) e 0 = 0 := by
  apply TotalAlg.ext
  exact Finsupp.mapRange_zero (hf := by funext v'; rfl)

lemma mapV_add (e : V ≃ V') (x y : TotalAlg (gridWeight L m q) V k) :
    mapV e (x + y) = mapV e x + mapV e y := by
  apply TotalAlg.ext
  exact Finsupp.mapRange_add (hf := by funext v'; rfl) (fun _ _ => rfl) _ _

lemma mapV_sub (e : V ≃ V') (x y : TotalAlg (gridWeight L m q) V k) :
    mapV e (x - y) = mapV e x - mapV e y := by
  have := mapV_add e (x - y) y
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma mapV_neg (e : V ≃ V') (x : TotalAlg (gridWeight L m q) V k) :
    mapV e (-x) = -mapV e x := by
  have := mapV_add e (-x) x
  rw [neg_add_cancel, mapV_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

lemma mapV_smul (e : V ≃ V') (c : k) (x : TotalAlg (gridWeight L m q) V k) :
    mapV e (c • x) = c • mapV e x := by
  apply TotalAlg.ext
  ext a v'
  change c * x.toFinsupp a (e.symm v') = c * x.toFinsupp a (e.symm v')
  rfl

lemma mapV_symm_mapV (e : V ≃ V') (x : TotalAlg (gridWeight L m q) V k) :
    mapV e.symm (mapV e x) = x := by
  apply TotalAlg.ext
  ext a v
  change x.toFinsupp a (e.symm (e v)) = x.toFinsupp a v
  rw [Equiv.symm_apply_apply]

lemma mapV_mapV_symm (e : V ≃ V') (x : TotalAlg (gridWeight L m q) V' k) :
    mapV e (mapV e.symm x) = x := by
  apply TotalAlg.ext
  ext a v'
  change x.toFinsupp a (e (e.symm v')) = x.toFinsupp a v'
  rw [Equiv.apply_symm_apply]

lemma mapV_isHomog (e : V ≃ V') {n : ℕ} {x : TotalAlg (gridWeight L m q) V k}
    (hx : IsHomog n x) : IsHomog n (mapV e x) := by
  intro a ha
  apply hx a
  exact Finsupp.support_mapRange (hf := by funext v'; rfl) ha

lemma mapV_mul (e : V ≃ V') (he : ∀ (t : Fin L → ZMod q) (v : V), e (t +ᵥ v) = t +ᵥ e v)
    (x y : TotalAlg (gridWeight L m q) V k) :
    mapV e (x * y) = mapV e x * mapV e y := by
  have he_symm : ∀ (t : Fin L → ZMod q) (v' : V'), e.symm (t +ᵥ v') = t +ᵥ e.symm v' := fun t v' => by
    apply e.injective; rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
  induction x using TotalAlg.induction with
  | h0 => simp [mapV_zero]
  | ha x₁ x₂ ih1 ih2 => rw [add_mul, mapV_add, mapV_add, add_mul, ih1, ih2]
  | hs a f =>
    induction y using TotalAlg.induction with
    | h0 => simp [mapV_zero]
    | ha y₁ y₂ ih1 ih2 => rw [mul_add, mapV_add, mapV_add, mul_add, ih1, ih2]
    | hs b g =>
      change mapV e (TotalAlg.mulFun _ _ _) = TotalAlg.mulFun _ _ _
      rw [TotalAlg.mulFun_single, mapV_single, mapV_single, mapV_single, TotalAlg.mulFun_single]
      congr 1; funext v'; dsimp [vmonoMul]
      rw [he_symm]

lemma mapV_θAlg (e : V ≃ V') :
    mapV (m := m) (q := q) e (θAlg L m q V k) = θAlg L m q V' k := by
  dsimp [θAlg]
  have hsum : ∀ (s : Finset (GridIdx L m)) (f : GridIdx L m → TotalAlg (gridWeight L m q) V k),
      mapV e (∑ p ∈ s, f p) = ∑ p ∈ s, mapV e (f p) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [mapV_zero]
    | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, mapV_add, ih]
  rw [hsum]
  apply Finset.sum_congr rfl; intro p _
  rw [mapV_single]

lemma mapV_δAlg (e : V ≃ V') (x : TotalAlg (gridWeight L m q) V k) :
    mapV e (δAlg L m q V k x) = δAlg L m q V' k (mapV e x) := by
  induction x using TotalAlg.induction with
  | h0 => simp [mapV_zero]
  | ha x y ih1 ih2 => rw [map_add, mapV_add, mapV_add, map_add, ih1, ih2]
  | hs a f =>
    rw [δAlg_single, mapV_single, δAlg_single]
    dsimp [δSingle]
    rw [mapV_neg]
    congr 1
    have hsum : ∀ (s : Finset (GridIdx L m)) (F : GridIdx L m → TotalAlg (gridWeight L m q) V k),
        mapV e (∑ p ∈ s, F p) = ∑ p ∈ s, mapV e (F p) := by
      intro s F
      induction s using Finset.induction with
      | empty => simp [mapV_zero]
      | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, mapV_add, ih]
    rw [hsum]
    apply Finset.sum_congr rfl; intro p _
    split_ifs
    · rw [mapV_smul, mapV_single]
    · exact mapV_zero e

lemma mapV_dAlgOdd (e : V ≃ V') (he : ∀ (t : Fin L → ZMod q) (v : V), e (t +ᵥ v) = t +ᵥ e v) (n : ℕ)
    (x : TotalAlg (gridWeight L m q) V k) :
    mapV e (dAlgOdd L m q V k n x) = dAlgOdd L m q V' k n (mapV e x) := by
  dsimp [dAlgOdd, gradedDiff]
  rw [mapV_add, mapV_δAlg]
  congr 1
  split_ifs
  · rw [mapV_sub, mapV_mul e he, mapV_mul e he, mapV_θAlg]
  · rw [mapV_add, mapV_mul e he, mapV_mul e he, mapV_θAlg]

lemma mapV_dAlgTwo {V V' : Type} [AddAction (Fin L → ZMod 2) V] [AddAction (Fin L → ZMod 2) V']
    (e : V ≃ V') (he : ∀ (t : Fin L → ZMod 2) (v : V), e (t +ᵥ v) = t +ᵥ e v) (n : ℕ)
    (x : TotalAlg (gridWeight L 1 2) V k) :
    mapV e (dAlgTwo L V k n x) = dAlgTwo L V' k n (mapV e x) := by
  dsimp [dAlgTwo, gradedDiff]
  simp only [AddMonoidHom.zero_apply, add_zero]
  split_ifs
  · rw [mapV_sub, mapV_mul e he, mapV_mul e he, mapV_θAlg]
  · rw [mapV_add, mapV_mul e he, mapV_mul e he, mapV_θAlg]

noncomputable def ExactWit.transport {d : ℕ → TotalAlg (gridWeight L m q) V k → TotalAlg (gridWeight L m q) V k}
    {d' : ℕ → TotalAlg (gridWeight L m q) V' k → TotalAlg (gridWeight L m q) V' k}
    (e : V ≃ V') (hd : ∀ n x, mapV e (d n x) = d' n (mapV e x))
    (W : ExactWit L m q V k d) : ExactWit L m q V' k d' where
  h n x := mapV e (W.h n (mapV e.symm x))
  h_zero_val n := by rw [mapV_zero, W.h_zero_val, mapV_zero]
  h_add n x y := by rw [mapV_add, W.h_add, mapV_add]
  h_smul n c x := by rw [mapV_smul, W.h_smul, mapV_smul]
  h_homog n {x} hx := mapV_isHomog e (W.h_homog n (mapV_isHomog e.symm hx))
  h_exact n {x} hx := by
    have hd_symm : ∀ n y, mapV e.symm (d' n y) = d n (mapV e.symm y) := fun n y => by
      have := congrArg (mapV e.symm) (hd n (mapV e.symm y))
      rw [mapV_symm_mapV, mapV_mapV_symm] at this
      exact this.symm
    rw [← hd, hd_symm, ← mapV_add, W.h_exact n (mapV_isHomog e.symm hx), mapV_mapV_symm]
  v0 := e W.v0
  h_deg0 {x} hx := by
    have hd_symm : mapV e.symm (d' 0 x) = d 0 (mapV e.symm x) := by
      have := congrArg (mapV e.symm) (hd 0 (mapV e.symm x))
      rw [mapV_symm_mapV, mapV_mapV_symm] at this
      exact this.symm
    rw [hd_symm, W.h_deg0 (mapV_isHomog e.symm hx), mapV_sub, mapV_mapV_symm, mapV_single]
    rfl

end MapV

-- Base case L = 0
noncomputable def exactWit_zero (m q : ℕ) (k : Type) [NeZero m] [NeZero q] [Field k]
    (d : ℕ → TotalAlg (gridWeight 0 m q) (Fin 0 → ZMod q) k → TotalAlg (gridWeight 0 m q) (Fin 0 → ZMod q) k)
    (hd0 : ∀ n, d n 0 = 0) :
    ExactWit 0 m q (Fin 0 → ZMod q) k d where
  h _ _ := 0
  h_zero_val _ := rfl
  h_add _ _ _ := (add_zero 0).symm
  h_smul _ _ _ := (smul_zero _).symm
  h_homog n {_} _ := isHomog_zero n
  h_exact n {x} hx := by
    have hx0 : x = 0 := by
      apply TotalAlg.ext
      ext a v
      by_contra hne
      have ha : a ∈ x.toFinsupp.support := by
        rw [Finsupp.mem_support_iff]
        intro h0; exact hne (congrFun h0 v)
      have hdeg := hx a ha
      have h0 : gridDeg a = 0 := by
        dsimp [gridDeg]
        apply Finset.sum_eq_zero; intro r _; exact Fin.elim0 r.fst
      omega
    subst hx0
    rw [add_zero, hd0 n]
  v0 := 0
  h_deg0 {x} _ := by
    symm
    rw [sub_eq_zero]
    apply TotalAlg.ext
    ext a v
    have ha : a = 0 := by funext r; exact Fin.elim0 r.fst
    have hv : v = 0 := by funext i; exact Fin.elim0 i
    subst ha; subst hv
    simp [TotalAlg.single]

-- Base case L = 1, m = 1, q = 2 (char 2)
section ExactTwoOne

variable (k : Type) [Field k] [CharP k 2]

private abbrev e011 : GridIdx 1 1 := ⟨0, 0⟩

private lemma gridIdx11_eq (r : GridIdx 1 1) : r = e011 := by
  cases r with | mk a b =>
  simp only [e011, GridIdx.mk.injEq]
  exact ⟨Fin.eq_zero a, Fin.eq_zero b⟩

private lemma exp11_eq (a : GridIdx 1 1 → ℕ) : a = fun _ => a e011 := by
  funext r; rw [gridIdx11_eq r]

private lemma gridDeg11 (a : GridIdx 1 1 → ℕ) : gridDeg a = a e011 := by
  dsimp [gridDeg]
  rw [Finset.sum_eq_single e011]
  · intro r _ hr; exact absurd (gridIdx11_eq r) hr
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cross11 (a b : GridIdx 1 1 → ℕ) : cross a b = 0 := by
  dsimp [cross]
  apply Finset.sum_eq_zero; intro rs _
  have h1 : rs.1 = e011 := gridIdx11_eq rs.1
  have h2 : rs.2 = e011 := gridIdx11_eq rs.2
  rw [h1, h2]; simp

private lemma dAlgTwo1_single (n : ℕ) (a : GridIdx 1 1 → ℕ) (f : (Fin 1 → ZMod 2) → k) :
    dAlgTwo 1 (Fin 1 → ZMod 2) k n (TotalAlg.single (gridWeight 1 1 2) a f) =
      TotalAlg.single (gridWeight 1 1 2) (fun _ => a e011 + 1)
        (fun v => f (v + (fun _ => 1)) + f v) := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hneg (y : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) : -y = y := by
    apply neg_eq_iff_add_eq_zero.mpr
    calc y + y = ((1 : k) + (1 : k)) • y := by rw [add_smul, one_smul]
      _ = (2 : k) • y := by norm_num
      _ = 0 := by rw [h2, zero_smul]
  have hθ : θAlg 1 1 2 (Fin 1 → ZMod 2) k =
      TotalAlg.single (gridWeight 1 1 2) (fun _ => 1) (fun _ => 1) := by
    dsimp [θAlg]
    rw [Finset.sum_eq_single e011]
    · congr 1; funext r; rw [gridIdx11_eq r]; simp
    · intro r _ hr; exact absurd (gridIdx11_eq r) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw1 : weight (gridWeight 1 1 2) (fun _ : GridIdx 1 1 => (1 : ℕ)) = fun _ => 1 := by
    funext x
    have hx : x = 0 := Fin.eq_zero x
    subst hx
    dsimp [weight, gridWeight]
    rw [Finset.sum_apply, Finset.sum_eq_single e011]
    · simp [e011]
    · intro r _ hr; exact absurd (gridIdx11_eq r) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp [dAlgTwo, gradedDiff]
  simp only [AddMonoidHom.zero_apply, add_zero, sub_eq_add_neg, hneg, ite_self, hθ]
  change TotalAlg.mulFun _ _ _ + TotalAlg.mulFun _ _ _ = _
  rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single]
  have he1 : (fun _ : GridIdx 1 1 => (1 : ℕ)) + a = fun _ => a e011 + 1 := by
    funext r; rw [Pi.add_apply, gridIdx11_eq r]; omega
  have he2 : a + (fun _ : GridIdx 1 1 => (1 : ℕ)) = fun _ => a e011 + 1 := by
    funext r; rw [Pi.add_apply, gridIdx11_eq r]
  rw [he1, he2]
  apply TotalAlg.ext
  change Finsupp.single _ _ + Finsupp.single _ _ = Finsupp.single _ _
  rw [← Finsupp.single_add]
  congr 1; funext v
  simp only [Pi.add_apply, vmonoMul, cross11, pow_zero, one_mul, mul_one, hw1]
  change f ((fun _ => 1) + v) + f v = f (v + fun _ => 1) + f v
  rw [add_comm (fun _ : Fin 1 => (1 : ZMod 2)) v]

private noncomputable def hTwo1Single (a : GridIdx 1 1 → ℕ) (f : (Fin 1 → ZMod 2) → k) :
    TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k :=
  if a e011 = 0 then 0
  else TotalAlg.single (gridWeight 1 1 2) (fun _ => a e011 - 1) (fun v => if v 0 = 0 then 0 else f 0)

private noncomputable def hTwo1 (x : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) :
    TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k :=
  x.toFinsupp.sum (hTwo1Single k)

private lemma hTwo1_zero : hTwo1 k 0 = 0 := by
  change (0 : (GridIdx 1 1 → ℕ) →₀ ((Fin 1 → ZMod 2) → k)).sum (hTwo1Single k) = 0
  exact Finsupp.sum_zero_index

private lemma hTwo1_single (a : GridIdx 1 1 → ℕ) (f : (Fin 1 → ZMod 2) → k) :
    hTwo1 k (TotalAlg.single (gridWeight 1 1 2) a f) = hTwo1Single k a f := by
  change (Finsupp.single a f).sum (hTwo1Single k) = _
  rw [Finsupp.sum_single_index]
  dsimp [hTwo1Single]
  split_ifs
  · rfl
  · have h0 : (fun v : Fin 1 → ZMod 2 => if v 0 = 0 then (0 : k) else 0) = 0 := by
      funext v; split_ifs <;> rfl
    rw [h0, TotalAlg.single_zero]

private lemma hTwo1_add (x y : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) :
    hTwo1 k (x + y) = hTwo1 k x + hTwo1 k y := by
  change (x.toFinsupp + y.toFinsupp).sum (hTwo1Single k) = _
  apply Finsupp.sum_add_index
  · intro a _
    dsimp [hTwo1Single]; split_ifs
    · rfl
    · have h0 : (fun v : Fin 1 → ZMod 2 => if v 0 = 0 then (0 : k) else 0) = 0 := by
        funext v; split_ifs <;> rfl
      rw [h0, TotalAlg.single_zero]
  · intro a _ f₁ f₂
    dsimp [hTwo1Single]; split_ifs
    · exact (add_zero 0).symm
    · apply TotalAlg.ext
      change Finsupp.single _ _ = Finsupp.single _ _ + Finsupp.single _ _
      rw [← Finsupp.single_add]
      congr 1; funext v; simp only [Pi.add_apply]; split_ifs <;> simp

private lemma hTwo1_smul (c : k) (x : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) :
    hTwo1 k (c • x) = c • hTwo1 k x := by
  induction x using TotalAlg.induction with
  | h0 => simp [hTwo1_zero]
  | ha x y ih1 ih2 => rw [smul_add, hTwo1_add, hTwo1_add, smul_add, ih1, ih2]
  | hs a f =>
    rw [← TotalAlg.single_smul, hTwo1_single, hTwo1_single]
    dsimp [hTwo1Single]
    split_ifs
    · simp
    · rw [← TotalAlg.single_smul]
      congr 1; funext v; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

noncomputable def exactWit_two_one :
    ExactWit 1 1 2 (Fin 1 → ZMod 2) k (dAlgTwo 1 (Fin 1 → ZMod 2) k) where
  h _ x := hTwo1 k x
  h_zero_val _ := hTwo1_zero k
  h_add _ := hTwo1_add k
  h_smul _ := hTwo1_smul k
  h_homog n {x} hx := by
    have hgen : ∀ (s : Finset (GridIdx 1 1 → ℕ)) (f : (GridIdx 1 1 → ℕ) → ((Fin 1 → ZMod 2) → k)),
        (∀ a ∈ s, gridDeg a = n + 1) →
        IsHomog n (hTwo1 k (∑ a ∈ s, TotalAlg.single (gridWeight 1 1 2) a (f a))) := by
      intro s f hs
      induction s using Finset.induction with
      | empty => simp [hTwo1_zero, isHomog_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hTwo1_add]
        refine isHomog_add ?_ (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
        rw [hTwo1_single]; dsimp [hTwo1Single]
        have ha_deg : a e011 = n + 1 := by
          rw [← gridDeg11 a]; exact hs a (Finset.mem_insert_self a s)
        rw [ha_deg, if_neg (Nat.succ_ne_zero n)]
        exact isHomog_single (by rw [gridDeg11]; omega) _
    have hres := hgen x.toFinsupp.support x.toFinsupp hx
    rwa [← TotalAlg.eq_sum_support' (gridWeight 1 1 2) x] at hres
  h_exact n {x} hx := by
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hadd_self : ∀ c : k, c + c = 0 := fun c => by
      calc c + c = (2 : k) * c := by ring
        _ = 0 := by rw [h2, zero_mul]
    have hsingle (a : GridIdx 1 1 → ℕ) (ha : gridDeg a = n + 1) (f : (Fin 1 → ZMod 2) → k) :
        dAlgTwo 1 (Fin 1 → ZMod 2) k n (hTwo1 k (TotalAlg.single (gridWeight 1 1 2) a f)) +
          hTwo1 k (dAlgTwo 1 (Fin 1 → ZMod 2) k (n + 1) (TotalAlg.single (gridWeight 1 1 2) a f)) =
        TotalAlg.single (gridWeight 1 1 2) a f := by
      have ha1 : a e011 = n + 1 := by rwa [gridDeg11] at ha
      have ha_eq : a = fun _ => n + 1 := by rw [exp11_eq a, ha1]
      rw [hTwo1_single, dAlgTwo1_single, hTwo1_single]
      dsimp [hTwo1Single]
      simp only [ha1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [dAlgTwo1_single, ha_eq]
      apply TotalAlg.ext
      change Finsupp.single _ _ + Finsupp.single _ _ = Finsupp.single _ _
      rw [← Finsupp.single_add]
      congr 1; funext v
      simp only [Pi.add_apply]
      have hv0 : v 0 = 0 ∨ v 0 = 1 := by
        generalize v 0 = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv0 with h0 | h1
      · have hv_eq : v = 0 := by funext i; rw [Fin.eq_zero i, h0]; rfl
        have hvp : v 0 + 1 = 1 := by rw [h0]; decide
        rw [if_neg (by rw [hvp]; decide), if_pos h0, if_pos h0, add_zero, add_zero, hv_eq]
      · have hv_eq : v = fun _ => 1 := by funext i; rw [Fin.eq_zero i, h1]
        have hvp : v 0 + 1 = 0 := by rw [h1]; decide
        have h01 : (0 : Fin 1 → ZMod 2) + (fun _ => 1) = fun _ => 1 := by funext i; simp
        rw [if_pos hvp, if_neg (by rw [h1]; decide), if_neg (by rw [h1]; decide), zero_add, h01, ← hv_eq]
        calc f 0 + (f v + f 0) = (f 0 + f 0) + f v := by ring
          _ = 0 + f v := by rw [hadd_self]
          _ = f v := zero_add _
    have hgen : ∀ (s : Finset (GridIdx 1 1 → ℕ)) (f : (GridIdx 1 1 → ℕ) → ((Fin 1 → ZMod 2) → k)),
        (∀ a ∈ s, gridDeg a = n + 1) →
        dAlgTwo 1 (Fin 1 → ZMod 2) k n (hTwo1 k (∑ a ∈ s, TotalAlg.single (gridWeight 1 1 2) a (f a))) +
          hTwo1 k (dAlgTwo 1 (Fin 1 → ZMod 2) k (n + 1) (∑ a ∈ s, TotalAlg.single (gridWeight 1 1 2) a (f a))) =
        ∑ a ∈ s, TotalAlg.single (gridWeight 1 1 2) a (f a) := by
      intro s f hs
      have hd_add : ∀ m (x y : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k),
          dAlgTwo 1 (Fin 1 → ZMod 2) k m (x + y) =
            dAlgTwo 1 (Fin 1 → ZMod 2) k m x + dAlgTwo 1 (Fin 1 → ZMod 2) k m y := fun m x y => by
        dsimp [dAlgTwo, gradedDiff]; simp only [AddMonoidHom.zero_apply, add_zero]
        split_ifs <;> simp only [mul_add, add_mul] <;> abel
      induction s using Finset.induction with
      | empty =>
        have hd0 : ∀ m, dAlgTwo 1 (Fin 1 → ZMod 2) k m 0 = 0 := fun m => by
          dsimp [dAlgTwo, gradedDiff]; split_ifs <;> simp
        simp [hTwo1_zero, hd0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hTwo1_add, hd_add, hd_add, hTwo1_add]
        have h1 := hsingle a (hs a (Finset.mem_insert_self a s)) (f a)
        have h2 := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
        calc
          _ = (dAlgTwo 1 (Fin 1 → ZMod 2) k n (hTwo1 k (TotalAlg.single (gridWeight 1 1 2) a (f a))) +
                hTwo1 k (dAlgTwo 1 (Fin 1 → ZMod 2) k (n + 1) (TotalAlg.single (gridWeight 1 1 2) a (f a)))) +
              (dAlgTwo 1 (Fin 1 → ZMod 2) k n (hTwo1 k (∑ x ∈ s, TotalAlg.single (gridWeight 1 1 2) x (f x))) +
                hTwo1 k (dAlgTwo 1 (Fin 1 → ZMod 2) k (n + 1) (∑ x ∈ s, TotalAlg.single (gridWeight 1 1 2) x (f x)))) := by
            abel
          _ = _ := by rw [h1, h2]
    have hres := hgen x.toFinsupp.support x.toFinsupp hx
    rwa [← TotalAlg.eq_sum_support' (gridWeight 1 1 2) x] at hres
  v0 := 0
  h_deg0 {x} hx := by
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hneg_k (c : k) : -c = c := neg_eq_iff_add_eq_zero.mpr (by
      calc c + c = (2 : k) * c := by ring
        _ = 0 := by rw [h2, zero_mul])
    have hx_eq : x = TotalAlg.single (gridWeight 1 1 2) 0 (x.toFinsupp 0) := by
      apply TotalAlg.ext
      ext a v
      by_cases ha : a = 0
      · subst ha; simp [TotalAlg.single]
      · simp only [TotalAlg.single, Finsupp.single_eq_of_ne ha]
        by_contra hne
        have hmem : a ∈ x.toFinsupp.support := by
          rw [Finsupp.mem_support_iff]; intro h0; exact hne (by rw [h0])
        have hdeg := hx a hmem
        rw [gridDeg11] at hdeg
        apply ha; rw [exp11_eq a, hdeg]; rfl
    conv_lhs => rw [hx_eq]
    conv_rhs => rw [hx_eq]
    rw [dAlgTwo1_single, hTwo1_single]
    dsimp [hTwo1Single]
    simp only [Pi.zero_apply, zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self]
    have h0_eq : (fun _ : GridIdx 1 1 => (0 : ℕ)) = 0 := rfl
    rw [h0_eq]
    let g0 : (Fin 1 → ZMod 2) → k :=
      fun v => if v 0 = 0 then (0 : k) else x.toFinsupp 0 (fun _ => 1) + x.toFinsupp 0 0
    change TotalAlg.single (gridWeight 1 1 2) 0 g0 = _
    apply TotalAlg.ext
    ext a v
    have hsub : ∀ (u w : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) c z,
        (u - w).toFinsupp c z = u.toFinsupp c z - w.toFinsupp c z := fun _ _ _ _ => rfl
    rw [hsub]
    by_cases ha : a = 0
    · subst ha
      simp only [TotalAlg.single, Finsupp.single_eq_same, g0]
      have hv0 : v 0 = 0 ∨ v 0 = 1 := by
        generalize v 0 = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv0 with h0 | h1
      · have hv_eq : v = 0 := by funext i; rw [Fin.eq_zero i, h0]; rfl
        rw [if_pos h0, hv_eq, sub_self]
      · have hv_eq : v = fun _ => 1 := by funext i; rw [Fin.eq_zero i, h1]
        rw [if_neg (by rw [h1]; decide), ← hv_eq, sub_eq_add_neg, hneg_k]
    · simp only [TotalAlg.single, Finsupp.single_eq_of_ne ha, Pi.zero_apply, sub_self]

end ExactTwoOne

-- ============================================================================
-- Section 4b: Kunneth Contracting Homotopy Induction (L -> L + 1)
-- ============================================================================

section KunnethLift

variable {L m q : ℕ} [NeZero m] [NeZero q] {k : Type} [Field k]

def headExp (a : GridIdx (L + 1) m → ℕ) : GridIdx 1 m → ℕ :=
  fun r => a ⟨0, r.snd⟩

def tailExp (a : GridIdx (L + 1) m → ℕ) : GridIdx L m → ℕ :=
  fun r => a ⟨r.fst.succ, r.snd⟩

def mergeExp (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) : GridIdx (L + 1) m → ℕ :=
  fun r => Fin.cases (a0 ⟨0, r.snd⟩) (fun y => a' ⟨y, r.snd⟩) r.fst

lemma headExp_mergeExp (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) :
    headExp (mergeExp a0 a') = a0 := by
  funext r; dsimp [headExp, mergeExp]; congr 1
  cases r with | mk a b => simp [Fin.eq_zero a]

lemma tailExp_mergeExp (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) :
    tailExp (mergeExp a0 a') = a' := by
  funext r; rfl

lemma mergeExp_head_tail (a : GridIdx (L + 1) m → ℕ) :
    mergeExp (headExp a) (tailExp a) = a := by
  funext r; dsimp [mergeExp, headExp, tailExp]
  cases r with | mk x i =>
  refine Fin.cases ?_ ?_ x <;> simp

lemma mergeExp_inj {a0 b0 : GridIdx 1 m → ℕ} {a' b' : GridIdx L m → ℕ} :
    mergeExp a0 a' = mergeExp b0 b' ↔ a0 = b0 ∧ a' = b' := by
  constructor
  · intro h
    exact ⟨by rw [← headExp_mergeExp a0 a', ← headExp_mergeExp b0 b', h],
           by rw [← tailExp_mergeExp a0 a', ← tailExp_mergeExp b0 b', h]⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma mergeExp_add (a0 b0 : GridIdx 1 m → ℕ) (a' b' : GridIdx L m → ℕ) :
    mergeExp (a0 + b0) (a' + b') = mergeExp a0 a' + mergeExp b0 b' := by
  funext r; dsimp [mergeExp]; cases r with | mk x i =>
  refine Fin.cases ?_ ?_ x <;> simp

lemma mergeExp_zero :
    mergeExp (L := L) (m := m) 0 0 = 0 := by
  funext r; dsimp [mergeExp]; cases r with | mk x i =>
  refine Fin.cases ?_ ?_ x <;> simp

lemma gridDeg_mergeExp (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) :
    gridDeg (mergeExp a0 a') = gridDeg a0 + gridDeg a' := by
  dsimp [gridDeg]
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eL : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS : ∑ r : GridIdx (L + 1) m, mergeExp a0 a' r =
      ∑ x : Fin (L + 1), ∑ i : Fin m, mergeExp a0 a' ⟨x, i⟩ := by
    trans (∑ p : Fin (L + 1) × Fin m, mergeExp a0 a' ⟨p.1, p.2⟩)
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  have h1 : ∑ r : GridIdx 1 m, a0 r = ∑ i : Fin m, a0 ⟨0, i⟩ := by
    trans (∑ p : Fin 1 × Fin m, a0 ⟨p.1, p.2⟩)
    · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  have hL : ∑ r : GridIdx L m, a' r = ∑ y : Fin L, ∑ i : Fin m, a' ⟨y, i⟩ := by
    trans (∑ p : Fin L × Fin m, a' ⟨p.1, p.2⟩)
    · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  rw [hS, h1, hL, Fin.sum_univ_succ]
  rfl

def headV (v : Fin (L + 1) → ZMod q) : Fin 1 → ZMod q :=
  fun _ => v 0

def tailV (v : Fin (L + 1) → ZMod q) : Fin L → ZMod q :=
  fun y => v y.succ

def mergeV (v0 : Fin 1 → ZMod q) (v' : Fin L → ZMod q) : Fin (L + 1) → ZMod q :=
  Fin.cons (v0 0) v'

lemma headV_mergeV (v0 : Fin 1 → ZMod q) (v' : Fin L → ZMod q) :
    headV (mergeV v0 v') = v0 := by
  funext i; rw [Fin.eq_zero i]; rfl

lemma tailV_mergeV (v0 : Fin 1 → ZMod q) (v' : Fin L → ZMod q) :
    tailV (mergeV v0 v') = v' := by
  funext y; rfl

lemma mergeV_head_tail (v : Fin (L + 1) → ZMod q) :
    mergeV (headV v) (tailV v) = v := by
  funext x; refine Fin.cases ?_ ?_ x <;> simp [mergeV, headV, tailV]

lemma mergeV_add (v0 w0 : Fin 1 → ZMod q) (v' w' : Fin L → ZMod q) :
    mergeV (v0 + w0) (v' + w') = mergeV v0 v' + mergeV w0 w' := by
  funext x; refine Fin.cases ?_ ?_ x <;> simp [mergeV]

lemma mergeV_zero : mergeV (L := L) (q := q) 0 0 = 0 := by
  funext x; refine Fin.cases ?_ ?_ x <;> simp [mergeV]

lemma weight_mergeExp (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) :
    weight (gridWeight (L + 1) m q) (mergeExp a0 a') =
      mergeV (weight (gridWeight 1 m q) a0) (weight (gridWeight L m q) a') := by
  funext x
  dsimp [weight, gridWeight]
  rw [Finset.sum_apply]
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eL : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS : (∑ r : GridIdx (L + 1) m, (mergeExp a0 a' r • (Pi.single r.fst (2 ^ (r.snd : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) x) =
      ∑ y : Fin (L + 1), ∑ i : Fin m,
        (mergeExp a0 a' ⟨y, i⟩ • (Pi.single y (2 ^ (i : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) x := by
    trans (∑ p : Fin (L + 1) × Fin m, (mergeExp a0 a' ⟨p.1, p.2⟩ • (Pi.single p.1 (2 ^ (p.2 : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) x)
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  rw [hS, Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ x
  · dsimp [mergeV]
    rw [Finset.sum_apply]
    have h1 : (∑ r : GridIdx 1 m, (a0 r • (Pi.single r.fst (2 ^ (r.snd : ℕ) : ZMod q) : Fin 1 → ZMod q)) 0) =
        ∑ i : Fin m, (a0 ⟨0, i⟩ • (Pi.single (0 : Fin 1) (2 ^ (i : ℕ) : ZMod q) : Fin 1 → ZMod q)) 0 := by
      trans (∑ p : Fin 1 × Fin m, (a0 ⟨p.1, p.2⟩ • (Pi.single p.1 (2 ^ (p.2 : ℕ) : ZMod q) : Fin 1 → ZMod q)) 0)
      · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
      · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [h1]
    have hrest : (∑ y : Fin L, ∑ i : Fin m,
        (mergeExp a0 a' ⟨y.succ, i⟩ • (Pi.single y.succ (2 ^ (i : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro i _
      simp [Pi.single_eq_of_ne (Fin.succ_ne_zero y).symm]
    change _ + (∑ y : Fin L, ∑ i : Fin m,
        (mergeExp a0 a' ⟨y.succ, i⟩ • (Pi.single y.succ (2 ^ (i : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) 0) = _
    rw [hrest, add_zero]
    apply Finset.sum_congr rfl; intro i _
    simp [mergeExp, Pi.single_eq_same]
  · intro y
    dsimp [mergeV]
    rw [Finset.sum_apply]
    have h0 : (∑ i : Fin m, (mergeExp a0 a' ⟨0, i⟩ • (Pi.single (0 : Fin (L + 1)) (2 ^ (i : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) y.succ) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      simp [Pi.single_eq_of_ne (Fin.succ_ne_zero y)]
    change (∑ i : Fin m, (mergeExp a0 a' ⟨0, i⟩ • (Pi.single (0 : Fin (L + 1)) (2 ^ (i : ℕ) : ZMod q) : Fin (L + 1) → ZMod q)) y.succ) + _ = _
    rw [h0, zero_add]
    have hL : (∑ r : GridIdx L m, (a' r • (Pi.single r.fst (2 ^ (r.snd : ℕ) : ZMod q) : Fin L → ZMod q)) y) =
        ∑ z : Fin L, ∑ i : Fin m, (a' ⟨z, i⟩ • (Pi.single z (2 ^ (i : ℕ) : ZMod q) : Fin L → ZMod q)) y := by
      trans (∑ p : Fin L × Fin m, (a' ⟨p.1, p.2⟩ • (Pi.single p.1 (2 ^ (p.2 : ℕ) : ZMod q) : Fin L → ZMod q)) y)
      · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
    simp only [Fin.cons_succ]
    rw [Finset.sum_apply, hL]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro i _
    by_cases hyz : y = z
    · subst hyz; simp [mergeExp, Pi.single_eq_same]
    · have hne : y.succ ≠ z.succ := fun h => hyz (Fin.succ_injective _ h)
      simp [mergeExp, Pi.single_eq_of_ne hyz, Pi.single_eq_of_ne hne]

lemma cross_mergeExp (a0 b0 : GridIdx 1 m → ℕ) (a' b' : GridIdx L m → ℕ) :
    cross (mergeExp a0 a') (mergeExp b0 b') =
      cross a0 b0 + cross a' b' + gridDeg a' * gridDeg b0 := by
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eL : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hcross_eq : ∀ {N : ℕ} (u v : GridIdx N m → ℕ),
      cross u v = ∑ x : Fin N, ∑ i : Fin m, ∑ y : Fin N, ∑ j : Fin m,
        if (⟨y, j⟩ : GridIdx N m) < ⟨x, i⟩ then u ⟨x, i⟩ * v ⟨y, j⟩ else 0 := by
    intro N u v
    dsimp [cross]
    rw [Fintype.sum_prod_type]
    let eN : GridIdx N m ≃ Fin N × Fin m :=
      { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    trans (∑ p : Fin N × Fin m, ∑ s : GridIdx N m, if s < ⟨p.1, p.2⟩ then u ⟨p.1, p.2⟩ * v s else 0)
    · exact Fintype.sum_equiv eN _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro i _
      trans (∑ q : Fin N × Fin m, if (⟨q.1, q.2⟩ : GridIdx N m) < ⟨x, i⟩ then u ⟨x, i⟩ * v ⟨q.1, q.2⟩ else 0)
      · exact Fintype.sum_equiv eN _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
  rw [hcross_eq (mergeExp a0 a') (mergeExp b0 b'), hcross_eq a0 b0, hcross_eq a' b',
    Fin.sum_univ_succ, Fin.sum_univ_one]
  have hhead :
      (∑ i : Fin m, ∑ y : Fin (L + 1), ∑ j : Fin m,
        if (⟨y, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩ then mergeExp a0 a' ⟨0, i⟩ * mergeExp b0 b' ⟨y, j⟩ else 0) =
      (∑ i : Fin m, ∑ j : Fin m,
        if (⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩ then a0 ⟨0, i⟩ * b0 ⟨0, j⟩ else 0) := by
    apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_succ]
    have hrest : (∑ y : Fin L, ∑ j : Fin m,
        if (⟨y.succ, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩ then
          mergeExp a0 a' ⟨0, i⟩ * mergeExp b0 b' ⟨y.succ, j⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro j _
      have hnot : ¬ ((⟨y.succ, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩) := by
        rw [GridIdx.lt_iff]
        rintro (h1 | ⟨h2, _⟩)
        · exact Nat.not_lt_zero _ h1
        · exact Fin.succ_ne_zero y h2
      rw [if_neg hnot]
    rw [hrest, add_zero]
    apply Finset.sum_congr rfl; intro j _
    have hiff : ((⟨0, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩) ↔ ((⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩) := by
      rw [GridIdx.lt_iff, GridIdx.lt_iff]; simp
    simp [hiff, mergeExp]
  have htail :
      (∑ x : Fin L, ∑ i : Fin m, ∑ y : Fin (L + 1), ∑ j : Fin m,
        if (⟨y, j⟩ : GridIdx (L + 1) m) < ⟨x.succ, i⟩ then
          mergeExp a0 a' ⟨x.succ, i⟩ * mergeExp b0 b' ⟨y, j⟩ else 0) =
      gridDeg a' * gridDeg b0 +
        (∑ x : Fin L, ∑ i : Fin m, ∑ y : Fin L, ∑ j : Fin m,
          if (⟨y, j⟩ : GridIdx L m) < ⟨x, i⟩ then a' ⟨x, i⟩ * b' ⟨y, j⟩ else 0) := by
    have hsplit : ∀ (x : Fin L) (i : Fin m),
        (∑ y : Fin (L + 1), ∑ j : Fin m,
          if (⟨y, j⟩ : GridIdx (L + 1) m) < ⟨x.succ, i⟩ then
            mergeExp a0 a' ⟨x.succ, i⟩ * mergeExp b0 b' ⟨y, j⟩ else 0) =
        (∑ j : Fin m, a' ⟨x, i⟩ * b0 ⟨0, j⟩) +
        (∑ y : Fin L, ∑ j : Fin m,
          if (⟨y, j⟩ : GridIdx L m) < ⟨x, i⟩ then a' ⟨x, i⟩ * b' ⟨y, j⟩ else 0) := by
      intro x i
      rw [Fin.sum_univ_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        have hlt : (⟨0, j⟩ : GridIdx (L + 1) m) < ⟨x.succ, i⟩ :=
          (GridIdx.lt_iff _ _).mpr (Or.inl (Fin.succ_pos x))
        simp [hlt, mergeExp]
      · apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro j _
        have hiff : ((⟨y.succ, j⟩ : GridIdx (L + 1) m) < ⟨x.succ, i⟩) ↔ ((⟨y, j⟩ : GridIdx L m) < ⟨x, i⟩) := by
          rw [GridIdx.lt_iff, GridIdx.lt_iff]
          simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
        simp [hiff, mergeExp]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have hL : gridDeg a' = ∑ x : Fin L, ∑ i : Fin m, a' ⟨x, i⟩ := by
      dsimp [gridDeg]
      trans (∑ p : Fin L × Fin m, a' ⟨p.1, p.2⟩)
      · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
    have h1 : gridDeg b0 = ∑ j : Fin m, b0 ⟨0, j⟩ := by
      dsimp [gridDeg]
      trans (∑ p : Fin 1 × Fin m, b0 ⟨p.1, p.2⟩)
      · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
      · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [hL, h1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  rw [hhead, htail]
  have h1' : (∑ i : Fin m, ∑ y : Fin 1, ∑ j : Fin m,
      if (⟨y, j⟩ : GridIdx 1 m) < ⟨0, i⟩ then a0 ⟨0, i⟩ * b0 ⟨y, j⟩ else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if (⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩ then a0 ⟨0, i⟩ * b0 ⟨0, j⟩ else 0 := by
    apply Finset.sum_congr rfl; intro i _; rw [Fin.sum_univ_one]
  rw [h1']; omega

lemma prefixDeg_mergeExp_zero (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (i : Fin m) :
    prefixDeg (mergeExp a0 a') ⟨0, i⟩ = prefixDeg a0 ⟨0, i⟩ := by
  dsimp [prefixDeg]
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS : (∑ r : GridIdx (L + 1) m, if r < ⟨0, i⟩ then mergeExp a0 a' r else 0) =
      ∑ x : Fin (L + 1), ∑ j : Fin m, if (⟨x, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩ then mergeExp a0 a' ⟨x, j⟩ else 0 := by
    trans (∑ p : Fin (L + 1) × Fin m, if (⟨p.1, p.2⟩ : GridIdx (L + 1) m) < ⟨0, i⟩ then mergeExp a0 a' ⟨p.1, p.2⟩ else 0)
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  have h1 : (∑ r : GridIdx 1 m, if r < ⟨0, i⟩ then a0 r else 0) =
      ∑ j : Fin m, if (⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩ then a0 ⟨0, j⟩ else 0 := by
    trans (∑ p : Fin 1 × Fin m, if (⟨p.1, p.2⟩ : GridIdx 1 m) < ⟨0, i⟩ then a0 ⟨p.1, p.2⟩ else 0)
    · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [hS, h1, Fin.sum_univ_succ]
  have hrest : (∑ x : Fin L, ∑ j : Fin m,
      if (⟨x.succ, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩ then mergeExp a0 a' ⟨x.succ, j⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro j _
    have hnot : ¬ ((⟨x.succ, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩) := by
      rw [GridIdx.lt_iff]; rintro (h1 | ⟨h2, _⟩)
      · exact Nat.not_lt_zero _ h1
      · exact Fin.succ_ne_zero x h2
    rw [if_neg hnot]
  rw [hrest, add_zero]
  apply Finset.sum_congr rfl; intro j _
  have hiff : ((⟨0, j⟩ : GridIdx (L + 1) m) < ⟨0, i⟩) ↔ ((⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩) := by
    rw [GridIdx.lt_iff, GridIdx.lt_iff]; simp
  simp [hiff, mergeExp]

lemma prefixDeg_mergeExp_succ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (y : Fin L) (i : Fin m) :
    prefixDeg (mergeExp a0 a') ⟨y.succ, i⟩ = gridDeg a0 + prefixDeg a' ⟨y, i⟩ := by
  dsimp [prefixDeg, gridDeg]
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eL : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS : (∑ r : GridIdx (L + 1) m, if r < ⟨y.succ, i⟩ then mergeExp a0 a' r else 0) =
      ∑ x : Fin (L + 1), ∑ j : Fin m, if (⟨x, j⟩ : GridIdx (L + 1) m) < ⟨y.succ, i⟩ then mergeExp a0 a' ⟨x, j⟩ else 0 := by
    trans (∑ p : Fin (L + 1) × Fin m, if (⟨p.1, p.2⟩ : GridIdx (L + 1) m) < ⟨y.succ, i⟩ then mergeExp a0 a' ⟨p.1, p.2⟩ else 0)
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  have h1 : (∑ r : GridIdx 1 m, a0 r) = ∑ j : Fin m, a0 ⟨0, j⟩ := by
    trans (∑ p : Fin 1 × Fin m, a0 ⟨p.1, p.2⟩)
    · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  have hL : (∑ r : GridIdx L m, if r < ⟨y, i⟩ then a' r else 0) =
      ∑ z : Fin L, ∑ j : Fin m, if (⟨z, j⟩ : GridIdx L m) < ⟨y, i⟩ then a' ⟨z, j⟩ else 0 := by
    trans (∑ p : Fin L × Fin m, if (⟨p.1, p.2⟩ : GridIdx L m) < ⟨y, i⟩ then a' ⟨p.1, p.2⟩ else 0)
    · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  rw [hS, h1, hL, Fin.sum_univ_succ]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    have hlt : (⟨0, j⟩ : GridIdx (L + 1) m) < ⟨y.succ, i⟩ :=
      (GridIdx.lt_iff _ _).mpr (Or.inl (Fin.succ_pos y))
    simp [hlt, mergeExp]
  · apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro j _
    have hiff : ((⟨z.succ, j⟩ : GridIdx (L + 1) m) < ⟨y.succ, i⟩) ↔ ((⟨z, j⟩ : GridIdx L m) < ⟨y, i⟩) := by
      rw [GridIdx.lt_iff, GridIdx.lt_iff]
      simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
    simp [hiff, mergeExp]

-- liftHead and liftTail for k-linear maps
noncomputable def liftHeadSingle
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  ∑ v' : Fin L → ZMod q,
    (φ (TotalAlg.single (gridWeight 1 m q) (headExp a) (fun v0 => f (mergeV v0 v')))).toFinsupp.sum
      fun b0 g0 =>
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp b0 (tailExp a))
          (fun v => if tailV v = v' then g0 (headV v) else 0)

noncomputable def liftHead
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  x.toFinsupp.sum (liftHeadSingle φ)

noncomputable def liftTailSingle
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  ∑ v0 : Fin 1 → ZMod q,
    (ψ (TotalAlg.single (gridWeight L m q) (tailExp a) (fun v' => f (mergeV v0 v')))).toFinsupp.sum
      fun b' g' =>
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) b')
          (fun v => if headV v = v0 then g' (tailV v) else 0)

noncomputable def liftTail
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  x.toFinsupp.sum (liftTailSingle ψ)

lemma liftHeadSingle_zero
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) :
    liftHeadSingle φ a 0 = 0 := by
  dsimp [liftHeadSingle]
  apply Finset.sum_eq_zero; intro v' _
  have hs : TotalAlg.single (gridWeight 1 m q) (headExp a) (fun _ : Fin 1 → ZMod q => (0 : k)) = 0 :=
    TotalAlg.single_zero (gridWeight 1 m q) (headExp a)
  rw [hs, map_zero]
  exact Finsupp.sum_zero_index

lemma liftTailSingle_zero
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) :
    liftTailSingle ψ a 0 = 0 := by
  dsimp [liftTailSingle]
  apply Finset.sum_eq_zero; intro v0 _
  have hs : TotalAlg.single (gridWeight L m q) (tailExp a) (fun _ : Fin L → ZMod q => (0 : k)) = 0 :=
    TotalAlg.single_zero (gridWeight L m q) (tailExp a)
  rw [hs, map_zero]
  exact Finsupp.sum_zero_index

lemma liftHead_single
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) a f) = liftHeadSingle φ a f := by
  change (Finsupp.single a f).sum (liftHeadSingle φ) = _
  exact Finsupp.sum_single_index (liftHeadSingle_zero φ a)

lemma liftTail_single
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) a f) = liftTailSingle ψ a f := by
  change (Finsupp.single a f).sum (liftTailSingle ψ) = _
  exact Finsupp.sum_single_index (liftTailSingle_zero ψ a)

lemma liftHead_toFinsupp_single
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (a0 b0 : GridIdx 1 m → ℕ) (a' b' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (v0 : Fin 1 → ZMod q) (v' : Fin L → ZMod q) :
    (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp
        (mergeExp b0 b') (mergeV v0 v') =
      if b' = a' then
        (φ (TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f (mergeV u0 v')))).toFinsupp b0 v0
      else 0 := by
  rw [liftHead_single]
  dsimp [liftHeadSingle]
  rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single v']
  · rw [headExp_mergeExp, tailExp_mergeExp]
    set y := φ (TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f (mergeV u0 v')))
    rw [Finsupp.sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    by_cases hba : b' = a'
    · subst hba
      rw [if_pos rfl]
      by_cases hb0 : b0 ∈ y.toFinsupp.support
      · rw [Finset.sum_eq_single b0]
        · simp [TotalAlg.single, tailV_mergeV, headV_mergeV]
        · intro c0 _ hc0
          have hne : mergeExp b0 b' ≠ mergeExp c0 b' := fun h => hc0 (mergeExp_inj.mp h).1.symm
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
        · intro h; exact absurd hb0 h
      · have h0 : y.toFinsupp b0 = 0 := Finsupp.notMem_support_iff.mp hb0
        rw [h0]; simp only [Pi.zero_apply]
        apply Finset.sum_eq_zero; intro c0 hc0
        have hne : mergeExp b0 b' ≠ mergeExp c0 b' := fun h => hb0 (by rw [(mergeExp_inj.mp h).1]; exact hc0)
        simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
    · rw [if_neg hba]
      apply Finset.sum_eq_zero; intro c0 _
      have hne : mergeExp b0 b' ≠ mergeExp c0 a' := fun h => hba (mergeExp_inj.mp h).2
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
  · intro w' _ hw'
    rw [Finsupp.sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero; intro c0 _
    simp only [TotalAlg.single, Finsupp.single_apply, tailV_mergeV]
    by_cases h : mergeExp c0 (tailExp (mergeExp a0 a')) = mergeExp b0 b'
    · rw [if_pos h]; simp only [tailV_mergeV, if_neg (Ne.symm hw')]
    · rw [if_neg h]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma liftTail_toFinsupp_single
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a0 b0 : GridIdx 1 m → ℕ) (a' b' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (v0 : Fin 1 → ZMod q) (v' : Fin L → ZMod q) :
    (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp
        (mergeExp b0 b') (mergeV v0 v') =
      if b0 = a0 then
        (ψ (TotalAlg.single (gridWeight L m q) a' (fun u' => f (mergeV v0 u')))).toFinsupp b' v'
      else 0 := by
  rw [liftTail_single]
  dsimp [liftTailSingle]
  rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single v0]
  · rw [headExp_mergeExp, tailExp_mergeExp]
    set z := ψ (TotalAlg.single (gridWeight L m q) a' (fun u' => f (mergeV v0 u')))
    rw [Finsupp.sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    by_cases hba : b0 = a0
    · subst hba
      rw [if_pos rfl]
      by_cases hb' : b' ∈ z.toFinsupp.support
      · rw [Finset.sum_eq_single b']
        · simp [TotalAlg.single, tailV_mergeV, headV_mergeV]
        · intro c' _ hc'
          have hne : mergeExp b0 b' ≠ mergeExp b0 c' := fun h => hc' (mergeExp_inj.mp h).2.symm
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
        · intro h; exact absurd hb' h
      · have h0 : z.toFinsupp b' = 0 := Finsupp.notMem_support_iff.mp hb'
        rw [h0]; simp only [Pi.zero_apply]
        apply Finset.sum_eq_zero; intro c' hc'
        have hne : mergeExp b0 b' ≠ mergeExp b0 c' := fun h => hb' (by rw [(mergeExp_inj.mp h).2]; exact hc')
        simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
    · rw [if_neg hba]
      apply Finset.sum_eq_zero; intro c' _
      have hne : mergeExp b0 b' ≠ mergeExp a0 c' := fun h => hba (mergeExp_inj.mp h).1
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
  · intro w0 _ hw0
    rw [Finsupp.sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero; intro c' _
    simp only [TotalAlg.single, Finsupp.single_apply, headV_mergeV]
    by_cases h : mergeExp (headExp (mergeExp a0 a')) c' = mergeExp b0 b'
    · rw [if_pos h]; simp only [headV_mergeV, if_neg (Ne.symm hw0)]
    · rw [if_neg h]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma liftHead_zero
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    liftHead (L := L) φ 0 = 0 :=
  Finsupp.sum_zero_index

lemma liftTail_zero
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k) :
    liftTail ψ 0 = 0 :=
  Finsupp.sum_zero_index

lemma liftHead_add
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (x y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead φ (x + y) = liftHead φ x + liftHead φ y := by
  change (x.toFinsupp + y.toFinsupp).sum (liftHeadSingle φ) = _
  apply Finsupp.sum_add_index
  · intro a _; exact liftHeadSingle_zero φ a
  · intro a _ f₁ f₂
    rw [← liftHead_single, ← liftHead_single, ← liftHead_single]
    apply TotalAlg.ext
    ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftHead φ (TotalAlg.single _ _ (f₁ + f₂))).toFinsupp _ _ =
      (liftHead φ (TotalAlg.single _ _ f₁)).toFinsupp _ _ +
      (liftHead φ (TotalAlg.single _ _ f₂)).toFinsupp _ _
    rw [liftHead_toFinsupp_single, liftHead_toFinsupp_single, liftHead_toFinsupp_single]
    split_ifs
    · have hs : TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => (f₁ + f₂) (mergeV u0 (tailV v))) =
          TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => f₁ (mergeV u0 (tailV v))) +
          TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => f₂ (mergeV u0 (tailV v))) :=
        TotalAlg.ext (Finsupp.single_add _ _ _)
      rw [hs, map_add]; rfl
    · simp

lemma liftTail_add
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail ψ (x + y) = liftTail ψ x + liftTail ψ y := by
  change (x.toFinsupp + y.toFinsupp).sum (liftTailSingle ψ) = _
  apply Finsupp.sum_add_index
  · intro a _; exact liftTailSingle_zero ψ a
  · intro a _ f₁ f₂
    rw [← liftTail_single, ← liftTail_single, ← liftTail_single]
    apply TotalAlg.ext
    ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftTail ψ (TotalAlg.single _ _ (f₁ + f₂))).toFinsupp _ _ =
      (liftTail ψ (TotalAlg.single _ _ f₁)).toFinsupp _ _ +
      (liftTail ψ (TotalAlg.single _ _ f₂)).toFinsupp _ _
    rw [liftTail_toFinsupp_single, liftTail_toFinsupp_single, liftTail_toFinsupp_single]
    split_ifs
    · have hs : TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => (f₁ + f₂) (mergeV (headV v) u')) =
          TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => f₁ (mergeV (headV v) u')) +
          TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => f₂ (mergeV (headV v) u')) :=
        TotalAlg.ext (Finsupp.single_add _ _ _)
      rw [hs, map_add]; rfl
    · simp

lemma liftHead_smul
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (c : k) (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead φ (c • x) = c • liftHead φ x := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftHead_zero]
  | ha x y ih1 ih2 => rw [smul_add, liftHead_add, liftHead_add, smul_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← TotalAlg.single_smul, ← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftHead φ (TotalAlg.single _ _ (c • f))).toFinsupp _ _ =
      c * (liftHead φ (TotalAlg.single _ _ f)).toFinsupp _ _
    rw [liftHead_toFinsupp_single, liftHead_toFinsupp_single]
    split_ifs
    · have hs : TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => (c • f) (mergeV u0 (tailV v))) =
          c • TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => f (mergeV u0 (tailV v))) :=
        TotalAlg.single_smul _ _ _ _
      rw [hs, map_smul]; rfl
    · simp

lemma liftTail_smul
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (c : k) (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail ψ (c • x) = c • liftTail ψ x := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftTail_zero]
  | ha x y ih1 ih2 => rw [smul_add, liftTail_add, liftTail_add, smul_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← TotalAlg.single_smul, ← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftTail ψ (TotalAlg.single _ _ (c • f))).toFinsupp _ _ =
      c * (liftTail ψ (TotalAlg.single _ _ f)).toFinsupp _ _
    rw [liftTail_toFinsupp_single, liftTail_toFinsupp_single]
    split_ifs
    · have hs : TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => (c • f) (mergeV (headV v) u')) =
          c • TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => f (mergeV (headV v) u')) :=
        TotalAlg.single_smul _ _ _ _
      rw [hs, map_smul]; rfl
    · simp

lemma liftHead_comp
    (φ₁ φ₂ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead (φ₁.comp φ₂) x = liftHead φ₁ (liftHead φ₂ x) := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftHead_zero]
  | ha x y ih1 ih2 => rw [liftHead_add, liftHead_add, liftHead_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    rw [liftHead_toFinsupp_single]
    set w := liftHead φ₂ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) (tailExp a)) f)
    have hsum : liftHead φ₁ w = ∑ c ∈ w.toFinsupp.support,
        liftHead φ₁ (TotalAlg.single (gridWeight (L + 1) m q) c (w.toFinsupp c)) := by
      conv_lhs => rw [TotalAlg.eq_sum_support' _ w]
      have hlin : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
          liftHead φ₁ (∑ c ∈ s, F c) = ∑ c ∈ s, liftHead φ₁ (F c) := by
        intro s F; induction s using Finset.induction with
        | empty => simp [liftHead_zero]
        | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, liftHead_add, ih]
      exact hlin _ _
    rw [hsum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    have hterm (c : GridIdx (L + 1) m → ℕ) :
        (liftHead φ₁ (TotalAlg.single (gridWeight (L + 1) m q) c (w.toFinsupp c))).toFinsupp
          (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
        if tailExp b = tailExp c then
          (φ₁ (TotalAlg.single (gridWeight 1 m q) (headExp c) (fun u0 => w.toFinsupp c (mergeV u0 (tailV v))))).toFinsupp
            (headExp b) (headV v)
        else 0 := by
      rw [← liftHead_toFinsupp_single φ₁ (headExp c) (headExp b) (tailExp c) (tailExp b) (w.toFinsupp c) (headV v) (tailV v),
        mergeExp_head_tail c]
    simp_rw [hterm]
    set y := φ₂ (TotalAlg.single (gridWeight 1 m q) (headExp a) (fun u0 => f (mergeV u0 (tailV v))))
    by_cases hba : tailExp b = tailExp a
    · rw [if_pos hba]
      have hsupp : ∀ c ∈ w.toFinsupp.support, tailExp c = tailExp a := by
        intro c hc
        by_contra hne
        apply (Finsupp.mem_support_iff.mp hc)
        funext u
        rw [← mergeExp_head_tail c, ← mergeV_head_tail u]
        dsimp [w]; rw [liftHead_toFinsupp_single, if_neg hne]
      have h1 : (∑ c ∈ w.toFinsupp.support,
          if tailExp b = tailExp c then
            (φ₁ (TotalAlg.single (gridWeight 1 m q) (headExp c) (fun u0 => w.toFinsupp c (mergeV u0 (tailV v))))).toFinsupp
              (headExp b) (headV v)
          else 0) =
          (φ₁ (∑ c ∈ w.toFinsupp.support,
            TotalAlg.single (gridWeight 1 m q) (headExp c) (fun u0 => w.toFinsupp c (mergeV u0 (tailV v))))).toFinsupp
            (headExp b) (headV v) := by
        rw [map_sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro c hc
        rw [if_pos (hba.trans (hsupp c hc).symm)]
      rw [h1]
      have hy_eq : ∑ c ∈ w.toFinsupp.support,
          TotalAlg.single (gridWeight 1 m q) (headExp c) (fun u0 => w.toFinsupp c (mergeV u0 (tailV v))) = y := by
        apply TotalAlg.ext; ext c0 u0
        rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
        by_cases hmem : mergeExp c0 (tailExp a) ∈ w.toFinsupp.support
        · rw [Finset.sum_eq_single (mergeExp c0 (tailExp a))]
          · simp only [TotalAlg.single, headExp_mergeExp, Finsupp.single_eq_same]
            dsimp [w]; rw [liftHead_toFinsupp_single, if_pos rfl]
          · intro c hc hne
            have hne0 : c0 ≠ headExp c := by
              intro heq; apply hne; rw [← mergeExp_head_tail c, ← heq, hsupp c hc]
            simp [TotalAlg.single, Finsupp.single_eq_of_ne hne0]
          · intro h; exact absurd hmem h
        · have h0 : w.toFinsupp (mergeExp c0 (tailExp a)) (mergeV u0 (tailV v)) = 0 := by
            rw [Finsupp.notMem_support_iff.mp hmem]; rfl
          dsimp [w] at h0; rw [liftHead_toFinsupp_single, if_pos rfl] at h0
          rw [h0]
          apply Finset.sum_eq_zero; intro c hc
          have hne0 : c0 ≠ headExp c := by
            intro heq; apply hmem; rw [heq, ← hsupp c hc, mergeExp_head_tail]; exact hc
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne0]
      rw [hy_eq]; rfl
    · rw [if_neg hba]
      symm
      apply Finset.sum_eq_zero; intro c hc
      have htc : tailExp c = tailExp a := by
        by_contra hne
        apply (Finsupp.mem_support_iff.mp hc)
        funext u; rw [← mergeExp_head_tail c, ← mergeV_head_tail u]
        dsimp [w]; rw [liftHead_toFinsupp_single, if_neg hne]
      rw [if_neg (by rw [htc]; exact hba)]

lemma liftTail_comp
    (ψ₁ ψ₂ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail (ψ₁.comp ψ₂) x = liftTail ψ₁ (liftTail ψ₂ x) := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftTail_zero]
  | ha x y ih1 ih2 => rw [liftTail_add, liftTail_add, liftTail_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    rw [liftTail_toFinsupp_single]
    set w := liftTail ψ₂ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) (tailExp a)) f)
    have hsum : liftTail ψ₁ w = ∑ c ∈ w.toFinsupp.support,
        liftTail ψ₁ (TotalAlg.single (gridWeight (L + 1) m q) c (w.toFinsupp c)) := by
      conv_lhs => rw [TotalAlg.eq_sum_support' _ w]
      have hlin : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
          liftTail ψ₁ (∑ c ∈ s, F c) = ∑ c ∈ s, liftTail ψ₁ (F c) := by
        intro s F; induction s using Finset.induction with
        | empty => simp [liftTail_zero]
        | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, liftTail_add, ih]
      exact hlin _ _
    rw [hsum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
    have hterm (c : GridIdx (L + 1) m → ℕ) :
        (liftTail ψ₁ (TotalAlg.single (gridWeight (L + 1) m q) c (w.toFinsupp c))).toFinsupp
          (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
        if headExp b = headExp c then
          (ψ₁ (TotalAlg.single (gridWeight L m q) (tailExp c) (fun u' => w.toFinsupp c (mergeV (headV v) u')))).toFinsupp
            (tailExp b) (tailV v)
        else 0 := by
      rw [← liftTail_toFinsupp_single ψ₁ (headExp c) (headExp b) (tailExp c) (tailExp b) (w.toFinsupp c) (headV v) (tailV v),
        mergeExp_head_tail c]
    simp_rw [hterm]
    set z := ψ₂ (TotalAlg.single (gridWeight L m q) (tailExp a) (fun u' => f (mergeV (headV v) u')))
    by_cases hba : headExp b = headExp a
    · rw [if_pos hba]
      have hsupp : ∀ c ∈ w.toFinsupp.support, headExp c = headExp a := by
        intro c hc
        by_contra hne
        apply (Finsupp.mem_support_iff.mp hc)
        funext u; rw [← mergeExp_head_tail c, ← mergeV_head_tail u]
        dsimp [w]; rw [liftTail_toFinsupp_single, if_neg hne]
      have h1 : (∑ c ∈ w.toFinsupp.support,
          if headExp b = headExp c then
            (ψ₁ (TotalAlg.single (gridWeight L m q) (tailExp c) (fun u' => w.toFinsupp c (mergeV (headV v) u')))).toFinsupp
              (tailExp b) (tailV v)
          else 0) =
          (ψ₁ (∑ c ∈ w.toFinsupp.support,
            TotalAlg.single (gridWeight L m q) (tailExp c) (fun u' => w.toFinsupp c (mergeV (headV v) u')))).toFinsupp
            (tailExp b) (tailV v) := by
        rw [map_sum, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro c hc
        rw [if_pos (hba.trans (hsupp c hc).symm)]
      rw [h1]
      have hz_eq : ∑ c ∈ w.toFinsupp.support,
          TotalAlg.single (gridWeight L m q) (tailExp c) (fun u' => w.toFinsupp c (mergeV (headV v) u')) = z := by
        apply TotalAlg.ext; ext c' u'
        rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
        by_cases hmem : mergeExp (headExp a) c' ∈ w.toFinsupp.support
        · rw [Finset.sum_eq_single (mergeExp (headExp a) c')]
          · simp only [TotalAlg.single, tailExp_mergeExp, Finsupp.single_eq_same]
            dsimp [w]; rw [liftTail_toFinsupp_single, if_pos rfl]
          · intro c hc hne
            have hne' : c' ≠ tailExp c := by
              intro heq; apply hne; rw [← mergeExp_head_tail c, ← heq, hsupp c hc]
            simp [TotalAlg.single, Finsupp.single_eq_of_ne hne']
          · intro h; exact absurd hmem h
        · have h0 : w.toFinsupp (mergeExp (headExp a) c') (mergeV (headV v) u') = 0 := by
            rw [Finsupp.notMem_support_iff.mp hmem]; rfl
          dsimp [w] at h0; rw [liftTail_toFinsupp_single, if_pos rfl] at h0
          rw [h0]
          apply Finset.sum_eq_zero; intro c hc
          have hne' : c' ≠ tailExp c := by
            intro heq; apply hmem; rw [heq, ← hsupp c hc, mergeExp_head_tail]; exact hc
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne']
      rw [hz_eq]; rfl
    · rw [if_neg hba]
      symm
      apply Finset.sum_eq_zero; intro c hc
      have hhc : headExp c = headExp a := by
        by_contra hne
        apply (Finsupp.mem_support_iff.mp hc)
        funext u; rw [← mergeExp_head_tail c, ← mergeV_head_tail u]
        dsimp [w]; rw [liftTail_toFinsupp_single, if_neg hne]
      rw [if_neg (by rw [hhc]; exact hba)]

lemma liftHead_liftTail_comm
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead φ (liftTail ψ x) = liftTail ψ (liftHead φ x) := by
  have hpure (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
      (f0 : (Fin 1 → ZMod q) → k) (f' : (Fin L → ZMod q) → k) :
      liftHead φ (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a')
        (fun v => f0 (headV v) * f' (tailV v)))) =
      liftTail ψ (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a')
        (fun v => f0 (headV v) * f' (tailV v)))) := by
    have hL : liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a')
        (fun v => f0 (headV v) * f' (tailV v))) =
        ∑ c' ∈ (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp.support,
          TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 c')
            (fun v => f0 (headV v) * (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV v)) := by
      apply TotalAlg.ext; ext b v
      rw [← mergeExp_head_tail b, ← mergeV_head_tail v, liftTail_toFinsupp_single,
        TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
      by_cases hb0 : headExp b = a0
      · subst hb0; rw [if_pos rfl]
        have hs : TotalAlg.single (gridWeight L m q) a' (fun u' => f0 (headV (mergeV (headV v) u')) * f' (tailV (mergeV (headV v) u'))) =
            f0 (headV v) • TotalAlg.single (gridWeight L m q) a' f' := by
          rw [← TotalAlg.single_smul]; congr 1
        rw [hs, map_smul]
        change f0 (headV v) * (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp (tailExp b) (tailV v) = _
        by_cases hmem : tailExp b ∈ (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp.support
        · rw [Finset.sum_eq_single (tailExp b)]
          · simp [TotalAlg.single, headV_mergeV, tailV_mergeV]
          · intro c' _ hc'
            have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp b) c' := fun h => hc' (mergeExp_inj.mp h).2.symm
            simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem]; simp only [Pi.zero_apply, mul_zero]
          symm; apply Finset.sum_eq_zero; intro c' hc'
          have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp b) c' :=
            fun h => hmem (by rw [(mergeExp_inj.mp h).2]; exact hc')
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
      · rw [if_neg hb0]; symm; apply Finset.sum_eq_zero; intro c' _
        have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 c' := fun h => hb0 (mergeExp_inj.mp h).1
        simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
    have hH : liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a')
        (fun v => f0 (headV v) * f' (tailV v))) =
        ∑ c0 ∈ (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp.support,
          TotalAlg.single (gridWeight (L + 1) m q) (mergeExp c0 a')
            (fun v => (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp c0 (headV v) * f' (tailV v)) := by
      apply TotalAlg.ext; ext b v
      rw [← mergeExp_head_tail b, ← mergeV_head_tail v, liftHead_toFinsupp_single,
        TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
      by_cases hb' : tailExp b = a'
      · subst hb'; rw [if_pos rfl]
        have hs : TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f0 (headV (mergeV u0 (tailV v))) * f' (tailV (mergeV u0 (tailV v)))) =
            f' (tailV v) • TotalAlg.single (gridWeight 1 m q) a0 f0 := by
          rw [← TotalAlg.single_smul]; congr 1; funext u0; simp [headV_mergeV, tailV_mergeV, mul_comm]
        rw [hs, map_smul]
        change f' (tailV v) * (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp (headExp b) (headV v) = _
        rw [mul_comm]
        by_cases hmem : headExp b ∈ (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp.support
        · rw [Finset.sum_eq_single (headExp b)]
          · simp [TotalAlg.single, headV_mergeV, tailV_mergeV]
          · intro c0 _ hc0
            have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp c0 (tailExp b) := fun h => hc0 (mergeExp_inj.mp h).1.symm
            simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem]; simp only [Pi.zero_apply, zero_mul]
          symm; apply Finset.sum_eq_zero; intro c0 hc0
          have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp c0 (tailExp b) :=
            fun h => hmem (by rw [(mergeExp_inj.mp h).1]; exact hc0)
          simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
      · rw [if_neg hb']; symm; apply Finset.sum_eq_zero; intro c0 _
        have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp c0 a' := fun h => hb' (mergeExp_inj.mp h).2
        simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
    have hsumH : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (F : α → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
        liftHead φ (∑ i ∈ s, F i) = ∑ i ∈ s, liftHead φ (F i) := by
      intro α _ s F; induction s using Finset.induction with
      | empty => simp [liftHead_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftHead_add, ih]
    have hsumT : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (F : α → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
        liftTail ψ (∑ i ∈ s, F i) = ∑ i ∈ s, liftTail ψ (F i) := by
      intro α _ s F; induction s using Finset.induction with
      | empty => simp [liftTail_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftTail_add, ih]
    rw [hL, hH, hsumH, hsumT]
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail b, ← mergeV_head_tail v,
      TotalAlg.toFinsupp_sum, TotalAlg.toFinsupp_sum,
      Finsupp.finset_sum_apply, Finsupp.finset_sum_apply, Finset.sum_apply, Finset.sum_apply]
    have hLHS : ∀ c', (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 c')
        (fun u => f0 (headV u) * (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV u)))).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
        if tailExp b = c' then
          (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp (headExp b) (headV v) *
          (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV v)
        else 0 := by
      intro c'
      rw [liftHead_toFinsupp_single]
      split_ifs
      · have hs : TotalAlg.single (gridWeight 1 m q) a0
            (fun u0 => f0 (headV (mergeV u0 (tailV v))) * (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV (mergeV u0 (tailV v)))) =
            (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV v) • TotalAlg.single (gridWeight 1 m q) a0 f0 := by
          rw [← TotalAlg.single_smul]; congr 1; funext u0; simp [headV_mergeV, tailV_mergeV, mul_comm]
        rw [hs, map_smul]
        change (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp c' (tailV v) *
            (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp (headExp b) (headV v) = _
        ring
      · rfl
    have hRHS : ∀ c0, (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp c0 a')
        (fun u => (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp c0 (headV u) * f' (tailV u)))).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
        if headExp b = c0 then
          (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp c0 (headV v) *
          (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp (tailExp b) (tailV v)
        else 0 := by
      intro c0
      rw [liftTail_toFinsupp_single]
      split_ifs
      · have hs : TotalAlg.single (gridWeight L m q) a'
            (fun u' => (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp c0 (headV (mergeV (headV v) u')) * f' (tailV (mergeV (headV v) u'))) =
            (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp c0 (headV v) • TotalAlg.single (gridWeight L m q) a' f' := by
          rw [← TotalAlg.single_smul]; congr 1
        rw [hs, map_smul]; rfl
      · rfl
    simp_rw [hLHS, hRHS, Finset.sum_ite_eq]
    by_cases h1 : tailExp b ∈ (ψ (TotalAlg.single (gridWeight L m q) a' f')).toFinsupp.support
    · by_cases h2 : headExp b ∈ (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp.support
      · simp [h1, h2]
      · simp [h1, h2, Finsupp.notMem_support_iff.mp h2]
    · by_cases h2 : headExp b ∈ (φ (TotalAlg.single (gridWeight 1 m q) a0 f0)).toFinsupp.support
      · simp [h1, h2, Finsupp.notMem_support_iff.mp h1]
      · simp [h1, h2]
  induction x using TotalAlg.induction with
  | h0 => simp [liftHead_zero, liftTail_zero]
  | ha x y ih1 ih2 => rw [liftHead_add, liftTail_add, liftHead_add, liftTail_add, ih1, ih2]
  | hs a f =>
    have hf_decomp : TotalAlg.single (gridWeight (L + 1) m q) a f =
        ∑ u0 : Fin 1 → ZMod q, ∑ u' : Fin L → ZMod q,
          f (mergeV u0 u') • TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) (tailExp a))
            (fun v => (if headV v = u0 then (1 : k) else 0) * (if tailV v = u' then (1 : k) else 0)) := by
      apply TotalAlg.ext; ext b v
      rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply, mergeExp_head_tail]
      by_cases hba : b = a
      · rw [hba]
        simp only [TotalAlg.single, Finsupp.single_eq_same]
        symm
        trans (∑ u0 : Fin 1 → ZMod q, ∑ u' : Fin L → ZMod q,
          f (mergeV u0 u') * ((if headV v = u0 then (1 : k) else 0) * (if tailV v = u' then (1 : k) else 0)))
        · apply Finset.sum_congr rfl; intro u0 _
          rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro u' _
          change (f (mergeV u0 u') • Finsupp.single a
            (fun v => (if headV v = u0 then (1 : k) else 0) * (if tailV v = u' then (1 : k) else 0))) a v = _
          simp [Finsupp.smul_apply, Finsupp.single_eq_same]
        · rw [Finset.sum_eq_single (headV v)]
          · rw [Finset.sum_eq_single (tailV v)]
            · simp [mergeV_head_tail]
            · intro u' _ hu'; simp [Ne.symm hu']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u0 _ hu0; apply Finset.sum_eq_zero; intro u' _; simp [Ne.symm hu0]
          · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [TotalAlg.single, Finsupp.single_eq_of_ne hba, Pi.zero_apply]
        symm; apply Finset.sum_eq_zero; intro u0 _
        rw [TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
        apply Finset.sum_eq_zero; intro u' _
        change (f (mergeV u0 u') • Finsupp.single a
          (fun v => (if headV v = u0 then (1 : k) else 0) * (if tailV v = u' then (1 : k) else 0))) b v = 0
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hba]; simp
    have hsumH : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (F : α → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
        liftHead φ (∑ i ∈ s, F i) = ∑ i ∈ s, liftHead φ (F i) := by
      intro α _ s F; induction s using Finset.induction with
      | empty => simp [liftHead_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftHead_add, ih]
    have hsumT : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (F : α → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
        liftTail ψ (∑ i ∈ s, F i) = ∑ i ∈ s, liftTail ψ (F i) := by
      intro α _ s F; induction s using Finset.induction with
      | empty => simp [liftTail_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftTail_add, ih]
    rw [hf_decomp, hsumT, hsumH, hsumH, hsumT]
    apply Finset.sum_congr rfl; intro u0 _
    rw [hsumT, hsumH, hsumH, hsumT]
    apply Finset.sum_congr rfl; intro u' _
    rw [liftTail_smul, liftHead_smul, liftHead_smul, liftTail_smul]
    exact congrArg (f (mergeV u0 u') • ·)
      (hpure (headExp a) (tailExp a) (fun w0 => if w0 = u0 then 1 else 0) (fun w' => if w' = u' then 1 else 0))

lemma liftHead_id (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead (LinearMap.id) x = x := by
  induction x using TotalAlg.induction with
  | h0 => exact liftHead_zero _
  | ha x y ih1 ih2 => rw [liftHead_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v, liftHead_toFinsupp_single]
    by_cases hb' : tailExp b = tailExp a
    · rw [if_pos hb']
      change (Finsupp.single (headExp a) (fun u0 => f (mergeV u0 (tailV v))) (headExp b)) (headV v) =
        (Finsupp.single (mergeExp (headExp a) (tailExp a)) f (mergeExp (headExp b) (tailExp b))) (mergeV (headV v) (tailV v))
      by_cases hb0 : headExp b = headExp a
      · rw [hb0, hb', Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp a) (tailExp a) :=
          fun h => hb0 (mergeExp_inj.mp h).1
        rw [Finsupp.single_eq_of_ne hb0, Finsupp.single_eq_of_ne hne]; rfl
    · rw [if_neg hb']
      have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp a) (tailExp a) :=
        fun h => hb' (mergeExp_inj.mp h).2
      change 0 = (Finsupp.single (mergeExp (headExp a) (tailExp a)) f (mergeExp (headExp b) (tailExp b))) (mergeV (headV v) (tailV v))
      rw [Finsupp.single_eq_of_ne hne]; rfl

lemma liftTail_id (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail (LinearMap.id) x = x := by
  induction x using TotalAlg.induction with
  | h0 => exact liftTail_zero _
  | ha x y ih1 ih2 => rw [liftTail_add, ih1, ih2]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v, liftTail_toFinsupp_single]
    by_cases hb0 : headExp b = headExp a
    · rw [if_pos hb0]
      change (Finsupp.single (tailExp a) (fun u' => f (mergeV (headV v) u')) (tailExp b)) (tailV v) =
        (Finsupp.single (mergeExp (headExp a) (tailExp a)) f (mergeExp (headExp b) (tailExp b))) (mergeV (headV v) (tailV v))
      by_cases hb' : tailExp b = tailExp a
      · rw [hb0, hb', Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp a) (tailExp a) :=
          fun h => hb' (mergeExp_inj.mp h).2
        rw [Finsupp.single_eq_of_ne hb', Finsupp.single_eq_of_ne hne]; rfl
    · rw [if_neg hb0]
      have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (headExp a) (tailExp a) :=
        fun h => hb0 (mergeExp_inj.mp h).1
      change 0 = (Finsupp.single (mergeExp (headExp a) (tailExp a)) f (mergeExp (headExp b) (tailExp b))) (mergeV (headV v) (tailV v))
      rw [Finsupp.single_eq_of_ne hne]; rfl

lemma liftHead_add_map
    (φ₁ φ₂ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead (φ₁ + φ₂) x = liftHead φ₁ x + liftHead φ₂ x := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftHead_zero]
  | ha x y ih1 ih2 => rw [liftHead_add, liftHead_add, liftHead_add, ih1, ih2]; abel
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftHead (φ₁ + φ₂) _).toFinsupp _ _ = (liftHead φ₁ _).toFinsupp _ _ + (liftHead φ₂ _).toFinsupp _ _
    rw [liftHead_toFinsupp_single, liftHead_toFinsupp_single, liftHead_toFinsupp_single]
    split_ifs
    · rfl
    · simp

lemma liftTail_add_map
    (ψ₁ ψ₂ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail (ψ₁ + ψ₂) x = liftTail ψ₁ x + liftTail ψ₂ x := by
  induction x using TotalAlg.induction with
  | h0 => simp [liftTail_zero]
  | ha x y ih1 ih2 => rw [liftTail_add, liftTail_add, liftTail_add, ih1, ih2]; abel
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v]
    change (liftTail (ψ₁ + ψ₂) _).toFinsupp _ _ = (liftTail ψ₁ _).toFinsupp _ _ + (liftTail ψ₂ _).toFinsupp _ _
    rw [liftTail_toFinsupp_single, liftTail_toFinsupp_single, liftTail_toFinsupp_single]
    split_ifs
    · rfl
    · simp

lemma liftHead_zero_map (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead (0 : _ →ₗ[k] _) x = 0 := by
  induction x using TotalAlg.induction with
  | h0 => exact liftHead_zero _
  | ha x y ih1 ih2 => rw [liftHead_add, ih1, ih2, add_zero]
  | hs a f =>
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail a, ← mergeExp_head_tail b, ← mergeV_head_tail v, liftHead_toFinsupp_single]
    split_ifs <;> rfl

lemma liftHead_eq_of_eq_on_single
    (φ₁ φ₂ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (heq : ∀ g, φ₁ (TotalAlg.single (gridWeight 1 m q) a0 g) = φ₂ (TotalAlg.single (gridWeight 1 m q) a0 g)) :
    liftHead φ₁ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
      liftHead φ₂ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) := by
  apply TotalAlg.ext; ext b v
  rw [← mergeExp_head_tail b, ← mergeV_head_tail v, liftHead_toFinsupp_single, liftHead_toFinsupp_single]
  split_ifs
  · rw [heq]
  · rfl

lemma liftTail_eq_of_eq_on_single
    (ψ₁ ψ₂ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (heq : ∀ g, ψ₁ (TotalAlg.single (gridWeight L m q) a' g) = ψ₂ (TotalAlg.single (gridWeight L m q) a' g)) :
    liftTail ψ₁ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
      liftTail ψ₂ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) := by
  apply TotalAlg.ext; ext b v
  rw [← mergeExp_head_tail b, ← mergeV_head_tail v, liftTail_toFinsupp_single, liftTail_toFinsupp_single]
  split_ifs
  · rw [heq]
  · rfl

-- Linear map wrappers for differentials
noncomputable def dAlgOddLin (L m q : ℕ) (k : Type) [NeZero m] [NeZero q] [Field k] (n : ℕ) :
    TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
    TotalAlg (gridWeight L m q) (Fin L → ZMod q) k where
  toFun := dAlgOdd L m q (Fin L → ZMod q) k n
  map_add' x y := by
    dsimp [dAlgOdd, gradedDiff]
    rw [map_add]
    split_ifs <;> simp only [mul_add, add_mul] <;> abel
  map_smul' c x := by
    dsimp only [dAlgOdd, gradedDiff, RingHom.id_apply]
    rw [δAlg_smul]
    split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add]

noncomputable def dAlgTwoLin (L : ℕ) (k : Type) [Field k] (n : ℕ) :
    TotalAlg (gridWeight L 1 2) (Fin L → ZMod 2) k →ₗ[k]
    TotalAlg (gridWeight L 1 2) (Fin L → ZMod 2) k where
  toFun := dAlgTwo L (Fin L → ZMod 2) k n
  map_add' x y := by
    dsimp [dAlgTwo, gradedDiff]
    simp only [AddMonoidHom.zero_apply, add_zero]
    split_ifs <;> simp only [mul_add, add_mul] <;> abel
  map_smul' c x := by
    dsimp only [dAlgTwo, gradedDiff, RingHom.id_apply]
    simp only [AddMonoidHom.zero_apply, add_zero]
    split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add]

-- Splitting of θ-commutator and δ across head (factor 0) and tail (factors 1..L)
private lemma θ_mul_L_head (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (b : GridIdx (L + 1) m → ℕ) (v : Fin (L + 1) → ZMod q)
    (i : Fin m) :
    (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (Pi.single ⟨0, i⟩ 1) 0) (fun _ : Fin (L + 1) → ZMod q => (1 : k)) *
      TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
    if tailExp b = a' then
      (TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ : Fin 1 → ZMod q => (1 : k)) *
        TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f (mergeV u0 (tailV v)))).toFinsupp (headExp b) (headV v)
    else 0 := by
  change (TotalAlg.mulFun (gridWeight (L + 1) m q) _ _).toFinsupp _ _ =
    if tailExp b = a' then (TotalAlg.mulFun (gridWeight 1 m q) _ _).toFinsupp _ _ else 0
  rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single, ← mergeExp_add, zero_add]
  by_cases hba : tailExp b = a'
  · rw [if_pos hba]
    by_cases hb0 : headExp b = Pi.single ⟨0, i⟩ 1 + a0
    · rw [hb0, hba]
      simp only [TotalAlg.single, Finsupp.single_eq_same, vmonoMul, one_mul,
        cross_mergeExp, gridDeg_zero, zero_mul, add_zero, cross_zero_left, weight_mergeExp,
        weight_zero]
      change (-1 : k) ^ cross (Pi.single ⟨0, i⟩ 1) a0 *
          f (mergeV (weight (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1)) 0 + mergeV (headV v) (tailV v)) =
        (-1 : k) ^ cross (Pi.single ⟨0, i⟩ 1) a0 *
          f (mergeV (weight (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) + headV v) (tailV v))
      rw [← mergeV_add, zero_add]
    · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (Pi.single ⟨0, i⟩ 1 + a0) a' :=
        fun h => hb0 (mergeExp_inj.mp h).1
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hb0]
  · rw [if_neg hba]
    have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (Pi.single ⟨0, i⟩ 1 + a0) a' :=
      fun h => hba (mergeExp_inj.mp h).2
    simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]

private lemma θ_mul_R_head (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (b : GridIdx (L + 1) m → ℕ) (v : Fin (L + 1) → ZMod q)
    (i : Fin m) :
    (-1 : k) ^ (gridDeg a0 + gridDeg a') *
    (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f *
      TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (Pi.single ⟨0, i⟩ 1) 0) (fun _ : Fin (L + 1) → ZMod q => (1 : k))).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
    if tailExp b = a' then
      (-1 : k) ^ gridDeg a0 *
      (TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f (mergeV u0 (tailV v))) *
        TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ : Fin 1 → ZMod q => (1 : k))).toFinsupp (headExp b) (headV v)
    else 0 := by
  change _ * (TotalAlg.mulFun (gridWeight (L + 1) m q) _ _).toFinsupp _ _ =
    if tailExp b = a' then _ * (TotalAlg.mulFun (gridWeight 1 m q) _ _).toFinsupp _ _ else 0
  rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single, ← mergeExp_add, add_zero]
  by_cases hba : tailExp b = a'
  · rw [if_pos hba]
    by_cases hb0 : headExp b = a0 + Pi.single ⟨0, i⟩ 1
    · rw [hb0, hba]
      simp only [TotalAlg.single, Finsupp.single_eq_same, vmonoMul, mul_one,
        cross_mergeExp, cross_zero_right, add_zero, gridDeg_single, mul_one]
      change (-1 : k) ^ (gridDeg a0 + gridDeg a') * ((-1 : k) ^ (cross a0 (Pi.single ⟨0, i⟩ 1) + gridDeg a') * f (mergeV (headV v) (tailV v))) =
        (-1 : k) ^ gridDeg a0 * ((-1 : k) ^ cross a0 (Pi.single ⟨0, i⟩ 1) * f (mergeV (headV v) (tailV v)))
      rw [pow_add, pow_add]
      calc
        (-1 : k) ^ gridDeg a0 * (-1 : k) ^ gridDeg a' * ((-1 : k) ^ cross a0 (Pi.single ⟨0, i⟩ 1) * (-1 : k) ^ gridDeg a' * f (mergeV (headV v) (tailV v)))
            = (-1 : k) ^ gridDeg a0 * ((-1 : k) ^ cross a0 (Pi.single ⟨0, i⟩ 1) * f (mergeV (headV v) (tailV v))) *
                ((-1 : k) ^ gridDeg a' * (-1 : k) ^ gridDeg a') := by ring
        _ = _ := by rw [← pow_add, ← two_mul, neg_one_pow_two_mul, mul_one]
    · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (a0 + Pi.single ⟨0, i⟩ 1) a' :=
        fun h => hb0 (mergeExp_inj.mp h).1
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hb0]
  · rw [if_neg hba]
    have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (a0 + Pi.single ⟨0, i⟩ 1) a' :=
      fun h => hba (mergeExp_inj.mp h).2
    simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]

private lemma θ_mul_L_tail (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (b : GridIdx (L + 1) m → ℕ) (v : Fin (L + 1) → ZMod q)
    (y : Fin L) (i : Fin m) :
    (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 (Pi.single ⟨y, i⟩ 1)) (fun _ : Fin (L + 1) → ZMod q => (1 : k)) *
      TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
    (-1 : k) ^ gridDeg a0 *
    (if headExp b = a0 then
      (TotalAlg.single (gridWeight L m q) (Pi.single ⟨y, i⟩ 1) (fun _ : Fin L → ZMod q => (1 : k)) *
        TotalAlg.single (gridWeight L m q) a' (fun u' => f (mergeV (headV v) u'))).toFinsupp (tailExp b) (tailV v)
    else 0) := by
  change (TotalAlg.mulFun (gridWeight (L + 1) m q) _ _).toFinsupp _ _ =
    _ * if headExp b = a0 then (TotalAlg.mulFun (gridWeight L m q) _ _).toFinsupp _ _ else 0
  rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single, ← mergeExp_add, zero_add]
  by_cases hb0 : headExp b = a0
  · rw [if_pos hb0]
    by_cases hb' : tailExp b = Pi.single ⟨y, i⟩ 1 + a'
    · rw [hb0, hb']
      simp only [TotalAlg.single, Finsupp.single_eq_same, vmonoMul, one_mul,
        cross_mergeExp, cross_zero_left, zero_add, gridDeg_single, one_mul, weight_mergeExp,
        weight_zero]
      change (-1 : k) ^ (cross (Pi.single ⟨y, i⟩ 1) a' + gridDeg a0) *
          f (mergeV 0 (weight (gridWeight L m q) (Pi.single ⟨y, i⟩ 1)) + mergeV (headV v) (tailV v)) =
        (-1 : k) ^ gridDeg a0 * ((-1 : k) ^ cross (Pi.single ⟨y, i⟩ 1) a' *
          f (mergeV (headV v) (weight (gridWeight L m q) (Pi.single ⟨y, i⟩ 1) + tailV v)))
      rw [← mergeV_add, zero_add, pow_add]; ring
    · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (Pi.single ⟨y, i⟩ 1 + a') :=
        fun h => hb' (mergeExp_inj.mp h).2
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hb']
  · rw [if_neg hb0, mul_zero]
    have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (Pi.single ⟨y, i⟩ 1 + a') :=
      fun h => hb0 (mergeExp_inj.mp h).1
    simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]

private lemma θ_mul_R_tail (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) (b : GridIdx (L + 1) m → ℕ) (v : Fin (L + 1) → ZMod q)
    (y : Fin L) (i : Fin m) :
    (-1 : k) ^ (gridDeg a0 + gridDeg a') *
    (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f *
      TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 (Pi.single ⟨y, i⟩ 1)) (fun _ : Fin (L + 1) → ZMod q => (1 : k))).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
    (-1 : k) ^ gridDeg a0 *
    (if headExp b = a0 then
      (-1 : k) ^ gridDeg a' *
      (TotalAlg.single (gridWeight L m q) a' (fun u' => f (mergeV (headV v) u')) *
        TotalAlg.single (gridWeight L m q) (Pi.single ⟨y, i⟩ 1) (fun _ : Fin L → ZMod q => (1 : k))).toFinsupp (tailExp b) (tailV v)
    else 0) := by
  change _ * (TotalAlg.mulFun (gridWeight (L + 1) m q) _ _).toFinsupp _ _ =
    _ * if headExp b = a0 then _ * (TotalAlg.mulFun (gridWeight L m q) _ _).toFinsupp _ _ else 0
  rw [TotalAlg.mulFun_single, TotalAlg.mulFun_single, ← mergeExp_add, add_zero]
  by_cases hb0 : headExp b = a0
  · rw [if_pos hb0]
    by_cases hb' : tailExp b = a' + Pi.single ⟨y, i⟩ 1
    · rw [hb0, hb']
      simp only [TotalAlg.single, Finsupp.single_eq_same, vmonoMul, mul_one,
        cross_mergeExp, cross_zero_right, zero_add, gridDeg_zero, mul_zero, add_zero]
      rw [pow_add]; ring
    · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (a' + Pi.single ⟨y, i⟩ 1) :=
        fun h => hb' (mergeExp_inj.mp h).2
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hb']
  · rw [if_neg hb0, mul_zero]
    have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (a' + Pi.single ⟨y, i⟩ 1) :=
      fun h => hb0 (mergeExp_inj.mp h).1
    simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]

private lemma θAlg_comm_split (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) :
    let d0 := gridDeg a0
    let d' := gridDeg a'
    let x := TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f
    let θS := θAlg (L + 1) m q (Fin (L + 1) → ZMod q) k
    let θ1 := θAlg 1 m q (Fin 1 → ZMod q) k
    let θL := θAlg L m q (Fin L → ZMod q) k
    let cOp (N : ℕ) (n : ℕ) : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
        TotalAlg (gridWeight N m q) (Fin N → ZMod q) k :=
      { toFun := fun z => if Even n then θAlg N m q (Fin N → ZMod q) k * z - z * θAlg N m q (Fin N → ZMod q) k
                          else θAlg N m q (Fin N → ZMod q) k * z + z * θAlg N m q (Fin N → ZMod q) k
        map_add' := fun z₁ z₂ => by split_ifs <;> simp only [mul_add, add_mul] <;> abel
        map_smul' := fun c z => by
          dsimp only [RingHom.id_apply]
          split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add] }
    cOp (L + 1) (d0 + d') x =
      liftHead (cOp 1 d0) x + (-1 : k) ^ d0 • liftTail (cOp L d') x := by
  intro d0 d' x θS θ1 θL cOp
  have hθ_sum : θS =
      (∑ i : Fin m, TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (Pi.single ⟨0, i⟩ 1) 0) (fun _ => 1)) +
      (∑ y : Fin L, ∑ i : Fin m, TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 (Pi.single ⟨y, i⟩ 1)) (fun _ => 1)) := by
    dsimp [θS, θAlg]
    let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
      { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    trans (∑ p : Fin (L + 1) × Fin m, TotalAlg.single (gridWeight (L + 1) m q) (Pi.single ⟨p.1, p.2⟩ 1) (fun _ : Fin (L + 1) → ZMod q => (1 : k)))
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; congr 1
        funext r; cases r with | mk y j =>
        refine Fin.cases ?_ ?_ y
        · simp [mergeExp, Pi.single_apply]
        · intro z; simp [mergeExp, Pi.single_apply, Fin.succ_ne_zero]
      · apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro i _; congr 1
        funext r; cases r with | mk z j =>
        refine Fin.cases ?_ ?_ z
        · simp [mergeExp, Pi.single_apply, (Fin.succ_ne_zero y).symm]
        · intro w; simp [mergeExp, Pi.single_apply, Fin.succ_inj]
  have hθ1_sum : θ1 = ∑ i : Fin m, TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ => 1) := by
    dsimp [θ1, θAlg]
    let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
      { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    trans (∑ p : Fin 1 × Fin m, TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨p.1, p.2⟩ 1) (fun _ : Fin 1 → ZMod q => (1 : k)))
    · exact Fintype.sum_equiv e1 _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  have hθL_sum : θL = ∑ y : Fin L, ∑ i : Fin m, TotalAlg.single (gridWeight L m q) (Pi.single ⟨y, i⟩ 1) (fun _ => 1) := by
    dsimp [θL, θAlg]
    let eL : GridIdx L m ≃ Fin L × Fin m :=
      { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    trans (∑ p : Fin L × Fin m, TotalAlg.single (gridWeight L m q) (Pi.single ⟨p.1, p.2⟩ 1) (fun _ : Fin L → ZMod q => (1 : k)))
    · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
    · exact Fintype.sum_prod_type _
  have hc_even : ∀ {N : ℕ} (n : ℕ) (y z : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k),
      (if Even n then y - z else y + z) = y - (-1 : k) ^ n • z := by
    intro N n y z
    by_cases hn : Even n
    · rw [if_pos hn, hn.neg_one_pow, one_smul]
    · rw [if_neg hn, (Nat.not_even_iff_odd.mp hn).neg_one_pow, neg_one_smul, sub_neg_eq_add]
  have hsub_a : ∀ {N : ℕ} (u w : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k) c z,
      (u - w).toFinsupp c z = u.toFinsupp c z - w.toFinsupp c z := fun _ _ _ _ => rfl
  have hadd_a : ∀ {N : ℕ} (u w : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k) c z,
      (u + w).toFinsupp c z = u.toFinsupp c z + w.toFinsupp c z := fun _ _ _ _ => rfl
  have hsmul_a : ∀ {N : ℕ} (r : k) (u : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k) c z,
      (r • u).toFinsupp c z = r * u.toFinsupp c z := fun _ _ _ _ => rfl
  apply TotalAlg.ext; ext b v
  rw [← mergeExp_head_tail b, ← mergeV_head_tail v]
  change (cOp (L + 1) (d0 + d') x).toFinsupp (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) =
    (liftHead (cOp 1 d0) x).toFinsupp (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)) +
    (-1 : k) ^ d0 * (liftTail (cOp L d') x).toFinsupp (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v))
  dsimp [x, cOp]
  rw [hc_even, liftHead_toFinsupp_single, liftTail_toFinsupp_single]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hc_even, hc_even]
  change (θS * TotalAlg.single _ (mergeExp a0 a') f - (-1 : k) ^ (d0 + d') • (TotalAlg.single _ (mergeExp a0 a') f * θS)).toFinsupp _ _ =
    (if tailExp b = a' then
      (θ1 * TotalAlg.single _ a0 (fun u0 => f (mergeV u0 (tailV v))) -
        (-1 : k) ^ d0 • (TotalAlg.single _ a0 (fun u0 => f (mergeV u0 (tailV v))) * θ1)).toFinsupp (headExp b) (headV v) else 0) +
    (-1 : k) ^ d0 * (if headExp b = a0 then
      (θL * TotalAlg.single _ a' (fun u' => f (mergeV (headV v) u')) -
        (-1 : k) ^ d' • (TotalAlg.single _ a' (fun u' => f (mergeV (headV v) u')) * θL)).toFinsupp (tailExp b) (tailV v) else 0)
  rw [hθ_sum, hθ1_sum, hθL_sum, add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hsub_a, hadd_a, hsmul_a, hadd_a]
  simp only [TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply, mul_add, Finset.mul_sum]
  have hrearr : ∀ (A B C D : k), A + B - (C + D) = (A - C) + (B - D) := fun _ _ _ _ => by ring
  rw [hrearr]
  congr 1
  · dsimp only [d0, d']
    rw [← Finset.sum_sub_distrib]
    simp_rw [θ_mul_L_head a0 a' f b v, θ_mul_R_head a0 a' f b v]
    by_cases hba : tailExp b = a'
    · rw [if_pos hba, hsub_a, hsmul_a]
      simp only [hba, ↓reduceIte, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply,
        Finset.sum_sub_distrib, Finset.mul_sum]
    · simp [hba]
  · dsimp only [d0, d']
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, θ_mul_L_tail a0 a' f b v, θ_mul_R_tail a0 a' f b v,
      ← mul_sub, ← Finset.mul_sum]
    congr 1
    by_cases hb0 : headExp b = a0
    · rw [if_pos hb0, hsub_a, hsmul_a]
      simp only [hb0, ↓reduceIte, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply,
        Finset.sum_sub_distrib, Finset.mul_sum]
    · simp [hb0]

private noncomputable def δAlgLin (N m q : ℕ) (k : Type) [NeZero m] [NeZero q] [Field k] :
    TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
    TotalAlg (gridWeight N m q) (Fin N → ZMod q) k where
  toFun := δAlg N m q (Fin N → ZMod q) k
  map_add' := map_add _
  map_smul' c x := δAlg_smul c x

private lemma δAlg_split (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) :
    let d0 := gridDeg a0
    let x := TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f
    δAlg (L + 1) m q (Fin (L + 1) → ZMod q) k x =
      liftHead (δAlgLin 1 m q k) x + (-1 : k) ^ d0 • liftTail (δAlgLin L m q k) x := by
  intro d0 x
  apply TotalAlg.ext; ext b v
  rw [← mergeExp_head_tail b, ← mergeV_head_tail v]
  change (δAlg (L + 1) m q (Fin (L + 1) → ZMod q) k x).toFinsupp _ _ =
    (liftHead (δAlgLin 1 m q k) x).toFinsupp _ _ +
    (-1 : k) ^ d0 * (liftTail (δAlgLin L m q k) x).toFinsupp _ _
  dsimp [x]
  rw [liftHead_toFinsupp_single, liftTail_toFinsupp_single]
  dsimp [δAlgLin]
  rw [δAlg_single, δAlg_single, δAlg_single]
  dsimp [δSingle]
  let e1 : GridIdx 1 m ≃ Fin 1 × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eL : GridIdx L m ≃ Fin L × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eS : GridIdx (L + 1) m ≃ Fin (L + 1) × Fin m :=
    { toFun := fun r => (r.fst, r.snd), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hneg_app : ∀ {N : ℕ} (u : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k) c w,
      (-u).toFinsupp c w = -(u.toFinsupp c w) := fun _ _ _ => rfl
  rw [hneg_app, TotalAlg.toFinsupp_sum, Finsupp.finset_sum_apply, Finset.sum_apply]
  have hS : (∑ p : GridIdx (L + 1) m,
      (if Odd (mergeExp a0 a' p) then (-1 : k) ^ prefixDeg (mergeExp a0 a') p •
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a' - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f else 0).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v))) =
      (∑ i : Fin m, (if Odd (a0 ⟨0, i⟩) then (-1 : k) ^ prefixDeg a0 ⟨0, i⟩ •
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (a0 - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1) a') f else 0).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v))) +
      (∑ y : Fin L, ∑ i : Fin m, (if Odd (a' ⟨y, i⟩) then (-1 : k) ^ (d0 + prefixDeg a' ⟨y, i⟩) •
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 (a' - Pi.single ⟨y, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y, i⟩) 1)) f else 0).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v))) := by
    trans (∑ q₀ : Fin (L + 1) × Fin m,
      (if Odd (mergeExp a0 a' ⟨q₀.1, q₀.2⟩) then (-1 : k) ^ prefixDeg (mergeExp a0 a') ⟨q₀.1, q₀.2⟩ •
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a' - Pi.single ⟨q₀.1, q₀.2⟩ 1 + 2 • Pi.single (prevGrid ⟨q₀.1, q₀.2⟩) 1) f else 0).toFinsupp
        (mergeExp (headExp b) (tailExp b)) (mergeV (headV v) (tailV v)))
    · exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        have hme : mergeExp a0 a' ⟨0, i⟩ = a0 ⟨0, i⟩ := rfl
        have hexp : mergeExp a0 a' - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1 =
            mergeExp (a0 - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1) a' := by
          funext r; cases r with | mk y j =>
          refine Fin.cases ?_ ?_ y
          · simp [mergeExp, prevGrid, Pi.single_apply]
          · intro z; simp [mergeExp, prevGrid, Pi.single_apply, Fin.succ_ne_zero]
        rw [hme, prefixDeg_mergeExp_zero, hexp]
      · apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro i _
        have hme : mergeExp a0 a' ⟨y.succ, i⟩ = a' ⟨y, i⟩ := rfl
        have hexp : mergeExp a0 a' - Pi.single ⟨y.succ, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y.succ, i⟩) 1 =
            mergeExp a0 (a' - Pi.single ⟨y, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y, i⟩) 1) := by
          funext r; cases r with | mk z j =>
          refine Fin.cases ?_ ?_ z
          · simp [mergeExp, prevGrid, Pi.single_apply, (Fin.succ_ne_zero y).symm]
          · intro w; simp [mergeExp, prevGrid, Pi.single_apply, Fin.succ_inj]
        rw [hme, prefixDeg_mergeExp_succ, hexp]
  rw [hS, neg_add]
  have hsmul_a : ∀ {N : ℕ} (r : k) (u : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k) c z,
      (r • u).toFinsupp c z = r * u.toFinsupp c z := fun _ _ _ _ => rfl
  congr 1
  · by_cases hba : tailExp b = a'
    · rw [if_pos hba, hneg_app, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
      congr 1
      trans (∑ p : Fin 1 × Fin m,
        (if Odd (a0 ⟨p.1, p.2⟩) then (-1 : k) ^ prefixDeg a0 ⟨p.1, p.2⟩ •
          TotalAlg.single (gridWeight 1 m q) (a0 - Pi.single ⟨p.1, p.2⟩ 1 + 2 • Pi.single (prevGrid ⟨p.1, p.2⟩) 1)
            (fun u0 => f (mergeV u0 (tailV v))) else 0).toFinsupp (headExp b) (headV v))
      · rw [Fintype.sum_prod_type, Fin.sum_univ_one]
        apply Finset.sum_congr rfl; intro i _
        split_ifs
        · rw [hsmul_a, hsmul_a]
          by_cases hb0 : headExp b = a0 - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1
          · rw [hb0, hba]
            simp only [TotalAlg.single, Finsupp.single_eq_same]
          · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (a0 - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1) a' :=
              fun h => hb0 (mergeExp_inj.mp h).1
            simp only [TotalAlg.single, Finsupp.single_eq_of_ne hne,
              Finsupp.single_eq_of_ne hb0, Pi.zero_apply, mul_zero]
        · rfl
      · exact (Fintype.sum_equiv e1 _ _ (fun _ => rfl)).symm
    · rw [if_neg hba, neg_eq_zero]
      apply Finset.sum_eq_zero; intro i _
      split_ifs
      · rw [hsmul_a]
        have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp (a0 - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1) a' :=
          fun h => hba (mergeExp_inj.mp h).2
        simp only [TotalAlg.single, Finsupp.single_eq_of_ne hne, Pi.zero_apply, mul_zero]
      · rfl
  · by_cases hb0 : headExp b = a0
    · rw [if_pos hb0, hneg_app, mul_neg, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply, Finset.mul_sum]
      congr 1
      trans (∑ p : Fin L × Fin m,
        (-1 : k) ^ d0 * (if Odd (a' ⟨p.1, p.2⟩) then (-1 : k) ^ prefixDeg a' ⟨p.1, p.2⟩ •
          TotalAlg.single (gridWeight L m q) (a' - Pi.single ⟨p.1, p.2⟩ 1 + 2 • Pi.single (prevGrid ⟨p.1, p.2⟩) 1)
            (fun u' => f (mergeV (headV v) u')) else 0).toFinsupp (tailExp b) (tailV v))
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro i _
        split_ifs
        · rw [hsmul_a, hsmul_a]
          by_cases hb' : tailExp b = a' - Pi.single ⟨y, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y, i⟩) 1
          · rw [hb0, hb']
            simp only [TotalAlg.single, Finsupp.single_eq_same, pow_add, mul_assoc]
          · have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (a' - Pi.single ⟨y, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y, i⟩) 1) :=
              fun h => hb' (mergeExp_inj.mp h).2
            simp only [TotalAlg.single, Finsupp.single_eq_of_ne hne,
              Finsupp.single_eq_of_ne hb', Pi.zero_apply, mul_zero]
        · change (0 : k) = (-1 : k) ^ d0 * 0
          rw [mul_zero]
      · exact (Fintype.sum_equiv eL _ _ (fun _ => rfl)).symm
    · rw [if_neg hb0, mul_zero, neg_eq_zero]
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro i _
      split_ifs
      · rw [hsmul_a]
        have hne : mergeExp (headExp b) (tailExp b) ≠ mergeExp a0 (a' - Pi.single ⟨y, i⟩ 1 + 2 • Pi.single (prevGrid ⟨y, i⟩) 1) :=
          fun h => hb0 (mergeExp_inj.mp h).1
        simp only [TotalAlg.single, Finsupp.single_eq_of_ne hne, Pi.zero_apply, mul_zero]
      · rfl

lemma dAlgOdd_split (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ)
    (f : (Fin (L + 1) → ZMod q) → k) :
    dAlgOddLin (L + 1) m q k (gridDeg a0 + gridDeg a')
      (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
    liftHead (dAlgOddLin 1 m q k (gridDeg a0))
      (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
    (-1 : k) ^ gridDeg a0 • liftTail (dAlgOddLin L m q k (gridDeg a'))
      (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) := by
  have hc := θAlg_comm_split (k := k) a0 a' f
  have hδ := δAlg_split (k := k) a0 a' f
  let cOp (N : ℕ) (n : ℕ) : TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k :=
    { toFun := fun z => if Even n then θAlg N m q (Fin N → ZMod q) k * z - z * θAlg N m q (Fin N → ZMod q) k
                        else θAlg N m q (Fin N → ZMod q) k * z + z * θAlg N m q (Fin N → ZMod q) k
      map_add' := fun z₁ z₂ => by split_ifs <;> simp only [mul_add, add_mul] <;> abel
      map_smul' := fun c z => by
        dsimp only [RingHom.id_apply]
        split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add] }
  have hd_eq : ∀ (N : ℕ) (n : ℕ), dAlgOddLin N m q k n = cOp N n + δAlgLin N m q k := by
    intro N n; ext z
    change dAlgOdd N m q (Fin N → ZMod q) k n z = cOp N n z + δAlg N m q (Fin N → ZMod q) k z
    dsimp [dAlgOdd, gradedDiff, cOp]
    by_cases hn : Even n <;> simp [hn]
  rw [hd_eq (L + 1), hd_eq 1, hd_eq L, liftHead_add_map, liftTail_add_map, smul_add]
  change cOp (L + 1) (gridDeg a0 + gridDeg a') _ + δAlg (L + 1) m q _ k _ = _
  rw [hc, hδ]; abel

lemma dAlgTwo_split (a0 : GridIdx 1 1 → ℕ) (a' : GridIdx L 1 → ℕ)
    (f : (Fin (L + 1) → ZMod 2) → k) :
    dAlgTwoLin (L + 1) k (gridDeg a0 + gridDeg a')
      (TotalAlg.single (gridWeight (L + 1) 1 2) (mergeExp a0 a') f) =
    liftHead (dAlgTwoLin 1 k (gridDeg a0))
      (TotalAlg.single (gridWeight (L + 1) 1 2) (mergeExp a0 a') f) +
    (-1 : k) ^ gridDeg a0 • liftTail (dAlgTwoLin L k (gridDeg a'))
      (TotalAlg.single (gridWeight (L + 1) 1 2) (mergeExp a0 a') f) := by
  have hc := θAlg_comm_split (m := 1) (q := 2) (k := k) a0 a' f
  let cOp (N : ℕ) (n : ℕ) : TotalAlg (gridWeight N 1 2) (Fin N → ZMod 2) k →ₗ[k]
      TotalAlg (gridWeight N 1 2) (Fin N → ZMod 2) k :=
    { toFun := fun z => if Even n then θAlg N 1 2 (Fin N → ZMod 2) k * z - z * θAlg N 1 2 (Fin N → ZMod 2) k
                        else θAlg N 1 2 (Fin N → ZMod 2) k * z + z * θAlg N 1 2 (Fin N → ZMod 2) k
      map_add' := fun z₁ z₂ => by split_ifs <;> simp only [mul_add, add_mul] <;> abel
      map_smul' := fun c z => by
        dsimp only [RingHom.id_apply]
        split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add] }
  have hd_eq : ∀ (N : ℕ) (n : ℕ), dAlgTwoLin N k n = cOp N n := by
    intro N n; ext z
    change dAlgTwo N (Fin N → ZMod 2) k n z = cOp N n z
    dsimp [dAlgTwo, gradedDiff, cOp]
    simp only [AddMonoidHom.zero_apply, add_zero]
    by_cases hn : Even n <;> simp [hn]
  rw [hd_eq (L + 1), hd_eq 1, hd_eq L]
  exact hc

-- Degree-0 constant projection π₁ : TotalAlg_1 →ₗ[k] TotalAlg_1
noncomputable def pi1 (m q : ℕ) (k : Type) [NeZero m] [NeZero q] [Field k] :
    TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
    TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k where
  toFun x := TotalAlg.single (gridWeight 1 m q) 0 (fun _ => x.toFinsupp 0 0)
  map_add' x y := TotalAlg.ext (Finsupp.single_add 0 _ _)
  map_smul' c x := TotalAlg.single_smul (gridWeight 1 m q) 0 c (fun _ => x.toFinsupp 0 0)

-- Top-level helpers for exactWit_succ (avoids heartbeat timeouts)
private lemma liftHead_deg
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (d0 d1 : ℕ) (hφ : ∀ {y}, IsHomog d0 y → IsHomog d1 (φ y))
    (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (ha0 : gridDeg a0 = d0) :
    ∀ c ∈ (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp.support,
      gridDeg (headExp c) = d1 ∧ tailExp c = a' := by
  intro c hc
  have hne : (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  have hex : ∃ v : Fin (L + 1) → ZMod q,
      (liftHead φ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp c v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨v, hv⟩
  rw [← mergeExp_head_tail c, ← mergeV_head_tail v, liftHead_toFinsupp_single] at hv
  by_cases htc : tailExp c = a'
  · rw [if_pos htc] at hv
    have hmem : headExp c ∈ (φ (TotalAlg.single (gridWeight 1 m q) a0 (fun u0 => f (mergeV u0 (tailV v))))).toFinsupp.support := by
      rw [Finsupp.mem_support_iff]; intro h0; exact hv (congrFun h0 _)
    exact ⟨hφ (isHomog_single ha0 _) (headExp c) hmem, htc⟩
  · rw [if_neg htc] at hv; exact absurd rfl hv

private lemma liftTail_deg
    (ψ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (d' d'' : ℕ) (hψ : ∀ {y}, IsHomog d' y → IsHomog d'' (ψ y))
    (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (ha' : gridDeg a' = d') :
    ∀ c ∈ (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp.support,
      headExp c = a0 ∧ gridDeg (tailExp c) = d'' := by
  intro c hc
  have hne : (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  have hex : ∃ v : Fin (L + 1) → ZMod q,
      (liftTail ψ (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)).toFinsupp c v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨v, hv⟩
  rw [← mergeExp_head_tail c, ← mergeV_head_tail v, liftTail_toFinsupp_single] at hv
  by_cases hhc : headExp c = a0
  · rw [if_pos hhc] at hv
    have hmem : tailExp c ∈ (ψ (TotalAlg.single (gridWeight L m q) a' (fun u' => f (mergeV (headV v) u')))).toFinsupp.support := by
      rw [Finsupp.mem_support_iff]; intro h0; exact hv (congrFun h0 _)
    exact ⟨hhc, hψ (isHomog_single ha' _) (tailExp c) hmem⟩
  · rw [if_neg hhc] at hv; exact absurd rfl hv

private lemma pi1_homog {y : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k} :
    IsHomog 0 y → IsHomog 0 (pi1 m q k y) :=
  fun _ => isHomog_single gridDeg_zero _

private lemma liftHead_sub_map
    (φ₁ φ₂ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead (φ₁ - φ₂) y = liftHead φ₁ y - liftHead φ₂ y := by
  have := liftHead_add_map (φ₁ - φ₂) φ₂ y
  rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm

private lemma liftTail_sub_map
    (ψ₁ ψ₂ : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftTail (ψ₁ - ψ₂) y = liftTail ψ₁ y - liftTail ψ₂ y := by
  have := liftTail_add_map (ψ₁ - ψ₂) ψ₂ y
  rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm

private lemma liftHead_sub
    (φ : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (y₁ y₂ : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    liftHead φ (y₁ - y₂) = liftHead φ y₁ - liftHead φ y₂ := by
  have := liftHead_add φ (y₁ - y₂) y₂
  rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm

private noncomputable def hSuccSingle
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  let d0 := gridDeg (headExp a)
  let d' := gridDeg (tailExp a)
  if 0 < d0 then
    liftHead (h1 (d0 - 1)) (TotalAlg.single (gridWeight (L + 1) m q) a f)
  else if 0 < d' then
    liftHead (pi1 m q k) (liftTail (hL (d' - 1)) (TotalAlg.single (gridWeight (L + 1) m q) a f))
  else 0

private lemma hSuccSingle_zero
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) :
    hSuccSingle h1 hL a 0 = 0 := by
  dsimp [hSuccSingle]; split_ifs
  · rw [TotalAlg.single_zero, liftHead_zero]
  · rw [TotalAlg.single_zero, liftTail_zero, liftHead_zero]
  · rfl

private noncomputable def hSucc
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k :=
  x.toFinsupp.sum (hSuccSingle h1 hL)

private lemma hSucc_single
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (a : GridIdx (L + 1) m → ℕ) (f : (Fin (L + 1) → ZMod q) → k) :
    hSucc h1 hL (TotalAlg.single (gridWeight (L + 1) m q) a f) = hSuccSingle h1 hL a f :=
  Finsupp.sum_single_index (hSuccSingle_zero h1 hL a)

private lemma hSucc_zero
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k) :
    hSucc h1 hL 0 = 0 :=
  Finsupp.sum_zero_index

private lemma hSucc_add
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (x y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    hSucc h1 hL (x + y) = hSucc h1 hL x + hSucc h1 hL y := by
  apply Finsupp.sum_add_index
  · intro a _; exact hSuccSingle_zero h1 hL a
  · intro a _ f₁ f₂
    dsimp [hSuccSingle]
    have hadd_s : TotalAlg.single (gridWeight (L + 1) m q) a (f₁ + f₂) =
        TotalAlg.single (gridWeight (L + 1) m q) a f₁ + TotalAlg.single (gridWeight (L + 1) m q) a f₂ :=
      TotalAlg.ext (Finsupp.single_add a f₁ f₂)
    split_ifs
    · rw [hadd_s, liftHead_add]
    · rw [hadd_s, liftTail_add, liftHead_add]
    · exact (add_zero 0).symm

private lemma hSucc_smul
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (c : k) (x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k) :
    hSucc h1 hL (c • x) = c • hSucc h1 hL x := by
  induction x using TotalAlg.induction with
  | h0 => simp [hSucc_zero]
  | ha x y ih1 ih2 => rw [smul_add, hSucc_add, hSucc_add, smul_add, ih1, ih2]
  | hs a f =>
    rw [← TotalAlg.single_smul, hSucc_single, hSucc_single]
    dsimp [hSuccSingle]; split_ifs
    · rw [TotalAlg.single_smul, liftHead_smul]
    · rw [TotalAlg.single_smul, liftTail_smul, liftHead_smul]
    · simp

private lemma d_bideg_of_split
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (d0 d' : ℕ) (y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k)
    (hy : ∀ c ∈ y.toFinsupp.support, gridDeg (headExp c) = d0 ∧ gridDeg (tailExp c) = d') :
    d (L + 1) (d0 + d') y = liftHead (d 1 d0) y + (-1 : k) ^ d0 • liftTail (d L d') y := by
  have hgen : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → ((Fin (L + 1) → ZMod q) → k)),
      (∀ c ∈ s, gridDeg (headExp c) = d0 ∧ gridDeg (tailExp c) = d') →
      d (L + 1) (d0 + d') (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) =
        liftHead (d 1 d0) (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) +
        (-1 : k) ^ d0 • liftTail (d L d') (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => simp [liftHead_zero, liftTail_zero]
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, map_add, liftHead_add, liftTail_add, smul_add,
        ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))]
      have ⟨hc0, hc'⟩ := hs c (Finset.mem_insert_self c s)
      have h1 := hd_split (headExp c) (tailExp c) (F c)
      rw [mergeExp_head_tail, hc0, hc'] at h1
      rw [h1]; abel
  have hres := hgen y.toFinsupp.support y.toFinsupp hy
  rwa [← TotalAlg.eq_sum_support' (gridWeight (L + 1) m q) y] at hres

private lemma hSucc_bideg_pos
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (d0 d' : ℕ) (y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k)
    (hd0 : 0 < d0)
    (hy : ∀ c ∈ y.toFinsupp.support, gridDeg (headExp c) = d0 ∧ gridDeg (tailExp c) = d') :
    hSucc h1 hL y = liftHead (h1 (d0 - 1)) y := by
  have hgen : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → ((Fin (L + 1) → ZMod q) → k)),
      (∀ c ∈ s, gridDeg (headExp c) = d0 ∧ gridDeg (tailExp c) = d') →
      hSucc h1 hL (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) =
        liftHead (h1 (d0 - 1)) (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => simp [hSucc_zero, liftHead_zero]
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, hSucc_add, liftHead_add, ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)), hSucc_single]
      dsimp [hSuccSingle]
      have ⟨hc0, _⟩ := hs c (Finset.mem_insert_self c s)
      rw [hc0, if_pos hd0]
  have hres := hgen y.toFinsupp.support y.toFinsupp hy
  rwa [← TotalAlg.eq_sum_support' (gridWeight (L + 1) m q) y] at hres

private lemma hSucc_bideg_zero
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (d' : ℕ) (y : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k)
    (hd' : 0 < d')
    (hy : ∀ c ∈ y.toFinsupp.support, gridDeg (headExp c) = 0 ∧ gridDeg (tailExp c) = d') :
    hSucc h1 hL y = liftHead (pi1 m q k) (liftTail (hL (d' - 1)) y) := by
  have hgen : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → ((Fin (L + 1) → ZMod q) → k)),
      (∀ c ∈ s, gridDeg (headExp c) = 0 ∧ gridDeg (tailExp c) = d') →
      hSucc h1 hL (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c)) =
        liftHead (pi1 m q k) (liftTail (hL (d' - 1)) (∑ c ∈ s, TotalAlg.single (gridWeight (L + 1) m q) c (F c))) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => simp [hSucc_zero, liftTail_zero, liftHead_zero]
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, hSucc_add, liftTail_add, liftHead_add, ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)), hSucc_single]
      dsimp [hSuccSingle]
      have ⟨hc0, hc'⟩ := hs c (Finset.mem_insert_self c s)
      rw [hc0, hc', if_neg (lt_irrefl 0), if_pos hd']
  have hres := hgen y.toFinsupp.support y.toFinsupp hy
  rwa [← TotalAlg.eq_sum_support' (gridWeight (L + 1) m q) y] at hres

private lemma hSucc_homog
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (hh1 : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (h1 n y))
    (hhL : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (hL n y))
    (n : ℕ) {x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k}
    (hx : IsHomog (n + 1) x) : IsHomog n (hSucc h1 hL x) := by
  have hgen : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → ((Fin (L + 1) → ZMod q) → k)),
      (∀ a ∈ s, gridDeg a = n + 1) →
      IsHomog n (hSucc h1 hL (∑ a ∈ s, TotalAlg.single (gridWeight (L + 1) m q) a (F a))) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => simp [hSucc_zero, isHomog_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hSucc_add]
      refine isHomog_add ?_ (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      rw [hSucc_single]; dsimp [hSuccSingle]
      have ha_deg : gridDeg (headExp a) + gridDeg (tailExp a) = n + 1 := by
        rw [← gridDeg_mergeExp, mergeExp_head_tail]; exact hs a (Finset.mem_insert_self a s)
      split_ifs with h0 h'
      · intro c hc
        have hb := liftHead_deg (h1 (gridDeg (headExp a) - 1)) (gridDeg (headExp a)) (gridDeg (headExp a) - 1)
          (fun {y} hy => hh1 (gridDeg (headExp a) - 1) (by rwa [Nat.sub_add_cancel h0]))
          (headExp a) (tailExp a) (F a) rfl c (by rwa [mergeExp_head_tail])
        rw [← mergeExp_head_tail c, gridDeg_mergeExp, hb.1, hb.2]; omega
      · intro c hc
        have ha0 : gridDeg (headExp a) = 0 := Nat.eq_zero_of_not_pos h0
        set w := liftTail (hL (gridDeg (tailExp a) - 1))
          (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) (tailExp a)) (F a))
        have hc1 : c ∈ (liftHead (pi1 m q k) w).toFinsupp.support := by
          dsimp [w]; rwa [mergeExp_head_tail]
        have hsupp_tail : ∀ b ∈ w.toFinsupp.support,
            headExp b = headExp a ∧ gridDeg (tailExp b) = gridDeg (tailExp a) - 1 :=
          liftTail_deg (hL (gridDeg (tailExp a) - 1)) (gridDeg (tailExp a)) (gridDeg (tailExp a) - 1)
            (fun {y} hy => hhL (gridDeg (tailExp a) - 1) (by rwa [Nat.sub_add_cancel h']))
            (headExp a) (tailExp a) (F a) rfl
        have hsumH : ∀ (t : Finset (GridIdx (L + 1) m → ℕ)) (G : (GridIdx (L + 1) m → ℕ) → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
            liftHead (pi1 m q k) (∑ b ∈ t, G b) = ∑ b ∈ t, liftHead (pi1 m q k) (G b) := by
          intro t G; induction t using Finset.induction with
          | empty => simp [liftHead_zero]
          | insert b t hb iht => rw [Finset.sum_insert hb, Finset.sum_insert hb, liftHead_add, iht]
        rw [TotalAlg.eq_sum_support' _ w, hsumH, TotalAlg.toFinsupp_sum] at hc1
        rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hc1) with ⟨b, hb, hcb⟩
        have hb_deg := hsupp_tail b hb
        have hc_deg := liftHead_deg (pi1 m q k) 0 0 pi1_homog (headExp b) (tailExp b) (w.toFinsupp b)
          (by rw [hb_deg.1, ha0]) c (by rwa [mergeExp_head_tail])
        rw [← mergeExp_head_tail c, gridDeg_mergeExp, hc_deg.1, hc_deg.2, hb_deg.2]; omega
      · omega
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight (L + 1) m q) x] at hres

private lemma hSucc_exact_pos
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_homog : ∀ N n {x}, IsHomog n x → IsHomog (n + 1) (d N n x))
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (hh1 : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (h1 n y))
    (hex1 : ∀ n {y}, IsHomog (n + 1) y → d 1 n (h1 n y) + h1 (n + 1) (d 1 (n + 1) y) = y)
    (n : ℕ) (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (hdeg : gridDeg a0 + gridDeg a' = n + 1) (h0 : 0 < gridDeg a0) :
    d (L + 1) n (hSucc h1 hL (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)) +
      hSucc h1 hL (d (L + 1) (n + 1) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)) =
    TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f := by
  set d0 := gridDeg a0
  set d' := gridDeg a'
  set x0 := TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f
  have hn1 : d0 - 1 + d' = n := by omega
  rw [hSucc_single]
  dsimp [hSuccSingle]
  rw [headExp_mergeExp, tailExp_mergeExp, if_pos h0]
  have hLHS1 : d (L + 1) n (liftHead (h1 (d0 - 1)) x0) =
      liftHead ((d 1 (d0 - 1)).comp (h1 (d0 - 1))) x0 +
      (-1 : k) ^ (d0 - 1) • liftTail (d L d') (liftHead (h1 (d0 - 1)) x0) := by
    rw [← hn1, d_bideg_of_split d hd_split (d0 - 1) d' _ (fun c hc => by
      have h := liftHead_deg (h1 (d0 - 1)) d0 (d0 - 1)
        (fun {y} hy => hh1 (d0 - 1) (by rwa [Nat.sub_add_cancel h0])) a0 a' f rfl c hc
      exact ⟨h.1, by rw [h.2]⟩), liftHead_comp]
  have hRHS1 : hSucc h1 hL (d (L + 1) (n + 1) x0) =
      liftHead ((h1 d0).comp (d 1 d0)) x0 +
      (-1 : k) ^ d0 • liftHead (h1 (d0 - 1)) (liftTail (d L d') x0) := by
    rw [← hdeg, hd_split a0 a' f, hSucc_add, hSucc_smul]
    congr 1
    · rw [hSucc_bideg_pos h1 hL (d0 + 1) d' _ (Nat.succ_pos d0) (fun c hc => by
        have h := liftHead_deg (d 1 d0) d0 (d0 + 1) (hd_homog 1 d0) a0 a' f rfl c hc
        exact ⟨h.1, by rw [h.2]⟩), Nat.add_sub_cancel, ← liftHead_comp]
    · congr 1
      exact hSucc_bideg_pos h1 hL d0 (d' + 1) _ h0 (fun c hc => by
        have h := liftTail_deg (d L d') d' (d' + 1) (hd_homog L d') a0 a' f rfl c hc
        exact ⟨by rw [h.1], h.2⟩)
  rw [hLHS1, hRHS1, liftHead_liftTail_comm]
  have hcancel : (-1 : k) ^ (d0 - 1) • liftTail (d L d') (liftHead (h1 (d0 - 1)) x0) +
      (-1 : k) ^ d0 • liftTail (d L d') (liftHead (h1 (d0 - 1)) x0) = 0 := by
    rw [← add_smul]
    have hpow : (-1 : k) ^ (d0 - 1) + (-1 : k) ^ d0 = 0 := by
      have hd0' : d0 = (d0 - 1) + 1 := (Nat.sub_add_cancel h0).symm
      conv_lhs => rhs; rw [hd0', pow_succ]
      ring
    rw [hpow, zero_smul]
  have hsum_id : liftHead ((d 1 (d0 - 1)).comp (h1 (d0 - 1))) x0 +
      liftHead ((h1 d0).comp (d 1 d0)) x0 = x0 := by
    rw [← liftHead_add_map]
    trans liftHead LinearMap.id x0
    · apply liftHead_eq_of_eq_on_single; intro g
      have hsub : d0 - 1 + 1 = d0 := Nat.sub_add_cancel h0
      have hEx := hex1 (d0 - 1) (isHomog_single (by omega : gridDeg a0 = d0 - 1 + 1) g)
      simpa only [hsub, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using hEx
    · exact liftHead_id x0
  calc
    _ = (liftHead ((d 1 (d0 - 1)).comp (h1 (d0 - 1))) x0 + liftHead ((h1 d0).comp (d 1 d0)) x0) +
        ((-1 : k) ^ (d0 - 1) • liftTail (d L d') (liftHead (h1 (d0 - 1)) x0) +
         (-1 : k) ^ d0 • liftTail (d L d') (liftHead (h1 (d0 - 1)) x0)) := by abel
    _ = x0 + 0 := by rw [hsum_id, hcancel]
    _ = x0 := add_zero x0

private lemma hSucc_exact_zero
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_homog : ∀ N n {x}, IsHomog n x → IsHomog (n + 1) (d N n x))
    (hd_one : ∀ c : k, d 1 0 (TotalAlg.single (gridWeight 1 m q) 0 (fun _ => c)) = 0)
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (hhL : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (hL n y))
    (hdeg0_1 : ∀ {y}, IsHomog 0 y → h1 0 (d 1 0 y) = y - pi1 m q k y)
    (hexL : ∀ n {y}, IsHomog (n + 1) y → d L n (hL n y) + hL (n + 1) (d L (n + 1) y) = y)
    (n : ℕ) (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k)
    (hd0 : gridDeg a0 = 0) (hd' : gridDeg a' = n + 1) :
    d (L + 1) n (hSucc h1 hL (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)) +
      hSucc h1 hL (d (L + 1) (n + 1) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f)) =
    TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f := by
  set x0 := TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f
  rw [hSucc_single]; dsimp [hSuccSingle]
  rw [headExp_mergeExp, tailExp_mergeExp, hd0, hd', if_neg (lt_irrefl 0), if_pos (Nat.succ_pos n), Nat.add_sub_cancel]
  have hLHS2 : d (L + 1) n (liftHead (pi1 m q k) (liftTail (hL n) x0)) =
      liftHead (pi1 m q k) (liftTail ((d L n).comp (hL n)) x0) := by
    have hsupp : ∀ c ∈ (liftHead (pi1 m q k) (liftTail (hL n) x0)).toFinsupp.support,
        gridDeg (headExp c) = 0 ∧ gridDeg (tailExp c) = n := by
      intro c hc
      set w := liftTail (hL n) x0
      have hsumH : ∀ (t : Finset (GridIdx (L + 1) m → ℕ)) (G : (GridIdx (L + 1) m → ℕ) → TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k),
          liftHead (pi1 m q k) (∑ b ∈ t, G b) = ∑ b ∈ t, liftHead (pi1 m q k) (G b) := by
        intro t G; induction t using Finset.induction with
        | empty => simp [liftHead_zero]
        | insert b t hb iht => rw [Finset.sum_insert hb, Finset.sum_insert hb, liftHead_add, iht]
      change c ∈ (liftHead (pi1 m q k) w).toFinsupp.support at hc
      rw [TotalAlg.eq_sum_support' _ w, hsumH, TotalAlg.toFinsupp_sum] at hc
      rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hc) with ⟨b, hb, hcb⟩
      have hb_deg := liftTail_deg (hL n) (n + 1) n (hhL n) a0 a' f hd' b hb
      have hc_deg := liftHead_deg (pi1 m q k) 0 0 pi1_homog (headExp b) (tailExp b) (w.toFinsupp b)
        (by rw [hb_deg.1, hd0]) c (by rwa [mergeExp_head_tail])
      exact ⟨hc_deg.1, by rw [hc_deg.2, hb_deg.2]⟩
    have hdb := d_bideg_of_split d hd_split 0 n _ hsupp
    rw [zero_add] at hdb
    rw [hdb, pow_zero, one_smul, ← liftHead_comp]
    have hcomp0 : (d 1 0).comp (pi1 m q k) = 0 := by
      ext y; exact hd_one (y.toFinsupp 0 0)
    rw [hcomp0, liftHead_zero_map, zero_add, ← liftHead_liftTail_comm, ← liftTail_comp]
  have hRHS2 : hSucc h1 hL (d (L + 1) (n + 1) x0) =
      (x0 - liftHead (pi1 m q k) x0) +
      liftHead (pi1 m q k) (liftTail ((hL (n + 1)).comp (d L (n + 1))) x0) := by
    have hdeg_eq : gridDeg a0 + gridDeg a' = n + 1 := by omega
    conv_lhs => rw [← hdeg_eq, hd_split a0 a' f, hd0, hd', pow_zero, one_smul, hSucc_add]
    congr 1
    · rw [hSucc_bideg_pos h1 hL 1 (n + 1) _ one_pos (fun c hc => by
        have h := liftHead_deg (d 1 0) 0 1 (hd_homog 1 0) a0 a' f hd0 c hc
        exact ⟨h.1, by rw [h.2, hd']⟩), Nat.sub_self, ← liftHead_comp]
      have hsub_id : liftHead ((h1 0).comp (d 1 0)) x0 = liftHead (LinearMap.id - pi1 m q k) x0 := by
        apply liftHead_eq_of_eq_on_single; intro g
        exact hdeg0_1 (isHomog_single hd0 g)
      rw [hsub_id, liftHead_sub_map, liftHead_id]
    · rw [hSucc_bideg_zero h1 hL (n + 2) _ (Nat.succ_pos _) (fun c hc => by
        have h := liftTail_deg (d L (n + 1)) (n + 1) (n + 2) (hd_homog L (n + 1)) a0 a' f hd' c hc
        exact ⟨by rw [h.1, hd0], h.2⟩)]
      have h21 : n + 2 - 1 = n + 1 := rfl
      rw [h21, ← liftTail_comp]
  rw [hLHS2, hRHS2]
  have htail_id : liftTail ((d L n).comp (hL n)) x0 +
      liftTail ((hL (n + 1)).comp (d L (n + 1))) x0 = x0 := by
    rw [← liftTail_add_map]
    trans liftTail LinearMap.id x0
    · apply liftTail_eq_of_eq_on_single; intro g
      exact hexL n (isHomog_single hd' g)
    · exact liftTail_id x0
  calc
    liftHead (pi1 m q k) (liftTail ((d L n).comp (hL n)) x0) +
        (x0 - liftHead (pi1 m q k) x0 + liftHead (pi1 m q k) (liftTail ((hL (n + 1)).comp (d L (n + 1))) x0))
        = (x0 - liftHead (pi1 m q k) x0) +
          liftHead (pi1 m q k) (liftTail ((d L n).comp (hL n)) x0 + liftTail ((hL (n + 1)).comp (d L (n + 1))) x0) := by
          rw [liftHead_add]; abel
    _ = (x0 - liftHead (pi1 m q k) x0) + liftHead (pi1 m q k) x0 := by rw [htail_id]
    _ = x0 := sub_add_cancel _ _

private lemma hSucc_deg0
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_homog : ∀ N n {x}, IsHomog n x → IsHomog (n + 1) (d N n x))
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (hdeg0_1 : ∀ {y}, IsHomog 0 y → h1 0 (d 1 0 y) = y - pi1 m q k y)
    (hdeg0_L : ∀ {y}, IsHomog 0 y → hL 0 (d L 0 y) = y - TotalAlg.single (gridWeight L m q) 0 (fun _ => y.toFinsupp 0 0))
    {x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k} (hx : IsHomog 0 x) :
    hSucc h1 hL (d (L + 1) 0 x) = x - TotalAlg.single (gridWeight (L + 1) m q) 0 (fun _ => x.toFinsupp 0 0) := by
  have hx_eq : x = TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 0) (x.toFinsupp 0) := by
    rw [mergeExp_zero]
    apply TotalAlg.ext; ext a v
    by_cases ha : a = 0
    · subst ha; simp [TotalAlg.single]
    · simp only [TotalAlg.single, Finsupp.single_eq_of_ne ha]
      by_contra hne
      have hmem : a ∈ x.toFinsupp.support := by
        rw [Finsupp.mem_support_iff]; intro h0; exact hne (by rw [h0])
      have hdeg := hx a hmem
      apply ha; funext r; by_contra hr
      have hpos : 0 < a r := Nat.pos_of_ne_zero hr
      have hle := Finset.single_le_sum (f := fun s : GridIdx (L + 1) m => a s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      change a r ≤ gridDeg a at hle; omega
  conv_lhs => rw [hx_eq]
  have hdeg0 : gridDeg (0 : GridIdx 1 m → ℕ) + gridDeg (0 : GridIdx L m → ℕ) = 0 := by simp [gridDeg_zero]
  rw [← hdeg0, hd_split 0 0 (x.toFinsupp 0), gridDeg_zero, gridDeg_zero, pow_zero, one_smul, hSucc_add]
  set x0 := TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 0) (x.toFinsupp 0)
  have h1_eq : hSucc h1 hL (liftHead (d 1 0) x0) = x0 - liftHead (pi1 m q k) x0 := by
    rw [hSucc_bideg_pos h1 hL 1 0 _ one_pos (fun c hc => by
      have h := liftHead_deg (d 1 0) 0 1 (hd_homog 1 0) 0 0 (x.toFinsupp 0) gridDeg_zero c hc
      exact ⟨h.1, by rw [h.2, gridDeg_zero]⟩), Nat.sub_self, ← liftHead_comp]
    have hsub_id : liftHead ((h1 0).comp (d 1 0)) x0 = liftHead (LinearMap.id - pi1 m q k) x0 := by
      apply liftHead_eq_of_eq_on_single; intro g
      exact hdeg0_1 (isHomog_single gridDeg_zero g)
    rw [hsub_id, liftHead_sub_map, liftHead_id]
  have h2_eq : hSucc h1 hL (liftTail (d L 0) x0) =
      liftHead (pi1 m q k) x0 - TotalAlg.single (gridWeight (L + 1) m q) 0 (fun _ => x.toFinsupp 0 0) := by
    rw [hSucc_bideg_zero h1 hL 1 _ one_pos (fun c hc => by
      have h := liftTail_deg (d L 0) 0 1 (hd_homog L 0) 0 0 (x.toFinsupp 0) gridDeg_zero c hc
      exact ⟨by rw [h.1, gridDeg_zero], h.2⟩), Nat.sub_self, ← liftTail_comp]
    let piL : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
        TotalAlg (gridWeight L m q) (Fin L → ZMod q) k :=
      { toFun := fun z => TotalAlg.single (gridWeight L m q) 0 (fun _ => z.toFinsupp 0 0)
        map_add' := fun z₁ z₂ => TotalAlg.ext (Finsupp.single_add 0 _ _)
        map_smul' := fun c z => TotalAlg.single_smul (gridWeight L m q) 0 c (fun _ => z.toFinsupp 0 0) }
    have hsub_id : liftTail ((hL 0).comp (d L 0)) x0 = liftTail (LinearMap.id - piL) x0 := by
      apply liftTail_eq_of_eq_on_single; intro g
      exact hdeg0_L (isHomog_single gridDeg_zero g)
    rw [hsub_id, liftTail_sub_map, liftTail_id, liftHead_sub]
    congr 1
    apply TotalAlg.ext; ext b v
    rw [← mergeExp_head_tail b, ← mergeV_head_tail v]
    have hpiT : liftTail piL x0 =
        TotalAlg.single (gridWeight (L + 1) m q) (mergeExp 0 0) (fun u => x.toFinsupp 0 (mergeV (headV u) 0)) := by
      apply TotalAlg.ext; ext c u
      rw [← mergeExp_head_tail c, ← mergeV_head_tail u, liftTail_toFinsupp_single]
      by_cases hc0 : headExp c = 0
      · rw [if_pos hc0]
        by_cases hc' : tailExp c = 0
        · rw [hc0, hc']; simp [piL, TotalAlg.single, headV_mergeV]
        · have hne : mergeExp (headExp c) (tailExp c) ≠ mergeExp 0 0 := fun h => hc' (mergeExp_inj.mp h).2
          simp [piL, TotalAlg.single, Finsupp.single_eq_of_ne hc', Finsupp.single_eq_of_ne hne]
      · rw [if_neg hc0]
        have hne : mergeExp (headExp c) (tailExp c) ≠ mergeExp 0 0 := fun h => hc0 (mergeExp_inj.mp h).1
        simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
    rw [hpiT, liftHead_toFinsupp_single]
    by_cases hb' : tailExp b = 0
    · rw [if_pos hb']
      by_cases hb0 : headExp b = 0
      · rw [hb0, hb', mergeExp_zero]
        simp [pi1, TotalAlg.single, headV_mergeV, mergeV_zero]
      · have hne : mergeExp (headExp b) (tailExp b) ≠ 0 := by
          rw [← mergeExp_zero]; intro h; exact hb0 (mergeExp_inj.mp h).1
        simp [pi1, TotalAlg.single, Finsupp.single_eq_of_ne hb0, Finsupp.single_eq_of_ne hne]
    · rw [if_neg hb']
      have hne : mergeExp (headExp b) (tailExp b) ≠ 0 := by
        rw [← mergeExp_zero]; intro h; exact hb' (mergeExp_inj.mp h).2
      simp [TotalAlg.single, Finsupp.single_eq_of_ne hne]
  rw [h1_eq, h2_eq, sub_add_sub_cancel]
  exact congrArg (· - _) hx_eq.symm

private lemma hSucc_exact
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_homog : ∀ N n {x}, IsHomog n x → IsHomog (n + 1) (d N n x))
    (hd_one : ∀ c : k, d 1 0 (TotalAlg.single (gridWeight 1 m q) 0 (fun _ => c)) = 0)
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (h1 : ℕ → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k)
    (hL : ℕ → TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k)
    (hh1 : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (h1 n y))
    (hhL : ∀ n {y}, IsHomog (n + 1) y → IsHomog n (hL n y))
    (hex1 : ∀ n {y}, IsHomog (n + 1) y → d 1 n (h1 n y) + h1 (n + 1) (d 1 (n + 1) y) = y)
    (hdeg0_1 : ∀ {y}, IsHomog 0 y → h1 0 (d 1 0 y) = y - pi1 m q k y)
    (hexL : ∀ n {y}, IsHomog (n + 1) y → d L n (hL n y) + hL (n + 1) (d L (n + 1) y) = y)
    (n : ℕ) {x : TotalAlg (gridWeight (L + 1) m q) (Fin (L + 1) → ZMod q) k}
    (hx : IsHomog (n + 1) x) :
    d (L + 1) n (hSucc h1 hL x) + hSucc h1 hL (d (L + 1) (n + 1) x) = x := by
  have hgen : ∀ (s : Finset (GridIdx (L + 1) m → ℕ)) (F : (GridIdx (L + 1) m → ℕ) → ((Fin (L + 1) → ZMod q) → k)),
      (∀ a ∈ s, gridDeg a = n + 1) →
      d (L + 1) n (hSucc h1 hL (∑ a ∈ s, TotalAlg.single (gridWeight (L + 1) m q) a (F a))) +
        hSucc h1 hL (d (L + 1) (n + 1) (∑ a ∈ s, TotalAlg.single (gridWeight (L + 1) m q) a (F a))) =
      ∑ a ∈ s, TotalAlg.single (gridWeight (L + 1) m q) a (F a) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => simp [hSucc_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hSucc_add, map_add, map_add, hSucc_add]
      have ha_deg : gridDeg (headExp a) + gridDeg (tailExp a) = n + 1 := by
        rw [← gridDeg_mergeExp, mergeExp_head_tail]; exact hs a (Finset.mem_insert_self a s)
      have h1_term : d (L + 1) n (hSucc h1 hL (TotalAlg.single (gridWeight (L + 1) m q) a (F a))) +
          hSucc h1 hL (d (L + 1) (n + 1) (TotalAlg.single (gridWeight (L + 1) m q) a (F a))) =
          TotalAlg.single (gridWeight (L + 1) m q) a (F a) := by
        have ha_eq : TotalAlg.single (gridWeight (L + 1) m q) a (F a) =
            TotalAlg.single (gridWeight (L + 1) m q) (mergeExp (headExp a) (tailExp a)) (F a) := by
          rw [mergeExp_head_tail]
        rw [ha_eq]
        by_cases h0 : 0 < gridDeg (headExp a)
        · exact hSucc_exact_pos d hd_homog hd_split h1 hL hh1 hex1 n (headExp a) (tailExp a) (F a) ha_deg h0
        · exact hSucc_exact_zero d hd_homog hd_one hd_split h1 hL hhL hdeg0_1 hexL n (headExp a) (tailExp a) (F a)
            (Nat.eq_zero_of_not_pos h0) (by omega)
      have h2 := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      calc
        _ = (d (L + 1) n (hSucc h1 hL (TotalAlg.single (gridWeight (L + 1) m q) a (F a))) +
              hSucc h1 hL (d (L + 1) (n + 1) (TotalAlg.single (gridWeight (L + 1) m q) a (F a)))) +
            (d (L + 1) n (hSucc h1 hL (∑ b ∈ s, TotalAlg.single (gridWeight (L + 1) m q) b (F b))) +
              hSucc h1 hL (d (L + 1) (n + 1) (∑ b ∈ s, TotalAlg.single (gridWeight (L + 1) m q) b (F b)))) := by abel
        _ = _ := by rw [h1_term, h2]
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight (L + 1) m q) x] at hres

-- Inductive step: ExactWit 1 → ExactWit L → ExactWit (L + 1)
noncomputable def exactWit_succ
    (d : ∀ N, ℕ → TotalAlg (gridWeight N m q) (Fin N → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight N m q) (Fin N → ZMod q) k)
    (hd_homog : ∀ N n {x}, IsHomog n x → IsHomog (n + 1) (d N n x))
    (hd_one : ∀ c : k, d 1 0 (TotalAlg.single (gridWeight 1 m q) 0 (fun _ => c)) = 0)
    (hd_split : ∀ (a0 : GridIdx 1 m → ℕ) (a' : GridIdx L m → ℕ) (f : (Fin (L + 1) → ZMod q) → k),
      d (L + 1) (gridDeg a0 + gridDeg a') (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) =
        liftHead (d 1 (gridDeg a0)) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f) +
        (-1 : k) ^ gridDeg a0 • liftTail (d L (gridDeg a')) (TotalAlg.single (gridWeight (L + 1) m q) (mergeExp a0 a') f))
    (W1 : ExactWit 1 m q (Fin 1 → ZMod q) k (fun n => d 1 n))
    (WL : ExactWit L m q (Fin L → ZMod q) k (fun n => d L n))
    (hv1 : W1.v0 = 0) (hvL : WL.v0 = 0) :
    ExactWit (L + 1) m q (Fin (L + 1) → ZMod q) k (fun n => d (L + 1) n) :=
  let h1Lin (n : ℕ) : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k :=
    { toFun := W1.h n, map_add' := W1.h_add n, map_smul' := W1.h_smul n }
  let hLLin (n : ℕ) : TotalAlg (gridWeight L m q) (Fin L → ZMod q) k →ₗ[k]
      TotalAlg (gridWeight L m q) (Fin L → ZMod q) k :=
    { toFun := WL.h n, map_add' := WL.h_add n, map_smul' := WL.h_smul n }
  { h := fun _ => hSucc h1Lin hLLin
    h_zero_val := fun _ => hSucc_zero h1Lin hLLin
    h_add := fun _ => hSucc_add h1Lin hLLin
    h_smul := fun _ => hSucc_smul h1Lin hLLin
    h_homog := fun n _ hx => hSucc_homog h1Lin hLLin (fun n _ hy => W1.h_homog n hy) (fun n _ hy => WL.h_homog n hy) n hx
    h_exact := fun n _ hx => hSucc_exact d hd_homog hd_one hd_split h1Lin hLLin
      (fun n _ hy => W1.h_homog n hy) (fun n _ hy => WL.h_homog n hy)
      (fun n _ hy => W1.h_exact n hy)
      (fun hy => by have h := W1.h_deg0 hy; rw [hv1] at h; exact h)
      (fun n _ hy => WL.h_exact n hy) n hx
    v0 := 0
    h_deg0 := fun hx => hSucc_deg0 d hd_homog hd_split h1Lin hLLin
      (fun hy => by have h := W1.h_deg0 hy; rw [hv1] at h; exact h)
      (fun hy => by have h := WL.h_deg0 hy; rw [hvL] at h; exact h) hx }

lemma exactWit_two_all (k : Type) [Field k] [CharP k 2] (L : ℕ) :
    ∃ W : ExactWit L 1 2 (Fin L → ZMod 2) k (dAlgTwo L (Fin L → ZMod 2) k), W.v0 = 0 := by
  induction L with
  | zero =>
    refine ⟨exactWit_zero 1 2 k (dAlgTwo 0 (Fin 0 → ZMod 2) k) (fun n => by
      dsimp [dAlgTwo, gradedDiff]; split_ifs <;> simp), rfl⟩
  | succ L ih =>
    rcases ih with ⟨WL, hvL⟩
    refine ⟨exactWit_succ (m := 1) (q := 2) (k := k) (fun N => dAlgTwoLin N k)
      (fun N n {_} hx => dAlgTwo_isHomog n hx)
      (fun c => by
        dsimp [dAlgTwoLin, dAlgTwo, gradedDiff]
        simp only [AddMonoidHom.zero_apply, add_zero, Even.zero, decide_true, ↓reduceIte]
        have h1 : TotalAlg.single (gridWeight 1 1 2) 0 (fun _ : Fin 1 → ZMod 2 => c) =
            c • (1 : TotalAlg (gridWeight 1 1 2) (Fin 1 → ZMod 2) k) := by
          rw [show (fun _ : Fin 1 → ZMod 2 => c) = c • (fun _ : Fin 1 → ZMod 2 => (1 : k)) from by funext _; simp]
          exact TotalAlg.single_smul _ 0 c (fun _ => 1)
        rw [h1, TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, mul_one, one_mul, sub_self])
      (fun a0 a' f => dAlgTwo_split a0 a' f)
      (exactWit_two_one k) WL rfl hvL, rfl⟩

lemma exactWit_odd_all {m q : ℕ} [NeZero m] [NeZero q] (k : Type) [Field k]
    (W1 : ExactWit 1 m q (Fin 1 → ZMod q) k (dAlgOdd 1 m q (Fin 1 → ZMod q) k)) (hv1 : W1.v0 = 0)
    (L : ℕ) :
    ∃ W : ExactWit L m q (Fin L → ZMod q) k (dAlgOdd L m q (Fin L → ZMod q) k), W.v0 = 0 := by
  induction L with
  | zero =>
    refine ⟨exactWit_zero m q k (dAlgOdd 0 m q (Fin 0 → ZMod q) k) (fun n => by
      dsimp [dAlgOdd, gradedDiff]; split_ifs <;> simp), rfl⟩
  | succ L ih =>
    rcases ih with ⟨WL, hvL⟩
    refine ⟨exactWit_succ (m := m) (q := q) (k := k) (fun N => dAlgOddLin N m q k)
      (fun N n {_} hx => dAlgOdd_isHomog n hx)
      (fun c => by
        dsimp [dAlgOddLin, dAlgOdd, gradedDiff]
        have h1 : TotalAlg.single (gridWeight 1 m q) 0 (fun _ : Fin 1 → ZMod q => c) =
            c • (1 : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) := by
          rw [show (fun _ : Fin 1 → ZMod q => c) = c • (fun _ : Fin 1 → ZMod q => (1 : k)) from by funext _; simp]
          exact TotalAlg.single_smul _ 0 c (fun _ => 1)
        have hδ0 : δAlg 1 m q (Fin 1 → ZMod q) k (TotalAlg.single (gridWeight 1 m q) 0 (fun _ => c)) = 0 := by
          rw [δAlg_single]; dsimp [δSingle]
          have hno : ∀ r : GridIdx 1 m, ¬ Odd ((0 : GridIdx 1 m → ℕ) r) := fun _ => by simp
          simp only [hno, ↓reduceIte, Finset.sum_const_zero, neg_zero]
        rw [hδ0, add_zero, h1, TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, mul_one, one_mul, sub_self])
      (fun a0 a' f => dAlgOdd_split a0 a' f)
      W1 WL hv1 hvL, rfl⟩

end KunnethLift

end ExactWitSection

end AlgWrap

section DualityWrap
open CategoryTheory MonoidalCategory HomologicalComplex Limits Module Finset
open scoped BigOperators TensorProduct
section Duality

variable {k G : Type} [Field k] [Group G]

noncomputable def resolutionFromExact
    (X : ℕ → Rep k G) (d : ∀ n, X (n + 1) ⟶ X n)
    (dd : ∀ n, d (n + 1) ≫ d n = 0)
    (ε : X 0 ⟶ 𝟙_ (Rep k G)) (hε : d 0 ≫ ε = 0)
    (hproj : ∀ n, Projective (X n))
    (hexact : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (dd n)).Exact)
    (hexact₀ : (ShortComplex.mk (d 0) ε hε).Exact) (hsurj : Epi ε) :
    ProjectiveResolution (𝟙_ (Rep k G)) := by
  let K := ChainComplex.of X d dd
  have hk (n : ℕ) : K.d (n + 1) n = d n := ChainComplex.of_d _ _ _
  let ε' : K ⟶ (ChainComplex.single₀ (Rep k G)).obj (𝟙_ (Rep k G)) :=
    (K.toSingle₀Equiv _).symm ⟨ε, by simpa only [hk] using hε⟩
  refine { complex := K, projective := hproj, π := ε', quasiIso := ⟨?_⟩ }
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
    exact ⟨by simpa [ε', ChainComplex.toSingle₀Equiv, hk, shortComplexFunctor'] using hexact₀,
      by simpa [ε', ChainComplex.toSingle₀Equiv, shortComplexFunctor'] using hsurj⟩
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
      HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    change (ShortComplex.mk (K.d (n + 2) (n + 1)) (K.d (n + 1) n) _).Exact
    simpa only [hk] using hexact n

theorem range_dual_eq_ker_dual {V W U : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U] [Module k V] [Module k W] [Module k U]
    (f : V →ₗ[k] W) (g : W →ₗ[k] U) (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range g.dualMap = LinearMap.ker f.dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, h]

abbrev dualRep (A : Rep k G) : Rep k G := Rep.of A.ρ.dual

def dualRepHom {A B : Rep k G} (f : A ⟶ B) : dualRep B ⟶ dualRep A :=
  Rep.ofHom <| ⟨f.hom.toLinearMap.dualMap, fun g => by
    ext φ a
    change φ (B.ρ g⁻¹ (f.hom a)) = φ (f.hom (A.ρ g⁻¹ a))
    rw [Rep.hom_comm_apply]⟩

@[simp]
lemma dualRepHom_apply {A B : Rep k G} (f : A ⟶ B) (φ : dualRep B) (a : A) :
    (dualRepHom f).hom φ a = φ (f.hom a) := rfl

lemma dualRepHom_id (A : Rep k G) : dualRepHom (𝟙 A) = 𝟙 (dualRep A) := by
  ext φ a
  rfl

lemma dualRepHom_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    dualRepHom (f ≫ g) = dualRepHom g ≫ dualRepHom f := by
  ext φ a
  rfl

lemma dualRepHom_add {A B : Rep.{0} k G} (f g : A ⟶ B) :
    dualRepHom (f + g) = dualRepHom f + dualRepHom g := by
  ext φ a
  change φ ((f + g).hom a) = ((dualRepHom f).hom + (dualRepHom g).hom) φ a
  rw [Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply, map_add]
  rfl

lemma dualRepHom_zsmul {A B : Rep.{0} k G} (c : ℤ) (f : A ⟶ B) :
    dualRepHom (c • f) = c • dualRepHom f := by
  ext φ a
  change φ ((c • f).hom a) = (c • (dualRepHom f).hom) φ a
  rw [Rep.zsmul_hom]
  change φ (c • f.hom a) = c • φ (f.hom a)
  exact map_zsmul φ c (f.hom a)

lemma dualRepHom_zero {A B : Rep k G} :
    dualRepHom (0 : A ⟶ B) = 0 := by
  ext φ a
  change φ ((0 : A ⟶ B).hom a) = ((0 : dualRep B ⟶ dualRep A).hom φ) a
  simp [Rep.zero_hom]

lemma dualRepHom_eqToHom {A B : Rep k G} (h : A = B) :
    dualRepHom (eqToHom h) = eqToHom (congrArg dualRep h.symm) := by
  subst h
  simp [dualRepHom_id]

theorem rep_exact_of_range_eq_ker {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0)
    (hex : LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap) :
    (ShortComplex.mk f g h).Exact := by
  apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact hex

noncomputable def dualTensorRep (A B : Rep k G) [FiniteDimensional k A] [FiniteDimensional k B] :
    dualRep A ⊗ dualRep B ≅ dualRep (A ⊗ B) :=
  Rep.mkIso
    { toLinearEquiv := TensorProduct.dualDistribEquiv k A B
      isIntertwining' := fun g => by
        apply TensorProduct.ext'
        intro φ ψ
        apply TensorProduct.ext'
        intro a b
        change (TensorProduct.dualDistribEquiv k A B)
          ((A.ρ.dual g φ) ⊗ₜ[k] (B.ρ.dual g ψ)) (a ⊗ₜ[k] b) =
          (TensorProduct.dualDistribEquiv k A B) (φ ⊗ₜ[k] ψ)
            ((A.ρ.tprod B.ρ) g⁻¹ (a ⊗ₜ[k] b))
        simp [TensorProduct.dualDistribEquivOfBasis, Representation.dual,
          TensorProduct.dualDistrib_apply] }

lemma dualTensorRep_hom_apply {A B : Rep k G} [FiniteDimensional k A] [FiniteDimensional k B]
    (φ : dualRep A) (ψ : dualRep B) (a : A) (b : B) :
    (dualTensorRep A B).hom.hom (φ ⊗ₜ[k] ψ) (a ⊗ₜ[k] b) = φ a * ψ b := by
  change (TensorProduct.dualDistribEquiv k A B) (φ ⊗ₜ[k] ψ) (a ⊗ₜ[k] b) = φ a * ψ b
  simp [TensorProduct.dualDistribEquivOfBasis, TensorProduct.dualDistrib_apply]

lemma dualTensorRep_naturality {A₁ A₂ B₁ B₂ : Rep.{0} k G}
    [FiniteDimensional k A₁] [FiniteDimensional k A₂]
    [FiniteDimensional k B₁] [FiniteDimensional k B₂]
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    dualRepHom (f ⊗ₘ g) ≫ (dualTensorRep A₁ A₂).inv =
      (dualTensorRep B₁ B₂).inv ≫ (dualRepHom f ⊗ₘ dualRepHom g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro φ ψ
  apply TensorProduct.ext'
  intro a₁ a₂
  change (dualTensorRep A₁ A₂).hom.hom ((dualRepHom f).hom φ ⊗ₜ[k] (dualRepHom g).hom ψ) (a₁ ⊗ₜ[k] a₂) =
    (dualTensorRep B₁ B₂).hom.hom (φ ⊗ₜ[k] ψ) (f.hom a₁ ⊗ₜ[k] g.hom a₂)
  rw [dualTensorRep_hom_apply, dualTensorRep_hom_apply, dualRepHom_apply, dualRepHom_apply]

instance finiteDimensional_repTensor (A B : Rep.{0} k G)
    [FiniteDimensional k A] [FiniteDimensional k B] :
    FiniteDimensional k (A ⊗ B : Rep.{0} k G) :=
  inferInstanceAs (FiniteDimensional k (A ⊗[k] B))

lemma dualTensorRep_assoc (A B C : Rep.{0} k G)
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] :
    (dualTensorRep (A ⊗ B) C).inv ≫ ((dualTensorRep A B).inv ▷ dualRep C) ≫
      (α_ (dualRep A) (dualRep B) (dualRep C)).hom =
      dualRepHom (α_ A B C).inv ≫ (dualTensorRep A (B ⊗ C)).inv ≫
        (dualRep A ◁ (dualTensorRep B C).inv) := by
  have hhom :
      ((dualTensorRep A B).hom ▷ dualRep C) ≫ (dualTensorRep (A ⊗ B) C).hom ≫
        dualRepHom (α_ A B C).inv =
      (α_ (dualRep A) (dualRep B) (dualRep C)).hom ≫
        (dualRep A ◁ (dualTensorRep B C).hom) ≫ (dualTensorRep A (B ⊗ C)).hom := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    refine TensorProduct.ext_threefold fun φ ψ χ => ?_
    change ((dualTensorRep (A ⊗ B) C).hom.hom ((dualTensorRep A B).hom.hom (φ ⊗ₜ[k] ψ) ⊗ₜ[k] χ)).comp
        (α_ A B C).inv.hom.toLinearMap =
      (dualTensorRep A (B ⊗ C)).hom.hom (φ ⊗ₜ[k] (dualTensorRep B C).hom.hom (ψ ⊗ₜ[k] χ))
    apply TensorProduct.ext'
    intro a bc
    induction bc using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add]
      rw [hx, hy]
    | tmul b c =>
      change (dualTensorRep (A ⊗ B) C).hom.hom
          ((dualTensorRep A B).hom.hom (φ ⊗ₜ[k] ψ) ⊗ₜ[k] χ) ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        (dualTensorRep A (B ⊗ C)).hom.hom
          (φ ⊗ₜ[k] (dualTensorRep B C).hom.hom (ψ ⊗ₜ[k] χ)) (a ⊗ₜ[k] (b ⊗ₜ[k] c))
      rw [dualTensorRep_hom_apply, dualTensorRep_hom_apply, dualTensorRep_hom_apply,
        dualTensorRep_hom_apply, mul_assoc]
  calc
    (dualTensorRep (A ⊗ B) C).inv ≫ ((dualTensorRep A B).inv ▷ dualRep C) ≫
        (α_ (dualRep A) (dualRep B) (dualRep C)).hom
        = (dualTensorRep (A ⊗ B) C).inv ≫ ((dualTensorRep A B).inv ▷ dualRep C) ≫
          ((α_ (dualRep A) (dualRep B) (dualRep C)).hom ≫
            (dualRep A ◁ (dualTensorRep B C).hom) ≫ (dualTensorRep A (B ⊗ C)).hom) ≫
          (dualTensorRep A (B ⊗ C)).inv ≫ (dualRep A ◁ (dualTensorRep B C).inv) := by
          simp [Category.assoc, ← whiskerLeft_comp]
    _ = (dualTensorRep (A ⊗ B) C).inv ≫ ((dualTensorRep A B).inv ▷ dualRep C) ≫
          (((dualTensorRep A B).hom ▷ dualRep C) ≫ (dualTensorRep (A ⊗ B) C).hom ≫
            dualRepHom (α_ A B C).inv) ≫
          (dualTensorRep A (B ⊗ C)).inv ≫ (dualRep A ◁ (dualTensorRep B C).inv) := by
          rw [hhom]
    _ = _ := by
          simp [← comp_whiskerRight_assoc, Category.assoc]

noncomputable def dualUnitIso (k G : Type) [Field k] [Group G] :
    dualRep (𝟙_ (Rep k G)) ≅ 𝟙_ (Rep k G) :=
  Rep.mkIso
    { toFun := fun φ => φ (1 : k)
      invFun := fun c => c • (LinearMap.id : k →ₗ[k] k)
      map_add' := fun φ ψ => by simp
      map_smul' := fun r φ => by simp
      left_inv := fun φ => by
        ext x
        simp [← map_smul, smul_eq_mul]
      right_inv := fun c => by simp
      isIntertwining' := fun g => by
        ext φ
        change φ ((𝟙_ (Rep k G)).ρ g⁻¹ 1) = (𝟙_ (Rep k G)).ρ g (φ 1)
        simp }

lemma dualUnit_tensor (k G : Type) [Field k] [Group G] :
    dualRepHom (λ_ (𝟙_ (Rep.{0} k G))).hom ≫
      (dualTensorRep (𝟙_ (Rep.{0} k G)) (𝟙_ (Rep.{0} k G))).inv ≫
      ((dualUnitIso k G).hom ⊗ₘ (dualUnitIso k G).hom) =
      (dualUnitIso k G).hom ≫ (λ_ (𝟙_ (Rep.{0} k G))).inv := by
  have h : (dualTensorRep (𝟙_ (Rep.{0} k G)) (𝟙_ (Rep.{0} k G))).hom ≫
      dualRepHom (λ_ (𝟙_ (Rep.{0} k G))).inv ≫ (dualUnitIso k G).hom =
      ((dualUnitIso k G).hom ⊗ₘ (dualUnitIso k G).hom) ≫ (λ_ (𝟙_ (Rep.{0} k G))).hom := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro φ ψ
    change (dualTensorRep (𝟙_ (Rep.{0} k G)) (𝟙_ (Rep.{0} k G))).hom.hom (φ ⊗ₜ[k] ψ)
        ((1 : k) ⊗ₜ[k] (1 : k)) = (φ (1 : k)) * (ψ (1 : k))
    exact dualTensorRep_hom_apply φ ψ (1 : k) (1 : k)
  rw [Iso.eq_comp_inv]
  have h1 : dualRepHom (λ_ (𝟙_ (Rep.{0} k G))).hom ≫
      (dualTensorRep (𝟙_ (Rep.{0} k G)) (𝟙_ (Rep.{0} k G))).inv ≫
      ((dualUnitIso k G).hom ⊗ₘ (dualUnitIso k G).hom) ≫ (λ_ (𝟙_ (Rep.{0} k G))).hom =
      (dualUnitIso k G).hom := by
    rw [← h, ← Category.assoc (dualTensorRep _ _).inv, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc, ← dualRepHom_comp, Iso.inv_hom_id, dualRepHom_id, Category.id_comp]
  simpa only [Category.assoc] using h1

structure ExactProjDGA (k G : Type) [Field k] [Group G] where
  X : ℕ → Rep k G
  fd : ∀ n, FiniteDimensional k (X n)
  proj : ∀ n, Projective (dualRep (X n))
  C : ℕ
  dExp : ℕ
  bound : ∀ n, Module.finrank k (X n) ≤ C * (n + 1) ^ dExp
  d : ∀ n, X n ⟶ X (n + 1)
  dd : ∀ n, d n ≫ d (n + 1) = 0
  one : 𝟙_ (Rep k G) ⟶ X 0
  d_one : one ≫ d 0 = 0
  mul : ∀ i j, X i ⊗ X j ⟶ X (i + j)
  mul_assoc : ∀ i j l,
    (mul i j ▷ X l) ≫ mul (i + j) l ≫ eqToHom (congrArg X (add_assoc i j l)) =
      (α_ (X i) (X j) (X l)).hom ≫ (X i ◁ mul j l) ≫ mul i (j + l)
  one_mul : ∀ n,
    (one ▷ X n) ≫ mul 0 n ≫ eqToHom (congrArg X (zero_add n)) = (λ_ (X n)).hom
  mul_one : ∀ n,
    (X n ◁ one) ≫ mul n 0 ≫ eqToHom (congrArg X (add_zero n)) = (ρ_ (X n)).hom
  d_mul : ∀ i j,
    mul i j ≫ d (i + j) =
      (d i ▷ X j) ≫ mul (i + 1) j ≫ eqToHom (congrArg X (Nat.succ_add i j)) +
        (-1 : ℤ) ^ i • ((X i ◁ d j) ≫ mul i (j + 1))
  ker_one : LinearMap.ker one.hom.toLinearMap = ⊥
  exact_zero : LinearMap.range one.hom.toLinearMap = LinearMap.ker (d 0).hom.toLinearMap
  exact_succ : ∀ n, LinearMap.range (d n).hom.toLinearMap = LinearMap.ker (d (n + 1)).hom.toLinearMap

section DualBuild

variable (B : ExactProjDGA k G)

private abbrev dualObj (n : ℕ) : Rep.{0} k G := dualRep (B.X n)

private abbrev dualDiff (n : ℕ) : dualObj B (n + 1) ⟶ dualObj B n := dualRepHom (B.d n)

private lemma dualDiff_comp (n : ℕ) : dualDiff B (n + 1) ≫ dualDiff B n = 0 := by
  dsimp [dualDiff]; rw [← dualRepHom_comp, B.dd n, dualRepHom_zero]

private abbrev dualChain : ChainComplex (Rep.{0} k G) ℕ :=
  ChainComplex.of (dualObj B) (dualDiff B) (dualDiff_comp B)

private lemma dualChain_d (n : ℕ) : (dualChain B).d (n + 1) n = dualDiff B n :=
  ChainComplex.of_d _ _ _

private noncomputable def dualAug : dualObj B 0 ⟶ 𝟙_ (Rep.{0} k G) :=
  dualRepHom B.one ≫ (dualUnitIso k G).hom

private lemma dualDiff_aug : dualDiff B 0 ≫ dualAug B = 0 := by
  dsimp [dualDiff, dualAug]
  rw [← Category.assoc, ← dualRepHom_comp, B.d_one, dualRepHom_zero, zero_comp]

private noncomputable def dualRes : ProjectiveResolution (𝟙_ (Rep.{0} k G)) := by
  have hexact_P (n : ℕ) :
      (ShortComplex.mk (dualDiff B (n + 1)) (dualDiff B n) (dualDiff_comp B n)).Exact := by
    apply rep_exact_of_range_eq_ker
    exact range_dual_eq_ker_dual (B.d n).hom.toLinearMap (B.d (n + 1)).hom.toLinearMap (B.exact_succ n)
  have hexact₀_P : (ShortComplex.mk (dualDiff B 0) (dualAug B) (dualDiff_aug B)).Exact := by
    apply rep_exact_of_range_eq_ker
    have h1 := range_dual_eq_ker_dual B.one.hom.toLinearMap (B.d 0).hom.toLinearMap B.exact_zero
    have heq : LinearMap.ker (dualAug B).hom.toLinearMap =
        LinearMap.ker (dualRepHom B.one).hom.toLinearMap := by
      ext φ
      simp only [LinearMap.mem_ker, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply, dualAug]
      constructor
      · intro h
        have h' := congrArg (fun f : dualRep (𝟙_ (Rep k G)) ⟶ dualRep (𝟙_ (Rep k G)) =>
            f.hom ((dualRepHom B.one).hom φ)) (dualUnitIso k G).hom_inv_id
        have h2 : (dualUnitIso k G).inv.hom ((dualUnitIso k G).hom.hom ((dualRepHom B.one).hom φ)) =
            (dualRepHom B.one).hom φ := by simpa using h'
        have h3 : (dualUnitIso k G).hom.hom ((dualRepHom B.one).hom φ) = 0 := h
        change (dualRepHom B.one).hom φ = 0
        rw [← h2, h3, map_zero]
      · intro h; simp [h]
    rw [heq]; exact h1
  have hsurj_P : Epi (dualAug B) := by
    rw [Rep.epi_iff_surjective]
    have hinj : Function.Injective B.one.hom.toLinearMap := LinearMap.ker_eq_bot.mp B.ker_one
    have hdual_surj : Function.Surjective B.one.hom.toLinearMap.dualMap :=
      LinearMap.dualMap_surjective_iff.mpr hinj
    have hiso_surj : Function.Surjective (dualUnitIso k G).hom.hom.toLinearMap := by
      intro c
      refine ⟨(dualUnitIso k G).inv.hom c, ?_⟩
      exact congrArg (fun f : 𝟙_ (Rep k G) ⟶ 𝟙_ (Rep k G) => f.hom c) (dualUnitIso k G).inv_hom_id
    exact hiso_surj.comp hdual_surj
  exact resolutionFromExact (dualObj B) (dualDiff B) (dualDiff_comp B) (dualAug B)
    (dualDiff_aug B) B.proj hexact_P hexact₀_P hsurj_P

private noncomputable def dualDiagComp (i j : ℕ) :
    dualObj B (i + j) ⟶ dualObj B i ⊗ dualObj B j :=
  haveI := B.fd
  dualRepHom (B.mul i j) ≫ (dualTensorRep (B.X i) (B.X j)).inv

private noncomputable def dualDiagIJ (i j n : ℕ) (h : i + j = n) :
    (dualChain B).X n ⟶ (dualChain B ⊗ dualChain B).X n :=
  eqToHom (congrArg (dualObj B) h.symm) ≫ dualDiagComp B i j ≫
    ιTensorObj (dualChain B) (dualChain B) i j n h

private noncomputable def dualDiagTerm (n i : ℕ) :
    (dualChain B).X n ⟶ (dualChain B ⊗ dualChain B).X n :=
  if h : i ≤ n then dualDiagIJ B i (n - i) n (Nat.add_sub_of_le h) else 0

private noncomputable def dualDiagF (n : ℕ) :
    (dualChain B).X n ⟶ (dualChain B ⊗ dualChain B).X n :=
  ∑ i ∈ Finset.range (n + 1), dualDiagTerm B n i

private lemma dualDiagTerm_le {n i : ℕ} (h : i ≤ n) :
    dualDiagTerm B n i = dualDiagIJ B i (n - i) n (Nat.add_sub_of_le h) := dif_pos h

private lemma dualDiagIJ_d₁ (i j m : ℕ) (h : i + 1 + j = m + 1) :
    dualDiagIJ B (i + 1) j (m + 1) h ≫
      mapBifunctor.D₁ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m =
      eqToHom (congrArg (dualObj B) h.symm) ≫ dualDiagComp B (i + 1) j ≫
        (dualDiff B i ▷ dualObj B j) ≫
        ιTensorObj (dualChain B) (dualChain B) i j m (by omega) := by
  dsimp [dualDiagIJ]
  simp only [Category.assoc]
  congr 2
  have hrel : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
  rw [mapBifunctor.ι_D₁, mapBifunctor.d₁_eq _ _ _ _ hrel j m (by change i + j = m; omega)]
  simp [ChainComplex.of_d]

private lemma dualDiagIJ_d₂ (i j m : ℕ) (h : i + (j + 1) = m + 1) :
    dualDiagIJ B i (j + 1) (m + 1) h ≫
      mapBifunctor.D₂ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m =
      (-1 : ℤ) ^ i • (eqToHom (congrArg (dualObj B) h.symm) ≫ dualDiagComp B i (j + 1) ≫
        (dualObj B i ◁ dualDiff B j) ≫
        ιTensorObj (dualChain B) (dualChain B) i j m (by omega)) := by
  dsimp [dualDiagIJ]
  simp only [Category.assoc, Preadditive.zsmul_comp]
  have hrel : (ComplexShape.down ℕ).Rel (j + 1) j := rfl
  rw [mapBifunctor.ι_D₂, mapBifunctor.d₂_eq _ _ _ _ i hrel m (by change i + j = m; omega)]
  simp [ChainComplex.of_d, Units.smul_def]

private lemma dualDiff_diagIJ (i j m : ℕ) (h : i + j = m) :
    dualDiff B m ≫ dualDiagIJ B i j m h =
      eqToHom (congrArg (dualObj B) (by omega : i + 1 + j = m + 1).symm) ≫ dualDiagComp B (i + 1) j ≫
        (dualDiff B i ▷ dualObj B j) ≫ ιTensorObj (dualChain B) (dualChain B) i j m h +
      (-1 : ℤ) ^ i • (eqToHom (congrArg (dualObj B) (by omega : i + (j + 1) = m + 1).symm) ≫
        dualDiagComp B i (j + 1) ≫ (dualObj B i ◁ dualDiff B j) ≫
        ιTensorObj (dualChain B) (dualChain B) i j m h) := by
  haveI := B.fd
  subst h
  dsimp [dualDiagIJ, dualDiagComp, dualDiff]
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
  have h1 : dualRepHom (B.d (i + j)) ≫ dualRepHom (B.mul i j) =
      dualRepHom ((B.d i ▷ B.X j) ≫ B.mul (i + 1) j ≫ eqToHom (congrArg B.X (Nat.succ_add i j))) +
      (-1 : ℤ) ^ i • dualRepHom ((B.X i ◁ B.d j) ≫ B.mul i (j + 1)) := by
    rw [← dualRepHom_comp, B.d_mul i j, dualRepHom_add, dualRepHom_zsmul]
  rw [h1, Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.add_comp, Preadditive.zsmul_comp]
  congr 1
  · rw [dualRepHom_comp, dualRepHom_comp, dualRepHom_eqToHom]
    simp only [Category.assoc]
    congr 1
    have hnat : dualRepHom (B.d i ▷ B.X j) ≫ (dualTensorRep (B.X i) (B.X j)).inv =
        (dualTensorRep (B.X (i + 1)) (B.X j)).inv ≫ (dualDiff B i ▷ dualObj B j) := by
      have := dualTensorRep_naturality (B.d i) (𝟙 (B.X j))
      simp only [dualRepHom_id, ← tensorHom_id] at this
      exact this
    rw [← Category.assoc (dualRepHom (B.d i ▷ B.X j)), hnat, Category.assoc]
  · rw [dualRepHom_comp]
    simp only [Category.assoc]
    congr 1
    have hnat : dualRepHom (B.X i ◁ B.d j) ≫ (dualTensorRep (B.X i) (B.X j)).inv =
        (dualTensorRep (B.X i) (B.X (j + 1))).inv ≫ (dualObj B i ◁ dualDiff B j) := by
      have := dualTensorRep_naturality (𝟙 (B.X i)) (B.d j)
      simp only [dualRepHom_id, ← id_tensorHom] at this
      exact this
    rw [← Category.assoc (dualRepHom (B.X i ◁ B.d j)), hnat, Category.assoc]

private lemma dualDiag_comm (n m : ℕ) (hrel : (ComplexShape.down ℕ).Rel n m) :
    dualDiagF B n ≫ (dualChain B ⊗ dualChain B).d n m = (dualChain B).d n m ≫ dualDiagF B m := by
  change m + 1 = n at hrel
  subst n
  dsimp [dualDiagF]
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  have hLHS : ∑ i ∈ Finset.range (m + 2), dualDiagTerm B (m + 1) i ≫ (dualChain B ⊗ dualChain B).d (m + 1) m =
      (∑ i ∈ Finset.range (m + 2), dualDiagTerm B (m + 1) i ≫
        mapBifunctor.D₁ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m) +
      (∑ i ∈ Finset.range (m + 2), dualDiagTerm B (m + 1) i ≫
        mapBifunctor.D₂ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ ≫ (mapBifunctor (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).d (m + 1) m = _
    rw [mapBifunctor.d_eq, Preadditive.comp_add]
  rw [hLHS]
  let T1 (i : ℕ) : (dualChain B).X (m + 1) ⟶ (dualChain B ⊗ dualChain B).X m :=
    if h : i ≤ m then
      eqToHom (congrArg (dualObj B) (by omega : i + 1 + (m - i) = m + 1).symm) ≫
        dualDiagComp B (i + 1) (m - i) ≫ (dualDiff B i ▷ dualObj B (m - i)) ≫
        ιTensorObj (dualChain B) (dualChain B) i (m - i) m (Nat.add_sub_of_le h)
    else 0
  let T2 (i : ℕ) : (dualChain B).X (m + 1) ⟶ (dualChain B ⊗ dualChain B).X m :=
    if h : i ≤ m then
      (-1 : ℤ) ^ i • (
        eqToHom (congrArg (dualObj B) (by omega : i + (m - i + 1) = m + 1).symm) ≫
          dualDiagComp B i (m - i + 1) ≫ (dualObj B i ◁ dualDiff B (m - i)) ≫
          ιTensorObj (dualChain B) (dualChain B) i (m - i) m (Nat.add_sub_of_le h))
    else 0
  have hD1 : (∑ i ∈ Finset.range (m + 2), dualDiagTerm B (m + 1) i ≫
        mapBifunctor.D₁ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m) =
      ∑ i ∈ Finset.range (m + 1), T1 i := by
    rw [Finset.sum_range_succ']
    have hzero : dualDiagTerm B (m + 1) 0 ≫
        mapBifunctor.D₁ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m = 0 := by
      rw [dualDiagTerm_le B (Nat.zero_le _)]
      dsimp [dualDiagIJ]
      simp only [Category.assoc]
      rw [mapBifunctor.ι_D₁,
        mapBifunctor.d₁_eq_zero (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) 0 (m + 1) m
          (by intro h; change _ + 1 = 0 at h; omega),
        comp_zero, comp_zero]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [dualDiagTerm_le B (by omega : i + 1 ≤ m + 1)]
    have hΔeq : ∀ j₁ j₂ (_ : j₁ = j₂) (h1 : i + 1 + j₁ = m + 1) (h2 : i + 1 + j₂ = m + 1),
        dualDiagIJ B (i + 1) j₁ (m + 1) h1 = dualDiagIJ B (i + 1) j₂ (m + 1) h2 := by
      rintro _ _ rfl _ _; rfl
    rw [hΔeq (m + 1 - (i + 1)) (m - i) (by omega) _ (by omega)]
    change _ = if h : i ≤ m then _ else 0
    rw [dif_pos him]
    exact dualDiagIJ_d₁ B i (m - i) m (by omega)
  have hD2 : (∑ i ∈ Finset.range (m + 2), dualDiagTerm B (m + 1) i ≫
        mapBifunctor.D₂ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m) =
      ∑ i ∈ Finset.range (m + 1), T2 i := by
    rw [Finset.sum_range_succ]
    have hzero : dualDiagTerm B (m + 1) (m + 1) ≫
        mapBifunctor.D₂ (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (m + 1) m = 0 := by
      rw [dualDiagTerm_le B (le_refl _)]
      dsimp [dualDiagIJ]
      simp only [Category.assoc]
      rw [mapBifunctor.ι_D₂,
        mapBifunctor.d₂_eq_zero (dualChain B) (dualChain B) (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
          (m + 1) (m + 1 - (m + 1)) m (by intro h; change _ + 1 = m + 1 - (m + 1) at h; omega),
        comp_zero, comp_zero]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [dualDiagTerm_le B (by omega : i ≤ m + 1)]
    have hΔeq : ∀ j₁ j₂ (_ : j₁ = j₂) (h1 : i + j₁ = m + 1) (h2 : i + j₂ = m + 1),
        dualDiagIJ B i j₁ (m + 1) h1 = dualDiagIJ B i j₂ (m + 1) h2 := by
      rintro _ _ rfl _ _; rfl
    rw [hΔeq (m + 1 - i) (m - i + 1) (by omega) _ (by omega)]
    change _ = if h : i ≤ m then _ else 0
    rw [dif_pos him]
    exact dualDiagIJ_d₂ B i (m - i) m (by omega)
  rw [hD1, hD2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [dualDiagTerm_le B him, ChainComplex.of_d, dualDiff_diagIJ B i (m - i) m (Nat.add_sub_of_le him)]
  dsimp [T1, T2]
  rw [dif_pos him, dif_pos him]

private noncomputable def dualDiag : dualChain B ⟶ dualChain B ⊗ dualChain B where
  f := dualDiagF B
  comm' := dualDiag_comm B

private noncomputable def dualDiag3 (i j l n : ℕ) (h : i + j + l = n) :
    (dualChain B).X n ⟶ (dualChain B ⊗ (dualChain B ⊗ dualChain B)).X n :=
  haveI := B.fd
  eqToHom (congrArg (dualObj B) (by omega : i + (j + l) = n).symm) ≫
    dualRepHom ((B.X i ◁ B.mul j l) ≫ B.mul i (j + l)) ≫
    (dualTensorRep (B.X i) (B.X j ⊗ B.X l)).inv ≫
    (dualObj B i ◁ (dualTensorRep (B.X j) (B.X l)).inv) ≫
    (dualObj B i ◁ ιTensorObj (dualChain B) (dualChain B) j l (j + l) rfl) ≫
    ιTensorObj (dualChain B) (dualChain B ⊗ dualChain B) i (j + l) n (by omega)

private lemma dualDiag_rhs_term (n i m : ℕ) (him : i + m = n) (j l : ℕ) (hjl : j + l = m) :
    eqToHom (congrArg (dualObj B) him.symm) ≫ dualDiagComp B i m ≫
      (dualObj B i ◁ (eqToHom (congrArg (dualObj B) hjl.symm) ≫ dualDiagComp B j l ≫
        ιTensorObj (dualChain B) (dualChain B) j l m hjl)) ≫
      ιTensorObj (dualChain B) (dualChain B ⊗ dualChain B) i m n him =
      dualDiag3 B i j l n (by omega) := by
  haveI := B.fd
  subst him
  subst hjl
  dsimp [dualDiag3, dualDiagComp]
  simp only [eqToHom_refl, Category.id_comp, whiskerLeft_comp, Category.assoc]
  have hnat : (dualTensorRep (B.X i) (B.X (j + l))).inv ≫ (dualObj B i ◁ dualRepHom (B.mul j l)) =
      dualRepHom (B.X i ◁ B.mul j l) ≫ (dualTensorRep (B.X i) (B.X j ⊗ B.X l)).inv := by
    have h := dualTensorRep_naturality (𝟙 (B.X i)) (B.mul j l)
    simp only [dualRepHom_id, ← id_tensorHom] at h
    exact h.symm
  rw [← Category.assoc (dualTensorRep (B.X i) (B.X (j + l))).inv, hnat]
  simp only [Category.assoc]
  rw [← Category.assoc (dualRepHom (B.mul i (j + l))) (dualRepHom (B.X i ◁ B.mul j l)),
    ← dualRepHom_comp]

private lemma dualDiag_lhs_term (n s l : ℕ) (hsl : s + l = n) (i j : ℕ) (hij : i + j = s) :
    eqToHom (congrArg (dualObj B) hsl.symm) ≫ dualDiagComp B s l ≫
      ((eqToHom (congrArg (dualObj B) hij.symm) ≫ dualDiagComp B i j ≫
        ιTensorObj (dualChain B) (dualChain B) i j s hij) ▷ dualObj B l) ≫
      ιTensorObj (dualChain B ⊗ dualChain B) (dualChain B) s l n hsl ≫
      (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) (dualChain B) (dualChain B) (dualChain B)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n).hom =
      dualDiag3 B i j l n (by omega) := by
  haveI := B.fd
  subst hsl
  subst hij
  let K := dualChain B
  let P_obj := dualObj B
  dsimp [dualDiag3, dualDiagComp]
  simp only [eqToHom_refl, Category.id_comp, comp_whiskerRight, Category.assoc]
  have h12 := mapBifunctor₁₂.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    K K K (ComplexShape.down ℕ) (ComplexShape.down ℕ) i j l (i + j) (i + j + l) rfl rfl
  have h23 := mapBifunctor₂₃.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    K K K (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) i j l (j + l) (i + j + l) rfl (add_assoc i j l).symm
  have hι := ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (Rep k G)) K K K (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) i j l (i + j + l) rfl
  have hι' : (ιTensorObj K K i j (i + j) rfl ▷ P_obj l) ≫
      ιTensorObj (K ⊗ K) K (i + j) l (i + j + l) rfl ≫
      (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) K K K
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i + j + l)).hom =
      (α_ (P_obj i) (P_obj j) (P_obj l)).hom ≫
        (P_obj i ◁ ιTensorObj K K j l (j + l) rfl) ≫
        ιTensorObj K (K ⊗ K) i (j + l) (i + j + l) (add_assoc i j l).symm := by
    rw [← Category.assoc]
    calc
      _ = mapBifunctor₁₂.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
            K K K (ComplexShape.down ℕ) (ComplexShape.down ℕ) i j l (i + j + l) rfl ≫
          (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) K K K
            (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i + j + l)).hom := by
            rw [h12]; rfl
      _ = (α_ (P_obj i) (P_obj j) (P_obj l)).hom ≫
          mapBifunctor₂₃.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
            K K K (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) i j l (i + j + l) rfl := by
            rw [hι]; rfl
      _ = _ := by
            rw [h23]; rfl
  rw [hι']
  have hnat : (dualTensorRep (B.X (i + j)) (B.X l)).inv ≫ (dualRepHom (B.mul i j) ▷ P_obj l) =
      dualRepHom (B.mul i j ▷ B.X l) ≫ (dualTensorRep (B.X i ⊗ B.X j) (B.X l)).inv := by
    have h := dualTensorRep_naturality (B.mul i j) (𝟙 (B.X l))
    simp only [dualRepHom_id, ← tensorHom_id] at h
    exact h.symm
  rw [← Category.assoc (dualTensorRep (B.X (i + j)) (B.X l)).inv, hnat]
  simp only [Category.assoc]
  rw [← Category.assoc (dualRepHom (B.mul (i + j) l)) (dualRepHom (B.mul i j ▷ B.X l)),
    ← dualRepHom_comp]
  rw [reassoc_of% (dualTensorRep_assoc (B.X i) (B.X j) (B.X l))]
  rw [← Category.assoc (dualRepHom ((B.mul i j ▷ B.X l) ≫ B.mul (i + j) l)), ← dualRepHom_comp]
  have hmul := B.mul_assoc i j l
  have hmul' : (α_ (B.X i) (B.X j) (B.X l)).inv ≫ (B.mul i j ▷ B.X l) ≫ B.mul (i + j) l ≫
      eqToHom (congrArg B.X (add_assoc i j l)) = (B.X i ◁ B.mul j l) ≫ B.mul i (j + l) := by
    rw [hmul, Iso.inv_hom_id_assoc]
  have hmul'' : ((α_ (B.X i) (B.X j) (B.X l)).inv ≫ (B.mul i j ▷ B.X l) ≫ B.mul (i + j) l) =
      (B.X i ◁ B.mul j l) ≫ B.mul i (j + l) ≫ eqToHom (congrArg B.X (add_assoc i j l).symm) := by
    rw [← Category.assoc (B.X i ◁ B.mul j l), ← hmul', Category.assoc, Category.assoc,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hmul'', dualRepHom_comp, dualRepHom_comp, dualRepHom_eqToHom]
  simp only [Category.assoc]
  rw [← Category.assoc (dualRepHom (B.mul i (j + l))) (dualRepHom (B.X i ◁ B.mul j l)),
    ← dualRepHom_comp]

private lemma my_sum_whiskerRight {ι : Type*} [DecidableEq ι] {A₁ A₂ C : Rep.{0} k G}
    (s : Finset ι) (f : ι → (A₁ ⟶ A₂)) :
    (∑ i ∈ s, f i) ▷ C = ∑ i ∈ s, (f i ▷ C) := by
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.zero_whiskerRight]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.add_whiskerRight, ih]

private lemma my_whiskerLeft_sum {ι : Type*} [DecidableEq ι] {A B₁ B₂ : Rep.{0} k G}
    (s : Finset ι) (f : ι → (B₁ ⟶ B₂)) :
    A ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ◁ f i) := by
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.whiskerLeft_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.whiskerLeft_add, ih]

private lemma dualDiag_lhs_sum (n : ℕ) :
    dualDiagF B n ≫ (mapBifunctorMap (dualDiag B) (𝟙 (dualChain B)) (curriedTensor (Rep k G))
        (ComplexShape.down ℕ)).f n ≫
      (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) (dualChain B) (dualChain B) (dualChain B)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n).hom =
      ∑ s ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (s + 1),
        if h : s ≤ n ∧ i ≤ s then dualDiag3 B i (s - i) (n - s) n (by omega) else 0 := by
  let K := dualChain B
  let P_obj := dualObj B
  let Δ := dualDiag B
  dsimp [dualDiagF]
  simp only [Preadditive.sum_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro s hs_mem
  have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
  rw [dualDiagTerm_le B hs_le]
  have hstep : dualDiagIJ B s (n - s) n (Nat.add_sub_of_le hs_le) ≫
      (mapBifunctorMap Δ (𝟙 K) (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n =
      eqToHom (congrArg P_obj (Nat.add_sub_of_le hs_le).symm) ≫ dualDiagComp B s (n - s) ≫
        (dualDiagF B s ▷ P_obj (n - s)) ≫
        ιTensorObj (K ⊗ K) K s (n - s) n (Nat.add_sub_of_le hs_le) := by
    dsimp [dualDiagIJ]
    simp only [Category.assoc]
    rw [ι_mapBifunctorMap]
    simp only [curriedTensor_map_app, HomologicalComplex.id_f, Category.assoc]
    change _ ≫ _ ≫ _ ≫ ((K ⊗ K).X s ◁ 𝟙 (P_obj (n - s))) ≫ _ = _
    rw [whiskerLeft_id, Category.id_comp]
    rfl
  rw [← Category.assoc _ _ (mapBifunctorAssociatorX _ _ _ _ _ _ _ n).hom, hstep]
  simp only [Category.assoc]
  dsimp [dualDiagF]
  rw [my_sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i hi_mem
  have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  rw [dualDiagTerm_le B hi_le, dif_pos ⟨hs_le, hi_le⟩]
  dsimp [dualDiagIJ]
  exact dualDiag_lhs_term B n s (n - s) (Nat.add_sub_of_le hs_le) i (s - i) (Nat.add_sub_of_le hi_le)

private lemma dualDiag_rhs_sum (n : ℕ) :
    dualDiagF B n ≫ (mapBifunctorMap (𝟙 (dualChain B)) (dualDiag B) (curriedTensor (Rep k G))
        (ComplexShape.down ℕ)).f n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        if h : i ≤ n ∧ j ≤ n - i then dualDiag3 B i j (n - i - j) n (by omega) else 0 := by
  let K := dualChain B
  let P_obj := dualObj B
  let Δ := dualDiag B
  dsimp [dualDiagF]
  simp only [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi_mem
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  rw [dualDiagTerm_le B hi_le]
  have hstep : dualDiagIJ B i (n - i) n (Nat.add_sub_of_le hi_le) ≫
      (mapBifunctorMap (𝟙 K) Δ (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n =
      eqToHom (congrArg P_obj (Nat.add_sub_of_le hi_le).symm) ≫ dualDiagComp B i (n - i) ≫
        (P_obj i ◁ dualDiagF B (n - i)) ≫ ιTensorObj K (K ⊗ K) i (n - i) n (Nat.add_sub_of_le hi_le) := by
    dsimp [dualDiagIJ]
    simp only [Category.assoc]
    rw [ι_mapBifunctorMap]
    simp only [curriedTensor_map_app, HomologicalComplex.id_f, Category.assoc]
    change _ ≫ _ ≫ (𝟙 (P_obj i) ▷ P_obj (n - i)) ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]
    rfl
  rw [hstep]
  dsimp [dualDiagF]
  rw [my_whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j hj_mem
  have hj_le : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  rw [dualDiagTerm_le B hj_le, dif_pos ⟨hi_le, hj_le⟩]
  exact dualDiag_rhs_term B n i (n - i) (Nat.add_sub_of_le hi_le) j (n - i - j) (Nat.add_sub_of_le hj_le)

private lemma dualDiag_coassoc :
    dualDiag B ≫ dualDiag B ▷ dualChain B ≫ (α_ (dualChain B) (dualChain B) (dualChain B)).hom =
      dualDiag B ≫ dualChain B ◁ dualDiag B := by
  apply HomologicalComplex.hom_ext
  intro n
  change dualDiagF B n ≫ (mapBifunctorMap (dualDiag B) (𝟙 (dualChain B)) (curriedTensor (Rep k G))
        (ComplexShape.down ℕ)).f n ≫
      (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) (dualChain B) (dualChain B) (dualChain B)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n).hom =
    dualDiagF B n ≫ (mapBifunctorMap (𝟙 (dualChain B)) (dualDiag B) (curriedTensor (Rep k G))
        (ComplexShape.down ℕ)).f n
  rw [dualDiag_lhs_sum B n, dualDiag_rhs_sum B n]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
      simpa [h1] using eq_of_heq (Sigma.ext_iff.mp heq).2
    refine Sigma.ext (by omega) (heq_of_eq (by omega))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · ext <;> simp
  · rintro ⟨s, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hp1 : s ≤ n ∧ i ≤ s := by omega
    have hp2 : i ≤ n ∧ s - i ≤ n - i := by omega
    rw [dif_pos hp1, dif_pos hp2]
    have h3 : ∀ a b (_ : a = b) h1 h2,
        dualDiag3 B i (s - i) a n h1 = dualDiag3 B i (s - i) b n h2 := by
      rintro _ _ rfl _ _; rfl
    exact h3 (n - s) (n - i - (s - i)) (by omega) _ _

end DualBuild

theorem solution_of_exactProjDGA {k G : Type} [Field k] [Group G] (B : ExactProjDGA k G) :
    ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
      (Δ : P.complex ⟶ P.complex ⊗ P.complex),
      (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
        (∃ C d : ℕ, ∀ n : ℕ,
          Module.finrank k (P.complex.X n) ≤ C * (n + 1) ^ d) ∧
          Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
              Δ ≫ P.complex ◁ Δ ∧
            ∀ (_ : IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)),
              (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
                  MonoidalCategory.tensorHom (OMA.S_mo_448220_c2.augMap P)
                    (OMA.S_mo_448220_c2.augMap P) =
                OMA.S_mo_448220_c2.augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  haveI := B.fd
  refine ⟨dualRes B, dualDiag B, ?_, ?_, dualDiag_coassoc B, ?_⟩
  · intro n
    change FiniteDimensional k (Module.Dual k (B.X n))
    infer_instance
  · refine ⟨B.C, B.dExp, fun n => ?_⟩
    change Module.finrank k (Module.Dual k (B.X n)) ≤ B.C * (n + 1) ^ B.dExp
    rw [Subspace.dual_finrank_eq]
    exact B.bound n
  · intro hiso
    let K := dualChain B
    let Δ := dualDiag B
    let P := dualRes B
    haveI : IsIso (ιTensorObj K K 0 0 0 rfl) := hiso
    have hΔ0 : Δ.f 0 = dualDiagComp B 0 0 ≫ ιTensorObj K K 0 0 0 rfl := by
      change dualDiagF B 0 = _
      simp [dualDiagF, dualDiagTerm, dualDiagIJ, K]
    have haug : OMA.S_mo_448220_c2.augMap P = dualAug B := by
      dsimp [OMA.S_mo_448220_c2.augMap, P, dualRes, resolutionFromExact]
      rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      rfl
    change (Δ.f 0 ≫ inv (ιTensorObj K K 0 0 0 rfl)) ≫ (OMA.S_mo_448220_c2.augMap P ⊗ₘ OMA.S_mo_448220_c2.augMap P) =
      OMA.S_mo_448220_c2.augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv
    rw [hΔ0, haug, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
    dsimp [dualDiagComp, dualAug]
    rw [← tensorHom_comp_tensorHom, Category.assoc,
      ← Category.assoc (dualTensorRep (B.X 0) (B.X 0)).inv,
      ← dualTensorRep_naturality B.one B.one]
    simp only [Category.assoc]
    rw [← Category.assoc (dualRepHom (B.mul 0 0)) (dualRepHom (B.one ⊗ₘ B.one)),
      ← dualRepHom_comp]
    have hone_mul0 : (B.one ⊗ₘ B.one) ≫ B.mul 0 0 = (λ_ (𝟙_ (Rep k G))).hom ≫ B.one := by
      calc
        (B.one ⊗ₘ B.one) ≫ B.mul 0 0
            = (B.one ▷ 𝟙_ (Rep k G)) ≫ (B.X 0 ◁ B.one) ≫ B.mul 0 0 := by
              rw [MonoidalCategory.tensorHom_def, Category.assoc]
        _ = (B.one ▷ 𝟙_ (Rep k G)) ≫ (ρ_ (B.X 0)).hom := by
              have h := B.mul_one 0
              simp only [add_zero, eqToHom_refl, Category.comp_id] at h
              rw [h]
        _ = (ρ_ (𝟙_ (Rep k G))).hom ≫ B.one := by
              rw [← rightUnitor_naturality]
        _ = (λ_ (𝟙_ (Rep k G))).hom ≫ B.one := by
              rw [unitors_equal]
    rw [hone_mul0, dualRepHom_comp, Category.assoc, dualUnit_tensor, ← Category.assoc]
    rfl

end Duality
end DualityWrap

open CategoryTheory MonoidalCategory HomologicalComplex Limits Module Finset
open scoped BigOperators TensorProduct
-- ============================================================================
-- Section 5: Odd-p L=1 Exactness Bridge (KSpace <-> TotalAlg 1 m q)
-- ============================================================================

section OddOneBridge

variable {m q : ℕ} [NeZero m] [NeZero q] {k : Type} [Field k]

private def expToI (a : GridIdx 1 m → ℕ) : Fin m → Bool :=
  fun i => decide (Odd (a ⟨0, i⟩))

private noncomputable def expToC (a : GridIdx 1 m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => a ⟨0, i⟩ / 2

private def icToExp (I : Fin m → Bool) (c : Fin m →₀ ℕ) : GridIdx 1 m → ℕ :=
  fun r => 2 * c r.snd + if I r.snd then 1 else 0

private lemma icToExp_expToIC (a : GridIdx 1 m → ℕ) :
    icToExp (expToI a) (expToC a) = a := by
  funext r
  cases r with | mk x i =>
  rw [Fin.eq_zero x]
  dsimp [icToExp, expToI, expToC]
  change 2 * (a ⟨0, i⟩ / 2) + (if decide (Odd (a ⟨0, i⟩)) then 1 else 0) = a ⟨0, i⟩
  by_cases h : Odd (a ⟨0, i⟩)
  · simp only [h, decide_true, ↓reduceIte]
    rcases h with ⟨t, ht⟩; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Nat.not_odd_iff_even] at h
    rcases h with ⟨t, ht⟩; omega

private lemma expToI_icToExp (I : Fin m → Bool) (c : Fin m →₀ ℕ) :
    expToI (icToExp I c) = I := by
  funext i
  dsimp [expToI, icToExp]
  by_cases h : I i = true
  · have hodd : Odd (2 * c i + if I i = true then 1 else 0) := by
      rw [h, if_pos rfl]; exact ⟨c i, rfl⟩
    exact (@decide_eq_true _ _ hodd).trans h.symm
  · have hf : I i = false := Bool.eq_false_of_not_eq_true h
    have hnot : ¬ Odd (2 * c i + if I i = true then 1 else 0) := by
      rw [hf, if_neg Bool.false_ne_true, add_zero, Nat.not_odd_iff_even]
      exact even_two_mul (c i)
    exact (@decide_eq_false _ _ hnot).trans hf.symm

private lemma expToC_icToExp (I : Fin m → Bool) (c : Fin m →₀ ℕ) :
    expToC (icToExp I c) = c := by
  ext i
  change (2 * c i + if I i then 1 else 0) / 2 = c i
  cases I i <;> simp <;> omega

private lemma gridDeg_icToExp (I : Fin m → Bool) (c : Fin m →₀ ℕ) :
    gridDeg (icToExp I c) = 2 * c.degree + ExactOdd.extDeg I := by
  dsimp [gridDeg, icToExp, ExactOdd.extDeg]
  let e : GridIdx 1 m ≃ Fin m :=
    { toFun := GridIdx.snd, invFun := fun i => ⟨0, i⟩,
      left_inv := fun r => by cases r with | mk x i => rw [Fin.eq_zero x],
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e (fun r => 2 * c r.snd + if I r.snd = true then 1 else 0)
    (fun i => 2 * c i + if I i = true then 1 else 0) (fun _ => rfl),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finsupp.degree_apply]
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm

private lemma prefixDeg_icToExp_pow (I : Fin m → Bool) (c : Fin m →₀ ℕ) (i : Fin m) :
    (-1 : k) ^ prefixDeg (icToExp I c) ⟨0, i⟩ = (-1 : k) ^ ExactOdd.extPrefix I i := by
  have h : prefixDeg (icToExp I c) ⟨0, i⟩ =
      2 * (∑ j : Fin m, if j < i then c j else 0) + ExactOdd.extPrefix I i := by
    dsimp [prefixDeg, icToExp, ExactOdd.extPrefix]
    let e : GridIdx 1 m ≃ Fin m :=
      { toFun := GridIdx.snd, invFun := fun j => ⟨0, j⟩,
        left_inv := fun r => by cases r with | mk x j => rw [Fin.eq_zero x],
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e
      (fun r => if r < ⟨0, i⟩ then 2 * c r.snd + if I r.snd = true then 1 else 0 else 0)
      (fun j => if j < i then 2 * c j + if I j = true then 1 else 0 else 0)
      (fun r => by
        cases r with | mk x j =>
        rw [Fin.eq_zero x]
        have hlt : (⟨0, j⟩ : GridIdx 1 m) < ⟨0, i⟩ ↔ j < i := by
          rw [GridIdx.lt_iff]; simp
        simp only [e, hlt]; rfl)]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hji : j < i
    · cases I j <;> simp [hji]
    · simp [hji]
  rw [h, pow_add, neg_one_pow_two_mul, one_mul]

private noncomputable def funToR (f : (Fin 1 → ZMod q) → k) : ExactOdd.RAlg k q :=
  AddMonoidAlgebra.coeffEquiv.symm (Finsupp.equivFunOnFinite.symm fun u : ZMod q => f (fun _ => u))

private noncomputable def rToFun (r : ExactOdd.RAlg k q) : (Fin 1 → ZMod q) → k :=
  fun v => r.coeff (v 0)

private lemma funToR_coeff (f : (Fin 1 → ZMod q) → k) (u : ZMod q) :
    (funToR f).coeff u = f (fun _ => u) := by
  dsimp [funToR]
  change (AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.coeffEquiv.symm _)) u = _
  rw [Equiv.apply_symm_apply]; rfl

private lemma rToFun_funToR (f : (Fin 1 → ZMod q) → k) : rToFun (funToR f) = f := by
  funext v; dsimp [rToFun]; rw [funToR_coeff]
  congr 1; funext x; rw [Fin.eq_zero x]

private lemma funToR_rToFun (r : ExactOdd.RAlg k q) : funToR (rToFun r) = r := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (rToFun r)).coeff u = r.coeff u
  rw [funToR_coeff]; rfl

private lemma funToR_zero : funToR (0 : (Fin 1 → ZMod q) → k) = 0 := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR 0).coeff u = 0; rw [funToR_coeff]; rfl

private lemma funToR_add (f g : (Fin 1 → ZMod q) → k) :
    funToR (f + g) = funToR f + funToR g := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (f + g)).coeff u = (funToR f).coeff u + (funToR g).coeff u
  rw [funToR_coeff, funToR_coeff, funToR_coeff]; rfl

private lemma funToR_sub (f g : (Fin 1 → ZMod q) → k) :
    funToR (f - g) = funToR f - funToR g := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (f - g)).coeff u = (funToR f).coeff u - (funToR g).coeff u
  rw [funToR_coeff, funToR_coeff, funToR_coeff]; rfl

private lemma funToR_smul (c : k) (f : (Fin 1 → ZMod q) → k) :
    funToR (c • f) = c • funToR f := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (c • f)).coeff u = c * (funToR f).coeff u
  rw [funToR_coeff, funToR_coeff]; rfl

private lemma rToFun_zero : rToFun (0 : ExactOdd.RAlg k q) = 0 := by
  funext v; simp [rToFun]

private lemma rToFun_add (r₁ r₂ : ExactOdd.RAlg k q) :
    rToFun (r₁ + r₂) = rToFun r₁ + rToFun r₂ := by
  funext v; change (r₁ + r₂).coeff (v 0) = r₁.coeff (v 0) + r₂.coeff (v 0); simp

private lemma rToFun_smul (c : k) (r : ExactOdd.RAlg k q) :
    rToFun (c • r) = c • rToFun r := by
  funext v; change (c • r).coeff (v 0) = c * r.coeff (v 0); simp

private lemma funToR_shift_sub (i : Fin m) (f : (Fin 1 → ZMod q) → k) :
    funToR (fun v : Fin 1 → ZMod q => f (v + fun _ => (2 ^ i.val : ZMod q)) - f v) =
      (ExactOdd.rTi k i - 1) * funToR f := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (fun v : Fin 1 → ZMod q => f (v + fun _ => (2 ^ i.val : ZMod q)) - f v)).coeff u =
    ((ExactOdd.rTi k i - 1) * funToR f).coeff u
  rw [funToR_coeff, sub_mul, one_mul, ExactOdd.coeff_sub_eq, ExactOdd.rTi, ExactOdd.rT_pow,
    ExactOdd.rShift_mul_coeff, funToR_coeff, funToR_coeff]
  push_cast; rfl

private lemma funToR_shift_add (i : Fin m) (f : (Fin 1 → ZMod q) → k) :
    funToR (fun v : Fin 1 → ZMod q => f (v + fun _ => (2 ^ i.val : ZMod q)) + f v) =
      (ExactOdd.rTi k i + 1) * funToR f := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext u
  change (funToR (fun v : Fin 1 → ZMod q => f (v + fun _ => (2 ^ i.val : ZMod q)) + f v)).coeff u =
    ((ExactOdd.rTi k i + 1) * funToR f).coeff u
  rw [funToR_coeff, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ExactOdd.rTi, ExactOdd.rT_pow,
    ExactOdd.rShift_mul_coeff, funToR_coeff, funToR_coeff]
  push_cast; rfl

private noncomputable def alg1ToK (x : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    ExactOdd.KSpace k m q :=
  x.toFinsupp.sum fun a f => ExactOdd.kSingle (expToI a) (expToC a) (funToR f)

private noncomputable def kToAlg1 (y : ExactOdd.KSpace k m q) :
    TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k :=
  ∑ I : Fin m → Bool, (AddMonoidAlgebra.coeffEquiv (y I)).sum fun c r =>
    TotalAlg.single (gridWeight 1 m q) (icToExp I c) (rToFun r)

private lemma alg1ToK_zero :
    alg1ToK (m := m) (q := q) (k := k) 0 = 0 := by
  dsimp [alg1ToK]
  change (0 : (GridIdx 1 m → ℕ) →₀ ((Fin 1 → ZMod q) → k)).sum _ = 0
  exact Finsupp.sum_zero_index

private lemma alg1ToK_add (x y : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    alg1ToK (x + y) = alg1ToK x + alg1ToK y := by
  dsimp [alg1ToK]
  change (x.toFinsupp + y.toFinsupp).sum _ = _
  exact Finsupp.sum_add_index' (fun a => by rw [funToR_zero, ExactOdd.kSingle_zero])
    (fun a f g => by rw [funToR_add, ExactOdd.kSingle_add])

private lemma alg1ToK_sub (x y : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    alg1ToK (x - y) = alg1ToK x - alg1ToK y := by
  have := alg1ToK_add (x - y) y
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

private lemma alg1ToK_sum {α : Type} (s : Finset α)
    (F : α → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    alg1ToK (∑ a ∈ s, F a) = ∑ a ∈ s, alg1ToK (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [alg1ToK_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, alg1ToK_add, ih]

private lemma alg1ToK_single (a : GridIdx 1 m → ℕ) (f : (Fin 1 → ZMod q) → k) :
    alg1ToK (TotalAlg.single (gridWeight 1 m q) a f) =
      ExactOdd.kSingle (expToI a) (expToC a) (funToR f) := by
  dsimp [alg1ToK, TotalAlg.single]
  exact Finsupp.sum_single_index (by rw [funToR_zero, ExactOdd.kSingle_zero])

private lemma alg1ToK_smul (c : k) (x : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    alg1ToK (c • x) = ExactOdd.kSmul c (alg1ToK x) := by
  induction x using TotalAlg.induction with
  | h0 => rw [smul_zero, alg1ToK_zero, ExactOdd.kSmul_zero]
  | ha x y ih1 ih2 => rw [smul_add, alg1ToK_add, alg1ToK_add, ExactOdd.kSmul_add, ih1, ih2]
  | hs a f =>
    rw [← TotalAlg.single_smul, alg1ToK_single, alg1ToK_single, funToR_smul, ExactOdd.kSingle_smul]

private lemma kToAlg1_zero :
    kToAlg1 (m := m) (q := q) (k := k) 0 = 0 := by
  dsimp [kToAlg1]
  apply Finset.sum_eq_zero; intro I _
  change (AddMonoidAlgebra.coeffAddEquiv (0 : ExactOdd.PAlg k m q)).sum _ = 0
  rw [map_zero, Finsupp.sum_zero_index]

private lemma kToAlg1_add (x y : ExactOdd.KSpace k m q) :
    kToAlg1 (x + y) = kToAlg1 x + kToAlg1 y := by
  dsimp [kToAlg1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro I _
  change (AddMonoidAlgebra.coeffAddEquiv (x I + y I)).sum _ = _
  rw [map_add]
  exact Finsupp.sum_add_index' (fun c => by rw [rToFun_zero, TotalAlg.single_zero])
    (fun c r₁ r₂ => by rw [rToFun_add, TotalAlg.single_add])

private lemma kToAlg1_kSmul (c : k) (x : ExactOdd.KSpace k m q) :
    kToAlg1 (ExactOdd.kSmul c x) = c • kToAlg1 x := by
  dsimp [kToAlg1]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro I _
  have hce : AddMonoidAlgebra.coeffEquiv (ExactOdd.kSmul c x I) =
      (AddMonoidAlgebra.coeffEquiv (x I)).mapRange (fun r => c • r) (smul_zero c) := by
    refine Finsupp.ext fun d => ?_
    rw [Finsupp.mapRange_apply]
    change MvPolynomial.coeff d (MvPolynomial.C (c • (1 : ExactOdd.RAlg k q)) * x I) =
      c • MvPolynomial.coeff d (x I)
    rw [MvPolynomial.coeff_C_mul, smul_mul_assoc, one_mul]
  rw [hce, Finsupp.sum_mapRange_index (fun _ => by rw [rToFun_zero, TotalAlg.single_zero])]
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [rToFun_smul, TotalAlg.single_smul]

private lemma kToAlg1_kSingle (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : ExactOdd.RAlg k q) :
    kToAlg1 (ExactOdd.kSingle I c r) = TotalAlg.single (gridWeight 1 m q) (icToExp I c) (rToFun r) := by
  dsimp [kToAlg1]
  rw [Finset.sum_eq_single I]
  · simp only [ExactOdd.kSingle, ↓reduceIte]
    have hce : AddMonoidAlgebra.coeffEquiv (MvPolynomial.monomial c r) = Finsupp.single c r := by
      refine Finsupp.ext fun d => ?_
      change MvPolynomial.coeff d (MvPolynomial.monomial c r) = Finsupp.single c r d
      rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    rw [hce, Finsupp.sum_single_index (by rw [rToFun_zero, TotalAlg.single_zero])]
  · intro J _ hJI
    simp only [ExactOdd.kSingle, if_neg hJI]
    change (AddMonoidAlgebra.coeffAddEquiv (0 : ExactOdd.PAlg k m q)).sum _ = 0
    rw [map_zero, Finsupp.sum_zero_index]
  · intro h; exact absurd (Finset.mem_univ I) h

private lemma kToAlg1_alg1ToK (x : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) :
    kToAlg1 (alg1ToK x) = x := by
  induction x using TotalAlg.induction with
  | h0 => rw [alg1ToK_zero, kToAlg1_zero]
  | ha x y ih1 ih2 => rw [alg1ToK_add, kToAlg1_add, ih1, ih2]
  | hs a f => rw [alg1ToK_single, kToAlg1_kSingle, icToExp_expToIC, rToFun_funToR]

private lemma alg1ToK_kToAlg1 (y : ExactOdd.KSpace k m q) :
    alg1ToK (kToAlg1 y) = y := by
  conv_rhs => rw [ExactOdd.kSpace_eq_sum y]
  dsimp [kToAlg1]
  rw [alg1ToK_sum]
  apply Finset.sum_congr rfl; intro I _
  rw [Finsupp.sum, Finsupp.sum, alg1ToK_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [alg1ToK_single, expToI_icToExp, expToC_icToExp, funToR_rToFun]

private lemma kHomog_of_isHomog {n : ℕ} {x : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k}
    (hx : IsHomog n x) : ExactOdd.KHomog n (alg1ToK x) := by
  have hgen : ∀ (s : Finset (GridIdx 1 m → ℕ)) (F : (GridIdx 1 m → ℕ) → ((Fin 1 → ZMod q) → k)),
      (∀ a ∈ s, gridDeg a = n) →
      ExactOdd.KHomog n (alg1ToK (∑ a ∈ s, TotalAlg.single (gridWeight 1 m q) a (F a))) := by
    intro s F hs
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, alg1ToK_zero]
      intro I c hc; simp at hc
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, alg1ToK_add]
      have h1 : ExactOdd.KHomog n (alg1ToK (TotalAlg.single (gridWeight 1 m q) a (F a))) := by
        rw [alg1ToK_single]
        intro I c hc
        dsimp [ExactOdd.kSingle] at hc
        split_ifs at hc with hI
        · subst hI
          have hce : c = expToC a := by
            by_contra hne
            have h0 : MvPolynomial.coeff c (MvPolynomial.monomial (expToC a) (funToR (F a))) = 0 := by
              rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
            exact (MvPolynomial.mem_support_iff.mp hc) h0
          subst hce
          rw [← gridDeg_icToExp, icToExp_expToIC]
          exact hs a (Finset.mem_insert_self a s)
        · simp at hc
      have h2 := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      intro I c hc
      rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
      · exact h1 I c h
      · exact h2 I c h
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight 1 m q) x] at hres

private lemma isHomog_of_kHomog {n : ℕ} {y : ExactOdd.KSpace k m q}
    (hy : ExactOdd.KHomog n y) : IsHomog n (kToAlg1 y) := by
  dsimp [kToAlg1]
  have hsum : ∀ (s : Finset (Fin m → Bool)) (F : (Fin m → Bool) → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k),
      (∀ I ∈ s, IsHomog n (F I)) → IsHomog n (∑ I ∈ s, F I) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact isHomog_zero n
    | insert I s hI ih =>
      rw [Finset.sum_insert hI]
      exact isHomog_add (hs I (Finset.mem_insert_self I s)) (ih fun J hJ => hs J (Finset.mem_insert_of_mem hJ))
  refine hsum Finset.univ _ (fun I _ => ?_)
  rw [Finsupp.sum]
  have hsum2 : ∀ (t : Finset (Fin m →₀ ℕ)) (G : (Fin m →₀ ℕ) → TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k),
      (∀ c ∈ t, IsHomog n (G c)) → IsHomog n (∑ c ∈ t, G c) := by
    intro t G ht
    induction t using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact isHomog_zero n
    | insert c t hc ih =>
      rw [Finset.sum_insert hc]
      exact isHomog_add (ht c (Finset.mem_insert_self c t)) (ih fun d hd => ht d (Finset.mem_insert_of_mem hd))
  refine hsum2 _ _ (fun c hc => ?_)
  have hc' : c ∈ (y I).support := hc
  exact isHomog_single ((gridDeg_icToExp I c).trans (hy I c hc')) _

private lemma icToExp_add_single_false (I : Fin m → Bool) (c : Fin m →₀ ℕ) (i : Fin m)
    (hi : I i = false) :
    icToExp I c + Pi.single ⟨0, i⟩ 1 = icToExp (Function.update I i true) c := by
  funext r; cases r with | mk x j =>
  rw [Fin.eq_zero x]
  dsimp [icToExp]
  by_cases hji : j = i
  · subst hji; simp [Pi.single_eq_same, Function.update_self, hi]
  · have hne : (⟨0, j⟩ : GridIdx 1 m) ≠ ⟨0, i⟩ := fun h => hji (GridIdx.mk.injEq .. |>.mp h).2
    simp [Pi.single_eq_of_ne hne, Function.update_of_ne hji]

private lemma icToExp_add_single_true (I : Fin m → Bool) (c : Fin m →₀ ℕ) (i : Fin m)
    (hi : I i = true) :
    icToExp I c + Pi.single ⟨0, i⟩ 1 = icToExp (Function.update I i false) (c + Finsupp.single i 1) := by
  funext r; cases r with | mk x j =>
  rw [Fin.eq_zero x]
  dsimp [icToExp]
  by_cases hji : j = i
  · subst hji; simp [Pi.single_eq_same, Function.update_self, hi, Finsupp.single_eq_same]; omega
  · have hne : (⟨0, j⟩ : GridIdx 1 m) ≠ ⟨0, i⟩ := fun h => hji (GridIdx.mk.injEq .. |>.mp h).2
    simp [Pi.single_eq_of_ne hne, Function.update_of_ne hji, Finsupp.single_eq_of_ne hji]

private lemma icToExp_prev_true (I : Fin m → Bool) (c : Fin m →₀ ℕ) (i : Fin m)
    (hi : I i = true) :
    icToExp I c - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1 =
      icToExp (Function.update I i false) (c + Finsupp.single (i - 1) 1) := by
  funext r; cases r with | mk x j =>
  rw [Fin.eq_zero x]
  simp only [icToExp, prevGrid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_add, Finsupp.single_apply, Pi.single_apply]
  have h1 : ((⟨0, j⟩ : GridIdx 1 m) = ⟨0, i⟩) ↔ j = i := by simp [GridIdx.mk.injEq]
  have h2 : ((⟨0, j⟩ : GridIdx 1 m) = ⟨0, i - 1⟩) ↔ j = i - 1 := by simp [GridIdx.mk.injEq]
  simp only [h1, h2]
  by_cases hji : j = i
  · subst hji
    by_cases hsub : j = j - 1
    · rw [Function.update_self, if_pos rfl, if_pos hsub, if_pos hsub.symm, hi]
      simp; omega
    · rw [Function.update_self, if_pos rfl, if_neg hsub, if_neg (Ne.symm hsub), hi]
      simp
  · by_cases hsub : j = i - 1
    · rw [Function.update_of_ne hji, if_neg hji, if_pos hsub, if_pos hsub.symm]
      cases I j <;> simp <;> omega
    · rw [Function.update_of_ne hji, if_neg hji, if_neg hsub, if_neg (Ne.symm hsub)]
      cases I j <;> simp

private lemma cross_single_icToExp (a : GridIdx 1 m → ℕ) (i : Fin m) :
    cross (Pi.single ⟨0, i⟩ 1) a = prefixDeg a ⟨0, i⟩ := by
  dsimp [cross, prefixDeg]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, i⟩ : GridIdx 1 m)]
  · apply Finset.sum_congr rfl; intro r _
    split_ifs <;> simp [Pi.single_eq_same]
  · intro r _ hr
    apply Finset.sum_eq_zero; intro s _
    split_ifs <;> simp [Pi.single_eq_of_ne hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cross_icToExp_single_add (a : GridIdx 1 m → ℕ) (i : Fin m) :
    prefixDeg a ⟨0, i⟩ + a ⟨0, i⟩ + cross a (Pi.single ⟨0, i⟩ 1) = gridDeg a := by
  have hcross : cross a (Pi.single ⟨0, i⟩ 1) = ∑ r : GridIdx 1 m, if ⟨0, i⟩ < r then a r else 0 := by
    dsimp [cross]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_eq_single (⟨0, i⟩ : GridIdx 1 m)]
    · split_ifs <;> simp [Pi.single_eq_same]
    · intro s _ hs; split_ifs <;> simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcross, prefixDeg, gridDeg]
  have hsplit : ∑ r : GridIdx 1 m, a r =
      (∑ r : GridIdx 1 m, if r < ⟨0, i⟩ then a r else 0) +
      (∑ r : GridIdx 1 m, if r = ⟨0, i⟩ then a r else 0) +
      (∑ r : GridIdx 1 m, if ⟨0, i⟩ < r then a r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rcases lt_trichotomy r ⟨0, i⟩ with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · subst h; simp
    · simp [h, (ne_of_gt h), not_lt_of_gt h]
  rw [hsplit]
  have heq : (∑ r : GridIdx 1 m, if r = ⟨0, i⟩ then a r else 0) = a ⟨0, i⟩ := by
    rw [Finset.sum_eq_single (⟨0, i⟩ : GridIdx 1 m)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]

private lemma dAlgOdd_single_eq (I : Fin m → Bool) (c : Fin m →₀ ℕ) (f : (Fin 1 → ZMod q) → k) :
    let a := icToExp I c
    dAlgOdd 1 m q (Fin 1 → ZMod q) k (gridDeg a) (TotalAlg.single (gridWeight 1 m q) a f) =
      ∑ i : Fin m,
        if I i = false then
          (-1 : k) ^ ExactOdd.extPrefix I i •
            TotalAlg.single (gridWeight 1 m q) (icToExp (Function.update I i true) c)
              (fun v => f (v + fun _ => (2 ^ i.val : ZMod q)) - f v)
        else
          (-1 : k) ^ ExactOdd.extPrefix I i •
            (TotalAlg.single (gridWeight 1 m q) (icToExp (Function.update I i false) (c + Finsupp.single i 1))
                (fun v => f (v + fun _ => (2 ^ i.val : ZMod q)) + f v) -
              TotalAlg.single (gridWeight 1 m q) (icToExp (Function.update I i false) (c + Finsupp.single (i - 1) 1)) f) := by
  intro a
  dsimp [dAlgOdd, gradedDiff]
  have hc_even : ∀ (y z : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k),
      (if decide (Even (gridDeg a)) = true then y - z else y + z) = y - (-1 : k) ^ gridDeg a • z := by
    intro y z
    by_cases hn : Even (gridDeg a)
    · simp [hn, hn.neg_one_pow]
    · simp [hn, (Nat.not_even_iff_odd.mp hn).neg_one_pow, sub_eq_add_neg]
  rw [hc_even, δAlg_single]
  dsimp [θAlg, δSingle]
  let e : GridIdx 1 m ≃ Fin m :=
    { toFun := GridIdx.snd, invFun := fun i => ⟨0, i⟩,
      left_inv := fun r => by cases r with | mk x i => rw [Fin.eq_zero x],
      right_inv := fun _ => rfl }
  have hθ : (∑ p : GridIdx 1 m, TotalAlg.single (gridWeight 1 m q) (Pi.single p 1) (fun _ : Fin 1 → ZMod q => (1 : k))) =
      ∑ i : Fin m, TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ => 1) :=
    Fintype.sum_equiv e _ _ (fun r => by cases r with | mk x i => rw [Fin.eq_zero x]; rfl)
  have hδ : (∑ p : GridIdx 1 m, if Odd (a p) then (-1 : k) ^ prefixDeg a p •
        TotalAlg.single (gridWeight 1 m q) (a - Pi.single p 1 + 2 • Pi.single (prevGrid p) 1) f else 0) =
      ∑ i : Fin m, if Odd (a ⟨0, i⟩) then (-1 : k) ^ prefixDeg a ⟨0, i⟩ •
        TotalAlg.single (gridWeight 1 m q) (a - Pi.single ⟨0, i⟩ 1 + 2 • Pi.single (prevGrid ⟨0, i⟩) 1) f else 0 :=
    Fintype.sum_equiv e _ _ (fun r => by cases r with | mk x i => rw [Fin.eq_zero x]; rfl)
  rw [hθ, hδ, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hL : TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ => 1) *
      TotalAlg.single (gridWeight 1 m q) a f =
      (-1 : k) ^ ExactOdd.extPrefix I i •
        TotalAlg.single (gridWeight 1 m q) (a + Pi.single ⟨0, i⟩ 1)
          (fun v => f (v + fun _ => (2 ^ i.val : ZMod q))) := by
    change TotalAlg.mulFun _ _ _ = _
    rw [TotalAlg.mulFun_single, add_comm (Pi.single ⟨0, i⟩ 1) a, ← TotalAlg.single_smul]
    congr 1; funext v
    dsimp [vmonoMul]
    rw [one_mul, cross_single_icToExp, prefixDeg_icToExp_pow]
    congr 2
    funext x; rw [Fin.eq_zero x]
    change (weight (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) + v) 0 = v 0 + (2 ^ i.val : ZMod q)
    rw [Pi.add_apply, add_comm]
    congr 1
    dsimp [weight, gridWeight]
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨0, i⟩ : GridIdx 1 m)]
    · simp [Pi.single_eq_same]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (-1 : k) ^ gridDeg a •
      (TotalAlg.single (gridWeight 1 m q) a f *
        TotalAlg.single (gridWeight 1 m q) (Pi.single ⟨0, i⟩ 1) (fun _ => 1)) =
      (-1 : k) ^ (ExactOdd.extPrefix I i + a ⟨0, i⟩) •
        TotalAlg.single (gridWeight 1 m q) (a + Pi.single ⟨0, i⟩ 1) f := by
    change _ • TotalAlg.mulFun _ _ _ = _
    rw [TotalAlg.mulFun_single, ← TotalAlg.single_smul, ← TotalAlg.single_smul]
    congr 1; funext v
    dsimp [vmonoMul]
    rw [mul_one, ← mul_assoc, ← pow_add]
    congr 1
    have hdeg_eq : gridDeg a + cross a (Pi.single ⟨0, i⟩ 1) =
        prefixDeg a ⟨0, i⟩ + a ⟨0, i⟩ + 2 * cross a (Pi.single ⟨0, i⟩ 1) := by
      have := cross_icToExp_single_add a i; omega
    rw [hdeg_eq, pow_add, neg_one_pow_two_mul, mul_one, pow_add, pow_add, prefixDeg_icToExp_pow]
  rw [hL, hR]
  have hsub_t : ∀ (u w : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) b v,
      (u - w).toFinsupp b v = u.toFinsupp b v - w.toFinsupp b v := fun _ _ _ _ => rfl
  have hadd_t : ∀ (u w : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k) b v,
      (u + w).toFinsupp b v = u.toFinsupp b v + w.toFinsupp b v := fun _ _ _ _ => rfl
  cases hIi : I i
  · rw [if_pos rfl]
    have hnotodd : ¬ Odd (a ⟨0, i⟩) := by
      change ¬ Odd (2 * c i + if I i = true then 1 else 0)
      rw [hIi, if_neg Bool.false_ne_true, add_zero, Nat.not_odd_iff_even]
      exact even_two_mul (c i)
    rw [if_neg hnotodd, sub_zero, pow_add]
    have ha_even : (-1 : k) ^ a ⟨0, i⟩ = 1 :=
      (Nat.not_odd_iff_even.mp hnotodd).neg_one_pow
    rw [ha_even, mul_one, ← smul_sub, icToExp_add_single_false I c i hIi]
    congr 1; apply TotalAlg.ext; ext b v
    rw [hsub_t]
    by_cases hb : b = icToExp (Function.update I i true) c
    · subst hb; simp [TotalAlg.single]
    · simp [TotalAlg.single, Finsupp.single_eq_of_ne hb]
  · rw [if_neg Bool.false_ne_true.symm]
    have hodd : Odd (a ⟨0, i⟩) := by
      change Odd (2 * c i + if I i = true then 1 else 0)
      rw [hIi, if_pos rfl]; exact ⟨c i, rfl⟩
    rw [if_pos hodd, pow_add, hodd.neg_one_pow, mul_neg_one, neg_smul, sub_neg_eq_add,
      prefixDeg_icToExp_pow, ← smul_add, ← smul_sub,
      icToExp_add_single_true I c i hIi, icToExp_prev_true I c i hIi]
    congr 1; congr 1
    apply TotalAlg.ext; ext b v
    rw [hadd_t]
    by_cases hb : b = icToExp (Function.update I i false) (c + Finsupp.single i 1)
    · subst hb; simp [TotalAlg.single]
    · simp [TotalAlg.single, Finsupp.single_eq_of_ne hb]

private lemma dA1K_kSingle_eq (I : Fin m → Bool) (c : Fin m →₀ ℕ) (r : ExactOdd.RAlg k q) :
    ExactOdd.dA1K (ExactOdd.kSingle I c r) =
      ∑ i : Fin m,
        if I i = false then
          ExactOdd.kSingle (Function.update I i true) c
            (((-1 : ℤ) ^ ExactOdd.extPrefix I i) • ((ExactOdd.rTi k i - 1) * r))
        else
          ExactOdd.kSingle (Function.update I i false) (c + Finsupp.single i 1)
            (((-1 : ℤ) ^ ExactOdd.extPrefix I i) • ((ExactOdd.rTi k i + 1) * r)) -
          ExactOdd.kSingle (Function.update I i false) (c + Finsupp.single (i - 1) 1)
            (((-1 : ℤ) ^ ExactOdd.extPrefix I i) • r) := by
  funext J
  dsimp [ExactOdd.dA1K]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  by_cases hIi : I i = false
  · rw [if_pos hIi]
    by_cases hJi : J i = true
    · rw [if_pos hJi]
      by_cases hJeq : J = Function.update I i true
      · subst hJeq
        have hupd : Function.update (Function.update I i true) i false = I := by
          funext j; by_cases hji : j = i
          · subst hji; simp [hIi]
          · simp [Function.update_of_ne hji]
        rw [hupd, ExactOdd.extPrefix_update_eq]
        simp only [ExactOdd.kSingle, ↓reduceIte, MvPolynomial.C_mul_monomial]
        exact (map_zsmul (MvPolynomial.monomial c) _ _).symm
      · have hne : Function.update J i false ≠ I := by
          intro h; apply hJeq; funext j; by_cases hji : j = i
          · subst hji; simp [hJi]
          · have := congrFun h j; simpa [Function.update_of_ne hji] using this
        simp [ExactOdd.kSingle, hne, hJeq]
    · rw [if_neg hJi]
      have hne1 : Function.update J i true ≠ I := by
        intro h; have := congrFun h i; simp [hIi] at this
      have hne2 : J ≠ Function.update I i true := by
        intro h; apply hJi; rw [h, Function.update_self]
      simp [ExactOdd.kSingle, hne1, hne2]
  · rw [if_neg hIi]
    have hIit : I i = true := Bool.eq_true_of_not_eq_false hIi
    by_cases hJi : J i = true
    · rw [if_pos hJi]
      have hne1 : Function.update J i false ≠ I := by
        intro h; have := congrFun h i; simp [hIit] at this
      have hne2 : J ≠ Function.update I i false := by
        intro h; have := congrFun h i; simp [hJi] at this
      simp [ExactOdd.kSingle, hne1, hne2]
    · rw [if_neg hJi]
      have hJif : J i = false := Bool.eq_false_of_not_eq_true hJi
      by_cases hJeq : J = Function.update I i false
      · subst hJeq
        have hupd : Function.update (Function.update I i false) i true = I := by
          funext j; by_cases hji : j = i
          · subst hji; simp [hIit]
          · simp [Function.update_of_ne hji]
        rw [hupd, ExactOdd.extPrefix_update_eq]
        have hXmul : ∀ (j : Fin m), MvPolynomial.X j * MvPolynomial.monomial c r =
            MvPolynomial.monomial (c + Finsupp.single j 1) r := fun j => by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
        simp only [ExactOdd.kSingle, Pi.sub_apply, ↓reduceIte, ExactOdd.wPoly, sub_mul, mul_assoc,
          hXmul, MvPolynomial.C_mul_monomial, smul_sub]
        rw [← map_zsmul (MvPolynomial.monomial (c + Finsupp.single i 1)),
          ← map_zsmul (MvPolynomial.monomial (c + Finsupp.single (i - 1) 1))]
      · have hne : Function.update J i true ≠ I := by
          intro h; apply hJeq; funext j; by_cases hji : j = i
          · subst hji; simp [hJif]
          · have := congrFun h j; simpa [Function.update_of_ne hji] using this
        simp [ExactOdd.kSingle, hne, hJeq]

private lemma alg1ToK_dAlgOdd_single (I : Fin m → Bool) (c : Fin m →₀ ℕ) (f : (Fin 1 → ZMod q) → k) :
    alg1ToK (dAlgOdd 1 m q (Fin 1 → ZMod q) k (gridDeg (icToExp I c))
      (TotalAlg.single (gridWeight 1 m q) (icToExp I c) f)) =
    ExactOdd.dA1K (ExactOdd.kSingle I c (funToR f)) := by
  rw [dAlgOdd_single_eq, alg1ToK_sum, dA1K_kSingle_eq]
  apply Finset.sum_congr rfl; intro i _
  have hzsmul : ∀ (n : ℕ) (r : ExactOdd.RAlg k q),
      ((-1 : k) ^ n) • r = ((-1 : ℤ) ^ n) • r := by
    intro n r
    by_cases hn : Even n
    · rw [hn.neg_one_pow, hn.neg_one_pow, one_smul, one_zsmul]
    · have ho := Nat.not_even_iff_odd.mp hn
      rw [ho.neg_one_pow, ho.neg_one_pow, neg_one_smul, neg_one_zsmul]
  split_ifs
  · rw [alg1ToK_smul, alg1ToK_single, expToI_icToExp, expToC_icToExp, funToR_shift_sub,
      ← ExactOdd.kSingle_smul, hzsmul]
  · rw [alg1ToK_smul, alg1ToK_sub, alg1ToK_single, alg1ToK_single,
      expToI_icToExp, expToC_icToExp, expToI_icToExp, expToC_icToExp, funToR_shift_add]
    have hsub : ∀ (c1 : k) (u v : ExactOdd.KSpace k m q),
        ExactOdd.kSmul c1 (u - v) = ExactOdd.kSmul c1 u - ExactOdd.kSmul c1 v := fun c1 u v => by
      funext J; simp [ExactOdd.kSmul, mul_sub]
    rw [hsub, ← ExactOdd.kSingle_smul, ← ExactOdd.kSingle_smul, hzsmul, hzsmul]

private lemma alg1ToK_dAlgOdd {n : ℕ} {x : TotalAlg (gridWeight 1 m q) (Fin 1 → ZMod q) k}
    (hx : IsHomog n x) :
    alg1ToK (dAlgOdd 1 m q (Fin 1 → ZMod q) k n x) = ExactOdd.dA1K (alg1ToK x) := by
  have hd_add : ∀ y z, dAlgOdd 1 m q (Fin 1 → ZMod q) k n (y + z) =
      dAlgOdd 1 m q (Fin 1 → ZMod q) k n y + dAlgOdd 1 m q (Fin 1 → ZMod q) k n z := by
    intro y z; dsimp [dAlgOdd, gradedDiff]
    rw [map_add]; split_ifs <;> simp only [mul_add, add_mul] <;> abel
  have hd_zero : dAlgOdd 1 m q (Fin 1 → ZMod q) k n 0 = 0 := by
    dsimp [dAlgOdd, gradedDiff]; split_ifs <;> simp
  have hdA_add : ∀ y z : ExactOdd.KSpace k m q, ExactOdd.dA1K (y + z) = ExactOdd.dA1K y + ExactOdd.dA1K z := by
    intro y z; funext J; dsimp [ExactOdd.dA1K]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp [mul_add, smul_add]
  have hdA_zero : ExactOdd.dA1K (0 : ExactOdd.KSpace k m q) = 0 := by
    funext J; dsimp [ExactOdd.dA1K]; apply Finset.sum_eq_zero; intro i _; split_ifs <;> simp
  have hgen : ∀ (s : Finset (GridIdx 1 m → ℕ)) (F : (GridIdx 1 m → ℕ) → ((Fin 1 → ZMod q) → k)),
      (∀ a ∈ s, gridDeg a = n) →
      alg1ToK (dAlgOdd 1 m q (Fin 1 → ZMod q) k n (∑ a ∈ s, TotalAlg.single (gridWeight 1 m q) a (F a))) =
        ExactOdd.dA1K (alg1ToK (∑ a ∈ s, TotalAlg.single (gridWeight 1 m q) a (F a))) := by
    intro s F hs
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty, hd_zero, alg1ToK_zero, hdA_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hd_add, alg1ToK_add, alg1ToK_add, hdA_add, ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))]
      congr 1
      have hdeg : gridDeg a = n := hs a (Finset.mem_insert_self a s)
      rw [← hdeg, ← icToExp_expToIC a, alg1ToK_dAlgOdd_single, alg1ToK_single,
        expToI_icToExp, expToC_icToExp]
  have hres := hgen x.toFinsupp.support x.toFinsupp hx
  rwa [← TotalAlg.eq_sum_support' (gridWeight 1 m q) x] at hres

lemma exactWit_odd_one (hm : 2 ≤ m) (hmq : 2 ^ m = q + 1) :
    ∃ W : ExactWit 1 m q (Fin 1 → ZMod q) k (dAlgOdd 1 m q (Fin 1 → ZMod q) k), W.v0 = 0 := by
  have hhA1K_zero : ExactOdd.hA1K (0 : ExactOdd.KSpace k m q) = 0 := by
    have hk0 : ∀ y : ExactOdd.KSpace k m q, ExactOdd.kSmul (0 : k) y = 0 := fun y => by
      funext J; simp [ExactOdd.kSmul]
    calc
      ExactOdd.hA1K (0 : ExactOdd.KSpace k m q) = ExactOdd.hA1K (ExactOdd.kSmul (0 : k) 0) := by rw [hk0]
      _ = ExactOdd.kSmul (0 : k) (ExactOdd.hA1K 0) := ExactOdd.hA1K_kSmul 0 0
      _ = 0 := hk0 _
  refine ⟨{
    h := fun _ x => kToAlg1 (ExactOdd.hA1K (alg1ToK x))
    h_zero_val := fun _ => by rw [alg1ToK_zero, hhA1K_zero, kToAlg1_zero]
    h_add := fun _ x y => by rw [alg1ToK_add, ExactOdd.hA1K_add, kToAlg1_add]
    h_smul := fun _ c x => by rw [alg1ToK_smul, ExactOdd.hA1K_kSmul, kToAlg1_kSmul]
    h_homog := fun n {x} hx => isHomog_of_kHomog (ExactOdd.hA1K_homog (kHomog_of_isHomog hx))
    h_exact := fun n {x} hx => by
      have hh : IsHomog n (kToAlg1 (ExactOdd.hA1K (alg1ToK x))) :=
        isHomog_of_kHomog (ExactOdd.hA1K_homog (kHomog_of_isHomog hx))
      have hd : IsHomog (n + 2) (dAlgOdd 1 m q (Fin 1 → ZMod q) k (n + 1) x) :=
        dAlgOdd_isHomog (n + 1) hx
      apply Function.LeftInverse.injective (kToAlg1_alg1ToK (m := m) (q := q) (k := k))
      rw [alg1ToK_add, alg1ToK_dAlgOdd hh, alg1ToK_kToAlg1, alg1ToK_kToAlg1, alg1ToK_dAlgOdd hx]
      exact ExactOdd.dA1K_hA1K_add_hA1K_dA1K_pos hm hmq (kHomog_of_isHomog hx)
    v0 := 0
    h_deg0 := fun {x} hx => by
      have hd0 : IsHomog 1 (dAlgOdd 1 m q (Fin 1 → ZMod q) k 0 x) := dAlgOdd_isHomog 0 hx
      apply Function.LeftInverse.injective (kToAlg1_alg1ToK (m := m) (q := q) (k := k))
      rw [alg1ToK_kToAlg1, alg1ToK_dAlgOdd hx, alg1ToK_sub,
        ExactOdd.hA1K_dA1K_zero hm hmq (kHomog_of_isHomog hx)]
      congr 1
      rw [alg1ToK_single]
      have hI0 : expToI (0 : GridIdx 1 m → ℕ) = fun _ => false := by
        funext i; dsimp [expToI]; simp
      have hC0 : expToC (0 : GridIdx 1 m → ℕ) = 0 := by
        ext i; change (0 : ℕ) / 2 = 0; rfl
      rw [hI0, hC0]
      congr 1
      apply AddMonoidAlgebra.coeffEquiv.injective; ext u
      change (((((alg1ToK x) (fun _ => false)).coeff 0).coeff 0) • ExactOdd.rN k q).coeff u =
        (funToR (fun _ => x.toFinsupp 0 0)).coeff u
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ExactOdd.rN_coeff, smul_eq_mul, mul_one, funToR_coeff]
      have hx_eq : x = TotalAlg.single (gridWeight 1 m q) 0 (x.toFinsupp 0) := by
        apply TotalAlg.ext; ext a v
        by_cases ha : a = 0
        · subst ha; simp [TotalAlg.single]
        · simp only [TotalAlg.single, Finsupp.single_eq_of_ne ha]
          by_contra hne
          have hmem : a ∈ x.toFinsupp.support := by
            rw [Finsupp.mem_support_iff]; intro h0; exact hne (by rw [h0])
          have hdeg := hx a hmem
          apply ha; funext r; by_contra hr
          have hpos : 0 < a r := Nat.pos_of_ne_zero hr
          have hle := Finset.single_le_sum (f := fun s : GridIdx 1 m => a s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          change a r ≤ gridDeg a at hle; omega
      conv_lhs => rw [hx_eq, alg1ToK_single, hI0, hC0]
      simp [ExactOdd.kSingle, MvPolynomial.coeff_monomial, funToR_coeff]
      rfl
  }, rfl⟩

end OddOneBridge

-- ============================================================================
-- Section 6: DegRep -> ExactProjDGA -> OMA.solution
-- ============================================================================

section FinalGlue

variable {G k : Type} [Group G] [Fintype G] [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

private noncomputable def exactProjDGA_of_data
    {L m q : ℕ} [NeZero m] [NeZero q]
    (embedding : ∀ g : PrimeElts G p, Subgroup.zpowers g.val →* Multiplicative (ZMod q))
    (hχ : ∀ g, Function.Injective (embedding g))
    (eI : FactorIdx G p ≃ Fin L)
    (d : ℕ → letI := instAddActionVertex (embedding := embedding) eI;
      TotalAlg (gridWeight L m q) (vertexSpace p embedding) k →
      TotalAlg (gridWeight L m q) (vertexSpace p embedding) k)
    (hd_add : ∀ n x y, d n (x + y) = d n x + d n y)
    (hd_smul : ∀ n (c : k) x, d n (c • x) = c • d n x)
    (hd_homog : ∀ n {x}, IsHomog n x → IsHomog (n + 1) (d n x))
    (hd_sq : ∀ n {x}, IsHomog n x → d (n + 1) (d n x) = 0)
    (hd_one : letI := instAddActionVertex (embedding := embedding) eI;
      d 0 (1 : TotalAlg (gridWeight L m q) (vertexSpace p embedding) k) = 0)
    (hd_mul : ∀ i j {x y}, IsHomog i x →
      letI := instAddActionVertex (embedding := embedding) eI
      d (i + j) (x * y) = d i x * y + (-1 : ℤ) ^ i • (x * d j y))
    (hd_gAct : ∀ g n x,
      gAct (m := m) (q := q) (embedding := embedding) eI k g (d n x) =
      d n (gAct (m := m) (q := q) (embedding := embedding) eI k g x))
    (W : letI := instAddActionVertex (embedding := embedding) eI;
      ExactWit L m q (vertexSpace p embedding) k d) :
    ExactProjDGA k G := by
  letI : AddAction (Fin L → ZMod q) (vertexSpace p embedding) :=
    instAddActionVertex (embedding := embedding) eI
  letI : Fintype (vertexSpace p embedding) :=
    Fintype.ofEquiv (Fin L → ZMod q) (vertexEquiv eI).symm
  classical
  letI (n : ℕ) : Fintype (DegreeBasis (GridIdx L m) n) :=
    Fintype.ofInjective (degreeBasisEmbedding (ι := GridIdx L m) n)
      (degreeBasisEmbedding (ι := GridIdx L m) n).injective
  let V := vertexSpace p embedding
  let A := TotalAlg (gridWeight L m q) V k
  let DegSub (n : ℕ) : Submodule k A :=
    { carrier := {x | IsHomog n x}
      add_mem' := fun hx hy => isHomog_add hx hy
      zero_mem' := isHomog_zero n
      smul_mem' := fun _ _ hx => isHomog_smul hx }
  let ρ (n : ℕ) : Representation k G (DegSub n) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨gAct eI k g x.val, gAct_isHomog eI k g n x.prop⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
      map_one' := LinearMap.ext fun x => Subtype.ext (gAct_one eI k x.val)
      map_mul' := fun g₁ g₂ => LinearMap.ext fun x => Subtype.ext (gAct_comp eI k g₁ g₂ x.val) }
  let X (n : ℕ) : Rep.{0} k G := Rep.of (ρ n)
  let basisVec (n : ℕ) (va : V × DegreeBasis (GridIdx L m) n) : DegSub n :=
    ⟨TotalAlg.single (gridWeight L m q) va.2.val (fun w => if w = va.1 then 1 else 0),
      isHomog_single va.2.prop _⟩
  let degEquiv (n : ℕ) : DegSub n ≃ₗ[k] (V × DegreeBasis (GridIdx L m) n →₀ k) :=
    { toFun := fun x => Finsupp.equivFunOnFinite.symm fun va => x.val.toFinsupp va.2.val va.1
      invFun := fun c => ∑ va : V × DegreeBasis (GridIdx L m) n, c va • basisVec n va
      map_add' := fun x y => Finsupp.ext fun va => rfl
      map_smul' := fun r x => Finsupp.ext fun va => rfl
      left_inv := fun x => by
        apply Subtype.ext; apply TotalAlg.ext; ext a v
        dsimp only
        rw [Submodule.coe_sum, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
        by_cases ha : gridDeg a = n
        · rw [Finset.sum_eq_single (v, ⟨a, ha⟩)]
          · change x.val.toFinsupp a v * (Finsupp.single a (fun w => if w = v then (1 : k) else 0) a v) = _
            simp
          · intro va _ hva
            change x.val.toFinsupp va.2.val va.1 *
              (Finsupp.single va.2.val (fun w => if w = va.1 then (1 : k) else 0) a v) = 0
            by_cases h2 : va.2.val = a
            · have h1 : va.1 ≠ v := fun hv => hva (Prod.ext hv (Subtype.ext h2))
              rw [h2, Finsupp.single_eq_same, if_neg (Ne.symm h1), mul_zero]
            · rw [Finsupp.single_eq_of_ne (Ne.symm h2)]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hx0 : x.val.toFinsupp a = 0 := by
            by_contra hne
            have hmem : a ∈ x.val.toFinsupp.support := Finsupp.mem_support_iff.mpr hne
            exact ha (x.prop a hmem)
          rw [hx0, Pi.zero_apply]
          apply Finset.sum_eq_zero; intro va _
          have hne : a ≠ va.2.val := fun h => ha (h ▸ va.2.prop)
          change x.val.toFinsupp va.2.val va.1 *
            (Finsupp.single va.2.val (fun w => if w = va.1 then (1 : k) else 0) a v) = 0
          rw [Finsupp.single_eq_of_ne hne]; simp
      right_inv := fun c => by
        ext va
        change ((∑ ub : V × DegreeBasis (GridIdx L m) n, c ub • basisVec n ub : DegSub n).val).toFinsupp va.2.val va.1 = c va
        rw [Submodule.coe_sum, TotalAlg.toFinsupp_sum, Finsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single va]
        · change c va * (Finsupp.single va.2.val (fun w => if w = va.1 then (1 : k) else 0) va.2.val va.1) = c va
          simp
        · intro ub _ hub
          change c ub * (Finsupp.single ub.2.val (fun w => if w = ub.1 then (1 : k) else 0) va.2.val va.1) = 0
          by_cases h2 : ub.2.val = va.2.val
          · have h1 : ub.1 ≠ va.1 := fun hv => hub (Prod.ext hv (Subtype.ext h2))
            rw [h2, Finsupp.single_eq_same, if_neg (Ne.symm h1), mul_zero]
          · rw [Finsupp.single_eq_of_ne (Ne.symm h2)]; simp
        · intro h; exact absurd (Finset.mem_univ _) h }
  let degBasis (n : ℕ) : Basis (V × DegreeBasis (GridIdx L m) n) k (X n) :=
    Basis.ofRepr (degEquiv n)
  have hbasis_eq (n : ℕ) (va : V × DegreeBasis (GridIdx L m) n) :
      degBasis n va = basisVec n va := by
    change (degEquiv n).symm (Finsupp.single va 1) = basisVec n va
    dsimp [degEquiv]
    rw [Finset.sum_eq_single va]
    · simp
    · intro ub _ hub; rw [Finsupp.single_eq_of_ne hub, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  letI (n : ℕ) : MulAction G (V × DegreeBasis (GridIdx L m) n) :=
    { smul := fun g va => (g • va.1, ⟨actExp eI g va.2.val, (gridDeg_actExp eI g va.2.val).trans va.2.prop⟩)
      one_smul := fun va => Prod.ext (one_smul G va.1) (Subtype.ext (actExp_one eI va.2.val))
      mul_smul := fun g₁ g₂ va => Prod.ext (mul_smul g₁ g₂ va.1) (Subtype.ext (actExp_mul eI g₁ g₂ va.2.val)) }
  have hρ_basis (n : ℕ) (g : G) (va : V × DegreeBasis (GridIdx L m) n) :
      (X n).ρ g (degBasis n va) = (-1 : k) ^ permSign eI g va.2.val • degBasis n (g • va) := by
    rw [hbasis_eq, hbasis_eq]
    apply Subtype.ext
    change gAct eI k g (TotalAlg.single (gridWeight L m q) va.2.val (fun w => if w = va.1 then 1 else 0)) =
      (-1 : k) ^ permSign eI g va.2.val • TotalAlg.single (gridWeight L m q) (actExp eI g va.2.val) (fun w => if w = g • va.1 then 1 else 0)
    rw [gAct_single]
    congr 1; congr 1; funext w
    have hiff : g⁻¹ • w = va.1 ↔ w = g • va.1 := inv_smul_eq_iff
    simp [hiff]
  have hfd (n : ℕ) : FiniteDimensional k (X n) := Module.Finite.of_basis (degBasis n)
  have hproj (n : ℕ) : Projective (dualRep (X n)) := by
    refine projective_of_free_prime_order (dualRep (X n)) (degBasis n).dualBasis p ?_ ?_
    · intro g va
      refine ⟨(-1 : k) ^ permSign eI g⁻¹ (actExp eI g va.2.val), ?_⟩
      apply (degBasis n).ext; intro ub
      change (degBasis n).dualBasis va ((X n).ρ g⁻¹ (degBasis n ub)) =
        (-1 : k) ^ permSign eI g⁻¹ (actExp eI g va.2.val) * (degBasis n).dualBasis (g • va) (degBasis n ub)
      rw [hρ_basis n g⁻¹ ub, map_smul, smul_eq_mul, Basis.dualBasis_apply_self, Basis.dualBasis_apply_self]
      by_cases h : g⁻¹ • ub = va
      · have h' : ub = g • va := by rw [← h, smul_inv_smul]
        rw [if_pos h, if_pos h', mul_one, mul_one]
        have h2 : ub.2.val = actExp eI g va.2.val := congrArg (fun p => p.2.val) h'
        rw [h2]
      · have h' : ub ≠ g • va := fun he => h (by rw [he, inv_smul_smul])
        rw [if_neg h, if_neg h', mul_zero, mul_zero]
    · intro g va hg hfix
      exact vertexSpace_ne p embedding hχ g hg va.1 (congrArg Prod.fst hfix)
  have hbound (n : ℕ) : Module.finrank k (X n) ≤ Fintype.card V * (n + 1) ^ Fintype.card (GridIdx L m) := by
    rw [Module.finrank_eq_card_basis (degBasis n)]
    have hcard : Fintype.card (V × DegreeBasis (GridIdx L m) n) = Nat.card (V × DegreeBasis (GridIdx L m) n) :=
      (Nat.card_eq_fintype_card).symm
    rw [hcard]
    exact degreeBasis_card_le n V
  let dHom (n : ℕ) : X n ⟶ X (n + 1) :=
    Rep.ofHom
      { toFun := fun x => ⟨d n x.val, hd_homog n x.prop⟩
        map_add' := fun x y => Subtype.ext (hd_add n x.val y.val)
        map_smul' := fun c x => Subtype.ext (hd_smul n c x.val)
        isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (hd_gAct g n x.val).symm }
  have h1_homog : IsHomog 0 (1 : A) := isHomog_single (gridDeg_zero) _
  have hgAct_one_alg (g : G) : gAct eI k g (1 : A) = 1 := by
    change gAct eI k g (TotalAlg.single (gridWeight L m q) 0 (fun _ => 1)) = _
    rw [gAct_single]
    have h0 : actExp eI g (0 : GridIdx L m → ℕ) = 0 := by funext r; rfl
    have hp0 : permSign eI g (0 : GridIdx L m → ℕ) = 0 := by
      dsimp [permSign]
      apply Finset.sum_eq_zero; intro xy _
      simp [degF]
    rw [h0, hp0, pow_zero, one_smul]; rfl
  let oneHom : 𝟙_ (Rep.{0} k G) ⟶ X 0 :=
    Rep.ofHom
      { toFun := fun c => ⟨c • (1 : A), isHomog_smul h1_homog⟩
        map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ 1)
        map_smul' := fun r c => Subtype.ext (smul_assoc r c (1 : A))
        isIntertwining' := fun g => LinearMap.ext fun c => Subtype.ext (by
          change c • (1 : A) = gAct eI k g (c • (1 : A))
          rw [map_smul, hgAct_one_alg]) }
  let mulHom (i j : ℕ) : MonoidalCategory.tensorObj (X i) (X j) ⟶ X (i + j) :=
    Rep.ofHom
      { toLinearMap := TensorProduct.lift
          { toFun := fun x =>
              { toFun := fun y => ⟨x.val * y.val, isHomog_mul x.prop y.prop⟩
                map_add' := fun y₁ y₂ => Subtype.ext (mul_add _ _ _)
                map_smul' := fun c y => Subtype.ext (TotalAlg.mul_smul_comm_aux _ c _ _) }
            map_add' := fun x₁ x₂ => LinearMap.ext fun y => Subtype.ext (add_mul _ _ _)
            map_smul' := fun c x => LinearMap.ext fun y => Subtype.ext (TotalAlg.smul_mul_assoc_aux _ c _ _) }
        isIntertwining' := fun g => by
          apply TensorProduct.ext'; intro x y
          exact Subtype.ext (gAct_mul eI k g x.val y.val).symm }
  refine
    { X := X
      fd := hfd
      proj := hproj
      C := Fintype.card V
      dExp := Fintype.card (GridIdx L m)
      bound := hbound
      d := dHom
      dd := fun n => by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
        exact Subtype.ext (hd_sq n x.prop)
      one := oneHom
      d_one := by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro c
        apply Subtype.ext
        change d 0 (c • (1 : A)) = 0
        rw [hd_smul, hd_one, smul_zero]
      mul := mulHom
      mul_assoc := fun i j l => by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
        refine TensorProduct.ext_threefold fun x y z => ?_
        apply Subtype.ext
        have heq : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (u : X m₁), ((eqToHom (congrArg X h)).hom u).val = u.val := by
          rintro m₁ _ rfl u; rfl
        change ((eqToHom (congrArg X (add_assoc i j l))).hom ⟨(x.val * y.val) * z.val, _⟩).val = x.val * (y.val * z.val)
        rw [heq _ _ (add_assoc i j l)]; exact mul_assoc x.val y.val z.val
      one_mul := fun n => by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
        apply TensorProduct.ext'; intro c x
        apply Subtype.ext
        have heq : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (u : X m₁), ((eqToHom (congrArg X h)).hom u).val = u.val := by
          rintro m₁ _ rfl u; rfl
        change ((eqToHom (congrArg X (zero_add n))).hom ⟨(c • (1 : A)) * x.val, _⟩).val = c • x.val
        rw [heq _ _ (zero_add n)]
        dsimp only
        rw [TotalAlg.smul_mul_assoc_aux, one_mul]
      mul_one := fun n => by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
        apply TensorProduct.ext'; intro x c
        apply Subtype.ext
        have heq : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (u : X m₁), ((eqToHom (congrArg X h)).hom u).val = u.val := by
          rintro m₁ _ rfl u; rfl
        change ((eqToHom (congrArg X (add_zero n))).hom ⟨x.val * (c • (1 : A)), _⟩).val = c • x.val
        rw [heq _ _ (add_zero n)]
        dsimp only
        rw [TotalAlg.mul_smul_comm_aux, mul_one]
      d_mul := fun i j => by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
        apply TensorProduct.ext'; intro x y
        apply Subtype.ext
        have heq : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (u : X m₁), ((eqToHom (congrArg X h)).hom u).val = u.val := by
          rintro m₁ _ rfl u; rfl
        change d (i + j) (x.val * y.val) =
          ((eqToHom (congrArg X (Nat.succ_add i j))).hom ⟨d i x.val * y.val, _⟩).val +
          (-1 : ℤ) ^ i • (x.val * d j y.val)
        rw [heq _ _ (Nat.succ_add i j)]
        exact hd_mul i j x.prop
      ker_one := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        have h0 : c • (1 : A) = 0 := congrArg Subtype.val hc
        have hv := congrArg (fun u : A => u.toFinsupp 0 W.v0) h0
        have h1 : (c • (1 : A)).toFinsupp 0 W.v0 = c * (1 : A).toFinsupp 0 W.v0 := rfl
        rw [h1] at hv
        change c * (Finsupp.single (0 : GridIdx L m → ℕ) (fun _ : V => (1 : k)) 0 W.v0) = 0 at hv
        simpa using hv
      exact_zero := by
        apply le_antisymm
        · rintro _ ⟨c, rfl⟩
          apply Subtype.ext
          change d 0 (c • (1 : A)) = 0
          rw [hd_smul, hd_one, smul_zero]
        · intro x hx
          have hdx : d 0 x.val = 0 := congrArg Subtype.val hx
          have hdeg0 := W.h_deg0 x.prop
          rw [hdx, W.h_zero_val] at hdeg0
          have hx_eq : x.val = (x.val.toFinsupp 0 W.v0) • (1 : A) := by
            have h1 : x.val = TotalAlg.single (gridWeight L m q) 0 (fun _ => x.val.toFinsupp 0 W.v0) :=
              sub_eq_zero.mp hdeg0.symm
            refine h1.trans ?_
            rw [show (fun _ : V => x.val.toFinsupp 0 W.v0) = (x.val.toFinsupp 0 W.v0) • (fun _ : V => (1 : k)) from by funext _; simp]
            exact TotalAlg.single_smul (V := V) (gridWeight L m q) 0 (x.val.toFinsupp 0 W.v0) (fun _ => 1)
          exact ⟨x.val.toFinsupp 0 W.v0, Subtype.ext hx_eq.symm⟩
      exact_succ := fun n => by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          exact Subtype.ext (hd_sq n x.prop)
        · intro x hx
          have hdx : d (n + 1) x.val = 0 := congrArg Subtype.val hx
          have hex := W.h_exact n x.prop
          rw [hdx, W.h_zero_val, add_zero] at hex
          exact ⟨⟨W.h n x.val, W.h_homog n x.prop⟩, Subtype.ext hex⟩ }

end FinalGlue

private lemma vertexEquiv_symm_vadd
    {G : Type} [Group G] [Fintype G] {p L q : ℕ} [Fact p.Prime] [NeZero q]
    (embedding : ∀ g : PrimeElts G p, Subgroup.zpowers g.val →* Multiplicative (ZMod q))
    (eI : FactorIdx G p ≃ Fin L) (t v : Fin L → ZMod q) :
    letI := instAddActionVertex (embedding := embedding) eI
    (vertexEquiv (embedding := embedding) eI).symm (t +ᵥ v) =
      t +ᵥ (vertexEquiv (embedding := embedding) eI).symm v := by
  letI := instAddActionVertex (embedding := embedding) eI
  apply (vertexEquiv (embedding := embedding) eI).injective
  rw [Equiv.apply_symm_apply]
  have h1 : vertexEquiv (embedding := embedding) eI
      (vaddVertex (embedding := embedding) eI t ((vertexEquiv (embedding := embedding) eI).symm v)) =
      t + vertexEquiv (embedding := embedding) eI ((vertexEquiv (embedding := embedding) eI).symm v) :=
    vertexEquiv_vadd eI t ((vertexEquiv (embedding := embedding) eI).symm v)
  change t +ᵥ v = vertexEquiv (embedding := embedding) eI
    (vaddVertex (embedding := embedding) eI t ((vertexEquiv (embedding := embedding) eI).symm v))
  rw [h1, Equiv.apply_symm_apply]
  funext i; exact vadd_eq_add (t i) (v i)

private theorem solution_char2 (G k : Type) [Group G] [Fintype G] [Field k] [CharP k 2] :
    ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
      (Δ : P.complex ⟶ P.complex ⊗ P.complex),
      (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
        (∃ C d : ℕ, ∀ n : ℕ,
          Module.finrank k (P.complex.X n) ≤ C * (n + 1) ^ d) ∧
          Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
              Δ ≫ P.complex ◁ Δ ∧
            ∀ (_ : IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)),
              (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
                  MonoidalCategory.tensorHom (OMA.S_mo_448220_c2.augMap P)
                    (OMA.S_mo_448220_c2.augMap P) =
                OMA.S_mo_448220_c2.augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := Fintype.card (FactorIdx G 2)
  let eI : FactorIdx G 2 ≃ Fin L := Fintype.equivFin _
  obtain ⟨embedding, hχ⟩ := exists_cyclic_embeddings (G := G) (p := 2) 2 (dvd_refl 2)
  obtain ⟨W0, _⟩ := exactWit_two_all k L
  letI : AddAction (Fin L → ZMod 2) (vertexSpace 2 embedding) :=
    instAddActionVertex (embedding := embedding) eI
  let W := W0.transport (vertexEquiv (embedding := embedding) eI).symm
    (fun n x => mapV_dAlgTwo _ (vertexEquiv_symm_vadd embedding eI) n x)
  exact solution_of_exactProjDGA <| exactProjDGA_of_data (p := 2) (L := L) (m := 1) (q := 2)
    embedding hχ eI
    (fun n x => dAlgTwo L (vertexSpace 2 embedding) k n x)
    (fun n x y => by dsimp [dAlgTwo, gradedDiff]; split_ifs <;> simp only [AddMonoidHom.zero_apply, add_zero, mul_add, add_mul] <;> abel)
    (fun n c x => by dsimp [dAlgTwo, gradedDiff]; split_ifs <;> simp only [AddMonoidHom.zero_apply, add_zero, TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add])
    (fun n {_} hx => dAlgTwo_isHomog n hx)
    (fun n {_} _ => dAlgTwo_sq n _)
    (by dsimp [dAlgTwo, gradedDiff]; simp)
    (fun i j {_ _} _ => dAlgTwo_mul i j)
    (fun g n x => gAct_dAlgTwo eI k g n x)
    W

private theorem solution_charOdd (G k : Type) [Group G] [Fintype G] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) :
    ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
      (Δ : P.complex ⟶ P.complex ⊗ P.complex),
      (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
        (∃ C d : ℕ, ∀ n : ℕ,
          Module.finrank k (P.complex.X n) ≤ C * (n + 1) ^ d) ∧
          Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
              Δ ≫ P.complex ◁ Δ ∧
            ∀ (_ : IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)),
              (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
                  MonoidalCategory.tensorHom (OMA.S_mo_448220_c2.augMap P)
                    (OMA.S_mo_448220_c2.augMap P) =
                OMA.S_mo_448220_c2.augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  have hp : p.Prime := Fact.out
  let L := Fintype.card (FactorIdx G p)
  let eI : FactorIdx G p ≃ Fin L := Fintype.equivFin _
  let m := modelM p
  let q := modelQ p
  haveI : NeZero m := ⟨Nat.ne_of_gt (modelM_pos p hp)⟩
  haveI : NeZero q := ⟨Nat.ne_of_gt (modelQ_pos p hp)⟩
  have hm2 : 2 ≤ m := by
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    dsimp [m, modelM]; rw [if_neg hp2]; omega
  have hmq : 2 ^ m = q + 1 := by
    dsimp [q, m, modelQ, modelM]
    rw [if_neg hp2, if_neg hp2]
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    omega
  have hq1 : (2 ^ m : ZMod q) = 1 := two_pow_modelM_eq_one p hp hp2
  obtain ⟨embedding, hχ⟩ := exists_cyclic_embeddings (G := G) (p := p) q (p_dvd_modelQ p hp)
  obtain ⟨W1, hv1⟩ := exactWit_odd_one (m := m) (q := q) (k := k) hm2 hmq
  obtain ⟨W0, _⟩ := exactWit_odd_all k W1 hv1 L
  letI : AddAction (Fin L → ZMod q) (vertexSpace p embedding) :=
    instAddActionVertex (embedding := embedding) eI
  let W := W0.transport (vertexEquiv (embedding := embedding) eI).symm
    (fun n x => mapV_dAlgOdd _ (vertexEquiv_symm_vadd embedding eI) n x)
  exact solution_of_exactProjDGA <| exactProjDGA_of_data (p := p) (L := L) (m := m) (q := q)
    embedding hχ eI
    (fun n x => dAlgOdd L m q (vertexSpace p embedding) k n x)
    (fun n x y => by dsimp [dAlgOdd, gradedDiff]; rw [map_add]; split_ifs <;> simp only [mul_add, add_mul] <;> abel)
    (fun n c x => by dsimp [dAlgOdd, gradedDiff]; rw [δAlg_smul]; split_ifs <;> simp only [TotalAlg.mul_smul_comm_aux, TotalAlg.smul_mul_assoc_aux, smul_sub, smul_add])
    (fun n {_} hx => dAlgOdd_isHomog n hx)
    (fun n {_} hx => dAlgOdd_sq hm2 hq1 n hx)
    (by
      dsimp [dAlgOdd, gradedDiff]
      have hδ1 : δAlg L m q (vertexSpace p embedding) k 1 = 0 := by
        change δAlg L m q _ k (TotalAlg.single _ 0 (fun _ => 1)) = 0
        rw [δAlg_single]; dsimp [δSingle]
        have hno : ∀ r : GridIdx L m, ¬ Odd ((0 : GridIdx L m → ℕ) r) := fun _ => by simp
        simp only [hno, ↓reduceIte, Finset.sum_const_zero, neg_zero]
      rw [hδ1]; simp)
    (fun i j {_ _} hx => dAlgOdd_mul hq1 i j hx)
    (fun g n x => gAct_dAlgOdd eI k g n x)
    W

end OMA.P_mo_448220_c2

theorem OMA.solution : type_of% @OMA.S_mo_448220_c2.main := by
  intro G k _ _ _ p _ _
  haveI : Fintype G := Fintype.ofFinite G
  by_cases hp2 : p = 2
  · subst hp2
    exact OMA.P_mo_448220_c2.solution_char2 G k
  · exact OMA.P_mo_448220_c2.solution_charOdd G k p hp2

