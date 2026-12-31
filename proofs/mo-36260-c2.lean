import OMAStatements.S_mo_36260_c2
import Mathlib

open Finset

namespace OMA.P_mo_36260_c2

/-- counting zeros by additive characters -/
lemma count_char {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] (f : V → ZMod p) :
    (p : ℂ) * (Fintype.card {v : V // f v = 0} : ℂ) =
      ∑ a : ZMod p, ∑ v : V, (ZMod.stdAddChar (a * f v) : ℂ) := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ v : V, ∑ a : ZMod p, (ZMod.stdAddChar (a * f v) : ℂ) = if f v = 0 then (p : ℂ) else 0 := by
    intro v
    rw [AddChar.sum_mulShift (f v) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, Fintype.card_subtype, nsmul_eq_mul, mul_comm]

lemma char_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- the quadratic character with complex values -/
noncomputable abbrev X (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma ringChar_ne {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

lemma X_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : X p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ringChar_ne hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ (a : ZMod p)) h
  simp [ha] at this
  norm_num at this

lemma gauss_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    gaussSum (X p) ZMod.stdAddChar ^ 2 = X p (-1) * p := by
  have := gaussSum_sq (X_ne_one hp) ((quadraticChar_isQuadratic (ZMod p)).comp _)
    (ZMod.isPrimitive_stdAddChar p)
  rwa [ZMod.card] at this

lemma sum_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p, (ZMod.stdAddChar (c * x ^ 2) : ℂ) =
      X p c * gaussSum (X p) ZMod.stdAddChar := by
  classical
  have h1 : ∑ x : ZMod p, (ZMod.stdAddChar (c * x ^ 2) : ℂ) =
      ∑ y : ZMod p, ∑ x ∈ univ.filter (fun x : ZMod p => x ^ 2 = y), (ZMod.stdAddChar (c * y) : ℂ) := by
    rw [← Finset.sum_fiberwise (s := univ) (g := fun x : ZMod p => x ^ 2)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  have h2 : ∀ y : ZMod p, (((univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℕ) : ℂ) = X p y + 1 := by
    intro y
    have h := quadraticChar_card_sqrts (ringChar_ne hp) y
    have h' : (univ.filter (fun x : ZMod p => x ^ 2 = y)) = {x : ZMod p | x ^ 2 = y}.toFinset := by
      ext; simp
    rw [h']
    have := congrArg (fun z : ℤ => (z : ℂ)) h
    simpa using this
  have h3 : ∑ y : ZMod p, (ZMod.stdAddChar (c * y) : ℂ) = 0 := by
    have := AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar p)
    rw [if_neg hc] at this
    simp_rw [mul_comm c]
    simpa using this
  rw [h1]
  simp_rw [Finset.sum_const, nsmul_eq_mul, h2, add_mul, one_mul, Finset.sum_add_distrib, h3, add_zero]
  have h4 := gaussSum_mulShift (X p) (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (Units.mk0 c hc)
  have hcc : X p c * X p c = 1 := by
    rw [← map_mul, ← sq]
    simp [quadraticChar_sq_one' hc]
  have h5 : gaussSum (X p) (AddChar.mulShift ZMod.stdAddChar c) = ∑ y, X p y * ZMod.stdAddChar (c * y) := by
    simp [gaussSum, AddChar.mulShift_apply]
  rw [← h5, ← h4, ← mul_assoc]
  simp only [Units.val_mk0]
  rw [hcc, one_mul]

lemma count_diag {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hn : 0 < n) (w : Fin n → ZMod p) :
    (Fintype.card {v : Fin n → ZMod p // ∑ i, w i * v i ^ 2 = 0} : ℤ) =
      if Odd (univ.filter fun i => w i ≠ 0).card then (p : ℤ) ^ (n - 1)
      else (p : ℤ) ^ (n - 1) +
        quadraticChar (ZMod p) ((-1) ^ ((univ.filter fun i => w i ≠ 0).card / 2) *
            ∏ i ∈ univ.filter (fun i => w i ≠ 0), w i) *
          ((p : ℤ) - 1) * (p : ℤ) ^ (n - (univ.filter fun i => w i ≠ 0).card / 2 - 1) := by
  classical
  set r := (univ.filter fun i => w i ≠ 0).card with hr
  set d := ∏ i ∈ univ.filter (fun i => w i ≠ 0), w i with hd
  set G := gaussSum (X p) (ZMod.stdAddChar : AddChar (ZMod p) ℂ) with hG
  have hrn : r ≤ n := by
    simpa using Finset.card_le_univ (univ.filter fun i => w i ≠ 0)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  -- the inner sum
  have h1 : ∀ a : ZMod p, a ≠ 0 →
      ∑ v : Fin n → ZMod p, (ZMod.stdAddChar (a * ∑ i, w i * v i ^ 2) : ℂ) =
        X p a ^ r * (X p d * G ^ r * (p : ℂ) ^ (n - r)) := by
    intro a ha
    have e1 : ∀ v : Fin n → ZMod p, (ZMod.stdAddChar (a * ∑ i, w i * v i ^ 2) : ℂ) =
        ∏ i, (ZMod.stdAddChar ((a * w i) * v i ^ 2) : ℂ) := by
      intro v
      rw [Finset.mul_sum, char_sum]
      simp_rw [mul_assoc]
    simp_rw [e1]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum
      (t := fun _ : Fin n => (univ : Finset (ZMod p)))
      (f := fun i x => (ZMod.stdAddChar ((a * w i) * x ^ 2) : ℂ))]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => w i ≠ 0)]
    have e2 : ∏ i ∈ univ.filter (fun i => w i ≠ 0),
        ∑ x : ZMod p, (ZMod.stdAddChar ((a * w i) * x ^ 2) : ℂ) = X p a ^ r * (X p d * G ^ r) := by
      rw [Finset.prod_congr rfl (g := fun i => X p a * (X p (w i) * G))]
      · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          hd, map_prod]
      · intro i hi
        rw [sum_sq hp (mul_ne_zero ha (Finset.mem_filter.1 hi).2), map_mul, mul_assoc]
    have e3 : ∏ i ∈ univ.filter (fun i => ¬ w i ≠ 0),
        ∑ x : ZMod p, (ZMod.stdAddChar ((a * w i) * x ^ 2) : ℂ) = (p : ℂ) ^ (n - r) := by
      rw [Finset.prod_congr rfl (g := fun _ => (p : ℂ))]
      · rw [Finset.prod_const]
        congr 1
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => w i ≠ 0)
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      · intro i hi
        have : w i = 0 := by simpa using (Finset.mem_filter.1 hi).2
        simp [this, ZMod.card]
    rw [e2, e3]
    ring
  have h2 := count_char (p := p) (fun v : Fin n → ZMod p => ∑ i, w i * v i ^ 2)
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : ZMod p))] at h2
  rw [Finset.sum_congr rfl (fun a ha => h1 a (Finset.ne_of_mem_erase ha)), ← Finset.sum_mul] at h2
  have h3 : ∑ v : Fin n → ZMod p, (ZMod.stdAddChar (0 * ∑ i, w i * v i ^ 2) : ℂ) = (p : ℂ) ^ n := by
    simp [ZMod.card]
  rw [h3] at h2
  have hX : ∀ a : ZMod p, a ≠ 0 → X p a ^ 2 = 1 := by
    intro a ha
    rw [← map_pow]
    simp [quadraticChar_sq_one' ha]
  have hpn : (p : ℂ) ^ n = p * (p : ℂ) ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  split_ifs with hodd
  · obtain ⟨t, ht⟩ := hodd
    have h4 : ∑ a ∈ univ.erase (0 : ZMod p), X p a ^ r = 0 := by
      rw [Finset.sum_congr rfl (g := fun a => X p a)]
      · have := Finset.add_sum_erase univ (fun a => X p a) (Finset.mem_univ (0 : ZMod p))
        rw [MulChar.sum_eq_zero_of_ne_one (X_ne_one hp)] at this
        simpa using this
      · intro a ha
        rw [ht, pow_succ, pow_mul, hX a (Finset.ne_of_mem_erase ha), one_pow, one_mul]
    rw [h4, zero_mul, add_zero, hpn] at h2
    have := mul_left_cancel₀ hp0 h2
    exact_mod_cast this
  · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 hodd
    have ht2 : r / 2 = t := by omega
    have h4 : ∑ a ∈ univ.erase (0 : ZMod p), X p a ^ r = (p : ℂ) - 1 := by
      rw [Finset.sum_congr rfl (g := fun a => (1 : ℂ))]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (Fact.out : p.Prime).one_le]
        simp
      · intro a ha
        rw [ht, ← two_mul, pow_mul, hX a (Finset.ne_of_mem_erase ha), one_pow]
    have h5 : G ^ r * (p : ℂ) ^ (n - r) = p * (X p (-1) ^ t * (p : ℂ) ^ (n - t - 1)) := by
      rw [ht, ← two_mul, pow_mul, gauss_sq hp, mul_pow, mul_assoc, ← pow_add]
      rw [mul_left_comm, ← pow_succ']
      congr 2
      omega
    have h6 : (p : ℂ) * (Fintype.card {v : Fin n → ZMod p // ∑ i, w i * v i ^ 2 = 0} : ℂ) =
        p * ((p : ℂ) ^ (n - 1) + X p ((-1) ^ t * d) * ((p : ℂ) - 1) * (p : ℂ) ^ (n - t - 1)) := by
      rw [h2, h4, mul_assoc (X p d), h5, hpn, map_mul, map_pow]
      ring
    have := mul_left_cancel₀ hp0 h6
    rw [ht2]
    have h7 : X p ((-1) ^ t * d) = ((quadraticChar (ZMod p) ((-1) ^ t * d) : ℤ) : ℂ) := by
      simp [MulChar.ringHomComp_apply]
    rw [h7] at this
    exact_mod_cast this


/-- the sign character of the field with two elements -/
def sg (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by revert a b; decide

lemma sg_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

lemma count_sg {V : Type*} [Fintype V] (f : V → ZMod 2) :
    2 * (Fintype.card {v : V // f v = 0} : ℤ) = Fintype.card V + ∑ v, sg (f v) := by
  classical
  have h : ∀ v, sg (f v) = 2 * (if f v = 0 then 1 else 0) - 1 := by
    intro v; unfold sg; split_ifs <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Fintype.card_subtype]
  simp

lemma prod_sum_fn {k : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (g : Fin k → β → ℤ) :
    ∑ v : Fin k → β, ∏ i, g i (v i) = ∏ i, ∑ x, g i x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma pair_sum : ∀ a b : ZMod 2, ∑ q : ZMod 2 × ZMod 2, sg (a * q.1 ^ 2 + q.1 * q.2 + b * q.2 ^ 2) =
    2 * (if a * b ≠ 0 then -1 else 1) := by decide

lemma single_sum : ∀ c : ZMod 2, ∑ z : ZMod 2, sg (c * z ^ 2) = if c ≠ 0 then 0 else 2 := by decide

lemma sum_pair {k m : ℕ} (a b : Fin k → ZMod 2) (c : Fin m → ZMod 2) :
    ∑ v : (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin m → ZMod 2),
      sg (∑ i, (a i * v.1 i ^ 2 + v.1 i * v.2.1 i + b i * v.2.1 i ^ 2) + ∑ j, c j * v.2.2 j ^ 2) =
    (2 ^ k * (-1) ^ (univ.filter fun i => a i * b i ≠ 0).card) *
      (if ∃ j, c j ≠ 0 then 0 else 2 ^ m) := by
  classical
  have h1 : ∑ v : (Fin k → ZMod 2) × (Fin k → ZMod 2),
      ∏ i, sg (a i * v.1 i ^ 2 + v.1 i * v.2 i + b i * v.2 i ^ 2) =
      2 ^ k * (-1) ^ (univ.filter fun i => a i * b i ≠ 0).card := by
    rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => ZMod 2) (fun _ => ZMod 2))]
    have := prod_sum_fn (fun (i : Fin k) (q : ZMod 2 × ZMod 2) =>
      sg (a i * q.1 ^ 2 + q.1 * q.2 + b i * q.2 ^ 2))
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp_rw [pair_sum]
      rw [Finset.prod_mul_distrib, Finset.prod_ite]
      simp
  have h2 : ∑ z : Fin m → ZMod 2, ∏ j, sg (c j * z j ^ 2) = if ∃ j, c j ≠ 0 then 0 else 2 ^ m := by
    rw [prod_sum_fn (fun j z => sg (c j * z ^ 2))]
    simp_rw [single_sum]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · push Not at h
      simp [h]
  rw [← h1, ← h2, Finset.sum_mul_sum]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sg_add, sg_sum, sg_sum]

lemma count_two {n k m : ℕ} (hn : 0 < n) (f : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin k → ZMod 2) (c : Fin m → ZMod 2)
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin m → ZMod 2))
    (he : ∀ v, f v = ∑ i, (a i * (e v).1 i ^ 2 + (e v).1 i * (e v).2.1 i + b i * (e v).2.1 i ^ 2) +
        ∑ j, c j * (e v).2.2 j ^ 2) :
    (Fintype.card {v // f v = 0} : ℤ) =
      if ∃ j, c j ≠ 0 then (2 : ℤ) ^ (n - 1)
      else (2 : ℤ) ^ (n - 1) + (-1) ^ (univ.filter fun i => a i * b i ≠ 0).card *
        (2 : ℤ) ^ (n - k - 1) := by
  have hdim : n = k + (k + m) := by
    have := e.finrank_eq
    simpa [Module.finrank_prod] using this
  have h := count_sg f
  have hs : ∑ v, sg (f v) = _ := (Finset.sum_congr rfl fun v _ => by rw [he v]; rfl).trans
    ((Equiv.sum_comp e.toEquiv (fun v => sg (∑ i, (a i * v.1 i ^ 2 + v.1 i * v.2.1 i + b i * v.2.1 i ^ 2)
      + ∑ j, c j * v.2.2 j ^ 2))).trans (sum_pair a b c))
  rw [hs] at h
  have hc : (Fintype.card (Fin n → ZMod 2) : ℤ) = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; simp [ZMod.card]; congr 1; omega
  rw [hc] at h
  split_ifs at h ⊢ with h0
  · linarith
  · have h3 : (2 : ℤ) ^ k * 2 ^ m = 2 * 2 ^ (n - k - 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have : (2 : ℤ) ^ k * (-1) ^ (univ.filter fun i => a i * b i ≠ 0).card * 2 ^ m =
        2 * ((-1) ^ (univ.filter fun i => a i * b i ≠ 0).card * 2 ^ (n - k - 1)) := by
      linear_combination ((-1) ^ (univ.filter fun i => a i * b i ≠ 0).card) * h3
    linarith


lemma pair_of_polar_zero (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (Q : QuadraticForm (ZMod 2) V)
    (hQ : ∀ x y, QuadraticMap.polar Q x y = 0) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b : ι → ZMod 2) (c : κ → ZMod 2)
      (e : V ≃ₗ[ZMod 2] (ι → ZMod 2) × (ι → ZMod 2) × (κ → ZMod 2)),
      ∀ v, Q v = ∑ i, (a i * (e v).1 i ^ 2 + (e v).1 i * (e v).2.1 i + b i * (e v).2.1 i ^ 2) +
        ∑ j, c j * (e v).2.2 j ^ 2 := by
  let B := Module.finBasis (ZMod 2) V
  let q : V →+ ZMod 2 := AddMonoidHom.mk' Q (fun x y => by
    rw [QuadraticMap.map_add Q, hQ, add_zero])
  refine ⟨Empty, Fin (Module.finrank (ZMod 2) V), inferInstance, inferInstance, 0, 0, fun j => Q (B j),
    { toFun := fun v => (0, 0, B.equivFun v)
      invFun := fun t => B.equivFun.symm t.2.2
      map_add' := fun u v => by ext i <;> first | exact i.elim | simp
      map_smul' := fun r v => by ext i <;> first | exact i.elim | simp
      left_inv := fun v => by simp
      right_inv := fun t => by
        obtain ⟨t1, t2, t3⟩ := t
        ext i
        · exact i.elim
        · exact i.elim
        · exact congrFun (B.equivFun.apply_symm_apply t3) i }, ?_⟩
  intro v
  have h : q v = ∑ j, q (B.equivFun v j • B j) := by
    rw [← map_sum, B.sum_equivFun]
  have h' : ∀ j, q (B.equivFun v j • B j) = Q (B j) * (B.equivFun v j) ^ 2 := by
    intro j
    change Q (B.equivFun v j • B j) = _
    rw [QuadraticMap.map_smul, smul_eq_mul]; ring
  simp_rw [h'] at h
  change Q v = _ at h
  rw [h]
  simp

/-- bookkeeping: add one pair of coordinates -/
def shuffle (ι κ : Type) : (((ι → ZMod 2) × (ι → ZMod 2) × (κ → ZMod 2)) × ZMod 2 × ZMod 2) ≃ₗ[ZMod 2]
    (Option ι → ZMod 2) × (Option ι → ZMod 2) × (κ → ZMod 2) where
  toFun t := (fun o => o.elim t.2.1 t.1.1, fun o => o.elim t.2.2 t.1.2.1, t.1.2.2)
  invFun t := ((fun i => t.1 (some i), fun i => t.2.1 (some i), t.2.2), t.1 none, t.2.1 none)
  map_add' u v := by ext i <;> first | (cases i <;> rfl) | rfl
  map_smul' r v := by ext i <;> first | (cases i <;> rfl) | rfl
  left_inv t := rfl
  right_inv t := by ext i <;> first | (cases i <;> rfl) | rfl

/-- splitting off a pair of vectors -/
def splitEquiv {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (f g : V →ₗ[ZMod 2] ZMod 2)
    (x y : V) (fx : f x = 1) (fy : f y = 0) (gx : g x = 0) (gy : g y = 1) :
    V ≃ₗ[ZMod 2] (LinearMap.ker (f.prod g)) × ZMod 2 × ZMod 2 where
  toFun v := (⟨v - f v • x - g v • y, by simp [fx, fy, gx, gy]⟩, f v, g v)
  invFun t := t.1 + t.2.1 • x + t.2.2 • y
  map_add' u v := by
    ext
    · simp only [map_add, add_smul, Prod.fst_add, Submodule.coe_add]; abel
    · simp
    · simp
  map_smul' r v := by
    ext
    · simp [smul_sub, mul_smul]
    · simp
    · simp
  left_inv v := by
    change v - f v • x - g v • y + f v • x + g v • y = v
    abel
  right_inv t := by
    obtain ⟨⟨w, hw⟩, s, t⟩ := t
    have hw' : f w = 0 ∧ g w = 0 := by simpa using hw
    ext
    · simp only [map_add, map_smul, fx, fy, gx, gy, hw'.1, hw'.2, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
      abel
    · simp [fx, fy, hw'.1]
    · simp [gx, gy, hw'.2]

/-- normal form in characteristic two -/
lemma exists_pair (N : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V), Module.finrank (ZMod 2) V ≤ N →
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b : ι → ZMod 2) (c : κ → ZMod 2)
      (e : V ≃ₗ[ZMod 2] (ι → ZMod 2) × (ι → ZMod 2) × (κ → ZMod 2)),
      ∀ v, Q v = ∑ i, (a i * (e v).1 i ^ 2 + (e v).1 i * (e v).2.1 i + b i * (e v).2.1 i ^ 2) +
        ∑ j, c j * (e v).2.2 j ^ 2 := by
  induction N with
  | zero =>
    intro V _ _ _ Q hN
    have : Subsingleton V := Module.finrank_zero_iff.1 (Nat.le_zero.1 hN)
    refine pair_of_polar_zero V Q fun x y => ?_
    rw [Subsingleton.elim x 0]
    simp [QuadraticMap.polar]
  | succ N ih =>
    intro V _ _ _ Q hN
    by_cases hQ : ∀ x y, QuadraticMap.polar Q x y = 0
    · exact pair_of_polar_zero V Q hQ
    push Not at hQ
    obtain ⟨x, y, hxy⟩ := hQ
    have one_of : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have two0 : ∀ a : ZMod 2, a + a = 0 := by decide
    have hxy1 := one_of _ hxy
    have hself : ∀ z, QuadraticMap.polar Q z z = 0 := by
      intro z
      rw [QuadraticMap.polar_self, two_nsmul, two0]
    let f := Q.polarBilin y
    let g := Q.polarBilin x
    have hf : ∀ v, f v = QuadraticMap.polar Q y v := fun v => rfl
    have hg : ∀ v, g v = QuadraticMap.polar Q x v := fun v => rfl
    have fx : f x = 1 := by rw [hf, QuadraticMap.polar_comm, hxy1]
    have fy : f y = 0 := hself y
    have gx : g x = 0 := hself x
    have gy : g y = 1 := hxy1
    let W := LinearMap.ker (f.prod g)
    have hW : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) V := by
      apply Submodule.finrank_lt
      intro h
      have : x ∈ W := by rw [h]; trivial
      have : f x = 0 ∧ g x = 0 := by simpa [W] using this
      rw [fx] at this
      exact one_ne_zero this.1
    obtain ⟨ι, κ, _, _, a, b, c, e, he⟩ := ih W (Q.comp W.subtype) (by omega)
    let E := splitEquiv f g x y fx fy gx gy
    refine ⟨Option ι, κ, inferInstance, inferInstance, fun o => o.elim (Q x) a, fun o => o.elim (Q y) b, c,
      (E.trans (e.prodCongr (LinearEquiv.refl _ _))).trans (shuffle ι κ), ?_⟩
    intro v
    have hv : v = (E v).1 + (f v • x + g v • y) := by
      rw [← add_assoc]; exact (E.symm_apply_apply v).symm
    have hw := (E v).1.2
    have hw' : f (E v).1 = 0 ∧ g (E v).1 = 0 := by simpa using hw
    have h1 : QuadraticMap.polar Q ((E v).1 : V) (f v • x + g v • y) = 0 := by
      rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm Q _ x, QuadraticMap.polar_comm Q _ y, ← hf, ← hg, hw'.1, hw'.2]
      simp
    have h2 : Q v = Q ((E v).1 : V) + (Q x * f v ^ 2 + f v * g v + Q y * g v ^ 2) := by
      conv_lhs => rw [hv]
      rw [QuadraticMap.map_add Q, h1, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hxy1]
      simp only [smul_eq_mul]
      ring
    have h3 := he (E v).1
    change Q ((E v).1 : V) = _ at h3
    rw [h2, h3, Fintype.sum_option]
    change _ = (Q x * f v ^ 2 + f v * g v + Q y * g v ^ 2 + ∑ i, (a i * (e (E v).1).1 i ^ 2 +
      (e (E v).1).1 i * (e (E v).1).2.1 i + b i * (e (E v).1).2.1 i ^ 2)) + ∑ j, c j * (e (E v).1).2.2 j ^ 2
    ring

/-- the same with `Fin` as index types -/
lemma exists_pair_fin (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) :
    ∃ (k m : ℕ) (a b : Fin k → ZMod 2) (c : Fin m → ZMod 2)
      (e : V ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin m → ZMod 2)),
      ∀ v, Q v = ∑ i, (a i * (e v).1 i ^ 2 + (e v).1 i * (e v).2.1 i + b i * (e v).2.1 i ^ 2) +
        ∑ j, c j * (e v).2.2 j ^ 2 := by
  obtain ⟨ι, κ, _, _, a, b, c, e, he⟩ := exists_pair _ V Q le_rfl
  let s := (Fintype.equivFin ι).symm
  let t := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card ι, Fintype.card κ, a ∘ s, b ∘ s, c ∘ t,
    e.trans ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) s).prodCongr
      ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) s).prodCongr
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) t))), ?_⟩
  intro v
  rw [he, ← Equiv.sum_comp s, ← Equiv.sum_comp t]
  rfl


end OMA.P_mo_36260_c2

open OMA.S_mo_36260_c2 OMA.P_mo_36260_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_36260_c2.main := by
  intro p n _ hn Q
  constructor
  · intro hp
    constructor
    · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne hp)
      haveI : Invertible (2 : ZMod p) := invertibleOfNonzero h2
      have key : ∀ N : ℕ, N = n → (∃ w : Fin N → ZMod p,
          QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares (ZMod p) w)) →
          ∃ w : Fin n → ZMod p,
            QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares (ZMod p) w) := by
        rintro N rfl h; exact h
      exact key _ (by simp) (QuadraticForm.equivalent_weightedSumSquares Q)
    · rintro w ⟨e⟩
      have h := count_diag hp hn w
      have hc : numZeros Q = Fintype.card {v : Fin n → ZMod p // ∑ i, w i * v i ^ 2 = 0} := by
        unfold numZeros
        refine Fintype.card_congr (e.toLinearEquiv.toEquiv.subtypeEquiv fun v => ?_)
        have h1 := e.map_app v
        rw [← h1, QuadraticMap.weightedSumSquares_apply]
        simp only [smul_eq_mul, ← sq]
        rfl
      rw [hc, h]
      rfl
  · intro hp
    subst hp
    constructor
    · obtain ⟨k, m, a, b, c, e, he⟩ := exists_pair_fin (Fin n → ZMod 2) Q
      exact ⟨k, m, a, b, c, e, he⟩
    · rintro k m a b c ⟨e, he⟩
      have h := count_two hn Q a b c e he
      unfold numZeros
      convert h
