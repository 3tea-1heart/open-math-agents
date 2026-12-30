import OMAReductions.R_arxiv_2208_08809_R2
import Mathlib

/-!
# Proof of `arxiv-2208.08809.R2.H1`

-- Source: https://arxiv.org/abs/2612.29378v2 (Wu and Yang, "Proof of the Weighted Permanent Conjecture")
-- Source: https://github.com/anthropics/crypto-notes/tree/main/notes/000214-list-1-2-3-conjecture (CC0-1.0)
-- Credit: Adapted from the CC0-1.0 Lean 4 formalization of the counting criterion
--   (Note 000214, `List123/Background`, `List123/Identity`, `List123/Refined`, `List123/Criterion`,
--   and the supporting `Shared` lemmas from Note 000017), specialized to `K = ℚ`, `c_j = 1`,
--   and bridged to `OMA.R_arxiv_2208_08809_R2.H1`.
-/

noncomputable section

/- === [0] Shared/Algebra/FractionRing.lean === -/
section Sec_0

/-! A derivation of an integral domain extends to its field of fractions. -/


namespace FractionRing

variable {R : Type*} [CommRing R] [IsDomain R] {S : Type*} [CommSemiring S] [Algebra S R]

theorem exists_eq_div (x : FractionRing R) : ∃ a b : R, b ≠ 0 ∧ x = algebraMap R _ a / algebraMap R _ b :=
  let ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective R x
  ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

/-- A derivation of `R` extends to its fractions, by the quotient rule. -/
theorem exists_derivation (d : R →ₗ[S] R) (hd : ∀ a b, d (a * b) = d a * b + a * d b) :
    ∃ D : FractionRing R →ₗ[S] FractionRing R,
      (∀ x y, D (x * y) = D x * y + x * D y) ∧ ∀ a, D (algebraMap R _ a) = algebraMap R _ (d a) := by
  choose num den hden heq using exists_eq_div (R := R)
  have hinj := IsFractionRing.injective R (FractionRing R)
  have htower (s) := (IsScalarTower.algebraMap_apply S R (FractionRing R) s).symm
  generalize algebraMap R (FractionRing R) = φ at heq hinj htower ⊢
  have hφ {b : R} (hb : b ≠ 0) : φ b ≠ 0 := fun h => hb (hinj (by rw [h, map_zero]))
  have hx (x) : x * φ (den x) = φ (num x) := (eq_div_iff (hφ (hden x))).1 (heq x)
  -- The derivative of `x` satisfies `x' b + x b' = a'` for every way of writing `x = a / b`.
  have (x : FractionRing R) : ∃ x', ∀ a b, x * φ b = φ a → x' * φ b + x * φ (d b) = φ (d a) := by
    obtain ⟨x', hx'⟩ : ∃ x', x' * φ (den x) = φ (d (num x)) - x * φ (d (den x)) := ⟨_, div_mul_cancel₀ _ (hφ (hden x))⟩
    refine ⟨x', fun a b h => mul_right_cancel₀ (hφ (hden x)) ?_⟩
    have cross : num x * b = a * den x := hinj (by rw [map_mul, map_mul, ← h, ← hx]; ring)
    have := congrArg (fun r => φ (d r)) cross
    simp only [hd, map_add, map_mul] at this
    linear_combination φ b * hx' + this + φ (d b) * hx x - φ (d (den x)) * h
  choose D hD using this
  have hDx (x) := hD x _ _ (hx x)
  have hne (x y) : φ (den x) * φ (den y) ≠ 0 := mul_ne_zero (hφ (hden x)) (hφ (hden y))
  have hadd (x y) : D (x + y) = D x + D y := mul_right_cancel₀ (hne x y) <| by
    have := hD (x + y) (num x * den y + num y * den x) (den x * den y) (by simp only [map_add, map_mul, ← hx]; ring)
    simp only [hd, map_add, map_mul, ← hx, ← hDx] at this
    linear_combination this
  have hmul (x y) : D (x * y) = D x * y + x * D y := mul_right_cancel₀ (hne x y) <| by
    have := hD (x * y) (num x * num y) (den x * den y) (by simp only [map_mul, ← hx]; ring)
    simp only [hd, map_add, map_mul, ← hx, ← hDx] at this
    linear_combination this
  have hone : d 1 = 0 := by simpa using hd 1 1
  have hext (a) : D (φ a) = φ (d a) := by simpa [hone] using hD (φ a) a 1 (by simp)
  refine ⟨⟨⟨D, hadd⟩, fun s x => ?_⟩, hmul, hext⟩
  have : D (algebraMap S _ s) = 0 := by rw [← htower, hext, Algebra.algebraMap_eq_smul_one, d.map_smul, hone]; simp
  simp [Algebra.smul_def, hmul, this]

end FractionRing
end Sec_0

/- === [1] Shared/Algebra/MvPolynomial/Defs.lean === -/
section Sec_1

/-! # Multilinear polynomials, and the degree of a function -/


/-- No variable has an exponent above `1` in `p`. -/
def MvPolynomial.IsMultilinear {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop := ∀ i, degreeOf i p ≤ 1

open MvPolynomial

variable {σ Ω R : Type*} [CommRing R]

/-- `f x` is a polynomial of degree at most `d` in the quantities `v x i`: some such polynomial has the value `f x` at every
`x`. This is the degree of the function, which can be below that of a given formula for it. -/
def HasDegreeLEIn (v : Ω → σ → R) (f : Ω → R) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial σ R, p.totalDegree ≤ d ∧ ∀ x, f x = eval (v x) p

/-- The function `f` on `R ^ σ` is given by a polynomial of degree at most `d`. -/
abbrev HasDegreeLE (f : (σ → R) → R) (d : ℕ) : Prop := HasDegreeLEIn (fun x => x) f d

/-- A string of bits, as a point with coordinates `0` and `1`. -/
def cubePoint (x : σ → Bool) : σ → R := fun i => if x i then 1 else 0

/-- The function `f` on the cube `{0, 1} ^ σ` is given by a polynomial of degree at most `d` over `R`. -/
abbrev HasCubeDegreeLE (f : (σ → Bool) → R) (d : ℕ) : Prop := HasDegreeLEIn cubePoint f d

/-- The space of all polynomials of degree at most `d` in the quantities `v x i`, as functions of `x`. -/
def lowDegreeIn (v : Ω → σ → R) (d : ℕ) : Submodule R (Ω → R) where
  carrier := {f | HasDegreeLEIn v f d}
  zero_mem' := ⟨0, Nat.zero_le d, fun _ => (map_zero _).symm⟩
  add_mem' := fun ⟨p, hp, ep⟩ ⟨q, hq, eq⟩ =>
    ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => by rw [map_add, ← ep, ← eq]; rfl⟩
  smul_mem' := fun a _ ⟨p, hp, ep⟩ =>
    ⟨a • p, (totalDegree_smul_le a p).trans hp, fun x => by rw [smul_eval, ← ep]; rfl⟩

variable (σ R) in
/-- The space of all functions of degree at most `d` on `R ^ σ`. -/
abbrev lowDegree (d : ℕ) : Submodule R ((σ → R) → R) := lowDegreeIn (fun x : σ → R => x) d
end Sec_1

/- === [2] Shared/Algebra/MvPolynomial/Basic.lean === -/
section Sec_2

/-! Supplements to Mathlib's rules for the coefficients, values and degrees of polynomials in many variables. -/


open Finset

/-- Mathlib writes the degree of a monomial in two ways: the left in `IsHomogeneous`'s lemmas, the right in `totalDegree`. -/
theorem Finsupp.degree_eq_sum_id {σ : Type*} (s : σ →₀ ℕ) : s.degree = s.sum fun _ e => e := rfl

theorem Finsupp.sum_id_add {σ : Type*} (s t : σ →₀ ℕ) :
    ((s + t).sum fun _ e => e) = (s.sum fun _ e => e) + t.sum fun _ e => e := map_add degree s t

theorem Finsupp.sum_id_eq_sum {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) : (s.sum fun _ e => e) = ∑ i, s i := degree_eq_sum s

theorem Finsupp.le_sum_id {σ : Type*} (s : σ →₀ ℕ) (i : σ) : s i ≤ s.sum fun _ e => e := le_degree i s

namespace MvPolynomial

variable {σ τ ι R S : Type*}

section CommSemiring
variable [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {s : σ →₀ ℕ} {d e : ℕ} {i : σ}

/-! ### Coefficients and values -/

/-- Every monomial of a product is the product of a monomial of each factor. -/
theorem exists_add_of_mem_support_mul (h : s ∈ support (p * q)) : ∃ t ∈ p.support, ∃ u ∈ q.support, t + u = s := by
  classical exact Finset.mem_add.1 (support_mul p q h)

theorem eq_sum_of_support_subset {I : Finset (σ →₀ ℕ)} (h : p.support ⊆ I) : p = ∑ s ∈ I, monomial s (p.coeff s) :=
  (as_sum p).trans <| sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, map_zero]

/-- The value at the origin is the constant term. -/
theorem eval_zero_eq_coeff_zero (p : MvPolynomial σ R) : eval 0 p = p.coeff 0 := by rw [eval_zero]; rfl

theorem eval_bind₁ (x : τ → R) (q : σ → MvPolynomial τ R) (p) :
    eval x (bind₁ q p) = eval (fun i => eval x (q i)) p := aeval_bind₁ x q p

/-- The value depends only on the variables that occur. -/
theorem eval₂_congr_vars (f : R →+* S) {x y : σ → S} (h : ∀ i ∈ p.vars, x i = y i) : eval₂ f x p = eval₂ f y p :=
  eval₂Hom_congr' (f₁ := f) rfl (fun i hi _ => h i hi) rfl

theorem eval_congr_vars {x y : σ → R} (h : ∀ i ∈ p.vars, x i = y i) : eval x p = eval y p := eval₂_congr_vars _ h

/-! ### Total degree -/

theorem totalDegree_le_iff : p.totalDegree ≤ d ↔ ∀ s ∈ p.support, (s.sum fun _ e => e) ≤ d := Finset.sup_le_iff

theorem sum_le_totalDegree [Fintype σ] (h : s ∈ p.support) : ∑ i, s i ≤ p.totalDegree :=
  s.sum_id_eq_sum ▸ le_totalDegree h

theorem exists_mem_support_eq_totalDegree (h : p ≠ 0) : ∃ s ∈ p.support, (s.sum fun _ e => e) = p.totalDegree :=
  (exists_mem_eq_sup _ (support_nonempty.2 h) _).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem totalDegree_X_le (i : σ) : totalDegree (X i : MvPolynomial σ R) ≤ 1 :=
  (totalDegree_monomial_le ..).trans_eq (Finsupp.sum_single_index rfl)

theorem totalDegree_add_le (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : totalDegree (p + q) ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem totalDegree_mul_le (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) : totalDegree (p * q) ≤ d + e :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem totalDegree_C_mul_le (a : R) (p : MvPolynomial σ R) : totalDegree (C a * p) ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

theorem totalDegree_map_le (f : R →+* S) (p : MvPolynomial σ R) : totalDegree (map f p) ≤ p.totalDegree :=
  sup_mono (support_map_subset f p)

/-- A bound on the degree after substitution, monomial by monomial. -/
theorem totalDegree_bind₁_le_of_forall {q : σ → MvPolynomial τ R}
    (h : ∀ s ∈ p.support, ∑ i ∈ s.support, s i * (q i).totalDegree ≤ d) : totalDegree (bind₁ q p) ≤ d :=
  totalDegree_finsetSum_le fun s hs => (totalDegree_C_mul_le ..).trans <| (totalDegree_finsetProd ..).trans <|
    (sum_le_sum fun _ _ => totalDegree_pow ..).trans (h s hs)

/-- Degrees multiply under substitution. -/
theorem totalDegree_bind₁_le {q : σ → MvPolynomial τ R} (h : ∀ i, (q i).totalDegree ≤ e) (p : MvPolynomial σ R) :
    totalDegree (bind₁ q p) ≤ p.totalDegree * e :=
  totalDegree_bind₁_le_of_forall fun _ hs => (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)).trans <|
    (sum_mul ..).symm.trans_le (Nat.mul_le_mul_right e (le_totalDegree hs))

/-! ### The degree in one variable -/

theorem totalDegree_le_sum_degreeOf [Fintype σ] (p : MvPolynomial σ R) : p.totalDegree ≤ ∑ i, degreeOf i p :=
  totalDegree_le_iff.2 fun s h => s.sum_id_eq_sum.trans_le (sum_le_sum fun i _ => monomial_le_degreeOf i h)

theorem degreeOf_monomial_le (s : σ →₀ ℕ) (i : σ) (a : R) : degreeOf i (monomial s a) ≤ s i :=
  degreeOf_le_iff.2 fun t h => by rw [mem_singleton.1 (support_monomial_subset h)]

theorem degreeOf_X_le [DecidableEq σ] (i j : σ) : degreeOf i (X j : MvPolynomial σ R) ≤ if i = j then 1 else 0 :=
  (degreeOf_monomial_le ..).trans_eq (by simp [Finsupp.single_apply, eq_comm])

theorem degreeOf_smul_le (i : σ) (a : R) (p : MvPolynomial σ R) : degreeOf i (a • p) ≤ degreeOf i p :=
  smul_eq_C_mul p a ▸ degreeOf_C_mul_le p i a

theorem degreeOf_finsetSum_le {I : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ j ∈ I, degreeOf i (p j) ≤ d) :
    degreeOf i (∑ j ∈ I, p j) ≤ d := (degreeOf_sum_le i I p).trans (Finset.sup_le h)

end CommSemiring

theorem totalDegree_sub_le [CommRing R] {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : totalDegree (p - q) ≤ d := (totalDegree_sub p q).trans (max_le hp hq)

end MvPolynomial
end Sec_2

/- === [3] Shared/Algebra/MvPolynomial/Functions.lean === -/
section Sec_3

/-!
Rules for the degree of a function. They are stated for `HasDegreeLEIn`, and so apply to `HasDegreeLE` and to
`HasCubeDegreeLE`.
-/


open Finset MvPolynomial

variable {σ τ ι Ω Ω' R S : Type*} {d e : ℕ}

variable [CommRing R] [CommRing S] {v : Ω → σ → R} {f g : Ω → R}

@[simp] theorem mem_lowDegreeIn : f ∈ lowDegreeIn v d ↔ HasDegreeLEIn v f d := Iff.rfl
theorem mem_lowDegree {f : (σ → R) → R} : f ∈ lowDegree σ R d ↔ HasDegreeLE f d := Iff.rfl

namespace HasDegreeLEIn

theorem mono (hf : HasDegreeLEIn v f d) (h : d ≤ e) : HasDegreeLEIn v f e :=
  Exists.imp (fun _ hp => ⟨hp.1.trans h, hp.2⟩) hf

theorem congr (hf : HasDegreeLEIn v f d) (h : ∀ x, f x = g x) : HasDegreeLEIn v g d := funext h ▸ hf

theorem of_eval {p : MvPolynomial σ R} (h : p.totalDegree ≤ d) : HasDegreeLEIn v (fun x => eval (v x) p) d :=
  ⟨p, h, fun _ => rfl⟩

theorem const (a : R) : HasDegreeLEIn v (fun _ => a) d := ⟨C a, by simp⟩
theorem coord (i : σ) : HasDegreeLEIn v (fun x => v x i) 1 := ⟨X i, totalDegree_X_le i, by simp⟩

theorem add (hf : HasDegreeLEIn v f d) (hg : HasDegreeLEIn v g d) : HasDegreeLEIn v (fun x => f x + g x) d :=
  (lowDegreeIn v d).add_mem hf hg

theorem const_mul (a : R) (hf : HasDegreeLEIn v f d) : HasDegreeLEIn v (fun x => a * f x) d :=
  (lowDegreeIn v d).smul_mem a hf

theorem mul : HasDegreeLEIn v f d → HasDegreeLEIn v g e → HasDegreeLEIn v (fun x => f x * g x) (d + e)
  | ⟨p, hp, ep⟩, ⟨q, hq, eq⟩ => ⟨p * q, totalDegree_mul_le hp hq, by simp [ep, eq]⟩

theorem mul_const (hf : HasDegreeLEIn v f d) (a : R) : HasDegreeLEIn v (fun x => f x * a) d :=
  hf.mul (const (d := 0) a)

theorem sum {I : Finset ι} {f : ι → Ω → R} (h : ∀ j ∈ I, HasDegreeLEIn v (f j) d) :
    HasDegreeLEIn v (fun x => ∑ j ∈ I, f j x) d :=
  congr ((lowDegreeIn v d).sum_mem h) fun x => Finset.sum_apply x I f

theorem prod {I : Finset ι} {f : ι → Ω → R} {d : ι → ℕ} (h : ∀ j ∈ I, HasDegreeLEIn v (f j) (d j)) :
    HasDegreeLEIn v (fun x => ∏ j ∈ I, f j x) (∑ j ∈ I, d j) := by
  induction I using Finset.cons_induction with
  | empty => exact const 1
  | cons j I hj ih => simpa using (h j (mem_cons_self ..)).mul (ih fun k hk => h k (mem_cons.2 (.inr hk)))

theorem pow (hf : HasDegreeLEIn v f d) (n : ℕ) : HasDegreeLEIn v (fun x => f x ^ n) (n * d) := by
  simpa using prod (I := range n) fun _ _ => hf

theorem prod_coord (I : Finset σ) : HasDegreeLEIn v (fun x => ∏ i ∈ I, v x i) #I := by
  simpa using prod (I := I) fun i _ => coord (v := v) i

theorem affine (I : Finset σ) (a : σ → R) (b : R) : HasDegreeLEIn v (fun x => ∑ i ∈ I, a i * v x i + b) 1 :=
  (sum fun i _ => (coord i).const_mul (a i)).add (const b)

/-- Degrees multiply under composition. -/
theorem comp {w : Ω' → τ → R} {g : Ω' → Ω} (hf : HasDegreeLEIn v f d)
    (hg : ∀ i, HasDegreeLEIn w (fun y => v (g y) i) e) : HasDegreeLEIn w (fun y => f (g y)) (d * e) := by
  obtain ⟨p, hp, ep⟩ := hf
  choose q hq eq using hg
  refine ⟨bind₁ q p, (totalDegree_bind₁_le hq p).trans (Nat.mul_le_mul_right e hp), fun y => ?_⟩
  simp only [eval_bind₁, ← eq, ep]

/-- Restrictions, projections and affine changes of variables do not raise the degree. -/
theorem comp_affine {w : Ω' → τ → R} {g : Ω' → Ω} (hf : HasDegreeLEIn v f d)
    (hg : ∀ i, HasDegreeLEIn w (fun y => v (g y) i) 1) : HasDegreeLEIn w (fun y => f (g y)) d :=
  (hf.comp hg).mono (mul_one d).le

theorem map (φ : R →+* S) : HasDegreeLEIn v f d → HasDegreeLEIn (fun x i => φ (v x i)) (fun x => φ (f x)) d
  | ⟨p, hp, ep⟩ => ⟨MvPolynomial.map φ p, (totalDegree_map_le φ p).trans hp, fun x =>
      (congrArg φ (ep x)).trans (map_eval φ _ p)⟩

/-- The functions of low degree are built from constants by adding and by multiplying with a coordinate. -/
theorem induction {motive : (f : Ω → R) → (d : ℕ) → HasDegreeLEIn v f d → Prop}
    (const : ∀ a d, motive (fun _ => a) d (const a))
    (add : ∀ f g d hf hg, motive f d hf → motive g d hg → motive (fun x => f x + g x) d (hf.add hg))
    (mul_coord : ∀ f d i hf, motive f d hf → motive (fun x => f x * v x i) (d + 1) (hf.mul (coord i)))
    {f : Ω → R} {d : ℕ} (hf : HasDegreeLEIn v f d) : motive f d hf := by
  have term (a : R) (m : Multiset σ) (k : ℕ) : ∃ h, motive (fun x => a * (m.map (v x)).prod) (k + m.card) h := by
    induction m using Multiset.induction_on with
    | empty => exact ⟨_, const (a * 1) _⟩
    | cons i m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (v _ i), ← mul_assoc]
      exact ⟨ih.1.mul (coord i), mul_coord _ _ i _ ih.2⟩
  have ⟨p, hp, ep⟩ := hf
  obtain rfl := funext ep
  suffices ∃ h, motive (fun x => eval (v x) p) d h from this.2
  rw [as_sum p]
  refine sum_induction _ (fun q => ∃ h, motive (fun x => eval (v x) q) d h) (fun q r hq hr => ?_) ?_ fun s hs => ?_
  · simp only [map_add]; exact ⟨hq.1.add hr.1, add _ _ _ _ _ hq.2 hr.2⟩
  · simp only [map_zero]; exact ⟨.const 0, const 0 d⟩
  · classical
    have h := term (p.coeff s) s.toMultiset (d - s.toMultiset.card)
    rw [Nat.sub_add_cancel ((Finsupp.card_toMultiset s).trans_le ((le_totalDegree hs).trans hp))] at h
    simpa [eval_monomial, Finset.prod_multiset_map_count, Finsupp.prod] using h

end HasDegreeLEIn

theorem lowDegreeIn_mono (h : d ≤ e) : lowDegreeIn v d ≤ lowDegreeIn v e := fun _ hf => HasDegreeLEIn.mono hf h

theorem hasDegreeLEIn_zero_iff : HasDegreeLEIn v f 0 ↔ ∃ a, ∀ x, f x = a :=
  ⟨fun ⟨p, hp, ep⟩ => ⟨p.coeff 0, fun x =>
    (ep x).trans ((congrArg _ (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp))).trans (eval_C _))⟩,
   fun ⟨a, h⟩ => (HasDegreeLEIn.const a).congr fun x => (h x).symm⟩

theorem hasDegreeLEIn_one_iff [Fintype σ] :
    HasDegreeLEIn v f 1 ↔ ∃ (a : σ → R) (b : R), ∀ x, f x = ∑ i, a i * v x i + b := by
  classical
  refine ⟨fun h => ?_, fun ⟨a, b, h⟩ => (HasDegreeLEIn.affine univ a b).congr fun x => (h x).symm⟩
  generalize hd : 1 = d at h
  induction h using HasDegreeLEIn.induction with
  | const a d => exact ⟨0, a, by simp⟩
  | add f g d _ _ hf hg =>
    obtain ⟨⟨a, b, hf⟩, a', b', hg⟩ := And.intro (hf hd) (hg hd)
    exact ⟨a + a', b + b', fun x => by simp [hf, hg, add_mul, sum_add_distrib, add_add_add_comm]⟩
  | mul_coord f d i hf _ =>
    obtain ⟨a, h⟩ := hasDegreeLEIn_zero_iff.1 (hf.mono (by omega))
    exact ⟨fun j => if j = i then a else 0, 0, by simp [h]⟩

theorem hasDegreeLE_apply (i : σ) : HasDegreeLE (fun x : σ → R => x i) 1 := HasDegreeLEIn.coord i

theorem hasCubeDegreeLE_bit (i : σ) : HasCubeDegreeLE (fun x : σ → Bool => if x i then (1 : R) else 0) 1 :=
  HasDegreeLEIn.coord i

theorem LinearMap.hasDegreeLE [Fintype σ] (l : (σ → R) →ₗ[R] R) : HasDegreeLE l 1 := by
  classical
  refine hasDegreeLEIn_one_iff.2 ⟨fun i => l fun j => if i = j then 1 else 0, 0, fun x => ?_⟩
  simp [LinearMap.pi_apply_eq_sum_univ l x, mul_comm]

/-- The degree does not rise under an affine map. -/
theorem HasDegreeLE.comp_linear_add [Fintype τ] {f : (σ → R) → R} (hf : HasDegreeLE f d)
    (l : (τ → R) →ₗ[R] σ → R) (b : σ → R) : HasDegreeLE (fun y => f (l y + b)) d :=
  hf.comp_affine fun i => (LinearMap.proj i ∘ₗ l).hasDegreeLE.add (.const (b i))

theorem HasDegreeLE.comp_add_right {f : (σ → R) → R} (hf : HasDegreeLE f d) (b : σ → R) :
    HasDegreeLE (fun x => f (x + b)) d :=
  hf.comp_affine fun i => (hasDegreeLE_apply i).add (.const (b i))

theorem HasCubeDegreeLE.map {f : (σ → Bool) → R} (φ : R →+* S) (hf : HasCubeDegreeLE f d) :
    HasCubeDegreeLE (fun x => φ (f x)) d :=
  (HasDegreeLEIn.map φ hf).comp_affine (g := id) fun i => by simpa [cubePoint, apply_ite φ] using hasCubeDegreeLE_bit i

theorem HasDegreeLEIn.neg (hf : HasDegreeLEIn v f d) : HasDegreeLEIn v (fun x => -f x) d :=
  (lowDegreeIn v d).neg_mem hf

theorem HasDegreeLEIn.sub (hf : HasDegreeLEIn v f d) (hg : HasDegreeLEIn v g d) :
    HasDegreeLEIn v (fun x => f x - g x) d := (lowDegreeIn v d).sub_mem hf hg

/-- Any function of one bit has degree at most one. -/
theorem hasCubeDegreeLE_comp_apply (g : Bool → R) (i : σ) : HasCubeDegreeLE (fun x : σ → Bool => g (x i)) 1 :=
  (((hasCubeDegreeLE_bit i).const_mul (g true - g false)).add (.const (g false))).congr fun x => by
    cases h : x i <;> simp

/-- A finite difference lowers the degree. -/
theorem HasDegreeLE.difference {f : (σ → R) → R} (hf : HasDegreeLE f d) (h : σ → R) :
    HasDegreeLE (fun x => f (x + h) - f x) (d - 1) := by
  induction hf using HasDegreeLEIn.induction with
  | const a d => exact .const _
  | add f g d _ _ hf hg => exact (hf.add hg).congr fun x => by ring
  | mul_coord f d i hf ih =>
    have : HasDegreeLE (fun x => (f (x + h) - f x) * x i) d := by
      cases d with
      | zero => obtain ⟨a, e⟩ := hasDegreeLEIn_zero_iff.1 hf; simpa [e] using HasDegreeLEIn.const 0
      | succ d => exact ih.mul (.coord i)
    exact (this.add ((HasDegreeLE.comp_add_right hf h).mul_const (h i))).congr fun x => by
      simp only [Pi.add_apply]; ring
end Sec_3

/- === [4] Shared/Algebra/MvPolynomial/Homogeneous.lean === -/
section Sec_4

/-! Supplements to Mathlib's rules for homogeneous polynomials and homogeneous components. -/


open Finset

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {m n : ℕ}

theorem mem_restrictSupport {A : Set (σ →₀ ℕ)} : p ∈ restrictSupport R A ↔ ∀ s ∈ p.support, s ∈ A := Iff.rfl

@[simp] theorem mem_restrictDegree_iff_degreeOf : p ∈ restrictDegree σ R n ↔ ∀ i, degreeOf i p ≤ n :=
  mem_restrictSupport.trans ⟨fun h i => degreeOf_le_iff.2 fun s hs => h s hs i, fun h s hs i => degreeOf_le_iff.1 (h i) s hs⟩

theorem isHomogeneous_iff : p.IsHomogeneous n ↔ ∀ s ∈ p.support, (s.sum fun _ e => e) = n := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported]; exact Iff.rfl

namespace IsHomogeneous

theorem smul (hp : p.IsHomogeneous n) (a : R) : IsHomogeneous (a • p) n := (homogeneousSubmodule σ R n).smul_mem a hp

theorem bind₁ (hp : p.IsHomogeneous m) {q : σ → MvPolynomial τ R} (hq : ∀ i, (q i).IsHomogeneous n) :
    (bind₁ q p).IsHomogeneous (n * m) := hp.aeval q hq

theorem eval₂_smul (hp : p.IsHomogeneous n) (f : R →+* S) (t : S) (x : σ → S) :
    p.eval₂ f (t • x) = t ^ n * p.eval₂ f x := by
  rw [eval₂_eq, eval₂_eq, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [mul_left_comm, ← isHomogeneous_iff.1 hp s hs, Finsupp.sum]

theorem eval_smul (hp : p.IsHomogeneous n) (t : R) (x : σ → R) : eval (t • x) p = t ^ n * eval x p := hp.eval₂_smul _ t x

end IsHomogeneous

theorem homogeneousComponent_totalDegree_ne_zero (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 :=
  have ⟨s, hs, e⟩ := exists_mem_support_eq_totalDegree hp
  ne_zero_iff.2 ⟨s, by rwa [coeff_homogeneousComponent, s.degree_eq_sum_id, if_pos e, ← mem_support_iff]⟩

theorem sum_homogeneousComponent_of_le (h : p.totalDegree ≤ n) : ∑ k ∈ range (n + 1), homogeneousComponent k p = p :=
  (sum_subset (range_subset_range.2 (Nat.succ_le_succ h)) fun k _ hk =>
    homogeneousComponent_eq_zero k p (by simpa using hk)).symm.trans (sum_homogeneousComponent p)

theorem homogeneousComponent_mul (n : ℕ) (p q : MvPolynomial σ R) : homogeneousComponent n (p * q) =
    ∑ x ∈ antidiagonal n, homogeneousComponent x.1 p * homogeneousComponent x.2 q := by
  classical
  ext s
  simp only [coeff_sum, coeff_homogeneousComponent, coeff_mul]
  rw [sum_comm, sum_congr rfl (g := fun y => if s.degree = n then p.coeff y.1 * q.coeff y.2 else 0)
    (f := fun _ => ∑ _ ∈ _, _) fun y hy => ?_]
  · split_ifs <;> simp
  · rw [← mem_antidiagonal.1 hy, map_add]
    refine (sum_congr rfl fun x _ => ?_).trans <|
      (sum_ite_eq (antidiagonal n) (y.1.degree, y.2.degree) fun _ => p.coeff y.1 * q.coeff y.2).trans
        (by simp only [HasAntidiagonal.mem_antidiagonal])
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all

end MvPolynomial
end Sec_4

/- === [5] Shared/Algebra/MvPolynomial/Lines.lean === -/
section Sec_5

/-! Restricting a polynomial in many variables to a curve or a line, and applying a polynomial in one variable to it. -/


open Finset

variable {σ Ω R : Type*} [CommRing R] {d e : ℕ}

namespace MvPolynomial

theorem polynomial_eval_aeval (c : σ → Polynomial R) (p : MvPolynomial σ R) (t : R) :
    (aeval c p).eval t = eval (fun i => (c i).eval t) p := by induction p using induction_on <;> simp [*]

/-- A bound on the degree along a curve, monomial by monomial. -/
theorem natDegree_aeval_le_of_forall {c : σ → Polynomial R} {p : MvPolynomial σ R}
    (h : ∀ s ∈ p.support, ∑ i ∈ s.support, s i * (c i).natDegree ≤ d) : (aeval c p).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (Polynomial.natDegree_C_mul_le _ _).trans <|
    (Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => Polynomial.natDegree_pow_le).trans (h s hs))

/-- `restrictLine a b p` is the polynomial `t ↦ p (a + t • b)`. -/
def restrictLine (a b : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)

@[simp] theorem eval_restrictLine (a b : σ → R) (p : MvPolynomial σ R) (t : R) :
    (restrictLine a b p).eval t = eval (a + t • b) p := by
  rw [restrictLine, polynomial_eval_aeval]; exact congrArg (eval · p) (_root_.funext fun i => by simp [mul_comm t])

theorem natDegree_restrictLine_le (a b : σ → R) (p : MvPolynomial σ R) : (restrictLine a b p).natDegree ≤ p.totalDegree :=
  (aeval_natDegree_le p le_rfl _ (n := 1) fun i => by compute_degree).trans_eq (mul_one _)

/-- `restrictAxis x i p` is `p` as a polynomial in the variable `i`, with the other variables fixed as in `x`. -/
def restrictAxis [DecidableEq σ] (x : σ → R) (i : σ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun j => if j = i then Polynomial.X else Polynomial.C (x j)

@[simp] theorem eval_restrictAxis [DecidableEq σ] (x : σ → R) (i : σ) (p : MvPolynomial σ R) (t : R) :
    (restrictAxis x i p).eval t = eval (Function.update x i t) p := by
  rw [restrictAxis, polynomial_eval_aeval]
  exact congrArg (eval · p) (_root_.funext fun j => by by_cases h : j = i <;> simp [h])

theorem natDegree_restrictAxis_le [DecidableEq σ] (x : σ → R) (i : σ) (p : MvPolynomial σ R) :
    (restrictAxis x i p).natDegree ≤ degreeOf i p :=
  natDegree_aeval_le_of_forall fun s hs => by
    rw [sum_eq_single i (fun j _ h => by simp [h]) fun h => by simp [Finsupp.notMem_support_iff.1 h], if_pos rfl]
    exact (Nat.mul_le_mul (monomial_le_degreeOf i hs) Polynomial.natDegree_X_le).trans_eq (mul_one _)

theorem eval_polynomial_aeval (x : σ → R) (p : MvPolynomial σ R) (g : Polynomial R) :
    eval x (Polynomial.aeval p g) = g.eval (eval x p) := by induction g using Polynomial.induction_on' <;> simp [*]

theorem totalDegree_polynomial_aeval_le (p : MvPolynomial σ R) (g : Polynomial R) :
    totalDegree (Polynomial.aeval p g) ≤ g.natDegree * p.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  exact totalDegree_finsetSum_le fun k hk => (totalDegree_smul_le ..).trans <| (totalDegree_pow ..).trans <|
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.1 hk))

theorem degreeOf_polynomial_aeval_le (i : σ) (p : MvPolynomial σ R) (g : Polynomial R) :
    degreeOf i (Polynomial.aeval p g) ≤ g.natDegree * degreeOf i p := by
  rw [Polynomial.aeval_eq_sum_range]
  exact degreeOf_finsetSum_le fun k hk => (degreeOf_smul_le ..).trans <| (degreeOf_pow_le ..).trans <|
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.1 hk))

end MvPolynomial

open MvPolynomial

theorem HasDegreeLE.exists_polynomial_on_line {f : (σ → R) → R} (hf : HasDegreeLE f d) (a b : σ → R) :
    ∃ g : Polynomial R, g.natDegree ≤ d ∧ ∀ t, f (a + t • b) = g.eval t :=
  have ⟨p, hp, ep⟩ := hf
  ⟨restrictLine a b p, (natDegree_restrictLine_le a b p).trans hp, by simp [ep]⟩

theorem HasDegreeLEIn.polynomial_eval {v : Ω → σ → R} {f : Ω → R} (hf : HasDegreeLEIn v f d) {g : Polynomial R}
    (hg : g.natDegree ≤ e) : HasDegreeLEIn v (fun x => g.eval (f x)) (e * d) :=
  have ⟨p, hp, ep⟩ := hf
  ⟨_, (totalDegree_polynomial_aeval_le p g).trans (Nat.mul_le_mul hg hp), by simp [ep, eval_polynomial_aeval]⟩
end Sec_5

/- === [6] Shared/Algebra/MvPolynomial/Derivative.lean === -/
section Sec_6

/-! Formal partial derivatives: the rule for long products, their order and degree, and the chain rule. -/


open Finset

namespace MvPolynomial

variable {σ τ ι R S : Type*} [CommSemiring R] [CommSemiring S] {p q : MvPolynomial σ R} {s : σ →₀ ℕ} {a : R} {i j : σ}
  {n : ℕ}

theorem pderiv_X_eq_ite [DecidableEq σ] (i j : σ) : pderiv i (X j : MvPolynomial σ R) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

theorem pderiv_prod [DecidableEq ι] (I : Finset ι) (p : ι → MvPolynomial σ R) :
    pderiv i (∏ j ∈ I, p j) = ∑ j ∈ I, (∏ k ∈ I.erase j, p k) * pderiv i (p j) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [prod_insert hj, pderiv_mul, sum_insert hj, erase_insert hj, mul_comm, ih, mul_sum]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hk hj).symm, prod_insert (mt mem_of_mem_erase hj), mul_assoc]

theorem pderiv_comm (i j : σ) (p : MvPolynomial σ R) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  · ext s; simp [coeff_pderiv, h, h.symm, add_right_comm s (Finsupp.single i 1), mul_right_comm _ ((s i : R) + 1)]

theorem add_single_mem_support_of_pderiv (h : s ∈ (pderiv i p).support) : s + Finsupp.single i 1 ∈ p.support :=
  mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv p s ▸ mem_support_iff.1 h))

theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
  totalDegree_le_iff.2 fun s hs => Nat.le_sub_of_add_le <| by
    simpa [Finsupp.sum_id_add] using le_totalDegree (add_single_mem_support_of_pderiv hs)

/-- The chain rule. -/
theorem pderiv_bind₁ [Fintype τ] (q : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    pderiv i (bind₁ q p) = ∑ k, bind₁ q (pderiv k p) * pderiv i (q k) := by
  classical
  induction p using induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, pderiv_X_eq_ite]
    simp [hp, add_mul, sum_add_distrib, apply_ite (bind₁ q), sum_mul, mul_right_comm _ (q k)]

/-- The chain rule along a curve. -/
theorem derivative_aeval [Fintype σ] (c : σ → Polynomial R) (p : MvPolynomial σ R) :
    (aeval c p).derivative = ∑ i, aeval c (pderiv i p) * (c i).derivative := by
  classical
  induction p using induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X_eq_ite]
    simp [hp, add_mul, sum_add_distrib, apply_ite (aeval c), sum_mul, mul_right_comm _ (c k)]

end MvPolynomial
end Sec_6

/- === [7] Shared/LinearAlgebra/Definitions/Matrices.lean === -/
section Sec_7

/-! # The complement of a subspace for the dot product -/

/-- The vectors whose dot product `∑ i, v i * w i` with every vector of `V` is zero. Nothing is conjugated. -/
def Submodule.perp {n R : Type*} [Fintype n] [CommSemiring R] (V : Submodule R (n → R)) : Submodule R (n → R) :=
  V.orthogonalBilin (dotProductBilin R R)
end Sec_7

/- === [8] Shared/LinearAlgebra/Subspaces.lean === -/
section Sec_8

/-! # Dimensions of subspaces

Dimensions of sums, intersections, images and preimages; bases and subspaces of a given dimension; and
orthogonal complements for the dot product, over any field. -/

open Module Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace Submodule

theorem finrank_map_of_injective {f : V →ₗ[K] W} (hf : Function.Injective f) (S : Submodule K V) :
    finrank K (S.map f) = finrank K S := (equivMapOfInjective f hf S).finrank_eq.symm

/-- Rank and nullity, for a linear map restricted to a subspace. -/
theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (S : Submodule K V) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  rw [← (f.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, ← map_comap_subtype,
    finrank_map_subtype_eq]
  rfl

theorem finrank_sup_of_disjoint {S T : Submodule K V} [FiniteDimensional K S] [FiniteDimensional K T]
    (h : Disjoint S T) : finrank K (S ⊔ T : Submodule K V) = finrank K S + finrank K T := by
  rw [← finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]

/-- A subspace of dimension `d` is the span of `d` independent vectors. -/
theorem exists_linearIndependent_span_eq (S : Submodule K V) [FiniteDimensional K S] {d : ℕ}
    (hd : finrank K S = d) : ∃ b : Fin d → V, LinearIndependent K b ∧ span K (Set.range b) = S := by
  let b := finBasisOfFinrankEq K S hd
  refine ⟨S.subtype ∘ b, b.linearIndependent.map' _ S.ker_subtype, ?_⟩
  rw [Set.range_comp, ← map_span, b.span_eq, map_subtype_top]

section FiniteDimensional

variable [FiniteDimensional K V]

/-- Codimension is subadditive. -/
theorem finrank_add_finrank_le_finrank_inf_add (S T : Submodule K V) :
    finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V := by
  have := finrank_sup_add_finrank_inf_eq S T
  have := (S ⊔ T).finrank_le
  omega

/-- Two subspaces whose dimensions add up to more than that of the space share a nonzero vector. -/
theorem exists_mem_ne_zero_of_finrank_lt_add {S T : Submodule K V} (h : finrank K V < finrank K S + finrank K T) :
    ∃ v ∈ S, v ∈ T ∧ v ≠ 0 := by
  obtain ⟨v, hv, h0⟩ := exists_mem_ne_zero_of_ne_bot (p := S ⊓ T) fun e =>
    h.not_ge (finrank_add_finrank_le_of_disjoint (disjoint_iff.2 e))
  exact ⟨v, hv.1, hv.2, h0⟩

theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι) (S : ι → Submodule K V) :
    finrank K (s.sup S : Submodule K V) ≤ ∑ i ∈ s, finrank K (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, finrank_bot]; exact Nat.zero_le _
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_le {ι : Type*} [Fintype ι] (S : ι → Submodule K V) :
    finrank K (⨆ i, S i : Submodule K V) ≤ ∑ i, finrank K (S i) :=
  (finrank_mono (iSup_le fun i => Finset.le_sup (Finset.mem_univ i))).trans (finrank_finset_sup_le _ S)

/-- The dimension of a preimage. -/
theorem finrank_comap (f : V →ₗ[K] W) (T : Submodule K W) :
    finrank K (T.comap f) = finrank K (LinearMap.range f ⊓ T : Submodule K W) + finrank K (LinearMap.ker f) := by
  rw [← finrank_map_add_finrank_inf_ker f (T.comap f), map_comap_eq,
    inf_eq_right.2 (LinearMap.ker_le_comap f : _ ≤ T.comap f)]

/-- Between two nested subspaces there are subspaces of every intermediate dimension. -/
theorem exists_between_finrank_eq {S T : Submodule K V} (h : S ≤ T) {d : ℕ} (hS : finrank K S ≤ d)
    (hT : d ≤ finrank K T) : ∃ U : Submodule K V, S ≤ U ∧ U ≤ T ∧ finrank K U = d := by
  induction d, hS using Nat.le_induction with
  | base => exact ⟨S, le_rfl, h, rfl⟩
  | succ d _ ih =>
    obtain ⟨U, hSU, hUT, rfl⟩ := ih (by omega)
    obtain ⟨v, hv, hvU⟩ := Set.not_subset.1 fun e : T ≤ U => absurd (finrank_mono e) (by omega)
    exact ⟨U ⊔ span K {v}, hSU.trans le_sup_left, sup_le hUT ((span_singleton_le_iff_mem _ _).2 hv),
      finrank_sup_span_singleton hvU⟩

theorem exists_le_finrank_eq (T : Submodule K V) {d : ℕ} (h : d ≤ finrank K T) :
    ∃ U : Submodule K V, U ≤ T ∧ finrank K U = d :=
  (exists_between_finrank_eq bot_le ((finrank_bot K V).trans_le d.zero_le) h).imp fun _ => And.right

theorem exists_ge_finrank_eq (S : Submodule K V) {d : ℕ} (h : finrank K S ≤ d) (hd : d ≤ finrank K V) :
    ∃ U : Submodule K V, S ≤ U ∧ finrank K U = d :=
  (exists_between_finrank_eq le_top h (hd.trans (finrank_top K V).ge)).imp fun _ hU => ⟨hU.1, hU.2.2⟩

end FiniteDimensional

/-- A subspace has a complement inside every larger subspace. -/
theorem exists_disjoint_sup_eq {S T : Submodule K V} (h : S ≤ T) : ∃ U ≤ T, Disjoint S U ∧ S ⊔ U = T := by
  obtain ⟨U, hd, rfl⟩ := IsModularLattice.exists_disjoint_and_sup_eq h
  exact ⟨U, le_sup_right, hd, rfl⟩

/-- A vector outside a subspace is told apart from it by a linear form. -/
theorem exists_dual_eq_one_of_notMem {S : Submodule K V} {v : V} (h : v ∉ S) :
    ∃ f : Dual K V, f v = 1 ∧ ∀ s ∈ S, f s = 0 := by
  obtain ⟨f, h0, h1⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[K] K) h 1
  exact ⟨f, h1, fun s hs => LinearMap.congr_fun h0 ⟨s, hs⟩⟩

end Submodule

/-! ## Independent families -/

/-- An independent part of a finite family extends, within the family, to a basis of its span. -/
theorem exists_finset_extension_span_eq {ι : Type*} [Finite ι] (v : ι → V) {s : Finset ι}
    (hs : LinearIndependent K fun i : s => v i) :
    ∃ t : Finset ι, s ⊆ t ∧ (LinearIndependent K fun i : t => v i) ∧
      span K (Set.range fun i : t => v i) = span K (Set.range v) ∧ t.card = finrank K (span K (Set.range v)) := by
  obtain ⟨t, -, hst, hspan, ht⟩ := exists_linearIndepOn_extension (K := K) (v := v) (s := s) hs (Set.subset_univ _)
  obtain ⟨t, rfl⟩ : ∃ u : Finset ι, (u : Set ι) = t := ⟨_, (Set.toFinite t).coe_toFinset⟩
  have e : span K (Set.range fun i : t => v i) = span K (Set.range v) := by
    refine le_antisymm (span_mono (Set.range_comp_subset_range _ v)) (span_le.2 ?_)
    rwa [Set.image_univ, Set.image_eq_range] at hspan
  exact ⟨t, hst, ht, e, by rw [← e, finrank_span_eq_card (b := fun i : t => v i) ht, Fintype.card_coe]⟩

/-- A finite family whose span has dimension at least `d` has `d` independent members. -/
theorem exists_linearIndependent_comp_of_le_finrank {ι : Type*} [Finite ι] (v : ι → V) {d : ℕ}
    (h : d ≤ finrank K (span K (Set.range v))) : ∃ f : Fin d ↪ ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨t, -, ht, -, hc⟩ := exists_finset_extension_span_eq (K := K) v (s := ∅) linearIndependent_empty_type
  obtain ⟨f⟩ : Nonempty (Fin d ↪ t) := Function.Embedding.nonempty_of_card_le (by simpa [hc] using h)
  exact ⟨f.trans (Function.Embedding.subtype _), ht.comp f f.injective⟩

/-- Fewer linear equations than dimensions have a nonzero solution. -/
theorem LinearMap.exists_mem_ne_zero_map_eq_zero [FiniteDimensional K W] (f : V →ₗ[K] W) {S : Submodule K V}
    (h : finrank K W < finrank K S) : ∃ v ∈ S, v ≠ 0 ∧ f v = 0 := by
  have := FiniteDimensional.of_finrank_pos (Nat.zero_lt_of_lt h)
  obtain ⟨v, hv, h0⟩ := exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f.domRestrict S) h)
  exact ⟨v, v.2, fun e => h0 (Subtype.ext e), hv⟩

/-- Fewer homogeneous linear equations than unknowns have a nonzero solution. -/
theorem Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    (h : Fintype.card m < Fintype.card n) : ∃ v, v ≠ 0 ∧ A.mulVec v = 0 :=
  (A.mulVecLin.exists_mem_ne_zero_map_eq_zero (S := ⊤) (by
    rwa [finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card])).imp fun _ => And.right

/-! ## Orthogonal complements -/

/-- Every linear form on `Kⁿ` is the dot product with a vector. -/
theorem Module.Dual.exists_eq_dotProduct {n : Type*} [Fintype n] (f : Dual K (n → K)) : ∃ w, ∀ v, f v = v ⬝ᵥ w := by
  classical
  obtain ⟨w, rfl⟩ := (dotProductEquiv K n).surjective f
  exact ⟨w, fun v => dotProduct_comm w v⟩

namespace Submodule

variable {m n : Type*} [Fintype n] {S T : Submodule K (n → K)}

theorem mem_perp {w : n → K} : w ∈ S.perp ↔ ∀ v ∈ S, v ⬝ᵥ w = 0 := Iff.rfl

theorem mem_perp' {w : n → K} : w ∈ S.perp ↔ ∀ v ∈ S, w ⬝ᵥ v = 0 := by simp only [mem_perp, dotProduct_comm w]

theorem le_perp_comm : S ≤ T.perp ↔ T ≤ S.perp :=
  ⟨fun h _ hw _ hv => mem_perp'.1 (h hv) _ hw, fun h _ hw _ hv => mem_perp'.1 (h hv) _ hw⟩

theorem perp_anti (h : S ≤ T) : T.perp ≤ S.perp := fun _ hw v hv => hw v (h hv)

theorem mem_perp_span {s : Set (n → K)} {w : n → K} : w ∈ (span K s).perp ↔ ∀ v ∈ s, v ⬝ᵥ w = 0 :=
  span_le (p := LinearMap.ker ((dotProductBilin K K).flip w))

/-- A vector outside a subspace violates one of the subspace's linear constraints. -/
theorem exists_mem_perp_dotProduct_eq_one {v : n → K} (h : v ∉ S) : ∃ w ∈ S.perp, v ⬝ᵥ w = 1 := by
  obtain ⟨f, h1, h0⟩ := exists_dual_eq_one_of_notMem h
  obtain ⟨w, hw⟩ := f.exists_eq_dotProduct
  exact ⟨w, fun s hs => (hw s).symm.trans (h0 s hs), hw v ▸ h1⟩

@[simp] theorem perp_perp (S : Submodule K (n → K)) : S.perp.perp = S := by
  refine le_antisymm (fun v hv => by_contra fun h => ?_) (le_perp_comm.1 le_rfl)
  obtain ⟨w, hw, h1⟩ := exists_mem_perp_dotProduct_eq_one h
  exact one_ne_zero (h1.symm.trans (mem_perp'.1 hv w hw))

@[simp] theorem perp_le_perp_iff : T.perp ≤ S.perp ↔ S ≤ T := by rw [le_perp_comm, perp_perp]

@[simp] theorem perp_inj : S.perp = T.perp ↔ S = T := ⟨fun h => by rw [← S.perp_perp, h, perp_perp], congrArg _⟩

@[simp] theorem perp_bot : (⊥ : Submodule K (n → K)).perp = ⊤ := top_unique (le_perp_comm.1 bot_le)

@[simp] theorem perp_top : (⊤ : Submodule K (n → K)).perp = ⊥ := by rw [← perp_bot, perp_perp]

theorem perp_sup (S T : Submodule K (n → K)) : (S ⊔ T).perp = S.perp ⊓ T.perp :=
  eq_of_forall_le_iff fun U => by rw [le_inf_iff, le_perp_comm, sup_le_iff, le_perp_comm, le_perp_comm (S := T)]

theorem perp_inf (S T : Submodule K (n → K)) : (S ⊓ T).perp = S.perp ⊔ T.perp := by
  rw [← perp_inj, perp_sup, perp_perp, perp_perp, perp_perp]

theorem perp_iSup {ι : Sort*} (S : ι → Submodule K (n → K)) : (⨆ i, S i).perp = ⨅ i, (S i).perp :=
  eq_of_forall_le_iff fun U => by
    rw [le_iInf_iff, le_perp_comm, iSup_le_iff]
    exact forall_congr' fun _ => le_perp_comm

/-- The kernel of a matrix is the complement of its row space. -/
theorem perp_span_rows (A : Matrix m n K) : (span K (Set.range A.row)).perp = LinearMap.ker A.mulVecLin := by
  ext w
  rw [mem_perp_span, Set.forall_mem_range, LinearMap.mem_ker, funext_iff]
  rfl

/-- The complement of the column space of a matrix is the kernel of its transpose. -/
theorem perp_range_mulVecLin [Fintype m] (A : Matrix m n K) :
    (LinearMap.range A.mulVecLin).perp = LinearMap.ker A.transpose.mulVecLin := by
  rw [Matrix.range_mulVecLin, ← perp_span_rows]
  rfl

/-- `dim S + dim S^⊥ = n`. -/
theorem finrank_add_finrank_perp (S : Submodule K (n → K)) : finrank K S + finrank K S.perp = Fintype.card n := by
  obtain ⟨b, hb, hS⟩ := S.exists_linearIndependent_span_eq rfl
  -- The matrix whose rows are a basis of `S` is onto, and its kernel is `S^⊥`.
  have onto : LinearMap.range (Matrix.of b).mulVecLin = ⊤ := by
    rw [← perp_inj, perp_range_mulVecLin, perp_top, LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] at hc
    exact funext (Fintype.linearIndependent_iff.1 hb c hc)
  have hker : LinearMap.ker (Matrix.of b).mulVecLin = S.perp := (perp_span_rows _).symm.trans (congrArg _ hS)
  have h := (Matrix.of b).mulVecLin.finrank_range_add_finrank_ker
  rwa [onto, hker, finrank_top, finrank_fin_fun, finrank_fintype_fun_eq_card] at h

theorem finrank_perp (S : Submodule K (n → K)) : finrank K S.perp = Fintype.card n - finrank K S := by
  have := S.finrank_add_finrank_perp
  omega

theorem finrank_le_card (S : Submodule K (n → K)) : finrank K S ≤ Fintype.card n :=
  Nat.le.intro S.finrank_add_finrank_perp

/-- The dimensions of two orthogonal subspaces add up to at most `n`. -/
theorem finrank_add_finrank_le_of_le_perp (h : T ≤ S.perp) : finrank K S + finrank K T ≤ Fintype.card n :=
  S.finrank_add_finrank_perp ▸ Nat.add_le_add_left (finrank_mono h) _

end Submodule

/-- **The Fredholm alternative**: `A x = b` is solvable unless some combination of the equations reads `0 = c` with
`c ≠ 0`. -/
theorem Matrix.exists_mulVec_eq_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    (∃ x, A.mulVec x = b) ↔ ∀ y, A.vecMul y = 0 → y ⬝ᵥ b = 0 := by
  change b ∈ LinearMap.range A.mulVecLin ↔ _
  rw [← perp_perp (LinearMap.range _), perp_range_mulVecLin, mem_perp]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
end Sec_8

/- === [9] Shared/LinearAlgebra/Determinant.lean === -/
section Sec_9

/-! # Determinants and invertible matrices

Expansions by multilinearity, triangular matrices, the criteria for a matrix to be invertible, and the crude bound on
a determinant. Block matrices are in `BlockDeterminant`. -/

open Finset Equiv Function

namespace Matrix

variable {n κ α R K : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Field K]

/-! ## Multilinearity -/

/-- The determinant of a sum of matrices: choose, for each column, the summand that it comes from. -/
theorem det_sum [Fintype κ] (A : κ → Matrix n n R) :
    det (∑ k, A k) = ∑ g : n → κ, det (of fun i j => A (g j) i j) := by
  simp only [det_apply', sum_apply, of_apply, Fintype.prod_sum, Finset.mul_sum]
  exact sum_comm

theorem det_add (A B : Matrix n n R) :
    det (A + B) = ∑ s : Finset n, det (of fun i j => if j ∈ s then A i j else B i j) := by
  simp only [det_apply', add_apply, of_apply, prod_add, powerset_univ, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun σ _ => ?_
  rw [prod_ite]
  congr 3 <;> ext <;> simp

/-- A determinant is linear in each row, with the cofactors as coefficients. -/
theorem det_updateRow_eq_sum (A : Matrix n n R) (i : n) (v : n → R) :
    det (A.updateRow i v) = ∑ j, v j * A.adjugate j i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem det_updateCol_eq_sum (A : Matrix n n R) (j : n) (v : n → R) :
    det (A.updateCol j v) = ∑ i, A.adjugate j i * v i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl

theorem det_submatrix_eq_zero_of_not_injective_row (A : Matrix κ n R) {f : n → κ} (hf : ¬Injective f) :
    (A.submatrix f id).det = 0 := by
  obtain ⟨i, j, e, hij⟩ := not_injective_iff.1 hf
  exact det_zero_of_row_eq hij (funext fun k => by simp only [submatrix_apply, e])

theorem det_submatrix_eq_zero_of_not_injective_col (A : Matrix n κ R) {f : n → κ} (hf : ¬Injective f) :
    (A.submatrix id f).det = 0 :=
  (det_transpose _).symm.trans (det_submatrix_eq_zero_of_not_injective_row Aᵀ hf)

/-- A matrix with a nonzero determinant has a diagonal of nonzero entries. -/
theorem exists_perm_ne_zero_of_det_ne_zero {A : Matrix n n R} (h : A.det ≠ 0) : ∃ σ : Perm n, ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply'] at h
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i hi => hσ (by rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ i) hi, mul_zero])⟩

/-! ## Triangular matrices -/

/-- A permutation other than the identity moves some point to one that is at least as high. -/
theorem _root_.Equiv.Perm.exists_ne_and_le [LinearOrder α] {σ : Perm n} (hσ : σ ≠ 1) (b : n → α) :
    ∃ i, σ i ≠ i ∧ b i ≤ b (σ i) := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := not_forall.1 fun h => hσ (Equiv.ext h)
  obtain ⟨i, hi, least⟩ := exists_min_image {i | σ i ≠ i} b ⟨j, by simpa using hj⟩
  have hi : σ i ≠ i := by simpa using hi
  exact ⟨i, hi, least _ (by simpa using hi)⟩

/-- If every nonzero entry off the diagonal leads upwards in some ranking `b` of the indices, then the determinant is
the product of the diagonal. -/
theorem det_eq_prod_diag [LinearOrder α] {M : Matrix n n R} (b : n → α) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [det_apply', sum_eq_single_of_mem 1 (mem_univ _) fun σ _ hσ => ?_]
  · simp
  obtain ⟨i, hi, hb⟩ := Perm.exists_ne_and_le hσ b
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) (h _ _ hi hb), mul_zero]

/-! ## Singular and invertible matrices -/

section Domain

variable [IsDomain R] {M : Matrix n n R}

theorem det_ne_zero_iff_forall_mulVec : M.det ≠ 0 ↔ ∀ v, M *ᵥ v = 0 → v = 0 :=
  ⟨fun h _ => eq_zero_of_mulVec_eq_zero h, fun h hM =>
    (exists_mulVec_eq_zero_iff.2 hM).elim fun v hv => hv.1 (h v hv.2)⟩

theorem linearIndependent_rows_iff_det_ne_zero : LinearIndependent R (fun i => M i) ↔ M.det ≠ 0 := by
  rw [← det_transpose, det_ne_zero_iff_forall_mulVec, Fintype.linearIndependent_iff]
  exact forall_congr' fun v => by rw [mulVec_transpose, vecMul_eq_sum, funext_iff (f := v)]; rfl

theorem linearIndependent_cols_iff_det_ne_zero : LinearIndependent R (fun j i => M i j) ↔ M.det ≠ 0 :=
  det_transpose M ▸ linearIndependent_rows_iff_det_ne_zero (M := Mᵀ)

end Domain

section Field

variable {A : Matrix n n K}

theorem isUnit_iff_det_ne_zero : IsUnit A ↔ A.det ≠ 0 := (isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero

/-- The spectrum of a matrix over a field consists of its eigenvalues. -/
theorem mem_spectrum_iff_exists_eigenvector {μ : K} : μ ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, isUnit_iff_det_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, Algebra.algebraMap_eq_smul_one]
  exact exists_congr fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

theorem det_inv (A : Matrix n n K) : A⁻¹.det = A.det⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv]

theorem inv_eq_inv_det_smul_adjugate (A : Matrix n n K) : A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv]

/-- **Cramer's rule**. -/
theorem inv_mulVec_apply (A : Matrix n n K) (b : n → K) (j : n) : (A⁻¹ *ᵥ b) j = (A.updateCol j b).det / A.det := by
  rw [inv_eq_inv_det_smul_adjugate, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply,
    smul_eq_mul, inv_mul_eq_div]

end Field

/-- **Cramer's rule** without division. -/
theorem det_updateCol_mulVec (A : Matrix n n R) (x : n → R) (j : n) : (A.updateCol j (A *ᵥ x)).det = A.det * x j := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl

/-! ## The size of a determinant -/

section Bound

variable [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix n n R} {B : R}

theorem abs_det_le_factorial_mul_pow (h : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [← nsmul_eq_mul]
  exact det_le (abv := AbsoluteValue.abs) h

theorem abs_adjugate_le_factorial_mul_pow (hB : 1 ≤ B) (h : ∀ i j, |A i j| ≤ B) (i j : n) :
    |A.adjugate i j| ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [adjugate_apply]
  refine abs_det_le_factorial_mul_pow fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · rwa [abs_one]
  · exact abs_zero.trans_le (zero_le_one.trans hB)
  · exact h k l

end Bound

end Matrix
end Sec_9

/- === [10] List123/Background/Polynomials.lean === -/
section Sec_10

/-! # General facts about polynomials in many variables -/


open Finset MvPolynomial

namespace List123

variable {σ R : Type*}

/-- Induction on a monomial, multiplying by one variable at a time. -/
theorem exponent_induction {motive : (σ →₀ ℕ) → Prop} (zero : motive 0)
    (succ : ∀ d i, motive d → motive (d + Finsupp.single i 1)) (d : σ →₀ ℕ) : motive d := by
  induction d using Finsupp.induction with
  | zero => exact zero
  | single_add i n d _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih => rw [Finsupp.single_add, add_right_comm]; exact succ _ i ih

variable [CommRing R]

section Commuting

variable {A : Type*} [Semiring A] (φ : R →+* A) (x : σ → A) (hx : ∀ i j, x i * x j = x j * x i)
  (hφ : ∀ a i, φ a * x i = x i * φ a)

open scoped IsMulCommutative in
/-- Elements of any ring can be substituted for the variables, provided that they commute. -/
def evalCommuting : MvPolynomial σ R →+* A :=
  let S := Subsemiring.closure (Set.range φ ∪ Set.range x)
  have : IsMulCommutative S := Subsemiring.isMulCommutative_closure <| by
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩) _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
    exacts [(Commute.all a b).map φ, hφ a j, (hφ b i).symm, hx i j]
  S.subtype.comp <| eval₂Hom (φ.codRestrict S fun a => Subsemiring.subset_closure (.inl ⟨a, rfl⟩))
    fun i => ⟨x i, Subsemiring.subset_closure (.inr ⟨i, rfl⟩)⟩

@[simp] theorem evalCommuting_C (a : R) : evalCommuting φ x hx hφ (C a) = φ a := by simp [evalCommuting]

@[simp] theorem evalCommuting_X (i : σ) : evalCommuting φ x hx hφ (X i) = x i := by simp [evalCommuting]

end Commuting

/-- Adds the integer `u i` to each variable `i`. -/
def translate (u : σ → ℤ) : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C fun i => X i + (u i : MvPolynomial σ R)

@[simp] theorem translate_C (u : σ → ℤ) (a : R) : translate u (C a) = C a := eval₂_C ..

@[simp] theorem translate_X (u : σ → ℤ) (i : σ) : translate u (X i : MvPolynomial σ R) = X i + (u i : MvPolynomial σ R) :=
  eval₂_X ..

theorem translate_translate_neg (u : σ → ℤ) (p : MvPolynomial σ R) : translate u (translate (-u) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp [*]

/-- A nonempty sum of distinct variables is prime. -/
theorem prime_sum_X [IsDomain R] [UniqueFactorizationMonoid R] {I : Finset σ} (hI : I.Nonempty) :
    Prime (∑ i ∈ I, X i : MvPolynomial σ R) := by
  classical
  obtain ⟨k, hk⟩ := hI
  have one : (∑ i ∈ I, Finsupp.single i (1 : R)) k = 1 := by simp [Finsupp.single_apply, hk]
  simpa [sumSMulX] using (irreducible_sumSMulX (∑ i ∈ I, Finsupp.single i (1 : R))
    ⟨k, Finsupp.mem_support_iff.2 (one.trans_ne one_ne_zero)⟩ fun r hr => isUnit_of_dvd_one ((hr k).trans one.dvd)).prime

variable [Fintype σ]

/-- The linear polynomial with the coefficients `v`. -/
abbrev linear : (σ → R) →ₗ[R] MvPolynomial σ R := Fintype.linearCombination R X

theorem linear_apply (v : σ → R) : linear v = ∑ i, v i • X i := rfl

theorem linear_single [DecidableEq σ] (i : σ) : linear (Pi.single i (1 : R)) = X i := by simp

theorem linear_ne_zero {v : σ → R} (hv : v ≠ 0) : linear v ≠ 0 :=
  (map_ne_zero_iff _ (linearIndependent_X σ R).fintypeLinearCombination_injective).2 hv

end List123
end Sec_10

/- === [11] List123/Background/RationalFunctions.lean === -/
section Sec_11

/-!
# Rational functions and their derivatives

The field `K(y)` is a module over the ring `K[ξ]` of differential operators with constant coefficients. So `P • g` always
means the operator `P` applied to the function `g`, and `ξ v • g` is the derivative of `g` in the direction `v`.
-/


open Finset MvPolynomial

namespace List123

/-- The field `K(y)` of rational functions in the variables `σ`. It has a name of its own so that polynomials can act on it
by differentiation, and not by multiplication. -/
def RatFun (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)
deriving Field, Algebra K

/-- The ring `K[ξ]` of differential operators with constant coefficients. -/
abbrev DiffOp (σ K : Type*) [Field K] := MvPolynomial σ K

variable {σ K : Type*} [Field K]

/-- A polynomial, as a rational function. -/
def ofPoly : MvPolynomial σ K →ₐ[K] RatFun σ K := IsScalarTower.toAlgHom K _ (FractionRing (MvPolynomial σ K))

theorem ofPoly_eq_zero {p : MvPolynomial σ K} : ofPoly p = 0 ↔ p = 0 :=
  IsFractionRing.to_map_eq_zero_iff (K := FractionRing (MvPolynomial σ K))

/-! ## Partial derivatives -/

/-- A partial derivative extends from polynomials to their fractions. -/
theorem exists_partialDeriv (i : σ) :
    ∃ D : Derivation K (RatFun σ K) (RatFun σ K), ∀ p, D (ofPoly p) = ofPoly (pderiv i p) := by
  obtain ⟨D, hmul, hpoly⟩ : ∃ D : Module.End K (RatFun σ K),
      (∀ g h, D (g * h) = D g * h + g * D h) ∧ ∀ p, D (ofPoly p) = ofPoly (pderiv i p) :=
    FractionRing.exists_derivation (pderiv (R := K) i).toLinearMap fun _ _ => pderiv_mul
  exact ⟨.mk' D fun g h => by simp only [hmul, smul_eq_mul]; ring, hpoly⟩

/-- `∂ / ∂y_i`. -/
def partialDeriv (i : σ) : Derivation K (RatFun σ K) (RatFun σ K) := (exists_partialDeriv i).choose

@[simp] theorem partialDeriv_ofPoly (i : σ) (p : MvPolynomial σ K) : partialDeriv i (ofPoly p) = ofPoly (pderiv i p) :=
  (exists_partialDeriv i).choose_spec p

/-- Partial derivatives commute, because their commutator is a derivation that kills the polynomials. -/
theorem partialDeriv_comm (i k : σ) (g : RatFun σ K) :
    partialDeriv i (partialDeriv k g) = partialDeriv k (partialDeriv i g) := by
  obtain ⟨p, q, -, rfl⟩ : ∃ p q : MvPolynomial σ K, q ≠ 0 ∧ g = ofPoly p / ofPoly q := FractionRing.exists_eq_div g
  rw [← sub_eq_zero, ← Derivation.commutator_apply, Derivation.leibniz_div]
  simp [Derivation.commutator_apply, pderiv_comm i k]

/-! ## Differential operators -/

/-- The operator `P(∂)`, in which the variable `ξ_i` acts as `∂ / ∂y_i`. -/
def atPartial : DiffOp σ K →+* Module.End K (RatFun σ K) :=
  evalCommuting (algebraMap K _) (fun i => (partialDeriv i).toLinearMap) (fun i k => LinearMap.ext (partialDeriv_comm i k))
    fun a _ => Algebra.commutes a _

instance : Module (DiffOp σ K) (RatFun σ K) := Module.compHom _ atPartial

@[simp] theorem C_smul (a : K) (g : RatFun σ K) : (C a : DiffOp σ K) • g = a • g :=
  show atPartial (C a) g = _ by simp [atPartial]

theorem X_smul (i : σ) (g : RatFun σ K) : (X i : DiffOp σ K) • g = partialDeriv i g :=
  show atPartial (X i) g = _ by simp [atPartial]

instance : IsScalarTower K (DiffOp σ K) (RatFun σ K) := .of_algebraMap_smul C_smul

variable [Fintype σ]

/-- The derivative in the direction `v`. -/
abbrev ξ (v : σ → K) : DiffOp σ K := linear v

variable (v : σ → K) (g h : RatFun σ K)

theorem ξ_smul : ξ v • g = ∑ i, v i • partialDeriv i g := by simp only [linear_apply, sum_smul, smul_assoc, X_smul]

@[simp] theorem ξ_smul_one : ξ v • (1 : RatFun σ K) = 0 := by simp [ξ_smul]

theorem ξ_smul_mul : ξ v • (g * h) = ξ v • g * h + g * ξ v • h := by
  rw [add_comm, mul_comm (ξ v • g)]
  simp [ξ_smul, sum_add_distrib, mul_sum]

theorem ξ_smul_zpow (k : ℤ) : ξ v • g ^ k = k * (g ^ (k - 1) * ξ v • g) := by
  simp [ξ_smul, Derivation.leibniz_zpow, mul_sum]

theorem ξ_smul_linear (a : σ → K) : ξ v • ofPoly (linear a) = algebraMap K _ (a ⬝ᵥ v) := by
  classical
  have (i : σ) : pderiv i (linear a) = a i • 1 := by simp [linear_apply, Pi.single_apply]
  simp only [ξ_smul, partialDeriv_ofPoly, this, map_smul, map_one, dotProduct_comm a, Algebra.algebraMap_eq_smul_one]
  simp only [dotProduct, sum_smul, mul_smul]

end List123
end Sec_11

/- === [12] List123/Background/Saturation.lean === -/
section Sec_12

/-! # Membership in a submodule, up to a denominator -/

namespace List123

variable {T M ι : Type*} [CommRing T] [AddCommGroup M] [Module T M]

/-- The elements that some multiplier from `𝒟` takes into `N`. -/
def saturation (𝒟 : Submonoid T) (N : Submodule T M) : Submodule T M := (Submodule.torsion' T (M ⧸ N) 𝒟).comap N.mkQ

variable {𝒟 : Submonoid T} {N N' : Submodule T M} {g : M} {D p : T}

theorem mem_saturation : g ∈ saturation 𝒟 N ↔ ∃ D ∈ 𝒟, D • g ∈ N := by
  simp [saturation, Submodule.mem_torsion'_iff, ← Submodule.Quotient.mk_smul]

theorem le_saturation : N ≤ saturation 𝒟 N := fun _ h => mem_saturation.2 ⟨1, one_mem _, by simpa using h⟩

theorem mem_saturation_of_smul (hD : D ∈ 𝒟) (h : D • g ∈ saturation 𝒟 N) : g ∈ saturation 𝒟 N :=
  let ⟨D', hD', h⟩ := mem_saturation.1 h
  mem_saturation.2 ⟨D' * D, mul_mem hD' hD, by rwa [mul_smul]⟩

theorem saturation_le (h : N ≤ saturation 𝒟 N') : saturation 𝒟 N ≤ saturation 𝒟 N' := fun _ hg =>
  let ⟨_, hD, hg⟩ := mem_saturation.1 hg
  mem_saturation_of_smul hD (h hg)

/-- The elements that the prime `p` does not divide. -/
def primeTo (hp : Prime p) : Submonoid T := (Ideal.span {p}).primeCompl (hp := Ideal.isPrime_span_singleton_of_prime hp)

theorem mem_primeTo {hp : Prime p} : D ∈ primeTo hp ↔ ¬ p ∣ D := Ideal.mem_span_singleton.not

variable [Fintype ι] {s : ι → M}

/-- A number that can be written both with denominator 2 and with denominator 3 is an integer. Likewise for the span of
independent elements, given one denominator `p` and another that `p` does not divide. -/
theorem mem_span_of_two_denominators (hs : LinearIndependent T s) (hp : Prime p) (hcancel : ∀ g : M, p • g = 0 → g = 0)
    (h : p • g ∈ Submodule.span T (Set.range s)) (h' : g ∈ saturation (primeTo hp) (Submodule.span T (Set.range s))) :
    g ∈ Submodule.span T (Set.range s) := by
  obtain ⟨D, hD, h'⟩ := mem_saturation.1 h'
  rw [Submodule.mem_span_range_iff_exists_fun] at h h' ⊢
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  -- The two expressions for `D p g` have equal coefficients.
  have same := Fintype.linearIndependent_iffₛ.1 hs (fun r => D * P r) (fun r => p * P' r) <| by
    simp only [mul_smul, ← Finset.smul_sum, hP, hP', smul_comm D p g]
  choose Q hQ using fun r => (hp.dvd_or_dvd ⟨_, same r⟩).resolve_left (mem_primeTo.1 hD)
  refine ⟨Q, sub_eq_zero.1 (hcancel _ ?_)⟩
  simp only [smul_sub, ← hP, hQ, Finset.smul_sum, mul_smul, sub_self]

end List123
end Sec_12

/- === [13] List123/Identity/Flats.lean === -/
section Sec_13

/-!
# Flats and bases of a family of linear forms

Most of Section 5 makes no distinction between the variables and the rows, and works for any spanning family of nonzero
forms. A flat is the set of all the forms in the span of some of them. Equivalently, as in Section 3, it is the set of all
the forms that vanish on some subspace.
-/


open Finset
open Submodule (span)

namespace List123

/-- A family of nonzero linear forms in the variables `σ`, indexed by `E`, that spans all the linear forms. -/
class Arrangement (K σ : outParam Type*) (E : Type*) [Field K] [Fintype σ] where
  /-- The coefficients of the form `e`. Its value at the point `v` is `f e ⬝ᵥ v`. -/
  f : E → σ → K
  f_ne_zero : ∀ e, f e ≠ 0
  spans : span K (Set.range f) = ⊤

export Arrangement (f)

variable {K σ E : Type*} [Field K] [Fintype σ] [Arrangement K σ E] {B C X : Finset E} {e x : E} {v : σ → K}

/-- All the forms of `C` vanish at `v`. -/
def Vanishes (C : Finset E) (v : σ → K) : Prop := ∀ e ∈ C, f e ⬝ᵥ v = 0

theorem Vanishes.subset (h : Vanishes B v) (hC : C ⊆ B) : Vanishes C v := fun e he => h e (hC he)

theorem vanishes_iff_mem_perp : Vanishes C v ↔ v ∈ (span K (f '' (C : Set E))).perp := by
  simp [Submodule.mem_perp_span, Vanishes]

/-- The forms of `B` are linearly independent. -/
abbrev Independent (B : Finset E) : Prop := LinearIndepOn K f (B : Set E)

/-! ## Flats -/

section
variable [Fintype E]

open Classical in
/-- The flat spanned by `C`. -/
def flat (C : Finset E) : Finset E := {e | f e ∈ span K (f '' (C : Set E))}

theorem mem_flat_iff_mem_span : e ∈ flat C ↔ f e ∈ span K (f '' (C : Set E)) := by simp [flat]

/-- It consists of the forms that vanish wherever those of `C` do. -/
theorem mem_flat : e ∈ flat C ↔ ∀ v, Vanishes C v → f e ⬝ᵥ v = 0 := by
  simp only [vanishes_iff_mem_perp, ← Submodule.mem_perp', Submodule.perp_perp, mem_flat_iff_mem_span]

theorem subset_flat : C ⊆ flat C := fun e he => mem_flat.2 fun _ h => h e he

theorem vanishes_flat : Vanishes (flat C) v ↔ Vanishes C v :=
  ⟨fun h => h.subset subset_flat, fun h _ he => mem_flat.1 he v h⟩

/-- `B` is a basis of the flat `X`. -/
structure IsBasisOf (X B : Finset E) : Prop where
  independent : Independent B
  flat_eq : flat B = X

/-- `B` is a basis of all the linear forms. -/
abbrev IsBasis (B : Finset E) : Prop := IsBasisOf univ B

theorem IsBasis.mem_flat (hB : IsBasis B) (e : E) : e ∈ flat B := hB.flat_eq ▸ mem_univ e

theorem IsBasis.span_eq_top (hB : IsBasis B) : span K (f '' (B : Set E)) = ⊤ := by
  rw [eq_top_iff, ← Arrangement.spans (E := E), Submodule.span_le, Set.range_subset_iff]
  exact fun e => mem_flat_iff_mem_span.1 (hB.mem_flat e)

theorem IsBasis.card_eq (hB : IsBasis B) : #B = Fintype.card σ := by
  have := finrank_span_eq_card hB.independent.linearIndependent
  rw [← Set.image_eq_range, hB.span_eq_top] at this
  simpa using this.symm

end

/-! ## Dual vectors -/

variable [DecidableEq E]

theorem vanishes_insert : Vanishes (insert e C) v ↔ f e ⬝ᵥ v = 0 ∧ Vanishes C v := by simp [Vanishes]

/-- Two zeros of `C` combine to a zero of one more form. -/
theorem Vanishes.eliminate {v' : σ → K} (h : Vanishes C v) (h' : Vanishes C v') (e : E) :
    Vanishes (insert e C) ((f e ⬝ᵥ v) • v' - (f e ⬝ᵥ v') • v) :=
  vanishes_insert.2 ⟨by simp [mul_comm], fun x hx => by simp [h x hx, h' x hx]⟩

protected theorem Independent.erase (hB : Independent B) (x : E) : Independent (B.erase x) :=
  hB.mono (coe_subset.2 (erase_subset x B))

/-- Each of some independent forms is `1` at a point where the others vanish. -/
theorem Independent.exists_dual (hB : Independent B) (hx : x ∈ B) : ∃ v, Vanishes (B.erase x) v ∧ f x ⬝ᵥ v = 1 := by
  simpa only [vanishes_iff_mem_perp, coe_erase] using Submodule.exists_mem_perp_dotProduct_eq_one (hB.notMem_span hx)

/-- Such a point. For a basis `B` these are the dual basis, and `dual B x` is the paper's `v_C` for `C = B - x`. -/
def dual (B : Finset E) (x : E) : σ → K := Classical.epsilon fun v => Vanishes (B.erase x) v ∧ f x ⬝ᵥ v = 1

theorem Independent.vanishes_dual (hB : Independent B) (hx : x ∈ B) : Vanishes (B.erase x) (dual B x) :=
  (Classical.epsilon_spec (hB.exists_dual hx)).1

theorem Independent.apply_dual (hB : Independent B) (he : e ∈ B) (hx : x ∈ B) :
    f e ⬝ᵥ dual B x = if e = x then 1 else 0 := by
  split_ifs with h
  · exact h ▸ (Classical.epsilon_spec (hB.exists_dual hx)).2
  · exact hB.vanishes_dual hx e (mem_erase.2 ⟨h, he⟩)

theorem Independent.vanishes_sub (hB : Independent B) (v : σ → K) : Vanishes B (v - ∑ x ∈ B, (f x ⬝ᵥ v) • dual B x) := by
  intro e he
  simp +contextual [dotProduct_sum, hB.apply_dual he, he]

variable [Fintype E]

/-- The dual vectors give the coefficients of a form of the flat spanned by `B`. -/
theorem Independent.expand (hB : Independent B) (he : e ∈ flat B) : f e = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • f x := by
  classical
  ext i
  simpa [dotProduct_sum, sub_eq_zero, mul_comm] using mem_flat.1 he _ (hB.vanishes_sub (Pi.single i 1))

/-- The forms of a basis are coordinates. -/
theorem IsBasis.sum_dual (hB : IsBasis B) (v : σ → K) : ∑ x ∈ B, (f x ⬝ᵥ v) • dual B x = v := by
  symm
  simpa [vanishes_iff_mem_perp, hB.span_eq_top, sub_eq_zero] using hB.independent.vanishes_sub v

/-! ## Exchange -/

/-- A basis of the flat spanned by `B - x` is completed to one of the flat spanned by `B` by any form that lies in the second
flat and not in the first. -/
theorem IsBasisOf.complete (hC : IsBasisOf (flat (B.erase x)) C) (hx : x ∈ B) (he : e ∈ flat B)
    (he' : e ∉ flat (B.erase x)) : IsBasisOf (flat B) (insert e C) where
  independent := by
    rw [← hC.flat_eq, mem_flat_iff_mem_span] at he'
    simpa only [Independent, coe_insert] using hC.independent.insert he'
  flat_eq := by
    have exchange : x ∈ flat (insert e (B.erase x)) := by
      rw [← insert_erase hx] at he
      simp only [mem_flat_iff_mem_span, coe_insert, Set.image_insert_eq] at he he' ⊢
      exact mem_span_insert_exchange he he'
    suffices ∀ v, Vanishes (insert e C) v ↔ Vanishes B v by ext; simp only [mem_flat, this]
    intro v
    rw [vanishes_insert, ← vanishes_flat, hC.flat_eq, vanishes_flat]
    exact ⟨fun h => insert_erase hx ▸ vanishes_insert.2 ⟨mem_flat.1 exchange v (vanishes_insert.2 h), h.2⟩,
      fun h => ⟨mem_flat.1 he _ h, h.subset (erase_subset _ _)⟩⟩

theorem IsBasis.exchange (hB : IsBasis B) (hx : x ∈ B) (he : f e ⬝ᵥ dual B x ≠ 0) : IsBasis (insert e (B.erase x)) := by
  rw [IsBasis, ← hB.flat_eq]
  exact .complete ⟨hB.independent.erase x, rfl⟩ hx (hB.mem_flat e)
    fun h => he (List123.mem_flat.1 h _ (hB.independent.vanishes_dual hx))

end List123
end Sec_13

/- === [14] List123/Identity/Fractions.lean === -/
section Sec_14

/-! # The fractions `f^u / f_C` and their derivatives -/


open Finset

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Arrangement K σ E] {B C : Finset E} {e x : E} {v : σ → K}

/-- The form `f_e`, as a rational function. -/
def form (e : E) : RatFun σ K := ofPoly (linear (f e))

@[simp] theorem form_ne_zero (e : E) : form e ≠ 0 := mt ofPoly_eq_zero.1 (linear_ne_zero (Arrangement.f_ne_zero e))

/-- The logarithmic derivative `f_e(v) / f_e`. It is the value of the paper's `ω_e` on the vector `v`. -/
def dlog (e : E) (v : σ → K) : RatFun σ K := algebraMap K _ (f e ⬝ᵥ v) / form e

theorem ξ_smul_form (v : σ → K) (e : E) : ξ v • form e = algebraMap K _ (f e ⬝ᵥ v) := ξ_smul_linear v (f e)

theorem ξ_smul_form_zpow (v : σ → K) (e : E) (k : ℤ) : ξ v • form e ^ k = k * dlog e v * form e ^ k := by
  rw [ξ_smul_zpow, ξ_smul_form, zpow_sub_one₀ (form_ne_zero e), dlog]
  ring

variable [Fintype E]

/-- `f^u`, with an integer exponent for each form. -/
def power (u : E → ℤ) : RatFun σ K := ∏ e, form e ^ u e

@[simp] theorem power_zero : power (0 : E → ℤ) = 1 := by simp [power]

theorem power_add (u u' : E → ℤ) : power (u + u') = power u * power u' := by
  simp [power, zpow_add₀, prod_mul_distrib]

theorem ξ_smul_power (v : σ → K) (u : E → ℤ) : ξ v • power u = (∑ e, u e * dlog e v) * power u := by
  classical
  unfold power
  induction (univ : Finset E) using Finset.induction_on with
  | empty => simp
  | insert e s he ih => rw [prod_insert he, sum_insert he, ξ_smul_mul, ξ_smul_form_zpow, ih]; ring

/-- `f^u / f_C`. -/
def frac (u : E → ℤ) (C : Finset E) : RatFun σ K := power u / ∏ e ∈ C, form e

theorem power_mul_frac (u' u : E → ℤ) (C : Finset E) : power u' * frac u C = frac (u + u') C := by
  rw [frac, frac, power_add]; ring

theorem frac_zero_ne_zero (C : Finset E) : frac 0 C ≠ 0 := by simp [frac, prod_eq_zero_iff]

variable [DecidableEq E]

/-- The unit vector `ε_e`. -/
abbrev ε (e : E) : E → ℤ := Pi.single e 1

@[simp] theorem power_ε (e : E) : power (ε e) = form e := by
  rw [power, prod_eq_single e] <;> simp +contextual

theorem frac_add_ε (u : E → ℤ) (e : E) (C : Finset E) : frac (u + ε e) C = form e * frac u C := by
  rw [← power_mul_frac, power_ε]

theorem frac_erase (u : E → ℤ) (hx : x ∈ B) : frac u (B.erase x) = form x * frac u B := by
  rw [frac, frac, ← mul_prod_erase B _ hx, ← mul_div_assoc, mul_div_mul_left _ _ (form_ne_zero x)]

theorem frac_eq_insert (u : E → ℤ) (he : e ∉ C) : frac u C = form e * frac u (insert e C) := by
  rw [← frac_erase u (mem_insert_self e C), erase_insert he]

theorem frac_eq_power (u : E → ℤ) (C : Finset E) : frac u C = power fun e => u e - if e ∈ C then 1 else 0 := by
  have : ∏ e ∈ C, form e = power fun e => if e ∈ C then 1 else 0 := by
    rw [power, ← prod_subset (subset_univ C)] <;> simp +contextual
  rw [frac, div_eq_iff (by simp [prod_eq_zero_iff]), this, ← power_add]
  exact congrArg power (funext fun e => by simp)

theorem dlog_mul_frac (u : E → ℤ) (hv : Vanishes C v) (e : E) :
    dlog e v * frac u C = (f e ⬝ᵥ v) • frac u (insert e C) := by
  by_cases he : e ∈ C
  · simp [dlog, hv e he]
  · rw [frac_eq_insert u he, dlog, ← mul_assoc, div_mul_cancel₀ _ (form_ne_zero e), Algebra.smul_def]

/-- The derivative of a fraction, in a direction along which its denominator is constant. -/
theorem ξ_smul_frac (u : E → ℤ) (hv : Vanishes C v) : ξ v • frac u C = (∑ e, u e * dlog e v) * frac u C := by
  rw [frac_eq_power, ξ_smul_power]
  refine congrArg (· * _) (sum_congr rfl fun e _ => ?_)
  by_cases he : e ∈ C
  · simp [dlog, hv e he]
  · simp [he]

/-- Writing `f_e` in terms of `B` expresses `f_e / f_B` by fractions with one form fewer in the denominator. -/
theorem form_mul_frac (u : E → ℤ) (hB : Independent B) (he : e ∈ flat B) :
    form e * frac u B = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • frac u (B.erase x) := by
  have : form e = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • form x := by
    simpa only [form, map_sum, map_smul] using congrArg (fun a => ofPoly (linear a)) (hB.expand he)
  rw [this, sum_mul]
  exact sum_congr rfl fun x hx => by rw [frac_erase u hx, Algebra.smul_mul_assoc]

/-- The same, divided by `f_e`. -/
theorem partial_fractions (u : E → ℤ) (hB : Independent B) (he : e ∈ flat B) :
    ∑ x ∈ B, dlog e (dual B x) * frac u (B.erase x) = frac u B := by
  refine mul_left_cancel₀ (form_ne_zero e) ?_
  rw [form_mul_frac u hB he, mul_sum]
  exact sum_congr rfl fun x _ => by rw [dlog, ← mul_assoc, mul_div_cancel₀ _ (form_ne_zero e), Algebra.smul_def]

/-- In the coordinates given by `B`, a monomial is differentiated as usual. -/
theorem ξ_dual_smul_power (hB : Independent B) (hx : x ∈ B) {u : E → ℤ} (hu : ∀ e ∉ B, u e = 0) :
    ξ (dual B x) • power u = (u x : K) • power (u - ε x) := by
  have : power u = form x * power (u - ε x) := by rw [← power_ε, ← power_add, add_sub_cancel]
  rw [ξ_smul_power, sum_eq_single_of_mem x (mem_univ x), this]
  · simp [dlog, hB.apply_dual hx hx, Algebra.smul_def, mul_assoc]
  · intro e _ hex
    by_cases he : e ∈ B
    · simp [dlog, hB.apply_dual he hx, hex]
    · simp [hu e he]

end List123
end Sec_14

/- === [15] List123/Identity/Parameters.lean === -/
section Sec_15

/-!
# Parameters (Section 5.1)

We add an indeterminate `λ_e` to each exponent. An element `g` of `M = K(y)[λ]` stands for `f^λ g`, so it is differentiated by
`∇_v`, and `M` is a module over `T = K[ξ][λ]`. In both rings, `param e` is `λ_e` and `const` makes an element without parameters.
-/


open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

/-- `M = K(y)[λ]`. -/
abbrev ParamFun (E σ K : Type*) [Field K] := MvPolynomial E (RatFun σ K)

/-- `T = K[ξ][λ]`. -/
abbrev ParamOp (E σ K : Type*) [Field K] := MvPolynomial E (DiffOp σ K)

variable {K σ E : Type*} [Field K] [Fintype σ]

/-! ## Plain derivatives, which treat the parameters as constants -/

/-- `∂_v` on `M`. -/
def plainDeriv (v : σ → K) (g : ParamFun E σ K) : ParamFun E σ K := ξ v • g

section
variable (v : σ → K) (g h : ParamFun E σ K)

@[simp] theorem plainDeriv_add : plainDeriv v (g + h) = plainDeriv v g + plainDeriv v h := smul_add ..

@[simp] theorem plainDeriv_sum {ι : Type*} (s : Finset ι) (g : ι → ParamFun E σ K) :
    plainDeriv v (∑ i ∈ s, g i) = ∑ i ∈ s, plainDeriv v (g i) := smul_sum

@[simp] theorem plainDeriv_mul : plainDeriv v (g * h) = plainDeriv v g * h + g * plainDeriv v h := by
  classical
  exact MvPolynomial.ext _ _ fun d => by
    simp only [plainDeriv, coeff_add, coeff_smul, coeff_mul, smul_sum, ξ_smul_mul, sum_add_distrib]

@[simp] theorem plainDeriv_const (s : RatFun σ K) : plainDeriv v (const s : ParamFun E σ K) = const (ξ v • s) :=
  smul_monomial _

@[simp] theorem plainDeriv_param (e : E) : plainDeriv v (param e : ParamFun E σ K) = 0 :=
  (smul_monomial _).trans (by simp)

@[simp] theorem plainDeriv_intCast (k : ℤ) : plainDeriv v (k : ParamFun E σ K) = 0 := by
  rw [← map_intCast (const (σ := E) (R := RatFun σ K)), plainDeriv_const, ← zsmul_one, smul_comm]; simp

end

variable [Arrangement K σ E]

/-! ## The operators `∇_v` -/

/-- The logarithmic derivative of `∏_{e ∈ X} f_e ^ (λ_e + u_e)`. It is the value of the paper's `θ_X` on the vector `v`. -/
def θ (u : E → ℤ) (X : Finset E) (v : σ → K) : ParamFun E σ K :=
  ∑ e ∈ X, (param e + (u e : ParamFun E σ K)) * const (dlog e v)

theorem plainDeriv_θ_comm (u : E → ℤ) (X : Finset E) (v v' : σ → K) :
    plainDeriv v (θ u X v') = plainDeriv v' (θ u X v) := by
  have (e : E) (v v' : σ → K) : ξ v • dlog e v' = -(dlog e v * dlog e v') := by
    have h : dlog e v' = (f e ⬝ᵥ v') • form e ^ (-1 : ℤ) := by simp [dlog, Algebra.smul_def, div_eq_mul_inv]
    rw [h, smul_comm, ξ_smul_form_zpow]; simp
  simp [θ, this, mul_comm (dlog _ v)]

variable [Fintype E]

/-- `∇_v g = f^(-λ) ∂_v (f^λ g)`. -/
def nabla (v : σ → K) : Module.End K (ParamFun E σ K) where
  toFun g := plainDeriv v g + θ 0 univ v * g
  map_add' g h := by rw [plainDeriv_add]; ring
  map_smul' a g := by rw [plainDeriv, plainDeriv, smul_comm (ξ v) a, Algebra.mul_smul_comm, ← smul_add]; rfl

theorem nabla_apply (v : σ → K) (g : ParamFun E σ K) : nabla v g = plainDeriv v g + θ 0 univ v * g := rfl

theorem nabla_sum {ι : Type*} (s : Finset ι) (a : ι → K) (v : ι → σ → K) (g : ParamFun E σ K) :
    nabla (∑ i ∈ s, a i • v i) g = ∑ i ∈ s, a i • nabla (v i) g := by
  have : θ 0 (univ : Finset E) (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • θ 0 univ (v i) := by
    simp only [θ, smul_sum, sum_comm (s := s), dlog, dotProduct_sum, map_sum, sum_div, mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, map_mul, mul_div_assoc, map_mul, mul_left_comm, Algebra.smul_def]; rfl
  simp only [nabla_apply, this, plainDeriv, ξ, map_sum, map_smul, sum_smul, smul_assoc, smul_add, sum_add_distrib,
    sum_mul, Algebra.smul_mul_assoc (R := K)]

theorem commute_nabla (v v' : σ → K) : Commute (nabla (E := E) v) (nabla v') := LinearMap.ext fun g => by
  have : plainDeriv v (plainDeriv v' g) = plainDeriv v' (plainDeriv v g) := smul_comm ..
  simp only [Module.End.mul_apply, nabla_apply, plainDeriv_add, plainDeriv_mul]
  linear_combination this + g * plainDeriv_θ_comm 0 (univ : Finset E) v v'

/-! ## The action of `T` on `M` -/

open Classical in
/-- The operator `P(∇)`. -/
def atNabla : DiffOp σ K →+* Module.End K (ParamFun E σ K) :=
  evalCommuting (algebraMap K _) (fun i => nabla (Pi.single i 1)) (fun _ _ => (commute_nabla ..).eq)
    fun a _ => Algebra.commutes a _

theorem atNabla_ξ (v : σ → K) (g : ParamFun E σ K) : atNabla (ξ v) g = nabla v g := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' v, nabla_sum]
  rw [ξ, linear_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [← C_mul', map_mul, atNabla, evalCommuting_C, evalCommuting_X]; rfl

theorem commute_atNabla (P : DiffOp σ K) (e : E) : Commute (atNabla P) (LinearMap.mulLeft K (param e : ParamFun E σ K)) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [atNabla, evalCommuting_C]; exact Algebra.commutes a _
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | mul_X P i hP => rw [map_mul]; exact hP.mul_left (LinearMap.ext fun g => by simp [atNabla, nabla_apply]; ring)

/-- The operators `∇_v` and the multiplications by the `λ_e` all commute, so `T` acts on `M`. -/
def paramAction : ParamOp E σ K →+* Module.End K (ParamFun E σ K) :=
  evalCommuting atNabla (fun e => LinearMap.mulLeft K (param e)) (fun _ _ => LinearMap.ext fun _ => mul_left_comm ..)
    fun P e => (commute_atNabla P e).eq

instance (priority := high) : SMul (ParamOp E σ K) (ParamFun E σ K) := ⟨fun P g => paramAction P g⟩

instance (priority := high) : Module (ParamOp E σ K) (ParamFun E σ K) :=
  { Module.compHom _ (paramAction (E := E)) with toSMul := inferInstance }

section
variable (g : ParamFun E σ K)

theorem smul_eq_paramAction (P : ParamOp E σ K) : P • g = paramAction P g := rfl

theorem const_const_smul (a : K) : (const (const a) : ParamOp E σ K) • g = const (algebraMap K _ a) * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_C, atNabla, evalCommuting_C]
  exact Algebra.smul_def a g

theorem param_smul (e : E) : (param e : ParamOp E σ K) • g = param e * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_X, LinearMap.mulLeft_apply]

theorem const_ξ_smul (v : σ → K) : (const (ξ v) : ParamOp E σ K) • g = plainDeriv v g + θ 0 univ v * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_C, atNabla_ξ, nabla_apply]

theorem intCast_smul (k : ℤ) : (k : ParamOp E σ K) • g = k * g := by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]

end

/-- An additive map that respects the action of the scalars, the `λ_e` and the `∇_v` respects the action of all of `T`. -/
theorem map_smul_of_generators {T N : Type*} [CommRing T] [AddCommGroup N] [Module T N] (τ : ParamOp E σ K →+* T)
    (S : ParamFun E σ K → N) (hadd : ∀ g h, S (g + h) = S g + S h)
    (hconst : ∀ a g, S (const (algebraMap K _ a) * g) = τ (const (const a)) • S g)
    (hparam : ∀ e g, S (param e * g) = τ (param e) • S g)
    (hnabla : ∀ v g, S (plainDeriv v g + θ 0 univ v * g) = τ (const (ξ v)) • S g)
    (P : ParamOp E σ K) (g : ParamFun E σ K) : S (P • g) = τ P • S g := by
  classical
  induction P using MvPolynomial.induction_on generalizing g with
  | add P Q hP hQ => rw [map_add, add_smul, add_smul, hadd, hP, hQ]
  | mul_X P e hP => rw [map_mul, mul_smul, mul_smul, hP, param_smul, hparam]
  | C P =>
    induction P using MvPolynomial.induction_on generalizing g with
    | C a => rw [const_const_smul, hconst]
    | add P Q hP hQ => rw [map_add, map_add, add_smul, add_smul, hadd, hP, hQ]
    | mul_X P i hP => rw [map_mul, map_mul, mul_smul, mul_smul, hP, ← linear_single, const_ξ_smul, hnabla]

/-- The substitution `λ = 0` takes `∇` to `∂`. -/
theorem constantCoeff_smul (P : ParamOp E σ K) (g : ParamFun E σ K) :
    constantCoeff (P • g) = constantCoeff P • constantCoeff g :=
  map_smul_of_generators constantCoeff constantCoeff (map_add _) (by simp [Algebra.smul_def]) (by simp)
    (fun v g => by simp [θ]; exact coeff_smul ..) P g

/-- The shift `g(λ, y) ↦ f^u g(λ + u, y)`. -/
def shift (u : E → ℤ) (g : ParamFun E σ K) : ParamFun E σ K := const (power u) * translate u g

/-- The shift commutes with every `∇_v`, and turns `λ_e` into `λ_e + u_e`. -/
theorem shift_smul (u : E → ℤ) (P : ParamOp E σ K) (g : ParamFun E σ K) :
    shift u (P • g) = translate u P • shift u g := by
  refine map_smul_of_generators (translate u) (shift u) (by simp [shift, mul_add]) (fun a g => ?_) (fun e g => ?_)
    (fun v g => ?_) P g
  · simp only [shift, map_mul, translate_C, const_const_smul]; ring
  · simp only [shift, map_mul, translate_X, add_smul, param_smul, intCast_smul]; ring
  have hderiv : translate u (plainDeriv v g) = plainDeriv v (translate u g) := by
    induction g using MvPolynomial.induction_on <;> simp [*]
  have hθ : translate u (θ 0 univ v) = θ 0 univ v + const (∑ e, u e * dlog e v) := by
    simp [θ, add_mul, sum_add_distrib]
  simp only [shift, map_add, map_mul, translate_C, const_ξ_smul, plainDeriv_mul, plainDeriv_const, ξ_smul_power, hderiv, hθ]
  ring

variable [DecidableEq E]

/-- **Equation (5.1)**, for any exponents `u`. -/
theorem nabla_frac (u : E → ℤ) {C : Finset E} {v : σ → K} (hv : Vanishes C v) :
    (const (ξ v) : ParamOp E σ K) • (const (frac u C) : ParamFun E σ K) = θ u univ v * const (frac u C) := by
  rw [const_ξ_smul, plainDeriv_const, ξ_smul_frac u hv, map_mul, ← add_mul]
  simp [θ, add_mul, sum_add_distrib, add_comm]

/-- `M_u`, the submodule generated by the fractions `f^u / f_B`. -/
def generated (u : E → ℤ) : Submodule (ParamOp E σ K) (ParamFun E σ K) :=
  Submodule.span _ {const (frac u B) | (B) (_ : IsBasis B)}

theorem IsBasis.frac_mem {B : Finset E} (hB : IsBasis B) (u : E → ℤ) : const (frac u B) ∈ generated u :=
  Submodule.subset_span ⟨B, hB, rfl⟩

theorem generated_le {u : E → ℤ} {W : Submodule (ParamOp E σ K) (ParamFun E σ K)}
    (h : ∀ B, IsBasis B → const (frac u B) ∈ W) : generated u ≤ W :=
  Submodule.span_le.2 fun _ ⟨B, hB, hg⟩ => hg ▸ h B hB

omit [DecidableEq E] in
theorem const_smul_mem {W : Submodule (ParamOp E σ K) (ParamFun E σ K)} {a : K} {s : RatFun σ K}
    (h : a ≠ 0 → const s ∈ W) : const (a • s) ∈ W := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Algebra.smul_def, map_mul, ← const_const_smul]; exact W.smul_mem _ (h ha)

end List123
end Sec_15

/- === [16] List123/Identity/BrionVergne.lean === -/
section Sec_16

/-!
# The theorem of Brion and Vergne

Some of the fractions `1 / f_B` span all of them and are linearly independent together with all their derivatives.

The paper proves this by iterated residues. Here we take the bases without broken circuits. The derivatives of `1 / f_B` are
reciprocals of monomials in the forms of `B`, and among finitely many such reciprocals, one is larger than all the others
far out along a suitable curve.
-/


open Finset

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E] {B : Finset E}

/-- A numbering of the forms. -/
def position (e : E) : Fin (Fintype.card E) := Fintype.equivFin E e

/-- A basis has no broken circuit if no form is a combination of the members that come before that form. -/
structure NoBrokenCircuit (B : Finset E) : Prop where
  isBasis : IsBasis B
  exists_later : ∀ e, ∃ x ∈ B, position e ≤ position x ∧ f e ⬝ᵥ dual B x ≠ 0

variable (E) in
/-- The paper's bases `B_1, …, B_d`. -/
def StandardBasis := {B : Finset E // NoBrokenCircuit B}

open Classical in
instance : Fintype (StandardBasis E) := Subtype.fintype _

/-- A broken circuit lets us trade a basis for later ones, so the standard fractions span all the others. -/
theorem IsBasis.frac_mem_span (hB : IsBasis B) (u : E → ℤ) :
    frac u B ∈ Submodule.span K (Set.range fun r : StandardBasis E => frac u r.1) := by
  induction hn : ∑ x ∈ B, (Fintype.card E - position x) using Nat.strong_induction_on generalizing B with | _ n ih
  by_cases h : ∀ e, ∃ x ∈ B, position e ≤ position x ∧ f e ⬝ᵥ dual B x ≠ 0
  · exact Submodule.subset_span ⟨⟨B, hB, h⟩, rfl⟩
  push Not at h
  obtain ⟨e, he⟩ := h
  rw [← partial_fractions u hB.independent (hB.mem_flat e)]
  refine sum_mem fun x hx => ?_
  rw [dlog_mul_frac u (hB.independent.vanishes_dual hx)]
  by_cases hex : f e ⬝ᵥ dual B x = 0
  · simp [hex]
  refine Submodule.smul_mem _ _ (ih _ ?_ (hB.exchange hx hex) rfl)
  rw [← hn, sum_insert fun h => hex (hB.independent.vanishes_dual hx e h), ← add_sum_erase B _ hx]
  have := mt (he x hx) hex
  omega

/-- On the curve where each form `x` of `B` is `t ^ weight x`, every form has a degree at least as large as its weight. -/
private theorem NoBrokenCircuit.exists_curve (hB : NoBrokenCircuit B) {weight : E → ℕ}
    (hweight : ∀ e x, weight e ≤ weight x ↔ position e ≤ position x) :
    ∃ γ : MvPolynomial σ K →ₐ[K] Polynomial K,
      (∀ e, weight e ≤ (γ (linear (f e))).natDegree) ∧ ∀ e ∈ B, (γ (linear (f e))).natDegree = weight e := by
  let γ := MvPolynomial.aeval (R := K) fun i => ∑ x ∈ B, dual B x i • (Polynomial.X : Polynomial K) ^ weight x
  have hγ (e : E) : γ (linear (f e)) = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • Polynomial.X ^ weight x := by
    simp only [γ, linear_apply, map_sum, map_smul, MvPolynomial.aeval_X, smul_sum, dotProduct, sum_smul, mul_smul]
    exact sum_comm
  refine ⟨γ, fun e => ?_, fun e he => by simp +contextual [hγ, hB.isBasis.independent.apply_dual he, he]⟩
  obtain ⟨x, hx, hex, hne⟩ := hB.exists_later e
  have (y : E) : weight x = weight y ↔ x = y := by
    rw [le_antisymm_iff, hweight, hweight, ← le_antisymm_iff]; exact (Fintype.equivFin E).injective.eq_iff
  exact ((hweight e x).2 hex).trans <| Polynomial.le_natDegree_of_ne_zero <| by
    simpa [hγ, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, this, hx] using hne

omit [DecidableEq E] in
/-- Finitely many monomials have different weights when the forms are weighted by the powers of a large number. -/
private theorem exists_weight {ι : Type*} (s : Finset ι) (α : ι → E → ℕ) :
    ∃ weight : E → ℕ, (∀ e, 0 < weight e) ∧ (∀ e x, weight e ≤ weight x ↔ position e ≤ position x) ∧
      ∀ i ∈ s, ∀ k ∈ s, ∑ e, α i e * weight e = ∑ e, α k e * weight e → α i = α k := by
  obtain ⟨N, hN, hα⟩ : ∃ N, 1 < N ∧ ∀ i ∈ s, ∀ e, α i e < N :=
    ⟨(s.sup fun i => univ.sup (α i)) + 2, by omega, fun i hi e => by
      have := (le_sup (f := α i) (mem_univ e)).trans (le_sup (f := fun i => univ.sup (α i)) hi); omega⟩
  refine ⟨fun e => N ^ (position e).1, fun e => Nat.pow_pos (by omega), fun e x => Nat.pow_le_pow_iff_right hN, ?_⟩
  refine fun i hi k hk h => funext fun e => ?_
  -- The exponents are the digits of the weight.
  let digits (i) (hi : i ∈ s) (p) : Fin N := ⟨α i ((Fintype.equivFin E).symm p), hα i hi _⟩
  have : digits i hi = digits k hk := finFunctionFinEquiv.injective <| Fin.ext <| by
    simpa [digits, ← (Fintype.equivFin E).sum_comp, position] using h
  simpa [digits] using congrFun this (Fintype.equivFin E e)

/-- The reciprocals of distinct monomials are linearly independent, if each uses the forms of one standard basis. -/
theorem linearIndependent_reciprocals {ι : Type*} {α : ι → E → ℕ} (hα : α.Injective)
    (hB : ∀ i, ∃ B, NoBrokenCircuit B ∧ ∀ e ∉ B, α i e = 0) : LinearIndependent K fun i => power fun e => -α i e := by
  refine linearIndependent_iff.2 fun c hc => by_contra fun hne => ?_
  -- Take the lightest monomial of a relation, and the curve that belongs to its basis.
  obtain ⟨weight, hpos, hweight, hdistinct⟩ := exists_weight c.support α
  obtain ⟨k, hk, hlightest⟩ := c.support.exists_min_image (fun i => ∑ e, α i e * weight e) (by simpa using hne)
  obtain ⟨B, hB, hkB⟩ := hB k
  obtain ⟨γ, hle, heq⟩ := hB.exists_curve hweight
  have hγ (e : E) : γ (linear (f e)) ≠ 0 := fun h => (hpos e).not_ge (by simpa [h] using hle e)
  -- Clear the denominators.
  obtain ⟨N, hN⟩ : ∃ N : E → ℕ, ∀ i ∈ c.support, ∀ e, α i e ≤ N e := ⟨_, fun i hi e => le_sup (f := (α · e)) hi⟩
  let p (i) : MvPolynomial σ K := ∏ e, linear (f e) ^ (N e - α i e)
  have hp : ∑ i ∈ c.support, c i • p i = 0 := ofPoly_eq_zero.1 <| by
    rw [← mul_zero (power fun e => N e), ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Algebra.mul_smul_comm, ← power_add, map_smul, map_prod]
    refine congrArg _ (prod_congr rfl fun e _ => ?_)
    rw [map_pow, ← zpow_natCast, Nat.cast_sub (hN i hi e)]; rfl
  -- On the curve, the term of the lightest monomial has a higher degree than all the others.
  have hdegree (i) (hi : i ∈ c.support) : (γ (p i)).natDegree + ∑ e, α i e * (γ (linear (f e))).natDegree =
      ∑ e, N e * (γ (linear (f e))).natDegree := by
    rw [map_prod, Polynomial.natDegree_prod _ _ fun e _ => by simp [hγ], ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [map_pow, Polynomial.natDegree_pow, ← add_mul, Nat.sub_add_cancel (hN i hi e)]
  have hlt (i) (hi : i ∈ c.support) (hik : i ≠ k) : (γ (p i)).natDegree < (γ (p k)).natDegree := by
    have : ∑ e, α k e * (γ (linear (f e))).natDegree < ∑ e, α i e * (γ (linear (f e))).natDegree := calc
      _ = ∑ e, α k e * weight e := sum_congr rfl fun e _ => by by_cases he : e ∈ B <;> simp [heq, hkB, he]
      _ < ∑ e, α i e * weight e := (hlightest i hi).lt_of_ne' fun h => hik (hα (hdistinct i hi k hk h))
      _ ≤ _ := sum_le_sum fun e _ => Nat.mul_le_mul_left _ (hle e)
    linarith [hdegree i hi, hdegree k hk]
  have := congrArg (fun q => (γ q).coeff (γ (p k)).natDegree) hp
  simp only [map_sum, map_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at this
  rw [sum_eq_single_of_mem k hk fun i hi hik => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt i hi hik), smul_zero]] at this
  have hpk : γ (p k) ≠ 0 := by simp [p, prod_eq_zero_iff, hγ]
  simp [Finsupp.mem_support_iff.1 hk, hpk] at this

open MvPolynomial

/-- Every operator is a polynomial in the derivatives along the dual basis of `B`. -/
theorem IsBasis.exists_aeval_eq (hB : IsBasis B) (P : DiffOp σ K) :
    ∃ P' : MvPolynomial B K, aeval (fun x : B => ξ (dual B x)) P' = P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add P Q hP hQ => exact ⟨hP.choose + hQ.choose, by rw [map_add, hP.choose_spec, hQ.choose_spec]⟩
  | mul_X P i hP =>
    refine ⟨hP.choose * ∑ x : B, (f x.1 ⬝ᵥ Pi.single i 1) • X x, ?_⟩
    have := congrArg linear (hB.sum_dual (Pi.single i 1))
    rw [linear_single, ← sum_coe_sort] at this
    simp only [map_mul, hP.choose_spec, ← this, map_sum, map_smul, aeval_X]

/-- The exponents in the denominator of the derivative `∂^β (1 / f_B)`. -/
def poleOrder (B : Finset E) (β : B →₀ ℕ) (e : E) : ℕ := if h : e ∈ B then β ⟨e, h⟩ + 1 else 0

variable [CharZero K]

theorem monomial_smul_frac (hB : Independent B) (β : B →₀ ℕ) : ∃ c : K, c ≠ 0 ∧
    aeval (fun x : B => ξ (dual B x)) (monomial β (1 : K)) • frac 0 B = c • power fun e => -poleOrder B β e := by
  induction β using exponent_induction with
  | zero => exact ⟨1, one_ne_zero, by simp [frac_eq_power, poleOrder]⟩
  | succ β x ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨c * (-poleOrder B β x : ℤ), mul_ne_zero hc (Int.cast_ne_zero.2 (by simp [poleOrder]; omega)), ?_⟩
    rw [monomial_add_single, pow_one, mul_comm, map_mul, aeval_X, mul_smul, ih, smul_comm,
      ξ_dual_smul_power hB x.2 fun e he => by simp [poleOrder, he], mul_smul]
    congr 3 with e
    by_cases hex : e = x
    · simp [poleOrder, hex]; omega
    · simp [poleOrder, hex, Subtype.ext_iff]

/-- **Brion and Vergne.** The standard fractions are linearly independent over the differential operators. -/
theorem brion_vergne : LinearIndependent (DiffOp σ K) fun r : StandardBasis E => frac 0 r.1 := by
  refine Fintype.linearIndependent_iff.2 fun P hP r => ?_
  choose P' hP' using fun r : StandardBasis E => r.2.isBasis.exists_aeval_eq (P r)
  choose c hc hderiv using fun r : StandardBasis E => monomial_smul_frac r.2.isBasis.independent
  have independent := linearIndependent_reciprocals (α := fun i : Σ r : StandardBasis E, r.1 →₀ ℕ => poleOrder i.1.1 i.2)
    (by
      rintro ⟨r, β⟩ ⟨r', β'⟩ h
      obtain rfl : r = r' := Subtype.ext <| Finset.ext fun e => by simpa [poleOrder] using congrArg (· e ≠ 0) h
      exact congrArg _ (Finsupp.ext fun x => by simpa [poleOrder] using congrFun h x))
    fun i => ⟨_, i.1.2, fun e he => dif_neg he⟩
  have := linearIndependent_iff'.1 independent (univ.sigma fun r => (P' r).support)
    (fun i => (P' i.1).coeff i.2 * c i.1 i.2) <| by
      rw [← hP, sum_sigma]
      refine sum_congr rfl fun r _ => ?_
      conv_rhs => rw [← hP', (P' r).as_sum, map_sum, sum_smul]
      refine sum_congr rfl fun β _ => ?_
      rw [mul_smul, ← hderiv, ← smul_assoc, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [← hP', show P' r = 0 from eq_zero_iff.2 fun β => by simpa [hc] using this ⟨r, β⟩, map_zero]

/-- In particular, `1 / f_B` satisfies no differential equation with constant coefficients. -/
theorem IsBasis.smul_frac_ne_zero (hB : IsBasis B) {D : DiffOp σ K} (hD : D ≠ 0) : D • frac 0 B ≠ 0 := by
  have := (Module.Basis.span (brion_vergne (E := E))).smul_eq_zero (c := D)
    (x := ⟨frac 0 B, Submodule.span_subset_span K _ _ (hB.frac_mem_span 0)⟩)
  simpa [hD, frac_zero_ne_zero] using this

end List123
end Sec_16

/- === [17] List123/Identity/Independence.lean === -/
section Sec_17

/-!
# Linear independence (Section 5.3)

Each `M_u` is a free `T`-module, with the standard fractions as a basis. This is what allows us to compare two routes.
-/


open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [Arrangement K σ E]

/-- At a monomial in `λ` of least degree, the operators `∇` act as plain derivatives. -/
theorem coeff_smul_of_lowest {R : ParamOp E σ K} {d : E →₀ ℕ} (hR : ∀ d' : E →₀ ℕ, ∑ e, d' e < ∑ e, d e → R.coeff d' = 0)
    (s : RatFun σ K) : (R • (const s : ParamFun E σ K)).coeff d = R.coeff d • s := by
  have monomial_smul (d : E →₀ ℕ) (g : ParamFun E σ K) : (monomial d 1 : ParamOp E σ K) • g = monomial d 1 * g := by
    induction d using exponent_induction generalizing g with
    | zero => simp
    | succ d e ih => simp only [monomial_add_single, pow_one, mul_smul, ih, param_smul, mul_assoc]
  have term (d' : E →₀ ℕ) (P : DiffOp σ K) : (monomial d' P • (const s : ParamFun E σ K)).coeff d =
      if d' ≤ d then ((const P : ParamOp E σ K) • (const s : ParamFun E σ K)).coeff (d - d') else 0 := by
    rw [← mul_one P, ← C_mul_monomial, mul_comm, mul_smul, monomial_smul, coeff_monomial_mul', one_mul, mul_one]
  conv_lhs => rw [R.as_sum]
  rw [sum_smul, coeff_sum, sum_eq_single d]
  · rw [term, if_pos le_rfl, tsub_self, ← constantCoeff_eq, constantCoeff_smul, constantCoeff_C, constantCoeff_C]
  · refine fun d' hd' hne => (term d' _).trans (if_neg fun h => mem_support_iff.1 hd' (hR d' ?_))
    obtain ⟨e, he⟩ : ∃ e, d' e ≠ d e := not_forall.1 fun h => hne (Finsupp.ext h)
    exact sum_lt_sum (fun e _ => h e) ⟨e, mem_univ e, Nat.lt_of_le_of_ne (h e) he⟩
  · exact fun h => by simp [notMem_support_iff.1 h]

variable [DecidableEq E]

/-- The element `f^u s_r` of `M`. -/
def standard (u : E → ℤ) (r : StandardBasis E) : ParamFun E σ K := const (frac u r.1)

theorem generated_eq_span (u : E → ℤ) : generated u = Submodule.span (ParamOp E σ K) (Set.range (standard u)) := by
  refine le_antisymm (generated_le fun B hB => ?_) (Submodule.span_le.2 fun _ ⟨r, hr⟩ => hr ▸ r.2.isBasis.frac_mem u)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hB.frac_mem_span u)
  rw [← hc, map_sum]
  exact sum_mem fun r _ => const_smul_mem fun _ => Submodule.subset_span ⟨r, rfl⟩

variable [CharZero K]

/-- For `u = 0`, a lowest monomial in `λ` of a relation would give a relation without parameters. -/
theorem linearIndependent_standard_zero : LinearIndependent (ParamOp E σ K) (standard (0 : E → ℤ)) := by
  refine Fintype.linearIndependent_iff.2 fun R hR r => eq_zero_iff.2 fun d => ?_
  revert r
  induction hn : ∑ e, d e using Nat.strong_induction_on generalizing d with | _ n ih
  refine Fintype.linearIndependent_iff.1 brion_vergne (fun r => (R r).coeff d) ?_
  have := congrArg (·.coeff d) hR
  rw [coeff_sum, coeff_zero] at this
  exact (sum_congr rfl fun r _ => (coeff_smul_of_lowest (fun d' hd' => ih _ (hd'.trans_eq hn) d' rfl r) _).symm).trans this

/-- Lemma 5.3 for the standard bases. The shift reduces every `u` to `u = 0`. -/
theorem linearIndependent_standard (u : E → ℤ) : LinearIndependent (ParamOp E σ K) (standard u) := by
  refine Fintype.linearIndependent_iff.2 fun R hR r => ?_
  have shifted : ∑ r, translate (-u) (R r) • standard (0 : E → ℤ) r = 0 := by
    have (r : StandardBasis E) : standard 0 r = shift (-u) (standard u r) := by
      rw [shift, standard, standard, translate_C, ← map_mul, power_mul_frac, add_neg_cancel]
    simp only [this, ← shift_smul]
    simp only [shift, ← mul_sum, ← map_sum, hR, map_zero, mul_zero]
  rw [← translate_translate_neg u (R r), Fintype.linearIndependent_iff.1 linearIndependent_standard_zero _ shifted r, map_zero]

/-- **Lemma 5.3,** for any choice of bases whose fractions `1 / f_B` are linearly independent over `K`. -/
theorem linearIndependent_frac {ι : Type*} [Fintype ι] {B : ι → Finset E} (hB : ∀ r, IsBasis (B r))
    (hK : LinearIndependent K fun r => frac 0 (B r)) (u : E → ℤ) :
    LinearIndependent (ParamOp E σ K) fun r => (const (frac u (B r)) : ParamFun E σ K) := by
  -- Write the fractions in terms of the standard ones. The coefficients lie in `K`.
  choose c hc using fun r => (Submodule.mem_span_range_iff_exists_fun K).1 ((hB r).frac_mem_span 0)
  have expand (r) : (const (frac u (B r)) : ParamFun E σ K) =
      ∑ s, (const (const (c r s)) : ParamOp E σ K) • standard u s := by
    rw [← zero_add u, ← power_mul_frac, ← hc, mul_sum, map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [const_const_smul, standard, ← map_mul, Algebra.mul_smul_comm, power_mul_frac, Algebra.smul_def]
  refine Fintype.linearIndependent_iff.2 fun R hR r => ?_
  have vanish := Fintype.linearIndependent_iff.1 (linearIndependent_standard u) (fun s => ∑ r, c r s • R r) <| by
    rw [← hR]
    simp only [expand, smul_sum, sum_smul, ← mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def, mul_comm]; rfl
  -- Each coefficient of the relation is a relation over `K`.
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  refine Fintype.linearIndependent_iff.1 hK (fun r => φ (R r)) ?_ r
  simp only [← hc, smul_sum, ← mul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [← sum_smul, show ∑ r, φ (R r) * c r s = φ (∑ r, c r s • R r) by simp [mul_comm], vanish, map_zero, zero_smul]

end List123
end Sec_17

/- === [18] List123/Identity/Steps.lean === -/
section Sec_18

/-!
# Lowering and raising an exponent (Section 5.2)

To lower an exponent we must first differentiate. To raise one we must divide by `λ(X) + u(X)` for some flats `X`.

The paper raises an exponent in an exterior algebra. Here its differential forms are evaluated on vectors, which takes care
of the signs.
-/


open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ]

/-- `λ(X) + k`. -/
def factor [Arrangement K σ E] (X : Finset E) (k : ℤ) : ParamOp E σ K := ∑ e ∈ X, param e + (k : ParamOp E σ K)

variable [Fintype E] [DecidableEq E] [Arrangement K σ E] {𝒟 : Submonoid (ParamOp E σ K)} {B X Y : Finset E}

/-- **Lemma 5.1 (Lowering).** -/
theorem lower (u : E → ℤ) (a : E) (h𝒟 : ∀ v ≠ 0, const (ξ v) ∈ 𝒟) :
    generated (u + ε a) ≤ saturation 𝒟 (generated u) := by
  refine generated_le fun B hB => ?_
  -- The fraction `f_a / f_B` is a combination of the fractions `1 / f_{B - x}`.
  rw [frac_add_ε, form_mul_frac u hB.independent (hB.mem_flat a), map_sum]
  refine sum_mem fun x hx => const_smul_mem fun _ => mem_saturation.2 ⟨_, h𝒟 (dual B x) fun h => ?_, ?_⟩
  · simpa [h] using hB.independent.apply_dual hx hx
  -- Equation (5.1) gives each of them a full denominator again.
  have hv := hB.independent.vanishes_dual hx
  rw [nabla_frac u hv, θ, sum_mul]
  refine sum_mem fun e _ => ?_
  rw [mul_assoc, ← map_mul, dlog_mul_frac u hv, add_mul, ← param_smul, ← intCast_smul, ← add_smul]
  exact Submodule.smul_mem _ _ (const_smul_mem fun he => (hB.exchange hx he).frac_mem u)

/-- Euler's identity, which in the paper reads `λ(X) ω_B = ∑ ± θ_X ∧ ω_{B - x}`. -/
theorem euler (u : E → ℤ) (hB : Independent B) (g : ParamFun E σ K) :
    factor (flat B) (∑ e ∈ flat B, u e) • (g * const (frac u B)) =
      ∑ x ∈ B, g * θ u (flat B) (dual B x) * const (frac u (B.erase x)) := by
  simp only [factor, Int.cast_sum, ← sum_add_distrib, sum_smul, θ, mul_sum, sum_mul, sum_comm (s := B)]
  refine sum_congr rfl fun e he => ?_
  rw [add_smul, param_smul, intCast_smul, ← add_mul, ← partial_fractions u hB he, map_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by rw [map_mul]; ring

/-- The consequence `θ_X ∧ θ_Y = -∑_{e ∈ X \ Y} λ_e θ_X ∧ ω_e` of `θ_X ∧ θ_X = 0`. -/
theorem θ_wedge_θ (u : E → ℤ) (hY : Y ⊆ X) {v : σ → K} (hv : Vanishes Y v) (v' : σ → K) :
    θ u X v * θ u Y v' = ∑ e ∈ X \ Y,
      (param e + (u e : ParamFun E σ K)) * const (form e)⁻¹ * θ u X ((f e ⬝ᵥ v) • v' - (f e ⬝ᵥ v') • v) := by
  have split (v) : θ u X v = θ u (X \ Y) v + θ u Y v := (sum_sdiff hY).symm
  have vanish : θ u Y v = 0 := sum_eq_zero fun e he => by simp [dlog, hv e he]
  have lin (a b : K) :
      θ u X (a • v' - b • v) = const (algebraMap K _ a) * θ u X v' - const (algebraMap K _ b) * θ u X v := by
    simp only [θ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp [dlog, div_eq_mul_inv]; ring
  calc θ u X v * θ u Y v' = θ u (X \ Y) v * θ u X v' - θ u (X \ Y) v' * θ u X v := by rw [split v, split v', vanish]; ring
    _ = _ := by
      rw [θ.eq_1 u (X \ Y), θ.eq_1 u (X \ Y), sum_mul, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by simp only [lin, dlog, div_eq_mul_inv, map_mul]; ring

/-- The claim in the proof of Lemma 5.2. If we may divide by `λ(X) + u(X)` for the flats that contain `a`, then for a basis
`B` of such a flat, `ω_B` is a combination of the `θ_X ∧ ω_C` for which `C + a` is a basis of the flat. We say this by asking
that every module `W` that contains the latter contain the former, after multiplying them all by any `g`. -/
theorem raise_claim (u : E → ℤ) (a : E) {W : Submodule (ParamOp E σ K) (ParamFun E σ K)}
    (divide : ∀ B, a ∈ flat B → ∀ g, factor (flat B) (∑ e ∈ flat B, u e) • g ∈ W → g ∈ W)
    (hB : Independent B) (ha : a ∈ flat B) (g : ParamFun E σ K)
    (h : ∀ C, a ∉ C → IsBasisOf (flat B) (insert a C) → ∀ v, Vanishes C v → g * θ u (flat B) v * const (frac u C) ∈ W) :
    g * const (frac u B) ∈ W := by
  induction B using Finset.strongInduction generalizing g with | H B ih
  apply divide B ha
  rw [euler u hB]
  refine sum_mem fun x hx => ?_
  have hv := hB.vanishes_dual hx
  obtain haY | haY := em' (a ∈ flat (B.erase x))
  -- If `a` is outside the flat `Y` spanned by `B - x`, then `B - x + a` is a basis and we are done.
  · exact h _ (mt (subset_flat ·) haY) (.complete ⟨hB.erase x, rfl⟩ hx ha haY) _ hv
  -- Otherwise use induction for `Y`, and then complete each of its bases `C + a` by the forms `e` outside `Y`.
  refine ih _ (erase_ssubset hx) (hB.erase x) haY _ fun C haC hC v' hv' => ?_
  have hCY : insert a C ⊆ flat (B.erase x) := hC.flat_eq ▸ subset_flat
  have hYX : flat (B.erase x) ⊆ flat B := fun e he => mem_flat.2 fun v hv => mem_flat.1 he v (hv.subset (erase_subset _ _))
  rw [mul_assoc g, θ_wedge_θ u hYX (vanishes_flat.2 hv), mul_sum, sum_mul]
  refine sum_mem fun e he => ?_
  obtain ⟨heX, heY⟩ := mem_sdiff.1 he
  obtain ⟨hea, heC⟩ : e ≠ a ∧ e ∉ C := by simpa using mt (hCY ·) heY
  have := h (insert e C) (by simp [haC, hea.symm]) (insert_comm e a C ▸ hC.complete hx heX heY) _
    (((vanishes_flat.2 hv).subset ((subset_insert a C).trans hCY)).eliminate hv' e)
  convert W.smul_mem (param e + (u e : ParamOp E σ K)) this using 1
  rw [add_smul, param_smul, intCast_smul, (eq_inv_mul_iff_mul_eq₀ (form_ne_zero e)).2 (frac_eq_insert u heC).symm, map_mul]
  ring

/-- **Lemma 5.2 (Raising).** -/
theorem raise (u : E → ℤ) (a : E) (h𝒟 : ∀ B, a ∈ flat B → factor (flat B) (∑ e ∈ flat B, u e) ∈ 𝒟) :
    generated u ≤ saturation 𝒟 (generated (u + ε a)) := by
  refine generated_le fun B hB => ?_
  rw [← one_mul (const _)]
  refine raise_claim u a (fun B ha _ => mem_saturation_of_smul (h𝒟 B ha)) hB.independent (hB.mem_flat a) 1 ?_
  -- If `C + a` is a basis, then `θ_E ∧ ω_C` is a derivative of `f_a / f_{C + a}`.
  rw [hB.flat_eq]
  intro C haC (hC : IsBasis _) v hv
  rw [one_mul, ← nabla_frac u hv, frac_eq_insert u haC, ← frac_add_ε]
  exact le_saturation (Submodule.smul_mem _ _ (hC.frac_mem _))

end List123
end Sec_18

/- === [19] List123/Identity/Routes.lean === -/
section Sec_19

/-!
# A safe route for one flat (Section 5.4)

We travel from the exponents `0` to the exponents `w`, one step at a time. For any one set `X` of forms there is a route on
which `u(X)` never steps up from `0` to `1`, so that we never divide by `λ(X)`.
-/

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E]
  {𝒟 : Submonoid (ParamOp E σ K)} {B₀ X : Finset E} {u w : E → ℤ}

/-- `𝒟` allows every derivative and every factor `λ(Y) + k` of a nonempty flat `Y`, except perhaps `λ(X)`. -/
structure AllowsAllBut (X : Finset E) (𝒟 : Submonoid (ParamOp E σ K)) : Prop where
  ξ_mem : ∀ v ≠ 0, const (ξ v) ∈ 𝒟
  factor_mem : ∀ Y k, Y.Nonempty → (∃ B, flat B = Y) → (Y = X → k ≠ 0) → factor Y k ∈ 𝒟

/-- Whenever `w(X) > 0`, a member of the basis `B₀` that is outside `X` can be exchanged for a form in `X`. This is all that
the proof needs from Hall's condition. -/
def CanExchange (B₀ : Finset E) (w : E → ℤ) : Prop :=
  ∀ X : Finset E, 0 < ∑ e ∈ X, w e → ∃ i ∈ B₀, i ∉ X ∧ ∃ j ∈ X, f j ⬝ᵥ dual B₀ i ≠ 0

/-- Any `w ≥ u` is reached from `u` by adding unit vectors. -/
theorem induction_on_steps {motive : ∀ w, u ≤ w → Prop} (start : motive u le_rfl)
    (step : ∀ w a h h', motive w h → motive (w + ε a) h') (w : E → ℤ) (h : u ≤ w) : motive w h := by
  obtain ⟨d, rfl⟩ : ∃ d : E →₀ ℕ, w = fun e => u e + d e :=
    ⟨Finsupp.equivFunOnFinite.symm fun e => (w e - u e).toNat,
      funext fun e => by have : u e ≤ w e := h e; simp; omega⟩
  induction d using exponent_induction with
  | zero => simpa using start
  | succ d a ih =>
    have : (fun e => u e + (d + Finsupp.single a 1 : E →₀ ℕ) e) = (fun e => u e + d e) + ε a :=
      funext fun e => by simp [Pi.single_apply, Finsupp.single_apply, eq_comm, add_assoc]
    simpa only [this] using step _ a _ (this ▸ h) (ih fun e => by simp)

/-- It is always safe to go down. -/
theorem AllowsAllBut.go_down (h𝒟 : AllowsAllBut X 𝒟) (h : u ≤ w) : generated w ≤ saturation 𝒟 (generated u) := by
  induction w, h using induction_on_steps with
  | start => exact le_saturation
  | step w a _ _ ih => exact (lower w a h𝒟.ξ_mem).trans (saturation_le ih)

/-- It is safe to go up if `u(X)` ends at `0` or below, or starts above `0`. -/
theorem AllowsAllBut.go_up (h𝒟 : AllowsAllBut X 𝒟) (h : u ≤ w) (safe : ∑ e ∈ X, w e ≤ 0 ∨ 0 < ∑ e ∈ X, u e) :
    generated u ≤ saturation 𝒟 (generated w) := by
  induction w, h using induction_on_steps with
  | start => exact le_saturation
  | step w a h _ ih =>
    have : ∑ e ∈ X, u e ≤ ∑ e ∈ X, w e := sum_le_sum fun e _ => h e
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single'] at safe
    refine (ih (by omega)).trans (saturation_le (raise w a fun B ha => h𝒟.factor_mem _ _ ⟨a, ha⟩ ⟨B, rfl⟩ ?_))
    rintro rfl
    rw [if_pos ha] at safe
    omega

/-- **Lemma 5.4.** The factor `λ(X)` can be avoided on the way from `g₀ = 1 / f_B₀` to `M_w`. -/
theorem safe_route (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) (h𝒟 : AllowsAllBut X 𝒟) :
    const (frac 0 B₀) ∈ saturation 𝒟 (generated w) := by
  obtain hX | hX := le_or_gt (∑ e ∈ X, w e) 0
  -- If `w(X) ≤ 0`, go down first.
  · exact saturation_le (h𝒟.go_up inf_le_right (.inl hX)) (h𝒟.go_down inf_le_left (hB₀.frac_mem 0))
  -- Otherwise an exchange lets us start from `u(X) = 1`, and we go up first.
  obtain ⟨i, hi, hiX, j, hjX, hij⟩ := hw X hX
  have exchanged : frac 0 B₀ = frac (ε j - ε i) (insert j (B₀.erase i)) := mul_left_cancel₀ (form_ne_zero i) <| by
    rw [← frac_erase 0 hi, frac_eq_insert 0 (mt (hB₀.independent.vanishes_dual hi j) hij), ← frac_add_ε, ← frac_add_ε,
      zero_add, sub_add_cancel]
  rw [exchanged]
  exact saturation_le (h𝒟.go_down le_sup_right) <|
    h𝒟.go_up le_sup_left (.inr (by simp [hiX, hjX])) ((hB₀.exchange hi hij).frac_mem _)

end List123
end Sec_19

/- === [20] List123/Identity/AllRoutes.lean === -/
section Sec_20

/-!
# All routes give the same identity (Section 5.5)

No one route need be safe for all the flats. But `M_w` is free, so a prime factor `λ(X)` that some route avoids cancels from
the identity of every route. When all of them are gone we can set the parameters to zero, and obtain equation (3.1).
-/

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [CharZero K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E]
  {B₀ X : Finset E} {w : E → ℤ}

/-- The prime `λ(X)` divides none of the other factors, because each is nonzero at some zero of `λ(X)`. -/
theorem allowsAllBut_primeTo (hX : X.Nonempty) : AllowsAllBut X (primeTo (prime_sum_X hX)) := by
  have key {D : ParamOp E σ K} (z : E → ℤ) (hz : ∑ e ∈ X, z e = 0) (hD : eval (fun e => (z e : DiffOp σ K)) D ≠ 0) :
      D ∈ primeTo (prime_sum_X hX) := by
    rw [mem_primeTo]
    rintro ⟨Q, rfl⟩
    simp [← Int.cast_sum, hz] at hD
  refine ⟨fun v hv => key 0 (by simp) (by simpa using linear_ne_zero hv), fun Y k ⟨y, hy⟩ _ hk => ?_⟩
  suffices ∃ z : E → ℤ, ∑ e ∈ X, z e = 0 ∧ ∑ e ∈ Y, z e + k ≠ 0 from
    let ⟨z, hz, h⟩ := this
    key z hz (by simpa [factor] using (Int.cast_ne_zero (α := DiffOp σ K)).2 h)
  obtain hk0 | rfl := ne_or_eq k 0
  · exact ⟨0, by simpa⟩
  by_cases hYX : Y ⊆ X
  · obtain ⟨x, hxX, hxY⟩ := not_subset.1 fun h => hk (hYX.antisymm h) rfl
    exact ⟨ε y - ε x, by simp [hy, hYX hy, hxX, hxY]⟩
  · obtain ⟨y, hyY, hyX⟩ := not_subset.1 hYX
    exact ⟨ε y, by simp [hyY, hyX]⟩

variable (E) in
/-- The operators that stay nonzero when the parameters are set to zero. -/
noncomputable def surviving : Submonoid (ParamOp E σ K) := (nonZeroDivisors (DiffOp σ K)).comap constantCoeff

/-- All the factors `λ(X)` can be avoided at once. -/
theorem avoid_all_factors (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) :
    const (frac 0 B₀) ∈ saturation (surviving E) (generated w) := by
  -- Any route gives a product `D` of primes `λ(X)` and of operators that survive. This needs characteristic zero.
  let 𝒟 := Submonoid.closure {D : ParamOp E σ K | D ∈ surviving E ∨ ∃ X : Finset E, X.Nonempty ∧ ∑ e ∈ X, param e = D}
  have h𝒟 : AllowsAllBut ∅ 𝒟 := by
    refine ⟨fun v hv => Submonoid.subset_closure (.inl ?_), fun Y k hY _ _ => Submonoid.subset_closure ?_⟩
    · simpa [surviving] using linear_ne_zero hv
    obtain rfl | hk := eq_or_ne k 0
    · exact .inr ⟨Y, hY, by simp [factor]⟩
    · exact .inl (by simpa [surviving, factor])
  obtain ⟨D, hD, h⟩ := mem_saturation.1 (safe_route hB₀ hw h𝒟)
  -- Remove the factors of `D` one by one.
  suffices ∀ P : ParamOp E σ K, (D * P) • const (frac 0 B₀) ∈ saturation (surviving E) (generated w) →
      P • const (frac 0 B₀) ∈ saturation (surviving E) (generated w) by
    simpa using this 1 (le_saturation (by rwa [mul_one]))
  clear h
  induction hD using Submonoid.closure_induction with
  | one => simp
  | mul D D' _ _ ih ih' => exact fun P h => ih' P (ih _ (by rwa [← mul_assoc]))
  | mem D hD =>
    obtain hD | ⟨X, hX, rfl⟩ := hD
    · exact fun P h => mem_saturation_of_smul hD (by rwa [← mul_smul])
    -- To remove `λ(X)`, compare with the route that is safe for `X`.
    intro P hP
    obtain ⟨D, hD, h⟩ := mem_saturation.1 hP
    have safe := safe_route hB₀ hw (allowsAllBut_primeTo hX)
    refine mem_saturation.2 ⟨D, hD, ?_⟩
    rw [generated_eq_span] at h safe ⊢
    refine mem_span_of_two_denominators (linearIndependent_standard w) (prime_sum_X hX) (fun g hg => ?_)
      (by rwa [mul_smul, smul_comm D] at h) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ safe))
    simp only [sum_smul, param_smul, ← sum_mul] at hg
    exact (mul_eq_zero.1 hg).resolve_left (prime_sum_X hX).ne_zero

/-- **Equation (3.1).** Some nonzero derivative `D(∂) g₀` is a sum of derivatives of the fractions `f^w / f_B`. -/
theorem exists_identity (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) :
    ∃ D : DiffOp σ K, D ≠ 0 ∧ ∃ P : StandardBasis E → DiffOp σ K, D • frac 0 B₀ = ∑ r, P r • frac w r.1 := by
  obtain ⟨D, hD, h⟩ := mem_saturation.1 (avoid_all_factors hB₀ hw)
  rw [generated_eq_span, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨constantCoeff D, nonZeroDivisors.ne_zero hD, fun r => constantCoeff (P r), by
    simpa [constantCoeff_smul, standard] using congrArg constantCoeff hP.symm⟩

end List123
end Sec_20

/- === [21] List123/Identity/ReadingOff.lean === -/
section Sec_21

/-!
# Reading off a basis from the identity (Section 5.6)

The paper discards the Laurent monomials that have a nonnegative exponent. We discard a little more, namely every function
that some nonzero differential operator kills. The left side of the identity is still kept, so some fraction on its right
side is kept too.
-/

open Finset MvPolynomial

namespace List123

variable {σ K E : Type*} [Field K]

variable (σ K) in
/-- The functions that satisfy a differential equation with constant coefficients. They take the place of the paper's `V`. -/
noncomputable def discarded : Submodule (DiffOp σ K) (RatFun σ K) := Submodule.torsion _ _

theorem mem_discarded {g : RatFun σ K} : g ∈ discarded σ K ↔ ∃ D : DiffOp σ K, D ≠ 0 ∧ D • g = 0 := by
  simp [discarded, Submodule.mem_torsion_iff]

theorem mem_discarded_of_smul {D : DiffOp σ K} {g : RatFun σ K} (hD : D ≠ 0) (h : D • g ∈ discarded σ K) :
    g ∈ discarded σ K :=
  let ⟨D', hD', h⟩ := mem_discarded.1 h
  mem_discarded.2 ⟨D' * D, mul_ne_zero hD' hD, by rwa [mul_smul]⟩

variable [Fintype σ] [Arrangement K σ E]

/-- If `D` kills `g`, then `D²` kills its product with a linear form. -/
theorem form_mul_mem_discarded (e : E) {g : RatFun σ K} (hg : g ∈ discarded σ K) : form e * g ∈ discarded σ K := by
  classical
  have commutator (D : DiffOp σ K) : ∃ D' : DiffOp σ K, ∀ g, D • (form e * g) = form e * D • g + D' • g := by
    induction D using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨⟨P', hP⟩, Q', hQ⟩ := hP, hQ
      exact ⟨P' + Q', fun g => by simp only [add_smul, hP, hQ]; ring⟩
    | mul_X P i hP =>
      obtain ⟨P', hP⟩ := hP
      refine ⟨P * C (f e ⬝ᵥ Pi.single i 1) + P' * X i, fun g => ?_⟩
      simp only [add_smul, mul_smul, ← linear_single, ξ_smul_mul, ξ_smul_form, smul_add, hP, C_smul, ← Algebra.smul_def]
      ring
  obtain ⟨D, hD, hg⟩ := mem_discarded.1 hg
  obtain ⟨D', hD'⟩ := commutator D
  exact mem_discarded.2
    ⟨D * D, mul_ne_zero hD hD, by rw [mul_smul, hD' g, hg, mul_zero, zero_add, smul_comm, hg, smul_zero]⟩

variable [Fintype E] [DecidableEq E] {B₀ B : Finset E} {w : E → ℤ} {j₀ : E}

/-- A Laurent monomial in the forms of `B` is discarded if one of its exponents is nonnegative. -/
theorem power_mem_discarded (hB : Independent B) {x : E} (hx : x ∈ B) {u : E → ℤ} (hu : ∀ e ∉ B, u e = 0) (h : 0 ≤ u x) :
    power u ∈ discarded σ K := by
  induction hn : (u x).toNat using Nat.strong_induction_on generalizing u with | _ n ih
  have hne : dual B x ≠ 0 := fun h => by simpa [h] using hB.apply_dual hx hx
  refine mem_discarded_of_smul (D := ξ (dual B x)) (linear_ne_zero hne) ?_
  rw [ξ_dual_smul_power hB hx hu, ← C_smul]
  obtain h | h := h.eq_or_lt
  · simp [← h]
  have hux : (u - ε x) x = u x - 1 := by simp [ε]
  exact Submodule.smul_mem _ _ <|
    ih _ (by omega) (fun e he => by simp [ε, hu e he, (ne_of_mem_of_not_mem hx he).symm]) (by omega) rfl

variable [CharZero K]

/-- The first assertion: the identity shows that some `f^w / f_B` is not discarded. -/
theorem exists_basis_kept (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) : ∃ B, IsBasis B ∧ frac w B ∉ discarded σ K := by
  by_contra! h
  obtain ⟨D, hD, P, identity⟩ := exists_identity hB₀ hw
  have : D • frac 0 B₀ ∈ discarded σ K := identity ▸ sum_mem fun r _ => Submodule.smul_mem _ _ (h _ r.2.isBasis)
  obtain ⟨D', hD', h⟩ := mem_discarded.1 this
  exact hB₀.smul_frac_ne_zero (mul_ne_zero hD' hD) (by rwa [mul_smul])

/-- The second assertion: the basis can be chosen without a given form `j₀`. -/
theorem exists_basis_kept_without (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) (hj₀ : j₀ ∉ B₀) (hwj₀ : w j₀ ≠ 0) :
    ∃ B, IsBasis B ∧ j₀ ∉ B ∧ frac w B ∉ discarded σ K := by
  by_contra! h
  obtain ⟨B, hB, kept⟩ := exists_basis_kept hB₀ hw
  have hj : j₀ ∈ B := by_contra fun hj => kept (h B hB hj)
  have hv := hB.independent.vanishes_dual hj
  have hone : f j₀ ⬝ᵥ dual B j₀ = 1 := by simpa using hB.independent.apply_dual hj hj
  have others (e) (he : e ≠ j₀) (hev : f e ⬝ᵥ dual B j₀ ≠ 0) := h _ (hB.exchange hj hev) (by simp [he.symm])
  -- Some variable can take the place of `j₀` in `B`, so `f^w / f_{B - j₀}` is discarded.
  obtain ⟨i, hi, hiv⟩ : ∃ i ∈ B₀, f i ⬝ᵥ dual B j₀ ≠ 0 := by
    simpa [Vanishes, hone] using mem_flat.1 (hB₀.mem_flat j₀) (dual B j₀)
  have short : frac w (B.erase j₀) ∈ discarded σ K :=
    frac_eq_insert w (mt (hv i) hiv) ▸ form_mul_mem_discarded i (others i (ne_of_mem_of_not_mem hi hj₀) hiv)
  -- So is its derivative, and so is every term of the derivative but that of `j₀`.
  have derivative : ∑ e, (w e * f e ⬝ᵥ dual B j₀ : K) • frac w (insert e (B.erase j₀)) ∈ discarded σ K := by
    convert Submodule.smul_mem _ (ξ (dual B j₀)) short using 1
    simp [ξ_smul_frac w hv, sum_mul, mul_assoc, dlog_mul_frac w hv, Algebra.smul_def]
  rw [← add_sum_erase _ _ (mem_univ j₀), Submodule.add_mem_iff_left, hone, insert_erase hj] at derivative
  · exact kept (by simpa [hwj₀] using Submodule.smul_of_tower_mem _ (w j₀ : K)⁻¹ derivative)
  refine sum_mem fun e he => ?_
  by_cases hev : f e ⬝ᵥ dual B j₀ = 0
  · simp [hev]
  · exact Submodule.smul_of_tower_mem _ _ (others e (ne_of_mem_erase he) hev)

end List123
end Sec_21

/- === [defs] Minimal List123 definitions === -/
section Sec_defs
open Finset MvPolynomial
namespace List123
variable {K ι σ : Type*} [Field K]

abbrev rowForm [Fintype σ] (A : Matrix ι σ K) (j : ι) : MvPolynomial σ K := A.toMvPolynomial j

open Classical in
def occurring [Fintype σ] (A : Matrix ι σ K) (J : Finset ι) : Finset σ := {i | ∃ j ∈ J, A j i ≠ 0}

def HasMonomialDividing (p : MvPolynomial σ K) (c : σ → ℕ) : Prop := ∃ d, p.coeff d ≠ 0 ∧ ∀ i, d i ≤ c i

theorem HasMonomialDividing.of_dvd {p q : MvPolynomial σ K} {c : σ → ℕ} (h : HasMonomialDividing q c) (hpq : p ∣ q) :
    HasMonomialDividing p c := by
  classical
  obtain ⟨r, rfl⟩ := hpq
  obtain ⟨d, hd, hc⟩ := h
  obtain ⟨s, hs, t, -, rfl⟩ := mem_add.1 (support_mul p r (mem_support_iff.2 hd))
  exact ⟨s, mem_support_iff.1 hs, fun i => (Nat.le_add_right _ (t i)).trans (hc i)⟩

variable [Fintype σ]

@[simp] theorem mem_occurring {A : Matrix ι σ K} {J : Finset ι} {i : σ} : i ∈ occurring A J ↔ ∃ j ∈ J, A j i ≠ 0 := by
  simp [occurring]

theorem rowForm_eq_sum (A : Matrix ι σ K) (j : ι) : rowForm A j = ∑ i, A j i • X i := by
  simp only [Matrix.toMvPolynomial, smul_eq_C_mul, C_mul_X_eq_monomial]

@[simp] theorem eval_rowForm (A : Matrix ι σ K) (j : ι) (y : σ → K) : eval y (rowForm A j) = A j ⬝ᵥ y :=
  A.toMvPolynomial_eval_eq_apply j y

end List123
end Sec_defs

/- === [refined] List123/Refined.lean === -/
section Sec_refined

/-!
# The refined splitting theorem

We treat the variables and the rows as one family of forms, and travel to `f^w = ℓ^b / y^c`. The identity of Section 5
gives a basis `B` for which `f^w / f_B` is not discarded. That `B` is a basis is the nonzero determinant, and that the fraction
is not discarded is the surviving monomial.
-/

open Finset MvPolynomial Sum

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The exponents `w` at the end of the route. -/
def target (b : ι → ℕ) (c : σ → ℕ) : σ ⊕ ι → ℤ := Sum.elim (fun i => -c i) fun j => b j

/-- The basis `y_1, …, y_n`. -/
def variableBasis : Finset (σ ⊕ ι) := univ.map .inl

section VariablesAndRows

variable [DecidableEq σ] [Arrangement K σ (σ ⊕ ι)] {A : Matrix ι σ K} {b : ι → ℕ} {c : σ → ℕ} {B : Finset (σ ⊕ ι)}
  (hf : f = Sum.elim (fun i : σ => Pi.single i (1 : K)) fun j => A j)
include hf

theorem isBasis_variableBasis : IsBasis (variableBasis : Finset (σ ⊕ ι)) where
  independent := by
    rw [Independent, variableBasis, coe_map]
    refine .image_of_comp _ _ ?_
    simpa [hf, Function.comp_def] using Pi.linearIndependent_single_one σ K
  flat_eq := eq_univ_of_forall fun e => mem_flat.2 fun v hv => by
    rw [show v = 0 from funext (by simpa [Vanishes, variableBasis, hf] using hv), dotProduct_zero]

/-- If the rows in `X` outweigh its variables, then by Hall's condition one of these rows involves a variable outside `X`. -/
theorem canExchange_of_hall (hall : ∀ J : Finset ι, ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i) :
    CanExchange variableBasis (target b c) := by
  intro X hX
  obtain ⟨i, hi, hiX⟩ : ∃ i ∈ occurring A X.toRight, i ∉ X.toLeft := not_subset.1 fun h => by
    have := (hall X.toRight).trans (sum_le_sum_of_subset h)
    rw [← X.toLeft_disjSum_toRight, sum_disjSum] at hX
    simp only [target, elim_inl, elim_inr, sum_neg_distrib, ← Nat.cast_sum] at hX
    omega
  obtain ⟨j, hj, hji⟩ := mem_occurring.1 hi
  refine ⟨inl i, by simp [variableBasis], by simpa using hiX, inr j, by simpa using hj, ?_⟩
  have hB₀ := isBasis_variableBasis hf
  have : dual (variableBasis : Finset (σ ⊕ ι)) (inl i) = Pi.single i 1 := by
    simpa [variableBasis, hf, Pi.single_apply] using hB₀.sum_dual (Pi.single i 1)
  simpa [this, hf] using hji

/-- A basis has as many rows `J` as it lacks variables `I`, and its dual basis inverts `A[J, I]`. -/
theorem IsBasis.exists_det_ne_zero (hB : IsBasis B) : ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ),
    univ.map J = B.toRight ∧ univ.map I = B.toLeftᶜ ∧ (A.submatrix J I).det ≠ 0 := by
  have hcard : #B.toLeftᶜ = #B.toRight := by
    rw [card_compl, ← hB.card_eq, ← B.card_toLeft_add_card_toRight, Nat.add_sub_cancel_left]
  obtain ⟨J, hJ⟩ := Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin #B.toRight)
  obtain ⟨I, hI⟩ := Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans hcard.symm)
  refine ⟨_, J, I, hJ, hI, Matrix.det_ne_zero_of_right_inverse (B := .of fun r s => dual B (inr (J s)) (I r)) ?_⟩
  ext r s
  have hmem (r) : inr (J r) ∈ B := mem_toRight.1 (hJ.subset (by simp))
  calc ∑ t, A (J r) (I t) * dual B (inr (J s)) (I t)
      = ∑ i ∈ B.toLeftᶜ, A (J r) i * dual B (inr (J s)) i := by rw [← hI, sum_map]
    _ = A (J r) ⬝ᵥ dual B (inr (J s)) := sum_subset (subset_univ _) fun i _ hi =>
      mul_eq_zero_of_right _ (by simpa [hf] using hB.independent.apply_dual (e := inl i) (by simpa using hi) (hmem s))
    _ = _ := by simpa [hf, Matrix.one_apply] using hB.independent.apply_dual (hmem r) (hmem s)

/-- `f^w / f_B` is the polynomial `y_I ℓ^b / ℓ_J` divided by `y^(c + 1)`. -/
theorem frac_target (hb : ∀ j, 1 ≤ b j) : frac (target b c) B =
    ofPoly ((∏ i ∈ B.toLeftᶜ, X i) * ∏ j, rowForm A j ^ (if j ∈ B.toRight then b j - 1 else b j)) *
      power (Sum.elim (fun i => -c i - 1) 0 : σ ⊕ ι → ℤ) := by
  have : B.toLeftᶜ = ({i | inl i ∉ B} : Finset σ) := by ext; simp
  rw [frac_eq_power, power, power, Fintype.prod_sum_type, Fintype.prod_sum_type, this, prod_filter, map_mul, map_prod,
    map_prod, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun j _ => ?_)
  · have : ofPoly (X i) = form (inl i : σ ⊕ ι) := by simp [form, hf]
    by_cases h : inl i ∈ B <;> simp [target, h, this, ← zpow_one_add₀]
  · have : ofPoly (rowForm A j) = form (inr j : σ ⊕ ι) := by simp [form, hf, rowForm_eq_sum, linear_apply]
    by_cases h : inr j ∈ B <;> simp [target, h, this, ← zpow_natCast, Nat.cast_sub (hb j)]

/-- Such a fraction is discarded unless its numerator has a monomial dividing `y^c`. -/
theorem hasMonomialDividing_of_kept {p : MvPolynomial σ K}
    (kept : ofPoly p * power (Sum.elim (fun i => -c i - 1) 0 : σ ⊕ ι → ℤ) ∉ discarded σ K) : HasMonomialDividing p c := by
  by_contra h
  refine kept ?_
  rw [p.as_sum, map_sum, sum_mul]
  refine sum_mem fun d hd => ?_
  obtain ⟨i, hi⟩ : ∃ i, c i < d i := by by_contra! hc; exact h ⟨d, mem_support_iff.1 hd, hc⟩
  have : ofPoly (monomial d (p.coeff d)) = p.coeff d • power (Sum.elim (fun i => d i) 0 : σ ⊕ ι → ℤ) := by
    simp [monomial_eq, C_mul', Finsupp.prod_fintype, power, form, hf]
  rw [this, Algebra.smul_mul_assoc, ← power_add]
  exact Submodule.smul_of_tower_mem _ _ <| power_mem_discarded (isBasis_variableBasis hf).independent (x := inl i)
    (by simp [variableBasis]) (by simp [variableBasis]) (by simp; omega)

end VariablesAndRows

/-- **Theorem 4.1 (Refined splitting theorem).** -/
theorem exists_refined_split [CharZero K] (A : Matrix ι σ K) (b : ι → ℕ) (c : σ → ℕ) (hb : ∀ j, 1 ≤ b j)
    (hall : ∀ J : Finset ι, ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i) (j₀ : ι) :
    ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), j₀ ∉ univ.map J ∧ (A.submatrix J I).det ≠ 0 ∧
      HasMonomialDividing ((∏ r, X (I r)) * ∏ j, rowForm A j ^ (if j ∈ univ.map J then b j - 1 else b j)) c := by
  classical
  -- By Hall's condition no row is zero.
  let family : Arrangement K σ (σ ⊕ ι) :=
    { f := Sum.elim (fun i => Pi.single i 1) fun j => A j
      f_ne_zero := by
        rintro (i | j) h
        · simpa using congrFun h i
        · have : occurring A {j} = ∅ := by ext; simp [show A j = 0 from h]
          exact Nat.ne_of_gt (hb j) (by simpa [this] using hall {j})
      spans := top_unique <| (Pi.basisFun K σ).span_eq.ge.trans <| Submodule.span_mono <|
        Set.range_subset_iff.2 fun i => ⟨inl i, by simp⟩ }
  have hf : family.f = Sum.elim (fun i => Pi.single i 1) fun j => A j := rfl
  obtain ⟨B, hB, hj₀, kept⟩ := exists_basis_kept_without (isBasis_variableBasis hf) (canExchange_of_hall hf hall)
    (j₀ := inr j₀) (by simp [variableBasis]) (by simpa [target] using Nat.ne_of_gt (hb j₀))
  obtain ⟨k, J, I, hJ, hI, hdet⟩ := hB.exists_det_ne_zero hf
  rw [frac_target hf hb, ← hJ, ← hI, Finset.prod_map] at kept
  exact ⟨k, J, I, by rwa [hJ, mem_toRight], hdet, hasMonomialDividing_of_kept hf kept⟩

end List123
end Sec_refined

/- === [criterion] Minimal List123/Criterion.lean === -/
section Sec_criterion
open Finset MvPolynomial
namespace List123
variable {K ι σ : Type*} [Field K] [Fintype σ]

theorem sum_occurring_submodular [DecidableEq ι] (A : Matrix ι σ K) (c : σ → ℕ) (J J' : Finset ι) :
    ∑ i ∈ occurring A (J ∪ J'), c i + ∑ i ∈ occurring A (J ∩ J'), c i ≤
      ∑ i ∈ occurring A J, c i + ∑ i ∈ occurring A J', c i := by
  classical
  rw [← sum_union_inter (s₁ := occurring A J)]
  refine add_le_add (sum_le_sum_of_subset fun i => ?_) (sum_le_sum_of_subset fun i => ?_) <;>
    simp only [mem_union, mem_inter, mem_occurring] <;> grind

theorem exists_mem_of_surplus_neg [Fintype ι] [DecidableEq ι] [Nonempty ι] (h : Finset ι → ℤ) (h_empty : h ∅ = 0)
    (h_ge : ∀ J, -1 ≤ h J) (h_sub : ∀ J J', h (J ∪ J') + h (J ∩ J') ≤ h J + h J') : ∃ j₀, ∀ J, h J < 0 → j₀ ∈ J := by
  by_cases hex : ∃ J, h J < 0
  · obtain ⟨J₀, hJ₀, hmin⟩ := exists_min_image ({J | h J < 0} : Finset (Finset ι)) card (hex.imp (by simp))
    simp only [mem_filter, mem_univ, true_and] at hJ₀ hmin
    obtain ⟨j₀, hj₀⟩ : J₀.Nonempty := nonempty_iff_ne_empty.2 (by rintro rfl; omega)
    refine ⟨j₀, fun J hJ => ?_⟩
    have : h (J₀ ∩ J) < 0 := by linarith [h_sub J₀ J, h_ge (J₀ ∪ J)]
    exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (hmin _ this)) hj₀
  · exact ⟨Classical.arbitrary ι, fun J hJ => (hex ⟨J, hJ⟩).elim⟩

theorem hasMonomialDividing_of_count [CharZero K] [Fintype ι] (A : Matrix ι σ K) (t : ι → ℕ) (c : σ → ℕ)
    (ht : ∀ j, 1 ≤ t j) (h : ∀ J : Finset ι, J.Nonempty → ∑ j ∈ J, t j + #J - 1 ≤ ∑ i ∈ occurring A J, c i) :
    HasMonomialDividing (∏ j, rowForm A j ^ t j) c := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ J, ((∑ i ∈ occurring A J, c i : ℕ) - (∑ j ∈ J, t j + #J : ℕ) : ℤ) < 0 → j₀ ∈ J := by
    refine exists_mem_of_surplus_neg _ (by simp [occurring]) (fun J => ?_) fun J J' => ?_
    · obtain rfl | hJ := J.eq_empty_or_nonempty
      · simp [occurring]
      · have := h J hJ
        omega
    · have := sum_occurring_submodular A c J J'
      have := sum_union_inter (s₁ := J) (s₂ := J') (f := t)
      have := card_union_add_card_inter J J'
      omega
  let b j := t j + if j ≠ j₀ then 1 else 0
  have hall (J : Finset ι) : ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i := by
    rw [sum_add_distrib, ← card_filter, filter_ne']
    by_cases hJ : j₀ ∈ J
    · have := h J ⟨j₀, hJ⟩
      have := card_erase_add_one hJ
      omega
    · have := mt (hj₀ J) hJ
      rw [erase_eq_of_notMem hJ]
      omega
  obtain ⟨k, J, I, hJ, -, hmon⟩ := exists_refined_split A b c (fun j => (ht j).trans (Nat.le_add_right _ _)) hall j₀
  refine hmon.of_dvd (Dvd.dvd.mul_left (prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ ?_) _)
  grind

end List123
end Sec_criterion

end

theorem OMA.solution : OMA.R_arxiv_2208_08809_R2.H1 := by
  intro I J _ _ R a p hp hU
  classical
  let A : Matrix R J ℚ := fun i j => (a i.1 j : ℚ)
  let t : R → ℕ := fun i => p i.1
  have ht : ∀ i : R, 1 ≤ t i := fun i => (hp i.1 i.2).1
  have hcount : ∀ U' : Finset R, U'.Nonempty →
      ∑ i ∈ U', t i + U'.card - 1 ≤ ∑ j ∈ List123.occurring A U', (1 : ℕ) := by
    intro U' _
    let U : Finset I := U'.image Subtype.val
    have hsub : U ⊆ R := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hsum : ∑ i ∈ U', t i + U'.card = ∑ i ∈ U, (p i + 1) := by
      rw [Finset.sum_image (by intro x _ y _ h; exact Subtype.ext h), Finset.sum_add_distrib]
      simp [t]
    have hocc : List123.occurring A U' =
        U.biUnion fun i => Finset.univ.filter fun j => a i j ≠ 0 := by
      ext j
      rw [List123.mem_occurring]
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, A, U, Int.cast_eq_zero, ne_eq]
      exact ⟨fun ⟨i, hi, hmem, hne⟩ => ⟨i, ⟨i, hi, hmem, rfl⟩, hne⟩, fun ⟨_, ⟨i, hi, hmem, rfl⟩, hne⟩ => ⟨i, hi, hmem, hne⟩⟩
    have h := hU U hsub
    rw [Finset.sum_const, smul_eq_mul, mul_one, hocc]
    omega
  obtain ⟨d, hd, hle⟩ := List123.hasMonomialDividing_of_count A t (fun _ => 1) ht hcount
  let Pℤ : MvPolynomial J ℤ := ∏ i ∈ R, (∑ j, MvPolynomial.C (a i j) * MvPolynomial.X j) ^ p i
  let Pℚ : MvPolynomial J ℚ := ∏ i : R, List123.rowForm A i ^ t i
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) Pℤ = Pℚ := by
    simp only [Pℤ, Pℚ, map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_X, eq_intCast]
    rw [← Finset.prod_coe_sort R]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    rw [List123.rowForm_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [A, MvPolynomial.smul_eq_C_mul]
  have hcoeff_ne : MvPolynomial.coeff d Pℤ ≠ 0 := by
    intro h0
    apply hd
    change MvPolynomial.coeff d Pℚ = 0
    rw [← hmap, MvPolynomial.coeff_map, h0, map_zero]
  have hhom : Pℤ.IsHomogeneous (∑ i ∈ R, p i) := by
    refine MvPolynomial.IsHomogeneous.prod R _ _ fun i _ => ?_
    have hlin : (∑ j : J, MvPolynomial.C (a i j) * MvPolynomial.X j).IsHomogeneous 1 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      rw [← zero_add 1]
      exact (MvPolynomial.isHomogeneous_C J (a i j)).mul (MvPolynomial.isHomogeneous_X ℤ j)
    simpa [mul_one] using hlin.pow (p i)
  have hdeg : d.degree = ∑ i ∈ R, p i := by
    have h := hhom (by simpa [MvPolynomial.mem_support_iff] using hcoeff_ne)
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using h
  exact ⟨d, hle, hdeg, hcoeff_ne⟩

