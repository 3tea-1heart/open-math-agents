import OMAStatements.S_optimal_minimum_distance_nonbinary_linear_codes
-- Credit: @Qwert-ly
import Mathlib

/-
We split on weight 13. A word of this weight has a residual code of
dimension seven on ten coordinates. Its dual supplies a weight-six
word on those coordinates. The corresponding shortened code of
length 17 has a unique form up to monomial equivalence. An extension
would give a four-clique in one of the graphs checked below.

In the absence of weight 13, the ternary norm gives an extension to
a divisible code of length 24. The full words of that code give eight
or nine sign rows. Counting proportional columns on subsets of these
rows gives contradictions in both cases.

The common counting lemmas start with MacWilliams identities over
the integers. The function ch is the sum of the two nontrivial
ternary characters. Its value at zero is two.
-/
namespace Ternary23

open Finset

abbrev F := ZMod 3
abbrev Word (n : ℕ) := Fin n → F

def form {n : ℕ} (x y : Word n) : F := ∑ i, x i * y i

def ch (x : F) : ℤ := if x = 0 then 2 else -1

theorem ch_sum (a b : F) : ch (b + a) + ch (b - a) = ch a * ch b := by
  revert a b
  decide

def step (a : ℤ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  v j + a * (if j = 0 then 0 else v (j - 1))

theorem step_comm (a b : ℤ) : Function.Commute (step a) (step b) := by
  intro v
  funext j
  unfold step
  split_ifs <;> ring

def initRow (j : ℕ) : ℤ := if j = 0 then 2 else 0

def row (z w : ℕ) : ℕ → ℤ :=
  (step 2)^[z] ((step (-1))^[w] initRow)

theorem row_z (z w : ℕ) : row (z + 1) w = step 2 (row z w) := by
  unfold row
  rw [Function.iterate_succ_apply']

theorem row_w (z w : ℕ) : row z (w + 1) = step (-1) (row z w) := by
  unfold row
  rw [Function.iterate_succ_apply' (step (-1))]
  exact ((step_comm 2 (-1)).iterate_left z) _

variable {n : ℕ}

def moment (x : Word n) (j : ℕ) : ℤ :=
  ∑ y : Word n, if hammingNorm y = j then ch (form x y) else 0

theorem norm_sum (x : Word n) :
    hammingNorm x = ∑ i, if x i = 0 then 0 else 1 := by
  simp only [hammingNorm, Finset.card_filter, ne_eq, ite_not]

theorem norm_cons (a : F) (x : Word n) :
    hammingNorm (Fin.cons a x : Word (n+1)) =
      (if a = 0 then 0 else 1) + hammingNorm x := by
  rw [norm_sum, norm_sum, Fin.sum_univ_succ]
  simp

theorem form_cons (a b : F) (x y : Word n) :
    form (Fin.cons a x : Word (n+1)) (Fin.cons b y) = a * b + form x y := by
  simp [form, Fin.sum_univ_succ]

theorem ch_three (a b : F) (w j : ℕ) :
    (∑ t : F, if (if t = 0 then 0 else 1) + w = j then ch (a*t+b) else 0) =
      (if w = j then ch b else 0) +
        ch a * (if j = 0 then 0 else if w = j - 1 then ch b else 0) := by
  have h3 (f : F → ℤ) : (∑ t, f t) = f 0 + f 1 + f (-1) := by
    rw [show (univ : Finset F) = {0,1,-1} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rw [h3]
  simp only [ite_true, one_ne_zero, neg_eq_zero, ite_false, zero_add, mul_zero, mul_one,
    mul_neg, add_comm a b, neg_add_eq_sub]
  rw [add_assoc]
  cases j with
  | zero => simp
  | succ j =>
    by_cases hw : w = j
    · simp [hw, Nat.add_comm 1, ch_sum]
    · simp [hw, Nat.add_comm 1]

theorem moment_cons (a : F) (x : Word n) :
    moment (Fin.cons a x : Word (n+1)) = step (ch a) (moment x) := by
  funext j
  unfold moment step
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => F)), Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, norm_cons, form_cons, ch_three]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hj : j = 0 <;> simp [hj]

theorem moment_row (x : Word n) : moment x = row (n - hammingNorm x) (hammingNorm x) := by
  induction n with
  | zero =>
    funext j
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change moment 0 j = _
    rw [hammingNorm_zero]
    change moment (0 : Word 0) j = initRow j
    rw [moment, Fintype.sum_unique]
    simp [initRow, form, ch, hammingNorm, eq_comm]
  | succ n ih =>
    let a := x 0
    let u : Word n := Fin.tail x
    have ex : x = (Fin.cons a u : Word (n+1)) := (Fin.cons_self_tail x).symm
    have le : hammingNorm u ≤ n := by simpa using (hammingNorm_le_card_fintype (x := u))
    rw [ex, moment_cons, ih, norm_cons]
    by_cases ha : a = 0
    · rw [if_pos ha, zero_add, show n + 1 - hammingNorm u = n - hammingNorm u + 1 by omega,
        row_z, show ch a = 2 by simp [ch, ha]]
    · rw [if_neg ha, Nat.add_comm 1, Nat.succ_sub_succ_eq_sub, row_w,
        show ch a = -1 by simp [ch, ha]]

def orth (C : Submodule F (Word n)) (y : Word n) : Prop :=
  ∀ x ∈ C, form x y = 0

theorem form_add (x z y : Word n) : form (x + z) y = form x y + form z y := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem form_sub (x z y : Word n) : form (x - z) y = form x y - form z y := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

open scoped Classical in
theorem sum_ch (C : Submodule F (Word n)) [Fintype C] (y : Word n) :
    (∑ x : C, ch (form x.val y)) = if orth C y then 2 * (Fintype.card C : ℤ) else 0 := by
  split_ifs with h
  · simp [fun x : C => h x.val x.property, ch, mul_comm]
  unfold orth at h
  push Not at h
  obtain ⟨z, hz, hn⟩ := h
  let t : C := ⟨z,hz⟩
  let f (x : C) := ch (form x.val y)
  have hp := Equiv.sum_comp (Equiv.addRight t) f
  have hm := Equiv.sum_comp (Equiv.addRight (-t)) f
  have eq : (∑ x : C, (f (x+t) + f (x + -t))) = ch (form z y) * ∑ x : C, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_eq_add_neg]
    change ch (form (x.val + z) y) + ch (form (x.val - z) y) = _
    rw [form_add, form_sub, ch_sum]
  rw [Finset.sum_add_distrib, show ch (form z y) = -1 by simp [ch, hn]] at eq
  change (∑ x : C, f (x+t)) = _ at hp
  change (∑ x : C, f (x + -t)) = _ at hm
  rw [hp, hm] at eq
  change ∑ x : C, f x = 0
  omega

open scoped Classical in
noncomputable def dualCount (C : Submodule F (Word n)) (j : ℕ) : ℕ :=
  #{y : Word n | hammingNorm y = j ∧ orth C y}

theorem macwilliams (C : Submodule F (Word n)) [Fintype C] (j : ℕ) :
    (∑ x : C, row (n - hammingNorm x.val) (hammingNorm x.val) j) =
      2 * (Fintype.card C : ℤ) * dualCount C j := by
  classical
  simp_rw [← moment_row, moment]
  rw [Finset.sum_comm, dualCount, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hw : hammingNorm y = j
  · simp only [hw, ite_true, true_and, sum_ch]
    split <;> simp
  · simp [hw]

end Ternary23

namespace Ternary23
open Finset

def nz (x : F) : ℕ := if x = 0 then 0 else 1

theorem nz_shift : ∀ a b : F, b ≠ 0 → nz a + nz (a+b) + nz (a-b) = 2 := by
  decide

theorem nz_triple : ∀ a b : F, nz a + nz (a+b) + nz (a-b) =
    2 * nz b + 3 * (if b = 0 then nz a else 0) := by
  decide

variable {n : ℕ}

def wtOn (s : Finset (Fin n)) (x : Word n) : ℕ := ∑ i ∈ s, nz (x i)

theorem wtOn_univ (x : Word n) : wtOn univ x = hammingNorm x := by
  rw [norm_sum]
  rfl

theorem wtOn_of_support {s : Finset (Fin n)} {x : Word n}
    (h : ∀ i ∉ s, x i = 0) : wtOn s x = hammingNorm x := by
  rw [← wtOn_univ]
  exact Finset.sum_subset (subset_univ s) fun i _ hi => by simp [h i hi,nz]

theorem wtOn_three (s : Finset (Fin n)) (x u : Word n) :
    wtOn s x + wtOn s (x+u) + wtOn s (x-u) =
      2 * wtOn s u + 3 * wtOn (s.filter (fun i => u i = 0)) x := by
  simp only [wtOn, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => nz_triple (x i) (u i)

theorem coord_bound (C : Submodule F (Word n)) [Fintype C] (i : Fin n) :
    3 * (∑ x : C, nz (x.val i)) ≤ 2 * Fintype.card C := by
  by_cases h : ∀ u : C, u.val i = 0
  · simp [h,nz]
  push Not at h
  obtain ⟨u, hu⟩ := h
  let f : C → ℕ := fun x => nz (x.val i)
  have hp := Equiv.sum_comp (Equiv.addRight u) f
  have hm := Equiv.sum_comp (Equiv.addRight (-u)) f
  change (∑ x : C, f (x+u)) = _ at hp
  change (∑ x : C, f (x + -u)) = _ at hm
  have he : ∑ x : C, (f x + f (x+u) + f (x + -u)) = ∑ _ : C, 2 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_eq_add_neg]
    exact nz_shift (x.val i) (u.val i) hu
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, hm, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at he
  change 3 * (∑ x : C, f x) ≤ _
  omega

theorem total_bound (C : Submodule F (Word n)) [Fintype C] (s : Finset (Fin n)) :
    3 * (∑ x : C, wtOn s x.val) ≤ s.card * (2 * Fintype.card C) := by
  unfold wtOn
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => coord_bound C i

/-
A subcode supported on at most 16 coordinates has dimension at most two.
The sum of the three weights in a coset of a line is used repeatedly.
-/
theorem small_support (C : Submodule F (Word n)) [Fintype C] (s : Finset (Fin n))
    (hs : s.card ≤ 16) (hc : ∀ x ∈ C, ∀ i ∉ s, x i = 0)
    (hw : ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x) :
    Fintype.card C < 27 := by
  classical
  by_contra! hN
  have eq (x : C) : wtOn s x.val = hammingNorm x.val := wtOn_of_support (hc _ x.property)
  have hmin : ∃ u : C, hammingNorm u.val = 11 := by
    by_contra! hn
    have low : ∑ _x : C, 12 ≤ ∑ x : C, (wtOn s x.val + (if x = 0 then 12 else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      have nzx : x.val ≠ 0 := fun e => hx (Subtype.ext e)
      rw [eq]
      have := hw _ x.property nzx
      have := hn x
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at low
    have upper := (total_bound C s).trans (Nat.mul_le_mul_right _ hs)
    omega
  obtain ⟨u, hu⟩ := hmin
  let t := s.filter (fun i => u.val i = 0)
  have ht : t.card ≤ 5 := by
    have p : (s.filter (fun i => ¬ u.val i = 0)).card = 11 := by
      rw [← hu, ← eq, wtOn]
      simp only [Finset.card_filter, ite_not, nz]
    have q := Finset.card_filter_add_card_filter_not (s := s) (fun i => u.val i = 0)
    unfold t
    omega
  have low : ∑ _x : C, 4 ≤ ∑ x : C, (wtOn t x.val +
      (if x = 0 then 4 else 0) + (if x = u then 4 else 0) + (if x = -u then 4 else 0)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h1 : x = 0
    · rw [if_pos h1]
      omega
    by_cases h2 : x = u
    · rw [if_pos h2]
      omega
    by_cases h3 : x = -u
    · rw [if_pos h3]
      omega
    have lower (z : C) (hz : z ≠ 0) : 11 ≤ wtOn s z.val := by
      rw [eq]
      exact hw _ z.property (fun e => hz (Subtype.ext e))
    have l1 := lower x h1
    have l2 := lower (x + u) (fun h => h3 (eq_neg_of_add_eq_zero_left h))
    have l3 := lower (x - u) (sub_ne_zero.mpr h2)
    change 11 ≤ wtOn s (x.val + u.val) at l2
    change 11 ≤ wtOn s (x.val - u.val) at l3
    have e := wtOn_three s x.val u.val
    rw [eq u, hu] at e
    unfold t
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at low
  have upper := (total_bound C t).trans (Nat.mul_le_mul_right _ ht)
  omega

theorem dim_small (C : Submodule F (Word n)) (s : Finset (Fin n)) (hs : s.card ≤ 16)
    (hc : ∀ x ∈ C, ∀ i ∉ s, x i = 0)
    (hw : ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x) : Module.finrank F C ≤ 2 := by
  classical
  let _ := Fintype.ofFinite C
  have h := small_support C s hs hc hw
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card] at h
  by_contra! hx
  have h3 : 3 ^ 3 ≤ 3 ^ Module.finrank F C :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

def evalAt (C : Submodule F (Word n)) (i : Fin n) : C →ₗ[F] F :=
  (LinearMap.proj i).comp C.subtype

theorem dim_seventeen (D : Submodule F (Word 17))
    (hw : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x) : Module.finrank F D ≤ 3 := by
  let p := evalAt D 0
  let E := (LinearMap.ker p).map D.subtype
  have h : Module.finrank F E ≤ 2 := by
    apply dim_small E (univ.erase 0) (by decide)
    · rintro x ⟨z,hz,rfl⟩ i hi
      have he : i = 0 := by simpa using hi
      subst i
      exact LinearMap.mem_ker.mp hz
    · rintro x ⟨z,hz,rfl⟩ hn
      exact hw z.val z.property hn
  unfold E at h
  rw [Submodule.finrank_map_subtype_eq] at h
  have hp := p.finrank_range_add_finrank_ker
  have hq := (LinearMap.range p).finrank_le
  rw [Module.finrank_self] at hq
  omega

theorem full_seventeen (D : Submodule F (Word 17)) (hd : Module.finrank F D = 3)
    (hw : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x) (i : Fin 17) : ∃ x ∈ D, x i ≠ 0 := by
  by_contra! he
  have hs : (univ.erase i).card ≤ 16 := by simp
  have h := dim_small D (univ.erase i) hs (by
    intro x hx j hj
    have e : j = i := by simpa using hj
    exact e.symm ▸ he x hx) hw
  omega

end Ternary23

namespace Ternary23
open Finset

def total : Word 6 →ₗ[F] F where
  toFun x := ∑ i, x i
  map_add' a b := by simp [sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

def H := LinearMap.ker total

theorem dimH : Module.finrank F H = 5 := by
  have r : LinearMap.range total = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨fun i => if i = 0 then x else 0, by simp [total]⟩
  have h := total.finrank_range_add_finrank_ker
  rw [r, finrank_top, Module.finrank_self, show Module.finrank F (Word 6) = 6 by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]] at h
  unfold H
  omega

def Base (D : Submodule F (Word 17)) : Prop :=
  Module.finrank F D = 3 ∧ ∀ d ∈ D, d ≠ 0 → 11 ≤ hammingNorm d

def Good (D : Submodule F (Word 17)) (T : H →ₗ[F] Word 17) : Prop :=
  ∀ h : H, h ≠ 0 → ∀ d ∈ D, 11 ≤ hammingNorm h.val + hammingNorm (T h + d)

abbrev Rearrange := (Fin 6 ⊕ Fin 17) ≃ Fin 23

theorem exists_rearrange (y : Word 23) (hy : hammingNorm y = 6) :
    ∃ e : Rearrange, (∀ i, y (e (Sum.inl i)) ≠ 0) ∧ ∀ i, y (e (Sum.inr i)) = 0 := by
  let p := fun i => y i ≠ 0
  have h₁ : Fintype.card {i // p i} = 6 := by
    rw [Fintype.card_subtype]
    exact hy
  have h₂ : Fintype.card {i // ¬p i} = 17 := by
    rw [Fintype.card_subtype_compl p, Fintype.card_fin, h₁]
  let a := (Fintype.equivFinOfCardEq h₁).symm
  let b := (Fintype.equivFinOfCardEq h₂).symm
  refine ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl p), fun i => (a i).property,
    fun i => not_not.mp (b i).property⟩

theorem split_sum {A : Type} [AddCommMonoid A] (e : Rearrange) (f : Fin 23 → A) :
    (∑ i, f i) = (∑ i, f (e (Sum.inl i))) + ∑ i, f (e (Sum.inr i)) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]

def front (e : Rearrange) (y : Word 23) : Word 23 →ₗ[F] Word 6 where
  toFun x i := x (e (Sum.inl i)) * y (e (Sum.inl i))
  map_add' x z := by ext i; simp [add_mul]
  map_smul' c x := by ext i; simp [mul_assoc]

def back (e : Rearrange) : Word 23 →ₗ[F] Word 17 where
  toFun x i := x (e (Sum.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_norm (e : Rearrange) (y : Word 23)
    (hy : ∀ i, y (e (Sum.inl i)) ≠ 0) (x : Word 23) :
    hammingNorm x = hammingNorm (front e y x) + hammingNorm (back e x) := by
  rw [norm_sum, norm_sum, norm_sum, split_sum e]
  simp [front, back, mul_eq_zero, hy]
  rfl

end Ternary23

namespace Ternary23
open Finset
open Module

variable {D : Submodule F (Word 17)}

/-- The evaluation functionals occurring in at least two positions up to sign. -/
def doubled (D : Submodule F (Word 17)) : Set (Dual F D) :=
  {f | ∃ i j : Fin 17, i ≠ j ∧ f = evalAt D i ∧
    (evalAt D j = f ∨ evalAt D j = -f)}

theorem signs : ∀ x : F, x ≠ 0 → x = 1 ∨ x = -1 := by decide

theorem dual_finite (D : Submodule F (Word 17)) : Finite (Dual F D) :=
  Finite.of_injective (fun f : Dual F D => (f : D → F)) DFunLike.coe_injective

theorem undo_scaling {V : Type} [AddCommGroup V] [Module F V]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) {f g : V}
    (h : u⁻¹ • f = v⁻¹ • g) : g = f ∨ g = -f := by
  have he : g = (v*u⁻¹) • f := by
    rw [mul_smul,h,smul_inv_smul₀ hv]
  rcases signs _ (mul_ne_zero hv (inv_ne_zero hu)) with h1|h1
  · left
    rw [he,h1,one_smul]
  · right
    rw [he,h1,neg_smul,one_smul]

theorem repeated_on (hD : Base D) (x : D) (hx : x ≠ 0) :
    ∃ f ∈ doubled D, f x ≠ 0 := by
  classical
  let S := {i : Fin 17 // x.val i ≠ 0}
  have hs : 11 ≤ Fintype.card S := by
    rw [Fintype.card_subtype]
    exact hD.2 x.val x.property (fun h => hx (Subtype.ext h))
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by omega)
  let a (i : S) : Dual F D := (x.val i.val)⁻¹ • evalAt D i.val
  have ha (i : S) : a i x = 1 := by
    change (x.val i.val)⁻¹ * x.val i.val = 1
    exact inv_mul_cancel₀ i.property
  let e := Dual.eval F D x
  have he : LinearMap.range e = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨t • a j, ?_⟩
    rw [map_smul, show e (a j) = 1 from ha j, smul_eq_mul, mul_one]
  let _ := dual_finite D
  let _ := Fintype.ofFinite (LinearMap.ker e)
  have hc : Fintype.card (LinearMap.ker e) = 9 := by
    have h := e.finrank_range_add_finrank_ker
    rw [he, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq, hD.1] at h
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card,
      show Module.finrank F (LinearMap.ker e) = 2 by omega]
    decide
  let t : S → LinearMap.ker e := fun i => ⟨a i - a j, by
    rw [LinearMap.mem_ker, map_sub, show e (a i) = 1 from ha i,
      show e (a j) = 1 from ha j, sub_self]⟩
  obtain ⟨u,v,huv,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by omega)
  have ht : a u - a j = a v - a j := congrArg Subtype.val heq
  have h : a u = a v := sub_left_inj.mp ht
  refine ⟨evalAt D u.val, ⟨u.val,v.val,fun hh => huv (Subtype.ext hh),rfl,?_⟩,u.property⟩
  exact undo_scaling u.property v.property h

theorem doubled_basis (hD : Base D) : ∃ b : Module.Basis (Fin 3) F (Dual F D),
    ∀ i, b i ∈ doubled D := by
  classical
  have co : (Submodule.span F (doubled D)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x ∈ ((Submodule.span F (doubled D)).dualCoannihilator : Set D) at hx
    rw [Submodule.coe_dualCoannihilator_span] at hx
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨f,hf,hne⟩ := repeated_on hD x hn
    exact hne (hx f hf)
  have full : Submodule.span F (doubled D) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (doubled D)),
      co, Submodule.dualAnnihilator_bot]
  obtain ⟨s,hs,hsp,hl⟩ := exists_linearIndependent F (doubled D)
  rw [full] at hsp
  let b : Module.Basis s F (Dual F D) := Module.Basis.mk hl (by simpa using hsp.ge)
  let _ := dual_finite D
  let _ := Fintype.ofFinite s
  have hc : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, hD.1]
  let i := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex i, fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  simpa [b] using hs (i.symm j).property

def pt : Fin 13 → Word 3 := ![
  ![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![0,1,1], ![0,1,2], ![1,0,1],
  ![1,0,2], ![1,1,0], ![1,1,2], ![1,2,0], ![1,2,1], ![1,2,2]]

def line : Fin 13 → Finset (Fin 13) := ![
  {1,2,4,5}, {0,2,6,7}, {0,1,8,10}, {3,5,7,10}, {0,5,9,11}, {0,3,4,12},
  {1,7,9,12}, {1,3,6,11}, {2,10,11,12}, {4,6,9,10}, {2,3,8,9}, {4,7,8,11}, {5,6,8,12}]

theorem pt_ne : ∀ i, pt i ≠ 0 := by decide +kernel

theorem pt_distinct : ∀ i j, pt i = pt j ∨ pt i = -pt j → i = j := by
  decide +kernel

theorem pt_all (v : Word 3) (h : v ≠ 0) : ∃ i, v = pt i ∨ v = -pt i := by
  have q : ∀ a b c : F, (![a,b,c] : Word 3) ≠ 0 →
      ∃ i, (![a,b,c] : Word 3) = pt i ∨ (![a,b,c] : Word 3) = -pt i := by
    decide +kernel
  have e : (![v 0,v 1,v 2] : Word 3) = v := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ q (v 0) (v 1) (v 2) (by rw [e]; exact h)

theorem pt_basis : ∀ i : Fin 3, pt ⟨i.val, by omega⟩ = Pi.single i 1 := by
  decide +kernel

theorem line_mem : ∀ i j, j ∈ line i ↔ form (pt i) (pt j) = 0 := by
  decide +kernel

theorem line_count : ∀ i, (line i).card = 4 := by decide +kernel

theorem line_inter : ∀ p q, ((line p).filter (fun r => q ∈ line r)).card =
    1 + if q = p then 3 else 0 := by decide +kernel

def multiplicity (g : Fin 17 → Fin 13) (p : Fin 13) : ℕ := #{i | g i = p}

theorem mass (g : Fin 17 → Fin 13) : ∑ p, multiplicity g p = 17 := by
  unfold multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem mult_le_two (g : Fin 17 → Fin 13) (hl : ∀ r, ∑ p ∈ line r, multiplicity g p ≤ 6)
    (p : Fin 13) : multiplicity g p ≤ 2 := by
  have upper : ∑ r ∈ line p, ∑ q ∈ line r, multiplicity g q ≤ 24 := by
    apply (Finset.sum_le_card_nsmul _ _ 6 (fun r _ => hl r)).trans
    simp [line_count]
  have e (r : Fin 13) : ∑ q ∈ line r, multiplicity g q =
      ∑ q, if q ∈ line r then multiplicity g q else 0 := by simp
  simp_rw [e] at upper
  rw [Finset.sum_comm] at upper
  have ee (q : Fin 13) : (∑ r ∈ line p, if q ∈ line r then multiplicity g q else 0) =
      multiplicity g q + if q = p then 3 * multiplicity g q else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, line_inter, smul_eq_mul]
    split <;> omega
  simp_rw [ee] at upper
  rw [Finset.sum_add_distrib, mass, Finset.sum_ite_eq'] at upper
  simp only [Finset.mem_univ, ite_true] at upper
  omega

def layout (D : Submodule F (Word 17)) (g : Fin 17 → Fin 13) : Prop :=
  ∃ (A : D ≃ₗ[F] Word 3) (s : Word 17), (∀ i, s i ≠ 0) ∧
    ∀ x : D, ∀ i, x.val i = s i * form (pt (g i)) (A x)

theorem layout_exists (hD : Base D) : ∃ g, layout D g ∧
    (∀ i : Fin 3, 2 ≤ multiplicity g ⟨i.val,by omega⟩) := by
  classical
  obtain ⟨b,hb⟩ := doubled_basis hD
  let A : D →ₗ[F] Word 3 := LinearMap.pi b
  have expands (x : D) (f : Dual F D) : form (b.equivFun f) (A x) = f x := by
    have h := congrArg (fun z : Dual F D => z x) (b.equivFun.symm_apply_apply f)
    rw [Module.Basis.equivFun_symm_apply] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    apply Subtype.ext
    funext i
    have h := expands x (evalAt D i)
    rw [hx] at h
    exact h.symm.trans (by simp [form])
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hD.1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).mp inj
  have rep (i : Fin 17) : ∃ p, b.equivFun (evalAt D i) = pt p ∨
      b.equivFun (evalAt D i) = -pt p := by
    apply pt_all
    obtain ⟨x,hx,hn⟩ := full_seventeen D hD.1 hD.2 i
    intro h
    have h0 : evalAt D i = 0 := b.equivFun.injective (h.trans (map_zero b.equivFun).symm)
    exact hn (DFunLike.congr_fun h0 ⟨x,hx⟩)
  choose g hg using rep
  use g
  constructor
  · let s : Word 17 := fun i => if b.equivFun (evalAt D i) = pt (g i) then 1 else -1
    refine ⟨LinearEquiv.ofBijective A ⟨inj,sur⟩, s, ?_, ?_⟩
    · intro i
      unfold s
      split <;> simp
    intro x i
    change evalAt D i x = s i * form (pt (g i)) (A x)
    rw [← expands]
    unfold s
    split_ifs with he
    · rw [he,one_mul]
    · rw [(hg i).resolve_left he]
      simp [form,Finset.sum_neg_distrib]
  intro i
  obtain ⟨j,k,hjk,hj,hk⟩ := hb i
  let t : Fin 13 := ⟨i.val,by omega⟩
  have hh : b.equivFun (evalAt D j) = pt t := by
    rw [← hj, show pt t = _ from pt_basis i]
    funext z
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  have gj : g j = t := by
    apply pt_distinct
    rcases hg j with he|he
    · exact Or.inl (he.symm.trans hh)
    · exact Or.inr (by rw [← hh,he,neg_neg])
  have gk : g k = t := by
    apply pt_distinct
    have hh' : b.equivFun (evalAt D k) = pt t ∨ b.equivFun (evalAt D k) = -pt t := by
      rcases hk with he|he
      · left; rw [he,hj,hh]
      · right; rw [he,map_neg,hj,hh]
    rcases hg k with he|he <;> rcases hh' with ht|ht <;>
      simp only [he] at ht
    · exact Or.inl ht
    · exact Or.inr ht
    · exact Or.inr (neg_eq_iff_eq_neg.mp ht)
    · exact Or.inl (neg_injective ht)
  have hsub : ({j,k} : Finset (Fin 17)) ⊆ univ.filter (fun u => g u = t) := by
    intro u hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hu with h|h
    · exact h.symm ▸ gj
    · exact (Finset.mem_singleton.mp h).symm ▸ gk
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hjk] at hc
  exact hc

theorem layout_lines (hD : Base D) {g : Fin 17 → Fin 13} (hg : layout D g) (r : Fin 13) :
    ∑ p ∈ line r, multiplicity g p ≤ 6 := by
  obtain ⟨A,s,hs,he⟩ := hg
  let x := A.symm (pt r)
  have heq : A x = pt r := A.apply_symm_apply (pt r)
  have hn : x.val ≠ 0 := by
    intro hz
    have h : x = 0 := Subtype.ext hz
    rw [h,map_zero] at heq
    exact pt_ne r heq.symm
  have hmem (i : Fin 17) : g i ∈ line r ↔ x.val i = 0 := by
    rw [line_mem, he x i,heq,mul_eq_zero,or_iff_right (hs i)]
    simp [form,mul_comm]
  have hw := hD.2 x.val x.property hn
  unfold multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun i => x.val i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [hammingNorm, ne_eq] at hw
  omega

end Ternary23

namespace Ternary23
open Finset Module

variable {n m : ℕ}

theorem form_symm (x y : Word n) : form x y = form y x := by
  simp [form, mul_comm]

/-
Weights and the quadratic form agree modulo three. If 13 is absent,
the next lemmas rule out the remaining weights congruent to one.
-/
def norm3 (x : Word n) : F := form x x

theorem norm3_eq (x : Word n) : norm3 x = (hammingNorm x : F) := by
  have he : ∀ t : F, t*t = (nz t : F) := by decide
  rw [← wtOn_univ]
  simp only [norm3,form,wtOn, Nat.cast_sum, he]

theorem residue {x : Word n} {r : ℕ} (h : norm3 x = (r : F)) :
    hammingNorm x % 3 = r % 3 :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((norm3_eq _).symm.trans h)

theorem norm3_add (x y : Word n) :
    norm3 (x+y) = norm3 x + norm3 y + 2 * form x y := by
  unfold norm3
  rw [form_add, form_symm x, form_add, form_symm y (x+y), form_add, form_symm y x]
  ring

theorem norm3_sub (x y : Word n) :
    norm3 (x-y) = norm3 x + norm3 y - 2 * form x y := by
  unfold norm3
  rw [form_sub, form_symm x, form_sub, form_symm y (x-y), form_sub, form_symm y x]
  ring

def dotL (c : Word n) : Word n →ₗ[F] F where
  toFun y := form y c
  map_add' x y := form_add x y c
  map_smul' a x := by simp [form, Finset.mul_sum, mul_assoc]

theorem residual_proj (c : Word n) (hc : hammingNorm c + m = n) :
    ∃ p : Word n →ₗ[F] Word m, p c = 0 ∧
      ∀ x : Word n, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
        2 * hammingNorm c + 3 * hammingNorm (p x) := by
  let s := univ.filter fun i => c i = 0
  have h : s.card = m := by
    have he := Finset.card_filter_add_card_filter_not (s := univ) (fun i => c i = 0)
    rw [card_univ, Fintype.card_fin] at he
    exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (he.trans hc.symm))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = m by simpa using h)).symm
  let p : Word n →ₗ[F] Word m := LinearMap.pi fun i => LinearMap.proj (e i).val
  refine ⟨p,funext (fun i => (Finset.mem_filter.mp (e i).property).2),fun x => ?_⟩
  have hv : hammingNorm (p x) = wtOn s x := by
    rw [← wtOn_univ]
    change (∑ i, nz (x (e i).val)) = ∑ i ∈ s, nz (x i)
    rw [Equiv.sum_comp e (fun i => nz (x i.val))]
    exact Finset.sum_attach s (fun i => nz (x i))
  have he := wtOn_three univ x c
  simp only [wtOn_univ] at he
  rw [hv]
  exact he

def Min11 (C : Submodule F (Word n)) : Prop :=
  ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x

theorem low_three {C : Submodule F (Word n)} (hw : Min11 C)
    {c x : Word n} (hc : c ∈ C) (hx : x ∈ C) (hn : x ≠ 0) (hp : x ≠ -c) (hm : x ≠ c) :
    11 ≤ hammingNorm x ∧ 11 ≤ hammingNorm (x+c) ∧ 11 ≤ hammingNorm (x-c) :=
  ⟨hw x hx hn, hw _ (C.add_mem hx hc) (fun h => hp (eq_neg_of_add_eq_zero_left h)),
    hw _ (C.sub_mem hx hc) (sub_ne_zero.mpr hm)⟩

theorem low_three_dot {C : Submodule F (Word n)} (hw : Min11 C)
    {c x : Word n} (hc : c ∈ C) (hq : norm3 c = 1)
    (hx : x ∈ C) (hn : x ≠ 0) (ho : form x c = 0) :
    11 ≤ hammingNorm x ∧ 11 ≤ hammingNorm (x+c) ∧ 11 ≤ hammingNorm (x-c) := by
  apply low_three hw hc hx hn
  · intro h
    have he : dotL c (-c) = -norm3 c := map_neg (dotL c) c
    rw [h, show form (-c) c = _ from he, hq] at ho
    exact neg_ne_zero.mpr one_ne_zero ho
  · rintro rfl
    exact one_ne_zero (hq.symm.trans ho)

variable {C : Submodule F (Word 23)}

def Missing (C : Submodule F (Word 23)) (w : ℕ) : Prop :=
  ∀ x ∈ C, hammingNorm x ≠ w

theorem low_norm_one (hw : Min11 C) (h13 : Missing C 13)
    {x : Word 23} (hx : x ∈ C) (hn : norm3 x = 1) : 16 ≤ hammingNorm x := by
  have h := residue (r := 1) hn
  have lo := hw x hx (by rintro rfl; simp [norm3_eq] at hn)
  have := h13 x hx
  omega

theorem lift_one (hw : Min11 C) (h13 : Missing C 13)
    {c : Word 23} (hc : c ∈ C) (hq : norm3 c = 1) {y : Word 23}
    (hy : y ∈ C) (hn : y ≠ 0) (ho : form y c = 0)
    (hs : hammingNorm y + hammingNorm (y+c) + hammingNorm (y-c) = 35) :
    norm3 y = 2 := by
  have ⟨h1,h2,h3⟩ := low_three_dot hw hc hq hy hn ho
  have h4 := h13 y hy
  have h5 := h13 _ (C.add_mem hy hc)
  have h6 := h13 _ (C.sub_mem hy hc)
  have he : norm3 (y+c) = norm3 (y-c) := by
    rw [norm3_add, norm3_sub, ho]
    ring
  have h7 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    (((norm3_eq _).symm.trans he).trans (norm3_eq _))
  have h8 : hammingNorm y = 11 := by omega
  rw [norm3_eq, h8]
  decide

theorem lift_small (hw : Min11 C) (h13 : Missing C 13)
    {c : Word 23} (hc : c ∈ C) (hq : norm3 c = 1) {y : Word 23}
    (hy : y ∈ C) (hn : y ≠ 0) (ho : form y c = 0)
    (hs : hammingNorm y + hammingNorm (y+c) + hammingNorm (y-c) ≤ 41) :
    norm3 y ≠ 0 := by
  intro hz
  have h1 := hw _ hy hn
  have h2 := low_norm_one hw h13 (C.add_mem hy hc) (by simp [norm3_add, hz, hq, ho])
  have h3 := low_norm_one hw h13 (C.sub_mem hy hc) (by simp [norm3_sub, hz, hq, ho])
  omega

theorem seven_sur (hd : finrank F C = 8) (hw : Min11 C)
    {c : Word 23} (hc : c ∈ C) (hc16 : hammingNorm c = 16) (hq : norm3 c = 1)
    (p : Word 23 →ₗ[F] Word 7)
    (ps : ∀ x, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
      2 * hammingNorm c + 3 * hammingNorm (p x)) :
    ∀ u : Word 7, ∃ x ∈ C, p x = u ∧ form x c = 0 := by
  let φ := (p.prod (dotL c)).comp C.subtype
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro y he
    change (p y.val, form y.val c) = (0,0) at he
    obtain ⟨p0,h0⟩ := Prod.mk.inj he
    apply Subtype.ext
    change y.val = 0
    by_contra hn
    have hh := low_three_dot hw hc hq y.property hn h0
    have hu := ps y.val
    rw [p0, hammingNorm_zero] at hu
    omega
  have sur : Function.Surjective φ := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
    rw [hd, finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro u
  obtain ⟨x,hx⟩ := sur (u,0)
  change (p x.val, form x.val c) = (u,0) at hx
  exact ⟨x.val,x.property, Prod.mk.inj hx⟩

theorem no_sixteen (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    Missing C 16 := by
  intro c hc hc16
  have hq : norm3 c = 1 := by rw [norm3_eq, hc16]; decide
  obtain ⟨p,_,ps⟩ := residual_proj (m := 7) c (by omega)
  have hl := seven_sur hd hw hc hc16 hq p ps
  have lo (x : Word 23) (hx : x ∈ C) (ho : form x c = 0)
      (hn : hammingNorm (p x) = 1) : norm3 x = 2 := by
    have hs := ps x
    apply lift_one hw h13 hc hq hx _ ho (by omega)
    rintro rfl
    simp at hn
  have lb (x : Word 23) (hx : x ∈ C) (ho : form x c = 0)
      (hn : 1 ≤ hammingNorm (p x) ∧ hammingNorm (p x) ≤ 3) : norm3 x ≠ 0 := by
    have hs := ps x
    apply lift_small hw h13 hc hq hx _ ho (by omega)
    rintro rfl
    simp at hn
  let u : Fin 3 → Word 7 := ![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0]]
  choose x hx he ho using fun i => hl (u i)
  have h1 : ∀ i, hammingNorm (u i) = 1 := by decide +kernel
  have h2 : ∀ i j, i ≠ j → hammingNorm (u i + u j) = 2 ∧ hammingNorm (u i - u j) = 2 := by
    decide +kernel
  have h3 : hammingNorm (u 0 + u 1 + u 2) = 3 := by decide +kernel
  have hn (i) : norm3 (x i) = 2 := lo _ (hx i) (ho i) (by rw [he,h1])
  have hxy (i j) (hij : i ≠ j) : form (x i) (x j) = 0 := by
    have ha := lb _ (C.add_mem (hx i) (hx j)) (by simp [form_add,ho])
      (by rw [map_add,he,he,(h2 i j hij).1]; decide)
    have hb := lb _ (C.sub_mem (hx i) (hx j)) (by simp [form_sub,ho])
      (by rw [map_sub,he,he,(h2 i j hij).2]; decide)
    rw [norm3_add,hn,hn] at ha
    rw [norm3_sub,hn,hn] at hb
    exact (show ∀ a : F, 2+2+2*a ≠ 0 → 2+2-2*a ≠ 0 → a = 0 by decide) _ ha hb
  have bad := lb _ (C.add_mem (C.add_mem (hx 0) (hx 1)) (hx 2))
    (by simp [form_add,ho]) (by rw [map_add,map_add,he,he,he,h3]; decide)
  apply bad
  rw [norm3_add,norm3_add,form_add,hn,hn,hn,hxy 0 1 (by decide),
    hxy 0 2 (by decide),hxy 1 2 (by decide)]
  decide

end Ternary23

namespace Ternary23
open Finset Module
variable {n : ℕ}

theorem nonzero_ker {E G : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup G] [Module F G] [FiniteDimensional F G] (f : E →ₗ[F] G)
    (h : finrank F G < finrank F E) : ∃ x : E, x ≠ 0 ∧ f x = 0 := by
  have he := f.finrank_range_add_finrank_ker
  have hu := (LinearMap.range f).finrank_le
  have ht : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos
    (R := F) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker f)
  exact ⟨x.val, fun h => hx (Subtype.ext h), x.property⟩

theorem iso_three (K : Submodule F (Word n)) (hK : 3 ≤ finrank F K) :
    ∃ x ∈ K, x ≠ 0 ∧ norm3 x = 0 := by
  by_contra! h
  have hk : Nontrivial K := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have pick (u v : Word n) : ∃ x ∈ K, x ≠ 0 ∧ form x u = 0 ∧ form x v = 0 := by
    obtain ⟨x,hx,he⟩ := nonzero_ker (((dotL u).prod (dotL v)).comp K.subtype)
      (by rw [finrank_prod,finrank_self]; omega)
    exact ⟨x.val,x.property,fun h0 => hx (Subtype.ext h0),
      congrArg Prod.fst he,congrArg Prod.snd he⟩
  have same {x y : Word n} (hx : x ∈ K) (hy : y ∈ K)
      (hn : x ≠ 0) (hm : y ≠ 0) (ho : form y x = 0) :
      x+y ≠ 0 ∧ norm3 x = norm3 y := by
    have he : x+y ≠ 0 := by
      intro h0
      have e := form_add x y x
      rw [ho,add_zero,h0, show form (0 : Word n) x = 0 by simp [form]] at e
      exact h _ hx hn e.symm
    have ha := h _ (K.add_mem hx hy) he
    rw [norm3_add,form_symm x y,ho,mul_zero,add_zero] at ha
    exact ⟨he,(show ∀ a b : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a = b by decide)
      _ _ (h _ hx hn) (h _ hy hm) ha⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : K)
  have hn : x.val ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨y,hy,hm,ho,_⟩ := pick x.val x.val
  obtain ⟨z,hz,hp,h1,h2⟩ := pick x.val y
  obtain ⟨he,ha⟩ := same x.property hy hn hm ho
  have hb := (same x.property hz hn hp h1).2
  have hc := (same (K.add_mem x.property hy) hz he hp
    (by rw [form_symm, form_add, form_symm _ z, form_symm y z, h1,h2,add_zero])).2
  rw [norm3_add,form_symm x.val y,ho,mul_zero,add_zero,← ha,← hb] at hc
  exact h _ x.property hn (add_left_cancel (hc.trans (add_zero _).symm))

variable {C : Submodule F (Word 23)}

theorem no_one (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13)
    (c : Word 23) (hc : c ∈ C) : norm3 c ≠ 1 := by
  have h16 := no_sixteen hd hw h13
  have high (x : Word 23) (hx : x ∈ C) (hq : norm3 x = 1) : 19 ≤ hammingNorm x := by
    have h := low_norm_one hw h13 hx hq
    have h1 := h16 x hx
    have h2 := residue (r := 1) hq
    omega
  intro hq
  have lo := high c hc hq
  have hi : hammingNorm c ≤ 23 := by simpa using hammingNorm_le_card_fintype (x := c)
  let m := 23 - hammingNorm c
  obtain ⟨p,_,hs⟩ := residual_proj (m := m) c (by unfold m; omega)
  let f := (p.prod (dotL c)).comp C.subtype
  let K := (LinearMap.ker f).map C.subtype
  have hK : 3 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have he := f.finrank_range_add_finrank_ker
    have hu := (LinearMap.range f).finrank_le
    rw [finrank_prod,finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
    rw [hd] at he
    have hmm : m ≤ 4 := by unfold m; omega
    omega
  obtain ⟨y,⟨x,hx,rfl⟩,hn,h0⟩ := iso_three K hK
  have he : f x = 0 := hx
  change (p x.val, form x.val c) = (0,0) at he
  obtain ⟨hp,ho⟩ := Prod.mk.inj he
  have h1 := hw _ x.property hn
  change norm3 x.val = 0 at h0
  have h2 := high _ (C.add_mem x.property hc) (by rw [norm3_add,h0,hq,ho]; ring)
  have h3 := high _ (C.sub_mem x.property hc) (by rw [norm3_sub,h0,hq,ho]; ring)
  have hh := hs x.val
  rw [hp,hammingNorm_zero] at hh
  omega

theorem extra_coord (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    ∃ f : Word 23 →ₗ[F] F, ∀ x ∈ C, norm3 x + f x * f x = 0 := by
  have no := no_one hd hw h13
  by_cases hz : ∀ x ∈ C, norm3 x = 0
  · exact ⟨0, by intro x hx; simp [hz x hx]⟩
  push Not at hz
  obtain ⟨c,hc,hq⟩ := hz
  have he : norm3 c = 2 :=
    (show ∀ a : F, a ≠ 0 → a ≠ 1 → a = 2 by decide) _ hq (no _ hc)
  refine ⟨dotL c,fun x hx => ?_⟩
  have hp := no _ (C.add_mem hx hc)
  have hm := no _ (C.sub_mem hx hc)
  rw [norm3_add,he] at hp
  rw [norm3_sub,he] at hm
  exact (show ∀ a b : F, a ≠ 1 → a+2+2*b ≠ 1 → a+2-2*b ≠ 1 → a+b*b = 0 by decide)
    _ (form x c) (no x hx) hp hm

def DivCode (D : Submodule F (Word 24)) : Prop :=
  finrank F D = 8 ∧ ∀ x ∈ D, x ≠ 0 → 12 ≤ hammingNorm x ∧ hammingNorm x % 3 = 0

def extend24 (f : Word 23 →ₗ[F] F) : Word 23 →ₗ[F] Word 24 where
  toFun x := Fin.cons (f x) x
  map_add' a b := by funext i; cases i using Fin.cases <;> simp
  map_smul' r a := by funext i; cases i using Fin.cases <;> simp

theorem divisible_of_missing (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    ∃ D, DivCode D := by
  obtain ⟨f,hf⟩ := extra_coord hd hw h13
  let g := (extend24 f).comp C.subtype
  have ht (x : C) : Fin.tail (g x) = x.val := by funext i; simp [g,extend24]
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← ht x, ← ht y,h]
  refine ⟨LinearMap.range g, (LinearMap.finrank_range_of_inj hi).trans hd,?_⟩
  rintro _ ⟨x,rfl⟩ hn
  have hx : x.val ≠ 0 := fun h => hn ((congrArg g (show x = 0 from Subtype.ext h)).trans
    (map_zero _))
  have hlo := hw _ x.property hx
  have hq : norm3 (g x) = 0 := by
    change form (Fin.cons (f x.val) x.val : Word (23+1)) (Fin.cons (f x.val) x.val) = 0
    rw [form_cons, add_comm]
    exact hf _ x.property
  have hm := residue (r := 0) hq
  change 12 ≤ hammingNorm (Fin.cons (f x.val) x.val : Word (23+1)) ∧ _
  change hammingNorm (Fin.cons (f x.val) x.val : Word (23+1)) % 3 = 0 at hm
  refine ⟨?_,hm⟩
  rw [norm_cons] at hm ⊢
  omega

end Ternary23

namespace Ternary23
open Finset Module
variable {n : ℕ}
open scoped Classical

noncomputable def ds (C : Submodule F (Word n)) (j : ℕ) : Finset (Word n) :=
  {y : Word n | hammingNorm y = j ∧ orth C y}

theorem mem_ds {C : Submodule F (Word n)} {y : Word n} {j : ℕ} :
    y ∈ ds C j ↔ hammingNorm y = j ∧ orth C y := by simp [ds]

theorem hamming_neg (y : Word n) : hammingNorm (-y) = hammingNorm y := by
  simp [norm_sum]

theorem dual_neg {y : Word n} {C : Submodule F (Word n)} {j : ℕ}
    (h : y ∈ ds C j) : -y ∈ ds C j := by
  rw [mem_ds] at h ⊢
  refine ⟨(hamming_neg y).trans h.1,fun x hx => ?_⟩
  have he := h.2 x hx
  rw [form] at he
  simp [form, Finset.sum_neg_distrib, he]

theorem unequal_neg {y : Word n} (hn : y ≠ 0) : y ≠ -y := by
  intro h
  apply hn
  funext i
  exact (show ∀ a : F, a = -a → a = 0 by decide) _ (congrFun h i)

theorem dual_pos {C : Submodule F (Word n)} {j : ℕ} (hj : 0 < j)
    {y : Word n} (h : y ∈ ds C j) : 2 ≤ dualCount C j := by
  have hn : y ≠ 0 := by
    have he := (mem_ds.mp h).1
    rintro rfl
    rw [hammingNorm_zero] at he
    omega
  have he := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h,Finset.singleton_subset_iff.mpr (dual_neg h)⟩)
  rw [Finset.card_pair (unequal_neg hn)] at he
  exact he

def poly24 (w : ℕ) : ℤ :=
  let r := row (24-w) w
  203*r 1 + 82*r 2 + 30*r 3 + 8*r 4 + r 5

def polyFull (w : ℕ) : ℤ :=
  let r := row (24-w) w
  22*r 1 + 9*r 2 + 3*r 3 + r 4

def poly23 (w : ℕ) : ℤ :=
  let r := row (23-w) w
  40*r 1 + 15*r 2 + 5*r 3 + r 4

theorem table24 : ∀ t : Fin 5, poly24 (12+3*t.val) = -912 ∧
    polyFull (12+3*t.val) = (if 12+3*t.val = 24 then 13122 else 0) - 102 := by
  decide +kernel

theorem table23 : ∀ t : Fin 4, poly23 (12+3*t.val) = -190 := by decide +kernel

theorem mass24 {C : Submodule F (Word 24)} (hC : DivCode C) [Fintype C] :
    203*dualCount C 1 + 82*dualCount C 2 + 30*dualCount C 3 + 8*dualCount C 4 +
      dualCount C 5 = 48 ∧
    #{x : C | hammingNorm x.val = 24} =
      16 + 22*dualCount C 1 + 9*dualCount C 2 + 3*dualCount C 3 + dualCount C 4 := by
  have hc : Fintype.card C = 6561 := by
    rw [Module.card_eq_pow_finrank (K := F), hC.1,ZMod.card]
    decide
  have eq (x : C) :
      poly24 (hammingNorm x.val) = (if x = 0 then 6613488 else 0) - 912 ∧
      polyFull (hammingNorm x.val) = (if x = 0 then 459270 else 0) +
        13122 * (if hammingNorm x.val = 24 then 1 else 0) - 102 := by
    by_cases he : x = 0
    · simp only [if_pos he]
      rw [he]
      change poly24 (hammingNorm (0 : Word 24)) = _ ∧ polyFull (hammingNorm (0 : Word 24)) =
        _ + _ * (if hammingNorm (0 : Word 24) = 24 then _ else _) - _
      rw [hammingNorm_zero]
      decide +kernel
    have ⟨lo,hm⟩ := hC.2 _ x.property (fun h => he (Subtype.ext h))
    have hi : hammingNorm x.val ≤ 24 := by simpa using hammingNorm_le_card_fintype (x := x.val)
    let i : Fin 5 := ⟨(hammingNorm x.val-12)/3,by omega⟩
    have heq := table24 i
    rw [show 12+3*i.val = hammingNorm x.val by unfold i; simp; omega] at heq
    simp only [if_neg he,zero_add,zero_sub]
    by_cases hw : hammingNorm x.val = 24 <;> simpa only [hw, ite_true, ite_false,
      mul_one,mul_zero] using heq
  have h1 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => (eq i).1)
  have h2 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => (eq i).2)
  simp only [poly24,polyFull, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    macwilliams, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_boole] at h1 h2
  omega

theorem mass23 {C : Submodule F (Word 23)} (hd : finrank F C = 7)
    (hw : ∀ x ∈ C, x ≠ 0 → 12 ≤ hammingNorm x ∧ hammingNorm x % 3 = 0) :
    40*dualCount C 1 + 15*dualCount C 2 + 5*dualCount C 3 + dualCount C 4 = 10 := by
  let _ := Fintype.ofFinite C
  have hc : Fintype.card C = 2187 := by
    rw [Module.card_eq_pow_finrank (K := F), hd,ZMod.card]
    decide
  have eq (x : C) : poly23 (hammingNorm x.val) = (if x = 0 then 459270 else 0) - 190 := by
    by_cases he : x = 0
    · rw [if_pos he,he]
      change poly23 (hammingNorm (0 : Word 23)) = _
      rw [hammingNorm_zero]
      decide +kernel
    have ⟨lo,hm⟩ := hw _ x.property (fun h => he (Subtype.ext h))
    have hi : hammingNorm x.val ≤ 23 := by simpa using hammingNorm_le_card_fintype (x := x.val)
    let i : Fin 4 := ⟨(hammingNorm x.val-12)/3,by omega⟩
    have heq := table23 i
    rw [show 12+3*i.val = hammingNorm x.val by unfold i; simp; omega] at heq
    simpa only [if_neg he,zero_sub] using heq
  have h1 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => eq i)
  simp only [poly23, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    macwilliams, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  omega

variable {D : Submodule F (Word 24)}

theorem dual_min4 (hD : DivCode D) (y : Word 24) (hy : orth D y) (hn : y ≠ 0) :
    4 ≤ hammingNorm y := by
  let _ := Fintype.ofFinite D
  have ht := (mass24 hD).1
  have hw : 0 < hammingNorm y := Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hn)
  have hm : y ∈ ds D (hammingNorm y) := by rw [mem_ds]; exact ⟨rfl,hy⟩
  have he := dual_pos hw hm
  by_contra! h
  interval_cases hammingNorm y <;> omega

theorem eval_sur (hD : DivCode D) (i : Fin 24) : LinearMap.range (evalAt D i) = ⊤ := by
  have h : ∃ x ∈ D, x i ≠ 0 := by
    by_contra! hn
    let y := (Pi.single i (1 : F) : Word 24)
    have hy : orth D y := by
      intro x hx
      simp [form, y,Pi.single_apply,hn x hx]
    have hw : hammingNorm y = 1 := by simp [norm_sum,y,Pi.single_apply]
    have := dual_min4 hD y hy (by intro h; rw [h,hammingNorm_zero] at hw; omega)
    omega
  obtain ⟨x,hx,hn⟩ := h
  rw [LinearMap.range_eq_top]
  intro u
  refine ⟨(u * (x i)⁻¹) • (⟨x,hx⟩ : D),?_⟩
  change u * (x i)⁻¹ * x i = _
  rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]

def punct (i : Fin 24) : Word 24 →ₗ[F] Word 23 where
  toFun x j := x (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem punct_norm (i : Fin 24) (y : Word 24) :
    hammingNorm y = nz (y i) + hammingNorm (punct i y) := by
  rw [norm_sum,norm_sum,Fin.sum_univ_succAbove _ i]
  rfl

theorem punct_inj (hD : DivCode D) (i : Fin 24) {x y : Word 24}
    (hx : orth D x) (hy : orth D y) (he : punct i x = punct i y) : x = y := by
  by_contra hn
  have ho : orth D (x-y) := by
    intro u hu
    rw [form_symm,form_sub,form_symm x,form_symm y,hx _ hu,hy _ hu,sub_zero]
  have h := dual_min4 hD _ ho (sub_ne_zero.mpr hn)
  rw [punct_norm i,map_sub,he,sub_self,hammingNorm_zero,nz] at h
  split at h <;> omega

theorem shortened_mass (hD : DivCode D) (i : Fin 24) :
    ∃ S : Submodule F (Word 23), (∀ y, orth D y → orth S (punct i y)) ∧
      5*dualCount S 3 + dualCount S 4 ≤ 10 := by
  let p := evalAt D i
  let g := ((punct i).comp D.subtype).comp (LinearMap.ker p).subtype
  have hw (x : LinearMap.ker p) : hammingNorm x.val.val = hammingNorm (g x) := by
    rw [punct_norm i, show x.val.val i = 0 from x.property]
    exact zero_add _
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    have he := hw x
    rw [hx,hammingNorm_zero,hammingNorm_eq_zero] at he
    exact Subtype.ext (Subtype.ext he)
  have hd : finrank F (LinearMap.range g) = 7 := by
    have he := p.finrank_range_add_finrank_ker
    rw [show LinearMap.range p = ⊤ from eval_sur hD i,finrank_top,finrank_self,hD.1] at he
    rw [LinearMap.finrank_range_of_inj hi]
    omega
  have hlo : ∀ z ∈ LinearMap.range g, z ≠ 0 → 12 ≤ hammingNorm z ∧ hammingNorm z % 3 = 0 := by
    rintro _ ⟨x,rfl⟩ hn
    rw [← hw]
    apply hD.2 _ x.val.property
    intro h
    exact hn ((congrArg g (show x = 0 from Subtype.ext (Subtype.ext h))).trans (map_zero _))
  refine ⟨LinearMap.range g,?_,by have := mass23 hd hlo; omega⟩
  rintro y hy _ ⟨x,rfl⟩
  have he := hy x.val.val x.val.property
  rw [form,Fin.sum_univ_succAbove _ i, show x.val.val i = 0 from x.property,
    zero_mul, zero_add] at he
  exact he

theorem dual_four_bound (hD : DivCode D) : dualCount D 4 ≤ 2 := by
  by_cases he : (ds D 4).Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨hw,ho⟩ := mem_ds.mp hy
    have hv : ∃ i, y i ≠ 0 := by
      by_contra! h
      rw [show y = 0 from funext h, hammingNorm_zero] at hw
      omega
    obtain ⟨i,hi⟩ := hv
    obtain ⟨S,hs,hb⟩ := shortened_mass hD i
    have h3 : punct i y ∈ ds S 3 := by
      rw [mem_ds]
      rw [punct_norm i, nz, if_neg hi] at hw
      exact ⟨by omega, hs _ ho⟩
    have hp := dual_pos (by decide) h3
    have hz : ds S 4 = ∅ := card_eq_zero.mp (show dualCount S 4 = 0 by omega)
    have ha : Set.MapsTo (punct i) (ds D 4) (ds S 3) := by
      intro z h
      obtain ⟨hz4,hzo⟩ := mem_ds.mp h
      rw [punct_norm i,nz] at hz4
      by_cases he : z i = 0
      · rw [if_pos he] at hz4
        have hh : punct i z ∈ ds S 4 := by
          rw [mem_ds]
          exact ⟨by omega,hs _ hzo⟩
        rw [hz] at hh
        exact False.elim (Finset.notMem_empty _ hh)
      · rw [if_neg he] at hz4
        change punct i z ∈ ds S 3
        rw [mem_ds]
        exact ⟨by omega, hs _ hzo⟩
    have hc : (ds D 4).card ≤ (ds S 3).card :=
      Finset.card_le_card_of_injOn (punct i) ha
        (fun _ hx _ hy he => punct_inj hD i (mem_ds.mp hx).2 (mem_ds.mp hy).2 he)
    exact hc.trans (show dualCount S 3 ≤ 2 by omega)
  · change (ds D 4).card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp he, card_empty]
    decide

end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

abbrev W := Word 24
abbrev I := Fin 24
variable {D : Submodule F W}

theorem noSmall (hD : DivCode D) {j : ℕ} (hj : 0 < j) (hu : j < 4) :
    dualCount D j = 0 := by
  have he : ds D j = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h1,h2⟩ := mem_ds.mp hx
    have hn : x ≠ 0 := by rintro rfl; rw [hammingNorm_zero] at h1; omega
    have := dual_min4 hD x h2 hn
    omega
  exact Finset.card_eq_zero.mpr he

theorem dual_pair_subset {n : ℕ} {C : Submodule F (Word n)} {j : ℕ}
    {y : Word n} (h : y ∈ ds C j) : ({y,-y} : Finset (Word n)) ⊆ ds C j :=
  Finset.insert_subset_iff.mpr ⟨h,Finset.singleton_subset_iff.mpr (dual_neg h)⟩

theorem shortUnique (hD : DivCode D) {x : W} (hx : x ∈ ds D 4) :
    ds D 4 = {x,-x} := by
  have hn : x ≠ 0 := by
    have h := (mem_ds.mp hx).1
    rintro rfl
    rw [hammingNorm_zero] at h
    omega
  symm
  have hh := @dual_pair_subset 24 D 4 x hx
  apply Finset.eq_of_subset_of_card_le hh
  rw [Finset.card_pair (unequal_neg hn)]
  exact dual_four_bound hD

theorem small_or_unique (hD : DivCode D) : dualCount D 4 = 0 ∨ dualCount D 4 = 2 := by
  by_cases h : (ds D 4).Nonempty
  · obtain ⟨x,hx⟩ := h
    have := dual_pos (by decide) hx
    have := dual_four_bound hD
    omega
  · left
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

theorem full_at {v : W} (h : hammingNorm v = 24) (i : I) : v i ≠ 0 := by
  have he : univ.filter (fun j => v j ≠ 0) = univ := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_univ,Fintype.card_fin]
    exact h.ge
  exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ univ.filter (fun j => v j ≠ 0))).2

def chosen (D : Submodule F W) : Finset W :=
  {x : W | x ∈ D ∧ hammingNorm x = 24 ∧ x 0 = 1}

theorem chosen_mem (x : W) : x ∈ chosen D ↔ x ∈ D ∧ hammingNorm x = 24 ∧ x 0 = 1 := by
  simp [chosen]

theorem chosen_card (hD : DivCode D) :
    2 * (chosen D).card = 16 + dualCount D 4 := by
  let _ := Fintype.ofFinite D
  let s := univ.filter (fun x : D => hammingNorm x.val = 24)
  have hv (x : D) : x ∈ s ↔ hammingNorm x.val = 24 := by simp [s]
  have hs : s.card = 16 + dualCount D 4 := by
    have := (mass24 hD).2
    rw [noSmall hD (j := 1) (by decide) (by decide),
      noSmall hD (j := 2) (by decide) (by decide),
      noSmall hD (j := 3) (by decide) (by decide)] at this
    simpa [s] using this
  let p := fun x : D => x.val 0 = 1
  have hp : (s.filter p).card = (chosen D).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact (chosen_mem _).mpr ⟨x.property, (hv x).mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro x hx
      obtain ⟨hm,hw,h1⟩ := (chosen_mem _).mp hx
      exact ⟨⟨x,hm⟩,mem_filter.mpr ⟨(hv _).mpr hw,h1⟩,rfl⟩
  have hn : (s.filter p).card = (s.filter fun x => ¬p x).card := by
    apply Finset.card_bij (fun x _ => -x)
    · intro x hx
      have h := mem_filter.mp hx
      have e : x.val 0 = 1 := h.2
      refine mem_filter.mpr ⟨(hv _).mpr ((hamming_neg _).trans ((hv _).mp h.1)),?_⟩
      change -x.val 0 ≠ 1
      rw [e]
      decide
    · exact fun _ _ _ _ he => neg_injective he
    · intro x hx
      have h := mem_filter.mp hx
      have hw := (hv _).mp h.1
      have he := (signs _ (full_at hw 0)).resolve_left h.2
      refine ⟨-x,mem_filter.mpr ⟨(hv _).mpr ((hamming_neg _).trans hw),?_⟩,neg_neg _⟩
      change -x.val 0 = 1
      rw [he,neg_neg]
  have := Finset.card_filter_add_card_filter_not (s := s) p
  omega

structure FullRows {ι : Type} (D : Submodule F W) (r : ι → W) : Prop where
  mem : ∀ i, r i ∈ D
  full : ∀ i j, r i j ≠ 0
  ne : ∀ i k, i ≠ k → r i ≠ r k
  opp : ∀ i k, i ≠ k → r i ≠ -r k

theorem take_full {m : ℕ} (hc : (chosen D).card = m) :
    ∃ r : Fin m → W, FullRows D r := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (chosen D) = m by simpa using hc)).symm
  let r := fun i => (e i).val
  have hr (i : Fin m) : r i ∈ D ∧ hammingNorm (r i) = 24 ∧ r i 0 = 1 :=
    (chosen_mem _).mp (e i).property
  refine ⟨r,fun i => (hr i).1,fun i => full_at (hr i).2.1,?_,?_⟩
  · exact fun i k hn h => hn (e.injective (Subtype.ext h))
  · intro i k _ h
    have he := congrFun h 0
    rw [(hr i).2.2,Pi.neg_apply,(hr k).2.2] at he
    exact (by decide : (1 : F) ≠ -1) he

def sg (x : F) : ℤ := if x = 1 then 1 else -1

theorem sg_square : ∀ x : F, sg x * sg x = 1 := by decide

theorem sg_cast : ∀ x : F, x ≠ 0 → (sg x : F) = x := by decide

theorem sg_neg : ∀ x : F, x ≠ 0 → sg (-x) = -sg x := by decide

theorem sg_pair : ∀ x y : F, x ≠ 0 → y ≠ 0 →
    nz (x+y) + nz (x-y) = 1 ∧ sg x * sg y = (nz (x+y) : ℤ) - nz (x-y) := by decide

theorem full_real {ι : Type} {r : ι → W} (hD : DivCode D) (hr : FullRows D r)
    {i k : ι} (hne : i ≠ k) : ∑ j, sg (r i j) * sg (r k j) = 0 := by
  have ha := (hD.2 _ (D.add_mem (hr.mem i) (hr.mem k))
    (fun h => hr.opp i k hne (eq_neg_of_add_eq_zero_left h))).1
  have hb := (hD.2 _ (D.sub_mem (hr.mem i) (hr.mem k)) (sub_ne_zero.mpr (hr.ne i k hne))).1
  have hm (j : I) := sg_pair _ _ (hr.full i j) (hr.full k j)
  have he : hammingNorm (r i + r k) + hammingNorm (r i - r k) = 24 := by
    rw [← wtOn_univ,← wtOn_univ,wtOn,wtOn,← Finset.sum_add_distrib]
    simp [(fun j => (hm j).1)]
  have eq : ∑ j, sg (r i j)*sg (r k j) =
      (hammingNorm (r i+r k) : ℤ) - hammingNorm (r i-r k) := by
    rw [← wtOn_univ,← wtOn_univ,wtOn,wtOn,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (hm j).2
  omega

end
end Ternary23

namespace Ternary23.Grid
open Finset

/-
Bit sets are natural numbers. A center vector in F₃¹⁰ is indexed by
its little-endian base-three address. The masks select trits, and
rotate implements translation in this indexing.
-/
def low (n : ℕ) := (1 <<< n) - 1
def rep (w n : ℕ) := low (w*n) / low w
def digit (x j : ℕ) := x / 3^j % 3

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by rw [low, Nat.one_shiftLeft]
theorem low_lt (n : ℕ) : low n < 2^n := by
  rw [low_eq]
  have := Nat.two_pow_pos n
  omega

theorem bit_low (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  rw [low_eq,Nat.testBit_two_pow_sub_one]

theorem low_step (w n : ℕ) :
    low (w*(n+1)) = low w + 2^w * low (w*n) := by
  rw [Nat.mul_succ, low_eq, pow_add, low_eq, low_eq, Nat.mul_sub, mul_one,
    mul_comm (2^(w*n)) (2^w)]
  have h1 := Nat.two_pow_pos w
  have h2 : 2^w ≤ 2^w * 2^(w*n) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem low_pos {w : ℕ} (hw : 0 < w) : 0 < low w := by
  rw [low_eq]
  have h : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  omega

theorem low_prod {w : ℕ} (hw : 0 < w) (n : ℕ) :
    low (w*n) = low w * rep w n := by
  induction n with
  | zero => simp [rep,low_eq]
  | succ n ih =>
    have he : low (w*(n+1)) = low w * (2^w * rep w n + 1) := by
      rw [low_step,ih]
      ring
    rw [rep, he, Nat.mul_div_cancel_left _ (low_pos hw)]

theorem rep_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    rep w (n+1) = 2^w * rep w n + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (low_pos hw)
  rw [← low_prod hw,low_step,low_prod hw n]
  ring

theorem rep_bit {w n a k j : ℕ} (ha : a < 2^w) (hk : k < n) (hj : j < w) :
    (a * rep w n).testBit (w*k+j) = a.testBit j := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [rep_succ (by omega), show a * (2^w * rep w n + 1) = 2^w * (a * rep w n) + a by ring,
      Nat.testBit_two_pow_mul_add _ ha]
    cases k with
    | zero => simp [hj]
    | succ k =>
      rw [Nat.mul_succ, if_neg (by omega), show w*k+w+j-w = w*k+j by omega]
      exact ih (by omega)

theorem rep_width {w a n : ℕ} (ha : a < 2^w) (hw : 0 < w) :
    a * rep w n < 2^(w*n) := by
  have he : a ≤ low w := by rw [low_eq]; omega
  apply (Nat.mul_le_mul_right _ he).trans_lt
  rw [← low_prod hw]
  exact low_lt _

theorem rep_one {w n k j : ℕ} (hk : k < n) (hj : j < w) :
    (rep w n).testBit (w*k+j) = decide (j = 0) := by
  have he : 1 < 2^w := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 1 ≤ w by omega)
  have h := rep_bit he hk hj
  rw [one_mul] at h
  apply Bool.eq_iff_iff.mpr
  rw [h,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_iff]

theorem rep_bit_at {w a n i : ℕ} (ha : a < 2^w) (hw : 0 < w) (hi : i < w*n) :
    (a * rep w n).testBit i = a.testBit (i%w) := by
  have hk : i / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
  have h := rep_bit ha hk (Nat.mod_lt i hw)
  rwa [Nat.add_comm, Nat.mod_add_div] at h

def addr {n : ℕ} (v : Word n) : ℕ := ∑ i, 3^i.val * (v i).val

theorem digit_lt (x j : ℕ) : digit x j < 3 := Nat.mod_lt _ (by decide)

theorem val_lt (a : F) : a.val < 3 := ZMod.val_lt a

theorem addr_step {n : ℕ} (v : Word (n+1)) :
    addr v = (v 0).val + 3 * addr (Fin.tail v : Word n) := by
  rw [addr, Fin.sum_univ_succ, addr, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]
  rfl

theorem addr_lt {n : ℕ} (v : Word n) : addr v < 3^n := by
  induction n with
  | zero => simp [addr]
  | succ n ih =>
    rw [addr_step,pow_succ]
    have := ih (Fin.tail v)
    have := val_lt (v 0)
    omega

theorem digit_addr {n : ℕ} (v : Word n) (j : Fin n) :
    digit (addr v) j.val = (v j).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [addr_step]
    cases j using Fin.cases with
    | zero => simp [digit, Nat.mod_eq_of_lt (val_lt (v 0))]
    | succ j =>
      rw [digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (val_lt (v 0)),zero_add]
      exact ih (Fin.tail v) j

def mask (j t : ℕ) :=
  let w := 3^j
  (low w <<< (t*w)) * rep (3*w) (3^(9-j))

theorem mask_bit {j t x : ℕ} (hj : j < 10) (ht : t < 3) (hx : x < 59049) :
    (mask j t).testBit x = decide (digit x j = t) := by
  let w := 3^j
  have hw : 0 < w := by unfold w; positivity
  have hn : 3*w * 3^(9-j) = 59049 := by
    rw [mul_assoc, show w = 3^j from rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
    decide
  have htw : t*w+w ≤ 3*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ht
  have ha : (low w <<< (t*w)) < 2^(3*w) := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right (low_lt w) (Nat.two_pow_pos _)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hx' : x < 3*w*3^(9-j) := hn.symm ▸ hx
  change ((low w <<< (t*w)) * rep (3*w) (3^(9-j))).testBit x = _
  rw [rep_bit_at ha (by omega) hx',Nat.testBit_shiftLeft,bit_low]
  have he : digit x j = x % (3*w) / w := by
    rw [digit,Nat.mul_comm 3 w, Nat.mod_mul_right_div_self]
  rw [he]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Nat.div_eq_iff hw]
  omega

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

def shift (m j t : ℕ) :=
  let w := 3^j
  if t == 0 then m else
  if t == 1 then
    let h := m &&& mask j 2
    ((m ^^^ h) <<< w) ||| (h >>> (2*w))
  else
    let h := m &&& mask j 0
    ((m ^^^ h) >>> w) ||| (h <<< (2*w))

def rotate (m x s : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => shift (rotate m x s i) i (s * digit x i % 3)

theorem addr_split {n : ℕ} (v : Word n) (i : Fin n) :
    addr v = (∑ j ∈ univ.erase i, 3^j.val * (v j).val) + 3^i.val * (v i).val :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

theorem at_mask {v : Word 10} (i : Fin 10) {t : ℕ} (ht : t < 3) :
    (mask i.val t).testBit (addr v) = decide ((v i).val = t) := by
  rw [mask_bit i.isLt ht (show addr v < 59049 from addr_lt v),digit_addr]

theorem shift_one {m : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (hv : (u i).val = ((v i).val + 1)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val 1).testBit (addr u) := by
  let a := ∑ j ∈ univ.erase i, 3^j.val * (v j).val
  let w := 3^i.val
  have he : addr u = a + w * (u i).val := by
    rw [addr_split u i]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hs j (mem_erase.mp hj).1]
  have ht : addr v = a + w * (v i).val := addr_split v i
  have hl := val_lt (v i)
  change (((m ^^^ (m &&& mask i.val 2)) <<< w) ||| ((m &&& mask i.val 2) >>> (2*w))).testBit
    (addr u) = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hc : (v i).val = 2
  · right
    have hd : 2*w+addr u = addr v := by
      rw [he,ht,hv,hc]
      norm_num
      omega
    rw [Nat.testBit_shiftRight,hd,Nat.testBit_and,h,at_mask i (by decide),hc]
    decide
  · left
    have hd : addr u = addr v + w := by
      rw [he,ht,hv,Nat.mod_eq_of_lt (by omega),Nat.mul_succ,add_assoc]
    rw [Nat.testBit_shiftLeft,hd,Nat.add_sub_cancel,Nat.testBit_xor,Nat.testBit_and,h,
      at_mask i (by decide)]
    simp [hc]

theorem shift_two {m : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (hv : (u i).val = ((v i).val + 2)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val 2).testBit (addr u) := by
  let a := ∑ j ∈ univ.erase i, 3^j.val * (v j).val
  let w := 3^i.val
  have he : addr u = a + w * (u i).val := by
    rw [addr_split u i]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hs j (mem_erase.mp hj).1]
  have ht : addr v = a + w * (v i).val := addr_split v i
  have hl := val_lt (v i)
  change (((m ^^^ (m &&& mask i.val 0)) >>> w) ||| ((m &&& mask i.val 0) <<< (2*w))).testBit
    (addr u) = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hc : (v i).val = 0
  · right
    have hd : addr u = addr v + 2*w := by
      rw [he,ht,hv,hc]
      norm_num
      omega
    rw [Nat.testBit_shiftLeft,hd,Nat.add_sub_cancel,Nat.testBit_and,h,at_mask i (by decide),hc]
    simp
  · left
    have hd : w + addr u = addr v := by
      have hz : (v i).val = (u i).val + 1 := by omega
      rw [he,ht,hz,Nat.mul_succ]
      omega
    rw [Nat.testBit_shiftRight,hd,Nat.testBit_xor,Nat.testBit_and,h,at_mask i (by decide)]
    simp [hc]

theorem shift_bit {m t : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (ht : t < 3) (hv : (u i).val = ((v i).val + t)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val t).testBit (addr u) := by
  interval_cases t
  · have he : u = v := by
      funext j
      by_cases hj : j = i
      · subst j
        apply ZMod.val_injective
        simpa [Nat.mod_eq_of_lt (val_lt (v i))] using hv
      · exact hs j hj
    rw [he]
    exact h
  · exact shift_one i h hv hs
  · exact shift_two i h hv hs

def upto (x : Word 10) (n : ℕ) : Word 10 := fun i => if i.val < n then x i else 0

theorem rotate_partial (x y : Word 10) (s m : ℕ) (hm : m.testBit (addr y)) {n : ℕ}
    (hn : n ≤ 10) :
    (rotate m (addr x) s n).testBit (addr (y + (s : F) • upto x n)) := by
  induction n with
  | zero =>
    have h0 : upto x 0 = 0 := by funext i; simp [upto]
    simpa only [h0,smul_zero,add_zero,rotate] using hm
  | succ n ih =>
    let i : Fin 10 := ⟨n,hn⟩
    rw [rotate]
    refine shift_bit i (ih (by omega)) (Nat.mod_lt _ (by decide)) ?_ ?_
    · have hi : digit (addr x) n = (x i).val := digit_addr x i
      rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, upto,i,lt_add_one,
        ite_true,lt_self_iff_false,ite_false,mul_zero,add_zero,ZMod.val_add,ZMod.val_mul,
        ZMod.val_natCast]
      rw [Nat.mod_mul_mod]
    · intro j hj
      have hji : j.val ≠ n := fun e => hj (Fin.ext e)
      have he : j.val < n+1 ↔ j.val < n := by omega
      simp [upto,he]

theorem rotate_bit (x y : Word 10) (s m : ℕ) (hm : m.testBit (addr y)) :
    (rotate m (addr x) s 10).testBit (addr (y + (s : F) • x)) := by
  have ht : upto x 10 = x := by funext i; simp [upto,i.isLt]
  simpa only [ht] using rotate_partial x y s m hm (Nat.le_refl 10)

end Ternary23.Grid

namespace Ternary23.Grid
open Finset
def majority (u v w : Nat) := (u &&& v) ||| ((u ^^^ v) &&& w)

def pop7 (a b c d e f g : Nat) : Nat × Nat × Nat :=
  let x := a ^^^ b ^^^ c
  let y := d ^^^ e ^^^ f
  let z := majority x y g
  let u := majority a b c
  let v := majority d e f
  (x ^^^ y ^^^ g, u ^^^ v ^^^ z, majority u v z)

def countGE (a b : Nat × Nat × Nat) (k : Nat) :=
  let e := a.1 &&& b.1
  let f := majority a.2.1 b.2.1 e
  let x := a.1 ^^^ b.1
  let y := a.2.1 ^^^ b.2.1 ^^^ e
  let z := a.2.2 ^^^ b.2.2 ^^^ f
  let hi := majority a.2.2 b.2.2 f
  let m := if k % 2 == 1 then x else 0
  let n := if k % 4 == 0 then 0 else if k % 4 ≤ 2 then y ||| m else y &&& m
  let p := if k % 8 == 0 then 0 else if k % 8 ≤ 4 then z ||| n else z &&& n
  if k ≤ 8 then hi ||| p else hi &&& p

def mix (x y : Nat → Nat) (s a : Nat) :=
  (x 0 &&& y a) ||| (x 1 &&& y ((a+3-s)%3)) ||| (x 2 &&& y ((a+s)%3))

def phys (v : Nat → Nat → Nat) (j t : Nat) :=
  if j < 6 then v j t else
    let a := (j-6)/2
    mix (v (10+a)) (v (6+a)) (1+j%2) t

def base (a i : Nat) :=
  if i < 3 then digit a i else (9-digit a 0-digit a 1-digit a 2)%3

def edge (j : Nat) : Nat × Nat :=
  if j < 3 then (0,j+1) else if j < 5 then (1,j-1) else (2,3)

def ev (a j : Nat) :=
  if j < 6 then (base a (edge j).1+3-base a (edge j).2)%3
  else base a ((j-6)/2)

def cost (a : Nat) :=
  let f := fun j => if (base a 0+base a j)%3 == 0 then 0 else 1
  f 1 + f 2 + f 3

def pt (x b j : Nat) :=
  let i := (j-6)/2
  if j < 6 then digit x j else (digit x (i+6) + (1+j%2)*digit b i)%3

def breach (v : Nat → Nat → Nat) (k x b a : Nat) :=
  let f := fun j => v j ((ev a j + 3 - pt x b j)%3)
  countGE (pop7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6))
    (pop7 (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13)) (k+cost a)

def fail (v : Nat → Nat → Nat) (k x b : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => breach v k x b a ||| fail v k x b a


def value (q : ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  (q.1.testBit i).toNat + 2*(q.2.1.testBit i).toNat + 4*(q.2.2.testBit i).toNat

def majB (x y z : Bool) := (x && y) || ((x ^^ y) && z)

theorem pop_boolean : ∀ a b c d e f g : Bool,
    let x := a ^^ b ^^ c
    let y := d ^^ e ^^ f
    let z := majB x y g
    let u := majB a b c
    let v := majB d e f
    (x ^^ y ^^ g).toNat + 2*(u ^^ v ^^ z).toNat + 4*(majB u v z).toNat =
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat := by
  decide +kernel

theorem pop_value (i a b c d e f g : ℕ) : value (pop7 a b c d e f g) i =
    (a.testBit i).toNat + (b.testBit i).toNat + (c.testBit i).toNat + (d.testBit i).toNat +
      (e.testBit i).toNat + (f.testBit i).toNat + (g.testBit i).toNat := by
  simp only [value,pop7,majority,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  exact pop_boolean _ _ _ _ _ _ _

theorem count_boolean : ∀ a b c d e f : Bool, ∀ j : Fin 5,
    let k := 6+j.val
    let l := a && d
    let t := majB b e l
    let x := a ^^ d
    let y := b ^^ e ^^ l
    let z := c ^^ f ^^ t
    let hi := majB c f t
    let m := if k%2 == 1 then x else false
    let n := if k%4 == 0 then false else if k%4 ≤ 2 then y || m else y && m
    let p := if k%8 == 0 then false else if k%8 ≤ 4 then z || n else z && n
    (if k ≤ 8 then hi || p else hi && p) =
      decide (k ≤ a.toNat + 2*b.toNat + 4*c.toNat + (d.toNat + 2*e.toNat + 4*f.toNat)) := by
  decide +kernel

theorem count_bit (i : ℕ) (a b : ℕ × ℕ × ℕ) {k : ℕ} (hl : 6 ≤ k) (hu : k ≤ 10) :
    (countGE a b k).testBit i = decide (k ≤ value a i + value b i) := by
  let j : Fin 5 := ⟨k-6,by omega⟩
  have h := count_boolean (a.1.testBit i) (a.2.1.testBit i) (a.2.2.testBit i)
    (b.1.testBit i) (b.2.1.testBit i) (b.2.2.testBit i) j
  rw [show 6+j.val = k by unfold j; simp; omega] at h
  simp only [countGE,majority,apply_ite (Nat.testBit · i),Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.zero_testBit]
  exact h

def Shows (v : ℕ → ℕ) (i : ℕ) (x : F) : Prop :=
  ∀ t : ℕ, t < 3 → (v t).testBit i = decide (x.val = t)

theorem mix_boolean : ∀ x y : F, ∀ r a : Fin 3, 0 < r.val →
    ((decide (x.val = 0) && decide (y.val = a.val)) ||
      (decide (x.val = 1) && decide (y.val = (a.val+3-r.val)%3)) ||
      (decide (x.val = 2) && decide (y.val = (a.val+r.val)%3))) =
      decide ((y + (r.val : F)*x).val = a.val) := by decide +kernel

theorem mix_shows {u v : ℕ → ℕ} {i : ℕ} {x y : F} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (hx : Shows u i x) (hy : Shows v i y) : Shows (mix u v s) i (y + (s : F)*x) := by
  intro t ht
  simp only [mix,Nat.testBit_and,Nat.testBit_or]
  rw [hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hy t ht,hy _ (Nat.mod_lt _ (by decide)),
    hy _ (Nat.mod_lt _ (by decide))]
  exact mix_boolean x y ⟨s,by omega⟩ ⟨t,ht⟩ hs.1

/-
The last fourteen physical coordinates consist of six single positions
and four pairs. Each pair is represented by its center and half difference.
For a ternary message a, nMatch counts the cancellations in those fourteen
positions, and cost counts the nonzero leading positions. Thus Fits 6 and
Fits 7 express the distance tests for differences and triple sums.
-/
abbrev V := Word 10 × Word 4

def atN {n : ℕ} (x : Word n) (j : ℕ) : F := if h : j < n then x ⟨j,h⟩ else 0

def lab (x : V) (j : ℕ) : F := if j < 10 then atN x.1 j else atN x.2 (j-10)

def coord (x : V) (j : ℕ) : F :=
  if j < 6 then lab x j else
    let a := (j-6)/2
    lab x (6+a) + ((1+j%2 : ℕ) : F) * lab x (10+a)

theorem coord_add (x y : V) (j : ℕ) : coord (x+y) j = coord x j + coord y j := by
  have he (t : ℕ) : lab (x+y) t = lab x t + lab y t := by
    simp only [lab,atN,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split_ifs <;> simp
  simp only [coord,he]
  split <;> ring

theorem coord_smul (x : V) (s : F) (j : ℕ) : coord (s • x) j = s * coord x j := by
  have he (t : ℕ) : lab (s • x) t = s * lab x t := by
    simp only [lab,atN,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  simp only [coord,he]
  split <;> ring

theorem coord_zero (j : ℕ) : coord 0 j = 0 := by
  have h := coord_smul 0 0 j
  simpa using h

theorem coord_sub (x y : V) (j : ℕ) : coord (x-y) j = coord x j - coord y j := by
  rw [sub_eq_add_neg,← neg_one_smul F y,coord_add,coord_smul]
  ring

theorem phys_shows {v : ℕ → ℕ → ℕ} {i : ℕ} {x : V}
    (h : ∀ j, j < 14 → Shows (v j) i (lab x j)) :
    ∀ j, j < 14 → Shows (phys v j) i (coord x j) := by
  intro j hj t ht
  by_cases hs : j < 6
  · rw [phys,if_pos hs,coord,if_pos hs]
    exact h j hj t ht
  · rw [phys,if_neg hs,coord,if_neg hs]
    exact mix_shows (s := 1+j%2) (by omega) (h (10+(j-6)/2) (by omega))
      (h (6+(j-6)/2) (by omega)) t ht

theorem pt_at (x : V) {j : ℕ} (hj : j < 14) :
    pt (addr x.1) (addr x.2) j = (coord x j).val := by
  have hc (n : ℕ) (hn : n < 10) : digit (addr x.1) n = (lab x n).val := by
    rw [lab,if_pos hn,atN,dif_pos hn]
    exact digit_addr x.1 ⟨n,hn⟩
  have hd (n : ℕ) (hn : n < 4) : digit (addr x.2) n = (lab x (10+n)).val := by
    rw [lab,if_neg (by omega),Nat.add_sub_cancel_left,atN,dif_pos hn]
    exact digit_addr x.2 ⟨n,hn⟩
  simp only [pt,coord]
  split
  · exact hc _ (by omega)
  · rw [hc _ (by omega),hd _ (by omega),Nat.add_comm ((j-6)/2) 6,
      ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod,Nat.add_mod_mod]

theorem ev_lt (a j : ℕ) : ev a j < 3 := by
  unfold ev base
  split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem cost_le (a : ℕ) : cost a ≤ 3 := by
  simp only [cost]
  split_ifs <;> omega

def hit (x : V) (a j : ℕ) : ℕ := if (coord x j).val = ev a j then 1 else 0

def nMatch (x : V) (a : ℕ) : ℕ :=
  hit x a 0 + hit x a 1 + hit x a 2 + hit x a 3 + hit x a 4 + hit x a 5 + hit x a 6 +
    (hit x a 7 + hit x a 8 + hit x a 9 + hit x a 10 + hit x a 11 + hit x a 12 + hit x a 13)

def Fits (k : ℕ) (x : V) : Prop := ∀ a, a < 27 → nMatch x a < k + cost a

theorem hit_boolean : ∀ u v : F, ∀ t : Fin 3,
    (decide (u.val = (t.val+3-v.val)%3)).toNat =
      if (u+v).val = t.val then 1 else 0 := by decide +kernel

theorem breach_bit {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    (x : V) (a : ℕ) {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) :
    (breach v k (addr x.1) (addr x.2) a).testBit i =
      decide (k + cost a ≤ nMatch (y+x) a) := by
  have hm (j : ℕ) (hj : j < 14) :
      ((v j ((ev a j + 3 - pt (addr x.1) (addr x.2) j)%3)).testBit i).toNat =
        hit (y+x) a j := by
    rw [hv j hj _ (Nat.mod_lt _ (by decide)),pt_at x hj,hit,coord_add]
    exact hit_boolean _ _ ⟨_,ev_lt a j⟩
  have hc := cost_le a
  simp only [breach]
  rw [count_bit i _ _ (by omega) (by omega),pop_value,pop_value]
  simp only [nMatch,hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),hm 5 (by decide),hm 6 (by decide),hm 7 (by decide),hm 8 (by decide),hm 9 (by decide),hm 10 (by decide),hm 11 (by decide),hm 12 (by decide),hm 13 (by decide)]
  rfl

theorem fail_bit {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    (x : V) {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) (h : Fits k (y+x)) {n : ℕ} (hn : n ≤ 27) :
    (fail v k (addr x.1) (addr x.2) n).testBit i = false := by
  induction n with
  | zero => simp [fail]
  | succ n ih =>
    rw [fail,Nat.testBit_or, breach_bit hv x n hk, ih (by omega),
      decide_eq_false (Nat.not_le.mpr (h n hn))]
    rfl

end Ternary23.Grid

namespace Ternary23
open Finset Module
variable {n : ℕ}

def annMap (R : Submodule F (Word n)) : Word n →ₗ[F] Dual F R where
  toFun y := (dotL y).comp R.subtype
  map_add' y z := by
    ext x
    change form x.val (y+z) = form x.val y + form x.val z
    simp [form, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    ext x
    change form x.val (a • y) = a * form x.val y
    simp [form, Finset.mul_sum,mul_left_comm a]

theorem avg_ten (R : Submodule F (Word 10)) (hd : finrank F R = 7) :
    ∃ y, orth R y ∧ y ≠ 0 ∧ hammingNorm y ≤ 6 := by
  classical
  let A := LinearMap.ker (annMap R)
  have ha : 3 ≤ finrank F A := by
    have hu := (LinearMap.range (annMap R)).finrank_le
    rw [Subspace.dual_finrank_eq,hd] at hu
    have he := (annMap R).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    unfold A
    omega
  let _ := Fintype.ofFinite A
  have hc : 27 ≤ Fintype.card A := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) ha
  by_contra! hn
  have hlo : ∑ _x : A, 7 ≤ ∑ x : A, (wtOn univ x.val + if x = 0 then 7 else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx]
    rw [if_neg hx,add_zero,wtOn_univ]
    have ho : orth R x.val := by
      intro z hz
      exact DFunLike.congr_fun (show annMap R x.val = 0 from x.property) (⟨z,hz⟩ : R)
    exact hn x.val ho (fun h => hx (Subtype.ext h))
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,smul_eq_mul,Finset.sum_ite_eq',
    mem_univ,ite_true] at hlo
  have hup := total_bound A univ
  rw [card_univ,Fintype.card_fin] at hup
  omega

theorem ham_sub (x y : Word n) : hammingNorm (x-y) ≤ hammingNorm x + hammingNorm y := by
  simp only [← wtOn_univ,wtOn,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (show ∀ a b : F, nz (a-b) ≤ nz a + nz b by decide) (x i) (y i)

abbrev Err (y : Word 10) := Option ({i : Fin 10 // y i = 0} × {a : F // a ≠ 0})

def err (y : Word 10) : Err y → Word 10
  | none => 0
  | some (i,a) => Pi.single i.val a.val

theorem err_injective (y : Word 10) : Function.Injective (err y) := by
  have ha (i : {i : Fin 10 // y i = 0}) (a : {a : F // a ≠ 0}) :
      err y (some (i,a)) i.val = a.val := by simp [err]
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) he
  · rfl
  · exact False.elim (b.property ((ha j b).symm.trans (congrFun he.symm j.val)))
  · exact False.elim (a.property ((ha i a).symm.trans (congrFun he i.val)))
  have h : i = j := by
    by_contra hn
    have hi : i.val ≠ j.val := fun e => hn (Subtype.ext e)
    have hx := congrFun he i.val
    simp [err,hi,a.property] at hx
  subst j
  have e : a.val = b.val := (ha i a).symm.trans ((congrFun he i.val).trans (ha i b))
  rw [show a = b from Subtype.ext e]

theorem err_low (y : Word 10) (e : Err y) :
    hammingNorm (err y e) ≤ 1 ∧ form (err y e) y = 0 := by
  rcases e with _|⟨i,a⟩
  · simp [err,form]
  · simp [err,form,norm_sum,Pi.single_apply,i.property,a.property]

theorem dual_ten_low (R : Submodule F (Word 10)) (hd : finrank F R = 7)
    (hw : ∀ x ∈ R, x ≠ 0 → 3 ≤ hammingNorm x)
    (y : Word 10) (hy : orth R y) (hn : y ≠ 0) : 6 ≤ hammingNorm y := by
  classical
  let K := LinearMap.ker (dotL y)
  have hs : LinearMap.range (dotL y) = ⊤ := by
    have hv : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := hv
    rw [LinearMap.range_eq_top]
    intro z
    exact ⟨Pi.single i (z*(y i)⁻¹),by simp [dotL, form, Pi.single_apply,hi]⟩
  have hk : finrank F K = 9 := by
    have he := (dotL y).finrank_range_add_finrank_ker
    rw [hs, finrank_top,finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    unfold K
    omega
  let f : R × Err y → K := fun v => ⟨v.1.val + err y v.2, by
    change form (v.1.val + err y v.2) y = 0
    rw [form_add,hy _ v.1.property,(err_low y _).2,add_zero]⟩
  have hi : Function.Injective f := by
    rintro ⟨x,e⟩ ⟨z,g⟩ he
    have he' : x.val + err y e = z.val + err y g := congrArg Subtype.val he
    have ht : x.val - z.val = err y g - err y e := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (err y g)]
      exact he'
    have hx : x.val = z.val := by
      by_contra hnz
      have h1 := hw _ (R.sub_mem x.property z.property) (sub_ne_zero.mpr hnz)
      rw [ht] at h1
      have h2 := ham_sub (err y g) (err y e)
      have h3 := (err_low y g).1
      have h4 := (err_low y e).1
      omega
    rw [hx] at he'
    exact Prod.ext (Subtype.ext hx) (err_injective y (add_left_cancel he'))
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite K
  have h := Fintype.card_le_of_injective f hi
  have hy0 : Fintype.card {i : Fin 10 // y i = 0} + hammingNorm y = 10 := by
    rw [Fintype.card_subtype,hammingNorm,Finset.card_filter_add_card_filter_not,
      card_univ,Fintype.card_fin]
  have hf : Fintype.card {a : F // a ≠ 0} = 2 := by decide
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := F) (V := R),
    Module.card_eq_pow_finrank (K := F) (V := K), ZMod.card,hd,hk, Fintype.card_option,
    Fintype.card_prod,hf] at h
  omega

abbrev Split13 := (Fin 10 ⊕ Fin 13) ≃ Fin 23

def project13 (e : Split13) : Word 23 →ₗ[F] Word 10 where
  toFun x i := x (e (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_thirteen (c : Word 23) (h : hammingNorm c = 13) :
    ∃ e : Split13, project13 e c = 0 ∧
      ∀ x : Word 23, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
        26 + 3 * hammingNorm (project13 e x) := by
  let f := fun i => c i = 0
  have hm : Fintype.card {i // ¬f i} = 13 := by rw [Fintype.card_subtype]; exact h
  have hl : Fintype.card {i // f i} = 10 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin] at hm
    omega
  let a := (Fintype.equivFinOfCardEq hl).symm
  let b := (Fintype.equivFinOfCardEq hm).symm
  let e : Split13 := (Equiv.sumCongr a b).trans (Equiv.sumCompl f)
  refine ⟨e,funext (fun i => (a i).property),fun x => ?_⟩
  have hv : hammingNorm (project13 e x) = wtOn (univ.filter f) x := by
    rw [← wtOn_univ]
    change (∑ i, nz (x (a i).val)) = ∑ i ∈ univ.filter f, nz (x i)
    rw [Equiv.sum_comp a (fun i => nz (x i.val))]
    exact (Finset.sum_subtype (p := f) (univ.filter f) (by simp) (fun i => nz (x i))).symm
  have he := wtOn_three univ x c
  simp only [wtOn_univ,h] at he
  rw [hv]
  exact he

def lift13 (e : Split13) (y : Word 10) : Word 23 :=
  fun i => Sum.elim y 0 (e.symm i)

theorem lift13_form (e : Split13) (y : Word 10) (x : Word 23) :
    form x (lift13 e y) = form (project13 e x) y := by
  rw [form,← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [lift13,form,project13]

theorem lift13_norm (e : Split13) (y : Word 10) :
    hammingNorm (lift13 e y) = hammingNorm y := by
  rw [norm_sum,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [lift13,norm_sum]

variable {C : Submodule F (Word 23)}
theorem residual_six (hd : finrank F C = 8) (hw : Min11 C)
    (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ u, hammingNorm u = 6 ∧ orth C u ∧ ∀ i, u i ≠ 0 → c i = 0 := by
  have hq : norm3 c = 1 := by rw [norm3_eq,hwc]; decide
  obtain ⟨e,pc,hs⟩ := split_thirteen c hwc
  let p := project13 e
  let g := (dotL c).comp C.subtype
  let K := LinearMap.ker g
  have hg : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨a • (⟨c,hc⟩ : C), by rw [map_smul,show g (⟨c,hc⟩ : C) = 1 from hq,
      smul_eq_mul,mul_one]⟩
  have hk : finrank F K = 7 := by
    have he := g.finrank_range_add_finrank_ker
    rw [hg,finrank_top,finrank_self,hd] at he
    unfold K
    omega
  let f : K →ₗ[F] Word 10 := (p.comp C.subtype).comp K.subtype
  let R := LinearMap.range f
  have hlo (x : K) (hn : x ≠ 0) : 3 ≤ hammingNorm (f x) := by
    have ht := low_three_dot hw hc hq x.val.property
      (fun h => hn (Subtype.ext (Subtype.ext h))) x.property
    have hu := hs x.val.val
    change 3 ≤ hammingNorm (project13 e x.val.val)
    omega
  have hi : Function.Injective f := by
    intro u v h
    by_contra hne
    have ht := hlo (u-v) (sub_ne_zero.mpr hne)
    rw [show f (u-v) = f u - f v from rfl,h,sub_self,hammingNorm_zero] at ht
    omega
  have hr : finrank F R = 7 := (LinearMap.finrank_range_of_inj hi).trans hk
  have hm : ∀ x ∈ R, x ≠ 0 → 3 ≤ hammingNorm x := by
    rintro _ ⟨x,rfl⟩ hn
    exact hlo _ (fun h => hn ((congrArg f h).trans f.map_zero))
  obtain ⟨y,hy,hy0,hy6⟩ := avg_ten R hr
  have hw6 := dual_ten_low R hr hm y hy hy0
  refine ⟨lift13 e y, (lift13_norm _ _).trans (hy6.antisymm hw6),?_,?_⟩
  · intro x hx
    rw [lift13_form]
    apply hy
    let z : C := ⟨x,hx⟩
    let v : C := ⟨c,hc⟩
    have h0 : z - g z • v ∈ K := by
      rw [show K = LinearMap.ker g from rfl,LinearMap.mem_ker,map_sub,map_smul,
        show g v = 1 from hq,smul_eq_mul,mul_one,sub_self]
    refine ⟨⟨_,h0⟩,?_⟩
    change project13 e (x - g z • c) = _
    rw [map_sub,map_smul,pc,smul_zero,sub_zero]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact fun _ => congrFun pc j
    | inr j => simp [lift13]

end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W}

def spike (w : W) (i : I) : W := Pi.single i (w i)

def pairWord (w : W) (p : I × I) : W := spike w p.1 - spike w p.2

def dir (D : Submodule F W) (w : W) (p : I × I) : Dual F D :=
  annMap D (pairWord w p)

theorem dir_value (w : W) (p : I × I) (x : D) :
    dir D w p x = x.val p.1 * w p.1 - x.val p.2 * w p.2 := by
  change form x.val (pairWord w p) = _
  simp [form,pairWord,spike,Pi.single_apply,mul_sub,Finset.sum_sub_distrib]

theorem pairWeight (w : W) (p : I × I) : hammingNorm (pairWord w p) ≤ 2 := by
  have hs (j : I) : hammingNorm (spike w j) ≤ 1 := by
    by_cases he : w j = 0 <;> simp [norm_sum,spike,Pi.single_apply,he]
  exact (ham_sub _ _).trans (Nat.add_le_add (hs _) (hs _))

theorem pair_first {w : W} {p : I × I} (hp : p.1 ≠ p.2) :
    pairWord w p p.1 = w p.1 := by
  simp [pairWord,spike,hp]

theorem pair_second {w : W} {p : I × I} (hp : p.1 ≠ p.2) :
    pairWord w p p.2 = -w p.2 := by
  simp [pairWord,spike,Ne.symm hp]

theorem pair_ne_zero (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0)
    {p : I × I} (hp : p.1 ≠ p.2) : dir D w p ≠ 0 := by
  intro h
  have ho : orth D (pairWord w p) := fun x hx =>
    DFunLike.congr_fun h (⟨x,hx⟩ : D)
  have hn : pairWord w p ≠ 0 := fun he =>
    hw _ ((pair_first hp).symm.trans (congrFun he p.1))
  have := dual_min4 hD _ ho hn
  have := pairWeight w p
  omega

theorem pair_injective {w : W} (hw : ∀ i, w i ≠ 0) {p q : I × I}
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (h : pairWord w p = pairWord w q) :
    p = q := by
  have h1 : p.1 = q.1 := by
    have he : w p.1 = pairWord w q p.1 := (pair_first hp).symm.trans (congrFun h _)
    by_contra hn
    by_cases h2 : p.1 = q.2
    · rw [h2,pair_second hq] at he
      exact hw _ ((show ∀ x : F, x = -x → x = 0 by decide) _ he)
    · simp [pairWord,spike,hn,h2,hw] at he
  have h2 : p.2 = q.2 := by
    have he : -w p.2 = pairWord w q p.2 := (pair_second hp).symm.trans (congrFun h _)
    by_contra hn
    have h3 : p.2 ≠ q.1 := by rw [← h1]; exact Ne.symm hp
    simp [pairWord,spike,hn,h3,hw] at he
  exact Prod.ext h1 h2

theorem dual_collision (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0)
    {p q : I × I} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hn : p ≠ q)
    (he : dir D w p = dir D w q) :
    pairWord w p - pairWord w q ∈ ds D 4 := by
  let v := pairWord w p - pairWord w q
  have hm : annMap D v = 0 := by
    unfold v
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have ho : orth D v := fun x hx => DFunLike.congr_fun hm (⟨x,hx⟩ : D)
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hn (pair_injective hw hp hq h)
  have lo := dual_min4 hD v ho hv
  have hi : hammingNorm v ≤ 2+2 :=
    (ham_sub _ _).trans (Nat.add_le_add (pairWeight _ _) (pairWeight _ _))
  rw [mem_ds]
  exact ⟨Nat.le_antisymm hi lo,ho⟩

theorem four_distinct (w : W) (p q : I × I)
    (h : hammingNorm (pairWord w p - pairWord w q) = 4) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  let s := ({p.1,p.2,q.1,q.2} : Finset I)
  have hs : 4 ≤ s.card := by
    rw [← h, hammingNorm]
    apply card_le_card
    intro t ht
    by_contra hn
    simp only [s,mem_insert,mem_singleton,not_or] at hn
    have h1 := hn.1
    have h2 := hn.2.1
    have h3 := hn.2.2.1
    have h4 := hn.2.2.2
    exact (mem_filter.mp ht).2 (by simp [pairWord,spike,h1,h2,h3,h4])
  have hu : ({q.1,q.2} : Finset I).card ≤ 2 := by
    simpa using (card_insert_le q.1 ({q.2} : Finset I))
  have hu' := card_insert_le p.2 ({q.1,q.2} : Finset I)
  have hs' := card_insert_le p.1 ({p.2,q.1,q.2} : Finset I)
  unfold s at hs
  have h1 : p.1 ∉ ({p.2,q.1,q.2} : Finset I) := by
    intro h0
    rw [insert_eq_of_mem h0] at hs
    omega
  have h2 : p.2 ∉ ({q.1,q.2} : Finset I) := by
    intro h0
    rw [insert_eq_of_mem h0] at hs hs'
    omega
  simp only [mem_insert,mem_singleton,not_or] at h1 h2
  exact ⟨h1.2.1,h1.2.2,h2⟩

def blocked (w t : W) : Finset (I × I) :=
  (univ.filter (fun j => w j * t j = 1)) ×ˢ (univ.filter fun j => w j * t j = -1)

theorem blocked_bound {w t : W} (ht : hammingNorm t = 4) :
    (blocked w t).card ≤ 4 := by
  let A := univ.filter fun j => w j * t j = 1
  let B := univ.filter fun j => w j * t j = -1
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact (by decide : (1 : F) ≠ -1) ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hs : A.card + B.card ≤ 4 := by
    rw [← card_union_of_disjoint hd, ← ht]
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ i,fun he => ?_⟩
    rcases mem_union.mp hi with ha|hb
    · have h1 := (mem_filter.mp ha).2
      rw [he,mul_zero] at h1
      exact zero_ne_one h1
    · have h1 := (mem_filter.mp hb).2
      rw [he,mul_zero] at h1
      exact neg_ne_zero.mpr one_ne_zero h1.symm
  rw [blocked,card_product]
  change A.card * B.card ≤ 4
  have : A.card ≤ 4 := by omega
  interval_cases A.card <;> omega

theorem blocked_pair {w : W} (hw : ∀ i, w i ≠ 0) {p q : I × I}
    (hp : p.1 ≠ p.2) (ht : hammingNorm (pairWord w p - pairWord w q) = 4) :
    p ∈ blocked w (pairWord w p - pairWord w q) := by
  have ⟨e1,e2,e3,e4⟩ := four_distinct w p q ht
  have h0 (x : F) (hn : x ≠ 0) : x*x = 1 :=
    (show ∀ a : F, a ≠ 0 → a*a = 1 by decide) _ hn
  simp only [blocked,mem_product,mem_filter,mem_univ,true_and,Pi.sub_apply,
    pair_first hp,pair_second hp]
  simp [pairWord,spike,e1,e2,e3,e4,h0 _ (hw _)]

theorem remove_bad (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0) :
    ∃ B : Finset (I × I), B.card ≤ 4 ∧ (dualCount D 4 = 0 → B = ∅) ∧
      ∀ p q : I × I, p.1 ≠ p.2 → q.1 ≠ q.2 → p ∉ B → q ∉ B →
      dir D w p = dir D w q → p = q := by
  by_cases hd : dualCount D 4 = 0
  · refine ⟨∅,by simp,fun _ => rfl,?_⟩
    intro p q hp hq _ _ he
    by_contra hn
    have h := dual_collision hD hw hp hq hn he
    rw [show ds D 4 = ∅ from Finset.card_eq_zero.mp hd] at h
    exact Finset.notMem_empty _ h
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show (ds D 4).card > 0 from Nat.pos_of_ne_zero hd)
  refine ⟨blocked w t, blocked_bound (mem_ds.mp ht).1,fun h => (hd h).elim,?_⟩
  intro p q hp hq h1 h2 he
  by_contra hn
  have h := dual_collision hD hw hp hq hn he
  have hi := dual_collision hD hw hq hp (Ne.symm hn) he.symm
  have hz := (mem_ds.mp h).1
  rw [shortUnique hD ht,mem_insert,mem_singleton] at h
  rcases h with h|h
  · exact h1 (h ▸ blocked_pair hw hp hz)
  · have hv : pairWord w q - pairWord w p = t := by rw [← neg_sub,h,neg_neg]
    exact h2 (hv ▸ blocked_pair hw hq (mem_ds.mp hi).1)

end
end Ternary23

namespace Ternary23.Grid

/-
The lookup tables have no trusted role. The trit table is checked directly.
The other lookups suggest which bit to process. Toggling that bit preserves
every other set bit. If the recursion exhausts its fuel with a nonempty set,
the check fails. Packed records use one bit plane for each trit and value.
-/
def clear (z : Nat) := z &&& (z-1)

def width := 1536

def spread (v : Nat) := ((v &&& low 42) * rep (width-1) 42) &&& rep width 42

def look : Nat := 0x1249249149219229244a488c90c9215242645248a29143225244948919119222a444c86490c5218642a485290a3213242548498a49148a290c5148a251446286450a8a13129225144a18929124a248c48c89151226232446288c3115222944518899112a224c32486450c8618a431286230c32185430985490a8a150c29485250a46146428a85130992131426184a9094a128c24c8495092549229225242a45148929115218a429484a8a45144a28544a28925122a231445288950c8a189430a85450a4a145426284a5092949129125214a289449288a50c4a14942525224a249429251249249149189229244a46448c4918522a245248a29131225244946488c89190a31446248c45186230a46128a9115122a145288a49148a28c45148a25132226244c28951129225144988929124992432446484c8a191232226430c85190931486288c50989431246244c46188a31126190c31186130a86148c28984c30946124a9215222a425450a8915112a185428a8494a429445284a4a149229225230a45148928c85188a30945428a45144a26144a28924c90991132126284c48988930c26144c2495212a225424a50949129125184a28944926424c4498492a125224a249309251249
def lg243 : Nat := 0x868700884a009989544b6000089ab78aef55594c00612a000e09c19b35b87d8bcdf05d56be5a754d42007862182ba600ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71d0000ad2e108351ec0bca3fa9c3d5251f9d00c70037e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91c002d82ebc9a8d41e0000e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee80081c8d300e038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000
def lg244 : Nat := 0x8687f3884a009989544b6000089ab78aef55594c00612a000e09c19b35b87d8bcdf05d56be5a754d42007862182ba600ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71d0000ad2e108351ec0bca3fa9c3d5251f9d00c70037e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91c002d82ebc9a8d41e0000e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee80081c8d300e038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000
def lg : Nat := 0x30660e061841440321c184b3628b2180d3270e31898527666efaca338e90f3c00dd8e650120395338c61f5859984ef2e99c0bb7d80e4a3a5071f76a441749e31d40e3e6b1f651948f3092b10398fda684ea320990fc281861653330953c2029766999cd88178a81f69f00748f4a43664a3665c80b4bb6916448c22ea2467939b8ec8a40e8147cf2dac8421b2b2c9951cc1e948c2547f58af643a42d1fccba9ab572777b2328001355b83fbcc1435d186aec2cc740cd15584d2493cd15406b325e18734f29d9d371b123e05e800543401f72a63e331c1dd4f47d044a4a5a6cf49d295e2b346edc8b4816b06eee2d948cbe245458186138bb118124ede79d05738fda3bbbe4542140f44702b20df404596f75ec8937844a76cb08e96748195d6b39ab247acc4a4906025bf3900a69632977b4ac03adbe85cf747fadf65f43a9b4e76b0acc9e55bbdac56334990001e04da24adf030402ab79b70451064aeaf49870575db0c4b3d633a2850cdd3d2acf8213c529273753d3afa2c4090210e59a2b65e9f6310b88d45479517199d9e66e4ccac524c1f36105f1c800144551344a024cdf7ce354f4e4f91c499076c1e4ccaa13a91fcfa82429ca52354b6d6db45afa50645299dfbc6adacd8eb37898dc943b6924fc5b1fd838542ee8405b557923daa5f21a645a0d8b37c0622fe09e494bbcd0232c6049bc677017a7a280a0d1a5cec017ee37a3c55477f27115a8610d5e80f82e8900000b06e909181f4cee08c1ee5c037bb11cec92c227027a119a453c8eecba4311e89e5a4b0a42f5d965eaad95c8e74905952947b4fe98b03e929b9832bd8263b57e820e40dd553747963c16530ab9edd0c562c4c3b40ab7ef4217a127bd36c800ab5c171198582a1e4c69b9d99d0295ac98f5689849e94eab819ef712362c172338dc9355e00045e0f31c44e23944af56b84a381abd040d1c558c45e74d9b844bc51a5f0ca16abb46f7a6bc98792d0b0bc1775f58657dcb435fac90d0e900a42b7e4ce0cea7c5a8aba717c2d861436c8a759a4a3aa9bd0d93dabd7607528b8c920603102db321e85d6738815d7ee5f1083ee678c4a6b5c6340d4d2ca9150254ba3b8e5b19e3803ce565b9b036669cec599549af8c7d162b0ad8c5f8113930a8002e9a24db951a5768b156814442695a1f85bb9c925954054a74eb0f99e338b38264a323b90e01ea0a99a9f6a882b9d6afd205e79f6eca09c07150758a58d946d4652e12a6b832db4abab6041694b7d3240392a5b83c081ef20d656f6d6ce59f1d8444dedce4c8865c9da2878b41a517c280e285b8ef3fc2c20eb532a37f6ef1140833016da20abe429241c0b567e57d3fd0d4682465d141c62e2d4d5be29b462a675feb942802724c348bc21c9a26ac8d1af6334b84a39678f529dca920bf50a7ada55032ae8391e8d4e95cf43f805725fc28d1be5ba3cad3aaacf9e01b393ae091634d50e7a4438e4af656c1017f05edd624b1d000c140b9430decd642b268c29d5f538d9df63423d320f865e5c8ba07093eec9738e8f96c98f25863f09c89813e5921220134b61d4f9ef478d96cc0b34883044839a45004e5ac2096272e9147e7b10b196b56bd6002b6bcbae6bace79549234516598694cdc07b8009fea966354e820966935e1374d1e0d2d85ef15c2691776d411fabbd10911a41044bac4d94e08da3f5a9644c382efc94ca9655f6f5ee2dea1b3995955a6292603ba23816aaae00637a215a185624274f1efc519b8eb88090d1587d570d46b8a79598a4bb0671e8834326538a9c1c33b532e74cf914c8d1ad5ae3207795a8ea4c50e89f1fc29e0feaeda90d0832f7afd24933d8bbc50ba9fe344001bb54e4da85af20b40006d8bf3b43d0368e4b044e9a3474909134af7ad7a6b8c8f9493f6071b85eaed0415d4a3b05556d0b625025e7a119b42aae1d812607605218e4c0534331220b636ebbc5d8e08e1ea4a25e746d884d825c9782cc6e5e24b177df4becd7a19809bf0334b4a706c0daeb2ba986aaf0e98c80176c90b387bf441ccea6a19f4ae9fba22d6dfcac3024e4651f11616c404214ae86da95a2a443acf6ea4a85375678a6fa3186e8253e02a57d799d8c063aa3628c129194ae48237c01b6dd030d5b69678885cd4316856797b7123b857b52bf844e5fa1f2126fcfc3fc33f740c54d44d8999720261a286cd51aea5ae56a4a91a836925511d7490fae428c2dab499e9b2702d30f40e32b45f9ba31c6085099a3254e8e32c653132c2e5271727c83c47d8972c6802c31ee6c82c86039902507ce547d856d54003ca5d454e899856df7fd5254d4b1781a32d78ac45a81bbc88a10c9a88cad3309f8a95b78b7672d5992e889548620ab5869dc5075a430fa5453c8928e33429c270a654f84676b4ee8e98727ec1f5a8416bf2673c44fcffea92840581b27603558068920caebd123a7e1b776774e0a50a81084054d803ae634a61211b51711bca1a3535d2ec6d2577cdae8081989bdb53a857631ed8b8620c9a6953a16fcc04c996001eb9d2ac42b72148f0a304100a6f2c051ae4a15c37bb6c352cedccb405e876b51224878df3fbb9f34d328254346b5ca290b464721ea8b5a26c5a58e22fac6ca0b247174c05c1711e0258ff9ed162e620f47c6a8f24a9184bfd532efad622aeec2108b982a516e558442186b044f21751124b413833ded60e83f569d7dbc37fca0c358343432b6469b6ba542507d7f3184822dca09ad1b2f90074dce9c633854d0e818015f5cd10428a2f05101093b7a1a772cbcb5043afea69024358a3c8da8a3603858d323a5e5c04a9ec72f1ede4183a96b55dd08a52755c3044ea86d027b0e7b4cf09410339586d68457e23f27e3580674ce11cf95e8808ba01b79b94d3dfc82351ca24703222de7ae3d1825a8226ab44d67e399e08323695f64f00570657516b7869c089443213d46044444c1ca0c6be0042b8ddc10b2030112c180036ecc7e2500263c00400000
def cod (v : Nat) := (look >>> (15*v)) &&& low 15

def bits15 (x d : Nat) := (cod (x%243) ||| (cod (x/243) <<< 15) ||| (cod d <<< 30))

def put (x d : Nat) := spread (bits15 x d)

def getI (v : Nat) :=
  let z := v ^^^ clear v
  let a := (lg243 >>> (8*((z % low 243)%269))) &&& 255
  let b := (lg244 >>> (8*((z % low 244)%269))) &&& 255
  a + 243 * ((a+244-b)%244)


theorem cod_lut : ∀ v : Fin 243, ∀ j : Fin 5, ∀ t : Fin 3,
    (cod v.val).testBit (3*j.val+t.val) = decide (digit v.val j.val = t.val) := by
  decide +kernel

theorem cod_bit {v j t : ℕ} (hv : v < 243) (hj : j < 5) (ht : t < 3) :
    (cod v).testBit (3*j+t) = decide (digit v j = t) :=
  cod_lut ⟨v,hv⟩ ⟨j,hj⟩ ⟨t,ht⟩

theorem cod_out (v : ℕ) {i : ℕ} (hi : 15 ≤ i) : (cod v).testBit i = false := by
  rw [cod,Nat.testBit_and,bit_low,decide_eq_false (Nat.not_lt.mpr hi),Bool.and_false]

theorem digit_mod {j : ℕ} (x : ℕ) (hj : j < 5) : digit (x%243) j = digit x j := by
  have he : 3^j*3 ∣ 243 := by
    rw [← pow_succ]
    exact pow_dvd_pow 3 (show j+1 ≤ 5 from hj)
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ he]

theorem digit_div {j : ℕ} (x : ℕ) (hj : 5 ≤ j) : digit (x/243) (j-5) = digit x j := by
  rw [digit,digit,Nat.div_div_eq_div_mul,show 243 = 3^5 by decide,← pow_add,Nat.add_sub_of_le hj]

theorem bits15_bit (y : V) {j t : ℕ} (hj : j < 14) (ht : t < 3) :
    (bits15 (addr y.1) (addr y.2)).testBit (3*j+t) = decide ((lab y j).val = t) := by
  have hx : addr y.1 < 59049 := addr_lt y.1
  have hd : addr y.2 < 81 := addr_lt y.2
  rw [bits15,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h1 : j < 5
  · have hj' : j < 10 := by omega
    have hv : digit (addr y.1) j = (lab y j).val := by
      rw [lab,if_pos hj',atN,dif_pos hj']
      exact digit_addr _ ⟨j,hj'⟩
    rw [cod_bit (Nat.mod_lt _ (by decide)) h1 ht,digit_mod _ h1,hv,
      decide_eq_false (show ¬15 ≤ 3*j+t by omega),decide_eq_false (show ¬30 ≤ 3*j+t by omega)]
    simp
  rw [cod_out _ (by omega),decide_eq_true (show 15 ≤ 3*j+t by omega),Bool.true_and,Bool.false_or]
  by_cases h2 : j < 10
  · have hv : digit (addr y.1) j = (lab y j).val := by
      rw [lab,if_pos h2,atN,dif_pos h2]
      exact digit_addr _ ⟨j,h2⟩
    rw [show 3*j+t-15 = 3*(j-5)+t by omega,cod_bit (by omega) (by omega) ht,
      digit_div _ (by omega),hv,decide_eq_false (show ¬30 ≤ 3*j+t by omega)]
    simp
  · have hv : digit (addr y.2) (j-10) = (lab y j).val := by
      rw [lab,if_neg h2,atN,dif_pos (show j-10 < 4 by omega)]
      exact digit_addr _ ⟨j-10,by omega⟩
    rw [cod_out _ (by omega),decide_eq_true (show 30 ≤ 3*j+t by omega),
      show 3*j+t-30 = 3*(j-10)+t by omega,cod_bit (by omega) (by omega) ht,hv]
    simp

theorem spread_bit (v : ℕ) {j : ℕ} (hj : j < 42) :
    (spread v).testBit (width*j) = v.testBit j := by
  have hv : v &&& low 42 < 2^(width-1) :=
    Nat.and_le_right.trans_lt ((low_lt 42).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide)))
  have h := rep_bit hv hj (show j < width-1 by unfold width; omega)
  rw [show (width-1)*j+j = width*j by unfold width; omega] at h
  have hm := rep_one hj (show 0 < width by decide)
  rw [add_zero] at hm
  rw [spread,Nat.testBit_and,h,hm,Nat.testBit_and,bit_low,decide_eq_true hj]
  simp

theorem spread_else (v : ℕ) {i : ℕ} (hi : i < width*42) (hn : i%width ≠ 0) :
    (spread v).testBit i = false := by
  have hk : i / width < 42 := (Nat.div_lt_iff_lt_mul (by decide : 0 < width)).mpr
    (by rwa [mul_comm])
  have h := rep_one hk (Nat.mod_lt i (by decide : 0 < width))
  rw [Nat.add_comm, Nat.mod_add_div,decide_eq_false hn] at h
  rw [spread,Nat.testBit_and,h,Bool.and_false]

theorem put_append (v d k : ℕ) {i r : ℕ} (hi : i < width) (hk : k < width)
    (hr : r < 42) (hne : i ≠ k) :
    (put v d <<< k).testBit (width*r+i) = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases he : k ≤ width*r+i
  · have hn : (width*r+i-k)%width ≠ 0 := by
      intro h
      have h1 := congrArg (fun x : ℕ => (x+k)%width) h
      simp only [Nat.mod_add_mod,Nat.sub_add_cancel he,Nat.mul_add_mod,zero_add] at h1
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at h1
      exact hne h1
    rw [put,spread_else _ (by unfold width at *; omega) hn,Bool.and_false]
  · rw [decide_eq_false he,Bool.false_and]


def raw (p : ℕ × ℕ) (j t : ℕ) := (p.2 >>> (width*(3*j+t))) &&& low p.1

def EmptyTail (p : ℕ × ℕ) : Prop :=
  ∀ i, p.1 ≤ i → i < width → ∀ r, r < 42 → p.2.testBit (width*r+i) = false

def Holds (p : ℕ × ℕ) (x : V) : Prop :=
  ∃ i, i < p.1 ∧ ∀ j, j < 14 → Shows (raw p j) i (lab x j)

def pushOne (v d : ℕ) (p : ℕ × ℕ) := (p.1 + 1, p.2 ||| (put v d <<< p.1))

theorem raw_bit (p : ℕ × ℕ) (j t : ℕ) {i : ℕ} (hi : i < p.1) :
    (raw p j t).testBit i = p.2.testBit (width*(3*j+t)+i) := by
  rw [raw,Nat.testBit_and,bit_low,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight]

theorem push_new (x : V) (p : ℕ × ℕ) (hp : EmptyTail p) (hk : p.1 < width) :
    Holds (pushOne (addr x.1) (addr x.2) p) x := by
  refine ⟨p.1,Nat.lt_succ_self _,fun j hj t ht => ?_⟩
  have hr : 3*j+t < 42 := by omega
  rw [raw_bit _ _ _ (show p.1 < p.1 + 1 by omega)]
  simp only [pushOne,Nat.testBit_or,hp _ le_rfl hk _ hr,Bool.false_or,
    Nat.testBit_shiftLeft,Nat.add_sub_cancel,put,spread_bit _ hr,bits15_bit x hj ht]
  rw [decide_eq_true (by omega),Bool.true_and]

theorem push_empty (v d : ℕ) {p : ℕ × ℕ} (hp : EmptyTail p) :
    EmptyTail (pushOne v d p) := by
  intro i hi hw r hr
  change p.1+1 ≤ i at hi
  change (p.2 ||| (put v d <<< p.1)).testBit _ = false
  rw [Nat.testBit_or,hp i (by omega) hw r hr,put_append _ _ _ hw (by omega) hr (by omega)]
  rfl

theorem push_old (v d : ℕ) {p : ℕ × ℕ} {x : V} (hp : Holds p x) (hk : p.1 < width) :
    Holds (pushOne v d p) x := by
  obtain ⟨i,hi,h⟩ := hp
  have hi' : i < (pushOne v d p).1 := Nat.lt_succ_of_lt hi
  refine ⟨i,hi',fun j hj t ht => ?_⟩
  rw [raw_bit _ _ _ hi', ← h _ hj _ ht,raw_bit _ _ _ hi]
  simp only [pushOne,Nat.testBit_or,put_append _ _ _ (hi.trans hk) hk
    (show 3*j+t < 42 by omega) hi.ne,Bool.or_false]

def toggle (v i : ℕ) := v ^^^ (1 <<< i)

theorem toggle_keep {i j v : ℕ} (h : v.testBit i) (hn : i ≠ j) : (toggle v j).testBit i := by
  have he : (1 <<< j : ℕ).testBit i = false := by
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [Ne.symm hn]
  rw [toggle,Nat.testBit_xor,h,he]
  rfl

def push (d : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, v, p => if v == 0 then p else (9999,0)
  | t+1, v, p => if v == 0 then p else
    push d t (toggle v (getI v)) (pushOne (getI v) d p)

theorem push_extend (d t v : ℕ) (p : ℕ × ℕ) (hp : EmptyTail p)
    (hu : (push d t v p).1 ≤ width) :
    p.1 ≤ (push d t v p).1 ∧ EmptyTail (push d t v p) ∧
    (∀ x, Holds p x → Holds (push d t v p) x) ∧
    ∀ x : V, addr x.2 = d → v.testBit (addr x.1) → Holds (push d t v p) x := by
  induction t generalizing v p with
  | zero =>
    by_cases h : v = 0
    · simp [h,push,hp]
    · simp [push,h,width] at hu
  | succ t ih =>
    by_cases h : v = 0
    · simp [h,push,hp]
    simp only [push,beq_iff_eq,if_neg h] at hu ⊢
    obtain ⟨hle,htail,hmem,hbits⟩ := ih _ _ (push_empty _ _ hp) hu
    have hk : p.1 < width := hle.trans hu
    refine ⟨(Nat.le_succ _).trans hle,htail,fun x h => hmem _ (push_old _ _ h hk),?_⟩
    intro x hd hx
    by_cases he : addr x.1 = getI v
    · apply hmem
      rw [← he,← hd]
      exact push_new _ _ hp hk
    · exact hbits x hd (toggle_keep hx he)

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

/-
A row check looks for a triangle among earlier neighbors. Its soundness
follows by removing one vertex at a time from a hypothetical clique.
-/
def findIdx (w : Nat) := (lg >>> (11*((w ^^^ clear w)%1549))) &&& 2047

def adj (G n i : Nat) := (G >>> ((n+1)*i)) &&& low n

def edges (G n : Nat) : Nat → Nat → Bool
 | 0, z => z == 0
 | f+1, z =>
   if z == 0 then true else
   (adj G n (findIdx z) &&& toggle z (findIdx z) == 0) && edges G n f (toggle z (findIdx z))

def triangles (G n : Nat) : Nat → Nat → Bool
 | 0, z => z == 0
 | f+1, z =>
   if z == 0 then true else
   edges G n 96 (adj G n (findIdx z) &&& toggle z (findIdx z)) && triangles G n f (toggle z (findIdx z))

def testRows (G n : Nat) : Nat → Bool
 | 0 => true
 | i+1 => triangles G n 96 (adj G n i &&& low i) && testRows G n i


def Dense (G n : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (adj G n i).testBit j

def Bound (G n z k : ℕ) : Prop :=
  ∀ s, (∀ i ∈ s, z.testBit i) → Dense G n s → s.card ≤ k

variable {G n i w z k : ℕ}

theorem empty_bound (h : z = 0) : Bound G n z k := by
  intro s hs _
  have ht := eq_empty_of_forall_notMem (s := s) fun i hi => by simpa [h] using hs i hi
  simp [ht]

theorem pick (h : ∀ j, z.testBit j → j ≠ i → w.testBit j)
    (hl : Bound G n (adj G n i &&& w) k)
    (hr : Bound G n w (k+1)) : Bound G n z (k+1) := by
  intro s hs hc
  by_cases hi : i ∈ s
  · have hb : (s.erase i).card ≤ k := by
      apply hl
      · intro j hj
        have ⟨hn,hm⟩ := mem_erase.mp hj
        rw [Nat.testBit_and,hc i hi j hm hn.symm,h j (hs j hm) hn]
        rfl
      · exact fun j hj l hl hne => hc j (mem_of_mem_erase hj) l (mem_of_mem_erase hl) hne
    rw [card_erase_of_mem hi] at hb
    omega
  · exact hr s (fun j hj => h j (hs j hj) (by rintro rfl; contradiction)) hc

theorem edges_sound (f : ℕ) (h : edges G n f z) : Bound G n z 1 := by
  induction f generalizing z with
  | zero => exact empty_bound (eq_of_beq h)
  | succ f ih =>
    by_cases hz : z = 0
    · exact empty_bound hz
    simp only [edges,beq_iff_eq,if_neg hz,Bool.and_eq_true] at h
    exact pick (i := findIdx z) (fun _ ha hn => toggle_keep ha hn)
      (empty_bound h.1) (ih h.2)

theorem triangles_sound (f : ℕ) (h : triangles G n f z) : Bound G n z 2 := by
  induction f generalizing z with
  | zero => exact empty_bound (eq_of_beq h)
  | succ f ih =>
    by_cases hz : z = 0
    · exact empty_bound hz
    simp only [triangles,beq_iff_eq,if_neg hz,Bool.and_eq_true] at h
    exact pick (i := findIdx z) (fun _ ha hn => toggle_keep ha hn)
      (edges_sound 96 h.1) (ih h.2)

theorem rows_sound (m : ℕ) (h : testRows G n m) : Bound G n (low m) 3 := by
  induction m with
  | zero => exact empty_bound rfl
  | succ m ih =>
    rw [testRows,Bool.and_eq_true] at h
    refine pick (i := m) ?_ (triangles_sound 96 h.1) (ih h.2)
    intro j hj hn
    rw [bit_low,decide_eq_true_iff] at hj ⊢
    omega

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

/-
Broadcast the row and column coordinates of the candidate list. The
bit indexed by (n+1)i+j in the resulting matrix tests candidates i and j.
-/
def columns (p : Nat × Nat) (j t : Nat) :=
  let n := p.1
  phys (raw p) j t * rep (n+1) n

def rows (p : Nat × Nat) (j t : Nat) :=
  let n := p.1
  ((phys (raw p) j t * rep n (n+1)) &&& rep (n+1) n) * low (n+1)

def pair (p : Nat × Nat) (s j : Nat) := mix (columns p j) (rows p j) s

def graph (p : Nat × Nat) :=
  let n := p.1
  let cover := low n * rep (n+1) n
  let bad := fail (pair p 2) 6 0 0 27 ||| fail (pair p 1) 7 0 0 27
  cover ^^^ (bad &&& cover)


theorem low_slice {v w : ℕ} (hw : 0 < w) (hz : ∀ r, r < w → r ≠ 0 → v.testBit r = false) :
    v % (2^w) = (v.testBit 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i = 0
  · subst i
    rw [decide_eq_true hw]
    cases v.testBit 0 <;> decide
  have he : (decide (i < w) && v.testBit i) = false := by
    by_cases hj : i < w
    · rw [hz i hj hi,Bool.and_false]
    · rw [decide_eq_false hj,Bool.false_and]
  rw [he]
  all_goals
    cases v.testBit 0
    · simp
    · change false = (1 : ℕ).testBit i
      apply Bool.eq_iff_iff.mpr
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero,hi]

theorem broadcast {v w j i : ℕ} (hj : j < w)
    (hz : ∀ k, k ≤ i → ∀ r, r < w → r ≠ 0 → v.testBit (w*k+r) = false) :
    (v * low w).testBit (w*i+j) = v.testBit (w*i) := by
  induction i generalizing v with
  | zero =>
    have h := low_slice (Nat.zero_lt_of_lt hj) (v := v)
      (fun r hr hn => by simpa using hz 0 le_rfl r hr hn)
    have hlo : (v.testBit 0).toNat * low w < 2^w := by
      cases v.testBit 0
      · simp
      · simpa using low_lt w
    have he : v*low w = 2^w*(v/2^w*low w) + (v.testBit 0).toNat*low w := by
      rw [← h,← mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    rw [he,mul_zero,zero_add,Nat.testBit_two_pow_mul_add _ hlo,if_pos hj]
    cases v.testBit 0 <;> simp [bit_low,hj]
  | succ i ih =>
    have h := low_slice (Nat.zero_lt_of_lt hj) (v := v)
      (fun r hr hn => by simpa using hz 0 (by omega) r hr hn)
    have hlo : (v.testBit 0).toNat * low w < 2^w := by
      cases v.testBit 0
      · simp
      · simpa using low_lt w
    have he : v*low w = 2^w*(v/2^w*low w) + (v.testBit 0).toNat*low w := by
      rw [← h,← mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    have hq (k : ℕ) (hk : k ≤ i) (r : ℕ) (hr : r < w) (hn : r ≠ 0) :
        (v / 2^w).testBit (w*k+r) = false := by
      rw [Nat.testBit_div_two_pow,show w*k+r+w = w*(k+1)+r by ring]
      exact hz _ (by omega) r hr hn
    rw [he,Nat.mul_succ,Nat.testBit_two_pow_mul_add _ hlo,if_neg (by omega),
      show w*i+w+j-w = w*i+j by omega,ih hq,Nat.testBit_div_two_pow]

theorem rows_at {v n i j : ℕ} (h : v < 2^n) (hi : i < n) (hj : j < n) :
    (((v * rep n (n+1)) &&& rep (n+1) n) * low (n+1)).testBit ((n+1)*i+j) =
      v.testBit i := by
  rw [broadcast (Nat.lt_succ_of_lt hj)]
  · have he := rep_one hi (Nat.zero_lt_succ n)
    rw [add_zero] at he
    rw [Nat.testBit_and,he,decide_eq_true rfl,Bool.and_true,Nat.succ_mul,
      rep_bit h (Nat.lt_succ_of_lt hi) hi]
  · intro k hk r hr hn
    rw [Nat.testBit_and,rep_one (lt_of_le_of_lt hk hi) hr,decide_eq_false hn,Bool.and_false]

theorem phys_width (p : ℕ × ℕ) (j t : ℕ) :
    phys (raw p) j t < 2^p.1 := by
  have h (j t : ℕ) : raw p j t < 2^p.1 := Nat.and_lt_two_pow _ (low_lt _)
  unfold phys
  split
  · exact h _ _
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (h _ _))
      (Nat.and_lt_two_pow _ (h _ _))) (Nat.and_lt_two_pow _ (h _ _))

def Represents (p : ℕ × ℕ) (i : ℕ) (x : V) : Prop :=
  i < p.1 ∧ ∀ j, j < 14 → Shows (raw p j) i (lab x j)

theorem repr_unique {p : ℕ × ℕ} {i : ℕ} {x y : V}
    (hx : Represents p i x) (hy : Represents p i y) : x = y := by
  have he (j : ℕ) (hj : j < 14) : lab x j = lab y j := by
    have h := hx.2 _ hj _ (val_lt (lab y j))
    rw [hy.2 _ hj _ (val_lt (lab y j)),decide_eq_true rfl] at h
    exact ZMod.val_injective _ (of_decide_eq_true h.symm)
  apply Prod.ext
  · funext j
    simpa only [lab,if_pos j.isLt,atN,dif_pos j.isLt] using he j.val (by omega)
  · funext j
    simpa only [lab,if_neg (show ¬10+j.val < 10 by omega),Nat.add_sub_cancel_left,
      atN,dif_pos j.isLt] using he (10+j.val) (by omega)

theorem pair_shows {p : ℕ × ℕ} {i l : ℕ} {y z : V}
    (hy : Represents p i y) (hz : Represents p l z) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (j : ℕ) (hj : j < 14) :
    Shows (pair p s j) ((p.1+1)*i+l) (coord (y+(s:F) • z) j) := by
  rw [coord_add,coord_smul]
  apply mix_shows hs
  · intro t ht
    have hv := phys_width p j t
    rw [columns, rep_bit (hv.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _))) hy.1 (Nat.lt_succ_of_lt hz.1)]
    exact phys_shows hz.2 j hj t ht
  · intro t ht
    rw [rows,rows_at (phys_width p j t) hy.1 hz.1]
    exact phys_shows hy.2 j hj t ht


theorem fail_bit_zero {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) (h : Fits k y) :
    (fail v k 0 0 27).testBit i = false := by
  have hh : Fits k (y+0) := by simpa using h
  have ht := fail_bit hv 0 hk hh (Nat.le_refl 27)
  have h0 : addr (0 : Word 10) = 0 ∧ addr (0 : Word 4) = 0 := by simp [addr]
  change (fail _ k (addr (0 : Word 10)) (addr (0 : Word 4)) 27).testBit _ = false at ht
  rwa [h0.1,h0.2] at ht

def Link (y z : V) := Fits 6 (y-z) ∧ Fits 7 (y+z)

theorem graph_edge {p : ℕ × ℕ} {i l : ℕ} {y z : V}
    (hy : Represents p i y) (hz : Represents p l z) (h : Link y z) :
    (adj (graph p) p.1 i).testBit l := by
  have hm : ∀ j, j < 14 → Shows (pair p 2 j) ((p.1+1)*i+l) (coord (y-z) j) := by
    have hq := pair_shows (s := 2) hy hz (by decide)
    rw [show ((2 : ℕ) : F) = -1 by decide,neg_one_smul,← sub_eq_add_neg] at hq
    exact hq
  have hp : ∀ j, j < 14 → Shows (pair p 1 j) ((p.1+1)*i+l) (coord (y+z) j) := by
    have hq := pair_shows (s := 1) hy hz (by decide)
    rw [Nat.cast_one,one_smul] at hq
    exact hq
  have hc : (low p.1 * rep (p.1+1) p.1).testBit ((p.1+1)*i+l) = true := by
    rw [rep_bit ((low_lt p.1).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
      hy.1 (Nat.lt_succ_of_lt hz.1), bit_low,decide_eq_true hz.1]
  simp only [adj,graph,Nat.testBit_and,Nat.testBit_shiftRight,bit_low,decide_eq_true hz.1,
    Nat.testBit_xor,Nat.testBit_or,hc,fail_bit_zero hm (by decide) h.1,
    fail_bit_zero hp (by decide) h.2]
  rfl

end Ternary23.Grid

namespace Ternary23.Grid

def bidx (x y s : Nat) :=
  let v := fun i => if (digit x i + s * digit y i) % 3 == 0 then 0 else 1
  v 0 + 2*v 1 + 4*v 2 + 8*v 3

def pop4 (v : Nat) := v%2 + v/2%2 + v/4%2 + v/8%2


def bits4 (d : Word 4) := nz (d 0) + 2*nz (d 1) + 4*nz (d 2) + 8*nz (d 3)

def pin (d : Word 4) : Word 4 := fun i => (nz (d i) : F)

theorem bits4_lt (d : Word 4) : bits4 d < 16 := by
  simp only [bits4,nz]
  split_ifs <;> omega

theorem pop_bits4 (d : Word 4) : pop4 (bits4 d) = hammingNorm d := by
  rw [norm_sum,Fin.sum_univ_four]
  simp only [pop4,bits4,nz]
  split_ifs <;> decide

theorem bits4_at (d : Word 4) (j : Fin 4) :
    bits4 d / 2^j.val % 2 = (pin d j).val := by
  have he : ∀ a : F, ((nz a : ℕ) : F).val = nz a := by decide
  rw [pin,he]
  fin_cases j
  · change _ / 2^0 % 2 = nz (d 0)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^1 % 2 = nz (d 1)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^2 % 2 = nz (d 2)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^3 % 2 = nz (d 3)
    simp only [bits4,nz]
    split_ifs <;> decide

theorem bidx_add (d e : Word 4) (s : ℕ) :
    bidx (addr d) (addr e) s = bits4 (d + (s : F) • e) := by
  have he (i : Fin 4) : (if (digit (addr d) i.val + s * digit (addr e) i.val) % 3 == 0
      then 0 else 1) = nz ((d + (s : F) • e) i) := by
    rw [digit_addr,digit_addr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hv : (d i+(s : F)*e i).val = ((d i).val + s*(e i).val)%3 := by
      rw [ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod,Nat.add_mod_mod]
    rw [← hv]
    exact (show ∀ a : F, (if a.val == 0 then 0 else 1) = nz a by decide) _
  unfold bidx bits4
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (he 0) (congrArg (2*·) (he 1)))
    (congrArg (4*·) (he 2))) (congrArg (8*·) (he 3))

theorem bidx_zero (d : Word 4) : bidx (addr d) 0 0 = bits4 d := by
  have he := bidx_add d 0 0
  simpa [show addr (0 : Word 4) = 0 by simp [addr]] using he

theorem pair_hits : ∀ c d e z : F, (d = 0 ↔ e = 0) →
    (if c+d = z then 1 else 0 : ℕ) + (if c-d = z then 1 else 0) =
      (if c+e = z then 1 else 0) + (if c-e = z then 1 else 0) := by decide +kernel

theorem pair_hit_at (u : Word 10) (d e : Word 4) (a : ℕ) (i : Fin 4)
    (h : d i = 0 ↔ e i = 0) :
    hit (u,d) a (6+2*i.val) + hit (u,d) a (7+2*i.val) =
      hit (u,e) a (6+2*i.val) + hit (u,e) a (7+2*i.val) := by
  have hp (w : Word 4) :
      hit (u,w) a (6+2*i.val) + hit (u,w) a (7+2*i.val) =
        (if atN u (6+i.val) + w i = (base a i.val : F) then 1 else 0) +
        (if atN u (6+i.val) - w i = (base a i.val : F) then 1 else 0) := by
    have hb : base a i.val < 3 := by unfold base; split <;> first | exact digit_lt _ _ | exact Nat.mod_lt _ (by decide)
    have he (x : F) : x.val = base a i.val ↔ x = (base a i.val : F) := by
      rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt hb]
    have hf : lab (u,w) (6+i.val) = atN u (6+i.val) := by rw [lab,if_pos (by omega)]
    have hg : lab (u,w) (10+i.val) = w i := by
      rw [lab,if_neg (by omega),Nat.add_sub_cancel_left,atN,dif_pos i.isLt]
    have hm : (2 : F) = -1 := by decide
    simp only [hit,coord,ev,if_neg (show ¬6+2*i.val < 6 by omega),
      if_neg (show ¬7+2*i.val < 6 by omega),show (6+2*i.val-6)/2 = i.val by omega,
      show (7+2*i.val-6)/2 = i.val by omega,show (6+2*i.val)%2 = 0 by omega,
      show (7+2*i.val)%2 = 1 by omega,hf,hg,he,add_zero,Nat.cast_one,one_mul,
      show ((1+1 : ℕ) : F) = -1 by decide,neg_mul,← sub_eq_add_neg]
  rw [hp,hp]
  exact pair_hits _ _ _ _ h

theorem nMatch_diffs (u : Word 10) (d e : Word 4) (h : ∀ i, d i = 0 ↔ e i = 0) (a : ℕ) :
    nMatch (u,d) a = nMatch (u,e) a := by
  have p0 : hit (u,d) a 6 + hit (u,d) a 7 = hit (u,e) a 6 + hit (u,e) a 7 := pair_hit_at u d e a 0 (h _)
  have p1 : hit (u,d) a 8 + hit (u,d) a 9 = hit (u,e) a 8 + hit (u,e) a 9 := pair_hit_at u d e a 1 (h _)
  have p2 : hit (u,d) a 10 + hit (u,d) a 11 = hit (u,e) a 10 + hit (u,e) a 11 := pair_hit_at u d e a 2 (h _)
  have p3 : hit (u,d) a 12 + hit (u,d) a 13 = hit (u,e) a 12 + hit (u,e) a 13 := pair_hit_at u d e a 3 (h _)
  unfold nMatch
  rw [show hit (u,d) a 0 = hit (u,e) a 0 from rfl]
  rw [show hit (u,d) a 1 = hit (u,e) a 1 from rfl]
  rw [show hit (u,d) a 2 = hit (u,e) a 2 from rfl]
  rw [show hit (u,d) a 3 = hit (u,e) a 3 from rfl]
  rw [show hit (u,d) a 4 = hit (u,e) a 4 from rfl]
  rw [show hit (u,d) a 5 = hit (u,e) a 5 from rfl]
  omega

theorem fits_diffs {u : Word 10} {d e : Word 4} (h : ∀ i, d i = 0 ↔ e i = 0)
    {k : ℕ} (hg : Fits k (u,d)) : Fits k (u,e) := by
  intro a ha
  rw [← nMatch_diffs u d e h a]
  exact hg a ha

def qinput (m j t : ℕ) := if j < 10 then mask j t else
  if m / 2^(j-10) % 2 == t then low 59049 else 0

theorem qinput_ok (u : Word 10) (d : Word 4) (j : ℕ) (hj : j < 14) :
    Shows (qinput (bits4 d) j) (addr u) (lab (u,pin d) j) := by
  intro t ht
  have hx : addr u < 59049 := addr_lt u
  by_cases h : j < 10
  · rw [qinput, if_pos h,lab,if_pos h,atN,dif_pos h]
    exact at_mask ⟨j,h⟩ ht
  · rw [qinput,if_neg h,lab,if_neg h,atN,dif_pos (show j-10 < 4 by omega)]
    have he : bits4 d / 2^(j-10) % 2 = (pin d ⟨j-10,by omega⟩).val := bits4_at d ⟨j-10,by omega⟩
    rw [he]
    simp [apply_ite (Nat.testBit · (addr u)),bit_low,hx]

/-
For each support of the four half differences we can use values zero
and one, since swapping either pair preserves its number of matches.
The following tables cache the checked natural numbers as subtypes.
-/
def makeQ (k m : ℕ) := low 59049 ^^^ fail (phys (qinput m)) k 0 0 27

theorem makeQ_bit {u : Word 10} {d : Word 4} {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7)
    (h : Fits k (u,d)) : (makeQ k (bits4 d)).testBit (addr u) := by
  have hp := fits_diffs (e := pin d) (fun i =>
    (show ∀ z : F, z = 0 ↔ (nz z : F) = 0 by decide) (d i)) h
  have hv := phys_shows (x := (u,pin d)) (qinput_ok u d)
  have ht := fail_bit hv 0 hk (by simpa using hp) (Nat.le_refl 27)
  have hx : addr u < 59049 := addr_lt u
  have h0 : addr (0 : Word 10) = 0 ∧ addr (0 : Word 4) = 0 := by simp [addr]
  change (fail _ k (addr (0 : Word 10)) (addr (0 : Word 4)) 27).testBit _ = false at ht
  rw [h0.1,h0.2] at ht
  rw [makeQ,Nat.testBit_xor,bit_low,ht,decide_eq_true hx]
  rfl

def tab9_0 : {x : ℕ // x = makeQ 6 0} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_1 : {x : ℕ // x = makeQ 6 1} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_2 : {x : ℕ // x = makeQ 6 2} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_3 : {x : ℕ // x = makeQ 6 3} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_4 : {x : ℕ // x = makeQ 6 4} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_5 : {x : ℕ // x = makeQ 6 5} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_6 : {x : ℕ // x = makeQ 6 6} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_7 : {x : ℕ // x = makeQ 6 7} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_8 : {x : ℕ // x = makeQ 6 8} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_9 : {x : ℕ // x = makeQ 6 9} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_10 : {x : ℕ // x = makeQ 6 10} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_11 : {x : ℕ // x = makeQ 6 11} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_12 : {x : ℕ // x = makeQ 6 12} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_13 : {x : ℕ // x = makeQ 6 13} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_14 : {x : ℕ // x = makeQ 6 14} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab9_15 : {x : ℕ // x = makeQ 6 15} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv

def q9 : ℕ → ℕ
  | 0 => tab9_0.val
  | 1 => tab9_1.val
  | 2 => tab9_2.val
  | 3 => tab9_3.val
  | 4 => tab9_4.val
  | 5 => tab9_5.val
  | 6 => tab9_6.val
  | 7 => tab9_7.val
  | 8 => tab9_8.val
  | 9 => tab9_9.val
  | 10 => tab9_10.val
  | 11 => tab9_11.val
  | 12 => tab9_12.val
  | 13 => tab9_13.val
  | 14 => tab9_14.val
  | 15 => tab9_15.val
  | _ => 0

theorem q9_ok (m : ℕ) (hm : m < 16) : q9 m = makeQ 6 m := by
  interval_cases m
  · exact tab9_0.property
  · exact tab9_1.property
  · exact tab9_2.property
  · exact tab9_3.property
  · exact tab9_4.property
  · exact tab9_5.property
  · exact tab9_6.property
  · exact tab9_7.property
  · exact tab9_8.property
  · exact tab9_9.property
  · exact tab9_10.property
  · exact tab9_11.property
  · exact tab9_12.property
  · exact tab9_13.property
  · exact tab9_14.property
  · exact tab9_15.property
def tab8_0 : {x : ℕ // x = makeQ 7 0} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_1 : {x : ℕ // x = makeQ 7 1} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_2 : {x : ℕ // x = makeQ 7 2} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_3 : {x : ℕ // x = makeQ 7 3} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_4 : {x : ℕ // x = makeQ 7 4} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_5 : {x : ℕ // x = makeQ 7 5} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_6 : {x : ℕ // x = makeQ 7 6} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_7 : {x : ℕ // x = makeQ 7 7} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_8 : {x : ℕ // x = makeQ 7 8} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_9 : {x : ℕ // x = makeQ 7 9} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_10 : {x : ℕ // x = makeQ 7 10} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_11 : {x : ℕ // x = makeQ 7 11} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_12 : {x : ℕ // x = makeQ 7 12} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_13 : {x : ℕ // x = makeQ 7 13} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_14 : {x : ℕ // x = makeQ 7 14} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv
def tab8_15 : {x : ℕ // x = makeQ 7 15} := by
  refine ⟨?val,?pf⟩
  case pf => conv => rhs; cbv

def q8 : ℕ → ℕ
  | 0 => tab8_0.val
  | 1 => tab8_1.val
  | 2 => tab8_2.val
  | 3 => tab8_3.val
  | 4 => tab8_4.val
  | 5 => tab8_5.val
  | 6 => tab8_6.val
  | 7 => tab8_7.val
  | 8 => tab8_8.val
  | 9 => tab8_9.val
  | 10 => tab8_10.val
  | 11 => tab8_11.val
  | 12 => tab8_12.val
  | 13 => tab8_13.val
  | 14 => tab8_14.val
  | 15 => tab8_15.val
  | _ => 0

theorem q8_ok (m : ℕ) (hm : m < 16) : q8 m = makeQ 7 m := by
  interval_cases m
  · exact tab8_0.property
  · exact tab8_1.property
  · exact tab8_2.property
  · exact tab8_3.property
  · exact tab8_4.property
  · exact tab8_5.property
  · exact tab8_6.property
  · exact tab8_7.property
  · exact tab8_8.property
  · exact tab8_9.property
  · exact tab8_10.property
  · exact tab8_11.property
  · exact tab8_12.property
  · exact tab8_13.property
  · exact tab8_14.property
  · exact tab8_15.property

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

def zcount (x : ℕ) : ℕ :=
  let f := fun j => (decide (digit x j = 0)).toNat
  f 6 + f 7 + f 8 + f 9

theorem zcount_le (x : ℕ) : zcount x ≤ 4 := by
  have ht (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)) (ht _)

def mid (u : Word 10) (i : Fin 4) := u ⟨6+i.val,by omega⟩

theorem zcount_at (u : Word 10) :
    zcount (addr u) = ∑ j, (decide (mid u j = 0)).toNat := by
  have he (i : Fin 4) : digit (addr u) (6+i.val) = 0 ↔ mid u i = 0 := by
    rw [show digit (addr u) (6+i.val) = (mid u i).val from digit_addr u ⟨6+i.val,by omega⟩]
    exact (show ∀ a : F, a.val = 0 ↔ a = 0 by decide) _
  have hz (i : Fin 4) : (decide (digit (addr u) (6+i.val) = 0)).toNat =
      (decide (mid u i = 0)).toNat := by simp only [he]
  rw [Fin.sum_univ_four]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (hz 0) (hz 1))
    (hz 2)) (hz 3)

def score (x : V) := 5 * hammingNorm x.2 + zcount (addr x.1)

def zfilter (a : ℕ) :=
  let h := low 59049
  h ^^^ countGE (pop7 (mask 6 0) (mask 7 0) (mask 8 0) (mask 9 0) 0 0 0)
    (pop7 h h h h h 0 0) (6+a)

theorem zfilter_bit {v a : ℕ} (hv : v < 59049) (ha : a ≤ 4) (h : zcount v ≤ a) :
    (zfilter a).testBit v := by
  have he : ¬ 6+a ≤ zcount v + 5 := by omega
  rw [zfilter,Nat.testBit_xor,bit_low,decide_eq_true hv,
    count_bit _ _ _ (by omega) (by omega),pop_value,pop_value]
  simp only [mask_bit (by decide : 6 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 7 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 8 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 9 < 10) (by decide : 0 < 3) hv,bit_low,decide_eq_true hv,
    Nat.zero_testBit,Bool.toNat_false,add_zero]
  change (true ^^ decide (6+a ≤ zcount v + 5)) = true
  rw [decide_eq_false he]
  rfl

def atMost (f k a : ℕ) := if pop4 f == k then q9 f &&& zfilter a else q9 f

def ys (x b d : ℕ) :=
  let f := bidx d 0 0
  let g := bidx d b 2
  let h := bidx d b 1
  let k := pop4 (bidx b 0 0)
  let a := zcount x
  if pop4 f > k || pop4 g > k then 0 else
  atMost f k a &&& rotate (atMost g k a) x 1 10 &&& rotate (q8 h) x 2 10

def pack (x b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | d+1 => push d 192 (ys x b d) (pack x b d)

/-
Translate the six vertices to include zero. The second vertex x is chosen
on an edge of maximum score. Each remaining vertex passes Candidate,
and every two of them satisfy Link.
-/
def Candidate (x y : V) : Prop :=
  Fits 6 y ∧ Fits 6 (y-x) ∧ Fits 7 (y+x) ∧ score y ≤ score x ∧ score (y-x) ≤ score x

def Star (x : V) : Prop :=
  Fits 6 x ∧ ∃ y : Fin 4 → V, (∀ i, Candidate x (y i)) ∧
    ∀ i j, i ≠ j → Link (y i) (y j)

theorem atMost_bit {x y : V} (hf : Fits 6 y) (hs : score y ≤ score x) :
    (atMost (bits4 y.2) (hammingNorm x.2) (zcount (addr x.1))).testBit (addr y.1) := by
  have hq : (q9 (bits4 y.2)).testBit (addr y.1) := by
    rw [q9_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) hf
  rw [atMost,pop_bits4]
  split
  · rename_i h
    have he := eq_of_beq h
    unfold score at hs
    rw [Nat.testBit_and,hq,
      zfilter_bit (addr_lt y.1) (zcount_le _) (by omega)]
    rfl
  · exact hq

theorem score_implies {x y : V} (hs : score y ≤ score x) : hammingNorm y.2 ≤ hammingNorm x.2 := by
  have hu := zcount_le (addr x.1)
  unfold score at hs
  omega

theorem ys_bit {x y : V} (h : Candidate x y) :
    (ys (addr x.1) (addr x.2) (addr y.2)).testBit (addr y.1) := by
  obtain ⟨hy,hm,hp,h1,h2⟩ := h
  have f := atMost_bit hy h1
  have g := rotate_bit x.1 (y-x).1 1 _ (atMost_bit hm h2)
  have hq : (q8 (bits4 (y+x).2)).testBit (addr (y+x).1) := by
    rw [q8_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) hp
  have t := rotate_bit x.1 (y+x).1 2 _ hq
  have hneg : ((2 : ℕ) : F) = -1 := by decide
  rw [Nat.cast_one,one_smul,Prod.fst_sub,sub_add_cancel] at g
  rw [hneg,neg_one_smul,Prod.fst_add,add_neg_cancel_right] at t
  have l1 := score_implies h1
  have l2 := score_implies h2
  rw [ys,bidx_zero,bidx_zero,bidx_add,bidx_add,hneg,neg_one_smul,← sub_eq_add_neg,
    Nat.cast_one,one_smul,pop_bits4,pop_bits4,pop_bits4]
  simp only [Prod.snd_sub] at l2 g
  simp only [Prod.snd_add] at t
  simp only [gt_iff_lt,decide_eq_false (not_lt.mpr l1),decide_eq_false (not_lt.mpr l2),
    Bool.false_or,Bool.false_eq_true,if_false,Nat.testBit_and,f,g,t,Bool.and_self]

theorem push_prefix (d t v : ℕ) (p : ℕ × ℕ) (hu : (push d t v p).1 ≤ width) :
    p.1 ≤ (push d t v p).1 := by
  induction t generalizing v p with
  | zero =>
    by_cases h : v = 0
    · simp [h,push]
    · simp [push,h,width] at hu
  | succ t ih =>
    by_cases h : v = 0
    · simp [h,push]
    simp only [push,beq_iff_eq,if_neg h] at hu ⊢
    exact (Nat.le_succ _).trans (ih _ _ hu)

theorem pack_contains (x : V) (n : ℕ) (h : (pack (addr x.1) (addr x.2) n).1 ≤ width) :
    EmptyTail (pack (addr x.1) (addr x.2) n) ∧
    ∀ y, Candidate x y → addr y.2 < n → Holds (pack (addr x.1) (addr x.2) n) y := by
  induction n with
  | zero =>
    refine ⟨?_,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    intro i hi hw r hr
    exact Nat.zero_testBit _
  | succ n ih =>
    rw [pack] at h ⊢
    obtain ⟨ht,hold⟩ := ih ((push_prefix _ _ _ _ h).trans h)
    obtain ⟨_,htail,hprev,hnew⟩ := push_extend _ _ _ _ ht h
    refine ⟨htail,fun y hy ha => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with he|hlt
    · exact hnew y he (he ▸ ys_bit hy)
    · exact hprev _ (hold y hy hlt)

def check (x b : ℕ) :=
  let p := pack x b 81
  p.1 ≤ width && testRows (graph p) p.1 p.1

theorem no_small_star {x : V} (h : check (addr x.1) (addr x.2)) : ¬Star x := by
  rintro ⟨_,y,hy,hl⟩
  let p := pack (addr x.1) (addr x.2) 81
  have hc : p.1 ≤ width ∧ testRows (graph p) p.1 p.1 := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h
  have hrep (j : Fin 4) : ∃ i, Represents p i (y j) :=
    (pack_contains x 81 hc.1).2 _ (hy j) (addr_lt _)
  choose f hf using hrep
  have hi : Function.Injective f := by
    intro j k he
    by_contra hn
    have he' : y j = y k := repr_unique (he ▸ hf j) (hf k)
    have ht := (hl j k hn).1
    rw [he',sub_self] at ht
    have hh := ht 0 (by decide)
    simp only [nMatch,hit,coord_zero] at hh
    exact (by decide : ¬ (nMatch 0 0 < 6+cost 0)) hh
  have hm : (univ.image f).card ≤ 3 := by
    apply rows_sound _ hc.2
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [bit_low,decide_eq_true (hf j).1]
    · intro i hi j hj hn
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      obtain ⟨m,_,rfl⟩ := mem_image.mp hj
      exact graph_edge (hf _) (hf _) (hl l m (fun h => hn (congrArg f h)))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hm
  omega

end Ternary23.Grid

namespace Ternary23
open Finset Module

def lineTotal (m : Fin 13 → ℕ) (i : Fin 13) := ∑ j ∈ line i, m j

theorem lineTotal0 (m : Fin 13 → ℕ) : lineTotal m 0 = m 1+m 2+m 4+m 5 := by
  rw [lineTotal,show line 0 = {1,2,4,5} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal1 (m : Fin 13 → ℕ) : lineTotal m 1 = m 0+m 2+m 6+m 7 := by
  rw [lineTotal,show line 1 = {0,2,6,7} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal2 (m : Fin 13 → ℕ) : lineTotal m 2 = m 0+m 1+m 8+m 10 := by
  rw [lineTotal,show line 2 = {0,1,8,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal3 (m : Fin 13 → ℕ) : lineTotal m 3 = m 3+m 5+m 7+m 10 := by
  rw [lineTotal,show line 3 = {3,5,7,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal4 (m : Fin 13 → ℕ) : lineTotal m 4 = m 0+m 5+m 9+m 11 := by
  rw [lineTotal,show line 4 = {0,5,9,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal5 (m : Fin 13 → ℕ) : lineTotal m 5 = m 0+m 3+m 4+m 12 := by
  rw [lineTotal,show line 5 = {0,3,4,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal6 (m : Fin 13 → ℕ) : lineTotal m 6 = m 1+m 7+m 9+m 12 := by
  rw [lineTotal,show line 6 = {1,7,9,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal7 (m : Fin 13 → ℕ) : lineTotal m 7 = m 1+m 3+m 6+m 11 := by
  rw [lineTotal,show line 7 = {1,3,6,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal8 (m : Fin 13 → ℕ) : lineTotal m 8 = m 2+m 10+m 11+m 12 := by
  rw [lineTotal,show line 8 = {2,10,11,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal9 (m : Fin 13 → ℕ) : lineTotal m 9 = m 4+m 6+m 9+m 10 := by
  rw [lineTotal,show line 9 = {4,6,9,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal10 (m : Fin 13 → ℕ) : lineTotal m 10 = m 2+m 3+m 8+m 9 := by
  rw [lineTotal,show line 10 = {2,3,8,9} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal11 (m : Fin 13 → ℕ) : lineTotal m 11 = m 4+m 7+m 8+m 11 := by
  rw [lineTotal,show line 11 = {4,7,8,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal12 (m : Fin 13 → ℕ) : lineTotal m 12 = m 5+m 6+m 8+m 12 := by
  rw [lineTotal,show line 12 = {5,6,8,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-
The columns of the shortened code define a multiset in PG(2,3).
Three independent doubled points have been chosen as coordinate points.
After these six copies, the ten multiplicities below sum to eleven.
A word of weight 13 gives a line of total multiplicity four.
-/
def setupPlane (a b c d e f g h i j : ℕ) : Prop :=
  a + b + c + d + e + f + g + h + i + j = 11 ∧
  2+2+b+c ≤ 6 ∧
  2+2+d+e ≤ 6 ∧
  2+2+f+h ≤ 6 ∧
  a+c+e+h ≤ 6 ∧
  2+c+g+i ≤ 6 ∧
  2+a+b+j ≤ 6 ∧
  2+e+g+j ≤ 6 ∧
  2+a+d+i ≤ 6 ∧
  2+h+i+j ≤ 6 ∧
  b+d+g+h ≤ 6 ∧
  2+a+f+g ≤ 6 ∧
  b+e+f+i ≤ 6 ∧
  c+d+f+j ≤ 6

def shape13 (a b c d e f g h i j : ℕ) : Prop :=
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 1 ∧ j = 2) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 2 ∧ j = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 2 ∧ h = 1 ∧ i = 1 ∧ j = 1) ∨
    (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 1 ∧ j = 1)

variable {a b c d e f g h i j : ℕ}

theorem forceShape (hs : a+b+c+d+e+f+g+h+i+j = 11)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hf : f ≤ 1) (hh : h ≤ 1) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : a+g+i+j = 5) : shape13 a b c d e f g h i j := by
  have h2 : j = 2 ∨ i = 2 ∨ g = 2 ∨ a = 2 := by omega
  unfold shape13
  rcases h2 with h2|h2|h2|h2
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega


theorem lineSingle {u : ℕ} (h : 3*u ≤ 5) : u ≤ 1 := by omega

theorem lineOnes {a b c d : ℕ} (he : a + b + c + d = 4)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega

theorem lineTri {a b c : ℕ} (hl : 4 ≤ a+b+c)
    (hab : a+b ≤ 3) (hac : a+c ≤ 3) (hbc : b+c ≤ 3) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a+b+c = 4 := by omega

theorem shapeLine3 (hp : setupPlane a b c d e f g h i j) (h4 : a+c+e+h = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low3 : a ≤ 1 := by
    have hh0 : 3*a ≤ 5 := by linarith only [hs,h4,w5,w7,w10]
    exact lineSingle hh0
  have low5 : c ≤ 1 := by
    have hh0 : 3*c ≤ 5 := by linarith only [hs,h4,w0,w4,w12]
    exact lineSingle hh0
  have low7 : e ≤ 1 := by
    have hh0 : 3*e ≤ 5 := by linarith only [hs,h4,w1,w6,w11]
    exact lineSingle hh0
  have low10 : h ≤ 1 := by
    have hh0 : 3*h ≤ 5 := by linarith only [hs,h4,w2,w8,w9]
    exact lineSingle hh0
  obtain ⟨one3,one5,one7,one10⟩ := lineOnes h4 low3 low5 low7 low10
  have ub4 : b ≤ 1 := by linarith only [w0,one5]
  have ub6 : d ≤ 1 := by linarith only [w1,one7]
  have ub8 : f ≤ 1 := by linarith only [w2,one10]
  have hlo : 4 ≤ g+i+j := by
    linarith only [hs,one3,ub4,low5,ub6,low7,ub8,low10]
  obtain ⟨pos9,pos11,pos12,heq⟩ := lineTri hlo
    (by linarith only [w4,one5])
    (by linarith only [w6,one7])
    (by linarith only [w8,one10])
  exact forceShape hs ub4 low5 ub6 low7 ub8 low10 one3.ge pos9 pos11 pos12
    (by linarith only [heq,one3])

theorem shapeLine9 (hp : setupPlane a b c d e f g h i j) (h4 : b+d+g+h = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low4 : b ≤ 1 := by
    have hh0 : 3*b ≤ 5 := by linarith only [hs,h4,w0,w5,w11]
    exact lineSingle hh0
  have low6 : d ≤ 1 := by
    have hh0 : 3*d ≤ 5 := by linarith only [hs,h4,w1,w7,w12]
    exact lineSingle hh0
  have low9 : g ≤ 1 := by
    have hh0 : 3*g ≤ 5 := by linarith only [hs,h4,w4,w6,w10]
    exact lineSingle hh0
  have low10 : h ≤ 1 := by
    have hh0 : 3*h ≤ 5 := by linarith only [hs,h4,w2,w3,w8]
    exact lineSingle hh0
  obtain ⟨one4,one6,one9,one10⟩ := lineOnes h4 low4 low6 low9 low10
  have ub5 : c ≤ 1 := by linarith only [w0,one4]
  have ub7 : e ≤ 1 := by linarith only [w1,one6]
  have ub8 : f ≤ 1 := by linarith only [w2,one10]
  have hlo : 4 ≤ a+i+j := by
    linarith only [hs,one9,low4,ub5,low6,ub7,ub8,low10]
  obtain ⟨pos3,pos11,pos12,heq⟩ := lineTri hlo
    (by linarith only [w7,one6])
    (by linarith only [w5,one4])
    (by linarith only [w8,one10])
  exact forceShape hs low4 ub5 low6 ub7 ub8 low10 pos3 one9.ge pos11 pos12
    (by linarith only [heq,one9])

theorem shapeLine11 (hp : setupPlane a b c d e f g h i j) (h4 : b+e+f+i = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low4 : b ≤ 1 := by
    have hh0 : 3*b ≤ 5 := by linarith only [hs,h4,w0,w5,w9]
    exact lineSingle hh0
  have low7 : e ≤ 1 := by
    have hh0 : 3*e ≤ 5 := by linarith only [hs,h4,w1,w3,w6]
    exact lineSingle hh0
  have low8 : f ≤ 1 := by
    have hh0 : 3*f ≤ 5 := by linarith only [hs,h4,w2,w10,w12]
    exact lineSingle hh0
  have low11 : i ≤ 1 := by
    have hh0 : 3*i ≤ 5 := by linarith only [hs,h4,w4,w7,w8]
    exact lineSingle hh0
  obtain ⟨one4,one7,one8,one11⟩ := lineOnes h4 low4 low7 low8 low11
  have ub5 : c ≤ 1 := by linarith only [w0,one4]
  have ub6 : d ≤ 1 := by linarith only [w1,one7]
  have ub10 : h ≤ 1 := by linarith only [w2,one8]
  have hlo : 4 ≤ a+g+j := by
    linarith only [hs,one11,low4,ub5,ub6,low7,low8,ub10]
  obtain ⟨pos3,pos9,pos12,heq⟩ := lineTri hlo
    (by linarith only [w10,one8])
    (by linarith only [w5,one4])
    (by linarith only [w6,one7])
  exact forceShape hs low4 ub5 ub6 low7 low8 ub10 pos3 pos9 one11.ge pos12
    (by linarith only [heq,one11])

theorem shapeLine12 (hp : setupPlane a b c d e f g h i j) (h4 : c+d+f+j = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low5 : c ≤ 1 := by
    have hh0 : 3*c ≤ 5 := by linarith only [hs,h4,w0,w3,w4]
    exact lineSingle hh0
  have low6 : d ≤ 1 := by
    have hh0 : 3*d ≤ 5 := by linarith only [hs,h4,w1,w7,w9]
    exact lineSingle hh0
  have low8 : f ≤ 1 := by
    have hh0 : 3*f ≤ 5 := by linarith only [hs,h4,w2,w10,w11]
    exact lineSingle hh0
  have low12 : j ≤ 1 := by
    have hh0 : 3*j ≤ 5 := by linarith only [hs,h4,w5,w6,w8]
    exact lineSingle hh0
  obtain ⟨one5,one6,one8,one12⟩ := lineOnes h4 low5 low6 low8 low12
  have ub4 : b ≤ 1 := by linarith only [w0,one5]
  have ub7 : e ≤ 1 := by linarith only [w1,one6]
  have ub10 : h ≤ 1 := by linarith only [w2,one8]
  have hlo : 4 ≤ a+g+i := by
    linarith only [hs,one12,ub4,low5,low6,ub7,low8,ub10]
  obtain ⟨pos3,pos9,pos11,heq⟩ := lineTri hlo
    (by linarith only [w10,one8])
    (by linarith only [w7,one6])
    (by linarith only [w4,one5])
  exact forceShape hs ub4 low5 low6 ub7 low8 ub10 pos3 pos9 pos11 one12.ge
    (by linarith only [heq,one12])

theorem shapeFromLines (hp : setupPlane a b c d e f g h i j)
    (hx : 2+2+b+c = 4 ∨
      2+2+d+e = 4 ∨
      2+2+f+h = 4 ∨
      a+c+e+h = 4 ∨
      2+c+g+i = 4 ∨
      2+a+b+j = 4 ∨
      2+e+g+j = 4 ∨
      2+a+d+i = 4 ∨
      2+h+i+j = 4 ∨
      b+d+g+h = 4 ∨
      2+a+f+g = 4 ∨
      b+e+f+i = 4 ∨
      c+d+f+j = 4) :
    shape13 a b c d e f g h i j := by
  have aux := hp
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := aux
  rcases hx with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx
  · exfalso; linarith only [hs,hx,w2,w6,w7]
  · exfalso; linarith only [hs,hx,w2,w4,w5]
  · exfalso; linarith only [hs,hx,w1,w4,w5]
  · exact shapeLine3 hp hx
  · exfalso; linarith only [hs,hx,w1,w2,w5]
  · exfalso; linarith only [hs,hx,w1,w2,w4]
  · exfalso; linarith only [hs,hx,w0,w2,w7]
  · exfalso; linarith only [hs,hx,w0,w2,w6]
  · exfalso; linarith only [hs,hx,w0,w1,w10]
  · exact shapeLine9 hp hx
  · exfalso; linarith only [hs,hx,w0,w1,w8]
  · exact shapeLine11 hp hx
  · exact shapeLine12 hp hx

theorem plane13 (m : Fin 13 → ℕ) (h0 : m 0 = 2) (h1 : m 1 = 2) (h2 : m 2 = 2)
    (hs : ∑ i, m i = 17) (hl : ∀ i, lineTotal m i ≤ 6) (hx : ∃ i, lineTotal m i = 4) :
    shape13 (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) (m 10) (m 11) (m 12) := by
  have ht : m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 = 11 := by
    rw [show (univ : Finset (Fin 13)) = {0,1,2,3,4,5,6,7,8,9,10,11,12} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_singleton,h0,h1,h2] at hs
    omega
  apply shapeFromLines
  · refine ⟨ht, ?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simpa only [lineTotal0,h0,h1,h2] using hl 0
    · simpa only [lineTotal1,h0,h1,h2] using hl 1
    · simpa only [lineTotal2,h0,h1,h2] using hl 2
    · simpa only [lineTotal3,h0,h1,h2] using hl 3
    · simpa only [lineTotal4,h0,h1,h2] using hl 4
    · simpa only [lineTotal5,h0,h1,h2] using hl 5
    · simpa only [lineTotal6,h0,h1,h2] using hl 6
    · simpa only [lineTotal7,h0,h1,h2] using hl 7
    · simpa only [lineTotal8,h0,h1,h2] using hl 8
    · simpa only [lineTotal9,h0,h1,h2] using hl 9
    · simpa only [lineTotal10,h0,h1,h2] using hl 10
    · simpa only [lineTotal11,h0,h1,h2] using hl 11
    · simpa only [lineTotal12,h0,h1,h2] using hl 12
  · obtain ⟨i,hi⟩ := hx
    fin_cases i
    · change lineTotal m 0 = 4 at hi
      rw [lineTotal0] at hi
      left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 1 = 4 at hi
      rw [lineTotal1] at hi
      right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 2 = 4 at hi
      rw [lineTotal2] at hi
      right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 3 = 4 at hi
      rw [lineTotal3] at hi
      right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 4 = 4 at hi
      rw [lineTotal4] at hi
      right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 5 = 4 at hi
      rw [lineTotal5] at hi
      right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 6 = 4 at hi
      rw [lineTotal6] at hi
      right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 7 = 4 at hi
      rw [lineTotal7] at hi
      right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 8 = 4 at hi
      rw [lineTotal8] at hi
      right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 9 = 4 at hi
      rw [lineTotal9] at hi
      right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 10 = 4 at hi
      rw [lineTotal10] at hi
      right; right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 11 = 4 at hi
      rw [lineTotal11] at hi
      right; right; right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 12 = 4 at hi
      rw [lineTotal12] at hi
      right; right; right; right; right; right; right; right; right; right; right; right; simpa only [h0,h1,h2] using hi

/-
Change basis so the doubled points are represented by the four sign
vectors with coordinate product one. The single positions are the three
axes and the six differences of these four vectors, up to sign.
-/
def seed13 : Fin 17 → Fin 13 := ![0,1,2,4,6,8,10,7,5,3,3,12,12,11,11,9,9]
def arc : Fin 17 → Word 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,2,2],![2,0,2],![2,2,0],![2,1,0],![2,0,1],![0,2,1],![1,1,1],![1,1,1],![1,2,2],![1,2,2],![2,1,2],![2,1,2],![2,2,1],![2,2,1]]
theorem arc_sign : ∀ i, arc i = pt (seed13 i) ∨ arc i = -pt (seed13 i) := by decide +kernel
def counts13 : Fin 13 → ℕ := ![1,1,1,2,1,1,1,1,1,2,1,2,2]
theorem counts13_ok : ∀ i, counts13 i = multiplicity seed13 i := by decide +kernel

structure Route where
  mat : Fin 3 → Word 3
  perm : Fin 13 → Fin 13
  inv : Fin 13 → Fin 13

def push13 (B : Fin 3 → Word 3) (v : Word 3) : Word 3 :=
  fun i => v 0 * B 0 i + v 1 * B 1 i + v 2 * B 2 i

def Checked (m : Fin 13 → ℕ) (r : Route) : Prop :=
  (∀ i, r.perm (r.inv i) = i) ∧ ∀ i, m i = counts13 (r.perm i) ∧
    (push13 r.mat (pt i) = pt (r.perm i) ∨ push13 r.mat (pt i) = -pt (r.perm i))

instance (m : Fin 13 → ℕ) (r : Route) : Decidable (Checked m r) := by
  unfold Checked
  infer_instance

def route0 : Route := ⟨![![1,1,1],![2,1,1],![1,2,1]],![3,12,11,8,2,10,6,1,4,7,0,5,9],![10,7,4,0,8,11,6,9,3,12,5,2,1]⟩
theorem route_ok0 : Checked ![2,2,2,1,1,1,1,1,1,1,1,1,2] route0 := by decide +kernel

def route1 : Route := ⟨![![1,1,1],![2,1,1],![2,1,2]],![3,12,11,7,10,2,1,6,4,8,0,9,5],![10,6,5,0,8,12,7,3,9,11,4,2,1]⟩
theorem route_ok1 : Checked ![2,2,2,1,1,1,1,1,1,1,1,2,1] route1 := by decide +kernel

def route2 : Route := ⟨![![1,1,1],![1,2,2],![1,2,1]],![3,12,11,5,10,2,6,1,0,9,4,8,7],![8,7,5,0,10,3,6,12,11,9,4,2,1]⟩
theorem route_ok2 : Checked ![2,2,2,1,1,1,1,1,1,2,1,1,1] route2 := by decide +kernel

def route3 : Route := ⟨![![1,1,1],![1,2,2],![2,1,2]],![3,12,11,9,2,10,1,6,0,5,4,7,8],![8,6,4,0,10,9,7,11,12,3,5,2,1]⟩
theorem route_ok3 : Checked ![2,2,2,2,1,1,1,1,1,1,1,1,1] route3 := by decide +kernel

theorem checked_of_plane (m : Fin 13 → ℕ) (h0 : m 0 = 2) (h1 : m 1 = 2) (h2 : m 2 = 2)
    (hp : shape13 (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) (m 10) (m 11) (m 12)) : ∃ r, Checked m r := by
  have hm : m = ![2,2,2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,m 10,m 11,m 12] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    all_goals rfl
  rw [hm]
  unfold shape13 at hp
  rcases hp with h|h|h|h
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok0⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok1⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok2⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok3⟩
end Ternary23

namespace Ternary23
open Finset

theorem exists_extension13 (C : Submodule F (Word 23)) (hd : Module.finrank F C = 8)
    (hw : Min11 C) (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ D : Submodule F (Word 17), Base D ∧ (∃ d ∈ D, hammingNorm d = 13) ∧
      ∃ T : H →ₗ[F] Word 17, Good D T := by
  obtain ⟨y,hy,horth,hdis⟩ := residual_six hd hw c hc hwc
  obtain ⟨e,hl,hr⟩ := exists_rearrange y hy
  have hH (x : C) : front e y x.val ∈ H := by
    change (∑ i, x.val (e (Sum.inl i)) * y (e (Sum.inl i))) = 0
    have he := horth x.val x.property
    rw [form, split_sum e] at he
    simpa [hr] using he
  let p : C →ₗ[F] H := ((front e y).comp C.subtype).codRestrict H hH
  let r : C →ₗ[F] Word 17 := (back e).comp C.subtype
  have cut (x : C) : hammingNorm x.val = hammingNorm (p x).val + hammingNorm (r x) :=
    split_norm e y hl x.val
  let K := LinearMap.ker p
  let f : K →ₗ[F] Word 17 := r.comp K.subtype
  let D := LinearMap.range f
  have keep (x : K) : hammingNorm x.val.val = hammingNorm (f x) := by
    have hx : p x.val = 0 := LinearMap.mem_ker.mp x.property
    rw [cut, hx]
    change hammingNorm (0 : Word 6) + _ = _
    rw [hammingNorm_zero, zero_add]
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hz := keep x
    rw [hx, hammingNorm_zero, hammingNorm_eq_zero] at hz
    exact Subtype.ext (Subtype.ext hz)
  have dmin : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x := by
    rintro x ⟨z,rfl⟩ hz
    rw [← keep]
    apply hw _ z.val.property
    intro h
    exact hz ((congrArg f (show z = 0 from Subtype.ext (Subtype.ext h))).trans (map_zero f))
  have hkd : Module.finrank F D = Module.finrank F K := LinearMap.finrank_range_of_inj inj
  have hd3 := dim_seventeen D dmin
  have hr5 := (LinearMap.range p).finrank_le
  have hpk := p.finrank_range_add_finrank_ker
  change Module.finrank F (LinearMap.range p) + Module.finrank F K = _ at hpk
  rw [dimH] at hr5
  have hp : LinearMap.range p = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [dimH]
    omega
  obtain ⟨g,hg⟩ := p.exists_rightInverse_of_surjective hp
  have hpg (h : H) : p (g h) = h := DFunLike.congr_fun hg h
  have h13 : ∃ d ∈ D, hammingNorm d = 13 := by
    let v : C := ⟨c,hc⟩
    have hv : v ∈ K := by
      apply Subtype.ext
      funext i
      change c (e (Sum.inl i)) * y (e (Sum.inl i)) = 0
      rw [hdis _ (hl i), zero_mul]
    let z : K := ⟨v,hv⟩
    exact ⟨f z,⟨z,rfl⟩,(keep z).symm.trans hwc⟩
  refine ⟨D, ⟨by omega, dmin⟩,h13,r.comp g, ?_⟩
  rintro h hn _ ⟨z,rfl⟩
  have pz : p z.val = 0 := LinearMap.mem_ker.mp z.property
  have he : p (g h + z.val) = h := by rw [map_add, hpg, pz, add_zero]
  have hnz : (g h + z.val).val ≠ 0 := by
    intro e0
    have h0 : g h + z.val = 0 := Subtype.ext e0
    rw [h0,map_zero] at he
    exact hn he.symm
  have h0 := hw _ (g h + z.val).property hnz
  rw [cut, he, map_add] at h0
  exact h0


theorem layout_four {D : Submodule F (Word 17)} {g : Fin 17 → Fin 13}
    (hg : layout D g) (hh : ∃ d ∈ D, hammingNorm d = 13) :
    ∃ i, lineTotal (multiplicity g) i = 4 := by
  obtain ⟨A,s,hs,he⟩ := hg
  obtain ⟨d,hd,hw⟩ := hh
  let x : D := ⟨d,hd⟩
  have hn : A x ≠ 0 := by
    intro h
    have hm : x = 0 := A.injective (h.trans (map_zero A).symm)
    have hc : d = 0 := congrArg Subtype.val hm
    rw [hc,hammingNorm_zero] at hw
    omega
  obtain ⟨i,hi⟩ := pt_all _ hn
  have hmem (j : Fin 17) : g j ∈ line i ↔ d j = 0 := by
    change _ ↔ x.val j = 0
    rw [line_mem, he x j,mul_eq_zero,or_iff_right (hs j)]
    rcases hi with h|h
    · rw [h]; simp [form,mul_comm]
    · rw [h]; simp [form,mul_comm,Finset.sum_neg_distrib]
  refine ⟨i,?_⟩
  unfold lineTotal multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun j => d j = 0)
  rw [Finset.card_univ,Fintype.card_fin] at h
  have hh : (univ.filter fun j => d j = 0).card + hammingNorm d = 17 := h
  rw [hw] at hh
  exact Nat.add_right_cancel (show (univ.filter fun j => d j = 0).card + 13 = 4+13 from hh)

def sys : Word 3 →ₗ[F] Word 17 where
  toFun x i := form (arc i) x
  map_add' x y := by
    funext i
    simp [form, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext i
    simp [form, Finset.mul_sum, mul_left_comm a]

def takeThree : Word 17 →ₗ[F] Word 3 where
  toFun v j := v ⟨j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem arc_first : ∀ i : Fin 3, arc ⟨i.val, by omega⟩ = Pi.single i 1 := by decide +kernel

theorem systematic (x : Word 3) : takeThree (sys x) = x := by
  funext i
  change form (arc ⟨i.val,by omega⟩) x = x i
  rw [arc_first,form]
  simp [Pi.single_apply]

theorem push_form (B : Fin 3 → Word 3) (u x : Word 3) :
    form u (fun j => form (B j) x) = form (push13 B u) x := by
  have hp : push13 B u = fun i => ∑ j, u j * B j i := by
    funext i
    rw [Fin.sum_univ_three]
    rfl
  rw [hp]
  simp only [form, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem permutation_of_check (g : Fin 17 → Fin 13) (r : Route)
    (hc : Checked (multiplicity g) r) :
    ∃ e : Equiv.Perm (Fin 17), ∀ i, r.perm (g (e i)) = seed13 i := by
  unfold Checked at hc
  have sur : Function.Surjective r.perm := fun i => ⟨r.inv i,hc.1 i⟩
  have inj : Function.Injective r.perm := (Finite.injective_iff_surjective).mpr sur
  let f : Fin 17 → Fin 13 := r.perm ∘ g
  have eq (p : Fin 13) : multiplicity (seed13) p = multiplicity f p := by
    obtain ⟨j,rfl⟩ := sur p
    rw [← counts13_ok, ← (hc.2 j).1]
    simp only [multiplicity, f, Function.comp_apply, inj.eq_iff]
  have ce (p : Fin 13) : Fintype.card {i // seed13 i = p} = Fintype.card {i // f i = p} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact eq p
  let a (p : Fin 13) := Fintype.equivOfCardEq (ce p)
  exact ⟨Equiv.ofFiberEquiv a, Equiv.ofFiberEquiv_map a⟩

def monomial (e : Equiv.Perm (Fin 17)) (s : Word 17) : Word 17 →ₗ[F] Word 17 where
  toFun x i := s i * x (e i)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem norm_monomial (e : Equiv.Perm (Fin 17)) (s : Word 17) (hs : ∀ i, s i ≠ 0)
    (x : Word 17) : hammingNorm (monomial e s x) = hammingNorm x := by
  rw [norm_sum,norm_sum]
  simp only [monomial, LinearMap.coe_mk, AddHom.coe_mk, mul_eq_zero, hs, false_or]
  exact Equiv.sum_comp e (fun i => if x i = 0 then (0 : ℕ) else 1)

theorem canonical13 {D : Submodule F (Word 17)} (hD : Base D)
    (h13 : ∃ d ∈ D, hammingNorm d = 13) :
    ∃ (e : Equiv.Perm (Fin 17)) (s : Word 17), (∀ i, s i ≠ 0) ∧
      ∀ x : Word 3, ∃ d ∈ D, monomial e s d = sys x := by
  obtain ⟨g,hg,h2⟩ := layout_exists hD
  have hl := layout_lines hD hg
  have hu := mult_le_two g hl
  have h0 (i : Fin 3) : multiplicity g ⟨i.val,by omega⟩ = 2 := (hu _).antisymm (h2 i)
  have ht := plane13 (multiplicity g) (h0 0) (h0 1) (h0 2) (mass g) hl (layout_four hg h13)
  obtain ⟨r,hr⟩ := checked_of_plane (multiplicity g) (h0 0) (h0 1) (h0 2) ht
  obtain ⟨e,he⟩ := permutation_of_check g r hr
  unfold Checked at hr
  obtain ⟨A,w,hw,hA⟩ := hg
  have signs' (i : Fin 17) : ∃ c : F, c ≠ 0 ∧
      push13 r.mat (pt (g (e i))) = c • arc i := by
    have hs := (hr.2 (g (e i))).2
    rw [he] at hs
    have hv : push13 r.mat (pt (g (e i))) = arc i ∨
        push13 r.mat (pt (g (e i))) = -arc i := by
      rcases arc_sign i with h|h
      · rwa [h]
      · rw [h,neg_neg]
        exact hs.symm
    rcases hv with h|h
    · exact ⟨1,one_ne_zero,by rw [h,one_smul]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [h,neg_smul,one_smul]⟩
  choose c hc hm using signs'
  let s : Word 17 := fun i => (w (e i)*c i)⁻¹
  refine ⟨e,s,fun i => inv_ne_zero (mul_ne_zero (hw _) (hc _)),?_⟩
  intro x
  let y : Word 3 := fun j => form (r.mat j) x
  let z := A.symm y
  refine ⟨z.val,z.property,?_⟩
  funext i
  change s i * z.val (e i) = form (arc i) x
  rw [hA, show A z = y from A.apply_symm_apply y]
  unfold y
  rw [push_form,hm]
  have hmul (p : Word 3) : form (c i • p) x = c i * form p x := by
    simp [form,Finset.mul_sum,mul_assoc]
  rw [hmul,← mul_assoc (w (e i)),inv_mul_cancel_left₀ (mul_ne_zero (hw _) (hc _))]

def normalized (U : H →ₗ[F] Word 17) : Prop :=
  (∀ h, takeThree (U h) = 0) ∧
  ∀ h : H, h ≠ 0 → ∀ x : Word 3, 11 ≤ hammingNorm h.val + hammingNorm (U h + sys x)

theorem norm13map {C : Submodule F (Word 23)} (hd : Module.finrank F C = 8)
    (hw : Min11 C) (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ U : H →ₗ[F] Word 17, normalized U := by
  obtain ⟨D,hD,h13,T,hT⟩ := exists_extension13 C hd hw c hc hwc
  obtain ⟨e,s,hs,hg⟩ := canonical13 hD h13
  let W' := (monomial e s).comp T
  let U := W' - sys.comp (takeThree.comp W')
  refine ⟨U,?_,?_⟩
  · intro u
    change takeThree (W' u - sys (takeThree (W' u))) = 0
    rw [map_sub, systematic, sub_self]
  · intro u hu x
    obtain ⟨d,hd',hv⟩ := hg (x - takeThree (W' u))
    have bound := hT u hu d hd'
    rw [← norm_monomial e s hs, map_add, hv, map_sub] at bound
    change 11 ≤ hammingNorm u.val + hammingNorm (W' u - sys (takeThree (W' u)) + sys x)
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact bound

end Ternary23

namespace Ternary23.Grid
open Finset

theorem nMatch_sum (x : V) (a : ℕ) : nMatch x a = ∑ j : Fin 14, hit x a j.val := by
  rw [show (univ : Finset (Fin 14)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13} by decide +kernel,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [nMatch,add_assoc]
  rfl

def msg (a : ℕ) : Word 3 := fun i => (base a 0 + base a (i.val+1) : ℕ)

theorem msg_cost : ∀ a : Fin 27, hammingNorm (msg a.val) = cost a.val := by
  decide +kernel

theorem msg_tail : ∀ a : Fin 27, ∀ j : Fin 14,
    sys (msg a.val) (Fin.natAdd 3 j) = -(ev a.val j.val : F) := by
  decide +kernel

def Reads (w : Word 17) (x : V) := ∀ j : Fin 14, w (Fin.natAdd 3 j) = coord x j.val

theorem Reads.add {w u : Word 17} {x y : V} (h : Reads w x) (k : Reads u y) :
    Reads (w+u) (x+y) := by
  intro j
  rw [Pi.add_apply,h j,k j,coord_add]

theorem Reads.sub {w u : Word 17} {x y : V} (h : Reads w x) (k : Reads u y) :
    Reads (w-u) (x-y) := by
  intro j
  rw [Pi.sub_apply,h j,k j,coord_sub]

theorem reads_exists (w : Word 17) : ∃ x : V, Reads w x := by
  let u : Word 10 := ![w 3,w 4,w 5,w 6,w 7,w 8,-(w 9+w 10),-(w 11+w 12),
    -(w 13+w 14),-(w 15+w 16)]
  let d : Word 4 := ![w 10-w 9,w 12-w 11,w 14-w 13,w 16-w 15]
  have h1 : ∀ a b : F, a = -(a+b) + ((1 : ℕ):F)*(b-a) := by decide
  have h2 : ∀ a b : F, b = -(a+b) + ((2 : ℕ):F)*(b-a) := by decide
  refine ⟨(u,d),fun j => ?_⟩
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h1 (w 9) (w 10)
  · exact h2 (w 9) (w 10)
  · exact h1 (w 11) (w 12)
  · exact h2 (w 11) (w 12)
  · exact h1 (w 13) (w 14)
  · exact h2 (w 13) (w 14)
  · exact h1 (w 15) (w 16)
  · exact h2 (w 15) (w 16)

theorem hit_nz {w : Word 17} {x : V} (h : Reads w x) (a : Fin 27) (j : Fin 14) :
    nz ((w + sys (msg a.val)) (Fin.natAdd 3 j)) + hit x a.val j.val = 1 := by
  rw [Pi.add_apply,h j,msg_tail,← sub_eq_add_neg,nz,hit]
  have he : coord x j.val = (ev a.val j.val : F) ↔ (coord x j.val).val = ev a.val j.val := by
    rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt (ev_lt _ _)]
  simp only [sub_eq_zero,he]
  split <;> rfl

theorem reads_weight {w : Word 17} {x : V} (h : Reads w x) (hw : takeThree w = 0)
    (a : Fin 27) :
    hammingNorm (w + sys (msg a.val)) + nMatch x a.val = cost a.val + 14 := by
  have ht : takeThree (w + sys (msg a.val)) = msg a.val := by
    rw [map_add,hw,zero_add,systematic]
  let z := w + sys (msg a.val)
  have he : hammingNorm z = hammingNorm (takeThree z) + ∑ j : Fin 14, nz (z (Fin.natAdd 3 j)) := by
    rw [norm_sum, Fin.sum_univ_add (a := 3) (b := 14), norm_sum]
    rfl
  rw [he,ht,msg_cost,add_assoc,nMatch_sum,← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin 14, nz (z (Fin.natAdd 3 j)) + hit x a.val j.val = 1 := hit_nz h a
  simp [h1]

theorem fits_reads {U : H →ₗ[F] Word 17} (hu : normalized U)
    {t : H} {x : V} (hr : Reads (U t) x) {k : ℕ} (ht : hammingNorm t.val + 4 = k)
    (hk : 4 < k) : Fits k x := by
  intro a ha
  have hn : t ≠ 0 := by
    rintro rfl
    change hammingNorm (0 : Word 6) + _ = _ at ht
    rw [hammingNorm_zero] at ht
    omega
  have h := hu.2 t hn (msg a)
  have hm : hammingNorm (U t + sys (msg a)) + nMatch x a = cost a + 14 :=
    reads_weight hr (hu.1 _) ⟨a,ha⟩
  omega

def point (i : Fin 6) : H := ⟨Pi.single i 1 - Pi.single 0 1, by
  change total _ = 0
  rw [map_sub]
  simp [total,Pi.single_apply]⟩

theorem pair_norm : ∀ i j : Fin 6, i ≠ j →
    hammingNorm (point i - point j).val = 2 := by decide +kernel

theorem triple_norm : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    hammingNorm (point i + point j + point k).val = 3 := by decide +kernel

theorem six_from_map {U : H →ₗ[F] Word 17} (hu : normalized U) :
    ∃ p : Fin 6 → V, (∀ i j, i ≠ j → Fits 6 (p i - p j)) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Fits 7 (p i+p j+p k) := by
  choose p hp using fun i => reads_exists (U (point i))
  refine ⟨p,fun i j hn => ?_,fun i j k hij hik hjk => ?_⟩
  · exact fits_reads hu (t := point i - point j) (by rw [map_sub]; exact (hp i).sub (hp j))
      (by rw [pair_norm i j hn]) (by decide)
  · exact fits_reads hu (t := point i + point j + point k)
      (by rw [map_add,map_add]; exact ((hp i).add (hp j)).add (hp k))
      (by rw [triple_norm i j k hij hik hjk]) (by decide)

theorem translated (x y z : V) : (x-z)+(y-z) = x+y+z := by
  have h : z+z = -z := by
    rw [← two_smul F z,show (2 : F) = -1 by decide,neg_one_smul]
  rw [show x-z+(y-z) = x+y-(z+z) by abel,h,sub_neg_eq_add]

theorem four_left (i j : Fin 6) (hij : i ≠ j) :
    ∃ f : Fin 4 → Fin 6, Function.Injective f ∧ ∀ k, f k ≠ i ∧ f k ≠ j := by
  let s := ({i,j} : Finset (Fin 6))ᶜ
  have hs : Fintype.card s = 4 := by
    rw [Fintype.card_coe,show s = ({i,j} : Finset (Fin 6))ᶜ from rfl,Finset.card_compl,Finset.card_pair hij,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun k => (e k).val,fun k l he => e.injective (Subtype.ext he),fun k => ?_⟩
  simpa [s] using (e k).property

theorem has_star {U : H →ₗ[F] Word 17} (hu : normalized U) : ∃ x, Star x := by
  obtain ⟨p,h2,h3⟩ := six_from_map hu
  let s := univ.filter fun a : Fin 6 × Fin 6 => a.1 ≠ a.2
  have hs : s.Nonempty := ⟨(0,1),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := s.exists_max_image (fun a => score (p a.1-p a.2)) hs
  have hn : i ≠ j := (mem_filter.mp hij).2
  have hm (l m : Fin 6) (hlm : l ≠ m) : score (p l-p m) ≤ score (p i-p j) :=
    hmax (l,m) (mem_filter.mpr ⟨mem_univ _,hlm⟩)
  obtain ⟨f,hf,hk⟩ := four_left i j hn
  refine ⟨p i-p j,h2 i j hn,fun k => p (f k)-p j,?_,?_⟩
  · intro k
    have ⟨ha,hb⟩ := hk k
    unfold Candidate
    rw [sub_sub_sub_cancel_right,translated]
    exact ⟨h2 _ _ hb,h2 _ _ ha,h3 _ _ _ ha hb hn,hm _ _ hb,hm _ _ ha⟩
  · intro k l hkl
    have hne := hf.ne hkl
    unfold Link
    rw [sub_sub_sub_cancel_right,translated]
    exact ⟨h2 _ _ hne,h3 _ _ _ hne (hk k).2 (hk l).2⟩

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

structure Safe (f : V → V) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  sub : ∀ x y, f (x-y) = f x - f y
  rank : ∀ x, score (f x) = score x
  fit : ∀ x k, Fits k x → Fits k (f x)

theorem Safe.star {f : V → V} (hf : Safe f) {x : V} (h : Star x) : Star (f x) := by
  obtain ⟨hx,y,hy,hl⟩ := h
  refine ⟨hf.fit _ _ hx,fun i => f (y i),?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d,e⟩ := hy i
    unfold Candidate
    rw [← hf.sub,← hf.add,hf.rank,hf.rank,hf.rank]
    exact ⟨hf.fit _ _ a,hf.fit _ _ b,hf.fit _ _ c,d,e⟩
  · intro i j hij
    have hm := hl i j hij
    unfold Link
    rw [← hf.sub,← hf.add]
    exact ⟨hf.fit _ _ hm.1,hf.fit _ _ hm.2⟩

def flipD (d : Word 4) (x : V) : V :=
  (x.1,fun j => (if d j = 0 then 1 else d j)*x.2 j)

theorem flip_safe (d : Word 4) : Safe (flipD d) := by
  have he (x : V) (j : Fin 4) : x.2 j = 0 ↔ (flipD d x).2 j = 0 := by
    simp only [flipD]
    split <;> simp_all
  constructor
  · intro x y
    exact Prod.ext rfl (funext fun j => mul_add _ _ _)
  · intro x y
    exact Prod.ext rfl (funext fun j => mul_sub _ _ _)
  · intro x
    rw [score,score,norm_sum,norm_sum]
    simp only [← he]
    rfl
  · intro x k h
    exact fits_diffs (he x) h

theorem star_pin {x : V} (h : Star x) : Star (x.1,pin x.2) := by
  have he : flipD x.2 x = (x.1,pin x.2) := by
    refine Prod.ext rfl ?_
    funext j
    exact (show ∀ a : F, (if a = 0 then 1 else a)*a = (nz a : F) by decide) _
  rw [← he]
  exact (flip_safe _).star h

def key (x : V) := 59049 * bits4 x.2 + addr x.1
def Best (x : V) := Star x ∧ ∀ y, Star y → key x ≤ key y

theorem best_ex (h : ∃ x, Star x) : ∃ x, Best x := by
  classical
  have ha : ∃ k : ℕ, ∃ x, Star x ∧ key x = k := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ha
  exact ⟨x,hx,fun y hy => he ▸ Nat.find_min' ha (show ∃ z, Star z ∧ key z = key y from ⟨_,hy,rfl⟩)⟩

theorem best_le {x : V} (h : Best x) {f : V → V} (hf : Safe f) :
    bits4 x.2 ≤ bits4 (f x).2 ∧
    (bits4 x.2 = bits4 (f x).2 → addr x.1 ≤ addr (f x).1) := by
  have hm := h.2 _ (hf.star h.1)
  have hi : addr (f x).1 < 59049 := addr_lt _
  unfold key at hm
  omega

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

/-
Each permutation of the four doubled points and each global sign induces
a signed permutation of the centers. A packed record c describes the
source indices, signs and message permutation. Certified checks the
coordinate identities for every message.
-/
def idx (c i : ℕ) := ((c >>> (5*i)) &&& 15)%10
def mulN (c i : ℕ) := 1 + ((c >>> (5*i+4)) &&& 1)
def mlt (c i : ℕ) : F := mulN c i
def subIdx (c i : ℕ) := (idx c (6+i)-6)%4
def induced (c : ℕ) (i : Fin 4) : Fin 4 := ⟨subIdx c i.val,Nat.mod_lt _ (by decide)⟩

def source (c j : ℕ) :=
  if j < 6 then idx c j % 6 else 6 + 2*subIdx c ((j-6)/2) + j%2

def which (j : ℕ) := if j < 6 then j else 6+(j-6)/2

theorem source_lt (c j : ℕ) : source c j < 14 := by
  unfold source subIdx
  split <;> omega

def perm14 (c : ℕ) (j : Fin 14) : Fin 14 := ⟨source c j.val,source_lt _ _⟩

def remap (c a : ℕ) :=
  let t := fun i => mulN c 6 * base a ((c >>> (50+2*i)) &&& 3) % 3
  t 0 + 3*t 1 + 9*t 2

def Certified (c : ℕ) : Prop :=
  (∀ i : Fin 10, mulN c i.val = 1 ∨ mulN c i.val = 2) ∧
  (∀ i : Fin 6, idx c i.val < 6) ∧
  (∀ i : Fin 4, idx c (6+i.val) = 6+subIdx c i.val) ∧
  (∀ i : Fin 4, ∃ j : Fin 4, induced c j = i) ∧
  (∀ i : Fin 14, ∃ j : Fin 14, perm14 c j = i) ∧
  (∀ a : Fin 27, remap c a.val < 27 ∧ cost (remap c a.val) = cost a.val ∧
    ∀ j : Fin 14, ev a.val j.val = mulN c (which j.val) * ev (remap c a.val) (source c j.val) % 3)

instance (c : ℕ) : Decidable (Certified c) := by
  unfold Certified
  infer_instance

def reindex (c : ℕ) (x : V) : V :=
  (fun i => mlt c i.val * x.1 ⟨idx c i.val,Nat.mod_lt _ (by decide)⟩,
    fun i => mlt c (6+i.val) * x.2 (induced c i))

variable {c : ℕ}

theorem mlt_ne (hc : Certified c) {i : ℕ} (hi : i < 10) : mlt c i ≠ 0 := by
  have hv : mulN c i = 1 ∨ mulN c i = 2 := hc.1 ⟨i,hi⟩
  unfold mlt
  rcases hv with hv|hv <;> rw [hv] <;> decide

theorem reindex_mid (hc : Certified c) (x : V) (i : Fin 4) :
    mid (reindex c x).1 i = mlt c (6+i.val) * mid x.1 (induced c i) := by
  have he : (⟨idx c (6+i.val), Nat.mod_lt _ (by decide)⟩ : Fin 10) =
      ⟨6+(induced c i).val,by omega⟩ := Fin.ext (hc.2.2.1 i)
  change mlt c (6+i.val) * x.1 ⟨idx c (6+i.val),_⟩ = _
  rw [he]
  rfl

theorem reindex_score (hc : Certified c) (x : V) : score (reindex c x) = score x := by
  have hs : Function.Surjective (induced c) := hc.2.2.2.1
  let e := Equiv.ofBijective _ ((Finite.surjective_iff_bijective).mp hs)
  rw [score,score,norm_sum,norm_sum,zcount_at,zcount_at]
  congr 1
  · congr 1
    rw [← Equiv.sum_comp e (fun i => if x.2 i = 0 then (0 : ℕ) else 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if mlt c (6+j.val) * x.2 (induced c j) = 0 then (0 : ℕ) else 1) = _
    simp only [mul_eq_zero,mlt_ne hc (show 6+j.val < 10 by omega),false_or]
    rfl
  · rw [← Equiv.sum_comp e (fun i => (decide (mid x.1 i = 0)).toNat)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [reindex_mid hc,mul_eq_zero,mlt_ne hc (show 6+j.val < 10 by omega),false_or]
    rfl

theorem coord_pair (x : V) {j : ℕ} (h1 : 6 ≤ j) (h2 : j < 14) :
    coord x j = mid x.1 ⟨(j-6)/2,by omega⟩ + ((1+j%2 : ℕ):F) * x.2 ⟨(j-6)/2,by omega⟩ := by
  rw [coord,if_neg (by omega)]
  simp only [lab,if_pos (show 6+(j-6)/2 < 10 by omega),
    if_neg (show ¬10+(j-6)/2 < 10 by omega),Nat.add_sub_cancel_left,atN,
    dif_pos (show 6+(j-6)/2 < 10 by omega),dif_pos (show (j-6)/2 < 4 by omega)]
  rfl

theorem reindex_coord (hc : Certified c) (x : V) (j : Fin 14) :
    coord (reindex c x) j.val = mlt c (which j.val) * coord x (source c j.val) := by
  by_cases hj : j.val < 6
  · have hi : idx c j.val < 6 := hc.2.1 ⟨j.val,hj⟩
    rw [source,if_pos hj,Nat.mod_eq_of_lt hi,which,if_pos hj]
    simp only [coord, if_pos hj,if_pos hi,lab,atN,if_pos (show j.val < 10 by omega),
      if_pos (show idx c j.val < 10 by omega),dif_pos (show j.val < 10 by omega),
      dif_pos (show idx c j.val < 10 by omega)]
    rfl
  · let i : Fin 4 := ⟨(j.val-6)/2,by omega⟩
    have he : source c j.val = 6+2*(induced c i).val+j.val%2 := if_neg hj
    have hl : 6 ≤ source c j.val := by rw [he]; omega
    have hp : source c j.val % 2 = j.val % 2 := by rw [he]; omega
    have hidx : (⟨(source c j.val-6)/2,by have := source_lt c j.val; omega⟩ : Fin 4)
        = induced c i := by apply Fin.ext; simp only [he]; omega
    rw [coord_pair _ (by omega) j.isLt,coord_pair _ hl (source_lt _ _),hp,hidx,
      reindex_mid hc,which,if_neg hj]
    change mlt c (6+i.val) * mid x.1 (induced c i) +
      ((1+j.val%2 : ℕ):F) * (mlt c (6+i.val) * x.2 (induced c i)) =
      mlt c (6+i.val) * _
    ring

theorem reindex_hit (hc : Certified c) (x : V) (a : Fin 27) (j : Fin 14) :
    hit (reindex c x) a.val j.val = hit x (remap c a.val) (perm14 c j).val := by
  have he (z : F) (u v : ℕ) : z.val = ev u v ↔ z = (ev u v : F) := by
    rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt (ev_lt _ _)]
  have hg : (ev a.val j.val : F) =
      mlt c (which j.val) * (ev (remap c a.val) (source c j.val) : F) := by
    rw [(hc.2.2.2.2.2 a).2.2 j, ZMod.natCast_mod,Nat.cast_mul]
    rfl
  have hi : which j.val < 10 := by unfold which; split <;> omega
  simp only [hit,he,reindex_coord hc,hg,mul_right_inj' (mlt_ne hc hi)]
  rfl

theorem reindex_safe (hc : Certified c) : Safe (reindex c) := by
  constructor
  · intro x y
    exact Prod.ext (funext fun _ => mul_add _ _ _) (funext fun _ => mul_add _ _ _)
  · intro x y
    exact Prod.ext (funext fun _ => mul_sub _ _ _) (funext fun _ => mul_sub _ _ _)
  · exact reindex_score hc
  · intro x k h a ha
    have hs : Function.Surjective (perm14 c) := hc.2.2.2.2.1
    let e := Equiv.ofBijective _ ((Finite.surjective_iff_bijective).mp hs)
    have hm := hc.2.2.2.2.2 ⟨a,ha⟩
    have he : nMatch (reindex c x) a = nMatch x (remap c a) := by
      rw [nMatch_sum,nMatch_sum,← Equiv.sum_comp e (fun i => hit x (remap c a) i.val)]
      exact Finset.sum_congr rfl fun j _ => reindex_hit hc x ⟨a,ha⟩ j
    rw [he,← show cost (remap c a) = cost a from hm.2.1]
    exact h _ hm.1

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

def outMask (c j t : ℕ) := mask (idx c j) (mulN c j*t%3)

theorem mulN_flip : ∀ x : F, ∀ u t : Fin 3, u.val ≠ 0 →
    (x.val = u.val * t.val % 3 ↔ ((u.val : F) * x).val = t.val) := by decide +kernel

theorem outMask_bit {c : ℕ} (hc : Certified c) (x : V) (j : Fin 10) {t : ℕ} (ht : t < 3) :
    (outMask c j.val t).testBit (addr x.1) = decide (((reindex c x).1 j).val = t) := by
  have he : 0 < mulN c j.val ∧ mulN c j.val < 3 := by
    rcases hc.1 j with h|h <;> rw [h] <;> decide
  rw [outMask,mask_bit (show idx c j.val < 10 from Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (addr_lt x.1)]
  let k : Fin 10 := ⟨idx c j.val,Nat.mod_lt _ (by decide)⟩
  rw [show digit (addr x.1) (idx c j.val) = (x.1 k).val from digit_addr x.1 k]
  exact decide_eq_decide.mpr (mulN_flip _ ⟨_,he.2⟩ ⟨_,ht⟩ he.1.ne')

def eqMask (c j : ℕ) :=
  (mask j 0 &&& outMask c j 0) ||| (mask j 1 &&& outMask c j 1) |||
    (mask j 2 &&& outMask c j 2)

def ltMask (c j : ℕ) :=
  (mask j 0 &&& (outMask c j 1 ||| outMask c j 2)) ||| (mask j 1 &&& outMask c j 2)

def lexMask (c : ℕ) : ℕ → ℕ
  | 0 => low 59049
  | j+1 => ltMask c j ||| (eqMask c j &&& lexMask c j)

theorem compare_digits : ∀ u v : F,
    ((decide (u.val=0) && decide (v.val=0)) || (decide (u.val=1) && decide (v.val=1)) ||
      (decide (u.val=2) && decide (v.val=2))) = decide (u.val = v.val) ∧
    ((decide (u.val=0) && (decide (v.val=1) || decide (v.val=2))) ||
      (decide (u.val=1) && decide (v.val=2))) = decide (u.val < v.val) := by decide +kernel

theorem compare_at {c : ℕ} (hc : Certified c) (x : V) {j : ℕ} (hj : j < 10) :
    (eqMask c j).testBit (addr x.1) =
      decide (digit (addr x.1) j = digit (addr (reindex c x).1) j) ∧
    (ltMask c j).testBit (addr x.1) =
      decide (digit (addr x.1) j < digit (addr (reindex c x).1) j) := by
  let i := (⟨j,hj⟩ : Fin 10)
  have he (t : ℕ) (ht : t < 3) : (mask j t).testBit (addr x.1) = decide ((x.1 i).val = t) :=
    at_mask i ht
  have hq (t : ℕ) (ht : t < 3) : (outMask c j t).testBit (addr x.1) =
      decide (((reindex c x).1 i).val = t) := outMask_bit hc x i ht
  have hx (u : Word 10) : digit (addr u) j = (u i).val := digit_addr u i
  simp only [eqMask,ltMask,Nat.testBit_or,Nat.testBit_and,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),hq 0 (by decide),hq 1 (by decide),hq 2 (by decide),hx]
  exact compare_digits _ _

theorem lex_bit {c : ℕ} (hc : Certified c) (x : V) {j : ℕ} (hj : j ≤ 10)
    (ha : addr x.1 % 3^j ≤ addr (reindex c x).1 % 3^j) :
    (lexMask c j).testBit (addr x.1) := by
  induction j with
  | zero =>
    rw [lexMask,bit_low,decide_eq_true (show addr x.1 < 59049 from addr_lt _)]
  | succ j ih =>
    have ht := compare_at hc x (show j < 10 by omega)
    rw [lexMask,Nat.testBit_or,Nat.testBit_and,ht.1,ht.2,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
    rw [pow_succ] at ha
    have h := Nat.div_le_div_right (c := 3^j) ha
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h
    rcases h.eq_or_lt with he|hl
    · right
      refine ⟨he,ih (by omega) ?_⟩
      rw [Nat.mod_mul,Nat.mod_mul,he] at ha
      exact Nat.le_of_add_le_add_right ha
    · exact Or.inl hl

def newBits (c m : ℕ) :=
  let t := fun i => m / 2^(subIdx c i) % 2
  t 0 + 2*t 1 + 4*t 2 + 8*t 3

theorem newBits_eq {c : ℕ} (hc : Certified c) (x : V) :
    newBits c (bits4 x.2) = bits4 (reindex c x).2 := by
  have he (i : Fin 4) : bits4 x.2 / 2^(subIdx c i.val) % 2 = nz ((reindex c x).2 i) := by
    have hd := bits4_at x.2 (induced c i)
    change bits4 x.2 / 2^(induced c i).val % 2 =
      nz (mlt c (6+i.val)*x.2 (induced c i))
    rw [hd,pin,show ∀ a : F, ((nz a : ℕ) : F).val = nz a by decide]
    simp only [nz,mul_eq_zero,mlt_ne hc (show 6+i.val < 10 by omega),false_or]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (he 0) (congrArg (2*·) (he 1)))
    (congrArg (4*·) (he 2))) (congrArg (8*·) (he 3))

def reduced (m : ℕ) : List ℕ → ℕ
  | [] => q9 m
  | c :: cs =>
    let k := newBits c m
    if k < m then 0 else if k == m then lexMask c 10 &&& reduced m cs else reduced m cs

theorem reduced_bit {x : V} (h : Best x) (l : List ℕ) (hgood : ∀ c ∈ l, Certified c) :
    (reduced (bits4 x.2) l).testBit (addr x.1) := by
  induction l with
  | nil =>
    rw [reduced,q9_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) h.1.1
  | cons c l ih =>
    have hc := hgood c List.mem_cons_self
    have hl := ih (fun c hc => hgood c (List.mem_cons_of_mem _ hc))
    have hm := best_le h (reindex_safe hc)
    rw [reduced,newBits_eq hc,if_neg (not_lt.mpr hm.1)]
    split
    · rename_i he
      rw [Nat.testBit_and,hl,Bool.and_true]
      apply lex_bit hc _ le_rfl
      rw [Nat.mod_eq_of_lt (addr_lt _),Nat.mod_eq_of_lt (addr_lt _)]
      exact hm.2 (eq_of_beq he).symm
    · exact hl

def listed : List ℕ → ℕ
  | [] => 0
  | x::xs => (1 <<< x) ||| listed xs

theorem listed_mem {x : ℕ} {l : List ℕ} (hx : (listed l).testBit x) : x ∈ l := by
  induction l with
  | nil => simp [listed] at hx
  | cons y l ih =>
    rw [listed,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_iff] at hx
    exact List.mem_cons.mpr (hx.imp Eq.symm ih)

def asBase3 (m : ℕ) := m%2 + 3*(m/2%2) + 9*(m/4%2) + 27*(m/8%2)

theorem pinAddr (d : Word 4) : addr (pin d) = asBase3 (bits4 d) := by
  rw [addr,Fin.sum_univ_four]
  have he (i : Fin 4) : 3^i.val * (pin d i).val = 3^i.val * (bits4 d / 2^i.val % 2) :=
    congrArg _ (bits4_at d i).symm
  rw [he 0,he 1,he 2,he 3]
  simp [asBase3]

end Ternary23.Grid

namespace Ternary23.Grid

/-
The bit set reduced retains all possible least representatives. The
containment in centers is checked for every support mask. Each of the
403 surviving cases has its own kernel check.
-/
def moves : List ℕ :=
  [257030881334626336,257611990963964464,202953601481573440,203534710037169744,
   243519017268643841,244100126896933393,175896853688254529,176477962210296401,
   135397476182656002,135978585777391122,121852592975937570,122433701496930866,
   253653148325941360,254234257955279456,199575868472888464,200156977028484736,
   236762519322530307,237343628950818835,165728571159134339,166309679681143443,
   128640978236542468,129222087831276564,111684310446817380,112265418967777908,
   226630452090246769,227211561719583841,159008288493620401,159589397049183905,
   223251687153342003,223832796781630499,152217738989946035,152798847511955107,
   88073398257274405,88654507851975733,84661614211122789,85242722732082293,
   64465682171975314,65046791801279618,50920798965256882,51501907520819362,
   61086917235070548,61668026863326276,44130249461582516,44711357983590564,
   34030169441751637,34611279036452933,30618385395600021,31199493916559493]

theorem moves_cert : ∀ c ∈ moves, Certified c := by decide +kernel

def centers : ℕ → List ℕ
  | 1 => [9704,9710,10246,10247,10418,30321]
  | 3 => [6577,6578,6631,6749,7107,7116,7198,7206,7793,7874,7881,7883,7921,7929,8001,8003,8122,8123,8173,8176,8180,8571,8572,8742,10786,10787,10795,12518,12985,12986,13008,13009,13033,13067,13089,28125,28126,28179,28183,28184,29584,30154,30210,30211,32350,32352,32379,32419,32446,32452,32472,32474,32476,32479]
  | 7 => [13,17,31,101,104,346,773,827,908,914,917,929,938,941,964,965,967,1066,1072,1073,1075,1091,1098,1100,1145,1146,1148,1200,1394,1415,3067,3253,3496,3500,3505,3508,3509,3529,3532,3534,3536,3562,3775,3776,3779,3802,3982,4007,4010,4033,4034,4035,4036,4042,4047,9841,10174,10580,20383,21080,21089,21112,21113,21322,21325,21349,21798,21807,21816,21817,21832,21841,22780,22786,22840,23107,23108,23109,23110,23119,23137,23145,23163,23165,23350,23380,23404,23405,23407,23827,23836,23845,23871,23872,23882,23892,23985,23986,23989,24013,24039,24041,24043,24044,24046,25546,25549,25615,25618,25642,25643,25648,25670,25672,25673,26013,26015,26016,26023,26042,26061,26078,26091,26095,26100,26104,26134,26182,26188,29212,29213,29941,30064,30088,30089,30094,30121,32117,32120,32128,32153,32170,32200,32204,32234,32584,32585,32587,32615,32639,32642,32655,32656,32683,32685,38680,38686,38734,38765,38788,38795,38821,38851,39004,39008,39013,39061,39067,39121,39337]
  | 15 => [34,763,764,781,866,871,884,947,1105,1161,1187,2933,2941,2950,2951,2968,2977,2987,2992,2995,2996,3076,3077,3173,3174,3181,3183,3184,3190,3192,3203,3211,3237,3258,3259,3286,3292,3312,3314,3316,3319,3340,3346,3400,3670,3676,3679,3703,3704,3713,3715,3716,3721,3778,3802,3803,3874,3900,3919,3928,3930,3945,3946,3954,3956,3964,3967,4036,4063,4117,4118,9520,9521,9526,9527,9529,9530,9574,9581,9583,9611,9628,9635,9638,9661,9662,9664,9691,9692,9844,9848,9853,9901,9907,9961,10177,10247,10250,10255,10258,10318,10324,10325,10330,10337,10339,10345,10352,10354,10357,10364,10384,10391,10399,10400,10402,10405,10408,10411,10412,10414,10426,10432,10566,10567,10621,10639,10654,10666,10669,10674,10678,10681,10685,10864,10867,10877,10882,10885,10886,10887,10888,10890,10891,10894,10895,10896,10906,29285,29311,29317,29321,29524,29527,29534,30010,30014,30023,30040,30250,30252,30254,30255,30264,30326,30334,30347,32197,32201,32369,32372,32453,32474]
  | _ => []

theorem reduced_cert : ∀ m : Fin 16, (reduced m.val moves &&& listed (centers m.val)) =
    reduced m.val moves := by decide +kernel

theorem best_mem {x : V} (h : Best x) : addr x.1 ∈ centers (bits4 x.2) := by
  have he : reduced (bits4 x.2) moves &&& listed (centers (bits4 x.2)) =
      reduced (bits4 x.2) moves := reduced_cert ⟨_,bits4_lt _⟩
  have ht := congrArg (fun v : ℕ => v.testBit (addr x.1)) he
  simp only [Nat.testBit_and,reduced_bit h moves moves_cert,Bool.true_and] at ht
  exact listed_mem ht

def Checks (b : ℕ) (l : List ℕ) := ∀ x ∈ l, check x b = true

theorem nilC {b : ℕ} : Checks b [] := by simp [Checks]

theorem addC {b x : ℕ} {l : List ℕ} (hx : check x b) (hl : Checks b l) : Checks b (x::l) := by
  intro y hy
  rcases List.mem_cons.mp hy with h|h
  · exact h.symm ▸ hx
  · exact hl _ h

theorem bothC {b : ℕ} {u v : List ℕ} (hu : Checks b u) (hv : Checks b v) : Checks b (u++v) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hu _) (hv _)

theorem impossible_of_checks (good : ∀ m : Fin 16, Checks (asBase3 m.val) (centers m.val))
    (h : ∃ x, Star x) : False := by
  obtain ⟨x,hx⟩ := best_ex h
  have ht : Checks (asBase3 (bits4 x.2)) (centers (bits4 x.2)) :=
    good ⟨_,bits4_lt _⟩
  have hm := ht _ (best_mem hx)
  rw [← pinAddr] at hm
  exact no_small_star (x := (x.1,pin x.2)) hm (star_pin hx.1)
theorem ok0 : check 9704 1 := by decide +kernel
theorem ok1 : check 9710 1 := by decide +kernel
theorem ok2 : check 10246 1 := by decide +kernel
theorem ok3 : check 10247 1 := by decide +kernel
theorem ok4 : check 10418 1 := by decide +kernel
theorem ok5 : check 30321 1 := by decide +kernel
theorem ok6 : check 6577 4 := by decide +kernel
theorem ok7 : check 6578 4 := by decide +kernel
theorem ok8 : check 6631 4 := by decide +kernel
theorem ok9 : check 6749 4 := by decide +kernel
theorem ok10 : check 7107 4 := by decide +kernel
theorem ok11 : check 7116 4 := by decide +kernel
theorem ok12 : check 7198 4 := by decide +kernel
theorem ok13 : check 7206 4 := by decide +kernel
theorem ok14 : check 7793 4 := by decide +kernel
theorem ok15 : check 7874 4 := by decide +kernel
theorem ok16 : check 7881 4 := by decide +kernel
theorem ok17 : check 7883 4 := by decide +kernel
theorem ok18 : check 7921 4 := by decide +kernel
theorem ok19 : check 7929 4 := by decide +kernel
theorem ok20 : check 8001 4 := by decide +kernel
theorem ok21 : check 8003 4 := by decide +kernel
theorem ok22 : check 8122 4 := by decide +kernel
theorem ok23 : check 8123 4 := by decide +kernel
theorem ok24 : check 8173 4 := by decide +kernel
theorem ok25 : check 8176 4 := by decide +kernel
theorem ok26 : check 8180 4 := by decide +kernel
theorem ok27 : check 8571 4 := by decide +kernel
theorem ok28 : check 8572 4 := by decide +kernel
theorem ok29 : check 8742 4 := by decide +kernel
theorem ok30 : check 10786 4 := by decide +kernel
theorem ok31 : check 10787 4 := by decide +kernel
theorem ok32 : check 10795 4 := by decide +kernel
theorem ok33 : check 12518 4 := by decide +kernel
theorem ok34 : check 12985 4 := by decide +kernel
theorem ok35 : check 12986 4 := by decide +kernel
theorem ok36 : check 13008 4 := by decide +kernel
theorem ok37 : check 13009 4 := by decide +kernel
theorem ok38 : check 13033 4 := by decide +kernel
theorem ok39 : check 13067 4 := by decide +kernel
theorem ok40 : check 13089 4 := by decide +kernel
theorem ok41 : check 28125 4 := by decide +kernel
theorem ok42 : check 28126 4 := by decide +kernel
theorem ok43 : check 28179 4 := by decide +kernel
theorem ok44 : check 28183 4 := by decide +kernel
theorem ok45 : check 28184 4 := by decide +kernel
theorem ok46 : check 29584 4 := by decide +kernel
theorem ok47 : check 30154 4 := by decide +kernel
theorem ok48 : check 30210 4 := by decide +kernel
theorem ok49 : check 30211 4 := by decide +kernel
theorem ok50 : check 32350 4 := by decide +kernel
theorem ok51 : check 32352 4 := by decide +kernel
theorem ok52 : check 32379 4 := by decide +kernel
theorem ok53 : check 32419 4 := by decide +kernel
theorem ok54 : check 32446 4 := by decide +kernel
theorem ok55 : check 32452 4 := by decide +kernel
theorem ok56 : check 32472 4 := by decide +kernel
theorem ok57 : check 32474 4 := by decide +kernel
theorem ok58 : check 32476 4 := by decide +kernel
theorem ok59 : check 32479 4 := by decide +kernel
theorem ok60 : check 13 13 := by decide +kernel
theorem ok61 : check 17 13 := by decide +kernel
theorem ok62 : check 31 13 := by decide +kernel
theorem ok63 : check 101 13 := by decide +kernel
theorem ok64 : check 104 13 := by decide +kernel
theorem ok65 : check 346 13 := by decide +kernel
theorem ok66 : check 773 13 := by decide +kernel
theorem ok67 : check 827 13 := by decide +kernel
theorem ok68 : check 908 13 := by decide +kernel
theorem ok69 : check 914 13 := by decide +kernel
theorem ok70 : check 917 13 := by decide +kernel
theorem ok71 : check 929 13 := by decide +kernel
theorem ok72 : check 938 13 := by decide +kernel
theorem ok73 : check 941 13 := by decide +kernel
theorem ok74 : check 964 13 := by decide +kernel
theorem ok75 : check 965 13 := by decide +kernel
theorem ok76 : check 967 13 := by decide +kernel
theorem ok77 : check 1066 13 := by decide +kernel
theorem ok78 : check 1072 13 := by decide +kernel
theorem ok79 : check 1073 13 := by decide +kernel
theorem ok80 : check 1075 13 := by decide +kernel
theorem ok81 : check 1091 13 := by decide +kernel
theorem ok82 : check 1098 13 := by decide +kernel
theorem ok83 : check 1100 13 := by decide +kernel
theorem ok84 : check 1145 13 := by decide +kernel
theorem ok85 : check 1146 13 := by decide +kernel
theorem ok86 : check 1148 13 := by decide +kernel
theorem ok87 : check 1200 13 := by decide +kernel
theorem ok88 : check 1394 13 := by decide +kernel
theorem ok89 : check 1415 13 := by decide +kernel
theorem ok90 : check 3067 13 := by decide +kernel
theorem ok91 : check 3253 13 := by decide +kernel
theorem ok92 : check 3496 13 := by decide +kernel
theorem ok93 : check 3500 13 := by decide +kernel
theorem ok94 : check 3505 13 := by decide +kernel
theorem ok95 : check 3508 13 := by decide +kernel
theorem ok96 : check 3509 13 := by decide +kernel
theorem ok97 : check 3529 13 := by decide +kernel
theorem ok98 : check 3532 13 := by decide +kernel
theorem ok99 : check 3534 13 := by decide +kernel
theorem ok100 : check 3536 13 := by decide +kernel
theorem ok101 : check 3562 13 := by decide +kernel
theorem ok102 : check 3775 13 := by decide +kernel
theorem ok103 : check 3776 13 := by decide +kernel
theorem ok104 : check 3779 13 := by decide +kernel
theorem ok105 : check 3802 13 := by decide +kernel
theorem ok106 : check 3982 13 := by decide +kernel
theorem ok107 : check 4007 13 := by decide +kernel
theorem ok108 : check 4010 13 := by decide +kernel
theorem ok109 : check 4033 13 := by decide +kernel
theorem ok110 : check 4034 13 := by decide +kernel
theorem ok111 : check 4035 13 := by decide +kernel
theorem ok112 : check 4036 13 := by decide +kernel
theorem ok113 : check 4042 13 := by decide +kernel
theorem ok114 : check 4047 13 := by decide +kernel
theorem ok115 : check 9841 13 := by decide +kernel
theorem ok116 : check 10174 13 := by decide +kernel
theorem ok117 : check 10580 13 := by decide +kernel
theorem ok118 : check 20383 13 := by decide +kernel
theorem ok119 : check 21080 13 := by decide +kernel
theorem ok120 : check 21089 13 := by decide +kernel
theorem ok121 : check 21112 13 := by decide +kernel
theorem ok122 : check 21113 13 := by decide +kernel
theorem ok123 : check 21322 13 := by decide +kernel
theorem ok124 : check 21325 13 := by decide +kernel
theorem ok125 : check 21349 13 := by decide +kernel
theorem ok126 : check 21798 13 := by decide +kernel
theorem ok127 : check 21807 13 := by decide +kernel
theorem ok128 : check 21816 13 := by decide +kernel
theorem ok129 : check 21817 13 := by decide +kernel
theorem ok130 : check 21832 13 := by decide +kernel
theorem ok131 : check 21841 13 := by decide +kernel
theorem ok132 : check 22780 13 := by decide +kernel
theorem ok133 : check 22786 13 := by decide +kernel
theorem ok134 : check 22840 13 := by decide +kernel
theorem ok135 : check 23107 13 := by decide +kernel
theorem ok136 : check 23108 13 := by decide +kernel
theorem ok137 : check 23109 13 := by decide +kernel
theorem ok138 : check 23110 13 := by decide +kernel
theorem ok139 : check 23119 13 := by decide +kernel
theorem ok140 : check 23137 13 := by decide +kernel
theorem ok141 : check 23145 13 := by decide +kernel
theorem ok142 : check 23163 13 := by decide +kernel
theorem ok143 : check 23165 13 := by decide +kernel
theorem ok144 : check 23350 13 := by decide +kernel
theorem ok145 : check 23380 13 := by decide +kernel
theorem ok146 : check 23404 13 := by decide +kernel
theorem ok147 : check 23405 13 := by decide +kernel
theorem ok148 : check 23407 13 := by decide +kernel
theorem ok149 : check 23827 13 := by decide +kernel
theorem ok150 : check 23836 13 := by decide +kernel
theorem ok151 : check 23845 13 := by decide +kernel
theorem ok152 : check 23871 13 := by decide +kernel
theorem ok153 : check 23872 13 := by decide +kernel
theorem ok154 : check 23882 13 := by decide +kernel
theorem ok155 : check 23892 13 := by decide +kernel
theorem ok156 : check 23985 13 := by decide +kernel
theorem ok157 : check 23986 13 := by decide +kernel
theorem ok158 : check 23989 13 := by decide +kernel
theorem ok159 : check 24013 13 := by decide +kernel
theorem ok160 : check 24039 13 := by decide +kernel
theorem ok161 : check 24041 13 := by decide +kernel
theorem ok162 : check 24043 13 := by decide +kernel
theorem ok163 : check 24044 13 := by decide +kernel
theorem ok164 : check 24046 13 := by decide +kernel
theorem ok165 : check 25546 13 := by decide +kernel
theorem ok166 : check 25549 13 := by decide +kernel
theorem ok167 : check 25615 13 := by decide +kernel
theorem ok168 : check 25618 13 := by decide +kernel
theorem ok169 : check 25642 13 := by decide +kernel
theorem ok170 : check 25643 13 := by decide +kernel
theorem ok171 : check 25648 13 := by decide +kernel
theorem ok172 : check 25670 13 := by decide +kernel
theorem ok173 : check 25672 13 := by decide +kernel
theorem ok174 : check 25673 13 := by decide +kernel
theorem ok175 : check 26013 13 := by decide +kernel
theorem ok176 : check 26015 13 := by decide +kernel
theorem ok177 : check 26016 13 := by decide +kernel
theorem ok178 : check 26023 13 := by decide +kernel
theorem ok179 : check 26042 13 := by decide +kernel
theorem ok180 : check 26061 13 := by decide +kernel
theorem ok181 : check 26078 13 := by decide +kernel
theorem ok182 : check 26091 13 := by decide +kernel
theorem ok183 : check 26095 13 := by decide +kernel
theorem ok184 : check 26100 13 := by decide +kernel
theorem ok185 : check 26104 13 := by decide +kernel
theorem ok186 : check 26134 13 := by decide +kernel
theorem ok187 : check 26182 13 := by decide +kernel
theorem ok188 : check 26188 13 := by decide +kernel
theorem ok189 : check 29212 13 := by decide +kernel
theorem ok190 : check 29213 13 := by decide +kernel
theorem ok191 : check 29941 13 := by decide +kernel
theorem ok192 : check 30064 13 := by decide +kernel
theorem ok193 : check 30088 13 := by decide +kernel
theorem ok194 : check 30089 13 := by decide +kernel
theorem ok195 : check 30094 13 := by decide +kernel
theorem ok196 : check 30121 13 := by decide +kernel
theorem ok197 : check 32117 13 := by decide +kernel
theorem ok198 : check 32120 13 := by decide +kernel
theorem ok199 : check 32128 13 := by decide +kernel
theorem ok200 : check 32153 13 := by decide +kernel
theorem ok201 : check 32170 13 := by decide +kernel
theorem ok202 : check 32200 13 := by decide +kernel
theorem ok203 : check 32204 13 := by decide +kernel
theorem ok204 : check 32234 13 := by decide +kernel
theorem ok205 : check 32584 13 := by decide +kernel
theorem ok206 : check 32585 13 := by decide +kernel
theorem ok207 : check 32587 13 := by decide +kernel
theorem ok208 : check 32615 13 := by decide +kernel
theorem ok209 : check 32639 13 := by decide +kernel
theorem ok210 : check 32642 13 := by decide +kernel
theorem ok211 : check 32655 13 := by decide +kernel
theorem ok212 : check 32656 13 := by decide +kernel
theorem ok213 : check 32683 13 := by decide +kernel
theorem ok214 : check 32685 13 := by decide +kernel
theorem ok215 : check 38680 13 := by decide +kernel
theorem ok216 : check 38686 13 := by decide +kernel
theorem ok217 : check 38734 13 := by decide +kernel
theorem ok218 : check 38765 13 := by decide +kernel
theorem ok219 : check 38788 13 := by decide +kernel
theorem ok220 : check 38795 13 := by decide +kernel
theorem ok221 : check 38821 13 := by decide +kernel
theorem ok222 : check 38851 13 := by decide +kernel
theorem ok223 : check 39004 13 := by decide +kernel
theorem ok224 : check 39008 13 := by decide +kernel
theorem ok225 : check 39013 13 := by decide +kernel
theorem ok226 : check 39061 13 := by decide +kernel
theorem ok227 : check 39067 13 := by decide +kernel
theorem ok228 : check 39121 13 := by decide +kernel
theorem ok229 : check 39337 13 := by decide +kernel
theorem ok230 : check 34 40 := by decide +kernel
theorem ok231 : check 763 40 := by decide +kernel
theorem ok232 : check 764 40 := by decide +kernel
theorem ok233 : check 781 40 := by decide +kernel
theorem ok234 : check 866 40 := by decide +kernel
theorem ok235 : check 871 40 := by decide +kernel
theorem ok236 : check 884 40 := by decide +kernel
theorem ok237 : check 947 40 := by decide +kernel
theorem ok238 : check 1105 40 := by decide +kernel
theorem ok239 : check 1161 40 := by decide +kernel
theorem ok240 : check 1187 40 := by decide +kernel
theorem ok241 : check 2933 40 := by decide +kernel
theorem ok242 : check 2941 40 := by decide +kernel
theorem ok243 : check 2950 40 := by decide +kernel
theorem ok244 : check 2951 40 := by decide +kernel
theorem ok245 : check 2968 40 := by decide +kernel
theorem ok246 : check 2977 40 := by decide +kernel
theorem ok247 : check 2987 40 := by decide +kernel
theorem ok248 : check 2992 40 := by decide +kernel
theorem ok249 : check 2995 40 := by decide +kernel
theorem ok250 : check 2996 40 := by decide +kernel
theorem ok251 : check 3076 40 := by decide +kernel
theorem ok252 : check 3077 40 := by decide +kernel
theorem ok253 : check 3173 40 := by decide +kernel
theorem ok254 : check 3174 40 := by decide +kernel
theorem ok255 : check 3181 40 := by decide +kernel
theorem ok256 : check 3183 40 := by decide +kernel
theorem ok257 : check 3184 40 := by decide +kernel
theorem ok258 : check 3190 40 := by decide +kernel
theorem ok259 : check 3192 40 := by decide +kernel
theorem ok260 : check 3203 40 := by decide +kernel
theorem ok261 : check 3211 40 := by decide +kernel
theorem ok262 : check 3237 40 := by decide +kernel
theorem ok263 : check 3258 40 := by decide +kernel
theorem ok264 : check 3259 40 := by decide +kernel
theorem ok265 : check 3286 40 := by decide +kernel
theorem ok266 : check 3292 40 := by decide +kernel
theorem ok267 : check 3312 40 := by decide +kernel
theorem ok268 : check 3314 40 := by decide +kernel
theorem ok269 : check 3316 40 := by decide +kernel
theorem ok270 : check 3319 40 := by decide +kernel
theorem ok271 : check 3340 40 := by decide +kernel
theorem ok272 : check 3346 40 := by decide +kernel
theorem ok273 : check 3400 40 := by decide +kernel
theorem ok274 : check 3670 40 := by decide +kernel
theorem ok275 : check 3676 40 := by decide +kernel
theorem ok276 : check 3679 40 := by decide +kernel
theorem ok277 : check 3703 40 := by decide +kernel
theorem ok278 : check 3704 40 := by decide +kernel
theorem ok279 : check 3713 40 := by decide +kernel
theorem ok280 : check 3715 40 := by decide +kernel
theorem ok281 : check 3716 40 := by decide +kernel
theorem ok282 : check 3721 40 := by decide +kernel
theorem ok283 : check 3778 40 := by decide +kernel
theorem ok284 : check 3802 40 := by decide +kernel
theorem ok285 : check 3803 40 := by decide +kernel
theorem ok286 : check 3874 40 := by decide +kernel
theorem ok287 : check 3900 40 := by decide +kernel
theorem ok288 : check 3919 40 := by decide +kernel
theorem ok289 : check 3928 40 := by decide +kernel
theorem ok290 : check 3930 40 := by decide +kernel
theorem ok291 : check 3945 40 := by decide +kernel
theorem ok292 : check 3946 40 := by decide +kernel
theorem ok293 : check 3954 40 := by decide +kernel
theorem ok294 : check 3956 40 := by decide +kernel
theorem ok295 : check 3964 40 := by decide +kernel
theorem ok296 : check 3967 40 := by decide +kernel
theorem ok297 : check 4036 40 := by decide +kernel
theorem ok298 : check 4063 40 := by decide +kernel
theorem ok299 : check 4117 40 := by decide +kernel
theorem ok300 : check 4118 40 := by decide +kernel
theorem ok301 : check 9520 40 := by decide +kernel
theorem ok302 : check 9521 40 := by decide +kernel
theorem ok303 : check 9526 40 := by decide +kernel
theorem ok304 : check 9527 40 := by decide +kernel
theorem ok305 : check 9529 40 := by decide +kernel
theorem ok306 : check 9530 40 := by decide +kernel
theorem ok307 : check 9574 40 := by decide +kernel
theorem ok308 : check 9581 40 := by decide +kernel
theorem ok309 : check 9583 40 := by decide +kernel
theorem ok310 : check 9611 40 := by decide +kernel
theorem ok311 : check 9628 40 := by decide +kernel
theorem ok312 : check 9635 40 := by decide +kernel
theorem ok313 : check 9638 40 := by decide +kernel
theorem ok314 : check 9661 40 := by decide +kernel
theorem ok315 : check 9662 40 := by decide +kernel
theorem ok316 : check 9664 40 := by decide +kernel
theorem ok317 : check 9691 40 := by decide +kernel
theorem ok318 : check 9692 40 := by decide +kernel
theorem ok319 : check 9844 40 := by decide +kernel
theorem ok320 : check 9848 40 := by decide +kernel
theorem ok321 : check 9853 40 := by decide +kernel
theorem ok322 : check 9901 40 := by decide +kernel
theorem ok323 : check 9907 40 := by decide +kernel
theorem ok324 : check 9961 40 := by decide +kernel
theorem ok325 : check 10177 40 := by decide +kernel
theorem ok326 : check 10247 40 := by decide +kernel
theorem ok327 : check 10250 40 := by decide +kernel
theorem ok328 : check 10255 40 := by decide +kernel
theorem ok329 : check 10258 40 := by decide +kernel
theorem ok330 : check 10318 40 := by decide +kernel
theorem ok331 : check 10324 40 := by decide +kernel
theorem ok332 : check 10325 40 := by decide +kernel
theorem ok333 : check 10330 40 := by decide +kernel
theorem ok334 : check 10337 40 := by decide +kernel
theorem ok335 : check 10339 40 := by decide +kernel
theorem ok336 : check 10345 40 := by decide +kernel
theorem ok337 : check 10352 40 := by decide +kernel
theorem ok338 : check 10354 40 := by decide +kernel
theorem ok339 : check 10357 40 := by decide +kernel
theorem ok340 : check 10364 40 := by decide +kernel
theorem ok341 : check 10384 40 := by decide +kernel
theorem ok342 : check 10391 40 := by decide +kernel
theorem ok343 : check 10399 40 := by decide +kernel
theorem ok344 : check 10400 40 := by decide +kernel
theorem ok345 : check 10402 40 := by decide +kernel
theorem ok346 : check 10405 40 := by decide +kernel
theorem ok347 : check 10408 40 := by decide +kernel
theorem ok348 : check 10411 40 := by decide +kernel
theorem ok349 : check 10412 40 := by decide +kernel
theorem ok350 : check 10414 40 := by decide +kernel
theorem ok351 : check 10426 40 := by decide +kernel
theorem ok352 : check 10432 40 := by decide +kernel
theorem ok353 : check 10566 40 := by decide +kernel
theorem ok354 : check 10567 40 := by decide +kernel
theorem ok355 : check 10621 40 := by decide +kernel
theorem ok356 : check 10639 40 := by decide +kernel
theorem ok357 : check 10654 40 := by decide +kernel
theorem ok358 : check 10666 40 := by decide +kernel
theorem ok359 : check 10669 40 := by decide +kernel
theorem ok360 : check 10674 40 := by decide +kernel
theorem ok361 : check 10678 40 := by decide +kernel
theorem ok362 : check 10681 40 := by decide +kernel
theorem ok363 : check 10685 40 := by decide +kernel
theorem ok364 : check 10864 40 := by decide +kernel
theorem ok365 : check 10867 40 := by decide +kernel
theorem ok366 : check 10877 40 := by decide +kernel
theorem ok367 : check 10882 40 := by decide +kernel
theorem ok368 : check 10885 40 := by decide +kernel
theorem ok369 : check 10886 40 := by decide +kernel
theorem ok370 : check 10887 40 := by decide +kernel
theorem ok371 : check 10888 40 := by decide +kernel
theorem ok372 : check 10890 40 := by decide +kernel
theorem ok373 : check 10891 40 := by decide +kernel
theorem ok374 : check 10894 40 := by decide +kernel
theorem ok375 : check 10895 40 := by decide +kernel
theorem ok376 : check 10896 40 := by decide +kernel
theorem ok377 : check 10906 40 := by decide +kernel
theorem ok378 : check 29285 40 := by decide +kernel
theorem ok379 : check 29311 40 := by decide +kernel
theorem ok380 : check 29317 40 := by decide +kernel
theorem ok381 : check 29321 40 := by decide +kernel
theorem ok382 : check 29524 40 := by decide +kernel
theorem ok383 : check 29527 40 := by decide +kernel
theorem ok384 : check 29534 40 := by decide +kernel
theorem ok385 : check 30010 40 := by decide +kernel
theorem ok386 : check 30014 40 := by decide +kernel
theorem ok387 : check 30023 40 := by decide +kernel
theorem ok388 : check 30040 40 := by decide +kernel
theorem ok389 : check 30250 40 := by decide +kernel
theorem ok390 : check 30252 40 := by decide +kernel
theorem ok391 : check 30254 40 := by decide +kernel
theorem ok392 : check 30255 40 := by decide +kernel
theorem ok393 : check 30264 40 := by decide +kernel
theorem ok394 : check 30326 40 := by decide +kernel
theorem ok395 : check 30334 40 := by decide +kernel
theorem ok396 : check 30347 40 := by decide +kernel
theorem ok397 : check 32197 40 := by decide +kernel
theorem ok398 : check 32201 40 := by decide +kernel
theorem ok399 : check 32369 40 := by decide +kernel
theorem ok400 : check 32372 40 := by decide +kernel
theorem ok401 : check 32453 40 := by decide +kernel
theorem ok402 : check 32474 40 := by decide +kernel

end Ternary23.Grid

namespace Ternary23.Grid

theorem block0 : Checks 1 [9704,9710,10246,10247,10418,30321] :=
  addC ok0 (addC ok1 (addC ok2 (addC ok3 (addC ok4 (addC ok5 (nilC))))))
theorem sector1 : Checks 1 (centers 1) :=
  block0
theorem block6 : Checks 4 [6577,6578,6631,6749,7107,7116,7198,7206,7793,7874,7881,7883] :=
  addC ok6 (addC ok7 (addC ok8 (addC ok9 (addC ok10 (addC ok11 (addC ok12 (addC ok13 (addC ok14 (addC ok15 (addC ok16 (addC ok17 (nilC))))))))))))
theorem block18 : Checks 4 [7921,7929,8001,8003,8122,8123,8173,8176,8180,8571,8572,8742] :=
  addC ok18 (addC ok19 (addC ok20 (addC ok21 (addC ok22 (addC ok23 (addC ok24 (addC ok25 (addC ok26 (addC ok27 (addC ok28 (addC ok29 (nilC))))))))))))
theorem block30 : Checks 4 [10786,10787,10795,12518,12985,12986,13008,13009,13033,13067,13089,28125] :=
  addC ok30 (addC ok31 (addC ok32 (addC ok33 (addC ok34 (addC ok35 (addC ok36 (addC ok37 (addC ok38 (addC ok39 (addC ok40 (addC ok41 (nilC))))))))))))
theorem block42 : Checks 4 [28126,28179,28183,28184,29584,30154,30210,30211,32350,32352,32379,32419] :=
  addC ok42 (addC ok43 (addC ok44 (addC ok45 (addC ok46 (addC ok47 (addC ok48 (addC ok49 (addC ok50 (addC ok51 (addC ok52 (addC ok53 (nilC))))))))))))
theorem block54 : Checks 4 [32446,32452,32472,32474,32476,32479] :=
  addC ok54 (addC ok55 (addC ok56 (addC ok57 (addC ok58 (addC ok59 (nilC))))))
theorem sector3 : Checks 4 (centers 3) :=
  bothC block6 (bothC block18 (bothC block30 (bothC block42 (block54))))
theorem block60 : Checks 13 [13,17,31,101,104,346,773,827,908,914,917,929] :=
  addC ok60 (addC ok61 (addC ok62 (addC ok63 (addC ok64 (addC ok65 (addC ok66 (addC ok67 (addC ok68 (addC ok69 (addC ok70 (addC ok71 (nilC))))))))))))
theorem block72 : Checks 13 [938,941,964,965,967,1066,1072,1073,1075,1091,1098,1100] :=
  addC ok72 (addC ok73 (addC ok74 (addC ok75 (addC ok76 (addC ok77 (addC ok78 (addC ok79 (addC ok80 (addC ok81 (addC ok82 (addC ok83 (nilC))))))))))))
theorem block84 : Checks 13 [1145,1146,1148,1200,1394,1415,3067,3253,3496,3500,3505,3508] :=
  addC ok84 (addC ok85 (addC ok86 (addC ok87 (addC ok88 (addC ok89 (addC ok90 (addC ok91 (addC ok92 (addC ok93 (addC ok94 (addC ok95 (nilC))))))))))))
theorem block96 : Checks 13 [3509,3529,3532,3534,3536,3562,3775,3776,3779,3802,3982,4007] :=
  addC ok96 (addC ok97 (addC ok98 (addC ok99 (addC ok100 (addC ok101 (addC ok102 (addC ok103 (addC ok104 (addC ok105 (addC ok106 (addC ok107 (nilC))))))))))))
theorem block108 : Checks 13 [4010,4033,4034,4035,4036,4042,4047,9841,10174,10580,20383,21080] :=
  addC ok108 (addC ok109 (addC ok110 (addC ok111 (addC ok112 (addC ok113 (addC ok114 (addC ok115 (addC ok116 (addC ok117 (addC ok118 (addC ok119 (nilC))))))))))))
theorem block120 : Checks 13 [21089,21112,21113,21322,21325,21349,21798,21807,21816,21817,21832,21841] :=
  addC ok120 (addC ok121 (addC ok122 (addC ok123 (addC ok124 (addC ok125 (addC ok126 (addC ok127 (addC ok128 (addC ok129 (addC ok130 (addC ok131 (nilC))))))))))))
theorem block132 : Checks 13 [22780,22786,22840,23107,23108,23109,23110,23119,23137,23145,23163,23165] :=
  addC ok132 (addC ok133 (addC ok134 (addC ok135 (addC ok136 (addC ok137 (addC ok138 (addC ok139 (addC ok140 (addC ok141 (addC ok142 (addC ok143 (nilC))))))))))))
theorem block144 : Checks 13 [23350,23380,23404,23405,23407,23827,23836,23845,23871,23872,23882,23892] :=
  addC ok144 (addC ok145 (addC ok146 (addC ok147 (addC ok148 (addC ok149 (addC ok150 (addC ok151 (addC ok152 (addC ok153 (addC ok154 (addC ok155 (nilC))))))))))))
theorem block156 : Checks 13 [23985,23986,23989,24013,24039,24041,24043,24044,24046,25546,25549,25615] :=
  addC ok156 (addC ok157 (addC ok158 (addC ok159 (addC ok160 (addC ok161 (addC ok162 (addC ok163 (addC ok164 (addC ok165 (addC ok166 (addC ok167 (nilC))))))))))))
theorem block168 : Checks 13 [25618,25642,25643,25648,25670,25672,25673,26013,26015,26016,26023,26042] :=
  addC ok168 (addC ok169 (addC ok170 (addC ok171 (addC ok172 (addC ok173 (addC ok174 (addC ok175 (addC ok176 (addC ok177 (addC ok178 (addC ok179 (nilC))))))))))))
theorem block180 : Checks 13 [26061,26078,26091,26095,26100,26104,26134,26182,26188,29212,29213,29941] :=
  addC ok180 (addC ok181 (addC ok182 (addC ok183 (addC ok184 (addC ok185 (addC ok186 (addC ok187 (addC ok188 (addC ok189 (addC ok190 (addC ok191 (nilC))))))))))))
theorem block192 : Checks 13 [30064,30088,30089,30094,30121,32117,32120,32128,32153,32170,32200,32204] :=
  addC ok192 (addC ok193 (addC ok194 (addC ok195 (addC ok196 (addC ok197 (addC ok198 (addC ok199 (addC ok200 (addC ok201 (addC ok202 (addC ok203 (nilC))))))))))))
theorem block204 : Checks 13 [32234,32584,32585,32587,32615,32639,32642,32655,32656,32683,32685,38680] :=
  addC ok204 (addC ok205 (addC ok206 (addC ok207 (addC ok208 (addC ok209 (addC ok210 (addC ok211 (addC ok212 (addC ok213 (addC ok214 (addC ok215 (nilC))))))))))))
theorem block216 : Checks 13 [38686,38734,38765,38788,38795,38821,38851,39004,39008,39013,39061,39067] :=
  addC ok216 (addC ok217 (addC ok218 (addC ok219 (addC ok220 (addC ok221 (addC ok222 (addC ok223 (addC ok224 (addC ok225 (addC ok226 (addC ok227 (nilC))))))))))))
theorem block228 : Checks 13 [39121,39337] :=
  addC ok228 (addC ok229 (nilC))
theorem sector7 : Checks 13 (centers 7) :=
  bothC block60 (bothC block72 (bothC block84 (bothC block96 (bothC block108 (bothC block120 (bothC block132 (bothC block144 (bothC block156 (bothC block168 (bothC block180 (bothC block192 (bothC block204 (bothC block216 (block228))))))))))))))
theorem block230 : Checks 40 [34,763,764,781,866,871,884,947,1105,1161,1187,2933] :=
  addC ok230 (addC ok231 (addC ok232 (addC ok233 (addC ok234 (addC ok235 (addC ok236 (addC ok237 (addC ok238 (addC ok239 (addC ok240 (addC ok241 (nilC))))))))))))
theorem block242 : Checks 40 [2941,2950,2951,2968,2977,2987,2992,2995,2996,3076,3077,3173] :=
  addC ok242 (addC ok243 (addC ok244 (addC ok245 (addC ok246 (addC ok247 (addC ok248 (addC ok249 (addC ok250 (addC ok251 (addC ok252 (addC ok253 (nilC))))))))))))
theorem block254 : Checks 40 [3174,3181,3183,3184,3190,3192,3203,3211,3237,3258,3259,3286] :=
  addC ok254 (addC ok255 (addC ok256 (addC ok257 (addC ok258 (addC ok259 (addC ok260 (addC ok261 (addC ok262 (addC ok263 (addC ok264 (addC ok265 (nilC))))))))))))
theorem block266 : Checks 40 [3292,3312,3314,3316,3319,3340,3346,3400,3670,3676,3679,3703] :=
  addC ok266 (addC ok267 (addC ok268 (addC ok269 (addC ok270 (addC ok271 (addC ok272 (addC ok273 (addC ok274 (addC ok275 (addC ok276 (addC ok277 (nilC))))))))))))
theorem block278 : Checks 40 [3704,3713,3715,3716,3721,3778,3802,3803,3874,3900,3919,3928] :=
  addC ok278 (addC ok279 (addC ok280 (addC ok281 (addC ok282 (addC ok283 (addC ok284 (addC ok285 (addC ok286 (addC ok287 (addC ok288 (addC ok289 (nilC))))))))))))
theorem block290 : Checks 40 [3930,3945,3946,3954,3956,3964,3967,4036,4063,4117,4118,9520] :=
  addC ok290 (addC ok291 (addC ok292 (addC ok293 (addC ok294 (addC ok295 (addC ok296 (addC ok297 (addC ok298 (addC ok299 (addC ok300 (addC ok301 (nilC))))))))))))
theorem block302 : Checks 40 [9521,9526,9527,9529,9530,9574,9581,9583,9611,9628,9635,9638] :=
  addC ok302 (addC ok303 (addC ok304 (addC ok305 (addC ok306 (addC ok307 (addC ok308 (addC ok309 (addC ok310 (addC ok311 (addC ok312 (addC ok313 (nilC))))))))))))
theorem block314 : Checks 40 [9661,9662,9664,9691,9692,9844,9848,9853,9901,9907,9961,10177] :=
  addC ok314 (addC ok315 (addC ok316 (addC ok317 (addC ok318 (addC ok319 (addC ok320 (addC ok321 (addC ok322 (addC ok323 (addC ok324 (addC ok325 (nilC))))))))))))
theorem block326 : Checks 40 [10247,10250,10255,10258,10318,10324,10325,10330,10337,10339,10345,10352] :=
  addC ok326 (addC ok327 (addC ok328 (addC ok329 (addC ok330 (addC ok331 (addC ok332 (addC ok333 (addC ok334 (addC ok335 (addC ok336 (addC ok337 (nilC))))))))))))
theorem block338 : Checks 40 [10354,10357,10364,10384,10391,10399,10400,10402,10405,10408,10411,10412] :=
  addC ok338 (addC ok339 (addC ok340 (addC ok341 (addC ok342 (addC ok343 (addC ok344 (addC ok345 (addC ok346 (addC ok347 (addC ok348 (addC ok349 (nilC))))))))))))
theorem block350 : Checks 40 [10414,10426,10432,10566,10567,10621,10639,10654,10666,10669,10674,10678] :=
  addC ok350 (addC ok351 (addC ok352 (addC ok353 (addC ok354 (addC ok355 (addC ok356 (addC ok357 (addC ok358 (addC ok359 (addC ok360 (addC ok361 (nilC))))))))))))
theorem block362 : Checks 40 [10681,10685,10864,10867,10877,10882,10885,10886,10887,10888,10890,10891] :=
  addC ok362 (addC ok363 (addC ok364 (addC ok365 (addC ok366 (addC ok367 (addC ok368 (addC ok369 (addC ok370 (addC ok371 (addC ok372 (addC ok373 (nilC))))))))))))
theorem block374 : Checks 40 [10894,10895,10896,10906,29285,29311,29317,29321,29524,29527,29534,30010] :=
  addC ok374 (addC ok375 (addC ok376 (addC ok377 (addC ok378 (addC ok379 (addC ok380 (addC ok381 (addC ok382 (addC ok383 (addC ok384 (addC ok385 (nilC))))))))))))
theorem block386 : Checks 40 [30014,30023,30040,30250,30252,30254,30255,30264,30326,30334,30347,32197] :=
  addC ok386 (addC ok387 (addC ok388 (addC ok389 (addC ok390 (addC ok391 (addC ok392 (addC ok393 (addC ok394 (addC ok395 (addC ok396 (addC ok397 (nilC))))))))))))
theorem block398 : Checks 40 [32201,32369,32372,32453,32474] :=
  addC ok398 (addC ok399 (addC ok400 (addC ok401 (addC ok402 (nilC)))))
theorem sector15 : Checks 40 (centers 15) :=
  bothC block230 (bothC block242 (bothC block254 (bothC block266 (bothC block278 (bothC block290 (bothC block302 (bothC block314 (bothC block326 (bothC block338 (bothC block350 (bothC block362 (bothC block374 (bothC block386 (block398))))))))))))))

theorem all_checks : ∀ m : Fin 16, Checks (asBase3 m.val) (centers m.val) := by
  intro m
  fin_cases m
  · exact nilC
  · exact sector1
  · exact nilC
  · exact sector3
  · exact nilC
  · exact nilC
  · exact nilC
  · exact sector7
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact sector15

theorem exclude13 {C : Submodule F (Word 23)} (hd : Module.finrank F C = 8)
    (hw : Min11 C) : Missing C 13 := by
  intro c hc hwc
  obtain ⟨U,hu⟩ := norm13map hd hw c hc hwc
  exact impossible_of_checks all_checks (has_star hu)

end Ternary23.Grid

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι κ : Type} {r : ι → W} {s : Finset ι}

/-
Divisible length 24. Distinct full words up to sign are orthogonal
as integer sign rows. Squared norms and parity constrain dependencies
among at most eight such rows.
-/
theorem FullRows.pull (hr : FullRows D r) (e : κ → ι) (he : Function.Injective e) :
    FullRows D (fun i => r (e i)) :=
  ⟨fun _ => hr.mem _,fun _ => hr.full _,fun _ _ h => hr.ne _ _ (he.ne h),
    fun _ _ h => hr.opp _ _ (he.ne h)⟩

def twist (r : ι → W) (a : ι → F) (i : ι) := a i • r i

theorem FullRows.twistRows (hr : FullRows D r) (a : ι → F) (ha : ∀ i, a i ≠ 0) :
    FullRows D (twist r a) := by
  refine ⟨fun i => D.smul_mem _ (hr.mem i),fun i j => mul_ne_zero (ha i) (hr.full i j),?_,?_⟩
  · intro i k h
    rcases signs _ (ha i) with h1|h1 <;> rcases signs _ (ha k) with h2|h2 <;>
      simp [twist,h1,h2,hr.ne i k h,hr.opp i k h,neg_eq_iff_eq_neg]
  · intro i k h
    rcases signs _ (ha i) with h1|h1 <;> rcases signs _ (ha k) with h2|h2 <;>
      simp [twist,h1,h2,hr.ne i k h,hr.opp i k h,neg_eq_iff_eq_neg]

def orient (a : ι → F) (i : ι) := if a i = 0 then 1 else a i

theorem orient_ne (a : ι → F) (i : ι) : orient a i ≠ 0 := by
  unfold orient
  split <;> simp_all

def rs (r : ι → W) (s : Finset ι) (j : I) := ∑ i ∈ s, sg (r i j)

theorem FullRows.gram (hD : DivCode D) (hr : FullRows D r) (i k : ι) :
    ∑ j, sg (r i j) * sg (r k j) = if k = i then 24 else 0 := by
  by_cases he : k = i
  · subst k
    simp [sg_square]
  · rw [if_neg he,full_real hD hr (Ne.symm he)]

theorem FullRows.dot_rs (hD : DivCode D) (hr : FullRows D r) {i : ι} (hi : i ∈ s) :
    ∑ j, sg (r i j) * rs r s j = 24 := by
  simp only [rs,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hr.gram hD,hi]

theorem FullRows.mass (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ j, (rs r s j)^2 = 24 * (s.card : ℤ) := by
  simp only [sq]
  calc
    _ = ∑ j, ∑ i ∈ s, sg (r i j) * rs r s j := by
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_mul s (fun i => sg (r i j)) (rs r s j))
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_congr rfl (fun _ hi => hr.dot_rs hD hi)]
      simp [mul_comm]

theorem rs_cast (hr : FullRows D r) (s : Finset ι) (j : I) :
    (rs r s j : F) = (∑ i ∈ s, r i) j := by
  rw [rs,Int.cast_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => sg_cast _ (hr.full _ _)

theorem rs_dvd (hr : FullRows D r) (h : ∑ i ∈ s, r i = 0) (j : I) :
    (3:ℤ) ∣ rs r s j := by
  have hz : (rs r s j : F) = 0 := by rw [rs_cast hr,h]; rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

def Same (s : Finset ι) (f : ι → ℤ) : Prop :=
  (∀ i ∈ s, f i = 1) ∨ (∀ i ∈ s, f i = -1)

theorem Same.mono {f : ι → ℤ} {t : Finset ι} (h : Same s f) (ht : t ⊆ s) : Same t f :=
  h.imp (fun a i hi => a i (ht hi)) (fun a i hi => a i (ht hi))

def flat (r : ι → W) (s : Finset ι) := univ.filter (fun j => Same s (fun i => sg (r i j)))

theorem sg_cases (a : F) : sg a = 1 ∨ sg a = -1 := by unfold sg; split <;> simp

theorem count_pm {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (s : Finset ι) :
    (∑ i ∈ s, f i) = (s.card : ℤ) - 2 * (s.filter fun i => f i = -1).card := by
  have he (i : ι) : f i = 1 - 2 * (if f i = -1 then 1 else 0 : ℤ) := by
    rcases hf i with h|h <;> rw [h] <;> decide
  calc
    _ = ∑ i ∈ s, (1 - 2 * (if f i = -1 then 1 else 0 : ℤ)) :=
      Finset.sum_congr rfl fun i _ => he i
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter]
      simp

theorem rs_count (r : ι → W) (s : Finset ι) (j : I) :
    ∃ k : ℕ, k ≤ s.card ∧ rs r s j = (s.card : ℤ) - 2*k := by
  exact ⟨_,Finset.card_filter_le _ _,count_pm (f := fun i => sg (r i j)) (fun i => sg_cases _) s⟩

theorem same_iff_sum {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Same s f ↔ (∑ i ∈ s, f i) = (s.card : ℤ) ∨ (∑ i ∈ s, f i) = -(s.card : ℤ) := by
  constructor
  · rintro (h|h)
    · left
      rw [Finset.sum_congr rfl h]
      simp
    · right
      rw [Finset.sum_congr rfl h]
      simp
  · rw [count_pm hf]
    let t := s.filter (fun i => f i = -1)
    rintro (h|h)
    · left
      intro i hi
      have he : t = ∅ := card_eq_zero.mp (by unfold t; omega)
      apply (hf i).resolve_right
      intro h
      have hm : i ∈ t := mem_filter.mpr ⟨hi,h⟩
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    · right
      have he : t = s := eq_of_subset_of_card_le (filter_subset _ _) (by unfold t; omega)
      exact fun i hi => (mem_filter.mp (show i ∈ t from he.symm ▸ hi)).2

theorem mem_flat (j : I) :
    j ∈ flat r s ↔ rs r s j = (s.card : ℤ) ∨ rs r s j = -(s.card : ℤ) := by
  rw [flat,mem_filter, and_iff_right (mem_univ _),same_iff_sum (fun _ => sg_cases _)]
  rfl

theorem odd_case_bound {z : ℤ} {k n : ℕ} (h : z = (n:ℤ)-2*k) (hd : 3 ∣ z) (ho : n%2 = 1) :
    9 ≤ z^2 := by
  have h' : z ≤ -3 ∨ 3 ≤ z := by omega
  rcases h' with h'|h' <;> nlinarith

theorem even_case_bound {z : ℤ} {k n : ℕ} (h : z = (n:ℤ)-2*k) (hd : 3 ∣ z) (ho : n%2 = 0)
    (hm : k ≤ n) (hn : n ≤ 8) :
    z = 0 ∨ z = 6 ∨ z = -6 := by omega

theorem dep_size (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i ∈ s, r i = 0)
    (hs : 0 < s.card) (hu : s.card ≤ 8) : s.card = 6 := by
  have h := hr.mass hD s
  by_cases h0 : s.card % 2 = 0
  · have ht : (36:ℤ) ∣ 24*(s.card : ℤ) := by
      rw [← h]
      apply Finset.dvd_sum
      intro j _
      obtain ⟨k,hk,he⟩ := rs_count r s j
      rcases even_case_bound he (rs_dvd hr hz j) h0 hk hu with h1|h1|h1 <;> rw [h1] <;> decide
    omega
  · have ht : (∑ _j : I, (9:ℤ)) ≤ ∑ j, (rs r s j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨k,_,he⟩ := rs_count r s j
      exact odd_case_bound he (rs_dvd hr hz j) (by omega)
    rw [h] at ht
    norm_num [I] at ht
    omega

theorem dep_six_flat (hD : DivCode D) (hr : FullRows D r)
    (hz : ∑ i ∈ s, r i = 0) (hs : s.card = 6) : (flat r s).card = 4 := by
  have h := hr.mass hD s
  have he (j : I) : rs r s j ^ 2 = if j ∈ flat r s then (36 : ℤ) else 0 := by
    obtain ⟨k,hk,ht⟩ := rs_count r s j
    have h1 := even_case_bound ht (rs_dvd hr hz j) (by omega) hk (by omega)
    simp only [mem_flat,hs]
    rcases h1 with e|e|e <;> rw [e] <;> decide
  simp only [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,hs] at h
  omega

def rowIn (hr : FullRows D r) (i : ι) : D := ⟨r i,hr.mem i⟩

def Free (hr : FullRows D r) (s : Finset ι) :=
  LinearIndependent F (fun i : s => rowIn hr i.val)

theorem dep_twist [Fintype ι] (hr : FullRows D r) (a : ι → F)
    (hz : ∑ i, a i • rowIn hr i = 0) :
    ∑ i ∈ univ.filter (fun i => a i ≠ 0), twist r (orient a) i = 0 := by
  have he : ∑ i, a i • r i = 0 := by
    have h := congrArg (D.subtype) hz
    rw [map_sum,map_zero] at h
    exact h
  refine Eq.trans ?_ he
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = 0 <;> simp [twist,orient,h]

theorem dep_small (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 8)
    (hn : ¬Free hr s) :
    ∃ (r' : s → W) (t : Finset s), FullRows D r' ∧ t.card = 6 ∧ (flat r' t).card = 4 := by
  have hp := hr.pull (fun i : s => i.val) Subtype.val_injective
  rw [Free,Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,hz,i,hi⟩ := hn
  have ht := hp.twistRows (orient a) (orient_ne a)
  have hm := dep_twist hp a hz
  let t := univ.filter fun j => a j ≠ 0
  have hlo : 0 < t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hu : t.card ≤ 8 := by
    have := card_le_univ t
    rw [Fintype.card_coe] at this
    omega
  have hc := dep_size hD ht hm hlo hu
  exact ⟨_,t,ht,hc,dep_six_flat hD ht hm hc⟩

theorem free5 (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) : Free hr s := by
  by_contra hn
  obtain ⟨r',t,_,ht,_⟩ := dep_small hD hr (s := s) (by omega) hn
  have := card_le_univ t
  rw [Fintype.card_coe] at this
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι : Type} {r : ι → W} {s t : Finset ι}

def cross (r : ι → W) (p : I × I) (i : ι) : ℤ := sg (r i p.1) * sg (r i p.2)

theorem cross_cases (r : ι → W) (p : I × I) (i : ι) :
    cross r p i = 1 ∨ cross r p i = -1 := by
  exact (show ∀ a b : F, sg a * sg b = 1 ∨ sg a * sg b = -1 by decide) _ _

/-
We count ordered pairs of distinct positions with proportional columns
on the given rows. Each gives a nonzero functional in the annihilator
of the row span. Coincident functionals give a dual word of weight four.
-/
def mates (r : ι → W) (s : Finset ι) :=
  (univ.offDiag : Finset (I × I)).filter (fun p => Same s (cross r p))

theorem mate_mem (p : I × I) :
    p ∈ mates r s ↔ p.1 ≠ p.2 ∧ Same s (cross r p) := by
  simp [mates,mem_offDiag]

theorem mates_mono (h : s ⊆ t) : mates r t ⊆ mates r s := by
  intro p hp
  rw [mate_mem] at hp ⊢
  exact ⟨hp.1,hp.2.mono h⟩

theorem mate_swap {p : I × I} (hp : p ∈ mates r s) : p.swap ∈ mates r s := by
  have he : cross r p.swap = cross r p := funext fun i => mul_comm _ _
  rw [mate_mem,he]
  have ht := (mate_mem p).mp hp
  exact ⟨Ne.symm ht.1,ht.2⟩

theorem mate_two (h : (mates r s).Nonempty) : 2 ≤ (mates r s).card := by
  obtain ⟨p,hp⟩ := h
  have hn : p ≠ p.swap := fun e => ((mate_mem _).mp hp).1 (congrArg Prod.fst e)
  have ht : ({p,p.swap} : Finset (I × I)) ⊆ mates r s :=
    insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr (mate_swap hp)⟩
  simpa only [card_pair hn] using card_le_card ht

theorem same_iff_at {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) {i : ι} (hi : i ∈ s) :
    Same s f ↔ ∀ j ∈ s, f j = f i := by
  constructor
  · rintro (h|h) j hj <;> exact (h j hj).trans (h i hi).symm
  · intro h
    exact (hf i).imp (fun e j hj => (h j hj).trans e) (fun e j hj => (h j hj).trans e)

theorem mates_inter [DecidableEq ι] {i : ι} (hi : i ∈ s) (hj : i ∈ t) :
    mates r s ∩ mates r t = mates r (s ∪ t) := by
  ext p
  rw [mem_inter,mate_mem,mate_mem,mate_mem,same_iff_at (cross_cases r p) hi,
    same_iff_at (cross_cases r p) hj,same_iff_at (cross_cases r p) (mem_union_left _ hi)]
  simp only [mem_union, or_imp,forall_and]
  tauto

local instance dualFinite (D : Submodule F W) : Finite (Dual F D) :=
  Finite.of_injective (fun f : Dual F D => (f : D → F)) DFunLike.coe_injective

def avail (hr : FullRows D r) (s : Finset ι) : Finset (Dual F D) :=
  let _ := Fintype.ofFinite (Dual F D)
  (univ.filter (fun f : Dual F D => ∀ i ∈ s, f (rowIn hr i) = 0)).erase 0

theorem avail_mem (hr : FullRows D r) (f : Dual F D) :
    f ∈ avail hr s ↔ f ≠ 0 ∧ ∀ i ∈ s, f (rowIn hr i) = 0 := by
  simp [avail]

theorem avail_mono (hr : FullRows D r) (h : s ⊆ t) : avail hr t ⊆ avail hr s := by
  intro f hf
  rw [avail_mem] at hf ⊢
  exact ⟨hf.1,fun i hi => hf.2 i (h hi)⟩

theorem avail_count (hD : DivCode D) (hr : FullRows D r) (hf : Free hr s) :
    (avail hr s).card = 3^(8-s.card) - 1 := by
  let R : Submodule F D := Submodule.span F (Set.range fun i : s => rowIn hr i.val)
  let A := R.dualAnnihilator
  have hrk : finrank F R = s.card := (finrank_span_eq_card hf).trans (Fintype.card_coe _)
  have hak : finrank F A = 8 - s.card := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    rw [hrk,hD.1] at h
    unfold A
    omega
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (Dual F D)
  let B := univ.filter (fun f : Dual F D => ∀ i ∈ s, f (rowIn hr i) = 0)
  have hc : B.card = Fintype.card A := by
    have hb : B = univ.filter (fun f : Dual F D => f ∈ A) := by
      ext f
      have he : f ∈ A ↔ ∀ i ∈ s, f (rowIn hr i) = 0 := by
        change f ∈ (R.dualAnnihilator : Set (Dual F D)) ↔ _
        rw [show R = Submodule.span F (Set.range fun i : s => rowIn hr i.val) from rfl,
          Submodule.coe_dualAnnihilator_span]
        simp [Set.range_subset_iff,Subtype.forall]
      simp [B,he]
    rw [hb,Fintype.card_subtype]
  have h0 : (0 : Dual F D) ∈ B := by simp [B]
  change (B.erase 0).card = _
  rw [card_erase_of_mem h0,hc,Module.card_eq_pow_finrank (K := F),ZMod.card,hak]

theorem cross_eq : ∀ a b c d : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (a*c - b*d = 0 ↔ sg a * sg b = sg c * sg d) := by decide +kernel

theorem mate_dir (hD : DivCode D) (hr : FullRows D r) {i : ι} (hi : i ∈ s) (p : I × I) :
    p ∈ mates r s ↔ p.1 ≠ p.2 ∧ dir D (r i) p ∈ avail hr s := by
  rw [mate_mem,avail_mem,same_iff_at (cross_cases _ _) hi]
  have he (j : ι) : dir D (r i) p (rowIn hr j) = 0 ↔ cross r p j = cross r p i := by
    rw [dir_value]
    exact cross_eq _ _ _ _ (hr.full j _) (hr.full j _) (hr.full i _) (hr.full i _)
  simp_rw [he]
  exact ⟨fun h => ⟨h.1,pair_ne_zero hD (hr.full i) h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem cleaned_count (hD : DivCode D) (hr : FullRows D r) (hne : s.Nonempty) :
    ∃ B : Finset (I × I), B.card ≤ 4 ∧ (dualCount D 4 = 0 → B = ∅) ∧
      (mates r s \ B).card ≤ (avail hr s).card := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,hB,h0,hinj⟩ := remove_bad hD (hr.full i)
  refine ⟨B,hB,h0,card_le_card_of_injOn (dir D (r i)) ?_ ?_⟩
  · exact fun p hp => ((mate_dir hD hr hi p).mp (mem_sdiff.mp hp).1).2
  · intro p hp q hq he
    obtain ⟨hp,hpb⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hqb⟩ := mem_sdiff.mp hq
    exact hinj _ _ ((mate_mem _).mp hp).1 ((mate_mem _).mp hq).1 hpb hqb he

theorem mates_le (hD : DivCode D) (hr : FullRows D r) (hf : Free hr s) (hne : s.Nonempty) :
    (mates r s).card ≤ 3^(8-s.card) - 1 + 4 := by
  obtain ⟨B,hB,_,hc⟩ := cleaned_count hD hr hne
  have ht := card_le_card (show mates r s ⊆ (mates r s \ B) ∪ B from by
    intro p hp
    by_cases he : p ∈ B
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩))
  rw [avail_count hD hr hf] at hc
  exact ht.trans ((card_union_le _ _).trans (Nat.add_le_add hc hB))

theorem mates_le0 (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hf : Free hr s) (hne : s.Nonempty) : (mates r s).card ≤ 3^(8-s.card) - 1 := by
  obtain ⟨B,_,hb,hc⟩ := cleaned_count hD hr hne
  rwa [hb h0,sdiff_empty,avail_count hD hr hf] at hc

theorem mates_loss (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hf : Free hr s) (hg : Free hr t) (hne : s.Nonempty) (hst : s ⊆ t) :
    (mates r s).card + (3^(8-t.card) - 1) ≤ (mates r t).card + (3^(8-s.card) - 1) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,_,hb,hinj⟩ := remove_bad hD (hr.full i)
  have he := hb h0
  subst B
  have hm : (mates r s \ mates r t).card ≤ (avail hr s \ avail hr t).card := by
    refine card_le_card_of_injOn (dir D (r i)) ?_ ?_
    · intro p hp
      obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
      have hh := (mate_dir hD hr hi p).mp hs
      exact mem_sdiff.mpr ⟨hh.2,fun he => ht ((mate_dir hD hr (hst hi) p).mpr ⟨hh.1,he⟩)⟩
    · intro p hp q hq eq
      exact hinj _ _ ((mate_mem _).mp (mem_sdiff.mp hp).1).1
        ((mate_mem _).mp (mem_sdiff.mp hq).1).1 (notMem_empty _) (notMem_empty _) eq
  have hs := card_le_card (avail_mono hr hst)
  rw [card_sdiff_of_subset (mates_mono hst),card_sdiff_of_subset (avail_mono hr hst)] at hm
  rw [avail_count hD hr hf,avail_count hD hr hg] at hs hm
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}

/-
The sum over even subsets of a row set gives a sign pattern indicator
up to overall sign. Its first and second moments count constant columns
and ordered pairs of proportional columns, respectively.
-/
def evens (s : Finset ι) := s.powerset.filter fun t => t.card%2 = 0

theorem prod_sign (f : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, f i) + (∏ i ∈ s, -f i) =
      if s.card%2 = 0 then 2 * ∏ i ∈ s, f i else 0 := by
  have hp : (-1:ℤ)^s.card = if s.card%2 = 0 then 1 else -1 := by
    by_cases h : s.card%2 = 0
    · rw [if_pos h,show s.card = 2*(s.card/2) by omega,pow_mul]
      simp
    · rw [if_neg h,show s.card = 2*(s.card/2)+1 by omega,pow_succ,pow_mul]
      simp
  have he (i : ι) : -f i = (-1:ℤ) * f i := (neg_one_mul _).symm
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,hp]
  split <;> ring

theorem even_expansion (f : ι → ℤ) (s : Finset ι) :
    2 * ∑ t ∈ evens s, ∏ i ∈ t, f i =
      (∏ i ∈ s, (1+f i)) + (∏ i ∈ s, (1+ -f i)) := by
  rw [evens,Finset.mul_sum,Finset.sum_filter,Finset.prod_one_add,Finset.prod_one_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => (prod_sign f t).symm

theorem pattern_pos {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (s : Finset ι) :
    ∏ i ∈ s, (1 + f i) = if ∀ i ∈ s, f i = 1 then (2:ℤ)^s.card else 0 := by
  split
  · rename_i h
    have he (i : ι) (hi : i ∈ s) : 1 + f i = 2 := by rw [h i hi]; rfl
    rw [Finset.prod_congr rfl he,Finset.prod_const]
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    exact prod_eq_zero hi (by rw [(hf i).resolve_left hn]; rfl)

theorem patterns (hne : s.Nonempty) {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    2 * ∑ t ∈ evens s, ∏ i ∈ t, f i = if Same s f then (2:ℤ)^s.card else 0 := by
  have hn (i : ι) : -f i = 1 ∨ -f i = -1 := by
    rcases hf i with h|h <;> rw [h] <;> decide
  rw [even_expansion,pattern_pos hf,pattern_pos hn]
  simp only [neg_eq_iff_eq_neg]
  by_cases h : ∀ i ∈ s, f i = 1
  · obtain ⟨i,hi⟩ := hne
    have hz : ¬ ∀ i ∈ s, f i = -1 := fun a =>
      (by decide : (1:ℤ) ≠ -1) ((h i hi).symm.trans (a i hi))
    simp [Same,hz]
  · simp [Same,h]

def phi (r : ι → W) (t : Finset ι) (j : I) := ∏ i ∈ t, sg (r i j)
def sig (r : ι → W) (t : Finset ι) := ∑ j, phi r t j

theorem first_moment (r : ι → W) (hne : s.Nonempty) :
    2 * ∑ t ∈ evens s, sig r t = (2:ℤ)^s.card * (flat r s).card := by
  unfold sig phi
  rw [Finset.sum_comm,Finset.mul_sum]
  have hp (j : I) := patterns hne (f := fun i => sg (r i j)) (fun i => sg_cases _)
  simp only [hp,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,flat,mul_comm]

theorem sig_cross (r : ι → W) (s : Finset ι) :
    sig r s ^ 2 = ∑ p : I × I, ∏ i ∈ s, cross r p i := by
  rw [sig,sq,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,cross,Finset.prod_mul_distrib,phi]

theorem card_same (r : ι → W) (s : Finset ι) :
    (univ.filter fun p : I × I => Same s (cross r p)).card = 24 + (mates r s).card := by
  let d := (univ : Finset I).diag
  have hm : (univ.filter fun p : I × I => Same s (cross r p)) = d ∪ mates r s := by
    ext p
    simp only [d,mem_union,mem_diag,mem_univ,true_and,mem_filter,mate_mem]
    by_cases h : p.1 = p.2
    · have he : Same s (cross r p) := Or.inl (fun i _ => by rw [cross,h,sg_square])
      simp [he,h]
    · simp [h]
  have hd : Disjoint d (mates r s) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact ((mate_mem _).mp hq).1 (mem_diag.mp hp).2
  rw [hm,card_union_of_disjoint hd]
  simp [d,I]

theorem second_moment (r : ι → W) (hne : s.Nonempty) :
    2 * ∑ t ∈ evens s, sig r t ^ 2 =
      (2:ℤ)^s.card * (24 + ((mates r s).card:ℤ)) := by
  simp only [sig_cross]
  rw [Finset.sum_comm,Finset.mul_sum]
  have hp (p : I × I) := patterns hne (cross_cases r p)
  simp only [hp,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card_same,
    Nat.cast_add,Nat.cast_ofNat,mul_comm]

theorem split_even (s : Finset ι) (hs : s.card ≤ 6) (f : Finset ι → ℤ) :
    ∑ t ∈ evens s, f t = f ∅ + (∑ t ∈ s.powersetCard 2, f t) +
      (∑ t ∈ s.powersetCard 4, f t) + (∑ t ∈ s.powersetCard 6, f t) := by
  have hz : f ∅ = ∑ t ∈ s.powersetCard 0, f t := by simp
  rw [hz]
  simp only [evens,powersetCard_eq_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hu := (card_le_card (mem_powerset.mp ht)).trans hs
  have h : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨
      t.card = 4 ∨ t.card = 5 ∨ t.card = 6 := by omega
  rcases h with h|h|h|h|h|h|h <;> simp [h]

theorem sig_two (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 2) : sig r s = 0 := by
  obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp hs
  simpa [sig,phi,hn] using full_real hD hr hn

theorem sig_empty (r : ι → W) : sig r ∅ = 24 := by simp [sig,phi,I]

theorem sum_sig (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 6) :
    ∑ t ∈ evens s, sig r t = 24 + (∑ t ∈ s.powersetCard 4, sig r t) +
      (∑ t ∈ s.powersetCard 6, sig r t) := by
  rw [split_even s hs,sig_empty,Finset.sum_eq_zero
    (s := s.powersetCard 2) (fun t ht => sig_two hD hr (mem_powersetCard.mp ht).2),add_zero]

theorem sum_sig_sq (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 6) :
    ∑ t ∈ evens s, sig r t ^ 2 = 576 + (∑ t ∈ s.powersetCard 4, sig r t ^ 2) +
      (∑ t ∈ s.powersetCard 6, sig r t ^ 2) := by
  have h0 : ∑ t ∈ s.powersetCard 2, sig r t ^ 2 = 0 :=
    Finset.sum_eq_zero (fun t ht => by rw [sig_two hD hr (mem_powersetCard.mp ht).2]; decide)
  rw [split_even s hs,sig_empty,h0,add_zero]
  norm_num

theorem pow_self {n : ℕ} (hs : s.card = n) : s.powersetCard n = {s} :=
  hs ▸ powersetCard_self s

theorem sig_four (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    sig r s = 8 * ((flat r s).card:ℤ) - 24 := by
  have h := first_moment r (s := s) (card_pos.mp (by omega))
  rw [sum_sig hD hr (by omega),pow_self hs,
    powersetCard_eq_empty.mpr (show s.card < 6 by omega),sum_empty,sum_singleton,hs] at h
  norm_num at h
  omega

theorem sq_nz_four (hr : FullRows D r) (hs : s.card = 4) (j : I) :
    rs r s j ^ 2 = 4 * (nz ((∑ i ∈ s, r i) j) : ℤ) + if j ∈ flat r s then 12 else 0 := by
  obtain ⟨k,hk,hz⟩ := rs_count r s j
  have he : rs r s j = -4 ∨ rs r s j = -2 ∨ rs r s j = 0 ∨
      rs r s j = 2 ∨ rs r s j = 4 := by omega
  rw [← rs_cast hr]
  simp only [mem_flat,hs]
  rcases he with h|h|h|h|h <;> rw [h] <;> decide

theorem flat_four (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    (flat r s).card ≤ 4 := by
  have h := hr.mass hD s
  simp only [sq_nz_four hr hs,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,hs,← Nat.cast_sum] at h
  let y := ∑ i ∈ s, r i
  have he : (∑ j : I, nz (y j)) = hammingNorm y := (wtOn_univ _)
  change 4 * ((∑ j : I, nz (y j) : ℕ) : ℤ) + _ = _ at h
  rw [he] at h
  have hn : y ≠ 0 := by
    rintro h0
    have h6 := dep_size hD hr (show ∑ i ∈ s, r i = 0 from h0) (by omega) (by omega)
    omega
  have hy : y ∈ D := D.sum_mem fun i _ => hr.mem i
  have := (hD.2 _ hy hn).1
  omega

theorem twist_single {i : ι} (hi : i ∈ s) :
    ∃ r' : ι → W, FullRows D r → FullRows D r' ∧ sig r' s = -sig r s := by
  let a := fun j => if j = i then (-1:F) else 1
  refine ⟨twist r a,fun hr => ⟨hr.twistRows a (by intro j; unfold a; split <;> decide),?_⟩⟩
  rw [sig,sig,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he (k : ι) : sg (twist r a k j) =
      (if k = i then (-1:ℤ) else 1) * sg (r k j) := by
    by_cases h : k = i
    · simp [twist,a,h,sg_neg _ (hr.full _ _)]
    · simp [twist,a,h]
  simp only [phi,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',hi,ite_true,neg_one_mul]

theorem sig_range (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    sig r s = -8 ∨ sig r s = 0 ∨ sig r s = 8 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨r',ht⟩ := twist_single (D := D) (r := r) hi
  obtain ⟨hr',he⟩ := ht hr
  have ha := sig_four hD hr hs
  have hb := sig_four hD hr' hs
  have h1 := flat_four hD hr hs
  have h2 := flat_four hD hr' hs
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}

def active (r : ι → W) (t : Finset ι) : ℤ := if sig r t = 0 then 0 else 1
def qnum (r : ι → W) (s : Finset ι) := ∑ t ∈ s.powersetCard 4, active r t
def negnum (r : ι → W) (s : Finset ι) : ℤ :=
  ∑ t ∈ s.powersetCard 4, if sig r t = -8 then 1 else 0

theorem active_sum (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ t ∈ s.powersetCard 4, sig r t = 8 * qnum r s - 16 * negnum r s := by
  rw [qnum,negnum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  unfold active
  rcases sig_range hD hr (mem_powersetCard.mp ht).2 with h|h|h <;> rw [h] <;> decide

theorem active_sq (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ t ∈ s.powersetCard 4, sig r t ^ 2 = 64 * qnum r s := by
  rw [qnum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  unfold active
  rcases sig_range hD hr (mem_powersetCard.mp ht).2 with h|h|h <;> rw [h] <;> decide

theorem qnum_nonneg (r : ι → W) (s : Finset ι) : 0 ≤ qnum r s := by
  apply Finset.sum_nonneg
  intro t _
  unfold active
  split <;> decide

theorem negnum_nonneg (r : ι → W) (s : Finset ι) : 0 ≤ negnum r s := by
  apply Finset.sum_nonneg
  intro t _
  split <;> decide

theorem five_info (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) :
    ((mates r s).card = 16 ∧ qnum r s = 1 ∨ (mates r s).card = 24 ∧ qnum r s = 3) ∧
      (flat r s).card ≤ 3 := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  have hm := mates_le hD hr (free5 hD hr hs) hne
  have h1 := first_moment r hne
  have h2 := second_moment r hne
  have he := powersetCard_eq_empty.mpr (show s.card < 6 by omega)
  rw [sum_sig hD hr (by omega),active_sum hD hr,he,sum_empty,hs] at h1
  rw [sum_sig_sq hD hr (by omega),active_sq hD hr,he,sum_empty,hs] at h2
  rw [hs] at hm
  have := qnum_nonneg r s
  have := negnum_nonneg r s
  norm_num at h1 h2 hm
  omega

theorem free8 (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 8) : Free hr s := by
  by_contra hn
  obtain ⟨r',t,ht,hc,h4⟩ := dep_small hD hr hs hn
  obtain ⟨u,hu,hu5⟩ := Finset.exists_subset_card_eq (s := t) (show 5 ≤ t.card by omega)
  have hle : flat r' t ⊆ flat r' u := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono hu⟩
  have := card_le_card hle
  have := (five_info hD ht hu5).2
  omega

theorem six_info (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 6) :
    (mates r s).card % 4 = 0 ∧
    ∃ z : ℤ, ((mates r s).card:ℤ) = 2*(qnum r s - 3 + z^2) := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  have h1 := first_moment r hne
  have h2 := second_moment r hne
  rw [sum_sig hD hr hs.le,active_sum hD hr,pow_self hs,sum_singleton,hs] at h1
  rw [sum_sig_sq hD hr hs.le,active_sq hD hr,pow_self hs,sum_singleton,hs] at h2
  norm_num at h1 h2
  let z := 4*((flat r s).card:ℤ) - 3 - qnum r s + 2*negnum r s
  have hz : sig r s = 8*z := by unfold z; omega
  have ht : ((mates r s).card:ℤ) = 2*(qnum r s - 3 + z^2) := by
    rw [hz] at h2
    linarith only [h2]
  refine ⟨?_,z,ht⟩
  have hpar : 2 ∣ z^2-z := by
    rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with h|h
    · exact ⟨z/2*(z-1),by
        have he : z = 2*(z/2) := by omega
        linear_combination (z-1) * he⟩
    · exact ⟨z/2*z,by
        have he : z = 2*(z/2)+1 := by omega
        linear_combination z * he⟩
  have he : z = 4*((flat r s).card:ℤ) - 3 - qnum r s + 2*negnum r s := rfl
  omega

theorem sum_down (s : Finset ι) {n m : ℕ} (hle : n ≤ m) (f : Finset ι → ℤ) :
    ∑ t ∈ s.powersetCard m, ∑ u ∈ t.powersetCard n, f u =
      (Nat.choose (s.card-n) (m-n) : ℤ) * ∑ u ∈ s.powersetCard n, f u := by
  have he (t : Finset ι) (ht : t ∈ s.powersetCard m) :
      t.powersetCard n = (s.powersetCard n).filter (· ⊆ t) := by
    ext u
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp ht).1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ t ∈ s.powersetCard m, ∑ u ∈ s.powersetCard n, if u ⊆ t then f u else 0 := by
      exact Finset.sum_congr rfl fun t ht => by rw [he t ht,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have ha := mem_powersetCard.mp hu
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,
        card_filter_powersetCard_subset u s m ha.1 (ha.2.le.trans hle),ha.2]

theorem qnum_six {e : ℤ} (hs : s.card = 6)
    (he : ∀ t ∈ s.powersetCard 5, qnum r t = e) : qnum r s = 3*e := by
  have h : ∑ t ∈ s.powersetCard 5, qnum r t = (Nat.choose (s.card-4) (5-4) : ℤ) * qnum r s :=
    sum_down s (by decide : 4 ≤ 5) (active r)
  rw [Finset.sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,hs] at h
  norm_num [Nat.choose] at h
  omega

theorem six_choices (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 6) : (mates r s).card = 0 ∨ (mates r s).card = 8 := by
  obtain ⟨hp,z,hz⟩ := six_info hD hr hs
  have hf := free8 hD hr (s := s) (by omega)
  have hu := mates_le0 hD hr h0 hf (card_pos.mp (by omega))
  rw [hs] at hu
  norm_num at hu
  by_cases he : ∀ t ∈ s.powersetCard 5, qnum r t = 1
  · rw [qnum_six hs he] at hz
    have hn : z^2 ≠ 2 := by
      intro h
      rcases (show z ≤ -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ 2 ≤ z by omega) with h'|h'|h'|h'|h'
      · nlinarith
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · nlinarith
    omega
  · push Not at he
    obtain ⟨t,ht,hn⟩ := he
    have ⟨hts,hc⟩ := mem_powersetCard.mp ht
    have hh := (five_info hD hr hc).1
    have hl := mates_loss hD hr h0 (free5 hD hr hc) hf (card_pos.mp (by omega)) hts
    rw [hs,hc] at hl
    norm_num at hl
    omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι : Type} {r : ι → W} {s t : Finset ι}

theorem superset_of_card [Fintype ι] {m : ℕ} (hm : s.card ≤ m) (hn : m ≤ Fintype.card ι) :
    ∃ t, s ⊆ t ∧ t.card = m := by
  obtain ⟨t,h,_,k⟩ := exists_subsuperset_card_eq (subset_univ s) hm (by simpa using hn)
  exact ⟨_,h,k⟩

theorem union_grows [DecidableEq ι] {m : ℕ} (hs : s.card = m) (ht : t.card = m) (hn : s ≠ t) :
    m < (s ∪ t).card := by
  by_contra! h
  have h1 := eq_of_subset_of_card_le (show s ⊆ s ∪ t from subset_union_left) (h.trans hs.ge)
  have h2 := eq_of_subset_of_card_le (show t ⊆ s ∪ t from subset_union_right) (h.trans ht.ge)
  exact hn (h1.trans h2.symm)

theorem inter_size [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    s.card + t.card ≤ Fintype.card ι + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_univ _) _

theorem vanished (hD : DivCode D) (hr : FullRows D r) (hs : 8 ≤ s.card) :
    mates r s = ∅ := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq hs
  have hf := free8 hD hr hc.le
  have he : avail hr u = ∅ := by
    apply card_eq_zero.mp
    rw [avail_count hD hr hf,hc]
    decide
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < u.card by omega)
  apply eq_empty_of_forall_notMem
  intro p hp
  have ht := ((mate_dir hD hr hi p).mp (mates_mono hu hp)).2
  rw [he] at ht
  exact notMem_empty _ ht

theorem three_union {α : Type} [DecidableEq α] (a b c : Finset α) :
    a.card + b.card + c.card ≤ (a ∪ b ∪ c).card +
      (a ∩ b).card + (a ∩ c).card + (b ∩ c).card := by
  have he : (a ∪ b) ∩ c = (a ∩ c) ∪ (b ∩ c) := by ext; simp; tauto
  have h1 := card_union_add_card_inter a b
  have h2 := card_union_add_card_inter (a ∪ b) c
  rw [he] at h2
  have h3 := card_union_le (a ∩ c) (b ∩ c)
  omega

section
variable {r : Fin 8 → W} {s t : Finset (Fin 8)}

/-
With eight full rows the dual has no weight-four words. Every six-set
has zero or eight repeated ordered pairs. Propagating a nonempty set
across the seven-sets forces too many active quartets.
-/
theorem somewhere_six (hD : DivCode D) (hr : FullRows D r) :
    ∃ t, t.card = 6 ∧ (mates r t).Nonempty := by
  by_contra hn
  have h (t : Finset (Fin 8)) (ht : t.card = 6) : ¬(mates r t).Nonempty := fun p => hn ⟨t,ht,p⟩
  let P := (univ : Finset (Fin 8)).powersetCard 5
  have hp : P.card = 56 := by unfold P; rw [card_powersetCard,card_univ,Fintype.card_fin]; decide
  have hd : Set.PairwiseDisjoint (P : Set (Finset (Fin 8))) (mates r) := by
    intro u hu v hv hne
    have hc := (mem_powersetCard.mp hu).2
    have he := (mem_powersetCard.mp hv).2
    have hh := inter_size u v
    rw [Fintype.card_fin] at hh
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (u ∩ v).card by omega)
    obtain ⟨w,hw,h6⟩ := exists_subset_card_eq (show 6 ≤ (u ∪ v).card from union_grows hc he hne)
    have hz : mates r w = ∅ := not_nonempty_iff_eq_empty.mp (h w h6)
    change Disjoint (mates r u) (mates r v)
    rw [disjoint_iff_inter_eq_empty,
      mates_inter (mem_inter.mp hi).1 (mem_inter.mp hi).2]
    have hsub := mates_mono (r := r) hw
    rw [hz] at hsub
    exact eq_empty_of_forall_notMem (fun p hp => notMem_empty _ (hsub hp))
  have hlo : (∑ _t ∈ P, 16) ≤ ∑ t ∈ P, (mates r t).card := by
    apply Finset.sum_le_sum
    intro t ht
    have hc := (mem_powersetCard.mp ht).2
    have h := (five_info hD hr hc).1
    omega
  rw [sum_const,smul_eq_mul,hp,← Finset.card_biUnion hd] at hlo
  have hhi := card_le_univ (P.biUnion (mates r))
  rw [Fintype.card_prod,Fintype.card_fin] at hhi
  omega

theorem every_seven (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (ht : t.card = 7) : (mates r t).card = 2 := by
  have flow (u v : Finset (Fin 8)) (hu : u.card = 6) (hv : v.card = 7) (hle : u ⊆ v)
      (hm : (mates r u).Nonempty) : (mates r v).card = 2 := by
    have h8 := (six_choices hD hr h0 hu).resolve_left (card_pos.mpr hm).ne'
    have hf := free8 hD hr (s := v) (by omega)
    have hl := mates_loss hD hr h0 (free8 hD hr (s := u) (by omega)) hf
      (card_pos.mp (by omega)) hle
    have hh := mates_le0 hD hr h0 hf (card_pos.mp (by omega))
    rw [hu,hv,h8] at hl
    rw [hv] at hh
    norm_num at hl hh
    omega
  obtain ⟨s,hs,hm⟩ := somewhere_six hD hr
  obtain ⟨v,hsv,hv⟩ := superset_of_card (s := s) (show s.card ≤ 7 by omega) (by decide)
  have h2 := flow s v hs hv hsv hm
  have he := inter_size v t
  rw [Fintype.card_fin] at he
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show 6 ≤ (v ∩ t).card by omega)
  apply flow u t hc ht (hu.trans inter_subset_right)
  exact (card_pos.mp (show 0 < (mates r v).card by omega)).mono
    (mates_mono (hu.trans inter_subset_left))

theorem every_six (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 6) : (mates r s).card = 8 := by
  obtain ⟨v,hsv,hv⟩ := superset_of_card (s := s) (show s.card ≤ 7 by omega) (by decide)
  have h2 := every_seven hD hr h0 hv
  have := card_le_card (mates_mono (r := r) hsv)
  exact (six_choices hD hr h0 hs).resolve_left (by omega)

theorem every_five (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 5) : qnum r s = 3 := by
  have hc : sᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,hs]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha : a ∉ s := mem_compl.mp (by rw [he]; simp)
  have hb : b ∉ s := mem_compl.mp (by rw [he]; simp)
  have hd : c ∉ s := mem_compl.mp (by rw [he]; simp)
  have hc6 (i : Fin 8) (hi : i ∉ s) : (mates r (insert i s)).card = 8 :=
    every_six hD hr h0 (by rw [card_insert_of_notMem hi,hs])
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < s.card by omega)
  have hc7 (i j : Fin 8) (hi : i ∉ s) (hj : j ∉ s) (hn : i ≠ j) :
      (mates r (insert i s) ∩ mates r (insert j s)).card = 2 := by
    rw [mates_inter (mem_insert_of_mem hk) (mem_insert_of_mem hk)]
    apply every_seven hD hr h0
    rw [show insert i s ∪ insert j s = insert i (insert j s) by ext; simp; tauto,
      card_insert_of_notMem (by simp [hi,hn]),card_insert_of_notMem hj,hs]
  have hp := three_union (mates r (insert a s)) (mates r (insert b s)) (mates r (insert c s))
  rw [hc6 a ha,hc6 b hb,hc6 c hd,hc7 a b ha hb hab,hc7 a c ha hd hac,hc7 b c hb hd hbc] at hp
  have hi : mates r (insert a s) ∪ mates r (insert b s) ∪ mates r (insert c s) ⊆ mates r s :=
    union_subset (union_subset (mates_mono (subset_insert _ _)) (mates_mono (subset_insert _ _)))
      (mates_mono (subset_insert _ _))
  have := card_le_card hi
  have h := (five_info hD hr hs).1
  omega

theorem eight_false (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0) : False := by
  obtain ⟨s,hs,_⟩ := somewhere_six hD hr
  have h := qnum_six (r := r) (e := 3) hs fun _ ht =>
    every_five hD hr h0 (mem_powersetCard.mp ht).2
  obtain ⟨_,z,hz⟩ := six_info hD hr hs
  rw [every_six hD hr h0 hs,h] at hz
  have := sq_nonneg z
  omega

end
end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}
  {p q : I × I} {v : W}

/-
With nine full rows there is one projective dual word of weight four.
At most one seven-set can have more than two repeated ordered pairs.
Its pairs must be supported on the four positions of that word.
-/
theorem seven_dirs (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) {i : ι}
    (hi : i ∈ s) (hp : p ∈ mates r s) :
    avail hr s = {dir D (r i) p,dir D (r i) p.swap} := by
  have h1 := (mate_dir hD hr hi p).mp hp
  have h2 := (mate_dir hD hr hi _).mp (mate_swap hp)
  have hn : dir D (r i) p ≠ dir D (r i) p.swap := by
    intro he
    have hx : p ≠ p.swap := fun h => h1.1 (congrArg Prod.fst h)
    have hm := dual_collision hD (hr.full i) h1.1 h2.1 hx he
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).2.1 rfl
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨h1.2,singleton_subset_iff.mpr h2.2⟩
  · rw [card_pair hn,avail_count hD hr (free8 hD hr (s := s) (by omega)),hs]
    decide

theorem seven_vs (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7)
    (hp : p ∈ mates r s) (hq : q ∈ mates r s) :
    ∃ w : W, (∀ i, w i ≠ 0) ∧
      (dir D w p = dir D w q ∨ dir D w p = dir D w q.swap) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have h := ((mate_dir hD hr hi _).mp hp).2
  rw [seven_dirs hD hr hs hi hq,mem_insert,mem_singleton] at h
  exact ⟨r i,hr.full i,h⟩

theorem seven_inj (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) :
    Set.InjOn Prod.fst (mates r s : Set (I × I)) := by
  intro p hp q hq he
  by_contra hn
  have ha := ((mate_mem _).mp hp).1
  have hb := ((mate_mem _).mp hq).1
  obtain ⟨w,hw,h|h⟩ := seven_vs hD hr hs hp hq
  · have hm := dual_collision hD hw ha hb hn h
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).1 he
  · have hn' : p ≠ q.swap := by
      intro h'
      have hu : p.1 = q.2 := congrArg Prod.fst h'
      exact hb (he.symm.trans hu)
    have hm := dual_collision hD hw ha (Ne.symm hb) hn' h
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).2.1 he

def supp4 (v : W) := univ.filter (fun i => v i ≠ 0)

theorem on_four (hD : DivCode D) (hv : v ∈ ds D 4) {w : W} (hw : ∀ i, w i ≠ 0)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hn : p ≠ q) (he : dir D w p = dir D w q) :
    p.1 ∈ supp4 v := by
  have hm := dual_collision hD hw hp hq hn he
  have hb := blocked_pair (q := q) hw hp (mem_ds.mp hm).1
  have hh : w p.1 * (pairWord w p - pairWord w q) p.1 = 1 :=
    (mem_filter.mp (mem_product.mp hb).1).2
  rw [shortUnique hD hv,mem_insert,mem_singleton] at hm
  refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
  rcases hm with h1|h1 <;> rw [h1] at hh <;> simp [h] at hh

theorem four_subset {α : Type} [DecidableEq α] {a b c d : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    ({a,b,c,d} : Finset α) ⊆ s :=
  insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,
    insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hd⟩⟩⟩

theorem four_cards {α : Type} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset α).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab,hac,had]),
    card_insert_of_notMem (by simp [hbc,hbd]),card_pair hcd]

theorem high_seven (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (hh : 2 < (mates r s).card) :
    (mates r s).card = 4 ∧ (mates r s).image Prod.fst = supp4 v := by
  have alt (p : I × I) (hp : p ∈ mates r s) :
      ∃ q ∈ mates r s, q ≠ p ∧ q ≠ p.swap := by
    by_contra! h
    have hu : mates r s ⊆ {p,p.swap} := by
      intro q hq
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (h q hq)
    have hn : p ≠ p.swap := fun h => ((mate_mem _).mp hp).1 (congrArg Prod.fst h)
    have hc := card_le_card hu
    rw [card_pair hn] at hc
    omega
  have hsub : (mates r s).image Prod.fst ⊆ supp4 v := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨q,hq,h1,h2⟩ := alt p hp
    have ha := ((mate_mem _).mp hp).1
    have hb := ((mate_mem _).mp hq).1
    obtain ⟨w,hw,h|h⟩ := seven_vs hD hr hs hp hq
    · exact on_four hD hv hw ha hb (Ne.symm h1) h
    · have ht : p ≠ q.swap := by
        intro he
        apply h2
        rw [he,Prod.swap_swap]
      exact on_four hD hv hw ha (Ne.symm hb) ht h
  have hlo : 4 ≤ (mates r s).card := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (mates r s).card by omega)
    obtain ⟨q,hq,h1,h2⟩ := alt p hp
    have hp' : p ≠ p.swap := fun h => ((mate_mem _).mp hp).1 (congrArg Prod.fst h)
    have hq' : q ≠ q.swap := fun h => ((mate_mem _).mp hq).1 (congrArg Prod.fst h)
    have h3 : p ≠ q.swap := by
      intro h
      apply h2
      rw [h,Prod.swap_swap]
    have h4 : p.swap ≠ q.swap := fun h => h1 (Prod.swap_injective h.symm)
    have hi : ({p,p.swap,q,q.swap} : Finset (I × I)) ⊆ mates r s := by
      exact four_subset hp (mate_swap hp) hq (mate_swap hq)
    rw [← four_cards hp' (Ne.symm h1) h3 (Ne.symm h2) h4 hq']
    exact card_le_card hi
  have hc : (supp4 v).card = 4 := (mem_ds.mp hv).1
  have he := card_image_of_injOn (seven_inj hD hr hs)
  have hm := card_le_card hsub
  exact ⟨by omega,eq_of_subset_of_card_le hsub (by omega)⟩

theorem sg_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → sg (x*y) = sg x * sg y := by decide

theorem same_trans {a b c : I} (h1 : Same s (cross r (a,b))) (h2 : Same s (cross r (b,c))) :
    Same s (cross r (a,c)) := by
  have he (i : ι) : cross r (a,c) i = cross r (a,b) i * cross r (b,c) i := by
    simp only [cross]
    rw [mul_assoc,← mul_assoc (sg (r i b)),sg_square,one_mul]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · left; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · right; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · right; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · left; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide

theorem same_flat (hr : FullRows D r) {a b : I} (h : Same s (cross r (a,b))) :
    b ∈ flat (twist r (fun i => r i a)) s := by
  have he : (fun i => sg (twist r (fun i => r i a) i b)) = cross r (a,b) := by
    funext i
    exact sg_mul _ _ (hr.full _ _) (hr.full _ _)
  exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩

theorem no_four_same (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hb : Same s (cross r (a,b))) (hc : Same s (cross r (a,c)))
    (hd : Same s (cross r (c,d))) : False := by
  have ha : Same s (cross r (a,a)) := Or.inl (fun i _ => sg_square _)
  have ht := hr.twistRows (fun i => r i a) (fun i => hr.full _ _)
  have hu := (five_info hD ht hs).2
  have hi : ({a,b,c,d} : Finset I) ⊆ flat (twist r (fun i => r i a)) s := by
    exact four_subset (same_flat hr ha) (same_flat hr hb) (same_flat hr hc)
      (same_flat hr (same_trans hc hd))
  have h := card_le_card hi
  rw [four_cards hab hac had hbc hbd hcd] at h
  omega

section
variable {r : Fin 9 → W} {s t : Finset (Fin 9)}

theorem no_common7 (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) (ht : t.card = 7)
    (hn : s ≠ t) : Disjoint (mates r s) (mates r t) := by
  have he := inter_size s t
  rw [Fintype.card_fin] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s ∩ t).card by omega)
  rw [disjoint_iff_inter_eq_empty,mates_inter (mem_inter.mp hi).1 (mem_inter.mp hi).2]
  exact vanished hD hr (union_grows hs ht hn)

theorem high_partner (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (hh : 2 < (mates r s).card) {a : I} (ha : a ∈ supp4 v) :
    ∃ b : I, (a,b) ∈ mates r s := by
  rw [← (high_seven hD hr hv hs hh).2] at ha
  obtain ⟨⟨j,b⟩,hp,h⟩ := mem_image.mp ha
  exact ⟨b,(show j = a from h) ▸ hp⟩

theorem high_unique (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (ht : t.card = 7) (hh : 2 < (mates r s).card)
    (hk : 2 < (mates r t).card) : s = t := by
  by_contra hn
  have hd := disjoint_left.mp (no_common7 hD hr hs ht hn)
  have he := inter_size s t
  rw [Fintype.card_fin] at he
  obtain ⟨u,hu,h5⟩ := exists_subset_card_eq (show 5 ≤ (s ∩ t).card by omega)
  have hs' : u ⊆ s := hu.trans inter_subset_left
  have ht' : u ⊆ t := hu.trans inter_subset_right
  have hm : (supp4 v).card = 4 := (mem_ds.mp hv).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (supp4 v).card by omega)
  obtain ⟨b,hb⟩ := high_partner hD hr hv hs hh ha
  obtain ⟨c,hc⟩ := high_partner hD hr hv ht hk ha
  have hc' : c ∈ supp4 v := by
    rw [← (high_seven hD hr hv ht hk).2]
    exact mem_image.mpr ⟨(c,a),mate_swap hc,rfl⟩
  obtain ⟨d,hd'⟩ := high_partner hD hr hv hs hh hc'
  have hac : a ≠ c := ((mate_mem _).mp hc).1
  have hbc : b ≠ c := fun h => hd hb (h.symm ▸ hc)
  have had : a ≠ d := by
    intro h
    subst d
    exact hd (mate_swap hd') hc
  have hbd : b ≠ d := by
    intro h
    subst d
    exact hac (congrArg Prod.snd (seven_inj hD hr hs (mate_swap hb) (mate_swap hd') rfl))
  exact no_four_same hD hr h5 ((mate_mem _).mp hb).1 hac had hbc hbd ((mate_mem _).mp hd').1
    (((mate_mem _).mp hb).2.mono hs') (((mate_mem _).mp hc).2.mono ht')
    (((mate_mem _).mp hd').2.mono hs')

end
end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

abbrev J := Fin 9
def sets9 (k : ℕ) := (univ : Finset J).powersetCard k

theorem mem_sets9 {k : ℕ} {s : Finset J} : s ∈ sets9 k ↔ s.card = k := by simp [sets9]
theorem size6 : (sets9 6).card = 84 := by
  rw [sets9,card_powersetCard,card_univ,Fintype.card_fin]
  decide
theorem size7 : (sets9 7).card = 36 := by
  rw [sets9,card_powersetCard,card_univ,Fintype.card_fin]
  decide

def totalD (r : J → W) (k : ℕ) : ℤ := ∑ s ∈ sets9 k, ((mates r s).card : ℤ)
def blank (r : J → W) (s : Finset J) : ℤ := if (mates r s).card = 0 then 1 else 0
def excess7 (r : J → W) (s : Finset J) : ℤ := if 2 < (mates r s).card then 1 else 0
def supers (s : Finset J) := (sets9 7).filter (s ⊆ ·)

variable {D : Submodule F W} {r : J → W} {s t : Finset J} {v : W}

theorem excess7_at_most (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    ∑ s ∈ sets9 7, excess7 r s ≤ 1 := by
  let E := (sets9 7).filter fun s => 2 < (mates r s).card
  have hc : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    exact high_unique hD hr hv (mem_sets9.mp hs) (mem_sets9.mp ht) hh hk
  unfold excess7
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem charge_seven (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    totalD r 7 + 2 * ∑ s ∈ sets9 7, blank r s ≤ 74 := by
  have he (t : Finset J) (ht : t ∈ sets9 7) :
      ((mates r t).card : ℤ) + 2 * blank r t ≤ 2 + 2 * excess7 r t := by
    by_cases h : 2 < (mates r t).card
    · have h4 := (high_seven hD hr hv (mem_sets9.mp ht) h).1
      simp only [blank,excess7,h4]
      decide
    · unfold blank excess7
      split_ifs <;> omega
  have hi := Finset.sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,size7] at hi
  have hl := excess7_at_most hD hr hv
  unfold totalD
  omega

theorem supers_card (hs : s.card = 6) : (supers s).card = 3 := by
  rw [supers,sets9,card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
    card_univ,Fintype.card_fin,hs]
  decide

theorem disjoint_sum_bound (hD : DivCode D) (hr : FullRows D r) (s : Finset J) :
    ∑ t ∈ supers s, ((mates r t).card : ℤ) ≤ ((mates r s).card : ℤ) := by
  have hd : Set.PairwiseDisjoint (supers s : Set (Finset J)) (mates r) := by
    intro a ha b hb hne
    exact no_common7 hD hr (mem_sets9.mp (mem_filter.mp ha).1)
      (mem_sets9.mp (mem_filter.mp hb).1) hne
  have hh : (supers s).biUnion (mates r) ⊆ mates r s := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    exact mates_mono (mem_filter.mp ht).2 hp
  have hc := card_le_card hh
  rw [Finset.card_biUnion hd] at hc
  exact_mod_cast hc

/-
Three seven-sets contain each six-set. Their pair sets are disjoint.
Use divisibility by four to charge any deficit to empty seven-sets.
-/
theorem charge_each (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 6) :
    (8 : ℤ) ≤ ((mates r s).card:ℤ) + 4 * ∑ t ∈ supers s, blank r t := by
  have hmin (t : Finset J) (_ : t ∈ supers s) :
      (2 : ℤ) ≤ ((mates r t).card:ℤ) + 2 * blank r t := by
    rw [blank]
    split
    · omega
    · rename_i ht
      have := mate_two (r := r) (s := t) (card_pos.mp (Nat.pos_of_ne_zero ht))
      omega
  have h := Finset.sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,supers_card hs,sum_add_distrib,← mul_sum] at h
  have := disjoint_sum_bound hD hr s
  have := (six_info hD hr hs).1
  have hb : 0 ≤ ∑ t ∈ supers s, blank r t := by
    apply Finset.sum_nonneg
    intro t _
    unfold blank
    split <;> decide
  omega

theorem charge_total (r : J → W) :
    ∑ s ∈ sets9 6, ∑ t ∈ supers s, blank r t = 7 * ∑ t ∈ sets9 7, blank r t := by
  simp only [supers,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hs : (sets9 6).filter (· ⊆ t) = t.powersetCard 6 := by
    ext u
    simp only [mem_filter,mem_sets9,mem_powersetCard,and_comm]
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul,card_powersetCard,mem_sets9.mp ht,
    show Nat.choose 7 6 = 7 by decide]
  norm_num

theorem lower_nine (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    -364 ≤ totalD r 6 - 14 * totalD r 7 := by
  have h := Finset.sum_le_sum (s := sets9 6) fun _ hs => charge_each hD hr (mem_sets9.mp hs)
  rw [sum_const,nsmul_eq_mul,size6,sum_add_distrib,← mul_sum,charge_total] at h
  have hu := charge_seven hD hr hv
  unfold totalD at *
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {r : J → W}

/-
Orient the nine rows by their dependence. All column sums then have
absolute value three. Orient columns to make these sums positive.
The integer Gram identities determine the first two correlation moments.
-/
theorem orient_nine (hD : DivCode D) (hr : FullRows D r) :
    ∃ r' : J → W, FullRows D r' ∧ ∑ i, r' i = 0 := by
  have hn : ¬LinearIndependent F (rowIn hr) := by
    intro h
    have h1 := h.fintype_card_le_finrank
    rw [hD.1,Fintype.card_fin] at h1
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,hz,i,hi⟩ := hn
  have ht := hr.twistRows (orient a) (orient_ne a)
  let s := univ.filter fun j => a j ≠ 0
  have hs : ∑ i ∈ s, twist r (orient a) i = 0 := dep_twist hr a hz
  have hm : s = univ := by
    by_contra h
    have hlo : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hu := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,h⟩)
    rw [card_univ,Fintype.card_fin] at hu
    have hf := free8 hD ht (s := s) (by omega)
    rw [Free,Fintype.linearIndependent_iff] at hf
    have hx : ∑ i : s, (1:F) • rowIn ht i.val = 0 := by
      apply Subtype.ext
      change D.subtype _ = 0
      simp only [one_smul,map_sum]
      change ∑ i : s, twist r (orient a) i.val = _
      rw [← Finset.sum_attach s (twist r (orient a))] at hs
      exact hs
    have : (1:F) = 0 := hf (fun _ => 1) hx ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    contradiction
  rw [hm] at hs
  exact ⟨_,ht,hs⟩

theorem nine_cols (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (j : I) :
    rs r univ j = 3 ∨ rs r univ j = -3 := by
  have hlo (k : I) (_ : k ∈ univ) : (9 : ℤ) ≤ rs r univ k ^ 2 := by
    obtain ⟨_,_,he⟩ := rs_count r univ k
    exact odd_case_bound he (rs_dvd hr hz k) (by rw [card_univ,Fintype.card_fin])
  have hsum : (∑ _k : I, (9:ℤ)) = ∑ k : I, rs r univ k ^ 2 := by
    rw [hr.mass hD]
    norm_num [I,J]
  have hj := (Finset.sum_eq_sum_iff_of_le hlo).mp hsum j (mem_univ _)
  have he : (rs r univ j - 3)*(rs r univ j + 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h|h <;> omega

def colSign (r : J → W) (j : I) : ℤ := if rs r univ j = 3 then 1 else -1
def u (r : J → W) (i : J) (j : I) : ℤ := sg (r i j) * colSign r j

theorem col_sq (r : J → W) (j : I) : colSign r j * colSign r j = 1 := by
  unfold colSign
  split <;> decide

theorem u_cases (r : J → W) (i : J) (j : I) : u r i j = 1 ∨ u r i j = -1 := by
  unfold u colSign
  rcases sg_cases (r i j) with h|h <;> rw [h] <;> split <;> decide

theorem u_col (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (j : I) :
    ∑ i, u r i j = 3 := by
  unfold u
  rw [← Finset.sum_mul]
  change rs r univ j * colSign r j = _
  unfold colSign
  rcases nine_cols hD hr hz j with h|h <;> rw [h] <;> decide

theorem u_row (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (i : J) :
    ∑ j, u r i j = 8 := by
  have he (j : I) : rs r univ j = colSign r j * 3 := by
    unfold colSign
    rcases nine_cols hD hr hz j with h|h <;> rw [h] <;> decide
  have h : (∑ j, u r i j)*3 = 24 := by
    refine Eq.trans ?_ (hr.dot_rs hD (mem_univ i))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [u,mul_assoc,he]
  omega

theorem u_gram (hD : DivCode D) (hr : FullRows D r) (i k : J) :
    ∑ j, u r i j * u r k j = if k = i then 24 else 0 := by
  have h : ∑ j, u r i j * u r k j = ∑ j, sg (r i j) * sg (r k j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [u,u,mul_mul_mul_comm,col_sq,mul_one]
  rw [h,hr.gram hD]
  split_ifs <;> rfl

def weighted (r : J → W) (p : I × I) (i : J) := u r i p.1 * u r i p.2
def corr (r : J → W) (p : I × I) := ∑ i, weighted r p i

theorem weighted_cases (r : J → W) (p : I × I) (i : J) :
    weighted r p i = 1 ∨ weighted r p i = -1 := by
  unfold weighted
  rcases u_cases r i p.1 with h|h <;> rcases u_cases r i p.2 with k|k <;> rw [h,k] <;> decide

theorem weighted_same (r : J → W) (p : I × I) (s : Finset J) :
    Same s (weighted r p) ↔ Same s (cross r p) := by
  have he (i : J) : weighted r p i = cross r p i * (colSign r p.1 * colSign r p.2) :=
    mul_mul_mul_comm _ _ _ _
  have ht : colSign r p.1 * colSign r p.2 = 1 ∨ colSign r p.1 * colSign r p.2 = -1 := by
    unfold colSign
    split_ifs <;> decide
  rcases ht with h|h
  · simp [Same,he,h]
  · simp only [Same,he,h,mul_neg_one,neg_eq_iff_eq_neg,neg_neg]
    exact or_comm

theorem corr_diag (r : J → W) (j : I) : corr r (j,j) = 9 := by
  have he (i : J) : weighted r (j,j) i = 1 := by
    change u r i j * u r i j = _
    rcases u_cases r i j with h|h <;> rw [h] <;> decide
  simp [corr,he,J]

theorem corr_total (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) :
    ∑ p, corr r p = 576 := by
  have he (i : J) : ∑ p, weighted r p i = 64 := by
    rw [Fintype.sum_prod_type]
    simp only [weighted,← Finset.mul_sum,← Finset.sum_mul,u_row hD hr hz]
    norm_num
  rw [show (∑ p, corr r p) = ∑ i, ∑ p, weighted r p i from Finset.sum_comm]
  simp [he,J]

theorem corr_mass (hD : DivCode D) (hr : FullRows D r) :
    ∑ p, corr r p ^ 2 = 5184 := by
  have he (i k : J) :
      ∑ p, weighted r p i * weighted r p k = if k = i then 576 else 0 := by
    rw [Fintype.sum_prod_type]
    have hp (j l : I) : weighted r (j,l) i * weighted r (j,l) k =
        u r i j * u r k j * (u r i l * u r k l) := mul_mul_mul_comm _ _ _ _
    simp only [hp,← Finset.mul_sum,← Finset.sum_mul,u_gram hD hr]
    split <;> decide
  have ht (p : I × I) : corr r p ^ 2 = ∑ i, ∑ k, weighted r p i * weighted r p k := by
    rw [corr,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [ht]
  rw [Finset.sum_comm]
  have hm (i : J) : ∑ p, ∑ k, weighted r p i * weighted r p k = 576 := by
    rw [Finset.sum_comm]
    simp [he]
  simp [hm,J]

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {r : J → W} {p : I × I} {v : W}

def together (r : J → W) (p : I × I) (k : ℕ) : ℤ :=
  ∑ s ∈ sets9 k, if p ∈ mates r s then 1 else 0

theorem total_together (r : J → W) (k : ℕ) :
    totalD r k = ∑ p, together r p k := by
  unfold totalD together
  rw [Finset.sum_comm (s := univ)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

def side (r : J → W) (p : I × I) (a : ℤ) := univ.filter (fun i => weighted r p i = a)

theorem side_total (r : J → W) (p : I × I) (k : ℕ) (a : ℤ) :
    (∑ s ∈ sets9 k, if ∀ i ∈ s, weighted r p i = a then (1:ℤ) else 0) =
      (Nat.choose (side r p a).card k : ℤ) := by
  have he : (sets9 k).filter (fun s => ∀ i ∈ s, weighted r p i = a) =
      (side r p a).powersetCard k := by
    ext s
    rw [mem_filter,mem_sets9,mem_powersetCard]
    simp [side,Finset.subset_iff,and_comm]
  rw [← Finset.sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

theorem together_eq (r : J → W) (hp : p.1 ≠ p.2) {k : ℕ} (hk : 0 < k) :
    together r p k = (Nat.choose (side r p 1).card k : ℤ) + Nat.choose (side r p (-1)).card k := by
  rw [together,← side_total,← side_total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hne : s.Nonempty := card_pos.mp ((mem_sets9.mp hs).symm ▸ hk)
  have he : p ∈ mates r s ↔ Same s (weighted r p) := by
    rw [mate_mem,weighted_same,and_iff_right hp]
  simp only [he,Same]
  by_cases h : ∀ i ∈ s, weighted r p i = 1
  · obtain ⟨i,hi⟩ := hne
    have hn : ¬ ∀ i ∈ s, weighted r p i = -1 := fun h' =>
      (by decide : (1:ℤ) ≠ -1) ((h i hi).symm.trans (h' i hi))
    simp [hn]
  · simp [h]

theorem side_plus (r : J → W) (p : I × I) :
    (side r p 1).card + (side r p (-1)).card = 9 := by
  have he : side r p (-1) = univ.filter (fun i => ¬weighted r p i = 1) := by
    ext i
    simp only [side,mem_filter,mem_univ,true_and]
    rcases weighted_cases r p i with h|h <;> rw [h] <;> decide
  rw [he,side,Finset.card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem corr_side (r : J → W) (p : I × I) :
    corr r p = 9 - 2*((side r p (-1)).card : ℤ) := by
  have h := count_pm (weighted_cases r p) univ
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem corr_values (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (hp : p.1 ≠ p.2) :
    corr r p = -3 ∨ corr r p = 1 ∨ corr r p = 5 := by
  have he (i : J) : weighted r p i = u r i p.1 + u r i p.2 - 1 +
      4 * (if u r i p.1 = -1 ∧ u r i p.2 = -1 then 1 else 0) := by
    unfold weighted
    rcases u_cases r i p.1 with h|h <;> rcases u_cases r i p.2 with k|k <;> rw [h,k] <;> decide
  have hn : corr r p ≠ 9 := by
    intro h
    have hh : p ∈ mates r univ := by
      rw [mate_mem,← weighted_same, same_iff_sum (weighted_cases _ _),card_univ,Fintype.card_fin]
      exact ⟨hp,Or.inl h⟩
    rw [vanished hD hr (by rw [card_univ,Fintype.card_fin]; decide)] at hh
    exact Finset.notMem_empty _ hh
  have hc := corr_side r p
  have h1 := Finset.sum_congr (show (univ : Finset J) = univ from rfl) (fun i _ => he i)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,u_col hD hr hz,u_col hD hr hz,
    ← Finset.mul_sum,← Finset.sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h1
  change corr r p = _ at h1
  omega

/-
Off the diagonal the correlations are -3, 1 and 5. At these three
values a quadratic polynomial recovers a weighted difference of
six-set and seven-set counts. Diagonal pairs contribute zero.
-/
theorem pair_identity (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (p : I × I) :
    16 * (together r p 6 - 14 * together r p 7) =
      13 - 10 * corr r p - 3 * (corr r p)^2 + if p.1 = p.2 then 320 else 0 := by
  by_cases hp : p.1 = p.2
  · obtain ⟨j,k⟩ := p
    change j = k at hp
    subst k
    have he (l : ℕ) : together r (j,j) l = 0 := by simp [together,mate_mem]
    rw [he,he,corr_diag,if_pos rfl]
    decide
  · rw [if_neg hp,together_eq r hp (by decide),together_eq r hp (by decide)]
    have ha := side_plus r p
    have hb := corr_side r p
    rcases corr_values hD hr hz hp with h|h|h
    · rw [h,show (side r p 1).card = 3 by omega,show (side r p (-1)).card = 6 by omega]
      decide
    · rw [h,show (side r p 1).card = 5 by omega,show (side r p (-1)).card = 4 by omega]
      decide
    · rw [h,show (side r p 1).card = 7 by omega,show (side r p (-1)).card = 2 by omega]
      decide

theorem nine_count (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) :
    totalD r 6 - 14 * totalD r 7 = -384 := by
  have hd : (∑ p : I × I, if p.1 = p.2 then (320:ℤ) else 0) = 7680 := by
    rw [Fintype.sum_prod_type]
    norm_num [I]
  have he := Finset.sum_congr (show (univ : Finset (I × I)) = univ from rfl) fun p _ => pair_identity hD hr hz p
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    corr_total hD hr hz,corr_mass hD hr,hd] at he
  rw [sum_sub_distrib,← Finset.mul_sum,← total_together,← total_together,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin] at he
  omega

theorem nine_false (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) : False := by
  obtain ⟨r',ht,hz⟩ := orient_nine hD hr
  have h := lower_nine hD ht hv
  rw [nine_count hD ht hz] at h
  omega

theorem not_divisible (D : Submodule F W) (hD : DivCode D) : False := by
  have h := chosen_card hD
  rcases small_or_unique hD with h0|h2
  · obtain ⟨r,hr⟩ := take_full (D := D) (m := 8) (by omega)
    exact eight_false hD hr h0
  · obtain ⟨r,hr⟩ := take_full (D := D) (m := 9) (by omega)
    have hc : (ds D 4).card = 2 := h2
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (ds D 4).card by omega)
    exact nine_false hD hr hv

end
end Ternary23

theorem OMA.disproof : ¬ (type_of% @OMA.S_optimal_minimum_distance_nonbinary_linear_codes.main) := by
  rintro ⟨C,hd,hw⟩
  have h13 := Ternary23.Grid.exclude13 hd hw
  obtain ⟨D,hD⟩ := Ternary23.divisible_of_missing hd hw h13
  exact Ternary23.not_divisible D hD
