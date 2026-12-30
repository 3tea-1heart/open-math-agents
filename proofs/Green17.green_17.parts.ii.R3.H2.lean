import OMAReductions.R_Green17_green_17_parts_ii_R3
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
noncomputable section
section
open scoped BigOperators
namespace Green17
theorem sum_sq_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 2 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  let B := fun j => √(w j * b j)
  let C := fun j => √(w j * c j)
  have hB (j) (hj : j ∈ s) : B j ^ 2 = w j * b j := Real.sq_sqrt (mul_nonneg (hw j hj) (hb j hj))
  have hC (j) (hj : j ∈ s) : C j ^ 2 = w j * c j := Real.sq_sqrt (mul_nonneg (hw j hj) (hc j hj))
  have hloc : ∀ j ∈ s, w j * a j ≤ B j * C j := by
    intro j hj
    have hp : (w j * a j) ^ 2 ≤ (B j * C j) ^ 2 := by
      rw [mul_pow, mul_pow, hB j hj, hC j hj]
      calc
        _ ≤ w j ^ 2 * (b j * c j) := mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp
  have hn : 0 ≤ ∑ j ∈ s, w j * a j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (ha j hj)
  calc
    _ ≤ (∑ j ∈ s, B j * C j) ^ 2 := pow_le_pow_left₀ hn (Finset.sum_le_sum hloc) 2
    _ ≤ (∑ j ∈ s, B j ^ 2) * (∑ j ∈ s, C j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s B C
    _ = _ := by
      rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]
end Green17
end
section
open scoped BigOperators
namespace Green17
def maskWords {I S : Type*} [DecidableEq I] (m : Finset I) :
    (I → S) ≃ (({i : I // i ∈ m} → S) × ({i : I // i ∉ m} → S)) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun ab i := if h : i ∈ m then ab.1 ⟨i,h⟩ else ab.2 ⟨i,h⟩
  left_inv x := by funext i; by_cases h : i ∈ m <;> simp [h]
  right_inv ab := by apply Prod.ext <;> funext i <;> simp [i.2]
theorem maskWords_product_weight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : I → S) :
    (∏ i : {i : I // i ∈ m}, w i.1 ((maskWords m x).1 i)) *
      (∏ i : {i : I // i ∉ m}, w i.1 ((maskWords m x).2 i)) = ∏ i, w i (x i) := by
  simp only [maskWords, Equiv.coe_fn_mk]
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => w i (x i)) using 2;
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)
noncomputable def maskWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∈ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)
noncomputable def outsideWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∉ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)
def splitFn {I S : Type*} [DecidableEq I] (m : Finset I)
    (f : (I → S) → ℂ) (x : {i : I // i ∈ m} → S) (y : {i : I // i ∉ m} → S) : ℂ :=
  f ((maskWords m).symm (x,y))
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def finiteWeightedInner {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) : ℂ :=
  ∑ a, (w a : ℂ) * (f a * star (g a))
theorem finiteWeightedInner_self {A : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) :
    finiteWeightedInner w f f = ((∑ a, w a * ‖f a‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteWeightedInner
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem finiteWeightedInner_sum_mul {A J K : Type*} [Fintype A] [Fintype J] [Fintype K]
    (w : A → ℝ) (f : J → A → ℂ) (g : K → A → ℂ) (c : J → ℂ) (d : K → ℂ) :
    finiteWeightedInner w (fun a => ∑ j, c j * f j a) (fun a => ∑ k, d k * g k a) =
      ∑ j, ∑ k, c j * star (d k) * finiteWeightedInner w (f j) (g k) := by
  let H (a : A) (j : J) (k : K) :=
    (w a : ℂ) * ((c j * f j a) * star (d k * g k a))
  calc
    _ = ∑ a, ∑ j, ∑ k, H a j k := by
      unfold finiteWeightedInner
      apply Finset.sum_congr rfl
      intro a _
      rw [star_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, H]
    _ = ∑ j, ∑ a, ∑ k, H a j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, H a j k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold finiteWeightedInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [H, star_mul]
      ring
end Green17
end
section
open scoped BigOperators
namespace Green17
def wordReindex {I J S : Type*} (e : I ≃ J) : (I → S) ≃ (J → S) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun j => congrArg y (e.apply_symm_apply j)
@[simp] theorem wordReindex_apply {I J S : Type*} (e : I ≃ J) (x : I → S) (j : J) :
    wordReindex e x j = x (e.symm j) := rfl
@[simp] theorem wordReindex_symm_apply {I J S : Type*} (e : I ≃ J) (y : J → S) (i : I) :
    (wordReindex e).symm y i = y (e i) := rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def wordProductTest {I S : Type*} [Fintype I]
    (p : I → S → ℂ) (z : I → S) : ℂ :=
  ∏ i, p i (z i)
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem wordProductMass_total {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (h : ∀ i, ∑ a, w i a = 1) :
    (∑ x : I → S, ∏ i, w i (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => w i a)]
  simp [h]
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem finiteWeightedInner_rect_right {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f : A → B → ℂ) (p : A → ℂ) (q : B → ℂ) :
    finiteWeightedInner (fun x : A × B => u x.1 * v x.2)
      (fun x => f x.1 x.2) (fun x => p x.1 * q x.2) =
    finiteWeightedInner u (fun a => finiteWeightedInner v (f a) q) p := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring
theorem finiteWeightedInner_norm_sq_le_weightedSq {A : Type*} [Fintype A]
    (u : A → ℝ) (f p : A → ℂ) (hu : ∀ a, 0 ≤ u a) :
    ‖finiteWeightedInner u f p‖^2 ≤
      (∑ a, u a * ‖f a‖^2) * (∑ a, u a * ‖p a‖^2) := by
  have htri : ‖finiteWeightedInner u f p‖ ≤ ∑ a, u a * (‖f a‖ * ‖p a‖) := by
    unfold finiteWeightedInner
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu a)]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ u
    (fun a => ‖f a‖ * ‖p a‖) (fun a => ‖f a‖^2) (fun a => ‖p a‖^2)
    (fun a _ => hu a) (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ => sq_nonneg _) (fun a _ => sq_nonneg _)
    (fun a _ => by rw [mul_pow])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem weightedCorrelatedPacking_card {A J : Type*} [Fintype A] [Fintype J]
    (w : A → ℝ) (f : A → ℂ) (v : J → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1)
    (hcor : ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖)
    (hpair : ∀ i j, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ) :
    (Fintype.card J : ℝ) ≤ 1/(ε^2 - δ) := by
  classical
  let N : ℝ := Fintype.card J
  by_cases hN : N = 0
  · change N ≤ _
    rw [hN]
    positivity
  have hNp : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hN)
  let z (j : J) := finiteWeightedInner w f (v j)
  let c (j : J) := z j / (‖z j‖ : ℂ)
  let G (x : A) := ∑ j, c j * v j x
  have hzn (j : J) : 0 < ‖z j‖ := hε.trans_le (hcor j)
  have hco (j : J) : ‖c j‖ = 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hzn j)]
    exact div_self (hzn j).ne'
  have halign (j : J) : star (c j) * z j = (‖z j‖ : ℂ) := by
    have hn : (‖z j‖ : ℂ) ≠ 0 := by exact_mod_cast (hzn j).ne'
    dsimp [c]
    rw [map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hn).2
    rw [← Complex.ofReal_mul, ← pow_two, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hlin : finiteWeightedInner w f G = ∑ j, (‖z j‖ : ℂ) := by
    unfold finiteWeightedInner G
    simp only [star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← halign]
    unfold z finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [star_mul]
    ring
  have hlow : N*ε ≤ ‖finiteWeightedInner w f G‖ := by
    rw [hlin, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (z j))]
    simpa [N] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcor j))
  have hnG : 0 ≤ ∑ a, w a * ‖G a‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hupper : (∑ a, w a * ‖G a‖^2) ≤ N*(1+N*δ) := by
    have heq : (∑ a, w a * ‖G a‖^2) = ‖finiteWeightedInner w G G‖ := by
      rw [finiteWeightedInner_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnG]
    rw [heq]
    change ‖finiteWeightedInner w (fun a => ∑ j, c j * v j a) (fun a => ∑ j, c j * v j a)‖ ≤ _
    rw [finiteWeightedInner_sum_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ∑ j, ‖c i * star (c j) * finiteWeightedInner w (v i) (v j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : J, ∑ j : J, ((if i = j then (1:ℝ) else 0) + δ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, norm_star, hco, one_mul]
        by_cases hij : i = j
        · subst j
          rw [hunit]
          simp [hδ]
        · simpa [hij] using hpair i j hij
      _ = _ := by simp [Finset.sum_add_distrib,N]; ring
  have hcs := finiteWeightedInner_norm_sq_le_weightedSq w f G hw
  have hs : (N*ε)^2 ≤ N*(1+N*δ) := (pow_le_pow_left₀ (mul_nonneg hNp.le hε.le) hlow 2).trans
    (hcs.trans ((mul_le_of_le_one_left hnG hf).trans hupper))
  have hs' : N*(ε^2-δ) ≤ 1 := by
    by_contra bad
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge bad) hNp
    nlinarith only [hh, hs]
  exact (le_div_iff₀ (sub_pos.mpr hgap)).2 hs'
private theorem weightedOverlap_symm {A : Type*} [Fintype A] (w : A → ℝ) (f g : A → ℂ) :
    ‖finiteWeightedInner w f g‖ = ‖finiteWeightedInner w g f‖ := by
  have h : star (finiteWeightedInner w f g) = finiteWeightedInner w g f := by
    unfold finiteWeightedInner
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [star_mul, star_star, show ∀ r : ℝ, star (r : ℂ) = r from Complex.conj_ofReal]
    ring
  rw [← h, norm_star]
theorem weightedCorrelatedShortList {A T : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) (v : T → A → ℂ) (ε δ : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : (∑ a, w a * ‖f a‖^2) ≤ 1)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hgap : δ < ε^2)
    (hunit : ∀ j, finiteWeightedInner w (v j) (v j) = 1) :
    ∃ s : Finset T, (s.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      ∀ j, ε ≤ ‖finiteWeightedInner w f (v j)‖ →
        ∃ i ∈ s, δ ≤ ‖finiteWeightedInner w (v j) (v i)‖ := by
  classical
  let Good (s : Finset T) : Prop :=
    (∀ j ∈ s, ε ≤ ‖finiteWeightedInner w f (v j)‖) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖finiteWeightedInner w (v i) (v j)‖ ≤ δ)
  let B := 1/(ε^2-δ)
  have hcap (s : Finset T) (hs : Good s) : (s.card : ℝ) ≤ B := by
    have h := weightedCorrelatedPacking_card w f (fun j : s => v j) ε δ hw hf hε hδ hgap
      (fun j => hunit j) (fun j => hs.1 j j.property)
      (fun i j hne => hs.2 i i.property j j.property (fun h => hne (Subtype.ext h)))
    rwa [Fintype.card_coe] at h
  let feasible (n : ℕ) : Prop := ∃ s : Finset T, Good s ∧ s.card = n
  have hzero : feasible 0 := ⟨∅, by simp [Good], rfl⟩
  let m := Nat.findGreatest feasible ⌊B⌋₊
  obtain ⟨s,hs,hsm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s,hcap s hs,hs.1,?_⟩
  intro j hj
  by_cases hjs : j ∈ s
  · refine ⟨j,hjs,?_⟩
    rw [hunit,norm_one]
    apply hgap.le.trans
    have hx := finiteWeightedInner_norm_sq_le_weightedSq w f (v j) hw
    have hy : (∑ a, w a * ‖v j a‖^2) = 1 := by
      apply Complex.ofReal_injective
      rw [← finiteWeightedInner_self, hunit, Complex.ofReal_one]
    rw [hy,mul_one] at hx
    exact (pow_le_pow_left₀ hε.le hj 2).trans (hx.trans hf)
  · by_contra hbad
    have hsep (i : T) (hi : i ∈ s) : ‖finiteWeightedInner w (v j) (v i)‖ ≤ δ :=
      le_of_lt (lt_of_not_ge fun h => hbad ⟨i,hi,h⟩)
    have hinsert : Good (insert j s) := by
      constructor
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj
        · exact hs.1 i hi
      · intro i hi k hk hne
        rcases Finset.mem_insert.mp hi with hij | his
        · subst i
          rcases Finset.mem_insert.mp hk with hkj | hks
          · exact (hne hkj.symm).elim
          · exact hsep _ hks
        · rcases Finset.mem_insert.mp hk with hkj | hks
          · subst k
            rw [weightedOverlap_symm w (v i) (v j)]
            exact hsep _ his
          · exact hs.2 i his k hks hne
    have hn : (insert j s).card = m+1 := by rw [Finset.card_insert_of_notMem hjs,hsm]
    have hlimit := Nat.le_floor (hcap _ hinsert)
    rw [hn] at hlimit
    have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert j s,hinsert,hn⟩
    omega
end Green17
end
section
namespace Green17
abbrev Sym3 := Fin 3
def ternaryAtomSupport (x y z : Sym3) : Prop :=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)
instance (x y z : Sym3) : Decidable (ternaryAtomSupport x y z) :=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def productAtomMass {I L X Y : Type*} [Fintype I]
    (w : I → L → X → Y → ℝ) (l : I → L) (x : I → X) (y : I → Y) : ℝ :=
  ∏ i, w i (l i) (x i) (y i)
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def symUniform {I : Type*} : I → Sym3 → ℝ := fun _ _ => 1 / 3
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryBaseMass (y x z : Sym3) : ℝ :=
  if ternaryAtomSupport x y z then 1/6 else 0
end Green17
end
section
open scoped BigOperators
namespace Green17
def freezeOutside {I S : Type*} [DecidableEq I] (m : Finset I) (f : (I → S) → ℂ)
    (y : {i : I // i ∉ m} → S) (x : ↥m → S) : ℂ :=
  f ((maskWords m).symm (x,y))
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def tensorCorr {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ l, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y)
end Green17
end
section
open scoped BigOperators
namespace Green17
def maskSlice {I S : Type*} (p : I → Prop) [DecidablePred p]
    (f : (I → S) → ℂ) (z : {i : I // ¬p i} → S) (x : {i : I // p i} → S) : ℂ :=
  f fun i => if h : p i then x ⟨i,h⟩ else z ⟨i,h⟩
end Green17
end
section
open scoped BigOperators
namespace Green17
def maskKeepEquiv {I : Type*} (p q : I → Prop)
    (hpq : ∀ i, q i → p i) : {i : {j // p j} // q i.val} ≃ {i // q i} where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,hpq i.val i.property⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
def maskComposeOutside {I S : Type*} (p q : I → Prop) [DecidablePred p]
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    {i : I // ¬q i} → S :=
  fun i => if h : p i.val then b ⟨⟨i.val,h⟩,i.property⟩ else a ⟨i.val,h⟩
theorem maskSlice_nested {I S : Type*} (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (f : (I → S) → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S)
    (x : {i : I // q i} → S) :
    maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
      ((wordReindex (maskKeepEquiv p q hpq)).symm x) =
    maskSlice q f (maskComposeOutside p q a b) x := by
  unfold maskSlice
  congr 1
  funext i
  by_cases hp : p i
  · by_cases hq : q i
    · simp [hp,hq,maskKeepEquiv]
    · simp [hp,hq,maskComposeOutside]
  · have hq : ¬q i := fun h => hp (hpq i h)
    simp [hp,hq,maskComposeOutside]
end Green17
end
section
open scoped BigOperators
namespace Green17
def maskOutsideIndexEquiv {I : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    {i : I // ¬p i} ⊕ {i : {j // p j} // ¬q i.val} ≃ {i : I // ¬q i} where
  toFun := Sum.elim (fun i => ⟨i.val, fun h => i.property (hpq i.val h)⟩)
    (fun i => ⟨i.val.val,i.property⟩)
  invFun i := if h : p i.val then Sum.inr ⟨⟨i.val,h⟩,i.property⟩
    else Sum.inl ⟨i.val,h⟩
  left_inv i := by
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [i.val.property]
  right_inv i := by
    by_cases h : p i.val <;> simp [h]
def maskOutsideWordEquiv {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) ≃
      ({i : I // ¬q i} → S) :=
  (Equiv.sumArrowEquivProdArrow _ _ S).symm.trans (wordReindex (maskOutsideIndexEquiv p q hpq))
theorem maskOutsideWordEquiv_apply {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    maskOutsideWordEquiv p q hpq (a,b) = maskComposeOutside p q a b := by
  funext i
  by_cases h : p i.val <;>
    simp [maskOutsideWordEquiv, maskOutsideIndexEquiv, maskComposeOutside, h]
theorem maskOutside_sum_compose {I S R : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [CommSemiring R] (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → R) (F : ({i : I // ¬q i} → S) → R) :
    (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) =
      ∑ z : {i : I // ¬q i} → S, (∏ i, w i.val (z i)) * F z := by
  let E := maskOutsideIndexEquiv p q hpq
  let T : (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) → R := fun ab =>
    ((∏ i, w i.val (ab.1 i)) * (∏ i, w i.val.val (ab.2 i))) *
      F (maskComposeOutside p q ab.1 ab.2)
  have ht : (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) = ∑ ab, T ab := by
    rw [Fintype.sum_prod_type]
    simp only [T, Finset.mul_sum, mul_assoc]
  rw [ht]
  apply Fintype.sum_equiv (maskOutsideWordEquiv p q hpq)
  rintro ⟨a,b⟩
  rw [maskOutsideWordEquiv_apply]
  dsimp only [T]
  congr 1
  symm
  calc
    _ = ∏ j, w (E j).val (maskComposeOutside p q a b (E j)) := by
      apply Fintype.prod_equiv E.symm
      intro j
      simp
    _ = _ := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.property]
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.val.property]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
theorem productWord_sum_pushforward {I A B R : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]
    [CommSemiring R] (g : I → A → B) (u : I → A → R) (F : (I → B) → R) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => g i (a i))) =
      ∑ b : I → B, (∏ i, ∑ a : A, if g i a = b i then u i a else 0) * F b := by
  classical
  let T (a : I → A) (b : I → B) : R :=
    (if (fun i => g i (a i)) = b then ∏ i, u i (a i) else 0) * F b
  have h₁ (a : I → A) : (∏ i, u i (a i)) * F (fun i => g i (a i)) = ∑ b, T a b := by
    simp only [T, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [T, ← Finset.sum_mul]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (fun i => g i (a i)) = b
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    symm
    have H : ∃ i, g i (a i) ≠ b i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
abbrev BernoulliRestriction (I S : Type*) :=
  Σ k : I → Bool, {i : I // ¬k i = true} → S
noncomputable def bernoulliRestrictionMass {I S : Type*}
    [Fintype I] [DecidableEq I] (k : ℝ) (w : I → S → ℝ)
    (a : BernoulliRestriction I S) : ℝ :=
  (∏ i, if a.1 i then k else 1-k) * (∏ i, w i.val (a.2 i))
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
theorem finite_mass_ge_of_mean_ge {Z : Type*} [Fintype Z]
    (p X : Z → ℝ) {t M d : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (ht : 0 ≤ t) (hM : 0 < M) (hbound : ∀ z, X z ≤ M)
    (hmean : t + d ≤ ∑ z, p z * X z) :
    d / M ≤ ∑ z, if t ≤ X z then p z else 0 := by
  have hpt (z : Z) : p z * X z ≤ p z * t + M * (if t ≤ X z then p z else 0) := by
    split
    · have h₁ := mul_le_mul_of_nonneg_left (hbound z) (hp z)
      have h₂ := mul_nonneg (hp z) ht
      linarith
    · rename_i hz
      have h₁ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz)) (hp z)
      simpa using h₁
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpt z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul] at hh
  exact (div_le_iff₀ hM).2 (by linarith)
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def halfOutputMass {S : Type*} (w : S → ℝ) (k : ℝ) : Option S → ℝ
  | none => k
  | some a => (1-k) * w a
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
def optionOutsideLetter {S : Type*} (o : Option S) (h : ¬o.isNone = true) : S :=
  match o with
  | none => False.elim (h rfl)
  | some a => a
theorem optionOutsideLetter_of_some {S : Type*} {o : Option S} {a : S}
    (h : ¬o.isNone = true) (e : o = some a) : optionOutsideLetter o h = a := by
  subst o
  rfl
def restrictionAsOption {I S : Type*} (a : BernoulliRestriction I S) : I → Option S :=
  fun i => if h : a.1 i = true then none else some (a.2 ⟨i,h⟩)
def optionAsRestriction {I S : Type*} (o : I → Option S) : BernoulliRestriction I S :=
  ⟨fun i => (o i).isNone, fun i => optionOutsideLetter (o i.val) i.property⟩
theorem restrictionAsOption_optionAsRestriction {I S : Type*} (o : I → Option S) :
    restrictionAsOption (optionAsRestriction o) = o := by
  funext i
  cases h : o i with
  | none => simp [restrictionAsOption,optionAsRestriction,h]
  | some z =>
    have hn : ¬(o i).isNone = true := by simp [h]
    change (if hq : (o i).isNone = true then none else some (optionOutsideLetter (o i) hq)) = some z
    rw [dif_neg hn]
    exact congrArg some (optionOutsideLetter_of_some hn h)
theorem restrictionAsOption_injective {I S : Type*} :
    Function.Injective (restrictionAsOption (I := I) (S := S)) := by
  rintro ⟨b,z⟩ ⟨c,y⟩ H
  have hbc : b = c := by
    funext i
    have h := congrArg Option.isNone (congrFun H i)
    cases hb : b i <;> cases hc : c i <;> simp_all [restrictionAsOption]
  subst c
  have hzy : z = y := by
    funext i
    have h := congrFun H i.val
    simpa [restrictionAsOption,i.property] using h
  subst y
  rfl
def optionRestrictionEquiv (I S : Type*) : (I → Option S) ≃ BernoulliRestriction I S where
  toFun := optionAsRestriction
  invFun := restrictionAsOption
  left_inv := restrictionAsOption_optionAsRestriction
  right_inv _ := restrictionAsOption_injective (restrictionAsOption_optionAsRestriction _)
theorem halfOutputMass_restrictionAsOption {I S : Type*}
    [Fintype I] [DecidableEq I] (w : I → S → ℝ) (k : ℝ) (a : BernoulliRestriction I S) :
    (∏ i, halfOutputMass (w i) k (restrictionAsOption a i)) =
      bernoulliRestrictionMass k w a := by
  let E := Equiv.sumCompl (fun i : I => a.1 i = true)
  let v (i : I) := if h : a.1 i = true then 1 else w i (a.2 ⟨i,h⟩)
  have H : (∏ i, v i) = ∏ j : {i : I // ¬a.1 i = true}, w j.val (a.2 j) := by
    rw [Fintype.prod_equiv E.symm _ (fun j => v (E j)) (fun i => by simp), Fintype.prod_sum_type]
    have h₁ (i : {i : I // a.1 i = true}) : v (E (Sum.inl i)) = 1 := by
      simp [v,E,i.property]
    have h₂ (i : {i : I // ¬a.1 i = true}) : v (E (Sum.inr i)) = w i.val (a.2 i) := by
      simp [v,E,i.property]
    simp only [h₁,h₂,Finset.prod_const_one,one_mul]
  rw [bernoulliRestrictionMass, ← H, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : a.1 i = true <;> simp [restrictionAsOption,halfOutputMass,v,h]
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem productWord_sum_marginal {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (p : I → Prop) [DecidablePred p]
    (u : I → A → ℝ) (h1 : ∀ i, ∑ a, u i a = 1) (F : ({i // p i} → A) → ℝ) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => a i.val)) =
      ∑ b : {i // p i} → A, (∏ i, u i.val (b i)) * F b := by
  let e := Equiv.sumCompl p
  let T := (wordReindex e).symm.trans (Equiv.sumArrowEquivProdArrow {i // p i} {i // ¬p i} A)
  let G (bc : ({i // p i} → A) × ({i // ¬p i} → A)) :=
    ((∏ i, u i.val (bc.1 i)) * (∏ i, u i.val (bc.2 i))) * F bc.1
  have hprod (a : I → A) :
      (∏ i, u i (a i)) = ∏ j : {i // p i} ⊕ {i // ¬p i}, u (e j) (a (e j)) := by
    exact Fintype.prod_equiv e.symm _ _ (fun i => by simp)
  rw [Fintype.sum_equiv T _ G (fun a => by
    rw [hprod, Fintype.prod_sum_type]
    rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hmass := wordProductMass_total (fun i : {i // ¬p i} => u i.val) (fun i => h1 i.val)
  calc
    _ = ((∏ i : {i // p i}, u i.val (b i)) * F b) *
        ∑ c : {i // ¬p i} → A, ∏ i, u i.val (c i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold G
      ring
    _ = _ := by rw [hmass, mul_one]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
def hasWordUnitPhaseOverlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (δ : ℝ) : Prop :=
  ∃ q : I → S → ℂ, (∀ i x, ‖q i x‖ = 1) ∧
    δ ≤ ‖finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest q)‖
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def phaseFreezeScore {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) : ℝ :=
  ‖finiteWeightedInner (maskWeight m w) (freezeOutside m f a)
    (wordProductTest (fun i : ↥m => P i.val))‖
theorem phaseFreezeScore_sum_ge_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hP : ∀ i a, ‖P i a‖ = 1) :
    ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖ ≤
       ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a * phaseFreezeScore m w f P a := by
  let A := {i : I // i ∉ m} → S
  let X := ↥m → S
  let U : A → ℝ := outsideWeight m w
  let W : X → ℝ := maskWeight m w
  let G (a : A) (x : X) := freezeOutside m f a x
  let L : A → ℂ := wordProductTest (fun i : {i : I // i ∉ m} => P i.val)
  let Q : X → ℂ := wordProductTest (fun i : ↥m => P i.val)
  have hsplit (x : I → S) :
      wordProductTest P x = L (maskWords m x).2 * Q (maskWords m x).1 := by
    have H := Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => P i (x i))
    simp only [L,Q,wordProductTest,maskWords,Equiv.coe_fn_mk]
    rw [mul_comm]
    convert H.symm using 2
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)
  have hcor : finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P) =
      finiteWeightedInner (fun z : A × X => U z.1 * W z.2)
        (fun z => G z.1 z.2) (fun z => L z.1 * Q z.2) := by
    unfold finiteWeightedInner
    apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
    intro x
    change _ = ((U (maskWords m x).2 * W (maskWords m x).1 : ℝ):ℂ) *
      (f ((maskWords m).symm ((maskWords m x).1,(maskWords m x).2)) *
        star (L (maskWords m x).2 * Q (maskWords m x).1))
    rw [hsplit,mul_comm (U _)]
    change _ = ((maskWeight m w ((maskWords m x).1) *
      outsideWeight m w ((maskWords m x).2) : ℝ):ℂ) * _
    rw [show maskWeight m w ((maskWords m x).1) * outsideWeight m w ((maskWords m x).2) =
      ∏ i, w i (x i) from maskWords_product_weight m w x]
    rw [Prod.eta,Equiv.symm_apply_apply]
  rw [hcor,finiteWeightedInner_rect_right U W G L Q]
  unfold finiteWeightedInner
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  have hU : 0 ≤ U a := Finset.prod_nonneg fun _ _ => hw _ _
  have hL : ‖L a‖ = 1 := by simp [L,wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU,norm_star,hL,mul_one]
  rfl
theorem phaseFreezeScore_le_one {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (a : {i : I // i ∉ m} → S) : phaseFreezeScore m w f P a ≤ 1 := by
  unfold phaseFreezeScore finiteWeightedInner
  refine (norm_sum_le _ _).trans ?_
  have hmass : ∑ x : ↥m → S, maskWeight m w x = 1 :=
    wordProductMass_total (fun i : ↥m => w i.val) (fun i => hw1 i.val)
  rw [← hmass]
  apply Finset.sum_le_sum
  intro x _
  have hw' : 0 ≤ maskWeight m w x := Finset.prod_nonneg fun i _ => hw i.val (x i)
  have hp : ‖wordProductTest (fun i : ↥m => P i.val) x‖ = 1 := by
    simp [wordProductTest,norm_prod,hP]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw',norm_star,hp,mul_one]
  exact mul_le_of_le_one_right hw' (hf _)
theorem fixedMask_phaseOverlap_persistence {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i a, ‖P i a‖ = 1)
    (hcor : ε ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest P)‖) :
    ε/2 ≤ ∑ a : {i : I // i ∉ m} → S,
      if ε/2 ≤ phaseFreezeScore m w f P a then outsideWeight m w a else 0 := by
  have H := finite_mass_ge_of_mean_ge (outsideWeight m w) (phaseFreezeScore m w f P)
    (t := ε/2) (M := 1) (d := ε/2)
    (fun a => Finset.prod_nonneg fun i _ => hw i.val (a i))
    (wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val))
    (by positivity) (by norm_num) (phaseFreezeScore_le_one m w f P hw hw1 hf hP)
    (by rw [show ε/2+ε/2=ε by ring]; exact hcor.trans (phaseFreezeScore_sum_ge_overlap m w f P hw hP))
  simpa only [div_one] using H
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
noncomputable def phaseSliceScore (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) : ℝ :=
  ‖finiteWeightedInner (fun x : {i : I // p i} → S => ∏ i, w i.val (x i))
    (maskSlice p f a) (wordProductTest (fun i : {i : I // p i} => P i.val))‖
omit [Fintype I] [Fintype S] in
theorem maskSlice_finite_eq (m : Finset I) (f : (I → S) → ℂ)
    (z : {i : I // i ∉ m} → S) :
    maskSlice (fun i => i ∈ m) f z = freezeOutside m f z := by
  funext x
  rfl
theorem phaseSliceScore_finite_eq (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P : I → S → ℂ) (z : {i : I // i ∉ m} → S) :
    phaseSliceScore (fun i => i ∈ m) w f P z = phaseFreezeScore m w f P z := by
  unfold phaseSliceScore phaseFreezeScore
  rw [maskSlice_finite_eq]
  have he : Subtype.fintype (fun i : I => i ∈ m) = Finset.Subtype.fintype m := Subsingleton.elim _ _
  rw [he]
  unfold maskWeight
  rfl
theorem reindex_nested_phase_slice (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    phaseSliceScore (fun i : {i // p i} => q i.val) (fun i => w i.val)
      (maskSlice p f a) (fun i => P i.val) b =
    phaseSliceScore q w f P (maskComposeOutside p q a b) := by
  unfold phaseSliceScore
  congr 1
  unfold finiteWeightedInner
  let E := maskKeepEquiv p q hpq
  refine Fintype.sum_equiv (wordReindex E) _ _ ?_
  intro x
  have hx := maskSlice_nested p q hpq f a b (wordReindex E x)
  change maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
    ((wordReindex E).symm (wordReindex E x)) = _ at hx
  rw [Equiv.symm_apply_apply] at hx
  rw [hx]
  have hw : (∏ i, w i.val.val (x i)) =
      ∏ i : {i // q i}, w i.val (wordReindex E x i) := by
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  have hP : wordProductTest (fun i : {i : {j // p j} // q i.val} => P i.val.val) x =
      wordProductTest (fun i : {i // q i} => P i.val) (wordReindex E x) := by
    unfold wordProductTest
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  dsimp only
  rw [hw,hP]
theorem phaseSliceScore_congr_restrict (p q : I → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q]
    (he : ∀ i, p i ↔ q i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) :
    phaseSliceScore p w f P a = phaseSliceScore q w f P
      (wordReindex (Equiv.subtypeEquivRight (fun i => not_congr (he i))) a) := by
  have heq : p = q := funext fun i => propext (he i)
  subst q
  have hd : dq = dp := Subsingleton.elim _ _
  subst dq
  rfl
theorem nested_phase_persistence (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    ε/2 ≤ ∑ b : {i : ↥m // i.val ∉ k} → S,
      if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
      then ∏ i, w i.val.val (b i) else 0 := by
  let A := ↥m
  let : Fintype A := Subtype.fintype (fun i : I => i ∈ m)
  let k' : Finset A := Finset.univ.filter (fun i => i.val ∈ k)
  have hcor' : ε ≤ ‖finiteWeightedInner (fun x : A → S => ∏ i, w i.val (x i))
      (maskSlice (fun i => i ∈ m) f a) (wordProductTest (fun i : A => P i.val))‖ := by
    unfold phaseSliceScore at hcor
    exact hcor
  have hh := fixedMask_phaseOverlap_persistence k' (fun i : A => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) ε hε
    (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _) (fun i => hP i.val) hcor'
  let hk (i : A) : i.val ∈ k ↔ i ∈ k' := by simp [k']
  let e : {i : A // i.val ∉ k} ≃ {i : A // i ∉ k'} :=
    Equiv.subtypeEquivRight (fun i => not_congr (hk i))
  apply hh.trans_eq
  refine Fintype.sum_equiv (wordReindex e).symm _ _ ?_
  intro b
  let b' := (wordReindex e).symm b
  have hb (i : {i : A // i.val ∉ k}) : b (e i) = b' i := rfl
  have hμ : outsideWeight k' (fun i : A => w i.val) b = ∏ i, w i.val.val (b' i) := by
    unfold outsideWeight
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  have hn := reindex_nested_phase_slice (fun i => i ∈ m) (fun i => i ∈ k)
    (fun _ h => hkm h) w f P a b'
  have he := phaseSliceScore_congr_restrict (fun i : A => i.val ∈ k) (fun i : A => i ∈ k') hk
    (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) b'
  change _ = phaseSliceScore (fun i : A => i ∈ k') (fun i => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i => P i.val) (wordReindex e b') at he
  rw [show wordReindex e b' = b from (wordReindex e).apply_symm_apply b,
    phaseSliceScore_finite_eq] at he
  have he' : phaseFreezeScore k' (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a)
    (fun i : A => P i.val) b = phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b') := he.symm.trans hn
  by_cases h : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b')
  · have h' := he'.symm ▸ h
    rw [if_pos h',if_pos h]
    exact hμ
  · have h' := he'.symm ▸ h
    rw [if_neg h',if_neg h]
end Green17
end
section
open scoped BigOperators
namespace Green17
def canonicalPhase {S : Type*} (σ : S) (P : S → ℂ) (a : S) : ℂ := P a * star (P σ)
theorem canonicalPhase_norm {S : Type*} (σ : S) (P : S → ℂ) (hP : ∀ a, ‖P a‖ = 1) (a : S) :
    ‖canonicalPhase σ P a‖ = 1 := by simp [canonicalPhase,hP]
theorem canonicalPhase_reference {S : Type*} (σ : S) (P : S → ℂ) (hP : ‖P σ‖ = 1) :
    canonicalPhase σ P σ = 1 := by
  rw [canonicalPhase,Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hP]
  norm_num
private theorem unitPhase_weighted_variance {S : Type*} [Fintype S]
    (p : S → ℝ) (z : S → ℂ) (hp1 : ∑ a, p a = 1) (hz : ∀ a, ‖z a‖ = 1) :
    (∑ a, ∑ b, p a * p b * ‖z a-z b‖^2) =
      2*(1-‖∑ a, (p a:ℂ)*z a‖^2) := by
  let U := ∑ a, (p a:ℂ)*z a
  have hpoint (a b : S) : ‖z a-z b‖^2 = 2-2*(z a*star (z b)).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
      hz a,hz b]
    norm_num
  have hs : (∑ a, ∑ b, p a*p b*(z a*star (z b)).re) = ‖U‖^2 := by
    rw [Complex.sq_norm]
    have he : U * star U = (Complex.normSq U : ℂ) := Complex.mul_conj U
    have hRe := congrArg Complex.re he
    change (U * star U).re = _ at hRe
    rw [Complex.ofReal_re] at hRe
    rw [← hRe]
    unfold U
    rw [star_sum,Finset.sum_mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hstar : star (p b : ℂ) = (p b : ℂ) := Complex.conj_ofReal _
    rw [star_mul,hstar,show (p a : ℂ)*z a*(star (z b)*(p b:ℂ)) =
      ((p a*p b:ℝ):ℂ)*(z a*star (z b)) by push_cast; ring, Complex.re_ofReal_mul]
  calc
    _ = ∑ a, ∑ b, (2*(p a*p b)-2*(p a*p b*(z a*star (z b)).re)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hpoint]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hp1, mul_one]
      dsimp [U]; ring
theorem canonicalPhase_deficit {S : Type*} [Fintype S]
    (p : S → ℝ) (σ : S) (P Q : S → ℂ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hP : ∀ a, ‖P a‖ = 1) (hQ : ∀ a, ‖Q a‖ = 1) :
    p σ / 4 * (∑ a, p a * ‖canonicalPhase σ P a-canonicalPhase σ Q a‖^2) ≤
      1-‖(∑ a, (p a : ℂ) * (P a * star (Q a)))‖ := by
  classical
  let P' := canonicalPhase σ P
  let Q' := canonicalPhase σ Q
  let z (a : S) := P' a * star (Q' a)
  have hnP (a : S) : ‖P' a‖ = 1 := canonicalPhase_norm σ P hP a
  have hnQ (a : S) : ‖Q' a‖ = 1 := canonicalPhase_norm σ Q hQ a
  have hz (a : S) : ‖z a‖ = 1 := by simp [z,hnP,hnQ]
  have hzσ : z σ = 1 := by
    dsimp only [z,P',Q']
    rw [canonicalPhase_reference σ P (hP σ),canonicalPhase_reference σ Q (hQ σ)]
    simp
  let U := ‖∑ a, (p a:ℂ)*z a‖
  have hU : U ≤ 1 := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),hz,hp1]
  have hrow (a : S) : ‖z a-z σ‖ = ‖P' a-Q' a‖ := by
    have hq : Q' a * star (Q' a) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hnQ]
      norm_num
    rw [hzσ,show z a - 1 = (P' a-Q' a)*star (Q' a) by dsimp only [z]; rw [sub_mul,hq]]
    simp [hnQ]
  have hh : p σ * (∑ a, p a*‖P' a-Q' a‖^2) ≤ 2*(1-U^2) := by
    rw [← unitPhase_weighted_variance p z hp1 hz,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← hrow,← mul_assoc,mul_comm (p σ)]
    exact Finset.single_le_sum (f := fun b => p a*p b*‖z a-z b‖^2)
      (fun b _ => mul_nonneg (mul_nonneg (hp a) (hp b)) (sq_nonneg _)) (Finset.mem_univ σ)
  have hu_eq : U = ‖(∑ a, (p a : ℂ) * (P a * star (Q a)))‖ := by
    let c := star (P σ) * Q σ
    have hc : ‖c‖ = 1 := by simp [c,hP,hQ]
    have hc' : (∑ a, (p a:ℂ)*z a) = c * (∑ a, (p a : ℂ) * (P a * star (Q a))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [c,z,P',Q',canonicalPhase,star_mul,star_star]
      ring
    simp only [U,hc',norm_mul,hc,one_mul]
  rw [← hu_eq]
  change p σ / 4 * (∑ a, p a * ‖P' a-Q' a‖^2) ≤ 1-U
  nlinarith [sq_nonneg (U-1)]
noncomputable def canonicalPhaseDistanceSq {I S : Type*} [Fintype I] [Fintype S]
    (σ : S) (P Q : I → S → ℂ) : ℝ :=
  ∑ i, ∑ a, ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2
theorem phaseProductOverlap_factor {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (p : I → S → ℝ) (P Q : I → S → ℂ) :
    ‖∑ x : I → S, ((∏ i, p i (x i) : ℝ):ℂ) *
      ((∏ i, P i (x i)) * star (∏ i, Q i (x i)))‖ =
      ∏ i, ‖∑ a, (p i a:ℂ)*(P i a*star (Q i a))‖ := by
  rw [← norm_prod, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.ofReal_prod,star_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
theorem phaseProductOverlap_le_exp_canonicalDistanceSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (δ : ℝ) (σ : S) (p : I → S → ℝ) (P Q : I → S → ℂ)
    (hδ : 0 ≤ δ) (hp : ∀ i a, δ ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hP : ∀ i a, ‖P i a‖ = 1) (hQ : ∀ i a, ‖Q i a‖ = 1) :
    ‖∑ x : I → S, ((∏ i, p i (x i) : ℝ):ℂ) *
      ((∏ i, P i (x i)) * star (∏ i, Q i (x i)))‖ ≤
      Real.exp (-(δ^2/4)*canonicalPhaseDistanceSq σ P Q) := by
  rw [phaseProductOverlap_factor]
  let D (i : I) := ∑ a, ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2
  have hh (i : I) :
      ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ ≤ Real.exp (-(δ^2/4)*D i) := by
    have h := canonicalPhase_deficit (p i) σ (P i) (Q i) (fun a => hδ.trans (hp i a))
      (hp1 i) (hP i) (hQ i)
    have hs : δ * D i ≤ ∑ a, p i a * ‖canonicalPhase σ (P i) a-canonicalPhase σ (Q i) a‖^2 := by
      unfold D
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hp i a) (sq_nonneg _)
    have hD : 0 ≤ D i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL := mul_le_mul (div_le_div_of_nonneg_right (hp i σ) (by norm_num : (0:ℝ) ≤ 4))
      hs (mul_nonneg hδ hD) (by linarith [hp i σ])
    have Hd : (δ^2/4)*D i ≤ 1 - ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ :=
      (show (δ^2/4)*D i = (δ/4)*(δ*D i) by ring).le.trans (hL.trans h)
    refine (show ‖∑ a, (p i a : ℂ)*(P i a*star (Q i a))‖ ≤ 1-(δ^2/4)*D i
      by linarith).trans ?_
    calc
      _ = -(δ^2/4*D i)+1 := by ring
      _ ≤ Real.exp (-(δ^2/4*D i)) := Real.add_one_le_exp _
      _ = _ := by congr 1; ring
  calc
    _ ≤ ∏ i, Real.exp (-(δ^2/4)*D i) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hh i)
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      rfl
private theorem unitNorm_distance_formula {S : Type*} [Fintype S]
    (p : S → ℝ) (P Q : S → ℂ) (hp1 : ∑ a, p a = 1)
    (hP : ∀ a, ‖P a‖ = 1) (hQ : ∀ a, ‖Q a‖ = 1) :
    (∑ a, p a * ‖P a-Q a‖^2) = 2*(1-(∑ a, (p a:ℂ)*(P a*star (Q a))).re) := by
  have h (a : S) : ‖P a-Q a‖^2 = 2-2*(P a*star (Q a)).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,hP,hQ]
    norm_num
  calc
    _ = 2*(∑ a, p a) - 2*(∑ a, p a*(P a*star (Q a)).re) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,h]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [hp1,Complex.re_sum]
      simp only [Complex.re_ofReal_mul]
      ring
private theorem product_one_sub_le_sum {I : Type*} [Fintype I]
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    1-(∏ i, r i) ≤ ∑ i, (1-r i) := by
  classical
  have h (s : Finset I) : 1-(∏ i ∈ s, r i) ≤ ∑ i ∈ s, (1-r i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have hnon : 0 ≤ 1-(∏ j ∈ s, r j) := sub_nonneg.mpr
        (Finset.prod_le_one (fun j _ => hr j) (fun j _ => hr1 j))
      have hmul := mul_le_of_le_one_left hnon (hr1 i)
      linarith
  exact h Finset.univ
private theorem phase_modulus_align (z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hn : ‖z‖ ≠ 0 := by simpa using h
  refine ⟨star z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hn]
  · have he : (star z / (‖z‖:ℂ))*z = (‖z‖:ℂ) := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (by exact_mod_cast hn)).2
      rw [← Complex.ofReal_mul, ← pow_two, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      rfl
    rw [he,Complex.ofReal_re]
theorem canonicalPhase_product_distance_le {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (σ : S) (p : I → S → ℝ) (P Q : I → S → ℂ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hP : ∀ i a, ‖P i a‖ = 1) (hQ : ∀ i a, ‖Q i a‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∑ x : I → S, (∏ i, p i (x i)) *
        ‖c*(∏ i, canonicalPhase σ (P i) (x i)) - ∏ i, canonicalPhase σ (Q i) (x i)‖^2) ≤
        canonicalPhaseDistanceSq σ P Q := by
  let P' (i : I) := canonicalPhase σ (P i)
  let Q' (i : I) := canonicalPhase σ (Q i)
  let W (x : I → S) := ∏ i, p i (x i)
  let F (x : I → S) := ∏ i, P' i (x i)
  let G (x : I → S) := ∏ i, Q' i (x i)
  let z := ∑ x, (W x:ℂ)*(F x*star (G x))
  let z' (i : I) := ∑ a, (p i a:ℂ)*(P' i a*star (Q' i a))
  have hP' (i : I) (a : S) : ‖P' i a‖ = 1 := canonicalPhase_norm σ (P i) (hP i) a
  have hQ' (i : I) (a : S) : ‖Q' i a‖ = 1 := canonicalPhase_norm σ (Q i) (hQ i) a
  have hW : ∑ x, W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    simp [hp1]
  obtain ⟨c,hc,hcz⟩ := phase_modulus_align z
  refine ⟨c,hc,?_⟩
  change (∑ x, W x * ‖c*F x-G x‖^2) ≤ _
  have hform := unitNorm_distance_formula W (fun x => c*F x) G hW
    (fun x => by simp [F,hc,hP']) (fun x => by simp [G,hQ'])
  rw [hform]
  have hcz' : (∑ a, (W a:ℂ)*(c*F a*star (G a))) = c*z := by
    unfold z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcz',hcz]
  have hfact : ‖z‖ = ∏ i, ‖z' i‖ := phaseProductOverlap_factor p P' Q'
  rw [hfact]
  have hn (i : I) : ‖z' i‖ ≤ 1 := by
    unfold z'
    refine (norm_sum_le _ _).trans_eq ?_
    simp [hP',hQ',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i _),hp1]
  have hrow (i : I) : 2*(1-‖z' i‖) ≤ ∑ a, ‖P' i a-Q' i a‖^2 := by
    calc
      _ ≤ 2*(1-(z' i).re) := by linarith [Complex.re_le_norm (z' i)]
      _ = ∑ a, p i a*‖P' i a-Q' i a‖^2 :=
        (unitNorm_distance_formula (p i) (P' i) (Q' i) (hp1 i) (hP' i) (hQ' i)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have hpa : p i a ≤ 1 := by
          rw [← hp1 i]
          exact Finset.single_le_sum (fun a _ => hp i a) (Finset.mem_univ a)
        exact mul_le_of_le_one_left (sq_nonneg _) hpa
  have hb := product_one_sub_le_sum (fun i => ‖z' i‖) (fun _ => norm_nonneg _) hn
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hrow i
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
abbrev UnitPhaseWord (I S : Type*) := {P : I → S → ℂ // ∀ i a, ‖P i a‖ = 1}
theorem phase_canonical_distance_le_of_overlap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η δ : ℝ) (σ : S) (w : I → S → ℝ) (P Q : UnitPhaseWord I S)
    (hη : 0 < η) (hδ : 0 < δ) (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (h : δ ≤ ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
      (wordProductTest P.val) (wordProductTest Q.val)‖) :
    canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ / (η^2/4) := by
  have hh := phaseProductOverlap_le_exp_canonicalDistanceSq η σ w P.val Q.val
    hη.le hw hw1 P.property Q.property
  have H : δ ≤ Real.exp (-(η^2/4)*canonicalPhaseDistanceSq σ P.val Q.val) := h.trans hh
  have H' := Real.log_le_log hδ H
  rw [Real.log_exp] at H'
  apply (le_div_iff₀ (by positivity : 0 < η^2/4)).2
  linarith
theorem exists_local_phase_shortlist {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i a, η ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let μ (x : I → S) := ∏ i, w i (x i)
    let cor (Q : UnitPhaseWord I S) := ‖finiteWeightedInner μ f (wordProductTest Q.val)‖
    ∃ L : Finset (UnitPhaseWord I S), (L.card : ℝ) ≤ 1/(ε^2-δ) ∧
      (∀ Q ∈ L, ε ≤ cor Q) ∧
      (∀ P, ε ≤ cor P → ∃ Q ∈ L, canonicalPhaseDistanceSq σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  let μ (x : I → S) := ∏ i, w i (x i)
  have hμ (x : I → S) : 0 ≤ μ x := Finset.prod_nonneg fun i _ => hη.le.trans (hw i (x i))
  have hμ1 : ∑ x, μ x = 1 := wordProductMass_total w hw1
  have hf' : ∑ x, μ x * ‖f x‖^2 ≤ 1 := by
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hμ x)
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hu (Q : UnitPhaseWord I S) :
      finiteWeightedInner μ (wordProductTest Q.val) (wordProductTest Q.val) = 1 := by
    rw [finiteWeightedInner_self]
    have hn (x : I → S) : ‖wordProductTest Q.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,Q.property]
    simp only [hn,one_pow,mul_one,hμ1,Complex.ofReal_one]
  obtain ⟨L,hL,hLc,hcov⟩ := weightedCorrelatedShortList μ f
    (fun P : UnitPhaseWord I S => wordProductTest P.val) ε δ hμ hf' hε hδ.le hgap hu
  refine ⟨L,hL,hLc,?_⟩
  intro P hP
  obtain ⟨Q,hQ,ho⟩ := hcov P hP
  exact ⟨Q,hQ,phase_canonical_distance_le_of_overlap η δ σ w P Q hη hδ hw hw1 ho⟩
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
noncomputable def maskedPhaseDistance (m : Finset I) (σ : S)
    (P Q : I → S → ℂ) : ℝ :=
  ∑ i ∈ m, ∑ s, ‖canonicalPhase σ (P i) s-canonicalPhase σ (Q i) s‖^2
theorem maskedPhaseDistance_mono {m k : Finset I} (h : k ⊆ m) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance k σ P Q ≤ maskedPhaseDistance m σ P Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
noncomputable def frequentPhaseMass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ) : ℝ :=
  ∑ a : {i : I // i ∉ m} → S,
    if ∃ Q : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧
      maskedPhaseDistance m σ P Q.val ≤ K then ∏ i, w i.val (a i) else 0
set_option maxHeartbeats 800000 in
theorem frequentPhaseMass_child (m k : Finset I) (hk : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) (ε K : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    frequentPhaseMass m σ w f P ε K * (ε/2) ≤ frequentPhaseMass k σ w f P (ε/2) K := by
  let A := {i : I // i ∉ m} → S
  let M := {j : I // j ∈ m}
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let Z := {i : I // i ∉ k} → S
  let Pa (a : A) := ∃ Q : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a ∧ maskedPhaseDistance m σ P Q.val ≤ K
  let Pc (z : Z) := ∃ Q : UnitPhaseWord I S,
    ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val z ∧ maskedPhaseDistance k σ P Q.val ≤ K
  let c (a : A) (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : B) := ∏ i, w i.val.val (b i)
  have hμ (a : A) : 0 ≤ μ a := Finset.prod_nonneg fun i _ => hw i.val (a i)
  have hν (b : B) : 0 ≤ ν b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hcond (a : A) :
      (if Pa a then ε/2 else 0) ≤ ∑ b : B, if Pc (c a b) then ν b else 0 := by
    by_cases h : Pa a
    · obtain ⟨Q,hQ,hD⟩ := h
      rw [if_pos (show Pa a from ⟨Q,hQ,hD⟩)]
      have H := nested_phase_persistence m k hk w f Q.val a ε hε hw hw1 hf Q.property hQ
      refine H.trans (Finset.sum_le_sum ?_)
      intro b _
      by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f Q.val (c a b)
      · have hC : Pc (c a b) := ⟨Q,hb,(maskedPhaseDistance_mono hk σ P Q.val).trans hD⟩
        simp [hb,hC,c,ν]
        apply le_of_eq
        apply Finset.prod_congr
        · ext x
          simp
        · intro x _
          rfl
      · simpa only [c,ν,if_neg hb] using
          (show 0 ≤ if Pc (c a b) then ν b else 0 from by split <;> simp [hν])
    · rw [if_neg h]
      exact Finset.sum_nonneg fun b _ => by split <;> simp [hν]
  calc
    _ = ∑ a : A, μ a * (if Pa a then ε/2 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : Pa a <;> simp [Pa,μ] at ha ⊢ <;> simp [ha]
    _ ≤ ∑ a : A, μ a * (∑ b : B, if Pc (c a b) then ν b else 0) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond a) (hμ a)
    _ = _ := by
      have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hk h)
        w (fun z => if Pc z then (1:ℝ) else 0)
      simp only [mul_ite,mul_one,mul_zero] at H
      unfold frequentPhaseMass
      exact H
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def finiteSubsetMass {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A, μ x
noncomputable def finitePairEventMass {X : Type*} [Fintype X]
    (ν : X × X → ℝ) (A : X × X → Prop) : ℝ :=
  ∑ x : X × X, if A x then ν x else 0
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace WeightedWitnessNet
open Classical
variable {T Z : Type*} [Fintype Z]
noncomputable def witnessSet (witness : T → Z → Prop) (a : T) : Finset Z :=
  Finset.univ.filter (witness a)
theorem packed_card (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (c : Finset T) (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B)
    (hm : ∀ a ∈ c, q ≤ finiteSubsetMass μ (S a))
    (hpair : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)) :
    (c.card : ℝ) ≤ B/q := by
  apply (le_div_iff₀ hq).2
  calc
    _ = ∑ _a ∈ c, q := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ c, finiteSubsetMass μ (S a) := Finset.sum_le_sum hm
    _ = ∑ z ∈ c.biUnion S, μ z := by
      symm
      exact Finset.sum_biUnion (fun a ha b hb h => hpair a ha b hb h)
    _ ≤ ∑ z, μ z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hμ z)
    _ ≤ B := hB
theorem exists_maximal_witness_net (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B) :
    ∃ c : Finset T, (c.card : ℝ) ≤ B/q ∧
      (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
      ∀ a, q ≤ finiteSubsetMass μ (S a) →
        ∃ b ∈ c, ∃ z, z ∈ S a ∧ z ∈ S b := by
  let Good (c : Finset T) := (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
    ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)
  have cap (c : Finset T) (hc : Good c) := packed_card μ S q B c hμ hq hB hc.1 hc.2
  let feasible (n : ℕ) := ∃ c, Good c ∧ (c : Finset T).card = n
  have hz : feasible 0 := ⟨∅,by simp [Good],rfl⟩
  let m := Nat.findGreatest feasible ⌊B/q⌋₊
  obtain ⟨c,hc,hcm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hz
  refine ⟨c,cap c hc,hc.1,?_⟩
  intro a ha
  by_contra! hbad
  have himp (b : T) (hb : b ∈ c) : Disjoint (S a) (S b) := by
    rw [Finset.disjoint_left]
    intro z hz'
    exact hbad b hb z hz'
  have han : a ∉ c := by
    intro ha'
    have h := himp a ha'
    have he : S a = ∅ := by simpa using h
    rw [he] at ha
    have hh : finiteSubsetMass μ (∅ : Finset Z) = 0 := by simp [finiteSubsetMass]
    rw [hh] at ha
    exact hq.not_ge ha
  have hins : Good (insert a c) := by
    refine ⟨?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hc.1 b hb
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx' | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with hy' | hy'
        · exact (hxy hy'.symm).elim
        · exact himp y hy'
      · rcases Finset.mem_insert.mp hy with hy' | hy'
        · subst y
          exact (himp x hx').symm
        · exact hc.2 x hx' y hy' hxy
  have hn : (insert a c).card = m+1 := by rw [Finset.card_insert_of_notMem han,hcm]
  have hlimit := Nat.le_floor (cap _ hins)
  rw [hn] at hlimit
  have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert a c,hins,hn⟩
  omega
end WeightedWitnessNet
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VotingBessel
variable {A I : Type*} [Fintype A] [Fintype I]
noncomputable def avg (w : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, w a * f a
theorem avg_add (w f g : A → ℝ) :
    avg w (fun a => f a + g a) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]
theorem avg_sub (w f g : A → ℝ) :
    avg w (fun a => f a - g a) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]
theorem avg_mul_const (w f : A → ℝ) (c : ℝ) :
    avg w (fun a => f a * c) = avg w f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]
theorem avg_const_mul (w f : A → ℝ) (c : ℝ) :
    avg w (fun a => c * f a) = c * avg w f := by
  simpa only [mul_comm c] using avg_mul_const w f c
theorem avg_const (w : A → ℝ) (hw : ∑ a, w a = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by simp [avg, ← Finset.sum_mul, hw]
theorem avg_sum (w : A → ℝ) (f : I → A → ℝ) :
    avg w (fun a => ∑ i, f i a) = ∑ i, avg w (f i) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm
theorem avg_congr (w : A → ℝ) {f g : A → ℝ} (h : ∀ a, f a = g a) :
    avg w f = avg w g := congrArg (avg w) (funext h)
theorem avg_nonneg (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ avg w f := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hf a)
theorem weighted_bessel [DecidableEq I] (w g : A → ℝ) (f : I → A → ℝ)
    (v : I → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ i, 0 < v i)
    (hff : ∀ i j, avg w (fun a => f i a * f j a) = if i = j then v i else 0) :
    (∑ i, (avg w (fun a => g a * f i a))^2 / v i) ≤ avg w (fun a => (g a)^2) := by
  let u (i : I) := avg w (fun a => g a * f i a)
  let c (i : I) := u i / v i
  let P (a : A) := ∑ i, c i * f i a
  have cross : avg w (fun a => g a * P a) = ∑ i, c i * u i := by
    dsimp only [P]
    simp_rw [Finset.mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    change avg w (fun a => g a * (c i * f i a)) = _
    simpa only [u, mul_left_comm] using avg_const_mul w (fun a => g a * f i a) (c i)
  have proj : avg w (fun a => (P a)^2) = ∑ i, c i * u i := by
    simp_rw [P, pow_two, Finset.sum_mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum]
    have hsingle (j : I) :
        avg w (fun a => (c i * f i a) * (c j * f j a)) =
          c i * c j * (if i = j then v i else 0) := by
      rw [← hff]
      convert avg_const_mul w (fun a => f i a * f j a) (c i * c j) using 1
      apply avg_congr
      intro a
      ring
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      dsimp [c]
      field_simp [(hv i).ne']
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have resid := avg_nonneg w (fun a => (g a - P a)^2) hw (fun a => sq_nonneg _)
  have hexpand : avg w (fun a => (g a - P a)^2) =
      avg w (fun a => (g a)^2) - 2 * avg w (fun a => g a * P a) +
      avg w (fun a => (P a)^2) := by
    rw [← avg_const_mul, ← avg_sub, ← avg_add]
    apply avg_congr
    intro a
    ring
  rw [hexpand, cross, proj] at resid
  have he : (∑ i, c i * u i) = ∑ i, (u i)^2 / v i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c]
    rw [div_mul_eq_mul_div, pow_two]
  rw [he] at resid
  exact (by linarith : (∑ i, (u i)^2 / v i) ≤ avg w (fun a => (g a)^2))
noncomputable def indicator (P : A → Prop) [DecidablePred P] (a : A) : ℝ :=
  if P a then 1 else 0
noncomputable def bit (b : I → A → Bool) (i : I) (a : A) : ℝ :=
  if b i a then 1 else 0
noncomputable def condMean (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (i : I) : ℝ :=
  avg w (fun a => indicator E a * bit b i a) / avg w (indicator E)
theorem avg_centered_mul (w f g : A → ℝ) (hw : ∑ a, w a = 1) (p q : ℝ) :
    avg w (fun a => (f a - p) * (g a - q)) =
      avg w (fun a => f a * g a) - avg w f * q - p * avg w g + p*q := by
  rw [← avg_const w hw (p*q), ← avg_const_mul, ← avg_mul_const,
    ← avg_sub, ← avg_sub, ← avg_add]
  apply avg_congr
  intro a
  ring
theorem conditional_bit_bessel [DecidableEq I] (w : A → ℝ)
    (b : I → A → Bool) (E : A → Prop) [DecidablePred E] (p : I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hd : 0 < avg w (indicator E)) :
    (∑ i, (condMean w b E i - p i)^2 / (p i * (1-p i))) ≤
      1 / avg w (indicator E) - 1 := by
  let d := avg w (indicator E)
  let f (i : I) (a : A) := bit b i a - p i
  let g (a : A) := indicator E a / d - 1
  let v (i : I) := p i * (1-p i)
  have hv (i : I) : 0 < v i := mul_pos (hp i).1 (sub_pos.mpr (hp i).2)
  have hdiag (i : I) :
      avg w (fun a => bit b i a * bit b i a) = p i := by
    rw [← hmean i]
    apply avg_congr
    intro a
    cases hb : b i a <;> simp [bit,hb]
  have hff (i j : I) : avg w (fun a => f i a * f j a) = if i = j then v i else 0 := by
    dsimp only [f]
    rw [avg_centered_mul w _ _ hw₁, hmean, hmean]
    by_cases he : i = j
    · subst j
      rw [hdiag, if_pos rfl]
      dsimp [v]
      ring
    · rw [hind i j he, if_neg he]
      ring
  have hcross (i : I) : avg w (fun a => g a * f i a) = condMean w b E i - p i := by
    change avg w (fun a => (indicator E a / d - 1) * (bit b i a - p i)) = _
    rw [avg_centered_mul w _ _ hw₁, hmean]
    have hh : avg w (fun a => indicator E a / d) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [avg_mul_const]
      exact mul_inv_cancel₀ hd.ne'
    have hh' : avg w (fun a => indicator E a / d * bit b i a) = condMean w b E i := by
      unfold condMean
      change _ = _ / d
      rw [div_eq_mul_inv, ← avg_mul_const]
      apply avg_congr
      intro a
      ring
    rw [hh, hh']
    ring
  have hE₂ : avg w (fun a => indicator E a * indicator E a) = d := by
    apply avg_congr
    intro a
    by_cases he : E a <;> simp [indicator, he]
  have hg : avg w (fun a => (g a)^2) = 1 / d - 1 := by
    dsimp only [g]
    simp only [pow_two]
    rw [avg_centered_mul w _ _ hw₁]
    have h1 : avg w (fun a => indicator E a / d) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [avg_mul_const]
      exact mul_inv_cancel₀ hd.ne'
    have h2 : avg w (fun a => indicator E a / d * (indicator E a / d)) = 1 / d := by
      calc
        _ = avg w (fun a => indicator E a * indicator E a) * (d⁻¹ * d⁻¹) := by
          rw [← avg_mul_const]
          apply avg_congr
          intro a
          ring
        _ = 1 / d := by rw [hE₂]; field_simp [hd.ne']
    rw [h1,h2]
    ring
  have h := weighted_bessel w g f v hw hv hff
  simpa only [hcross,hg,v,d] using h
theorem card_low_condMean [DecidableEq I] (w : A → ℝ)
    (b : I → A → Bool) (E : A → Prop) [DecidablePred E] (p : I → ℝ)
    (w0 : ∀ a, 0 ≤ w a) (w1 : ∑ a, w a = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hd : 0 < avg w (indicator E)) (p₀ : ℝ) (h₀ : 0 < p₀)
    (hlow : ∀ i, p₀ ≤ p i) :
    let J : Finset I := Finset.univ.filter (fun i => condMean w b E i < p₀/2)
    (J.card : ℝ) ≤ 4 * (1 / avg w (indicator E) - 1) / p₀ := by
  classical
  dsimp only
  let J : Finset I := Finset.univ.filter (fun i => condMean w b E i < p₀/2)
  let v (i : I) := p i * (1 - p i)
  let u (i : I) := (condMean w b E i - p i)^2 / v i
  have hu : ∀ i, 0 ≤ u i := fun i => div_nonneg (sq_nonneg _)
    (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le))
  have hJ : ∀ i ∈ J, p₀ / 4 ≤ u i := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hgap : p i / 2 ≤ p i - condMean w b E i := by linarith [hlow i]
    have hsq : (p i / 2)^2 ≤ (p i - condMean w b E i)^2 :=
      pow_le_pow_left₀ (div_nonneg (hp i).1.le (by positivity)) hgap 2
    calc
      p₀ / 4 ≤ p i / 4 := div_le_div_of_nonneg_right (hlow i) (by positivity)
      _ ≤ u i := by
        apply (le_div_iff₀ (mul_pos (hp i).1 (sub_pos.mpr (hp i).2))).2
        calc
          p i / 4 * v i = (p i / 2)^2 * (1 - p i) := by dsimp [v]; ring
          _ ≤ (p i / 2)^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [(hp i).1])
          _ ≤ _ := by linarith
  have hs : (J.card : ℝ) * (p₀ / 4) ≤ ∑ i, u i := by
    calc
      _ = ∑ i ∈ J, p₀ / 4 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, u i := Finset.sum_le_sum hJ
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu i)
  have hb := conditional_bit_bessel w b E p w0 w1 hp hmean hind hd
  have H := hs.trans hb
  dsimp only [J] at H
  apply (le_div_iff₀ h₀).2
  linarith
theorem avg_mono (w f g : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hfg : ∀ a, f a ≤ g a) :
    avg w f ≤ avg w g := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hw a)
end VotingBessel
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace ProductVoteMoments
open Classical VotingBessel
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
noncomputable def wordMass (w : I → A → ℝ) (x : I → A) : ℝ :=
  ∏ i, w i (x i)
def bits (b : I → A → Bool) (i : I) (x : I → A) : Bool := b i (x i)
omit [Fintype A] [DecidableEq I] in
theorem wordMass_nonneg (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (x : I → A) :
    0 ≤ wordMass w x :=
  Finset.prod_nonneg fun i _ => hw i (x i)
theorem wordMass_total (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ x, wordMass w x = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum]
  simp [hw]
theorem avg_coord (w : I → A → ℝ) (f : A → ℝ) (i : I)
    (hw : ∀ j, ∑ a, w j a = 1) :
    avg (wordMass w) (fun x => f (x i)) = ∑ a, w i a * f a := by
  let u (j : I) (a : A) := if j = i then f a else 1
  have h (x : I → A) : (∏ j, u j (x j)) = f (x i) := by
    simp [u,Finset.prod_ite_eq']
  unfold avg wordMass
  conv_lhs => simp only [← h, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a => w j a * u j a)]
  have hloc (j : I) : (∑ a, w j a * u j a) = if j = i then (∑ a, w i a * f a) else 1 := by
    by_cases hj : j = i
    · subst j
      simp [u]
    · simp [u,hj,hw]
  simp [hloc,Finset.prod_ite_eq']
theorem avg_two_coords (w : I → A → ℝ) (f g : A → ℝ) (i j : I)
    (hij : i ≠ j) (hw : ∀ k, ∑ a, w k a = 1) :
    avg (wordMass w) (fun x => f (x i) * g (x j)) =
      (∑ a, w i a * f a) * (∑ a, w j a * g a) := by
  let u (k : I) (a : A) := if k = i then f a else 1
  let v (k : I) (a : A) := if k = j then g a else 1
  have hu (x : I → A) : (∏ k, u k (x k)) = f (x i) := by simp [u,Finset.prod_ite_eq']
  have hv (x : I → A) : (∏ k, v k (x k)) = g (x j) := by simp [v,Finset.prod_ite_eq']
  have H : avg (wordMass w) (fun x => f (x i) * g (x j)) =
      ∏ k, ∑ a, w k a * (u k a * v k a) := by
    unfold avg wordMass
    conv_lhs => simp only [← hu, ← hv, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum]
  rw [H]
  have hloc (k : I) : (∑ a, w k a * (u k a * v k a)) =
      (if k = i then (∑ a, w i a * f a) else 1) *
      (if k = j then (∑ a, w j a * g a) else 1) := by
    by_cases hi : k = i
    · subst k
      simp [u,v,hij]
    · by_cases hj : k = j
      · subst k
        simp [u,v,hi]
      · simp [u,v,hi,hj,hw]
  simp only [hloc, Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
theorem bit_mean (w : I → A → ℝ) (b : I → A → Bool)
    (hw : ∀ i, ∑ a, w i a = 1) (i : I) :
    avg (wordMass w) (bit (bits b) i) = ∑ a, w i a * (if b i a then 1 else 0) :=
  avg_coord w (fun a => if b i a then (1 : ℝ) else 0) i hw
theorem bit_pair_mean (w : I → A → ℝ) (b : I → A → Bool)
    (hw : ∀ i, ∑ a, w i a = 1) (i j : I) (hij : i ≠ j) :
    avg (wordMass w) (fun x => bit (bits b) i x * bit (bits b) j x) =
      (∑ a, w i a * (if b i a then 1 else 0)) *
      (∑ a, w j a * (if b j a then 1 else 0)) :=
  avg_two_coords w (fun a => if b i a then (1 : ℝ) else 0)
    (fun a => if b j a then (1 : ℝ) else 0) i j hij hw
end ProductVoteMoments
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FiniteListChoice
open Classical VotingBessel ProductVoteMoments
variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]
theorem exists_choice_average (w : Z → ℝ) (l r : Z → X)
    (A : Z → Prop) (N : ℕ) (hN : 0 < N)
    (C : Z → Fin N → Fin N → Prop)
    (hw : ∀ z, 0 ≤ w z)
    (hdiag : ∀ z, A z → l z = r z → ∀ q, C z q q)
    (hwitness : ∀ z, A z → ∃ a b, C z a b) :
    ∃ f : X → Fin N,
      (∑ z, if A z then w z else 0) / (N:ℝ)^2 ≤
        ∑ z, if A z ∧ C z (f (l z)) (f (r z)) then w z else 0 := by
  let h : X → Fin N → ℝ := fun _ _ => (N:ℝ)⁻¹
  let W := wordMass h
  have hz : 0 < (N:ℝ) := by exact_mod_cast hN
  have htotal (i : X) : ∑ a, h i a = 1 := by
    simp [h,hz.ne',nsmul_eq_mul]
  have hW : ∑ f, W f = 1 := wordMass_total h htotal
  have hW0 (f : X → Fin N) : 0 ≤ W f := wordMass_nonneg h (fun _ _ => inv_nonneg.mpr hz.le) f
  let win (z : Z) (f : X → Fin N) := indicator (fun g => A z ∧ C z (g (l z)) (g (r z))) f
  have hnear (z : Z) : (if A z then ((N:ℝ)⁻¹)^2 else 0) ≤ avg W (win z) := by
    by_cases hA : A z
    · simp only [hA,ite_true]
      by_cases he : l z = r z
      · have hone : avg W (win z) = 1 := by
          rw [← avg_const W hW 1]
          apply avg_congr
          intro f
          simp [win,indicator,hA,he,hdiag z hA he]
        rw [hone]
        exact pow_le_one₀ (inv_nonneg.mpr hz.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hN))
      · obtain ⟨a,b,hab⟩ := hwitness z hA
        let q₁ (j : Fin N) : ℝ := if j = a then 1 else 0
        let q₂ (j : Fin N) : ℝ := if j = b then 1 else 0
        have h₁ : (∑ j, h (l z) j * q₁ j) = (N:ℝ)⁻¹ := by
          simp [h,q₁,mul_ite,Finset.sum_ite_eq']
        have h₂ : (∑ j, h (r z) j * q₂ j) = (N:ℝ)⁻¹ := by
          simp [h,q₂,mul_ite,Finset.sum_ite_eq']
        have hE := avg_two_coords h q₁ q₂ (l z) (r z) he htotal
        rw [h₁,h₂,← pow_two] at hE
        rw [← hE]
        apply avg_mono W _ _ hW0
        intro f
        by_cases hfa : f (l z) = a <;> by_cases hfb : f (r z) = b <;>
          have h0 : 0 ≤ win z f := by
            unfold win indicator
            split <;> norm_num
        · simp [q₁,q₂,win,indicator,hA,hfa,hfb,hab]
        · simpa [q₁,q₂,hfa,hfb] using h0
        · simpa [q₁,q₂,hfa,hfb] using h0
        · simpa [q₁,q₂,hfa,hfb] using h0
    · simp [hA,win,indicator,avg]
  let value (f : X → Fin N) : ℝ := ∑ z, if A z ∧ C z (f (l z)) (f (r z)) then w z else 0
  have hl : (∑ z, if A z then w z else 0)/(N:ℝ)^2 ≤ avg W value := by
    rw [div_eq_mul_inv, ← inv_pow,Finset.sum_mul]
    calc
      _ ≤ ∑ z, w z * avg W (win z) := by
        apply Finset.sum_le_sum
        intro z _
        have hz' := mul_le_mul_of_nonneg_left (hnear z) (hw z)
        by_cases hA : A z <;> simpa [hA] using hz'
      _ = avg W value := by
        simp_rw [← avg_const_mul]
        rw [← avg_sum]
        apply avg_congr
        intro f
        apply Finset.sum_congr rfl
        intro z _
        by_cases hh : A z ∧ C z (f (l z)) (f (r z)) <;> simp [win,indicator,hh]
  have hne : (Finset.univ : Finset (X → Fin N)).Nonempty := by
    refine ⟨fun _ => ⟨0,hN⟩,Finset.mem_univ _⟩
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image (Finset.univ : Finset (X → Fin N)) value hne
  refine ⟨f,hl.trans ?_⟩
  change avg W value ≤ value f
  rw [← avg_const W hW (value f)]
  exact avg_mono W _ _ hW0 (fun g => hf g (Finset.mem_univ _))
end FiniteListChoice
end Green17
end
section
namespace Green17
open Classical
variable {T : Type*}
noncomputable def paddedShortlist {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N) : T :=
  if hi : i.val < s.card then (s.equivFin.symm ⟨i.val,hi⟩).val
  else if hs : s.Nonempty then Classical.choose hs else dummy
theorem paddedShortlist_mem {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N)
    (hs : s.Nonempty) : paddedShortlist s dummy i ∈ s := by
  unfold paddedShortlist
  split
  · exact Subtype.property _
  · exact Classical.choose_spec (show ∃ x, x ∈ s from hs)
theorem paddedShortlist_surj {N : ℕ} (s : Finset T) (dummy : T)
    (hN : s.card ≤ N) (a : T) (ha : a ∈ s) : ∃ i : Fin N, paddedShortlist s dummy i = a := by
  let j := s.equivFin ⟨a,ha⟩
  refine ⟨⟨j.val,j.isLt.trans_le hN⟩,?_⟩
  unfold paddedShortlist
  rw [dif_pos j.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a,ha⟩)
theorem exists_slot_paddedShortlist {X : Type*} (s : X → Finset T) (dummy : T) (N : ℕ)
    (hN : ∀ x, (s x).card ≤ N) :
    ∃ L : X → Fin N → T, ∀ x a, a ∈ s x ↔ (s x).Nonempty ∧ ∃ i, L x i = a := by
  refine ⟨fun x => paddedShortlist (s x) dummy,?_⟩
  intro x a
  constructor
  · intro ha
    exact ⟨⟨a,ha⟩,paddedShortlist_surj _ _ (hN x) a ha⟩
  · rintro ⟨hs,i,rfl⟩
    exact paddedShortlist_mem _ _ _ hs
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
omit [Fintype I] [Fintype S] in
def unitPhaseRestrict (m : Finset I) (P : UnitPhaseWord I S) : UnitPhaseWord ↥m S :=
  ⟨fun i => P.val i.val,fun i a => P.property i.val a⟩
omit [Fintype I] [Fintype S] in
def unitPhaseExtend (m : Finset I) (P : UnitPhaseWord ↥m S) : UnitPhaseWord I S :=
  ⟨fun i a => if hi : i ∈ m then P.val ⟨i,hi⟩ a else 1, fun i a => by
    dsimp only
    split
    · exact P.property _ _
    · exact norm_one⟩
omit [Fintype I] [Fintype S] in
@[simp] theorem unitPhaseRestrict_extend (m : Finset I) (P : UnitPhaseWord ↥m S) :
    unitPhaseRestrict m (unitPhaseExtend m P) = P := by
  apply Subtype.ext
  funext i a
  simp [unitPhaseRestrict,unitPhaseExtend]
omit [Fintype I] [Fintype S] in
theorem unitPhaseExtend_injective (m : Finset I) :
    Function.Injective (unitPhaseExtend (S := S) m) := by
  intro P Q h
  simpa using congrArg (unitPhaseRestrict m) h
omit [Fintype I] [DecidableEq I] in
theorem maskDistance_eq_restrict (m : Finset I) (σ : S) (P Q : UnitPhaseWord I S) :
    maskedPhaseDistance m σ P.val Q.val =
      canonicalPhaseDistanceSq σ (unitPhaseRestrict m P).val (unitPhaseRestrict m Q).val := by
  unfold maskedPhaseDistance canonicalPhaseDistanceSq unitPhaseRestrict
  exact (Finset.sum_coe_sort m (fun i => ∑ x : S,
    ‖canonicalPhase σ (P.val i) x-canonicalPhase σ (Q.val i) x‖^2)).symm
theorem exists_section_phase_lists
    (η ε δ : ℝ) (σ : S) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε^2)
    (hw : ∀ i x, η ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ L : (m : Finset I) → ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S),
      ∀ m a, ((L m a).card : ℝ) ≤ 1/(ε^2-δ) ∧
        (∀ Q ∈ L m a, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val a) ∧
        (∀ P : UnitPhaseWord I S, ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a →
          ∃ Q ∈ L m a, maskedPhaseDistance m σ P.val Q.val ≤ -Real.log δ/(η^2/4)) := by
  have H (m : Finset I) (a : {i : I // i ∉ m} → S) := exists_local_phase_shortlist
    η ε δ σ (fun i : ↥m => w i.val) (freezeOutside m f a)
    hη hε hδ hgap (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _)
  choose L hL using H
  let emb (m : Finset I) : UnitPhaseWord ↥m S ↪ UnitPhaseWord I S :=
    ⟨unitPhaseExtend m,unitPhaseExtend_injective m⟩
  refine ⟨fun m a => (L m a).map (emb m),?_⟩
  intro m a
  obtain ⟨hcard,hcor,hcover⟩ := hL m a
  have hscore (P : UnitPhaseWord I S) :
      phaseSliceScore (fun i => i ∈ m) w f P.val a =
      ‖finiteWeightedInner (fun x : ↥m → S => ∏ i, w i.val (x i))
        (freezeOutside m f a) (wordProductTest (unitPhaseRestrict m P).val)‖ := by
    rw [phaseSliceScore_finite_eq]
    unfold phaseFreezeScore maskWeight unitPhaseRestrict
    rfl
  refine ⟨by simpa using hcard,?_ ,?_⟩
  · intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_map.mp hP
    change ε ≤ phaseSliceScore (fun i => i ∈ m) w f (unitPhaseExtend m Q).val a
    rw [hscore,unitPhaseRestrict_extend]
    exact hcor Q hQ
  · intro P hp
    rw [hscore] at hp
    obtain ⟨Q,hQ,hd⟩ := hcover (unitPhaseRestrict m P) hp
    refine ⟨unitPhaseExtend m Q,Finset.mem_map.mpr ⟨Q,hQ,rfl⟩,?_⟩
    rwa [maskDistance_eq_restrict,unitPhaseRestrict_extend]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_symm (m : Finset I) (σ : S) (P Q : I → S → ℂ) :
    maskedPhaseDistance m σ P Q = maskedPhaseDistance m σ Q P := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [norm_sub_rev]
omit [Fintype I] [DecidableEq I] in
theorem maskedPhaseDistance_triangle (m : Finset I) (σ : S) (P Q R : I → S → ℂ) :
    maskedPhaseDistance m σ P Q ≤
      2*(maskedPhaseDistance m σ P R + maskedPhaseDistance m σ Q R) := by
  simp only [maskedPhaseDistance, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a _
  let x := canonicalPhase σ (P i) a
  let y := canonicalPhase σ (Q i) a
  let z := canonicalPhase σ (R i) a
  change ‖x-y‖^2 ≤ 2*(‖x-z‖^2+‖y-z‖^2)
  have h : ‖x-y‖ ≤ ‖x-z‖+‖y-z‖ := by
    rw [show x-y=(x-z)+(z-y) by ring, norm_sub_rev y z]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-z‖-‖y-z‖)]
theorem child_phase_pair_mass
    (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : UnitPhaseWord I S)
    (a : {i : I // i ∉ m} → S) (ε T : ℝ)
    (L : ({i : I // i ∉ k} → S) → Finset (UnitPhaseWord I S))
    (hε : 0 ≤ ε) (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hP : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a)
    (hL : ∀ z, ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance k σ P.val Q.val ≤ T) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    let B := {i : ↥m // i.val ∉ k} → S
    let W (b : B) := ∏ i, w i.val.val (b i)
    let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
    (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0 := by
  let M := ↥m
  let : Fintype M := Subtype.fintype (fun i : I => i ∈ m)
  let B := {i : M // i.val ∉ k} → S
  let W (b : B) := ∏ i, w i.val.val (b i)
  let Z (b : B) := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let E (b : B) := ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P.val (Z b)
  let V (b : B) := if E b then W b else 0
  have hw₀ (b : B) : 0 ≤ W b := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  have hh : ε/2 ≤ ∑ b : B, V b := nested_phase_persistence m k hkm w f P.val a ε hε hw hw1 hf P.property hP
  have hm := pow_le_pow_left₀ (show 0 ≤ ε/2 by positivity) hh 2
  change (ε/2)^2 ≤ ∑ b : B, ∑ c : B, if ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c),
      maskedPhaseDistance k σ Q.val R.val ≤ 4*T then W b * W c else 0
  apply hm.trans
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  by_cases heb : E b <;> by_cases hec : E c
  · obtain ⟨Q,hQ,hQP⟩ := hL (Z b) heb
    obtain ⟨R,hR,hRP⟩ := hL (Z c) hec
    have hD := maskedPhaseDistance_triangle k σ Q.val R.val P.val
    rw [maskedPhaseDistance_symm k σ Q.val P.val, maskedPhaseDistance_symm k σ R.val P.val] at hD
    have H : maskedPhaseDistance k σ Q.val R.val ≤ 4*T := by linarith
    rw [if_pos (show ∃ Q ∈ L (Z b), ∃ R ∈ L (Z c), maskedPhaseDistance k σ Q.val R.val ≤ 4*T
      from ⟨Q,hQ,R,hR,H⟩)]
    simp [V,heb,hec]
  · simp only [V,hec,ite_false,mul_zero]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
  · simp only [V,heb,ite_false,zero_mul]
    split
    · exact mul_nonneg (hw₀ b) (hw₀ c)
    · exact le_rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
theorem weighted_subsample_variance {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (b : I → X → ℝ) (w : I → ℝ) (p : ℝ)
    (hc : ∀ i j, (∑ x, μ x * ((b i x-p)*(b j x-p))) = if i=j then p*(1-p) else 0) :
    (∑ x, μ x*((∑ i, w i*b i x)-p*(∑ i, w i))^2) =
      p*(1-p)*(∑ i, w i^2) := by
  have hlin (x : X) : (∑ i, w i*b i x)-p*(∑ i, w i) = ∑ i, w i*(b i x-p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let H (x : X) (i j : I) := w i*w j*(μ x * ((b i x-p)*(b j x-p)))
  have hterm (x : X) : μ x * ((∑ i, w i*b i x)-p*(∑ i, w i))^2 = ∑ i, ∑ j, H x i j := by
    rw [hlin,pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [H]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcomb (i : I) : (∑ x : X, ∑ j : I, H x i j) = p*(1-p)*(w i^2) := by
    rw [Finset.sum_comm]
    have hrow (j : I) : (∑ x : X, H x i j) = w i*w j*(if i=j then p*(1-p) else 0) := by
      rw [← hc i j,Finset.mul_sum]
    simp only [hrow,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  simp_rw [hcomb,Finset.mul_sum]
theorem reverse_subsample_event_mass_le {X : Type*} [Fintype X]
    (μ Z : X → ℝ) (p S M T : ℝ) (hp : 0 < p) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hvar : ∑ x, μ x*(Z x-p*S)^2 ≤ p*M*S) :
    S * (∑ x, if Z x ≤ T then μ x else 0) ≤ 2*T/p+4*M/p := by
  let a := ∑ x, if Z x ≤ T then μ x else 0
  have ha₀ : 0 ≤ a := Finset.sum_nonneg fun x _ => by split <;> simp [hμ]
  have ha₁ : a ≤ 1 := by
    rw [← hμ1]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp [hμ]
  by_cases hs : S ≤ 2*T/p
  · exact ((mul_le_of_le_one_right hS ha₁).trans hs).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs' : 2*T < S*p := (div_lt_iff₀ hp).mp (lt_of_not_ge hs)
    have hS₀ : 0 < S := lt_of_le_of_ne hS (by intro h; rw [← h,zero_mul] at hs'; linarith)
    have hh : a*(p*S/2)^2 ≤ ∑ x, μ x*(Z x-p*S)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : Z x ≤ T
      · simp only [hx,ite_true]
        have hδ : p*S/2 ≤ p*S-Z x := by linarith
        have hpS : 0 ≤ p*S/2 := by positivity
        have H := pow_le_pow_left₀ hpS hδ 2
        have H' : (p*S/2)^2 ≤ (Z x-p*S)^2 := by nlinarith only [H]
        exact mul_le_mul_of_nonneg_left H' (hμ x)
      · simp only [hx,ite_false,zero_mul]
        exact mul_nonneg (hμ x) (sq_nonneg _)
    have ht := hh.trans hvar
    have hpS : 0 < p*S := mul_pos hp hS₀
    have H : (S*a)*p ≤ 4*M := by
      apply le_of_mul_le_mul_right _ hpS
      nlinarith only [ht]
    have H' : S*a ≤ 4*M/p := (le_div_iff₀ hp).mpr H
    exact H'.trans (le_add_of_nonneg_left (by positivity))
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem oneSite_centered_quartic_bound {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (a b θ : ℝ)
    (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1)
    (hθ : 0 ≤ θ) (hθs : θ ≤ 1/4)
    (h3 : θ* |∑ x, μ x*(φ x)^3| ≤ 1)
    (h4 : θ^2*(∑ x, μ x*(φ x)^4) ≤ 1) :
    ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  have hE : ∑ x, μ x*(a+θ*b*φ x)^4 =
      a^4+6*a^2*θ^2*b^2+4*a*θ^3*b^3*m3+θ^4*b^4*m4 := by
    have hx (x : X) : μ x*(a+θ*b*φ x)^4 =
        a^4*μ x + (4*a^3*θ*b)*(μ x*φ x) + (6*a^2*θ^2*b^2)*(μ x*(φ x)^2) +
        (4*a*θ^3*b^3)*(μ x*(φ x)^3) + (θ^4*b^4)*(μ x*(φ x)^4) := by ring
    simp_rw [hx]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hmass,hzero,hunit,mul_zero,mul_one,add_zero, m3,m4]
  have hc : 2 * |a| * |b|^3 ≤ a^2*b^2+b^4 := by
    have h := mul_nonneg (sq_nonneg (|a|-|b|)) (sq_nonneg b)
    have hb : |b|^3 = |b| * b^2 := by rw [pow_succ',sq_abs]
    have hs : (|a|-|b|)^2*b^2 = a^2*b^2 - 2 * |a| * |b|^3+b^4 := by
      rw [hb]
      calc
        _ = (|a|^2 - 2* |a| * |b| + |b|^2)*b^2 := by ring
        _ = _ := by rw [sq_abs,sq_abs]; ring
    rw [hs] at h
    linarith
  have hC : 4*a*θ^3*b^3*m3 ≤ 2*θ^2*(a^2*b^2+b^4) := by
    have hk : 0 ≤ 4*θ^2* (|a| * |b|^3) := by positivity
    calc
      _ ≤ |4*a*θ^3*b^3*m3| := le_abs_self _
      _ = (4*θ^2*(|a| * |b|^3))*(θ* |m3|) := by
        simp only [abs_mul,abs_pow,abs_of_nonneg hθ,show |(4:ℝ)|=4 by norm_num]
        ring
      _ ≤ 4*θ^2*(|a| * |b|^3) := mul_le_of_le_one_right hk h3
      _ = 2*θ^2*(2* |a| * |b|^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hD : θ^4*b^4*m4 ≤ θ^2*b^4 := by
    calc
      _ = (θ^2*b^4)*(θ^2*m4) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  have hθ2 : θ^2 ≤ 1/16 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθs)]
  rw [hE]
  calc
    _ ≤ a^4+(8*θ^2)*(a^2*b^2)+(3*θ^2)*b^4 := by nlinarith only [hC,hD]
    _ ≤ a^4+2*(a^2*b^2)+b^4 := by
      have h1 : (8*θ^2)*(a^2*b^2) ≤ 2*(a^2*b^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (3*θ^2)*b^4 ≤ b^4 :=
        mul_le_of_le_one_left (by positivity : 0 ≤ b^4) (by linarith)
      exact add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by ring
theorem exists_oneSite_centered_noise {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a b : ℝ, ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  let D := 4+|m3|+|m4|
  let θ := D⁻¹
  have hD : 0 < D := by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4]
  have hθ : 0 < θ := inv_pos.mpr hD
  have hθs : θ ≤ 1/4 := by
    dsimp only [θ]
    simpa only [one_div] using (inv_le_inv₀ hD (by norm_num : 0 < (4:ℝ))).2
      (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h3 : θ* |m3| ≤ 1 := by
    change D⁻¹ * |m3| ≤ _
    rw [← div_eq_inv_mul]
    exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h4 : θ^2*m4 ≤ 1 := by
    have H : θ* |m4| ≤ 1 := by
      change D⁻¹ * |m4| ≤ _
      rw [← div_eq_inv_mul]
      exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
    calc
      _ ≤ θ^2* |m4| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ = θ*(θ* |m4|) := by ring
      _ ≤ θ*1 := mul_le_mul_of_nonneg_left H hθ.le
      _ ≤ 1 := by linarith
  exact ⟨θ,hθ,by linarith,fun a b => oneSite_centered_quartic_bound μ φ a b θ hmass hzero hunit hθ.le hθs h3 h4⟩
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
def realBit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def bernoulliBitMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1-p
noncomputable def bernoulliWordMass {I : Type*} [Fintype I]
    (p : ℝ) (b : I → Bool) : ℝ := ∏ i, bernoulliBitMass p (b i)
theorem bernoulliWordMass_total {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, bernoulliWordMass p x) = 1 := by
  unfold bernoulliWordMass
  rw [← Fintype.prod_sum]
  have h : ∑ x : Bool, bernoulliBitMass p x = 1 := by simp [bernoulliBitMass]
  simp only [h,Finset.prod_const_one]
theorem bernoulli_centered_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (i j : I) :
    (∑ x : I → Bool, bernoulliWordMass p x * ((realBit (x i)-p)*(realBit (x j)-p))) =
      if i=j then p*(1-p) else 0 := by
  let R (a k : I) (b : Bool) := if k=a then realBit b-p else 1
  let F (k : I) (b : Bool) := bernoulliBitMass p b*R i k b*R j k b
  have hR (a : I) (x : I → Bool) : (∏ k, R a k (x k)) = realBit (x a)-p := by
    simp [R,Finset.prod_ite_eq']
  have hsum :
      (∑ x : I → Bool, bernoulliWordMass p x*((realBit (x i)-p)*(realBit (x j)-p))) =
        ∏ k, ∑ b : Bool, F k b := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hR i x, ← hR j x]
    simp only [F,bernoulliWordMass,Finset.prod_mul_distrib]
    ring
  rw [hsum]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    have H (k : I) : (∑ b : Bool, F k b) = if k=i then p*(1-p) else 1 := by
      by_cases hi : k=i
      · subst k
        simp [F,R,realBit,bernoulliBitMass]
        ring
      · simp [F,R,hi,bernoulliBitMass]
    simp only [H]; simp
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [F,R,h,realBit,bernoulliBitMass]
    ring
theorem bernoulli_reverse_subsample {I : Type*} [Fintype I] [DecidableEq I]
    (p M T : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M) :
    (∑ i, w i)*(∑ b : I → Bool,
      if (∑ i, w i*realBit (b i)) ≤ T then bernoulliWordMass p b else 0) ≤ 2*T/p+4*M/p := by
  apply reverse_subsample_event_mass_le (bernoulliWordMass p) (fun b => ∑ i, w i*realBit (b i))
    p (∑ i, w i) M T hp (Finset.sum_nonneg fun i _ => (hw i).1) hM hT
  · intro b
    apply Finset.prod_nonneg
    intro i _
    unfold bernoulliBitMass
    split
    · exact hp.le
    · exact sub_nonneg.mpr hp₁
  · exact bernoulliWordMass_total p
  · rw [weighted_subsample_variance _ _ _ _ (bernoulli_centered_covariance p)]
    have H : (∑ i, w i^2) ≤ M*∑ i, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hw i).2 (hw i).1
    calc
      _ ≤ p*(1-p)*(M*∑ i, w i) :=
        mul_le_mul_of_nonneg_left H (mul_nonneg hp.le (sub_nonneg.mpr hp₁))
      _ = (p*M*∑ i, w i)*(1-p) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hw i).1)]) (by linarith)
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def bitNoiseKernel (p θ : ℝ) (x y : Bool) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*bernoulliBitMass p y
theorem exists_biasedBit_quartic_noise (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : Bool → ℝ,
      (∑ x, bernoulliBitMass p x * (∑ y, bitNoiseKernel p θ x y*f y)^4) ≤
        (∑ y, bernoulliBitMass p y*(f y)^2)^2 := by
  let σ := √(p*(1-p))
  let φ (x : Bool) := (realBit x-p)/σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp₁))
  have hσ2 : σ^2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp₁.le))
  have hw : ∑ a, bernoulliBitMass p a = 1 := by simp [bernoulliBitMass]
  have hm : ∑ a, bernoulliBitMass p a*φ a = 0 := by
    simp [φ,bernoulliBitMass,realBit]
    field_simp [hσ.ne']
    ring
  have hv : ∑ a, bernoulliBitMass p a*(φ a)^2 = 1 := by
    simp only [Fintype.sum_bool,φ,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,ite_false,zero_sub]
    rw [div_pow,div_pow,hσ2]
    field_simp [hp.ne',sub_ne_zero.mpr (ne_of_gt hp₁)]
    ring
  obtain ⟨θ,hθ,hθ1,H⟩ := exists_oneSite_centered_noise (bernoulliBitMass p) φ hw hm hv
  refine ⟨θ,hθ,hθ1,?_⟩
  intro f
  let a := p*f true+(1-p)*f false
  let b := σ*(f true-f false)
  have ho (x : Bool) : (∑ y, bitNoiseKernel p θ x y*f y) = a+θ*b*φ x := by
    cases x <;> simp [bitNoiseKernel,bernoulliBitMass,realBit,φ,a,b]
      <;> field_simp [hσ.ne'] <;> ring
  have he : (∑ y, bernoulliBitMass p y*(f y)^2) = a^2+b^2 := by
    simp [bernoulliBitMass,a,b,mul_pow,hσ2]
    ring
  simp only [ho,he]
  exact H a b
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem quartic_mixed_second_le {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℝ) (R : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hR : ∀ a, 0 ≤ R a)
    (h : ∀ a, ∑ b, v b*(F a b)^4 ≤ (R a)^2) :
    (∑ b, v b*(∑ a, u a*(F a b)^2)^2) ≤ (∑ a, u a*R a)^2 := by
  let X (a c : A) := ∑ b, v b*((F a b)^2*(F c b)^2)
  have hX (a c : A) : X a c ≤ R a*R c := by
    let P (b : B) := (F a b)^2*(F c b)^2
    have hc := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v P
      (fun b => (F a b)^4) (fun b => (F c b)^4)
      (fun b _ => hv b) (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun b _ => by dsimp only [P]; ring_nf; exact le_rfl)
    have hr : (∑ b, v b*(F a b)^4)*(∑ b, v b*(F c b)^4) ≤ (R a*R c)^2 := by
      rw [mul_pow]
      exact mul_le_mul (h a) (h c) (Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (by positivity))
        (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (hR a) (hR c)) (hc.trans hr)
  calc
    _ = ∑ a, ∑ c, (u a*u c)*X a c := by
      have he (b : B) :
          v b*(∑ a, u a*(F a b)^2)^2 =
          ∑ a, ∑ c, (u a*u c)*(v b*((F a b)^2*(F c b)^2)) := by
        rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp [X,Finset.mul_sum]
    _ ≤ ∑ a, ∑ c, (u a*u c)*(R a*R c) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hX a c) (mul_nonneg (hu a) (hu c))
    _ = _ := by
      rw [pow_two,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
theorem quartic_kernel_tensorize {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (K : A → A → ℝ) (L : B → B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hK : ∀ f : A → ℝ, ∑ a, u a*(∑ x, K a x*f x)^4 ≤ (∑ x, u x*(f x)^2)^2)
    (hL : ∀ f : B → ℝ, ∑ b, v b*(∑ y, L b y*f y)^4 ≤ (∑ y, v y*(f y)^2)^2)
    (f : A → B → ℝ) :
    (∑ a, ∑ b, u a*v b*(∑ x, K a x*(∑ y, L b y*f x y))^4) ≤
      (∑ a, ∑ b, u a*v b*(f a b)^2)^2 := by
  let F (a : A) (b : B) := ∑ y, L b y*f a y
  let R (a : A) := ∑ b, v b*(f a b)^2
  have hR (a : A) : 0 ≤ R a := Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (sq_nonneg _)
  have hEq : (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) =
      ∑ b, v b*∑ a, u a*(∑ x, K a x*F x b)^4 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ b, v b*(∑ a, u a*(F a b)^2)^2 :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK (fun a => F a b)) (hv b)
    _ ≤ (∑ a, u a*R a)^2 := quartic_mixed_second_le u v F R hu hv hR (fun a => hL (f a))
    _ = _ := by simp [R,Finset.mul_sum,mul_assoc]
end Green17
end
section
open scoped BigOperators
namespace Green17
private def finWordConsEquiv (n : ℕ) (A : Type*) :
    (Fin (n+1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp
private theorem finWord_sum_cons {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n+1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (finWordConsEquiv n A) _ _ (fun x => congrArg F
    ((finWordConsEquiv n A).left_inv x).symm)
noncomputable def tensorWordMass {A : Type*} {n : ℕ}
    (u : A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u (x i)
noncomputable def tensorWordNoise {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T (x i) (y i)
@[simp] theorem tensorWordMass_cons {A : Type*} {n : ℕ}
    (u : A → ℝ) (a : A) (x : Fin n → A) :
    tensorWordMass u (Fin.cons a x) = u a * tensorWordMass u x := by
  simp [tensorWordMass,Fin.prod_univ_succ]
@[simp] theorem tensorWordNoise_cons {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (a b : A) (x y : Fin n → A) :
    tensorWordNoise T (Fin.cons a x) (Fin.cons b y) = T a b * tensorWordNoise T x y := by
  simp [tensorWordNoise,Fin.prod_univ_succ]
theorem tensorWordNoise_quartic {A : Type*} [Fintype A]
    (u : A → ℝ) (T : A → A → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (hT : ∀ f : A → ℝ,
      (∑ a, u a * (∑ b, T a b * f b)^4) ≤ (∑ b, u b * (f b)^2)^2)
    (n : ℕ) (f : (Fin n → A) → ℝ) :
    (∑ x, tensorWordMass u x * (∑ y, tensorWordNoise T x y * f y)^4) ≤
      (∑ x, tensorWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [tensorWordMass,tensorWordNoise,Finset.univ_eq_empty,Finset.prod_empty,
      Fintype.sum_unique,one_mul,← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize u (tensorWordMass (n := n) u) T
      (tensorWordNoise T) hu (fun b => Finset.prod_nonneg fun i _ => hu (b i))
      hT ih (fun a b => f (Fin.cons a b))
    rw [finWord_sum_cons n,finWord_sum_cons n]
    simp only [tensorWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, tensorWordNoise T (Fin.cons a b) y*f y) =
        ∑ x : A, T a x * ∑ y : Fin n → A, tensorWordNoise T b y * f (Fin.cons x y) := by
      rw [finWord_sum_cons n]
      simp only [tensorWordNoise_cons,Finset.mul_sum,mul_assoc]
    simp_rw [he]
    exact h
theorem exists_biasedBit_tensorQuartic (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∑ x, tensorWordMass (bernoulliBitMass p) x *
        (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθ1,h⟩ := exists_biasedBit_quartic_noise p hp hp1
  refine ⟨θ,hθ,hθ1, tensorWordNoise_quartic (bernoulliBitMass p) (bitNoiseKernel p θ) ?_ h⟩
  intro a
  cases a <;> simp [bernoulliBitMass,hp.le,hp1.le]
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryNoiseWeight (_ : Fin 3) : ℝ := 1/3
noncomputable def ternaryNoiseKernel (θ : ℝ) (x y : Fin 3) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*ternaryNoiseWeight y
noncomputable def ternaryScaleA : ℝ := √((3:ℝ)/2)
noncomputable def ternaryScaleB : ℝ := √((1:ℝ)/2)
noncomputable def ternaryNoiseScore (k x : Fin 3) : ℝ :=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then ternaryScaleA else if x = 1 then -ternaryScaleA else 0)
  else (if x = 2 then -2*ternaryScaleB else ternaryScaleB)
theorem ternaryNoiseScore_orthogonal (k l : Fin 3) :
    (∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k x * ternaryNoiseScore l x)) =
      if k=l then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith
theorem ternaryNoiseScore_complete (x y : Fin 3) :
    (∑ k, ternaryNoiseWeight y*(ternaryNoiseScore k x * ternaryNoiseScore k y)) =
      if x=y then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases x <;> fin_cases y <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith
theorem ternaryNoiseScore_noise (θ : ℝ) (k x : Fin 3) :
    (∑ y, ternaryNoiseKernel θ x y * ternaryNoiseScore k y) =
      (if k = 0 then 1 else θ)*ternaryNoiseScore k x := by
  fin_cases k <;> fin_cases x <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore,ternaryNoiseKernel] <;> ring
noncomputable def ternaryWordScore {n : ℕ}
    (k x : Fin n → Fin 3) : ℝ := ∏ i, ternaryNoiseScore (k i) (x i)
def ternaryWordDegree {n : ℕ} (k : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card
theorem ternaryWordScore_orthogonal
    {n : ℕ} (k l : Fin n → Fin 3) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (ternaryWordScore k x * ternaryWordScore l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => ternaryNoiseWeight x *
    (ternaryNoiseScore (k i) x * ternaryNoiseScore (l i) x))]
  simp only [ternaryNoiseScore_orthogonal]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem ternaryWordScore_noise (θ : ℝ) {n : ℕ}
    (k x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * ternaryWordScore k y) =
      θ^ternaryWordDegree k * ternaryWordScore k x := by
  simp only [tensorWordNoise,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel θ (x i) y * ternaryNoiseScore (k i) y)]
  simp only [ternaryNoiseScore_noise θ,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = 0 then 1 else θ) = _
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [ternaryWordDegree]
theorem ternaryWordScore_complete {n : ℕ}
    (x y : Fin n → Fin 3) :
    (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => ternaryNoiseWeight (y i) *
    (ternaryNoiseScore k (x i) * ternaryNoiseScore k (y i)))]
  simp only [ternaryNoiseScore_complete]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def ternaryWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) : ℝ :=
  ∑ x, tensorWordMass (ternaryNoiseWeight) x * f x * ternaryWordScore k x
theorem ternaryWordScore_expansion {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    f x = ∑ k, ternaryWordCoeff f k * ternaryWordScore k x := by
  classical
  symm
  unfold ternaryWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [ternaryWordScore_complete]
theorem ternaryWordCoeff_parseval {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2) = ∑ k, (ternaryWordCoeff f k)^2 := by
  classical
  let c := ternaryWordCoeff f
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← ternaryWordScore_expansion f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl
theorem ternaryWordNoise_expansion (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) =
      ∑ k, (θ^ternaryWordDegree k * ternaryWordCoeff f k) * ternaryWordScore k x := by
  let c := ternaryWordCoeff f
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * ternaryWordScore k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← ternaryWordScore_expansion f y]
    _ = ∑ k, c k * ∑ y, K x y * ternaryWordScore k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,ternaryWordScore_noise θ]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
theorem ternaryWordNoise_bilinear (θ : ℝ) {n : ℕ}
    (f g : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * f x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y)) =
      ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff f k * ternaryWordCoeff g k := by
  simp_rw [ternaryWordNoise_expansion θ g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ternaryWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical
abbrev Letter := Fin 3
abbrev Source := Bool × Bool × (Letter × Letter)
noncomputable def noiseKeep (ρ : ℝ) : ℝ := (1-ρ)/(1-ρ/2)
noncomputable def sourceMass (ρ : ℝ) (a : Source) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (if a.1 then ternaryNoiseWeight a.2.2.1 * ternaryNoiseWeight a.2.2.2
      else if a.2.2.1 = a.2.2.2 then ternaryNoiseWeight a.2.2.1 else 0)
def outcome (a : Source) : Option (Letter × Letter) :=
  if a.1 && a.2.1 then none else some a.2.2
noncomputable def exteriorPairMass (ρ : ℝ) (a : Letter × Letter) : ℝ :=
  ternaryNoiseWeight a.1 * ternaryNoiseKernel (noiseKeep ρ) a.1 a.2
noncomputable def outcomeMass (ρ : ℝ) (a : Option (Letter × Letter)) : ℝ :=
  match a with
  | none => ρ/2
  | some xy => (1-ρ/2)*exteriorPairMass ρ xy
theorem noiseKeep_mem (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < noiseKeep ρ ∧ noiseKeep ρ < 1 := by
  unfold noiseKeep
  have hden : 0 < 1-ρ/2 := by linarith
  exact ⟨div_pos (sub_pos.mpr hρ1) hden,(div_lt_one hden).mpr (by linarith)⟩
theorem ternaryNoiseKernel_total (θ : ℝ) (a : Letter) :
    (∑ b : Letter, ternaryNoiseKernel θ a b) = 1 := by
  fin_cases a <;> norm_num +decide [Fin.sum_univ_three,ternaryNoiseKernel,ternaryNoiseWeight] <;> ring
theorem source_pushforward (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (o : Option (Letter × Letter)) :
    (∑ a : Source, if outcome a = o then sourceMass ρ a else 0) = outcomeMass ρ o := by
  have hden : 2-ρ ≠ 0 := ne_of_gt (by linarith)
  simp only [Fintype.sum_prod_type]
  cases o with
  | none =>
    norm_num +decide [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
      Fin.sum_univ_three] <;>
      ring
  | some xy =>
    rcases xy with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;>
      norm_num +decide [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
        exteriorPairMass,noiseKeep,ternaryNoiseKernel,Fin.sum_univ_three] <;>
      field_simp [hden] <;> ring
theorem sourceWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : (I → Option (Letter × Letter)) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) * F (fun i => outcome (a i))) =
      ∑ o : I → Option (Letter × Letter), (∏ i, outcomeMass ρ (o i)) * F o := by
  rw [productWord_sum_pushforward (fun _ : I => outcome) (fun _ => sourceMass ρ) F]
  simp only [source_pushforward ρ hρ hρ1]
theorem outcomeWord_factor {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (b : BernoulliRestriction I (Letter × Letter)) :
    (∏ i, outcomeMass ρ (restrictionAsOption b i)) =
      bernoulliWordMass (ρ/2) b.1 * ∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i) := by
  let w : I → Letter × Letter → ℝ := fun _ => exteriorPairMass ρ
  have h (i : I) (o : Option (Letter × Letter)) :
      outcomeMass ρ o = halfOutputMass (w i) (ρ/2) o := by cases o <;> rfl
  calc
    _ = ∏ i, halfOutputMass (w i) (ρ/2) (restrictionAsOption b i) :=
      Finset.prod_congr rfl fun i _ => h i _
    _ = bernoulliRestrictionMass (ρ/2) w b := halfOutputMass_restrictionAsOption w (ρ/2) b
    _ = _ := rfl
theorem sourceWord_conditional_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ b : BernoulliRestriction I (Letter × Letter), bernoulliWordMass (ρ/2) b.1 *
        (∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i)) * F b := by
  rw [sourceWord_expectation ρ hρ hρ1 (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I (Letter × Letter))
  intro o
  rw [← outcomeWord_factor]
  change _ = (∏ i, outcomeMass ρ (restrictionAsOption (optionAsRestriction o) i)) *
    F (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction]
def exteriorWordsEquiv (I : Type*) (m : I → Bool) :
    (({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter)) ≃
      ({i : I // ¬m i = true} → Letter × Letter) where
  toFun xy i := (xy.1 i,xy.2 i)
  invFun xy := (fun i => (xy i).1,fun i => (xy i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _
theorem sourceWord_split_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        ∑ x : {i : I // ¬m i = true} → Letter, ∑ y : {i : I // ¬m i = true} → Letter,
          ((∏ i, ternaryNoiseWeight (x i)) *
            ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) *
            F ⟨m,fun i => (x i,y i)⟩ := by
  rw [sourceWord_conditional_expectation ρ hρ hρ1,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  conv_lhs => simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type
    (fun xy : ({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter) =>
      ((∏ i, ternaryNoiseWeight (xy.1 i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (xy.1 i) (xy.2 i)) *
        F ⟨m,fun i => (xy.1 i,xy.2 i)⟩)]
  symm
  apply Fintype.sum_equiv (exteriorWordsEquiv I m)
  intro b
  simp only [exteriorWordsEquiv,Equiv.coe_fn_mk,exteriorPairMass,Finset.prod_mul_distrib]
end TernaryRestrictionPairLaw
end Green17
end
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical
abbrev Latent := Bool × Bool × (Letter × Letter × Letter)
def latentSource (a : Latent) : Source :=
  (a.1, a.2.1, if a.1 then a.2.2.2 else (a.2.2.1, a.2.2.1))
noncomputable def latentMass (ρ : ℝ) (a : Latent) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (ternaryNoiseWeight a.2.2.1 *
      (ternaryNoiseWeight a.2.2.2.1 * ternaryNoiseWeight a.2.2.2.2))
set_option maxHeartbeats 6000000 in
theorem latentSource_pushforward (ρ : ℝ) (o : Source) :
    (∑ a, if latentSource a = o then latentMass ρ a else 0) = sourceMass ρ o := by
  obtain ⟨b,c,x,y⟩ := o
  cases b <;> cases c <;> fin_cases x <;> fin_cases y <;>
    norm_num +decide [Fintype.sum_prod_type,Fin.sum_univ_three,latentMass,latentSource,sourceMass,
      ternaryNoiseWeight,bernoulliBitMass, Prod.mk.injEq] <;> ring
theorem latentWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Latent, (∏ i, latentMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (latentSource (a i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [productWord_sum_pushforward (fun _ : I => latentSource) (fun _ => latentMass ρ)
    (fun a : I → Source => F (optionAsRestriction (fun i => outcome (a i))))]
  simp only [latentSource_pushforward]
abbrev LatentWords (I : Type*) :=
  (I → Bool) × (I → Bool) × ((I → Letter) × (I → Letter) × (I → Letter))
def latentWordsEquiv (I : Type*) : LatentWords I ≃ (I → Latent) where
  toFun a i := (a.1 i,a.2.1 i,a.2.2.1 i,a.2.2.2.1 i,a.2.2.2.2 i)
  invFun a := (fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2.1,
    fun i => (a i).2.2.2.1,fun i => (a i).2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem latentWord_independent_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, ∑ c : I → Bool, ∑ z : I → Letter, ∑ x : I → Letter, ∑ y : I → Letter,
      (bernoulliWordMass ρ p * (1/2 : ℝ) ^ Fintype.card I *
        ((∏ i, ternaryNoiseWeight (z i)) *
          ((∏ i, ternaryNoiseWeight (x i)) * (∏ i, ternaryNoiseWeight (y i))))) *
        F (optionAsRestriction (fun i => if p i && c i then none
          else some (if p i then (x i,y i) else (z i,z i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_expectation]
  let G : LatentWords I → ℝ := fun a =>
    (bernoulliWordMass ρ a.1 * (1/2 : ℝ) ^ Fintype.card I *
      ((∏ i, ternaryNoiseWeight (a.2.2.1 i)) *
        ((∏ i, ternaryNoiseWeight (a.2.2.2.1 i)) * (∏ i, ternaryNoiseWeight (a.2.2.2.2 i))))) *
      F (optionAsRestriction (fun i => if a.1 i && a.2.1 i then none
        else some (if a.1 i then (a.2.2.2.1 i,a.2.2.2.2 i) else (a.2.2.1 i,a.2.2.1 i))))
  calc
    _ = ∑ a, G a := by simp only [G, LatentWords, Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv (latentWordsEquiv I)
      intro a
      simp only [G,latentWordsEquiv, Equiv.coe_fn_mk, outcome,latentSource,
        latentMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,bernoulliWordMass]; rfl
theorem latentWord_section_compose {I : Type*} (p c : I → Bool)
    (z x y : I → Letter) :
    let m : I → Bool := fun i => p i && c i
    let X := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => x i.val.val)
    let Y := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => y i.val.val)
    optionAsRestriction (fun i => if p i && c i then none
      else some (if p i then (x i,y i) else (z i,z i))) = ⟨m,fun i => (X i,Y i)⟩ := by
  dsimp only
  apply (optionRestrictionEquiv I (Letter × Letter)).symm.injective
  change restrictionAsOption (optionAsRestriction _) = restrictionAsOption _
  rw [restrictionAsOption_optionAsRestriction]
  funext i
  cases hp : p i <;> cases hc : c i <;> simp [hp,hc,restrictionAsOption,maskComposeOutside]
end Green17.TernaryRestrictionPairLaw
end
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical
noncomputable def uniformWord {I : Type*} [Fintype I] (z : I → Letter) : ℝ :=
  ∏ i, ternaryNoiseWeight (z i)
theorem uniformWord_nonneg {I : Type*} [Fintype I] (z : I → Letter) :
    0 ≤ uniformWord z := Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
theorem uniformWord_total (I : Type*) [Fintype I] [DecidableEq I] : ∑ z : I → Letter, uniformWord z = 1 := by
  unfold uniformWord
  rw [← Fintype.prod_sum (fun _ : I => ternaryNoiseWeight)]
  simp [ternaryNoiseWeight]
theorem uniformWord_restrict {I : Type*} [Fintype I] [DecidableEq I] (r : I → Prop) [DecidablePred r]
    (F : ({i : I // r i} → Letter) → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val)) =
      ∑ w : {i : I // r i} → Letter, uniformWord w * F w := by
  let e := Equiv.piEquivPiSubtypeProd r (fun _ => Letter)
  calc
    _ = ∑ ab : ({i : I // r i} → Letter) × ({i : I // ¬r i} → Letter),
        (uniformWord ab.1 * uniformWord ab.2) * F ab.1 := by
      apply Fintype.sum_equiv e
      intro w
      change uniformWord w * F _ = (uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val)) * F _
      rw [show uniformWord w = uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val) from
        (Fintype.prod_subtype_mul_prod_subtype r (fun i => ternaryNoiseWeight (w i))).symm]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_right_comm (uniformWord a)]
      rw [← Finset.mul_sum, uniformWord_total {i : I // ¬r i}, mul_one]
theorem fairCoinWord_total {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ _c : I → Bool, (1/2 : ℝ) ^ Fintype.card I) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [← mul_pow]
  norm_num
section
variable {I : Type*} [Fintype I] [DecidableEq I]
def childMask (p c : I → Bool) : I → Bool := fun i => p i && c i
abbrev OldExterior (p : I → Bool) := {i : I // ¬p i = true} → Letter
abbrev ChildFill (p c : I → Bool) :=
  {i : {j : I // p j = true} // ¬childMask p c i.val = true} → Letter
def childPair (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    BernoulliRestriction I (Letter × Letter) :=
  ⟨childMask p c,fun i =>
    (maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z x i,
     maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z y i)⟩
theorem uniformWord_childFill {p c : I → Bool} (F : ChildFill p c → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val.val)) =
      ∑ w : ChildFill p c, uniformWord w * F w := by
  refine (uniformWord_restrict (fun i => p i = true)
    (fun w => F (fun i => w i.val))).trans ?_
  exact uniformWord_restrict (fun i : {j : I // p j = true} => ¬childMask p c i.val = true) F
theorem uniformWord_childFill_two {p c : I → Bool} (F : ChildFill p c → ChildFill p c → ℝ) :
    (∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
      F (fun i => x i.val.val) (fun i => y i.val.val)) =
        ∑ x : ChildFill p c, uniformWord x * ∑ y : ChildFill p c, uniformWord y * F x y := by
  let G (x : ChildFill p c) := ∑ y : I → Letter, uniformWord y * F x (fun i => y i.val.val)
  change (∑ x : I → Letter, uniformWord x * G (fun i => x i.val.val)) = _
  rw [uniformWord_childFill (p := p) (c := c) G]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (uniformWord x * ·) (uniformWord_childFill (p := p) (c := c) (F x))
set_option maxHeartbeats 1000000 in
theorem latentWord_dependent_expectation (ρ : ℝ)
    (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ c : I → Bool, (1/2 : ℝ)^Fintype.card I *
        ∑ z : OldExterior p, uniformWord z *
          ∑ x : ChildFill p c, uniformWord x *
            ∑ y : ChildFill p c, uniformWord y * F (childPair p c z x y)) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_independent_expectation]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let W := bernoulliWordMass ρ p * (1/2 : ℝ)^Fintype.card I
  rw [← mul_assoc]
  change W * _ = _
  have hev (z : OldExterior p) := (uniformWord_childFill_two (p := p) (c := c)
    (fun x y => F (childPair p c z x y))).symm
  simp only [hev]
  let H (z : OldExterior p) := ∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
        F (childPair p c z (fun i => x i.val.val) (fun i => y i.val.val))
  change W * (∑ z : OldExterior p, uniformWord z * H z) = _
  rw [← uniformWord_restrict (fun i => ¬p i = true) H]
  simp only [H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show childPair p c (fun i => z i.val) (fun i => x i.val.val)
      (fun i => y i.val.val) = _ from (latentWord_section_compose p c z x y).symm]
  simp only [W,uniformWord]
  ring
theorem latentWord_event_lower (ρ k : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (E : BernoulliRestriction I (Letter × Letter) → Prop)
    (h : ∀ p c z, G p z → k ≤ ∑ x : ChildFill p c, uniformWord x *
      ∑ y : ChildFill p c, uniformWord y * (if E (childPair p c z x y) then 1 else 0)) :
    k * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if E (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  change _ ≤ ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
    (fun b => if E b then (1 : ℝ) else 0) (optionAsRestriction (fun i => outcome (a i)))
  rw [← latentWord_dependent_expectation ρ (fun b => if E b then (1 : ℝ) else 0)]
  let A (p : I → Bool) := ∑ z : OldExterior p, uniformWord z * (if G p z then (1 : ℝ) else 0)
  change k * (∑ p : I → Bool, bernoulliWordMass ρ p * A p) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by
    cases hi : p i <;> simp [bernoulliBitMass,hρ,sub_nonneg.mpr hρ1]))
  calc
    k * A p = ∑ _c : I → Bool, (1/2 : ℝ)^Fintype.card I * (k * A p) := by
      rw [← Finset.sum_mul, fairCoinWord_total, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show k * A p = ∑ z : OldExterior p, uniformWord z *
          (k * (if G p z then (1 : ℝ) else 0)) by
        simp only [A,Finset.mul_sum,mul_left_comm k]]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (uniformWord_nonneg z)
      by_cases hz : G p z
      · simpa only [hz,ite_true,mul_one] using h p c z hz
      · simp only [hz,ite_false,mul_zero]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (uniformWord_nonneg x)
          (Finset.sum_nonneg fun y _ => mul_nonneg (uniformWord_nonneg y) (by split <;> norm_num))
end
end Green17.TernaryRestrictionPairLaw
end
section
open MeasureTheory Set
open scoped ENNReal NNReal Real
namespace Green17
namespace GaussianHash
open ProbabilityTheory
theorem pdf_le_peak (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
theorem gaussian_interval_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (hab : a ≤ b) :
    gaussianReal μ v (Icc a b) ≤ ENNReal.ofReal ((b-a) / √(2 * Real.pi * (v : ℝ))) := by
  let s := Icc a b
  let C := (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [gaussianReal_apply_eq_integral _ hv]
  apply ENNReal.ofReal_le_ofReal
  have hint : IntegrableOn (fun _ : ℝ => C) s :=
    integrableOn_const (by simp [s, Real.volume_Icc])
  calc
    _ ≤ ∫ _ : ℝ in s, C :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict hint (pdf_le_peak μ v)
    _ = _ := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ]
      simp only [s, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, C, div_eq_mul_inv]
theorem gaussian_abs_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    gaussianReal μ v {x | |x| ≤ W} ≤
      ENNReal.ofReal (2*W / √(2 * Real.pi * (v : ℝ))) := by
  have hset : {x : ℝ | |x| ≤ W} = Icc (-W) W := by
    ext x
    change |x| ≤ W ↔ -W ≤ x ∧ x ≤ W
    exact abs_le
  rw [hset]
  have eq : W - -W = 2*W := by ring
  simpa only [eq] using gaussian_interval_le μ hv (show -W ≤ W by linarith)
theorem same_floor_abs_sub_lt_one {a b off : ℝ}
    (h : ⌊a+off⌋ = ⌊b+off⌋) : |a-b| < 1 := by
  have ha₁ := Int.floor_le (a+off)
  have ha₂ := Int.lt_floor_add_one (a+off)
  have hb₁ := Int.floor_le (b+off)
  have hb₂ := Int.lt_floor_add_one (b+off)
  rw [h] at ha₁ ha₂
  rw [abs_lt]
  constructor <;> linarith
theorem same_floor_scaled_abs_sub_lt {a b off W : ℝ} (hW : 0 < W)
    (h : ⌊a/W+off⌋ = ⌊b/W+off⌋) : |a-b| < W := by
  have h' := same_floor_abs_sub_lt_one h
  rw [← sub_div, abs_div, abs_of_pos hW, div_lt_iff₀ hW, one_mul] at h'
  exact h'
section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem map_stdGaussian_inner (x : E) :
    (stdGaussian E).map (innerSL ℝ x) = gaussianReal 0 (‖x‖^2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]
theorem stdGaussian_abs_inner_le (x : E) (hx : x ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    stdGaussian E {g | |(innerSL ℝ x) g| ≤ W} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x‖)) := by
  let L := innerSL ℝ x
  let s : Set ℝ := {y | |y| ≤ W}
  have hs : MeasurableSet s := by
    change MeasurableSet ((fun y : ℝ => |y|) ⁻¹' Iic W)
    exact continuous_abs.measurable measurableSet_Iic
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  have hv : (‖x‖^2).toNNReal ≠ 0 := by
    intro he
    have e := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    simp [hp.le] at e
    exact hx e
  have hmap : (stdGaussian E).map L s = stdGaussian E {g | |L g| ≤ W} :=
    Measure.map_apply L.continuous.measurable hs
  rw [← hmap, map_stdGaussian_inner x]
  have H := gaussian_abs_le 0 hv W hW
  rw [Real.coe_toNNReal _ hp.le, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at H
  exact H
theorem stdGaussian_hash_collision_le (x y : E) (W off : ℝ)
    (hW : 0 < W) (hxy : x ≠ y) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x-y‖)) := by
  refine (measure_mono ?_).trans (stdGaussian_abs_inner_le (x-y) (sub_ne_zero.mpr hxy) W hW.le)
  intro g hg
  change ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋ at hg
  change |(innerSL ℝ (x-y)) g| ≤ W
  rw [map_sub, sub_apply]
  exact (same_floor_scaled_abs_sub_lt hW hg).le
theorem stdGaussian_hash_far_collision_le (x y : E) (W off R : ℝ)
    (hW : 0 < W) (hR : 0 < R) (hxy : R ≤ ‖x-y‖) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * R)) := by
  have hne : x ≠ y := by
    intro h
    simp [h] at hxy
    exact hR.not_ge hxy
  refine (stdGaussian_hash_collision_le x y W off hW hne).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hxy (by positivity)
end Projection
end GaussianHash
end Green17
end
section
namespace Green17
namespace ShiftedFloorHash
private theorem near_floor_pair_of_le (a b : ℝ) (hab : a ≤ b) (hnear : b - a ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  let k : ℤ := ⌊a⌋
  have ha₀ : (k : ℝ) ≤ a := Int.floor_le a
  have ha₁ : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  by_cases hb : b < (k : ℝ) + 1
  · left
    exact (Int.floor_eq_iff.mpr ⟨ha₀.trans hab, hb⟩ : ⌊b⌋ = k).symm
  · right
    have hb₀ : (k : ℝ) + 1 ≤ b := le_of_not_gt hb
    have hleft : ⌊a + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have hright : ⌊b + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hleft, hright]
theorem near_floor_pair (a b : ℝ) (h : |a - b| ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  rcases le_total a b with hab | hba
  · exact near_floor_pair_of_le a b hab (by linarith)
  · exact (near_floor_pair_of_le b a hba hhi).imp Eq.symm Eq.symm
noncomputable def hash (width : ℝ) (shift : Bool) (a : ℝ) : ℤ :=
  ⌊a / width + if shift then 1/2 else 0⌋
theorem exists_hash_eq_of_dist_le (W a b : ℝ) (hW : 0 < W)
    (h : |a - b| ≤ W / 4) : ∃ s, hash W s a = hash W s b := by
  have hab : |a / W - b / W| ≤ 1/4 := by
    rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    linarith
  exact (near_floor_pair _ _ hab).elim
    (fun hh => ⟨false, by simpa [hash] using hh⟩)
    (fun hh => ⟨true, by simpa [hash] using hh⟩)
end ShiftedFloorHash
end Green17
end
section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Real
namespace Green17
namespace GaussianHash
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem stdGaussian_inner_tail (x : E) (c : ℝ) (hc : 0 < c) :
    stdGaussian E {g | c ≤ |(innerSL ℝ x) g|} ≤
      ENNReal.ofReal (‖x‖^2 / c^2) := by
  have h := meas_ge_le_variance_div_sq
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ x) 2 (by simp)) hc
  rw [variance_dual_stdGaussian, innerSL_apply_norm, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero] using h
theorem stdGaussian_inner_near (x : E) (D : ℝ) (hx : ‖x‖ ≤ D) :
    ENNReal.ofReal (3/4 : ℝ) ≤
      stdGaussian E {g | |(innerSL ℝ x) g| ≤ 2 * max 1 D} := by
  let c := 2 * max 1 D
  let s : Set E := {g | |(innerSL ℝ x) g| ≤ c}
  have hM : 0 < max 1 D := zero_lt_one.trans_le (le_max_left ..)
  have hc : 0 < c := mul_pos (by norm_num) hM
  have htail : stdGaussian E sᶜ ≤ ENNReal.ofReal (1/4 : ℝ) := by
    refine (measure_mono ?_).trans ((stdGaussian_inner_tail x c hc).trans ?_)
    · intro g hg
      change ¬ |(innerSL ℝ x) g| ≤ c at hg
      exact (lt_of_not_ge hg).le
    · apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hc)).2
      have hnorm := pow_le_pow_left₀ (norm_nonneg x) (hx.trans (le_max_right (1 : ℝ) D)) 2
      dsimp only [c]
      nlinarith
  have havg : (1 : ℝ≥0∞) ≤ stdGaussian E s + ENNReal.ofReal (1/4 : ℝ) := by
    calc
      _ = stdGaussian E (s ∪ sᶜ) := by simp
      _ ≤ stdGaussian E s + stdGaussian E sᶜ := measure_union_le _ _
      _ ≤ _ := add_le_add_right htail _
  change ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E s
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1/4 : ℝ)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  convert havg using 1
  norm_num
theorem stdGaussian_near_collision_sum (x y : E) (D : ℝ) (hxy : ‖x-y‖ ≤ D) :
    let W := 8 * max 1 D
    let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
        ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
    ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E (C false) + stdGaussian E (C true) := by
  dsimp only
  let W := 8 * max 1 D
  let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
    ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  refine (stdGaussian_inner_near (x-y) D hxy).trans
    ((measure_mono (t := C false ∪ C true) ?_).trans (measure_union_le _ _))
  intro g hg
  change |(innerSL ℝ (x-y)) g| ≤ _ at hg
  rw [map_sub, sub_apply] at hg
  have hd : |(innerSL ℝ x) g - (innerSL ℝ y) g| ≤ W / 4 := by
    rw [show W / 4 = 2 * max 1 D by dsimp only [W]; ring]
    exact hg
  obtain ⟨b,hb⟩ := ShiftedFloorHash.exists_hash_eq_of_dist_le W _ _ hW hd
  cases b
  · exact Or.inl hb
  · exact Or.inr hb
omit [FiniteDimensional ℝ E] in
theorem measurable_projected_hash (x : E) (W : ℝ) (b : Bool) :
    Measurable (fun g => ShiftedFloorHash.hash W b ((innerSL ℝ x) g)) := by
  have floorMeas : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun z => by
      simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact floorMeas.comp (by
    change Measurable fun g => (innerSL ℝ x) g / W + (if b then 1/2 else 0)
    exact ((innerSL ℝ x).continuous.measurable.div_const W).add_const _)
omit [FiniteDimensional ℝ E] in
theorem measurableSet_projected_collision (x y : E) (W : ℝ) (b : Bool) :
    MeasurableSet {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
      ShiftedFloorHash.hash W b ((innerSL ℝ y) g)} :=
  measurableSet_eq_fun (measurable_projected_hash x W b) (measurable_projected_hash y W b)
end GaussianHash
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem noisy_collision_le_independent {K : Type*} [Fintype K]
    (p P : K → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k ≤ 1)
    (hlocal : ∀ k, P k ≤ C*p k*√(p k)+r*p k) :
    ∑ k, P k ≤ C*√(√(∑ k, (p k)^2))+r := by
  let Q := ∑ k, (p k)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmax (k : K) : p k ≤ √Q := by
    apply (Real.le_sqrt (hp k) hQ).2
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ k)
  calc
    _ ≤ ∑ k, (C*p k*√(√Q)+r*p k) := by
      exact Finset.sum_le_sum fun k _ => (hlocal k).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax k))
          (mul_nonneg hC (hp k))) le_rfl)
    _ = (C*√(√Q)+r)*(∑ k, p k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_of_le_one_right (add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hr) hs
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace HashBucketPartition
open Classical
variable {X K : Type*} [Fintype X] [DecidableEq K]
noncomputable def bucket (f : X → K) (k : K) : Finset X :=
  Finset.univ.filter (fun x => f x = k)
theorem bucket_mass_sum (μ : X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f, finiteSubsetMass μ (bucket f k)) = ∑ x, μ x := by
  simp only [finiteSubsetMass, bucket, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp
theorem pair_collision_mass_sum (ν : X × X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f,
      finitePairEventMass ν (fun q => q.1 ∈ bucket f k ∧ q.2 ∈ bucket f k)) =
      finitePairEventMass ν (fun q => f q.1 = f q.2) := by
  simp only [finitePairEventMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : f q.1 = f q.2
  · rw [if_pos h, Finset.sum_eq_single (f q.1)]
    · simp [bucket,h]
    · intro k _ hk
      simp [bucket, Ne.symm hk]
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    intro k _
    have hh : ¬ (f q.1 = k ∧ f q.2 = k) := fun ⟨h1,h2⟩ => h (h1.trans h2.symm)
    simp [bucket,hh]
theorem independent_bucket_mass (μ : X → ℝ) (A : Finset X) :
    finitePairEventMass (fun q : X × X => μ q.1 * μ q.2) (fun q => q.1 ∈ A ∧ q.2 ∈ A) =
      (finiteSubsetMass μ A)^2 := by
  simp only [finitePairEventMass, Fintype.sum_prod_type, finiteSubsetMass, pow_two,
    Finset.sum_mul_sum]
  have hh (x y : X) : (if x ∈ A ∧ y ∈ A then μ x * μ y else 0) =
      (if x ∈ A then μ x else 0) * (if y ∈ A then μ y else 0) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy]
  simp_rw [hh]
  rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_mul_sum]
  simp
theorem collision_bound_of_bucket_bound (μ : X → ℝ) (ν : X × X → ℝ)
    (f : X → K) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1)
    (hlocal : ∀ A : Finset X,
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) :
    finitePairEventMass ν (fun q => f q.1 = f q.2) ≤
      C * √(√(finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
        (fun q => f q.1 = f q.2))) + r := by
  let T := Finset.univ.image f
  let p (k : K) := finiteSubsetMass μ (bucket f k)
  let q (k : K) := finitePairEventMass ν (fun x => x.1 ∈ bucket f k ∧ x.2 ∈ bucket f k)
  have hp : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg fun x _ => hμ x
  have hsum : ∑ k : ↥T, p k ≤ 1 := by
    rw [Finset.sum_coe_sort]
    exact (bucket_mass_sum μ f).le.trans hμ1
  have h := noisy_collision_le_independent (fun k : ↥T => p k) (fun k : ↥T => q k)
    C r hC hr (fun k => hp k) hsum (fun k => hlocal (bucket f k))
  have htc : (∑ k : ↥T, (p k)^2) = ∑ k ∈ T, (p k)^2 := Finset.sum_coe_sort T (fun k => (p k)^2)
  rw [Finset.sum_coe_sort, htc] at h
  change (∑ k ∈ T, q k) ≤ C * √(√(∑ k ∈ T, (p k)^2)) + r at h
  have hq : (∑ k ∈ T, q k) = _ := pair_collision_mass_sum ν f
  have hps : (∑ k ∈ T, (p k)^2) =
      finitePairEventMass (fun x : X × X => μ x.1 * μ x.2) (fun x => f x.1 = f x.2) := by
    simp_rw [p, ← independent_bucket_mass μ]
    exact pair_collision_mass_sum _ f
  rwa [hq,hps] at h
end HashBucketPartition
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace HashCollisionIntegration
open Classical
variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
noncomputable def massAt (ν : X × X → ℝ) (event : X × X → Set Ω) (g : Ω) : ℝ :=
  ∑ x, (event x).indicator (fun _ => ν x) g
theorem integrable_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) : Integrable (massAt ν event) P := by
  unfold massAt
  exact integrable_finsetSum _ fun x _ => (integrable_const (ν x)).indicator (hmeas x)
theorem integral_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) :
    (∫ z, massAt ν event z ∂P) = ∑ x, ν x * P.real (event x) := by
  unfold massAt
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_indicator_const _ (hmeas x), smul_eq_mul, mul_comm]
  · exact fun x _ => (integrable_const (ν x)).indicator (hmeas x)
theorem sqrt_sqrt_le_affine (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    √(√q) ≤ t + q / t^3 := by
  let u := √(√q)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu4 : u^4 = q := by
    calc
      u^4 = (u^2)^2 := by ring
      _ = q := by rw [show u^2 = √q from Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  by_cases h : u ≤ t
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hh : t^3 ≤ u^3 := pow_le_pow_left₀ ht.le (le_of_lt (lt_of_not_ge h)) 3
    have hmul := mul_le_mul_of_nonneg_left hh hu
    have H : u * t^3 ≤ q := hmul.trans (by rw [← hu4]; exact Eq.le (by ring))
    exact ((le_div_iff₀ (pow_pos ht _)).2 H).trans (le_add_of_nonneg_left ht.le)
theorem integral_collision_affine
    (ν μ : X × X → ℝ) (event : X × X → Set Ω) (hmeas : ∀ x, MeasurableSet (event x))
    (C r t : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (hμ : ∀ x, 0 ≤ μ x)
    (hpoint : ∀ g, massAt ν event g ≤ C * √(√(massAt μ event g)) + r) :
    (∑ x, ν x * P.real (event x)) ≤
      C * t + r + (C / t^3) * (∑ x, μ x * P.real (event x)) := by
  have hnon (g : Ω) : 0 ≤ massAt μ event g := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : g ∈ event x <;> simp [Set.indicator,hx,hμ]
  have hpt (g : Ω) : massAt ν event g ≤ (C*t+r) + (C/t^3) * massAt μ event g := by
    have hh := mul_le_mul_of_nonneg_left (sqrt_sqrt_le_affine _ _ (hnon g) ht) hC
    apply (hpoint g).trans
    calc
      _ ≤ C * (t + massAt μ event g / t^3) + r := add_le_add_left hh r
      _ = _ := by ring
  have hiν := integrable_massAt P ν event hmeas
  have hiμ := integrable_massAt P μ event hmeas
  have h := integral_mono hiν ((integrable_const (C*t+r)).add (hiμ.const_mul (C/t^3))) hpt
  change (∫ z, massAt ν event z ∂P) ≤ (∫ z, (C*t+r) + (C/t^3) * massAt μ event z ∂P) at h
  rw [integral_add (integrable_const _) (hiμ.const_mul _), integral_const_mul,
    integral_const, integral_massAt P ν event hmeas,
    integral_massAt P μ event hmeas] at h
  simpa [Measure.real, measure_univ] using h
end HashCollisionIntegration
end Green17
end
section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace Green17
namespace GaussianHash
open Classical
theorem near_pairs_of_noisy_pairs_of_bucket_bound
    (D C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (f : X → E) (μ : X → ℝ) (ν : X × X → ℝ) (r : ℝ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x ≤ 1) → (∀ x, 0 ≤ ν x) →
        0 ≤ r → r ≤ ε / 16 →
        (∀ A : Finset X, finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
          C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) →
        ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
          (fun q => ‖f q.1 - f q.2‖ ≤ R) := by
  let t := ε / (16 * (C+1))
  have ht : 0 < t := div_pos hε (by positivity)
  let K := C / t^3
  have hK : 0 ≤ K := div_nonneg hC (by positivity)
  let W := 8 * max 1 D
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  let u := ε / (16 * (K+1))
  have hu : 0 < u := div_pos hε (by positivity)
  let R := (2*W)/(√(2*Real.pi)*u)
  have hR : 0 < R := by
    dsimp only [R]
    exact div_pos (by positivity) (by positivity [Real.pi_pos])
  refine ⟨R, hR, u, hu, ?_⟩
  intro X E _ _ _ _ _ _ f μ ν r hμ hμ1 hν hr hrε hlocal hnear
  let P := stdGaussian E
  let qμ (x : X × X) := μ x.1 * μ x.2
  have hqμ (x : X × X) : 0 ≤ qμ x := mul_nonneg (hμ _) (hμ _)
  let fhash (s : Bool) (g : E) (x : X) := ShiftedFloorHash.hash W s ((innerSL ℝ (f x)) g)
  let ev (s : Bool) (x : X × X) : Set E := {g | fhash s g x.1 = fhash s g x.2}
  have hmeas (s : Bool) (x : X × X) : MeasurableSet (ev s x) :=
    measurableSet_projected_collision _ _ W s
  let avg (μ' : X × X → ℝ) (s : Bool) : ℝ := ∑ x, μ' x * P.real (ev s x)
  have heq (s : Bool) (g : E) (m : X × X → ℝ) :
      HashCollisionIntegration.massAt m (ev s) g =
        finitePairEventMass m (fun x => fhash s g x.1 = fhash s g x.2) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : fhash s g x.1 = fhash s g x.2 <;> simp [Set.indicator, ev, hx]
  have hpoint (s : Bool) (g : E) :
      HashCollisionIntegration.massAt ν (ev s) g ≤
        C * √(√(HashCollisionIntegration.massAt qμ (ev s) g)) + r := by
    rw [heq, heq]
    exact HashBucketPartition.collision_bound_of_bucket_bound μ ν (fhash s g) C r hC hr hμ hμ1 hlocal
  have hupper (s : Bool) : avg ν s ≤ C*t+r+K*(avg qμ s) :=
    HashCollisionIntegration.integral_collision_affine P ν qμ (ev s) (hmeas s)
      C r t hC ht hqμ (hpoint s)
  have hnear' (x : X × X) (hx : ‖f x.1 - f x.2‖ ≤ D) :
      (3/4 : ℝ) ≤ P.real (ev false x) + P.real (ev true x) := by
    have hh := stdGaussian_near_collision_sum (f x.1) (f x.2) D hx
    dsimp only at hh
    change ENNReal.ofReal (3/4 : ℝ) ≤ P (ev false x) + P (ev true x) at hh
    have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hh
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh'
    exact hh'
  have hfar (s : Bool) (x : X × X) (hx : R ≤ ‖f x.1 - f x.2‖) :
      P.real (ev s x) ≤ u := by
    have hh := stdGaussian_hash_far_collision_le (f x.1) (f x.2) W
      (if s then 1/2 else 0) R hW hR hx
    change P (ev s x) ≤ _ at hh
    have hden : 0 < √(2*Real.pi) := Real.sqrt_pos.2 (by positivity [Real.pi_pos])
    have hval : (2*W)/(√(2*Real.pi)*R) = u := by
      dsimp only [R]
      field_simp [hden.ne', hW.ne', hu.ne']
    rw [hval] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hu.le)
  have Hnear : ε * (3/4) ≤ avg ν false + avg ν true := by
    apply (mul_le_mul_of_nonneg_right hnear (by norm_num)).trans
    unfold finitePairEventMass avg
    rw [Finset.sum_add_distrib |>.symm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ‖f x.1 - f x.2‖ ≤ D
    · simp only [hx, ite_true, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hnear' x hx) (hν x)
    · simp only [hx, ite_false, zero_mul]
      exact add_nonneg (mul_nonneg (hν x) ENNReal.toReal_nonneg)
        (mul_nonneg (hν x) ENNReal.toReal_nonneg)
  let M := finitePairEventMass qμ (fun x => ‖f x.1 - f x.2‖ ≤ R)
  have hqsum : ∑ x, qμ x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [qμ, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 : 0 ≤ ∑ x, μ x := Finset.sum_nonneg fun x _ => hμ x
    exact (mul_le_of_le_one_right h0 hμ1).trans hμ1
  have Hfar (s : Bool) : avg qμ s ≤ M+u := by
    calc
      _ ≤ ∑ x, ((if ‖f x.1 - f x.2‖ ≤ R then qμ x else 0) + qμ x * u) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : ‖f x.1 - f x.2‖ ≤ R
        · have hp : P.real (ev s x) ≤ 1 := by
            simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
              (prob_le_one (μ := P) (s := ev s x))
          exact (mul_le_of_le_one_right (hqμ x) hp).trans (by simpa [hx] using mul_nonneg (hqμ x) hu.le)
        · simp only [hx, ite_false, zero_add]
          exact mul_le_mul_of_nonneg_left (hfar s x (le_of_not_ge hx)) (hqμ x)
      _ ≤ M+u := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        apply add_le_add_right
        exact (mul_le_mul_of_nonneg_right hqsum hu.le).trans_eq (one_mul _)
  have hCt : C*t ≤ ε/16 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (C + 1))]
    nlinarith
  have hKu : K*u ≤ ε/16 := by
    dsimp only [u]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (K + 1))]
    nlinarith
  have H (s : Bool) : avg ν s ≤ C*t+r+K*(M+u) :=
    (hupper s).trans (by gcongr; exact Hfar s)
  by_contra! hfail
  change M < u at hfail
  have hmul := mul_le_mul_of_nonneg_left hfail.le hK
  nlinarith [H false,H true]
end GaussianHash
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def biasedBitScore (p : ℝ) (k x : Bool) : ℝ :=
  if k then (realBit x-p)/√(p*(1-p)) else 1
theorem biasedBitScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (k l : Bool) :
    (∑ x, bernoulliBitMass p x * (biasedBitScore p k x * biasedBitScore p l x)) =
      if k=l then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : (√(p*(1-p)))^2 = p*(1-p) := Real.sq_sqrt hpq.le
  cases k <;> cases l
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,one_mul,mul_one, Bool.true_eq_false]
  · ring
  · field_simp; ring
  · field_simp; ring
  · rw [← pow_two,← pow_two,div_pow,div_pow,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring
theorem biasedBitScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) (k x : Bool) :
    (∑ y, bitNoiseKernel p θ x y * biasedBitScore p k y) =
      (if k then θ else 1)*biasedBitScore p k x := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  cases k <;> cases x <;>
    simp [biasedBitScore,bitNoiseKernel,bernoulliBitMass,realBit] <;>
    field_simp <;> ring
noncomputable def biasedWordScore (p : ℝ) {n : ℕ}
    (k x : Fin n → Bool) : ℝ := ∏ i, biasedBitScore p (k i) (x i)
def biasedWordDegree {n : ℕ} (k : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => k i = true).card
theorem biasedWordScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    {n : ℕ} (k l : Fin n → Bool) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (biasedWordScore p k x * biasedWordScore p l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bernoulliBitMass p x *
    (biasedBitScore p (k i) x * biasedBitScore p (l i) x))]
  simp only [biasedBitScore_orthogonal p hp hp1]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem biasedWordScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (k x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * biasedWordScore p k y) =
      θ^biasedWordDegree k * biasedWordScore p k x := by
  simp only [tensorWordNoise,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => bitNoiseKernel p θ (x i) y * biasedBitScore p (k i) y)]
  simp only [biasedBitScore_noise p θ hp hp1,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = true then θ else 1) = _
  rw [Finset.prod_ite]
  simp [biasedWordDegree]
theorem biasedBitScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (x y : Bool) :
    (∑ k, bernoulliBitMass p y*(biasedBitScore p k x * biasedBitScore p k y)) =
      if x=y then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : √(p*(1-p))*√(p*(1-p)) = p*(1-p) := Real.mul_self_sqrt hpq.le
  cases x <;> cases y
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,mul_one, Bool.true_eq_false]
    rw [div_mul_div_comm,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring
theorem biasedWordScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (x y : Fin n → Bool) :
    (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => bernoulliBitMass p (y i) *
    (biasedBitScore p k (x i) * biasedBitScore p k (y i)))]
  simp only [biasedBitScore_complete p hp hp1]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def biasedWordCoeff (p : ℝ) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (k : Fin n → Bool) : ℝ :=
  ∑ x, tensorWordMass (bernoulliBitMass p) x * f x * biasedWordScore p k x
theorem biasedWordScore_expansion (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ k, biasedWordCoeff p f k * biasedWordScore p k x := by
  classical
  symm
  unfold biasedWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [biasedWordScore_complete p hp hp1]
theorem biasedWordCoeff_parseval (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2) = ∑ k, (biasedWordCoeff p f k)^2 := by
  classical
  let c := biasedWordCoeff p f
  let u := tensorWordMass (n := n) (bernoulliBitMass p)
  let φ := biasedWordScore (n := n) p
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← biasedWordScore_expansion p hp hp1 f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl
theorem biasedWordNoise_expansion (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y) =
      ∑ k, (θ^biasedWordDegree k * biasedWordCoeff p f k) * biasedWordScore p k x := by
  let c := biasedWordCoeff p f
  let K := tensorWordNoise (n := n) (bitNoiseKernel p θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * biasedWordScore p k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← biasedWordScore_expansion p hp hp1 f y]
    _ = ∑ k, c k * ∑ y, K x y * biasedWordScore p k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,biasedWordScore_noise p θ hp hp1]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
theorem biasedWordNoise_bilinear (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f g : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * f x *
      (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * g y)) =
      ∑ k, θ^biasedWordDegree k * biasedWordCoeff p f k * biasedWordCoeff p g k := by
  simp_rw [biasedWordNoise_expansion p θ hp hp1 g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold biasedWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
private theorem bit_weighted_indicator_fourth {X : Type*} [Fintype X]
    (w : X → ℝ) (A : X → Prop) (h : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let μ := ∑ x, if A x then w x else 0
    |∑ x, (if A x then w x else 0) * h x|^4 ≤ μ^3 * ∑ x, w x * (h x)^4 := by
  dsimp only
  let v (x : X) := if A x then w x else 0
  let μ := ∑ x, v x
  let H₂ := ∑ x, v x*(h x)^2
  let H₄ := ∑ x, w x*(h x)^4
  let H := ∑ x, v x*|h x|
  have hv (x : X) : 0 ≤ v x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hva (x : X) : v x ≤ w x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => hv x
  have h₂n : 0 ≤ H₂ := Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sq_nonneg _)
  have h₁ : H^2 ≤ H₂*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => |h x|)
      (fun x => (h x)^2) (fun _ => 1) (fun x _ => hv x) (fun _ _ => abs_nonneg _)
      (fun _ _ => sq_nonneg _) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [sq_abs,mul_one])
    simpa only [H,H₂,μ,mul_one] using hcs
  have h₂ : H₂^2 ≤ H₄*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => (h x)^2)
      (fun x => (h x)^4) (fun _ => 1) (fun x _ => hv x) (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [← pow_mul,mul_one])
    simp only [mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hva x) (by positivity)) hμ)
  have habs : |∑ x, v x * h x| ≤ H := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)])
  calc
    _ ≤ H^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = (H^2)^2 := by ring
    _ ≤ (H₂*μ)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = H₂^2*μ^2 := by ring
    _ ≤ (H₄*μ)*μ^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring
private theorem smoothedBool_indicator_energy (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hQ : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∑ x, tensorWordMass (bernoulliBitMass p) x *
        (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2)^2)
    {n : ℕ} (A : (Fin n → Bool) → Prop) :
    let w := tensorWordMass (n := n) (bernoulliBitMass p)
    let μ := ∑ x, if A x then w x else 0
    let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
    (∑ x, w x * (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^2) ≤ μ*√μ := by
  dsimp only
  let w := tensorWordMass (n := n) (bernoulliBitMass p)
  let μ := ∑ x, if A x then w x else 0
  let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
  let T (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :=
    ∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * g y
  let g := T f
  let E := ∑ x, w x * (g x)^2
  have hw (x : Fin n → Bool) : 0 ≤ w x := by
    apply Finset.prod_nonneg
    intro i _
    cases x i with
    | false => exact sub_nonneg.mpr hp1.le
    | true => exact hp.le
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl
  have hEq : E = ∑ x, (if A x then w x else 0) * T g x := by
    have hg := biasedWordNoise_bilinear p θ hp hp1 g f
    have hf := biasedWordNoise_bilinear p θ hp hp1 f g
    change (∑ x, w x*g x*g x) = _ at hg
    change (∑ x, w x*f x*T g x) = _ at hf
    calc
      _ = ∑ x, w x*g x*g x := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, θ^biasedWordDegree k * biasedWordCoeff p g k * biasedWordCoeff p f k := hg
      _ = ∑ x, w x*f x*T g x := by
        rw [hf]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : A x <;> simp [f,hx,w]
  have h := bit_weighted_indicator_fourth w A (T g) hw
  change |∑ x, (if A x then w x else 0) * T g x|^4 ≤ μ^3 * _ at h
  rw [← hEq] at h
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [abs_of_nonneg hE] at h
  have hh : E^4 ≤ μ^3*E^2 := h.trans
    (mul_le_mul_of_nonneg_left (hQ n g) (pow_nonneg hμ _))
  change E ≤ μ*√μ
  by_cases hE0 : E = 0
  · rw [hE0]
    exact mul_nonneg hμ (Real.sqrt_nonneg _)
  · have hE2 : 0 < E^2 := sq_pos_of_pos (lt_of_le_of_ne hE (Ne.symm hE0))
    have h₂ : E^2 ≤ μ^3 := (mul_le_mul_iff_left₀ hE2).mp (by nlinarith only [hh])
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hμ (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hμ]
    nlinarith only [h₂]
theorem biasedWordNoise_coeff (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (k : Fin n → Bool) :
    biasedWordCoeff p (fun x => ∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y) k =
      θ^biasedWordDegree k * biasedWordCoeff p f k := by
  classical
  let u := tensorWordMass (n := n) (bernoulliBitMass p)
  let φ := biasedWordScore (n := n) p
  let c := biasedWordCoeff p f
  unfold biasedWordCoeff
  simp_rw [biasedWordNoise_expansion p θ hp hp1 f]
  change (∑ x, u x * (∑ j, (θ^biasedWordDegree j*c j)*φ j x)*φ k x) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (θ^biasedWordDegree j*c j)*(∑ x, u x*(φ j x*φ k x)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [u,φ,c,biasedWordScore_orthogonal p hp hp1]
      rw [← Finset.mul_sum]
      rfl
private theorem biasedWordNoise_energy (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x *
      (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^2) =
      ∑ k, (θ^biasedWordDegree k)^2 * (biasedWordCoeff p f k)^2 := by
  rw [biasedWordCoeff_parseval p hp hp1]
  simp only [biasedWordNoise_coeff p θ hp hp1, mul_pow]
theorem exists_biasedBit_bucket_bound (p ell r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hell : 0 ≤ ell) (hell1 : ell < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : (Fin n → Bool) → Prop),
      let w := tensorWordMass (n := n) (bernoulliBitMass p)
      let μ := ∑ x, if A x then w x else 0
      (∑ x, ∑ y, if A x ∧ A y then
        w x * tensorWordNoise (bitNoiseKernel p ell) x y else 0) ≤ C*μ*√μ+r*μ := by
  classical
  obtain ⟨θ,hθ,hθ1,Hθ⟩ := exists_biasedBit_tensorQuartic p hp hp1
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ell^d < r := exists_pow_lt_of_lt_one hr hell1
  let C := ((θ^d)^2)⁻¹
  have hθd : 0 < (θ^d)^2 := sq_pos_of_pos (pow_pos hθ _)
  have hC : 0 < C := inv_pos.mpr hθd
  refine ⟨C,hC,?_⟩
  intro n A
  dsimp only
  let w := tensorWordMass (n := n) (bernoulliBitMass p)
  let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
  let μ := ∑ x, if A x then w x else 0
  let c := biasedWordCoeff p f
  have hP : (∑ k, (c k)^2) = μ := by
    rw [← biasedWordCoeff_parseval p hp hp1 f]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [f,hx,w]
  have hθE := smoothedBool_indicator_energy p θ hp hp1 Hθ A
  dsimp only at hθE
  rw [biasedWordNoise_energy p θ hp hp1] at hθE
  have hlower (k : Fin n → Bool) (hk : biasedWordDegree k ≤ d) :
      1 ≤ C*(θ^biasedWordDegree k)^2 := by
    have H := pow_le_pow_of_le_one hθ.le hθ1.le hk
    have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) H 2
    exact (show 1 = C*(θ^d)^2 by exact (inv_mul_cancel₀ hθd.ne').symm).le.trans
      (mul_le_mul_of_nonneg_left hsq hC.le)
  have hhigh (k : Fin n → Bool) (hk : ¬ biasedWordDegree k ≤ d) :
      ell^biasedWordDegree k ≤ r :=
    (pow_le_pow_of_le_one hell hell1.le (by omega : d ≤ biasedWordDegree k)).trans hd.le
  have hsum : (∑ k, ell^biasedWordDegree k*(c k)^2) ≤
      C*(∑ k, (θ^biasedWordDegree k)^2*(c k)^2)+r*(∑ k, (c k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : biasedWordDegree k ≤ d
    · have hg := (pow_le_one₀ hell hell1.le (n := biasedWordDegree k)).trans (hlower k hk)
      have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg (c k))
      nlinarith [mul_nonneg hr.le (sq_nonneg (c k))]
    · have hb := mul_le_mul_of_nonneg_right (hhigh k hk) (sq_nonneg (c k))
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (θ^biasedWordDegree k)) (sq_nonneg (c k)))]
  calc
    _ = ∑ x, w x*f x*(∑ y, tensorWordNoise (bitNoiseKernel p ell) x y*f y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : A x <;> by_cases hy : A y <;> simp [f,hx,hy,w]
    _ = ∑ k, ell^biasedWordDegree k*(c k)^2 := by
      rw [biasedWordNoise_bilinear p ell hp hp1]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    _ ≤ _ := hsum.trans (by
      rw [hP]
      exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθE hC.le) le_rfl)
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical
noncomputable def biasedWordPairMass (p ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * tensorWordNoise (bitNoiseKernel p ℓ) q.1 q.2
noncomputable def independentWordPairMass (p : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * bernoulliWordMass p q.2
theorem bernoulliWordMass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (x : Fin n → Bool) : 0 ≤ bernoulliWordMass p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [bernoulliBitMass,hp,hp1]
theorem biasedWordPairMass_nonneg (p ℓ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ} (q : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ biasedWordPairMass p ℓ q := by
  apply mul_nonneg (bernoulliWordMass_nonneg p hp hp1 _)
  apply Finset.prod_nonneg
  intro i _
  unfold bitNoiseKernel
  apply add_nonneg
  · split <;> simp [hℓ]
  · apply mul_nonneg (sub_nonneg.mpr hℓ1)
    cases q.2 i <;> simp [bernoulliBitMass,hp,hp1]
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem biasedBit_detailed_balance (p ℓ : ℝ) (x y : Bool) :
    bernoulliBitMass p x * bitNoiseKernel p ℓ x y =
      bernoulliBitMass p y * bitNoiseKernel p ℓ y x := by
  cases x <;> cases y <;> simp [bernoulliBitMass,bitNoiseKernel] <;> ring
theorem biasedWord_detailed_balance (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    bernoulliWordMass p x * tensorWordNoise (bitNoiseKernel p ℓ) x y =
      bernoulliWordMass p y * tensorWordNoise (bitNoiseKernel p ℓ) y x := by
  simp only [bernoulliWordMass,tensorWordNoise,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => biasedBit_detailed_balance p ℓ _ _)
theorem biasedBit_kernel_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) : 0 < bitNoiseKernel p ℓ x y := by
  apply add_pos_of_nonneg_of_pos
  · split <;> simp [hℓ]
  · apply mul_pos (sub_pos.mpr hℓ1)
    cases y <;> simp [bernoulliBitMass,hp,hp1]
theorem biasedBit_kernel_total (p ℓ : ℝ) (x : Bool) :
    (∑ y, bitNoiseKernel p ℓ x y) = 1 := by
  cases x <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring
theorem biasedWord_kernel_total (p ℓ : ℝ) {n : ℕ} (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) = 1 := by
  rw [show (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) =
    ∑ y : Fin n → Bool, ∏ i, bitNoiseKernel p ℓ (x i) (y i) from rfl]
  rw [← Fintype.prod_sum]
  simp only [biasedBit_kernel_total, Finset.prod_const_one]
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VoteBridge
noncomputable def localTwo (p ℓ : ℝ) (x a y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a * bitNoiseKernel p ℓ a y
noncomputable def localThree (p ℓ : ℝ) (x : Bool) (a : Bool × Bool) (y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a.1 * bitNoiseKernel p ℓ a.1 a.2 * bitNoiseKernel p ℓ a.2 y
theorem localTwo_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localTwo p ℓ x a y) = bitNoiseKernel p (ℓ^2) x y := by
  cases x <;> cases y <;> simp [localTwo, bitNoiseKernel, bernoulliBitMass] <;> ring
theorem localThree_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localThree p ℓ x a y) = bitNoiseKernel p (ℓ^3) x y := by
  rw [Fintype.sum_prod_type]
  cases x <;> cases y <;> simp [localThree, bitNoiseKernel, bernoulliBitMass] <;> ring
noncomputable def localCond {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x : Bool) (a : S) (y : Bool) : ℝ :=
  F x a y / ∑ u, F x u y
noncomputable def wordRaw {S : Type*} {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  ∏ i, F (x i) (a i) (y i)
noncomputable def wordCond {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  wordRaw F x a y / ∑ u, wordRaw F x u y
theorem wordRaw_total {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) :
    (∑ a, wordRaw F x a y) = ∏ i, ∑ a, F (x i) a (y i) := by
  exact (Fintype.prod_sum (fun i a => F (x i) a (y i))).symm
theorem wordCond_eq_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (a : Fin n → S) :
    wordCond F x a y = ∏ i, localCond F (x i) (a i) (y i) := by
  unfold wordCond
  rw [wordRaw_total]
  unfold wordRaw localCond
  rw [Finset.prod_div_distrib]
theorem localCond_total {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (h : (∑ a, F x a y) ≠ 0) :
    (∑ a, localCond F x a y) = 1 := by
  unfold localCond
  rw [← Finset.sum_div, div_self h]
theorem wordRaw_two {n : ℕ} (p ℓ : ℝ) (x a y : Fin n → Bool) :
    wordRaw (localTwo p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x a *
        tensorWordNoise (bitNoiseKernel p ℓ) a y := by
  simp [wordRaw, localTwo, tensorWordNoise, Finset.prod_mul_distrib]
theorem wordRaw_three {n : ℕ} (p ℓ : ℝ) (x y : Fin n → Bool) (a : Fin n → Bool × Bool) :
    wordRaw (localThree p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x (fun i => (a i).1) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).1) (fun i => (a i).2) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).2) y := by
  simp [wordRaw, localThree, tensorWordNoise, Finset.prod_mul_distrib]
theorem localTwo_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localTwo p ℓ x a y := by
  rw [localTwo_total]
  exact biasedBit_kernel_pos p _ hp hp1 (sq_nonneg _) (by nlinarith) x y
theorem localThree_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localThree p ℓ x a y := by
  rw [localThree_total]
  exact biasedBit_kernel_pos p _ hp hp1 (pow_nonneg hℓ _) (pow_lt_one₀ hℓ hℓ1 (by decide)) x y
theorem wordCond_event_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (test : Fin n → S → Prop) [∀ i u, Decidable (test i u)] :
    (∑ a : Fin n → S, if ∀ i, test i (a i) then wordCond F x a y else 0) =
      ∏ i : Fin n, ∑ u : S, if test i u then localCond F (x i) u (y i) else 0 := by
  let f (i : Fin n) (u : S) := if test i u then localCond F (x i) u (y i) else 0
  rw [Fintype.prod_sum f]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : ∀ i, test i (a i)
  · rw [if_pos he, wordCond_eq_prod]
    simp [f, he]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    rw [if_neg (fun h => hi (h i))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, hi]
theorem localCond_not_eq {S : Type*} [Fintype S] [DecidableEq S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (u : S) (ht : (∑ a, F x a y) ≠ 0) :
    (∑ a : S, if a ≠ u then localCond F x a y else 0) = 1 - localCond F x u y := by
  have h : (∑ a : S, ((if a ≠ u then localCond F x a y else 0) +
      (if a = u then localCond F x a y else 0))) = 1 := by
    rw [← localCond_total F x y ht]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = u <;> simp [ha]
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith
theorem wordCond_selected_pattern {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (J : Finset (Fin n)) (u : S)
    (pattern : Fin n → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if ∀ i ∈ J, decide (a i = u) = pattern i then wordCond F x a y else 0) =
      ∏ i ∈ J, if pattern i then localCond F true u true else 1 - localCond F true u true := by
  rw [wordCond_event_prod F x y (fun i z => i ∈ J → decide (z = u) = pattern i)]
  have h (i : Fin n) :
      (∑ a : S, if i ∈ J → decide (a = u) = pattern i then localCond F (x i) a (y i) else 0) =
        if i ∈ J then
          (if pattern i then localCond F true u true else 1 - localCond F true u true)
        else 1 := by
    by_cases hi : i ∈ J
    · obtain ⟨hx,hy⟩ := hend i hi
      cases pattern i
      · simp only [hi, true_implies, hx, hy, decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false]
        exact localCond_not_eq F true true u (by simpa [hx,hy] using ht i)
      · simp [hi,hx,hy,Finset.sum_ite_eq']
    · simp [hi, localCond_total _ _ _ (ht i)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  have eq : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
  rw [eq]
theorem localTwo_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localTwo p ℓ) true true true := by
  apply div_pos _ (localTwo_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localTwo
  exact mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
theorem localThree_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localThree p ℓ) true (true,true) true := by
  apply div_pos _ (localThree_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localThree
  exact mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
theorem wordRaw_two_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localTwo p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^2)) x y := by
  rw [wordRaw_total]
  simp only [localTwo_total, tensorWordNoise]
theorem wordRaw_three_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localThree p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^3)) x y := by
  rw [wordRaw_total]
  simp only [localThree_total, tensorWordNoise]
end VoteBridge
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
def seen (J : Finset (Fin n)) (u : S) (a : Fin n → S) : J → Bool :=
  fun i => decide (a i.val = u)
theorem seen_fiber_mass (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (b : J → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if seen J u a = b then wordCond F x a y else 0) =
      bernoulliWordMass (localCond F true u true) b := by
  let B (i : Fin n) : Bool := if h : i ∈ J then b ⟨i,h⟩ else false
  have he (a : Fin n → S) : seen J u a = b ↔ ∀ i ∈ J, decide (a i = u) = B i := by
    constructor
    · intro h i hi
      simpa [seen, B, hi] using congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [seen, B, i.property] using h i.val i.property
  simp_rw [he]
  rw [wordCond_selected_pattern F x y J u B hend ht]
  unfold bernoulliWordMass bernoulliBitMass
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i _
  simp [B, i.property]
theorem seen_avg (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (f : (J → Bool) → ℝ)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, wordCond F x a y * f (seen J u a)) =
      ∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b := by
  rw [← Finset.sum_fiberwise Finset.univ (seen J u)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← seen_fiber_mass F x y J u b hend ht, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : seen J u a = b <;> simp [h]
theorem endpoint_discrepancy_mul_event_le (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (w : J → ℝ) (M T : ℝ) (good : (Fin n → S) → Prop)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0)
    (hp : 0 < localCond F true u true) (hp1 : localCond F true u true ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M)
    (hμ : ∀ a, 0 ≤ wordCond F x a y)
    (hgood : ∀ a, good a → (∑ i, w i * realBit (seen J u a i)) ≤ T) :
    (∑ i, w i) * (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let f (b : J → Bool) : ℝ := if (∑ i, w i * realBit (b i)) ≤ T then 1 else 0
  have h₁ : (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      ∑ a : Fin n → S, wordCond F x a y * f (seen J u a) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : good a
    · rw [if_pos ha]
      unfold f
      rw [if_pos (hgood a ha), mul_one]
    · rw [if_neg ha]
      apply mul_nonneg (hμ a)
      by_cases hh : (∑ i, w i * realBit (seen J u a i)) ≤ T
      · unfold f; rw [if_pos hh]; norm_num
      · unfold f; rw [if_neg hh]
  rw [seen_avg F x y J u f hend ht] at h₁
  have hb : (∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b) =
      ∑ b : J → Bool, if (∑ i, w i * realBit (b i)) ≤ T then
        bernoulliWordMass (localCond F true u true) b else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    by_cases hh : (∑ i, w i * realBit (b i)) ≤ T <;> simp only [hh, ite_true, ite_false, mul_one, mul_zero]
  rw [hb] at h₁
  have hs : 0 ≤ ∑ i : J, w i := Finset.sum_nonneg fun i _ => (hw i).1
  exact (mul_le_mul_of_nonneg_left h₁ hs).trans
    (bernoulli_reverse_subsample _ M T hp hp1 hM hT w hw)
theorem avg_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (pE : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hE : ∀ e, 0 ≤ pE e) (hE₁ : (∑ e, pE e) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, pE e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let p := localCond F true u true
  let C := 2*T/p + 4*M/p
  have htotal (a b : Bool) : 0 < ∑ u, F a u b :=
    Finset.sum_pos (fun z _ => hF a z b) Finset.univ_nonempty
  have hp : 0 < p := div_pos (hF true u true) (htotal true true)
  have hp₁ : p ≤ 1 := by
    unfold p localCond
    apply (div_le_one (htotal true true)).2
    exact Finset.single_le_sum (fun a _ => (hF true a true).le) (Finset.mem_univ u)
  have hμ (e : A) (a : Fin n → S) : 0 ≤ wordCond F (x e) a (y e) := by
    rw [wordCond_eq_prod]
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (hF _ _ _).le (htotal _ _).le
  calc
    _ ≤ ∑ e, pE e * C := by
      apply Finset.sum_le_sum
      intro e _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hE e)
      exact endpoint_discrepancy_mul_event_le F (x e) (y e) (J e) u (w e) M T (good e)
        (hend e) (fun i => (htotal _ _).ne') hp hp₁ hM hT (hw e) (hμ e) (hgood e)
    _ = (∑ e, pE e) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ C := mul_le_of_le_one_left (by dsimp [C]; positivity) hE₁
theorem localTwo_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localTwo p ℓ x a y :=
  fun x a y => mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a y)
theorem localThree_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localThree p ℓ x a y :=
  fun x a y => mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a.1)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.1 a.2))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.2 y)
theorem avg_raw_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (base : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hb : ∀ e, 0 ≤ base e)
    (hE₁ : (∑ e, base e * ∑ a, wordRaw F (x e) a (y e)) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, base e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let d (e : A) := ∑ a, wordRaw F (x e) a (y e)
  have hd (e : A) : 0 < d e := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    unfold wordRaw
    exact Finset.prod_pos (fun i _ => hF _ _ _)
  have hde (e : A) : 0 ≤ base e * d e := mul_nonneg (hb e) (hd e).le
  have H := avg_endpoint_discrepancy_le F hF x y J u w (fun e => base e * d e)
    M T good hend hde hE₁ hM hT hw hgood
  have heq (e : A) :
      d e * (∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) =
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : good e a
    · rw [if_pos h, if_pos h, wordCond]
      change d e * (wordRaw F (x e) a (y e) / d e) = _
      field_simp [(hd e).ne']
    · simp only [h, ite_false, mul_zero]
  refine le_trans ?_ H
  apply Finset.sum_le_sum
  intro e _
  rw [← heq e]
  apply le_of_eq
  ring
theorem bernoulli_endpoint_total (p ℓ : ℝ) (n : ℕ) :
    (∑ e : (Fin n → Bool) × (Fin n → Bool),
      bernoulliWordMass p e.1 * tensorWordNoise (bitNoiseKernel p ℓ) e.1 e.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, biasedWord_kernel_total, mul_one]
  exact bernoulliWordMass_total p
end VoteBridge
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VotingConsistency
open VotingBessel
variable {A I L : Type*} [Fintype A] [Fintype I] [DecidableEq I]
theorem loss_le_of_few_bad (m loss : I → ℝ) (p M H K : ℝ)
    (hp : 0 < p) (hm : ∀ i, 0 ≤ m i) (hl : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hM : 0 ≤ M) (hH : ∑ i, m i * loss i ≤ H)
    (hbad : ((Finset.univ.filter fun i => m i < p).card : ℝ) ≤ K) :
    (∑ i, loss i) ≤ H / p + K * M := by
  classical
  let J := Finset.univ.filter (fun i => m i < p)
  have hj : ∑ i ∈ J, loss i ≤ K * M := calc
    _ ≤ ∑ _i ∈ J, M := Finset.sum_le_sum fun i _ => (hl i).2
    _ = (J.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad hM
  have hg : p * (∑ i ∈ Finset.univ \ J, loss i) ≤ H := calc
    _ = ∑ i ∈ Finset.univ \ J, p * loss i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.univ \ J, m i * loss i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : ¬ m i < p := by simpa [J] using (Finset.mem_sdiff.mp hi).2
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hi') (hl i).1
    _ ≤ ∑ i, m i * loss i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hm i) (hl i).1)
    _ ≤ _ := hH
  have hg' := (le_div_iff₀ hp).2 (by simpa only [mul_comm p] using hg)
  have hj' := Finset.sum_sdiff (f := loss) (J.subset_univ)
  linarith
omit [DecidableEq I] in
theorem weighted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hd : 0 < avg w (indicator E))
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (H : ℝ)
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, condMean w b E i * distSq (ref i) (vote i)) ≤ 4 * H := by
  let d := avg w (indicator E)
  let cost (v : I → L) (i : I) := avg w (fun a => indicator E a * bit b i a *
      distSq (v i) (label i a))
  have hlocal (i : I) : d * (condMean w b E i * distSq (ref i) (vote i)) ≤
      4 * cost ref i := by
    have hE (a : A) : 0 ≤ indicator E a * bit b i a :=
      mul_nonneg (by by_cases h : E a <;> simp [indicator, h])
        (by cases h : b i a <;> simp [bit, h])
    have hcmp := avg_mono w
      (fun a => indicator E a * bit b i a * distSq (ref i) (vote i))
      (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a))))
      hw (fun a => mul_le_mul_of_nonneg_left (htri _ _ _) (hE a))
    have hR : avg w (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a)))) =
        2 * (cost ref i + cost vote i) := by
      rw [← avg_add, ← avg_const_mul]
      apply avg_congr
      intro a
      ring
    rw [avg_mul_const, hR] at hcmp
    have heq : d * (condMean w b E i * distSq (ref i) (vote i)) =
        avg w (fun a => indicator E a * bit b i a) * distSq (ref i) (vote i) := by
      unfold condMean
      change d * ((_ / d) * _) = _
      field_simp [show d ≠ 0 from hd.ne']
    rw [heq]
    linarith [hopt i]
  apply le_of_mul_le_mul_left _ hd
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, 4 * cost ref i := Finset.sum_le_sum fun i _ => hlocal i
    _ = 4 * (∑ i, cost ref i) := (Finset.mul_sum ..).symm
    _ ≤ 4 * (d * H) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = d * (4 * H) := by ring
theorem vote_loss_of_conditional_consistency (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ i, 0 ≤ distSq (ref i) (vote i) ∧ distSq (ref i) (vote i) ≤ M)
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, distSq (ref i) (vote i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    apply avg_nonneg _ _ hw
    intro a
    apply mul_nonneg
    · by_cases h : E a <;> simp [indicator,h]
    · cases h : b i a <;> simp [bit,h]
  exact loss_le_of_few_bad (fun i => condMean w b E i)
    (fun i => distSq (ref i) (vote i)) (p₀ / 2) M (4 * H) _
    (by positivity) hcond hbounded hM
    (weighted_vote_loss w b E label ref vote distSq hw hd htri hopt H hH)
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)
end VotingConsistency
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel
variable {A I L : Type*} [Fintype A] [Nonempty A]
noncomputable def localCost (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (i : I) (a : A) : ℝ :=
  avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x))
theorem exists_vote_source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) :
    ∃ a, ∀ x, localCost w b E F d i a ≤ localCost w b E F d i x := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (localCost w b E F d i)
    Finset.univ_nonempty
  exact ⟨a,fun x => ha x (Finset.mem_univ _)⟩
noncomputable def source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : A :=
  Classical.choose (exists_vote_source w b E F d i)
noncomputable def vote (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : L :=
  F i (source w b E F d i)
theorem vote_optimal (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) (a : A) :
    avg w (fun x => indicator E x * bit b i x * d (vote w b E F d i) (F i x)) ≤
      avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x)) :=
  Classical.choose_spec (exists_vote_source w b E F d i) a
end FiniteVote
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel VotingConsistency
variable {A I L : Type*} [Fintype A] [Nonempty A] [Fintype I]
omit [Fintype I] in
theorem restricted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (a : A) (S : Finset I) (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (htri : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ avg w (indicator E) * H) :
    (∑ i ∈ S, d (F i a) (vote w b E F d i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  let J := ↥S
  let b' (i : J) := b i
  let F' (i : J) := F i
  let ref (i : J) := F i a
  let v (i : J) := vote w b E F d i
  let p' (i : J) := p i
  have hHT : (∑ i : J, avg w (fun x => indicator E x * bit b' i x * d (ref i) (F' i x)))
      ≤ avg w (indicator E) * H := by
    apply le_trans _ hH
    rw [← avg_sum]
    apply le_of_eq
    apply avg_congr
    intro x
    rw [Finset.mul_sum]
    simp only [mul_assoc,b',ref,F']
    exact Finset.sum_coe_sort S (fun i => indicator E x * (bit b i x * d (F i a) (F i x)))
  have hh := vote_loss_of_conditional_consistency w b' E F' ref v d p' p₀ M H
    hw hw₁ hd (fun i => hp i) hp₀ (fun i => hlow i) (fun i => hmean i)
    (fun i j hij => hind i j (fun h => hij (Subtype.ext h))) hM
    (fun i => hbounded _ _) htri (fun i => vote_optimal w b E F d i a) hHT
  change (∑ i : J, d (F i a) (vote w b E F d i)) ≤ _ at hh
  rwa [Finset.sum_coe_sort S (fun i => d (F i a) (vote w b E F d i))] at hh
omit [Nonempty A] in
theorem total_loss_from_conditional_observation (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (loss p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hloss : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hH : avg w (fun x => indicator E x * ∑ i, bit b i x * loss i)
      ≤ avg w (indicator E) * H) :
    (∑ i, loss i) ≤ H / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    exact avg_nonneg w _ hw (fun x => mul_nonneg
      (by by_cases he : E x <;> simp [indicator,he])
      (by cases hb : b i x <;> simp [bit,hb]))
  have H' : (∑ i, condMean w b E i * loss i) ≤ H := by
    apply le_of_mul_le_mul_left _ hd
    rw [Finset.mul_sum]
    have hE : (∑ i, avg w (indicator E) * (condMean w b E i * loss i)) =
        avg w (fun x => indicator E x * ∑ i, bit b i x * loss i) := by
      simp only [Finset.mul_sum]
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold condMean
      have e : avg w (fun x => indicator E x * (bit b i x * loss i)) =
          avg w (fun x => indicator E x * bit b i x) * loss i := by
        rw [← avg_mul_const]
        apply avg_congr
        intro x
        ring
      rw [e]
      field_simp [hd.ne']
    exact hE.trans_le hH
  exact loss_le_of_few_bad (fun i => condMean w b E i) loss _ M H _
    (by positivity) hcond hloss hM H'
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)
end FiniteVote
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VoteGoodEdges
open Classical
variable {X : Type*} [Fintype X]
noncomputable def edgeMass (μ : X → ℝ) (K : X → X → ℝ) (a : X × X) : ℝ :=
  μ a.1 * K a.1 a.2
noncomputable def degree (K : X → X → ℝ) (E : X → X → Prop) (a : X) : ℝ :=
  ∑ b, if E a b then K a b else 0
theorem edgeMass_left_marginal (μ : X → ℝ) (K : X → X → ℝ)
    (hnorm : ∀ a, ∑ b, K a b = 1) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => T q.1) = ∑ a, if T a then μ a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a <;> simp [h, edgeMass, ← Finset.mul_sum, hnorm]
theorem edgeMass_symm (μ : X → ℝ) (K : X → X → ℝ)
    (hrev : ∀ a b, μ a * K a b = μ b * K b a) (T : X × X → Prop) :
    finitePairEventMass (edgeMass μ K) T =
      finitePairEventMass (edgeMass μ K) (fun q => T q.swap) := by
  unfold finitePairEventMass
  refine Fintype.sum_equiv (Equiv.prodComm X X) _ _ ?_
  rintro ⟨a,b⟩
  change (if T (a,b) then μ a * K a b else 0) =
    (if T (a,b) then μ b * K b a else 0)
  rw [hrev a b]
theorem edgeMass_cons_left_degree (μ : X → ℝ) (K : X → X → ℝ)
    (E : X → X → Prop) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ T q.1) =
      ∑ a, if T a then μ a * degree K E a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a
  · simp only [h,and_true,ite_true,degree, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : E a b <;> simp [hab,edgeMass]
  · simp [h]
theorem edgeMass_drop (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (_hμ : ∀ a, 0 ≤ μ a) (_hK : ∀ a b, 0 ≤ K a b) :
    finitePairEventMass (edgeMass μ K) Q ≤
      finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ B q) +
        finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ ¬ B q) := by
  unfold finitePairEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q <;> by_cases hb : B q <;> simp [hq,hb]
theorem edgeMass_mono (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ a b, 0 ≤ K a b)
    (h : ∀ q, Q q → B q) :
    finitePairEventMass (edgeMass μ K) Q ≤ finitePairEventMass (edgeMass μ K) B := by
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q
  · simp [hq,h q hq]
  · by_cases hb : B q <;> simp [hq,hb,edgeMass,mul_nonneg (hμ _) (hK _ _)]
theorem finite_markov_bound {Y : Type*} [Fintype Y] (w f : Y → ℝ)
    (t B : ℝ) (hw : ∀ y, 0 ≤ w y) (hf : ∀ y, 0 ≤ f y)
    (ht : 0 < t) (hB : ∑ y, w y * f y ≤ B) :
    (∑ y, if t < f y then w y else 0) ≤ B / t := by
  apply (le_div_iff₀ ht).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans hB
  intro y _
  by_cases h : t < f y
  · simpa [h] using mul_le_mul_of_nonneg_left h.le (hw y)
  · simpa [h] using mul_nonneg (hw y) (hf y)
theorem drop_low_degree_left (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (a : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (ha : 0 ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) ≤ a := by
  rw [edgeMass_cons_left_degree μ K E (fun x => degree K E x < a)]
  calc
    _ ≤ ∑ x, μ x * a := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hd : degree K E x < a
      · simp only [hd,ite_true]
        exact mul_le_mul_of_nonneg_left hd.le (hμ x)
      · simp [hd,mul_nonneg (hμ x) ha]
    _ = _ := by rw [← Finset.sum_mul,hμ1,one_mul]
theorem restrict_both_loss (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (G : X → Prop) (a : ℝ)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hsymm : ∀ x y, E x y ↔ E y x)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hbad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2) ≤
      finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2) + 2*a := by
  have hbad' : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.2) ≤ a := by
    rw [edgeMass_symm μ K hrev]
    convert hbad using 2
    funext q
    exact propext (and_congr (hsymm q.2 q.1) Iff.rfl)
  have h1 := edgeMass_drop μ K (fun q => E q.1 q.2) (fun q => G q.1) hμ hK
  have h2 := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1) (fun q => G q.2) hμ hK
  have h3 := edgeMass_mono μ K (fun q => (E q.1 q.2 ∧ G q.1) ∧ ¬ G q.2)
    (fun q => E q.1 q.2 ∧ ¬ G q.2) hμ hK (fun _ h => ⟨h.1.1,h.2⟩)
  simp only [and_assoc] at h2 h3
  linarith
theorem select_good_edges (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (U : X → ℝ) (V : X × X → ℝ) (ε B₂ B₃ : ℝ)
    (hε : 0 < ε) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hnorm : ∀ x, ∑ y, K x y = 1)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hE : ∀ x y, E x y ↔ E y x)
    (hU : ∀ x, 0 ≤ U x) (hV : ∀ q, 0 ≤ V q)
    (hUav : ∑ x, μ x * U x ≤ B₂)
    (hVav : ∑ q, edgeMass μ K q * V q ≤ B₃)
    (hcons : ε ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2)) :
    let a := ε / 8
    let T₂ := (B₂ + 1) / a
    let T₃ := (B₃ + 1) / a
    let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
    (3 * ε) / 8 ≤ finitePairEventMass (edgeMass μ K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let a := ε / 8
  let T₂ := (B₂ + 1) / a
  let T₃ := (B₃ + 1) / a
  let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
  have ha : 0 < a := by positivity
  have ht₂ : 0 < T₂ := div_pos (by linarith) ha
  have ht₃ : 0 < T₃ := div_pos (by linarith) ha
  have hcalc (B : ℝ) (hB : 0 ≤ B) : B / ((B+1)/a) ≤ a := by
    apply (div_le_iff₀ (div_pos (by linarith) ha)).2
    calc
      B ≤ B + 1 := by linarith
      _ = a * ((B+1)/a) := by field_simp
  have hu := (finite_markov_bound μ U T₂ B₂ hμ hU ht₂ hUav).trans (hcalc B₂ hB₂)
  have hv := (finite_markov_bound (edgeMass μ K) V T₃ B₃
    (fun q => mul_nonneg (hμ q.1) (hK q.1 q.2)) hV ht₃ hVav).trans (hcalc B₃ hB₃)
  have hdrop := drop_low_degree_left μ K E a hμ hμ1 ha.le
  have bad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ 2*a := by
    calc
      _ ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) +
          finitePairEventMass (edgeMass μ K) (fun q => T₂ < U q.1) := by
        unfold finitePairEventMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro q _
        have hnon : 0 ≤ edgeMass μ K q := mul_nonneg (hμ q.1) (hK q.1 q.2)
        by_cases he : E q.1 q.2 <;> by_cases hd : degree K E q.1 < a <;>
          by_cases hu' : T₂ < U q.1 <;>
          simp [G, he, hd, hu', not_le.mpr, le_of_not_gt, hnon]
      _ ≤ a + a := add_le_add hdrop (by
        rw [edgeMass_left_marginal μ K hnorm (fun x => T₂ < U x)]
        exact hu)
      _ = _ := by ring
  have H := restrict_both_loss μ K E G (2*a) hrev hE hμ hK bad
  have D := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2)
    (fun q => V q ≤ T₃) hμ hK
  have D' := edgeMass_mono μ K
    (fun q => (E q.1 q.2 ∧ G q.1 ∧ G q.2) ∧ ¬ V q ≤ T₃)
    (fun q => T₃ < V q) hμ hK (fun _ h => lt_of_not_ge h.2)
  have Hva : finitePairEventMass (edgeMass μ K) (fun q => T₃ < V q) ≤ a := hv
  simp only [and_assoc] at D D'
  change (3*ε)/8 ≤ finitePairEventMass (edgeMass μ K)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃)
  dsimp only [a] at H Hva
  linarith
end VoteGoodEdges
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VoteMismatchGeometry
open Classical
variable {X I L : Type*} [Fintype I]
noncomputable def observedLoss (b : I → X → Bool) (d : L → L → ℝ)
    (f g : I → L) (a c : X) : ℝ :=
  ∑ i, if b i a = true ∧ b i c = true then d (f i) (g i) else 0
noncomputable def mismatch (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (a c : X) : ℝ :=
  observedLoss b d (fun i => F i a) (fun i => F i c) a c
theorem mismatch_nonneg (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, 0 ≤ d x y) (a c : X) : 0 ≤ mismatch b F d a c := by
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [hd]
theorem mismatch_symm (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, d x y = d y x) (a c : X) :
    mismatch b F d a c = mismatch b F d c a := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [and_comm (a := b i a = true),hd (F i a) (F i c)]
theorem observedLoss_two_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true
      then d (F i a) (F i e) else 0) ≤
      2 * (mismatch b F d a c + mismatch b F d c e) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> simp [ha,hc,he,h0]
  simpa only [hs (F i e) (F i c)] using ht (F i a) (F i c) (F i e)
theorem observedLoss_three_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e s : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true ∧ b i s = true
      then d (F i a) (F i s) else 0) ≤
      4 * (mismatch b F d a c + mismatch b F d c e + mismatch b F d e s) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> by_cases hss : b i s = true <;>
    simp [ha,hc,he,hss,h0,add_nonneg]
  have h1 := ht (F i a) (F i c) (F i s)
  have h2 := ht (F i s) (F i e) (F i c)
  rw [hs (F i s) (F i e)] at h2
  linarith [h0 (F i a) (F i c)]
end VoteMismatchGeometry
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical VoteMismatchGeometry
abbrev Word (n : ℕ) := Fin n → Bool
def endpointMask {n : ℕ} (x y : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true ∧ y i = true
theorem mem_endpointMask {n : ℕ} (x y : Word n) (i : Fin n) :
    i ∈ endpointMask x y ↔ x i = true ∧ y i = true := by simp [endpointMask]
variable {n : ℕ} {L : Type*}
noncomputable def endpointWeight (F : Fin n → Word n → L)
    (d : L → L → ℝ) (x y : Word n) (i : endpointMask x y) : ℝ :=
  d (F i.val x) (F i.val y)
theorem full_endpointWeight_eq (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n) :
    (∑ i : endpointMask x y, endpointWeight F d x y i) =
      mismatch (fun i (a : Word n) => a i) F d x y := by
  unfold endpointWeight mismatch observedLoss
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y)),
    endpointMask, Finset.sum_filter]
theorem observed_endpointWeight_eq {S : Type*} [DecidableEq S]
    (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n)
    (a : Fin n → S) (u : S) :
    (∑ i : endpointMask x y, endpointWeight F d x y i * realBit (seen (endpointMask x y) u a i)) =
      ∑ i : Fin n, if x i = true ∧ a i = u ∧ y i = true then d (F i x) (F i y) else 0 := by
  unfold endpointWeight seen realBit
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y) *
    (if decide (a i = u) = true then 1 else 0)), endpointMask, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = true <;> by_cases hy : y i = true <;> by_cases ha : a i = u <;>
    simp [hx, hy, ha]
noncomputable def twoVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (a : Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E a x ∧ E a y then K a x * K a y * D x y else 0
noncomputable def threeVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (q : Word n × Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then
    K q.1 x * K q.2 y * D x y else 0
theorem twoVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y) (a : Word n) :
    0 ≤ twoVoteLoss K E D a := by
  unfold twoVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl
theorem threeVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y)
    (q : Word n × Word n) : 0 ≤ threeVoteLoss K E D q := by
  unfold threeVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl
theorem twoVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localTwo p ℓ) true true true
    (∑ a : Word n, bernoulliWordMass p a * twoVoteLoss K E D a) ≤
      2*(4*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (a : Word n) := E a e.1 ∧ E a e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localTwo p ℓ) (localTwo_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    true (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (4*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_two_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^2) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e a h => by
      rw [observed_endpointWeight_eq]
      have H₁ := observedLoss_two_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hy : D a e.2 ≤ T := hE a e.2 h.2
      exact H₁.trans (show 2 * (D e.1 a + D a e.2) ≤ 4*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_two] at H
  rw [Fintype.sum_prod_type] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold twoVoteLoss
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ x : Word n, ∑ a : Word n, ∑ y : Word n,
      P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      change P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) =
        P x * D x y * (if E a x ∧ E a y then K x a * K a y else 0)
      by_cases h : E a x ∧ E a y
      · rw [if_pos h, if_pos h]
        have hbal : P a * K a x = P x * K x a := biasedWord_detailed_balance p ℓ a x
        calc
          _ = (P a * K a x) * (K a y * D x y) := by ring
          _ = _ := by rw [hbal]; ring
      · simp [h]
theorem threeVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localThree p ℓ) true (true,true) true
    (∑ q : Word n × Word n, VoteGoodEdges.edgeMass (bernoulliWordMass p) K q *
      threeVoteLoss K E D q) ≤ 2*(12*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (z : Fin n → Bool × Bool) :=
    let a := fun i => (z i).1
    let c := fun i => (z i).2
    E a e.1 ∧ E a c ∧ E c e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localThree p ℓ) (localThree_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    (true,true) (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (12*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_three_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^3) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e z h => by
      rw [observed_endpointWeight_eq]
      let a : Word n := fun i => (z i).1
      let c : Word n := fun i => (z i).2
      have H₁ := observedLoss_three_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a c e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hc : D a c ≤ T := hE a c h.2.1
      have hy : D c e.2 ≤ T := hE c e.2 h.2.2
      have heq : (∑ i : Fin n, if e.1 i = true ∧ z i = (true,true) ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0) =
        ∑ i : Fin n, if e.1 i = true ∧ a i = true ∧ c i = true ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a,c,Prod.ext_iff,and_assoc]
      rw [heq]
      exact H₁.trans (show 4 * (D e.1 a + D a c + D c e.2) ≤ 12*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_three] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold threeVoteLoss
  simp_rw [Finset.mul_sum]
  have hPair :
      (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) =
      ∑ q : Word n × Word n, ∑ e : Word n × Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.sum_prod_type]
  change (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
    (P q.1 * K q.1 q.2) *
    (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) = _
  rw [hPair, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let zip := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  refine Fintype.sum_equiv zip _ _ ?_
  intro q
  change (P q.1 * K q.1 q.2) *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) =
    P e.1 * D e.1 e.2 *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K e.1 q.1 * K q.1 q.2 * K q.2 e.2 else 0)
  by_cases h : E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2
  · rw [if_pos h, if_pos h]
    have hbal : P q.1 * K q.1 e.1 = P e.1 * K e.1 q.1 :=
      biasedWord_detailed_balance p ℓ q.1 e.1
    calc
      _ = (P q.1 * K q.1 e.1) * (K q.1 q.2 * K q.2 e.2 * D e.1 e.2) := by ring
      _ = _ := by rw [hbal]; ring
  · simp [h]
theorem biased_vote_select_good_edges (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T)
    (hSym : ∀ a x, E a x ↔ E x a)
    (hcons : ε ≤ finitePairEventMass
      (VoteGoodEdges.edgeMass (bernoulliWordMass p) (tensorWordNoise (bitNoiseKernel p ℓ)))
      (fun q => E q.1 q.2)) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let U := twoVoteLoss K E D
    let V := threeVoteLoss K E D
    let γ₂ := localCond (localTwo p ℓ) true true true
    let γ₃ := localCond (localThree p ℓ) true (true,true) true
    let B₂ := 2*(4*T)/γ₂ + 4*M/γ₂
    let B₃ := 2*(12*T)/γ₃ + 4*M/γ₃
    let a := ε / 8
    let T₂ := (B₂+1)/a
    let T₃ := (B₃+1)/a
    let G := fun x => a ≤ VoteGoodEdges.degree K E x ∧ U x ≤ T₂
    (3*ε)/8 ≤ finitePairEventMass (VoteGoodEdges.edgeMass (bernoulliWordMass p) K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have hK (a x : Word n) : 0 ≤ K a x := by
    apply Finset.prod_nonneg
    intro i _
    exact (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _).le
  have hD (a x : Word n) : 0 ≤ D a x := mismatch_nonneg _ _ _ h0 a x
  have h₂ := localTwo_on_pos p ℓ hp hp1 hℓ hℓ1
  have h₃ := localThree_on_pos p ℓ hp hp1 hℓ hℓ1
  exact VoteGoodEdges.select_good_edges P K E (twoVoteLoss K E D) (threeVoteLoss K E D) ε _ _
    hε (by positivity) (by positivity) hP (bernoulliWordMass_total p) hK
    (biasedWord_kernel_total p ℓ) (biasedWord_detailed_balance p ℓ) hSym
    (twoVoteLoss_nonneg K E D hK hD) (threeVoteLoss_nonneg K E D hK hD)
    (twoVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    (threeVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    hcons
end VoteBridge
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace VertexVoteError
open Classical VotingBessel FiniteVote VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Nonempty X] [Fintype I]
noncomputable def maskedVoteError (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :=
  observedLoss b d (fun i => F i a) (vote w b E F d) a a
omit [Fintype X] [Nonempty X] in
theorem reveal_match (b : I → X → Bool) (F : I → X → L) (d : L → L → ℝ) (a c : X) :
    (∑ i ∈ Finset.univ.filter (fun i => b i a = true), bit b i c * d (F i a) (F i c)) =
      mismatch b F d a c := by
  unfold mismatch observedLoss
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i a <;> cases hc : b i c <;> simp [bit,hc]
theorem maskedVoteError_eq (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :
    maskedVoteError w b E F d a =
      ∑ i ∈ Finset.univ.filter (fun i => b i a = true), d (F i a) (vote w b E F d i) := by
  unfold maskedVoteError observedLoss
  simp only [and_self,Finset.sum_filter]
theorem vote_error_le_scaled
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p : I → ℝ) (p₀ M : ℝ) (a : X) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E)) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hm : ∀ i, avg w (bit b i) = p i)
    (hi : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let deg := avg w (indicator E)
    let C := avg w (fun x => indicator E x * mismatch b F d a x)
    maskedVoteError w b E F d a ≤ (8*C + 4*M) / (p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let C := avg w (fun x => indicator E x * mismatch b F d a x)
  let S := Finset.univ.filter (fun i => b i a = true)
  have hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ deg * (C / deg) := by
    simp only [S,reveal_match]
    change C ≤ deg * (C / deg)
    field_simp [show deg ≠ 0 from hd.ne']
    rfl
  rw [maskedVoteError_eq]
  apply (restricted_vote_loss w b E F d a S p p₀ M (C/deg)
    hw hw₁ hd hp hp₀ hlow hm hi hM hb ht hH).trans
  change (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M ≤
    (8*C + 4*M) / (p₀*deg)
  have hpd : 0 < p₀ * deg := mul_pos hp₀ hd
  have hident : (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M =
      (8*C + 4*M)/(p₀*deg) - 4*M/p₀ := by
    field_simp [hp₀.ne', show deg ≠ 0 from hd.ne']
    ring
  rw [hident]
  exact sub_le_self _ (by positivity)
theorem average_vote_error_le
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p₀ M : ℝ) (hw : ∀ x, 0 ≤ w x) (_hd : 0 < avg w (indicator E))
    (_hp₀ : 0 < p₀)
    (hpoint : ∀ a, maskedVoteError w b E F d a ≤
      (8 * avg w (fun x => indicator E x * mismatch b F d a x) + 4*M) /
        (p₀ * avg w (indicator E))) :
    let deg := avg w (indicator E)
    let U := avg w (fun a => indicator E a * avg w (fun x => indicator E x * mismatch b F d a x))
    avg w (fun a => indicator E a * maskedVoteError w b E F d a) ≤
      (8*U+4*M*deg)/(p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let den := p₀*deg
  let f (a : X) := avg w (fun x => indicator E x * mismatch b F d a x)
  refine (avg_mono w _ _ hw (fun a => mul_le_mul_of_nonneg_left (hpoint a) ?_)).trans_eq ?_
  · by_cases ha : E a <;> simp [indicator,ha]
  · change avg w (fun a => indicator E a * ((8*f a+4*M)/den)) =
      (8 * avg w (fun a => indicator E a * f a) + 4*M*deg) / den
    calc
      _ = avg w (fun a => (8*(indicator E a*f a)+4*M*indicator E a)*den⁻¹) := by
        apply avg_congr
        intro a
        rw [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [avg_mul_const,avg_add,avg_const_mul,avg_const_mul]
        rfl
end VertexVoteError
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace EdgeVoteError
open Classical VotingBessel VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Fintype I]
noncomputable def twoWeights (w v : X → ℝ) (q : X × X) : ℝ :=
  w q.1 * v q.2
noncomputable def selfError (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g : I → L) (a : X) : ℝ :=
  observedLoss b d (fun i => F i a) g a a
omit [Fintype X] in
theorem observed_vote_difference_le (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L) (a c : X)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    observedLoss b d g h a c ≤
      4 * (selfError b F d g a + mismatch b F d a c + selfError b F d h c) := by
  simp only [selfError,mismatch,observedLoss,and_self,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;> simp [ha,hc,h0]
  have h1 := ht (g i) (F i a) (h i)
  have h2 := ht (h i) (F i c) (F i a)
  rw [hs (g i) (F i a)] at h1
  rw [hs (h i) (F i c)] at h2
  linarith [h0 (F i a) (g i)]
theorem product_indicator_avg (w v : X → ℝ) (P Q : X → Prop) (f g : X → ℝ) :
    avg (twoWeights w v)
      (fun x => indicator (fun q : X × X => P q.1 ∧ Q q.2) x * (f x.1*g x.2)) =
      avg w (fun x => indicator P x * f x) * avg v (fun x => indicator Q x * g x) := by
  simp only [avg,Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  by_cases ha : P a <;> by_cases hc : Q c <;> simp [indicator,twoWeights,ha,hc]
  ring
theorem product_condition_mass (w v : X → ℝ) (P Q : X → Prop) :
    avg (twoWeights w v) (indicator (fun q : X × X => P q.1 ∧ Q q.2)) =
      avg w (indicator P) * avg v (indicator Q) := by
  simpa using product_indicator_avg w v P Q (fun _ => 1) (fun _ => 1)
theorem average_observed_vote_difference_le
    (w v : X → ℝ) (P Q : X → Prop) (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let W := twoWeights w v
    let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
    let U := avg w (fun a => indicator P a * selfError b F d g a)
    let U' := avg v (fun a => indicator Q a * selfError b F d h a)
    let V := avg W (fun q => indicator E q * mismatch b F d q.1 q.2)
    avg W (fun q => indicator E q * observedLoss b d g h q.1 q.2) ≤
      4*(U * avg v (indicator Q) + V + avg w (indicator P) * U') := by
  dsimp only
  let W := twoWeights w v
  let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
  let u := selfError b F d g
  let z := selfError b F d h
  have H := avg_mono W
    (fun q => indicator E q * observedLoss b d g h q.1 q.2)
    (fun q => indicator E q * (4*(u q.1 + mismatch b F d q.1 q.2 + z q.2)))
    (fun q => mul_nonneg (hw _) (hv _))
    (fun q => mul_le_mul_of_nonneg_left (observed_vote_difference_le b F d g h _ _ h0 hs ht)
      (by by_cases hq : E q <;> simp [indicator,hq]))
  refine H.trans_eq ?_
  have hleft : avg W (fun q => indicator E q * u q.1) =
      avg w (fun a => indicator P a * u a) * avg v (indicator Q) := by
    simpa [W,E] using product_indicator_avg w v P Q u (fun _ => 1)
  have hright : avg W (fun q => indicator E q * z q.2) =
      avg w (indicator P) * avg v (fun a => indicator Q a * z a) := by
    simpa [W,E] using product_indicator_avg w v P Q (fun _ => 1) z
  calc
    _ = 4 * avg W (fun q => (indicator E q * u q.1 +
        indicator E q * mismatch b F d q.1 q.2) + indicator E q * z q.2) := by
      rw [← avg_const_mul]
      apply avg_congr
      intro q
      ring
    _ = _ := by
      rw [avg_add,avg_add,hleft,hright]
omit [Fintype X] in
theorem intersection_reveal_match (b : I → X → Bool) (d : L → L → ℝ)
    (g h : I → L) (q : X × X) :
    (∑ i, bit (fun j (q : X × X) => b j q.1 && b j q.2) i q * d (g i) (h i)) =
      observedLoss b d g h q.1 q.2 := by
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i q.1 <;> cases hc : b i q.2 <;> simp [bit,ha,hc]
end EdgeVoteError
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteMoments
open VotingBessel ProductVoteMoments
noncomputable def noisyMaskMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool) : ℝ :=
  wordMass (fun i => bitNoiseKernel p ell (a i)) x
noncomputable def noisyBitMean {I : Type*}
    (p ell : ℝ) (a : I → Bool) (i : I) : ℝ := bitNoiseKernel p ell (a i) true
def noisyIntersection {I : Type*} (i : I) (x : (I → Bool) × (I → Bool)) : Bool :=
  x.1 i && x.2 i
noncomputable def noisyIntersectionMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool)) : ℝ :=
  noisyMaskMass p ell a x.1 * noisyMaskMass p ell a' x.2
theorem noisyBitMean_mem {I : Type*} (p ell : ℝ) (a : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < (1-ell)*p ∧ (1-ell)*p ≤ noisyBitMean p ell a i ∧
    noisyBitMean p ell a i ≤ 1-(1-ell)*(1-p) ∧ 1-(1-ell)*(1-p) < 1 := by
  have h := mul_pos (sub_pos.mpr he1) (sub_pos.mpr hp1)
  refine ⟨mul_pos (sub_pos.mpr he1) hp,?_,?_,by linarith⟩
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> linarith
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> nlinarith
theorem noisyMaskMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyMaskMass p ell a x :=
  wordMass_nonneg _ (fun i b => (biasedBit_kernel_pos p ell hp hp1 he he1 (a i) b).le) x
theorem noisyMaskMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) :
    ∑ x, noisyMaskMass p ell a x = 1 :=
  wordMass_total _ (fun i => biasedBit_kernel_total p ell (a i))
theorem noisyMask_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i : I) :
    avg (noisyMaskMass p ell a) (bit (fun i (x : I → Bool) => x i) i) = noisyBitMean p ell a i := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (bit (bits (fun _ b => b)) i) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i
theorem noisyMask_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyMaskMass p ell a) (fun x =>
      bit (fun i (x : I → Bool) => x i) i x * bit (fun i (x : I → Bool) => x i) j x) =
      noisyBitMean p ell a i * noisyBitMean p ell a j := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (fun x =>
    bit (bits (fun _ b => b)) i x * bit (bits (fun _ b => b)) j x) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_pair_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i j hij
theorem noisyIntersectionMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyIntersectionMass p ell a a' x :=
  mul_nonneg (noisyMaskMass_nonneg p ell a _ hp hp1 he he1)
    (noisyMaskMass_nonneg p ell a' _ hp hp1 he he1)
theorem noisyIntersectionMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) :
    ∑ x, noisyIntersectionMass p ell a a' x = 1 := by
  simp [noisyIntersectionMass,Fintype.sum_prod_type,← Finset.mul_sum,noisyMaskMass_total]
private def pairEquiv (I : Type*) :
    ((I → Bool) × (I → Bool)) ≃ (I → Bool × Bool) where
  toFun x i := (x.1 i,x.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _
private noncomputable def localPair {I : Type*} (p ell : ℝ) (a a' : I → Bool)
    (i : I) (x : Bool × Bool) : ℝ :=
  bitNoiseKernel p ell (a i) x.1 * bitNoiseKernel p ell (a' i) x.2
private theorem localPair_total {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    ∑ x, localPair p ell a a' i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [localPair,← Finset.mul_sum,biasedBit_kernel_total,mul_one]
private theorem localPair_bit_mean {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    (∑ x : Bool × Bool, localPair p ell a a' i x * (if x.1 && x.2 then 1 else 0)) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [Fintype.sum_prod_type]
  simp [localPair,noisyBitMean]
private theorem intersection_avg_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (F : (I → Bool × Bool) → ℝ) :
    avg (noisyIntersectionMass p ell a a') (fun x => F (pairEquiv I x)) =
      avg (wordMass (localPair p ell a a')) F := by
  unfold avg
  apply Fintype.sum_equiv (pairEquiv I)
  intro x
  change noisyIntersectionMass p ell a a' x * F (pairEquiv I x) =
    (∏ i, bitNoiseKernel p ell (a i) (x.1 i) * bitNoiseKernel p ell (a' i) (x.2 i)) * F (pairEquiv I x)
  rw [Finset.prod_mul_distrib]
  rfl
theorem noisyIntersection_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i : I) :
    avg (noisyIntersectionMass p ell a a') (bit noisyIntersection i) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [show bit noisyIntersection i = fun x => bit (bits (fun _ (b : Bool × Bool) => b.1 && b.2)) i
      (pairEquiv I x) from rfl,
    intersection_avg_reindex,bit_mean _ _ (localPair_total p ell a a') i,localPair_bit_mean]
theorem noisyIntersection_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyIntersectionMass p ell a a') (fun x => bit noisyIntersection i x * bit noisyIntersection j x) =
      (noisyBitMean p ell a i * noisyBitMean p ell a' i) *
      (noisyBitMean p ell a j * noisyBitMean p ell a' j) := by
  let b ( _ : I) (b : Bool × Bool) := b.1 && b.2
  change avg (noisyIntersectionMass p ell a a') (fun x =>
    (fun z => bit (bits b) i z * bit (bits b) j z) (pairEquiv I x)) = _
  rw [intersection_avg_reindex p ell a a' (fun z => bit (bits b) i z * bit (bits b) j z),
    bit_pair_mean _ _ (localPair_total p ell a a') i j hij]
  simp only [b,localPair_bit_mean]
theorem noisyIntersectionMean_mem {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < ((1-ell)*p)^2 ∧ ((1-ell)*p)^2 ≤ noisyBitMean p ell a i * noisyBitMean p ell a' i ∧
    noisyBitMean p ell a i * noisyBitMean p ell a' i < 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := noisyBitMean_mem p ell a i hp hp1 he he1
  obtain ⟨_,h1',h2',h3'⟩ := noisyBitMean_mem p ell a' i hp hp1 he he1
  refine ⟨sq_pos_of_pos h0,?_,?_⟩
  · rw [pow_two]
    exact mul_le_mul h1 h1' h0.le (h0.le.trans h1)
  · exact (mul_le_of_le_one_right (h0.le.trans h1) ((h2'.trans_lt h3').le)).trans_lt (h2.trans_lt h3)
end NoisyVoteMoments
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]
noncomputable def noisyVote (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : I → Bool) : I → L :=
  vote (noisyMaskMass p ℓ a) (fun i x => x i) (E a) F d
theorem concrete_vote_error (p ℓ M : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hd : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let w := noisyMaskMass p ℓ a
    let k := (1-ℓ)*p
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) c ≤
      (8 * avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d c x) + 4*M) /
        (k * avg w (indicator (E a))) := by
  dsimp only
  have hn i := noisyBitMean_mem p ℓ a i hp hp1 he he1
  exact vote_error_le_scaled _ _ _ _ _ (noisyBitMean p ℓ a) _ M c
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) (noisyMaskMass_total p ℓ a) hd
    (fun i => ⟨(hn i).1.trans_le (hn i).2.1, (hn i).2.2.1.trans_lt (hn i).2.2.2⟩)
    (mul_pos (sub_pos.mpr he1) hp) (fun i => (hn i).2.1)
    (noisyMask_bit_mean p ℓ a) (noisyMask_bit_pair_mean p ℓ a) hM hb ht
theorem noisy_vote_difference_le (p ℓ M H : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hda : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hdc : 0 < avg (noisyMaskMass p ℓ c) (indicator (E c)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hObs : let W := noisyIntersectionMass p ℓ a c
      let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
      avg W (fun q => indicator G q * observedLoss (fun i x => x i) d
        (noisyVote p ℓ F d E a) (noisyVote p ℓ F d E c) q.1 q.2) ≤ avg W (indicator G) * H) :
    let k := ((1-ℓ)*p)^2
    let deg := avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c))
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k/2) + (4 * (1/deg-1) / k)*M := by
  dsimp only
  let W := noisyIntersectionMass p ℓ a c
  let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
  let b (i : I) (q : (I → Bool) × (I → Bool)) := q.1 i && q.2 i
  let loss (i : I) := d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)
  let k := ((1-ℓ)*p)^2
  have hk : 0 < k := sq_pos_of_pos (mul_pos (sub_pos.mpr he1) hp)
  have hm : avg W (indicator G) =
      avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c)) :=
    product_condition_mass _ _ _ _
  have hd : 0 < avg W (indicator G) := hm ▸ mul_pos hda hdc
  have hobs' : avg W (fun q => indicator G q * ∑ i, bit b i q * loss i) ≤
      avg W (indicator G) * H := by
    apply le_trans _ hObs
    apply le_of_eq
    apply avg_congr
    intro q
    rw [show (∑ i, bit b i q * loss i) = _ from
      intersection_reveal_match (fun i x => x i) d _ _ q]
  have hni i := noisyIntersectionMean_mem p ℓ a c i hp hp1 he he1
  have hi : @indicator _ G (fun x => Classical.propDecidable (G x)) = indicator G := by
    funext q
    by_cases h : G q <;> simp [indicator,h]
  have hd' : 0 < avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) := by rwa [hi]
  have hobs'' : avg W (fun q => @indicator _ G (fun x => Classical.propDecidable (G x)) q *
      ∑ i, bit b i q * loss i) ≤ avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) * H := by
    rwa [hi]
  have H' := total_loss_from_conditional_observation W b G loss
    (fun i => noisyBitMean p ℓ a i * noisyBitMean p ℓ c i) k M H
    (fun q => noisyIntersectionMass_nonneg p ℓ a c q hp hp1 he he1)
    (noisyIntersectionMass_total p ℓ a c) hd'
    (fun i => ⟨hk.trans_le (hni i).2.1, (hni i).2.2⟩)
    hk (fun i => (hni i).2.1) (noisyIntersection_bit_mean p ℓ a c)
    (noisyIntersection_bit_pair_mean p ℓ a c) hM (fun i => hb _ _) hobs''
  rwa [hi,hm] at H'
end NoisyVoteStability
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]
noncomputable def Dg (p ℓ : ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool)) : ℝ :=
  avg (noisyMaskMass p ℓ a) (indicator (E a))
noncomputable def twoPathCost (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool)) : ℝ :=
  avg (noisyMaskMass p ℓ a) (fun b => indicator (E a) b *
    avg (noisyMaskMass p ℓ a) (fun c => indicator (E a) c * mismatch (fun i x => x i) F d b c))
noncomputable def crossPathCost (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : (I → Bool)) : ℝ :=
  avg (noisyIntersectionMass p ℓ a c) (fun q =>
    indicator (fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2) q * mismatch (fun i x => x i) F d q.1 q.2)
theorem Dg_le_one (p ℓ : ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1) : Dg p ℓ E a ≤ 1 := by
  rw [← avg_const (noisyMaskMass p ℓ a) (noisyMaskMass_total p ℓ a) (1 : ℝ)]
  exact avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => by by_cases h : E a x <;> simp [indicator,h])
theorem selfError_le_of_consistency (p ℓ M D a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hE : ∀ x, E a x → mismatch (fun i x => x i) F d a x ≤ D) :
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := concrete_vote_error p ℓ M F d E a a hp hp1 he he1 hg hM hb ht
  dsimp only at H
  have hcost : avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d a x) ≤ D := by
    calc
      _ ≤ avg w (fun x => indicator (E a) x * D) := by
        apply avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
        intro x
        by_cases hx : E a x
        · simpa [indicator,hx] using hE x hx
        · simp [indicator,hx]
      _ = g * D := avg_mul_const _ _ _
      _ ≤ D := mul_le_of_le_one_left hD (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' : selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(k*g) := H.trans (div_le_div_of_nonneg_right (by linarith) (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))
theorem avg_selfError_le (p ℓ M U a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hpath : twoPathCost p ℓ F d E a ≤ U) :
    avg (noisyMaskMass p ℓ a) (fun x => indicator (E a) x *
      selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) x) ≤
      (8*U+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := average_vote_error_le w (fun i x => x i) (E a) F d k M
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) hg hk
    (fun x => concrete_vote_error p ℓ M F d E a x hp hp1 he he1 hg hM hb ht)
  change _ ≤ (8 * twoPathCost p ℓ F d E a + 4*M*g) / (k*g) at H
  have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 4*M)
    (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' := H.trans (div_le_div_of_nonneg_right
    (show 8*twoPathCost p ℓ F d E a+4*M*g ≤ 8*U+4*M by linarith)
    (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))
theorem good_edge_vote_bound (p ℓ M U V a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hda : a₀ ≤ Dg p ℓ E a) (hdc : a₀ ≤ Dg p ℓ E c)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (ha : twoPathCost p ℓ F d E a ≤ U) (hc : twoPathCost p ℓ F d E c ≤ U)
    (hV' : crossPathCost p ℓ F d E a c ≤ V) :
    let k := (1-ℓ)*p
    let S := (8*U+4*M)/(k*a₀)
    let H := 4*(2*S+V)/a₀^2
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k^2/2) + (4 * (1/a₀^2) / k^2)*M := by
  dsimp only
  let k := (1-ℓ)*p
  let S := (8*U+4*M)/(k*a₀)
  let H := 4*(2*S+V)/a₀^2
  let w := noisyMaskMass p ℓ a
  let v := noisyMaskMass p ℓ c
  let ga := noisyVote p ℓ F d E a
  let gc := noisyVote p ℓ F d E c
  let u := avg w (fun x => indicator (E a) x * selfError (fun i x => x i) F d ga x)
  let z := avg v (fun x => indicator (E c) x * selfError (fun i x => x i) F d gc x)
  let aD := Dg p ℓ E a
  let cD := Dg p ℓ E c
  have aD₀ : 0 < aD := ha₀.trans_le hda
  have cD₀ : 0 < cD := ha₀.trans_le hdc
  have aD₁ : aD ≤ 1 := Dg_le_one p ℓ E a hp hp1 he he1
  have cD₁ : cD ≤ 1 := Dg_le_one p ℓ E c hp hp1 he he1
  have hmin : a₀^2 ≤ aD*cD := by rw [pow_two]; exact mul_le_mul hda hdc ha₀.le aD₀.le
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hu : u ≤ S := avg_selfError_le p ℓ M U a₀ F d E a hp hp1 he he1 ha₀ hda hU hM hb ht ha
  have hz : z ≤ S := avg_selfError_le p ℓ M U a₀ F d E c hp hp1 he he1 ha₀ hdc hU hM hb ht hc
  have hleft := mul_le_mul hu cD₁ cD₀.le hS
  have hright := mul_le_mul aD₁ hz (show 0 ≤ z from by
    apply avg_nonneg _ _ (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1)
    intro x
    by_cases hx : E c x
    · simp only [indicator,hx,ite_true,one_mul]
      apply Finset.sum_nonneg
      intro i _
      split <;> simp [(hb _ _).1]
    · simp [indicator,hx]) (by norm_num : 0 ≤ (1:ℝ))
  have havg := average_observed_vote_difference_le w v (E a) (E c) (fun i x => x i)
    F d ga gc (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1) (fun x y => (hb x y).1) hs ht
  have hO : _ ≤ (aD*cD)*H := havg.trans (show
      4*(u*cD + crossPathCost p ℓ F d E a c + aD*z) ≤ (aD*cD)*H by
    calc
      _ ≤ 4*(2*S+V) := by linarith
      _ = (a₀^2)*H := by dsimp only [H]; field_simp [ha₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hmin hH)
  have hcond : avg (noisyIntersectionMass p ℓ a c)
    (indicator (fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2)) = aD*cD :=
      product_condition_mass w v (E a) (E c)
  rw [← hcond] at hO
  have HH := noisy_vote_difference_le p ℓ M H F d E a c hp hp1 he he1 aD₀ cD₀ hM hb hO
  dsimp only at HH
  apply HH.trans
  change H/(k^2/2)+(4*(1/(aD*cD)-1)/k^2)*M ≤ H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hh : 1/(aD*cD) ≤ 1/a₀^2 := one_div_le_one_div_of_le (sq_pos_of_pos ha₀) hmin
  gcongr
  linarith
end NoisyVoteStability
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical
theorem qualitative_biased_near_pair_transfer_on
    (p ℓ D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Bool) → E) (G : (Fin n → Bool) → Prop),
        ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentWordPairMass p)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨C,hC,hsmall⟩ := exists_biasedBit_bucket_bound p ℓ r hp hp1 hℓ hℓ1 hr
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Bool
  let μ (x : X) := if G x then bernoulliWordMass p x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then biasedWordPairMass p ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← bernoulliWordMass_total (I := Fin n) p]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [biasedWordPairMass_nonneg p ℓ hp.le hp1.le hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hwd : ∀ x : X, tensorWordMass (bernoulliBitMass p) x = bernoulliWordMass p x :=
      fun _ => rfl
    simp only [hwd] at hh
    have hm : (∑ x, if x ∈ A ∧ G x then bernoulliWordMass p x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then bernoulliWordMass p x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    rw [hm] at hh
    convert hh using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,biasedWordPairMass]
  have hne : ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) := by
    apply hnear.trans_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : G z.1 ∧ G z.2 <;> by_cases hd : ‖f z.1 - f z.2‖ ≤ D <;>
      simp [ν,hg,hd]
  apply (H f μ ν r hμ hμ1 hν hr.le le_rfl hlocal hne).trans_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgx : G z.1 <;> by_cases hgy : G z.2 <;>
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentWordPairMass]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
theorem exists_center_of_independent_close {X : Type*} [Fintype X]
    (μ : X → ℝ) (G : X → Prop) (close : X → X → Prop) (δ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1) (hδ : 0 < δ)
    (hclose : δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2)) :
    ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ close a b then μ b else 0 := by
  let m (a : X) : ℝ := ∑ b, if G b ∧ close a b then μ b else 0
  have hmass : finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2) =
      ∑ a, μ a * (if G a then m a else 0) := by
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hg : G a
    · simp only [hg, true_and, ite_true, m, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hh : G b ∧ close a b <;> simp [hh]
    · simp [hg]
  by_contra! h
  let k (a : X) : ℝ := if G a then m a else 0
  have hk (a : X) : k a < δ := by
    by_cases ha : G a
    · simpa only [k,ha,ite_true] using h a ha
    · simpa only [k,ha,ite_false] using hδ
  have hpos : ∃ a, 0 < μ a := by
    by_contra! hn
    have hzero : ∀ a, μ a = 0 := fun a => le_antisymm (hn a) (hμ a)
    have hm0 : (∑ a, μ a * (if G a then m a else 0)) = 0 := by simp [hzero]
    exact hδ.not_ge (hclose.trans_eq (hmass.trans hm0))
  obtain ⟨a, ha⟩ := hpos
  have hh : (∑ x, μ x * k x) < ∑ x, μ x * δ := by
    apply Finset.sum_lt_sum
    · exact fun b _ => mul_le_mul_of_nonneg_left (hk b).le (hμ b)
    · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hk a) ha⟩
  have hh' : (∑ x, μ x * δ) ≤ δ := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hδ.le hμ1
  exact (not_lt_of_ge (hmass ▸ hclose)) (hh.trans_le hh')
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical
private theorem voteTriangle_sq {L : Type*} [NormedAddCommGroup L] (a b c : L) :
    ‖a-c‖^2 ≤ 2*(‖a-b‖^2 + ‖b-c‖^2) := by
  have h : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    rw [show a-c=(a-b)+(b-c) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]
theorem qualitative_global_vote_center
    (p ell D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hell : 0 ≤ ell) (hell1 : ell < 1) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
        [FiniteDimensional ℝ L]
        (n : ℕ) (F V : (Fin n → Bool) → Fin n → L) (G : (Fin n → Bool) → Prop) (H : ℝ),
        (∀ b, G b → (∑ i ∈ Finset.univ.filter (fun i => b i = true),
          ‖V b i - F b i‖^2) ≤ H) →
        ε ≤ finitePairEventMass (biasedWordPairMass p ell)
          (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i - V q.2 i‖^2) ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b : Fin n → Bool,
          if G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true),
            ‖V a i - F b i‖^2) ≤ 2*(R^2+H)
          then bernoulliWordMass p b else 0 := by
  obtain ⟨R,hR,δ,hδ,transfer⟩ :=
    qualitative_biased_near_pair_transfer_on p ell (√D) ε hp hp1 hell hell1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro L _ _ _ n F V G H hV hnear
  let W := PiLp 2 (fun _ : Fin n => L)
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let v (b : Fin n → Bool) : W := WithLp.toLp 2 (V b)
  have he (a b : Fin n → Bool) : ‖v a - v b‖^2 = ∑ i, ‖V a i - V b i‖^2 := by
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => L) (v a-v b)
  have hnoisy : ε ≤ finitePairEventMass (biasedWordPairMass p ell)
      (fun q => G q.1 ∧ G q.2 ∧ ‖v q.1-v q.2‖ ≤ √D) := by
    apply hnear.trans
    apply Finset.sum_le_sum
    intro q _
    by_cases hx : G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D
    · have hr : ‖v q.1-v q.2‖ ≤ √D := (Real.le_sqrt (norm_nonneg _) hD).2
        ((he q.1 q.2).trans_le hx.2.2)
      simp [hx,hr]
    · simp only [if_neg hx]
      split
      · exact biasedWordPairMass_nonneg p ell hp.le hp1.le hell hell1.le q
      · rfl
  have hind := transfer n v G hnoisy
  obtain ⟨a,ha,haClose⟩ := exists_center_of_independent_close (bernoulliWordMass p) G
    (fun a b => ‖v a-v b‖ ≤ R) δ (bernoulliWordMass_nonneg p hp.le hp1.le)
    (bernoulliWordMass_total p).le hδ hind
  refine ⟨a,ha,haClose.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : G b ∧ ‖v a-v b‖ ≤ R
  · have hv := hV b hb.1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb.2 2
    rw [he] at hsq
    have hsub : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-V b i‖^2) ≤ R^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg ‖V a i-V b i‖)).trans hsq
    have hl : (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+H) := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => b i = true),
              2*(‖V a i-V b i‖^2 + ‖V b i-F b i‖^2) :=
          Finset.sum_le_sum fun i _ => voteTriangle_sq _ _ _
        _ ≤ _ := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add hsub hv) (by norm_num)
    simp only [if_pos hb,if_pos (And.intro hb.1 hl),le_refl]
  · rw [if_neg hb]
    split
    · exact bernoulliWordMass_nonneg p hp.le hp1.le b
    · rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical VoteBridge VoteMismatchGeometry NoisyVoteStability NoisyVoteMoments
open EdgeVoteError VotingBessel
private theorem dg_eq {n : ℕ} (p ℓ : ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    Dg p ℓ E a = VoteGoodEdges.degree (tensorWordNoise (bitNoiseKernel p ℓ)) E a := by
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E a b <;> simp [indicator,h,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]
private theorem twoPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    twoPathCost p ℓ F d E a =
      twoVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) a := by
  simp only [twoPathCost, avg, twoVoteLoss]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hb : E a b <;> by_cases hc : E a c <;> simp [indicator,hb,hc,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass,mul_assoc]
private theorem crossPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a c : Word n) (h : E a c) :
    crossPathCost p ℓ F d E a c =
      threeVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) (a,c) := by
  simp only [crossPathCost, avg, threeVoteLoss, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : E a x <;> by_cases hy : E c y <;> simp [indicator,h,hx,hy,noisyIntersectionMass,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]
private theorem squared_triangle {L : Type*} [NormedAddCommGroup L] (x y z : L) :
    ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖z-y‖^2) := by
  rw [norm_sub_rev z y]
  have h : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    rw [show x-z=(x-y)+(y-z) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]
theorem qualitative_direct_product_of_noisy_on
    (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ ℓ) (he1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L) (Good : Word n → Prop)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
        (fun q => Good q.1 ∧ Good q.2 ∧ (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ T) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if Good b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  let γ₂ := localCond (localTwo p ℓ) true true true
  let γ₃ := localCond (localThree p ℓ) true (true,true) true
  have hγ₂ : 0 < γ₂ := localTwo_on_pos p ℓ hp hp1 he he1
  have hγ₃ : 0 < γ₃ := localThree_on_pos p ℓ hp hp1 he he1
  let a₀ := ε/8
  have ha₀ : 0 < a₀ := by positivity
  let U₀ := (2*(4*T)/γ₂+4*M/γ₂+1)/a₀
  let V₀ := (2*(12*T)/γ₃+4*M/γ₃+1)/a₀
  have hU₀ : 0 ≤ U₀ := by positivity
  have hV₀ : 0 ≤ V₀ := by positivity
  let k := (1-ℓ)*p
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  let S := (8*U₀+4*M)/(k*a₀)
  let H := 4*(2*S+V₀)/a₀^2
  let D := H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hD : 0 ≤ D := by positivity
  let J := (8*T+4*M)/(k*a₀)
  obtain ⟨R,hR,δ,hδ,center⟩ := qualitative_global_vote_center p ℓ D (3*ε/8) hp hp1 he he1 hD (by positivity)
  refine ⟨2*(R^2+J),δ,hδ,?_⟩
  intro L _ _ _ n F Good hb hcons
  let F' : Fin n → Word n → L := fun i a => F a i
  let d (x y : L) := min M (‖x-y‖^2)
  let B (i : Fin n) (x : Word n) := x i
  let Δ := mismatch B F' d
  let E (a b : Word n) := Good a ∧ Good b ∧ Δ a b ≤ T
  have h0 (x y : L) : 0 ≤ d x y := le_min hM (sq_nonneg _)
  have hu (x y : L) : d x y ≤ M := min_le_left _ _
  have hs (x y : L) : d x y = d y x := by dsimp [d]; rw [norm_sub_rev]
  have ht (x y z : L) : d x z ≤ 2*(d x y+d z y) := by
    by_cases hx : M ≤ ‖x-y‖^2
    · have hx' : d x y = M := min_eq_left hx
      rw [hx']
      linarith [hu x z,h0 z y]
    · by_cases hz : M ≤ ‖z-y‖^2
      · have hz' : d z y = M := min_eq_left hz
        rw [hz']
        linarith [hu x z,h0 x y]
      · have hx' : d x y = ‖x-y‖^2 := min_eq_right (le_of_not_ge hx)
        have hz' : d z y = ‖z-y‖^2 := min_eq_right (le_of_not_ge hz)
        rw [hx',hz']
        exact (min_le_right _ _).trans (squared_triangle x y z)
  have hsym (a b : Word n) : E a b ↔ E b a := by
    unfold E Δ
    rw [mismatch_symm B F' d hs a b]
    tauto
  have heq (a b : Word n) : Δ a b =
      ∑ i, if a i = true ∧ b i = true then ‖F a i - F b i‖^2 else 0 := by
    unfold Δ mismatch observedLoss
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : a i = true ∧ b i = true <;> simp [d,B,F',hh,min_eq_right (hb i a b)]
  have hcons' : ε ≤ finitePairEventMass (biasedWordPairMass p ℓ) (fun q => E q.1 q.2) := by
    simpa only [E,heq] using hcons
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let G (a : Word n) := a₀ ≤ VoteGoodEdges.degree K E a ∧ twoVoteLoss K E Δ a ≤ U₀
  have hGood (a : Word n) (h : G a) : Good a := by
    by_contra hn
    have he0 : VoteGoodEdges.degree K E a = 0 := by
      simp [VoteGoodEdges.degree,E,hn]
    have hh := h.1
    rw [he0] at hh
    exact ha₀.not_ge hh
  let V (a : Word n) := noisyVote p ℓ F' d E a
  have hv (a : Word n) (i : Fin n) : ∃ x : Word n, V a i = F x i :=
    ⟨FiniteVote.source (noisyMaskMass p ℓ a) B (E a) F' d i, rfl⟩
  have hdval (i : Fin n) (a b : Word n) : d (V a i) (V b i) = ‖V a i-V b i‖^2 := by
    obtain ⟨x,hx⟩ := hv a i
    obtain ⟨y,hy⟩ := hv b i
    rw [hx,hy]
    exact min_eq_right (hb i x y)
  have hself (a : Word n) (ha : G a) :
      (∑ i ∈ Finset.univ.filter (fun i => a i = true), ‖V a i-F a i‖^2) ≤ J := by
    have hh := selfError_le_of_consistency p ℓ M T a₀ F' d E a hp hp1 he he1 ha₀
      ((dg_eq p ℓ E a).symm ▸ ha.1) hT hM (fun x y => ⟨h0 x y,hu x y⟩) ht (fun _ h => h.2.2)
    apply le_trans (le_of_eq ?_) hh
    simp only [selfError,observedLoss,and_self,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨x,hx⟩ := hv a i
    by_cases hi : a i = true
    · simp only [hi,ite_true,F']
      rw [hs]
      change ‖V a i-F a i‖^2 = d (V a i) (F a i)
      rw [hx]
      exact (min_eq_right (hb i x a)).symm
    · simp [hi]
  have hmass := biased_vote_select_good_edges p ℓ M T ε hp hp1 he he1 hM hT hε
    F' d E h0 hu hs ht (fun _ _ h => h.2.2) hsym hcons'
  change (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ threeVoteLoss K E Δ q ≤ V₀) at hmass
  have hnear : (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
      (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D) := by
    apply hmass.trans
    apply VoteGoodEdges.edgeMass_mono _ _ _ _
      (bernoulliWordMass_nonneg p hp.le hp1.le)
      (fun a b => noisyMaskMass_nonneg p ℓ a b hp hp1 he he1)
    intro q hh
    refine ⟨hh.2.1,hh.2.2.1,?_⟩
    simp_rw [← hdval]
    exact good_edge_vote_bound p ℓ M U₀ V₀ a₀ F' d E q.1 q.2 hp hp1 he he1
      ha₀ ((dg_eq p ℓ E q.1).symm ▸ hh.2.1.1)
      ((dg_eq p ℓ E q.2).symm ▸ hh.2.2.1.1) hU₀ hV₀ hM (fun x y => ⟨h0 x y,hu x y⟩)
      hs ht ((twoPath_eq p ℓ F' d E q.1).symm ▸ hh.2.1.2)
      ((twoPath_eq p ℓ F' d E q.2).symm ▸ hh.2.2.1.2)
      ((crossPath_eq p ℓ F' d E q.1 q.2 hh.1).symm ▸ hh.2.2.2)
  obtain ⟨a,ha,hA⟩ := center n F V G J hself hnear
  refine ⟨V a,hv a,hA.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases h : G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+J)
  · simp [h,hGood b h.1]
  · simp only [if_neg h]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical
noncomputable def childBias (r : ℝ) : ℝ := r/2
noncomputable def childNoise (r : ℝ) : ℝ :=
  (1/2-childBias r)/(1-childBias r)
noncomputable def childRow (parent child : Bool) : ℝ :=
  if parent then 1/2 else if child then 0 else 1
noncomputable def localMass (r : ℝ) (parent a b : Bool) : ℝ :=
  bernoulliBitMass r parent * (childRow parent a * childRow parent b)
theorem childParameters (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    0 < childBias r ∧ childBias r < 1 ∧ 0 < childNoise r ∧ childNoise r < 1 := by
  have hp : 0 < childBias r := by unfold childBias; linarith
  have hp1 : childBias r < 1/2 := by unfold childBias; linarith
  have hd : 0 < 1-childBias r := by linarith
  refine ⟨hp,by linarith,div_pos (by linarith) hd,?_⟩
  apply (div_lt_one hd).mpr
  norm_num
theorem localMass_nonneg (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (parent a b : Bool) :
    0 ≤ localMass r parent a b := by
  cases parent <;> cases a <;> cases b <;>
    simp [localMass,childRow,bernoulliBitMass,hr,hr1]
theorem childRow_total (parent : Bool) : ∑ a : Bool, childRow parent a = 1 := by
  cases parent <;> norm_num [childRow]
theorem local_endpoint (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : Bool) :
    (∑ parent : Bool, localMass r parent a b) =
      bernoulliBitMass (childBias r) a * bitNoiseKernel (childBias r) (childNoise r) a b := by
  have hden : 2-r ≠ 0 := ne_of_gt (by linarith)
  cases a <;> cases b <;>
    norm_num [localMass,childRow,bernoulliBitMass,bitNoiseKernel,childNoise,childBias] <;>
    field_simp [hden] <;> ring
theorem tensor_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : I → Bool) :
    (∑ parent : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i) := by
  rw [← Fintype.prod_sum (fun i parent => localMass r parent (a i) (b i))]
  simp only [local_endpoint r hr hr1, Finset.prod_mul_distrib,bernoulliWordMass]
theorem tensor_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (F : (I → Bool) → (I → Bool) → ℝ) :
    (∑ parent : I → Bool, ∑ a : I → Bool, ∑ b : I → Bool,
      (∏ i, localMass r (parent i) (a i) (b i))* F a b) =
      ∑ a : I → Bool, ∑ b : I → Bool,
        (bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i)) *
          F a b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,tensor_endpoint r hr hr1]
theorem tensor_conditional_factor {I : Type*} [Fintype I]
    (r : ℝ) (parent a b : I → Bool) :
    (∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent * ((∏ i, childRow (parent i) (a i)) *
        ∏ i, childRow (parent i) (b i)) := by
  simp only [localMass,bernoulliWordMass,Finset.prod_mul_distrib]
theorem tensor_child_row_total {I : Type*} [Fintype I] [DecidableEq I] (parent : I → Bool) :
    (∑ a : I → Bool, ∏ i, childRow (parent i) (a i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => childRow (parent i) a)]
  simp only [childRow_total,Finset.prod_const_one]
theorem tensor_child_support {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (i : I) (hp : parent i = false)
    (h : a i = true ∨ b i = true) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases h with h | h <;> simp [localMass,childRow,hp,h]
end FairChildMaskLaw
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical
def childOf {I : Type*} (parent a : I → Bool) : Prop :=
  ∀ i, a i = true → parent i = true
private theorem wordMass_zero_of_not_child {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (h : ¬(childOf parent a ∧ childOf parent b)) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  have hsome : (∃ i, a i = true ∧ parent i = false) ∨
      (∃ i, b i = true ∧ parent i = false) := by
    by_contra! hn
    apply h
    constructor
    · intro i ha
      cases hi : parent i
      · exact (hn.1 i ha hi).elim
      · rfl
    · intro i hb
      cases hi : parent i
      · exact (hn.2 i hb hi).elim
      · rfl
  rcases hsome with ⟨i,ha,hi⟩ | ⟨i,hb,hi⟩
  · exact tensor_child_support r parent a b i hi (Or.inl ha)
  · exact tensor_child_support r parent a b i hi (Or.inr hb)
private theorem tensor_parent_mass {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent : I → Bool) :
    (∑ a : I → Bool, ∑ b : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent := by
  simp_rw [tensor_conditional_factor,mul_left_comm (bernoulliWordMass r parent),
    ← Finset.mul_sum,tensor_child_row_total,mul_one]
  rw [← Finset.sum_mul,tensor_child_row_total,one_mul]
theorem exists_fairChildListSelection (n N : ℕ) (hN : 0 < N)
    (r ε : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (GoodParent GoodChild : (Fin n → Bool) → Prop)
    (Compatible : (Fin n → Bool) → (Fin n → Bool) → Fin N → Fin N → Prop)
    (hParent : ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0)
    (hChild : ∀ p a, GoodParent p → childOf p a → GoodChild a)
    (hdiag : ∀ a, GoodChild a → ∀ j, Compatible a a j j)
    (hPair : ∀ p a b, GoodParent p → childOf p a → childOf p b → ∃ i j, Compatible a b i j) :
    ∃ pick : (Fin n → Bool) → Fin N,
      ε/(N:ℝ)^2 ≤ finitePairEventMass (biasedWordPairMass (childBias r) (childNoise r))
        (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧ Compatible q.1 q.2 (pick q.1) (pick q.2)) := by
  let X := Fin n → Bool
  let Z := X × X × X
  let w (z : Z) := ∏ i, localMass r (z.1 i) (z.2.1 i) (z.2.2 i)
  let A (z : Z) := GoodParent z.1 ∧ childOf z.1 z.2.1 ∧ childOf z.1 z.2.2
  let C (z : Z) := Compatible z.2.1 z.2.2
  have hw (z : Z) : 0 ≤ w z :=
    Finset.prod_nonneg fun i _ => localMass_nonneg r hr.le hr1.le (z.1 i) (z.2.1 i) (z.2.2 i)
  have hA : (∑ z : Z, if A z then w z else 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    by_cases hp : GoodParent p
    · rw [if_pos hp,← tensor_parent_mass]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : childOf p a ∧ childOf p b
      · exact if_pos (show A (p,a,b) from ⟨hp,h⟩)
      · rw [if_neg (show ¬A (p,a,b) from fun ha => h ha.2),
          wordMass_zero_of_not_child r p a b h]
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        if_neg (show ¬A (p,a,b) from fun h => hp h.1)
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w (fun z => z.2.1) (fun z => z.2.2)
    A N hN C hw
    (fun z hz he j => by
      change Compatible z.2.1 z.2.2 j j
      rw [← he]
      exact hdiag _ (hChild _ _ hz.1 hz.2.1) j)
    (fun z hz => hPair _ _ _ hz.1 hz.2.1 hz.2.2)
  refine ⟨pick,?_⟩
  have hA' : (∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0) =
      ∑ p : X, if GoodParent p then bernoulliWordMass r p else 0 := by
    rw [← hA]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : A z <;> simp [hz]
  have h0 := (div_le_div_of_nonneg_right (hParent.trans_eq hA'.symm) (sq_nonneg (N:ℝ))).trans hpick
  let F (a b : X) : ℝ := if GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) then 1 else 0
  have hbound : (∑ z : Z, @ite ℝ (A z ∧ C z (pick z.2.1) (pick z.2.2))
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) (w z) 0) ≤
      ∑ z : Z, w z * F z.2.1 z.2.2 := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick z.2.1) (pick z.2.2)
    · have hF : F z.2.1 z.2.2 = 1 :=
        if_pos ⟨hChild _ _ hz.1.1 hz.1.2.1,hChild _ _ hz.1.1 hz.1.2.2,hz.2⟩
      rw [if_pos hz,hF,mul_one]
    · rw [if_neg hz]
      exact mul_nonneg (hw z) (by unfold F; split <;> norm_num)
  have H := tensor_expectation r hr hr1 F
  apply h0.trans (hbound.trans_eq ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ p : X, ∑ a : X, ∑ b : X, (∏ i, localMass r (p i) (a i) (b i))*F a b) = _
  rw [H,finitePairEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : GoodChild a ∧ GoodChild b ∧ Compatible a b (pick a) (pick b) <;>
    simp [F,hab,biasedWordPairMass,tensorWordNoise]
end FairChildMaskLaw
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw
abbrev PhaseVector (S : Type*) := PiLp 2 (fun _ : S => ℂ)
noncomputable def canonicalVector {I S : Type*} (σ : S)
    (P : UnitPhaseWord I S) (i : I) : PhaseVector S :=
  WithLp.toLp 2 (canonicalPhase σ (P.val i))
theorem canonicalVector_dist_sq {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 =
      ∑ a : S, ‖canonicalPhase σ (P.val i) a - canonicalPhase σ (Q.val i) a‖^2 := by
  exact PiLp.norm_sq_eq_of_L2 (fun _ : S => ℂ) _
theorem canonicalVector_dist_bound {I S : Type*} [Fintype S]
    (σ : S) (P Q : UnitPhaseWord I S) (i : I) :
    ‖canonicalVector σ P i - canonicalVector σ Q i‖^2 ≤ 4*(Fintype.card S:ℝ) := by
  rw [canonicalVector_dist_sq]
  calc
    _ ≤ ∑ _ : S, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := norm_sub_le (canonicalPhase σ (P.val i) a) (canonicalPhase σ (Q.val i) a)
      rw [canonicalPhase_norm σ _ (P.property i),canonicalPhase_norm σ _ (Q.property i)] at h
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at hh
      exact hh
    _ = _ := by simp [nsmul_eq_mul, mul_comm]
noncomputable def maskFinset {I : Type*} [Fintype I] (a : I → Bool) : Finset I :=
  Finset.univ.filter (fun i => a i = true)
theorem maskFinset_subset_of_child {n : ℕ} {p a : Fin n → Bool} (h : childOf p a) :
    maskFinset a ⊆ maskFinset p := by
  intro i hi
  simp only [maskFinset,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact h i hi
theorem global_phase_choice_of_parent_lists {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (hN : 0 < N) (r ε D : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ)
      (GoodParent GoodChild : (Fin n → Bool) → Prop)
      (L : (Fin n → Bool) → Fin N → UnitPhaseWord (Fin n) S),
      (ε ≤ ∑ p : Fin n → Bool, if GoodParent p then bernoulliWordMass r p else 0) →
      (∀ p, GoodParent p → ∃ P : UnitPhaseWord (Fin n) S,
        ∀ a, childOf p a → GoodChild a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (L a j).val ≤ D) →
      ∃ G : UnitPhaseWord (Fin n) S,
        (∀ i, G.val i σ = 1) ∧ δ ≤ ∑ a : Fin n → Bool,
          if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G.val (L a j).val ≤ C)
          then bernoulliWordMass (childBias r) a else 0 := by
  have hpar := childParameters r hr hr1
  have he : 0 < ε/(N:ℝ)^2 := div_pos hε (by exact_mod_cast pow_pos hN 2)
  obtain ⟨C,δ,hδ,H⟩ := qualitative_direct_product_of_noisy_on
    (childBias r) (childNoise r) (4*(Fintype.card S:ℝ)) (4*D) (ε/(N:ℝ)^2)
    hpar.1 hpar.2.1 hpar.2.2.1.le hpar.2.2.2 (by positivity) (by positivity) he
  refine ⟨C,δ,hδ,?_⟩
  intro n GoodParent GoodChild L hParent hW
  let Compat (a b : Fin n → Bool) (i j : Fin N) :=
    maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val ≤ 4*D
  obtain ⟨pick,hpick⟩ := exists_fairChildListSelection n N hN r ε hr hr1 GoodParent GoodChild Compat hParent
    (fun p a hp ha => by
      obtain ⟨P,hP⟩ := hW p hp
      exact (hP a ha).1)
    (fun a _ i => by
      have h : maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val = 0 := by
        simp [maskedPhaseDistance]
      change maskedPhaseDistance (maskFinset a ∩ maskFinset a) σ (L a i).val (L a i).val ≤ 4*D
      rw [h]
      positivity)
    (fun p a b hp ha hb => by
      obtain ⟨P,hP⟩ := hW p hp
      obtain ⟨_,i,hi⟩ := hP a ha
      obtain ⟨_,j,hj⟩ := hP b hb
      refine ⟨i,j,?_⟩
      have H₀ := maskedPhaseDistance_triangle (maskFinset a ∩ maskFinset b) σ (L a i).val (L b j).val P.val
      rw [maskedPhaseDistance_symm _ σ (L a i).val P.val,
        maskedPhaseDistance_symm _ σ (L b j).val P.val] at H₀
      have h₁ := (maskedPhaseDistance_mono (Finset.inter_subset_left (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L a i).val).trans hi
      have h₂ := (maskedPhaseDistance_mono (Finset.inter_subset_right (s₁ := maskFinset a) (s₂ := maskFinset b))
        σ P.val (L b j).val).trans hj
      exact H₀.trans (by linarith))
  let F (a : Fin n → Bool) := canonicalVector σ (L a (pick a))
  have heq (a b : Fin n → Bool) :
      (∑ i, if a i = true ∧ b i = true then ‖F a i-F b i‖^2 else 0) =
        maskedPhaseDistance (maskFinset a ∩ maskFinset b) σ (L a (pick a)).val (L b (pick b)).val := by
    unfold maskedPhaseDistance
    simp_rw [F, canonicalVector_dist_sq]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [maskFinset]
  have hnear := show ε/(N:ℝ)^2 ≤ finitePairEventMass
      (biasedWordPairMass (childBias r) (childNoise r))
      (fun q => GoodChild q.1 ∧ GoodChild q.2 ∧
        (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ 4*D) from by
    simpa only [heq,Compat] using hpick
  obtain ⟨g,hg,hgMass⟩ := H n F GoodChild
    (fun i a b => canonicalVector_dist_bound σ _ _ i) hnear
  let G (i : Fin n) (s : S) := (WithLp.ofLp (g i)) s
  have hG (i : Fin n) (s : S) : ‖G i s‖ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_norm σ _ ((L a (pick a)).property i) s
  have hc (i : Fin n) : G i σ = 1 := by
    obtain ⟨a,ha⟩ := hg i
    simp only [G,ha,F,canonicalVector,WithLp.ofLp_toLp]
    exact canonicalPhase_reference σ _ ((L a (pick a)).property i σ)
  refine ⟨⟨G,hG⟩,hc,hgMass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  change (if GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
    then bernoulliWordMass (childBias r) a else 0) ≤
    (if GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C)
    then bernoulliWordMass (childBias r) a else 0)
  by_cases ha : GoodChild a ∧ (∑ i ∈ maskFinset a, ‖g i-F a i‖^2) ≤ C
  · have heq' : maskedPhaseDistance (maskFinset a) σ G (L a (pick a)).val =
        ∑ i ∈ maskFinset a, ‖g i-F a i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro s _
      simp [G,F,canonicalVector,canonicalPhase,hc]
    have hwit : GoodChild a ∧ (∃ j, maskedPhaseDistance (maskFinset a) σ G (L a j).val ≤ C) :=
      ⟨ha.1,pick a,heq'.trans_le ha.2⟩
    rw [if_pos ha,if_pos hwit]
  · rw [if_neg ha]
    split
    · exact bernoulliWordMass_nonneg _ hpar.1.le hpar.2.1.le a
    · exact le_rfl
end Green17
end
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem mem_maskFinset_iff (p : I → Bool) (i : I) :
    i ∈ maskFinset p ↔ p i = true := by simp [maskFinset]
omit [DecidableEq I] in
theorem childMask_subset (p c : I → Bool) : maskFinset (childMask p c) ⊆ maskFinset p := by
  intro i h
  simp [mem_maskFinset_iff, childMask] at h ⊢
  exact h.1
omit [DecidableEq I] in
noncomputable def oldExteriorFinset (p : I → Bool) (z : OldExterior p) :
    {i : I // i ∉ maskFinset p} → Letter :=
  fun i => z ⟨i.val, fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
omit [DecidableEq I] in
noncomputable def childFillFinset (p c : I → Bool) :
    ChildFill p c ≃ ({i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)} → Letter) where
  toFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
  invFun x i := x ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
    fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem childPair_finset_compose (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c x) ∧
    oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2) =
      maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
        (oldExteriorFinset p z) (childFillFinset p c y) := by
  constructor <;> funext i <;>
    by_cases h : p i.val = true <;>
      simp [oldExteriorFinset,childPair,maskComposeOutside,childFillFinset,h,mem_maskFinset_iff]
omit [DecidableEq I] in
noncomputable def latentPhasePairEvent
    (σ : Letter) (T : ℝ)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (b : BernoulliRestriction I (Letter × Letter)) : Prop :=
  ∃ Q ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).1)),
    ∃ R ∈ L (maskFinset b.1) (oldExteriorFinset b.1 (fun i => (b.2 i).2)),
      maskedPhaseDistance (maskFinset b.1) σ Q.val R.val ≤ 4*T
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem latent_phase_pair_mass
    (ρ ε T : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (σ : Letter)
    (f : (I → Letter) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (L : (m : Finset I) → ({i : I // i ∉ m} → Letter) → Finset (UnitPhaseWord I Letter))
    (hG : ∀ p z, G p z → ∃ P : UnitPhaseWord I Letter,
      ε ≤ phaseSliceScore (fun i => i ∈ maskFinset p) (fun _ => ternaryNoiseWeight) f
        P.val (oldExteriorFinset p z))
    (hL : ∀ (m : Finset I) (z : {i : I // i ∉ m} → Letter) (P : UnitPhaseWord I Letter),
      ε/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
        ∃ Q ∈ L m z, maskedPhaseDistance m σ P.val Q.val ≤ T) :
    (ε/2)^2 * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if latentPhasePairEvent σ T L (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  apply latentWord_event_lower ρ _ hρ hρ1 G (latentPhasePairEvent σ T L)
  intro p c z hgood
  obtain ⟨P,hP⟩ := hG p z hgood
  have h := child_phase_pair_mass (maskFinset p) (maskFinset (childMask p c))
    (childMask_subset p c) σ (fun _ => ternaryNoiseWeight) f P (oldExteriorFinset p z)
      ε T (L (maskFinset (childMask p c))) hε
      (fun _ _ => by norm_num [ternaryNoiseWeight])
      (fun _ => by simp [ternaryNoiseWeight]) hf hP (fun z => hL _ z P)
  refine h.trans_eq ?_
  symm
  let : Fintype ↥(maskFinset p) := Subtype.fintype (fun i : I => i ∈ maskFinset p)
  let e := childFillFinset p c
  apply Fintype.sum_equiv e
  intro x
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro y
  have hcomp := childPair_finset_compose p c z x y
  change uniformWord x * (uniformWord y *
      (if latentPhasePairEvent σ T L (childPair p c z x y) then 1 else 0)) = _
  have hEvent :
      latentPhasePairEvent σ T L (childPair p c z x y) ↔
        ∃ Q ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e x)),
        ∃ R ∈ L (maskFinset (childMask p c))
          (maskComposeOutside (fun i => i ∈ maskFinset p) (fun i => i ∈ maskFinset (childMask p c))
            (oldExteriorFinset p z) (e y)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T := by
    unfold latentPhasePairEvent
    change (∃ Q ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).1)),
      ∃ R ∈ L (maskFinset (childMask p c))
        (oldExteriorFinset (childMask p c) (fun i => ((childPair p c z x y).2 i).2)),
        maskedPhaseDistance (maskFinset (childMask p c)) σ Q.val R.val ≤ 4*T) ↔ _
    rw [hcomp.1,hcomp.2]
  have hweight (w : ChildFill p c) : uniformWord w =
      ∏ i : {i : ↥(maskFinset p) // i.val ∉ maskFinset (childMask p c)}, ternaryNoiseWeight (e w i) := by
    unfold uniformWord
    refine Fintype.prod_equiv ?_ _ _ ?_
    · exact {
        toFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mpr i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mp h)⟩
        invFun := fun i => ⟨⟨i.val.val,(mem_maskFinset_iff _ _).mp i.val.property⟩,
          fun h => i.property ((mem_maskFinset_iff _ _).mpr h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · intro i
      rfl
  rw [hweight x,hweight y]
  by_cases he : latentPhasePairEvent σ T L (childPair p c z x y)
  · simp only [he, hEvent.mp he, ite_true, mul_one]
  · rw [if_neg (mt hEvent.mpr he)]
    simp only [he,ite_false,mul_zero]
end Green17.TernaryRestrictionPairLaw
end
section
open scoped BigOperators
namespace Green17
open Classical
private theorem weighted_indicator_fourth {X : Type*} [Fintype X]
    (w : X → ℝ) (A : X → Prop) (h : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let μ := ∑ x, if A x then w x else 0
    |∑ x, (if A x then w x else 0) * h x|^4 ≤ μ^3 * ∑ x, w x * (h x)^4 := by
  dsimp only
  let v (x : X) := if A x then w x else 0
  let μ := ∑ x, v x
  let H₂ := ∑ x, v x*(h x)^2
  let H₄ := ∑ x, w x*(h x)^4
  let H := ∑ x, v x*|h x|
  have hv (x : X) : 0 ≤ v x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hva (x : X) : v x ≤ w x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => hv x
  have h₂n : 0 ≤ H₂ := Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sq_nonneg _)
  have h₁ : H^2 ≤ H₂*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => |h x|)
      (fun x => (h x)^2) (fun _ => 1) (fun x _ => hv x) (fun _ _ => abs_nonneg _)
      (fun _ _ => sq_nonneg _) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [sq_abs,mul_one])
    simpa only [H,H₂,μ,mul_one] using hcs
  have h₂ : H₂^2 ≤ H₄*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => (h x)^2)
      (fun x => (h x)^4) (fun _ => 1) (fun x _ => hv x) (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [← pow_mul,mul_one])
    simp only [mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hva x) (by positivity)) hμ)
  have habs : |∑ x, v x * h x| ≤ H := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)])
  calc
    _ ≤ H^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = (H^2)^2 := by ring
    _ ≤ (H₂*μ)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = H₂^2*μ^2 := by ring
    _ ≤ (H₄*μ)*μ^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring
private theorem smoothedTernary_indicator_energy (θ : ℝ)
    (hQ : ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℝ),
      (∑ x, tensorWordMass (ternaryNoiseWeight) x *
        (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2)^2)
    {n : ℕ} (A : (Fin n → Fin 3) → Prop) :
    let w := tensorWordMass (n := n) (ternaryNoiseWeight)
    let μ := ∑ x, if A x then w x else 0
    let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
    (∑ x, w x * (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) ≤ μ*√μ := by
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let μ := ∑ x, if A x then w x else 0
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let T (g : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :=
    ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y
  let g := T f
  let E := ∑ x, w x * (g x)^2
  have hw (x : Fin n → Fin 3) : 0 ≤ w x :=
    Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl
  have hEq : E = ∑ x, (if A x then w x else 0) * T g x := by
    have hg := ternaryWordNoise_bilinear θ g f
    have hf := ternaryWordNoise_bilinear θ f g
    change (∑ x, w x*g x*g x) = _ at hg
    change (∑ x, w x*f x*T g x) = _ at hf
    calc
      _ = ∑ x, w x*g x*g x := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff g k * ternaryWordCoeff f k := hg
      _ = ∑ x, w x*f x*T g x := by
        rw [hf]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : A x <;> simp [f,hx,w]
  have h := weighted_indicator_fourth w A (T g) hw
  change |∑ x, (if A x then w x else 0) * T g x|^4 ≤ μ^3 * _ at h
  rw [← hEq] at h
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [abs_of_nonneg hE] at h
  have hh : E^4 ≤ μ^3*E^2 := h.trans
    (mul_le_mul_of_nonneg_left (hQ n g) (pow_nonneg hμ _))
  change E ≤ μ*√μ
  by_cases hE0 : E = 0
  · rw [hE0]
    exact mul_nonneg hμ (Real.sqrt_nonneg _)
  · have hE2 : 0 < E^2 := sq_pos_of_pos (lt_of_le_of_ne hE (Ne.symm hE0))
    have h₂ : E^2 ≤ μ^3 := (mul_le_mul_iff_left₀ hE2).mp (by nlinarith only [hh])
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hμ (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hμ]
    nlinarith only [h₂]
theorem ternaryWordNoise_coeff (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) :
    ternaryWordCoeff (fun x => ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) k =
      θ^ternaryWordDegree k * ternaryWordCoeff f k := by
  classical
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  let c := ternaryWordCoeff f
  unfold ternaryWordCoeff
  simp_rw [ternaryWordNoise_expansion θ f]
  change (∑ x, u x * (∑ j, (θ^ternaryWordDegree j*c j)*φ j x)*φ k x) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (θ^ternaryWordDegree j*c j)*(∑ x, u x*(φ j x*φ k x)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [u,φ,c,ternaryWordScore_orthogonal]
      rw [← Finset.mul_sum]
      rfl
private theorem ternaryWordNoise_energy (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) =
      ∑ k, (θ^ternaryWordDegree k)^2 * (ternaryWordCoeff f k)^2 := by
  rw [ternaryWordCoeff_parseval]
  simp only [ternaryWordNoise_coeff θ, mul_pow]
theorem exists_ternary_bucket_bound (θ ell r : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hell : 0 ≤ ell) (hell1 : ell < 1) (hr : 0 < r)
    (hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : (Fin n → Fin 3) → Prop),
      let w := tensorWordMass (n := n) (ternaryNoiseWeight)
      let μ := ∑ x, if A x then w x else 0
      (∑ x, ∑ y, if A x ∧ A y then
        w x * tensorWordNoise (ternaryNoiseKernel ell) x y else 0) ≤ C*μ*√μ+r*μ := by
  classical
  have Hθ := tensorWordNoise_quartic ternaryNoiseWeight (ternaryNoiseKernel θ)
    (fun _ => by norm_num [ternaryNoiseWeight]) hsite
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ell^d < r := exists_pow_lt_of_lt_one hr hell1
  let C := ((θ^d)^2)⁻¹
  have hθd : 0 < (θ^d)^2 := sq_pos_of_pos (pow_pos hθ _)
  have hC : 0 < C := inv_pos.mpr hθd
  refine ⟨C,hC,?_⟩
  intro n A
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let μ := ∑ x, if A x then w x else 0
  let c := ternaryWordCoeff f
  have hP : (∑ k, (c k)^2) = μ := by
    rw [← ternaryWordCoeff_parseval f]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [f,hx,w]
  have hθE := smoothedTernary_indicator_energy θ Hθ A
  dsimp only at hθE
  rw [ternaryWordNoise_energy θ] at hθE
  have hlower (k : Fin n → Fin 3) (hk : ternaryWordDegree k ≤ d) :
      1 ≤ C*(θ^ternaryWordDegree k)^2 := by
    have H := pow_le_pow_of_le_one hθ.le hθ1.le hk
    have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) H 2
    exact (show 1 = C*(θ^d)^2 by exact (inv_mul_cancel₀ hθd.ne').symm).le.trans
      (mul_le_mul_of_nonneg_left hsq hC.le)
  have hhigh (k : Fin n → Fin 3) (hk : ¬ ternaryWordDegree k ≤ d) :
      ell^ternaryWordDegree k ≤ r :=
    (pow_le_pow_of_le_one hell hell1.le (by omega : d ≤ ternaryWordDegree k)).trans hd.le
  have hsum : (∑ k, ell^ternaryWordDegree k*(c k)^2) ≤
      C*(∑ k, (θ^ternaryWordDegree k)^2*(c k)^2)+r*(∑ k, (c k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : ternaryWordDegree k ≤ d
    · have hg := (pow_le_one₀ hell hell1.le (n := ternaryWordDegree k)).trans (hlower k hk)
      have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg (c k))
      nlinarith [mul_nonneg hr.le (sq_nonneg (c k))]
    · have hb := mul_le_mul_of_nonneg_right (hhigh k hk) (sq_nonneg (c k))
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (θ^ternaryWordDegree k)) (sq_nonneg (c k)))]
  calc
    _ = ∑ x, w x*f x*(∑ y, tensorWordNoise (ternaryNoiseKernel ell) x y*f y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : A x <;> by_cases hy : A y <;> simp [f,hx,hy,w]
    _ = ∑ k, ell^ternaryWordDegree k*(c k)^2 := by
      rw [ternaryWordNoise_bilinear ell]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    _ ≤ _ := hsum.trans (by
      rw [hP]
      exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθE hC.le) le_rfl)
end Green17
end
section
open scoped BigOperators Real
namespace Green17
namespace FiniteAlphabetNoise
variable {X : Type*} [Fintype X]
noncomputable def average (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x
noncomputable def resample (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  average μ f + θ * (f x - average μ f)
noncomputable def kernel [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (x y : X) : ℝ :=
  (if x = y then θ else 0) + (1-θ)*μ y
theorem kernel_apply [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) :
    (∑ y, kernel μ θ x y * f y) = resample μ θ f x := by
  unfold kernel resample average
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring
theorem uniform_quartic_moments (μ φ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθ₁ : θ ≤ 1)
    (hunit : (∑ x, μ x * (φ x)^2) = 1) :
    θ * |∑ x, μ x * (φ x)^3| ≤ 1 ∧
      θ^2 * (∑ x, μ x * (φ x)^4) ≤ 1 := by
  have hμ₀ (x : X) : 0 ≤ μ x := hm.le.trans (hμ x)
  have one_x (x : X) : μ x * (φ x)^2 ≤ 1 := by
    rw [← hunit]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hμ₀ i) (sq_nonneg _)) (Finset.mem_univ x)
  have scaled_sq (x : X) : θ^2 * (φ x)^2 ≤ 1 := by
    have hh : θ^2 ≤ θ := by simpa [pow_two] using mul_le_of_le_one_right hθ hθ₁
    exact (mul_le_mul_of_nonneg_right ((hh.trans hθm).trans (hμ x)) (sq_nonneg _)).trans (one_x x)
  have scaled_abs (x : X) : θ * |φ x| ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1:ℝ))).1
    simpa only [mul_pow, sq_abs, one_pow] using scaled_sq x
  constructor
  · apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hθ).trans
    rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ * |φ x|) := by
        rw [abs_mul, abs_of_nonneg (hμ₀ x), abs_pow, pow_succ', sq_abs]
        ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_abs x)
  · rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ^2 * (φ x)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_sq x)
theorem resample_quartic_le (μ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθs : θ ≤ 1/4) (f : X → ℝ) :
    (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  let a := average μ f
  let g (x : X) := f x-a
  let V := ∑ x, μ x * (g x)^2
  have hμp (x : X) : 0 < μ x := hm.trans_le (hμ x)
  have hz : (∑ x, μ x * g x) = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact sub_self a
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hμp i).le (sq_nonneg _)
  have henergy : (∑ x, μ x * (f x)^2) = a^2 + V := by
    have hg (x : X) : μ x * (f x)^2 = a^2*μ x + (2*a)*(μ x*g x) + μ x*(g x)^2 := by
      dsimp [g]
      ring
    simp_rw [hg]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hz, mul_zero, mul_one,
      add_zero, V]
  by_cases h0 : V = 0
  · have hg (x : X) : g x = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hμp i).le (sq_nonneg (g i)))).mp h0 x (Finset.mem_univ x)
      exact mul_self_eq_zero.mp (by
        simpa only [pow_two] using (mul_eq_zero.mp hs).resolve_left (hμp x).ne')
    have hr (x : X) : resample μ θ f x = a := by
      change a + θ * g x = a
      rw [hg, mul_zero, add_zero]
    simp only [hr, henergy, h0, add_zero, ← Finset.sum_mul, hmass, one_mul]
    rw [← pow_mul]
  · let b := √V
    let φ (x : X) := g x / b
    have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hV (Ne.symm h0))
    have hb₂ : b^2 = V := Real.sq_sqrt hV
    have hφ₁ : (∑ x, μ x * φ x) = 0 := by
      simp only [φ, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
    have hφ₂ : (∑ x, μ x * (φ x)^2) = 1 := by
      simp only [φ, div_pow, hb₂]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact mul_inv_cancel₀ h0
    obtain ⟨h3,h4⟩ := uniform_quartic_moments μ φ m θ hm hμ hθ hθm (by linarith) hφ₂
    have hcalc := oneSite_centered_quartic_bound μ φ a b θ hmass hφ₁ hφ₂ hθ hθs h3 h4
    have hr (x : X) : resample μ θ f x = a + θ*b*φ x := by
      change a + θ * g x = _
      dsimp only [φ]
      field_simp [hb.ne']
    simpa only [← hr, henergy, hb₂] using hcalc
theorem exists_uniform_resample_quartic (μ : X → ℝ) (hp : ∀ x, 0 < μ x)
    (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  classical
  have hu : (Finset.univ : Finset X).Nonempty := by
    by_contra! hh
    rw [hh, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ μ hu
  let θ := min (μ x) (1/4)
  have ht : 0 < θ := lt_min (hp x) (by norm_num)
  have hs : θ ≤ 1/4 := min_le_right _ _
  exact ⟨θ,ht,hs,resample_quartic_le μ (μ x) θ (hp x) (fun y => hx y (Finset.mem_univ y))
    hmass ht.le (min_le_left _ _) hs⟩
theorem exists_uniform_kernel_quartic [DecidableEq X] (μ : X → ℝ)
    (hp : ∀ x, 0 < μ x) (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (∑ y, kernel μ θ x y * f y)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθs,H⟩ := exists_uniform_resample_quartic μ hp hmass
  refine ⟨θ,hθ,by linarith,fun f => ?_⟩
  simpa only [kernel_apply] using H f
end FiniteAlphabetNoise
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical
noncomputable def ternaryWordPairMass (ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordNoise (ternaryNoiseKernel ℓ) q.1 q.2
noncomputable def independentTernaryWordPairMass {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordMass ternaryNoiseWeight q.2
theorem ternaryWordMass_nonneg {n : ℕ} (x : Fin n → Fin 3) :
    0 ≤ tensorWordMass ternaryNoiseWeight x :=
  Finset.prod_nonneg fun _ _ => by norm_num [ternaryNoiseWeight]
theorem ternaryWordMass_total (n : ℕ) :
    (∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x) = 1 := by
  unfold tensorWordMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => ternaryNoiseWeight x)]
  have h : (∑ x : Fin 3, ternaryNoiseWeight x) = 1 := by norm_num [ternaryNoiseWeight]
  simp only [h, Finset.prod_const_one]
theorem ternaryWordPairMass_nonneg (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : 0 ≤ ternaryWordPairMass ℓ q := by
  apply mul_nonneg (ternaryWordMass_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold ternaryNoiseKernel
  apply add_nonneg
  · split <;> first | exact hℓ | exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr hℓ1) (by norm_num [ternaryNoiseWeight])
theorem qualitative_ternary_near_pair_transfer_on
    (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentTernaryWordPairMass)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨θ,hθ,hθ1,hq⟩ := FiniteAlphabetNoise.exists_uniform_kernel_quartic
    ternaryNoiseWeight (by intro x; norm_num [ternaryNoiseWeight]) (by norm_num [ternaryNoiseWeight])
  have hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2 := hq
  obtain ⟨C,hC,hsmall⟩ := exists_ternary_bucket_bound θ ℓ r hθ hθ1 hℓ hℓ1 hr hsite
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Fin 3
  let μ (x : X) := if G x then tensorWordMass ternaryNoiseWeight x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then ternaryWordPairMass ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← ternaryWordMass_total n]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [ternaryWordPairMass_nonneg ℓ hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hm : (∑ x, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    have hh' :
        (∑ x : X, ∑ y : X, if (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) then
          tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel ℓ) x y else 0) ≤
          C * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) *
            √(∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) +
          r * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) := by
      convert hh using 1
      · apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases he : (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) <;> simp [he]
      · congr 2 <;> first
        | (apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
        | (congr 1; apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
    rw [hm] at hh'
    convert hh' using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,ternaryWordPairMass]
  have hne : ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) := by
    apply hnear.trans_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : G z.1 ∧ G z.2 <;> by_cases hd : ‖f z.1 - f z.2‖ ≤ D <;>
      simp [ν,hg,hd]
  apply (H f μ ν r hμ hμ1 hν hr.le le_rfl hlocal hne).trans_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgx : G z.1 <;> by_cases hgy : G z.2 <;>
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentTernaryWordPairMass]
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical
theorem qualitative_ternary_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then
          tensorWordMass ternaryNoiseWeight b else 0 := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_near_pair_transfer_on ℓ D ε hℓ hℓ1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  exact exists_center_of_independent_close (tensorWordMass ternaryNoiseWeight) G
    (fun x y => ‖f x-f y‖ ≤ R) δ ternaryWordMass_nonneg (ternaryWordMass_total n).le
    hδ (H n f G hnear)
theorem ternaryNoiseKernel_total (ℓ : ℝ) (x : Fin 3) :
    (∑ y, ternaryNoiseKernel ℓ x y) = 1 := by
  unfold ternaryNoiseKernel
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x), ← Finset.mul_sum]
  have h : (∑ y : Fin 3, ternaryNoiseWeight y) = 1 := by norm_num [ternaryNoiseWeight]
  rw [h]
  ring
theorem ternaryWordNoise_total (ℓ : ℝ) {n : ℕ} (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel ℓ) x y) = 1 := by
  unfold tensorWordNoise
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel ℓ (x i) y)]
  simp only [ternaryNoiseKernel_total,Finset.prod_const_one]
theorem ternaryWordPairMass_total (ℓ : ℝ) (n : ℕ) :
    (∑ q : (Fin n → Fin 3) × (Fin n → Fin 3), ternaryWordPairMass ℓ q) = 1 := by
  unfold ternaryWordPairMass
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ternaryWordNoise_total, mul_one]
  exact ternaryWordMass_total n
theorem ternaryWordPair_event_le_one (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (P : ((Fin n → Fin 3) × (Fin n → Fin 3)) → Prop) :
    finitePairEventMass (ternaryWordPairMass ℓ) P ≤ 1 := by
  unfold finitePairEventMass
  rw [← ternaryWordPairMass_total ℓ n]
  apply Finset.sum_le_sum
  intro q _
  by_cases h : P q <;> simp [h,ternaryWordPairMass_nonneg ℓ hℓ hℓ1 q]
theorem mean_le_mass_of_half_threshold {P : Type*} [Fintype P]
    (μ Q : P → ℝ) (ε : ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμ1 : ∑ p, μ p = 1)
    (hε : 0 ≤ ε) (hQ : ∀ p, Q p ≤ 1) (hmean : ε ≤ ∑ p, μ p * Q p) :
    ε/2 ≤ ∑ p, if ε/2 ≤ Q p then μ p else 0 := by
  have H : (∑ p, μ p * Q p) ≤
      (∑ p, if ε/2 ≤ Q p then μ p else 0) + ε/2 := by
    calc
      _ ≤ ∑ p, ((if ε/2 ≤ Q p then μ p else 0) + μ p * (ε/2)) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : ε/2 ≤ Q p
        · rw [if_pos h]
          have h1 := mul_le_mul_of_nonneg_left (hQ p) (hμ p)
          have h2 : 0 ≤ μ p * (ε/2) := mul_nonneg (hμ p) (by positivity)
          linarith
        · rw [if_neg h, zero_add]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ p)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul]
  linarith
noncomputable def ternaryGoodNearMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (ℓ D : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop) : ℝ :=
  finitePairEventMass (ternaryWordPairMass ℓ)
    (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D)
noncomputable def ternaryGoodBallMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (R : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop)
    (a : Fin n → Fin 3) : ℝ :=
  ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then tensorWordMass ternaryNoiseWeight b else 0
theorem qualitative_ternary_family_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {P E : Type} [Fintype P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : P → ℕ) (μ : P → ℝ) (f : (p : P) → (Fin (n p) → Fin 3) → E)
        (G : (p : P) → (Fin (n p) → Fin 3) → Prop),
        (∀ p, 0 ≤ μ p) → (∑ p, μ p = 1) →
        ε ≤ (∑ p, μ p * ternaryGoodNearMass ℓ D (f p) (G p)) →
        (ε/2 ≤ ∑ p, if ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) then μ p else 0) ∧
        (∀ p, ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) →
          ∃ a, G p a ∧ δ ≤ ternaryGoodBallMass R (f p) (G p) a) := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_good_center ℓ D (ε/2) hℓ hℓ1 (by positivity)
  refine ⟨R,hR,δ,hδ,?_⟩
  intro P E _ _ _ _ _ _ n μ f G hμ hμ1 hmean
  constructor
  · exact mean_le_mass_of_half_threshold μ _ ε hμ hμ1 hε.le
      (fun p => ternaryWordPair_event_le_one ℓ hℓ hℓ1.le _) hmean
  · intro p hp
    exact H (n p) (f p) (G p) hp
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical
abbrev Exterior {I : Type*} (m : I → Bool) := {i : I // ¬m i = true}
noncomputable def exteriorWordToFin {I : Type*} [Fintype I] (m : I → Bool) :
    (Exterior m → Letter) ≃ (Fin (Fintype.card (Exterior m)) → Letter) :=
  wordReindex (Fintype.equivFin (Exterior m))
theorem exteriorPairMass_reindex {I : Type*} [Fintype I]
    (ρ : ℝ) (m : I → Bool) (x y : Exterior m → Letter) :
    ((∏ i, ternaryNoiseWeight (x i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) =
      ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m x,exteriorWordToFin m y) := by
  let e := Fintype.equivFin (Exterior m)
  unfold ternaryWordPairMass tensorWordMass tensorWordNoise
  congr 1
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseWeight (x i) = ternaryNoiseWeight (x (e.symm (e i)))
    rw [e.symm_apply_apply]
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseKernel (noiseKeep ρ) (x i) (y i) =
      ternaryNoiseKernel (noiseKeep ρ) (x (e.symm (e i))) (y (e.symm (e i)))
    rw [e.symm_apply_apply]
theorem exteriorPair_expectation_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (m : I → Bool) (F : (Exterior m → Letter) × (Exterior m → Letter) → ℝ) :
    (∑ x : Exterior m → Letter, ∑ y : Exterior m → Letter,
      ((∏ i, ternaryNoiseWeight (x i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) * F (x,y)) =
      ∑ q, ternaryWordPairMass (noiseKeep ρ) q *
        F ((exteriorWordToFin m).symm q.1,(exteriorWordToFin m).symm q.2) := by
  rw [← Fintype.sum_prod_type (fun q : (Exterior m → Letter) × (Exterior m → Letter) =>
    ((∏ i, ternaryNoiseWeight (q.1 i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (q.1 i) (q.2 i))*F q)]
  apply Fintype.sum_equiv ((exteriorWordToFin m).prodCongr (exteriorWordToFin m))
  intro q
  change _ = ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m q.1,exteriorWordToFin m q.2) *
    F ((exteriorWordToFin m).symm (exteriorWordToFin m q.1),
      (exteriorWordToFin m).symm (exteriorWordToFin m q.2))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,exteriorPairMass_reindex]
theorem sourceWord_finExterior_event {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (E : (m : I → Bool) → (Exterior m → Letter) → (Exterior m → Letter) → Prop) :
    (∑ a : I → Source,
      if let o := optionAsRestriction (fun i => outcome (a i))
         E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2)
      then ∏ i, sourceMass ρ (a i) else 0) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        finitePairEventMass (ternaryWordPairMass (noiseKeep ρ))
          (fun q => E m ((exteriorWordToFin m).symm q.1) ((exteriorWordToFin m).symm q.2)) := by
  let F (o : BernoulliRestriction I (Letter × Letter)) : ℝ :=
    if E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2) then 1 else 0
  have hs := sourceWord_split_expectation ρ hρ hρ1 F
  calc
    _ = ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
          F (optionAsRestriction (fun i => outcome (a i))) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      split <;> simp
    _ = _ := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro m _
      have he := exteriorPair_expectation_reindex ρ m
        (fun xy => if E m xy.1 xy.2 then (1:ℝ) else 0)
      congr 1
      refine he.trans ?_
      unfold finitePairEventMass
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
end TernaryRestrictionPairLaw
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical
private theorem ite_same_dec {P : Prop} {R : Type*} (d₁ d₂ : Decidable P) (x y : R) :
    @ite R P d₁ x y = @ite R P d₂ x y :=
  congrArg (fun d => @ite R P d x y) (Subsingleton.elim d₁ d₂)
theorem source_exterior_cluster
    (ρ D ε : ℝ) (N : ℕ) (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (n : ℕ) (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → E)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L o.1 x j-L o.1 y k‖ ≤ D
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ m : Fin n → Bool,
        if ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter,
          if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
          then ∏ i, ternaryNoiseWeight (y i) else 0
        then bernoulliWordMass (ρ/2) m else 0 := by
  let e := ε/(N:ℝ)^2
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 0 < e := div_pos hε (sq_pos_of_pos hN')
  have hℓ := noiseKeep_mem ρ hρ hρ1
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_family_good_center (noiseKeep ρ) D e hℓ.1.le hℓ.2 he
  refine ⟨R,δ,hR,hδ,?_⟩
  intro E _ _ _ _ _ n L G hmean
  let X := (m : Fin n → Bool) × (Exterior m → Letter)
  let Z := Fin n → Source
  let out (z : Z) := optionAsRestriction (fun i => outcome (z i))
  let x (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).1⟩
  let y (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).2⟩
  let w (z : Z) : ℝ := ∏ i, sourceMass ρ (z i)
  let C (z : Z) (j k : Fin N) := ‖L (x z).1 (x z).2 j - L (y z).1 (y z).2 k‖ ≤ D
  let A (z : Z) := G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧ ∃ j k, C z j k
  have hw₀ (z : Z) : 0 ≤ w z := by
    apply Finset.prod_nonneg
    intro i _
    unfold sourceMass
    refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
    · cases (z i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
    · split
      · norm_num [ternaryNoiseWeight]
      · split <;> norm_num [ternaryNoiseWeight]
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w x y A N hN C hw₀
    (fun z _ h j => by unfold C; rw [h,sub_self,norm_zero]; exact hD) (fun z h => h.2.2)
  have hsuccess : e ≤ ∑ z : Z, if G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧
      C z (pick (x z)) (pick (y z)) then w z else 0 := by
    have hmean' : ε ≤ ∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0 := by
      apply hmean.trans_eq
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _
    apply (div_le_div_of_nonneg_right hmean' (sq_nonneg (N:ℝ))).trans (hpick.trans _)
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick (x z)) (pick (y z))
    · rw [if_pos hz,if_pos ⟨hz.1.1,hz.1.2.1,hz.2⟩]
    · rw [if_neg hz]
      split
      · exact hw₀ z
      · exact le_rfl
  let F (m : Fin n → Bool) (a : Exterior m → Letter) := L m a (pick ⟨m,a⟩)
  let f (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := F m ((exteriorWordToFin m).symm a)
  let g (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := G m ((exteriorWordToFin m).symm a)
  have hSource := sourceWord_finExterior_event (I := Fin n) ρ hρ hρ1
    (fun m a b => G m a ∧ G m b ∧ ‖F m a - F m b‖ ≤ D)
  have hM : e ≤ ∑ m, bernoulliWordMass (ρ/2) m * ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m) :=
    hsuccess.trans_eq (Eq.trans (by
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _) hSource)
  have hμ0 : 0 ≤ ρ/2 := by positivity
  have hμ1 : ρ/2 ≤ 1 := by linarith
  obtain ⟨hmass,hball⟩ := H (fun m => Fintype.card (Exterior m)) (bernoulliWordMass (ρ/2)) f g
    (bernoulliWordMass_nonneg _ hμ0 hμ1) (bernoulliWordMass_total _) hM
  have heq : ε/(2*(N:ℝ)^2) = e/2 := by dsimp [e]; ring
  rw [heq]
  apply hmass.trans
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : e/2 ≤ ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m)
  · obtain ⟨a,ha,hma⟩ := hball m hm
    let am := (exteriorWordToFin m).symm a
    have ha' : G m am := ha
    have H' : δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖F m am - L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 := by
      apply hma.trans
      have Hre : ternaryGoodBallMass R (f m) (g m) a =
          ∑ y : Exterior m → Letter, if G m y ∧ ‖F m am - F m y‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0 := by
        unfold ternaryGoodBallMass
        refine Fintype.sum_equiv (exteriorWordToFin m).symm _ _ ?_
        intro b
        let c := (exteriorWordToFin m).symm b
        have hw : tensorWordMass ternaryNoiseWeight b = ∏ i, ternaryNoiseWeight (c i) := by
          unfold tensorWordMass
          exact Fintype.prod_equiv (Fintype.equivFin (Exterior m)).symm _ _ (fun i => by
            simp [ternaryNoiseWeight])
        by_cases hc : G m c ∧ ‖F m am - F m c‖ ≤ R
        · rw [if_pos (show g m b ∧ ‖f m a-f m b‖ ≤ R from hc),
            if_pos (show G m c ∧ ‖F m am-F m c‖ ≤ R from hc),hw]
        · rw [if_neg (show ¬(g m b ∧ ‖f m a-f m b‖ ≤ R) from hc),
            if_neg (show ¬(G m c ∧ ‖F m am-F m c‖ ≤ R) from hc)]
      rw [Hre]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : G m y ∧ ‖F m am - F m y‖ ≤ R
      · rw [if_pos hy, if_pos
          (show G m y ∧ ∃ k, ‖F m am-L m y k‖ ≤ R from ⟨hy.1,pick ⟨m,y⟩,hy.2⟩)]
      · rw [if_neg hy]
        split
        · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
        · exact le_rfl
    rw [if_pos hm]
    exact le_of_eq (if_pos
      (show ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 from ⟨am,pick ⟨m,am⟩,ha',H'⟩)).symm
  · rw [if_neg hm]
    split
    · exact bernoulliWordMass_nonneg _ hμ0 hμ1 m
    · exact le_rfl
end TernaryRestrictionPairLaw
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw
def maskExteriorIndices {I : Type*} [Fintype I] (a : I → Bool) :
    {i : I // i ∉ maskFinset a} ≃ Exterior a :=
  Equiv.subtypeEquivRight (fun i => by simp [maskFinset])
def maskExteriorWord {I S : Type*} [Fintype I] (a : I → Bool) :
    (Exterior a → S) ≃ ({i : I // i ∉ maskFinset a} → S) :=
  (wordReindex (maskExteriorIndices a)).symm
noncomputable def projectedPhase {I S : Type*} [Fintype I]
    (σ : S) (a : I → Bool) (P : UnitPhaseWord I S) : PhaseVector (I × S) :=
  WithLp.toLp 2 (fun i => if a i.1 then canonicalPhase σ (P.val i.1) i.2 else 0)
theorem projectedPhase_dist_sq {I S : Type*} [Fintype I] [Fintype S]
    (σ : S) (a : I → Bool) (P Q : UnitPhaseWord I S) :
    ‖projectedPhase σ a P-projectedPhase σ a Q‖^2 =
      maskedPhaseDistance (maskFinset a) σ P.val Q.val := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  unfold maskedPhaseDistance
  rw [maskFinset,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = true
  · simp only [hi,ite_true]
    apply Finset.sum_congr rfl
    intro s _
    change ‖(if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0)‖^2 = _
    simp only [hi,ite_true]
  · simp only [hi,ite_false]
    apply Finset.sum_eq_zero
    intro s _
    change ‖((if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0))‖^2 = 0
    simp [hi]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical WeightedWitnessNet
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
theorem exists_frequent_phase_net (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (ε K R q : ℝ) (N : ℕ)
    (L : ({i : I // i ∉ m} → S) → Finset (UnitPhaseWord I S))
    (hw : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hq : 0 < q) (hN : ∀ z, (L z).card ≤ N)
    (hL : ∀ z (P : UnitPhaseWord I S), ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
      ∃ Q ∈ L z, maskedPhaseDistance m σ P.val Q.val ≤ R) :
    ∃ C : Finset (UnitPhaseWord I S), (C.card : ℝ) ≤ (N:ℝ)/q ∧
      (∀ P ∈ C, q ≤ frequentPhaseMass m σ w f P.val ε K) ∧
      ∀ P : UnitPhaseWord I S, q ≤ frequentPhaseMass m σ w f P.val ε K →
        ∃ Q ∈ C, maskedPhaseDistance m σ P.val Q.val ≤ 8*(K+R) := by
  let Z := {i : I // i ∉ m} → S
  let μ (z : Z) : ℝ := ∏ i, w i.val (z i)
  have hμ (z : Z) : 0 ≤ μ z := Finset.prod_nonneg fun i _ => hw i.val (z i)
  have hμ1 : ∑ z : Z, μ z = 1 := wordProductMass_total (fun i : {i : I // i ∉ m} => w i.val) (fun i => hw1 i.val)
  let dummy : UnitPhaseWord I S := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist L dummy N hN
  let U := UnitPhaseWord I S
  let d (P Q : U) := maskedPhaseDistance m σ P.val Q.val
  let r := 2*(K+R)
  let T := {P : U // q ≤ frequentPhaseMass m σ w f P.val ε K}
  let Tw (z : Z × Fin N) := μ z.1
  let Ss (P : T) := witnessSet (fun Q (z : Z × Fin N) => (L z.1).Nonempty ∧ d Q (l z.1 z.2) ≤ r) P.val
  have cap : ∑ z, Tw z ≤ (N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Tw,nsmul_eq_mul,← Finset.mul_sum,hμ1]
  have Hcap (P : T) :
      frequentPhaseMass m σ w f P.val.val ε K ≤ finiteSubsetMass Tw (Ss P) := by
    unfold frequentPhaseMass finiteSubsetMass
    simp only [Ss,witnessSet,Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧ d P.val Q ≤ K
    · obtain ⟨Q,hQc,hQd⟩ := hz
      obtain ⟨A,hA,hR⟩ := hL z Q hQc
      obtain ⟨hLz,j,hj⟩ := (hl z A).mp hA
      have hD := maskedPhaseDistance_triangle m σ P.val.val A.val Q.val
      rw [maskedPhaseDistance_symm m σ A.val Q.val] at hD
      have hr : d P.val (l z j) ≤ r := by rw [hj]; change _ ≤ 2*(K+R); linarith
      have H := Finset.single_le_sum (f := fun i : Fin N =>
        if (L z).Nonempty ∧ d P.val (l z i) ≤ r then μ z else 0)
        (fun i _ => by split <;> simp [hμ]) (Finset.mem_univ j)
      have hgood : ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := ⟨Q,hQc,hQd⟩
      rw [if_pos hgood]
      simpa [Tw,hLz,hr,μ] using H
    · have hn : ¬ ∃ Q : U, ε ≤ phaseSliceScore (fun i => i ∈ m) w f Q.val z ∧
          maskedPhaseDistance m σ P.val.val Q.val ≤ K := hz
      rw [if_neg hn]
      exact Finset.sum_nonneg fun i _ => by split <;> simp [Tw,hμ]
  obtain ⟨c,hc,_,hcover⟩ := exists_maximal_witness_net Tw Ss q (N:ℝ)
    (fun z => hμ z.1) hq cap
  let e : T ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c.map e,by simpa using hc,?_,?_⟩
  · intro P hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hp
    exact b.property
  · intro P hp
    let P' : T := ⟨P,hp⟩
    obtain ⟨b,hb,z,hza,hzb⟩ := hcover P' (hp.trans (Hcap P'))
    simp only [Ss,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
    refine ⟨b.val, Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    have H := maskedPhaseDistance_triangle m σ P.val b.val.val (l z.1 z.2).val
    have H' := H.trans (show 2*(d P (l z.1 z.2)+d b.val (l z.1 z.2)) ≤ 2*(r+r) by
      linarith [hza.2,hzb.2])
    dsimp [r] at H'
    linarith
end Green17
end
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical TernaryRestrictionPairLaw
theorem source_exterior_frequent_phase (ρ B ε : ℝ) (N : ℕ) (hN : 0 < N)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧
    ∀ (n : ℕ) (η : ℝ) (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
      (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → UnitPhaseWord (Fin n) Letter)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      (∀ m x, G m x → ∀ j, η ≤ phaseSliceScore (fun i => i ∈ maskFinset m)
        (fun _ => ternaryNoiseWeight) f (L m x j).val (maskExteriorWord m x)) →
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k,
             maskedPhaseDistance (maskFinset o.1) σ (L o.1 x j).val (L o.1 y k).val ≤ B
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ a : Fin n → Bool,
        if ∃ P : UnitPhaseWord (Fin n) Letter,
          q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val η K
        then bernoulliWordMass (ρ/2) a else 0 := by
  obtain ⟨R,q,hR,hq,H⟩ := source_exterior_cluster ρ (√B) ε N hN hρ hρ1 (Real.sqrt_nonneg _) hε
  refine ⟨R^2,q,sq_nonneg _,hq,?_⟩
  intro n η σ f L G hcorr hmass
  let E := PhaseVector (Fin n × Fin 3)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let L' (m : Fin n → Bool) (x : Exterior m → Letter) (j : Fin N) : E :=
    projectedPhase σ m (L m x j)
  have heq (m : Fin n → Bool) (x y : Exterior m → Letter) (j k : Fin N) :
      ‖L' m x j - L' m y k‖ ≤ √B ↔
        maskedPhaseDistance (maskFinset m) σ (L m x j).val (L m y k).val ≤ B := by
    rw [Real.le_sqrt (norm_nonneg _) hB, projectedPhase_dist_sq]
  have hmass' : ε ≤ ∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L' o.1 x j-L' o.1 y k‖ ≤ √B
        then ∏ i, sourceMass ρ (a i) else 0 := by
    simpa only [heq] using hmass
  have hh := H n L' G hmass'
  refine hh.trans ?_
  apply Finset.sum_le_sum
  intro m _
  let P₀ := ∃ x j, G m x ∧ q ≤ ∑ y : Exterior m → Letter,
    if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R then ∏ i, ternaryNoiseWeight (y i) else 0
  let P₁ := ∃ P : UnitPhaseWord (Fin n) Letter,
    q ≤ frequentPhaseMass (maskFinset m) σ (fun _ => ternaryNoiseWeight) f P.val η (R^2)
  have Hp : P₀ → P₁ := by
    rintro ⟨x,j,hx,hnear⟩
    refine ⟨L m x j,hnear.trans ?_⟩
    let u := maskExteriorWord (S := Letter) m
    have hRe :
        (∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0) =
          ∑ z : {i : Fin n // i ∉ maskFinset m} → Letter,
            if G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (z i) else 0 := by
      refine Fintype.sum_equiv u _ _ ?_
      intro y
      rw [Equiv.symm_apply_apply]
      refine @ite_congr _ _ _ _ _ _ _ _ _ rfl ?_ (fun _ => rfl)
      intro _
      exact Fintype.prod_equiv (maskExteriorIndices m).symm _ _ (fun i => rfl)
    rw [hRe]
    unfold frequentPhaseMass
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
    · obtain ⟨hG,k,hk⟩ := hz
      have hc := hcorr m (u.symm z) hG k
      have hdist := pow_le_pow_left₀ (norm_nonneg _) hk 2
      rw [projectedPhase_dist_sq] at hdist
      have hh' : ∃ Q : UnitPhaseWord (Fin n) Letter,
          η ≤ phaseSliceScore (fun i => i ∈ maskFinset m) (fun _ => ternaryNoiseWeight) f Q.val z ∧
            maskedPhaseDistance (maskFinset m) σ (L m x j).val Q.val ≤ R^2 := by
        refine ⟨L m (u.symm z) k, ?_, hdist⟩
        exact (u.apply_symm_apply z) ▸ hc
      rw [if_pos (show G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
        from ⟨hG,k,hk⟩),if_pos hh']
    · rw [if_neg hz]
      split
      · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
      · exact le_rfl
  by_cases h : P₀
  · rw [if_pos h,if_pos (Hp h)]
  · rw [if_neg h]
    split
    · exact bernoulliWordMass_nonneg _ (by positivity) (by linarith) m
    · exact le_rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw
theorem phaseSliceScore_bool_eq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (z : Exterior a → S) :
    phaseSliceScore (fun i => a i = true) w f P z =
      phaseSliceScore (fun i => i ∈ maskFinset a) w f P (maskExteriorWord a z) := by
  have h (i : I) : a i = true ↔ i ∈ maskFinset a := by simp [maskFinset]
  have e := phaseSliceScore_congr_restrict (fun i => a i = true) (fun i => i ∈ maskFinset a) h w f P z
  refine e.trans ?_
  congr 1
theorem boolSection_unitOverlap_exists {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (z : Exterior a → S) (τ : ℝ) :
    hasWordUnitPhaseOverlap (fun i : {i : I // a i = true} => w i.val)
      (maskSlice (fun i => a i = true) f z) τ ↔
        ∃ P : UnitPhaseWord I S, τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val
          (maskExteriorWord a z) := by
  constructor
  · rintro ⟨P,hP,hc⟩
    let Q (i : I) (s : S) := if hi : a i = true then P ⟨i,hi⟩ s else 1
    have hQ (i : I) (s : S) : ‖Q i s‖ = 1 := by
      unfold Q
      split
      · exact hP _ _
      · exact norm_one
    refine ⟨⟨Q,hQ⟩,?_⟩
    rw [← phaseSliceScore_bool_eq]
    unfold phaseSliceScore
    have he : (fun i : {i : I // a i = true} => Q i.val) = P := by
      funext i s
      simp [Q, i.property]
    simpa only [he] using hc
  · rintro ⟨P,hc⟩
    refine ⟨fun i => P.val i.val,fun i => P.property i.val,?_⟩
    rw [← phaseSliceScore_bool_eq] at hc
    exact hc
theorem local_unit_witness_mass_source {n : ℕ} (r τ : ℝ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ b : BernoulliRestriction (Fin n) (Fin 3),
      if hasWordUnitPhaseOverlap (fun i => symUniform (I := Fin n) i.val)
        (maskSlice (fun i => b.1 i = true) f b.2) τ
      then bernoulliRestrictionMass r symUniform b else 0) =
    ∑ a : Fin n → Bool, bernoulliWordMass r a *
      ∑ z : OldExterior a, uniformWord z *
        (if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
          τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
         then 1 else 0) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have h := boolSection_unitOverlap_exists a (symUniform (I := Fin n)) f z τ
  by_cases he : ∃ P : UnitPhaseWord (Fin n) (Fin 3),
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
  · rw [if_pos (h.mpr he),if_pos he,mul_one]
    unfold bernoulliRestrictionMass uniformWord
    rfl
  · rw [if_neg (fun hv => he (h.mp hv)),if_neg he,mul_zero,mul_zero]
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical FairChildMaskLaw
theorem frequentPhaseMass_of_near {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (m : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P Q : I → S → ℂ) (ε K D : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hD : maskedPhaseDistance m σ P Q ≤ D) :
    frequentPhaseMass m σ w f Q ε K ≤
      frequentPhaseMass m σ w f P ε (2*(D+K)) := by
  unfold frequentPhaseMass
  apply Finset.sum_le_sum
  intro a _
  let H (R : UnitPhaseWord I S) := ε ≤ phaseSliceScore (fun i => i ∈ m) w f R.val a
  by_cases ha : ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K
  · obtain ⟨R,hR,hd⟩ := ha
    have htri := maskedPhaseDistance_triangle m σ P R.val Q
    rw [maskedPhaseDistance_symm m σ R.val Q] at htri
    have h : maskedPhaseDistance m σ P R.val ≤ 2*(D+K) := by linarith
    rw [if_pos (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ Q R.val ≤ K from ⟨R,hR,hd⟩),
      if_pos (show ∃ R : UnitPhaseWord I S, H R ∧ maskedPhaseDistance m σ P R.val ≤ 2*(D+K) from ⟨R,hR,h⟩)]
  · rw [if_neg ha]
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (a i)
    · exact le_rfl
theorem global_frequent_phase_of_parents {S : Type} [Fintype S]
    (σ : S) (N : ℕ) (r ε τ q K R : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ),
    (∀ i s, 0 ≤ w i s) → (∀ i, ∑ s, w i s = 1) → (∀ x, ‖f x‖ ≤ 1) →
    (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → S),
      ∃ L : Finset (UnitPhaseWord (Fin n) S), L.card ≤ N ∧
        ∀ P : UnitPhaseWord (Fin n) S, τ/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ L, maskedPhaseDistance m σ P.val Q.val ≤ R) →
    (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) S,
      q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K then bernoulliWordMass r a else 0) →
    ∃ G : UnitPhaseWord (Fin n) S, (∀ i, G.val i σ = 1) ∧
      δ ≤ ∑ a : Fin n → Bool,
        if q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) C
        then bernoulliWordMass (childBias r) a else 0 := by
  let s := q*(τ/2)
  have hs : 0 < s := by positivity
  let N' := ⌈(N:ℝ)/s⌉₊ + 1
  have hN' : 0 < N' := by omega
  obtain ⟨C,δ,hδ,H⟩ := global_phase_choice_of_parent_lists σ N' hN' r ε (8*(K+R))
    hr hr1 hε (by positivity)
  refine ⟨2*(C+K),δ,hδ,?_⟩
  intro n w f hw hw1 hf hLoc hPa
  choose L hL using hLoc
  let W := Fin n → Bool
  let U := UnitPhaseWord (Fin n) S
  let d (a : W) (P : U) := frequentPhaseMass (maskFinset a) σ w f P.val (τ/2) K
  have hn (a : W) := exists_frequent_phase_net (maskFinset a) σ w f (τ/2) K R s N
    (L (maskFinset a)) hw hw1 hs (fun z => (hL _ z).1) (fun z => (hL _ z).2)
  choose A hA using hn
  have hCard (a : W) : (A a).card ≤ N' := by
    have he := (hA a).1.trans (Nat.le_ceil ((N:ℝ)/s))
    have he' : (A a).card ≤ ⌈(N:ℝ)/s⌉₊ := by exact_mod_cast he
    exact he'.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨l,hl⟩ := exists_slot_paddedShortlist A dummy N' hCard
  let Pa (a : W) := ∃ P : U, q ≤ frequentPhaseMass (maskFinset a) σ w f P.val τ K
  let Ch (a : W) := (A a).Nonempty
  have hW (p : W) (hp : Pa p) : ∃ P : U,
      ∀ a, childOf p a → Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ P.val (l a j).val ≤ 8*(K+R) := by
    obtain ⟨P,hP⟩ := hp
    refine ⟨P,?_⟩
    intro a ha
    have h := frequentPhaseMass_child (maskFinset p) (maskFinset a)
      (maskFinset_subset_of_child ha) σ w f P.val τ K hτ.le hw hw1 hf
    have hg : s ≤ d a P := (mul_le_mul_of_nonneg_right hP (by positivity)).trans h
    obtain ⟨Q,hQ,hDQ⟩ := (hA a).2.2 P hg
    obtain ⟨hCh,j,hj⟩ := (hl a Q).mp hQ
    exact ⟨hCh,j,by simpa [hj] using hDQ⟩
  obtain ⟨G,hG,hmass⟩ := H n Pa Ch l hPa hW
  refine ⟨G,hG,hmass.trans ?_⟩
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
  · obtain ⟨ha',j,hD⟩ := ha
    have hmem : l a j ∈ A a := (hl a _).mpr ⟨ha',j,rfl⟩
    have hh : s ≤ d a (l a j) := (hA a).2.1 _ hmem
    have hfq := frequentPhaseMass_of_near (maskFinset a) σ w f G.val (l a j).val (τ/2) K C hw hD
    have Hq : q*(τ/2) ≤ frequentPhaseMass (maskFinset a) σ w f G.val (τ/2) (2*(C+K)) :=
      hh.trans hfq
    rw [if_pos (show Ch a ∧ ∃ j, maskedPhaseDistance (maskFinset a) σ G.val (l a j).val ≤ C
      from ⟨ha',j,hD⟩),if_pos Hq]
  · rw [if_neg ha]
    split
    · have hp := childParameters r hr hr1
      exact bernoulliWordMass_nonneg _ hp.1.le hp.2.1.le a
    · exact le_rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
def bernoulliAtom (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
noncomputable def bernoulliWeight {I : Type*} [Fintype I] (p : I → ℝ)
    (u : I → Bool) : ℝ := ∏ i, bernoulliAtom (p i) (u i)
theorem bernoulliWeight_nonneg {I : Type*} [Fintype I] (p : I → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (u : I → Bool) :
    0 ≤ bernoulliWeight p u := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : u i
  · simpa [bernoulliAtom, h] using sub_nonneg.mpr (h1 i)
  · simpa [bernoulliAtom, h] using h0 i
theorem sum_bernoulliWeight {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ u : I → Bool, bernoulliWeight p u = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum]
  have h (i : I) : ∑ b : Bool, bernoulliAtom (p i) b = 1 := by
    simp [bernoulliAtom]
  simp only [h, Finset.prod_const_one]
theorem bernoulli_weighted_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (j : I) :
    ∑ u : I → Bool, (if u j then (1 : ℝ) else 0) * bernoulliWeight p u = p j := by
  let g : I → Bool → ℝ := fun i b =>
    (if i = j then (if b then (1 : ℝ) else 0) else 1) * bernoulliAtom (p i) b
  have hu (u : I → Bool) : (if u j then (1 : ℝ) else 0) * bernoulliWeight p u =
      ∏ i, g i (u i) := by
    dsimp [g, bernoulliWeight]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hij
      simp [hij]
  simp only [hu, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [g, bernoulliAtom]
  · intro i hij
    simp [g, hij, bernoulliAtom]
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FixedPhaseThinning
open Classical
theorem inner_scale_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q : A → ℂ) (c : ℂ) :
    finiteWeightedInner w f (fun a => c * q a) = star c * finiteWeightedInner w f q := by
  unfold finiteWeightedInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring
theorem inner_sub_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q r : A → ℂ) :
    finiteWeightedInner w f (fun a => q a - r a) =
      finiteWeightedInner w f q - finiteWeightedInner w f r := by
  simp only [finiteWeightedInner, star_sub, mul_sub, Finset.sum_sub_distrib]
theorem norm_inner_canonical_product {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : (J → S) → ℝ) (f : (J → S) → ℂ) (P : J → S → ℂ)
    (hP : ∀ i, ‖P i σ‖ = 1) :
    ‖finiteWeightedInner w f (fun x => ∏ i, canonicalPhase σ (P i) (x i))‖ =
      ‖finiteWeightedInner w f (wordProductTest P)‖ := by
  let c := ∏ i, star (P i σ)
  have hc : ‖c‖ = 1 := by simp [c, norm_prod,hP]
  have h : (fun x : J → S => ∏ i, canonicalPhase σ (P i) (x i)) =
      fun x => c * wordProductTest P x := by
    funext x
    simp only [canonicalPhase, Finset.prod_mul_distrib, c, wordProductTest, mul_comm]
  rw [h, inner_scale_right, norm_mul, norm_star, hc, one_mul]
theorem phase_overlap_transfer {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : J → S → ℝ) (f : (J → S) → ℂ)
    (P G : J → S → ℂ) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hclose : canonicalPhaseDistanceSq σ P G ≤ r^2) :
    let W := fun x : J → S => ∏ i, w i (x i)
    ‖finiteWeightedInner W f (wordProductTest P)‖ ≤
      ‖finiteWeightedInner W f (wordProductTest G)‖ + r := by
  dsimp only
  let W (x : J → S) := ∏ i, w i (x i)
  let P' (x : J → S) := ∏ i, canonicalPhase σ (P i) (x i)
  let G' (x : J → S) := ∏ i, canonicalPhase σ (G i) (x i)
  obtain ⟨c,hc,hD⟩ := canonicalPhase_product_distance_le σ w P G hw hw1 hP hG
  let PC (x : J → S) := c * P' x
  have hW (x : J → S) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i _
  have he : ∑ x, W x * ‖f x‖^2 ≤ 1 := by
    rw [← wordProductMass_total w hw1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hW x)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
  have hd : ‖finiteWeightedInner W f PC - finiteWeightedInner W f G'‖ ≤ r := by
    rw [← inner_sub_right]
    apply (sq_le_sq₀ (norm_nonneg _) hr).1
    have H := finiteWeightedInner_norm_sq_le_weightedSq W f (fun a => PC a - G' a) hW
    refine H.trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (sq_nonneg _)) he).trans ?_
    exact hD.trans hclose
  have hp : ‖finiteWeightedInner W f PC‖ = ‖finiteWeightedInner W f (wordProductTest P)‖ := by
    unfold PC
    rw [inner_scale_right,norm_mul,norm_star,hc,one_mul]
    exact norm_inner_canonical_product σ W f P (fun i => hP i σ)
  have hg : ‖finiteWeightedInner W f G'‖ = ‖finiteWeightedInner W f (wordProductTest G)‖ :=
    norm_inner_canonical_product σ W f G (fun i => hG i σ)
  rw [← hp, ← hg]
  let A := finiteWeightedInner W f PC
  let B := finiteWeightedInner W f G'
  calc
    ‖A‖ = ‖B+(A-B)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B‖ + ‖A-B‖ := norm_add_le _ _
    _ ≤ ‖B‖ + r := add_le_add_right hd _
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
theorem phase_slice_transfer (k : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P G : I → S → ℂ) (z : {i : I // i ∉ k} → S) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hd : maskedPhaseDistance k σ P G ≤ r^2) :
    phaseSliceScore (fun i => i ∈ k) w f P z ≤
      phaseSliceScore (fun i => i ∈ k) w f G z + r := by
  let J := {i : I // i ∈ k}
  let : Fintype J := Subtype.fintype (fun i => i ∈ k)
  have hD : canonicalPhaseDistanceSq σ (fun i : J => P i.val) (fun i : J => G i.val) =
      maskedPhaseDistance k σ P G := by
    unfold canonicalPhaseDistanceSq maskedPhaseDistance
    convert Finset.sum_coe_sort k (fun i => ∑ a, ‖canonicalPhase σ (P i) a -
      canonicalPhase σ (G i) a‖^2) using 1
    congr 1
    exact congrArg (fun h : Fintype J => @Finset.univ J h) (Subsingleton.elim _ _)
  unfold phaseSliceScore
  exact phase_overlap_transfer σ (fun i : J => w i.val) (maskSlice (fun i => i ∈ k) f z)
    (fun i => P i.val) (fun i => G i.val) r (fun i => hw i.val) (fun i => hw1 i.val)
    (fun _ => hf _) (fun i => hP i.val) (fun i => hG i.val) hr (hD.trans_le hd)
def thinMask (m : Finset I) (b : m → Bool) : Finset I :=
  (Finset.univ.filter fun i => b i = true).image Subtype.val
omit [Fintype I] in
theorem thinMask_subset (m : Finset I) (b : m → Bool) : thinMask m b ⊆ m := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,_,rfl⟩
  exact j.property
omit [Fintype I] in
theorem thinMask_distance_eq (m : Finset I) (b : m → Bool) (σ : S)
    (P G : I → S → ℂ) :
    maskedPhaseDistance (thinMask m b) σ P G =
      ∑ i : m, if b i then ∑ s, ‖canonicalPhase σ (P i.val) s -
        canonicalPhase σ (G i.val) s‖^2 else 0 := by
  unfold maskedPhaseDistance thinMask
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]
omit [Fintype I] in
theorem thinMask_distance_mean (m : Finset I) (σ : S) (P G : I → S → ℂ) (γ : ℝ) :
    (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) = γ * maskedPhaseDistance m σ P G := by
  let d (i : I) : ℝ := ∑ s, ‖canonicalPhase σ (P i) s - canonicalPhase σ (G i) s‖^2
  change _ = γ * ∑ i ∈ m, d i
  rw [← Finset.sum_coe_sort m d, Finset.mul_sum]
  simp_rw [thinMask_distance_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have H (b : m → Bool) : bernoulliWeight (fun _ => γ) b *
      (if b i then d i.val else 0) =
      ((if b i then (1:ℝ) else 0) * bernoulliWeight (fun _ => γ) b) * d i.val := by
    cases b i <;> simp [mul_comm]
  change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
    (if b i then d i.val else 0)) = _
  simp_rw [H]
  rw [← Finset.sum_mul, bernoulli_weighted_indicator]
noncomputable def freshPhaseMass (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) : ℝ :=
  letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  ∑ b : {i : ↥m // i.val ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
    then ∏ i, w i.val.val (b i) else 0
theorem freshPhaseMass_nonneg (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) (hw : ∀ i s, 0 ≤ w i s) :
    0 ≤ freshPhaseMass m k w f G a ε := by
  unfold freshPhaseMass
  apply Finset.sum_nonneg
  intro b _
  split
  · exact Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  · exact le_rfl
theorem freshPhaseMass_le (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance k σ P G ≤ (ε/4)^2) :
    ε/2 ≤ freshPhaseMass m k w f G a (ε/4) := by
  let : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  have H := nested_phase_persistence m k hkm w f P a ε hε hw hw1 hf hP hcor
  unfold freshPhaseMass
  refine H.trans (Finset.sum_le_sum ?_)
  intro b _
  let z := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ := ∏ i, w i.val.val (b i)
  have hμ : 0 ≤ μ := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  change (if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z then μ else 0) ≤
    if ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z then μ else 0
  by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z
  · have H' := phase_slice_transfer k σ w f P G z (ε/4) hw hw1 hf hP hG (by positivity) hd
    have hG' : ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z := by linarith
    rw [if_pos hb, if_pos hG']
  · rw [if_neg hb]
    split <;> first | exact hμ | exact le_rfl
theorem thin_fixed_phase_mass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance m σ P G ≤ K) (hγK : γ*K ≤ (ε/4)^2 / 2) :
    ε/4 ≤ ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      freshPhaseMass m (thinMask m b) w f G a (ε/4) := by
  let μ (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let D (b : m → Bool) := maskedPhaseDistance (thinMask m b) σ P G
  let t := (ε/4)^2
  have hμ (b : m → Bool) : 0 ≤ μ b :=
    bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) b
  have hD (b : m → Bool) : 0 ≤ D b := by
    unfold D maskedPhaseDistance
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  have ht : 0 < t := by dsimp [t]; positivity
  have hmean : ∑ b, μ b * D b ≤ t/2 := by
    change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) ≤ _
    rw [thinMask_distance_mean]
    exact (mul_le_mul_of_nonneg_left hd hγ).trans hγK
  have hbad : (∑ b, if t < D b then μ b else 0) ≤ 1/2 := by
    have H := VoteGoodEdges.finite_markov_bound μ D t (t/2) hμ hD ht hmean
    convert H using 1
    field_simp [ht.ne']
  have htot : (∑ b, if D b ≤ t then μ b else 0) +
      (∑ b, if t < D b then μ b else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_bernoulliWeight (fun (_ : m) => γ)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : D b ≤ t
    · simp [h,not_lt_of_ge h,μ]
    · simp [h,lt_of_not_ge h,μ]
  have hmass : 1/2 ≤ ∑ b, if D b ≤ t then μ b else 0 := by linarith
  calc
    ε/4 = (ε/2) * (1/2) := by ring
    _ ≤ (ε/2) * (∑ b, if D b ≤ t then μ b else 0) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : D b ≤ t
      · rw [if_pos hb, mul_comm (ε/2)]
        exact mul_le_mul_of_nonneg_left
          (freshPhaseMass_le m (thinMask m b) (thinMask_subset m b) σ w f P G a ε hε.le
            hw hw1 hf hP hG hcor hb) (hμ b)
      · rw [if_neg hb, mul_zero]
        exact mul_nonneg (hμ b) (freshPhaseMass_nonneg _ _ w f G a _ hw)
noncomputable def phaseExteriorMass (k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) : ℝ :=
  ∑ z : {i : I // i ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
    then ∏ i, w i.val (z i) else 0
theorem sum_freshPhaseMass_eq (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) :
    (∑ a : {i : I // i ∉ m} → S, (∏ i, w i.val (a i)) *
      freshPhaseMass m k w f G a ε) = phaseExteriorMass k w f G ε := by
  let p (z : {i : I // i ∉ k} → S) := ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
  have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hkm h)
    w (fun z => if p z then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at H
  unfold freshPhaseMass phaseExteriorMass
  exact H
theorem frequentPhaseMass_thin_fixed (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hγK : γ*K ≤ (ε/4)^2 / 2) :
    frequentPhaseMass m σ w f G ε K * (ε/4) ≤
      ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
        phaseExteriorMass (thinMask m b) w f G (ε/4) := by
  let A := {i : I // i ∉ m} → S
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let T (a : A) := ∃ P : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a ∧ maskedPhaseDistance m σ G P.val ≤ K
  let F (a : A) (b : m → Bool) := freshPhaseMass m (thinMask m b) w f G a (ε/4)
  have h (a : A) : (if T a then ε/4 else 0) ≤ ∑ b, ν b * F a b := by
    by_cases hT : T a
    · rw [if_pos hT]
      obtain ⟨P,hP,hD⟩ := hT
      have same : maskedPhaseDistance m σ P.val G = maskedPhaseDistance m σ G P.val := by
        unfold maskedPhaseDistance
        simp only [norm_sub_rev]
      exact thin_fixed_phase_mass m σ w f P.val G a ε K γ hε hγ hγ1 hw hw1 hf
        P.property hG hP (same.trans_le hD) hγK
    · rw [if_neg hT]
      apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
        (freshPhaseMass_nonneg _ _ w f G a _ hw)
  calc
    _ = ∑ a : A, μ a * (if T a then ε/4 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : T a <;> simp [T,μ] at he ⊢
    _ ≤ ∑ a : A, μ a * ∑ b, ν b * F a b :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a)
        (Finset.prod_nonneg fun i _ => hw i.val (a i))
    _ = ∑ b, ν b * ∑ a : A, μ a * F a b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a : A, μ a * F a b) = phaseExteriorMass (thinMask m b) w f G (ε/4)
        from sum_freshPhaseMass_eq m (thinMask m b) (thinMask_subset m b) w f G (ε/4)]
theorem exists_positive_thinning_rate (ε K : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ γ*K ≤ (ε/4)^2/2 := by
  let M := max 1 K
  let t := (ε/4)^2/2
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0 < t := by dsimp [t]; positivity
  let γ := min 1 (t/M)
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos ht hM)
  refine ⟨γ,hγ,min_le_left ..,?_⟩
  calc
    γ*K ≤ γ*M := mul_le_mul_of_nonneg_left (le_max_right 1 K) hγ.le
    _ ≤ t := (le_div_iff₀ hM).mp (min_le_right _ _)
end FixedPhaseThinning
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical FixedPhaseThinning
theorem thinMask_eq_and {n : ℕ} (a b : Fin n → Bool) :
    thinMask (maskFinset a) (fun i => b i.val) = maskFinset (fun i => a i && b i) := by
  ext i
  simp only [thinMask,maskFinset,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Finset.mem_filter.mp j.property).2,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
private theorem bit_and_push (p q : ℝ) (x : Bool) :
    (∑ a : Bool × Bool, if (a.1 && a.2) = x
      then bernoulliBitMass p a.1 * bernoulliBitMass q a.2 else 0) =
      bernoulliBitMass (p*q) x := by
  cases x <;> simp [Fintype.sum_prod_type,bernoulliBitMass] <;> ring
theorem phase_thin_mask_expectation {n : ℕ} (p q : ℝ) (F : Finset (Fin n) → ℝ) :
    (∑ a : Fin n → Bool, bernoulliWordMass p a *
        ∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b *
          F (thinMask (maskFinset a) b)) =
      ∑ c : Fin n → Bool, bernoulliWordMass (p*q) c * F (maskFinset c) := by
  have hq : ∑ b : Bool, bernoulliBitMass q b = 1 := by simp [bernoulliBitMass]
  have h (a : Fin n → Bool) :
      (∑ b : maskFinset a → Bool, bernoulliWeight (fun _ => q) b * F (thinMask (maskFinset a) b)) =
        ∑ b : Fin n → Bool, bernoulliWordMass q b * F (maskFinset (fun i => a i && b i)) := by
    symm
    have H := productWord_sum_marginal (fun i => i ∈ maskFinset a)
      (fun _ => bernoulliBitMass q) (fun _ => hq) (fun b => F (thinMask (maskFinset a) b))
    calc
      _ = ∑ b : Fin n → Bool, (∏ i, bernoulliBitMass q (b i)) *
          F (thinMask (maskFinset a) (fun i => b i.val)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [thinMask_eq_and]
        rfl
      _ = _ := H.trans (by
        apply Finset.sum_congr
        · ext i
          simp
        · intro b _
          unfold bernoulliWeight
          congr 2
          ext i
          simp)
  simp_rw [h, Finset.mul_sum]
  let W (z : Bool × Bool) := bernoulliBitMass p z.1 * bernoulliBitMass q z.2
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  calc
    _ = ∑ z : Fin n → Bool × Bool, (∏ i, W (z i)) *
        F (maskFinset (fun i => (z i).1 && (z i).2)) := by
      rw [← Fintype.sum_prod_type (fun z : (Fin n → Bool) × (Fin n → Bool) =>
        bernoulliWordMass p z.1 * (bernoulliWordMass q z.2 * F (maskFinset (fun i => z.1 i && z.2 i))))]
      apply Fintype.sum_equiv e
      intro z
      unfold bernoulliWordMass
      dsimp [e,W]
      rw [Finset.prod_mul_distrib]
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.symm_mk, Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [productWord_sum_pushforward (fun _ : Fin n => fun z : Bool × Bool => z.1 && z.2)
        (fun _ => W) (fun c => F (maskFinset c))]
      simp_rw [W,bit_and_push]
      rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace PhaseModulatedStability
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
noncomputable def modulate (f : (I → S) → ℂ) (G : I → S → ℂ) (x : I → S) : ℂ :=
  f x * star (wordProductTest G x)
noncomputable def exteriorMean (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (z : {i : I // i ∉ m} → S) : ℂ :=
  ∑ x : m → S, (maskWeight m w x : ℂ) * splitFn m f x z
noncomputable def exteriorEnergy (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) : ℝ :=
    ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * ‖exteriorMean m w f z‖^2
omit [Fintype S] in
theorem maskWords_split_product (m : Finset I) (G : I → S → ℂ)
    (x : m → S) (z : {i : I // i ∉ m} → S) :
    wordProductTest G ((maskWords m).symm (x,z)) =
      wordProductTest (fun i : m => G i.val) x * (∏ i, G i.val (z i)) := by
  unfold wordProductTest
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m)
    (fun i => G i ((maskWords m).symm (x,z) i))]
  congr 1 <;> exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by
    change G i.val (if h : i.val ∈ m then x ⟨i.val,h⟩ else z ⟨i.val,h⟩) = _
    simp [i.property])
theorem exteriorMean_modulate_norm (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (z : {i : I // i ∉ m} → S)
    (hG : ∀ i a, ‖G i a‖ = 1) :
    ‖exteriorMean m w (modulate f G) z‖ =
      phaseFreezeScore m w f G z := by
  let c := ∏ i, G i.val (z i)
  have hc : ‖c‖ = 1 := by simp [c,norm_prod,hG]
  have he : exteriorMean m w (modulate f G) z = star c *
      finiteWeightedInner (maskWeight m w) (freezeOutside m f z) (wordProductTest (fun i : m => G i.val)) := by
    unfold exteriorMean finiteWeightedInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change (maskWeight m w x : ℂ) * (f ((maskWords m).symm (x,z)) *
      star (wordProductTest G ((maskWords m).symm (x,z)))) = _
    rw [maskWords_split_product m G,star_mul]
    change _ = star c * ((maskWeight m w x : ℂ) *
      (f ((maskWords m).symm (x,z)) * star (wordProductTest (fun i : m => G i.val) x)))
    dsimp only [c]
    ring
  rw [he,norm_mul,norm_star,hc,one_mul,phaseFreezeScore]
theorem exteriorEnergy_modulate (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (hG : ∀ i a, ‖G i a‖ = 1) :
    exteriorEnergy m w (modulate f G) =
      ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z *
        (phaseSliceScore (fun i => i ∈ m) w f G z)^2 := by
  unfold exteriorEnergy
  simp only [exteriorMean_modulate_norm m w f G _ hG,phaseSliceScore_finite_eq]
noncomputable def fullWeight (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)
noncomputable def fixedCopyKernel (m : Finset I) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, if i ∈ m then w i (y i) else if x i = y i then 1 else 0
omit [Fintype S] in
theorem fixedCopyKernel_split (m : Finset I) (w : I → S → ℝ) (x y : I → S) :
    fixedCopyKernel m w x y =
      if (maskWords m x).2 = (maskWords m y).2 then maskWeight m w (maskWords m y).1 else 0 := by
  let F (i : I) : ℝ := if i ∈ m then w i (y i) else if x i = y i then 1 else 0
  change (∏ i, F i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ m) F]
  have h₁ : (∏ i : {i : I // i ∈ m}, F i.val) = maskWeight m w (maskWords m y).1 := by
    unfold maskWeight
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => by simp [F, i.property,maskWords])
  have h₂ : (∏ i : {i : I // i ∉ m}, F i.val) =
      if (maskWords m x).2 = (maskWords m y).2 then 1 else 0 := by
    by_cases h : (maskWords m x).2 = (maskWords m y).2
    · simp only [h, ite_true]
      apply Finset.prod_eq_one
      intro i _
      have hi := congrFun h i
      change x i.val = y i.val at hi
      simp [F,i.property,hi]
    · rw [if_neg h]
      simp only [funext_iff, not_forall] at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change x i.val ≠ y i.val at hi
      simp [F,i.property,hi]
  calc
    _ = maskWeight m w (maskWords m y).1 *
        (if (maskWords m x).2 = (maskWords m y).2 then 1 else 0) := by
      congr 1
      · exact (Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)).trans h₁
    _ = _ := by split <;> simp
theorem exteriorEnergy_eq_fixedCopy (m : Finset I) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (exteriorEnergy m w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  let X := ↥m → S
  let Z := {i : I // i ∉ m} → S
  let e := maskWords (S := S) m
  let wx := maskWeight m w
  let wz := outsideWeight m w
  let G := splitFn m g
  let F (x y : I → S) : ℂ :=
    ((fullWeight w x * fixedCopyKernel m w x y : ℝ) : ℂ) * (g x * star (g y))
  have hf (a b : X × Z) :
      F (e.symm a) (e.symm b) =
        if a.2 = b.2 then ((wx a.1 * wz a.2 * wx b.1 : ℝ) : ℂ) *
          (G a.1 a.2 * star (G b.1 b.2)) else 0 := by
    have hW := maskWords_product_weight m w (e.symm a)
    change wx (e (e.symm a)).1 * wz (e (e.symm a)).2 = fullWeight w (e.symm a) at hW
    rw [Equiv.apply_symm_apply] at hW
    unfold F
    rw [← hW, fixedCopyKernel_split, show maskWords m (e.symm a) = a from e.apply_symm_apply a,
      show maskWords m (e.symm b) = b from e.apply_symm_apply b]
    rcases a with ⟨a,z⟩
    rcases b with ⟨b,z'⟩
    change _ = if z = z' then _ else _
    by_cases h : z = z'
    · subst z'
      simp [G,splitFn,e,wx]
    · simp [h]
  change _ = ∑ x, ∑ y, F x y
  trans (∑ a : X × Z, ∑ b : X × Z, F (e.symm a) (e.symm b))
  · simp only [hf]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hs (x y : X) (z : Z) :
        (∑ z' : Z, if z = z' then ((wx x * wz z * wx y : ℝ) : ℂ) *
          (G x z * star (G y z')) else 0) =
        ((wx x * wz z * wx y : ℝ) : ℂ) * (G x z * star (G y z)) := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'
        simp [Ne.symm hz']
      · simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    unfold exteriorEnergy exteriorMean
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro z _
    let H (x : X) : ℂ := (wx x : ℂ) * G x z
    have hself : ((‖∑ x, H x‖^2 : ℝ) : ℂ) = (∑ x, H x) * star (∑ x, H x) := by
      rw [Complex.sq_norm]
      exact (Complex.mul_conj (∑ x, H x)).symm
    change (wz z : ℂ) * ((‖∑ x, H x‖ ^ 2 : ℝ) : ℂ) = _
    rw [hself,star_sum,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [H, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · symm
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    simp
omit [Fintype S] in
def boolMask (b : I → Bool) : Finset I := Finset.univ.filter fun i => b i = true
noncomputable def mixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) : ℝ :=
  ∏ i, ((if x i = y i then (1-κ) else 0) + κ * w i (y i))
omit [Fintype S] in
theorem average_fixedCopyKernel (κ : ℝ) (w : I → S → ℝ) (x y : I → S) :
    (∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y) =
      mixedCopyKernel κ w x y := by
  let H (i : I) (b : Bool) := bernoulliAtom κ b *
    (if b = true then w i (y i) else if x i = y i then 1 else 0)
  have h (b : I → Bool) :
      bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y =
      ∏ i, H i (b i) := by
    rw [bernoulliWeight,fixedCopyKernel,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [H,boolMask]
  simp_rw [h]
  rw [← Fintype.prod_sum H]
  unfold mixedCopyKernel
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : x i = y i <;> simp [H,bernoulliAtom,hh,mul_comm,add_comm]
noncomputable def averagedExteriorEnergy (κ : ℝ) (w : I → S → ℝ)
    (g : (I → S) → ℂ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b * exteriorEnergy (boolMask b) w g
theorem averagedExteriorEnergy_eq_noise (κ : ℝ) (w : I → S → ℝ) (g : (I → S) → ℂ) :
    (averagedExteriorEnergy κ w g : ℂ) =
      ∑ x : I → S, ∑ y : I → S,
        ((fullWeight w x * mixedCopyKernel κ w x y : ℝ) : ℂ) * (g x * star (g y)) := by
  unfold averagedExteriorEnergy
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [exteriorEnergy_eq_fixedCopy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Complex.ofReal_mul]
  have he (b : I → Bool) :
      (bernoulliWeight (fun _ => κ) b : ℂ) *
        ((fullWeight w x : ℂ) * (fixedCopyKernel (boolMask b) w x y : ℂ) *
          (g x * star (g y))) =
      ((bernoulliWeight (fun _ => κ) b * fixedCopyKernel (boolMask b) w x y : ℝ) : ℂ) *
        ((fullWeight w x : ℂ) * (g x * star (g y))) := by
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, average_fixedCopyKernel]
  ring
noncomputable def ternaryComplexNoiseStability {n : ℕ}
    (r : ℝ) (g : (Fin n → Fin 3) → ℂ) : ℂ :=
  ∑ x, ∑ y,
    ((tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel r) x y : ℝ) : ℂ) *
      (g x * star (g y))
theorem averagedExteriorEnergy_ternary {n : ℕ} (κ : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (averagedExteriorEnergy κ (fun (_ : Fin n) => ternaryNoiseWeight) g : ℂ) =
      ternaryComplexNoiseStability (1-κ) g := by
  rw [averagedExteriorEnergy_eq_noise]
  unfold ternaryComplexNoiseStability
  have e (x y : Fin n → Fin 3) :
      mixedCopyKernel κ (fun (_ : Fin n) => ternaryNoiseWeight) x y =
      tensorWordNoise (ternaryNoiseKernel (1-κ)) x y := by
    unfold mixedCopyKernel tensorWordNoise
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryNoiseKernel]
    ring
  simp only [fullWeight,tensorWordMass,e]
noncomputable def fixedPhaseOverlapMass (κ : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ) (η : ℝ) : ℝ :=
  ∑ b : I → Bool, bernoulliWeight (fun _ => κ) b *
    ∑ z : {i : I // i ∉ boolMask b} → S,
      if η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
        then outsideWeight (boolMask b) w z else 0
theorem exteriorEnergy_ge_fixedPhaseOverlapMass (κ η : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η)
    (hw : ∀ i v, 0 ≤ w i v) (hG : ∀ i v, ‖G i v‖ = 1) :
    η^2 * fixedPhaseOverlapMass κ w f G η ≤ averagedExteriorEnergy κ w (modulate f G) := by
  unfold fixedPhaseOverlapMass averagedExteriorEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [exteriorEnergy_modulate _ _ _ _ hG, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg _ (fun _ => hκ) (fun _ => hκ1) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hz : 0 ≤ outsideWeight (boolMask b) w z := Finset.prod_nonneg fun i _ => hw i.val _
  by_cases h : η ≤ phaseSliceScore (fun i => i ∈ boolMask b) w f G z
  · rw [if_pos h, mul_comm (η^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη h 2) hz
  · rw [if_neg h, mul_zero]
    exact mul_nonneg hz (sq_nonneg _)
omit [DecidableEq I] [Fintype S] in
theorem norm_modulate (f : (I → S) → ℂ) (G : I → S → ℂ)
    (hG : ∀ i v, ‖G i v‖ = 1) (x : I → S) : ‖modulate f G x‖ = ‖f x‖ := by
  simp [modulate,wordProductTest,norm_prod,hG]
theorem ternary_stability_ge_fixedPhase_overlap {n : ℕ}
    (κ η δ : ℝ) (f : (Fin n → Fin 3) → ℂ) (G : Fin n → Fin 3 → ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η) (hG : ∀ i v, ‖G i v‖ = 1)
    (hd : δ ≤ fixedPhaseOverlapMass κ (fun (_ : Fin n) => ternaryNoiseWeight) f G η) :
    η^2*δ ≤ (ternaryComplexNoiseStability (1-κ) (modulate f G)).re := by
  have H := exteriorEnergy_ge_fixedPhaseOverlapMass κ η
    (fun (_ : Fin n) => ternaryNoiseWeight) f G hκ hκ1 hη
    (fun _ _ => by norm_num [ternaryNoiseWeight]) hG
  have he := congrArg Complex.re (averagedExteriorEnergy_ternary κ (modulate f G))
  rw [Complex.ofReal_re] at he
  exact ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans H).trans_eq he
end PhaseModulatedStability
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def ternaryComplexStability (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) : ℝ :=
  ∑ x, ∑ y, tensorWordMass ternaryNoiseWeight x *
    tensorWordNoise (ternaryNoiseKernel θ) x y * (f x * star (f y)).re
noncomputable def ternaryComplexCoefficientEnergy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℝ :=
  (ternaryWordCoeff (fun x => (f x).re) k)^2 + (ternaryWordCoeff (fun x => (f x).im) k)^2
theorem ternaryComplexStability_factor (θ : ℝ) {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ternaryComplexStability θ f =
      ∑ k, θ ^ ternaryWordDegree k * ternaryComplexCoefficientEnergy f k := by
  let fr := fun x => (f x).re
  let fi := fun x => (f x).im
  let μ := tensorWordMass (n := n) ternaryNoiseWeight
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  have h := (ternaryWordNoise_bilinear θ fr fr)
  have hi := (ternaryWordNoise_bilinear θ fi fi)
  calc
    _ = (∑ x, μ x * fr x * ∑ y, K x y * fr y) +
        (∑ x, μ x * fi x * ∑ y, K x y * fi y) := by
      unfold ternaryComplexStability
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [fr,fi,μ,K]
      rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    _ = _ := by
      rw [h,hi,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold ternaryComplexCoefficientEnergy
      change _ = θ^ternaryWordDegree k*((ternaryWordCoeff fr k)^2+(ternaryWordCoeff fi k)^2)
      ring
theorem ternaryComplexEnergy_parseval {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ∑ k, ternaryComplexCoefficientEnergy f k =
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  unfold ternaryComplexCoefficientEnergy
  rw [Finset.sum_add_distrib, ← ternaryWordCoeff_parseval, ← ternaryWordCoeff_parseval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,Complex.sq_norm,Complex.normSq_apply]
  ring
theorem ternaryComplexStability_low_degree (θ δ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ {n : ℕ} (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ ternaryComplexStability θ f →
      δ/2 ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k := by
  obtain ⟨D,hD⟩ : ∃ D : ℕ, θ^D < δ/2 := exists_pow_lt_of_lt_one (by positivity) hθ1
  refine ⟨D,?_⟩
  intro n f hf hstab
  have energy : ∑ k, ternaryComplexCoefficientEnergy f k ≤ 1 := by
    rw [ternaryComplexEnergy_parseval]
    have hμ1 : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have e : ∑ s : Fin 3, ternaryNoiseWeight s = 1 := by norm_num [ternaryNoiseWeight]
      simp [e]
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hs : ternaryComplexStability θ f ≤
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) +
        (δ/2)*(∑ k, ternaryComplexCoefficientEnergy f k) := by
    rw [ternaryComplexStability_factor,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have h₀ : 0 ≤ ternaryComplexCoefficientEnergy f k := add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hk : ternaryWordDegree k ≤ D
    · simp only [hk,ite_true]
      exact (mul_le_of_le_one_left h₀ (pow_le_one₀ hθ hθ1.le)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h₀))
    · simp only [hk,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hθ hθ1.le (by omega : D ≤ ternaryWordDegree k)).trans hD.le) h₀
  have ht := mul_le_of_le_one_right (show 0 ≤ δ/2 by positivity) energy
  linarith
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace GlobalFixedPhase
open Classical FixedPhaseThinning PhaseModulatedStability
theorem boolMask_eq_maskFinset {n : ℕ} (c : Fin n → Bool) : boolMask c = maskFinset c := rfl
theorem bernoulliWeight_eq_wordMass {n : ℕ} (p : ℝ) (b : Fin n → Bool) :
    bernoulliWeight (fun _ => p) b = bernoulliWordMass p b := rfl
theorem fixedPhaseOverlapMass_eq_maskSum {n : ℕ} {S : Type*} [Fintype S]
    (p : ℝ) (w : Fin n → S → ℝ) (f : (Fin n → S) → ℂ) (G : Fin n → S → ℂ) (η : ℝ) :
    fixedPhaseOverlapMass p w f G η =
      ∑ b : Fin n → Bool, bernoulliWordMass p b * phaseExteriorMass (maskFinset b) w f G η := by
  unfold fixedPhaseOverlapMass phaseExteriorMass outsideWeight
  simp only [boolMask_eq_maskFinset,bernoulliWeight_eq_wordMass]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
theorem fixedPhaseOverlapMass_of_global {n : ℕ} {S : Type*} [Fintype S]
    (σ : S) (ρ γ q δ τ K : ℝ) (w : Fin n → S → ℝ)
    (f : (Fin n → S) → ℂ) (G : UnitPhaseWord (Fin n) S)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq : 0 ≤ q) (hτ : 0 < τ) (hγK : γ*K ≤ (τ/4)^2/2)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hm : δ ≤ ∑ a : Fin n → Bool,
      if q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K then bernoulliWordMass ρ a else 0) :
    δ*(q*(τ/4)) ≤ fixedPhaseOverlapMass (ρ*γ) w f G.val (τ/4) := by
  rw [fixedPhaseOverlapMass_eq_maskSum, ← phase_thin_mask_expectation ρ γ
    (fun m => phaseExteriorMass m w f G.val (τ/4))]
  have hqτ : 0 ≤ q*(τ/4) := by positivity
  refine (mul_le_mul_of_nonneg_right hm hqτ).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have ha : 0 ≤ bernoulliWordMass ρ a := bernoulliWordMass_nonneg ρ hρ hρ1 a
  by_cases h : q ≤ frequentPhaseMass (maskFinset a) σ w f G.val τ K
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (by positivity)).trans
      (frequentPhaseMass_thin_fixed (maskFinset a) σ w f G.val τ K γ hτ hγ hγ1
        hw hw1 hf G.property hγK)) ha
  · rw [if_neg h, zero_mul]
    apply mul_nonneg ha
    apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
    unfold phaseExteriorMass
    apply Finset.sum_nonneg
    intro z _
    split
    · exact Finset.prod_nonneg fun i _ => hw i.val (z i)
    · exact le_rfl
theorem ternaryComplexNoiseStability_re_eq {n : ℕ} (r : ℝ) (g : (Fin n → Fin 3) → ℂ) :
    (ternaryComplexNoiseStability r g).re = ternaryComplexStability r g := by
  unfold ternaryComplexNoiseStability ternaryComplexStability
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
theorem ternary_stability_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ r L : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ternaryComplexStability r (modulate f G.val) := by
  obtain ⟨γ,hγ,hγ1,hγK⟩ := exists_positive_thinning_rate τ K hτ
  let κ := ρ*γ
  have hκ : 0 < κ := mul_pos hρ hγ
  have hκ1 : κ ≤ 1 := (mul_le_of_le_one_right hρ.le hγ1).trans hρ1
  refine ⟨1-κ,(τ/4)^2*(δ*(q*(τ/4))),sub_nonneg.mpr hκ1,by linarith,by positivity,?_⟩
  intro n σ f G hf hm
  have H := fixedPhaseOverlapMass_of_global σ ρ γ q δ τ K (fun _ => ternaryNoiseWeight)
    f G hρ.le hρ1 hγ.le hγ1 hq.le hτ hγK (fun _ _ => by norm_num [ternaryNoiseWeight])
    (fun _ => by norm_num [ternaryNoiseWeight]) hf hm
  have HS := ternary_stability_ge_fixedPhase_overlap κ (τ/4) (δ*(q*(τ/4))) f G.val
    hκ.le hκ1 (by positivity) G.property H
  rw [ternaryComplexNoiseStability_re_eq] at HS
  exact HS
theorem ternary_low_degree_of_global_frequent (ρ q δ τ K : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧
      ∀ {n : ℕ} (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
        (G : UnitPhaseWord (Fin n) (Fin 3)),
        (∀ x, ‖f x‖ ≤ 1) →
        (δ ≤ ∑ a : Fin n → Bool, if q ≤ frequentPhaseMass (maskFinset a) σ
          (fun _ => ternaryNoiseWeight) f G.val τ K then bernoulliWordMass ρ a else 0) →
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨r,L,hr,hr1,hL,H⟩ := ternary_stability_of_global_frequent ρ q δ τ K hρ hρ1 hq hδ hτ
  obtain ⟨D,HD⟩ := ternaryComplexStability_low_degree r L hr hr1 hL
  refine ⟨D,L/2,by positivity,?_⟩
  intro n σ f G hf hm
  exact HD (modulate f G.val)
    (fun x => (norm_modulate f G.val G.property x).trans_le (hf x)) (H σ f G hf hm)
theorem ternary_low_degree_of_frequent_parents (σ : Fin 3) (N : ℕ)
    (p ε τ q K R : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ D : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) →
      (∀ (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3),
        ∃ A : Finset (UnitPhaseWord (Fin n) (Fin 3)), A.card ≤ N ∧
          ∀ P : UnitPhaseWord (Fin n) (Fin 3),
            τ/2 ≤ phaseSliceScore (fun i => i ∈ m) (fun _ => ternaryNoiseWeight) f P.val z →
              ∃ Q ∈ A, maskedPhaseDistance m σ P.val Q.val ≤ R) →
      (ε ≤ ∑ a : Fin n → Bool, if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
        q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val τ K
        then bernoulliWordMass p a else 0) →
      ∃ G : UnitPhaseWord (Fin n) (Fin 3), (∀ i, G.val i σ = 1) ∧
        L ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
          ternaryComplexCoefficientEnergy (modulate f G.val) k := by
  obtain ⟨C,δ,hδ,H⟩ := global_frequent_phase_of_parents σ N p ε τ q K R hp hp1 hε hτ hq hK hR
  have hchild := FairChildMaskLaw.childParameters p hp hp1
  obtain ⟨D,L,hL,HL⟩ := ternary_low_degree_of_global_frequent
    (FairChildMaskLaw.childBias p) (q*(τ/2)) δ (τ/2) C
    hchild.1 hchild.2.1.le (by positivity) hδ (by positivity)
  refine ⟨D,L,hL,?_⟩
  intro n f hf hloc hparents
  obtain ⟨G,hG,hm⟩ := H n (fun _ => ternaryNoiseWeight) f
    (fun _ _ => by norm_num [ternaryNoiseWeight]) (fun _ => by norm_num [ternaryNoiseWeight])
    hf hloc hparents
  exact ⟨G,hG,HL σ f G hf hm⟩
end GlobalFixedPhase
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw PhaseModulatedStability GlobalFixedPhase
private theorem radius_nonneg (η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ -Real.log δ/(η^2/4) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)) (by positivity)
private theorem phase_list_parameters (t : ℝ) (ht : 0 < t) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < t^2 ∧ Δ ≤ 1 := by
  let Δ := min (1/2 : ℝ) (t^2/2)
  exact ⟨Δ,lt_min (by norm_num) (by positivity),
    (min_le_right _ _).trans_lt (by nlinarith [sq_pos_of_pos ht]),
    (min_le_left _ _).trans (by norm_num)⟩
set_option maxHeartbeats 1400000 in
theorem ternary_correlation_global_low_degree (hlocal : OMA.R_Green17_green_17_parts_ii_R3.H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), (∀ i, P.val i 0 = 1) ∧
          δ ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ d),
            ternaryComplexCoefficientEnergy (modulate f P.val) k := by
  obtain ⟨ρ,τ,μ,hρ,hρ1,hτ,hμ,Hlocal⟩ := hlocal ε hε
  let t := τ/2
  have ht : 0 < t := by positivity
  obtain ⟨Δ,hΔ,hgap,hΔ1⟩ := phase_list_parameters t ht
  obtain ⟨Δ',hΔ',hgap',hΔ1'⟩ := phase_list_parameters (t/2) (by positivity)
  let η : ℝ := 1/3
  let T := -Real.log Δ/(η^2/4)
  let T' := -Real.log Δ'/(η^2/4)
  have hT : 0 ≤ T := radius_nonneg η Δ hΔ hΔ1
  have hT' : 0 ≤ T' := radius_nonneg η Δ' hΔ' hΔ1'
  let N := ⌈1/(t^2-Δ)⌉₊+1
  let N' := ⌈1/((t/2)^2-Δ')⌉₊+1
  have hN : 0 < N := by omega
  let e := (τ/2)^2*μ
  have he : 0 < e := by positivity
  obtain ⟨K,q,hK,hq,Hsource⟩ := source_exterior_frequent_phase ρ (4*T) e N hN
    hρ hρ1 (by positivity) he
  have hmass : 0 < e/(2*(N:ℝ)^2) := div_pos he (by positivity)
  obtain ⟨d,δ,hδ,Hglobal⟩ := ternary_low_degree_of_frequent_parents (0:Fin 3) N'
    (ρ/2) (e/(2*(N:ℝ)^2)) t q K T' (by positivity) (by linarith) hmass ht hq hK hT'
  refine ⟨d,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  let w : Fin n → Fin 3 → ℝ := fun _ => ternaryNoiseWeight
  let U := UnitPhaseWord (Fin n) (Fin 3)
  have hη : 0 < η := by norm_num [η]
  have hw (i : Fin n) (a : Fin 3) : η ≤ w i a := le_rfl
  have hw1 (i : Fin n) : ∑ a, w i a = 1 := by norm_num [w,ternaryNoiseWeight]
  obtain ⟨L,hL⟩ := exists_section_phase_lists η t Δ (0:Fin 3) w f hη ht hΔ hgap hw hw1 hf
  obtain ⟨L',hL'⟩ := exists_section_phase_lists η (t/2) Δ' (0:Fin 3) w f
    hη (by positivity) hΔ' hgap' hw hw1 hf
  have hList' (m : Finset (Fin n)) (z : {i : Fin n // i ∉ m} → Fin 3) :
      ∃ A : Finset U, A.card ≤ N' ∧ ∀ P : U,
        t/2 ≤ phaseSliceScore (fun i => i ∈ m) w f P.val z →
          ∃ Q ∈ A, maskedPhaseDistance m 0 P.val Q.val ≤ T' := by
    refine ⟨L' m z,?_,(hL' m z).2.2⟩
    have W := (hL' m z).1.trans (Nat.le_ceil (1/((t/2)^2-Δ')))
    have H : (L' m z).card ≤ ⌈1/((t/2)^2-Δ')⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  apply Hglobal n f hf hList'
  let S := (a : Fin n → Bool) × (Exterior a → Letter)
  let localList (a : S) := L (maskFinset a.1) (maskExteriorWord a.1 a.2)
  have hList (a : S) : (localList a).card ≤ N := by
    have W := (hL (maskFinset a.1) (maskExteriorWord a.1 a.2)).1.trans (Nat.le_ceil (1/(t^2-Δ)))
    have H : (localList a).card ≤ ⌈1/(t^2-Δ)⌉₊ := by exact_mod_cast W
    exact H.trans (Nat.le_succ _)
  let dummy : U := ⟨fun _ _ => 1,fun _ _ => norm_one⟩
  obtain ⟨list,hlist⟩ := exists_slot_paddedShortlist localList dummy N hList
  let slots (a : Fin n → Bool) (x : Exterior a → Letter) := list ⟨a,x⟩
  let Good (a : Fin n → Bool) (x : Exterior a → Letter) := (localList ⟨a,x⟩).Nonempty
  refine Hsource n t 0 f slots Good ?_ ?_
  · intro a x hgood j
    have hl : slots a x j ∈ localList ⟨a,x⟩ := (hlist ⟨a,x⟩ _).mpr ⟨hgood,j,rfl⟩
    exact (hL (maskFinset a) (maskExteriorWord a x)).2.1 _ hl
  · let G (a : Fin n → Bool) (z : OldExterior a) := ∃ P : U,
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val (maskExteriorWord a z)
    have hgood : μ ≤ ∑ p : Fin n → Bool, bernoulliWordMass ρ p *
        ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0) := by
      exact (Hlocal f g h hf hg hh hcor).trans_eq (local_unit_witness_mass_source ρ τ f)
    have hP := latent_phase_pair_mass ρ τ T hρ.le hρ1.le hτ.le 0 f hf G L
      (fun p z hz => by
        obtain ⟨P,hP⟩ := hz
        exact ⟨P,hP⟩)
      (fun m z P hP => (hL m z).2.2 P hP)
    apply ((mul_le_mul_of_nonneg_left hgood (sq_nonneg (τ/2))).trans hP).trans
    apply Finset.sum_le_sum
    intro a _
    let o := optionAsRestriction (fun i => outcome (a i))
    let x := fun i => (o.2 i).1
    let y := fun i => (o.2 i).2
    by_cases hp : latentPhasePairEvent 0 T L o
    · obtain ⟨P,hPm,Q,hQm,hPQ⟩ := hp
      have hmP : P ∈ localList ⟨o.1,x⟩ := hPm
      have hmQ : Q ∈ localList ⟨o.1,y⟩ := hQm
      obtain ⟨hx,j,hj⟩ := (hlist ⟨o.1,x⟩ P).mp hmP
      obtain ⟨hy,k,hk⟩ := (hlist ⟨o.1,y⟩ Q).mp hmQ
      have hE : Good o.1 x ∧ Good o.1 y ∧ ∃ j k,
          maskedPhaseDistance (maskFinset o.1) 0 (slots o.1 x j).val (slots o.1 y k).val ≤ 4*T := by
        refine ⟨hx,hy,j,k,?_⟩
        change maskedPhaseDistance (maskFinset o.1) 0 (list ⟨o.1,x⟩ j).val (list ⟨o.1,y⟩ k).val ≤ _
        rwa [hj,hk]
      have hp' : latentPhasePairEvent 0 T L o := ⟨P,hPm,Q,hQm,hPQ⟩
      rw [if_pos hp',if_pos hE,mul_one]
    · rw [if_neg hp,mul_zero]
      split
      · apply Finset.prod_nonneg
        intro i _
        unfold sourceMass
        refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
        · cases (a i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
        · split
          · norm_num [ternaryNoiseWeight]
          · split <;> norm_num [ternaryNoiseWeight]
      · exact le_rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical PhaseModulatedStability
noncomputable def complexTernaryMode {n : ℕ} (k x : Fin n → Fin 3) : ℂ :=
  (ternaryWordScore k x : ℂ)
noncomputable def complexTernaryCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) : ℂ :=
  finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (complexTernaryMode k)
noncomputable def ternaryDegreeProject {n : ℕ}
    (D : ℕ) (f : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
    complexTernaryCoeff f k * complexTernaryMode k x
theorem complexTernaryMode_orthogonal {n : ℕ} (k l : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (complexTernaryMode k) (complexTernaryMode l) =
      if k = l then 1 else 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (ternaryWordScore_orthogonal k l)
  simpa [finiteWeightedInner,complexTernaryMode,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite] using h
theorem complexTernaryCoeff_norm_sq {n : ℕ} (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) :
    ‖complexTernaryCoeff f k‖^2 = ternaryComplexCoefficientEnergy f k := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hr : (complexTernaryCoeff f k).re = ternaryWordCoeff (fun x => (f x).re) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_re,mul_assoc]
  have hi : (complexTernaryCoeff f k).im = ternaryWordCoeff (fun x => (f x).im) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_im,mul_assoc]
  rw [hr,hi]
  unfold ternaryComplexCoefficientEnergy
  ring
theorem finiteWeightedInner_sum_right_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w f (fun x => ∑ k ∈ s, u k * v k x) =
      ∑ k ∈ s, star (u k) * finiteWeightedInner w f (v k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem finiteWeightedInner_sum_left_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w (fun x => ∑ k ∈ s, u k * v k x) f =
      ∑ k ∈ s, u k * finiteWeightedInner w (v k) f := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem ternaryProject_pairing {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (ternaryDegreeProject D f) =
      ((∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k : ℝ) : ℂ) := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  change star (complexTernaryCoeff f k) * complexTernaryCoeff f k = _
  rw [← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl
theorem ternaryProject_inner_mode {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (ternaryDegreeProject D f) (complexTernaryMode k) =
      if ternaryWordDegree k ≤ D then complexTernaryCoeff f k else 0 := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_left_set]
  simp only [complexTernaryMode_orthogonal,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]
theorem ternaryProject_norm {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) =
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self]
  conv_lhs => arg 3; unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ternaryProject_inner_mode,if_pos (Finset.mem_filter.mp hk).2,
    ← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl
theorem modulated_inner_eq_product {n : ℕ} (f L : (Fin n → Fin 3) → ℂ) (P : Fin n → Fin 3 → ℂ) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (modulate f P) L =
      finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (fun x => L x * wordProductTest P x) := by
  unfold finiteWeightedInner modulate
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring
theorem ternaryProject_norm_le_one {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2 ≤ 1 := by
  rw [ternaryProject_norm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
  · intro k _ _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [ternaryComplexEnergy_parseval]
    have hw : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have h : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by norm_num [ternaryNoiseWeight]
      simp [h]
    rw [← hw]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))
theorem ternary_global_inverse_product_correlation (hlocal : OMA.R_Green17_green_17_parts_ii_R3.H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), ∃ L : (Fin n → Fin 3) → ℂ,
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f
            (fun x => L x * wordProductTest P.val x)‖ := by
  obtain ⟨D,δ,hδ,H⟩ := ternary_correlation_global_low_degree hlocal ε hε
  refine ⟨D,δ,hδ,?_⟩
  intro n f g h hf hg hh hcor
  obtain ⟨P,hP,hE⟩ := H n f g h hf hg hh hcor
  let F := modulate f P.val
  let L := ternaryDegreeProject D F
  refine ⟨P,L,hP,?_,?_,?_⟩
  · intro k hk
    unfold complexTernaryCoeff L
    rw [ternaryProject_inner_mode,if_neg hk.not_ge]
  · exact ternaryProject_norm_le_one D F
      (fun x => (norm_modulate f P.val P.property x).trans_le (hf x))
  · rw [← modulated_inner_eq_product]
    change δ ≤ ‖finiteWeightedInner _ F (ternaryDegreeProject D F)‖
    rw [ternaryProject_pairing,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hδ.le.trans hE)]
    exact hE
end Green17
end
end
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3.H2 := Green17.ternary_global_inverse_product_correlation
