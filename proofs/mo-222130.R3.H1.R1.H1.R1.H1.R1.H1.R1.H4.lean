import OMAReductions.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {I : Type} [Fintype I]
open Finset
omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
theorem err_eq_zpow (n : ℕ) : err n = 2 ^ (-(n : ℤ)) := by
  rw [err, zpow_neg, zpow_natCast]
omit [Fintype I] in
theorem abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e i) {m : ℤ} (hm : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2 ^ m := by
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  rw [← prod_two_zpow]
  apply le_trans (map_prod absHom f _).le
  exact prod_le_prod (fun i _ => abs_nonneg _) h
omit [Fintype I] in
theorem abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2^b)
    {m : ℤ} (hm : b + e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℝ)^e := sum_le_sum h
    _ ≤ 2 ^ ((b:ℤ)+e) := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm
private theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) (hc : a+b ≤ c) :
    |x*y| ≤ 2 ^ c := by
  rw [abs_mul]
  apply le_trans (mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg (by norm_num) _))
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hc
private theorem abs_sub_le_two {x y : ℝ} {a b : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) (hab : a+1 ≤ b) :
    |x-y| ≤ 2 ^ b := by
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add hx hy)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two]
private theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ 2 ^ a :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le
private theorem abs_sum_product_tail [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]
    (omitSet : Finset I → Prop) [DecidablePred omitSet]
    (a fee : ℤ)
    (hlo : ∀ i, |∑ j with low i j, f i j| ≤ 2 ^ (a - fee))
    (hrest : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2 ^ a)
    (b : ℤ)
    (hcost : ∀ S, omitSet S → Fintype.card I * (a+1) - S.card * fee ≤ b) :
    |∑ j : ∀ i, J i with omitSet {i | low i (j i)}, ∏ i, f i (j i)| ≤ 2 ^ b := by
  let L (j : ∀ i, J i) : Finset I := {i | low i (j i)}
  rw [← sum_fiberwise_of_maps_to (t := univ.filter omitSet) (g := L)
    (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)]
  apply abs_sum_le_two_zpow (e := b - Fintype.card I) (b := Fintype.card I)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    rw [show (univ.filter (fun j => omitSet (L j))).filter (L · = S) =
        univ.filter (L · = S) by ext j; simp; intro h; rwa [h]]
    have expand :
        (∏ i, ∑ j with (low i j ↔ i ∈ S), f i j) =
          ∑ j with L j = S, ∏ i, f i (j i) := by
      simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
      apply sum_congr rfl
      intro j _
      simp [Finset.ext_iff, L]
    rw [← expand]
    apply abs_prod_le_two_zpow (e := fun i => a - if i ∈ S then fee else 0)
    · intro i _
      by_cases hi : i ∈ S
      · simpa [hi] using hlo i
      · simpa [hi] using hrest i
    · rw [sum_sub_distrib, ← sum_filter]
      simpa using show (Fintype.card I : ℤ)*a - S.card*fee ≤ b - Fintype.card I by
        linarith [hcost S hs]
  · simpa using card_le_card (filter_subset omitSet univ)
  · omega
public def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0
public instance (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem Clip.lower {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N) :
    -2*(L : ℤ)*w*N ≤ d + ∑ i, e i := by
  have s := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc)
    (show 0 ≤ (L : ℤ)*w by positivity)
  linarith [h.1]
theorem Clip.high_bound {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N)
    (hL : 0 < L) (hw : 0 < w) :
    B * #{i | 2*(B : ℤ)*L*w ≤ e i} ≤ N := by
  let bit := 2*(B : ℤ)*L*w
  have p : 0 ≤ (L : ℤ)*w := by positivity
  have s : ∑ i, (if bit ≤ e i then bit else 0) ≤ ∑ i, (e i + (L : ℤ)*w) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [he i]
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc) p
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L : ℤ)*w by positivity)
  unfold bit at s
  linarith [h.1, h.2.2]
theorem Near.omit_pos {d : ℤ} (hd : 0 < d) (v : ℤ) :
    Near 0 (2 ^ d * v) 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  refine ⟨2 ^ n * v, ?_⟩
  rw [hn, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  rw [show modulus = 2 from rfl]
  push_cast
  rw [abs_nonpos_iff]
  ring
omit [Fintype I] in
theorem Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have zero : (0 : ℝ) = ∑ _i ∈ s, 0 := by simp
  nth_rw 1 [zero]
  apply Near.sum
  intro i _
  split
  · exact Near.refl _
  · exact Near.omit_pos (by omega) _
private theorem factor_bounds (B C L w : ℕ)
    (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2 ^ (C*w))
    (hv : ∀ j, |v j| ≤ 2 ^ (C*w))
    (hc : Fintype.card I ≤ 2 ^ (C*w))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (((C:ℤ)*w + 1) - 2*B*(C+2)*w) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ ((C:ℤ)*w + 1) := by
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by
    exact_mod_cast Nat.mul_le_mul_right w hL
  have hB' : (C:ℤ)*w ≤ B*(C+2)*w := by
    rw [← one_mul (C:ℤ)]
    gcongr <;> omega
  have low :
      |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (-(2*(B:ℤ)*(C+2)*w)) := by
    apply abs_sum_le_two_zpow (e := -(3*(B:ℤ)*(C+2)*w)) (b := C*w)
    · intro j hj
      apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w:ℕ):ℤ))
      · rw [zpow_natCast]
        exact_mod_cast hv j
      · push_cast
        linarith [(mem_filter.mp hj).2]
    · exact (card_filter_le ..).trans (by simpa using hc)
    · push_cast
      linarith
  constructor
  · apply le_trans low (zpow_le_zpow_right₀ (by norm_num) _)
    linarith [show 0 ≤ (C:ℤ)*w by positivity]
  · rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*w)] at he
    rw [← sub_eq_of_eq_add' he]
    apply abs_sub_le_two (a := (C:ℤ)*w)
    · rwa [← Int.natCast_mul, zpow_natCast]
    · exact low.trans (zpow_le_zpow_right₀ (by norm_num)
        ((neg_nonpos.mpr (by positivity)).trans (by positivity)))
    · exact le_rfl
theorem clip_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0)
    (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*w*N))
      (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  have hI' : (Fintype.card I : ℤ) ≤ N := by exact_mod_cast hI
  by_cases deep : -(L:ℤ)*w*N ≤ d
  swap
  · simp only [Clip, deep, false_and, filter_false, sum_empty]
    apply Near.of_abs
    rw [sub_zero, err_eq_zpow]
    apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w*N:ℕ):ℤ))
    · apply abs_prod_le_two_zpow (e := fun _ => ((C*w:ℕ):ℤ))
      · simpa only [zpow_natCast, mem_univ, forall_const] using hx
      · rw [sum_const, nsmul_eq_mul, card_univ]
        push_cast
        linarith [mul_le_mul_of_nonneg_right hI' (show 0 ≤ (C:ℤ)*w by positivity)]
    · have h2 : 2*C ≤ L :=
        le_trans (Nat.mul_le_mul (by omega) (show C ≤ C+2 by omega)) hL
      have : 2*(C:ℤ)*w*N ≤ L*w*N := by
        exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right w h2)
      push_cast
      linarith
  let good (j : ∀ i, J i) := B * #{i | 2*e i (j i) ≤ -(L : ℤ)*w} ≤ N
  let clipped (j : ∀ i, J i) : ℝ :=
    2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have mid : Near (err (C*w*N)) (2 ^ d * ∏ i, x i) (∑ j with good j, clipped j) := by
    have identity : 2 ^ d * ∏ i, x i = ∑ j, clipped j := by
      simp only [he, Fintype.prod_sum, mul_sum, clipped, prod_mul_distrib,
        prod_two_zpow, Int.cast_prod, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    apply Near.of_abs
    rw [identity, ← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, err_eq_zpow]
    let f (i : I) (j : J i) : ℝ := 2 ^ e i j * (v i j : ℝ)
    have ce (j : ∀ i, J i) : clipped j = 2 ^ d * ∏ i, f i (j i) := by
      simp only [clipped, f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    simp_rw [ce, ← mul_sum]
    apply abs_mul_le_two (abs_two_zpow_le _) _ (add_le_of_nonpos_left hd)
    have factors (i : I) :=
      factor_bounds B C L w hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
    apply abs_sum_product_tail f (fun i j => 2*e i j ≤ -(L:ℤ)*w) (fun S => ¬B*S.card ≤ N)
      _ _ (fun i => (factors i).1) (fun i => (factors i).2)
    intro S hS
    have c := mul_le_mul_of_nonneg_right hI' (show 0 ≤ ((C:ℤ)*w+1+1) by positivity)
    have s : (N:ℤ) ≤ B*S.card := by exact_mod_cast (not_le.mp hS).le
    push_cast
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ ((C:ℤ)+2)*w by positivity),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ w by omega) (show 0 ≤ (N:ℤ) by positivity)]
  have z := Near.omit_pos_sum (univ.filter good)
    (fun j => d + ∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at z
  simpa only [Clip, deep, true_and, add_zero] using mid.trans z
theorem expands_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    {flavor : Flavor} [Working flavor]
    (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℤ)
    (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0)
    (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, Expands (x i) (e i) (v i)) :
    Near (err (C*w*N))
      (cash d * ∏ i, (x i : ℝ))
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        cash (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  cases flavor with
  | dyadic =>
    exact clip_prod B C L w N d e v _ hB hw hL hd hI hJ (fun i => by exact_mod_cast hx i) hv he
  | residue m hm =>
    have hz i j : e i j = 0 := (he i).1 j
    simp_rw [hz, sum_const_zero, add_zero]
    apply (Near.mono · (err_nonneg _))
    by_cases h : d = 0
    · subst d
      have hprod : (0 : ℤ) < (L : ℤ) * w := by
        have : 0 < L := lt_of_lt_of_le (by positivity) hL
        positivity
      have hc : Clip B L w N 0 (fun _ : I => 0) := by
        refine ⟨?_, ?_, by simp⟩
        · rw [neg_mul, neg_mul, neg_nonpos]
          positivity
        · have : ¬(0 : ℤ) ≤ -(L : ℤ)*w := by rw [neg_mul]; omega
          simp only [mul_zero, this, filter_false, card_empty, Nat.zero_le]
      rw [filter_true_of_mem (fun _ _ => hc)]
      simp only [cash_zero, one_mul]
      have hz' i : (x i : ZMod m) = ∑ j, (v i j : ZMod m) := (he i).2
      have cong : (m : ℤ) ∣ (∏ i, x i) - ∑ j : ∀ i, J i, ∏ i, v i (j i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp_rw [hz', Fintype.prod_sum, sub_self]
      obtain ⟨z,hz⟩ := cong
      refine ⟨z,?_⟩
      rw [abs_nonpos_iff, sub_eq_zero]
      show _ = (m : ℝ) * z
      exact_mod_cast hz
    · have : cash d = 0 := by simp [cash,h]
      simp only [this, zero_mul, sum_const_zero]
      exact Near.refl _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact .refl _
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
open Function Module
open scoped Classical
section Prefix
variable {n : ℕ}
theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i
theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this
private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs
theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this
end Prefix
variable {V : Type}
public def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)
theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
public def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot
theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl
public structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn
namespace Net
variable {b : ℕ} (n : Net V b)
public def boundary : List (Dart V) := List.ofFn n.t
theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]
theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj
theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i
theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])
public def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
public def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]
theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩
public def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)
public def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d
theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]
public def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩
public def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv]; ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]
theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]
private def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0
private theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]
private theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]
private def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩
private theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)
private def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩
private theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
private theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]
private theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp
private theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩
theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]
section Area
variable [Fintype V]
theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this
theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem
theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)
private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]
private theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]
private theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]
variable [NeZero b]
private theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]
public def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))
theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i
theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm
theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy
end Area
private theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩
theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega
theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]
theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dif_pos d.property
end Net
public structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e
namespace Runs
public abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)
variable {D : Type} {M b : ℕ} (r : Runs D M b)
public structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2
include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj
public def step (d : D) := if r.mark d = none then r.perm d else d
public def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩
theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩
public def root (d : D) := (r.best d).choose
theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1
theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h
theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)
theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d
theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)
theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih
theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d
theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d
public def distance (d : D) := Nat.find (r.reaches d)
theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)
theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)
theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)
theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)
public def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]
theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]
theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff
variable [NeZero b]
public def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)
theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs
namespace Net
variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)
include mark
theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i
include perm
theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]
theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩
variable [NeZero b]
theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]
theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]
end Net
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
namespace Map
variable {I V : Type}
open Classical in
public def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]
public def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)
public def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur
end Map
public structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k
public structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SepScheme_finite_0 : ∀ {M a K : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme M a K), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.finite
public class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e
public structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_NameScheme_finite_0 : ∀ {M : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme M), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.finite
public structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SumScheme_finite_0 : ∀ {M B : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme M B), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.finite
public class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
public class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
public structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelCert_finite_0 : ∀ {M b : ℕ} [inst : NeZero b] (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert M b), Finite self.alphabet := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite
public class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Map Map.Euler Function
namespace PanelChecker
open scoped Classical
variable {M b : ℕ} {V : Type}
public def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none
public def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩
public def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega
section Criterion
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    ((runs G t name hi)).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]
theorem each_iff (i : Fin b) :
    (∃! d, ((runs G t name hi)).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]
public def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1
theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs (runs G t name hi) rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩
end Criterion
public def count (P : Port → Prop) := Nat.card (Subtype P)
theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))
theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
public abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
public abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b
public def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2
public def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)
public def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)
public def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1
public def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)
public def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))
section Data
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)
public def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v
variable (hi : Injective name)
include hi
theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate ((view G t name) c v)) ↔ c = fun v p => ((runs G t name hi)).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun (((runs G t name hi)).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact ((runs G t name hi)).valid (v,p)
theorem gen_unique : ∃! c, ∀ v, Generate ((view G t name) c v) := by
  simp [generate_iff G t name hi]
theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate ((view G t name) c v)) :
    G.Panel t ↔
      (∀ v, Verify ((view G t name) c v)) ∧
      ∑ v, left ((view G t name) c v) = ∑ v, right ((view G t name) c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := (view G t name) (fun v p => ((runs G t name hi)).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ ((runs G t name hi)).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => ((runs G t name hi)).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg ((runs G t name hi)).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G (runs G t name hi) := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => ((runs G t name hi)).root (v,p) = (v,p)) + 1 := by
      simp_rw [← ((runs G t name hi)).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto
end Data
variable (N : NameScheme M) (S : SumScheme M 5)
public abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)
variable [NeZero b]
public def root (t : Option (Fin b)) := decide (t = some 0)
public def project (e : (Env (Option (Fin b) × alphabet N S b))) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)
public structure Fill (e : (Env (Option (Fin b) × alphabet N S b))) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))
public def Accept (e : (Env (Option (Fin b) × alphabet N S b))) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1
section Proof
variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)
public def loc (c : V → alphabet N S b) (v : V) : (Env (Option (Fin b) × alphabet N S b)) :=
  G.env (fun x => (t x,c x)) v
include hr
omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr
theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S ((loc N S G t) c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']
theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S ((loc N S G t) c v)) :
    (G.Panel t ↔ ∀ v, Accept N S ((loc N S G t) c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl
end Proof
public def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this
end PanelChecker
theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums M 5).some⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type} {G : Map V}
public abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)
theorem Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]
theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
public structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d
  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))
private theorem exists_assign {α : Type} {l : List α} (hl : l.Nodup)
    (u : List Plane) (hu : u.length = l.length) : ∃ f, l.map f = u := by
  classical
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    cases u with
    | nil => simp at hu
    | cons p u =>
      obtain ⟨f,rfl⟩ := ih hl u (by simpa using hu)
      refine ⟨fun b => if b = a then p else f b, ?_⟩
      rw [List.map_cons, if_pos rfl]
      exact congrArg _ (List.map_congr_left fun b hb => if_neg (by rintro rfl; contradiction))
theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) :
    G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  have hx : (l.map x).sum = 0 := congrArg Prod.fst hb
  have hy : (l.map y).sum = 0 := congrArg Prod.snd hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩
namespace Route
public abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
public structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))
private theorem partial_empty (G : Map V) : Partial G ∅ [] .id where
  nodup := by simp
  inside := by simp
  used := by simp
  agree _ _ _ := rfl
  neg _ _ h := h
  sum := by simp
  areas := by simp
private theorem partial_singleton (G : Map V) (v : V) :
    Partial G {v} (List.ofFn fun p => (v,p)) .id where
  nodup := List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd
  inside := by
    intro d hd
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_singleton_self _
  used := by
    rintro ⟨u,p⟩ h hp
    have : u = v := Finset.mem_singleton.mp h
    subst u
    exact (hp (List.mem_ofFn.mpr ⟨p,rfl⟩)).elim
  agree _ _ _ := rfl
  neg _ _ h := h
  sum x hx := by
    rw [List.map_ofFn, List.sum_ofFn] at hx
    simpa using hx
  areas x y _ _ := by rw [Finset.sum_singleton]; rfl
variable {s : Finset V} {R : Endo V}
private theorem Partial.rotate {l k : List (Dart V)}
    (h : Partial G s (l ++ k) R) : Partial G s (k ++ l) R := by
  have p : (k ++ l).Perm (l ++ k) := List.perm_append_comm
  refine ⟨p.symm.nodup h.nodup, fun d hd => h.inside d (p.mem_iff.mp hd),
    fun d i o => h.used d i (mt p.mem_iff.mpr o),
    fun x d hd => h.agree x d (hd.imp_right p.mem_iff.mp),
    h.neg, fun x hx => h.sum x ((p.map x).sum_eq.symm.trans hx), ?_⟩
  intro x y hx hy
  replace hx := (p.map x).sum_eq.symm.trans hx
  replace hy := (p.map y).sum_eq.symm.trans hy
  rw [h.areas x y hx hy, List.map_append, List.map_append]
  apply area_cycle
  rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
  rfl
private theorem Partial.front {l : List (Dart V)} (h : Partial G s l R)
    (d : Dart V) (hs : d.1 ∈ s) (hcross : (G.flip d).1 ∉ s) :
    ∃ k, Partial G s (d::k) R := by
  have hd : d ∈ l := by
    by_contra hnot
    exact hcross (h.used d hs hnot).1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  exact ⟨_, h.rotate⟩
section Merge
variable [DecidableEq V]
private def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl
private theorem Partial.insert (d e : Dart V) (hflip : G.flip d = e)
    (hout : e.1 ∉ s)
    (l k : List (Dart V))
    (hs : Partial G s (d::l) R)
    (he : Partial G {e.1} (e::k) .id) :
    Partial G (insert e.1 s) (l ++ k) (R.comp (setEdge d e l)) := by
  have hd : d.1 ∈ s := hs.inside d (by simp)
  have hne : e ≠ d := by rintro rfl; contradiction
  have hflip' : G.flip e = d := by rw [← hflip, flip_flip]
  obtain ⟨hdl,hnl⟩ := List.nodup_cons.mp hs.nodup
  obtain ⟨hek,hnk⟩ := List.nodup_cons.mp he.nodup
  have lin (a) (ha : a ∈ l) := hs.inside a (List.mem_cons_of_mem _ ha)
  have kin (a) (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (he.inside a (List.mem_cons_of_mem _ ha))
  have kout (a) (ha : a ∈ k) : a.1 ∉ s := by rwa [kin a ha]
  let z := setEdge d e l
  have ze x a : z x a =
      if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a := rfl
  have zl x a (ha : a ∈ l) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; contradiction), if_neg]
    rintro rfl
    exact hout (lin _ ha)
  have zk x a (ha : a ∈ k) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; exact kout _ ha hd), if_neg (by rintro rfl; contradiction)]
  let u := R.comp z
  have zld x : ((d::l).map (z x)).sum = 0 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left (zl x), ze,
      if_pos rfl, neg_add_cancel]
  have uk x a (ha : a ∈ k) : u x a = x a :=
    (hs.agree _ _ (.inl (kout _ ha))).trans (zk _ _ ha)
  have uke x (hb : ((l++k).map x).sum = 0) : ((e::k).map (u x)).sum = 0 := by
    have ue : u x e = (l.map x).sum :=
      (hs.agree (z x) e (.inl hout)).trans (by rw [ze, if_neg hne, if_pos rfl])
    simpa [List.map_congr_left (uk x), ue] using hb
  constructor
  · exact List.nodup_append.mpr ⟨hnl,hnk,fun a ha b hb eq => kout a (eq ▸ hb) (lin a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hk
    · exact Finset.mem_insert_of_mem (lin _ hl)
    · simp [kin _ hk]
  · intro a ha hm
    by_cases had : a = d
    · subst a
      simpa [hflip] using hne
    by_cases hae : a = e
    · subst a
      exact ⟨by rw [hflip']; exact Finset.mem_insert_of_mem hd, hflip'.symm ▸ hne.symm⟩
    simp only [List.mem_append, not_or] at hm
    rcases Finset.mem_insert.mp ha with ha|ha
    · obtain ⟨i,j⟩ := he.used a (Finset.mem_singleton.mpr ha) (by simp [hae, hm.2])
      exact ⟨by simp [Finset.mem_singleton.mp i], j⟩
    · obtain ⟨i,j⟩ := hs.used a ha (by simp [had, hm.1])
      exact ⟨Finset.mem_insert_of_mem i, j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert, not_or] at ha
      exact (hs.agree (z x) a (.inl ha.2)).trans
        (by rw [ze, if_neg (by rintro rfl; exact ha.2 hd), if_neg (by rintro rfl; exact ha.1 rfl)])
    · rcases List.mem_append.mp ha with hl|hk
      · exact (hs.agree _ _ (.inr (by simp [hl]))).trans (zl _ _ hl)
      · exact uk _ _ hk
  · intro x a hx
    refine hs.neg (z x) a ?_
    rw [ze, ze]
    by_cases had : a = d
    · subst a
      simp [hflip,hne]
    by_cases hae : a = e
    · subst a
      simp [hflip',hne]
    have nd : G.flip a ≠ d := fun h => hae (G.involutive.injective (h.trans hflip'.symm))
    have ne : G.flip a ≠ e := fun h => had (G.involutive.injective (h.trans hflip.symm))
    simp [had,hae,nd,ne,hx]
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact he.sum _ (uke _ hx) _ (Finset.mem_singleton_self _)
    · exact hs.sum _ (zld _) _ h
  · intro x y hx hy
    rw [Finset.sum_insert hout, add_comm]
    have al := hs.areas _ _ (zld x) (zld y)
    have ak := he.areas _ _ (uke x hx) (uke y hy)
    have drop {p : Dart V} {L : List (Dart V)} {X Y : Dart V → ℚ}
        (hX : ((p::L).map X).sum = 0) (hY : ((p::L).map Y).sum = 0)
        (eX : ∀ a ∈ L, X a = x a) (eY : ∀ a ∈ L, Y a = y a) :
        area ((p::L).map (pair X Y)) = area (L.map (pair x y)) := by
      have h : ((p::L).map (pair X Y)).sum = 0 := by rw [list_sum_pair,hX,hY]; rfl
      rw [List.map_cons,List.sum_cons] at h
      rw [List.map_cons, area_cons_closed _ _ h,
        List.map_congr_left (g := pair x y) (fun a ha => Prod.ext (eX a ha) (eY a ha))]
    rw [drop (zld x) (zld y) (zl x) (zl y)] at al
    rw [drop (uke x hx) (uke y hy) (uk x) (uk y), Finset.sum_singleton] at ak
    rw [List.map_append, area_append_closed]
    · exact congrArg₂ _ al ak
    · rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
      rfl
end Merge
private theorem partial_univ [Fintype V] (conn : G.Preconn) :
    ∃ l R, Partial G Finset.univ l R := by
  classical
  cases isEmpty_or_nonempty V
  · rw [Finset.univ_eq_empty]
    exact ⟨_,_,partial_empty G⟩
  let v : V := Classical.ofNonempty
  let T := Finset.univ.filter fun s => v ∈ s ∧ ∃ l R, Partial G s l R
  have ne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, _,_,partial_singleton G v⟩⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image Finset.card ne
  obtain ⟨hv,l,R,hp⟩ := (Finset.mem_filter.mp hs).2
  have all : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine (conn v w).induct (P := (· ∈ s)) hv ?_
    intro u i hu
    by_contra hout
    let d := (u,i)
    let e := G.flip d
    obtain ⟨l, hl⟩ := hp.front d hu hout
    have hx : (G.flip e).1 ∉ ({e.1} : Finset V) := by
      rw [show G.flip e = d from G.flip_flip d, Finset.mem_singleton]
      exact fun h => hout (h ▸ hu)
    obtain ⟨k,hk⟩ := (partial_singleton G e.1).front e (Finset.mem_singleton_self _) hx
    have h := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_insert_of_mem hv, _,_, Partial.insert d e rfl hout l k hl hk⟩)
    rw [Finset.card_insert_of_notMem hout] at h
    omega
  exact ⟨l,R,all ▸ hp⟩
end Route
theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]
namespace Route
private def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]
end Route
theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.partial_univ conn
  let l' := l.filter (p ·)
  have mem d : d ∈ l' ↔ p d := by
    simp only [l', List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun pd => ⟨?_, pd⟩⟩
    by_contra hd
    exact (h.used d (Finset.mem_univ _) hd).2 (fixed d pd)
  let Z := Route.wipe p
  have Z_def x d : Z x d = if p d then x d else 0 := rfl
  have sumZ x : (l.map (Z x)).sum = (l'.map x).sum := sum_map_ite_filter p l x
  refine ⟨l', h.nodup.filter _, mem, ⟨R.comp Z, ?_, ?_, ?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (if_pos ((mem d).mp hd))
  · intro x hb
    constructor
    · intro v
      exact h.sum (Z x) ((sumZ x).trans hb) _ (Finset.mem_univ _)
    · intro d hd
      have ne := mt (mem d).mpr hd
      have nf : ¬p (G.flip d) := by
        intro hf
        have : d = G.flip d := (G.flip_flip d).symm.trans (fixed _ hf)
        exact ne (by rwa [this])
      exact h.neg _ _ (by rw [Z_def, Z_def, if_neg ne, if_neg nf, neg_zero])
  · intro x y hx hy
    rw [totalArea_eq]
    refine (h.areas _ _ ((sumZ x).trans hx) ((sumZ y).trans hy)).trans ?_
    rw [show pair (Z x) (Z y) = (fun d => if p d then pair x y d else 0) by
      funext d
      unfold pair
      rw [Z_def,Z_def]
      split <;> rfl]
    exact area_map_ite_filter p l _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · intro d
      rw [← mem]
      exact (List.mem_iff_get).symm
    · rw [List.ofFn_get]
      exact r.openLift hl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {V I : Type}
public def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
public def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0
public def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0
private theorem representatives [Finite V] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  let := Fintype.ofFinite (Dart V)
  let f := Fintype.equivFin (Finset (Dart V))
  let cost (d : Dart V) := f {d,G.flip d}
  have sym d : cost (G.flip d) = cost d := by simp [cost, Finset.pair_comm]
  let src (d : Dart V) := p d.1
  let tgt (d : Dart V) := src (G.flip d)
  refine ⟨fun d => (src d,tgt d) ∈ G.arcs p s ∧
    ∀ e, src e = src d → tgt e = tgt d → cost d ≤ cost e,
    fun _ h => h.1, ?_, ?_⟩
  · rintro d ⟨ha,hm⟩
    constructor
    · obtain ⟨i,j,n,_⟩ := (mem_arcs ..).mp ha
      rw [show tgt (G.flip d) = src d by simp [tgt]]
      exact (mem_arcs ..).mpr ⟨j,i,n.symm,G.flip d,rfl,by simp [src]⟩
    · intro e h₁ h₂
      rw [sym, ← sym e]
      exact hm _ (by simpa [tgt] using h₂) (by simpa [tgt] using h₁)
  · intro i j hij
    obtain ⟨_,_,nne,h⟩ := (mem_arcs ..).mp hij
    change i ≠ j at nne
    obtain ⟨d,hd,hm⟩ :=
      (Finset.univ.filter (fun d => src d = i ∧ tgt d = j)).exists_min_image cost
        (by simpa [Finset.Nonempty, src, tgt] using h)
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hd
    have hm' e (a : src e = src d) (b : tgt e = tgt d) :=
      hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    refine ⟨d, ⟨⟨hij,hm'⟩,rfl,rfl⟩, ?_⟩
    rintro e ⟨⟨_,he⟩,a,b⟩
    have eq := f.injective (le_antisymm (hm' _ a b) (he _ a.symm b.symm))
    have : e ∈ ({d,G.flip d} : Finset (Dart V)) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_right fun he => nne (a.symm.trans (congrArg src he))
theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := representatives G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    have := hu _ hd
    rwa [src] at this
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    exists_routing (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))
  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    apply (nod i).map_on
    intro d hd e he' eq
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact arc _ _ ((mem _ _).mp hd)
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).Routing (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := {
    toFun := fun x => (r i).route (inpt i x)
    map_add' := fun x y => (r i).route.map_add (inpt i x) (inpt i y)
    map_smul' := fun c x => (r i).route.map_smul c (inpt i x)
  }
  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := {
    toFun := fun x d => piece _ x (mk d)
    map_add' := fun x y => funext fun d => congrFun ((piece _).map_add x y) (mk d)
    map_smul' := fun c x => funext fun d => congrFun ((piece _).map_smul c x) (mk d)
  }
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)
    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · rw [value _ (hflip d hd), value d hd, flip_flip]
        exact sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, ?_⟩
  intro x y sx sy hx hy ker
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq,
    ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {I : Type}
private def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0
private theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]
section
variable [Fintype I] [DecidableEq I]
open Finset
private theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by
    simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    obtain ⟨⟨hi,ha,hb⟩,he⟩ :
        (c i = d i ∧ c a = d a ∧ c b = d b) ∧ force c = force d := by
      simpa [f] using h
    funext j
    by_cases ji : j = i
    · rwa [ji]
    by_cases ja : j = a
    · rwa [ja]
    by_cases jb : j = b
    · rwa [jb]
    simpa [force,ji,ja,jb] using congrFun he j
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj
private theorem slots_many (i : I) : ∀ l : List I, l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * (∑ c : I → Fin 3, slots c i l) + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]
end
private structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2
private theorem RowOk.skip {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a : I) (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (fun h' => hj (.tail a h'))
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t
private theorem row_push {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a b : I) (ha : a ∉ l) (hb : b ∉ l)
    (g : c a = 1) (bl : c b = 2) :
    ∃ r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c (a::b::l) r' := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [g] at bl
  let tail : (Fin (n+1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ⟨⟨fun t k => t k.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane) := {
    toFun := fun t j =>
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j
    map_add' := by
      intro t u
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,ab.symm,Prod.mk_add_mk]
    map_smul' := by
      intro z t
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,Prod.smul_mk]
  }
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j := rfl
  have map_eq t : (a::b::l).map (r' t) = (t 0,0) :: (0,t 0) :: l.map (r (tail t)) := by
    have : l.map (r' t) = l.map (r (tail t)) :=
      List.map_congr_left fun j hj => by
        rw [at_j, if_neg (by rintro rfl; contradiction), if_neg (by rintro rfl; contradiction)]
    simp [at_j,ab.symm,this]
  refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [at_j, if_neg (by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.green _ _ hj
  · intro t j hj
    rw [at_j, if_neg (show j ≠ b by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.blue _ _ hj
  · intro t j hj
    simp only [List.mem_cons, not_or] at hj
    simp [at_j,hj.1,hj.2.1,h.outside _ _ hj.2.2]
  · intro t
    rw [map_eq]
    simp [h.diagonal]
  · intro t
    rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
    have : ∀ j, t (Fin.succ j) = tail t j := fun _ => rfl
    simp [this, wedge, h.diagonal]
    ring
private theorem rows (c : I → Fin 3) (i : I) : ∀ l : List I, l.Nodup →
    ∃ r : (Fin (slots c i l) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c l r
  | [], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | [_], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ : a ∉ b::l ∧ b ∉ l ∧ l.Nodup :=
      ⟨(List.nodup_cons.mp nod).1,List.nodup_cons.mp (List.nodup_cons.mp nod).2⟩
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    · rw [if_pos success]
      exact row_push h _ _ (fun h => ha (.tail _ h)) hb success.2.1 success.2.2
    · rw [if_neg success]
      exact ⟨r,(h.skip b hb).skip a ha⟩
private theorem area_axis {x y : I → ℚ} (l : List I) (h : x = 0 ∨ y = 0) :
    area (l.map (pair x y)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, list_sum_pair]
    rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]
private def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..
variable [Fintype I]
private theorem slot_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) (c : I → Fin 3) :
    ∑ i, slots c i (l i) ≤ s.card + s.card + k := by
  classical
  obtain ⟨test,htest⟩ := low
  choose r hr using fun i => rows c i (l i) (hn i)
  let D := (i : I) → Fin (slots c i (l i)) → ℚ
  let w (i j : I) : D →ₗ[ℚ] Plane :=
    (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))
  let X : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.fst ..).comp (w i j - w j i)
  let Y : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.snd ..).comp (w i j - w j i)
  let check := (((checks s l).comp X).prod ((checks s l).comp Y)).prod (test.comp X)
  suffices inj : Function.Injective check by
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at this
    unfold D at this
    rw [Module.finrank_pi_fintype] at this
    simpa using this
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro t ht
  have bal x (h : checks s l x = 0) : Balanced l x := by
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · rw [off i hi]; rfl
  have xij i j : X t i j = (r i (t i) j).1 - (r j (t j) i).1 := rfl
  have yij i j : Y t i j = (r i (t i) j).2 - (r j (t j) i).2 := rfl
  change ((checks s l (X t), checks s l (Y t)), test (X t)) = ((0,0),0) at ht
  simp only [Prod.mk.injEq] at ht
  have he := htest (X t) (Y t)
    (fun i j => by simp [xij]) (fun i j => by simp [yij])
    (bal _ ht.1.1) (bal _ ht.1.2) ht.2
  have ar i : area ((l i).map (pair (X t i) (Y t i))) = ∑ j, t i j ^ 2 := by
    by_cases hi : c i = 0
    · have eq : pair (X t i) (Y t i) = r i (t i) := by
        funext j
        unfold pair
        rw [xij,yij,(hr j).green _ _ (by simp [hi]),(hr j).blue _ _ (by simp [hi])]
        simp
      rw [eq, (hr i).area_sq]
    · have ti : t i = 0 := by
        funext j
        have := j.isLt
        have := slots_vanish c i hi (l i)
        omega
      rw [area_axis]
      · simp [ti]
      · by_cases g : c i = 1
        · right
          funext j
          simp [yij, ti, (hr j).blue _ _ (show c i ≠ 2 by simp [g])]
        · left
          funext j
          simp [xij, ti, (hr j).green _ _ g]
  simp_rw [ar] at he
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp he i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _))
open Finset
theorem length_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (hloop : ∀ i, i ∉ l i)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) :
    ∑ i, (l i).length ≤ 200*(s.card + k) := by
  classical
  rw [← sum_subset (s.subset_univ) (f := fun i => (l i).length)
    (fun i _ hi => by simp [off i hi])]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Fin 3))
  have lo := sum_le_sum (s := s) fun i _ => slots_many i _ (hn i) (hloop i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul] at lo
  have hi := sum_le_sum (s := univ) fun c _ =>
    (sum_le_sum_of_subset s.subset_univ).trans (slot_bound s l hn off k low c)
  rw [sum_const, card_univ, smul_eq_mul] at hi
  linarith [Nat.zero_le (Fintype.card (I → Fin 3) * k),
    Nat.zero_le (Fintype.card (I → Fin 3) * s.card)]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Finset Map
theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i := by simp [mem]
    have off i (hi : i ∉ s) : l i = [] := by
      simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ (Minor.length_bound s l nod hloop off k low)
    apply le_of_eq
    calc
      _ = ∑ x : I × I, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i : I, (l i).length := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show univ.filter (fun j => (i,j) ∈ G.arcs p s) = (l i).toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset] using (mem i j).symm,
          List.toFinset_card_of_nodup (nod i), Nat.cast_id]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskWindow ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub
namespace Window
open Map
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Window_finite_0 : ∀ {b k : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window b k), Finite self.V := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.finite
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Window_nonempty_1 : ∀ {b k : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window b k), Nonempty self.V := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.nonempty
variable {b : ℕ}
section
variable {k : ℕ}
public inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW
private structure Admissible (W : Window b k) (x : Fin b → Map.Plane)
    (u : Dart W.V → Map.Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t
private theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Map.Plane} {u : Dart W.V → Map.Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]
private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Map.Plane} {u : Dart newW.V → Map.Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)
theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]
theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]
end
variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)
public def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv
public def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2
public abbrev embedStub := Map.embedStub fun i => (W i).stub
theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd
theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])
theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)
private theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Map.Plane) (x : Fin b → Map.Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor
  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)
variable {W φ hinv}
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)
  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl
end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarProject ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
variable {b : ℕ} {D : Type}
namespace Knit
public def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum
public structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap
namespace Proj
variable {U L : Knit b D} {V : Type} (p : U.Proj L)
theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)
variable {x : Fin b → Bool}
theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩
@[simp] theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]
@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]
@[simp] theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]
@[simp] theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]
theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩
public def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩
@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl
theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf,
      and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f :=
        (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (Cfg.ext _ hg)⟩
theorem bijective_cfg
    (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  have unique (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
    refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
    obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
    exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))
  exact ⟨fun _ _ hh => (unique _).unique hh rfl, fun c => (unique c).exists⟩
end Proj
end Knit
namespace Kit
public structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))
namespace Refines
@[simp] theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]
variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}
theorem value (p : ∀ i, (U i).Refines (L i)) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  classical
  unfold bundleValue
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p i).bijective (x i))) _ _ (fun c => ?_)
  simp
end Refines
end Kit
private theorem code_one {X K : Type} [Finite X] (f : X → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧ (∀ x, enc (f x) < Nat.card X) := by
  classical
  refine ⟨fun k => if h : ∃ x, f x = k then Finite.equivFin X h.choose else 0,
    ?_, ?_⟩
  · intro k hk k' hk'
    change ∃ x, f x = _ at hk hk'
    simp only [dif_pos hk, dif_pos hk']
    intro he
    have : hk.choose = hk'.choose := (Finite.equivFin X).injective (Fin.ext he)
    exact hk.choose_spec.symm.trans ((congrArg f this).trans hk'.choose_spec)
  · intro x
    dsimp only
    rw [dif_pos (show ∃ x', f x' = f x from ⟨_,rfl⟩)]
    exact Fin.isLt _
private theorem code_two {X Y K : Type} [Finite X] [Finite Y] (f : X → K) (g : Y → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧
      (∀ x, enc (f x) < Nat.card X + Nat.card Y) ∧
      (∀ y, enc (g y) < Nat.card Y) := by
  classical
  obtain ⟨a, ha, hA⟩ := code_one f
  obtain ⟨e, he, hE⟩ := code_one g
  have hE' (k) (hk : k ∈ Set.range g) : e k < Nat.card Y := by
    obtain ⟨_, rfl⟩ := hk
    exact hE _
  refine ⟨fun k => if k ∈ Set.range g then e k else a k + Nat.card Y, ?_, ?_, ?_⟩
  · intro k hk k' hk'
    dsimp only
    split_ifs with h h' h'
    · exact he h h'
    · have := hE' _ h
      omega
    · have := hE' _ h'
      omega
    · exact fun hy => ha hk hk' (Nat.add_right_cancel hy)
  · intro x
    dsimp only
    split_ifs with h
    · exact (hE' _ h).trans_le (Nat.le_add_left ..)
    · gcongr
      exact hA _
  · simp [hE]
public def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap
theorem Socket.recode {X K : Type} [Finite X] (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  let f (z : X × Port × Bool) :=
    if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2
  obtain ⟨enc, hi, ha, he⟩ := code_two f (fun z : Subtype P × Port × Bool => f (z.1,z.2))
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨fun x i => (enc (s x i).1, enc (s x i).2), ?_, ?_, ?_⟩
  · intro x i y j
    constructor
    · intro h
      dsimp only
      rw [h]
      rfl
    · intro h
      apply Prod.ext
      · exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ (congrArg Prod.fst h)
      · exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ (congrArg Prod.snd h)
  · intro x i
    have h : Nat.card (Subtype P) ≤ Nat.card X := Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (ha (x,i,true)) (ha (x,i,false))).trans_le (by omega)
  · intro x hx i
    exact max_lt (he (⟨x,hx⟩,i,true)) (he (⟨x,hx⟩,i,false))
theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t)
    {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩
namespace Kit
public def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩
public instance (U : Kit b D) : Finite U.trim.K := Set.finite_range _
theorem card_trim_key (U : Kit b D) : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  change Nat.card (Set.range _) ≤ _
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
    (by simp [Nat.card_prod, Port])
theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]
public def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1
end Kit
public def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))
theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto
public structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1
namespace Deck
variable (L : Deck b D)
public def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _
public def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1
variable {V : Type}
theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap
variable {x : Fin b → Bool}
public def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows
theorem lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) :
    ∃ u, L.proj.cfg u = c := by
  classical
  by_contra! hnone
  have hempty : IsEmpty {u // L.proj.cfg u = c} :=
    ⟨fun u => hnone u.1 u.2⟩
  exact h (by simp [weight, finsum_eq_sum_of_fintype])
private theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩
open Classical in
theorem weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let S := {s : (v : V) → (L.rule (f v)).state //
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)}
  let A := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧
    G.Match (onPorts L.full.sock g)}
  let lift (s : S) : A :=
    ⟨(fun v => ⟨f v,s.1 v⟩), (fun _ => rfl), L.match_full.mpr ⟨hm,s.2⟩⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro s t h
      ext v
      exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val h) v)).2
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,rfl⟩ := sigma_decompose g hg
      exact ⟨⟨s,(L.match_full.mp h).2⟩,rfl⟩
  let := Fintype.ofFinite V
  let := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun s => G.Match (LocalRule.messages (fun v => L.rule (f v)) s))
      _ (by simp)]
  symm
  refine Fintype.sum_equiv ((Equiv.ofBijective _ hlift).trans e) _ _ (fun s => ?_)
  change ∏ᶠ v, _ = L.full.weight (e (lift s)).1.rows
  rw [he, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
end Deck
open Classical
variable {I : Type} [Fintype I]
variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let rearr : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
              (∀ i, (x : X i) × {y // π i y = x}) := {
    toFun p i := ⟨p.1 i, p.2 i⟩
    invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e := rearr.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl
public def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then cash (C.exponent j q) else 0
theorem Deck.bundle_eq {b : I → ℕ} (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
    simpa using (congrArg (fun c => (L i).cost c.rows) (u i).2.symm)
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
variable {K X V W I : Type} {b : ℕ}
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩
theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }
theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]
public def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap
namespace Window
variable {k : I → ℕ}
open Map (embedDart)
public def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap
theorem dart_cases {n : ℕ} (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P (w.stub i)) (ho : ∀ d, d ∉ Set.range w.stub → P d) (d) : P d := by
  by_cases h : d ∈ Set.range w.stub
  · obtain ⟨_,rfl⟩ := h
    exact hs _
  · exact ho d h
theorem flip_out {n : ℕ} (w : Window b n) {d : Dart w.V}
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := by
  rintro ⟨s,h⟩
  exact hd ⟨s, by simpa [w.fixed] using congrArg w.G.flip h⟩
public abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)
variable (w : ∀ i, Window b (k i))
public abbrev Vert := (i : I) × (w i).V
public abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) :=
  embedDart (V := fun i => (w i).V) i
theorem embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 1
  apply (w i).inj
  simpa [embedStub, Map.embedStub, embedDart, onDart, Prod.ext_iff] using h
theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  refine ⟨Equiv.ofBijective (fun s => ⟨embedStub w s, (hp _ _).mpr ⟨_,rfl⟩⟩) ?_,
    fun _ => rfl⟩
  refine ⟨fun _ _ h => embedStub_injective w (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  exact ⟨⟨i,s⟩, Subtype.ext (congrArg (embedDart (V := fun i => (w i).V) i) he)⟩
theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s (embedDart i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) :
    InBal (Multiset.tab (s ∘ embedStub w)) := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy using 1
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩
theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro h
    constructor
    · intro i d hd
      simpa only [flip_other w φ hinv i d hd] using! h (embedDart i d)
    · intro p
      simpa only [flip_stub] using! h (embedStub w p)
  · rintro ⟨hi,hf⟩
    refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
    · intro p
      rw [flip_stub]
      exact hf p
    · intro i d hd
      rw [flip_other _ _ _ _ _ hd]
      exact hi i d hd
end Window
namespace Grammar.Zipper
open Window
variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)
public def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)
public abbrev Key (K : Type) := Dart (Vert w) ⊕ K
public def external (s : Socket K) : Socket (Key w K) := (.inr s.1, .inr s.2)
theorem external_injective : Injective (external w (K := K)) := by
  simp [Injective, external]
open Classical in
public def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then
    external w (edge t h.choose)
  else
    (.inl (inc w t d), .inl (inc w t ((w t).G.flip d)))
public def sock (r : Vert w) (p : Port) : Socket (Key w K) :=
  socket w edge r.1 (r.2,p)
theorem socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have h : (w t).stub i ∈ Set.range (w t).stub := ⟨_,rfl⟩
  rw [socket, dif_pos h, (w t).inj h.choose_spec]
theorem inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]
theorem socket_unique (t : T) (d : Dart (w t).V) (hd : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port)
    (h : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  rw [socket, dif_neg hd, sock, socket] at h
  split at h
  · simp [external] at h
  · have he := Sum.inl.inj (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
theorem count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (v v' : (w t).V) :
    m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  refine ((w t).conn v v').const (fun v => m.count ⟨t,v⟩) ?_
  refine (w t).dart_cases (fun i => by rw [(w t).fixed]) ?_
  intro d hd
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ ((w t).flip_out hd)) (inside w edge t d hd)
public def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩
open Classical in
public def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst
section
open Classical
private theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]
private theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]
@[simp] theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl
theorem flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h t _ _
end
variable (f : I → T)
public abbrev windows (i : I) : Window b (k (f i)) := w (f i)
public abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩
theorem tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
public abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2
theorem sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      external w (stubs edge f s) :=
  socket_stub ..
theorem matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (hinv : Involutive φ) (hφ : Fits φ (stubs edge f)) :
    (glue (windows w f) φ hinv).Match (onPorts (sock w edge) (present w f)) := by
  rw [match_glue_iff]
  refine ⟨fun i => inside w edge (f i), ?_⟩
  intro s
  simp only [comp_apply, sock_stub, hφ s]
  rfl
theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔
      InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    let p (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have hstub (i : I) (d : Dart (w (f i)).V) :
        p (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases hd : d ∈ Set.range (w (f i)).stub <;> simp [socket, p, external, hd]
    rw [← inBal_map (external w) (fun _ => rfl) (external_injective w),
        Multiset.map_tab, ← funext (sock_stub w edge f)]
    exact inBal_boundary (windows w f) (s := onPorts (sock w edge) (present w f))
      p (fun _ => and_comm) hstub h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩
theorem injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  simpa [present] using h
theorem injective_sock (hf : Injective f) (hs : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let s := onPorts (sock w edge) (present w f)
  have internal (i : I) (d : Dart (windows w f i).V)
      (hd : d ∉ Set.range (windows w f i).stub) (e : Dart (Vert (windows w f)))
      (he : s e = s (inc (windows w f) i d)) :
      e = inc (windows w f) i d := by
    obtain ⟨h₁,h₂⟩ := socket_unique w edge (f i) d hd _ _ he
    exact Prod.ext (injective_present w f hf h₁) h₂
  rw [Injective]
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h e he => (internal i d h e he.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h he => internal i d h _ he)
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs (external_injective w he)]
end Grammar.Zipper
namespace Window
variable {k : I → ℕ} (w : ∀ i, Window b (k i))
 public structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l
namespace Boundary
theorem ext {φ : Stubs k → Stubs k} {l : ℕ} {x y : Boundary φ l} (h : x.msg = y.msg) : x = y := by cases x; cases y; cases h; rfl
variable {φ : Stubs k → Stubs k} {l : ℕ}
public def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩
public def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)
public instance [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _
theorem card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l * ∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sigma, two_mul,
    pow_mul, pow_add]
  simp only [Nat.card_fin]
  exact le_rfl
end Boundary
open Classical
private theorem match_filter [Finite I] {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ)
    (hsmall : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ hinv).Match s then r else 0) =
      ∑ y : Boundary φ l,
        if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
        then r else 0 := by
  have leg (y : Boundary φ l)
      (h : ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)) :
      y.msg = s ∘ embedStub w :=
    funext fun d => ((h d.1).leg d.2).symm
  split
  · rename_i hm
    obtain ⟨hi,hf⟩ := (match_glue_iff ..).mp hm
    let y : Boundary φ l := ⟨_,hf,fun _ => hsmall _⟩
    rw [Fintype.sum_eq_single y]
    · exact (if_pos fun i => ⟨hi i, fun _ => rfl⟩).symm
    · exact fun z hz => if_neg fun h => hz (Boundary.ext (leg z h))
  · rename_i hm
    symm
    refine Finset.sum_eq_zero fun y _ => if_neg fun h => hm ?_
    refine (match_glue_iff ..).mpr ⟨fun i => (h i).flip, ?_⟩
    rw [← leg y h]
    exact y.fits
public def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub
variable [Fintype I]
theorem factor {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (r : Vert w → LocalRule)
    (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ hinv).Match (LocalRule.messages r s) then
        ∏ᶠ v, (r v).wt (s v)
      else 0)
    = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let (i : I) := Fintype.ofFinite (w i).V
  let (v : Vert w) := Fintype.ofFinite (r v).state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w hinv (l := l) (LocalRule.messages r s)
    (fun d => ⟨(h d.1).fst (s d.1) d.2, (h d.1).snd (s d.1) d.2⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state) _ _ fun s => ?_
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!
theorem deck_factor {D : Type} (L : Deck b D)
    {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows)
    (hm : (glue w φ hinv).Match (onPorts L.sock f))
    {l : ℕ} (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) := by
  rw [L.weight_eq c hf hm]
  exact factor w hinv (fun v => L.rule (f v)) h
end Window
variable {Y D : Type}
public def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}
section
variable (t : X → Option (Fin b)) (β : X → Bool)
theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]
theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he
theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]
theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl
theorem observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map, Multiset.map_tab]
  rfl
theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..
end
namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
public def obs (m : Multiset L.R) := observations L.terminal L.bit m
public def terms (m : Multiset L.R) := (L.obs m).card
theorem roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ :=
  (count_observations ..).symm
theorem exposes_obs (m : Multiset L.R) :
    L.Exposes x m ↔ ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  simp only [obs, mem_observations]
  constructor
  · rintro h i y ⟨r,hr,he,rfl⟩
    exact h r hr i he
  · exact fun h r hr i he => h i _ ⟨r,hr,he,rfl⟩
theorem valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧
      ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs, ← exposes_obs]
  exact ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
theorem terms_zero (m : Multiset L.R) :
    L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms, obs, Multiset.card_eq_zero, observations_eq_zero]
theorem Valid.terms {L} {m : Multiset (L : Knit b D).R} (h : L.Valid x m) :
    L.terms m = b := by
  suffices (L.obs m).map Prod.fst = Finset.univ.val by
    simpa [Knit.terms] using congrArg Multiset.card this
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  rw [Multiset.ext]
  intro i
  rw [obs, count_observations, Multiset.map_tab, Multiset.count_tab]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  simp
  exact Fintype.card_eq_one_iff.mpr ⟨⟨v,hv⟩, fun y => Subtype.ext (hu y y.2)⟩
theorem terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun x => L.terms (f x))).sum := by
  rw [terms, obs, observations_bind, Multiset.card_bind]
  rfl
theorem mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun x => L.mass q (f x))).sum := by
  rw [mass, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun x => L.cost (f x))).sum := by
  rw [cost, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem card_le_mass {q : ℕ} (hq : 0 < q) (m : Multiset L.R) :
    m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hq) ih
end Knit
namespace Grammar
theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩
theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y
private theorem read_list {a b : List X} {c d : List (Option X)}
    (h : a.map some ++ none :: c = b.map some ++ none :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      simpa using ih h
theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) (y : Y) := is.flatMap fun i => (f y i).map some ++ [none]
  have read (is : List I) (y z : Y) (h : enc is y = enc is z) :
      ∀ i ∈ is, f y i = f z i := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have he : (f y i).map some ++ none :: enc is y =
          (f z i).map some ++ none :: enc is z := by simpa [enc] using h
      obtain ⟨h₁,h₂⟩ := read_list he
      simpa using And.intro h₁ (ih h₂)
  have inj : Injective (enc Finset.univ.toList) :=
    fun y z h => hf (funext fun i => read _ y z h i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj fun y => ?_).2
  simpa [enc, List.length_flatMap, Finset.sum_add_distrib] using hn y
theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m)
    {f : Y → ∀ i, Multiset (Z i)} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key (i : I) : Z i ↪ Fin m :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hm i))
  have inj : Injective (fun y i => ((f y i).map (key i)).toList) := by
    intro y z h
    refine hf (funext fun i => Multiset.map_injective (key i).injective ?_)
    simpa using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun h i)
  simpa using card_lists inj (n := n) (fun y => by simpa using hn y)
end Grammar
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReplace ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function Window
public structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap
namespace CutDeck
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)
public def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2
theorem outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  have : (onPorts L.sock f d).2 = (onPorts L.sock f (G.flip d)).1 :=
    congrArg Prod.fst (hm d).symm
  rw [outer, this, onPorts, onPorts, L.own, L.own]
public structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k
 public structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows
variable {L}
namespace Desc
theorem ext {x y : L.Desc} (h : x.rows = y.rows) : x = y := by cases x; cases y; cases h; rfl
variable (d : L.Desc)
public def layout : L.Layout := d.spec.choose
public abbrev k := d.layout.k
public abbrev W : Window b d.k := d.layout.W
public abbrev row (v : d.W.V) : L.R := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec
public def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)
public abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)
public abbrev size := d.rows.card
public abbrev terms := L.terms d.rows
public abbrev mass (q : ℕ) := L.mass q d.rows
public abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ cap := d.card ▸ d.layout.small
theorem k_le : d.k ≤ 4 * d.size := by
  simpa [Nat.card_prod, d.card, mul_comm] using
    Nat.card_le_card_of_injective _ d.W.inj
theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos
theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]
theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)
end Desc
variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2
public instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id)
    (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p (v : V) := L.part (f v) = i
  let H := G.induce p
  have conn : H.Preconn := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have fixed (d) (hd : S d) : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep (v : Subtype p) (ht : L.terminal (g v) ≠ none) :
      p (G.flip (v,0)).1 := by
    rw [hp.stub v.1 ht]
    exact v.2
  obtain ⟨v,hv⟩ := hi
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := H
    conn := conn
    stub := stub
    inj := inj
    fixed := fun s => fixed _ ((range _).mp ⟨_,rfl⟩)
    terminal := L.terminal ∘ g
    term_fixed := by
      intro u ht
      rw [show H = G.induce p from rfl, G.induce_flip_of_pos _ _ (sep u ht)]
      simp [hp.stub u.1 ht]
    sep := fun u ht h => (range _).mp h (sep u ht)
  }
  refine ⟨⟨Multiset.tab g, ⟨{
    k := k
    W := W
    row := g
    id := i
    part := fun u => u.2
    leader := ?_
    term := fun _ => rfl
    small := cut.small i
    cross := ?_
    inside := ?_
    lift := lift
    pos := ?_
  }, rfl⟩⟩, rfl⟩
  · obtain ⟨w,hw,hn⟩ := cut.leader v
    exact ⟨⟨w,hw.trans hv⟩, hn.trans hv⟩
  · rintro ⟨⟨u,hu⟩,j⟩
    refine (L.outer_iff hm (u,j)).trans (Iff.trans ?_ (range _).symm)
    change L.part (f u) ≠ _ ↔ L.part (f (G.flip (u,j)).1) ≠ i
    change L.part (f u) = i at hu
    rw [hu]
    exact ne_comm
  · rintro ⟨u,j⟩ hd
    have hn : p (G.flip (u.1,j)).1 := not_not.mp (fun h => hd ((range _).mpr h))
    dsimp only [W, H]
    rw [G.induce_flip_of_pos _ _ hn]
    exact hm (u.1,j)
  · intro he
    by_contra hk
    have all (w : V) : p w := (hp.preconn v w).induct hv (by
      intro u j hu
      by_contra hc
      obtain ⟨s,_⟩ := (range (⟨u,hu⟩,j)).mpr hc
      exact hk (Fin.pos s))
    obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
    cases hw.symm.trans (he ⟨w,all w⟩)
public def flat (p : Multiset L.Desc) := p.bind Desc.rows
theorem cover [HasOpenLift] (c : L.Cfg x) :
    ∃ p : Multiset L.Desc, flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid (v : V) := L.part (f v)
  let I := Set.range pid
  choose d hd using fun i : I => realize hv i i.2
  let e : ((i : I) × {v // pid v = i}) ≃ V := {
    toFun p := p.2.1
    invFun v := ⟨⟨pid v, v,rfl⟩,⟨v,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨v,h⟩⟩
      change pid v = i at h
      subst i
      rfl
    right_inv _ := rfl
  }
  have : Finite I := Set.finite_range pid
  refine ⟨Multiset.tab d, ?_⟩
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl
section
variable {I : Type} (d : I → L.Desc)
public abbrev arity (i : I) := (d i).k
public abbrev windows (i : I) : Window b (arity d i) := (d i).W
public abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2
theorem tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,
      ← funext (fun i => (d i).tab_row)]
  rfl
theorem terminal_present :
    L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => (Desc.layout (d v.1)).term v.2 |>.symm
public abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2
theorem cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub :=
  (d i).layout.cross p
theorem glue_match {φ : Stubs (arity d) → Stubs (arity d)} (hinv : Involutive φ)
    (hφ : Fits φ (stubs d)) :
    (glue (windows d) φ hinv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩
variable [Finite I]
theorem bal_flat :
    Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    exact inBal_boundary (windows d) (s := onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d) h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩
theorem id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  have : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := hinj ((hu.trans he).trans hv.symm)
  exact congrArg Sigma.fst this
theorem desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ h => id_injective d hv (congrArg (fun d => d.layout.id) h)
open Classical in
private theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩
end
open Classical in
private theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]
theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)
theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]
public structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Grammar_CutDeck_Exhibit_finite_0 : {b : ℕ} → {D : Type} → {rate cap : ℕ} → {x : Fin b → Bool} → {L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck b D rate cap} → {c : L.Cfg x} → (self : L.Exhibit c) → Fintype self.I := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.finite
theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp (hp.symm ▸ c.valid.bal))
  exact ⟨⟨I,d,hp,φ,hinv,hφ⟩⟩
namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid
theorem inj : Injective P.d := desc_injective P.d P.valid
theorem tab : Multiset.tab (present P.d) = c.rows :=
  (tab_present _).trans P.rows
theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm
public abbrev disk : Map (Vert (windows P.d)) := glue (windows P.d) P.φ P.inv
theorem realized : P.disk.Match (onPorts L.sock (present P.d)) :=
  glue_match P.d P.inv P.fits
theorem panel : P.disk.Panel (terminals (windows P.d)) := by
  rw [← terminal_present]
  exact (c.valid.sound P.tab P.realized).2
theorem stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))
theorem size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  rfl
theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos)
theorem terms : ∑ i, (P.d i).terms = b := by
  refine Eq.trans ?_ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]
theorem mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hcut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have hb := hcut.bound 0 P.panel.sparse
  rw [mul_zero, add_zero] at hb
  rw [← P.tab, Multiset.card_tab]
  suffices (∑ i, (P.d i).k) = P.disk.cross pid by
    rw [this]; exact hb
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    (fun i d => (L.outer_iff P.realized _).symm.trans (cross P.d i d))
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp [arity]
public abbrev Data (l : ℕ) := Boundary P.φ l
theorem data_card (l : ℕ) :
    Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..
end Exhibit
public def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule
theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l : ℕ}
    (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) L.toDeck P.inv c P.tab P.realized (fun v => hs (present P.d v))
public structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ
namespace Alt
variable {d : L.Desc} (a : Alt d)
public def size := Nat.card a.W.V
public def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
public def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule
end Alt
public structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)
namespace Catalog
variable {E : Type} (C : L.Catalog E)
public abbrev J (d : L.Desc) := Fin (C.count d)
public abbrev Tag := (d : L.Desc) × C.J d
public abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W
public abbrev edge (t : C.Tag) := t.1.edge
public abbrev R := Vert C.win
public def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2
public def terminal (r : C.R) := (C.win r.1).terminal r.2
public abbrev sock := Zipper.sock C.win C.edge
public def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)
public def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)
public abbrev pack := Zipper.pack C.win
theorem bal_after (p : Multiset C.Tag) :
    Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, sock, Zipper.balanced, before, Multiset.map_tab, bal_flat]
theorem obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [after, observations_bind, before, flat, Knit.obs, observations_bind,
      Multiset.bind_map]
  congr 1
  funext t
  rw [Zipper.rows, observations_tab]
  exact (C.alt _ _).obs
theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..
theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) :
    C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h
private theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩
  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel
theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv
open Classical in
public def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2
theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)
public def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩
section
variable {c : L.Cfg x} (P : L.Exhibit c)
public abbrev Choices := (i : P.I) → C.J (P.d i)
public abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩
public abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)
theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows
public def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩
theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]
private theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩
theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  exact ⟨j,Knit.Cfg.ext _ ((congrArg C.after hj).trans (C.after_pack u.valid.bal))⟩
theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2
public def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩
theorem equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl
end
theorem charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact .inl rfl
  · exact .inr rfl
theorem cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let := Fintype.ofFinite (C.win t).V
  erw [Knit.cost, Zipper.rows, Multiset.map_tab, Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  · rw [if_pos rfl]
  · exact fun _ h => if_neg h
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem size (j : C.Choices P) :
    (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after _).card = _
  rw [after, tags, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl
theorem mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after _) = _
  erw [after, tags, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass, Zipper.rows, Multiset.map_tab]
  rfl
theorem cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after _) = _
  erw [after, tags, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _
theorem weight {l : ℕ} (hs : ∀ d j v, ((C.alt d j).rule v).Small l)
    (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => hs (P.d v.1) (j v.1) v.2)
end Catalog
end CutDeck
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
public structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)
theorem Well.card {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)) (h.records K)
public structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)
public def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K
theorem overhead_mono {e n' Z' d d' : ℕ}
    (hn : n ≤ n') (hZ : Z ≤ Z') (hd : d ≤ d') :
    overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega
section
variable [NeZero b] {U : Kit b D}
public structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)
namespace Reset
variable (p : Reset U rate K w Z n)
public abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))
public def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)
public abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
public def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))
public abbrev Tile := {e // p.test e}
public abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1
public def terminal (r : p.Tile) := (p.data r).1
public def name (r : p.Tile) := p.cert.name r.1.self.2.1
public def part (r : p.Tile) := p.sep.key r.1.self.2.2
public abbrev sock (r : p.Tile) := r.1.sock
public def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
variable {V : Type}
theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v
theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2
theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)
theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))
variable [Finite D]
public def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩
public def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2
theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)
public def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)
theorem deck_heat (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states (r : p.deck.R) :
    Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  refine le_trans ?_ (p.well.records _)
  exact Nat.card_le_card_of_injective (fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩)
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e)
theorem footprint {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have c : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have lab : Nat.card p.Label ≤ maxLabel := by
    unfold Label Profile maxLabel
    simp only [Nat.card_prod, show Nat.card (Option (Fin b)) = b+1 by simp,
      Nat.card_fin, Nat.card_fun, c,
      show Nat.card Bool = 2 by simp]
    gcongr
    exact p.cert.card.trans (by gcongr)
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  exact r.trans (by gcongr)
theorem ready {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).2)
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := {
    card := (p.states r).trans (by
      have := p.deck_heat r
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega)))
    fst s i := (le_max_left ..).trans_lt (p.max_send s.1 i)
    snd s i := (le_max_right ..).trans_lt (p.max_send s.1 i)
    wt := p.deck.cheap r
  }
  clean r h := {
    card := (p.states r).trans (by
      rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega))
    fst s i := (le_max_left ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    snd s i := (le_max_right ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    wt := p.deck.cheap r
  }
end Reset
end
theorem reset [Finite D] [HasPanelCert] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  let p : Reset U rate K w Z n := {
    well := h
    cert := cert
    sep := sep
    send := send
    same := hs
    max_send := by
      intro r i
      refine (h₁ r i).trans_le ((Nat.mul_le_mul_right _ h.card).trans ?_)
      rw [show 16 = 2^4 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, mul_add]
      have : w ≤ (K+1)*w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    max_clean := by
      intro r hr i
      refine (h₂ r hr.le i).trans_le ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  }
  exact ⟨p.deck, ⟨p.refines⟩, p.ready hb hsep hc⟩
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i : X, n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n hm
namespace Init
variable (S : Slab b)
public def socket (v : S.V) (i : Port) : Socket (Dart S.V) :=
  ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match (onPorts (socket S) id) := by
  intro d
  simp [socket, onPorts]
theorem socket_inj : Injective (onPorts (socket S) id) :=
  fun _ _ h => congrArg Prod.fst h
theorem uniform [DecidableEq S.V] {m : Multiset S.V}
    (hm : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have h1 {x : S.V} {i : Port} (y j) (e : socket S y j = socket S x i) :
      y = x ∧ j = i :=
    Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    (fun d => hm.count_eq h1 h1 (socket_match S d))
theorem canonical (r : Fin b) {m : Multiset S.V} (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) :
    m = Multiset.tab id := by
  classical
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  have hup : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    have h := le_trans (Multiset.count_le_card v _) hr
    simpa [Multiset.count_filter, hv] using h
  rw [Multiset.ext]
  intro u
  have : m.count u = 1 := le_antisymm
    (le_trans (uniform S hm u v).le hup)
    (le_trans (Multiset.count_pos.mpr hw) (uniform S hm w u).le)
  rw [this, Multiset.count_tab]
  simp
public abbrev R := (v : S.V) × (S.rule v).state
public def sock (r : R S) (i : Port) :=
  Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)
variable {V : Type}
theorem canonical_of [Finite V] (hne : Nonempty V) (r : Fin b)
    {G : Map V} {f : V → R S}
    (hm : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun r => S.terminal r.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne, ← Multiset.card_eq_zero, Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp (hm d)).1⟩
  · simpa using hr
variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)
public def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
theorem rows_map {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) ⟨0,hb⟩ hm hv.roots.le
public abbrev Assignment := (v : S.V) → (S.rule v).state
public abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
public def Good (x : Fin b → Bool) (a : Assignment S) : Prop :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i
theorem good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,hm d⟩⟩,
      ?_, Knit.exposes_tab.mpr hx⟩
    exact Knit.roots_eq_of_panel (G := S.G) S.panel
  · intro hv
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    have pm : G.Match (onPorts (socket S) id) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain rfl := pm.unique (socket_match S) (socket_inj S)
    exact ⟨fun d => (Socket.pair_swap.mp (hm d)).2, Knit.exposes_tab.mp hv.exposes⟩
private theorem tile_exists {m : Multiset (R S)}
    (he : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq he
  have h (v : S.V) : ∃ s, (⟨v,s⟩ : R S) = g v :=
    (show ∀ (r : R S), r.1 = v → ∃ s, (⟨v,s⟩ : R S) = r from
      by rintro ⟨_,s⟩ rfl; exact ⟨s,rfl⟩) _ (hg v)
  choose a ha using h
  exact ⟨a,congrArg _ (funext ha)⟩
theorem value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite (Assignment S)
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun a _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ (by simp)]
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x :=
    ⟨_, (good_iff S hb hs ..).mp a.2⟩
  have hf : Bijective f := by
    constructor
    · intro a c h
      have he : tile S a = tile S c :=
        Multiset.tab_ext injective_id (p := Sigma.fst)
          (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows h)
      exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun he v)).2)
    · intro c
      obtain ⟨a,ha⟩ := tile_exists S (rows_map S hb hs c)
      exact ⟨⟨a,(good_iff S hb hs ..).mpr (ha.symm ▸ c.valid)⟩, Knit.Cfg.ext _ ha⟩
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun a => ?_
  change _ = (kit S hb hs).weight (Multiset.tab _)
  erw [Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
theorem size {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map S hb hs, Multiset.card_tab]
  exact hs.size
theorem mass {x : Fin b → Bool} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  refine le_trans ?_ (size S hb hs c)
  simp [Knit.mass, kit]
theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card (kit S hb hs).R :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size (fun v => (hs.small v).card)
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
theorem cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost, kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, zero_add, ih]
public def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩
end Init
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
public def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows
public def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows
theorem size_le_volume {L : ∀ i, Knit (b i) D} {q : ℕ} (hq : 0 < q)
    (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c :=
  Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _
section
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
theorem volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
theorem bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
end
public def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}
theorem Budgeted.of_proj {U L : ∀ i, Kit (b i) D}
    (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) :
    Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p, ← bill_proj p]
  exact h _
theorem Budgeted.on_deck {L : ∀ i, Deck (b i) D}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg (x i))
    (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) :
    volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight (hw i (Finset.mem_univ _))
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1
theorem card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ b i from hb i)
namespace Init
variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)
theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      cash j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  classical
  have ha : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue, cost, Finset.sum_const_zero, ha, ↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  simp [CostGate.exponent]
theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  intro c _
  refine ⟨le_trans ?_ h,hP _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init
theorem Ready.count {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : (∑ i, b i) ≤ N)
    (A : Finset (∀ i, (L i).Cfg (x i))) (hA : ∀ c ∈ A, volume q c ≤ N) :
    A.card ≤ 2^(2*w*N) := by
  have hc (i) : Nat.card (L i).R ≤ 2^w - 2 := by
    exact Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  have count := card_soups hc
    (f := fun c : A => fun i => (c.1 i).rows)
    (fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext _ (congrFun e i)))
    (fun c => (size_le_volume hq c.1).trans (hA _ c.2))
  have hI := (card_le_terms fun i => (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _), ← pow_mul] at count
  refine count.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr
theorem Well.tiny_trim {b : ℕ} {U : Kit b D} (h : Well U K w Z n)
    {width height : ℕ} (hr : (K+1)*w + 3 ≤ width) (hz : Z ≤ 2^height) :
    Tiny U.trim width height where
  records := h.card.trans (Nat.pow_le_pow_right (by decide) (by omega))
  finiteKey := inferInstance
  alphabet := by
    calc
      _ ≤ Nat.card U.R * 8 := U.card_trim_key
      _ ≤ 2^((K+1)*w + 3) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h.card
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge r d).trans (by exact_mod_cast hz)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open CutDeck
public structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K
public def patchBits (w : ℕ) := 2*w
namespace Params
variable (p : Params)
public def rate := 12*p.a
public def q := 4*p.a*(p.K+1)
public def damage := 48*p.a*p.K * p.q^p.K
public def B := 2*p.damage
public def F := 1000*(p.K+1)
public def C := p.F*(12*p.K) + 2*p.F + 4
public def L := max (8*p.B*(p.C+2)) (2*p.M+1)
public def H := 2*p.B*p.L
public def bits (w : ℕ) := p.F * patchBits w
theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)
theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))
theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
public def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0
public def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp
end Params
variable {D : Type}
public structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0
theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ
public inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq
public instance : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩
public abbrev Extended (D : Type) := D ⊕ Field4
theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field4),
    show Fintype.card Field4 = 4 from by decide]
public def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e
theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption
namespace Params
variable (p : Params)
public def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent
public def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)
public def depth (w N : ℕ) := 2*p.L * patchBits w * N
theorem gate_ok {w N S : ℕ} {G : CostGate D}
    (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hL : p.L * patchBits w * N ≤ S :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) hd
  have hN : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) (by simp),
    four_bound h.limit (by simpa) ?_ (by simpa) (by simp), rfl, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hL
section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)
theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]
theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]
theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]
private theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption
theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, forall_fields]
  simp only [Finset.sum_apply, gate, tariff, four, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  apply and_congr Iff.rfl
  omega
end
variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}
public def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)
public structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e
theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))
private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0
private theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega
private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)
section
variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))
private def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e
private theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  have he := h
  simp [low, high] at he
  constructor
  · have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
      exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
    linarith
  · unfold H
    push_cast
    omega
private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)
end
public def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, Expands (d.value y) (fun i => (a i).e) (fun i => (a i).value y) := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change Expands (d.value y) (fun _i : Fin 1 => 0) (fun _ => d.value y)
    cases flavor <;> simp [Expands]
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩
public structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    Expands (d.value y) (fun i => (A.alt d i).e) (fun i => (A.alt d i).value y)
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e
theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    h,hc,ha,he,fun _ _ => rfl⟩
public def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
namespace Correct
variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h
theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)
theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)
omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)
theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)
theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small
theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small
theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (p.LH.trans (Nat.le_add_right _ p.M))).trans (show (p.H+p.M)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.H+p.M)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine four_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · rw [abs_neg]
    exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))
theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw
omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans (by unfold C; omega))
theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y
theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y
theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))
end Correct
variable {I : Type} [Fintype I]
    {N S : ℕ} {G : CostGate D} {j : ℤ}
theorem joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N)
    (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, Expands (x y i) (e i) (v y i)) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j
        (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  classical
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
    (k := 2 * p.bits w * N) ?_ (by simpa using hy) ?_
  · intro y _
    have h := expands_prod p.B p.C p.L (patchBits w) N _ e (v y)
      (x y) p.bpos (Nat.mul_pos (by decide) hw) (le_max_left ..)
      (hg.nonpos ha) hc hj (hx y) (hv y) (hex y)
    rw [Finset.sum_filter] at h
    simp only [CostGate.coeff, accept_sum, exponent_sum,
      ha, hm, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Int.cast_prod]
    exact h
  · unfold C bits
    ring_nf
    omega
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N)
    (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hclip : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ) * patchBits w ≤ e i)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  constructor
  · have lo := hclip.2.1
    have hi := hclip.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
    rw [← sum_low, B, mul_assoc] at lo
    rw [← sum_high] at hi
    change (2*p.damage) * (∑ i, p.high w (e i)) ≤ N at hi
    rw [mul_assoc] at hi
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_add p.damage, mul_assoc] at h
    omega
  · have h := hclip.lower he hc
    unfold depth
    push_cast
    simpa only [neg_mul] using h
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
namespace Step
open Classical CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}
public abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}
variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))
public abbrev Parts := (i : I) × (P i).I
public abbrev desc (s : Parts P) := (P s.1).d s.2
public abbrev J (s : Parts P) := (A s.1).J (desc P s)
public abbrev Choices := ∀ s, J A P s
public abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t
public def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))
public abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)
public abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)
theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q
theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms
theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost
theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)
theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(2 * p.bits w * N) := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (P i).data_card (p.bits w))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans hv)
  rwa [Fintype.sum_sigma] at h
theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h
theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)
theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]
theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
include P in
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw hg (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)
theorem bound_next [SparseGenus] (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨-,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)
variable [HasOpenLift]
theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩
variable [SparseGenus]
theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hw ht z ha
theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩
omit h [HasOpenLift] [SparseGenus] in
private theorem sum_near {X : Type} [Fintype X] {f g : X → ℝ}
    {n m k : ℕ} (B : Finset X) (hf : ∀ x, x ∉ B → f x = 0)
    (hg : ∀ x, x ∉ B → g x = 0)
    (hb : ∀ x ∈ B, Near (err n) (f x) (g x))
    (hc : B.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ x, f x) (∑ x, g x) := by
  rw [← Finset.sum_subset (B.subset_univ) (fun x _ => hf x),
    ← Finset.sum_subset (B.subset_univ) (fun x _ => hg x)]
  exact Near.sum_budget hb hc hm
theorem near {P : ℤ → Prop}
    (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw hg ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
end Step
namespace Params
variable (p : Params)
public def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m
public def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)
public def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)
public def dim (r : ℕ) := 1 + 4*r
public def terminals (z : ℕ) (s : Scale) := s.N * s.B z
public def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)
public structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)
variable (m z t : ℕ) (s : Scale)
theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)
theorem area_mono : Monotone (area m s) := by
  intro x y h
  unfold area
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  unfold cap
  gcongr
  omega
theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega
theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos
theorem quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos)
    (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
theorem quota_step {r} (hr : r < s.T) :
    p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]
theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by
  simp [quota, terminals]
namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))
theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)
theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)
theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr
theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))
theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)
end Plan
variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))
public structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Grammar_Params_Stage_finite_0 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {p : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params} {m z t : ℕ} {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {X : Type} {b : X → ℕ} {S : (x : X) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b x)} {r : ℕ} (self : p.Stage m z t s S r), Finite self.D := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.finite
namespace Plan
variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)
theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch _ (start_width _ _ _)) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [if_neg (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)
theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim π.final_width π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [if_neg s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩
theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)
end Plan
open Filter
public abbrev large : Filter Scale := comap Scale.T atTop
theorem large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ he => he.symm ▸ h)
theorem large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 := by
  filter_upwards [large_T i] with s h
  rw [s.B_one]
  exact h.trans Nat.lt_two_pow_self.le
public def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)
namespace Cost
variable {d e : ℕ} {x y : Scale → ℕ}
theorem const (x : ℕ) : Cost 1 (fun _ => x) := by
  simpa [Cost, Scale.B_one] using large_B x
theorem B (i : ℕ) : Cost 2 (fun s => s.B i) := by
  filter_upwards [large_T i] with s h
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
private theorem budget (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => max (x s + y s) (x s * y s)) := by
  filter_upwards [hx,hy,large_T 2] with s h₁ h₂ hs
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x s ≤ 2^m := h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y s ≤ 2^m := h₂.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
theorem add (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s + y s) :=
  (budget hx hy).mono fun _ h => (le_max_left ..).trans h
theorem mul (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s * y s) :=
  (budget hx hy).mono fun _ h => (le_max_right ..).trans h
theorem pow_aux (hx : Cost d x) (hy : ∀ᶠ s in large, y s ≤ s.T^e) :
    Cost (d+e) (fun s => x s ^ y s) := by
  filter_upwards [hx,hy] with s h₁ h₂
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₂)
theorem pow (hx : Cost d x) (n : ℕ) : Cost (d+1) (fun s => x s ^ n) :=
  hx.pow_aux (by simpa using large_T n)
theorem powT (hx : Cost d x) : Cost (d+1) (fun s => x s ^ s.T) :=
  hx.pow_aux (by simp)
theorem below (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      ((show 10^3 ≤ horizon by
        rw [horizon_eq]
        exact Nat.pow_le_pow_right (by decide) (by decide)).trans s.far_large)))
    s.T_small
theorem close (hx : Cost d x) (h : d ≤ 1000) :
    ∀ᶠ s in large, x s ≤ 2^(s.B 1) :=
  hx.mono fun s h' => h'.trans (Nat.pow_le_pow_right (by decide) (below s h).le)
end Cost
theorem dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s h
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ h)
theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl
theorem width_slack (C Z : ℕ) :
    ∀ᶠ s in large, Z + C * width t s s.T ≤ s.B (t+14) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _
theorem initial_slack :
    ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m] with s h
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _
theorem area_cost : Cost 5 (fun s => area m s s.T) :=
  (Cost.const 12).powT.mul (Cost.B m)
theorem cap_cost : Cost 5 (fun s => p.cap t s s.T) :=
  (Cost.const (p.K+2)).powT.mul (Cost.B (t+50))
theorem label_slack (e : ℕ) :
    ∀ᶠ s in large,
      overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have area := area_cost m
  have cap := cap_cost p t
  have one := Cost.const 1
  have two := Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (p.K+1)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  exact (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close (by decide)
theorem depth_slack :
    ∀ᶠ s in large,
      p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (t+13)))
  have y := (Cost.const p.a).powT.mul ((Cost.B z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by omega))
  rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
theorem plan (e : ℕ) (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s : Scale, T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  suffices h : ∀ᶠ s in large, p.Plan m z t s e by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, large_B w, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hw' hdim hwidth hcap
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · intro u hu
    exact hw _ (((hw'.trans hb).trans hu).trans (by unfold patchBits; omega))
  · rw [add_comm]
    exact hwidth.trans (s.B_mono (by omega))
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
theorem PatchImpliesCompression.stepFlavor
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme (12 * 2^(m+1))
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := ⟨2^(m+1), K, M, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T,hT⟩ := p.plan m z t e rfl (exp p.L p.H p.ML (p.ML.trans_le p.LH))
  exact ⟨T, fun s hs _ _ _ => (hT s hs).compress sep⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := PatchImpliesCompression.stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I V : Type}
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dif_pos hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)
namespace Parent
variable {M : ℕ}
public abbrev Label (M : ℕ) := Fin M × Port
public def depth (c : Label M) : ℕ := c.1.val
public def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)
public def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)
variable {G : Map V} {root : V → Bool} {p : V → Label M}
public inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)
theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl
theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e
theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩
theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm
theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)
theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)
theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))
  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩
public abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2
public def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
public instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance
theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)
theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))
public def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0
public def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i
variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl
theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, if_pos hc] at single
  exact single.trans (Nat.le_add_left ..)
theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v
public def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
public def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i
theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (if_pos e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])
variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v
theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega
theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, if_neg hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, if_pos hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt
public abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u
theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
variable {t u : ℕ}
public def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
public def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
public def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2
public def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)
theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩
theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2
theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))
public def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v
public def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩
end Parent
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal


-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {V I : Type}
public structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _
theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]; exact .refl _
variable [DecidableEq I] [Fintype V]
public def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0
public def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0
variable {G : Map V} {n p : V → I}
theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩
theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => if_neg (not_exists.mp hn d)
  omega
variable [Fintype I]
public def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j
public def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i
public structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i
variable {f : I → I} {Q : ℕ}
theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi
theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y
    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩
theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [if_pos hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]
theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)
theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp
theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]
theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1
theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl
theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp
theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [if_pos ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [if_neg ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega
omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]
theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)
theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp
theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [if_neg e, add_zero]
    split <;> omega
theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [if_neg hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, if_neg hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le
  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega
private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)
  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorBlock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorDecision ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorRound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
public abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}
public def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)
public def key (r : Label M t) := r.1 (Fin.last t)
variable {V : Type} [Fintype V]
public def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)
variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK
public def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2
theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)
end Separator
open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

theorem OMA.solution : OMA.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  have hPanels := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep
  exact @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    hPanels
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep
