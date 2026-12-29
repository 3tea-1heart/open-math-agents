import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.ABC.Decoder.Root ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
namespace Root
variable {s : ℕ}
@[simp] theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl
@[simp] theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl
@[simp] theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]
@[simp] theorem top_i [NeZero s] : (top s).i = 0 := rfl
@[simp] theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl
@[simp] theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]
theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt
theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)
theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf
public abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}
public def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩
public def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩
theorem card_mid_le (r : Root s) : Fintype.card r.Mid ≤ s + 1 := by
  simpa using Fintype.card_le_of_injective (fun k : r.Mid => k.val) Subtype.val_injective
@[simp] theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl
@[simp] theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl
@[simp] theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl
@[simp] theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl
theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega
theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega
theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega
end Root
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Group ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩
@[simp] theorem entry_ofEntry (f : Root s → R) (r : Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt
@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..
@[simp] theorem entry_map (f : R →+* S) (g : G s R) (r : Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl
@[simp] theorem entry_one (r : Root s) : entry (1 : G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne
theorem entry_mul (g h : G s R) (r : Root s) :
    entry (g * h) r = entry g r + entry h r +
      ∑ k, entry g (r.left k) * entry h (r.right k) := by
  let f (k : Fin (s+1)) := g r.i k * h k r.j
  change ∑ k, f k = g r.i r.j + h r.i r.j + ∑ k : r.Mid, f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0) + (if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj : r.j = k
    · subst k
      simp [f, r.lt.ne]
    by_cases hik : r.i = k
    · subst k
      simp [f, r.lt.ne']
    rw [if_neg hkj, if_neg hik, add_zero, zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj : r.j < k := by omega
        simp only [f, h.below_diag_zero hj, mul_zero]
      · simp only [f, g.below_diag_zero hi, zero_mul]
  rw [Fintype.sum_congr _ _ heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _
namespace Root
theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl
theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]
@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]
theorem elem_add (r : Root s) (x y : R) : r.elem (x+y) = r.elem x * r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm
@[simp] theorem elem_neg (r : Root s) (x : R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add, neg_add_cancel, elem_zero]
@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]
end Root
theorem entry_simple (i : Fin s) (x : R) (r : Root s) :
    entry (simple i x) r = if Root.simple i = r then x else 0 :=
  Root.entry_elem ..
@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..
theorem simple_add (i : Fin s) (x y : R) :
    simple i (x+y) = simple i x * simple i y :=
  Root.elem_add ..
@[simp] theorem simple_neg (i : Fin s) (x : R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..
@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..
variable (s) [NeZero s]
theorem entry_central (x : R) (r : Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..
@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..
theorem central_add (x y : R) : central s (x+y) = central s x * central s y :=
  Root.elem_add ..
@[simp] theorem central_neg (x : R) : central s (-x) = (central s x)⁻¹ := Root.elem_neg ..
@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..
theorem entry_central_mul (x : R) (g : G s R) (r : Root s) :
    entry (central s x * g) r = (if Root.top s = r then x else 0) + entry g r := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.left k := by
    have hlt : (r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, zero_mul]
theorem entry_mul_central (g : G s R) (x : R) (r : Root s) :
    entry (g * central s x) r = entry g r + if Root.top s = r then x else 0 := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.right k := by
    have hlt : (r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, mul_zero]
theorem central_comm (x : R) (g : G s R) :
    central s x * g = g * central s x :=
  entry_ext fun r => by rw [entry_central_mul, entry_mul_central, add_comm]
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxArithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open Real
theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1
theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx
theorem budget_length {s : ℕ} (hs : (1000 : ℝ) ≤ s) :
    ((s : ℝ) + 1) ^ 2 * 8 ^ s ≤ exp ((s : ℝ) ^ 2) := by
  calc
    _ ≤ (exp s) ^ 2 * (exp 7) ^ s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7 : ℝ) + 1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith
theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity
public structure Scales (s : ℕ) (L d : ℝ) : Prop where
  s_ge : (1000 : ℝ) ≤ s
  L_eq : L = 8 * s * d
  d_ge : 100 * (s : ℝ) ^ 2 ≤ d
namespace Scales
variable {s : ℕ} {L d : ℝ}
theorem of_ge (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Scales s L (L / (8 * s)) := by
  have h : (1000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith only [h]
  refine ⟨h, by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800 * (s : ℝ) ^ 3 := by ring
    _ ≤ s * (s : ℝ) ^ 3 := by gcongr; linarith only [h]
    _ = (s : ℝ) ^ 4 := by ring
    _ ≤ L := hL
variable (h : Scales s L d)
include h
theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge
theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'
theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg
theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one
theorem gap_size : 1 + (L + d) ≤ 2 * L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem conj_budget :
    (s : ℝ) + ((s : ℝ) + L / 4 + (-L + L / 4)) + L / 4 ≤ -d := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem boundary_budget (w : ℝ) :
    (⌈exp (d / 2)⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 2 * 2 *
      exp ((s : ℝ) - d + w) ≤ exp w := by
  calc
    _ ≤ exp (1 + d / 2) * exp s ^ 2 * exp 1 * exp ((s : ℝ) - d + w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge', h.s_ge]
theorem prefix_budget {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2)) :
    (1 + n * (((s : ℝ) + 1) * exp (1 + d))) ^ (s + 1) ≤ exp (L / 4) := by
  calc
    _ ≤ (1 + exp ((s : ℝ) ^ 2) * (exp s * exp (1 + d))) ^ (s + 1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1 + ((s : ℝ) ^ 2 + ((s : ℝ) + (1 + d)))) ^ (s + 1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x, hx, he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity
end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular ===
section
section
namespace Matrix
variable {m n α β R S : Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
end Depth
section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0 : Matrix m m R) b := fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h : M.BlockStrictTriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockStrictTriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b) := fun _ _ hij => h hij
protected theorem submatrix (h : M.BlockStrictTriangular b) (f : n → m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f) := fun _ _ hij => h hij
protected theorem map [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h : M.BlockStrictTriangular b) (f : F) : (M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply, h hij, map_zero]
protected theorem smul [SMulZeroClass S R] (h : M.BlockStrictTriangular b) (a : S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply, h hij, smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply, h hij, k hij, sub_eq_add_neg, neg_zero, add_zero]
protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h : N.BlockStrictTriangular b)
    (k : M.BlockTriangular b) : (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm : b i ≤ b l := le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h : M.BlockStrictTriangular b) : IsNilpotent M :=
  ⟨_, h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]
theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]
theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c : n → α} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c) := by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · simp [h hij, one_apply]
  · simp
  · simp
  · simp [k hij, one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c : n → β} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c) := by
  refine mk (by simp [kroneckerMap_apply, h.diag, k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM : M i l ≠ 0 := left_ne_zero_of_mul hij
  have hP : P j p ≠ 0 := right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM, k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h : M.BlockUnitriangular b) (k : ℕ) :
    (M ^ k).BlockUnitriangular b := by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockUnitriangular b) : l.prod.BlockUnitriangular b := by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h : M.BlockUnitriangular b) : IsUnit M := by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]
theorem inv_mul (h : M.BlockUnitriangular b) : M⁻¹ * M = 1 := nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c : m → β} (h : M.BlockUnitriangular c)
    (k : N.BlockTriangular c) (hu : IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c := by
  let := hu.invertible
  have hinv := blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.UnitriangularGrowth ===
section
section
namespace Matrix
variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxDilation ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open Matrix (BlockUnitriangular entry_norm_prod_le)
open Decoder OAI.LinearAlgebra Real
public abbrev RM (s : ℕ) := Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ
variable {s : ℕ}
public def dilUT (L : ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))
public def dil (L : ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one, Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul, Unitriangular.toMatrix_mul]
theorem dil_root (g : G s ℤ) (r : Root s) (L : ℝ) :
    dil L g r.i r.j = exp (-(r.step * L)) * ((Decoder.entry g r : ℤ) : ℝ) := by
  rw [← mul_neg, exp_nat_mul]
  rfl
private theorem dil_tri (g : G s ℤ) (L : ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h' : j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt
public def Bound (A : RM s) (E : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E
variable {A B : RM s} {E F : ℝ}
theorem Bound.mono (h : Bound A E) (hef : E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)
theorem Bound.mul (h : Bound A E) (h' : Bound B F) :
    Bound (A * B) (s + E + F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1), exp E * exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_assoc, exp_add, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
variable {g : G s ℤ} {L : ℝ}
theorem bound_dil_sub
    (h : ∀ r : Root s, |((Decoder.entry g r : ℤ) : ℝ)| ≤ exp (E + r.step * L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i < j
  · rw [Matrix.one_apply_ne hij.ne, sub_zero]
    let r : Root s := ⟨i, j, hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  · rw [dil_tri g L hij, sub_self, abs_zero]
    exact (exp_pos _).le
theorem Bound.of_sub (h : Bound (dil L g - 1) E) (hE : 0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd : dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd, abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using h i j
theorem Bound.root_sub {g' : G s ℤ}
    (h : Bound (dil L g - dil L g') E) (r : Root s) :
    |((Decoder.entry g r - Decoder.entry g' r : ℤ) : ℝ)| ≤ exp (E + r.step * L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step * L)))
  rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply, dil_root, dil_root, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at h
theorem bound_conj {d : ℝ} (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil L z - 1) (-L + L / 4))
    (hg : Bound (dil L g) (L / 4)) (hi : Bound (dil L g⁻¹) (L / 4)) :
    Bound (dil L (g * z * g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one] at h
theorem bound_prod {d : ℝ} (sc : Scales s L d)
    (l : List (G s ℤ))
    (hlen : (l.length : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hh : ∀ x ∈ l, Bound (dil L x) (1 + d)) :
    Bound (dil L l.prod) (L / 4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l', BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1 + d) := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l', List.length_map] using hlen
open scoped Pointwise
theorem bound_pow {d : ℝ} (sc : Scales s L d)
    {S : Set (G s ℤ)} (hh : ∀ x ∈ S, Bound (dil L x) (1 + d))
    {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hg : g ∈ S ^ n) : Bound (dil L g) (L / 4) := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property
end OAI.NumberTheory.ABC.Transport.BoxAux
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Match ===
section
section
namespace OAI.NumberTheory.ABC.Transport
variable {ι α β : Type} [Fintype ι]
namespace Match
open Function
variable {x y : ι → α} {a : ℝ}
theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he
theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective
theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]
end Match
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.AGL ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
namespace AGL
theorem ext {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] {g h : AGL ι R} (h1 : g.lin = h.lin) (h2 : g.offset = h.offset) : g = h := by cases g; cases h; cases h1; cases h2; rfl
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.AGL.Basic ===
section

end

-- === MOD: OAI.NumberTheory.Transcendence.AGL.Tile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix
open Function
section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
public def freeOrbitEquiv (h : ∀ x : X, Injective fun g : G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p : (MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q := Quotient.mk (MulAction.orbitRel G X)
    have hq (ω : (MulAction.orbitRel.Quotient G X)) (g : G) : q (g • ω.out) = ω :=
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have : ω = ω' := by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (q x).out_eq.symm
      exact ⟨(q x, g), hg⟩)).symm
variable (h : ∀ x : X, Injective fun g : G => g • x)
theorem freeOrbitEquiv_symm_apply (p : (MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl
theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix
variable {ι α R S : Type*}
section Slot
variable [Preorder α]
public def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True
public structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j
variable {b : ι → α}
theorem Slot.ext {x y : Slot b} (h1 : x.i = y.i) (h2 : x.j = y.j) : x = y := by cases x; cases y; cases h1; cases h2; rfl
theorem Slot.injective : Injective fun r : Slot b => (r.i, r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
public instance [Finite ι] : Finite (Slot b) := .of_injective _ Slot.injective
public instance [Finite ι] : Fintype (Slot b) := .ofFinite _
theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
public def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i
@[simp] theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp] theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl
theorem ext_entry {f g : AGL ι R} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
theorem entry_map (f : R →+* S) (g : AGL ι R) (i : ι) (j : Option ι) :
    (map f g).entry i j = f (g.entry i j) := by cases j <;> rfl
theorem entry_mul (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j = (∑ k, f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  cases j with
  | none => rw [if_pos rfl]; rfl
  | some _ => rw [if_neg (by simp), add_zero]; exact mul_apply ..
theorem entry_mul_sub (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j - g.entry i j = (∑ k, (f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  simp [sub_mul, Matrix.one_apply, Finset.sum_sub_distrib, entry_mul, add_sub_right_comm]
variable {b : ι → α}
public def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | BlockUnitriangular g.lin.val b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul
theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ BlockUnitriangular g.lin.val b := Iff.rfl
theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one
theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f
public def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
@[simp] theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl
theorem entry_of_not_isSlot {g : AGL ι R} (hg : g ∈ upper b R) {i : ι} {j : Option ι}
    (h : ¬ isSlot b i j) : g.entry i j = (1 : AGL ι R).entry i j := by
  cases j with
  | some _ => exact mem_upper.mp hg h
  | none => exact (h trivial).elim
theorem bijective_slots :
    Bijective fun g : upper b R => fun s : Slot b => g.val.entry s.i s.j := by
  classical
  constructor
  · intro f g e
    refine Subtype.ext (ext_entry fun i j => ?_)
    by_cases h : isSlot b i j
    · exact congrFun e ⟨i, j, h⟩
    · rw [entry_of_not_isSlot f.2 h, entry_of_not_isSlot g.2 h]
  · intro v
    let M := Matrix.of fun i j : ι =>
      if h : b i < b j then v ⟨i, some j, h⟩ else (1 : Matrix ι ι R) i j
    have hM : BlockUnitriangular M b := fun _ _ h => dif_neg h
    refine ⟨⟨⟨hM.isUnit.unit, fun i => v ⟨i, none, trivial⟩⟩, hM⟩, funext ?_⟩
    rintro ⟨i, _ | j, h⟩
    · rfl
    · exact dif_pos h
public def upperEquiv (b : ι → α) (R : Type*) [CommRing R] :
    upper b R ≃ (Slot b → R) :=
  Equiv.ofBijective _ bijective_slots
theorem upperEquiv_symm_entry (v : Slot b → R) {i : ι} {j : Option ι} (h : isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i, j, h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i, j, h⟩
public structure Tiling (b : ι → α) (V : ℕ) where
  w : ι → ℕ
  dvd (i : ι) : w i ∣ V
namespace Tiling
variable {V : ℕ} (T : Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
public def Box (m : ι → ℕ) (g : AGL ι ℤ) : Prop :=
  ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]
theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega
public abbrev Fine := (s : Slot b) → Fin (T.w s.i)
public abbrev Coarse := (s : Slot b) → Fin (V / T.w s.i)
public def fine (x : T.Fine) : upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
theorem fine_entry (x : T.Fine) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i, j, h⟩).val :=
  upperEquiv_symm_entry _ h
theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩
theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
public def coarse (y : T.Coarse) : upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i : ZMod V)
theorem coarse_entry (y : T.Coarse) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i, j, h⟩).val * (T.w i : ZMod V) :=
  upperEquiv_symm_entry _ h
public def combine (p : T.Fine × T.Coarse) : upper b (ZMod V) :=
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
theorem combine_mul_coarse (p : T.Fine × T.Coarse) :
    (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1) := by
  simp [combine]
theorem digits_unique {w : ℕ} (hw : w ∣ V) {x x' : Fin w} {y y' : Fin (V/w)}
    (h : (x.val : ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y' := by
  have hx : (x.val : ZMod w) = x'.val := by
    simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he : x = x' := Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have hw0 := x.pos
  have hy (y : Fin (V/w)) : y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
theorem combine_inj_slot (p p' : T.Fine × T.Coarse)
    (hl : (T.combine p).val.lin = (T.combine p').val.lin)
    (j : Option ι)
    (ho : j = none → (T.combine p).val.offset = (T.combine p').val.offset)
    {i : ι} (hs : isSlot b i j) :
    p.1 ⟨i, j, hs⟩ = p'.1 ⟨i, j, hs⟩ ∧ p.2 ⟨i, j, hs⟩ = p'.2 ⟨i, j, hs⟩ := by
  have wf : WellFounded fun i j => b j < b i := by
    let := Preorder.lift b
    exact wellFounded_gt (α := ι)
  induction i using wf.induction with
  | h i ih =>
    have he : ((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
        ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j := by
      rw [entry_mul_sub, entry_mul_sub, hl]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · by_cases hk : b i < b k
        · by_cases hkj : isSlot b k j
          · rw [coarse_entry _ _ hkj, coarse_entry _ _ hkj, (ih k hk hkj).2]
          · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
              entry_of_not_isSlot (T.coarse p'.2).2 hkj]
        · rw [(mem_upper.mp (T.combine p').2).sub_one hk, zero_mul, zero_mul]
      · split_ifs with hj
        · rw [ho hj]
        · rfl
    apply digits_unique (T.dvd i)
    simpa only [combine_mul_coarse, entry_map, fine_entry _ _ hs,
      coarse_entry _ _ hs, map_natCast] using he
variable [NeZero V]
theorem bijective_combine : Bijective T.combine := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p p' e
    have h (s : Slot b) : p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
      T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
    exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
  · rw [Fintype.card_congr (upperEquiv b (ZMod V)), Fintype.card_prod]
    simp only [Fine, Coarse, Fintype.card_pi, Fintype.card_fin, ← Finset.prod_mul_distrib, ZMod.card]
    exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
public def pairEquiv : upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
public def parts : AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
    (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
theorem parts_symm (t : (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
    T.parts.symm t = (T.combine t.2).val * t.1.out := rfl
theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
public def tile (a : AGL ι (ZMod V)) : AGL ι ℤ :=
  T.fine (T.parts a).2.1
theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2
theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _
theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin := by
  have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
    have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [h]) (by simp)
    rw [he, T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij : isSlot b i (some j)
  · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl
theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp
public def cost (g : AGL ι ℤ) (i : ι) : ℕ :=
  (∑ k, ((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp
public def Interior (m : ι → ℕ) (t : ℕ) (a : AGL ι (ZMod V)) : Prop :=
  T.Box (fun i => t * m i) (T.tile a)
theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
theorem interior_zero (m : ι → ℕ) (a : AGL ι (ZMod V)) : T.Interior m 0 a := by
  simpa only [Interior, zero_mul] using! T.tile_box a
theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩
end Tiling
end AGL
public def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}
theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h
theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h
theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)
theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega
open Matrix
public structure Adequate (U H : ℕ) (m : ι → ℕ) : Prop where
  rare : Rare H (fun a => ¬ T.Interior m H a)
  cost_le : ∀ g : AGL ι ℤ, g ∈ upper b ℤ →
    (∀ i j, (g.lin.val i j).natAbs ≤ H) → (∀ i, (g.offset i).natAbs ≤ U * H) → T.cost g ≤ m
public def stride (d C : ℕ) : ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
public def exponent (d C : ℕ) : ℕ :=
  stride d C * d
theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
    ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a := by
  let o := (T.tile a).offset
  let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
  have hm : map (Int.castRingHom _) (shift y) = shift z := by
    rw [map_shift]; congr 1; funext i
    by_cases h : z i = 0 <;> simp [y, h]
  have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j := none) trivial
  have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
    by_cases h : z i = 0
    · simpa [y, h] using ho i
    have := (z i + (o i : ZMod V)).val_lt
    simp only [y, if_neg h, hw i h]
    omega
  refine ⟨y, fun _ h => if_pos h, fun i => ?_, ?_⟩
  · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have := ho i; have := hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}
theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this
theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have hd : 0 < Fintype.card ι := by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h : k = j <;> simp [h, hW]) i
  | offsetInv i =>
    rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
public def coordExponent (d C : ℕ) : ℕ :=
  d.factorial + exponent d C * d
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxBoundary ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Box
open Real Decoder BoxAux
variable {s : ℕ} {L d B : ℝ}
theorem root_card_aux (s : ℕ) :
    Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  (Root.card_le s).trans (by gcongr; omega)
private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)
theorem card_bound (sc : Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)
theorem entry_val (g : Box s B) (r : Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val, entry_ofEntry]
private theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he
theorem coord_lt (g : Box s B) (r : Root s) :
    ((g.coord r).val : ℝ) < exp (r.step * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt
private theorem val_exists (g : G s ℤ)
    (h : ∀ r, 0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1
theorem bound_box_sub (x : Box s L) (h : L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr, h]
private theorem bound_box (x : Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl
private def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊
private def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r
open OAI.NumberTheory.Transcendence in
private theorem rare_boundary (sc : Scales s L d) :
    Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) := by
  let A := ⌈exp (d / 2)⌉₊
  have h (r : Root s) :
      A * Fintype.card (Root s) * 2 * margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + r.step * B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall : Rare A (fun f : (r : Root s) → Fin (boxWidth B r) =>
      ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord
private theorem boundary_card (sc : Scales s L d) :
    (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)
private theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → G s ℤ}
    (hi : Function.Injective f)
    (hf : ∀ x, Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d / 2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near : (Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega
theorem match_left (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => z * x.val) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)
theorem match_right (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => x.val * z) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz
end OAI.NumberTheory.ABC.Transport.Box
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxWord ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s : ℕ}
section
variable {R : Type*} [CommRing R]
theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl
theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by
  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end
private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega
private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega
public def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}
theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩
theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)
theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩
    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩
end OAI.NumberTheory.ABC.Transport.BoxAux
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxMain ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s : ℕ} {L d : ℝ}
private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs
private theorem mask_cost [NeZero s] (u : Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero, abs_zero]
    positivity
private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))
private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L / 4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i, t, ht, rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc, add_comm d]
  exact size_letter sc ht
private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) := by
  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L + L / 4 + L = L / 4 by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))
private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring
private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring
theorem boxTheorems : BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL', step_eq]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.EvenFibers ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Fintype
namespace EvenFibers
variable {ι κ τ : Type}
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm
theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl
theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)
theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl
theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl
variable [Fintype ι] [Fintype κ] {f : κ → ι}
theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩
theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _
theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩
theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]
end EvenFibers
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteSpec ===
section
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionSchedule ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log)
public def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L
public def strip (s X : ℝ) : ℝ := exp (-X / (16*s))
public def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X
public def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))
public structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ
public def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))
public def Scheduled (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ, PathBudgets s a L j σ h ℓ
public def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Matrix ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Matrix
open scoped Kronecker
variable {ι κ τ V B K : Type}
section Discrepancy
variable [CommRing K]
theorem discrepancy_apply (x y : ι → Matrix V B K) (R : Matrix ι ι K)
    (i : ι × V) (j : ι × B) :
    discrepancy x y R i j =
      R i.1 j.1 * (x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl
theorem discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z : ι → Matrix V B K) (R S : Matrix ι ι K) :
    discrepancy x z (S * R) =
      (S ⊗ₖ (1 : Matrix V V K)) * discrepancy x y R +
      discrepancy y z S * (R ⊗ₖ (1 : Matrix B B K)) := by
  ext ⟨i, v⟩ ⟨j, b⟩
  simp only [discrepancy_apply, mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Finset.sum_mul, kroneckerMap_apply, one_apply, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem discrepancy_blockDiagonal [DecidableEq κ]
    (x y : ι × κ → Matrix V B K) (R : κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i, k)) (fun i => y (i, k)) (R k)).submatrix
          (fun u => ((u.1.1, u.2), u.1.2)) (fun u => ((u.1.1, u.2), u.1.2)) := by
  ext ⟨⟨i, k⟩, v⟩ ⟨⟨j, l⟩, b⟩
  simp only [submatrix_apply, blockDiagonal_apply, discrepancy_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true]
  · rw [if_neg h, if_neg h, zero_mul]
end Discrepancy
section Reduction
variable (p : ℕ)
theorem red_apply (R : Matrix ι κ ℤ) (i : ι) (k : κ) :
    red p R i k = R i k := rfl
theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)
theorem red_mul [Fintype κ] (R : Matrix ι κ ℤ) (S : Matrix κ τ ℤ) :
    red p (R * S) = red p R * red p S :=
  Matrix.map_mul
theorem red_blockDiagonal [DecidableEq κ] (R : κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)
end Reduction
namespace RowCost
variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}
theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)
theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)
theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply, apply_ite]
theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j : ℝ)|)).le (hR (f t))
theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ ℤ}
    (hQ : ∀ t, RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t i
theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le
end RowCost
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  apply Matrix.ext; intro i k
  change ∑ j : {j // P j}, A.submatrix id Subtype.val i j * V j k = A i k
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Rank ===
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Good ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Fintype ι] [Fintype κ]
namespace Good
section
variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)
theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _
theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)
theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1
end Good
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Ride ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}
section
variable [Mul G] {P : PacketSys G}
namespace Trip
theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride P x y h ℓ) (e : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable [Semigroup G] {P : PacketSys G}
theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Shuttle ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
public structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ
public def Routing.plain {G : Type} [Mul G] (P : PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let : Semigroup G := { mul := (· * ·), mul_assoc := assoc }
    exact Ride.leftTranslate
section General
variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}
public structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R : Routing G H}
theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))
namespace Routing.Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (R : Routing G H) {w : ι → G}
    (hm : Match x w ℓ) :
    Routing.Shuttle R x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (R.of_match hm)
theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)
theorem symm (t : Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => R.symm (t.ride hd hg hf)⟩
theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩
theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Routing.Shuttle
end General
theorem Routing.Shuttle.leftTranslate {G H ι κ : Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R : Routing G H} {x : ι → G} {y : κ → G} {h : H} {ℓ : ℝ} {D : ℕ}
    (t : Routing.Shuttle R x y h ℓ D) (a : G) :
    Routing.Shuttle R (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable [Mul G] {P : PacketSys G}
theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Ride.pullback {x y : ι → G} (t : Ride P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride P (x ∘ f) (y ∘ f) h ℓ :=
  (Routing.plain P).pullback t hf
namespace Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : PacketSys G) {w : ι → G}
    (hm : Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle
theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle
theorem enlarge (t : Shuttle P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle
theorem trans_same {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h + h') (ℓ + ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle
theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle
end Shuttle
end
theorem Shuttle.leftTranslate [Semigroup G] {P : PacketSys G} {x : ι → G} {y : κ → G}
    (t : Shuttle P x y h ℓ D) (a : G) :
    Shuttle P (a * x ·) (a * y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log sqrt)
lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]
private def overhead (s L : ℝ) : ℝ := exp (L / (128*s))
private structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L
namespace Large
variable {s R L : ℝ} (H : Large s R L)
include H
private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound
private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial
private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)
private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this
private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))
private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial
private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min
private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]
private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]
private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]
private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses
private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]
private lemma leakage_es {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]
private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp; ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr
private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage_es apos ha hσ hcap
private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij
private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this
private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith
private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b
private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)
private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
end Large
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionPath ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)
section Word
variable {C : Type} [AddCommMonoid C] [Preorder C]
private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]
public structure Lines (R : Routing (G s ℤ) C) (node : J → ℤ) (X : ℝ)
    (h : C) (ℓ : ℝ) : Prop where
  small (j : J) : |(node j : ℝ)| ≤ exp (X/4)
  ride (i : Fin s) (x : G s ℤ) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X)) :
    R.ride (fun j => x * simple i (node j))
      (fun j => x * simple i t * simple i (node j)) h ℓ
variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)
  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out
include boxes
variable {Y : ℝ}
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd
end Word
section Path
variable (boxes : BoxTheorems) (lines : Hermite.Spec)
variable {s : ℕ} (hs : 1000 ≤ s) {a : ℝ} (apos : 0 < a) (amax : a ≤ 1 / 4)
include boxes lines hs apos amax
private lemma step {X Y σ h ℓ : ℝ}
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h ℓ) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle P (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
          (q * h) ℓ D := by
  have room : ∀ᶠ q : ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ) * (Fintype.card (Box s X) * exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega : 2 ≤ s) apos amax budget.pos budget.small, room]
    with q hermite hq
  intro P hP
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := hermite P hP
  have : Nonempty (Fin m) := ⟨⟨0, mp⟩⟩
  have : Nonempty (Fin ν) := ⟨⟨0, νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_, Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have νb : (ν : ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y) * (Fintype.card (Box s X) * (exp (X/4) * q)) := by
        gcongr
      _ ≤ (q : ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc, sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)
private lemma path {L : ℝ} {σ h ℓ : ℕ → ℝ} (j : ℕ)
    (budget : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^(1+2*j) ∧
        Shuttle P (fun g : Box s L => g.val) (fun u : Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s : ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero, pow_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_, hq, Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s : ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)), last] with q pre post
    intro P hP
    obtain ⟨_, size₁, ride₁⟩ := pre P hP
    obtain ⟨_, size₂, ride₂⟩ := post P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
    refine ⟨_, ?_, Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact Nat.mul_le_mul size₁ size₂
end Path
theorem of_geometry_hermite (boxes : BoxTheorems) (lines : Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ, h, ℓ, pointwise, height, leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1 + 2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_, size, ride⟩ := path_q P hP
  refine ⟨_, size, Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.Transcendence.Hermite ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hermite
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]
theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x : ι → K} {m : ι → ℕ}
theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false
variable (x m) (N : ℕ)
public def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]
variable {x m N} [CharZero K]
theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, C (a r) * X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p => coeff p r.val) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_injective.eq_iff] using this
theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩
end OAI.NumberTheory.Transcendence.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
public abbrev Slot (m ν : ℕ) := Fin m × Fin ν
variable {R : Type*} [CommRing R] {m ν : ℕ}
public def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))
public def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν
public def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i
lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl
variable {K : Type*} [Field K]
lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))
lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]
lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]
lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))
lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg i.2.isLt.not_ge]
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]
public def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype
lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)
lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi
lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteHeight ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
variable {m ν : ℕ}
private def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B
private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d
private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h
private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le
lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteLeakage ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
open Module (finrank)
public structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z
namespace Line
variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)
private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩
private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]
variable (m : ℕ)
private def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))
omit [Fintype V] in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl
omit [Fintype V] in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)
private def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)
private def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)
private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]
private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))
private def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩
private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt
private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (if_neg h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]
private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩
private def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t
private def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _
private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]
private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
private def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))
private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]
private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _
private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega
private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj
end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q : ℕ} {a σ : ℝ}
public structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr
private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t
theorem established : Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s : ℝ)^3))] with q hq
  intro P str
  obtain ⟨m, ν, hm, hν, hcard, fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m, ν, hm, hν, hcard, fit.many, fun i g t => ⟨⟨_, fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
    using fit.good P str i (g * simple i t) (-t)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established
end OAI.NumberTheory.ABC.Transport.Expansion
end

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  ⟨OAI.NumberTheory.ABC.Transport.boxTheorems, OAI.NumberTheory.ABC.Transport.Expansion.proved⟩
