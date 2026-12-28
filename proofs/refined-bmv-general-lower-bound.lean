import OMAStatements.S_refined_bmv_general_lower_bound
import Mathlib

/-!
# Refined BMV lower bound

Adapted from Brett Kuprel's OQM M14 formalization (Lean code by Claude, Anthropic),
https://github.com/Kuprel/oqm-m14/tree/ebb9968ecf611255464786fae9cdf7214ed09093
Apache License 2.0, reproduced below.

This adaptation merges the required M14 modules, ports them to Lean / Mathlib 4.33.1
and works directly with the upstream word and avgTrace. We use positivity of both
multiplicities and exchange the two letters to reduce to 1 ≤ m ≤ n.

The proof uses the method of Saturnboots (quantum-research-notes, 7c09313) and
Hägele's evenly spread bound, with the planar measure from Kuprel's formalization.
-/

open OMA.S_refined_bmv_general_lower_bound (word avgTrace)

noncomputable section -- Defs

namespace M14

abbrev Mat (ι : Type) := Matrix ι ι ℂ

end M14

end

noncomputable section -- Struct

/-!
# The planar functional

`Planar A B` records what the later files use of the planar measure of a pair `A, B`: finitely many
points and a finite measure, both inside a box in the open quadrant, such that every wave
`h (s a + t b)` is integrated to `∑ h (eigenvalues of s A + t B)`. A function `g` is integrated by
its values at the points plus the integral of its Laplacian `l`.
-/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

/-- The quadratic form of `H` lies between `lo` and `hi`. -/
def FormIn (H : Mat (Fin d)) (lo hi : ℝ) : Prop :=
  ∀ x : Fin d → ℂ, lo * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ H *ᵥ x).re ∧
    (star x ⬝ᵥ H *ᵥ x).re ≤ hi * (star x ⬝ᵥ x).re

/-- The pencil `s A + t B`. -/
def pencil (A B : Mat (Fin d)) (s t : ℝ) : Mat (Fin d) := (s : ℂ) • A + (t : ℂ) • B

theorem pencil_herm {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (s t : ℝ) :
    (pencil A B s t).IsHermitian := by
  unfold pencil Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hA.eq, hB.eq]
  simp

/-- The planar measure of `A, B`, with the box that carries it and its wave formula. -/
structure Planar (A B : Mat (Fin d)) where
  /-- the points -/
  pt : Fin d → ℝ × ℝ
  /-- the measure -/
  mu : Measure (ℝ × ℝ)
  fin : IsFiniteMeasure mu
  /-- lower end of the box -/
  lo : ℝ
  /-- upper end of the box -/
  hi : ℝ
  lo_pos : 0 < lo
  lo_le : lo ≤ hi
  formA : FormIn A lo hi
  formB : FormIn B lo hi
  pt_mem : ∀ j, pt j ∈ Icc lo hi ×ˢ Icc lo hi
  supp : ∀ᵐ x ∂mu, x ∈ Icc lo hi ×ˢ Icc lo hi
  wave : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 < s + t → ∀ h h₁ h₂ : ℝ → ℝ,
    (∀ v, 0 < v → HasDerivAt h (h₁ v) v) → (∀ v, 0 < v → HasDerivAt h₁ (h₂ v) v) →
    ContinuousOn h₂ (Ioi 0) → ∀ hH : (pencil A B s t).IsHermitian,
    ∑ j, h (s * (pt j).1 + t * (pt j).2) +
      ∫ x, (s ^ 2 + t ^ 2) * h₂ (s * x.1 + t * x.2) ∂mu = ∑ i, h (hH.eigenvalues i)

/-- The functional: `g` at the points plus the integral of its Laplacian `l`. -/
def Planar.T {A B : Mat (Fin d)} (P : Planar A B) (g l : ℝ × ℝ → ℝ) : ℝ :=
  ∑ j, g (P.pt j) + ∫ x, l x ∂P.mu

end M14

end

noncomputable section -- Words

/-!
# Sums of words

`ws A B n k` is the sum of all words of length `n` with `k` letters `A`, the others `B`. Splitting
by the last letter gives a two-term recursion; every statement below follows from it by induction.
-/

open Matrix
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

namespace WAux

open Finset

variable {R : Type*} [Ring R]

/-- The sum of the words of length `n` with `k` letters `A`. -/
def ws (A B : R) (n k : ℕ) : R :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    (List.ofFn fun i => if i ∈ S then A else B).prod

theorem prod_append_singleton (l : List R) (x : R) : (l ++ [x]).prod = l.prod * x := by
  induction l with
  | nil => rw [List.nil_append, List.prod_cons, List.prod_nil, mul_one, one_mul]
  | cons y l ih => rw [List.cons_append, List.prod_cons, List.prod_cons, ih, mul_assoc]

/-- Split a word by its last letter. -/
theorem word_succ (A B : R) {N : ℕ} (S : Finset (Fin (N + 1))) :
    (List.ofFn fun i => if i ∈ S then A else B).prod =
      (List.ofFn fun i : Fin N => if i.castSucc ∈ S then A else B).prod *
        (if Fin.last N ∈ S then A else B) := by
  rw [List.ofFn_succ_last, prod_append_singleton]

theorem castSucc_mem_map {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i.castSucc ∈ T.map Fin.castSuccEmb ↔ i ∈ T :=
  Finset.mem_map' (a := i) Fin.castSuccEmb

theorem last_notMem_map {N : ℕ} (T : Finset (Fin N)) : Fin.last N ∉ T.map Fin.castSuccEmb := by
  rw [Finset.mem_map]
  rintro ⟨i, -, hi⟩
  exact Fin.castSucc_ne_last i hi

theorem castSucc_mem_insert_map {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i.castSucc ∈ insert (Fin.last N) (T.map Fin.castSuccEmb) ↔ i ∈ T := by
  rw [Finset.mem_insert, castSucc_mem_map]
  exact or_iff_right (Fin.castSucc_ne_last i)

theorem word_map (A B : R) {N : ℕ} (T : Finset (Fin N)) :
    (List.ofFn fun i : Fin (N + 1) => if i ∈ T.map Fin.castSuccEmb then A else B).prod =
      (List.ofFn fun i : Fin N => if i ∈ T then A else B).prod * B := by
  rw [word_succ, if_neg (last_notMem_map T)]
  simp only [castSucc_mem_map]

theorem word_insert_map (A B : R) {N : ℕ} (T : Finset (Fin N)) :
    (List.ofFn fun i : Fin (N + 1) =>
        if i ∈ insert (Fin.last N) (T.map Fin.castSuccEmb) then A else B).prod =
      (List.ofFn fun i : Fin N => if i ∈ T then A else B).prod * A := by
  rw [word_succ, if_pos (Finset.mem_insert_self (Fin.last N) (T.map Fin.castSuccEmb))]
  simp only [castSucc_mem_insert_map]

/-- Split the sum of words by the last letter. -/
theorem ws_succ (A B : R) (N k : ℕ) :
    ws A B (N + 1) (k + 1) = ws A B N k * A + ws A B N (k + 1) * B := by
  have hx : Fin.last N ∉ (univ : Finset (Fin N)).map Fin.castSuccEmb := last_notMem_map univ
  have hP : (univ : Finset (Fin (N + 1))).powersetCard (k + 1) =
      ((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard (k + 1) ∪
        (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k).image
          (insert (Fin.last N)) := by
    rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert]
    exact Finset.powersetCard_succ_insert hx k
  have hdisj : Disjoint (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard (k + 1))
      ((((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k).image
        (insert (Fin.last N))) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hS'
    exact hx ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self (Fin.last N) U))
  have hinj : Set.InjOn (insert (Fin.last N) : Finset (Fin (N + 1)) → Finset (Fin (N + 1)))
      (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k) := by
    intro U hU V hV hUV
    have hxU : Fin.last N ∉ U := fun h =>
      hx ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
    have hxV : Fin.last N ∉ V := fun h =>
      hx ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV)).1 h)
    rw [← Finset.erase_insert hxU, hUV, Finset.erase_insert hxV]
  unfold ws
  rw [hP, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.powersetCard_map,
    Finset.powersetCard_map, Finset.sum_map, Finset.sum_map, Finset.sum_mul, Finset.sum_mul,
    add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun T _ => word_insert_map A B T
  · exact Finset.sum_congr rfl fun T _ => word_map A B T

theorem map_word {S : Type*} [Ring S] (f : R →+* S) (A B : R) {n : ℕ} (T : Finset (Fin n)) :
    f (List.ofFn fun i => if i ∈ T then A else B).prod =
      (List.ofFn fun i => if i ∈ T then f A else f B).prod := by
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => apply_ite f (i ∈ T) A B))

theorem map_ws {S : Type*} [Ring S] (f : R →+* S) (A B : R) (n k : ℕ) :
    f (ws A B n k) = ws (f A) (f B) n k := by
  unfold ws
  rw [map_sum]
  exact Finset.sum_congr rfl fun T _ => map_word f A B T

theorem ws_zero (A B : R) (n : ℕ) : ws A B n 0 = B ^ n := by
  unfold ws
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp

theorem ws_self (A B : R) (n : ℕ) : ws A B n n = A ^ n := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    have h0 := Finset.powersetCard_self (univ : Finset (Fin n))
    rwa [Finset.card_fin] at h0
  unfold ws
  rw [h, Finset.sum_singleton]
  simp

theorem ws_gt (A B : R) (n : ℕ) : ws A B n (n + 1) = 0 := by
  unfold ws
  rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

/-- The noncommutative binomial formula. -/
theorem add_pow_ws (A B : R) (N : ℕ) : (A + B) ^ N = ∑ k ∈ range (N + 1), ws A B N k := by
  induction N with
  | zero => simp [ws_zero]
  | succ N ih =>
    have h1 : ∑ k ∈ range (N + 1), ws A B N (k + 1) + ws A B N 0 =
        ∑ k ∈ range (N + 1), ws A B N k := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, ws_gt, add_zero]
    rw [Finset.sum_range_succ' _ (N + 1)]
    simp only [ws_succ]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ws_zero, pow_succ B,
      ← ws_zero A B N, add_assoc, ← add_mul, h1, ← mul_add, ← ih, pow_succ]

theorem ws_smul {K : Type*} [Field K] [Algebra K R] (A B : R) (s t : K) (N : ℕ) :
    ∀ k j : ℕ, k + j = N → ws (s • A) (t • B) N k = (s ^ k * t ^ j) • ws A B N k := by
  induction N with
  | zero =>
    intro k j h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    simp [ws_zero]
  | succ N ih =>
    intro k j h
    rcases k with _ | k
    · obtain rfl : j = N + 1 := by omega
      rw [ws_zero, ws_zero, smul_pow, pow_zero, one_mul]
    rcases j with _ | j
    · obtain rfl : k = N := by omega
      rw [ws_self, ws_self, smul_pow, pow_zero, mul_one]
    · rw [ws_succ, ws_succ, ih k (j + 1) (by omega), ih (k + 1) j (by omega), smul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 2 <;> ring

/-- Exchange the two letters. -/
theorem ws_comm (A B : R) (N : ℕ) : ∀ k j : ℕ, k + j = N → ws A B N k = ws B A N j := by
  induction N with
  | zero =>
    intro k j h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    simp [ws_zero]
  | succ N ih =>
    intro k j h
    rcases k with _ | k
    · obtain rfl : j = N + 1 := by omega
      rw [ws_zero, ws_self]
    rcases j with _ | j
    · obtain rfl : k = N := by omega
      rw [ws_zero, ws_self]
    · rw [ws_succ, ws_succ, ih k (j + 1) (by omega), ih (k + 1) j (by omega), add_comm]

/-- The words with one letter `B`, under the trace. -/
theorem trace_ws_one (A B : Mat (Fin d)) (n : ℕ) : ∀ j : ℕ,
    (ws A B (n + 1) n * A ^ j).trace = ((n : ℂ) + 1) * (A ^ (n + j) * B).trace := by
  induction n with
  | zero =>
    intro j
    rw [ws_zero, zero_add, pow_one, Matrix.trace_mul_comm]
    simp
  | succ n ih =>
    intro j
    have h : (A ^ (n + 1) * B * A ^ j).trace = (A ^ (n + 1 + j) * B).trace := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add, add_comm j]
    rw [ws_succ, ws_self, add_mul, Matrix.trace_add, h, mul_assoc, ← pow_succ', ih (j + 1),
      show n + (j + 1) = n + 1 + j by omega]
    push_cast
    ring

end WAux

open WAux

theorem avgTrace_eq_ws (n m : ℕ) (A B : Mat (Fin d)) :
    avgTrace n m A B = (ws A B (n + m) n).trace.re / ((n + m).choose n : ℝ) := by
  unfold avgTrace word ws
  rw [Matrix.trace_sum, Complex.re_sum, one_div, div_eq_mul_inv, mul_comm]

theorem trace_pencil_pow (A B : Mat (Fin d)) (N : ℕ) (s t : ℝ) :
    ((pencil A B s t) ^ N).trace.re = ∑ n ∈ Finset.range (N + 1),
      (N.choose n : ℝ) * s ^ n * t ^ (N - n) * avgTrace n (N - n) A B := by
  unfold pencil
  rw [add_pow_ws, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [ws_smul A B (s : ℂ) (t : ℂ) N k (N - k) (by omega), avgTrace_eq_ws,
    show k + (N - k) = N by omega, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  field_simp

theorem avgTrace_comm (n m : ℕ) (A B : Mat (Fin d)) : avgTrace n m A B = avgTrace m n B A := by
  rw [avgTrace_eq_ws, avgTrace_eq_ws, ws_comm A B (n + m) n m rfl, add_comm m n,
    Nat.choose_symm_add]

theorem avgTrace_conj (n m : ℕ) (A B : Mat (Fin d)) {U : Mat (Fin d)}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    avgTrace n m (U * A * Uᴴ) (U * B * Uᴴ) = avgTrace n m A B := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let f : Mat (Fin d) →+* Mat (Fin d) :=
    { toFun := fun X => U * X * Uᴴ
      map_one' := by rw [mul_one, h2]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_mul' := fun X Y => by
        calc U * (X * Y) * Uᴴ = U * X * 1 * Y * Uᴴ := by simp only [mul_one, mul_assoc]
          _ = U * X * Uᴴ * (U * Y * Uᴴ) := by rw [← h1]; simp only [mul_assoc] }
  have h : ws (U * A * Uᴴ) (U * B * Uᴴ) (n + m) n = U * ws A B (n + m) n * Uᴴ :=
    (map_ws f A B (n + m) n).symm
  rw [avgTrace_eq_ws, avgTrace_eq_ws, h, Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]

theorem avgTrace_one (n : ℕ) (A B : Mat (Fin d)) :
    avgTrace n 1 A B = (A ^ n * B).trace.re := by
  have h := trace_ws_one A B n 0
  rw [pow_zero, mul_one, add_zero] at h
  have hr : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [avgTrace_eq_ws, h, hr, Complex.re_ofReal_mul, Nat.choose_succ_self_right]
  push_cast
  field_simp

end M14

end

noncomputable section -- Spec

/-! # Eigenvalues of Hermitian matrices: Weyl's inequality, continuity, sums over the spectrum -/

open Matrix Set Filter Topology
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- The spectral theorem as a plain matrix product. -/
theorem spec_conj {H : Mat (Fin d)} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Mat (Fin d)) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Mat (Fin d)) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem spec_mul_star {H : Mat (Fin d)} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Mat (Fin d)) * star (hH.eigenvectorUnitary : Mat (Fin d)) = 1 :=
  Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2

theorem spec_star_mul {H : Mat (Fin d)} (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Mat (Fin d)) * (hH.eigenvectorUnitary : Mat (Fin d)) = 1 :=
  Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2

/-- The coordinates of `x` in the eigenbasis of `H`. -/
def coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) : Fin d → ℂ :=
  star (hH.eigenvectorUnitary : Mat (Fin d)) *ᵥ x

theorem re_star_dot (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem star_coord_dot {H : Mat (Fin d)} (hH : H.IsHermitian) (x y : Fin d → ℂ) :
    star (coord hH x) ⬝ᵥ y = star x ⬝ᵥ ((hH.eigenvectorUnitary : Mat (Fin d)) *ᵥ y) := by
  unfold coord
  rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- The square norm in the eigenbasis. -/
theorem norm_coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖coord hH x i‖ ^ 2 := by
  rw [← re_star_dot, star_coord_dot]
  unfold coord
  rw [mulVec_mulVec, spec_mul_star hH, one_mulVec]

/-- The quadratic form in the eigenbasis. -/
theorem form_coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ H *ᵥ x).re = ∑ i, hH.eigenvalues i * ‖coord hH x i‖ ^ 2 := by
  have h1 : star x ⬝ᵥ H *ᵥ x = star (coord hH x) ⬝ᵥ
      (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ coord hH x) := by
    rw [star_coord_dot]
    conv_lhs => rw [spec_conj hH]
    unfold coord
    rw [mulVec_mulVec, mulVec_mulVec]
  rw [h1]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- A nonzero vector: off `i`, its `H`-coordinates vanish on `p`, its `K`-coordinates off `p`. -/
theorem exists_test {H K : Mat (Fin d)} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (p : Fin d → Prop) (i : Fin d) : ∃ x : Fin d → ℂ, x ≠ 0 ∧
      (∀ j, j ≠ i → p j → coord hH x j = 0) ∧ (∀ j, j ≠ i → ¬ p j → coord hK x j = 0) := by
  classical
  let M : Matrix {j // j ≠ i} (Fin d) ℂ := fun j l =>
    if p j then star (hH.eigenvectorUnitary : Mat (Fin d)) j l
    else star (hK.eigenvectorUnitary : Mat (Fin d)) j l
  have hlt : Module.finrank ℂ ({j // j ≠ i} → ℂ) < Module.finrank ℂ (Fin d → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  have hx' : M *ᵥ x = 0 := by simpa using hx
  refine ⟨x, hx0, fun j hj hp => ?_, fun j hj hp => ?_⟩
  · have h := congrFun hx' ⟨j, hj⟩
    simpa [M, mulVec, dotProduct, hp, coord] using h
  · have h := congrFun hx' ⟨j, hj⟩
    simpa [M, mulVec, dotProduct, hp, coord] using h

theorem weyl {H K : Mat (Fin d)} (hH : H.IsHermitian) (hK : K.IsHermitian) {ε : ℝ}
    (h : ∀ x : Fin d → ℂ, (star x ⬝ᵥ H *ᵥ x).re ≤ (star x ⬝ᵥ K *ᵥ x).re + ε * (star x ⬝ᵥ x).re)
    (i : Fin d) : hH.eigenvalues i ≤ hK.eigenvalues i + ε := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have eH : ∀ a b, e.symm a ≤ e.symm b → hH.eigenvalues b ≤ hH.eigenvalues a :=
    fun a b hab => hH.eigenvalues₀_antitone hab
  have eK : ∀ a b, e.symm a ≤ e.symm b → hK.eigenvalues b ≤ hK.eigenvalues a :=
    fun a b hab => hK.eigenvalues₀_antitone hab
  obtain ⟨x, hx0, h1, h2⟩ := exists_test hH hK (fun j => e.symm i < e.symm j) i
  have hn : 0 < (star x ⬝ᵥ x).re := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    rw [re_star_dot]
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ j, by have := norm_pos_iff.2 hj; positivity⟩
  have hl : hH.eigenvalues i * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ H *ᵥ x).re := by
    rw [form_coord hH, norm_coord hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : e.symm i < e.symm j
    · rw [h1 j (fun hji => by rw [hji] at hj; exact lt_irrefl _ hj) hj]
      simp
    · exact mul_le_mul_of_nonneg_right (eH _ _ (not_lt.1 hj)) (by positivity)
  have hu : (star x ⬝ᵥ K *ᵥ x).re ≤ hK.eigenvalues i * (star x ⬝ᵥ x).re := by
    rw [form_coord hK, norm_coord hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : e.symm i ≤ e.symm j
    · exact mul_le_mul_of_nonneg_right (eK _ _ hj) (by positivity)
    · rw [h2 j (fun hji => hj (by rw [hji])) (fun hlt => hj hlt.le)]
      simp
  refine le_of_mul_le_mul_right ?_ hn
  have := h x
  rw [add_mul]
  linarith

theorem FormIn.eigenvalues_mem {H : Mat (Fin d)} (hH : H.IsHermitian) {lo hi : ℝ}
    (h : FormIn H lo hi) (i : Fin d) : hH.eigenvalues i ∈ Icc lo hi := by
  have hc : coord hH ⇑(hH.eigenvectorBasis i) = Pi.single i 1 :=
    hH.star_eigenvectorUnitary_mulVec i
  have h1 := h ⇑(hH.eigenvectorBasis i)
  rw [form_coord hH, norm_coord hH, hc] at h1
  have e1 : ∑ j, ‖(Pi.single i 1 : Fin d → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have e2 : ∑ j, hH.eigenvalues j * ‖(Pi.single i 1 : Fin d → ℂ) j‖ ^ 2 = hH.eigenvalues i := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  rw [e1, e2, mul_one, mul_one] at h1
  exact h1

theorem exists_formIn (H : Mat (Fin d)) : ∃ c : ℝ, 0 < c ∧ FormIn H (-c) c := by
  refine ⟨∑ i, ∑ j, ‖H i j‖ + 1, by positivity, fun x => ?_⟩
  have hn : 0 ≤ (star x ⬝ᵥ x).re := by rw [re_star_dot]; positivity
  have hx : ∀ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ x).re := fun i => by
    rw [re_star_dot]
    exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hb : |(star x ⬝ᵥ H *ᵥ x).re| ≤ (∑ i, ∑ j, ‖H i j‖) * (star x ⬝ᵥ x).re := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h0 : ‖x i‖ * ‖x j‖ ≤ (star x ⬝ᵥ x).re := by
      nlinarith [hx i, hx j, sq_nonneg (‖x i‖ - ‖x j‖)]
    have h1 : ‖star x i * (H i j * x j)‖ = ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
      rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
  have h2 := abs_le.1 hb
  constructor <;> linarith [h2.1, h2.2]

theorem PosDef.exists_formIn {H : Mat (Fin d)} (hH : H.PosDef) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ FormIn H lo hi := by
  rcases isEmpty_or_nonempty (Fin d) with he | he
  · exact ⟨1, 1, one_pos, le_rfl, fun x => by simp [dotProduct]⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min hH.1.eigenvalues
    obtain ⟨j, hj⟩ := Finite.exists_max hH.1.eigenvalues
    refine ⟨_, _, hH.eigenvalues_pos i, hi j, fun x => ?_⟩
    rw [form_coord hH.1, norm_coord hH.1, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k) (by positivity),
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k) (by positivity)⟩

theorem form_pencil (A B : Mat (Fin d)) (s t : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A B s t *ᵥ x).re =
      s * (star x ⬝ᵥ A *ᵥ x).re + t * (star x ⬝ᵥ B *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

theorem mul_le_abs_bound {a c n u v : ℝ} (h1 : -c * n ≤ a) (h2 : a ≤ c * n) :
    (u - v) * a ≤ c * |u - v| * n := by
  have h : |a| ≤ c * n := abs_le.2 ⟨by linarith, h2⟩
  calc (u - v) * a ≤ |(u - v) * a| := le_abs_self _
    _ = |u - v| * |a| := abs_mul _ _
    _ ≤ |u - v| * (c * n) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = c * |u - v| * n := by ring

theorem continuous_eigenvalues {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) (i : Fin d) : Continuous fun s : ℝ => (pencil_herm hA hB s t).eigenvalues i := by
  obtain ⟨c, hc, hf⟩ := exists_formIn A
  refine (LipschitzWith.of_le_add_mul' c fun u v => ?_).continuous
  refine weyl _ _ (fun x => ?_) i
  have h := mul_le_abs_bound (u := u) (v := v) (hf x).1 (hf x).2
  rw [form_pencil, form_pencil, Real.dist_eq]
  linarith

theorem continuous_eigenvalues' {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) (i : Fin d) : Continuous fun t : ℝ => (pencil_herm hA hB s t).eigenvalues i := by
  obtain ⟨c, hc, hf⟩ := exists_formIn B
  refine (LipschitzWith.of_le_add_mul' c fun u v => ?_).continuous
  refine weyl _ _ (fun x => ?_) i
  have h := mul_le_abs_bound (u := u) (v := v) (hf x).1 (hf x).2
  rw [form_pencil, form_pencil, Real.dist_eq]
  linarith

/-- If `K = U diag(g) U*` then the eigenvalues of `K` are the numbers `g i`, as a multiset. -/
theorem sum_eigenvalues_of_conj {K U : Mat (Fin d)} (hK : K.IsHermitian) (hU : star U * U = 1)
    (g : Fin d → ℝ) (h : K = U * diagonal (fun i => ((g i : ℝ) : ℂ)) * star U) (f : ℝ → ℝ) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (g i) := by
  have hp : K.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((g i : ℝ) : ℂ)) := by
    rw [h, charpoly_mul_comm, ← mul_assoc, hU, one_mul, charpoly_diagonal]
  have hr : K.charpoly.roots = Multiset.map (fun i => ((g i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hK.roots_charpoly_eq_eigenvalues] at hr
  have h2 := congrArg (fun m => (Multiset.map (fun z : ℂ => f z.re) m).sum) hr
  simp only [Multiset.map_map, Function.comp_def] at h2
  exact h2

theorem sub_conj {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ) :
    H - (c : ℂ) • (1 : Mat (Fin d)) = (hH.eigenvectorUnitary : Mat (Fin d)) *
      diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Mat (Fin d)) := by
  have h1 : diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) =
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • (1 : Mat (Fin d)) := by
    rw [smul_one_eq_diagonal, diagonal_sub]
    simp
  rw [h1, mul_sub, sub_mul, ← spec_conj hH, mul_smul_comm, mul_one, smul_mul_assoc,
    spec_mul_star hH]

theorem sum_eigenvalues_smul {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ)
    (hc : ((c : ℂ) • H).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hc.eigenvalues i) = ∑ i, f (c * hH.eigenvalues i) := by
  refine sum_eigenvalues_of_conj hc (spec_star_mul hH) _ ?_ f
  have h1 : diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) =
      (c : ℂ) • diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [← diagonal_smul]
    congr 1
    ext i
    simp
  rw [h1, mul_smul_comm, smul_mul_assoc, ← spec_conj hH]

theorem sum_eigenvalues_sub {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ)
    (hc : (H - (c : ℂ) • (1 : Mat (Fin d))).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hc.eigenvalues i) = ∑ i, f (hH.eigenvalues i - c) :=
  sum_eigenvalues_of_conj hc (spec_star_mul hH) _
    (sub_conj hH c) f

theorem conj_pow_eq {U D : Mat (Fin d)} (hU : star U * U = 1) (N : ℕ) (hV : U * star U = 1) :
    (U * D * star U) ^ N = U * D ^ N * star U := by
  induction N with
  | zero => simp [hV]
  | succ N ih =>
    calc (U * D * star U) ^ (N + 1) = U * D ^ N * (star U * U) * D * star U := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = U * D ^ (N + 1) * star U := by rw [hU, mul_one, pow_succ]; simp only [mul_assoc]

theorem sum_eigenvalues_pow {H : Mat (Fin d)} (hH : H.IsHermitian) (N : ℕ) :
    ∑ i, hH.eigenvalues i ^ N = (H ^ N).trace.re := by
  rw [← sum_eigenvalues_of_conj (hH.pow N) (spec_star_mul hH)
    (fun i => hH.eigenvalues i ^ N) ?_ (fun y => y), (hH.pow N).trace_eq_sum_eigenvalues]
  · simp
  · conv_lhs => rw [spec_conj hH]
    rw [conj_pow_eq (spec_star_mul hH) N (spec_mul_star hH), diagonal_pow]
    congr 3
    ext i
    simp

theorem sum_log_eigenvalues {H : Mat (Fin d)} (hH : H.PosDef) (hH' : H.IsHermitian) :
    ∑ i, Real.log (hH'.eigenvalues i) = Real.log H.det.re := by
  have h1 : H.det.re = ∏ i, hH'.eigenvalues i := by
    rw [hH'.det_eq_prod_eigenvalues]
    norm_cast
  rw [h1, Real.log_prod fun i _ => (hH.eigenvalues_pos i).ne']

theorem norm_det_sub {H : Mat (Fin d)} (hH : H.IsHermitian) (a : ℝ) :
    ‖(H - (a : ℂ) • (1 : Mat (Fin d))).det‖ = ∏ i, |hH.eigenvalues i - a| := by
  rw [sub_conj hH a, det_mul, det_mul, mul_right_comm, ← det_mul, spec_mul_star hH,
    det_one, one_mul, det_diagonal, norm_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]

end M14

end

noncomputable section -- Monomial

/-!
# The planar functional of a monomial is a mean of words

The waves `(s a + b) ^ N` give, for every `s ≥ 0`, an identity between two polynomials in `s`.
Comparing coefficients gives the value of the functional at every monomial.
-/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

theorem hasDerivAt_pow_two (c : ℝ) (e : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c * (e * y ^ (e - 1))) (c * (e * (e - 1) * x ^ (e - 2))) x := by
  refine (((hasDerivAt_pow (e - 1) x).const_mul (e : ℝ)).const_mul c).congr_deriv ?_
  rcases e with _ | e
  · simp
  · rw [Nat.add_sub_cancel, show e + 1 - 2 = e - 1 by omega]
    push_cast
    ring

/-- Differentiate a polynomial identity twice. -/
theorem second_deriv_sum (S : Finset ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) (N : ℕ) (p q : ℝ)
    (h : ∀ x : ℝ, ∑ k ∈ S, c k * x ^ e k = (p * x + q) ^ N) (x : ℝ) :
    ∑ k ∈ S, c k * (e k * (e k - 1) * x ^ (e k - 2)) =
      p ^ 2 * (N * (N - 1) * (p * x + q) ^ (N - 2)) := by
  have hl : ∀ y : ℝ, HasDerivAt (fun x : ℝ => p * x + q) p y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul p).add_const q
  have h1 : ∀ y : ℝ, ∑ k ∈ S, c k * (e k * y ^ (e k - 1)) =
      p * (N * (p * y + q) ^ (N - 1)) := by
    intro y
    have a1 : HasDerivAt (fun x : ℝ => ∑ k ∈ S, c k * x ^ e k)
        (∑ k ∈ S, c k * (e k * y ^ (e k - 1))) y :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (e k) y).const_mul (c k)
    have a2 : HasDerivAt (fun x : ℝ => (p * x + q) ^ N) (N * (p * y + q) ^ (N - 1) * p) y :=
      (hl y).fun_pow N
    rw [funext h] at a1
    rw [a1.unique a2]
    ring
  have a1 : HasDerivAt (fun x : ℝ => ∑ k ∈ S, c k * (e k * x ^ (e k - 1)))
      (∑ k ∈ S, c k * (e k * (e k - 1) * x ^ (e k - 2))) x :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_pow_two (c k) (e k) x
  have a2 := (hasDerivAt_pow_two p N (p * x + q)).comp x (hl x)
  rw [funext h1] at a1
  rw [a1.unique a2]
  ring

theorem wave_pow_eq (N : ℕ) (s a b : ℝ) :
    (s * a + b) ^ N = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * s ^ k * (a ^ k * b ^ (N - k)) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

/-- The Laplacian of the binomial formula. -/
theorem wave_laplace_eq (N : ℕ) (s a b : ℝ) :
    (s ^ 2 + 1 ^ 2) * (N * (N - 1) * (s * a + b) ^ (N - 2)) = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * s ^ k * (k * (k - 1) * a ^ (k - 2) * b ^ (N - k) +
        ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) - 1) * a ^ k * b ^ (N - k - 2)) := by
  have h1 := second_deriv_sum (Finset.range (N + 1))
    (fun k => (N.choose k : ℝ) * s ^ k * b ^ (N - k)) (fun k => k) N s b
    (fun x => by
      rw [wave_pow_eq]
      exact Finset.sum_congr rfl fun k _ => by ring) a
  have h2 := second_deriv_sum (Finset.range (N + 1))
    (fun k => (N.choose k : ℝ) * s ^ k * a ^ k) (fun k => N - k) N 1 (s * a)
    (fun x => by
      rw [one_mul, add_comm x, wave_pow_eq]
      exact Finset.sum_congr rfl fun k _ => by ring) b
  rw [one_mul, add_comm b] at h2
  rw [add_mul, ← h1, ← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A continuous function is integrable for the planar measure. -/
theorem Planar.integrable_of_continuous {A B : Mat (Fin d)} (P : Planar A B) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : Integrable f P.mu := by
  have := P.fin
  have h : IntegrableOn f (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) P.mu :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem P.supp] at h

/-- The Laplacian of the monomial `a ^ k * b ^ j`. -/
def lapMono (k j : ℕ) (x : ℝ × ℝ) : ℝ :=
  k * (k - 1) * x.1 ^ (k - 2) * x.2 ^ j + j * (j - 1) * x.1 ^ k * x.2 ^ (j - 2)

theorem continuous_lapMono (k j : ℕ) : Continuous (lapMono k j) := by
  unfold lapMono
  fun_prop

/-- The generating identity in `s`. -/
theorem Planar.wave_sum {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        P.T (fun x => x.1 ^ k * x.2 ^ (N - k)) (lapMono k (N - k)) * s ^ k =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * avgTrace k (N - k) A B * s ^ k := by
  have hw := P.wave s 1 hs zero_le_one (by linarith) (fun v => v ^ N)
    (fun v => 1 * (N * v ^ (N - 1))) (fun v => 1 * (N * (N - 1) * v ^ (N - 2)))
    (fun v _ => by simpa only [one_mul] using hasDerivAt_pow N v)
    (fun v _ => hasDerivAt_pow_two 1 N v) (by fun_prop) (pencil_herm hA hB s 1)
  rw [sum_eigenvalues_pow, trace_pencil_pow] at hw
  simp only [one_mul, one_pow, mul_one] at hw
  have hl : ∀ x : ℝ × ℝ, (s ^ 2 + 1) * (N * (N - 1) * (s * x.1 + x.2) ^ (N - 2)) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * s ^ k * lapMono k (N - k) x := by
    intro x
    have := wave_laplace_eq N s x.1 x.2
    rwa [one_pow] at this
  simp only [hl] at hw
  simp only [wave_pow_eq] at hw
  rw [integral_finsetSum _ fun k _ =>
    (P.integrable_of_continuous (continuous_lapMono k (N - k))).const_mul _,
    Finset.sum_comm, ← Finset.sum_add_distrib] at hw
  calc _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [integral_const_mul, ← Finset.mul_sum, ← mul_add]
        unfold Planar.T
        ring
    _ = _ := hw
    _ = _ := Finset.sum_congr rfl fun k _ => by ring

theorem coeff_eq_of_sum_eq {N : ℕ} {u v : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → ∑ k ∈ Finset.range (N + 1), u k * s ^ k =
      ∑ k ∈ Finset.range (N + 1), v k * s ^ k) {n : ℕ} (hn : n ≤ N) : u n = v n := by
  let p : (ℕ → ℝ) → Polynomial ℝ := fun w =>
    ∑ k ∈ Finset.range (N + 1), Polynomial.C (w k) * Polynomial.X ^ k
  have hc : ∀ w, (p w).coeff n = w n := by
    intro w
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  have hp : p u = p v := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite (0 : ℝ)).mono fun s hs => ?_)
    simpa [p, Polynomial.eval_finsetSum] using h s hs
  rw [← hc u, hp, hc v]

theorem Planar.T_monomial {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (n m : ℕ) :
    P.T (fun x => x.1 ^ n * x.2 ^ m)
      (fun x => n * (n - 1) * x.1 ^ (n - 2) * x.2 ^ m + m * (m - 1) * x.1 ^ n * x.2 ^ (m - 2)) =
    avgTrace n m A B := by
  have h := coeff_eq_of_sum_eq (fun s hs => P.wave_sum hA hB (n + m) hs) (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at h
  have hc : ((n + m).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n m)).ne'
  exact mul_left_cancel₀ hc h

end M14

end

noncomputable section -- Test

/-!
# The test functions

`psi x = x - 1 - log x`, evaluated at `a ^ p * b / r`, its Laplacian `lap p r`, and the two
pieces of both, cut at `a ^ p * b = r`.
-/

namespace M14

/-- `x - 1 - log x`. -/
def psi (x : ℝ) : ℝ := x - 1 - Real.log x

/-- The Laplacian of `psi (a ^ p * b / r)`. -/
def lap (p r : ℝ) (x : ℝ × ℝ) : ℝ :=
  p * (p - 1) * x.1 ^ (p - 2) * x.2 / r + p / x.1 ^ 2 + 1 / x.2 ^ 2

/-- The piece below the cut. -/
def gLow (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then psi (x.1 ^ p * x.2 / r) else 0

/-- Its Laplacian. -/
def lLow (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then lap p r x else 0

/-- The piece above the cut. -/
def gUp (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then 0 else psi (x.1 ^ p * x.2 / r)

/-- Its Laplacian. -/
def lUp (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then 0 else lap p r x

theorem psi_one : psi 1 = 0 := by simp [psi]

theorem psi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psi x := by
  have := Real.log_le_sub_one_of_pos hx
  unfold psi
  linarith

theorem lap_nonneg {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    0 ≤ lap p r x := by
  unfold lap
  have h3 : 0 < x.1 ^ (p - 2) := Real.rpow_pos_of_pos h1 _
  have h4 : 0 ≤ p - 1 := by linarith
  positivity

theorem low_add_up (p r : ℝ) (x : ℝ × ℝ) : gLow p r x + gUp p r x = psi (x.1 ^ p * x.2 / r) := by
  unfold gLow gUp
  split_ifs <;> simp

theorem lLow_add_lUp (p r : ℝ) (x : ℝ × ℝ) : lLow p r x + lUp p r x = lap p r x := by
  unfold lLow lUp
  split_ifs <;> simp

end M14

end

noncomputable section -- ExactA

/-! # Linearity of the planar functional and its value on `f a * b` -/

open Matrix MeasureTheory Set Polynomial
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- A function that is continuous on the box is integrable. -/
theorem Planar.integrable_of_contOn_box {A B : Mat (Fin d)} (P : Planar A B) {l : ℝ × ℝ → ℝ}
    (hl : ContinuousOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi)) : Integrable l P.mu := by
  have := P.fin
  have h := hl.integrableOn_compact (μ := P.mu) (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem P.supp] at h

/-- Linearity of the functional, with equations that are needed only on the box. -/
theorem Planar.T_comb {A B : Mat (Fin d)} (P : Planar A B) {g l g1 l1 g2 l2 g3 l3 : ℝ × ℝ → ℝ}
    (c1 c2 c3 c0 : ℝ) (h1 : Integrable l1 P.mu) (h2 : Integrable l2 P.mu)
    (h3 : Integrable l3 P.mu)
    (hg : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, g x = c1 * g1 x + c2 * g2 x + c3 * g3 x + c0)
    (hl : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, l x = c1 * l1 x + c2 * l2 x + c3 * l3 x) :
    P.T g l = c1 * P.T g1 l1 + c2 * P.T g2 l2 + c3 * P.T g3 l3 + d * c0 := by
  have e1 : ∑ j, g (P.pt j) = c1 * ∑ j, g1 (P.pt j) + c2 * ∑ j, g2 (P.pt j) +
      c3 * ∑ j, g3 (P.pt j) + d * c0 := by
    rw [Finset.sum_congr rfl fun j _ => hg _ (P.pt_mem j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : ∫ x, l x ∂P.mu = c1 * ∫ x, l1 x ∂P.mu + c2 * ∫ x, l2 x ∂P.mu +
      c3 * ∫ x, l3 x ∂P.mu := by
    have e : ∫ x, l x ∂P.mu = ∫ x, (c1 * l1 x + c2 * l2 x + c3 * l3 x) ∂P.mu :=
      integral_congr_ae (P.supp.mono fun x hx => hl x hx)
    have i1 := h1.const_mul c1
    have i2 := h2.const_mul c2
    have i3 := h3.const_mul c3
    have i12 : Integrable (fun x => c1 * l1 x + c2 * l2 x) P.mu := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  unfold Planar.T
  rw [e1, e2]
  ring

/-- The functional is bounded by the bounds of its two arguments on the box. -/
theorem Planar.abs_T_le {A B : Mat (Fin d)} (P : Planar A B) {g l : ℝ × ℝ → ℝ} {K L : ℝ}
    (hg : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, |g x| ≤ K)
    (hl : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, |l x| ≤ L) :
    |P.T g l| ≤ d * K + L * P.mu.real univ := by
  have := P.fin
  have e1 : |∑ j, g (P.pt j)| ≤ d * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hg _ (P.pt_mem j)).trans ?_
    simp
  have e2 : ‖∫ x, l x ∂P.mu‖ ≤ L * P.mu.real univ :=
    norm_integral_le_of_norm_le_const (P.supp.mono fun x hx => hl x hx)
  rw [Real.norm_eq_abs] at e2
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

theorem exists_antideriv (q : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [derivative_add, hP, hQ]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    congr 1
    push_cast
    field_simp

/-- A polynomial with a given derivative that is close to the derivative of `f` is close to `f`. -/
theorem exists_antideriv_near {f f₁ : ℝ → ℝ} {lo hi ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (f₁ x) x) (q : ℝ[X])
    (hq : ∀ x ∈ Icc lo hi, |q.eval x - f₁ x| ≤ ε) :
    ∃ Q : ℝ[X], derivative Q = q ∧ ∀ x ∈ Icc lo hi, |Q.eval x - f x| ≤ ε * (hi - lo) := by
  obtain ⟨R, hR⟩ := exists_antideriv q
  refine ⟨R + C (f lo - R.eval lo), by simp [hR], fun x hx => ?_⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := lo) (b := hi)
    (f := fun y => R.eval y - f y) (f' := fun y => q.eval y - f₁ y) (C := ε)
    (fun y hy => by
      have := R.hasDerivAt y
      rw [hR] at this
      exact (this.sub (hf y hy)).hasDerivWithinAt)
    (fun y hy => hq y (Ico_subset_Icc_self hy)) x hx
  rw [Real.norm_eq_abs] at h
  have e : (R + C (f lo - R.eval lo)).eval x - f x = R.eval x - f x - (R.eval lo - f lo) := by
    simp only [eval_add, eval_C]
    ring
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hε)

/-- Approximation of a `C²` function by a polynomial together with the second derivative. -/
theorem exists_poly_C2 {f f₁ f₂ : ℝ → ℝ} {lo hi ε : ℝ} (hε : 0 < ε) (hle : lo ≤ hi)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc lo hi, HasDerivAt f₁ (f₂ x) x) (hf₂ : ContinuousOn f₂ (Icc lo hi)) :
    ∃ Q : ℝ[X], (∀ x ∈ Icc lo hi, |(derivative (derivative Q)).eval x - f₂ x| ≤ ε) ∧
      ∀ x ∈ Icc lo hi, |Q.eval x - f x| ≤ ε * (hi - lo) * (hi - lo) := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn lo hi f₂ hf₂ ε hε
  have hq' : ∀ x ∈ Icc lo hi, |q.eval x - f₂ x| ≤ ε := fun x hx => (hq x hx).le
  obtain ⟨Q₁, h1, h2⟩ := exists_antideriv_near hε.le hf₁ q hq'
  have h0 : 0 ≤ ε * (hi - lo) := mul_nonneg hε.le (by linarith)
  obtain ⟨Q, h3, h4⟩ := exists_antideriv_near h0 hf Q₁ h2
  exact ⟨Q, by rwa [h3, h1], h4⟩

/-- The functional of `Q a * b` for a polynomial `Q`. -/
theorem Planar.T_poly {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {a : Fin d → ℝ} (hd : A = diagonal fun i => (a i : ℂ)) (Q : ℝ[X]) :
    P.T (fun x => Q.eval x.1 * x.2) (fun x => (derivative (derivative Q)).eval x.1 * x.2) =
      ∑ i, Q.eval (a i) * (B i i).re := by
  have hi : ∀ Q : ℝ[X], Integrable (fun x : ℝ × ℝ => Q.eval x.1 * x.2) P.mu := fun Q =>
    P.integrable_of_contOn_box ((Q.continuous.comp continuous_fst).mul continuous_snd).continuousOn
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [P.T_comb (g1 := fun x => p.eval x.1 * x.2) (g2 := fun x => q.eval x.1 * x.2)
      (g3 := fun _ => 0) (l3 := fun _ => 0) 1 1 0 0 (hi (derivative (derivative p)))
      (hi (derivative (derivative q))) (integrable_zero _ _ _)
      (fun x _ => by simp only [eval_add]; ring)
      (fun x _ => by simp only [derivative_add, eval_add]; ring), hp, hq]
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n c =>
    have hc : Continuous fun x : ℝ × ℝ =>
        ((n : ℝ) * (n - 1) * x.1 ^ (n - 2) * x.2 ^ 1 +
          ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * x.1 ^ n * x.2 ^ (1 - 2)) := by fun_prop
    have h := P.T_monomial hA hB n 1
    rw [avgTrace_one] at h
    have ht : (A ^ n * B).trace.re = ∑ i, a i ^ n * (B i i).re := by
      rw [hd, diagonal_pow, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, diagonal_mul, Pi.pow_apply, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul]
    rw [P.T_comb (g1 := fun x => x.1 ^ n * x.2 ^ 1) (g2 := fun _ => 0) (l2 := fun _ => 0)
      (g3 := fun _ => 0) (l3 := fun _ => 0) c 0 0 0 (P.integrable_of_contOn_box hc.continuousOn)
      (integrable_zero _ _ _) (integrable_zero _ _ _)
      (fun x _ => by simp only [eval_monomial]; ring)
      (fun x _ => ?_), h, ht]
    · simp only [eval_monomial, Finset.mul_sum, zero_mul, add_zero, mul_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [derivative_monomial, derivative_monomial, eval_monomial, Nat.sub_sub]
      rcases n with _ | n
      · simp
      · push_cast
        ring

/-- The diagonal entries lie in the box. -/
theorem Planar.diag_mem {A B : Mat (Fin d)} (P : Planar A B) {a : Fin d → ℝ}
    (hd : A = diagonal fun i => (a i : ℂ)) (i : Fin d) : a i ∈ Icc P.lo P.hi := by
  have h := P.formA (Pi.single i 1)
  have e1 : (star (Pi.single i 1 : Fin d → ℂ) ⬝ᵥ (Pi.single i 1 : Fin d → ℂ)).re = 1 := by
    simp
  have e2 : (star (Pi.single i 1 : Fin d → ℂ) ⬝ᵥ A *ᵥ (Pi.single i 1 : Fin d → ℂ)).re = a i := by
    rw [hd]
    simp
  rw [e1, e2, mul_one, mul_one] at h
  exact h

/-- The functional of `f a * b` for a `C²` function `f`. -/
theorem Planar.T_line {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {a : Fin d → ℝ} (hd : A = diagonal fun i => (a i : ℂ))
    {f f₁ f₂ : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, 0 < x → HasDerivAt f₁ (f₂ x) x) (hf₂ : ContinuousOn f₂ (Ioi 0)) :
    P.T (fun x => f x.1 * x.2) (fun x => f₂ x.1 * x.2) = ∑ i, f (a i) * (B i i).re := by
  have hlo := P.lo_pos
  have hle := P.lo_le
  have hs : ∀ x ∈ Icc P.lo P.hi, 0 < x := fun x hx => hlo.trans_le hx.1
  have hc : ContinuousOn f₂ (Icc P.lo P.hi) := hf₂.mono hs
  have i1 : Integrable (fun x : ℝ × ℝ => f₂ x.1 * x.2) P.mu :=
    P.integrable_of_contOn_box ((hc.comp continuousOn_fst
      fun x (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) => hx.1).mul continuousOn_snd)
  set w := P.hi - P.lo with hw
  have hw0 : 0 ≤ w := by linarith
  set M := d * (w * w * P.hi) + P.hi * P.mu.real univ + w * w * ∑ i, |(B i i).re| with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ P.hi := by linarith
    have : 0 ≤ ∑ i, |(B i i).re| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  set K := P.T (fun x => f x.1 * x.2) (fun x => f₂ x.1 * x.2) - ∑ i, f (a i) * (B i i).re with hK
  have key : ∀ ε : ℝ, 0 < ε → |K| ≤ ε * M := by
    intro ε hε
    obtain ⟨Q, h2, h0⟩ := exists_poly_C2 hε hle (fun x hx => hf x (hs x hx))
      (fun x hx => hf₁ x (hs x hx)) hc
    have i2 : Integrable (fun x : ℝ × ℝ => (derivative (derivative Q)).eval x.1 * x.2) P.mu :=
      P.integrable_of_contOn_box
        (((derivative (derivative Q)).continuous.comp continuous_fst).mul
          continuous_snd).continuousOn
    have e1 := P.T_comb (g := fun x => (Q.eval x.1 - f x.1) * x.2)
      (l := fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2)
      (g1 := fun x => Q.eval x.1 * x.2) (g2 := fun x => f x.1 * x.2)
      (g3 := fun _ => 0) (l3 := fun _ => 0) 1 (-1) 0 0 i2 i1 (integrable_zero _ _ _)
      (fun x _ => by ring) (fun x _ => by ring)
    rw [P.T_poly hA hB hd Q] at e1
    have b1 := P.abs_T_le (g := fun x => (Q.eval x.1 - f x.1) * x.2)
      (l := fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2)
      (K := ε * w * w * P.hi) (L := ε * P.hi)
      (fun x hx => by
        rw [abs_mul, abs_of_pos (hs _ hx.2)]
        exact mul_le_mul (h0 _ hx.1) hx.2.2 (hs _ hx.2).le (by positivity))
      (fun x hx => by
        rw [abs_mul, abs_of_pos (hs _ hx.2)]
        exact mul_le_mul (h2 _ hx.1) hx.2.2 (hs _ hx.2).le hε.le)
    have b2 : |∑ i, (Q.eval (a i) - f (a i)) * (B i i).re| ≤
        ε * w * w * ∑ i, |(B i i).re| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h0 _ (P.diag_mem hd i)) (abs_nonneg _)
    have e2 : K = ∑ i, (Q.eval (a i) - f (a i)) * (B i i).re -
        P.T (fun x => (Q.eval x.1 - f x.1) * x.2)
          (fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2) := by
      rw [e1, hK]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e2]
    refine (abs_sub _ _).trans ((add_le_add b2 b1).trans (le_of_eq ?_))
    rw [hM]
    ring
  have hK0 : K = 0 := by
    by_contra hne
    have hp : 0 < |K| := abs_pos.mpr hne
    have h := key (|K| / (2 * (M + 1))) (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith
  linarith

end M14

end

noncomputable section -- Exact

/-! # The planar functional of `psi (a ^ p * b / r)` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- The diagonal matrix of the powers `a i ^ s`. -/
def dpow (a : Fin d → ℝ) (s : ℝ) : Mat (Fin d) := diagonal fun i => ((a i ^ s : ℝ) : ℂ)

/-- `A ^ (p / 2) * B * A ^ (p / 2)` for `A = diagonal a`. -/
def sand (a : Fin d → ℝ) (p : ℝ) (B : Mat (Fin d)) : Mat (Fin d) :=
  dpow a (p / 2) * B * dpow a (p / 2)

theorem exact_dpow_herm (a : Fin d → ℝ) (s : ℝ) : (dpow a s).IsHermitian := by
  unfold dpow Matrix.IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  simp

theorem sand_herm (a : Fin d → ℝ) (p : ℝ) {B : Mat (Fin d)} (hB : B.IsHermitian) :
    (sand a p B).IsHermitian := by
  have h : (dpow a (p / 2))ᴴ = dpow a (p / 2) := by
    unfold dpow
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  unfold sand Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, h, hB.eq, Matrix.mul_assoc]

theorem exact_dpow_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) : (dpow a s).PosDef := by
  unfold dpow
  rw [posDef_diagonal_iff]
  intro i
  exact_mod_cast Real.rpow_pos_of_pos (ha i) s

theorem sand_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) {B : Mat (Fin d)}
    (hB : B.PosDef) : (sand a p B).PosDef := by
  have h := hB.conjTranspose_mul_mul_same (B := dpow a (p / 2))
    (Matrix.mulVec_injective_of_isUnit (exact_dpow_posDef ha (p / 2)).isUnit)
  rwa [(exact_dpow_herm a (p / 2)).eq] at h

theorem det_dpow (a : Fin d → ℝ) (s : ℝ) : (dpow a s).det = ((∏ i, a i ^ s : ℝ) : ℂ) := by
  unfold dpow
  rw [det_diagonal, Complex.ofReal_prod]

theorem log_prod_rpow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) :
    Real.log (∏ i, a i ^ s) = s * ∑ i, Real.log (a i) := by
  rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (ha i) s).ne', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (ha i) s

theorem log_det_sand {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) {B : Mat (Fin d)}
    (hB : B.PosDef) :
    Real.log (sand a p B).det.re = p * ∑ i, Real.log (a i) + Real.log B.det.re := by
  have hb : 0 < B.det.re := (Complex.pos_iff.mp hB.det_pos).1
  have hq : 0 < ∏ i, a i ^ (p / 2) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _
  have e : (sand a p B).det.re = (∏ i, a i ^ (p / 2)) * (B.det.re * ∏ i, a i ^ (p / 2)) := by
    unfold sand
    rw [det_mul, det_mul, det_dpow, mul_assoc, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  rw [e, Real.log_mul hq.ne' (mul_pos hb hq).ne', Real.log_mul hb.ne' hq.ne', log_prod_rpow ha]
  ring

theorem trace_sand {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) (B : Mat (Fin d)) :
    (sand a p B).trace.re = ∑ i, a i ^ p * (B i i).re := by
  unfold sand dpow
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, mul_diagonal, diagonal_mul, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul]
  have : a i ^ p = a i ^ (p / 2) * a i ^ (p / 2) := by
    rw [← Real.rpow_add (ha i)]
    congr 1
    ring
  rw [this]
  ring

/-- The functional of the logarithm of a wave. -/
theorem Planar.T_log {A B : Mat (Fin d)} (P : Planar A B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) (hH : (pencil A B s t).PosDef) :
    P.T (fun x => Real.log (s * x.1 + t * x.2))
      (fun x => (s ^ 2 + t ^ 2) * -((s * x.1 + t * x.2) ^ 2)⁻¹) =
        Real.log (pencil A B s t).det.re := by
  rw [← sum_log_eigenvalues hH hH.isHermitian]
  refine P.wave s t hs ht hst Real.log (fun v => v⁻¹) (fun v => -(v ^ 2)⁻¹)
    (fun v hv => Real.hasDerivAt_log hv.ne') (fun v hv => hasDerivAt_inv hv.ne') ?_ _
  exact ((continuousOn_id.pow 2).inv₀ fun v hv => pow_ne_zero 2 (ne_of_gt hv)).neg

theorem Planar.T_psi {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    (P : Planar (dpow a 1) B) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    P.T (fun x => psi (x.1 ^ p * x.2 / r)) (lap p r) =
      ∑ i, psi ((sand_herm a p hB.isHermitian).eigenvalues i / r) := by
  have hbox : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, 0 < x.1 ∧ 0 < x.2 := fun x hx =>
    ⟨P.lo_pos.trans_le hx.1.1, P.lo_pos.trans_le hx.2.1⟩
  have pa : pencil (dpow a 1) B 1 0 = dpow a 1 := by simp [pencil]
  have pb : pencil (dpow a 1) B 0 1 = B := by simp [pencil]
  have t1 := P.T_log (s := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [pa]; exact exact_dpow_posDef ha 1)
  have t2 := P.T_log (s := 0) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [pb]; exact hB)
  rw [pa, det_dpow, Complex.ofReal_re, log_prod_rpow ha] at t1
  rw [pb] at t2
  have hc2 : ContinuousOn (fun v : ℝ => p * ((p - 1) * v ^ (p - 1 - 1))) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun v hv => Or.inl (ne_of_gt hv)))
  have t3 := P.T_line (exact_dpow_herm a 1) hB.isHermitian (a := a) (by simp [dpow])
    (f := fun v => v ^ p) (f₁ := fun v => p * v ^ (p - 1))
    (f₂ := fun v => p * ((p - 1) * v ^ (p - 1 - 1)))
    (fun v hv => Real.hasDerivAt_rpow_const (Or.inl hv.ne'))
    (fun v hv => (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul p) hc2
  rw [← trace_sand ha p B] at t3
  have i3 : Integrable (fun x : ℝ × ℝ => p * ((p - 1) * x.1 ^ (p - 1 - 1)) * x.2) P.mu :=
    P.integrable_of_contOn_box
      ((hc2.comp continuousOn_fst fun x hx => (hbox x hx).1).mul continuousOn_snd)
  have ilog : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 < s + t → Integrable
      (fun x : ℝ × ℝ => (s ^ 2 + t ^ 2) * -((s * x.1 + t * x.2) ^ 2)⁻¹) P.mu := by
    intro s t hs ht hst
    refine P.integrable_of_contOn_box (continuousOn_const.mul (ContinuousOn.neg (ContinuousOn.inv₀
      (Continuous.continuousOn (by fun_prop)) fun x hx => ?_)))
    have hx := hbox x hx
    have : 0 < s * x.1 + t * x.2 := by
      rcases hs.eq_or_lt with h | h
      · have : 0 < t := by linarith
        have := mul_pos this hx.2
        have := mul_nonneg hs hx.1.le
        linarith
      · have := mul_pos h hx.1
        have := mul_nonneg ht hx.2.le
        linarith
    positivity
  rw [P.T_comb r⁻¹ (-p) (-1) (Real.log r - 1) i3
    (ilog 1 0 (by norm_num) (by norm_num) (by norm_num))
    (ilog 0 1 (by norm_num) (by norm_num) (by norm_num))
    (g1 := fun x => x.1 ^ p * x.2) (g2 := fun x => Real.log (1 * x.1 + 0 * x.2))
    (g3 := fun x => Real.log (0 * x.1 + 1 * x.2)) ?_ ?_, t1, t2, t3]
  · have hS := sand_posDef ha p hB
    have hpos := fun i => hS.eigenvalues_pos i
    have e1 := sum_log_eigenvalues hS (sand_herm a p hB.isHermitian)
    have e2 := sum_eigenvalues_pow (sand_herm a p hB.isHermitian) 1
    simp only [pow_one] at e2
    rw [log_det_sand ha p hB] at e1
    have e3 : ∀ i, psi ((sand_herm a p hB.isHermitian).eigenvalues i / r) =
        r⁻¹ * (sand_herm a p hB.isHermitian).eigenvalues i -
          Real.log ((sand_herm a p hB.isHermitian).eigenvalues i) + (Real.log r - 1) := by
      intro i
      unfold psi
      rw [Real.log_div (hpos i).ne' hr.ne']
      ring
    rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, e1, e2]
    simp
    ring
  · intro x hx
    obtain ⟨h1, h2⟩ := hbox x hx
    have hp := Real.rpow_pos_of_pos h1 p
    unfold psi
    rw [Real.log_div (mul_pos hp h2).ne' hr.ne', Real.log_mul hp.ne' h2.ne', Real.log_rpow h1]
    simp only [one_mul, zero_mul, add_zero, zero_add]
    ring
  · intro x _
    have e : p - 1 - 1 = p - 2 := by ring
    unfold lap
    simp only [one_mul, zero_mul, add_zero, zero_add, e]
    ring

end M14

end

noncomputable section -- BetaA

/-! # Helpers for the one-dimensional integrals -/

open MeasureTheory Set Filter Topology
open scoped Nat

namespace M14

/-- The powers of `t * a + b` in the denominator win at infinity. -/
theorem beta_tendsto (j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => t ^ j * ((t * a + b) ^ (j + k + 1))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * a + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const ha)
  have h2 : Tendsto (fun t : ℝ => (a ^ j)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
    have h3 := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp h1)).const_mul ((a ^ j)⁻¹)
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hs : 0 < t * a + b := by positivity
    have h4 : (t * a) ^ j ≤ (t * a + b) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    rw [mul_pow] at h4
    have h5 : t ^ j ≤ (a ^ j)⁻¹ * (t * a + b) ^ j := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h4
    calc t ^ j * ((t * a + b) ^ (j + k + 1))⁻¹
        ≤ ((a ^ j)⁻¹ * (t * a + b) ^ j) * ((t * a + b) ^ (j + k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (a ^ j)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹ := by
          rw [add_assoc, pow_add]
          have : (t * a + b) ^ j ≠ 0 := by positivity
          have : (t * a + b) ^ (k + 1) ≠ 0 := by positivity
          field_simp

/-- The derivative of a negative power of `t * a + b`. -/
theorem beta_deriv (N : ℕ) {a b t : ℝ} (h : t * a + b ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * a + b) ^ N)⁻¹) (-(N * a * ((t * a + b) ^ (N + 1))⁻¹)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * a + b) a t := by
    simpa using ((hasDerivAt_id t).mul_const a).add_const b
  have h2 := (h1.fun_pow N).fun_inv (pow_ne_zero N h)
  refine h2.congr_deriv ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [Nat.add_sub_cancel]
    generalize t * a + b = s at h
    field_simp
    ring

/-- The Beta integral, with shifted indices. -/
theorem beta_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹ =
        (j ! * k ! / (j + k + 1)! : ℝ) * (a ^ (j + 1) * b ^ (k + 1))⁻¹ := by
  have hs : ∀ t : ℝ, 0 ≤ t → 0 < t * a + b := fun t ht => by positivity
  induction j with
  | zero =>
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
        (fun t : ℝ => -(((k + 1 : ℕ) : ℝ) * a)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹)
        (t ^ 0 * ((t * a + b) ^ (0 + k + 2))⁻¹) t := by
      intro t ht
      refine ((beta_deriv (k + 1) (hs t ht).ne').const_mul _).congr_deriv ?_
      have e : 0 + k + 2 = k + 1 + 1 := by omega
      rw [e, pow_zero, one_mul]
      have : ((k + 1 : ℕ) : ℝ) * a ≠ 0 := by positivity
      rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
    have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ 0 * ((t * a + b) ^ (0 + k + 2))⁻¹ := by
      intro t ht
      have := hs t (le_of_lt ht)
      positivity
    have hl : Tendsto (fun t : ℝ => -(((k + 1 : ℕ) : ℝ) * a)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹)
        atTop (𝓝 0) := by
      have := (beta_tendsto 0 k ha hb).const_mul (-(((k + 1 : ℕ) : ℝ) * a)⁻¹)
      simpa using this
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    simp only [zero_add, Nat.factorial_succ, Nat.factorial_zero, zero_mul]
    push_cast
    field_simp
    ring
  | succ j ih =>
    obtain ⟨hi, hv⟩ := ih
    have e : j + 1 + k + 2 = j + k + 2 + 1 := by omega
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
        (fun t : ℝ => t ^ (j + 1) * ((t * a + b) ^ (j + k + 2))⁻¹)
        ((j + 1 : ℝ) * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) -
          ((j + k + 2 : ℕ) : ℝ) * a * (t ^ (j + 1) * ((t * a + b) ^ (j + 1 + k + 2))⁻¹)) t := by
      intro t ht
      refine ((hasDerivAt_pow (j + 1) t).fun_mul
        (beta_deriv (j + k + 2) (hs t ht).ne')).congr_deriv ?_
      rw [e, Nat.add_sub_cancel, Nat.cast_succ]
      ring
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (j + 1) * ((t * a + b) ^ (j + 1 + k + 2))⁻¹)
        (Ioi 0) := by
      refine Integrable.mono' (hi.const_mul a⁻¹) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
        intro t ht
        exact pow_ne_zero _ (hs t (le_of_lt ht)).ne'
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 < t := ht
        have h1 := hs t ht0.le
        rw [Real.norm_of_nonneg (by positivity), e]
        have h2 : t * (t * a + b)⁻¹ ≤ a⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ ha]
          linarith
        calc t ^ (j + 1) * ((t * a + b) ^ (j + k + 2 + 1))⁻¹
            = (t * (t * a + b)⁻¹) * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) := by
              rw [pow_succ (t * a + b), mul_inv, pow_succ t]
              ring
          _ ≤ a⁻¹ * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
    have hl := beta_tendsto (j + 1) k ha hb
    have e2 : j + 1 + k + 1 = j + k + 2 := by omega
    rw [e2] at hl
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd
      ((hi.const_mul _).sub (hi1.const_mul _)) hl
    rw [integral_sub (hi.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul, hv, zero_pow (Nat.succ_ne_zero j), zero_mul, sub_zero] at hI
    refine ⟨hi1, ?_⟩
    have hN : ((j + k + 2 : ℕ) : ℝ) * a ≠ 0 := by positivity
    have h3 := (eq_of_sub_eq_zero hI).symm
    rw [mul_comm, ← eq_div_iff hN] at h3
    rw [h3, e2, Nat.factorial_succ (j + k + 1), Nat.factorial_succ j]
    have h4 : ((j + k + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    push_cast at hN
    field_simp
    ring

/-- The fundamental theorem of calculus on `(0, W)`. -/
theorem ioo_ftc {G g : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hG : Continuous G)
    (hd : ∀ x ∈ Ioo 0 W, HasDerivAt G (g x) x) (hi : IntegrableOn g (Ioo 0 W)) :
    ∫ x in Ioo 0 W, g x = G W - G 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hW]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW hG.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hW).2 hi)

theorem ioo_cont {g : ℝ → ℝ} (W : ℝ) (hg : Continuous g) : IntegrableOn g (Ioo 0 W) :=
  (hg.integrableOn_Icc (a := 0) (b := W)).mono_set Ioo_subset_Icc_self

theorem ioo_pow (s : ℕ) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s = W ^ (s + 1) / (s + 1) := by
  have h := ioo_ftc (G := fun v => v ^ (s + 1) / (s + 1)) (g := fun v => v ^ s) hW.le
    (by fun_prop) (fun x _ => ?_) (ioo_cont W (by fun_prop))
  · rw [h]
    simp
  · refine ((hasDerivAt_pow (s + 1) x).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp

theorem ioo_rpow_int (s : ℕ) {c : ℝ} (hc : 0 < c) (W : ℝ) :
    IntegrableOn (fun v : ℝ => v ^ s * v ^ c) (Ioo 0 W) :=
  ioo_cont W ((continuous_pow s).mul (Real.continuous_rpow_const hc.le))

theorem ioo_rpow (s : ℕ) {c : ℝ} (hc : 0 < c) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s * v ^ c = W ^ (s + 1) * W ^ c / (s + 1 + c) := by
  have h := ioo_ftc (G := fun v => v ^ (s + 1) * v ^ c / (s + 1 + c))
    (g := fun v => v ^ s * v ^ c) hW.le
    (((continuous_pow _).mul (Real.continuous_rpow_const hc.le)).div_const _) (fun x hx => ?_)
    (ioo_rpow_int s hc W)
  · rw [h]
    simp
  · have hx0 : 0 < x := hx.1
    refine (((hasDerivAt_pow (s + 1) x).fun_mul
      (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx0.ne'))).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel, Real.rpow_sub_one hx0.ne']
    have : (s : ℝ) + 1 + c ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem ioo_log_int (s : ℕ) {W : ℝ} (hW : 0 < W) :
    IntegrableOn (fun v : ℝ => v ^ s * Real.log v) (Ioo 0 W) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hW.le).1
    (intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow s).continuousOn)

theorem ioo_log (s : ℕ) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s * Real.log v =
      W ^ (s + 1) * Real.log W / (s + 1) - W ^ (s + 1) / (s + 1) ^ 2 := by
  have h := ioo_ftc
    (G := fun v => v ^ s * (v * Real.log v) / (s + 1) - v ^ (s + 1) / ((s : ℝ) + 1) ^ 2)
    (g := fun v => v ^ s * Real.log v) hW.le
    ((((continuous_pow _).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_pow _).div_const _)) (fun x hx => ?_) (ioo_log_int s hW)
  · rw [h]
    simp only [zero_mul, mul_zero, zero_div, zero_pow (Nat.succ_ne_zero s), sub_zero]
    ring
  · have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun v : ℝ => v ^ (s + 1) * Real.log v / (s + 1) -
        v ^ (s + 1) / ((s : ℝ) + 1) ^ 2) (x ^ s * Real.log x) x := by
      refine ((((hasDerivAt_pow (s + 1) x).fun_mul (Real.hasDerivAt_log hx0.ne')).div_const
        _).fun_sub ((hasDerivAt_pow (s + 1) x).div_const _)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [pow_succ]
    ring

end M14

end

noncomputable section -- Beta

/-! # One-dimensional integrals -/

open MeasureTheory Set
open scoped Nat

namespace M14

theorem integrable_beta {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (j - 1) * ((t * a + b) ^ (j + k))⁻¹) (Ioi 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : j + 1 + (k + 1) = j + k + 2 := by omega
  rw [e, Nat.add_sub_cancel]
  exact (beta_aux ha hb j k).1

theorem integral_beta {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) * ((t * a + b) ^ (j + k))⁻¹ =
      ((j - 1)! * (k - 1)! / (j + k - 1)! : ℝ) * (a ^ j * b ^ k)⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : j + 1 + (k + 1) = j + k + 2 := by omega
  have e1 : j + k + 2 - 1 = j + k + 1 := by omega
  rw [e, e1, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact (beta_aux ha hb j k).2

/-- The integrand of `integral_beta_lap` is a sum of two Beta integrands. -/
theorem beta_lap_split (j k : ℕ) (a b : ℝ) :
    (fun t : ℝ => t ^ (j + 1 - 1) * ((t ^ 2 + 1) * ((((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) *
      (((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) * ((t * a + b) ^ (j + 1 + (k + 1) + 2))⁻¹))) =
    fun t : ℝ => ((j : ℝ) + k + 2) * (j + k + 3) *
        (t ^ (j + 2) * ((t * a + b) ^ (j + 2 + k + 2))⁻¹) +
      ((j : ℝ) + k + 2) * (j + k + 3) * (t ^ j * ((t * a + b) ^ (j + (k + 2) + 2))⁻¹) := by
  funext t
  have e1 : j + 1 + (k + 1) + 2 = j + k + 4 := by omega
  have e2 : j + 2 + k + 2 = j + k + 4 := by omega
  have e3 : j + (k + 2) + 2 = j + k + 4 := by omega
  rw [e1, e2, e3, Nat.add_sub_cancel]
  generalize ((t * a + b) ^ (j + k + 4))⁻¹ = s
  push_cast
  ring

theorem integrable_beta_lap {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IntegrableOn (fun t : ℝ => t ^ (j - 1) *
      ((t ^ 2 + 1) * ((j + k) * (j + k + 1) * ((t * a + b) ^ (j + k + 2))⁻¹))) (Ioi 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [beta_lap_split]
  exact ((beta_aux ha hb (j + 2) k).1.const_mul _).add ((beta_aux ha hb j (k + 2)).1.const_mul _)

theorem integral_beta_lap {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) *
      ((t ^ 2 + 1) * ((j + k) * (j + k + 1) * ((t * a + b) ^ (j + k + 2))⁻¹)) =
      ((j - 1)! * (k - 1)! / (j + k - 1)! : ℝ) *
        ((a ^ j * b ^ k)⁻¹ * (j * (j + 1) / a ^ 2 + k * (k + 1) / b ^ 2)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [beta_lap_split, integral_add ((beta_aux ha hb (j + 2) k).1.const_mul _)
    ((beta_aux ha hb j (k + 2)).1.const_mul _), integral_const_mul, integral_const_mul,
    (beta_aux ha hb (j + 2) k).2, (beta_aux ha hb j (k + 2)).2]
  have e1 : j + 1 + (k + 1) - 1 = j + k + 1 := by omega
  have e2 : j + 2 + k + 1 = j + k + 1 + 1 + 1 := by omega
  have e3 : j + (k + 2) + 1 = j + k + 1 + 1 + 1 := by omega
  rw [e1, e2, e3, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.factorial_succ (j + k + 1 + 1),
    Nat.factorial_succ (j + k + 1), Nat.factorial_succ (j + 1), Nat.factorial_succ j,
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have h4 : ((j + k + 1)! : ℝ) ≠ 0 := by positivity
  push_cast
  generalize ((j + k + 1)! : ℝ) = F at h4
  have h5 : (j : ℝ) + k + 1 + 1 ≠ 0 := by positivity
  have h6 : (j : ℝ) + k + 1 + 1 + 1 ≠ 0 := by positivity
  have h7 : (j : ℝ) + k + 2 = j + k + 1 + 1 := by ring
  have h8 : (j : ℝ) + k + 3 = j + k + 1 + 1 + 1 := by ring
  rw [h7, h8]
  field_simp
  ring

/-- The cut `r = v ^ (-1/m)`. -/
def cut (m : ℕ) (v : ℝ) : ℝ := v ^ (-(1 / (m : ℝ)))

theorem base_pow {n m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) :
    (a ^ ((n : ℝ) / m) * b) ^ m = a ^ n * b ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← Real.rpow_natCast (a ^ ((n : ℝ) / m)), ← Real.rpow_mul ha.le,
    div_mul_cancel₀ _ hm0, Real.rpow_natCast]

theorem div_cut (m : ℕ) {v : ℝ} (hv : 0 < v) (Y : ℝ) : Y / cut m v = Y * v ^ (1 / (m : ℝ)) := by
  rw [cut, Real.rpow_neg hv.le, div_inv_eq_mul]

theorem cut_pos (m : ℕ) {v : ℝ} (hv : 0 < v) : 0 < cut m v := Real.rpow_pos_of_pos hv _

theorem scaled_pow {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    (a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ))) ^ m = a ^ n * b ^ m * v := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [mul_pow, base_pow hm ha, ← Real.rpow_natCast (v ^ (1 / (m : ℝ))), ← Real.rpow_mul hv.le,
    div_mul_cancel₀ _ hm0, Real.rpow_one]

/-- The point is below the cut exactly for `v < 1 / (a ^ n * b ^ m)`. -/
theorem lt_cut_iff {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    a ^ ((n : ℝ) / m) * b < cut m v ↔ v < (a ^ n * b ^ m)⁻¹ := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h2 : 0 < v ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hv _
  have h3 : 0 < a ^ n * b ^ m := by positivity
  rw [← div_lt_one (cut_pos m hv), div_cut m hv,
    ← pow_lt_one_iff_of_nonneg (by positivity) (by omega : m ≠ 0), scaled_pow hm ha hv,
    lt_inv_comm₀ hv h3, ← one_div, lt_div_iff₀ hv]

theorem scaled_one {n m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ ((n : ℝ) / m) * b * ((a ^ n * b ^ m)⁻¹) ^ (1 / (m : ℝ)) = 1 := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < a ^ n * b ^ m := by positivity
  have h2 : 0 < ((a ^ n * b ^ m)⁻¹) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos (inv_pos.2 h3) _
  rw [← pow_eq_one_iff_of_nonneg (by positivity) (by omega : m ≠ 0),
    scaled_pow hm ha (inv_pos.2 h3), mul_inv_cancel₀ h3.ne']

theorem gLow_eq {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (h : v < (a ^ n * b ^ m)⁻¹) :
    gLow (n / m) (cut m v) (a, b) = a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ)) - 1 -
      (Real.log (a ^ ((n : ℝ) / m) * b) + 1 / (m : ℝ) * Real.log v) := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h2 : 0 < v ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hv _
  simp only [gLow]
  rw [if_pos ((lt_cut_iff hm ha hb hv).2 h), div_cut m hv, psi,
    Real.log_mul (by positivity) h2.ne', Real.log_rpow hv]

theorem lLow_eq {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (h : v < (a ^ n * b ^ m)⁻¹) :
    lLow (n / m) (cut m v) (a, b) = (n : ℝ) / m * (n / m - 1) / a ^ 2 *
      (a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ))) + ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) := by
  simp only [lLow, lap]
  rw [if_pos ((lt_cut_iff hm ha hb hv).2 h), div_cut m hv, Real.rpow_sub ha, Real.rpow_two]
  ring

/-- The integral of a combination of three functions. -/
theorem int_three {f g h : ℝ → ℝ} {S : Set ℝ} (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hh : IntegrableOn h S) (x y z : ℝ) : ∫ v in S, (x * f v - y * g v - z * h v) =
      x * (∫ v in S, f v) - y * (∫ v in S, g v) - z * ∫ v in S, h v := by
  have h1 : IntegrableOn (fun v => x * f v - y * g v) S := (hf.const_mul x).sub (hg.const_mul y)
  rw [integral_sub h1 (hh.const_mul z), integral_sub (hf.const_mul x) (hg.const_mul y),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- `v ^ s` times the piece below the cut, split into elementary terms. -/
theorem low_split {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    EqOn (fun v => v ^ s * gLow (n / m) (cut m v) (a, b))
      (fun v => a ^ ((n : ℝ) / m) * b * (v ^ s * v ^ (1 / (m : ℝ))) -
        (1 + Real.log (a ^ ((n : ℝ) / m) * b)) * v ^ s - 1 / (m : ℝ) * (v ^ s * Real.log v))
      (Ioo 0 (a ^ n * b ^ m)⁻¹) := by
  intro v hv
  simp only
  rw [gLow_eq hm ha hb hv.1 hv.2]
  ring

theorem low_zero {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ v ∈ Ioo 0 V \ Ioo 0 (a ^ n * b ^ m)⁻¹,
      v ^ s * gLow (n / m) (cut m v) (a, b) = 0 := by
  intro v hv
  have h : ¬ a ^ ((n : ℝ) / m) * b < cut m v := fun h =>
    hv.2 ⟨hv.1.1, (lt_cut_iff hm ha hb hv.1.1).1 h⟩
  simp only [gLow]
  rw [if_neg h, mul_zero]

theorem lLow_zero {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ v ∈ Ioo 0 V \ Ioo 0 (a ^ n * b ^ m)⁻¹,
      v ^ s * lLow (n / m) (cut m v) (a, b) = 0 := by
  intro v hv
  have h : ¬ a ^ ((n : ℝ) / m) * b < cut m v := fun h =>
    hv.2 ⟨hv.1.1, (lt_cut_iff hm ha hb hv.1.1).1 h⟩
  simp only [lLow]
  rw [if_neg h, mul_zero]

theorem integrable_low {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IntegrableOn (fun v => v ^ (k - 1) * gLow (n / m) (cut m v) (a, b)) (Ioo 0 V) := by
  have _ := hn
  have _ := hk
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Ioo 0 (a ^ n * b ^ m)⁻¹) ?_
    measurableSet_Ioo (low_zero hm (k - 1) ha hb)
  refine IntegrableOn.congr_fun ?_ (low_split hm (k - 1) ha hb).symm measurableSet_Ioo
  exact (((ioo_rpow_int (k - 1) hc _).const_mul _).sub
    ((ioo_cont _ (continuous_pow (k - 1))).const_mul _)).sub
    ((ioo_log_int (k - 1) hW).const_mul _)

theorem integral_low {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hV : (a ^ n * b ^ m)⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * gLow (n / m) (cut m v) (a, b) =
      (a ^ (n * k) * b ^ (m * k))⁻¹ / (m * k ^ 2 * (m * k + 1)) := by
  have _ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  have hone := scaled_one (n := n) hm ha hb
  have hlog : Real.log (a ^ ((n : ℝ) / m) * b) =
      -(1 / (m : ℝ) * Real.log (a ^ n * b ^ m)⁻¹) := by
    have h := congrArg Real.log hone
    rw [Real.log_mul hY.ne' (Real.rpow_pos_of_pos hW _).ne', Real.log_rpow hW, Real.log_one] at h
    linarith
  have hX : (a ^ (n * (k + 1)) * b ^ (m * (k + 1)))⁻¹ = ((a ^ n * b ^ m)⁻¹) ^ (k + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow, inv_pow]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hV) (low_zero hm k ha hb),
    setIntegral_congr_fun measurableSet_Ioo (low_split hm k ha hb),
    int_three (ioo_rpow_int k hc _) (ioo_cont _ (continuous_pow k)) (ioo_log_int k hW),
    ioo_pow k hW, ioo_rpow k hc hW, ioo_log k hW, hlog, hX]
  generalize a ^ ((n : ℝ) / m) * b = Y at hone
  generalize (a ^ n * b ^ m)⁻¹ = W at hone
  have h1 : Y * (W ^ (k + 1) * W ^ (1 / (m : ℝ)) / (k + 1 + 1 / m)) =
      W ^ (k + 1) / (k + 1 + 1 / m) := by
    rw [mul_div_assoc', mul_left_comm, hone, mul_one]
  rw [h1]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 1 / m = (m * (k + 1) + 1) / m := by field_simp
  rw [h3]
  push_cast
  field_simp
  ring

theorem integral_low_lap {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : (a ^ n * b ^ m)⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * lLow (n / m) (cut m v) (a, b) =
      (a ^ (n * k) * b ^ (m * k))⁻¹ *
        ((n * k) * (n * k + 1) / a ^ 2 + (m * k) * (m * k + 1) / b ^ 2)
        / (m * k ^ 2 * (m * k + 1)) := by
  have _ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  have hone := scaled_one (n := n) hm ha hb
  have hX : (a ^ (n * (k + 1)) * b ^ (m * (k + 1)))⁻¹ = ((a ^ n * b ^ m)⁻¹) ^ (k + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow, inv_pow]
  have hsplit : EqOn (fun v => v ^ k * lLow (n / m) (cut m v) (a, b))
      (fun v => (n : ℝ) / m * (n / m - 1) / a ^ 2 * (a ^ ((n : ℝ) / m) * b) *
        (v ^ k * v ^ (1 / (m : ℝ))) + ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) * v ^ k)
      (Ioo 0 (a ^ n * b ^ m)⁻¹) := by
    intro v hv
    simp only
    rw [lLow_eq hm ha hb hv.1 hv.2]
    ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hV) (lLow_zero hm k ha hb),
    setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add
    ((ioo_rpow_int k hc _).const_mul _) ((ioo_cont _ (continuous_pow k)).const_mul _),
    integral_const_mul, integral_const_mul, ioo_pow k hW, ioo_rpow k hc hW, hX]
  generalize a ^ ((n : ℝ) / m) * b = Y at hone
  generalize (a ^ n * b ^ m)⁻¹ = W at hone
  have h1 : Y * (W ^ (k + 1) * W ^ (1 / (m : ℝ)) / (k + 1 + 1 / m)) =
      W ^ (k + 1) / (k + 1 + 1 / m) := by
    rw [mul_div_assoc', mul_left_comm, hone, mul_one]
  rw [mul_assoc _ Y, h1]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 1 / m = (m * (k + 1) + 1) / m := by field_simp
  rw [h3]
  push_cast
  field_simp
  ring

/-- Cut an integral over `(0, R)` down to `(0, Y)` when the integrand vanishes above `Y`. -/
theorem ioo_shrink {f : ℝ → ℝ} {Y R : ℝ} (h : Y ≤ R) (h0 : ∀ r, Y < r → f r = 0) :
    ∫ r in Ioo 0 R, f r = ∫ r in Ioo 0 Y, f r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right h) fun r hr => h0 r ?_
  by_contra hc
  exact hr.2 ⟨hr.1.1, not_lt.1 hc⟩

theorem integral_up {n m : ℕ} (hm : 2 ≤ m) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    ∫ r in Ioo 0 R, r ^ (m - 1) * gUp (n / m) r (a, b) =
      a ^ n * b ^ m / (m ^ 2 * (m - 1)) := by
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  rw [← base_pow (n := n) (by omega : 1 ≤ m) ha, ioo_shrink hR fun r hr => by
    simp only [gUp]
    rw [if_pos hr, mul_zero]]
  have hsplit : EqOn (fun r => r ^ (m - 1) * gUp (n / m) r (a, b))
      (fun r => a ^ ((n : ℝ) / m) * b * r ^ (m - 2) -
        (1 + Real.log (a ^ ((n : ℝ) / m) * b)) * r ^ (m - 1) - (-1) * (r ^ (m - 1) * Real.log r))
      (Ioo 0 (a ^ ((n : ℝ) / m) * b)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    simp only [gUp]
    rw [if_neg (not_lt.2 hr.2.le), psi, Real.log_div hY.ne' hr0.ne']
    have e : m - 1 = m - 2 + 1 := by omega
    rw [e, pow_succ]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit]
  generalize a ^ ((n : ℝ) / m) * b = Y at hY
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have e : q + 2 - 1 = q + 1 := by omega
  rw [e, Nat.add_sub_cancel, int_three (ioo_cont _ (continuous_pow q))
    (ioo_cont _ (continuous_pow (q + 1))) (ioo_log_int (q + 1) hY),
    ioo_pow q hY, ioo_pow (q + 1) hY, ioo_log (q + 1) hY]
  push_cast
  have h1 : (q : ℝ) + 2 - 1 = q + 1 := by ring
  have h2 : (q : ℝ) + 1 + 1 = q + 2 := by ring
  rw [h1, h2]
  field_simp
  ring

theorem integral_up_lap {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    ∫ r in Ioo 0 R, r ^ (m - 1) * lUp (n / m) r (a, b) =
      (n * (n - 1) * a ^ (n - 2) * b ^ m + m * (m - 1) * a ^ n * b ^ (m - 2)) /
        (m ^ 2 * (m - 1)) := by
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  have hbase := base_pow (n := n) (b := b) (by omega : 1 ≤ m) ha
  rw [ioo_shrink hR fun r hr => by
    simp only [lUp]
    rw [if_pos hr, mul_zero]]
  have hsplit : EqOn (fun r => r ^ (m - 1) * lUp (n / m) r (a, b))
      (fun r => (n : ℝ) / m * (n / m - 1) / a ^ 2 * (a ^ ((n : ℝ) / m) * b) * r ^ (m - 2) +
        ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) * r ^ (m - 1))
      (Ioo 0 (a ^ ((n : ℝ) / m) * b)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    simp only [lUp, lap]
    rw [if_neg (not_lt.2 hr.2.le), Real.rpow_sub ha, Real.rpow_two]
    have e : m - 1 = m - 2 + 1 := by omega
    rw [e, pow_succ]
    generalize a ^ ((n : ℝ) / m) = P
    generalize (n : ℝ) / m = p
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit]
  generalize a ^ ((n : ℝ) / m) * b = Y at hY hbase
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : q + 2 - 1 = q + 1 := by omega
  rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel, integral_add
    ((ioo_cont _ (continuous_pow q)).const_mul _)
    ((ioo_cont _ (continuous_pow (q + 1))).const_mul _), integral_const_mul,
    integral_const_mul, ioo_pow q hY, ioo_pow (q + 1) hY]
  have h3 : ∀ c : ℝ, c * Y * (Y ^ (q + 1) / ((q : ℝ) + 1)) = c * Y ^ (q + 2) / (q + 1) := by
    intro c
    ring
  have h4 : Y ^ (q + 1 + 1) = Y ^ (q + 2) := rfl
  rw [h3, h4, hbase]
  push_cast
  have h1 : (q : ℝ) + 2 - 1 = q + 1 := by ring
  have h2 : (q : ℝ) + 1 + 1 = q + 2 := by ring
  rw [h1, h2, pow_add a, pow_add b]
  field_simp
  ring

end M14

end

noncomputable section -- MomentsA

/-! # The moments of the lower piece: bounds and the integral over the cut -/

open Matrix MeasureTheory Set Filter Topology

namespace M14

variable {d : ℕ}

theorem cut_anti (m : ℕ) {v w : ℝ} (hv : 0 < v) (h : v ≤ w) : cut m w ≤ cut m v := by
  unfold cut
  apply Real.rpow_le_rpow_of_nonpos hv h
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  linarith

theorem continuousAt_cut (m : ℕ) {v : ℝ} (hv : 0 < v) : ContinuousAt (cut m) v :=
  Real.continuousAt_rpow_const _ _ (Or.inl hv.ne')

theorem measurable_lLow (p : ℝ) (m : ℕ) :
    Measurable fun z : ℝ × (ℝ × ℝ) => lLow p (cut m z.1) z.2 := by
  unfold lLow lap cut
  refine Measurable.ite (measurableSet_lt ?_ ?_) ?_ ?_ <;> fun_prop

/-- The Laplacian of the lower piece is bounded on the box, uniformly in the cut. -/
theorem lLow_bound {p lo r : ℝ} (hp : 0 ≤ p) (hlo : 0 < lo) (hr : 0 < r) {x : ℝ × ℝ}
    (h1 : lo ≤ x.1) (h2 : lo ≤ x.2) : ‖lLow p r x‖ ≤ (|p * (p - 1)| + p + 1) / lo ^ 2 := by
  have h1' : 0 < x.1 := hlo.trans_le h1
  have h2' : 0 < x.2 := hlo.trans_le h2
  have hC : 0 ≤ (|p * (p - 1)| + p + 1) / lo ^ 2 := by positivity
  unfold lLow
  split_ifs with h
  · have hw0 : 0 ≤ x.1 ^ p * x.2 / r := by positivity
    have hw1 : x.1 ^ p * x.2 / r ≤ 1 := (div_le_one hr).2 h.le
    have e : p * (p - 1) * x.1 ^ (p - 2) * x.2 / r =
        p * (p - 1) * ((x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2)) := by
      have : x.1 ^ (p - 2) = x.1 ^ p / x.1 ^ 2 := by
        rw [Real.rpow_sub h1', Real.rpow_two]
      rw [this]
      ring
    have i1 : 1 / x.1 ^ 2 ≤ 1 / lo ^ 2 := by gcongr
    have i2 : 1 / x.2 ^ 2 ≤ 1 / lo ^ 2 := by gcongr
    have i3 : |p * (p - 1) * ((x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2))| ≤
        |p * (p - 1)| * (1 * (1 / lo ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2) by positivity)]
      gcongr
    have i4 : |p / x.1 ^ 2| ≤ p * (1 / lo ^ 2) := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
      gcongr
    have i5 : |1 / x.2 ^ 2| ≤ 1 / lo ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact i2
    unfold lap
    rw [e, Real.norm_eq_abs]
    calc _ ≤ |p * (p - 1)| * (1 * (1 / lo ^ 2)) + p * (1 / lo ^ 2) + 1 / lo ^ 2 :=
          (abs_add_three _ _ _).trans (by gcongr)
      _ = _ := by ring
  · simpa using hC

/-- The Laplacian part is integrable in the cut and the point together. -/
theorem Planar.integrable_lLow_prod {A B : Mat (Fin d)} (P : Planar A B) {p : ℝ} (hp : 0 ≤ p)
    (m k : ℕ) (V : ℝ) :
    Integrable (Function.uncurry fun (v : ℝ) (x : ℝ × ℝ) => v ^ (k - 1) * lLow p (cut m v) x)
      ((volume.restrict (Ioo 0 V)).prod P.mu) := by
  have := P.fin
  have hm : Measurable
      (Function.uncurry fun (v : ℝ) (x : ℝ × ℝ) => v ^ (k - 1) * lLow p (cut m v) x) :=
    (measurable_fst.pow_const _).mul (measurable_lLow p m)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (V ^ (k - 1) * ((|p * (p - 1)| + p + 1) / P.lo ^ 2)) ?_
  have a1 : ∀ᵐ z ∂((volume.restrict (Ioo 0 V)).prod P.mu), z.1 ∈ Ioo 0 V :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have a2 : ∀ᵐ z ∂((volume.restrict (Ioo 0 V)).prod P.mu),
      z.2 ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi := Measure.quasiMeasurePreserving_snd.ae P.supp
  filter_upwards [a1, a2] with z h1 h2
  have h3 := lLow_bound hp P.lo_pos (cut_pos m h1.1) h2.1.1 h2.2.1
  have h4 : ‖z.1 ^ (k - 1)‖ ≤ V ^ (k - 1) := by
    rw [Real.norm_of_nonneg (pow_nonneg h1.1.le _)]
    exact pow_le_pow_left₀ h1.1.le h1.2.le _
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul h4 h3 (norm_nonneg _) ((norm_nonneg _).trans h4)

theorem right_cont_gLow (p : ℝ) (m : ℕ) {v : ℝ} (hv : 0 < v) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : ContinuousWithinAt (fun w => gLow p (cut m w) x) (Ici v) v := by
  have hc := continuousAt_cut m hv
  have hr := cut_pos m hv
  by_cases h : x.1 ^ p * x.2 < cut m v
  · have hx : 0 < x.1 ^ p * x.2 := mul_pos (Real.rpow_pos_of_pos h1 _) h2
    have hq : ContinuousAt (fun w => x.1 ^ p * x.2 / cut m w) v :=
      continuousAt_const.div hc hr.ne'
    have : ContinuousAt (fun w => psi (x.1 ^ p * x.2 / cut m w)) v := by
      unfold psi
      exact (hq.sub continuousAt_const).sub (hq.log (div_pos hx hr).ne')
    refine ContinuousAt.continuousWithinAt (this.congr ?_)
    filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
    simp [gLow, hw]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun w hw => ?_) ?_
    · have := (cut_anti m hv hw).trans (not_lt.1 h)
      simp [gLow, not_lt.2 this]
    · simp [gLow, h]

theorem right_cont_lLow (p : ℝ) (m : ℕ) {v : ℝ} (hv : 0 < v) (x : ℝ × ℝ) :
    ContinuousWithinAt (fun w => lLow p (cut m w) x) (Ici v) v := by
  have hc := continuousAt_cut m hv
  have hr := cut_pos m hv
  by_cases h : x.1 ^ p * x.2 < cut m v
  · have : ContinuousAt (fun w => lap p (cut m w) x) v := by
      unfold lap
      exact ((continuousAt_const.div hc hr.ne').add continuousAt_const).add continuousAt_const
    refine ContinuousAt.continuousWithinAt (this.congr ?_)
    filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
    simp [lLow, hw]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun w hw => ?_) ?_
    · have := (cut_anti m hv hw).trans (not_lt.1 h)
      simp [lLow, not_lt.2 this]
    · simp [lLow, h]

end M14

end

noncomputable section -- MomentsB

/-! # The pencil moment through the planar measure -/

open Matrix MeasureTheory Set
open scoped Nat

namespace M14

variable {d : ℕ}

theorem hasDerivAt_inv_pow (N : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => (v ^ N)⁻¹) (-(N : ℝ) * (v ^ (N + 1))⁻¹) v := by
  have h := (hasDerivAt_pow N v).inv (pow_pos hv N).ne'
  refine h.congr_deriv ?_
  cases N with
  | zero => simp
  | succ N =>
    have : v ≠ 0 := hv.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- The integrand of the Laplacian part. -/
def lapKer (j l : ℕ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  t ^ (j - 1) * ((t ^ 2 + 1) * ((j + l) * (j + l + 1) * ((t * x.1 + x.2) ^ (j + l + 2))⁻¹))

theorem Planar.integrable_lapKer {A B : Mat (Fin d)} (P : Planar A B) {j l : ℕ} (hj : 1 ≤ j)
    (hl : 1 ≤ l) :
    Integrable (Function.uncurry (lapKer j l)) (P.mu.prod (volume.restrict (Ioi 0))) := by
  have := P.fin
  have hm : Measurable (Function.uncurry (lapKer j l)) := by
    unfold lapKer Function.uncurry
    fun_prop
  have hg := (integrable_beta_lap hj hl P.lo_pos P.lo_pos).comp_snd P.mu
  refine hg.mono' hm.aestronglyMeasurable ?_
  have a1 : ∀ᵐ z ∂(P.mu.prod (volume.restrict (Ioi (0 : ℝ)))), z.2 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have a2 : ∀ᵐ z ∂(P.mu.prod (volume.restrict (Ioi (0 : ℝ)))),
      z.1 ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi := Measure.quasiMeasurePreserving_fst.ae P.supp
  filter_upwards [a1, a2] with z h1 h2
  have ht : 0 < z.2 := h1
  have hlo := P.lo_pos
  have h3 : P.lo ≤ z.1.1 := h2.1.1
  have h4 : P.lo ≤ z.1.2 := h2.2.1
  have h5 : 0 < z.1.1 := hlo.trans_le h3
  have h6 : 0 < z.1.2 := hlo.trans_le h4
  have h7 : 0 < z.2 * P.lo + P.lo := by positivity
  unfold lapKer Function.uncurry
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only
  gcongr

/-- The pencil moment is the planar functional of `(a ^ j * b ^ l)⁻¹`, up to a constant. -/
theorem Planar.pencil_moment {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ (j + l))⁻¹ =
    ((j - 1)! * (l - 1)! / (j + l - 1)! : ℝ) *
      (∑ i, ((P.pt i).1 ^ j * (P.pt i).2 ^ l)⁻¹ +
        ∫ x, (x.1 ^ j * x.2 ^ l)⁻¹ * (j * (j + 1) / x.1 ^ 2 + l * (l + 1) / x.2 ^ 2) ∂P.mu) := by
  have := P.fin
  have hK := P.integrable_lapKer hj hl
  have hK' : Integrable (fun t => ∫ x, lapKer j l x t ∂P.mu) (volume.restrict (Ioi 0)) :=
    hK.integral_prod_right
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have e1 : ∀ t ∈ Ioi (0 : ℝ), t ^ (j - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ (j + l))⁻¹ =
      ∑ i, t ^ (j - 1) * ((t * (P.pt i).1 + (P.pt i).2) ^ (j + l))⁻¹ +
        ∫ x, lapKer j l x t ∂P.mu := by
    intro t ht
    have ht' : 0 < t := ht
    have hw := P.wave t 1 ht'.le zero_le_one (by linarith) (fun v => (v ^ (j + l))⁻¹)
      (fun v => -((j + l : ℕ) : ℝ) * (v ^ (j + l + 1))⁻¹)
      (fun v => ((j : ℝ) + l) * (j + l + 1) * (v ^ (j + l + 2))⁻¹)
      (fun v hv => hasDerivAt_inv_pow _ hv)
      (fun v hv => ((hasDerivAt_inv_pow (j + l + 1) hv).const_mul _).congr_deriv (by
        push_cast; ring))
      (continuousOn_const.mul ((continuousOn_pow _).inv₀ fun v hv => (pow_pos hv _).ne'))
      (pencil_herm hA hB t 1)
    rw [← hw, mul_add, Finset.mul_sum, ← integral_const_mul]
    simp only [one_mul, one_pow, lapKer]
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_add
    (integrable_finsetSum _ fun i _ => integrable_beta hj hl (p1 i) (p2 i))
    hK',
    integral_finsetSum _ fun i _ => integrable_beta hj hl (p1 i) (p2 i), mul_add,
    Finset.mul_sum, ← integral_const_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => integral_beta hj hl (p1 i) (p2 i)
  · rw [← integral_integral_swap hK]
    refine integral_congr_ae ?_
    filter_upwards [P.supp] with x hx
    exact integral_beta_lap hj hl (P.lo_pos.trans_le hx.1.1) (P.lo_pos.trans_le hx.2.1)

/-- The constant of `moment_F`. -/
theorem moment_const {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (n / ((n + m) * k) : ℝ) * ((((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) *
      ((n * k - 1)! * (m * k - 1)! / (n * k + m * k - 1)! : ℝ) =
      1 / (m * k ^ 2 * (m * k + 1)) := by
  have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  have c1 := Nat.add_choose_mul_factorial_mul_factorial (n * k) (m * k)
  rw [← Nat.mul_factorial_pred (n := n * k) (by omega),
    ← Nat.mul_factorial_pred (n := m * k) (by omega),
    ← Nat.mul_factorial_pred (n := n * k + m * k) (by omega)] at c1
  have c2 := congrArg (Nat.cast : ℕ → ℝ) c1
  push_cast at c2
  rw [add_mul n m k, Nat.choose_symm_add]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have f0 : (0 : ℝ) < (n * k + m * k - 1)! := by exact_mod_cast Nat.factorial_pos _
  have s0 : (0 : ℝ) < n + m := by positivity
  field_simp
  field_simp at c2
  nlinarith [c2]

end M14

end

noncomputable section -- Moments

/-! # The moments of the lower piece -/

open Matrix MeasureTheory Set Filter Topology
open scoped Nat

namespace M14

variable {d : ℕ}

/-- The lower piece at the cut `v ^ (-1/m)`. -/
def Planar.F {A B : Mat (Fin d)} (P : Planar A B) (n m : ℕ) (v : ℝ) : ℝ :=
  P.T (gLow (n / m) (cut m v)) (lLow (n / m) (cut m v))

theorem Planar.integrable_F {A B : Mat (Fin d)} (P : Planar A B) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (V : ℝ) : IntegrableOn (P.F n m) (Ioo 0 V) := by
  have := P.fin
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have h1 : ∀ i, IntegrableOn (fun v => gLow (n / m) (cut m v) (P.pt i)) (Ioo 0 V) := fun i => by
    simpa using integrable_low (k := 1) (V := V) hn hm le_rfl (p1 i) (p2 i)
  have h2 := (P.integrable_lLow_prod (p := n / m) (by positivity) m 1 V).integral_prod_left
  simp only [Function.uncurry, Nat.sub_self, pow_zero, one_mul] at h2
  exact (integrable_finsetSum _ fun i _ => h1 i).add h2

theorem Planar.right_cont_F {A B : Mat (Fin d)} (P : Planar A B) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : ℝ} (hv : 0 < v) : ContinuousWithinAt (P.F n m) (Ici v) v := by
  have := P.fin
  have _ := hn
  have _ := hm
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have hp : (0 : ℝ) ≤ n / m := by positivity
  refine ContinuousWithinAt.add ?_ ?_
  · exact tendsto_finsetSum _ fun i _ => right_cont_gLow _ m hv (p1 i) (p2 i)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (|(n / m : ℝ) * (n / m - 1)| + n / m + 1) / P.lo ^ 2) ?_ ?_
      (integrable_const _) (ae_of_all _ fun x => right_cont_lLow _ m hv x)
    · exact Eventually.of_forall fun w =>
        ((measurable_lLow _ m).comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [P.supp] with x hx
      exact lLow_bound hp P.lo_pos (cut_pos m (hv.trans_le hw)) hx.1.1 hx.2.1

/-- The `k`-th pencil moment. -/
def pmom {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (n m k : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (n * k - 1) *
    ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ ((n + m) * k))⁻¹

theorem Planar.moment_F {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {V : ℝ}
    (hV : (P.lo ^ (n + m))⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * P.F n m v =
      (n / ((n + m) * k) : ℝ) * ((((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) *
        pmom hA hB n m k := by
  have := P.fin
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have hX : ∀ x : ℝ × ℝ, x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi → (x.1 ^ n * x.2 ^ m)⁻¹ ≤ V := by
    intro x hx
    have hlo := P.lo_pos
    have h1 : P.lo ≤ x.1 := hx.1.1
    have h2 : P.lo ≤ x.2 := hx.2.1
    have h3 : 0 < x.1 := hlo.trans_le h1
    refine le_trans ?_ hV
    rw [pow_add]
    gcongr
  have hK := P.integrable_lLow_prod (p := n / m) (by positivity) m k V
  have hs : ∀ i, IntegrableOn (fun v => v ^ (k - 1) * gLow (n / m) (cut m v) (P.pt i))
      (Ioo 0 V) := fun i => integrable_low hn hm hk (p1 i) (p2 i)
  have hK' : IntegrableOn (fun v => ∫ x, v ^ (k - 1) * lLow (n / m) (cut m v) x ∂P.mu)
      (Ioo 0 V) := hK.integral_prod_left
  have e1 : ∀ v, v ^ (k - 1) * P.F n m v =
      ∑ i, v ^ (k - 1) * gLow (n / m) (cut m v) (P.pt i) +
        ∫ x, v ^ (k - 1) * lLow (n / m) (cut m v) x ∂P.mu := by
    intro v
    unfold Planar.F Planar.T
    rw [mul_add, Finset.mul_sum, integral_const_mul]
  have e2 : ∫ v in Ioo 0 V, v ^ (k - 1) * P.F n m v =
      (1 / (m * k ^ 2 * (m * k + 1)) : ℝ) *
      (∑ i, ((P.pt i).1 ^ (n * k) * (P.pt i).2 ^ (m * k))⁻¹ +
        ∫ x, (x.1 ^ (n * k) * x.2 ^ (m * k))⁻¹ * (((n * k : ℕ) : ℝ) * ((n * k : ℕ) + 1) / x.1 ^ 2 +
          ((m * k : ℕ) : ℝ) * ((m * k : ℕ) + 1) / x.2 ^ 2) ∂P.mu) := by
    simp only [e1]
    rw [integral_add (integrable_finsetSum _ fun i _ => hs i) hK',
      integral_finsetSum _ fun i _ => hs i, mul_add, Finset.mul_sum, ← integral_const_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_div_mul_eq_div]
      exact integral_low hn hm hk (p1 i) (p2 i) (hX _ (P.pt_mem i))
    · rw [integral_integral_swap hK]
      refine integral_congr_ae ?_
      filter_upwards [P.supp] with x hx
      refine (integral_low_lap hn hm hk (P.lo_pos.trans_le hx.1.1) (P.lo_pos.trans_le hx.2.1)
        (hX x hx)).trans ?_
      push_cast
      ring
  have e3 : pmom hA hB n m k = _ :=
    (by unfold pmom; rw [add_mul n m k] : pmom hA hB n m k = _).trans
      (P.pencil_moment hA hB (Nat.mul_pos hn hk) (Nat.mul_pos hm hk))
  rw [e2, e3, ← mul_assoc, moment_const hn hm hk]

end M14

end

noncomputable section -- Raney

/-! # A probability measure with the Raney moments -/

open MeasureTheory Set

namespace M14

/-- The Beta function shifts by one factor. -/
lemma raney_beta_succ {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ProbabilityTheory.beta (c + 1) b = ProbabilityTheory.beta c b * (c / (c + b)) := by
  have hcb : 0 < c + b := add_pos hc hb
  have hG : Real.Gamma (c + b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  unfold ProbabilityTheory.beta
  rw [show c + 1 + b = (c + b) + 1 by ring, Real.Gamma_add_one hc.ne',
    Real.Gamma_add_one hcb.ne']
  field_simp

/-- The ratio of Beta functions as a finite product. -/
lemma raney_beta_add {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (k : ℕ) :
    ProbabilityTheory.beta (c + k) b = ProbabilityTheory.beta c b *
      ∏ l ∈ Finset.range k, (c + l) / (c + b + l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hck : 0 < c + k := by positivity
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, raney_beta_succ hck hb, ih,
      show c + k + b = c + b + k by ring]
    ring

lemma raney_betaPDFReal_nonneg {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (x : ℝ) :
    0 ≤ ProbabilityTheory.betaPDFReal c b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (ProbabilityTheory.betaPDFReal_pos h.1 h.2 hc hb).le
  · simp [ProbabilityTheory.betaPDFReal, h]

lemma raney_integral_betaPDFReal {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ x, ProbabilityTheory.betaPDFReal c b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (raney_betaPDFReal_nonneg hc hb))
    (ProbabilityTheory.measurable_betaPDFReal c b).aestronglyMeasurable]
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one hc hb
  unfold ProbabilityTheory.betaPDF at h
  rw [h, ENNReal.toReal_one]

/-- A law on `[0,1]` whose moments are ratios of rising factorials. -/
lemma raney_factor {c e : ℝ} (hc : 0 < c) (hce : c ≤ e) : ∃ ν : Measure ℝ,
    IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) ∧
    ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∏ l ∈ Finset.range k, (c + l) / (e + l) := by
  rcases hce.eq_or_lt with rfl | hlt
  · refine ⟨Measure.dirac 1, inferInstance, ?_, fun k => ?_⟩
    · rw [ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
      simp
    · rw [integral_dirac, one_pow]
      symm
      refine Finset.prod_eq_one fun l _ => div_self ?_
      positivity
  · have hb : 0 < e - c := sub_pos.2 hlt
    have hmeas : Measurable (ProbabilityTheory.betaPDF c (e - c)) :=
      (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
    refine ⟨ProbabilityTheory.betaMeasure c (e - c),
      ProbabilityTheory.isProbabilityMeasureBeta hc hb, ?_, fun k => ?_⟩
    · unfold ProbabilityTheory.betaMeasure
      rw [ae_withDensity_iff hmeas]
      refine Filter.Eventually.of_forall fun x hx => ⟨?_, ?_⟩
      · by_contra h
        exact hx (ProbabilityTheory.betaPDF_eq_zero_of_nonpos (not_le.1 h).le)
      · by_contra h
        exact hx (ProbabilityTheory.betaPDF_eq_zero_of_one_le (not_le.1 h).le)
    · have hB : 0 < ProbabilityTheory.beta c (e - c) := ProbabilityTheory.beta_pos hc hb
      have hck : 0 < c + k := by positivity
      have hBk : 0 < ProbabilityTheory.beta (c + k) (e - c) := ProbabilityTheory.beta_pos hck hb
      have hpt : ∀ x : ℝ, (ProbabilityTheory.betaPDF c (e - c) x).toReal • x ^ k =
          (ProbabilityTheory.beta (c + k) (e - c) / ProbabilityTheory.beta c (e - c)) *
            ProbabilityTheory.betaPDFReal (c + k) (e - c) x := by
        intro x
        unfold ProbabilityTheory.betaPDF
        rw [ENNReal.toReal_ofReal (raney_betaPDFReal_nonneg hc hb x), smul_eq_mul]
        by_cases h : 0 < x ∧ x < 1
        · rw [ProbabilityTheory.betaPDFReal, ProbabilityTheory.betaPDFReal, if_pos h,
            if_pos h, show c + k - 1 = (c - 1) + k by ring, Real.rpow_add h.1,
            Real.rpow_natCast]
          field_simp
        · simp [ProbabilityTheory.betaPDFReal, h]
      unfold ProbabilityTheory.betaMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      simp_rw [hpt]
      rw [integral_const_mul, raney_integral_betaPDFReal hck hb, mul_one,
        raney_beta_add hc hb k, mul_div_cancel_left₀ _ hB.ne']
      simp only [add_sub_cancel]

/-- The blocks of consecutive integers multiply to a factorial. -/
lemma raney_block {n : ℕ} (hn : 1 ≤ n) (s k : ℕ) :
    (∏ i : Fin n, ∏ l ∈ Finset.range k, (((i : ℕ) + 1 + s : ℝ) / n + l)) *
      (n : ℝ) ^ (n * k) * (s.factorial : ℝ) = ((n * k + s).factorial : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (∏ i : Fin n, (((i : ℕ) + 1 + s : ℝ) / n + k)) * (n : ℝ) ^ n =
        ((n * k + s + 1).ascFactorial n : ℝ) := by
      rw [Nat.ascFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
      have h2 : (n : ℝ) ^ n = ∏ _i : Fin n, (n : ℝ) := by simp
      rw [h2, ← Finset.prod_mul_distrib, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      field_simp
      ring
    have h3 : ((n * (k + 1) + s).factorial : ℝ) =
        ((n * k + s).factorial : ℝ) * ((n * k + s + 1).ascFactorial n : ℝ) := by
      rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial]
      congr 2
      ring
    rw [h3, ← ih, ← h1]
    simp_rw [Finset.prod_range_succ]
    rw [Finset.prod_mul_distrib, mul_add, mul_one, pow_add]
    ring

/-- At most `n u` of the numbers `(i+1+s)/n` are at most `u`. -/
lemma raney_count {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((∑ i : Fin n, if ((i : ℕ) + 1 + s : ℝ) / n ≤ u then 1 else 0 : ℕ) : ℝ) ≤ n * u := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  rw [← Finset.card_filter]
  refine le_trans (Nat.cast_le.2 ?_) (Nat.floor_le hnu)
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter
      fun i : Fin n => ((i : ℕ) + 1 + s : ℝ) / n ≤ u) (t := Finset.range ⌊(n : ℝ) * u⌋₊)
      (fun i => (i : ℕ)) ?_ (Fin.val_injective.injOn)
  · simpa using h
  · intro i hi
    have hi' : ((i : ℕ) + 1 + s : ℝ) / n ≤ u := by simpa using hi
    rw [div_le_iff₀ hn0] at hi'
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have : (i : ℕ) + 1 ≤ ⌊(n : ℝ) * u⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    simpa using this

/-- The unsorted list of the denominators. -/
def raneyList (n m : ℕ) : Fin (n + m) → ℝ :=
  Fin.append (fun i : Fin n => ((i : ℕ) + 1 + (0 : ℕ) : ℝ) / n)
    (fun i : Fin m => ((i : ℕ) + 1 + (1 : ℕ) : ℝ) / m)

lemma raneyList_nonneg (n m : ℕ) (i : Fin (n + m)) : 0 ≤ raneyList n m i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [raneyList, Fin.append_left]; positivity
  · rw [raneyList, Fin.append_right]; positivity

/-- The sorted list dominates the numbers `(j+1)/(n+m)`. -/
lemma raney_sorted_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (j : Fin (n + m)) :
    ((j : ℕ) + 1 + (0 : ℕ) : ℝ) / (n + m : ℕ) ≤
      (raneyList n m ∘ Tuple.sort (raneyList n m)) j := by
  by_contra hlt
  rw [not_le] at hlt
  set u := (raneyList n m ∘ Tuple.sort (raneyList n m)) j with hu
  have hu0 : 0 ≤ u := raneyList_nonneg n m _
  have hN : (0 : ℝ) < (n + m : ℕ) := by positivity
  have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := u)
    (Tuple.monotone_sort (raneyList n m))).2 le_rfl
  rw [Finset.card_filter] at h1
  simp only [Function.comp_apply] at h1
  rw [Equiv.sum_comp (Tuple.sort (raneyList n m)) (fun i => if raneyList n m i ≤ u then 1 else 0),
    Fin.sum_univ_add] at h1
  simp only [raneyList, Fin.append_left, Fin.append_right] at h1
  have h2 := raney_count hn 0 hu0
  have h3 := raney_count hm 1 hu0
  have h4 := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt h1)
  rw [lt_div_iff₀ hN] at hlt
  rw [Nat.cast_succ, Nat.cast_add] at h4
  push_cast at hlt h2 h3 h4
  linarith

/-- The arithmetic of the final moment. -/
lemma raney_final {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) {A B C : ℝ}
    (hA : A * (n : ℝ) ^ (n * k) * (Nat.factorial 0 : ℝ) = ((n * k + 0).factorial : ℝ))
    (hB : B * (m : ℝ) ^ (m * k) * (Nat.factorial 1 : ℝ) = ((m * k + 1).factorial : ℝ))
    (hC : C * ((n + m : ℕ) : ℝ) ^ ((n + m) * k) * (Nat.factorial 0 : ℝ) =
      (((n + m) * k + 0).factorial : ℝ)) :
    (((n + m : ℕ) : ℝ) ^ (n + m) / ((n : ℝ) ^ n * (m : ℝ) ^ m)) ^ k * (C / (A * B)) =
      (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hch : (((n + m) * k).choose (n * k) : ℝ) * ((n * k).factorial : ℝ) *
      ((m * k).factorial : ℝ) = (((n + m) * k).factorial : ℝ) := by
    rw [add_mul, Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (n * k) (m * k)
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, add_zero] at hA hB hC
  rw [Nat.factorial_succ, Nat.cast_mul] at hB
  push_cast at hB
  rw [← hC, ← hA] at hch
  have hF : ((m * k).factorial : ℝ) ≠ 0 := by positivity
  have hF' : ((n * k).factorial : ℝ) ≠ 0 := by positivity
  have hmk : (m * k + 1 : ℝ) ≠ 0 := by positivity
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hA
    exact hF' hA.symm
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hB
    exact mul_ne_zero hmk hF hB.symm
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_mul_div_comm,
    div_eq_div_iff (by positivity) hmk]
  have e1 : ((n + m : ℕ) : ℝ) ^ ((n + m) * k) * C * (m * k + 1) =
      (((n + m) * k).choose (n * k) : ℝ) * (A * (n : ℝ) ^ (n * k)) *
        ((m * k + 1) * ((m * k).factorial : ℝ)) := by
    rw [mul_comm _ C, ← hch]; ring
  rw [e1, ← hB]
  ring

theorem exists_raney {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : ∃ ρ : Measure ℝ,
    IsProbabilityMeasure ρ ∧ (∃ Y : ℝ, 0 ≤ Y ∧ ∀ᵐ y ∂ρ, y ∈ Icc 0 Y) ∧
    ∀ k : ℕ, ∫ y, y ^ k ∂ρ = (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1) := by
  have hN : 1 ≤ n + m := by omega
  have hc : ∀ j : Fin (n + m), 0 < ((j : ℕ) + 1 + (0 : ℕ) : ℝ) / (n + m : ℕ) := by
    intro j
    positivity
  choose ν hν hν1 hνk using fun j => raney_factor (hc j) (raney_sorted_ge hn hm j)
  set Y : ℝ := ((n + m : ℕ) : ℝ) ^ (n + m) / ((n : ℝ) ^ n * (m : ℝ) ^ m) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmeas : Measurable (fun x : Fin (n + m) → ℝ => Y * ∏ j, x j) := by fun_prop
  refine ⟨(Measure.pi ν).map (fun x => Y * ∏ j, x j),
    Measure.isProbabilityMeasure_map hmeas.aemeasurable, ⟨Y, hY0, ?_⟩, fun k => ?_⟩
  · rw [ae_map_iff (p := fun y => y ∈ Icc 0 Y) hmeas.aemeasurable measurableSet_Icc]
    have hall : ∀ᵐ x ∂(Measure.pi ν), ∀ j, x j ∈ Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro j
      exact (measurePreserving_eval ν j).quasiMeasurePreserving.ae (hν1 j)
    filter_upwards [hall] with x hx
    have h0 : 0 ≤ ∏ j, x j := Finset.prod_nonneg fun j _ => (hx j).1
    have h1 : ∏ j, x j ≤ 1 := Finset.prod_le_one (fun j _ => (hx j).1) fun j _ => (hx j).2
    exact ⟨mul_nonneg hY0 h0, mul_le_of_le_one_right hY0 h1⟩
  · rw [integral_map hmeas.aemeasurable (by fun_prop)]
    simp_rw [mul_pow, ← Finset.prod_pow]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => x ^ k)]
    simp_rw [hνk, Finset.prod_div_distrib, Function.comp_apply]
    rw [Equiv.prod_comp (Tuple.sort (raneyList n m))
      (fun i => ∏ l ∈ Finset.range k, (raneyList n m i + l)), Fin.prod_univ_add (M := ℝ)
      (fun i => ∏ l ∈ Finset.range k, (raneyList n m i + l))]
    simp only [raneyList, Fin.append_left, Fin.append_right]
    exact raney_final hn hm k (raney_block hn 0 k) (raney_block hm 1 k) (raney_block hN 0 k)

end M14

end

noncomputable section -- LowerA

/-! # Testing a right continuous function against polynomials -/

open MeasureTheory Set Topology

namespace M14

/-- A continuous factor keeps integrability on `(0, V)`. -/
theorem integrableOn_cont_mul {D : ℝ → ℝ} {V : ℝ} (hD : IntegrableOn D (Ioo 0 V)) {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn (fun v => f v * D v) (Ioo 0 V) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := V)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.bdd_mul (c := C) hD hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hC x (Ioo_subset_Icc_self hx)

/-- Nonnegativity against nonnegative polynomials passes to nonnegative continuous functions. -/
theorem cont_test {D : ℝ → ℝ} {V : ℝ} (hD : IntegrableOn D (Ioo 0 V))
    (h : ∀ q : Polynomial ℝ, (∀ x ∈ Icc 0 V, 0 ≤ q.eval x) →
      0 ≤ ∫ v in Ioo 0 V, q.eval v * D v)
    {χ : ℝ → ℝ} (hc : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) : 0 ≤ ∫ v in Ioo 0 V, χ v * D v := by
  have hM : 0 ≤ ∫ v in Ioo 0 V, |D v| := integral_nonneg fun _ => abs_nonneg _
  by_contra hneg
  push Not at hneg
  set M := ∫ v in Ioo 0 V, |D v|
  set c := ∫ v in Ioo 0 V, χ v * D v
  have hε : 0 < -c / (4 * (M + 1)) := div_pos (by linarith) (by linarith)
  have hεe : -c / (4 * (M + 1)) * (4 * (M + 1)) = -c := div_mul_cancel₀ _ (by linarith)
  set ε := -c / (4 * (M + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 V χ hc.continuousOn ε hε
  have h1 := h (p + Polynomial.C ε) (fun x hx => by
    have h2 := abs_lt.1 (hp x hx)
    have h3 := h0 x
    rw [Polynomial.eval_add, Polynomial.eval_C]
    linarith)
  have hI1 := integrableOn_cont_mul hD hc
  have hI2 : IntegrableOn (fun v => 2 * ε * |D v|) (Ioo 0 V) := hD.abs.const_mul _
  have h2 : ∫ v in Ioo 0 V, (p + Polynomial.C ε).eval v * D v ≤
      ∫ v in Ioo 0 V, (χ v * D v + 2 * ε * |D v|) := by
    refine setIntegral_mono_on (integrableOn_cont_mul hD (Polynomial.continuous _))
      (hI1.add hI2) measurableSet_Ioo fun x hx => ?_
    have a := abs_lt.1 (hp x (Ioo_subset_Icc_self hx))
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have b : (p.eval x + ε - χ x) * D x ≤ 2 * ε * |D x| := by
      calc (p.eval x + ε - χ x) * D x ≤ |(p.eval x + ε - χ x) * D x| := le_abs_self _
        _ = |p.eval x + ε - χ x| * |D x| := abs_mul _ _
        _ ≤ 2 * ε * |D x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith
    linarith
  rw [integral_add hI1 hI2, integral_const_mul] at h2
  have h3 : 0 ≤ ε * M := mul_nonneg hε.le hM
  have h4 : 0 ≤ c + 2 * ε * M := h1.trans h2
  nlinarith

/-- A right continuous function that is nonnegative against all bumps is nonnegative. -/
theorem nonneg_of_test {D : ℝ → ℝ} {V v₀ : ℝ} (hD : IntegrableOn D (Ioo 0 V))
    (h : ∀ χ : ℝ → ℝ, Continuous χ → (∀ x, 0 ≤ χ x) → 0 ≤ ∫ v in Ioo 0 V, χ v * D v)
    (h0 : 0 < v₀) (hV : v₀ < V) (hr : ContinuousWithinAt D (Ici v₀) v₀) : 0 ≤ D v₀ := by
  by_contra hneg
  push Not at hneg
  have ev : ∀ᶠ v in 𝓝[≥] v₀, D v < D v₀ / 2 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hr
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 ev
  have hw : v₀ < min u V := lt_min hu hV
  have hwu : min u V ≤ u := min_le_left _ _
  have hwV : min u V ≤ V := min_le_right _ _
  set w := min u V
  have hc : Continuous fun v : ℝ => max 0 ((v - v₀) * (w - v)) := by fun_prop
  have hn : ∀ v : ℝ, 0 ≤ max 0 ((v - v₀) * (w - v)) := fun v => le_max_left _ _
  have h1 := h _ hc hn
  have hi : IntegrableOn (fun v : ℝ => max 0 ((v - v₀) * (w - v))) (Ioo 0 V) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpos : 0 < ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi]
    have hs : Ioo v₀ w ⊆ (Function.support fun v : ℝ => max 0 ((v - v₀) * (w - v))) ∩ Ioo 0 V := by
      intro v hv
      refine ⟨?_, h0.trans hv.1, hv.2.trans_le hwV⟩
      have h2 : 0 < (v - v₀) * (w - v) := mul_pos (by linarith [hv.1]) (by linarith [hv.2])
      exact (lt_max_of_lt_right h2).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have h2 : ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) * D v ≤
      ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) * (D v₀ / 2) := by
    refine setIntegral_mono_on (integrableOn_cont_mul hD hc) (hi.mul_const _)
      measurableSet_Ioo fun x _ => ?_
    by_cases hx : x ∈ Ico v₀ u
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hsub hx)) (hn x)
    · have h3 : (x - v₀) * (w - x) ≤ 0 := by
        rcases lt_or_ge x v₀ with h4 | h4
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · have h5 : u ≤ x := by
            by_contra h6
            exact hx ⟨h4, not_le.1 h6⟩
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [max_eq_left h3]
      simp
  rw [integral_mul_const] at h2
  nlinarith

/-- The primitive of a polynomial that is nonnegative on `[0, V]` is monotone there. -/
theorem prim_mono (q : Polynomial ℝ) {V : ℝ} (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) :
    MonotoneOn (fun w : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j / (j + 1) * w ^ (j + 1)) (Icc 0 V) := by
  have hd : ∀ w : ℝ, HasDerivAt (fun w : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j / (j + 1) * w ^ (j + 1)) (q.eval w) w := by
    intro w
    rw [Polynomial.eval_eq_sum_range]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := (hasDerivAt_pow (j + 1) w).const_mul (q.coeff j / (j + 1))
    have h2 : q.coeff j / (j + 1) * (((j + 1 : ℕ) : ℝ) * w ^ (j + 1 - 1)) =
        q.coeff j * w ^ j := by
      have h3 : (j : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    rwa [h2] at h1
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 V)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact hq x (interior_subset hx)

end M14

end

noncomputable section -- LowerB

/-! # The pencil moments decrease as `B` grows -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

theorem pencil_re (A B : Mat (Fin d)) (t : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A B t 1 *ᵥ x).re =
      t * (star x ⬝ᵥ A *ᵥ x).re + (star x ⬝ᵥ B *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

/-- The eigenvalues of the pencil are at least `(t + 1) lo`. -/
theorem le_ev {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (fA : FormIn A lo hi) (fB : FormIn B lo hi) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    t * lo + lo ≤ (pencil_herm hA hB t 1).eigenvalues i := by
  have h : FormIn (pencil A B t 1) (t * lo + lo) (t * hi + hi) := by
    intro x
    rw [pencil_re]
    have h1 := fA x
    have h2 := fB x
    have h3 := mul_le_mul_of_nonneg_left h1.1 ht
    have h4 := mul_le_mul_of_nonneg_left h1.2 ht
    constructor <;> linarith
  exact (h.eigenvalues_mem _ i).1

/-- The eigenvalues of the pencil grow with `B`. -/
theorem ev_mono {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hle : (B₂ - B₁).PosSemidef) (t : ℝ) (i : Fin d) :
    (pencil_herm hA hB₁ t 1).eigenvalues i ≤ (pencil_herm hA hB₂ t 1).eigenvalues i := by
  have h := weyl (pencil_herm hA hB₁ t 1) (pencil_herm hA hB₂ t 1) (ε := 0) (fun x => by
    have h1 := (Complex.le_def.1 (hle.dotProduct_mulVec_nonneg x)).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re] at h1
    rw [pencil_re, pencil_re]
    linarith) i
  linarith

theorem integrable_pmom {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : 0 < lo) (fA : FormIn A lo hi) (fB : FormIn B lo hi) {n m k : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ => t ^ (n * k - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ ((n + m) * k))⁻¹) (Ioi 0) := by
  simp only [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have h := integrable_beta (j := n * k) (k := m * k) (Nat.mul_pos hn hk) (Nat.mul_pos hm hk)
    hlo hlo
  have hpos : ∀ t : ℝ, 0 < t → 0 < (pencil_herm hA hB t 1).eigenvalues i := fun t ht =>
    lt_of_lt_of_le (by positivity) (le_ev hA hB fA fB ht.le i)
  refine Integrable.mono' h ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_id.pow _).mul
      (((continuous_eigenvalues hA hB 1 i).continuousOn.pow _).inv₀
        fun t ht => (pow_pos (hpos t ht) _).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h1 := hpos t ht'
    have h2 := le_ev hA hB fA fB ht'.le i
    rw [Real.norm_of_nonneg (by positivity), add_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 _)

theorem pow_split {t : ℝ} (ht : 0 < t) (x : ℝ) {n N j : ℕ} (hn : 1 ≤ n) :
    t ^ (n * (j + 1) - 1) * (x ^ (N * (j + 1)))⁻¹ = t⁻¹ * (t ^ n * (x ^ N)⁻¹) ^ (j + 1) := by
  have h1 : t ^ (n * (j + 1)) = t ^ (n * (j + 1) - 1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos j))]
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, h1]
  field_simp

/-- The moment differences of the pencils, tested against the primitive of a nonnegative
polynomial. -/
theorem J_nonneg {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (q : Polynomial ℝ) {V : ℝ}
    (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) {y : ℝ} (hy : 0 ≤ y)
    (hyV : y * (P₁.lo ^ (n + m))⁻¹ ≤ V) :
    0 ≤ ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) * y ^ (j + 1) *
      (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) := by
  have I1 := fun j : ℕ => integrable_pmom hA hB₁ P₁.lo_pos P₁.formA P₁.formB hn hm
    (k := j + 1) (Nat.succ_pos j)
  have I2 := fun j : ℕ => integrable_pmom hA hB₂ P₂.lo_pos P₂.formA P₂.formB hn hm
    (k := j + 1) (Nat.succ_pos j)
  have e : ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) * y ^ (j + 1) *
      (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) =
      ∫ t in Ioi (0 : ℝ), ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) * (t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹ -
          t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹) := by
    refine Eq.trans ?_ (integral_finsetSum _ fun j _ => ?_).symm
    swap
    · exact ((I1 j).sub (I2 j)).const_mul _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_sub (I1 j) (I2 j)]
    rfl
  rw [e]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have key : ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) * (t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹ -
          t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹) =
      ∑ i, t⁻¹ * (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) *
          (y * (t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹)) ^ (j + 1) -
        ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) *
          (y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹)) ^ (j + 1)) := by
    simp only [Finset.mul_sum, pow_split ht' _ hn, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow y, mul_pow y]
    ring
  rw [key]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 ht'.le) (sub_nonneg.2 ?_)
  have hl := P₁.lo_pos
  have h1 := le_ev hA hB₁ P₁.formA P₁.formB ht'.le i
  have h2 := ev_mono hA hB₁ hB₂ hle t i
  have h3 : 0 < t * P₁.lo + P₁.lo := by positivity
  have h4 := h3.trans_le h1
  have h5 := h4.trans_le h2
  have h6 : y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹) ≤
      y * (t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hy
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h4.le h2 _)
  have h7 : t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹ ≤
      (P₁.lo ^ (n + m))⁻¹ := by
    have h8 : t ^ n * P₁.lo ^ (n + m) ≤ (pencil_herm hA hB₁ t 1).eigenvalues i ^ (n + m) := by
      calc t ^ n * P₁.lo ^ (n + m) ≤ (t + 1) ^ (n + m) * P₁.lo ^ (n + m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (pow_le_pow_left₀ ht'.le (by linarith) n).trans
              (pow_le_pow_right₀ (by linarith) (Nat.le_add_right n m))
        _ = (t * P₁.lo + P₁.lo) ^ (n + m) := by rw [← mul_pow]; ring
        _ ≤ _ := pow_le_pow_left₀ h3.le h1 _
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h9 := (mul_le_mul_of_nonneg_left h7 hy).trans hyV
  have h10 : 0 ≤ y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹) := by
    positivity
  exact prim_mono q hq ⟨h10, h6.trans h9⟩ ⟨h10.trans h6, h9⟩ h6

end M14

end

noncomputable section -- Lower

/-! # The lower piece decreases as `B` grows -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- The difference of the lower pieces is nonnegative against nonnegative polynomials. -/
theorem poly_test {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ρ : Measure ℝ} (hρ : IsProbabilityMeasure ρ) {Y : ℝ}
    (hY : ∀ᵐ y ∂ρ, y ∈ Icc 0 Y)
    (hmom : ∀ k : ℕ, ∫ y, y ^ k ∂ρ = (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) {V : ℝ}
    (hV₁ : (P₁.lo ^ (n + m))⁻¹ ≤ V) (hV₂ : (P₂.lo ^ (n + m))⁻¹ ≤ V)
    (hV : Y * (P₁.lo ^ (n + m))⁻¹ ≤ V) (q : Polynomial ℝ) (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) :
    0 ≤ ∫ v in Ioo 0 V, q.eval v * (P₁.F n m v - P₂.F n m v) := by
  have I1 := fun j : ℕ => integrableOn_cont_mul (P₁.integrable_F hn hm V) (continuous_pow j)
  have I2 := fun j : ℕ => integrableOn_cont_mul (P₂.integrable_F hn hm V) (continuous_pow j)
  have Iρ : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ρ := by
    intro k
    refine Integrable.of_mem_Icc 0 (Y ^ k) (measurable_id.pow_const k).aemeasurable ?_
    filter_upwards [hY] with y hy
    exact ⟨pow_nonneg hy.1 _, pow_le_pow_left₀ hy.1 hy.2 _⟩
  have e1 : ∫ v in Ioo 0 V, q.eval v * (P₁.F n m v - P₂.F n m v) =
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j *
        ((∫ v in Ioo 0 V, v ^ j * P₁.F n m v) - ∫ v in Ioo 0 V, v ^ j * P₂.F n m v) := by
    have e2 : ∀ v : ℝ, q.eval v * (P₁.F n m v - P₂.F n m v) =
        ∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * (v ^ j * P₁.F n m v - v ^ j * P₂.F n m v) := by
      intro v
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2]
    refine (integral_finsetSum _ fun j _ => ?_).trans ?_
    · exact ((I1 j).sub (I2 j)).const_mul _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_sub (I1 j) (I2 j)]
  have e3 : ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j *
        ((∫ v in Ioo 0 V, v ^ j * P₁.F n m v) - ∫ v in Ioo 0 V, v ^ j * P₂.F n m v) =
      (n / (n + m) : ℝ) * ∫ y, ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) *
          (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) ∂ρ := by
    rw [integral_finsetSum _ fun j _ => ((Iρ (j + 1)).const_mul _).mul_const _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m1 := P₁.moment_F hA hB₁ hn hm (Nat.succ_pos j) hV₁
    have m2 := P₂.moment_F hA hB₂ hn hm (Nat.succ_pos j) hV₂
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at m1 m2
    rw [m1, m2, integral_mul_const, integral_const_mul, hmom]
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + m ≠ 0 := by
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    push_cast
    field_simp
  rw [e1, e3]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hY] with y hy
  have hl := P₁.lo_pos
  exact J_nonneg hA hB₁ hB₂ P₁ P₂ hle hn hm q hq hy.1
    ((mul_le_mul_of_nonneg_right hy.2 (by positivity)).trans hV)

theorem lower_mono {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    P₂.T (gLow (n / m) r) (lLow (n / m) r) ≤ P₁.T (gLow (n / m) r) (lLow (n / m) r) := by
  have hm' : (m : ℝ) ≠ 0 := by
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hv : 0 < r ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hr _
  have hcut : cut m (r ^ (-(m : ℝ))) = r := by
    unfold cut
    rw [← Real.rpow_mul hr.le]
    have h1 : -(m : ℝ) * -(1 / (m : ℝ)) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  obtain ⟨ρ, hρ, ⟨Y, -, hY⟩, hmom⟩ := exists_raney hn hm
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = max (max (r ^ (-(m : ℝ)) + 1) (P₁.lo ^ (n + m))⁻¹)
    (max (P₂.lo ^ (n + m))⁻¹ (Y * (P₁.lo ^ (n + m))⁻¹)) := ⟨_, rfl⟩
  have a1 : r ^ (-(m : ℝ)) + 1 ≤ V := by
    rw [hV]; exact (le_max_left _ _).trans (le_max_left _ _)
  have a2 : (P₁.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_right _ _).trans (le_max_left _ _)
  have a3 : (P₂.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_left _ _).trans (le_max_right _ _)
  have a4 : Y * (P₁.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hD : IntegrableOn (fun v => P₁.F n m v - P₂.F n m v) (Ioo 0 V) :=
    (P₁.integrable_F hn hm V).sub (P₂.integrable_F hn hm V)
  have h := nonneg_of_test hD
    (fun χ hc h0 => cont_test hD
      (poly_test hA hB₁ hB₂ P₁ P₂ hle hn hm hρ hY hmom a2 a3 a4) hc h0)
    hv (by linarith) ((P₁.right_cont_F hn hm hv).sub (P₂.right_cont_F hn hm hv))
  have h' : 0 ≤ P₁.F n m (r ^ (-(m : ℝ))) - P₂.F n m (r ^ (-(m : ℝ))) := h
  unfold Planar.F at h'
  rw [hcut] at h'
  linarith

end M14

end

noncomputable section -- HalfA

/-! # Helpers for `M14.Half`: the map `y ↦ 2 arctan y`, the integral of `log (1 + s² v²) / v²` -/

open MeasureTheory Set Filter Topology

namespace M14

/-- The point of the unit circle at the angle `2 arctan y`. -/
theorem circleMap_two_arctan (y : ℝ) : circleMap 0 1 (2 * Real.arctan y) =
    (1 + y * Complex.I) / (1 - y * Complex.I) := by
  have hcos := Real.cos_arctan_pos y
  have hs : Real.sin (Real.arctan y) = y * Real.cos (Real.arctan y) := by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hc : Real.cos (Real.arctan y) ^ 2 * (1 + y ^ 2) = 1 := by
    rw [Real.cos_sq_arctan]
    have : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hc' : (Real.cos (Real.arctan y) : ℂ) ^ 2 * (1 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hc
  have hD : (1 - y * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h : circleMap 0 1 (2 * Real.arctan y) =
      ((Real.cos (Real.arctan y) : ℂ) + (Real.sin (Real.arctan y) : ℂ) * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    congr 1
    push_cast
    ring
  rw [h, hs, eq_div_iff hD, Complex.ofReal_mul]
  linear_combination (1 + y * Complex.I) * hc' -
    (1 + y * Complex.I) * (Real.cos (Real.arctan y) : ℂ) ^ 2 * y ^ 2 * Complex.I_sq

theorem image_two_arctan :
    (fun y : ℝ => 2 * Real.arctan y) '' univ = Ioo (-Real.pi) Real.pi := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan y
    have h2 := Real.arctan_lt_pi_div_two y
    constructor <;> simp only <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨Real.tan (x / 2), mem_univ _, ?_⟩
    simp only
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

theorem hasDerivAt_two_arctan (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * Real.arctan y) (2 * (1 + y ^ 2)⁻¹) y :=
  (Real.hasDerivAt_arctan' y).const_mul 2

theorem injective_two_arctan : Function.Injective fun y : ℝ => 2 * Real.arctan y := by
  intro a b h
  exact Real.arctan_injective (by simpa using h)

/-- The antiderivative of `log (1 + s² v²) / (2 v²)`. -/
def logSqPrim (s v : ℝ) : ℝ :=
  s * Real.arctan (s * v) - Real.log (1 + (v * s) ^ 2) / (2 * v)

theorem hasDerivAt_logSqPrim (s : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (logSqPrim s) (Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) v := by
  have hp : (1 + (v * s) ^ 2 : ℝ) ≠ 0 := by positivity
  have hp' : (1 + (s * v) ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => s * v) s v := by
    simpa using (hasDerivAt_id v).const_mul s
  have h2 : HasDerivAt (fun v : ℝ => v * s) s v := by
    simpa using (hasDerivAt_id v).mul_const s
  have h3 : HasDerivAt (fun v : ℝ => 2 * v) 2 v := by
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  have h4 := (h1.arctan).const_mul s
  have h5 := (((h2.pow 2).const_add 1).log hp).div h3 (by positivity)
  refine (h4.sub h5).congr_deriv ?_
  have : (1 + (s * v) ^ 2 : ℝ) = 1 + (v * s) ^ 2 := by ring
  simp only [Pi.pow_apply]
  rw [this]
  field_simp
  ring

theorem logSqPrim_zero (s : ℝ) : logSqPrim s 0 = 0 := by simp [logSqPrim]

theorem tendsto_logSq_zero (s : ℝ) :
    Tendsto (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v)) (𝓝[≥] 0) (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => s ^ 2 * v) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => s ^ 2 * v) (𝓝 0) (𝓝 (s ^ 2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have hv : 0 ≤ v := hv
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
    positivity
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rcases (show 0 ≤ v from hv).eq_or_lt with rfl | hv
    · simp
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (v * s) ^ 2 by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (v * s)]

theorem tendsto_logSq_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop s⁻¹ (-s⁻¹) 1 (inv_ne_zero hs.ne')
  have h1 : Tendsto (fun v : ℝ => 1 + s * v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hs)
  have h := h0.comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
    positivity
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have e : s⁻¹ * (1 + s * v) + -s⁻¹ = v := by field_simp; ring
    simp only [Function.comp, pow_one]
    rw [e]
    have hsv : 0 < s * v := by positivity
    have : Real.log (1 + (v * s) ^ 2) ≤ 2 * Real.log (1 + s * v) := by
      have h2 : Real.log ((1 + s * v) ^ 2) = 2 * Real.log (1 + s * v) := by
        rw [Real.log_pow]; norm_num
      rw [← h2]
      exact Real.log_le_log (by positivity) (by nlinarith)
    rw [div_le_div_iff₀ (by positivity) hv]
    nlinarith

theorem tendsto_logSqPrim {s : ℝ} (hs : 0 < s) :
    Tendsto (logSqPrim s) atTop (𝓝 (s * (Real.pi / 2))) := by
  have h1 : Tendsto (fun v : ℝ => s * v) atTop atTop := tendsto_id.const_mul_atTop hs
  have h2 := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1).const_mul s
  have h3 := h2.sub (tendsto_logSq_atTop hs)
  rw [sub_zero] at h3
  exact h3

theorem continuousWithinAt_logSqPrim (s : ℝ) : ContinuousWithinAt (logSqPrim s) (Ici 0) 0 := by
  have h1 : Tendsto (fun v : ℝ => s * Real.arctan (s * v)) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => s * Real.arctan (s * v)) (𝓝 0) (𝓝 (s * Real.arctan (s * 0))) :=
      (continuous_const.mul (Real.continuous_arctan.comp
        (continuous_const.mul continuous_id))).tendsto 0
    simp only [mul_zero, Real.arctan_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.sub (tendsto_logSq_zero s)
  rw [sub_zero] at h2
  unfold ContinuousWithinAt
  rw [logSqPrim_zero]
  exact h2

theorem logSq_nonneg (s v : ℝ) : 0 ≤ Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
  positivity

theorem integrableOn_logSq {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_logSqPrim s)
    (fun _ hx => hasDerivAt_logSqPrim s hx) (fun x _ => logSq_nonneg s x) (tendsto_logSqPrim hs)

theorem integral_Ioi_logSq {s : ℝ} (hs : 0 < s) :
    ∫ v in Ioi (0 : ℝ), Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = s * (Real.pi / 2) := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_logSqPrim s)
    (fun _ hx => hasDerivAt_logSqPrim s hx) (fun x _ => logSq_nonneg s x) (tendsto_logSqPrim hs)
  rw [this, logSqPrim_zero, sub_zero]

/-- An even function that is integrable on the half line is integrable. -/
theorem integrable_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (h : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have h' : IntegrableOn f (Iio 0) := by
    have := IntegrableOn.comp_neg_Iio (c := 0) (f := f) (by simpa using h)
    simpa [hf] using this
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨h', Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h⟩

theorem logSq_abs (s : ℝ) : (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) =
    fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2) := by
  funext v
  rw [mul_pow, mul_pow, sq_abs]

theorem integrable_logSq_aux (s : ℝ) :
    Integrable fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [logSq_abs]
    exact integrable_of_even (fun x => by simp) (integrableOn_logSq (abs_pos.2 hs))

theorem integral_logSq_aux (s : ℝ) :
    ∫ v : ℝ, Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = Real.pi * |s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [logSq_abs]
    have h := integral_comp_abs (f := fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2))
    rw [integral_Ioi_logSq (abs_pos.2 hs)] at h
    have e : (fun v : ℝ => Real.log (1 + (|v| * |s|) ^ 2) / (2 * |v| ^ 2)) =
        fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2) := by
      funext v
      rw [mul_pow, mul_pow, sq_abs v]
    simp only [e] at h
    rw [h]
    ring

end M14

end

noncomputable section -- Half

/-! # Circle averages as integrals over the line, and Cauchy averages of `log |a - w|` -/

open MeasureTheory Set

namespace M14

/-- The Cauchy density of width `η`. -/
def cau (η y : ℝ) : ℝ := η / (Real.pi * (y ^ 2 + η ^ 2))

theorem cau_one_eq (y : ℝ) : cau 1 y = (2 * Real.pi)⁻¹ * |2 * (1 + y ^ 2)⁻¹| := by
  have h : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have := Real.pi_pos
  rw [abs_of_pos (by positivity), cau, one_pow, add_comm (y ^ 2) 1]
  field_simp

theorem cau_nonneg {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 ≤ cau η y := by
  have := Real.pi_pos
  unfold cau
  positivity

/-- The half-angle substitution `u = (1 + i y) / (1 - i y)`. -/
theorem circleAverage_eq (f : ℂ → ℝ) : Real.circleAverage f 0 1 =
    ∫ y : ℝ, f ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y := by
  have hpi := Real.pi_pos
  have hper : (fun θ => f (circleMap 0 1 θ)).Periodic (2 * Real.pi) :=
    fun x => by simp [periodic_circleMap 0 1 x]
  have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  rw [Real.circleAverage_def, h1, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, ← image_two_arctan,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (hasDerivAt_two_arctan y).hasDerivWithinAt) injective_two_arctan.injOn,
    setIntegral_univ, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  rw [circleMap_two_arctan, cau_one_eq, smul_eq_mul]
  ring

/-- The half-angle substitution keeps integrability. -/
theorem integrable_of_circleIntegrable {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) :
    Integrable fun y : ℝ => f ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y := by
  have hpi := Real.pi_pos
  have hper : (fun θ => f (circleMap 0 1 θ)).Periodic (2 * Real.pi) :=
    fun x => by simp [periodic_circleMap 0 1 x]
  have h1 := hper.intervalIntegrable₀ (by positivity) hf (-Real.pi) Real.pi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith), ← image_two_arctan,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (hasDerivAt_two_arctan y).hasDerivWithinAt) injective_two_arctan.injOn,
    integrableOn_univ] at h1
  refine (h1.const_mul (2 * Real.pi)⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [circleMap_two_arctan, cau_one_eq, smul_eq_mul]
  ring

theorem cau_scale {η : ℝ} (hη : 0 < η) (y : ℝ) : cau η (η * y) = η⁻¹ * cau 1 y := by
  have := Real.pi_pos
  have h : (0 : ℝ) < y ^ 2 + 1 := by positivity
  unfold cau
  rw [show (η * y) ^ 2 + η ^ 2 = η ^ 2 * (y ^ 2 + 1) by ring, one_pow]
  field_simp

/-- Scaling of Cauchy averages: integrability. -/
theorem integrable_cau_scale {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ}
    (h : Integrable fun y => G (η * y) * cau 1 y) : Integrable fun a => G a * cau η a := by
  rw [← integrable_comp_mul_left_iff _ hη.ne']
  refine (h.const_mul η⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [cau_scale hη]
  ring

/-- Scaling of Cauchy averages: the integral. -/
theorem integral_cau_scale {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) :
    ∫ a, G a * cau η a = ∫ y, G (η * y) * cau 1 y := by
  have h := Measure.integral_comp_mul_left (fun a => G a * cau η a) η
  have e : (fun y => G (η * y) * cau η (η * y)) = fun y => η⁻¹ * (G (η * y) * cau 1 y) := by
    funext y
    rw [cau_scale hη]
    ring
  rw [e, integral_const_mul, abs_of_pos (inv_pos.2 hη), smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero hη.ne') h).symm

theorem integrable_cau {η : ℝ} (hη : 0 < η) : Integrable (cau η) := by
  have h := integrable_of_circleIntegrable (f := fun _ => 1) (circleIntegrable_const 1 0 1)
  simpa using integrable_cau_scale hη (G := fun _ => 1) h

theorem integral_cau {η : ℝ} (hη : 0 < η) : ∫ a, cau η a = 1 := by
  have h := circleAverage_eq fun _ => 1
  rw [Real.circleAverage_const] at h
  have h2 := integral_cau_scale hη fun _ => 1
  simp only [one_mul] at h h2
  rw [h2, ← h]

/-- The pointwise identity behind `integral_log_cau`. -/
theorem log_norm_moebius {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) {y : ℝ}
    (hy : ((η * y : ℝ) : ℂ) ≠ w) :
    Real.log ‖((η * y : ℝ) : ℂ) - w‖ = Real.log ‖w + η * Complex.I‖ +
      Real.log ‖(1 + y * Complex.I) / (1 - y * Complex.I) -
        -((w - η * Complex.I) / (w + η * Complex.I))‖ -
      Real.log ‖(1 + y * Complex.I) / (1 - y * Complex.I) - -1‖ := by
  have hD : (1 - y * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hW : w + η * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have e1 : (1 + y * Complex.I) / (1 - y * Complex.I) - -1 = 2 / (1 - y * Complex.I) := by
    field_simp
    ring
  have e2 : (1 + y * Complex.I) / (1 - y * Complex.I) -
      -((w - η * Complex.I) / (w + η * Complex.I)) =
      -(2 * (((η * y : ℝ) : ℂ) - w)) / ((1 - y * Complex.I) * (w + η * Complex.I)) := by
    rw [sub_neg_eq_add, div_add_div _ _ hD hW]
    congr 1
    push_cast
    linear_combination 2 * (y : ℂ) * η * Complex.I_sq
  have h3 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have h4 := norm_ne_zero_iff.2 hD
  have h5 := norm_ne_zero_iff.2 hW
  rw [e1, e2, norm_div, norm_neg, norm_mul, norm_mul, norm_div, Complex.norm_ofNat,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

theorem norm_moebius_le {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖-((w - η * Complex.I) / (w + η * Complex.I))‖ ≤ 1 := by
  rw [norm_neg, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [mul_nonneg hη.le hw]

theorem log_norm_add {η : ℝ} (w : ℂ) : Real.log ‖w + η * Complex.I‖ =
    Real.log (w.re ^ 2 + (w.im + η) ^ 2) / 2 := by
  have h : ‖w + η * Complex.I‖ ^ 2 = w.re ^ 2 + (w.im + η) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [← h, Real.log_pow]
  push_cast
  ring

/-- The upper half plane case, integrability and value together. -/
theorem log_cau_aux {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) :
    (Integrable fun a : ℝ => Real.log ‖(a : ℂ) - w‖ * cau η a) ∧
    ∫ a : ℝ, Real.log ‖(a : ℂ) - w‖ * cau η a =
      Real.log (w.re ^ 2 + (w.im + η) ^ 2) / 2 := by
  set c : ℂ := -((w - η * Complex.I) / (w + η * Complex.I)) with hc
  set g : ℂ → ℝ := fun u => Real.log ‖w + η * Complex.I‖ + Real.log ‖u - c‖ -
    Real.log ‖u - -1‖ with hg
  have i0 : CircleIntegrable (fun _ : ℂ => Real.log ‖w + η * Complex.I‖) 0 1 :=
    circleIntegrable_const _ 0 1
  have i1 : CircleIntegrable (fun u : ℂ => Real.log ‖u - c‖) 0 1 :=
    by fun_prop
  have i2 : CircleIntegrable (fun u : ℂ => Real.log ‖u - -1‖) 0 1 :=
    by fun_prop
  have i01 : CircleIntegrable
      (fun u : ℂ => Real.log ‖w + η * Complex.I‖ + Real.log ‖u - c‖) 0 1 := i0.add i1
  have ig : CircleIntegrable g 0 1 := i01.sub i2
  have hae : (fun y : ℝ => g ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y) =ᵐ[volume]
      fun y : ℝ => Real.log ‖((η * y : ℝ) : ℂ) - w‖ * cau 1 y := by
    filter_upwards [(countable_singleton (w.re / η)).ae_notMem volume] with y hy
    have hy' : ((η * y : ℝ) : ℂ) ≠ w := by
      intro h
      apply hy
      have := congrArg Complex.re h
      rw [Complex.ofReal_re] at this
      rw [mem_singleton_iff, eq_div_iff hη.ne', ← this]
      ring
    rw [log_norm_moebius hη hw hy']
  have hval : Real.circleAverage g 0 1 = Real.log ‖w + η * Complex.I‖ := by
    have a1 : Real.circleAverage (fun u : ℂ => Real.log ‖u - c‖) 0 1 = 0 := by
      rw [circleAverage_log_norm_sub_const_eq_posLog, Real.posLog_eq_zero_iff, abs_norm]
      exact norm_moebius_le hη hw
    have a2 : Real.circleAverage (fun u : ℂ => Real.log ‖u - -1‖) 0 1 = 0 := by
      rw [circleAverage_log_norm_sub_const_eq_posLog, Real.posLog_eq_zero_iff, abs_norm]
      simp
    rw [hg, Real.circleAverage_fun_sub i01 i2, Real.circleAverage_fun_add i0 i1, a1, a2,
      Real.circleAverage_const]
    ring
  constructor
  · exact integrable_cau_scale hη (G := fun a : ℝ => Real.log ‖(a : ℂ) - w‖)
      ((integrable_of_circleIntegrable ig).congr hae)
  · rw [integral_cau_scale hη (fun a : ℝ => Real.log ‖(a : ℂ) - w‖), ← integral_congr_ae hae,
      ← circleAverage_eq, hval, log_norm_add]

theorem norm_sub_abs_im (w : ℂ) (a : ℝ) : ‖(a : ℂ) - ⟨w.re, |w.im|⟩‖ = ‖(a : ℂ) - w‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]

theorem integrable_log_cau {η : ℝ} (hη : 0 < η) (w : ℂ) :
    Integrable fun a : ℝ => Real.log ‖(a : ℂ) - w‖ * cau η a := by
  have h := (log_cau_aux hη (w := ⟨w.re, |w.im|⟩) (abs_nonneg _)).1
  simpa only [norm_sub_abs_im] using h

theorem integral_log_cau {η : ℝ} (hη : 0 < η) (w : ℂ) :
    ∫ a : ℝ, Real.log ‖(a : ℂ) - w‖ * cau η a =
      Real.log (w.re ^ 2 + (|w.im| + η) ^ 2) / 2 := by
  have h := (log_cau_aux hη (w := ⟨w.re, |w.im|⟩) (abs_nonneg _)).2
  simpa only [norm_sub_abs_im] using h

theorem sqrt_abs_div_le (y : ℝ) :
    Real.sqrt |y| * cau 1 y ≤ 2 * (1 + ‖y‖) ^ (-(3 / 2) : ℝ) := by
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ht : 0 < 1 + |y| := by positivity
  have e : (1 + ‖y‖) ^ (-(3 / 2) : ℝ) = Real.sqrt (1 + |y|) / (1 + |y|) ^ 2 := by
    rw [Real.norm_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub ht]
    norm_num
  have h1 : Real.sqrt |y| ≤ Real.sqrt (1 + |y|) := Real.sqrt_le_sqrt (by linarith)
  have h2 : cau 1 y ≤ 2 / (1 + |y|) ^ 2 := by
    unfold cau
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (1 + |y|) ^ 2 ≤ 2 * (y ^ 2 + 1 ^ 2) := by
      nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpi) (show (0 : ℝ) ≤ y ^ 2 + 1 ^ 2 by positivity)]
  rw [e]
  calc Real.sqrt |y| * cau 1 y ≤ Real.sqrt (1 + |y|) * (2 / (1 + |y|) ^ 2) :=
        mul_le_mul h1 h2 (cau_nonneg one_pos y) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem measurable_cau (η : ℝ) : Measurable (cau η) := by
  unfold cau
  fun_prop

theorem integrable_sqrt_cau {η : ℝ} (hη : 0 < η) :
    Integrable fun a : ℝ => Real.sqrt |a| * cau η a := by
  have h1 : Integrable fun y : ℝ => Real.sqrt |y| * cau 1 y := by
    have hb : Integrable fun y : ℝ => 2 * (1 + ‖y‖) ^ (-(3 / 2) : ℝ) :=
      (integrable_one_add_norm (by norm_num)).const_mul 2
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_sqrt.measurable.comp measurable_norm).mul
        (measurable_cau 1)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cau_nonneg one_pos y))]
      exact sqrt_abs_div_le y
  refine integrable_cau_scale hη (G := fun a => Real.sqrt |a|) ?_
  refine (h1.const_mul (Real.sqrt η)).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [abs_mul, abs_of_pos hη, Real.sqrt_mul hη.le]
  ring

theorem abs_log_le_sqrt {x : ℝ} (hx : 0 ≤ x) : |Real.log x| ≤ 4 * Real.sqrt x - Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hs := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  rcases abs_cases (Real.log x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem sqrt_abs_sub_le (l a : ℝ) : Real.sqrt |l - a| ≤ Real.sqrt |l| + Real.sqrt |a| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt (abs_nonneg l)
  have h2 := Real.sq_sqrt (abs_nonneg a)
  nlinarith [abs_sub l a, mul_nonneg (Real.sqrt_nonneg |l|) (Real.sqrt_nonneg |a|)]

theorem integral_abs_log_cau_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ,
    ∫ a : ℝ, |Real.log (|l - a|)| * cau η a ≤ C * (1 + Real.sqrt |l|) := by
  set S : ℝ := ∫ a : ℝ, Real.sqrt |a| * cau η a with hS
  have hS0 : 0 ≤ S :=
    integral_nonneg fun a => mul_nonneg (Real.sqrt_nonneg _) (cau_nonneg hη a)
  refine ⟨4 + 4 * S + |Real.log η|, by positivity, fun l => ?_⟩
  have en : ∀ a : ℝ, ‖(a : ℂ) - (l : ℂ)‖ = |l - a| := fun a => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have i1 := (integrable_cau hη).const_mul (4 * Real.sqrt |l|)
  have i2 := (integrable_sqrt_cau hη).const_mul 4
  have i12 : Integrable fun a : ℝ =>
      4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) := i1.add i2
  have i3 := integrable_log_cau hη (l : ℂ)
  have v3 := integral_log_cau hη (l : ℂ)
  simp only [en, Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add] at i3 v3
  have hle : ∫ a : ℝ, |Real.log (|l - a|)| * cau η a ≤
      ∫ a : ℝ, (4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) -
        Real.log |l - a| * cau η a) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a =>
      mul_nonneg (abs_nonneg _) (cau_nonneg hη a)) (i12.sub i3)
      (Filter.Eventually.of_forall fun a => ?_)
    have h1 := abs_log_le_sqrt (abs_nonneg (l - a))
    have h2 := sqrt_abs_sub_le l a
    have h3 : |Real.log (|l - a|)| ≤
        4 * Real.sqrt |l| + 4 * Real.sqrt |a| - Real.log |l - a| := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (cau_nonneg hη a)
    simp only
    linarith
  have hv : ∫ a : ℝ, (4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) -
        Real.log |l - a| * cau η a) =
      4 * Real.sqrt |l| + 4 * S - Real.log (l ^ 2 + η ^ 2) / 2 := by
    rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_cau hη, v3, mul_one]
  have hlog : Real.log η ≤ Real.log (l ^ 2 + η ^ 2) / 2 := by
    have h1 : Real.log (η ^ 2) ≤ Real.log (l ^ 2 + η ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg l])
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hr := Real.sqrt_nonneg |l|
  have ha := neg_abs_le (Real.log η)
  have hp := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS0)
    (abs_nonneg (Real.log η))) hr
  rw [hv] at hle
  nlinarith

theorem integrable_log_sq (s : ℝ) :
    Integrable fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := integrable_logSq_aux s

theorem integral_log_sq (s : ℝ) :
    ∫ v : ℝ, Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = Real.pi * |s| := integral_logSq_aux s

end M14

end

noncomputable section -- Kappa

/-! # The Jensen defect of the pencil `(Z - z) + u (Z - z)ᴴ` -/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

/-- Circle average of `log |det ((Z - z) + u (Z - z)ᴴ)|` minus its value at `u = 0`. -/
def kap (Z : Mat (Fin d)) (z : ℂ) : ℝ :=
  Real.circleAverage (fun u => Real.log ‖((Z - z • (1 : Mat (Fin d))) +
    u • (Z - z • (1 : Mat (Fin d)))ᴴ).det‖) 0 1 - Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖

/-- The polynomial `u ↦ det (M + u N)`. -/
def pol (M N : Mat (Fin d)) : Polynomial ℂ :=
  (M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • N.map Polynomial.C).det

theorem eval_pol (M N : Mat (Fin d)) (u : ℂ) : (pol M N).eval u = (M + u • N).det := by
  unfold pol
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [Polynomial.coe_evalRingHom, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

theorem kap_eq_pol (Z : Mat (Fin d)) (z : ℂ) :
    kap Z z = (pol (Z - z • (1 : Mat (Fin d))) (Z - z • (1 : Mat (Fin d)))ᴴ).logMahlerMeasure -
      Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ := by
  unfold kap
  rw [Polynomial.logMahlerMeasure_def]
  simp only [eval_pol]

/-- `log |p(0)|` from the roots. -/
theorem log_eval_zero {p : Polynomial ℂ} (h : p.eval 0 ≠ 0) :
    Real.log ‖p.eval 0‖ = Real.log ‖p.leadingCoeff‖ +
      (p.roots.map fun a => Real.log ‖a‖).sum := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : ‖p.eval 0‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖a‖).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots 0, norm_mul]
    congr 1
    rw [← normHom_apply, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, zero_sub, normHom_apply, norm_neg]
  have h2 : ∀ x ∈ p.roots.map (fun a => ‖a‖), x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    intro h0
    rw [norm_eq_zero] at h0
    subst h0
    exact h (Polynomial.isRoot_of_mem_roots ha)
  rw [h1, Real.log_mul (by simpa using hp) (Multiset.prod_ne_zero fun h0 => h2 0 h0 rfl),
    Real.log_multiset_prod h2, Multiset.map_map]
  rfl

theorem kap_nonneg (Z : Mat (Fin d)) {z : ℂ} (h : (Z - z • (1 : Mat (Fin d))).det ≠ 0) :
    0 ≤ kap Z z := by
  have h0 : (pol (Z - z • (1 : Mat (Fin d))) (Z - z • (1 : Mat (Fin d)))ᴴ).eval 0 =
      (Z - z • (1 : Mat (Fin d))).det := by simp [eval_pol]
  rw [kap_eq_pol, ← h0, log_eval_zero (h0 ▸ h),
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, add_sub_add_left_eq_sub,
    sub_nonneg]
  exact Multiset.sum_map_le_sum_map _ _ fun a _ => le_max_right _ _

theorem kap_eq_zero (Z : Mat (Fin d)) {z : ℂ}
    (h : ∀ x : Fin d → ℂ, x ≠ 0 → star x ⬝ᵥ (Z - z • (1 : Mat (Fin d))) *ᵥ x ≠ 0) :
    kap Z z = 0 := by
  rw [kap_eq_pol]
  generalize Z - z • (1 : Mat (Fin d)) = M at h
  have hd : M.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact h x hx (by rw [h1, dotProduct_zero])
  have h0 : (pol M Mᴴ).eval 0 = M.det := by simp [eval_pol]
  rw [← h0, log_eval_zero (h0 ▸ hd),
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, add_sub_add_left_eq_sub,
    sub_eq_zero]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  have h2 : (M + r • Mᴴ).det = 0 := by
    rw [← eval_pol]
    exact Polynomial.isRoot_of_mem_roots hr
  obtain ⟨x, hx, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
  have h4 : star x ⬝ᵥ Mᴴ *ᵥ x = star (star x ⬝ᵥ M *ᵥ x) := by
    rw [← star_dotProduct, star_mulVec, dotProduct_mulVec]
  have h5 : star x ⬝ᵥ M *ᵥ x + r * star (star x ⬝ᵥ M *ᵥ x) = 0 := by
    rw [← h4, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← dotProduct_add, ← add_mulVec,
      h3, dotProduct_zero]
  have h6 : ‖r‖ = 1 := by
    have h7 : ‖star x ⬝ᵥ M *ᵥ x‖ = ‖r‖ * ‖star x ⬝ᵥ M *ᵥ x‖ := by
      have h9 := congrArg norm (eq_neg_of_add_eq_zero_left h5)
      rwa [norm_neg, norm_mul, norm_star] at h9
    have h8 : ‖star x ⬝ᵥ M *ᵥ x‖ ≠ 0 := norm_ne_zero_iff.2 (h x hx)
    exact mul_right_cancel₀ h8 (by rw [← h7, one_mul])
  rw [h6]
  simp [Real.posLog]

/-- Circle averages over the unit circle do not change under rotation. -/
theorem circleAverage_rot (f : ℂ → ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    Real.circleAverage (fun u => f (c * u)) 0 1 = Real.circleAverage f 0 1 := by
  rw [Real.circleAverage_eq_integral_add (f := f) c.arg, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : c = Complex.exp (c.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rw [hc] at this
    simpa using this.symm
  have h2 : c * circleMap 0 1 θ = circleMap 0 1 (θ + c.arg) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    nth_rw 1 [h1]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h2]

theorem kap_smul (Z : Mat (Fin d)) {w : ℂ} (hw : w ≠ 0) {z : ℂ}
    (h : (Z - z • (1 : Mat (Fin d))).det ≠ 0) : kap (w • Z) (w * z) = kap Z z := by
  have hM : w • Z - (w * z) • (1 : Mat (Fin d)) = w • (Z - z • (1 : Mat (Fin d))) := by
    rw [smul_sub, smul_smul]
  rw [kap_eq_pol, kap_eq_pol, hM]
  generalize Z - z • (1 : Mat (Fin d)) = M at h
  have hs : star w ≠ 0 := star_ne_zero.2 hw
  set c : ℂ := star w / w with hcdef
  have hc : ‖c‖ = 1 := by
    rw [hcdef, norm_div, norm_star, div_self (norm_ne_zero_iff.2 hw)]
  have hwd : w ^ d ≠ 0 := pow_ne_zero _ hw
  set q : Polynomial ℂ := (pol M Mᴴ).comp (Polynomial.C c * Polynomial.X) with hq
  have hqe : ∀ u, q.eval u = (pol M Mᴴ).eval (c * u) := by
    intro u
    simp [hq]
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hqe 0
    rw [h0] at h1
    simp [eval_pol] at h1
    exact h h1.symm
  have hp : pol (w • M) (w • M)ᴴ = Polynomial.C (w ^ d) * q := by
    refine Polynomial.funext fun u => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hqe, eval_pol, eval_pol, conjTranspose_smul]
    have h1 : w • M + u • star w • Mᴴ = w • (M + (c * u) • Mᴴ) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      rw [hcdef]
      field_simp
    rw [h1, det_smul, Fintype.card_fin]
  have hL : q.logMahlerMeasure = (pol M Mᴴ).logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
    simp only [hqe]
    exact circleAverage_rot (fun u => Real.log ‖(pol M Mᴴ).eval u‖) hc
  rw [hp, Polynomial.logMahlerMeasure_C_mul hwd hq0, hL, det_smul, Fintype.card_fin, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 hwd) (norm_ne_zero_iff.2 h)]
  ring

theorem measurable_kap (Z : Mat (Fin d)) : Measurable (kap Z) := by
  have h1 : Continuous fun p : ℂ × ℝ => ((Z - p.1 • (1 : Mat (Fin d))) +
      circleMap 0 1 p.2 • (Z - p.1 • (1 : Mat (Fin d)))ᴴ).det := by
    have h2 : Continuous fun p : ℂ × ℝ => Z - p.1 • (1 : Mat (Fin d)) :=
      continuous_const.sub (continuous_fst.smul continuous_const)
    have h3 : Continuous fun p : ℂ × ℝ => circleMap 0 1 p.2 :=
      (continuous_circleMap 0 1).comp continuous_snd
    exact (h2.add (h3.smul h2.matrix_conjTranspose)).matrix_det
  have h4 : StronglyMeasurable fun p : ℂ × ℝ => Real.log ‖((Z - p.1 • (1 : Mat (Fin d))) +
      circleMap 0 1 p.2 • (Z - p.1 • (1 : Mat (Fin d)))ᴴ).det‖ :=
    (Real.measurable_log.comp h1.norm.measurable).stronglyMeasurable
  have h5 := (h4.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).measurable
  have h6 : Continuous fun z : ℂ => (Z - z • (1 : Mat (Fin d))).det :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have h7 : Measurable fun z : ℂ => Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ :=
    Real.measurable_log.comp h6.norm.measurable
  have h8 : kap Z = fun z => (2 * Real.pi)⁻¹ * (∫ θ in Ioc 0 (2 * Real.pi),
      Real.log ‖((Z - z • (1 : Mat (Fin d))) +
        circleMap 0 1 θ • (Z - z • (1 : Mat (Fin d)))ᴴ).det‖) -
      Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ := by
    funext z
    unfold kap
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity), smul_eq_mul]
  rw [h8]
  exact (h5.const_mul _).sub h7

theorem integral_cau_one : ∫ y : ℝ, cau 1 y = 1 := by
  have h := circleAverage_eq fun _ => 1
  rw [Real.circleAverage_const] at h
  simpa using h.symm

theorem integrable_cau_one : Integrable (cau 1) :=
  Integrable.of_integral_ne_zero (by rw [integral_cau_one]; exact one_ne_zero)

/-- A nonzero polynomial has almost no real roots. -/
theorem ae_eval_ne {p : Polynomial ℂ} (hp : p ≠ 0) : ∀ᵐ y : ℝ, p.eval (y : ℂ) ≠ 0 := by
  have h1 : {x : ℂ | p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    simpa [hp] using hx
  have h2 : {y : ℝ | p.eval (y : ℂ) = 0}.Finite :=
    h1.preimage Complex.ofReal_injective.injOn
  rw [ae_iff]
  simpa using h2.measure_zero volume

theorem integrable_log_eval {p : Polynomial ℂ} (hp : p ≠ 0) :
    Integrable fun y : ℝ => Real.log ‖p.eval (y : ℂ)‖ * cau 1 y := by
  have key : ∀ s : Multiset ℂ, Integrable fun y : ℝ =>
      Real.log ‖((s.map fun r => Polynomial.X - Polynomial.C r).prod).eval (y : ℂ)‖ * cau 1 y := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      refine ((integrable_log_cau one_pos r).add ih).congr ?_
      have hs : (s.map fun r => Polynomial.X - Polynomial.C r).prod ≠ 0 :=
        (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ =>
          Polynomial.monic_X_sub_C r).ne_zero
      filter_upwards [ae_eval_ne hs, ae_eval_ne (Polynomial.X_sub_C_ne_zero r)] with y h1 h2
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Real.log_mul (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), Pi.add_apply]
      ring
  have hs : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod ≠ 0 :=
    (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r).ne_zero
  refine ((integrable_cau_one.const_mul (Real.log ‖p.leadingCoeff‖)).add (key p.roots)).congr ?_
  filter_upwards [ae_eval_ne hs] with y h1
  have h2 : p.eval (y : ℂ) = p.leadingCoeff *
      ((p.roots.map fun r => Polynomial.X - Polynomial.C r).prod).eval (y : ℂ) := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have h3 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  rw [h2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h1), Pi.add_apply]
  ring

theorem pol_ne_zero {P Q : Mat (Fin d)} (h : (P + Complex.I • Q).det ≠ 0) : pol P Q ≠ 0 := by
  intro h0
  rw [← eval_pol, h0] at h
  simp at h

theorem integrable_line {P Q : Mat (Fin d)} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : (P + Complex.I • Q).det ≠ 0) :
    Integrable fun y : ℝ => Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y := by
  have _ := hP
  have _ := hQ
  have h1 := integrable_log_eval (pol_ne_zero h)
  simpa only [eval_pol] using h1

theorem kap_line {P Q : Mat (Fin d)} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : (P + Complex.I • Q).det ≠ 0) {Z : Mat (Fin d)} {z : ℂ}
    (hZ : Z - z • (1 : Mat (Fin d)) = P + Complex.I • Q) :
    kap Z z = (∫ y : ℝ, Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y) -
      Real.log ‖(P + Complex.I • Q).det‖ := by
  unfold kap
  rw [hZ, circleAverage_eq]
  congr 1
  have hI := integrable_log_cau one_pos (-Complex.I)
  have hJ : ∫ a : ℝ, Real.log ‖(a : ℂ) - -Complex.I‖ * cau 1 a = Real.log 2 := by
    rw [integral_log_cau one_pos]
    have : ((-Complex.I).re ^ 2 + (|(-Complex.I).im| + 1) ^ 2 : ℝ) = 2 ^ 2 := by
      simp
      norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have hK : ∀ᵐ y : ℝ, Real.log ‖(P + Complex.I • Q + ((1 + y * Complex.I) / (1 - y * Complex.I)) •
      (P + Complex.I • Q)ᴴ).det‖ * cau 1 y =
      d * (Real.log 2 * cau 1 y - Real.log ‖(y : ℂ) - -Complex.I‖ * cau 1 y) +
        Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y := by
    filter_upwards [ae_eval_ne (pol_ne_zero h)] with y hy
    rw [eval_pol] at hy
    have h1 : (1 - y * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have h2 : (P + Complex.I • Q)ᴴ = P - Complex.I • Q := by
      rw [conjTranspose_add, conjTranspose_smul, hP.eq, hQ.eq, sub_eq_add_neg, ← neg_smul]
      simp
    have h3 : P + Complex.I • Q + ((1 + y * Complex.I) / (1 - y * Complex.I)) •
        (P + Complex.I • Q)ᴴ = (2 / (1 - y * Complex.I)) • (P + (y : ℂ) • Q) := by
      rw [h2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
      linear_combination (-2 * y * Q i j) * Complex.I_sq
    have h4 : ‖(1 - y * Complex.I : ℂ)‖ = ‖(y : ℂ) - -Complex.I‖ := by
      have : (y : ℂ) - -Complex.I = Complex.I * (1 - y * Complex.I) := by
        linear_combination (y : ℂ) * Complex.I_sq
      rw [this, norm_mul, Complex.norm_I, one_mul]
    have h5 : (2 / (1 - y * Complex.I) : ℂ) ≠ 0 := div_ne_zero two_ne_zero h1
    rw [h3, det_smul, Fintype.card_fin, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 h5)) (norm_ne_zero_iff.2 hy), Real.log_pow,
      norm_div, Real.log_div (by simp) (norm_ne_zero_iff.2 h1), h4, Complex.norm_ofNat]
    ring
  have hD : Integrable fun y : ℝ =>
      (d : ℝ) * (Real.log 2 * cau 1 y - Real.log ‖(y : ℂ) - -Complex.I‖ * cau 1 y) :=
    ((integrable_cau_one.const_mul _).sub hI).const_mul _
  rw [integral_congr_ae hK, integral_add hD
    (integrable_line hP hQ h), integral_const_mul, integral_sub (integrable_cau_one.const_mul _) hI,
    integral_const_mul, hJ, integral_cau_one]
  ring

theorem norm_det_eq_roots (Z : Mat (Fin d)) (z : ℂ) :
    ‖(Z - z • (1 : Mat (Fin d))).det‖ = (Z.charpoly.roots.map fun r => ‖z - r‖).prod := by
  have h1 : ‖(Z - z • (1 : Mat (Fin d))).det‖ = ‖Z.charpoly.eval z‖ := by
    have h2 : Z - z • (1 : Mat (Fin d)) = -(Matrix.scalar (Fin d) z - Z) := by
      rw [neg_sub, smul_one_eq_diagonal]
      rfl
    rw [eval_charpoly, h2, det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [h1, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (charpoly_monic Z),
    ← normHom_apply, map_multiset_prod, Multiset.map_map]
  rfl

end M14

end

noncomputable section -- KapCau

/-! # The Cauchy average of the Jensen defect along a horizontal line -/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

theorem sub_herm {B : Mat (Fin d)} (hB : B.IsHermitian) (b : ℝ) :
    (B - (b : ℂ) • (1 : Mat (Fin d))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, hB.eq]
  simp

theorem kc_cau_nonneg {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 ≤ cau η y := by
  unfold cau
  positivity

theorem kc_measurable_cau (η : ℝ) : Measurable (cau η) := by
  unfold cau
  fun_prop

theorem kc_integrable_cau_one : Integrable (cau 1) := by
  have h := integrable_inv_one_add_sq.const_mul (Real.pi⁻¹)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  have h1 : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (y ^ 2 + 1 ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 := Real.pi_ne_zero
  simp only [cau]
  field_simp
  ring

theorem kc_norm (l a : ℝ) : ‖(a : ℂ) - (l : ℂ)‖ = |l - a| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem kc_integrable_real {η : ℝ} (hη : 0 < η) (l : ℝ) :
    Integrable fun a : ℝ => Real.log |l - a| * cau η a := by
  simpa only [kc_norm] using integrable_log_cau hη (l : ℂ)

theorem kc_integral_real {η : ℝ} (hη : 0 < η) (l : ℝ) :
    ∫ a : ℝ, Real.log |l - a| * cau η a = Real.log (l ^ 2 + η ^ 2) / 2 := by
  have h := integral_log_cau hη (l : ℂ)
  simp only [kc_norm] at h
  simpa using h

/-- The kernel `log |l y - a|` is integrable for the product of two Cauchy laws. -/
theorem kc_integrable_prod {η : ℝ} (hη : 0 < η) {l : ℝ → ℝ} (hl : Continuous l) {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hb : ∀ y, |l y| ≤ c + c' * |y|) :
    Integrable (fun p : ℝ × ℝ => Real.log |l p.2 - p.1| * cau η p.1 * cau 1 p.2)
      (volume.prod volume) := by
  have hm : Measurable fun p : ℝ × ℝ => Real.log |l p.2 - p.1| * cau η p.1 * cau 1 p.2 := by
    have h1 : Measurable fun p : ℝ × ℝ => |l p.2 - p.1| := by
      have : Continuous fun p : ℝ × ℝ => |l p.2 - p.1| := by fun_prop
      exact this.measurable
    exact ((Real.measurable_log.comp h1).mul ((kc_measurable_cau η).comp measurable_fst)).mul
      ((kc_measurable_cau 1).comp measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => (kc_integrable_real hη (l y)).mul_const (cau 1 y),
    ?_⟩
  obtain ⟨C, hC, hCb⟩ := integral_abs_log_cau_le hη
  have hdom : Integrable fun y : ℝ =>
      C * (1 + Real.sqrt c) * cau 1 y + C * Real.sqrt c' * (Real.sqrt |y| * cau 1 y) :=
    (kc_integrable_cau_one.const_mul _).add ((integrable_sqrt_cau one_pos).const_mul _)
  refine hdom.mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hq := kc_cau_nonneg one_pos y
  have e : ∫ a : ℝ, ‖Real.log |l y - a| * cau η a * cau 1 y‖ =
      (∫ a : ℝ, |Real.log (|l y - a|)| * cau η a) * cau 1 y := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq, abs_of_nonneg (kc_cau_nonneg hη a)]
  have hs : Real.sqrt |l y| ≤ Real.sqrt c + Real.sqrt c' * Real.sqrt |y| := by
    rw [← Real.sqrt_mul hc']
    refine (Real.sqrt_le_sqrt (hb y)).trans ?_
    have h1 := Real.sq_sqrt hc
    have h2 : Real.sqrt (c' * |y|) ^ 2 = c' * |y| := Real.sq_sqrt (by positivity)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (c' * |y|))]
  change ‖∫ a : ℝ, ‖Real.log |l y - a| * cau η a * cau 1 y‖‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e]
  calc _ ≤ C * (1 + Real.sqrt |l y|) * cau 1 y := mul_le_mul_of_nonneg_right (hCb _) hq
    _ ≤ C * (1 + (Real.sqrt c + Real.sqrt c' * Real.sqrt |y|)) * cau 1 y := by gcongr
    _ = _ := by ring

/-- The eigenvalues of `A + y S` grow at most linearly in `y`. -/
theorem kc_bound {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) :
    ∃ c c' : ℝ, 0 ≤ c ∧ 0 ≤ c' ∧
      ∀ i y, |(pencil_herm hA hS 1 y).eigenvalues i| ≤ c + c' * |y| := by
  obtain ⟨c, hc, h1⟩ := exists_formIn A
  obtain ⟨c', hc', h2⟩ := exists_formIn S
  refine ⟨c, c', hc.le, hc'.le, fun i y => abs_le.2 ?_⟩
  have h : FormIn (pencil A S 1 y) (-(c + c' * |y|)) (c + c' * |y|) := by
    intro x
    obtain ⟨p1, p2⟩ := h1 x
    obtain ⟨q1, q2⟩ := h2 x
    have e : (star x ⬝ᵥ pencil A S 1 y *ᵥ x).re =
        (star x ⬝ᵥ A *ᵥ x).re + y * (star x ⬝ᵥ S *ᵥ x).re := by
      unfold pencil
      rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
        dotProduct_smul]
      simp
    have hq : |y * (star x ⬝ᵥ S *ᵥ x).re| ≤ |y| * (c' * (star x ⬝ᵥ x).re) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, q2⟩) (abs_nonneg y)
    obtain ⟨r1, r2⟩ := abs_le.1 hq
    rw [e]
    constructor <;> nlinarith
  exact FormIn.eigenvalues_mem _ h i

/-- The Cauchy average of a finite sum of logarithms along the line of height `b`. -/
theorem kc_roots {η : ℝ} (hη : 0 < η) (b : ℝ) (m : Multiset ℂ) :
    (Integrable fun a : ℝ =>
      (m.map fun r => Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a) ∧
    ∫ a : ℝ, (m.map fun r => Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a =
      (m.map fun z => Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ∀ a : ℝ, (a + b * Complex.I : ℂ) - r = a - (r - b * Complex.I) := fun a => by ring
    have g1 := integrable_log_cau hη (r - b * Complex.I)
    have g2 := integral_log_cau hη (r - b * Complex.I)
    simp only [← e] at g1 g2
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    refine ⟨g1.add h1, ?_⟩
    rw [integral_add g1 h1, h2, g2]
    simp

theorem kc_log_prod (m : Multiset ℂ) (z : ℂ) (h : ∀ r ∈ m, z ≠ r) :
    (m.map fun r => ‖z - r‖).prod ≠ 0 ∧
    Real.log (m.map fun r => ‖z - r‖).prod = (m.map fun r => Real.log ‖z - r‖).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (Multiset.mem_cons_of_mem hs)
    have h3 : ‖z - r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h r (Multiset.mem_cons_self r m)))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    exact ⟨mul_ne_zero h3 h1, by rw [Real.log_mul h3 h1, h2]⟩

theorem kc_ae_ne (m : Multiset ℂ) (b : ℝ) :
    ∀ᵐ a : ℝ, ∀ r ∈ m, (a + b * Complex.I : ℂ) ≠ r := by
  have hf : ((fun z : ℂ => z.re) '' (m.toFinset : Set ℂ)).Finite :=
    m.toFinset.finite_toSet.image _
  filter_upwards [hf.countable.ae_notMem volume] with a ha r hr h
  exact ha ⟨r, by simpa using hr, by rw [← h]; simp⟩

/-- For almost every `a` the Jensen defect is a sum over the eigenvalues, integrated over the line,
minus a sum over the roots. -/
theorem kc_ae {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) (η : ℝ) :
    ∀ᵐ a : ℝ, (∫ y : ℝ, ∑ i, Real.log |(pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i - a| *
        cau η a * cau 1 y) -
      ((A + Complex.I • B).charpoly.roots.map fun r =>
        Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a =
      kap (A + Complex.I • B) (a + b * Complex.I) * cau η a := by
  have hae : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ i,
      (pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i ≠ a := by
    rw [Measure.ae_ae_comm]
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [ae_all_iff]
      intro i
      filter_upwards [Measure.ae_ne volume
        ((pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i)] with a ha h
      exact ha h.symm
    · simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have hc := continuous_eigenvalues' hA (sub_herm hB b) 1 i
      exact (isOpen_ne_fun (hc.comp continuous_snd) continuous_fst).measurableSet
  filter_upwards [hae, kc_ae_ne (A + Complex.I • B).charpoly.roots b] with a h1 h2
  obtain ⟨g1, g2⟩ := kc_log_prod _ _ h2
  rw [← norm_det_eq_roots] at g1 g2
  have hZ : A + Complex.I • B - (a + b * Complex.I : ℂ) • (1 : Mat (Fin d)) =
      (A - (a : ℂ) • 1) + Complex.I • (B - (b : ℂ) • 1) := by module
  have hdet : ((A - (a : ℂ) • (1 : Mat (Fin d))) + Complex.I • (B - (b : ℂ) • 1)).det ≠ 0 := by
    rw [← hZ]
    exact norm_ne_zero_iff.1 g1
  rw [kap_line (sub_herm hA a) (sub_herm hB b) hdet hZ, ← hZ, g2, sub_mul, ← integral_mul_const]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h1] with y hy
  have hp : (A - (a : ℂ) • (1 : Mat (Fin d))) + (y : ℂ) • (B - (b : ℂ) • 1) =
      pencil A (B - (b : ℂ) • 1) 1 y - (a : ℂ) • 1 := by
    unfold pencil
    rw [Complex.ofReal_one]
    module
  rw [hp, norm_det_sub (pencil_herm hA (sub_herm hB b) 1 y), Real.log_prod
    (fun i _ => abs_ne_zero.2 (sub_ne_zero.2 (hy i))), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem kc_integrable_sum {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ => ∑ i, Real.log |(pencil_herm hA hS 1 p.2).eigenvalues i - p.1| *
        cau η p.1 * cau 1 p.2) (volume.prod volume) := by
  obtain ⟨c, c', hc, hc', h⟩ := kc_bound hA hS
  exact integrable_finsetSum _ fun i _ =>
    kc_integrable_prod hη (continuous_eigenvalues' hA hS 1 i) hc hc' (h i)

theorem integrable_kap_cau {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    Integrable fun a : ℝ => kap (A + Complex.I • B) (a + b * Complex.I) * cau η a :=
  ((kc_integrable_sum hA (sub_herm hB b) hη).integral_prod_left.sub
    (kc_roots hη b _).1).congr (kc_ae hA hB b η)

theorem integral_kap_cau {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) * cau η a =
      (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
        * cau 1 y) -
      ((A + Complex.I • B).charpoly.roots.map fun z =>
        Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum := by
  have hF := kc_integrable_sum hA (sub_herm hB b) hη
  rw [← integral_congr_ae (kc_ae hA hB b η),
    integral_sub hF.integral_prod_left (kc_roots hη b _).1, (kc_roots hη b _).2]
  congr 1
  rw [integral_integral_swap (f := fun a y => ∑ i,
    Real.log |(pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i - a| * cau η a * cau 1 y) hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_finsetSum _ fun i _ => (kc_integrable_real hη _).mul_const _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, kc_integral_real hη]

end M14

end

noncomputable section -- MarginalA

/-! # Marginal, part A: the eigenvalue term as the width goes to infinity -/

open Matrix MeasureTheory Set Filter Topology

namespace M14

variable {d : ℕ}

/-- `log (1 + x ^ 2) / 2`. -/
def mgG (x : ℝ) : ℝ := Real.log (1 + x ^ 2) / 2

theorem mgG_nonneg (x : ℝ) : 0 ≤ mgG x :=
  div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg x])) (by norm_num)

theorem mgG_continuous : Continuous mgG :=
  (Continuous.log (by fun_prop) fun x => by positivity).div_const 2

theorem mgG_le_add (x y : ℝ) : mgG x ≤ mgG y + |x - y| := by
  have ht := abs_nonneg (x - y)
  have hy := abs_nonneg y
  have h1 : |x| ≤ |y| + |x - y| := by
    have := abs_add_le y (x - y)
    rwa [add_sub_cancel] at this
  have h2 : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h1 2
  have h3 : 1 + x ^ 2 ≤ (1 + y ^ 2) * (1 + |x - y|) ^ 2 := by
    have h4 : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    have h5 := mul_le_mul_of_nonneg_right h4 ht
    have h6 : 0 ≤ y ^ 2 * |x - y| ^ 2 := by positivity
    nlinarith [sq_abs y]
  have h4 : Real.log (1 + x ^ 2) ≤ Real.log (1 + y ^ 2) + 2 * Real.log (1 + |x - y|) := by
    have h5 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    exact_mod_cast h5
  have h5 : Real.log (1 + |x - y|) ≤ |x - y| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |x - y| by positivity)
    linarith
  unfold mgG
  linarith

theorem mgG_lip (x y : ℝ) : |mgG x - mgG y| ≤ |x - y| := by
  have h1 := mgG_le_add x y
  have h2 := mgG_le_add y x
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

theorem mgG_split {z p q : ℝ} (h : |z| ≤ p + q) :
    mgG z ≤ 2 * p ^ 2 + Real.log (1 + (2 * q) ^ 2) / 2 := by
  have h2 : z ^ 2 ≤ (p + q) ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) h 2
  have h3 : 1 + z ^ 2 ≤ (1 + (2 * p) ^ 2) * (1 + (2 * q) ^ 2) := by
    have h6 : 0 ≤ p ^ 2 * q ^ 2 := by positivity
    nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity)] at h4
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + (2 * p) ^ 2 by positivity)
  unfold mgG
  linarith

theorem mg_form (A S : Mat (Fin d)) (y : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A S 1 y *ᵥ x).re =
      (star x ⬝ᵥ A *ᵥ x).re + y * (star x ⬝ᵥ S *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

theorem mg_form' (S : Mat (Fin d)) (y : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((y : ℂ) • S) *ᵥ x).re = y * (star x ⬝ᵥ S *ᵥ x).re := by
  rw [smul_mulVec, dotProduct_smul]
  simp

theorem mg_norm_nonneg (x : Fin d → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have h : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
    simp [dotProduct, Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  positivity

theorem mg_eig_abs {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c c' : ℝ}
    (h1 : FormIn A (-c) c) (h2 : FormIn S (-c') c') (y : ℝ) (i : Fin d) :
    |(pencil_herm hA hS 1 y).eigenvalues i| ≤ c + c' * |y| := by
  have h : FormIn (pencil A S 1 y) (-(c + c' * |y|)) (c + c' * |y|) := by
    intro x
    rw [mg_form]
    have h3 := h1 x
    have h4 := h2 x
    have h5 : |y * (star x ⬝ᵥ S *ᵥ x).re| ≤ |y| * (c' * (star x ⬝ᵥ x).re) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg y)
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2]
    have h6 := abs_le.1 h5
    constructor <;> nlinarith [h3.1, h3.2, h6.1, h6.2]
  exact abs_le.2 (FormIn.eigenvalues_mem _ h i)

theorem mg_eig_diff {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c : ℝ}
    (h1 : FormIn A (-c) c) (y : ℝ) (hy : ((y : ℂ) • S).IsHermitian) (i : Fin d) :
    |(pencil_herm hA hS 1 y).eigenvalues i - hy.eigenvalues i| ≤ c := by
  have h2 : (pencil_herm hA hS 1 y).eigenvalues i ≤ hy.eigenvalues i + c := by
    refine weyl _ _ (fun x => ?_) i
    rw [mg_form, mg_form']
    linarith [(h1 x).2]
  have h3 : hy.eigenvalues i ≤ (pencil_herm hA hS 1 y).eigenvalues i + c := by
    refine weyl _ _ (fun x => ?_) i
    rw [mg_form, mg_form']
    linarith [(h1 x).1]
  rw [abs_le]
  constructor <;> linarith

/-- The rescaled integrand of the eigenvalue term. -/
def mgF {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) (η v : ℝ) : ℝ :=
  (∑ i, mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η)) * (η ^ 2 / (η ^ 2 * v ^ 2 + 1))

/-- The dominating function. -/
def mgD (d : ℕ) (c c' v : ℝ) : ℝ :=
  d * (2 * c ^ 2 * (1 + v ^ 2)⁻¹ + Real.log (1 + (v * (2 * c')) ^ 2) / (2 * v ^ 2))

theorem mgD_integrable (d : ℕ) (c c' : ℝ) : Integrable (mgD d c c') :=
  ((integrable_inv_one_add_sq.const_mul (2 * c ^ 2)).add (integrable_log_sq (2 * c'))).const_mul _

theorem mgF_continuous {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) (η : ℝ) :
    Continuous (mgF hA hS η) := by
  unfold mgF
  refine Continuous.mul (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact mgG_continuous.comp (((continuous_eigenvalues' hA hS 1 i).comp
      (continuous_const.mul continuous_id)).div_const η)
  · exact continuous_const.div (by fun_prop) fun v => by positivity

theorem mgF_bound {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c c' : ℝ}
    (h1 : FormIn A (-c) c) (h2 : FormIn S (-c') c') {η v : ℝ} (hη : 1 ≤ η) (hv : v ≠ 0) :
    ‖mgF hA hS η v‖ ≤ mgD d c c' v := by
  have h0 : 0 < η := by linarith
  have hv2 : 0 < v ^ 2 := by positivity
  have hw : 0 ≤ η ^ 2 / (η ^ 2 * v ^ 2 + 1) := by positivity
  have hs : 0 ≤ ∑ i, mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) :=
    Finset.sum_nonneg fun i _ => mgG_nonneg _
  unfold mgF mgD
  rw [Real.norm_of_nonneg (mul_nonneg hs hw), Finset.sum_mul]
  have key : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) * (η ^ 2 / (η ^ 2 * v ^ 2 + 1)) ≤
        2 * c ^ 2 * (1 + v ^ 2)⁻¹ + Real.log (1 + (v * (2 * c')) ^ 2) / (2 * v ^ 2) := by
    intro i _
    have h3 : |(pencil_herm hA hS 1 (η * v)).eigenvalues i / η| ≤ c / η + c' * |v| := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      refine (mg_eig_abs hA hS h1 h2 (η * v) i).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos h0]
      field_simp
    have h4 := mgG_split h3
    have h5 : (2 * (c' * |v|)) ^ 2 = (v * (2 * c')) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [h5] at h4
    have hl : 0 ≤ Real.log (1 + (v * (2 * c')) ^ 2) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (v * (2 * c'))])
    refine (mul_le_mul_of_nonneg_right h4 hw).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have h6 : 2 * (c / η) ^ 2 * (η ^ 2 / (η ^ 2 * v ^ 2 + 1)) =
          2 * c ^ 2 * (η ^ 2 * v ^ 2 + 1)⁻¹ := by
        field_simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine inv_anti₀ (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hη : 1 ≤ η ^ 2) hv2.le]
    · have h6 : η ^ 2 / (η ^ 2 * v ^ 2 + 1) ≤ 1 / v ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hv2]
        linarith
      calc _ ≤ Real.log (1 + (v * (2 * c')) ^ 2) / 2 * (1 / v ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by field_simp
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mg_ae_ne : ∀ᵐ v : ℝ, v ≠ 0 := by
  rw [ae_iff]
  simp

theorem mgF_integrable {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {η : ℝ}
    (hη : 1 ≤ η) : Integrable (mgF hA hS η) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  obtain ⟨c', -, h2⟩ := exists_formIn S
  refine (mgD_integrable d c c').mono' (mgF_continuous hA hS η).aestronglyMeasurable ?_
  filter_upwards [mg_ae_ne] with v hv
  exact mgF_bound hA hS h1 h2 hη hv

theorem mgF_tendsto {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {v : ℝ}
    (hv : v ≠ 0) : Tendsto (fun η => mgF hA hS η v) atTop
      (𝓝 (∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2))) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  have hlim : (∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2)) =
      (∑ i, mgG (v * hS.eigenvalues i)) * (1 / v ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mgG
    field_simp
  rw [hlim]
  have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine Tendsto.mul ?_ ?_
  · have h3 : Tendsto (fun η : ℝ => (d : ℝ) * c * η⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul ((d : ℝ) * c)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hy : (((η * v : ℝ) : ℂ) • S).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, hS.eq]
      simp
    have h4 := sum_eigenvalues_smul hS (η * v) hy fun x => mgG (x / η)
    have h5 : ∑ i, mgG (v * hS.eigenvalues i) = ∑ i, mgG (hy.eigenvalues i / η) := by
      rw [h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      field_simp
    rw [h5, Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) - mgG (hy.eigenvalues i / η)| ≤
          c * η⁻¹ := by
      intro i _
      refine (mgG_lip _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hη, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mg_eig_diff hA hS h1 _ hy i) (by positivity)
    refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have h3 : Tendsto (fun η : ℝ => 1 / (v ^ 2 + η⁻¹ ^ 2)) atTop (𝓝 (1 / v ^ 2)) := by
      have h4 : Tendsto (fun η : ℝ => v ^ 2 + η⁻¹ ^ 2) atTop (𝓝 (v ^ 2)) := by
        simpa using (hinv.pow 2).const_add (v ^ 2)
      exact tendsto_const_nhds.div h4 (by positivity)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    field_simp

/-- The limit of the eigenvalue term. -/
theorem mgF_integral_tendsto {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) :
    Tendsto (fun η => ∫ v, mgF hA hS η v) atTop (𝓝 (Real.pi * ∑ i, |hS.eigenvalues i|)) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  obtain ⟨c', -, h2⟩ := exists_formIn S
  have h3 : Real.pi * ∑ i, |hS.eigenvalues i| =
      ∫ v : ℝ, ∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2) := by
    rw [integral_finsetSum _ fun i _ => integrable_log_sq _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (integral_log_sq _).symm
  rw [h3]
  refine tendsto_integral_filter_of_dominated_convergence (mgD d c c')
    (Eventually.of_forall fun η => (mgF_continuous hA hS η).aestronglyMeasurable) ?_
    (mgD_integrable d c c') ?_
  · filter_upwards [eventually_ge_atTop 1] with η hη
    filter_upwards [mg_ae_ne] with v hv
    exact mgF_bound hA hS h1 h2 hη hv
  · filter_upwards [mg_ae_ne] with v hv
    exact mgF_tendsto hA hS hv

end M14

end

noncomputable section -- Marginal

/-! # The marginal of the Jensen defect on a horizontal line -/

open Matrix MeasureTheory Set Filter Topology
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- The defect vanishes when the real part is outside the range of the form of `A`. -/
theorem mg_kap_zero {A B : Mat (Fin d)} (hB : B.IsHermitian) (b : ℝ) {c a : ℝ}
    (h1 : FormIn A (-c) c) (ha : c < |a|) :
    kap (A + Complex.I • B) (a + b * Complex.I) = 0 := by
  refine kap_eq_zero _ fun x hx h0 => ?_
  have hn : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have hBi : (star x ⬝ᵥ B *ᵥ x).im = 0 := hB.im_star_dotProduct_mulVec_self x
  have h2 := h1 x
  rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_smul] at h0
  generalize star x ⬝ᵥ A *ᵥ x = p at *
  generalize star x ⬝ᵥ B *ᵥ x = q at *
  generalize star x ⬝ᵥ x = n at *
  obtain ⟨hn1, hn2⟩ := Complex.lt_def.1 hn
  have h3 := congrArg Complex.re h0
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, hBi] at h3 hn1 hn2
  rw [← hn2] at h3
  have h4 : p.re = a * n.re := by linarith
  rcases lt_abs.1 ha with h | h
  · nlinarith [h2.1, h2.2, mul_pos (sub_pos.2 h) hn1]
  · nlinarith [h2.1, h2.2, mul_pos (sub_pos.2 h) hn1]

theorem integrable_marginal {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) :
    Integrable fun a : ℝ => kap (A + Complex.I • B) (a + b * Complex.I) := by
  obtain ⟨c, hc, h1⟩ := exists_formIn A
  have h2 := ((integrable_kap_cau hA hB b one_pos).norm).const_mul (Real.pi * (c ^ 2 + 1))
  refine h2.mono' ?_ (Eventually.of_forall fun a => ?_)
  · exact ((measurable_kap _).comp (by fun_prop)).aestronglyMeasurable
  · rcases lt_or_ge c |a| with h | h
    · rw [mg_kap_zero hB b h1 h]
      simp
    · have h3 : a ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg a) h 2
      have hpi := Real.pi_pos
      have h4 : 1 ≤ Real.pi * (c ^ 2 + 1) * cau 1 a := by
        unfold cau
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      have h5 : 0 ≤ cau 1 a := by
        unfold cau
        positivity
      rw [norm_mul, Real.norm_of_nonneg h5]
      nlinarith [norm_nonneg (kap (A + Complex.I • B) (a + b * Complex.I))]

/-- The kernel of width `η`, rescaled to height one, tends to one. -/
theorem mg_phi_tendsto {k : ℝ → ℝ} (hk : Integrable k) :
    Tendsto (fun η : ℝ => Real.pi * η * ∫ a, k a * cau η a) atTop (𝓝 (∫ a, k a)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun η : ℝ => ∫ a, k a * (η ^ 2 / (a ^ 2 + η ^ 2))) atTop (𝓝 (∫ a, k a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖k a‖) ?_ ?_ hk.norm ?_
    · refine Eventually.of_forall fun η => hk.aestronglyMeasurable.mul ?_
      exact (by fun_prop : Measurable fun a : ℝ => η ^ 2 / (a ^ 2 + η ^ 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun η => Eventually.of_forall fun a => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg a]) (by positivity)
    · refine Eventually.of_forall fun a => ?_
      have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 : Tendsto (fun η : ℝ => k a * (1 / (1 + (a * η⁻¹) ^ 2))) atTop (𝓝 (k a)) := by
        have h3 : Tendsto (fun η : ℝ => 1 + (a * η⁻¹) ^ 2) atTop (𝓝 1) := by
          simpa using ((hinv.const_mul a).pow 2).const_add 1
        simpa using (h3.inv₀ one_ne_zero).const_mul (k a)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with η hη
      congr 1
      field_simp
      ring
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [cau]
  field_simp

/-- The limit of one root term. -/
theorem mg_root_tendsto (x q : ℝ) :
    Tendsto (fun η : ℝ => η * (Real.log ((x / η) ^ 2 + (q / η + 1) ^ 2) / 2)) atTop (𝓝 q) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log ((x * t) ^ 2 + (q * t + 1) ^ 2) / 2) q 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x * t) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul x
    have h3 : HasDerivAt (fun t : ℝ => q * t + 1) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q).add_const 1
    have h4 := (((h2.fun_pow 2).fun_add (h3.fun_pow 2)).log (by norm_num)).div_const 2
    refine h4.congr_deriv ?_
    norm_num
  have h5 := h1.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  refine h5.congr fun η => ?_
  simp [div_eq_mul_inv]

theorem mg_root_log (x : ℝ) {q η : ℝ} (hq : 0 ≤ q) (hη : 0 < η) :
    Real.log (x ^ 2 + (q + η) ^ 2) / 2 =
      Real.log ((x / η) ^ 2 + (q / η + 1) ^ 2) / 2 + Real.log η := by
  have h1 : x ^ 2 + (q + η) ^ 2 = ((x / η) ^ 2 + (q / η + 1) ^ 2) * η ^ 2 := by
    field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem mg_eig_log (x : ℝ) {η : ℝ} (hη : 0 < η) :
    Real.log (x ^ 2 + η ^ 2) / 2 = mgG (x / η) + Real.log η := by
  have h1 : x ^ 2 + η ^ 2 = (1 + (x / η) ^ 2) * η ^ 2 := by
    field_simp
    ring
  unfold mgG
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem mg_cau_eq (y : ℝ) : cau 1 y = Real.pi⁻¹ * (1 + y ^ 2)⁻¹ := by
  have hpi := Real.pi_pos
  unfold cau
  field_simp
  ring

theorem mg_cau_integrable : Integrable (cau 1) := by
  rw [funext mg_cau_eq]
  exact integrable_inv_one_add_sq.const_mul _

theorem mg_cau_integral : ∫ y, cau 1 y = 1 := by
  rw [funext mg_cau_eq, integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_ne_zero

/-- The eigenvalue term, rescaled. -/
theorem mg_eig_term {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {η : ℝ}
    (hη : 1 ≤ η) :
    Real.pi * η * (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
      * cau 1 y) = (∫ v, mgF hA hS η v) + Real.pi * η * (d * Real.log η) := by
  have h0 : 0 < η := by linarith
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun y =>
    (∑ i, mgG ((pencil_herm hA hS 1 y).eigenvalues i / η)) * cau 1 y with hg
  have h1 : mgF hA hS η = fun v => Real.pi * η ^ 2 * g (η * v) := by
    funext v
    simp only [mgF, hg, cau]
    field_simp
  have h2 : Integrable g := by
    have h3 := mgF_integrable hA hS hη
    rw [h1] at h3
    have h4 := h3.const_mul (Real.pi * η ^ 2)⁻¹
    rw [← integrable_comp_mul_left_iff g h0.ne']
    refine h4.congr (Eventually.of_forall fun v => ?_)
    simp only
    field_simp
  have h3 : (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
      * cau 1 y) = (∫ y, g y) + d * Real.log η := by
    have h4 : ∀ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
        * cau 1 y = g y + d * Real.log η * cau 1 y := by
      intro y
      simp only [hg]
      rw [← add_mul, Finset.sum_congr rfl fun i _ => mg_eig_log _ h0, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [funext h4, integral_add h2 (mg_cau_integrable.const_mul _), integral_const_mul,
      mg_cau_integral, mul_one]
  rw [h3, h1, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 h0),
    smul_eq_mul]
  field_simp

/-- The root term, rescaled. -/
theorem mg_root_term (Z : Mat (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    (Z.charpoly.roots.map fun z => Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum =
      (Z.charpoly.roots.map fun z =>
        Real.log ((z.re / η) ^ 2 + (|z.im - b| / η + 1) ^ 2) / 2).sum + d * Real.log η := by
  have hcard : Z.charpoly.roots.card = d := by
    rw [← (IsAlgClosed.splits Z.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  rw [Multiset.map_congr rfl fun z _ => mg_root_log z.re (abs_nonneg (z.im - b)) hη,
    Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul]

theorem integral_marginal {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) :
    ∫ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) =
      Real.pi * (∑ i, |hB.eigenvalues i - b| -
        ((A + Complex.I • B).charpoly.roots.map fun z => |z.im - b|).sum) := by
  have h1 := mg_phi_tendsto (integrable_marginal hA hB b)
  have h2 := mgF_integral_tendsto hA (sub_herm hB b)
  rw [sum_eigenvalues_sub hB b (sub_herm hB b) fun x => |x|] at h2
  have h3 := tendsto_multiset_sum (A + Complex.I • B).charpoly.roots
    fun z _ => mg_root_tendsto z.re |z.im - b|
  have h4 := h2.sub (h3.const_mul Real.pi)
  rw [← mul_sub] at h4
  refine tendsto_nhds_unique h1 (h4.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with η hη
  have h0 : 0 < η := by linarith
  rw [integral_kap_cau hA hB b h0, mul_sub, mg_eig_term hA (sub_herm hB b) hη,
    mg_root_term _ b h0, Multiset.sum_map_mul_left]
  ring

end M14

end

noncomputable section -- VerticalA

/-! # Helpers for `Vertical`: the support of the defect and a one-variable integral -/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

/-- The squared length of a nonzero vector is positive. -/
theorem vert_sq_pos {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  open scoped ComplexOrder in
  have h : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  exact (Complex.pos_iff.1 h).1

/-- A zero of the form of `A + i B - z` gives the real and the imaginary part of `z`. -/
theorem vert_form_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ}
    {x : Fin d → ℂ}
    (h : star x ⬝ᵥ (A + Complex.I • B - z • (1 : Mat (Fin d))) *ᵥ x = 0) :
    (star x ⬝ᵥ A *ᵥ x).re = z.re * (star x ⬝ᵥ x).re ∧
      (star x ⬝ᵥ B *ᵥ x).re = z.im * (star x ⬝ᵥ x).re := by
  have a : (star x ⬝ᵥ A *ᵥ x).im = 0 := hA.im_star_dotProduct_mulVec_self x
  have b : (star x ⬝ᵥ B *ᵥ x).im = 0 := hB.im_star_dotProduct_mulVec_self x
  have c : (star x ⬝ᵥ x).im = 0 := by
    have := (Matrix.isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self x
    rwa [one_mulVec] at this
  rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
    a, b, c] at h1 h2
  constructor <;> linarith

/-- If the form of `A + i B - z` has a zero then `z` lies in the box of the forms. -/
theorem vert_box_of_form_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ}
    {x : Fin d → ℂ} (hx : x ≠ 0)
    (h : star x ⬝ᵥ (A + Complex.I • B - z • (1 : Mat (Fin d))) *ᵥ x = 0) :
    (∀ lo hi : ℝ, FormIn A lo hi → z.re ∈ Icc lo hi) ∧
      (∀ lo hi : ℝ, FormIn B lo hi → z.im ∈ Icc lo hi) := by
  obtain ⟨h1, h2⟩ := vert_form_zero hA hB h
  have hp := vert_sq_pos hx
  constructor
  · intro lo hi hf
    have := hf x
    rw [h1] at this
    exact ⟨le_of_mul_le_mul_right this.1 hp, le_of_mul_le_mul_right this.2 hp⟩
  · intro lo hi hf
    have := hf x
    rw [h2] at this
    exact ⟨le_of_mul_le_mul_right this.1 hp, le_of_mul_le_mul_right this.2 hp⟩

theorem kap_zero_im {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {z : ℂ} (hz : z.im ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_eq_zero _ fun _ hx h0 => hz ((vert_box_of_form_zero hA hB hx h0).2 lo hi h)

theorem kap_zero_re {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn A lo hi) {z : ℂ} (hz : z.re ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_eq_zero _ fun _ hx h0 => hz ((vert_box_of_form_zero hA hB hx h0).1 lo hi h)

/-- Where `Z - z` is singular, `z` is a root of the characteristic polynomial. -/
theorem vert_mem_roots_iff (Z : Mat (Fin d)) (z : ℂ) :
    z ∈ Z.charpoly.roots ↔ (Z - z • (1 : Mat (Fin d))).det = 0 := by
  rw [Polynomial.mem_roots (charpoly_monic Z).ne_zero, Polynomial.IsRoot.def, eval_charpoly]
  have e : Matrix.scalar (Fin d) z - Z = -(Z - z • (1 : Mat (Fin d))) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, det_neg]
  simp

theorem roots_box {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lo hi lo' hi' : ℝ} (h : FormIn A lo hi) (h' : FormIn B lo' hi') {z : ℂ}
    (hz : z ∈ (A + Complex.I • B).charpoly.roots) :
    z.re ∈ Icc lo hi ∧ z.im ∈ Icc lo' hi' := by
  rw [vert_mem_roots_iff] at hz
  obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 hz
  have := vert_box_of_form_zero hA hB hx (by rw [h0, dotProduct_zero])
  exact ⟨this.1 lo hi h, this.2 lo' hi' h'⟩

/-- The integral of `h₂` against `|β - b|`. -/
theorem vert_integral_abs {lo hi : ℝ} {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) {β : ℝ} (hβ : β ∈ Icc lo hi) :
    ∫ b in lo..hi, h₂ b * |β - b| =
      2 * h β - (h₁ hi + h₁ lo) * β + (h₁ hi * hi + h₁ lo * lo - h hi - h lo) := by
  have hc' : ContinuousOn (fun b => h₂ b * (β - b)) (Icc lo hi) :=
    hc.mul (by fun_prop)
  have hca : ContinuousOn (fun b => h₂ b * |β - b|) (Icc lo hi) :=
    hc.mul (by fun_prop)
  have s1 : Icc lo β ⊆ Icc lo hi := Icc_subset_Icc le_rfl hβ.2
  have s2 : Icc β hi ⊆ Icc lo hi := Icc_subset_Icc hβ.1 le_rfl
  have hD : ∀ v ∈ Icc lo hi,
      HasDerivAt (fun b => h₁ b * (β - b) + h b) (h₂ v * (β - v)) v := by
    intro v hv
    have := ((hd₁ v hv).mul ((hasDerivAt_id v).const_sub β)).add (hd v hv)
    exact this.congr_deriv (by simp only [id]; ring)
  have i1 : ∫ b in lo..β, h₂ b * |β - b| = h β - (h₁ lo * (β - lo) + h lo) := by
    have e : ∫ b in lo..β, h₂ b * |β - b| = ∫ b in lo..β, h₂ b * (β - b) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [uIcc_of_le hβ.1] at hb
      simp only [abs_of_nonneg (sub_nonneg.2 hb.2)]
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => h₁ b * (β - b) + h b)]
    · simp
    · intro v hv
      rw [uIcc_of_le hβ.1] at hv
      exact hD v (s1 hv)
    · exact (hc'.mono s1).intervalIntegrable_of_Icc hβ.1
  have i2 : ∫ b in β..hi, h₂ b * |β - b| = h β - (h₁ hi * (β - hi) + h hi) := by
    have e : ∫ b in β..hi, h₂ b * |β - b| = ∫ b in β..hi, -(h₂ b * (β - b)) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [uIcc_of_le hβ.2] at hb
      simp only [abs_of_nonpos (sub_nonpos.2 hb.1), mul_neg]
    rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => h₁ b * (β - b) + h b)]
    · simp
    · intro v hv
      rw [uIcc_of_le hβ.2] at hv
      exact hD v (s2 hv)
    · exact (hc'.mono s2).intervalIntegrable_of_Icc hβ.2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hca.mono s1).intervalIntegrable_of_Icc hβ.1)
    ((hca.mono s2).intervalIntegrable_of_Icc hβ.2), i1, i2]
  ring

/-- The same for a finite family of points. -/
theorem vert_integral_abs_sum {lo hi : ℝ} (hlo : lo ≤ hi) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) (s : Multiset ℝ) (hs : ∀ β ∈ s, β ∈ Icc lo hi) :
    IntervalIntegrable (fun b => h₂ b * (s.map fun β => |β - b|).sum) volume lo hi ∧
    ∫ b in lo..hi, h₂ b * (s.map fun β => |β - b|).sum =
      2 * (s.map h).sum - (h₁ hi + h₁ lo) * s.sum +
        s.card * (h₁ hi * hi + h₁ lo * lo - h hi - h lo) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    obtain ⟨j, e⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    have hβ := hs β (Multiset.mem_cons_self β s)
    have jβ : IntervalIntegrable (fun b => h₂ b * |β - b|) volume lo hi :=
      (hc.mul (by fun_prop)).intervalIntegrable_of_Icc hlo
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, mul_add]
    refine ⟨jβ.add j, ?_⟩
    rw [intervalIntegral.integral_add jβ j, e, vert_integral_abs hd hd₁ hc hβ]
    push_cast
    ring

end M14

end

noncomputable section -- VerticalB

/-! # Helpers for `Vertical`: Fubini for the Jensen defect -/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

/-- The marginal of the defect at height `b`. -/
def marg {A B : Mat (Fin d)} (_hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) : ℝ :=
  Real.pi * (∑ i, |hB.eigenvalues i - b| -
    ((A + Complex.I • B).charpoly.roots.map fun z => |z.im - b|).sum)

theorem continuous_marg {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Continuous (marg hA hB) := by
  unfold marg
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact continuous_finsetSum _ fun i _ => by fun_prop
  · exact continuous_multiset_sum (f := fun (z : ℂ) (b : ℝ) => |z.im - b|) _
      fun i _ => by fun_prop

/-- The marginal vanishes off the box of `B`. -/
theorem marg_eq_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {b : ℝ} (hb : b ∉ Icc lo hi) : marg hA hB b = 0 := by
  have e := integral_marginal hA hB b
  have z : ∀ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) = 0 := fun a =>
    kap_zero_im hA hB h (by simpa using hb)
  simp only [z, integral_zero] at e
  exact e.symm

theorem integrable_marg {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (marg hA hB) := by
  obtain ⟨c, -, hc⟩ := exists_formIn B
  exact (continuous_marg hA hB).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun b hb => marg_eq_zero hA hB hc hb)

/-- On a horizontal line the defect is nonnegative off finitely many points. -/
theorem kap_nonneg_ae (Z : Mat (Fin d)) (b : ℝ) :
    ∀ᵐ a : ℝ, 0 ≤ kap Z (a + b * Complex.I) := by
  have hf : ((fun a : ℝ => (a + b * Complex.I : ℂ)) ⁻¹' {z | z ∈ Z.charpoly.roots}).Finite := by
    refine Set.Finite.preimage (fun x _ y _ hxy => ?_) ?_
    · have := congrArg Complex.re hxy
      simpa using this
    · exact Z.charpoly.roots.toFinset.finite_toSet.subset fun z hz => by simpa using hz
  filter_upwards [compl_mem_ae_iff.2 (hf.measure_zero volume)] with a ha
  exact kap_nonneg Z fun h0 => ha ((vert_mem_roots_iff Z _).2 h0)

/-- The defect in real coordinates is integrable. -/
theorem integrable_kap_prod {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I))
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I)) :=
    (measurable_kap _).comp (by fun_prop)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun b => integrable_marginal hA hB b, ?_⟩
  refine (integrable_marg hA hB).congr (Filter.Eventually.of_forall fun b => ?_)
  refine (integral_marginal hA hB b).symm.trans (integral_congr_ae ?_)
  filter_upwards [kap_nonneg_ae (A + Complex.I • B) b] with a ha
  exact (Real.norm_of_nonneg ha).symm

theorem integrable_kap_plane {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (kap (A + Complex.I • B)) := by
  have h := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).2 (integrable_kap_prod hA hB)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp, Complex.measurableEquivRealProd_apply, Complex.re_add_im]

/-- Fubini for a bounded continuous wave. -/
theorem integral_kap_mul {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {H : ℝ → ℝ} (hH : Continuous H) {C : ℝ} (hC : ∀ b, ‖H b‖ ≤ C) :
    ∫ z : ℂ, kap (A + Complex.I • B) z * H z.im = ∫ b : ℝ, H b * marg hA hB b := by
  have e := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I) * H p.2)
  simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im] at e
  have hi : Integrable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I) * H p.2)
      (volume.prod volume) :=
    (integrable_kap_prod hA hB).mul_bdd (hH.comp continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.2)
  rw [e, Measure.volume_eq_prod, integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only
  rw [integral_mul_const, integral_marginal hA hB b, mul_comm]
  rfl

/-- The roots and the eigenvalues of `B` have the same number and the same sum. -/
theorem vert_roots_card_sum {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A + Complex.I • B).charpoly.roots.map Complex.im).card = d ∧
      ((A + Complex.I • B).charpoly.roots.map Complex.im).sum = ∑ i, hB.eigenvalues i := by
  constructor
  · rw [Multiset.card_map, Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _),
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have h1 : ((A + Complex.I • B).charpoly.roots.map Complex.im).sum =
        ((A + Complex.I • B).charpoly.roots.sum).im :=
      (map_multiset_sum Complex.imAddGroupHom _).symm
    rw [h1, ← trace_eq_sum_roots_charpoly, trace_add, trace_smul, hA.trace_eq_sum_eigenvalues,
      hB.trace_eq_sum_eigenvalues]
    simp

end M14

end

noncomputable section -- Vertical

/-! # The Jensen defect integrates waves in the vertical direction -/

open Matrix MeasureTheory Set

namespace M14

variable {d : ℕ}

/-- The Jensen defect is integrable over the plane. -/
theorem integrable_kap {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (kap (A + Complex.I • B)) := integrable_kap_plane hA hB

/-- The defect vanishes off the strip that contains the form of `B`. -/
theorem kap_eq_zero_of_im {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {z : ℂ} (hz : z.im ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_zero_im hA hB h hz

theorem kap_eq_zero_of_re {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn A lo hi) {z : ℂ} (hz : z.re ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_zero_re hA hB h hz

/-- The roots lie in the box. -/
theorem roots_mem {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi lo' hi' : ℝ}
    (h : FormIn A lo hi) (h' : FormIn B lo' hi') {z : ℂ}
    (hz : z ∈ (A + Complex.I • B).charpoly.roots) : z.re ∈ Icc lo hi ∧ z.im ∈ Icc lo' hi' :=
  roots_box hA hB h h' hz

theorem integral_vertical {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : lo ≤ hi) (hf : FormIn B lo hi) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) :
    ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ z.im =
      2 * Real.pi * (∑ i, h (hB.eigenvalues i) -
        ((A + Complex.I • B).charpoly.roots.map fun z => h z.im).sum) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hH : Continuous (IccExtend hlo ((Icc lo hi).domRestrict h₂)) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have hHe : ∀ b ∈ Icc lo hi, IccExtend hlo ((Icc lo hi).domRestrict h₂) b = h₂ b := fun b hb =>
    IccExtend_of_mem hlo _ hb
  have e1 : ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ z.im =
      ∫ z : ℂ, kap (A + Complex.I • B) z * IccExtend hlo ((Icc lo hi).domRestrict h₂) z.im := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z.im ∈ Icc lo hi
    · simp only [hHe _ hz]
    · simp only [kap_zero_im hA hB hf hz, zero_mul]
  have e2 : ∫ b : ℝ, IccExtend hlo ((Icc lo hi).domRestrict h₂) b * marg hA hB b =
      ∫ b in lo..hi, h₂ b * marg hA hB b := by
    rw [intervalIntegral.integral_of_le hlo, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lo hi)
        (fun b hb => by rw [marg_eq_zero hA hB hf hb, mul_zero])]
    exact setIntegral_congr_fun measurableSet_Icc fun b hb => by simp only [hHe b hb]
  rw [e1, integral_kap_mul hA hB hH (C := C)
    (fun b => hC _ (projIcc lo hi hlo b).2), e2]
  obtain ⟨j1, k1⟩ := vert_integral_abs_sum hlo hd hd₁ hc (Finset.univ.val.map hB.eigenvalues)
    (fun β hβ => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hβ
      exact hf.eigenvalues_mem hB i)
  obtain ⟨c, -, hcA⟩ := exists_formIn A
  obtain ⟨j2, k2⟩ := vert_integral_abs_sum hlo hd hd₁ hc
    ((A + Complex.I • B).charpoly.roots.map Complex.im)
    (fun β hβ => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hβ
      exact (roots_box hA hB hcA hf hz).2)
  obtain ⟨hcard, hsum⟩ := vert_roots_card_sum hA hB
  have hcard' : (Finset.univ.val.map hB.eigenvalues).card = d := by simp
  have hsum' : (Finset.univ.val.map hB.eigenvalues).sum = ∑ i, hB.eigenvalues i := rfl
  rw [hcard, hsum] at k2
  rw [hcard', hsum'] at k1
  have e3 : ∀ b, h₂ b * marg hA hB b = Real.pi *
      (h₂ b * ((Finset.univ.val.map hB.eigenvalues).map fun β => |β - b|).sum -
        h₂ b * (((A + Complex.I • B).charpoly.roots.map Complex.im).map fun β => |β - b|).sum) := by
    intro b
    rw [Multiset.map_map, Multiset.map_map]
    simp only [marg, Function.comp_def, Finset.sum]
    ring
  simp only [e3]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j1 j2, k1, k2,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, Finset.sum]
  ring

end M14

end

noncomputable section -- Exists

/-! # Every pair of positive definite matrices has a planar measure -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

theorem exi_dot_nonneg (x : Fin d → ℂ) : 0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.le_def.1 (dotProduct_star_self_nonneg x)).1

theorem exi_form_mono {H : Mat (Fin d)} {lo hi lo' hi' : ℝ} (h : FormIn H lo hi) (h₁ : lo' ≤ lo)
    (h₂ : hi ≤ hi') : FormIn H lo' hi' := fun x =>
  ⟨(mul_le_mul_of_nonneg_right h₁ (exi_dot_nonneg x)).trans (h x).1,
    (h x).2.trans (mul_le_mul_of_nonneg_right h₂ (exi_dot_nonneg x))⟩

theorem exi_form_pencil {A B : Mat (Fin d)} {lo hi : ℝ} (hA : FormIn A lo hi) (hB : FormIn B lo hi)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    FormIn (pencil A B s t) ((s + t) * lo) ((s + t) * hi) := by
  intro x
  have e : (star x ⬝ᵥ (pencil A B s t) *ᵥ x).re =
      s * (star x ⬝ᵥ A *ᵥ x).re + t * (star x ⬝ᵥ B *ᵥ x).re := by
    unfold pencil
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp
  have a1 := mul_le_mul_of_nonneg_left (hA x).1 hs
  have a2 := mul_le_mul_of_nonneg_left (hA x).2 hs
  have b1 := mul_le_mul_of_nonneg_left (hB x).1 ht
  have b2 := mul_le_mul_of_nonneg_left (hB x).2 ht
  rw [e]
  constructor <;> nlinarith

/-- The eigenvalues of `w • Z` are `w` times those of `Z`. -/
theorem exi_roots_smul (Z : Mat (Fin d)) {w : ℂ} (hw : w ≠ 0) :
    (w • Z).charpoly.roots = Z.charpoly.roots.map (w * ·) := by
  have e : (w • Z).charpoly = Z.charpoly.scaleRoots w := by
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, x = w * y := ⟨w⁻¹ * x, by field_simp⟩
    rw [Polynomial.scaleRoots_eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly,
      charpoly_natDegree_eq_dim, ← det_smul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [e, Polynomial.roots_scaleRoots _ hw.isUnit]

/-- The eigenvalues as a finite family. -/
theorem exi_exists_roots (Z : Mat (Fin d)) :
    ∃ f : Fin d → ℂ, (Finset.univ : Finset (Fin d)).val.map f = Z.charpoly.roots := by
  have hc : Z.charpoly.roots.toList.length = d := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine ⟨fun i => Z.charpoly.roots.toList.get (Fin.cast hc.symm i), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr hc, List.ofFn_get, Multiset.coe_toList]

theorem exi_ae_det_ne (Z : Mat (Fin d)) :
    ∀ᵐ z : ℂ, (Z - z • (1 : Mat (Fin d))).det ≠ 0 := by
  have hf : (Z.charpoly.roots.toFinset : Set ℂ).Countable := (Finset.finite_toSet _).countable
  filter_upwards [hf.ae_notMem volume] with z hz h0
  have h := norm_det_eq_roots Z z
  rw [h0, norm_zero] at h
  obtain ⟨r, hr, hzr⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h.symm)
  have : z = r := sub_eq_zero.1 (norm_eq_zero.1 hzr)
  exact hz (by simpa [this] using hr)

/-- Rotation and scaling of the plane. -/
theorem exi_integral_mul_left {w : ℂ} (hw : w ≠ 0) (F : ℂ → ℝ) :
    ∫ z, F z = Complex.normSq w * ∫ z, F (w * z) := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ w) = Complex.normSq w := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := LinearMap.mulLeft ℝ w) (by rw [hdet]; exact hn.ne')
  have he : MeasurableEmbedding (LinearMap.mulLeft ℝ w) :=
    (Homeomorph.mulLeft₀ w hw).measurableEmbedding
  have hi := he.integral_map (μ := volume) F
  rw [hm, integral_smul_measure, hdet, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 hn), smul_eq_mul] at hi
  have hi' : (Complex.normSq w)⁻¹ * ∫ z, F z = ∫ z, F (w * z) := hi
  rw [← hi']
  field_simp

/-- The planar density. -/
def exiDens (Z : Mat (Fin d)) : Measure (ℝ × ℝ) :=
  (volume.withDensity fun z => ENNReal.ofReal (kap Z z / (2 * Real.pi))).map
    Complex.measurableEquivRealProd

theorem exi_measurable_dens (Z : Mat (Fin d)) :
    Measurable fun z => ENNReal.ofReal (kap Z z / (2 * Real.pi)) :=
  ((measurable_kap Z).div_const _).ennreal_ofReal

theorem exi_integral_dens (Z : Mat (Fin d)) (l : ℝ × ℝ → ℝ) :
    ∫ x, l x ∂(exiDens Z) = (2 * Real.pi)⁻¹ * ∫ z : ℂ, kap Z z * l (z.re, z.im) := by
  unfold exiDens
  rw [integral_map_equiv, integral_withDensity_eq_integral_toReal_smul₀
    (exi_measurable_dens Z).aemeasurable (by simp), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [exi_ae_det_ne Z] with z hz
  have h0 : 0 ≤ kap Z z / (2 * Real.pi) := div_nonneg (kap_nonneg Z hz) (by positivity)
  simp only [ENNReal.toReal_ofReal h0, smul_eq_mul, Complex.measurableEquivRealProd_apply]
  ring

/-- The wave formula, first as an integral over the complex plane. -/
theorem exi_wave {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi) (fA : FormIn A lo hi) (fB : FormIn B lo hi)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v, 0 < v → HasDerivAt h (h₁ v) v) (hd₁ : ∀ v, 0 < v → HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Ioi 0)) (hH : (pencil A B s t).IsHermitian) :
    (s ^ 2 + t ^ 2) * ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ (s * z.re + t * z.im) =
      2 * Real.pi * (∑ i, h (hH.eigenvalues i) -
        ((A + Complex.I • B).charpoly.roots.map fun z => h (s * z.re + t * z.im)).sum) := by
  set Z := A + Complex.I • B with hZ
  set w : ℂ := ⟨t, s⟩ with hwdef
  have hw : w ≠ 0 := by
    intro h0
    have h1 : t = 0 := congrArg Complex.re h0
    have h2 : s = 0 := congrArg Complex.im h0
    linarith
  have hwe : w = (t : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hwdef]
  have him : ∀ z : ℂ, (w * z).im = s * z.re + t * z.im := by
    intro z
    simp only [Complex.mul_im, hwdef]
    ring
  have hn : Complex.normSq w = s ^ 2 + t ^ 2 := by
    simp only [Complex.normSq_apply, hwdef]
    ring
  have hwZ : pencil A B t (-s) + Complex.I • pencil A B s t = w • Z := by
    ext i j
    simp only [pencil, hZ, hwe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-(s : ℂ) * B i j) * Complex.I_sq
  have hpos : ∀ v ∈ Icc ((s + t) * lo) ((s + t) * hi), 0 < v := fun v hv =>
    (mul_pos hst hlo).trans_le hv.1
  have key := integral_vertical (pencil_herm hA hB t (-s)) hH
    (mul_le_mul_of_nonneg_left hle hst.le) (exi_form_pencil fA fB hs ht)
    (fun v hv => hd v (hpos v hv)) (fun v hv => hd₁ v (hpos v hv)) (hc.mono hpos)
  rw [hwZ, exi_roots_smul Z hw, Multiset.map_map, exi_integral_mul_left hw, hn] at key
  simp only [Function.comp_def, him] at key
  rw [← key]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [exi_ae_det_ne Z] with z hz
  rw [kap_smul Z hw hz]

theorem exists_planar {A B : Mat (Fin d)} (hA : A.PosDef) (hB : B.PosDef) :
    Nonempty (Planar A B) := by
  obtain ⟨a, a', ha, haa, fA⟩ := PosDef.exists_formIn hA
  obtain ⟨b, b', hb, hbb, fB⟩ := PosDef.exists_formIn hB
  have fA' := exi_form_mono fA (min_le_left a b) (le_max_left a' b')
  have fB' := exi_form_mono fB (min_le_right a b) (le_max_right a' b')
  have hlo : 0 < min a b := lt_min ha hb
  have hle : min a b ≤ max a' b' := (min_le_left _ _).trans (haa.trans (le_max_left _ _))
  have hA' := hA.isHermitian
  have hB' := hB.isHermitian
  obtain ⟨f, hf⟩ := exi_exists_roots (A + Complex.I • B)
  have hfin : IsFiniteMeasure (exiDens (A + Complex.I • B)) := by
    have := isFiniteMeasure_withDensity_ofReal
      ((integrable_kap hA' hB').div_const (2 * Real.pi)).hasFiniteIntegral
    unfold exiDens
    infer_instance
  refine ⟨{
    pt := fun j => ((f j).re, (f j).im)
    mu := exiDens (A + Complex.I • B)
    fin := hfin
    lo := min a b
    hi := max a' b'
    lo_pos := hlo
    lo_le := hle
    formA := fA'
    formB := fB'
    pt_mem := fun j => ?_
    supp := ?_
    wave := ?_ }⟩
  · have hj : f j ∈ (A + Complex.I • B).charpoly.roots := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    exact roots_mem hA' hB' fA' fB' hj
  · unfold exiDens
    rw [Complex.measurableEquivRealProd.measurableEmbedding.ae_map_iff,
      ae_withDensity_iff (exi_measurable_dens _)]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hk : kap (A + Complex.I • B) z ≠ 0 := fun h0 => hz (by simp [h0])
    exact ⟨by_contra fun h => hk (kap_eq_zero_of_re hA' hB' fA' h),
      by_contra fun h => hk (kap_eq_zero_of_im hA' hB' fB' h)⟩
  · intro s t hs ht hst h h₁ h₂ hd hd₁ hc hH
    have key := exi_wave hA' hB' hlo hle fA' fB' hs ht hst hd hd₁ hc hH
    have hsum : ((A + Complex.I • B).charpoly.roots.map fun z => h (s * z.re + t * z.im)).sum =
        ∑ j, h (s * (f j).re + t * (f j).im) := by
      rw [← hf, Multiset.map_map]
      rfl
    rw [hsum] at key
    rw [integral_const_mul, exi_integral_dens]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have e : ∀ J : ℝ, (s ^ 2 + t ^ 2) * ((2 * Real.pi)⁻¹ * J) =
        (2 * Real.pi)⁻¹ * ((s ^ 2 + t ^ 2) * J) := fun J => by ring
    rw [e, key, inv_mul_cancel_left₀ hpi]
    ring

end M14

end

noncomputable section -- GapA

/-! # The evenly spread inequality at one level `r` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

theorem gap_dpow_mul {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s t : ℝ) :
    dpow a s * dpow a t = dpow a (s + t) := by
  unfold dpow
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Real.rpow_add (ha i)]
  push_cast
  rfl

theorem gap_dpow_zero (a : Fin d → ℝ) : dpow a 0 = 1 := by
  unfold dpow
  simp

theorem gap_dpow_herm (a : Fin d → ℝ) (s : ℝ) : (dpow a s)ᴴ = dpow a s := by
  unfold dpow
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem gap_dpow_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) : (dpow a s).PosDef := by
  unfold dpow
  refine PosDef.diagonal fun i => ?_
  exact_mod_cast Real.rpow_pos_of_pos (ha i) s

theorem gap_dpow_one_pow (a : Fin d → ℝ) (n : ℕ) : dpow a 1 ^ n = dpow a n := by
  unfold dpow
  rw [diagonal_pow]
  congr 1
  funext i
  simp

/-- The eigenvalues of `V diag(δ) V*` are the numbers `δ i`. -/
theorem gap_sum_eigenvalues_conj {K V : Mat (Fin d)} (hK : K.IsHermitian) (hV : Vᴴ * V = 1)
    (δ : Fin d → ℝ) (h : K = V * diagonal (fun i => (δ i : ℂ)) * Vᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (δ i) := by
  have h1 : K.charpoly = ∏ i, (Polynomial.X - Polynomial.C (δ i : ℂ)) := by
    rw [h, charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, charpoly_diagonal]
  have h2 : K.charpoly.roots = Multiset.map (fun i => (δ i : ℂ)) Finset.univ.val := by
    rw [h1, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hK.roots_charpoly_eq_eigenvalues] at h2
  have h3 := congrArg (fun s => (Multiset.map (fun z : ℂ => f z.re) s).sum) h2
  simp only [Multiset.map_map] at h3
  exact h3

section box

variable {A B : Mat (Fin d)}

/-- A function that is continuous on the box is integrable. -/
theorem Planar.gap_integrable_box (P : Planar A B) {l : ℝ × ℝ → ℝ}
    (h : ContinuousOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi)) : Integrable l P.mu := by
  have := P.fin
  have h1 : IntegrableOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) P.mu :=
    h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem P.supp] at h1

theorem Planar.gap_box_pos (P : Planar A B) {x : ℝ × ℝ}
    (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) : 0 < x.1 ∧ 0 < x.2 :=
  ⟨P.lo_pos.trans_le hx.1.1, P.lo_pos.trans_le hx.2.1⟩

theorem Planar.gap_integrable_lap (P : Planar A B) (p r : ℝ) : Integrable (lap p r) P.mu := by
  refine P.gap_integrable_box ?_
  have h1 : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, x.1 ≠ 0 := fun x hx => (P.gap_box_pos hx).1.ne'
  have h2 : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, x.2 ≠ 0 := fun x hx => (P.gap_box_pos hx).2.ne'
  have h3 : ContinuousOn (fun x : ℝ × ℝ => x.1 ^ (p - 2)) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_fst.rpow_const fun x hx => Or.inl (h1 x hx)
  have h4 : ContinuousOn (fun x : ℝ × ℝ => p / x.1 ^ 2) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_const.div (continuousOn_fst.pow 2) fun x hx => pow_ne_zero 2 (h1 x hx)
  have h5 : ContinuousOn (fun x : ℝ × ℝ => 1 / x.2 ^ 2) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_const.div (continuousOn_snd.pow 2) fun x hx => pow_ne_zero 2 (h2 x hx)
  exact ((((continuousOn_const.mul h3).mul continuousOn_snd).div_const r).add h4).add h5

theorem gap_measurableSet_cut (p r : ℝ) : MeasurableSet {x : ℝ × ℝ | x.1 ^ p * x.2 < r} :=
  measurableSet_lt (by fun_prop) measurable_const

theorem Planar.gap_integrable_lLow (P : Planar A B) (p r : ℝ) : Integrable (lLow p r) P.mu := by
  have h : lLow p r = {x : ℝ × ℝ | x.1 ^ p * x.2 < r}.indicator (lap p r) := by
    funext x
    simp [lLow, indicator_apply]
  rw [h]
  exact (P.gap_integrable_lap p r).indicator (gap_measurableSet_cut p r)

theorem Planar.gap_integrable_lUp (P : Planar A B) (p r : ℝ) : Integrable (lUp p r) P.mu := by
  have h : lUp p r = fun x => lap p r x - lLow p r x := by
    funext x
    rw [← lLow_add_lUp]
    ring
  rw [h]
  exact (P.gap_integrable_lap p r).sub (P.gap_integrable_lLow p r)

/-- The functional splits at the cut. -/
theorem Planar.gap_T_split (P : Planar A B) (p r : ℝ) :
    P.T (gLow p r) (lLow p r) + P.T (gUp p r) (lUp p r) =
      P.T (fun x => psi (x.1 ^ p * x.2 / r)) (lap p r) := by
  unfold Planar.T
  simp_rw [← low_add_up, ← lLow_add_lUp]
  rw [integral_add (P.gap_integrable_lLow p r) (P.gap_integrable_lUp p r), Finset.sum_add_distrib]
  ring

theorem gap_gUp_nonneg (p : ℝ) {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    0 ≤ gUp p r x := by
  unfold gUp
  split_ifs
  · exact le_rfl
  · have := Real.rpow_pos_of_pos h1 p
    exact psi_nonneg (by positivity)

theorem gap_lUp_nonneg {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : 0 ≤ lUp p r x := by
  unfold lUp
  split_ifs
  · exact le_rfl
  · exact lap_nonneg hp hr h1 h2

theorem Planar.gap_T_up_nonneg (P : Planar A B) {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) :
    0 ≤ P.T (gUp p r) (lUp p r) := by
  unfold Planar.T
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (integral_nonneg_of_ae ?_)
  · have h := P.gap_box_pos (P.pt_mem j)
    exact gap_gUp_nonneg p hr h.1 h.2
  · filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact gap_lUp_nonneg hp hr h.1 h.2

end box

theorem gap_psi_sub_min (p : ℝ) {c r : ℝ} (hr : 0 < r) :
    psi (c / r) - psi (min c r / r) = gUp p r (1, c) := by
  unfold gUp
  simp only [Real.one_rpow, one_mul]
  split_ifs with h
  · rw [min_eq_left h.le, sub_self]
  · rw [min_eq_right (not_lt.1 h), div_self hr.ne', psi_one, sub_zero]

/-- Cutting the eigenvalues of `sand a p B` at `r` gives a smaller matrix `B'`. -/
theorem gap_exists_cut {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    (p : ℝ) {r : ℝ} (hr : 0 < r) : ∃ B' : Mat (Fin d), ∃ hB' : B'.PosDef,
      (B - B').PosSemidef ∧ ∀ f : ℝ → ℝ,
        ∑ i, f ((sand_herm a p hB'.isHermitian).eigenvalues i) =
          ∑ i, f (min ((sand_herm a p hB.isHermitian).eigenvalues i) r) := by
  have hc : ∀ i, 0 < (sand_herm a p hB.isHermitian).eigenvalues i :=
    (sand_posDef ha p hB).eigenvalues_pos
  have hspec := (sand_herm a p hB.isHermitian).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hV1 := Unitary.coe_star_mul_self (sand_herm a p hB.isHermitian).eigenvectorUnitary
  set c := (sand_herm a p hB.isHermitian).eigenvalues with hcdef
  set V : Mat (Fin d) := ((sand_herm a p hB.isHermitian).eigenvectorUnitary : Mat (Fin d))
  have hV : Vᴴ * V = 1 := hV1
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hC : sand a p B = V * diagonal (fun i => (c i : ℂ)) * Vᴴ := hspec
  have hE1 : dpow a (p / 2) * dpow a (-(p / 2)) = 1 := by
    rw [gap_dpow_mul ha, add_neg_cancel, gap_dpow_zero]
  have hE2 : dpow a (-(p / 2)) * dpow a (p / 2) = 1 := by
    rw [gap_dpow_mul ha, neg_add_cancel, gap_dpow_zero]
  have hEh := gap_dpow_herm a (-(p / 2))
  set E := dpow a (p / 2) with hE
  set E' := dpow a (-(p / 2)) with hE'
  set K : Mat (Fin d) := V * diagonal (fun i => ((min (c i) r : ℝ) : ℂ)) * Vᴴ with hK
  have hKpos : K.PosDef := by
    refine PosDef.mul_mul_conjTranspose_same (PosDef.diagonal fun i => ?_) ?_
    · exact_mod_cast lt_min (hc i) hr
    · intro x y hxy
      have h := congrArg (fun z => z ᵥ* Vᴴ) hxy
      simpa [vecMul_vecMul, hV'] using h
  have hpos : (E' * K * E').PosDef := by
    have h := hKpos.mul_mul_conjTranspose_same (B := E') (by
      intro x y hxy
      have h := congrArg (fun z => z ᵥ* E) hxy
      simpa [vecMul_vecMul, hE2] using h)
    rwa [hEh] at h
  have hB2 : B = E' * sand a p B * E' := by
    have h : E' * (E * B * E) * E' = (E' * E) * B * (E * E') := by
      simp only [Matrix.mul_assoc]
    unfold sand
    rw [← hE, h, hE1, hE2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨E' * K * E', hpos, ?_, fun f => ?_⟩
  · have h1 : B - E' * K * E' =
        E' * (V * diagonal (fun i => ((c i - min (c i) r : ℝ) : ℂ)) * Vᴴ) * E'ᴴ := by
      have h2 : diagonal (fun i => ((c i - min (c i) r : ℝ) : ℂ)) =
          diagonal (fun i => (c i : ℂ)) - diagonal (fun i => ((min (c i) r : ℝ) : ℂ)) := by
        rw [diagonal_sub]
        congr 1
        funext i
        push_cast
        rfl
      rw [hEh, h2, Matrix.mul_sub, Matrix.sub_mul, ← hC, ← hK, Matrix.mul_sub, Matrix.sub_mul,
        ← hB2]
    rw [h1]
    refine PosSemidef.mul_mul_conjTranspose_same
      (PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) V) E'
    have h3 : 0 ≤ c i - min (c i) r := sub_nonneg.2 (min_le_left _ _)
    exact Complex.zero_le_real.2 h3
  · refine gap_sum_eigenvalues_conj _ hV (fun i => min (c i) r) ?_ f
    have h : E * (E' * K * E') * E = (E * E') * K * (E' * E) := by
      simp only [Matrix.mul_assoc]
    unfold sand
    rw [← hE, h, hE1, hE2, Matrix.one_mul, Matrix.mul_one]

/-- The inequality at one level. -/
theorem gap_level {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Planar (dpow a 1) B) {r : ℝ} (hr : 0 < r) :
    ∑ i, gUp (n / m) r (1, (sand_herm a (n / m) hB.isHermitian).eigenvalues i) ≤
      P.T (gUp (n / m) r) (lUp (n / m) r) := by
  have hp : (1 : ℝ) ≤ (n : ℝ) / m := by
    rw [one_le_div (by exact_mod_cast hm)]
    exact_mod_cast hmn
  obtain ⟨B', hB', hle, hf⟩ := gap_exists_cut ha hB (n / m) hr
  obtain ⟨P'⟩ := exists_planar (gap_dpow_posDef ha 1) hB'
  have h1 := lower_mono (gap_dpow_posDef ha 1).isHermitian hB'.isHermitian hB.isHermitian P' P hle
    (hm.trans hmn) hm hr
  have h2 := P'.gap_T_up_nonneg hp hr
  have h3 := P'.gap_T_split (n / m) r
  have h4 := P.gap_T_split (n / m) r
  rw [P'.T_psi ha hB' _ hr, hf fun x => psi (x / r)] at h3
  rw [P.T_psi ha hB _ hr] at h4
  simp_rw [← gap_psi_sub_min _ hr]
  rw [Finset.sum_sub_distrib]
  linarith

end M14

end

noncomputable section -- GapB

/-! # Integration of the upper piece over the level `r` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

theorem gap_mul_sub_one_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) ^ 2 * (m - 1) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  positivity

theorem gap_integrable_up {n m : ℕ} (hm : 2 ≤ m) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (a, b)) (Ioo 0 R) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_up hm ha hb hR]
  have := gap_mul_sub_one_pos hm
  positivity

/-- The Laplacian of `x.1 ^ n * x.2 ^ m`. -/
def gap_monLap (n m : ℕ) (x : ℝ × ℝ) : ℝ :=
  n * (n - 1) * x.1 ^ (n - 2) * x.2 ^ m + m * (m - 1) * x.1 ^ n * x.2 ^ (m - 2)

theorem gap_monLap_pos {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : 0 < gap_monLap n m x := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h4 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold gap_monLap
  positivity

theorem gap_integrable_up_lap {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : ℝ × ℝ} {R : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hR : x.1 ^ ((n : ℝ) / m) * x.2 ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * lUp (n / m) r x) (Ioo 0 R) := by
  refine Integrable.of_integral_ne_zero ?_
  have h := integral_up_lap hm hn h1 h2 hR
  rw [Prod.mk.eta] at h
  rw [h]
  exact (div_pos (gap_monLap_pos hm hn h1 h2) (gap_mul_sub_one_pos hm)).ne'

theorem gap_measurable_up_lap (m : ℕ) (p : ℝ) :
    Measurable fun q : ℝ × (ℝ × ℝ) => q.1 ^ (m - 1) * lUp p q.1 q.2 := by
  unfold lUp lap
  refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const (by fun_prop))
  exact measurableSet_lt (by fun_prop) measurable_fst

section box

variable {A B : Mat (Fin d)}

theorem Planar.gap_box_le (P : Planar A B) {p : ℝ} (hp : 0 ≤ p) {x : ℝ × ℝ}
    (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) : x.1 ^ p * x.2 ≤ P.hi ^ p * P.hi := by
  have h := P.gap_box_pos hx
  exact mul_le_mul (Real.rpow_le_rpow h.1.le hx.1.2 hp) hx.2.2 h.2.le
    (Real.rpow_nonneg (h.1.le.trans hx.1.2) _)

theorem Planar.gap_integrable_prod (P : Planar A B) {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n) {R : ℝ} (hR : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 ^ (m - 1) * lUp (n / m) q.1 q.2)
      ((volume.restrict (Ioo 0 R)).prod P.mu) := by
  have := P.fin
  have hp0 : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hp : (1 : ℝ) ≤ (n : ℝ) / m := by
    rw [one_le_div (by exact_mod_cast (by omega : 0 < m))]
    exact_mod_cast hmn
  rw [integrable_prod_iff' (gap_measurable_up_lap m _).aestronglyMeasurable]
  constructor
  · filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact gap_integrable_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)
  · have h1 : Integrable (fun x => gap_monLap n m x / ((m : ℝ) ^ 2 * (m - 1))) P.mu := by
      refine P.gap_integrable_box (Continuous.continuousOn ?_)
      unfold gap_monLap
      fun_prop
    refine h1.congr ?_
    filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    have h2 := integral_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)
    rw [Prod.mk.eta] at h2
    refine h2.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
      (gap_lUp_nonneg hp hr.1 h.1 h.2))).symm

/-- The integral over the level of the functional of the upper piece. -/
theorem Planar.gap_integral_T_up (P : Planar A B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n) {R : ℝ} (hR : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r)) (Ioo 0 R) ∧
    ∫ r in Ioo 0 R, r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r) =
      avgTrace n m A B / ((m : ℝ) ^ 2 * (m - 1)) := by
  have := P.fin
  have hp0 : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hprod := P.gap_integrable_prod hm hn hmn hR
  have h1 : (fun r => r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r)) = fun r =>
      ∑ j, r ^ (m - 1) * gUp (n / m) r (P.pt j) +
        ∫ x, r ^ (m - 1) * lUp (n / m) r x ∂P.mu := by
    funext r
    unfold Planar.T
    rw [mul_add, Finset.mul_sum, integral_const_mul]
  have h2 : ∀ j, IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (P.pt j)) (Ioo 0 R) :=
    fun j => by
      have h := P.gap_box_pos (P.pt_mem j)
      exact gap_integrable_up hm h.1 h.2 ((P.gap_box_le hp0 (P.pt_mem j)).trans hR)
  have h3 : IntegrableOn (fun r => ∑ j, r ^ (m - 1) * gUp (n / m) r (P.pt j)) (Ioo 0 R) :=
    integrable_finsetSum _ fun j _ => h2 j
  have h4 : IntegrableOn (fun r => ∫ x, r ^ (m - 1) * lUp (n / m) r x ∂P.mu) (Ioo 0 R) :=
    hprod.integral_prod_left
  rw [h1]
  refine ⟨h3.add h4, ?_⟩
  rw [integral_add h3 h4, integral_finsetSum _ fun j _ => h2 j, integral_integral_swap hprod,
    ← P.T_monomial hA hB n m]
  unfold Planar.T
  rw [add_div, Finset.sum_div, ← integral_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := P.gap_box_pos (P.pt_mem j)
    exact integral_up hm h.1 h.2 ((P.gap_box_le hp0 (P.pt_mem j)).trans hR)
  · refine integral_congr_ae ?_
    filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact integral_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)

end box

end M14

end

noncomputable section -- Gap

/-! # The evenly spread inequality -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

theorem evenly_spread {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((sand a (n / m) B) ^ m).trace.re ≤ avgTrace n m (dpow a 1) B := by
  rcases hm.eq_or_lt with rfl | hm2
  · refine le_of_eq ?_
    rw [avgTrace_one, gap_dpow_one_pow, pow_one, Nat.cast_one, div_one]
    unfold sand
    rw [trace_mul_cycle, gap_dpow_mul ha, add_halves]
  have hn2 : 2 ≤ n := le_trans hm2 hmn
  obtain ⟨P⟩ := exists_planar (gap_dpow_posDef ha 1) hB
  have hc : ∀ i, 0 < (sand_herm a (n / m) hB.isHermitian).eigenvalues i :=
    (sand_posDef ha (n / m) hB).eigenvalues_pos
  have hlev := fun (r : ℝ) (hr : 0 < r) => gap_level ha hB hm hmn P hr
  rw [← sum_eigenvalues_pow (sand_herm a (n / m) hB.isHermitian) m]
  set c := (sand_herm a (n / m) hB.isHermitian).eigenvalues
  have hhi : 0 < P.hi := P.lo_pos.trans_le P.lo_le
  have hhi' : 0 < P.hi ^ ((n : ℝ) / m) * P.hi := mul_pos (Real.rpow_pos_of_pos hhi _) hhi
  set R := P.hi ^ ((n : ℝ) / m) * P.hi + ∑ i, c i with hR
  have hR1 : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hc i).le)
  have hR2 : ∀ i, (1 : ℝ) ^ ((n : ℝ) / m) * c i ≤ R := fun i => by
    rw [Real.one_rpow, one_mul]
    have := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    linarith
  obtain ⟨h1, h2⟩ :=
    P.gap_integral_T_up (gap_dpow_posDef ha 1).isHermitian hB.isHermitian hm2 hn2 hmn hR1
  have h3 : ∀ i, IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (1, c i)) (Ioo 0 R) :=
    fun i => gap_integrable_up hm2 one_pos (hc i) (hR2 i)
  have h4 : ∫ r in Ioo 0 R, ∑ i, r ^ (m - 1) * gUp (n / m) r (1, c i) =
      (∑ i, c i ^ m) / ((m : ℝ) ^ 2 * (m - 1)) := by
    rw [integral_finsetSum _ fun i _ => h3 i, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_up hm2 one_pos (hc i) (hR2 i), one_pow, one_mul]
  have h5 : ∫ r in Ioo 0 R, ∑ i, r ^ (m - 1) * gUp (n / m) r (1, c i) ≤
      ∫ r in Ioo 0 R, r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r) := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => h3 i) h1 measurableSet_Ioo
      fun r hr => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlev r hr.1) (pow_nonneg hr.1.le _)
  rw [h4, h2] at h5
  exact (div_le_div_iff_of_pos_right (gap_mul_sub_one_pos hm2)).1 h5

end M14

end

noncomputable section -- TrotterA

/-! # Schur form, Weyl trace bound and Araki–Lieb–Thirring doubling -/

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace M14

/-- An orthonormal family in which the operator `T` is upper triangular. -/
theorem exists_schur_family (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
    ∀ T : E →ₗ[ℂ] E, ∃ b : Fin n → E, Orthonormal ℂ b ∧ ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0 := by
  induction n with
  | zero =>
    intro E _ _ _ _ T
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ hE T
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hTv : T v = c • v := hv.apply_eq_smul
    set u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu
    have hun : ‖u‖ = 1 := by
      have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      rw [hu, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hun
      exact zero_ne_one hun
    have hTu : T u = c • u := by
      rw [hu, map_smul, hTv, smul_comm]
    have : Fact (Module.finrank ℂ E = n + 1) := ⟨hE⟩
    let K : Submodule ℂ E := (Submodule.span ℂ {u})ᗮ
    have hK : Module.finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hu0
    let T' : K →ₗ[ℂ] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ K.subtype
    obtain ⟨b, hb, hbT⟩ := ih K hK T'
    have hub : ∀ i, ⟪u, (b i : E)⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).2
    have hbu : ∀ i, ⟪(b i : E), u⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b i).2
    refine ⟨Fin.cons u fun i => (b i : E), ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hun
      · simpa using hb.1 i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using hub j
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using hbu i
        | succ j =>
          have h := hb.2 (i := i) (j := j) (fun h => hij (by rw [h]))
          simpa using h
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [hTu, inner_smul_right, hbu, mul_zero]
        | succ j =>
          have h := hbT i j (Fin.succ_lt_succ_iff.1 hij)
          simp only [Fin.cons_succ]
          rw [← h]
          exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T (b j))).symm

variable {d : ℕ}

/-- Schur form of a complex matrix. -/
theorem exists_schur (W : Mat (Fin d)) : ∃ V U : Mat (Fin d), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    (∀ i j, j < i → U i j = 0) ∧ W = V * U * Vᴴ := by
  obtain ⟨b, hb, hbT⟩ := exists_schur_family d (EuclideanSpace ℂ (Fin d)) (by simp)
    (Matrix.toLpLin 2 2 W)
  let V : Mat (Fin d) := Matrix.of fun i j => b j i
  have hV : Vᴴ * V = 1 := by
    ext i j
    have h := (orthonormal_iff_ite.1 hb) i j
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, mul_comm]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  refine ⟨V, Vᴴ * W * V, hV, hV', ?_, ?_⟩
  · intro i j hij
    have h := hbT i j hij
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · calc W = (V * Vᴴ) * W * (V * Vᴴ) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * W * V) * Vᴴ := by simp only [Matrix.mul_assoc]

theorem conj_pow {V : Mat (Fin d)} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (X : Mat (Fin d))
    (k : ℕ) : (V * X * Vᴴ) ^ k = V * X ^ k * Vᴴ := by
  induction k with
  | zero => simp [hV']
  | succ k ih =>
    calc (V * X * Vᴴ) ^ (k + 1) = V * X ^ k * (Vᴴ * V) * X * Vᴴ := by
          rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      _ = V * X ^ (k + 1) * Vᴴ := by
          rw [hV, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

theorem trace_conj {V : Mat (Fin d)} (hV : Vᴴ * V = 1) (X : Mat (Fin d)) :
    (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem upper_pow {U : Mat (Fin d)} (hU : ∀ i j, j < i → U i j = 0) (k : ℕ) :
    ∀ i j, j < i → (U ^ k) i j = 0 := by
  have h : U.BlockTriangular id := fun i j hij => hU i j hij
  exact fun i j hij => h.pow k hij

theorem upper_pow_diag {U : Mat (Fin d)} (hU : ∀ i j, j < i → U i j = 0) (k : ℕ) (i : Fin d) :
    (U ^ k) i i = U i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [upper_pow hU k i j h, zero_mul]
      · rw [hU j i h, mul_zero]
    · simp

/-- Jensen: the powers of the diagonal entries of a positive semidefinite matrix. -/
theorem diag_pow_le {P : Mat (Fin d)} (hP : P.PosSemidef) (k : ℕ) (i : Fin d) :
    (P i i).re ^ k ≤ ((P ^ k) i i).re := by
  let Q : Mat (Fin d) := hP.1.eigenvectorUnitary
  let l : Fin d → ℝ := hP.1.eigenvalues
  have hQ : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hQ' : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hPQ : P = Q * diagonal (fun j => (l j : ℂ)) * Qᴴ := hP.1.spectral_theorem
  have key : ∀ n : ℕ, ((P ^ n) i i).re = ∑ j, Complex.normSq (Q i j) * l j ^ n := by
    intro n
    rw [hPQ, conj_pow hQ hQ', Matrix.diagonal_pow, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (Q * diagonal ((fun j => (l j : ℂ)) ^ n)) i j * Qᴴ j i =
        ((Complex.normSq (Q i j) * l j ^ n : ℝ) : ℂ) := by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Pi.pow_apply]
      push_cast
      rw [← Complex.mul_conj]
      simp only [Complex.star_def]
      ring
    rw [h, Complex.ofReal_re]
  have h1 : ∑ j, Complex.normSq (Q i j) = 1 := by
    have h := key 0
    simpa using h.symm
  have h2 := key 1
  simp only [pow_one] at h2
  rw [h2, key k]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun j _ => Complex.normSq_nonneg _) h1
    (fun j _ => hP.eigenvalues_nonneg j) k

/-- Weyl: the trace of an even power is at most the trace of the power of `Wᴴ * W`. -/
theorem trace_pow_two_mul_le (W : Mat (Fin d)) (k : ℕ) :
    (W ^ (2 * k)).trace.re ≤ ((Wᴴ * W) ^ k).trace.re := by
  obtain ⟨V, U, hV, hV', hU, hW⟩ := exists_schur W
  have hWW : Wᴴ * W = V * (Uᴴ * U) * Vᴴ := by
    calc Wᴴ * W = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by
          rw [hW]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hWW, conj_pow hV hV', trace_conj hV]
  conv_lhs => rw [hW, conj_pow hV hV', trace_conj hV]
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply]
  refine le_trans ?_ (diag_pow_le (Matrix.posSemidef_conjTranspose_mul_self U) k i)
  rw [upper_pow_diag hU]
  have h1 : (U i i ^ (2 * k)).re ≤ (Complex.normSq (U i i)) ^ k := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_pow, pow_mul, Complex.normSq_eq_norm_sq]
  have h2 : Complex.normSq (U i i) ≤ ((Uᴴ * U) i i).re := by
    have h3 : ((Uᴴ * U) i i).re = ∑ j, Complex.normSq (U j i) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re]
    rw [h3]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (U j i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact h1.trans (pow_le_pow_left₀ (Complex.normSq_nonneg _) h2 k)

/-- Cyclicity of the trace for powers of a product. -/
theorem trace_mul_pow_comm (A B : Mat (Fin d)) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : A * (B * A) ^ k = (A * B) ^ k * A := by
      have h0 : SemiconjBy A (B * A) (A * B) := (Matrix.mul_assoc A B A).symm
      exact (h0.pow_right k)
    rw [pow_succ', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← h,
      ← Matrix.mul_assoc, ← pow_succ']

/-- One doubling step. -/
theorem doubling {X Y : Mat (Fin d)} (hX : X.IsHermitian) (hY : Y.IsHermitian) (k : ℕ) :
    ((X * Y) ^ (2 * k)).trace.re ≤ ((X * X * (Y * Y)) ^ k).trace.re := by
  have h := trace_pow_two_mul_le (X * Y) k
  have e : (X * Y)ᴴ * (X * Y) = Y * (X * X * Y) := by
    rw [Matrix.conjTranspose_mul, hX.eq, hY.eq]
    simp only [Matrix.mul_assoc]
  rw [e, trace_mul_pow_comm Y (X * X * Y)] at h
  rwa [← Matrix.mul_assoc (X * X) Y Y]

end M14

end

noncomputable section -- TrotterB

/-! # The Lie–Trotter product formula -/

open Filter Topology

namespace M14

section Banach

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem norm_pow_sub_pow_le {P Q : R} {M : ℝ} (hM : 1 ≤ M) (hP : ‖P‖ ≤ M) (hQ : ‖Q‖ ≤ M)
    (k : ℕ) : ‖P ^ k - Q ^ k‖ ≤ k * M ^ k * ‖P - Q‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have e : P ^ (k + 1) - Q ^ (k + 1) = P ^ k * (P - Q) + (P ^ k - Q ^ k) * Q := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖P ^ k * (P - Q)‖ ≤ M ^ (k + 1) * ‖P - Q‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((norm_pow_le P k).trans (pow_le_pow_left₀ (norm_nonneg _) hP k)).trans
        (pow_le_pow_right₀ hM (Nat.le_succ k))
    have h2 : ‖(P ^ k - Q ^ k) * Q‖ ≤ (k * M ^ k * ‖P - Q‖) * M :=
      (norm_mul_le _ _).trans (mul_le_mul ih hQ (norm_nonneg _) (by positivity))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

variable [NormedAlgebra ℂ R]

/-- Two curves through `1` with the same derivative have the same scaled powers in the limit. -/
theorem tendsto_pow_sub_pow {F G : ℂ → R} {D : R} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : HasDerivAt F D 0) (hG : HasDerivAt G D 0) :
    Tendsto (fun k : ℕ => F (1 / (k : ℂ)) ^ k - G (1 / (k : ℂ)) ^ k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => (1 / (k : ℂ))) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have bound : ∀ {F : ℂ → R}, F 0 = 1 → HasDerivAt F D 0 →
      ∀ᶠ t in 𝓝 (0 : ℂ), ‖F t‖ ≤ 1 + (‖D‖ + 1) * ‖t‖ := by
    intro F hF0 hF
    have h := (hasDerivAt_iff_isLittleO.1 hF).def (c := 1) one_pos
    filter_upwards [h] with t ht
    rw [hF0, sub_zero, one_mul] at ht
    have e : F t = 1 + t • D + (F t - 1 - t • D) := by abel
    calc ‖F t‖ = ‖1 + t • D + (F t - 1 - t • D)‖ := by rw [← e]
      _ ≤ ‖(1 : R)‖ + ‖t • D‖ + ‖F t - 1 - t • D‖ := norm_add₃_le
      _ ≤ 1 + ‖t‖ * ‖D‖ + ‖t‖ := by
        rw [norm_one, norm_smul]; linarith
      _ = 1 + (‖D‖ + 1) * ‖t‖ := by ring
  have hdiff : (fun t => F t - G t) =o[𝓝 0] fun t : ℂ => t := by
    have h := hasDerivAt_iff_isLittleO.1 (hF.sub hG)
    simpa [hF0, hG0] using h
  set C := ‖D‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hc : 0 < ε / (2 * Real.exp C) := by positivity
  have hev := hlim.eventually
    ((bound hF0 hF).and ((bound hG0 hG).and (hdiff.def hc)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, hk1⟩ := hN k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnk : ‖(1 / (k : ℂ))‖ = 1 / (k : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnk] at h1 h2 h3
  have hM : 1 ≤ 1 + C * (1 / (k : ℝ)) := by
    have : 0 ≤ C * (1 / (k : ℝ)) := by positivity
    linarith
  have hexp : (1 + C * (1 / (k : ℝ))) ^ k ≤ Real.exp C := by
    have h4 : 1 + C * (1 / (k : ℝ)) ≤ Real.exp (C * (1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (C * (1 / (k : ℝ)))
      linarith
    calc (1 + C * (1 / (k : ℝ))) ^ k ≤ Real.exp (C * (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by linarith) h4 k
      _ = Real.exp C := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h5 := norm_pow_sub_pow_le hM h1 h2 k
  rw [dist_zero_right, norm_norm]
  refine h5.trans_lt ?_
  calc (k : ℝ) * (1 + C * (1 / (k : ℝ))) ^ k * ‖F (1 / (k : ℂ)) - G (1 / (k : ℂ))‖
      ≤ (k : ℝ) * Real.exp C * (ε / (2 * Real.exp C) * (1 / (k : ℝ))) := by gcongr
    _ = ε / 2 := by
        have := (Real.exp_pos C).ne'
        field_simp
    _ < ε := by linarith

/-- The Lie–Trotter formula in a Banach algebra. -/
theorem lie_trotter [CompleteSpace R] (H J : R) :
    Tendsto (fun k : ℕ => (NormedSpace.exp ((1 / k : ℂ) • H) *
      NormedSpace.exp ((1 / k : ℂ) • J)) ^ k) atTop (𝓝 (NormedSpace.exp (H + J))) := by
  have hF : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • H) * NormedSpace.exp (t • J))
      (H + J) 0 := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) H 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℂ) J 0)
    refine HasDerivAt.congr_deriv (f := fun t : ℂ => _) h ?_
    simp [NormedSpace.exp_zero]
  have hG : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • (H + J))) (H + J) 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (H + J) 0
    simpa [NormedSpace.exp_zero] using h
  have h := tendsto_pow_sub_pow (by simp [NormedSpace.exp_zero]) (by simp [NormedSpace.exp_zero])
    hF hG
  have h2 := h.add_const (NormedSpace.exp (H + J))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : NormedSpace.exp ((1 / (k : ℂ)) • (H + J)) ^ k = NormedSpace.exp (H + J) := by
    let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel hk0,
      one_smul]
  rw [e, sub_add_cancel]

end Banach

variable {d : ℕ}

open scoped Matrix.Norms.Operator in
/-- The Lie–Trotter formula for the real part of the trace. -/
theorem trotter_trace_tendsto (H J : Mat (Fin d)) :
    Tendsto (fun k : ℕ => ((NormedSpace.exp ((1 / k : ℂ) • H) *
      NormedSpace.exp ((1 / k : ℂ) • J)) ^ k).trace.re) atTop
      (𝓝 (NormedSpace.exp (H + J)).trace.re) := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · simp [Matrix.trace]
  · have : CompleteSpace (Mat (Fin d)) := FiniteDimensional.complete ℂ _
    have h := lie_trotter H J
    have hc : Continuous fun A : Mat (Fin d) => A.trace.re :=
      Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
    exact (hc.tendsto _).comp h

end M14

end

noncomputable section -- Trotter

/-! # Araki–Lieb–Thirring doubling and the Lie–Trotter formula -/

open Matrix

namespace M14

variable {d : ℕ}

/-- The Trotter trace with `k` steps. -/
def trotTr (H J : Mat (Fin d)) (k : ℕ) : ℝ :=
  ((NormedSpace.exp ((1 / k : ℂ) • H) * NormedSpace.exp ((1 / k : ℂ) • J)) ^ k).trace.re

theorem exp_half_mul_self (H : Mat (Fin d)) (k : ℕ) :
    NormedSpace.exp ((1 / (2 * k : ℕ) : ℂ) • H) * NormedSpace.exp ((1 / (2 * k : ℕ) : ℂ) • H) =
      NormedSpace.exp ((1 / k : ℂ) • H) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  rw [one_div, one_div, mul_inv]
  ring

theorem isHermitian_exp_smul {H : Mat (Fin d)} (hH : H.IsHermitian) (k : ℕ) :
    (NormedSpace.exp ((1 / k : ℂ) • H)).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- Doubling the number of steps lowers the Trotter trace. -/
theorem trotTr_double {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) (k : ℕ) :
    trotTr H J (2 * k) ≤ trotTr H J k := by
  have h := doubling (isHermitian_exp_smul hH (2 * k)) (isHermitian_exp_smul hJ (2 * k)) k
  rw [exp_half_mul_self, exp_half_mul_self] at h
  exact h

theorem trotTr_two_pow {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) (m j : ℕ) :
    trotTr H J (2 ^ j * m) ≤ trotTr H J m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    rw [e]
    exact (trotTr_double hH hJ _).trans ih

theorem trotter_le {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) {m : ℕ}
    (hm : 1 ≤ m) : (NormedSpace.exp (H + J)).trace.re ≤
      ((NormedSpace.exp ((1 / m : ℂ) • H) * NormedSpace.exp ((1 / m : ℂ) • J)) ^ m).trace.re := by
  have hlim : Filter.Tendsto (fun j : ℕ => 2 ^ j * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun j => (Nat.lt_two_pow_self (n := j)).le.trans
      (Nat.le_mul_of_pos_right _ hm)) Filter.tendsto_id
  exact le_of_tendsto' ((trotter_trace_tendsto H J).comp hlim) fun j => trotTr_two_pow hH hJ m j

end M14

end

noncomputable section -- Main

open Matrix
open scoped ComplexOrder

namespace M14

variable {d : ℕ}

/-- The exponential of a Hermitian matrix is positive definite. -/
theorem posDef_exp {β : Mat (Fin d)} (hβ : β.IsHermitian) : (NormedSpace.exp β).PosDef := by
  have h2 : NormedSpace.exp β = (NormedSpace.exp ((1 / 2 : ℂ) • β))ᴴ *
      NormedSpace.exp ((1 / 2 : ℂ) • β) := by
    have hh : ((1 / 2 : ℂ) • β)ᴴ = (1 / 2 : ℂ) • β := by
      rw [conjTranspose_smul, hβ.eq]
      simp
    rw [← Matrix.exp_conjTranspose, hh, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
      ← add_smul]
    norm_num
  rw [h2]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))

theorem exp_diag (x : Fin d → ℝ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))) =
      dpow (fun i => Real.exp (x i)) s := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  unfold dpow
  congr 1
  ext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ,
    ← Complex.ofReal_exp, ← Real.exp_mul, mul_comm]

theorem dpow_mul_dpow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s t : ℝ) :
    dpow a s * dpow a t = dpow a (s + t) := by
  unfold dpow
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  rw [Real.rpow_add (ha i), Complex.ofReal_mul]

/-- Cyclicity: `Tr (D B D) ^ m = Tr (D D B) ^ m`. -/
theorem trace_sand_pow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) (B : Mat (Fin d)) (m : ℕ) :
    ((sand a p B) ^ m).trace = ((dpow a p * B) ^ m).trace := by
  have key : ∀ k : ℕ, (dpow a (p / 2) * B * dpow a (p / 2)) ^ (k + 1) =
      dpow a (p / 2) * B * (dpow a p * B) ^ k * dpow a (p / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := dpow_mul_dpow ha (p / 2) (p / 2)
      rw [add_halves] at h
      rw [pow_succ, ih, pow_succ (dpow a p * B) k, ← h]
      simp only [Matrix.mul_assoc]
  cases m with
  | zero => simp
  | succ k =>
    have h := dpow_mul_dpow ha (p / 2) (p / 2)
    rw [add_halves] at h
    unfold sand
    rw [key, Matrix.trace_mul_comm, pow_succ' (dpow a p * B) k]
    nth_rewrite 2 [← h]
    simp only [Matrix.mul_assoc]

/-- The case of a diagonal first matrix and `1 ≤ m ≤ n`. -/
theorem lower_diag (x : Fin d → ℝ) {β : Mat (Fin d)} (hβ : β.IsHermitian) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    (NormedSpace.exp ((n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d)) +
      (m : ℂ) • β)).trace.re ≤
      avgTrace n m (NormedSpace.exp (diagonal fun i => (x i : ℂ) : Mat (Fin d)))
        (NormedSpace.exp β) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hX : (diagonal fun i => (x i : ℂ) : Mat (Fin d)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hn' : ((n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hX.eq]
    simp
  have hm' : ((m : ℂ) • β).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hβ.eq]
    simp
  have h1 := trotter_le hn' hm' hm
  have h2 := evenly_spread (a := fun i => Real.exp (x i)) (fun i => Real.exp_pos _)
    (posDef_exp hβ) hm hmn
  rw [trace_sand_pow (fun i => Real.exp_pos _)] at h2
  have e1 : NormedSpace.exp ((1 / m : ℂ) • (n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))) =
      dpow (fun i => Real.exp (x i)) (n / m) := by
    rw [← exp_diag, smul_smul]
    congr 2
    push_cast
    ring
  have e2 : (1 / m : ℂ) • (m : ℂ) • β = β := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]
  have e3 : dpow (fun i => Real.exp (x i)) 1 =
      NormedSpace.exp (diagonal fun i => (x i : ℂ) : Mat (Fin d)) := by
    rw [← exp_diag]
    simp
  rw [e1, e2] at h1
  rw [e3] at h2
  exact h1.trans h2

/-- The case `1 ≤ m ≤ n`. -/
theorem lower_of_le {α β : Mat (Fin d)} (hα : α.IsHermitian) (hβ : β.IsHermitian) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (NormedSpace.exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
      avgTrace n m (NormedSpace.exp α) (NormedSpace.exp β) := by
  obtain ⟨U, hU, x, hx⟩ : ∃ U : Mat (Fin d), U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∃ x : Fin d → ℝ, α = U * (diagonal fun i => (x i : ℂ)) * Uᴴ := by
    refine ⟨hα.eigenvectorUnitary, hα.eigenvectorUnitary.2, hα.eigenvalues, ?_⟩
    have h := hα.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU'
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse hUU')
  have hconj : ∀ Y : Mat (Fin d), NormedSpace.exp (U * Y * Uᴴ) = U * NormedSpace.exp Y * Uᴴ := by
    intro Y
    rw [← hinv]
    exact Matrix.exp_conj U Y hunit
  have hγ : (Uᴴ * β * U).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hβ.eq, Matrix.mul_assoc]
  have eβ : β = U * (Uᴴ * β * U) * Uᴴ := by
    calc β = (U * Uᴴ) * β * (U * Uᴴ) := by rw [hUU']; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have eS : (n : ℂ) • α + (m : ℂ) • β =
      U * ((n : ℂ) • (diagonal fun i => (x i : ℂ)) + (m : ℂ) • (Uᴴ * β * U)) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, ← hx, ← eβ]
  rw [eS, hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hx]
  nth_rewrite 2 [eβ]
  rw [hconj, hconj, avgTrace_conj n m _ _ hU]
  exact lower_diag x hγ hm hmn

end M14

end

theorem OMA.solution : type_of% @OMA.S_refined_bmv_general_lower_bound.main := by
  intro d n m _ hn hm H K hH hK
  rcases le_total m n with h | h
  · exact M14.lower_of_le hH hK hm h
  · rw [M14.avgTrace_comm, add_comm]
    exact M14.lower_of_le hK hH hn h

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
