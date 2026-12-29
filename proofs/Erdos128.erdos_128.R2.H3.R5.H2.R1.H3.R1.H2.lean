import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# Sparse halves for the terminal thirteen-site graph of PR #384102
Target Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H2.
This is only the specified terminal graph, with arbitrary empty or unequal fibres
and any missing edges. Its 463 leaves exhaust a split tree of the weight cone.
The final proof assumes no certificate or conjecture.

Reused from lefttosolve2/open-math-agents, Apache-2.0. Copyright 2026 Guillaume
Baud and the Left to Solve contributors. The model is due to damred (#384102).
The R2 alpha bound is by iskamag (#1798). The rounding and homomorphism transfer
below are from therationalpie (#6706). H1Mix and the tree interface follow
DonnieFi's Vega proof (#261787), which in turn credits W22Vega13.
Changes include the arithmetic packing width, the specific transfer proof,
faster checks proved sound against the base calculus, and a different graph,
cone and certificate. The source archive includes the licence and NOTICE.
-/

/- Arithmetic framework reused from the public Vega proof PR #261787, Apache-2.0. Packed width changed from 56 to 128. The certificate is for a different graph. -/
/-!
Packed certificate arithmetic adapted from W22Vega13 in
proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean
(open-math-agents, Apache-2.0, revision db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23).
The witness normalization, mixture rule and half-selector decoder below
also handle variable mass; no hypotheses of the sibling step are used.
-/
namespace H1Mix.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
end H1Mix.AffineSelectors
namespace H1Mix.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
end H1Mix.PackedRadix
namespace H1Mix.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
end H1Mix.QuadraticCertificate
namespace H1Mix.AffineEnergy
open scoped BigOperators
open H1Mix.QuadraticCertificate
open H1Mix.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
end H1Mix.AffineEnergy
namespace H1Mix
def z13 (f : Fin 13 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
theorem z13_eq (f : Fin 13 → ℤ) : z13 f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, z13, ← add_assoc]
  rfl
end H1Mix

namespace H1Mix.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := z13 fun i => |l i|
def matNorm (A : Quadratic 13) : ℤ := z13 fun i => linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, z13_eq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end H1Mix.AffineCoeffBound

namespace H1Mix.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := z13 fun i => l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  simp only [z13_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end H1Mix.SidonPacking

namespace H1Mix.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  z13 fun i => z13 fun j => if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  simp only [z13_eq]
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end H1Mix.AffinePackedValue

namespace H1Mix.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end H1Mix.PackedGuardMask

namespace H1Mix.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
end H1Mix.FastPacked
namespace H1Mix.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end H1Mix.SidonResidual



/- Verification of variable-mass mixtures over a common cone. -/

namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
abbrev V := Fin 13
variable {m : ℕ}
structure Imp (m : ℕ) where
  den : ℕ := 1
  terms : List (ℕ × Fin m) := []
def lin (f : Fin m → L) (ts : List (ℕ × Fin m)) : L :=
  fun i => (ts.map fun t => (t.1 : ℤ) * f t.2 i).sum
def Imp.check (c : Imp m) (f : Fin m → L) (goal : L) : Bool :=
  decide (0 < c.den ∧ ∀ i, lin f c.terms i ≤ (c.den : ℤ) * goal i)
theorem lin_pos (f : Fin m → L) (ts : List (ℕ × Fin m)) (x : V → ℝ)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : 0 ≤ evalLinear (lin f ts) x := by
  induction ts with
  | nil => simp [lin, evalLinear]
  | cons t ts ih =>
    have e : evalLinear (lin f (t::ts)) x =
        (t.1 : ℝ) * evalLinear (f t.2) x + evalLinear (lin f ts) x := by
      simp only [lin, evalLinear, List.map_cons, List.sum_cons, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf _)) ih
theorem Imp.sound {c : Imp m} {f : Fin m → L} {goal : L} {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : c.check f goal = true) : 0 ≤ evalLinear goal x := by
  obtain ⟨hd, h⟩ := of_decide_eq_true hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < (c.den : ℝ) from Nat.cast_pos.mpr hd)
  apply (lin_pos f c.terms x hf).trans
  simp only [evalLinear, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hx i)
def total (A : Q) : L := fun j => 2 * (z13 fun i => A i j)
theorem total_eval (A : Q) (x : V → ℝ) : evalLinear (total A) x = 2 * (∑ i, line A x i) := by
  simp only [total, z13_eq, evalLinear, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, mul_assoc, ← Finset.mul_sum]
  simp only [line, Finset.sum_mul]
  rw [Finset.sum_comm]
structure Policy (m : ℕ) where
  weight : ℕ
  den : ℕ
  A : Q
  mass : Imp m
  lo : V → Imp m
  hi : V → Imp m
def Policy.check (p : Policy m) (f : Fin m → L) : Bool :=
  decide (0 < p.weight ∧ 0 < p.den ∧
    p.mass.check f (fun i => total p.A i - p.den) = true ∧
    ∀ i, (p.lo i).check f (p.A i) = true ∧
      (p.hi i).check f (fun j => (if i = j then (p.den : ℤ) else 0) - p.A i j) = true)

variable (R : V → V → Prop) [DecidableRel R]
def gap (A : Q) : Q := sub (outer (total A) (total A)) (scale 25 (pullback R A))
def Goal (x : V → ℝ) := ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
    25 * energy R s ≤ 1
theorem good_policy (p : Policy m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check f = true) (hg : 0 ≤ eval (gap R p.A) x) : Goal R x := by
  obtain ⟨_, hd, hm, hl⟩ := of_decide_eq_true hc
  let D := 2 * ∑ i, line p.A x i
  have hde : (p.den : ℝ) ≤ D := by
    have h := Imp.sound hx hf hm
    rw [← sub_nonneg]
    unfold D
    rw [← total_eval]
    simpa only [evalLinear, Int.cast_sub, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one] using h
  have hd0 : 0 < D := (Nat.cast_pos.mpr hd).trans_le hde
  refine ⟨fun i => line p.A x i / D, fun i => ⟨div_nonneg (Imp.sound hx hf (hl i).1) hd0.le, ?_⟩, ?_, ?_⟩
  · apply (div_le_iff₀ hd0).mpr
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hde (hx i))
    have hi := Imp.sound hx hf (hl i).2
    rw [← sub_nonneg]
    simpa [evalLinear, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, line] using hi
  · rw [← Finset.sum_div, div_eq_iff hd0.ne']
    unfold D
    ring
  · rw [energy_div, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hd0), one_mul]
    simpa only [gap, eval_sub, eval_outer, total_eval, eval_scale, eval_pullback, Nat.cast_ofNat,
      sub_nonneg, D, sq] using hg

theorem sum_nonpos (s : List ℝ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.sum_cons]
    exact add_nonpos (h t List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

end H1Mix


namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]
def gapBound (A : Q) : ℤ := linNorm (total A) * linNorm (total A) + 25*(matNorm A)^2
theorem cap_gap (A : Q) : Cap (gap R A) (gapBound A) := by
  simpa only [gap, gapBound, Nat.cast_ofNat] using
    cap_sub (cap_outer (total A) (total A)) (cap_scale 25 (cap_pull R A))
def gapVal (base : ℤ) (A : Q) : ℤ :=
  linearValue base (total A) * linearValue base (total A) - 25 * policyVal base R A
theorem mv_gap (base : ℤ) (A : Q) :
    matrixValue base (gap R A) = gapVal R base A := by
  simp only [gap, gapVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, Nat.cast_ofNat]
def H (weight mask : ℕ) (pivot : V) (lo hi : Imp m) : Policy m :=
  ⟨weight,2,(fun i j =>
    if i = pivot then (if mask.testBit j.val then -1 else 1)
    else if i = j && mask.testBit i.val then 2 else 0),
    ⟨1,[]⟩,(fun i => if i = pivot then lo else ⟨1,[]⟩),
    (fun i => if i = pivot then hi else ⟨1,[]⟩)⟩
def N (weight mask : ℕ) (mass : Imp m) : Policy m :=
  ⟨weight,1,(fun i j => if i = j && mask.testBit i.val then 1 else 0),
    mass,(fun _ => ⟨1,[]⟩),(fun _ => ⟨1,[]⟩)⟩
end H1Mix
/- Keep the independent part of a support and shrink the other vertices.
The quadratic lower bound on the reciprocal works for all real parameters. -/
namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
variable (R : V → V → Prop) [DecidableRel R]

theorem chooseRates (a m e t : ℝ) (hm : 1 / 2 ≤ m)
    (hp : e ≤ 1 + (m-1/2)*(2*t-t^2*(1/2-a))) :
    ∃ b c : ℝ, (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧
      b*a+c*(m-a) = 1/2 ∧ c*e ≤ 1 := by
  by_cases ha : 1/2 ≤ a
  · have h : 0 < a := by linarith
    refine ⟨(1/2)/a, 0, ⟨by positivity, (div_le_iff₀ h).2 (by linarith)⟩,
      ⟨le_rfl,zero_le_one⟩, ?_, by norm_num⟩
    rw [div_mul_cancel₀ _ h.ne',zero_mul,add_zero]
  · have h : 0 < m-a := by linarith
    have r : 0 ≤ 1/2-a := by linarith
    refine ⟨1,(1/2-a)/(m-a),⟨zero_le_one, le_rfl⟩,
      ⟨div_nonneg r h.le,(div_le_iff₀ h).2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h.ne']; ring
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      have ht := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (1-t*(1/2-a)))
      linarith only [ht,mul_le_mul_of_nonneg_left hp r]

theorem fill (x y : V → ℝ) (P : V → Bool)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hx : ∀ i, 0 ≤ y i ∧ y i ≤ x i) (hm : 1 / 2 ≤ ∑ i, y i) (t : ℝ)
    (hp : 25 * energy R y ≤ 1 + ((∑ i, y i)-1/2)*
      (2*t-t^2*(1/2-∑ i, if P i then y i else 0))) : Goal R x := by
  obtain ⟨b,c,hb,hc,h1,h2⟩ := chooseRates _ _ _ _ hm hp
  let f (i : V) := if P i then b else c
  have hf (i : V) : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> assumption
  refine ⟨fun i => f i * y i, fun i => ⟨mul_nonneg (hf i).1 (hx i).1,
    (mul_le_of_le_one_left (hx i).1 (hf i).2).trans (hx i).2⟩, ?_, ?_⟩
  · rw [← h1, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    cases h : P i <;> simp [h]
  · have he : energy R (fun i => f i * y i) ≤ c * energy R y := by
      simp only [energy,mul_sum]
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      by_cases hij : R i j
      · rw [if_pos hij,if_pos hij,mul_mul_mul_comm]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hx i).1 (hx j).1)
        by_cases hpi : P i = true
        · have hpj : P j ≠ true := fun h => hi i j hpi h hij
          rw [show f j = c by simp [f,hpj]]
          exact mul_le_of_le_one_left hc.1 (hf i).2
        · rw [show f i = c by simp [f,hpi]]
          exact mul_le_of_le_one_right hc.1 (hf j).2
      · simp only [if_neg hij, mul_zero, le_refl]
    linarith only [he,h2]
end H1Mix

/- An integer quadratic form, four times the proportional-fill margin. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
abbrev Bits := V → Bool
def part (T : Bits) : Q := fun i j => if i = j then (if T i then 1 else 0) else 0
def one : L := fun _ => 1
def surplus (T : Bits) : L := fun i => if T i then 1 else -1
def price (T P : Bits) (t : ℕ) : L := fun i =>
  4 * (t : ℤ) - (t : ℤ)^2 * (1-2*(if P i && T i then (1 : ℤ) else 0))
theorem ypart (T : Bits) (x : V → ℝ) (i : V) :
    line (part T) x i = if T i then x i else 0 := by
  by_cases h : T i = true <;> simp [line, part, h, ite_mul]
theorem one_ev (x : V → ℝ) (hs : ∑ i, x i = 1) : evalLinear one x = 1 := by
  simpa [one,evalLinear] using hs
theorem surplus_ev (T : Bits) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (surplus T) x = 2*(∑ i, line (part T) x i)-1 := by
  unfold evalLinear
  conv_rhs => rhs; rw [← hs]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [ypart];unfold surplus
  by_cases h : T i = true <;> simp [h]; ring
theorem price_ev (T P : Bits) (t : ℕ) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (price T P t) x =
    4*(t:ℝ)-(t:ℝ)^2*(1-2*(∑ i, if P i then line (part T) x i else 0)) := by
  have h : (∑ i, ((price T P t i : ℤ) : ℝ) * x i) =
      (∑ i, (4*(t:ℝ)*x i - (t:ℝ)^2*(x i-2*(if P i then line (part T) x i else 0)))) := by
    apply sum_congr rfl; intro i _
    rw [ypart]
    by_cases u : T i = true <;> by_cases v : P i = true <;> simp [price,u,v] <;> ring
  unfold evalLinear
  rw [h,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,hs,mul_one]
variable (R : V → V → Prop) [DecidableRel R]
def delta (T P : Bits) (t : ℕ) : Q :=
  sub (add (scale 4 (outer one one)) (outer (surplus T) (price T P t)))
    (scale 100 (pullback R (part T)))
theorem valid {m : ℕ} (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (T P : Bits) (t : ℕ) (c : Imp m)
    (h : c.check f (surplus T) = true)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hg : 0 ≤ eval (delta R T P t) x) : Goal R x := by
  have he := Imp.sound hx hf h
  rw [surplus_ev T x hs] at he
  apply fill R x (line (part T) x) P hi _ (by linarith only [he]) t
  · rw [delta,eval_sub,eval_add,eval_scale,eval_scale,eval_outer,eval_outer,eval_pullback,
      one_ev x hs,surplus_ev T x hs,price_ev T P t x hs] at hg
    push_cast at hg
    linarith only [hg]
  · intro i
    rw [ypart];split <;> simp [hx]
def db (T P : Bits) (t : ℕ) : ℤ :=
  (4*(linNorm one * linNorm one) + linNorm (surplus T)*linNorm (price T P t)) +
    100*(matNorm (part T))^2
def dv (base : ℤ) (T P : Bits) (t : ℕ) : ℤ :=
  4*(linearValue base one * linearValue base one)+
    linearValue base (surplus T)*linearValue base (price T P t) -
    100*policyVal base R (part T)
theorem cap_delta (T P : Bits) (t : ℕ) : Cap (delta R T P t) (db T P t) := by
  simpa only [db,delta,Nat.cast_ofNat] using
    cap_sub (cap_add (cap_scale 4 (cap_outer one one))
      (cap_outer (surplus T) (price T P t))) (cap_scale 100 (cap_pull R (part T)))
theorem mv_delta (base : ℤ) (T P : Bits) (t : ℕ) :
    matrixValue base (delta R T P t) = dv R base T P t := by
  simp only [delta,dv,mv_sub,mv_add,mv_scale,mv_pull,matrixValue_outer,Nat.cast_ofNat]
end H1Mix.DProof

/- Packed checker with proportional-fill (D), pivot (H), and normalization (Q) policies. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
theorem hpivot (w b : ℕ) (u : V) (l h : Imp m) (f : Fin m → L)
    (hw : 0 < w) (hu : b.testBit u.val = false)
    (hl : l.check f ((H w b u l h).A u) = true)
    (hh : h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true) :
    (H w b u l h).check f = true := by
  apply decide_eq_true
  refine ⟨hw,by simp [H],?_,?_⟩
  · apply decide_eq_true
    refine ⟨by simp [H], fun j => ?_⟩
    have ht : total (H w b u l h).A j = 2 := by
      rw [total,z13_eq]
      have e (i : V) : (H w b u l h).A i j =
          (if i = u then (if b.testBit j.val then (-1:ℤ) else 1) else 0) +
          (if i = j then (if b.testBit j.val then (2:ℤ) else 0) else 0) := by
        by_cases hi : i = u
        · subst i
          by_cases hj : u = j
          · subst j; simp [H,hu]
          · simp [H,hj]
        · by_cases hj : i = j
          · subst j; simp [H,hi]
          · simp [H,hi,hj]
      simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      cases b.testBit j.val <;> norm_num
    simp only [ht]
    simp [H,lin]
  · intro i
    by_cases hi : i = u
    · subst i
      simpa [H] using And.intro hl hh
    · constructor <;> apply decide_eq_true <;> refine ⟨by simp [H,hi],fun j => ?_⟩ <;>
        by_cases hj : i = j
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
inductive Pick (m : ℕ) where
  | norm (p : Policy m)
  | pivot (w b : ℕ) (u : V) (l h : Imp m)
  | keep (weight : ℕ) (T P : Bits) (t : ℕ) (c : Imp m)
def Pick.weight : Pick m → ℕ
  | .norm p => p.weight
  | .pivot w _ _ _ _ => w
  | .keep w _ _ _ _ => w
def Pick.bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot w b u l h => gapBound (H w b u l h).A
  | .keep _ T P t _ => db T P t
variable (R : V → V → Prop) [DecidableRel R]
def Pick.form : Pick m → Q
  | .norm p => gap R p.A
  | .pivot w b u l h => gap R (H w b u l h).A
  | .keep _ T P t _ => delta R T P t
def Pick.value (base : ℤ) : Pick m → ℤ
  | .norm p => gapVal R base p.A
  | .pivot w b u l h => gapVal R base (H w b u l h).A
  | .keep _ T P t _ => dv R base T P t
def Pick.check (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧
      ∀ i j, P i = true → P j = true → ¬ R i j)
theorem Pick.pos (p : Pick m) (f : Fin m → L) (hc : p.check R f = true) : 0 < p.weight := by
  cases p with
  | norm a => exact (of_decide_eq_true (show a.check f = true from hc)).1
  | pivot w b u l h => rw [check] at hc; exact (of_decide_eq_true hc).1
  | keep w T P t c =>
    rw [check] at hc
    exact (of_decide_eq_true hc).1
theorem cap_pick (p : Pick m) : Cap (p.form R) p.bound := by
  cases p with
  | norm a => exact cap_gap R a.A
  | pivot w b u l h => exact cap_gap R (H w b u l h).A
  | keep _ T P t _ => exact cap_delta R T P t
theorem mv_pick (base : ℤ) (p : Pick m) :
    matrixValue base (p.form R) = p.value R base := by
  cases p with
  | norm a => exact mv_gap R base a.A
  | pivot w b u l h => exact mv_gap R base (H w b u l h).A
  | keep _ T P t _ => exact mv_delta R base T P t
theorem good (p : Pick m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check R f = true) (hg : 0 ≤ eval (p.form R) x) : Goal R x := by
  cases p with
  | norm a => exact good_policy R a f x hs hx hf hc hg
  | pivot w b u l h =>
    rw [Pick.check] at hc
    obtain ⟨hw,hu,hl,hh⟩ := of_decide_eq_true hc
    exact good_policy R (H w b u l h) f x hs hx hf (hpivot w b u l h f hw hu hl hh) hg
  | keep w T P t c =>
    rw [Pick.check] at hc
    obtain ⟨_,h,hi⟩ := of_decide_eq_true hc
    exact valid R f x hs hx hf T P t c h hi hg
def left (ps : List (Pick m)) : Q :=
  combination (ps.map fun p => (p.weight, p.form R))
theorem mixture (ps : List (Pick m)) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hn : ps ≠ []) (hc : ∀ p ∈ ps, p.check R f = true) (hg : 0 ≤ eval (left R ps) x) : Goal R x := by
  by_contra h
  have bad (p : Pick m) (hp : p ∈ ps) : (p.weight : ℝ) * eval (p.form R) x < 0 := by
    have hw := Pick.pos R p f (hc p hp)
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hw) (lt_of_not_ge fun he =>
      h (good R p f x hs hx hf (hc p hp) he))
  have neg : eval (left R ps) x < 0 := by
    simp only [left, eval_combination, List.map_map, Function.comp_def]
    cases ps with
    | nil => exact (hn rfl).elim
    | cons t ts =>
      rw [List.map_cons,List.sum_cons]
      apply add_neg_of_neg_of_nonpos (bad t List.mem_cons_self)
      apply sum_nonpos
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (bad p (List.mem_cons_of_mem _ hp)).le
  exact (not_lt_of_ge hg) neg
structure Packet (m : ℕ) where
  bits : ℕ
  ps : List (Pick m)
  pt : List (ProductTerm m)
  st : List (SquareTerm 13) := []
def Packet.bound (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * p.bound).sum + genBound f c.pt c.st 0 0
def Packet.masked (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * p.value R (FastPacked.base c.bits)).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
def Packet.check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check R f) &&
    decide (2 * c.bound f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (c.masked R f)
theorem Packet.sound (c : Packet m) (f : Fin m → L) (hc : c.check R f = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : Goal R x := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hn,hp⟩, hguard⟩, hmask⟩
  apply mixture R c.ps f x hs hx hf hn hp
  let den : Q := fun _ _ => 0
  let q := sub (left R c.ps) (generators f c.pt c.st 0 den)
  have hcap : Cap q (c.bound f) := by
    apply cap_sub _ (cap_generators f c.pt c.st 0 den 0 (fun i j => le_of_eq (abs_zero)))
    exact cap_combination c.ps Pick.weight (fun p => p.form R) (fun p => p.bound)
      fun p _ => cap_pick R p
  have hm : PackedGuardMask.check c.bits 213 (SidonResidual.maskedValue c.bits q) = true := by
    have hZ : matrixValue (FastPacked.base c.bits) den = 0 := by simp [matrixValue,den]
    simpa only [q, left, SidonResidual.maskedValue, mv_sub, mv_combination, mv_pick, List.map_map,
      Function.comp_def, mv_generators, hZ, masked] using hmask
  have hM0 : 0 ≤ c.bound f := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask c.bits (c.bound f) q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hm x hx
  unfold q at hpos
  rw [eval_sub] at hpos
  exact (eval_generators_nonneg f c.pt c.st 0 den x hf (by simp [den,eval])).trans (sub_nonneg.mp hpos)

def unpack (stride data : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => data % stride :: unpack stride (data/stride) n

def deltas (n small wide skip : ℕ) (data index : ℕ) : ℕ → List (ProductTerm (n+1))
  | 0 => []
  | k+1 =>
    let a := if data%2=0 then 2^skip else (n+1)*(n+1)
    let b := if data/2%2=0 then 2^small else 2^wide
    let idx := index+data/4%a
    let weight := data/(4*a)%b+1
    (weight,Fin.ofNat (n+1) (idx/(n+1)),Fin.ofNat (n+1) idx) ::
      deltas n small wide skip (data/(4*a*b)) (idx+1) k

def products (n data : ℕ) : List (ProductTerm (n+1)) :=
  deltas n (data/128%512) (data/65536%512) (data/33554432%16)
    (data/536870912) 0 (data%128)

def signed (b d : ℕ) : ℤ := ((d % (2^(b+1)) : ℕ) : ℤ) - (2^b : ℕ)
def table (n b t : ℕ) (i : Fin n) (j : V) : ℤ :=
  signed b (t / 2^((13*i.val+j.val)*(b+1)))
def unpackL (b t : ℕ) : L := fun j => signed b (t / 2^(j.val*(b+1)))
def insert (b p t : ℕ) : ℕ := p%2^(13*(b+1)) + 2^(13*(b+1))*t
theorem lowDigit (b p t j : ℕ) (hj : j < 13) :
    signed b (insert b p t / 2^(j*(b+1))) = signed b (p / 2^(j*(b+1))) := by
  have h : j*(b+1) + (b+1) + ((12-j)*(b+1)) = 13*(b+1) := by
    have e : j + 1 + (12-j) = 13 := by omega
    simpa only [add_mul, one_mul] using congrArg (fun a => a * (b+1)) e
  have hmod (z : ℕ) :
      (z%2^(13*(b+1))) / 2^(j*(b+1)) % 2^(b+1) = z / 2^(j*(b+1)) % 2^(b+1) := by
    rw [← h,pow_add 2 (j*(b+1)+(b+1)),pow_add 2 (j*(b+1)),
      mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  unfold signed
  have u : insert b p t % 2^(13*(b+1)) = p % 2^(13*(b+1)) := by
    rw [insert,Nat.add_mul_mod_self_left,Nat.mod_mod]
  rw [← hmod (insert b p t), u, hmod]
theorem table_first (n b p t : ℕ) :
    table (n+1) b (insert b p t) 0 = unpackL b p := by
  funext j
  simp only [table, Fin.val_zero, mul_zero, zero_add, unpackL, lowDigit _ _ _ _ j.isLt]
theorem table_rest (n b p t : ℕ) (i : Fin n) :
    table (n+1) b (insert b p t) i.succ = table n b t i := by
  funext j
  have h : (13*i.succ.val+j.val)*(b+1)=13*(b+1)+(13*i.val+j.val)*(b+1) := by
    rw [Fin.val_succ]; ring
  have he : insert b p t / 2^(13*(b+1)) = t := by
    rw [insert, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
  simp only [table,h,pow_add,← Nat.div_div_eq_div_mul,he]
theorem table_ok (n b p t : ℕ) (x : V → ℝ) (h : 0 ≤ evalLinear (unpackL b p) x)
    (hf : ∀ i, 0 ≤ evalLinear (table n b t i) x) :
    ∀ i, 0 ≤ evalLinear (table (n+1) b (insert b p t) i) x := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [table_first] using h
  | succ j => simpa only [table_rest] using hf j

def readImp (n d : ℕ) : Imp (n+1) × ℕ :=
  if d%2 = 0 then (⟨1,[(1,Fin.ofNat (n+1) (d/2))]⟩,d/(2*(n+1)))
  else
    let count := d/2%16
    if count = 0 then (⟨1,[]⟩,d/32)
    else
      let w := d/32%64+1
      let den := d/2048%2^w+1
      let rest := d/(2048*2^w)
      let stride := (n+1)*2^w
      (⟨den,(unpack stride rest count).map fun u => (u/(n+1)+1,Fin.ofNat (n+1) u)⟩,rest / stride^count)
def policy (n d : ℕ) : Pick (n+1) :=
  let tag := d%16
  let mask := d/16%8192
  let a := readImp n (d/131072)
  if tag = 0 then .norm (N a.2 mask a.1)
  else if tag = 14 then .keep (a.2/131072) (fun i => mask.testBit i.val)
    (fun i => (a.2%8192).testBit i.val) (a.2/8192%16) a.1
  else
    let b := readImp n a.2
    .pivot b.2 mask (Fin.ofNat 13 (tag-1)) a.1 b.1
def sqrs (d : ℕ) : List (SquareTerm 13) :=
  let count := d%128
  let b := d/128%64
  let w := d/8192%512
  let Q := 2^(13*(b+1))
  (unpack (Q*2^w) (d/4194304) count).map fun u => (u/Q,unpackL b u)

def decode (n : ℕ) (ps : List ℕ) (pt st : ℕ) : Packet (n+1) :=
  ⟨128,ps.map (policy n),products n pt,sqrs st⟩
def negative (b p : ℕ) : ℕ :=
  2^(b+1)*((2^(13*(b+1))-1)/(2^(b+1)-1))-p
inductive Tree where
  | win (ps : List ℕ) (pt st : ℕ)
  | cut (p : ℕ) (l r : Tree)

def Tree.check (b n t : ℕ) : Tree → Bool
  | .win ps pt st => (decode n ps pt st).check R (table (n+1) b t)
  | .cut p l r =>
    let q := negative b p
    decide (∀ j, unpackL b q j = -unpackL b p j) &&
      l.check b (n+1) (insert b p t) && r.check b (n+1) (insert b q t)
theorem Tree.sound (tree : Tree) (b n t : ℕ) (hc : tree.check R b n t = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (table (n+1) b t j) x) : Goal R x := by
  induction tree generalizing n t with
  | win ps pt st =>
    exact Packet.sound R (decode n ps pt st) (table (n+1) b t) hc x hs hx hf
  | cut p l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : 0 ≤ evalLinear (unpackL b p) x
    · exact il _ _ hc.1.2 (table_ok _ _ _ _ _ h hf)
    · have he : evalLinear (unpackL b (negative b p)) x = -evalLinear (unpackL b p) x := by
        unfold evalLinear
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hc.1.1 j, Int.cast_neg, neg_mul]
      exact ir _ _ hc.2 (table_ok _ _ _ _ _ (he.ge.trans' (neg_nonneg.mpr (le_of_not_ge h))) hf)
end H1Mix.DProof

namespace SparseThirteen
open H1Mix H1Mix.DProof
def masks : V → ℕ := ![6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555]
def graph (i j : V) : Prop := (masks i).testBit j.val = true
instance (i j : V) : Decidable (graph i j) := by unfold graph; infer_instance
def code : ℕ := 76456130565322321462001032764601896137368704402214557323286320715075399594497897310606032390859533430946087181709892793438279681566185095161118435208541347008458918462246120145403817613441118395513764085395961799371184401231791089144961910410132347647051769237585014407256359741852999711056045790956925272301918182057559508601477726671673347391441979311006279082944214574464505416028571379287773590061135379283965875930543653362322239024633366821

/- The arithmetic Tree type and the fork interface follow the public Vega file
   in PR #261787. The graph and all rows and certificates used here are new
   data for the 13-site target in PR #384102. -/
abbrev State := ℕ × ℕ
def base : State := (37,code)
def a (s : State) (p : ℕ) : State := (s.1+1,insert 2 p s.2)
def b (s : State) (p : ℕ) : State := a s (negative 2 p)
def Covers (s : State) : Prop := ∃ t : Tree, Tree.check graph 2 s.1 s.2 t = true
theorem win (s : State) (t : Tree) (h : Tree.check graph 2 s.1 s.2 t = true) : Covers s := ⟨t,h⟩
theorem fork (s : State) (p : ℕ)
    (e : ∀ j, unpackL 2 (negative 2 p) j = -unpackL 2 p j)
    (l : Covers (a s p)) (r : Covers (b s p)) : Covers s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨.cut p x y,?_⟩
  simp only [Tree.check,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true e,hx⟩,hy⟩
end SparseThirteen

/- General fractional rounding and homomorphism lift from Erdos128.erdos_128.R2.H2.R2.H2.R1 in open-math-agents, Apache-2.0. -/
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1
/- ### Part 1: Fractional-to-Integral Sparse-Half Rounding Lemma -/

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤ (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) = f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1; simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2; simp only [δ, if_neg h1, ite_true]; ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V), (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]; nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; linarith
  nlinarith

lemma fractional_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2)
    (hquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∑ x : V, g x) = (Fintype.card V : ℝ) / 2 →
      25 * (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) ≤ (Fintype.card V : ℝ) ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 from
    h (Fintype.card V) f (Finset.card_filter_le _ _) hf01 hsum hquad
  intro m
  induction m with
  | zero =>
    intro g hcnt hg01 hgsum hgquad
    have hzero : ∀ x : V, g x = 0 ∨ g x = 1 := by
      intro x
      have hx : x ∉ Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1) := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcnt)]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
      have := hg01 x
      rcases hx with h1 | h2 <;> [left; right] <;> linarith
    let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
    refine ⟨(S : Set V), ?_, ?_⟩
    · have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have h1 : (∑ x : V, g x) = ∑ x ∈ S, (1 : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          · intro x _ hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hzero x with h0 | h1
            · exact h0
            · exact (hx h1).elim
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Set.ncard_coe_finset]
      have h2S : (2 * (S.card : ℝ)) = (Fintype.card V : ℝ) := by linarith
      have h2Sn : 2 * S.card = Fintype.card V := by exact_mod_cast h2S
      omega
    · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
      have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
          ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
        rw [h2e, Nat.cast_sum]
        calc
          (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
              = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.card_filter, Nat.cast_sum]
                exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
          _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                · intro x _ _
                  refine Finset.sum_nonneg fun y _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
                · refine Finset.sum_le_sum fun x _ => ?_
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
      have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
        push_cast at hreal ⊢; linarith
      exact_mod_cast h50r
  | succ m ih =>
    intro g hcnt hg01 hgsum hgquad
    let F : Finset V := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)
    by_cases hF1 : F.card ≤ 1
    · let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
      refine ⟨(S : Set V), ?_, ?_⟩
      · have hsum_le : (∑ x : V, g x) < (S.card : ℝ) + 1 := by
          have hdisj : Disjoint S F := by
            rw [Finset.disjoint_left]; intro x hxS hxF
            have := (Finset.mem_filter.mp hxS).2
            have := (Finset.mem_filter.mp hxF).2.2
            linarith
          have hsub : (∑ x : V, g x) = (∑ x ∈ S, g x) + ∑ x ∈ F, g x := by
            rw [← Finset.sum_union hdisj]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_union, S, F, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and_or, not_lt] at hx
            have := hg01 x
            rcases hx.2 with h0 | h1
            · linarith
            · exfalso; exact hx.1 (by linarith)
          have hSval : ∑ x ∈ S, g x = (S.card : ℝ) := by
            calc ∑ x ∈ S, g x = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = (S.card : ℝ) := by simp
          have hFval : ∑ x ∈ F, g x < 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
            · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
            · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
              rw [hw, Finset.sum_singleton]
              have hwm : w ∈ F := by rw [hw]; simp
              exact (Finset.mem_filter.mp hwm).2.2
          linarith
        rw [Set.ncard_coe_finset]
        have hlt : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by linarith
        have hltn : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast hlt
        omega
      · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
        have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
            ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
          rw [h2e, Nat.cast_sum]
          calc
            (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
                = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_filter, Nat.cast_sum]
                  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
            _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                  rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
            _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                  · intro x _ _
                    refine Finset.sum_nonneg fun y _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
                  · refine Finset.sum_le_sum fun x _ => ?_
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
        have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
          push_cast at hreal ⊢; linarith
        exact_mod_cast h50r
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      have ha := (Finset.mem_filter.mp haF).2
      have hb := (Finset.mem_filter.mp hbF).2
      have hor : (∑ y : V, if G.Adj a y then g y else 0) ≤ (∑ y : V, if G.Adj b y then g y else 0) ∨
          (∑ y : V, if G.Adj b y then g y else 0) ≤ (∑ y : V, if G.Adj a y then g y else 0) :=
        le_total _ _
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤ (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases hor with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (1 - g u) (g v)
      have ht_pos : 0 < t := lt_min (by linarith) hv.1
      let g' : V → ℝ := fun x => if x = u then g u + t else if x = v then g v - t else g x
      have hg'01 : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := by
        intro x
        by_cases h1 : x = u
        · subst h1; simp only [g', ite_true]
          have hle1 : t ≤ 1 - g x := min_le_left _ _
          constructor <;> linarith
        · by_cases h2 : x = v
          · subst h2; simp only [g', if_neg h1, ite_true]
            have hle2 : t ≤ g x := min_le_right _ _
            constructor <;> linarith
          · simp only [g', if_neg h1, if_neg h2]; exact hg01 x
      have hg'sum : (∑ x : V, g' x) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) = ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hg'quad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then g' x * g' y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have hle := quad_shift_le G g u v huv t (le_of_lt ht_pos) hdeg
        linarith
      have hF'sub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst h1; exact huF
          · by_cases h2 : x = v
            · subst h2; exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (1 - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have : u ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact huF
            have hlt := (Finset.mem_filter.mp this).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt; linarith
          · have : v ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact hvF
            have hgt := (Finset.mem_filter.mp this).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt; linarith
      have hcard_lt : (Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1)).card < F.card :=
        Finset.card_lt_card hF'sub
      dsimp only [F] at hcard_lt
      exact ih g' (by omega) hg'01 hg'sum hg'quad

/- ### Part 2: Homomorphism Lift from Weighted Vega Graph to G -/

lemma hom_lift_fractional {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : W → W → Prop) [DecidableRel R]
    (hn : 0 < Fintype.card V)
    (φ : V → W) (hφ : ∀ x y : V, G.Adj x y → R (φ x) (φ y))
    (s : W → ℝ)
    (hs01 : ∀ z : W, 0 ≤ s z ∧ s z ≤ ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ) / (Fintype.card V : ℝ))
    (hssum : (∑ z : W, s z) = 1 / 2)
    (hsquad : 25 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0) ≤ 1) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let c : W → ℕ := fun z => (Finset.univ.filter (fun x : V => φ x = z)).card
  let f : V → ℝ := fun x => (Fintype.card V : ℝ) * s (φ x) / (c (φ x) : ℝ)
  have hc_pos : ∀ x : V, (0 : ℝ) < (c (φ x) : ℝ) := by
    intro x
    have hmem : x ∈ Finset.univ.filter (fun y : V => φ y = φ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have : 0 < c (φ x) := Finset.card_pos.mpr ⟨x, hmem⟩
    exact_mod_cast this
  have hf01 : ∀ x : V, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    have hcx := hc_pos x
    have hsx := hs01 (φ x)
    dsimp only [f]
    constructor
    · exact div_nonneg (mul_nonneg (le_of_lt hnR) hsx.1) (le_of_lt hcx)
    · rw [div_le_one hcx]
      have hmul : s (φ x) * (Fintype.card V : ℝ) ≤ (c (φ x) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsx.2 (le_of_lt hnR)
        rwa [div_mul_cancel₀ _ (ne_of_gt hnR)] at this
      linarith
  have hfiber_sum : ∀ z : W, (∑ x ∈ Finset.univ.filter (fun x : V => φ x = z), f x) =
      (Fintype.card V : ℝ) * s z := by
    intro z
    by_cases hcz : c z = 0
    · have hemp : Finset.univ.filter (fun x : V => φ x = z) = ∅ := Finset.card_eq_zero.mp hcz
      rw [hemp, Finset.sum_empty]
      have hsz := hs01 z
      have hczR : ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ) = 0 := by exact_mod_cast hcz
      rw [hczR, zero_div] at hsz
      have : s z = 0 := le_antisymm hsz.2 hsz.1
      rw [this, mul_zero]
    · have hczR : (c z : ℝ) ≠ 0 := by exact_mod_cast hcz
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : V => φ x = z),
          f x = (Fintype.card V : ℝ) * s z / (c z : ℝ) := by
        intro x hx; dsimp only [f]; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      change (c z : ℝ) * ((Fintype.card V : ℝ) * s z / (c z : ℝ)) = (Fintype.card V : ℝ) * s z
      rw [mul_div_cancel₀ _ hczR]
  have hfsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2 := by
    have hpart : (∑ x : V, f x) = ∑ z : W, ∑ x ∈ Finset.univ.filter (fun x : V => φ x = z), f x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
    rw [hpart]
    simp_rw [hfiber_sum, ← Finset.mul_sum, hssum]
    ring
  have hfquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hstep1 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤
        ∑ x : V, ∑ y : V, if R (φ x) (φ y) then f x * f y else 0 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hG : G.Adj x y
      · rw [if_pos hG, if_pos (hφ x y hG)]
      · rw [if_neg hG]
        split_ifs
        · exact mul_nonneg (hf01 x).1 (hf01 y).1
        · exact le_refl 0
    have hstep2 : (∑ x : V, ∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
        (Fintype.card V : ℝ) ^ 2 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0) := by
      have hinner : ∀ x : V, (∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) := by
        intro x
        have hpart : (∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
            ∑ b : W, ∑ y ∈ Finset.univ.filter (fun y : V => φ y = b),
              if R (φ x) (φ y) then f x * f y else 0 := by
          symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hpart, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hR : R (φ x) b
        · rw [if_pos hR]
          have h1 : ∀ y ∈ Finset.univ.filter (fun y : V => φ y = b),
              (if R (φ x) (φ y) then f x * f y else 0) = f x * f y := by
            intro y hy; rw [(Finset.mem_filter.mp hy).2, if_pos hR]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hfiber_sum b]
        · rw [if_neg hR, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2, if_neg hR]
      simp_rw [hinner]
      have hpart2 : (∑ x : V, f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0)) =
          ∑ a : W, ∑ x ∈ Finset.univ.filter (fun x : V => φ x = a),
            f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) := by
        symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hpart2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ x ∈ Finset.univ.filter (fun x : V => φ x = a),
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) =
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R a b then s b else 0) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hfiber_sum a]
      have h2 : ∑ b : W, (if R a b then s a * s b else 0) = s a * ∑ b : W, (if R a b then s b else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> ring
      rw [h2]; ring
    have hmul : 25 * ((Fintype.card V : ℝ) ^ 2 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0)) ≤
        (Fintype.card V : ℝ) ^ 2 := by
      have hsq : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  exact fractional_round G f hf01 hfsum hfquad

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1

/-!
A certificate for the specific graph implies the exact official H2. Only the
rounding and independence lemmas from the other reductions are used, with
no unproved hypotheses from those reductions.
-/
namespace SparseThirteen
open Finset SimpleGraph H1Mix H1Mix.QuadraticCertificate H1Mix.SidonPacking H1Mix.DProof
open OMA.R_Erdos128_erdos_128_R2
open OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1

def idxA : V → V := ![1,0,3,2,6,7,4,5,8,10,9,12,11]
def idxB : V → V := ![2,3,0,1,5,4,7,6,8,11,12,9,10]
def cell (m : ℕ) : Finset V := univ.filter (fun i => m.testBit i.val = true)
def M : Fin 23 → ℕ := ![15,75,1555,23,1603,561,45,53,1472,6528,4544,1218,142,6284,202,4296,1808,816,2352,6432,1856,6188,2100]
def e (j : V) : L := fun i => if i = j then 1 else 0
def cap (S : Finset V) : L := fun i => 2 - if i ∈ S then 5 else 0
def comparison (s t : ℕ) : L := fun i =>
  (if i ∈ cell s then 1 else 0) - (if i ∈ cell t then 1 else 0)
def initial (j : Fin 38) : L :=
  if h : j.val < 13 then e ⟨j.val,h⟩
  else if h : j.val < 36 then cap (cell (M ⟨j.val-13,by omega⟩))
  else if j.val = 36 then comparison 1619 6316 else comparison 63 207
set_option maxHeartbeats 4000000 in
theorem rows_eq : ∀ j i, table 38 2 code j i = initial j i := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem indM : ∀ j, ∀ i ∈ cell (M j), ∀ k ∈ cell (M j), ¬ graph i k := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem noTriangles : ∀ i j k, graph i j → graph j k → ¬ graph i k := by decide +kernel
theorem reindex : ∀ i j, graph i j → graph (idxA i) (idxA j) ∧ graph (idxB i) (idxB j) := by
  decide +kernel
theorem of_masks : ∀ i j : V,
    (((#[6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555] : Array ℕ)[i.val]?).getD 0).testBit j.val = true →
      graph i j := by decide +kernel

variable {α : Type} [Fintype α]
def pre (f : α → V) (s : ℕ) : Finset α := univ.filter fun i => f i ∈ cell s
def Maps (G : SimpleGraph α) (f : α → V) := ∀ x y, G.Adj x y → graph (f x) (f y)
lemma pre_map (f : α → V) (u : V → V) (s t : ℕ)
    (h : ∀ i, u i ∈ cell s ↔ i ∈ cell t) : pre (u ∘ f) s = pre f t := by
  ext i
  simp only [pre,mem_filter,Function.comp_apply,h]
lemma orient (G : SimpleGraph α) (f : α → V) (h : Maps G f) :
    ∃ g, Maps G g ∧ (pre g 6316).card ≤ (pre g 1619).card ∧ (pre g 207).card ≤ (pre g 63).card := by
  have h1 : ∃ g, Maps G g ∧ (pre g 6316).card ≤ (pre g 1619).card := by
    rcases le_total (pre f 6316).card (pre f 1619).card with hv|hv
    · exact ⟨f,h,hv⟩
    · refine ⟨idxB ∘ f, fun x y a => (reindex _ _ (h x y a)).2, ?_⟩
      rw [pre_map f idxB 6316 1619 (by decide +kernel),pre_map f idxB 1619 6316 (by decide +kernel)]
      exact hv
  obtain ⟨g,hg,hv⟩ := h1
  rcases le_total (pre g 207).card (pre g 63).card with hw|hw
  · exact ⟨g,hg,hv,hw⟩
  · refine ⟨idxA ∘ g, fun x y a => (reindex _ _ (hg x y a)).1, ?_, ?_⟩
    · rw [pre_map g idxA 6316 6316 (by decide +kernel),pre_map g idxA 1619 1619 (by decide +kernel)]
      exact hv
    · rw [pre_map g idxA 207 63 (by decide +kernel),pre_map g idxA 63 207 (by decide +kernel)]
      exact hw

noncomputable def wt (f : α → V) (i : V) : ℝ :=
    ((univ.filter (fun x => f x = i)).card : ℝ) / Fintype.card α
lemma mass (f : α → V) (s : ℕ) : ∑ i ∈ cell s, wt f i =
    ((pre f s).card : ℝ) / Fintype.card α := by
  simp only [wt, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, pre]
lemma mass_all (f : α → V) (hn : 0 < (Fintype.card α : ℝ)) : ∑ i, wt f i = 1 := by
  simp only [wt, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp [div_self hn.ne']
lemma ev_comp (f : α → V) (s t : ℕ) (le : (pre f t).card ≤ (pre f s).card) :
    0 ≤ evalLinear (comparison s t) (wt f) := by
  have a : evalLinear (comparison s t) (wt f) = (∑ i ∈ cell s,wt f i) - ∑ i ∈ cell t,wt f i := by
    simp [evalLinear,comparison,sub_mul,sum_sub_distrib,ite_mul]
  rw [a,mass,mass]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast le) (Nat.cast_nonneg _))
lemma ev_caps (f : α → V) (s : ℕ) (hm : ∑ i, wt f i = 1)
    (h : 5 * (pre f s).card < 2 * Fintype.card α) :
    0 ≤ evalLinear (cap (cell s)) (wt f) := by
  have a : evalLinear (cap (cell s)) (wt f) =
      2 * (∑ i,wt f i) - 5 * (∑ i ∈ cell s,wt f i) := by
    simp [evalLinear,cap,sub_mul,sum_sub_distrib,ite_mul,mul_sum]
  rw [a,hm,mass,mul_one,← mul_div_assoc]
  have hn : 0 < Fintype.card α := by omega
  exact sub_nonneg.mpr ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < Fintype.card α)).2
    (by exact_mod_cast h.le))

lemma take_half (G : SimpleGraph α) (S : Set α) (hs : 2*S.ncard + 1 ≥ Fintype.card α)
    (hb : 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card α ^ 2) :
    ∃ T : Finset α, T.card = Fintype.card α / 2 ∧
      50 * (G.induce (T : Set α)).edgeSet.ncard ≤ Fintype.card α ^ 2 := by
  classical
  have sheq : S.ncard = S.toFinset.card := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show Fintype.card α/2 ≤ S.toFinset.card by omega)
  refine ⟨T,hc,?_⟩
  have h' : 2 * (G.induce (T : Set α)).edgeSet.ncard ≤ 2 * (G.induce S).edgeSet.ncard := by
    rw [two_mul_induce_edgeSet_ncard G T, ← Set.coe_toFinset S, two_mul_induce_edgeSet_ncard G S.toFinset]
    exact (sum_le_sum (fun i _ => card_le_card (filter_subset_filter (G.Adj i) ht))).trans
      (sum_le_sum_of_subset ht)
  omega

/-- The only outstanding input is a checked, exhaustive tree over the 38 initial inequalities. -/
theorem of_cover (tree : Covers base) :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H2 := by
  classical
  intro α inst G f hf
  by_cases hzero : Fintype.card α = 0
  · refine ⟨∅, by simp [hzero], ?_⟩
    have hz := two_mul_induce_edgeSet_ncard G (∅ : Finset α)
    rw [sum_empty] at hz
    omega
  have hn : 0 < Fintype.card α := Nat.pos_of_ne_zero hzero
  have hnR : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hn
  obtain ⟨g,hg,ha,hb⟩ := orient G f (fun x y e => of_masks _ _ (hf x y e))
  by_contra bad
  have hH : ∀ S : Set α, 2*S.ncard + 1 ≥ Fintype.card α →
      50 * (G.induce S).edgeSet.ncard > Fintype.card α ^ 2 := by
    intro S h
    exact lt_of_not_ge (fun h' => bad (take_half G S h h'))
  have ht : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hS.2
    exact noTriangles _ _ _ (hg i j (hS.1 (by simp) (by simp) hij))
      (hg j k (hS.1 (by simp) (by simp) hjk)) (hg i k (hS.1 (by simp) (by simp) hik))
  have hcap (j : Fin 23) : 5 * (pre g (M j)).card < 2 * Fintype.card α := by
    rw [← Set.ncard_coe_finset]
    apply five_mul_indep_lt_two_mul_card G ht hH
    intro x hx y hy _ hxy
    exact indM j _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (hg x y hxy)
  have hp : ∀ i, 0 ≤ wt g i := fun i => div_nonneg (Nat.cast_nonneg _) hnR.le
  have hm := mass_all g hnR
  have hrow : ∀ j, 0 ≤ evalLinear (table 38 2 code j) (wt g) := by
    intro j
    rw [funext (rows_eq j)]
    unfold initial
    split
    · simpa [e,evalLinear,ite_mul] using hp (⟨j.val,by assumption⟩ : V)
    split
    · exact ev_caps g _ hm (hcap _)
    split
    · exact ev_comp g _ _ ha
    · exact ev_comp g _ _ hb
  obtain ⟨t,hit⟩ := tree
  obtain ⟨s,hs,hm',he⟩ := Tree.sound graph t 2 37 code hit (wt g) hm hp hrow
  obtain ⟨S,htS,heS⟩ := hom_lift_fractional G graph hn g hg s hs hm' he
  exact bad (take_half G S htS heS)
end SparseThirteen

/- A cheap, uniform cap on entries and a specialized packed value for the pivot
   and keep policies. This optimization proves that the original check passes. -/
namespace SparseThirteen.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma zabs (l : V → ℤ) (b : ℤ) (h : ∀ i, |l i| ≤ b) : linNorm l ≤ 13 * b := by
  rw [linNorm,z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma zbound (l : V → ℤ) (b : ℤ) (h : ∀ i, l i ≤ b) : z13 l ≤ 13 * b := by
  rw [z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma mat_le (A : Q) (h : ∀ i j, |A i j| ≤ 2) : matNorm A ≤ 338 := by
  unfold matNorm
  exact (zbound _ _ (fun i => zabs _ _ (h i))).trans (by norm_num)

lemma mat_pos (A : Q) : 0 ≤ matNorm A := by
  rw [matNorm,z13_eq]
  exact sum_nonneg (fun i _ => norm_nonneg _)

lemma gap_cap (A : Q) (h : ∀ i j, |A i j| ≤ 2) : gapBound A ≤ 4000000 := by
  have ht : linNorm (total A) ≤ 676 := by
    apply (zabs (total A) 52 ?_).trans (by norm_num)
    intro j
    rw [total,abs_mul,z13_eq]
    have u : |∑ i, A i j| ≤ 26 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact (zabs (fun i => A i j) 2 (fun i => h i j) |>.trans (by norm_num)) |>.trans'
        (by simp only [linNorm,z13_eq,le_refl])
    norm_num
    linarith only [u]
  have ha := mat_le A h
  unfold gapBound
  have u := mul_self_le_mul_self (H1Mix.AffineCoeffBound.norm_nonneg (total A)) ht
  have v := mul_self_le_mul_self (mat_pos A) ha
  rw [sq]
  linarith only [u,v]

def bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot _ _ _ _ _ => 4000000
  | .keep _ _ _ t _ => 12000000 + 169 * (4*(t:ℤ) + (t:ℤ)^2)

lemma bound_ge (p : Pick m) : p.bound ≤ bound p := by
  cases p with
  | norm p => exact le_rfl
  | pivot w b u l h =>
    apply gap_cap
    intro i j
    simp only [H]
    split_ifs <;> norm_num
  | keep w T P t c =>
    have hu : matNorm (part T) ≤ 338 := by
      apply mat_le
      intro i j
      simp only [part]
      split_ifs <;> norm_num
    have hv := mul_self_le_mul_self (mat_pos _) hu
    have hm : linNorm (surplus T) ≤ 13 := by
      apply (zabs _ 1 ?_).trans (by norm_num)
      intro i
      simp only [surplus]
      split_ifs <;> norm_num
    have ho : linNorm one = 13 := by decide +kernel
    have hw : linNorm (price T P t) ≤ 13*(4*(t:ℤ)+(t:ℤ)^2) := by
      apply zabs
      intro i
      simp only [price]
      split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (t:ℤ)]
    have h' := mul_le_mul hm hw (norm_nonneg _) (by norm_num : (0:ℤ) ≤ 13)
    simp only [Pick.bound,bound,db,ho]
    rw [sq (matNorm _)]
    linarith only [hv,h']

def cap (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * bound p).sum + genBound f c.pt c.st 0 0
lemma cap_ok (c : Packet m) (f : Fin m → L) : c.bound f ≤ cap c f := by
  apply add_le_add_left
  suffices ∀ ps : List (Pick m), (ps.map fun p => (p.weight : ℤ) * p.bound).sum ≤
      (ps.map fun p => (p.weight : ℤ) * bound p).sum from this c.ps
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound_ge _) (by positivity)) ih
end SparseThirteen.Quick

namespace SparseThirteen.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def ee (x : V → ℤ) : ℤ := 2 * (x 0 * x 7 +
    x 0 * x 8 +
    x 0 * x 11 +
    x 0 * x 12 +
    x 1 * x 5 +
    x 1 * x 8 +
    x 1 * x 11 +
    x 1 * x 12 +
    x 2 * x 6 +
    x 2 * x 8 +
    x 2 * x 9 +
    x 2 * x 10 +
    x 3 * x 4 +
    x 3 * x 8 +
    x 3 * x 9 +
    x 3 * x 10 +
    x 4 * x 6 +
    x 4 * x 7 +
    x 4 * x 12 +
    x 5 * x 6 +
    x 5 * x 7 +
    x 5 * x 10 +
    x 6 * x 11 +
    x 7 * x 9 +
    x 9 * x 11 +
    x 9 * x 12 +
    x 10 * x 11 +
    x 10 * x 12)
def calcEnergy (x : V → ℤ) : ℤ := z13 fun i => z13 fun j => if graph i j then x i * x j else 0
set_option maxHeartbeats 6000000 in
theorem ee_ok (x : V → ℤ) : calcEnergy x = ee x := by
  have a0_0 : graph 0 0 ↔ False := by decide
  have a0_1 : graph 0 1 ↔ False := by decide
  have a0_2 : graph 0 2 ↔ False := by decide
  have a0_3 : graph 0 3 ↔ False := by decide
  have a0_4 : graph 0 4 ↔ False := by decide
  have a0_5 : graph 0 5 ↔ False := by decide
  have a0_6 : graph 0 6 ↔ False := by decide
  have a0_7 : graph 0 7 ↔ True := by decide
  have a0_8 : graph 0 8 ↔ True := by decide
  have a0_9 : graph 0 9 ↔ False := by decide
  have a0_10 : graph 0 10 ↔ False := by decide
  have a0_11 : graph 0 11 ↔ True := by decide
  have a0_12 : graph 0 12 ↔ True := by decide
  have a1_0 : graph 1 0 ↔ False := by decide
  have a1_1 : graph 1 1 ↔ False := by decide
  have a1_2 : graph 1 2 ↔ False := by decide
  have a1_3 : graph 1 3 ↔ False := by decide
  have a1_4 : graph 1 4 ↔ False := by decide
  have a1_5 : graph 1 5 ↔ True := by decide
  have a1_6 : graph 1 6 ↔ False := by decide
  have a1_7 : graph 1 7 ↔ False := by decide
  have a1_8 : graph 1 8 ↔ True := by decide
  have a1_9 : graph 1 9 ↔ False := by decide
  have a1_10 : graph 1 10 ↔ False := by decide
  have a1_11 : graph 1 11 ↔ True := by decide
  have a1_12 : graph 1 12 ↔ True := by decide
  have a2_0 : graph 2 0 ↔ False := by decide
  have a2_1 : graph 2 1 ↔ False := by decide
  have a2_2 : graph 2 2 ↔ False := by decide
  have a2_3 : graph 2 3 ↔ False := by decide
  have a2_4 : graph 2 4 ↔ False := by decide
  have a2_5 : graph 2 5 ↔ False := by decide
  have a2_6 : graph 2 6 ↔ True := by decide
  have a2_7 : graph 2 7 ↔ False := by decide
  have a2_8 : graph 2 8 ↔ True := by decide
  have a2_9 : graph 2 9 ↔ True := by decide
  have a2_10 : graph 2 10 ↔ True := by decide
  have a2_11 : graph 2 11 ↔ False := by decide
  have a2_12 : graph 2 12 ↔ False := by decide
  have a3_0 : graph 3 0 ↔ False := by decide
  have a3_1 : graph 3 1 ↔ False := by decide
  have a3_2 : graph 3 2 ↔ False := by decide
  have a3_3 : graph 3 3 ↔ False := by decide
  have a3_4 : graph 3 4 ↔ True := by decide
  have a3_5 : graph 3 5 ↔ False := by decide
  have a3_6 : graph 3 6 ↔ False := by decide
  have a3_7 : graph 3 7 ↔ False := by decide
  have a3_8 : graph 3 8 ↔ True := by decide
  have a3_9 : graph 3 9 ↔ True := by decide
  have a3_10 : graph 3 10 ↔ True := by decide
  have a3_11 : graph 3 11 ↔ False := by decide
  have a3_12 : graph 3 12 ↔ False := by decide
  have a4_0 : graph 4 0 ↔ False := by decide
  have a4_1 : graph 4 1 ↔ False := by decide
  have a4_2 : graph 4 2 ↔ False := by decide
  have a4_3 : graph 4 3 ↔ True := by decide
  have a4_4 : graph 4 4 ↔ False := by decide
  have a4_5 : graph 4 5 ↔ False := by decide
  have a4_6 : graph 4 6 ↔ True := by decide
  have a4_7 : graph 4 7 ↔ True := by decide
  have a4_8 : graph 4 8 ↔ False := by decide
  have a4_9 : graph 4 9 ↔ False := by decide
  have a4_10 : graph 4 10 ↔ False := by decide
  have a4_11 : graph 4 11 ↔ False := by decide
  have a4_12 : graph 4 12 ↔ True := by decide
  have a5_0 : graph 5 0 ↔ False := by decide
  have a5_1 : graph 5 1 ↔ True := by decide
  have a5_2 : graph 5 2 ↔ False := by decide
  have a5_3 : graph 5 3 ↔ False := by decide
  have a5_4 : graph 5 4 ↔ False := by decide
  have a5_5 : graph 5 5 ↔ False := by decide
  have a5_6 : graph 5 6 ↔ True := by decide
  have a5_7 : graph 5 7 ↔ True := by decide
  have a5_8 : graph 5 8 ↔ False := by decide
  have a5_9 : graph 5 9 ↔ False := by decide
  have a5_10 : graph 5 10 ↔ True := by decide
  have a5_11 : graph 5 11 ↔ False := by decide
  have a5_12 : graph 5 12 ↔ False := by decide
  have a6_0 : graph 6 0 ↔ False := by decide
  have a6_1 : graph 6 1 ↔ False := by decide
  have a6_2 : graph 6 2 ↔ True := by decide
  have a6_3 : graph 6 3 ↔ False := by decide
  have a6_4 : graph 6 4 ↔ True := by decide
  have a6_5 : graph 6 5 ↔ True := by decide
  have a6_6 : graph 6 6 ↔ False := by decide
  have a6_7 : graph 6 7 ↔ False := by decide
  have a6_8 : graph 6 8 ↔ False := by decide
  have a6_9 : graph 6 9 ↔ False := by decide
  have a6_10 : graph 6 10 ↔ False := by decide
  have a6_11 : graph 6 11 ↔ True := by decide
  have a6_12 : graph 6 12 ↔ False := by decide
  have a7_0 : graph 7 0 ↔ True := by decide
  have a7_1 : graph 7 1 ↔ False := by decide
  have a7_2 : graph 7 2 ↔ False := by decide
  have a7_3 : graph 7 3 ↔ False := by decide
  have a7_4 : graph 7 4 ↔ True := by decide
  have a7_5 : graph 7 5 ↔ True := by decide
  have a7_6 : graph 7 6 ↔ False := by decide
  have a7_7 : graph 7 7 ↔ False := by decide
  have a7_8 : graph 7 8 ↔ False := by decide
  have a7_9 : graph 7 9 ↔ True := by decide
  have a7_10 : graph 7 10 ↔ False := by decide
  have a7_11 : graph 7 11 ↔ False := by decide
  have a7_12 : graph 7 12 ↔ False := by decide
  have a8_0 : graph 8 0 ↔ True := by decide
  have a8_1 : graph 8 1 ↔ True := by decide
  have a8_2 : graph 8 2 ↔ True := by decide
  have a8_3 : graph 8 3 ↔ True := by decide
  have a8_4 : graph 8 4 ↔ False := by decide
  have a8_5 : graph 8 5 ↔ False := by decide
  have a8_6 : graph 8 6 ↔ False := by decide
  have a8_7 : graph 8 7 ↔ False := by decide
  have a8_8 : graph 8 8 ↔ False := by decide
  have a8_9 : graph 8 9 ↔ False := by decide
  have a8_10 : graph 8 10 ↔ False := by decide
  have a8_11 : graph 8 11 ↔ False := by decide
  have a8_12 : graph 8 12 ↔ False := by decide
  have a9_0 : graph 9 0 ↔ False := by decide
  have a9_1 : graph 9 1 ↔ False := by decide
  have a9_2 : graph 9 2 ↔ True := by decide
  have a9_3 : graph 9 3 ↔ True := by decide
  have a9_4 : graph 9 4 ↔ False := by decide
  have a9_5 : graph 9 5 ↔ False := by decide
  have a9_6 : graph 9 6 ↔ False := by decide
  have a9_7 : graph 9 7 ↔ True := by decide
  have a9_8 : graph 9 8 ↔ False := by decide
  have a9_9 : graph 9 9 ↔ False := by decide
  have a9_10 : graph 9 10 ↔ False := by decide
  have a9_11 : graph 9 11 ↔ True := by decide
  have a9_12 : graph 9 12 ↔ True := by decide
  have a10_0 : graph 10 0 ↔ False := by decide
  have a10_1 : graph 10 1 ↔ False := by decide
  have a10_2 : graph 10 2 ↔ True := by decide
  have a10_3 : graph 10 3 ↔ True := by decide
  have a10_4 : graph 10 4 ↔ False := by decide
  have a10_5 : graph 10 5 ↔ True := by decide
  have a10_6 : graph 10 6 ↔ False := by decide
  have a10_7 : graph 10 7 ↔ False := by decide
  have a10_8 : graph 10 8 ↔ False := by decide
  have a10_9 : graph 10 9 ↔ False := by decide
  have a10_10 : graph 10 10 ↔ False := by decide
  have a10_11 : graph 10 11 ↔ True := by decide
  have a10_12 : graph 10 12 ↔ True := by decide
  have a11_0 : graph 11 0 ↔ True := by decide
  have a11_1 : graph 11 1 ↔ True := by decide
  have a11_2 : graph 11 2 ↔ False := by decide
  have a11_3 : graph 11 3 ↔ False := by decide
  have a11_4 : graph 11 4 ↔ False := by decide
  have a11_5 : graph 11 5 ↔ False := by decide
  have a11_6 : graph 11 6 ↔ True := by decide
  have a11_7 : graph 11 7 ↔ False := by decide
  have a11_8 : graph 11 8 ↔ False := by decide
  have a11_9 : graph 11 9 ↔ True := by decide
  have a11_10 : graph 11 10 ↔ True := by decide
  have a11_11 : graph 11 11 ↔ False := by decide
  have a11_12 : graph 11 12 ↔ False := by decide
  have a12_0 : graph 12 0 ↔ True := by decide
  have a12_1 : graph 12 1 ↔ True := by decide
  have a12_2 : graph 12 2 ↔ False := by decide
  have a12_3 : graph 12 3 ↔ False := by decide
  have a12_4 : graph 12 4 ↔ True := by decide
  have a12_5 : graph 12 5 ↔ False := by decide
  have a12_6 : graph 12 6 ↔ False := by decide
  have a12_7 : graph 12 7 ↔ False := by decide
  have a12_8 : graph 12 8 ↔ False := by decide
  have a12_9 : graph 12 9 ↔ True := by decide
  have a12_10 : graph 12 10 ↔ True := by decide
  have a12_11 : graph 12 11 ↔ False := by decide
  have a12_12 : graph 12 12 ↔ False := by decide
  simp only [calcEnergy,z13,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a0_8,a0_9,a0_10,a0_11,a0_12,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a1_8,a1_9,a1_10,a1_11,a1_12,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a2_8,a2_9,a2_10,a2_11,a2_12,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a3_8,a3_9,a3_10,a3_11,a3_12,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a4_8,a4_9,a4_10,a4_11,a4_12,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a5_8,a5_9,a5_10,a5_11,a5_12,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a6_8,a6_9,a6_10,a6_11,a6_12,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7,a7_8,a7_9,a7_10,a7_11,a7_12,a8_0,a8_1,a8_2,a8_3,a8_4,a8_5,a8_6,a8_7,a8_8,a8_9,a8_10,a8_11,a8_12,a9_0,a9_1,a9_2,a9_3,a9_4,a9_5,a9_6,a9_7,a9_8,a9_9,a9_10,a9_11,a9_12,a10_0,a10_1,a10_2,a10_3,a10_4,a10_5,a10_6,a10_7,a10_8,a10_9,a10_10,a10_11,a10_12,a11_0,a11_1,a11_2,a11_3,a11_4,a11_5,a11_6,a11_7,a11_8,a11_9,a11_10,a11_11,a11_12,a12_0,a12_1,a12_2,a12_3,a12_4,a12_5,a12_6,a12_7,a12_8,a12_9,a12_10,a12_11,a12_12,if_true,if_false,ee]
  ring

lemma part_ev (b : ℤ) (T : Bits) (i : V) :
    linearValue b (part T i) = if T i then b ^ mark i else 0 := by
  rw [linearValue,z13_eq]
  by_cases h : T i = true <;> simp [part, h, ite_mul]
def hline (b : ℤ) (k : ℕ) (u i : V) : ℤ :=
  if i = u then linearValue b (fun j => if k.testBit j.val then -1 else 1)
  else if k.testBit i.val then 2 * b ^ mark i else 0
lemma hline_ok (b : ℤ) (w k : ℕ) (u i : V) (l h : Imp m) :
    linearValue b ((H w k u l h).A i) = hline b k u i := by
  by_cases e : i = u
  · simp only [H,e,hline,if_true]
  · rw [linearValue,z13_eq]
    by_cases ht : k.testBit i.val = true <;> simp [H,e,hline,ht,ite_mul]

def htot (k : ℕ) (u j : V) : ℤ :=
  2*((if k.testBit j.val then -1 else 1)+(if j ≠ u ∧ k.testBit j.val then 2 else 0))
lemma total_ok (w k : ℕ) (u : V) (l h : Imp m) : total (H w k u l h).A = htot k u := by
  funext j
  have e (i : V) : (H w k u l h).A i j = (if i = u then (if k.testBit j.val then -1 else 1) else 0)
      + (if i = j then (if j ≠ u ∧ k.testBit j.val then 2 else 0) else 0) := by
    by_cases hi : i = j
    · subst j
      by_cases hu : i = u <;> simp [H,hu]
    · by_cases hu : i = u
      · subst i
        simp [H,hi]
      · simp [H,hu,hi]
  simp only [total,z13_eq,e,sum_add_distrib,htot]
  simp

def fastVal (b : ℤ) : Pick m → ℤ
 | .norm p => gapVal graph b p.A
 | .pivot _ k u _ _ => linearValue b (htot k u) * linearValue b (htot k u) - 25 * ee (hline b k u)
 | .keep _ T P t _ => 4 * (linearValue b one * linearValue b one) +
      linearValue b (surplus T) * linearValue b (price T P t) -
      100 * ee (fun i => if T i then b ^ mark i else 0)
lemma fv_ok (b : ℤ) (p : Pick m) : p.value graph b = fastVal b p := by
  cases p with
  | norm p => rfl
  | pivot w k u l h =>
    have e : policyVal b graph (H w k u l h).A = ee (hline b k u) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,hline_ok]
    simp only [Pick.value,fastVal,gapVal,total_ok,e]
  | keep w T P t c =>
    have e : policyVal b graph (part T) = ee (fun i => if T i then b ^ mark i else 0) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,part_ev]
    simp only [Pick.value,fastVal,dv,e]
end SparseThirteen.Quick

namespace SparseThirteen.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def val (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * fastVal (FastPacked.base c.bits) p).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
lemma val_eq (c : Packet m) (f : Fin m → L) : c.masked graph f = val c f := by
  simp only [Packet.masked,fv_ok,val]
def check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph f) &&
    decide (2 * cap c f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (val c f)
lemma check_ok (c : Packet m) (f : Fin m → L) (hc : check c f = true) : c.check graph f = true := by
  simp only [Packet.check,check,Bool.and_eq_true,decide_eq_true_eq,val_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ok c f) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) (table (n+1) 2 t)
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end SparseThirteen.Quick

namespace SparseThirteen.Limits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma cell_le (t : ℕ) (i : Fin m) (j : V) : |table m 2 t i j| ≤ 4 := by
  have h (z : ℕ) : |((z % 8 : ℕ) : ℤ) - 4| ≤ 4 := by
    rw [abs_le]
    omega
  exact h (t / 2^((13*i.val+j.val)*3))

def productsCap (ts : List (ProductTerm m)) : ℤ :=
  2704 * ((ts.map Prod.fst).sum : ℕ)

lemma productsCap_ok (t : ℕ) (ts : List (ProductTerm m)) :
    (ts.map (fun u => (u.1 : ℤ) * (linNorm (table m 2 t u.2.1) * linNorm (table m 2 t u.2.2)))).sum ≤ productsCap ts := by
  have h (i : Fin m) : linNorm (table m 2 t i) ≤ 52 := by
    exact (Quick.zabs _ 4 (cell_le t i)).trans (by norm_num)
  unfold productsCap
  induction ts with
  | nil => simp
  | cons u ts ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ ih
    rw [mul_comm (2704 : ℤ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (h _) (h _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def cap (c : Packet m) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * Quick.bound p).sum +
    (productsCap c.pt + (c.st.map (fun u => (u.1 : ℤ)*(linNorm u.2*linNorm u.2))).sum)
lemma cap_ge (t : ℕ) (c : Packet m) : Quick.cap c (table m 2 t) ≤ cap c := by
  simp only [Quick.cap,genBound,cap,Nat.cast_zero,zero_mul,add_zero]
  exact add_le_add_right (add_le_add_left (productsCap_ok t _) _) _

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph (table m 2 t)) &&
    decide (2 * cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Quick.check_ok
  simp only [Quick.check,check,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ge t c) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end SparseThirteen.Limits

namespace SparseThirteen.EdgeCheck
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def sparseI (P : Bits) : Bool := !((P 0 && P 7) ||
  (P 0 && P 8) ||
  (P 0 && P 11) ||
  (P 0 && P 12) ||
  (P 1 && P 5) ||
  (P 1 && P 8) ||
  (P 1 && P 11) ||
  (P 1 && P 12) ||
  (P 2 && P 6) ||
  (P 2 && P 8) ||
  (P 2 && P 9) ||
  (P 2 && P 10) ||
  (P 3 && P 4) ||
  (P 3 && P 8) ||
  (P 3 && P 9) ||
  (P 3 && P 10) ||
  (P 4 && P 6) ||
  (P 4 && P 7) ||
  (P 4 && P 12) ||
  (P 5 && P 6) ||
  (P 5 && P 7) ||
  (P 5 && P 10) ||
  (P 6 && P 11) ||
  (P 7 && P 9) ||
  (P 9 && P 11) ||
  (P 9 && P 12) ||
  (P 10 && P 11) ||
  (P 10 && P 12))
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem placed : ∀ i j : V, graph i j → ((i = 0 ∧ j = 7) ∨
    (i = 0 ∧ j = 8) ∨
    (i = 0 ∧ j = 11) ∨
    (i = 0 ∧ j = 12) ∨
    (i = 1 ∧ j = 5) ∨
    (i = 1 ∧ j = 8) ∨
    (i = 1 ∧ j = 11) ∨
    (i = 1 ∧ j = 12) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 2 ∧ j = 8) ∨
    (i = 2 ∧ j = 9) ∨
    (i = 2 ∧ j = 10) ∨
    (i = 3 ∧ j = 4) ∨
    (i = 3 ∧ j = 8) ∨
    (i = 3 ∧ j = 9) ∨
    (i = 3 ∧ j = 10) ∨
    (i = 4 ∧ j = 6) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 4 ∧ j = 12) ∨
    (i = 5 ∧ j = 6) ∨
    (i = 5 ∧ j = 7) ∨
    (i = 5 ∧ j = 10) ∨
    (i = 6 ∧ j = 11) ∨
    (i = 7 ∧ j = 9) ∨
    (i = 9 ∧ j = 11) ∨
    (i = 9 ∧ j = 12) ∨
    (i = 10 ∧ j = 11) ∨
    (i = 10 ∧ j = 12) ∨
    (i = 7 ∧ j = 0) ∨
    (i = 8 ∧ j = 0) ∨
    (i = 11 ∧ j = 0) ∨
    (i = 12 ∧ j = 0) ∨
    (i = 5 ∧ j = 1) ∨
    (i = 8 ∧ j = 1) ∨
    (i = 11 ∧ j = 1) ∨
    (i = 12 ∧ j = 1) ∨
    (i = 6 ∧ j = 2) ∨
    (i = 8 ∧ j = 2) ∨
    (i = 9 ∧ j = 2) ∨
    (i = 10 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 8 ∧ j = 3) ∨
    (i = 9 ∧ j = 3) ∨
    (i = 10 ∧ j = 3) ∨
    (i = 6 ∧ j = 4) ∨
    (i = 7 ∧ j = 4) ∨
    (i = 12 ∧ j = 4) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 7 ∧ j = 5) ∨
    (i = 10 ∧ j = 5) ∨
    (i = 11 ∧ j = 6) ∨
    (i = 9 ∧ j = 7) ∨
    (i = 11 ∧ j = 9) ∨
    (i = 12 ∧ j = 9) ∨
    (i = 11 ∧ j = 10) ∨
    (i = 12 ∧ j = 10)) := by decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
lemma sparse_ok (P : Bits) (h : sparseI P = true) :
    ∀ i j, P i = true → P j = true → ¬ graph i j := by
  intro i j hi hj he
  have h' : ¬(P 0 = true ∧ P 7 = true) ∧
    ¬(P 0 = true ∧ P 8 = true) ∧
    ¬(P 0 = true ∧ P 11 = true) ∧
    ¬(P 0 = true ∧ P 12 = true) ∧
    ¬(P 1 = true ∧ P 5 = true) ∧
    ¬(P 1 = true ∧ P 8 = true) ∧
    ¬(P 1 = true ∧ P 11 = true) ∧
    ¬(P 1 = true ∧ P 12 = true) ∧
    ¬(P 2 = true ∧ P 6 = true) ∧
    ¬(P 2 = true ∧ P 8 = true) ∧
    ¬(P 2 = true ∧ P 9 = true) ∧
    ¬(P 2 = true ∧ P 10 = true) ∧
    ¬(P 3 = true ∧ P 4 = true) ∧
    ¬(P 3 = true ∧ P 8 = true) ∧
    ¬(P 3 = true ∧ P 9 = true) ∧
    ¬(P 3 = true ∧ P 10 = true) ∧
    ¬(P 4 = true ∧ P 6 = true) ∧
    ¬(P 4 = true ∧ P 7 = true) ∧
    ¬(P 4 = true ∧ P 12 = true) ∧
    ¬(P 5 = true ∧ P 6 = true) ∧
    ¬(P 5 = true ∧ P 7 = true) ∧
    ¬(P 5 = true ∧ P 10 = true) ∧
    ¬(P 6 = true ∧ P 11 = true) ∧
    ¬(P 7 = true ∧ P 9 = true) ∧
    ¬(P 9 = true ∧ P 11 = true) ∧
    ¬(P 9 = true ∧ P 12 = true) ∧
    ¬(P 10 = true ∧ P 11 = true) ∧
    ¬(P 10 = true ∧ P 12 = true) := by
    unfold sparseI at h
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at h
    simp only [← Bool.and_eq_true,Bool.not_eq_true]
    tauto
  rcases placed _ _ he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp [hi,hj] at h'

def validate (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧ sparseI P = true)
lemma validate_ok (p : Pick m) (f : Fin m → L) (h : validate p f = true) : p.check graph f = true := by
  cases p with
  | norm => exact h
  | pivot => exact h
  | keep w T P t c =>
    simpa only [Pick.check,decide_eq_true_eq] using
      (show 0 < w ∧ c.check f (surplus T) = true ∧ ∀ i j, P i = true → P j = true → ¬ graph i j from by
        simp only [validate,decide_eq_true_eq] at h
        exact ⟨h.1,h.2.1,sparse_ok _ h.2.2⟩)

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Limits.check_ok
  simp only [Limits.check,check,Bool.and_eq_true,List.all_eq_true] at *
  exact ⟨⟨⟨hc.1.1.1,fun p hp => validate_ok _ _ (hc.1.1.2 _ hp)⟩,hc.1.2⟩,hc.2⟩

def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end SparseThirteen.EdgeCheck

namespace SparseThirteen.Digits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}
def nz (f : V → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
lemma nz_eq (f : V → ℕ) : nz f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,nz,← add_assoc]
  rfl
def bit (_b r j : ℕ) : ℕ := (r / 2^(j*3))%8
def take (t : ℕ) (i : Fin m) := t / 2^(39*i.val)
def asc (b r : ℕ) : ℕ := nz fun j => (bit b r j.val) <<< ((b+1)*mark j)
def basis (b : ℕ) : ℕ := nz fun j => 4 <<< ((b+1)*mark j)
def lv (b t : ℕ) (i : Fin m) : ℤ := (asc b (take t i) : ℤ) - (basis b : ℤ)

lemma td (b t : ℕ) (i : Fin m) (j : V) :
    table m 2 t i j = (bit b (take t i) j.val : ℤ) - 4 := by
  unfold table signed bit take
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [show (13*i.val+j.val)*(2+1)=39*i.val+j.val*3 by omega]
  rfl
lemma bit_ev (b t : ℕ) (i : Fin m) :
    linearValue (FastPacked.base b) (table m 2 t i) = lv b t i := by
  unfold lv linearValue
  rw [z13_eq,asc,nz_eq,basis,nz_eq,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [td b,sub_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,FastPacked.base]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def generator (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) : ℤ :=
  (pt.map (fun u => (u.1 : ℤ) * (lv b t u.2.1 * lv b t u.2.2))).sum +
  (st.map (fun u => (u.1 : ℤ) * (linearValue (FastPacked.base b) u.2 *
    linearValue (FastPacked.base b) u.2))).sum
lemma gen_eq (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :
    genVal (FastPacked.base b) (table m 2 t) pt st 0 0 = generator b t pt st := by
  simp only [genVal,generator,bit_ev,Nat.cast_zero,zero_mul,add_zero]
def val (c : Packet m) (t : ℕ) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * Quick.fastVal (FastPacked.base c.bits) p).sum -
      generator c.bits t c.pt c.st)
lemma val_ok (c : Packet m) (t : ℕ) :
    Quick.val c (table m 2 t) = val c t := by
  simp only [Quick.val,val,gen_eq]
end SparseThirteen.Digits

namespace SparseThirteen.Rapid
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => EdgeCheck.validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Digits.val c t)
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply EdgeCheck.check_ok
  simpa only [EdgeCheck.check,check,Digits.val_ok] using hc
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end SparseThirteen.Rapid

namespace SparseThirteen
open H1Mix H1Mix.DProof
/- The 74 packet proofs are proof-valued definitions so Lean elaborates each
   packet synchronously. The statement and all certificate data are unchanged. -/
def s1 := a base 390262085467
def s552 := b base 390262085467
def s2 := a s1 238025561965
def s87 := b s1 238025561965
def s3 := a s2 390228532059
def s20 := b s2 390228532059
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c3 : Covers s3 := Rapid.close s3 (.cut 252789578605
(.cut 255239050989
(.win [0x3fe7cb403bf64753e,0x634c115431568753e,0x20a6a08f3841934e,0x6fc797c070f80617e,0xbd3f3daa0fc0866133,0x20b3a50cc82f983ce,0x813256ed102f483fe,0x25e6e6e868f7883fe,0x8e6a682a94c4f33e] 0x342f26434de5687296e1b6989c9071e3fa07dca78ac19205a62f8707692aa47b25ef6c5458957c5da789f23e271b488b7e6aad0084337e9f29aa29c924ab7312300737542c97d806eae009c2a42dfcdfcf14e209bc6af8849f4612baef5f2df40449b56d73cd2a6d1e2a3f6849bcc65e8416590fcb8178012ddc0282eb0f60830ab983140f963bf9a43066d20e0453b6f4378113a8e3b4e043a03c3f38772f8723dd222253e6d0245f5b5fc4b86483305f7626316722c08387c4037323a679f9980cc5d476e3c70b6b2bb915030a61b20c1e30551083d882550c188da6ab5b461801b18ec09325e846585b99e7c78b42624533e14c220eb1 0)
(.cut 253058013037
(.cut 375502780139
(.win [0x2e1c566d45d9e83,0xeb35d9a4d903883fe,0x3ac8e6983449c83fe,0x1737ec0d308f333,0x3adc672ec407137,0x5b5d10096c494a37e,0x1e281fe5242798cfe,0x52f1bf2200f133,0x26f6e1d1af87c3d] 0x4e68849775ce6b7e31bf5d29d0e0a9c2caf88d455780c6b9ac82df238a290e510a03680aaf64dc03a7e4f5fda6a45dc53ad35b96ea1cbd05822004ec9c917615ad23ec5e407c6f802f9b5c917b734cd1430906bf240d389a77aeab8ae40985c153bc94975de45c147abdf0e0797de1dd3eee91a199895caededddff6347d6775287f552b63b1463346a214a8fbfe7b48c6faf025d464db3c989da8e0ff9271abe92e5073cdc70c50c1079ee7022fbbe22621339db0b3a9121543516044dc0ccab81194b8ebbe24789cbc91b54347998d6050d1e6635a12522fbe37094349b4e512eb8ae9c20e1884278002e822fb54326f361dc7b5f0e53e801cdbbe6d20c5a2133738b124aa2da60c7e6b81cc320927e5f804e49ec9368f854e9b8c0be153a6e3022209f27542991ed6b9862181ea7bf2d041e888c20878236eb0e76918df5c08ba8c9b670606fe2fcf48c220fc1 0)
(.win [343146675674755,0xa4c622287c35,0x3d26849102c83fe,0x76fcbfec49083fe,0x36e0ab1254483fe,475082022515507,539545326390403,0x342c9f1fef183fe,894585896202551,0x289be6c494a37e,415677592138805] 0xa10b65c85f419660b958a83fcf88b581f784b55345f18991a2bfddd8928c838e796ed00e06ff56b46c30c38b8e3e94a4596d20235c04ab479e97ce8e062cab4faf771ad7a1031ded96b7a2769a5b68b05ecde5867a49bd533690397f25a98a96d82186a8d02b86138478dd35264baed33cd01eda740a5f75427a9d758b118213fbbfe75f1327e7099e7041da6a7d60736c6d3a37c73139f3045d47babdb99702b93eddaff045a5252a14007619db6982c6073304b6fb36ef4522615da9824723a75310d69d67923447a0c9d766212f5d9feb9b99905a3cfdfc525de33be28bb11fc02f5c9bb428e4817028ec294e3c7849bc7027177842f309f503581d9ea4b981fc0063d557a904e1ff04872d90e64c1b0bc2 0))
(.win [2480736935555,2446156659765,1173445249733,0xcb0c9e4983fe,4167632711991,0x2ed4ae2a8eed006c96e083da88bfd157df812e82f5,4576824566651,2131545914372] 0x5ea7b0b837b73d24a13a6b06efa7461d95b487b539179b3523eb05ad0745aa3325661a6ecc77f6fc25be8c9d30f196ff34ab8ff0abbc57965b0227770ed48c14443f0bec26132c956c09743ea9f2fa3155466e3bc6b04de693c4bb88f4172bffc7877ff85088678e1113204545c6232790229b04a77e00162c02af78e306f1416ae23cee6c01f99801193f121ce2ed44a9bc089537e51a57b1ed24e10243ce2165a614e4b02c4f2205dc4c08f455b90b571221c10f44c1307ba 0)))
(.cut 238059116269
(.win [0x971b3ec0753e,25780889613630,0x67e38f80617e,6364843788574339,99894461437] 0xdda40cac9c4d9bc5c9c91d05cff6dcb76227fb24a5838d66bb794abf756e0c1495761dd9754c1810fa0044868a73041418057a021f2839e80057e994eb10318e18455b2c81c5e70a47a011cd0e8b5e94c0d0520 0)
(.cut 253058013037
(.cut 238030280411
(.win [0xb07b09d9e83,20166766854853,0xddafcf58ac5,0xee082807c3d,42881337815351,0xa0d0a058ac7,797395213450,43758359184250] 0x2718846ece6a75c6880a819b63a07ebedf94cc4a5c5a43a1e72cb771a6376d7e7e7d35e973a02ec731c7ebd779b05f3ab5f8a611c148f0548e6c0d0ff70620c1919f3152ea92b914cc2860441eca1917e618aea3ece172bbc17709384cfaee093aadfd8f4c32a0465c1a6c3a64937352c94292f59aa94008d78349894db57b8643d650a9f220daecb6497c625990ef6458a3f75dc137c7a0ae2eacd083b8cf5f6480f08322cc841a725d7090bbbeab045e6e61cd16c9ee7e452b5cb002c73ca204141075562079d9b4eada1f8d2dccc016e6638c1508be 0)
(.win [0x5d7299ac753e,495281761182078,0x6f889040617e,258037620355,408853775045,0x8be1fb0d7c0e,189074801661,12812057661,718712893751,265479359175,249519965178,34044992522] 0x8ac87b6acee5758e6133ec2ccc594fe77dbf3b25e5a5b8e677704c0cf4c2c3907e18ad56cd79b544d091d8fe8c173d8c096772c81cdc49786c36a6ee9c839f35c40a0c9f1f9afb1415ced7ad140cae6fb709be8d060c2ce9bca189180bb781514202a7b0054be14c0f0625 0))
(.cut 390233176923
(.win [0xef5f7ec753e,356843544883,28822529475534,309055556293,30884004861,272924441661,195302551863,299406035655,335563750413,42764127538382,265538794291,20173397123] 0x11bb900c3ce0b47bd531b3af3be6dd009c391be5443c3010f816994bc80712d4a17aa4bd09f4b04006e8ac4f412cd2d7567c5f1cfa538304f608b3455fa80595f24d740d022b4923f483bee0771c3e6881f3e0440c406c6d4a1b0c5b1f8063f4040f2836369c40f31f3a408ddb53f15a12930412e70e13ea0b1567cc1005ae 0)
(.win [0x3b5fa5f7ec753e,549881542899006,0x2a56dd67c8753e,0x6cdd54570617e,0xad0b291040617e,50477846257971,0x6cf1a6c4a183ce,39252657013445,29111459089093,3926199665661,19280238771261,75985681674551,0xb6c4cad8ac7,19280285180795,2027839888523,47444570700813,63420754922694] 0x3c45e318e5cbb4a6813788fc32316cf2e5462dc3468874b41ed592942dc40e20019efe3a435c4c382937d6f0ec3ee6b07a8111ce4da3df6ed36247cabd26e5e0c8bd1bf6f17671801574dd81ddd3a2aa18bf419a9f358e90dc254cfa484790f6d89dd8e34ae89ec1a44344c40850ea703d254968fb9ef5542ddc3f699d6b3c0bd9dc19876774d3806a2ab65c07d6140f273c33549d558abfd110c0fe37822f387e0dc0120e7084839cc0a89cf9426a5bc740eab00a1709b1 0))))) (by decide +kernel)
def s21 := a s20 238026086125
def s22 := b s20 238026086125
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c21 : Covers s21 := Rapid.close s21 (.win [853525906617662,501407836304702,17794176226126,0x94bcfc80617e,538730886619518,0xc036c6047c3e,325611520969,30542687417,6424853398053175,0x23e8c7b74e00a733e,0x91bb26d8ae00a733e] 0x72e4268c5990f366d40d132c126ac8fd12948a44ab90c0fbab3349f1e71ee0cc8a3ed552e0e70b22b18168ff001cbe1dc0a3989e5212a2c626ca2b7323a376b88ec5555d4ff62c1a0cdd829560deb9d19ea1c1a9d069adfe6a2e19e50d181019bd28e8820e07529f90412360565000e83c9025ab1451fc72255575835834fd04082714185a2c6426444b3c15ffff0c375c2c1e58150844091380d701d7d476d174e0ca1105bb 0) (by decide +kernel)
def s23 := a s22 238063826651
def s24 := b s22 238063826651
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c23 : Covers s23 := Rapid.close s23 (.win [18673964186686,197792729801,258899993907,0xb23add007c0e,69887689721] 0x104ae26cfa18db3a6d1b85ee2193356e744a73c7f1c28a945614e4dd4e316c60076fd5428de7ed28cd8340357d3b032ce19a45b7cd8ff88ad801201a0d50291b28a44d16a6d640f5502a277803aff9fce21906357fc2df7f2820958abce0a4e3996579647b0becf8de67bec579b74389625588ce84e5ac919ba76777b53d916d0179cc754841eb0c1d6c5f403515b9e56185482e650d0bff7f385830bb25f9c4caae6114934313e38c1e41d5a0fca7268bcc1ae23bb48cd295b20b54f7af0060f05cb 0) (by decide +kernel)
def s25 := a s24 375502780123
def s38 := b s24 375502780123
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c25 : Covers s25 := Rapid.close s25 (.cut 238059116269
(.cut 390228458349
(.cut 237791262443
(.win [0xd323ef59e83,56383655141683,0x6a7d274c6539,8502119074505,0x928d2d346533,0xd32390483fd,0x5decbbf47c0d,51856338616077] 0x8f0d30d6341f3f1bf7a713e8dbe12ec7fa020bd9fa4d9f1c9bddbac377f74fb5d95324863b5ef60956f44a1eb48b47365f6e4b64af01425cb477cef1fb55cce15ac1c7d91d55747e6c6be95fa9a8c6e13fd63095f84a16a8f2c7c9216bd3179c96a4660d86eeafbcacbab85211b6610abcb1e8e41016a1ad190aeaced594488b1f95ea1b95b090be2b2301e27701834bcebc57465585237a57e0829af8ebc31a7b6b4f4afc811ab6fce8c0cc3c38815f84076c319706889d8702edf1837debb4a622c6004fbec01d40b9c1a7bf0c1526e28528fee84c1809b9 0)
(.win [0x40446910d9e83,941066002653491,0xb87e490f46539,0x9ee4728f46533,734019512468477,731987004128269,0x6c6a1a4fc7f0d] 0x82996c2e1f0593c556a5c52abbb6a0978a43e86193a3ad9c3c54249209940cc425f5e0a41ffa7316be415b3290f2de66504a22a544a4f7f0160bbf20605a2cd6cbaa05abfa8bd6c4cf595643ed646677d19de794520be7f40a273d8344d5384fd328ac3a3daac17596e8580832175035c285bdeeba78408138f673ff3bdbb6ea8c1da9b081cd22910b1884ff33cb256843d21c8dd8b9878a6fe5fdc62d37555ccf74f5772fafe6de6c38ad21185e0f8448712604b09028e05bac46f4cc8783d7cc981fb2c28aa2a697382d4e608437447e34415004e8461d83de1c14b12e91e45d5641adbc416ac25260c63425bc4e78c852dc77c78e288674c1c0c3a 0))
(.cut 253062142829
(.cut 390232726365
(.win [0x543a81160617e,129404870275,1830261645619,3313510147385,773297038643,0x6fb550117c0e,171657167869,1628431481869,0x2afd1103be00bf30e,0xe7ac50087f0e,0x639d5011fc0e,0x44f1264087f0e,523199683203] 0x27236fd2c301a4fa2f0d9c9b5e88e8962f04c8c952e36c956158ffb0eb2b7d00e30edcbadb77820326a9d7a90a7a533e87973dc62405421a08e4996db8ff0e86e5b9e455610201be9abef2030dbff73fec37d900330248c147ceeaf1fda312c5371011f4c94b77109c6baf45063fb9d1c276ba18b2cffffc128eeddc80038f4010f2377682c20a121ef55ff103e385e45e07e939779578a120734 0x65aca79baa81e081)
(.win [0xbaa81160617e,70214852227,265954025779,754976318777,435068364083,98085511461902,242901875725,0x2a6d1103be00bf30e,0x8d7c50087f0e,3974188104718,0xd11264087f0e,17037364178] 0xd91138f0209732bcd79e8bd2f75fdd4e1129d17db120c3a7fbb1ea5b3979d66423880a63d67b8aee0c9cf3c45df5600cf879324e9eb0e355698e8752fd737924f1ccec9ea5d4a36f8272a0b2f800004de6025200eb0d08daab5280418de4dc02830cd200286207a66003e19462002d9e1c4224358cf288b81878982c12e90824207d440c60e65c06810c100632 0x1e7da79baa81a081))
(.win [0x2ba16e2d059e83,0x67f0b7ae14c6133,0xdb26af6eecc6539,0x79b9c2ab0f46533,0xc261fc5e7687c0d,0x22c964056d7447f0e] 0x6ead98c2f5e88ebfb1d83e78bc5b48d52e4f96a0f5ba7e5b7b05850cb74106a1d45736bfe51f933d1301b75aaa8a07e4ae96d601a33c5d674ee82213f12c27be976e40ff9c1f60fc5163d12a1335dfcc8949fa331275035a986e09cccf4245feb90fdf05216e1fc70262e0129b0d5a5ad9d113182296ff967c3b15fb5095506edb21d80c5b4fd224189292beb990b3e6b95c23e54fc877a11f17db9cf87d9fae427454678b4eead158bdb15d4be74aca3e400d9cd7bd7e53ed43270e402362a43ee3ca3b3bd16188fe5ecc9e845a6049e463c04b14026986520673e3083a993d4e0d0a18544bea45a1e824e313badbe46c908f6272211c16faac601e2a347f2182ca384a720c2ea3b130e0cbc0d332e115032a8867895bafaee09bc6c1b5e09280e8ece08f8217046602663279620c5fcd8c9e08c24103b 0)))
(.cut 255210150621
(.win [884239615685950,0x6e30580d8753e,0x71f375dc0617e,658040521673,740758909983438,475882612025,558679716363278,0xed231883fd,0x71763aca4e00a733e,0x294f5e0e00b8cc6,0x232ffa8839c7136] 0xb83c4eb0bc9e074cd69365628d854077d1982e4913a90132c3d0d7b5f997e2e550a2cb0f8fe1d9dc2b47e929abe2240986028c0615bce2f315c7f0416316694655106bc7855f5e58d8aaed9913c07d2f815bdff85b4162c350025445fa4a1560ccb04a1081f1f246f4261a67d462d18542c8aeb1e29f0e268e22f7331fc71d84d94fc4cd16353cc08f4ad45a89f19f0b61f1c38b006330c25175580cc98aa18311c71761244f0cd3332405f88d8d2552ca1206bb 0)
(.win [560224810857790,307340187301182,733886929723774,102089989763,293024850227,0xaeda803c7c3e,650057377081,289659783881,0xde0dc2097c0e,477112075261] 0xd140367a80194320cab326c5e03dc4b2fabe5bf3c88cd52da7025e1169965dc62d1b24a2d1beaeeaa8fe9731443e2a31fa29cc022496ef1e3a8e43e0888d504c5f0c5ae65daef9a9ca21f594a955cde5c84d52afe0b3c859f66cf9a1858f804afc0fb5c4d9350501c68eec327e7ef8f99ec8494a691555d97daae18a0d06fe43a630450e86ab698b15980a8d8a42afc839fd55fffe28c1f4d1f90aa00ed425590cf18c2c18064d40ca1006bb 0))) (by decide +kernel)
def s39 := a s38 255239050971
def s64 := b s38 255239050971
def s40 := a s39 390228532061
def s45 := b s39 390228532061
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c40 : Covers s40 := Rapid.close s40 (.cut 235609709421
(.win [0x807ef3a1934e,0x8041f610617e,0xdcc59100617e,36027866755,257061840185,37234697523,78904323129,52384123094014,33005329220606,0x9ab43f48f30e,0x9935a6f183de,54581296161,323486482695166] 0x2647dc9a3a28e95a2cb32c2897f65bb3d38961f92d993e0550b88fbd8a68777cde9fd4baff57cabfeb06c236010f229c29374f4e91307df03ab79e1d309519df2c8393f4fd86dbaa50d305b72496fd6e15bd1a950a660aae002ccee4ad051e974ad41e06526f4f366e211c688cef75553f3a6bab0e913b05823fc2e11a45f9c41fe5fff84de39c4e884def8c80e05b7 0x501368e35648c14101)
(.cut 238063900379
(.win [38654997193086,605340933763,1704633852211,433885905865,2308361971001,586023537353,1481161336115,0xa0f80b5083fe,503542256272382,0x49ead4c0cf30e,0x6802ee40cf30e,0x61f827c983de,0xfc52887c21,1662204609473,0xd8bb2005fc0e,0x71745005fc0e,485700666364,7646383996686] 0x210947d8e5858a92f093bb0352a2fadbcc9a5fc9b280dc43d43bffee929c3921e5e4fff38bfb339d1eab77ef1622ae9e14c8b44e05f3821a37a4bea73a85d7d0115c3c55dff94f727f261b1ce7d324f8cfc428870320f569bf7d58393f55b0e6eca0b014ecc02e38049ee18da407c849b263793d42a143fd4fec1b1374e1171005a2521d1d28187c46a51520215e686257e234296805a42f02b438b033a102d96790386c1cdb021780c043536033e7e20c12073a 0x2477368e35648c1a101)
(.win [504857234006323,38303417861065,494631604741433,386542427727155,404991443305409,0x5dbd1e0403fc,469032650178316] 0x28bd89969a16b1c8c28c6ef713f3d519ad0b88fe392132ddc17e48976a706d8f7520581552967dcf6c67e9f5e579c92d9e222e8ce68f86b3b2d033efa8e3cab1762314b08750cfee30878e4787e3a2dbd9a13c94ccaafa71e87b1223b6a51b88f4bb8f609a2f2fa919f32ac8ae48a9213ab7df5f212df78f271e9425f32cbb5bef06058c16f886ce483a39f925b60ecc797e675ade583de04e7844c48a22e847d9f49e98649959efdb0bc23dfe257eba4095fbee4517fb63dd104629684562c278719351e903c379b00aa116112b555800b0c96901d82f902ee67e674c1a0b37 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c45 : Covers s45 := Rapid.close s45 (.cut 253091567323
(.cut 390262085339
(.win [22184793240894,53517691155774,61825383240526,35385765892942,5939204266038026] 0x37268be57fcc8e9aa9e3e680d39456886276ee4caffa6736b03f44f219fc2ca75d158562da4e7487bb43fb8f6ca4d60e5e8390040a526917f859f7d25609385d3545a24b068e0aa9853137c96dfbc9119f53f1025abe0592120d2ea0925412aa065d41c80d0528 0)
(.cut 238059181787
(.win [29378235364670,7491698586942,62992454410,333552537711372,0x4b0ad4086330b,742671794991366] 0x1e559d11a57437f5d9a530c8dfe30c3645442fd559aa4501c7234a55db8c7512a70d054972374a5637babb5bf026857dfb65acf02e132d0e97c6d1a54ea3fcb9c623add97933b020cfc448c60c8c7ec6faacaf4a4c0c04a3 0)
(.win [0xb1865bc6133,0x6f52619c6539,22412143200969,0x8eb3c5fc6533,0x59501f81c583fe,18795453770809,0xa1e4426848f30e,6133027470338,46269073822474,96912479384332] 0x15e7a2354ec3d1672402ff3cb91d8fee16a96629dcbe02b22dcf0a1332312f4f355dd3377481cb7d439c53122bf5cc06c0ccac2be772c8a0e343513023b284ec3e99ec9b240927db3011ded5913469118c827331f22d5e63ebe6d3c80d333a3b6cfdc0dfb5ca3a89e206dd2653fc56fc013f63fa6864f4dabb229456b615313390f279c2f1104019d22b7eeeb194f581203354c62148e463d92a79e2c5c9d8a94192ea2f43c5d4fe892eae646f544c7d645762615f9191bc229e993c104b4fce53e80d8d0123ab5622ee7da43dae2a276aa28ca7da3ee15e6d4da017141ac0e8fb45dea821d2c180a3d 0)))
(.cut 390530520795
(.cut 390262085339
(.win [79890300564798,0x5b16bc81934e,0xb6a88c1934e,69555145695614,84737705177870] 0x79ba3781c8c5960335367fff591df88e7f94b05b6172a6928d44c8d57f94226741f1b74bf366d26b38cb9272da8bed9bf7e3e589c3c477de757e67108d9e45dd4542b5fc2498e440544a0c051e 0)
(.cut 238059181787
(.win [59183568811326,26605731550030,5986585514830,0xd10a109b30e,24599383880462,44565279499,429693233164550] 0x82b411e93278d0a5440ccbfc428cdcca0c8838f4279e6712178cf52bfbc997941d79103ef58f026acb081a8e0a0eec65d6f81cec5ad568e79d0675d9e13cfa5f14fe7c03d6c4a1df6160eaa9ab92de103b5766d55dc5cddb17d042ac54c10c9781ebd5276a0547735ab1550964c8cc60b04b0 97035928127742081)
(.win [69777754186035,410308078306249,427365448574265,82900640959177,666209093707059,75379614968889,0x77b3f2187c02,0x5dfd4aa5930a,0x614dac984cfa,821918564381452,33564919139580] 0x130a838c149dfb44a18f3aec9b074704a25367fd3b39292e4a1f377bd9e1bcf17c83a4a3bd28821db98076019325b89b719a4eca9b02401b87ecb40fab9dbcf664abef92103a13db295aa26519baf068f7bb5751b382495b554b4bc1ec6b20237a4c8bc6b66278bb115e84a0161efa886dffea3d7aa938fd9bb214daaf76ee3fc665b8f90040aeb1a02eecb38546c7d26b2913bb1b8638224637236cc1e21dc07b39c2ca5612f044596c342426d409026388833391c91be7f67ca2cecadcc617c883cedc883d20b707eb0b27b91f4d9e990a56ca4e6a67f29e10f2d5cf8bfbbaa72d2a599ecfcd14a454bb69b3be7df56b2a4c12b196ea190abe 0)))
(.cut 238063834843
(.win [0x7200e8fc753e,89988813845822,0x9380c7f9934e,31072090428238,435132375785854,331018954041,45550429491,0xca9a8b9083fe,0xec4fe850f30e,402899368962,141090403083,79332183291,118585922307,119588813829] 0x6c33d869653bda365dbcf4f634a14f5b7befb208e512f0061128dcc3428d28f29ebe16c3e6edfd7631344a217279ca0a8e188612a7c9d464511c3bbd4767fdb9a4f6ed1f706752e7ca9aecdca25ff554ca39f9e8c4b4b57206209490b8a03e0bb988d3207352bbc0b216580af1123e000a68142c884f600c8c02159f00988a0825060cc100630 0x3ddbab9dc0c081)
(.cut 390228458349
(.win [24581532386249,46729739134265,77607995467059,40689992827858,29195108987659,26762569945859,29195082169602,81859837984524,38771151342843,0x2c0f1a0bb988fe] 0xf10cd9477ba05369a3810054ed8450a077a85953599a9fe974881658f11d29d35b951f325013ad9806300d4d170f965c462095708c53d11986bdb0ab75406c62d8d0270b60512bf1af5e0e0d3507d8aaee40aa05ed509b86a2426950f3d3eedd3b30109f1f20129faf3ee90d087b66453c770485f3ef62263376fc955e42c4c9d9c7e46ac15f4ee2aad65bb6fca69d704dd309b3b9a1c3f243eefce85493e795ca968360ccfca3041a08ae75f698de0e807e20b9793067205e0036924c0a49e59c7664b0c642a6c8c1709b7 0)
(.cut 253096221405
(.win [314457495462270,650887571726718,1119872114995,1987193963465,2284101330233,6483198371123,670163276956670,0x3e00820d8f30e,50778178521,1834195190738,3019306466306,1177011139339,814194691323,1854756729611,801974025474,2607370239238,968289684731,241453518003] 0x18e68000277b9939d46262c0f30db91c06ca15f14591eb53a003fcf8ed05161d1d8c93a4d08f1e46969df14268390a29544a4fa127df28e17ab9721424f288feb47a26a2a4714d5f76d752a66d73a1e5d74925cd09b0306fa149abd7b00fef00136f6832d304443a82ef6210b7f39ce9d102a4ce0ba5466ceb1830b3851613a0424fe1b090f3022baa10fe111ca401c5810a1307ae 0xd105b76ab1e92085b26e492d79c96a7723b5bb24816f7d69239657020104)
(.win [0xfc272757b46539,7688541855124169,0x17752f82f646533,0xbc65268c286c39,78000357914280914,0xe6f2ef22edb30b,0x8db82ac20d9303,0x25cd2e3b787d02,85731376541236486,0x90db42bbe00cfb] 0x1d10afc285bb1a3fdb85099b21aee5bfd53089cb2fea8345f83645e5ab1b6f8e34e2969e918120d579563a7e9cd7e438cd6e0a0f7c940bd86aded5719fccab838dc026b5c1758c33445663dee59a3417247eda02c787ed93d81a63ed2808568cd0e52add24d0366f95445893e61919af2a7706f58219191601f63259bf1ba7a62f51faf82e26baab4b4b984da6ffc7acfb935dd9c638ed621d8ab81c7b17ce7dcf1e733a1e0d5620b782a945b616430c68bf1b0fcb44abc090178f7c173e33ecc88dc1374a03707f5fc77987ea46629573b9f829e26a4d106ef8f6aeebe036adada78d9ff78bb99ae49cedd82503bf68bb80af0fec9ddf9328a5c1079b9431fec2d917ceb0e47091cb86031dcf5ff0deeca6fe8415fcb5f0008b44cf8002be38bc70b6762a651525e9670cf42afe9826e17b5ac63671663668c210ec0 0)))))) (by decide +kernel)
theorem c39 : Covers s39 := fork s39 390228532061 (by decide +kernel) c40 c45
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c64 : Covers s64 := Rapid.close s64 (.cut 252793707373
(.cut 235609709421
(.cut 255239042795
(.win [0x79de6c727e02d825934e,0x186981e1a6bf01160617e,0x128915ea1fd5186539,0x91ddbb7127b4690d0cfe,0xd59c12657fa80b4889fe,0xef77c6bf4ef0114889fe,0x183a6ad2e9ea8114403fe] 0x6bb239a553f8f244e975eabf64fb62160b9c2426d5207bd77866453dd070dadb2d077f0022ad9cfd8db619e71a8d2eb31aae873be4f9a9cf64d1699c16f937211229bb4e5ea8059f91bb77df89bd17fbd5db3bb67008ff063d3bcc0a6fcfef91257dcc299bb1666d5e81c6e00de893fadeee01de560df3de353004f8a39b9681da6069c55bc0ea4d2fd94fb5d232f9426a451e40bbaa0569207840361173b907314e01bfea23135df30c26f68b61082a771c7fa34183d33cf1934097487fa3faccabe86126e2d007d313e43e1606e643041f0b003c9837fc17ceb39599fe1ec6de643f4e0f24ec16f6fad27dea2335000f50d5e43f18d3c8c4cb2768a9a47f84d9c2dc1f0738a646e77b1d13707833ff46600357f71e868bde7278d25ab026098142fea5d395361fa9ba3f93a8321a9bb24ea562a831f38edcbb9c7e7c55e8fd0a0bddbe10412c7d3cbc7bce52f8e5abcc68f7a0abf760c1f95dd9c30b3fc2fd11ba4ec55e641048d4c1510e037db0b137c1c9dc8d0cbd20b5ca1760acc700c232d38cff5061db9e520745d0245df6766cfced39e62e68422530bb0566380f3ec06b90f9b3105440994d4a6fa49076e7b1dcec25afccbd2fc74113a90011b2ba28a4dd7c919159cc49fdb0613f82727bba1125fb2601d286dadf487441b3c9823c482f15c9 0)
(.win [84856956024126,0x69e2c8ef8753e,0x85cf81160617e,313014722179,616237919289,0x6f078114483fe,2371011250686,0x8cd78114403fe] 0x4ad87146c4737135c25708c59e3ecd1a6e4aaf683547622386a62d5eb2594e585c00a524d44da3e835f2827f4426b975ffcd2322bf883b1d950db594d955a74bfba556d803c00878ae7636f53d93fdc9e6f1f0ca98600a7512f43ed77bd6188946d3453d685221d7875722a8ef98d34b91ae2ed3e4cefb817a23e3e467d7a4761218031a0cb9880cd737a58686466a49c74560f29f3f182103ffee9f3b1d37947b4ea68d42b988b4835cc4485739a5458b60b63a9321c2cfdc05645bc8110741 0x2767a79a7ac1c081))
(.cut 238059640541
(.cut 238059706075
(.win [57999885366590,0x7cb84b50753e,441656431108478,68158332547,22707594697422,95878147129,429851361182718,34463543266558,79922247830782,161257358332,93205134348,0xbd08e844751e,138470814471] 0x2fc7f7217f3098150900b1a382525cb1532484e228b5ee019c8cf5670b9c71b9cd569bd8e8e8454710cd439f3712dfded01d03598d03e58104e5e43c800b7212a51aa5a2e1e7fd915dc2a14c78bbd19985d6e73656b2a1969277c575aca71fba9cac9b0490305604d738cee15f6da0e7c568ac61f63f716fa03b748c187e0cc9be6678c11ea90cfdb011d20c23d208bae0251a08a0f0636 0)
(.win [736397172252291,0x3d68425f46133,892117528634681,383095550534963,0x89e7aba3003fc,65469735078625] 0x1089aa83188ae21e05ecd167164370006dd8a2da9ec8da2335714b10a36a70fb9263e935a7e6790cc0ea0c2a9057c85c0b17ea42e2a75e0b27e928985ee012a1808250959f7568d7c4a124678082fc863d5d33c76654f25ddc52a4336e584937b3449416bdc9d6b2ae60ea9afbec6f081e77c3087f1ccab42062d768d63ed3abec2777a25673a9979acacfcd0243b299ca3bf69175e92f9e61025a9e6074df3a2782542a2ab283e1154d51f30362c7260c38c84e21d76cee1016db0e08381b2e1000ad1e1038c84e108345fe78ada06e0853fa3176403619e08ada06e0848568de6c47a03e908d139e405d5816b81fbe66105c86b6601e64263948f867e8434f3dbe258c4ed6491971ae8924b40648351fe0a0463525220c1c0c42 0))
(.cut 390501684957
(.cut 237761910637
(.win [0xe268f1220617e,320028122755,3303278666035,1117024256969,5155011454265,1815586040889,775564022547454,493654639971582,524737931938302,4140722553852,833698233356,0x5d1b72383fcf30d,0x23ec092e71e00bf30e,1398603352770,2962439641731] 0x1d97b9118199e37babbf57f445e9c8bbcbe5bdf55d05f61ec4902a11fede8b099306d6d5cb1180437e3e4be3f54a521a8acaa2ab2aad9ba974736b8e3801156a4cecb5c3e96fd5062a8b06af6c3bb68e26e55062065cb63e465315e6508eb680f7cd7428e9853448d862140173191036fa13582480f1b4c2002a55965401b35a54c1402f3a3fd098ff4b045860ef01a26ae21d44340119a52c2b908b57a12823b0a0c1618527880c457951e4016a501a2a840ae429c0f67070e0011b38c278d18a1307be 0xc06a6afa9c18081)
(.win [0x19e48000aff6d299e83,0x4e65bcbe64fd9806133,0x9aad73c5bb303583c9,0x5a8f57ad717ff406539,0x370802746f4c7206533,0x124b78aff87fd1c6c39,0x1b5efbe07fc154c03fc,0x2b02fcae8082fc97c0c,0x18fd9f22b68f856383fcf30d,0x5599da901339a618ac2,0x930851b85785c99a83] 0xc87e2f88186346a7496c34959d3012ad9f035e8f13fca0752931b7959d8fe79ef2d9c21031ec4c5c815e44e931fbd0a896552c5b2ac16f9e07eff6de3fff9ba20bf1bad709cb93d5e95dc865f0ebaae4fdc549f71237f17407db1474bf491c5a8b35b5cb3975d53a3f14cbe7e1c551dd67150cbed4c27d3f2be94a418ab70c3e67937a8c9dc713073e9f21a87e9fd8cc3b246bccb50225bd2e5ee1e78f8ad129f04b2d5ea27743e93cf308374cde6d164df2a545c9c4656cc47c1687c881a3e4c351436e66d3e65ce3d22b6ab73753e2a8cfc8f4d78308e83734f613799da683f6902733f2e398d4c7ffb9cef81e3f6b63aa23e898e2aedc65537f13b818e59b7691ec6fac5d08a7528015850c0541040c4061426d4f008899cc09980fefac50605c59dcac6b2b9c09b53c022266004da26506e8bb0184516055602c0ade21e07d55c406375ace87560953c9067a1058a036495a3fd46103b1eb13be5582044627cb4c7f30ebe63d0c105802d2567c3c57e0836f684c5be58008b1a229ea20e1426d4f008899800ecd420d5b362852a1fdcaa6f8002a1e4caadb6c0923801777418a6c00a86f26b200211a8d6c9a8e810d05a53dac8224c528e963d96f9897e6349d7235a1839dedc1fb49aad114b2ba3116210c321743 0))
(.cut 235613903725
(.win [0x1e6d98485ee1a099e83,0x6926d2eecf67f606133,0x2fcd3ecf3b0a75583c9,0x3aed3d238fe46e06539,0x840a9e0973bf9806533,0x275a11c69a3d5dc6c39,0x123a7715b8bf4f0bc889fe,0x25416fead870f120889fe,0x10c64006df6b6c03fc,0x5333517c5d03b097c0c,0x203bfc91e01074cb83fcf30d,0x71ff2053c96d0e18ac2,0x1df0d3b4327e2e99a83,0x5a06ab50420adec03f8] 0x11fd11a4d9ed5b6d0380b2a6ec650cc21b9c67b829d2631211684d8c965475e1c0ab2050d748979698b6b7ff3c800f369a7c947f4aae0183d72a171cb5f64b4407dc8698af75deb0f7d6786d1d8821f98856cc0a40bb288660c33a4d955820736f198612c90154522b495ebc15e73a69a59f2fcfc03401dc855a182d421b9dace9beab5bee08dafd8aeda518e1eae367a90d72832b82ac4c674cabca5755004fc032f4dc9b3000d507086e9d6249ba0d26ffb7e771cb226fc9c99fe09af4424aa211222bef080c8bea500e75c54e92f73ab85915ce89773eec51d6bd703e64556e798792fa105be26375922362833c1e5da9f6131a6164e45fc20bca30c320c44ea7274ef3137645774e67eda2c7fc9bd7f45685ebb8ce683fcffe96f76ba73c2b810c6bf5a5ff10777541260a0f200c0927f8fa5b5896a77c60c87f41cfd7cc3bce9311a59bd928e877485b55712fcf1f1094bfafae66c7009634ec0be137105e910bb28fcbe8097673de3b330851180f39e19358a999eadc3c6a72a045801645fee3078d38bf6378ee2329cb8128b87e1ad3bfa3f6006d0197c7e30cbb6b0a9c4dd8c07c4cd0454c331df3be80454c331df3bca14630aec2e7a1b6899dc3084fd080b2bd6bcd4ef28000bc122652fd8c2c3682344919b34009674eb7597202649fb9b6493481252c801742f712332a9f88a170125425802fe8d21e9650785991530a3418c7 0)
(.win [0x1ebb096ec499e83,0x6d366e75c06133,0x1bb9e613b5583c9,0x2db6b7936406539,0x46211b6e1606533,0x796e9b1fd120889fe,74707900982887420,0x1ec060106197c0c,0x95891547b7b83fcf30d,0x264164f4d218ac2,0x1afba3d91200bfc] 0xe966c3ad75de4dcac4653f6e08268dae123580ad32052801e5f2ef7f8e33d95c817cc2d4e78593b2c6f3b3b2eccfd40804133df7a3fe1f781a6689d9195d658657748ec6fbbb259b534d2c09cf5dbb895095f9882a999fee88ec4f836014e3e35ae6d1238da38030786428eb1091d603184911d1667b682925ffce2759505c92c97a5ee2d87955a5a34465cb72f71df31e3a18fe228a48f28de93c0869e20491c37e183cd3d5e5e483c3e65c343629f86ab83811179e472a468b14494cc18eb7dae5e64064e40bd81695e44be1528120af8812ef86160002f8b0388075577168858f0b10e990a3805d0e043d87b6799f39d5c89e903c407201c574a7f79ee029e5f6d8251d8c306711277b8786341460be983f9cee280411978ee40b24d365803874ba46903e42ca98a0bb3f0ca66df4a93208051c465be484d1cfe7da576330536283274d8b19b2b65e6c228c220f42 0)))))
(.cut 254970607341
(.cut 237757717339
(.win [0x1a32bc45e64186133,0x98f7d41fcd9d83c9,0x2ef097b75f5186539,0x1c1767575cc186533,0xc9c4717822a46c39,0x6c1d0643a86a8d0cfe,0xfc0ed0f8760889f6,0x189d265e683117c06,0x112adc5ce860881f6,0x1cff77f5a3117406,0x2005c9a2e9219a83] 0x1b8fed8454d22e87e98eeebb831da879bcecf6f25147e1ba792efa776890ce33ac4ea2195412fad8d0b4316dd71dfbcad88bf8e23102a35a14df2da3368a8859d777a24e16f0b6eb8ea1c75f52491aa5778a6f3f8b85eaa8680ec3d21511f75d0f5231d65e334dd846d3542a82b9ed79c7bca64600f3ea82f6040e256871af1d1105fd2a78ff59bfd2f2c30ee4236e99b2f5fadc0aa38aae76724988669f93ece8c91fb002497ed4d97db4e94b29c02167519d04514ce9f849fdfaf678b048a9a7b6c0d7c0ab74fd9506e99a30192ff556e239fbe0d8bbff9fc79e9219f0f730dade46405234e2e9f757f3a4f763e51421d9b8aaa66bc53dc0a6ae9d6c26507853030e81513fcfb313b656ccb476b1b84b0b51b36c491a55f711f59c146e6fd1f70ca5b6b78fbae388bbe22b52a845df115c0331bbfec6b95fdcc90fb48b75686bbb82eaba83ccc2aadb2efd096bc0c47afdfd9bedb3be41e6f7794fd99c9885f6ce22821fcba9b3801b6124743f8391d708297c6bbac0dd436c6a4ea96843101445712c8c082b13c1 0)
(.win [0x16f0b50dc186133,0x68b40e459d83c9,0x2c85236cd186539,0x220f134e4186533,0xbc5eef7c690d0cfe,0xa617d5de0889f6,73958065309842438,0xc969a2960881f6,0xbf7c997b117406,0xf02acd02d809f60e,0x7f904349219a83] 0x4e1a3ac4a08efb37c8603138936c98ae0d1ddd6d98dfb86700bd5479d3621caf5e9449faed5922a7a10b820ef3e5e6886cc147fe4aca1932219f84b6b3b939730daa77720d6ab309f572a3c4d847f90d30ba35b3170d5df8aeca3155591aa2f5b73967e53e298ae1b2201ee4654aa70187688d0783c2ead99977fd514844ce25905e050fb92a28f593931130fedb0d35940352933d56720f674b9c1bbec42f54ede69167fd467d709ce888865aa6d791b20a9b5e46a032a960ec61b021e5e30f37039769362d991d01a5e545c0120f2f15289bc878a7302a48cf21823208ea7cc0658609f0190978ff28234e06c39681c2ecfc62720c596e0e930657603da4a3f1aa48df1fb480caad2ede38c46df9f90cfd21b59832a960ec21d12feeee984046e16924a220f3b 0))
(.cut 390530447069
(.win [0x304db9ef48ef8753e,0x6de4f299219e83,0x4275b8ec186133,9966763359699913,0x8c5923a5186539,0xe74334dc186533,0x688bc18f0115083fe,0x30db39e725809760e,9744997512475654,0x15bb7a102d809f60e] 0xe16b51c8fd5354a96429abbff7e6c8d5a9d350d39eb495b6dc11777f1b5e3f69ea091681c30d9fd6594243efcda52f5f6e36b24ab53c5c08f7b0a1ac03131f93dfb71e5013f610f80d94ebfbc5de48659550ab94c2aa7c58edc51347380a1e13be4f1ccd47b3937af2db5ed3e0a45fbea52132b300bcaa6e63599bc9db75c56d82f8118481ea727e7b192122caf033fa464118d8e85f418bf636139212f749091da62f34359c4d061118c8c1b295f94be251d3ad64325b7dc93ecbb6e92e6d1bd98bdd81cb3a25707d49182c9bd63a955ea86f7b42fe5f56206961a7e172ff830fcd4b9cfd6a3dda6b5a3ef6c879a925de3d5e78b23a009f352a2ad6b6e0d7d9ee90a02464d44771bfc385827aa53176e7efbd52dbaeee3af940c891eeba2198ce578310a5bc2b8fb46f5a669bfa4b50875c78d4b6f7482fe19345655a30f62ae079f95e3ae23f2bc75c497fd0d6f9028656b1f28af1be62e3720e669f065c60325948210ec9 0)
(.win [0xb3aad70b8753e,8596703751987582,952025325187,7883346960691,0xb01e59d83c9,0xe4eb5186539,23740232000819,0xbbe0aa46c39,0x73ec78115083fe,0x56aa86a8d0cfe,4735252921350,8816948245510,5560792271943182,581583199926030] 0xdae161fd55005da2e78d432b3289584246a8e7a63ae5e7d833a13d34134d22fa6a47d79e523b2c1611da699c500d0d049ab26dc772652f3c795face0328832b46ebe4f3173f8e3ed549e24c3a27f41d37999a60b787fb3dcb1e287d45dd8124cd2f2795d643cc7970365dbb012ad7e89cb8e8cd55f334b3d35a579c55f403ec053a24bc408d6e71347b48033f6610a6ed49ef302fee30f9759a076b6a1f0d50401b692ab1252239588675e69d73b96660e438f3c4145e01cac79ab0fdcf003e7ef021a8535bb9b2e4dd50ac0821773811a42f71c580020022843e45a287af40312dc6d20bd37000328040979958298092543881508c9 0x127f72c57394c9020101)))) (by decide +kernel)
theorem c38 : Covers s38 := fork s38 255239050971 (by decide +kernel) c39 c64
theorem c24 : Covers s24 := fork s24 375502780123 (by decide +kernel) c25 c38
theorem c22 : Covers s22 := fork s22 238063826651 (by decide +kernel) c23 c24
theorem c20 : Covers s20 := fork s20 238026086125 (by decide +kernel) c21 c22
theorem c2 : Covers s2 := fork s2 390228532059 (by decide +kernel) c3 c20
def s88 := a s87 255239050971
def s157 := b s87 255239050971
def s89 := a s88 390228532059
def s114 := b s88 390228532059
def s90 := a s89 390233176923
def s103 := b s89 390233176923
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c90 : Covers s90 := Rapid.close s90 (.cut 254970542955
(.cut 373355363053
(.win [840275019199806,566609095267150,2273324670606,724320293810958,642271968309,524553652933,116738519863,247467111228,386500988156,796894504262478] 0x903a3a7771621dd966db8ff8522f1a026cfe994e848c3122c504b49d2d241e1002be6a2de672e7f9310ab0c0920438724c2b4b5c588b047c19ab629df534f4684a3018c679b584938bd8fc512f913b66d2e61dc106b00440b4d632302820925c3105020484973c85970c229b6c2540dcd24c84533a0798a3d0d130cbf615faa0045f082058bca02b4c47050c75806c7d8e840f00553814a1106b3 0)
(.win [81639442566714190,61153967635509,74677816754885,75045159144133,83474794967863,73920849408828,57993431420156,23108691456812] 0x9d58ce7de4d9344320efff53ba126761511468b2d57884c6af312bb35b17680bcf377d27c08dc0417a6e41d45872c3f1663b01fa3715ed871265ee87d96e6f83171922c0f0f6b5291c2327a25d42a29c30059a6784767b8be95a76e0db1a577b5467efe07c6de0cd8822206cda3f58f7a924650e68be10734cd44c89bd6b5582c2266057fa8d1673c139faab82e6e67d810e7afaee1ce9ae07ce05ae6102eb8a03fea94f9483fb3a932c13699a91ff7ea699d9cdb4fd332690cdf7279c4083577ae923f4c849a675f84249efeb09893f85b4dfea0882bf9c0a4fec0383f89823fee1db257bc28487e9419ff888180a40 0))
(.cut 390266272603
(.win [628450216670526,9975492277566,0x66826f5d9934e,453541108486990,622271870857998,196365024309,972583963333,708688069889230,99751588663,810159207228,244235439356,203854547657] 0x15bace8705c401ce6e7637b83b6590634fed5fc87093a287e93124e3c8dcc320c449f29bc7068fc5b7078ea4504692ff76a5dad7d25efb6e14094f127357140206575389f6f84c50c9b16e744d0e6c1ef96642af17feba33fe18dde70267b4d2ead5e1da23d59324537b02bc3d0749692b7ed04ee008ecbb596d67dd5c56040b140ccfb7d9e8fb600ad96f532a3be4f04ab002e05887a5d4ab178d2dd088120737 0)
(.cut 252789578605
(.cut 252823131995
(.win [26567321875774,28179703821630,68555513558334,0xfa3fdc0868349,8501062063788803] 0x9a14ea4c268b7687209dc86432a89b6fc605698e086311b10f55c0885f86ec5591618ba84d3d0515f1b730689401ddf4a546c559c4625f95b3b962fbec5621f24b41b0080e059b 0)
(.win [0x36a0e9bf61934e,8740966049874894,26661872237621,22419633965765,6358953876360398,77977377862460,0xe7251910cfc,25071777848007,38765720531255,0x6116f52e16cbe,63443774247757,8883029437629] 0x12fbd2a89d1d4f49640a3a7d67bcb04d7d4694ca10dcebbe7bbea2015f72dc3636e64674f93360e58d2340f89dd0e1fcb20489776832db118531cd5557c6597934d5a41607424a8dd8137f6f97ca818a01cb5610c1d954ad6ed406825cac7118bc37412c01dd5a43b78b0eb61a176394a3f458335a8276f1647ea67813078b1422640e550bdec83efad9916a87d441b6367cde310c11b4f38c0da9439eac2d708293a5d38ef933ab177db0464bb608ade7d51f39b941093b08b3e8388c1709b4 0))
(.cut 253091567453
(.win [114707692597,330222302012,232887786183,66138512069,243237944381,34794926391,55641928757] 0xcc3526d841448b1830315d71d704ea009cd550dfb72e7d107af4ffc2f5543de559ab050a867cc242ddd2497a068529d36a7b7fb4f16eac3397c1ec2bec595ee0d59760f3a97fdedca008f9427d5cf2849cd5a676d84f0e833e3f285627861a1373275207d49fd88079de1416ce6a338f5d3263b182a2c74e1005ab 0)
(.win [9109730853838,405403892789,1907625587516,0xfb9c119ac7,691540695749,1409497201725,324332974391,54483776565] 0x1a4e8e95984f68067156eb88e7c0dd8da9c9b6a7acda89230e4f2dcfa739da7332fc50670b055b85ae38c20b0ad32c978efb7fc4db618ed259039e3bf20f5935969269a864c8332fa23a0f2585804a2087a6861af3ee883a72bb9d63b43b81187870bbe221359bbf5e6e9d1265ee1b429747752ad3df0872684c1206a8 0))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c103 : Covers s103 := Rapid.close s103 (.cut 253091567453
(.cut 392380724955
(.win [6698782209635646,674697127236430,0x95e1ef5d9934e,0xc938bf5d9934e,0x63b5344a9934e,0x5a616f5d0f30e,0x5928fbdd0f30e,0x76573f5d0f30e,656073849909,1293212287685,1602162100933,458176227472190,0x63584c564733e,895735793480510,0x44f227748733e,0xa5b3ef5c4b35e,98114061251422] 0xc15505d406dda5388b59f5e81a03cdf41fc95ebe666b4ed16edb302fdfb7b7011e538eea1d74f3455b39e0bfa8266e92c4f0a1a04d3343d232fe9622220337b9e49dba1a1574c103ad341bf25543776368d55a042fbf509560f04000d3fdcdffffc93052c1ccd68d1054093480b1c9083743c2ec01b56629090c4922ea2a785756448624d576810b2d1006e18c0ee035ee71c74d409110250c34cfc70f7d02cc811bc898d62cc0f87d2c1bfd411ab560ca130739 0)
(.win [0x65a4277ec753e,8687180268991806,4946767067583310,4905213258994510,0x7549344a9934e,0xf83b57750f30e,8156653825356558,109435519685,3216982248133,0x3ecb1c564733e,820165843907390,843376786453342] 0x26d4c6af39dfd99df009da222fde8ef2b5f6f3c7930689720bb625302e4c2d9e2b738d4bbc87b8360918cbab27ea338e789f8cdd7792867fe0bb38bc976450ba9c8f3038282aa21811960c44d8aa791d03913e74a2eba0b17445806acd4f9de12e78fd6f83843c0b450531864962751785a3b6a42fee1763a609310475cabe2450aa76232ecae2042e50df6892d60a7157f9d2a26d4be0e9df33a42edcdb4587a9b0791e0a84116fd19c0b5c5f150196b51c8130838 0))
(.cut 253091502957
(.win [0x3b4fe9c608753e,0x7c7ef2a99934e,7057507270366030,0x4aec94cb59e8e,7270681554252558,4643714174612238,5262048309,4001566132933,0x72d75f748733e,35000852706110,2930270825661,564910142299,3211616390395,8005233185613,4609923134235] 0x27a5c149c31d13d63d8a23aaf51a2a832a7efcaf0f4298fffe33d82e3feb486cadafe74b975c6dd792dd49f8237107c2bea81decf8b0e4ce072c591ee3feb88f105fa6c61b57a6f9270c0eb306fa8c7d4f09715753eabe4f70423a19a5c9e9ce6b038eefdc3d9c7212c900e061a01f0e48080d8c276890fffff0428ba478f0bc1f192992aa843c86591238f230021c5d4ec6bf5c35e9c088c6a0b2b26801a5609436b2614df4d122309c34f2d24a9b6128364a1e463c7400b350646238da400de7606be2e08a14083d 0)
(.cut 238059116269
(.win [0x73a55da8753e,22896724251470,22896723992206,43197079548686] 0x3e0bd2d8def0d778c90cf1253d7e9b4d62ce460e0f9b8f223b0a1d84027c14fd71fcfd6246edac37ec22ede7572daa365f6318c4673c98a420644557246d7dcebd36ecddd47614157eaa97acec99a25e4ef68531ad7aec3248a74844b9d50e84d6d42080c04ac 0)
(.cut 390266272603
(.win [0x4358f9aec7c35,411913239180125,0xb4fd7c6cb35b,599611490472781,0x6abcd374b34d,338545209012535,836811383664950,0xb76a25640519ace] 0x249a6a7a22920a72378eea53e5b5f0f4fa9680c5196b836401c305a3f18dd1326eebee6d5a2b27cb452dbb53028ca867d93a616939015a07d82c8eb6a8068f3e74952678f25da9871b58f40bcdd13ba377e37dabf54d06e96293a9d4b44b0c823e00a4d785781bb1ad38f6be6aad81129e8bf06d464ed73375a53a5e1e9bf7e761fc8049497c0f8a8405a495b7a86821e072b59a8b9f48a338f69a34204075707922a731d581e47f62f47890fb538abc9098edc6161f166164a1f3349d322da244cda10c40f7ec028892fe1c455e367e645dd5ce1f1f021e54ba0c62e2e85edf46d6e4478967ea5a8989081d6d234d7f5dcfe2fda6af34dfa1c68a854adcb0dae13c0dc04d1457f1f5724c40917bbf860a5e64f1ca1c0bc4 0)
(.win [287755653119029,92293037491571886,26169804895069,0x71e1df7cb35b,0xbb1ba4dc934d,0x6a6124d4b34d,0x2f7850cc06593ce,342399588790583,26353777871559,388150173397302,0xadfa1af99ac7] 0x5caa592895d0c46c7a22b9336e2ef3bff5bc6a8ab8720a80f80fa20219abf50de15fc37d75f2e19102308dda8334ba86ba2cd94b84451ef9926d0afab54e91795d8ab749d10be2fafe9fa48873bc5e89c9a003f55646b62fa9b05e53fb036b29d35b1790bc8e07feebd449938d8c747ddfeab1aa5d6c515dfb150a5c1f60c9ca62b2bc32878429fc6a7a9d0155edf9a5886de93ec212e0f66fe4f1fda848d9230e0dbbeacf8d94517b6345a3ed4afe2bf7092deb181099f5c3ad987e40719cf183181bac7be381fd01cacbdc504c0b2e4cc1a0ab4 0))))) (by decide +kernel)
theorem c89 : Covers s89 := fork s89 390233176923 (by decide +kernel) c90 c103
def s115 := a s114 392380667611
def s120 := b s114 392380667611
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c115 : Covers s115 := Rapid.close s115 (.cut 375200791275
(.win [792880417895742,6930901161768254,5248236608058686,0x932ab4615934e,9727793048163150,0x63ab88119e8e,0x6a00634119e8e,3068457675961,0x67239cf7f8e00a733e,0xdb7f45614cae,1592684229469,1654554407691,0x47e08095016a00f5c2e,751972823921438,0x419a8db0cf30e,0x3f32a510cf30e] 0x2952dad3451c6ee081b410df6cf15bbbddc02014dbbcbee5bf222994564eb5c749c269b84ab009d67987744e65ccca7591790cbd66a043ab74ca470329492af408bc57d415ede9b4aa25dbbac6df1f78e1e994492d129b887a7b88dde08b600fe5dee0fcab4641a042fdf2b9b746b95c3f5bec32d1c80bebc24eb34c83c56cedd6e7bc608490e33a8e7c7c87b5870fac780b39e376c20d701c8f0552aa35fa01341e1ca85382080f916e25870d7c71194594783b67731bd8b0066314c08263041f47d8bfcac0beeb948140840 0)
(.cut 253058014045
(.win [696479514129726,362503423423806,353041846473550,495532566483790,789260199891790,0x62e6f5d0f30e,42444868612878,0xfc5bf5d0f30e,0xf7e0c6652600a733e,0xa7bf5c4b35e,79339314258910] 0x8d3f59fdbf92f748b81859e32aad4b0a75c015801bb56c618a36324d97b97a8b8d479095e29b385c8a6ea8c0a05a83046473a28c95d5d42020aab22c0bb1a2bc8b68605b417acd117e432ff0d73effb540da35abec357e18cd0ef584145061f6c8bee9b88c762f3babf8ad87c0a2c63273597cf77e7a2307e74e4f5f0ffd22b2a6f491d76dc87e14dca872765f1117a1b196d0347e806e90b6eebeef0d5eb6044f7804ef969d566d668a487426b116263fcb224dc79416236501549ae7c8f85fb306f956add2340f4120fde58a9bdfbdb50bc466a7e4811064e 0)
(.win [4809340196779326,0x9c7c1e7c8753e,0xef4522a99934e,487560222184270,6040115417289550,0x3d06cfb159e8e,844729701954318,475377572049678,0x5dd1bf5d0f30e,0x59f5866652600a733e,962422898777134,471410975705,153944411305] 0x20add542e8215e3d369bf1139e61e3d306b7c35c421926ba5c0d45c7d3590414515e45e3afd13e002410498a2333105232ded7bf201ba73d9746f388140450707a4e3f0d34cd2b032fa3064b79b36b20898835ffa20515666a8e3fd9c622ed70703718197f1c7964f29188f8e65c585de84664de16b4688657117014dde003018d4c0743fc3aa0fc8dd16c8ee3abf637997158f8213be0799e1ff19c9503fa4be1ba87e4737f7cedf3d78e8743dfd3530cde52f829a3f5747d0567ee0198d698ade9bfcb5eb660f22c696a701aa2cfc45019a8a08130744 0))) (by decide +kernel)
def s121 := a s120 375502780123
def s124 := b s120 375502780123
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c121 : Covers s121 := Rapid.close s121 (.cut 390501685979
(.win [0x6f7b3e3f10e54608753e,0x3bdecd502a6619ac753e,0x6c855637c92a2a99934e,0x7610079849c72a99934e,0x58735fc256022a959e8e,0xdc116ae5bf92bdd0f30e,0x9151f4203bdf750f30e,0x1dfbf54ec6f75d0f30e,0x13c3a54bd25a506cb9,0x81086f04b6d7b057c0e] 0xe92e31ffb79a61920d15e2b5b8cb647990e6cd50625a0fc11313c28f32be1c5570be546a8e0983502b22e91020189d3292920b5e66876ffe4958a6645f2a0a962d5644fc30f41497ab048220eab108672360b0341e3b60aaaa1ba4a274556d023eaa9fbe89b4005f71e8b7421dcff59cc781dfe5a7edff9cfef42c44ae34554f080984b9ca9e74a74f5850bded83fb220151d00d932353ed83f9386fe4a8109b2f8ff007a8347d46570f4e306675da086bd51b5a1a187857c71210c3b776a1e6f934c1f9d89f069c221949d83936cffdaeddb747e2c9abf77c03a1023ae7cabf2150aa9ab2775c56e2b5ca9f92a794095faba77ef14a7531a2aef8ef9c18aa30e1f5aa6f2290328628ba74da4a5c37488ab1c532f478cc280e0708052d1ac414a4de16c91b9d76794d281df65a8481906d8d42d4c285083eec29667425ee36c944f3264391a01e095407e024d49fbd0c88af5c85ccbae74de61d951238add9f7b4fdb24f955e35a4ef6ae3051f5a09395f3648c2653a4d3b4fe1ad98e1ee4bf6b7ca5f95b244fae74804d63f8d0466146f026fb0a09044ed8190ccf20adc73f04c4e08384da178b9230f494212eafa14dadf40c0ac2235e6b3915516fac9cc1e70325c18be61eb80e6ee38d0f2478eaae08d843aa90a65e530e360648f15e54c4a1120a49031144ff6dc667e20a641a28657d462e14ce 0)
(.win [0xc87ec672245f7ec753e,0x83580cc128619ac753e,0x1d4acfb24b022a99934e,0x137b96a405c22a959e8e,0x15ab3489495fbdd0f30e,0x184ae7a0b91906cb9,0x28ac1918bd7599057c0e,0x5c9d60a023b546179] 0xdc896808da296aa730fc17a14f721d80b89c8cfc9f1c11ce579a33561ee6083aa1a6a6c611096cfa65533f3723afa8264d2efa9fc33823d7c1da6a641f4c06941530baa3d476156776c119388a9c8ed366bde33fe856fdb4c5dd5c1afebb7961eec3b98f1b870d106acb007ceb471e97ed98333d221c627c1eec342fb4d34563294bd68747bb207c2e8853584f80e7570282d70436960f1b0c3f25f7866c22426dde33b739f4bdb996667e1314eddd162d61dcd18b5034315ac4006507b594bf25e874de742ea8d7c04b16e93ecac9557b609a1b59362e4cb5e1b929e2d1e326fb7ab977bc8ed360267af15ae60c58cc21ed13b2710145efbfa19afe86ef618dd930df5e1f1add48fdfec05937b1e322f8185646b484671d4c5a05386ab550180ec366fd9d7b32ac380bc24669104bca4f4b134bc8a152b481e8082bf0c48a81a0f9116a321e3551a573f935622deff9d334ab70175bae763d856029a325f904cf5f7ca31f0cec405a8788dc4818b77524d513773de648b71abe3c8bb5768a759d72c590eddcbb945521100b13c68e3bc2c2bce8aa238afec14d229cb2b1ea4cc9099894b78e7d31ee11a275b5677b4bc6657609c7cf214a6bf7c3918c82b1449 0)) (by decide +kernel)
def s125 := a s124 390262085339
def s126 := b s124 390262085339
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c125 : Covers s125 := Rapid.close s125 (.win [56357588333886,0xc1cf1c086930d,0x9259240879205] 0x30cbb6ef5204e718f45d01d723a5ef1a89dd9ec1ab2afb73262e2e5a7942513285827bdf5e2a4ca333839ee20277c13a1a6d52e4dd4c74cc4c5fe8dca93957212db43be4284918a2ac2611e4e7ac6663faa229710f8c28984ea825ac105000ad0a7c2e69080c04ad 0) (by decide +kernel)
def s127 := a s126 238030280429
def s134 := b s126 238030280429
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c127 : Covers s127 := Rapid.close s127 (.cut 390228532061
(.cut 237757184877
(.win [550256428741950,0xf1b7ee425934e,558045606289038,520091819155086,0x9f07ee41cf30e,495502354318334,325647411473726,0xd12827c583de,421729172513,977266115521,0xf9f48e486d7e] 0x3bfb44e552cec57cf30f07c06233b0e22e22196d292b138c3c371291e7b9e2199970eca7f16e2732d8888c4a004a9c5db4fde1db8092138870613bc28fb499c7606313cfe581f9e08ffb670b82a0d6dc4634fb6c88b81b4a5a5c220524bc91bb224aa7d057c013ae87c8cd7358a4eb1916eb340a95184534bccf2a1ea2714b3f251a547b860963c62e2a7cee1874be261252b082a1e523db44344fc9127db1c5d6e823f62831f251d5c9834000795ca085fa38a6e003f03473b8e188891b0d208a120741 0x5ac59cd5caa3901c101)
(.win [368527772513598,2391004443966,0x403fee425934e,0xf08550219e8e,0xfdfd4c1cf30e,600878341747470,93081098552318,24201472088910,30428539415870,212627719105,7647428898174] 0xa55a9c9f74468f7ddbac21b50af095effc1a2c6223a2b433a9b8f29b671a649fd0c7d0202a4e3e0e7544030c0e33a905cc0df181929b5cf43b48964f58d127256267ab292365d14462972eded2f13242e2316f49cc371e4366871540191ed1dd61373cac8d483a0772a4eab3003fec0bb875646dc9b19bdd4584c19f574fb549648302ac1949d68550028912dda71a862b6f573c3737a99f78444f1f022484ab2456c6b6ad1360004094308782481005c1 0x3b5673572a8e4ac51cb249258c16102))
(.cut 375498595035
(.win [688485656196414,0x4147ee425934e,0xb90550219e8e,0x3c37ee41cf30e,0x60ac8e486d3e,259812328402,173972421634,105120033833] 0xe3db1899a22bab06242084a258e8edcb13526e5f67ff8c25a46d11c1e03db69a96c59c34fba051baa054cff4a3a07d66b85cbf3baef79b9992b99783b7a74ca183e57c9a9795988e1e025b91a78f3516be20014f4f3fff266516a82b2fe701fbfae68aa9fc2044f9b0093ce659a62184469f1343c2946047696600e8e7eab1cd58aba0570b85a4586f30a04f86e71dc64850fd468a7cf082f03d1c96b478f947189a274e1143a051ca60f9088100640 0xe83375f5b5859baaae416082)
(.win [754311552668494,0x6cc7ee425934e,0x3998550219e8e,0x943fee41cf30e,653854213206798,0xb62ee41cf30e,0x892827d083fe,0x6442c8e486d3e,334202986327358,22177357528110,1130751165394,160759579602,153438415913] 0x1841c4ef3583e1a55fe5e197e6c0f9a34e8679508c37ab6eabc65be1d353b05797af5b278bf6040a078fec036874b30ac02d0ee7ea945771dbabf4ddf3e190007be875cba591929bc299592fdab5d9b9cdd6989463918f7e401e2820f33bdb30109cc28cfe3560682b1eb3b675ed36a794c8771e27b9f44059e24dabd3868f785c3c80a37c90001c5ee5267d45598e9f0b63c2cf13e743ea5173a5a6668281e4c4186455643c06463140485281109345f5838c108dec616b389d141089f4223db881106c3 0x57fcdd7d6d8299baaae41a082))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c134 : Covers s134 := Rapid.close s134 (.cut 390228532061
(.cut 235609709421
(.cut 375465040619
(.win [78206673384766,74840035587390,0x71ddbca9934e,913082279367502,95102331097934,749770442339086,0x9feb8b8083fe,65030293581054,256903769267,0x5df501b983de,397862726271998,876085011769] 0x538ca7871f30892da6be20003501b1101fcd6bbebf4f153c9160cbac22291c796f109767d93d2e15b506e629ee79a2f9408632e4ed311fc3b422a4c1f0be0cd42eb798bc2d79c0fcef1e8bb988117e3f8d91489ec20d2c9dfe667f4d0d8e27b882e721a90236d4eed0782ebfd243b8d61ed7cc6354ea72d45217fd270399c6f0736f2f0739766454f3b3ad7929009056ea74b9988100637 0x3b165e7daa79bdaea66818082)
(.win [477022839173902,0x6743a27883fe,342655865603,251816412097,0xb83a8b8003fe,0xd862a89803fe,401511572793,392946707438414] 0x679b2a5cb16dc61e228acc747915bb226c531a88758573b2d11ae7d481fc14a313e1de792075afcb60d52868fae86391875bf275e37626e4dc9569ad1e033a20c9c31e30e288b81a8a39a4d92fad42e2877d9fe6eed7906ea27afe9e6e13154be70b0c7c68609ad3296a73076bd2cc74a8892c2e7d2a99519e226e16eb27ff5d33a9f86b3716608c80f0633 0xf9bdaea66818081))
(.cut 238063900379
(.cut 253062142813
(.win [0x83cade299e8e,35167668903566,0xb5f484a4f30e,894135647400718,72223583411,285947493409,523135091708,201904978956,938424165689,412991936633678,804746431404878,43720586329870] 0x613bb00f14393f6f4d19fd1fc66692bbc8a56c848a32adc267bf35ef3dc8b10345202cd8f302a149928b3d2f66fc13afd6ed939386435692cb700bff0094d9efeebed93f424ee5936f7396c8b45124721f8e18f7d94974e7f8bf11f1a785fee301db034f8ca58bfacda122b7e232496123dd1e4de86f95b974c44c01f17895199db29361ed0ee6939e4d192ef0445ed20c23c10f0208a60a24dc0c8c88288d28d306803921197d804b7874ab8871230a10063f 0x241da9b5eb8148dbaaaa81c082)
(.win [418092000321166,298022918004366,0xe31284a4f30e,0x9d4242da4f30e,0x61962da4f30e,187645586617,712010732291,637143903411,0x77cda12d9b4e,390805351737,768292453409,1670015091708,482399058956,2471966565689,0x6ca29a12d9b4e] 0x52bde818880d4ba10a0d63cdd3d2eab21f0dcb1cd44e2957d048eaae746b645d175dfbbec6a7c335bdd8d301041e358fc0517564654ace764ce1d0b3bf41bf2a4975487611742f11fbfcd4293630cc0d695a94a1074b7b99f6742fb0ecceb3708945bd041225235d08ddaa4c70311be10d94bb6640774bebf4f5a70d79041ca533cd61be0c649e0c0037f0046cb1487e50c671d2d8384832eca3a72233c0a024dc10a110737 0x169aed5d376c56a9b5eb81e082))
(.cut 390266279643
(.win [0xd33bf98753e,38416891354766,64133217448718,59099941577,59086628559694,74441136642830] 0x18aa062c86ff62a1221ea472c8e4dfe088cb00eabc4c96aea69e399537e9a09bb5a947eb1b80f068635c742dfcb91df79f611e170c588ce4ddda520d8c009695888fd442cb00e6c836deee6bb48b1980d97f744d238e64d50a72429232908896918fac36fcc17b0480d04ac 0x535daea66816081)
(.win [0x10838c8f84a4f30e,6771372353651708,0x437dc1c3106539,5196694395584268,0xf81f499b50cfc,0x1611c59a0bb864fe,0x4b3efb01119b03] 0x1dfae8fe3f18c8b9039fb7da3bb329ba863a81803553a542390a1bab856750f4154b2a0ace05267b0e90dae23e5b462d2ae9e37b8b015a7010915dbbd309e21170c29156f369b0f757e9441e026d4382fff0e09f9814121bd10591269236a8e99c13f3e6af59e4ea53ad5715c739c90c28eac5beb1fd0624aad22d338671bd5df049c1900fb9a8901949c222a546debb7d321dd64b3728993443305e7504603e0614b4d873ff0b04c75a408476dbafa67771894a5d2a1a07493491a18cd8dc0d947be6962e603f34106c13ed495c246cc1047080a584f2682eb23bc13b8884738b831bfbef3a4ac94af4a4417861a3e609f042e8e118002d96f3080a62c9c9120d1545b1021e891818a8c7018d2b677019e4ff05d70c04afc6748c1f0dbd 0))))
(.cut 390530520795
(.cut 238059181787
(.win [24327353824574,0xb76bca9934e,41226259501774,22703226327758,73004722008846,8954751333134,47796145650990,4702565069894411] 0x8e53959ac146dbea9bb4f49a4807b7e32ac6e58a5209e5298815a27904f94f08ac5a3fb2116808848fb82e97f04f50076eb0d68492ac0a60383f04bfa233a83398307a094fa045322437145e1e774f11408da61cc8604e3c0cc0c04a6 0)
(.win [0x53854ecdf4f3ebca59e8e,0x107c6badcd2950b9083fe,0xefa545e91fac799303,0xb107ef8183d28c6d39,0x1fcf95ddd9a1d8ac9,0x24c536ae0fe48983d2,0x1de9b389b4240e9930a,0x3cd18dc5b7004bc6539,0x6166c3a510efa08e99b4e,0xb1c02215b3fc63ca99b4e,0x237df873465428d087d2e,0xc8188d67d76e147c02,0x298d1a441bc9130730c,0x7f9de2b2de90b90cfc] 0xd0fef6b1a68d8b49b9a16bc1d8be937e27405b3ef80c4b56278f5907f9c29728096e88403c435d5a518d323d6375f8debd4ac56428d4e19c580c252594d67beff3dee668ff6944dc9344a769cc6e98f9af76b7a40853a48fa7056297c3206726ceda776d7e32907abd3c2edc4082c4074880298880bb6dffbacaf5e4879928327a718693f24f6e696cde275a4cf19dcd560732f0206147d785c66ccd294c47c4a8e35c039f98170f97721ae53e3a9d17c1be90ddbdd495b6e61cba403877621b816cddd5e3bde01ede2aa172ff9a0be1c9eae685e04266d497f763b8311aaae049e1e0813375c569179a31637768b7fe705b377578ef7807b78aa85cbfe51571f309087f38130654ea5556be0c01a2ae7a21280120a603d4e320044425884c76a9d1d8995b8ab2e21c39b3167fcf8e9b0f212f9a0140e54b9bb9eb13f9805a4242288536eb45e4c03bf17c5cf0748b0de6c76b881a111c064f9413b5b75df873e0c287262caaff800c009be7c4e6f643a9651a5ad11e11810a855d6466bc92bc8a205c7b9d1db478cb404ee54486ecc056061876f54e6f5c16e71e1d0313a98b8673e479a233cf011d5127110cf8409daaf149a9ee64415abf8a7f038f20de48b0d8ea62c81a111c064f941c27050cd97e784c321742 0))
(.cut 235614362477
(.win [0x59cbd4bfb47f9934e,0xf5e504b9dbca59e8e,0x4fe00df190e860f30e,0x500bb375d0b9083fe,0xbf4b3d715559303,0x58c4d0ea58c6d39,0x7ca874e3aa983d2,0x754a83cc6490cfb,0x234a79a46180cfb,0x540a30d1f947c02,0x74fe68baa8d087d2e] 0x395c0d3aef4e30fbc0bef2edb57874bdbe43fccda51e7e7287be732cc76f1c8f6cb9eeb492884450314c13e0e0ef031acdfb9a32840bb9190e399d5b633bbe2332af8716a3f669f8838b1f5e5e50a9b648ad5ac73c0521f6a2041ff14a5b54214c495208d94c66439ef3d487e363381104440b66af0bd705b8c2bdb3d2453b9ab4b038397088327fe81232a989b3e7461aeec9c9c2e07e62a6fb4cf3c039ad5e4cc0b9801a02613f40bf068f6a63bb2da12b9b2117c682968c66c39a2557edbd50e6cae7cf1c14365b4fc3368ffd35297b29a07426a8aed5eb3becd0d7a94904d0d7a88dd4e65798d5839b101035763c763a57b482124ebe44f9175e84f702752ac5b60f153fe1f0832515daf70222ada87f1cbf02a06fc937c4f14790231f1561f6cae9ac2cf717cabf71f0120e4832f11967b4d3f086de3e30b004c22649f0169b1cf9f382936a40fc024c4108670d72d9bd8528a2510c1 0)
(.cut 253095761629
(.cut 255238977243
(.win [0x7886f14b385ad9e8e,0x25bb97644a0c0f30e,0x270bca12f0c1083fe,0x921339c9f0c004cfe,0xf02e53044c7107d2e,72704334406094331,0x43b5c0cf852719b4e,0x11f261d27505b19b4e] 0x2e45a003b718a4c539f1c02dbbc641f1ca32f5504c1368c39cc3af7ac818f3ad12ea1aff900d8df061018c89d80cc5abd5f221d9624c090d853d3e26e283b6f57f79d23127920e93a0130338e6d72a580c9cdf8814f50c956d4fd1164ae9e790c27acf2cdc74cac6d83014509fb8091433c4779480b276f3487319f1a8024fa86e685737ae706ee76587c7891389f1c26ffbe0a0bf8c441dc4b96ac88d8402abfcec61cdf3d039db844b9efe74d63a3eb873171dee51e993215d3097fc332148bce394366cc7bc94b03ba4aadee45cecd7d0d31e10999b40dc6790f19e54043be536a9cae947c943c926651a124a145d90bc6917dd4539e5e15bc55cffcaac7819a1d43657267e9f4bb648ffcff5720b464182622eaac1d43d5b11d9973976d4a50f1861f11b52ab888cea3e58234ecc83699f02be7a087d2991f2c460217c3e87e10650abbf0891e957770a18af62f90777eeafc83b304cbf0624847df3101944b775950bc1f7789ffeffe5d88220fc8 0)
(.win [0x203f0ca8f2e09e7385ad9e8e,0xedd5ec33eeb483820e8f30e,0x6185da861a6d3b50a68f30e,0x3b301e226b583a4a0e8f30e,0x26e87a4152c74eff0c1083fe,0x131a35f34fbdcef9ad9303,0x150b599df4943a7e546d39,0x612ecd539a272ae3983d2,0x133fee2f200fa71f0c004cfe,0x261f42fd0a75a4265704cfe,0x19ba78e7e892689dbdb30b,0x8d4fe2b2e6979415c7c02,0x14731cebdaa46926c7107d2e,0xb0df13524b118a4a0d07d2e,0x10468ba1624c49bcc7107d2e,0x2974be1c7451bad3cb30b,0x4a70b5b7e8cfc84c728f70e,0x8106a4b7f5cca69900dfb,0x251eb0a3fd758a1ec6539,0x53c9689d80c89d052719b4e,0x343dbb45439c5dfd05b19b4e] 0x8a4ff07e2757affcf14ebcd984f153569117e3f56d8554f9b8d8c3b84cda4db7db9a0a9ae728ed5ab0fa21f79f43103ab3649dc67b05c928391440ec18697470d20860a19a3f401f35918a2b8891b6fcfcd03654c1238bafeb51b4d9d0b80714c8810491a39f5fd416d8fa36994ba7f0310928e91dd7388679316d0767ef679ec692c0b1caf043149c299182c5f2d80bd7d9f1500ea66e5343cf19474f12b15f5edcc5e6e6e9976037b81e629d301e1679214d56ad73f5e9f67d63248a2c21395000ba9c90e0bdcff8e02c3eef96ff083341d90ecc3bd95837dbfe45b9ac1f38b23ac30c0887a096933ec50e62fe1e9bba739a115f14c5f6791cf0134268f45f23ebfc7673c4d983b04e138ce7d70098ac4b00d78c7b58dbdaeae6bb4e7fa1ec653bda9bdda205abe3c652c2ec865cd0704e19266efe5a61e43db31d8f183312670b9db7ddcf186ca0f4fffe99f025b15615dca93551d9d599aa8ec5b3569c10290c3447dc3959351b6b68ffe9e27f49e82cf71186345b86edf7c18d9135c31361c508c4f78f7eabba25eda03fa4a8d3939b5787175d220dc3d60cda219c6d540b1d9a0ed9527eaf3c69629f947e01951b101e42437c4bb81914d419890adfc818e68863cec5d099fbbbd32abe79bd00f908dfde28b42c28979816defd0a84774bfd24021696729e4c58002fb9df15724c23b123273a62e1c5b539134e74c5c38b6a87171dda6007185f1ae41b880cb54a55c9fe63d56121c286e2697189fc7bd795701f449de4543631e0c5035cb66b12496775d11cb8a96c99019079483d1cc4 0x2ed96677a3488809cb1d9366dc2972ce6bf5cc12c72b723b072102))
(.win [87836621749982030,0x135c40ff84a4f30e,0x6d77b35c6cb9,0xf6dde9a0bd083fe,0xbc15f8ad99303,0x4d5e50da12d9b4e,0x4dd9334c06d39,354945714981577,0x26becfa0bc04cfe,0x41c1c3759b30b,0x567491b240cfb,0x71b9501c87c02,0xa30a25faa0c7d2e,991011851734523,0x67a3c59906539] 0x44e0dd135a83a89059511cd427be23afe710576694af4d3cab3675866fd0b0f41d245230d185e1b0844c4cf7e48435dbca6e254b9f2d4e1c9961f36eb92927f446a1222734773169c986597483432d788348379df27a509ea3ab1d2fecf0fb6dc317c3b031cdaeb5bfa36e59370f529d044ecb0a3a0877a674773819faa1af0da140ed360f8e048b490e4ea8c977a1dc61fae35ec1abc3e4b2b11ee889a527acafe94ca6eeb3d097a082097efc4a319d0466437e40f4cee2bbc1bbb86d672f04d29bee7026026dc38826e77bd197174fb6f1ff6a6b49a0d93cd85ee2099d09afaff6a9600f9e9cc1b0bb6 0))))) (by decide +kernel)
theorem c126 : Covers s126 := fork s126 238030280429 (by decide +kernel) c127 c134
theorem c124 : Covers s124 := fork s124 390262085339 (by decide +kernel) c125 c126
theorem c120 : Covers s120 := fork s120 375502780123 (by decide +kernel) c121 c124
theorem c114 : Covers s114 := fork s114 392380667611 (by decide +kernel) c115 c120
theorem c88 : Covers s88 := fork s88 390228532059 (by decide +kernel) c89 c114
def s158 := a s157 375502780123
def s221 := b s157 375502780123
def s159 := a s158 238026086125
def s184 := b s158 238026086125
def s160 := a s159 238059181805
def s175 := b s159 238059181805
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c160 : Covers s160 := Rapid.close s160 (.cut 253091567453
(.cut 390266731227
(.win [95543119607102,0xe0e58034753e,0xb2e79a9d934e,78163665064782,17880131112190,0xfeefc2117c0e,7129604970836749,107683537207,0x93455db0733e,534773927877774,87690339193] 0x3619f7cf7e6419a6897721801d3da95838bc7ef551644796a63c3ca6a77ab034f88a8044e8fe67f6c1b481e17748a5bf9f32c551e98716133e17795bc6511c505e804852625c24e8547458a87ecd05ea15c12d83f9e99f1e34fc3590bdd6bccea4b0921c1da97c32543fb6bc2573708ab9133d97bce5cfbba24c6d24f6cf218b8e26d30246c1112aa4a0f05b5 0x61dab9f6a816081)
(.win [778342891287870,0x7bc155db4753e,0xf15c58034753e,476464790999886,0x499f6e57d934e,0x450adc2117c0e,1387925102903,0xbce455db0733e,0xf6734a88733e,496786621641566,960093944591198,0x3e1f1261cb35e,533342918828926,0x6fa012618637e,1117303970950,1144895594870,0x8c5cc14e00a7c0d,791167210053] 0xafd97b1c8630a8a1c91ae187b7d4e5fb3ede128f631f2b6b5e5402919feab0e5a88c204a2193b402da025fbe3915c35dc5d06a3578519e0394bd71ee4ddf446b22597c1b5b62fb5e0d9457ec43230d5551f72da7eb29958f6f31550ef304ca2376afa1c6ec505123f6d50102d442249c499c853f0fc634b213f76bcfa93dd80e4d5c797d167dadfe143bd8669739b8a586b578f8ac3233d786440c18b9aecaafb648fc05b0b3d58be8471aa6bc72c96f4a18a1307b9 0x38e632c3b34c2cd4547621de22265e21e422182))
(.cut 238063826669
(.win [354753564669246,71867953384702,488938037935118,895354429751,1183607989,291844678709,372139013206846,87811208029,42326078285,301346750553262,994677921184830] 0x310c26caafeea3a6597f5a3704888cb37de3b653299ca8d60d7b997fd1bbba863b5671a885d1c2029943a5201bf2486cee11e1bfdeae16de1693dac5cb7b0db9daef72eff9107a5866527bdb084825b598bcb8133423429fbf7d360aa2b5048c7fff7b22ded329b0febfbbeb7c9ad2a000a8bb620d4c383906a48bcda58ab672fb7b32243d3272847dc505cc80966a14afd2259914e2ed4b1e4c28590630f0881106ba 0x3dffab9f6a81c081)
(.cut 390266731227
(.win [0x435b2f809019e8e,0x6438565b72d0cfe,296452217739975,421364819845495,0xb1e1b5e19ac5,0xa7c24ef7600733e,94731256247133,572440007441421,0xd3b5a64c7c3d,372033327496245,7415870364800] 0x78108958d7b65c596e8ce30169aa72822a04d5a50ee105ed0436227017c9da754dc488c29cde0c89aeb48ee56e4f4342d2ec3cad565a2e39891368e8d736f2599d8405899bf38e82230da8eabcae2494ecee042d5d7e0c7643b31fb02255e1428f1641170688bacf41fce4ee3a44558b95f0d3c0624591688cbf24a243310ab17ddbcf87e72165cfa70f88c81e7373d16c4a6f7ccf762c2d5e40c6d17b90b5c428caf56771e9a7aedf875d3bbfd7675a41f337861193565fcdff3853ce12f3abbb9b658a7781cdd256b3cde449ecf2ced6195c529c696a96c97676cc8afe74ce8eb6552ddaff8c794c5acb9ef9bbc6a9a09dcba044e014054e63d11d30243d118037e55c83687c3c69583c663e0b01f17a3685212b0789081a0bc8 0x7fb368a9b5eb42e081)
(.cut 253091502957
(.win [0x7762c8e54753e,0x59f3550219e8e,0x7134961d0cfe,564622039546894,459076568061,657332738759,378423366153022,82368574301,917068624717,0xed69087c3d,357682412597,0xdb7c8e44637e,0x75ac8e44637e,457569303028606,797454998662,500122542454,1168223269941,0x6e762704e37e] 0xe9064ae3f42b78b06f73b2a2846132b531fc89d054dd564820dd11b7dc24cd18eaffd75039559f65a622d18d255ec1a7ff9ab08a35e478e6b8bab3015e3c5361b7ec466b4c201210508cc083e588168dea90a8c4610c07408fc26e227fd179e13bcbed5b5645a2f3ee1071f890b1da0e055b31efbe1466d23ffff1415f22181c553dc027108881107ae 0x2e197c62e7c9f08c21180332ea3e10b4a0fcae2f30c5ef6ca0d9463184204b042317c20f7c6108401c204)
(.cut 255238986605
(.cut 235911698285
(.win [5961891290766,28295720930558,64332268541,734267284167,13293347191,300341027127,308125995717,0xe983bef0733e,329280435037,94582635533,392116075581,407818501173,315163607851902,421004156038,275435779125,279317335229,0xba9f11f8337e,128451916626] 0x4ac372a7d78b9f0da2f1a783618fa4109dcf53148925881d1d41752752d333b288163848d97c1295861df01779aec582833375b1adf2c7b490ed611bee382e62f4da7a2e9d69c21830812babf73dc23b050019916e68189918bd7307f7187faa3cfde66b735418611f5140c2ee8a04c9e18170a276a24c0f062a 0x16021193e1173e108c5c06ef64932732943495649883db18be3093dee906cbe107c62f7ce0f8347524f945ef9bd7184620a0ea3e10b4a0fcae2f4db8462f841ef8c21084df42107c22f7c6108bc18208)
(.win [0x16fa5225307d9ac7,0xdc610bb73bef0733e,0x10063ff00ebef0733e,0x27eebe3b71c554cae,0x3e58d98a1a4b35d,0xaba55426d07c0d,0xaa117466ab07c3d,0xcc75da2e9207c35,0x2f185a0392d9c86,0x7a67b748c586176,0x1ef3b26b0807435,0x8fbfb817068ace37e,0xc223d4c4fc4cbd,0x35d2b2d704d9c8b] 0xc8f28fcc56cf40b38184896c3950be822a0df211fdefcf854f9788886adf6fc27faebcc2a3dcef53adb304e36f70c409ad6e7dfb8c7784f93ebed73374fd63cd7038423bb57373302ff52483ba53b05371145203d06ab5b9549e88fcbb47096a5094eb863c27c28c1ad5a16350c6f01ed8af36d6e39fe852cf810f1e7cac0dc7b0923b029545ad255af1bc5c7cb8e505d80f9478a1abb90dacfd3de471cca07a4185688ed75ce19ac72656eea36ed5dde482375872b37ee27fd8f1f93d4c16e00f35464c367ece829a01222a086fb9cbae9109aee666765dd9f6db2c6112ff60009c4d6a38a638a4f142c957f13d722ff9e326e64077684afca14bf38cfcb5070279a0b4b067fd3dbaecd98b20e83f61aa6fd91589993f924b34e1fbc44d8e4736a07bb125bb306a80283733d7eeb20acf32e1b32cb8a178bb332d6d6e659ec630671cd6ee218c0951358e4e9576b3282963f6bf6fbd36b6a7cc5ced0e97a805c22d37e8a241045 0))
(.win [1263852427975,12742320503,0x6609a6a0733e,294820819805,425660283965,838526073909,400354730358,83187223741] 0x837eb4a0dd140d635aba14daea49cd24ef26382f41bac5cee527ac2ee0a7a49b7c6ad09f57d17383e47959a99d269c7a4200b659acfe74c90f42074b8c99dd7907290c9b2dd3c568fd95c153d408c93e4406c9dd9776c383da5c94d0506debbca946e6c98b83a6814ea265fcff58a06940d8a794d4345ee379f508de9079386a6eae7f5a7d7c24244a437ebcdfda5044c34f815a40b9ea762b8c511a45983440762844c11063a 0)))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c175 : Covers s175 := Rapid.close s175 (.cut 390233242331
(.cut 253062207325
(.win [0x391c2c2059e8e,321890883575438,0x4b5920fd50cfe,0x9c3bce883a883fd,0x94ce74683acf30d,8448055810759,4526494816965,1851650503479,0x3031ee5a600a7c3d,0x24e0374e600a7c35,2875620356471,0xc73dbe5894086f37e,7614539194014926,0x442920fd17c8e] 0x433021534a1bb9f33617719455ef0edcdcdc8db712b76c3012c1b747c09df91abdc917bf04d4209e0d212b3b6c6f3d6ce8bb217bd09e0201e9bd987fbf86b4bb27bc0231e4eda21a4e1d20f59134ba993dca245f358178f3995f5854399ba17cb887a62e949aeba3637287d3bc9fa3f3996c1301c6f60c4f3318c8eb4c77eb4021beb9c06b7304d83b953e9788d55bd928e9994dfb3158c032571eb58e28f50551350251bb8a1508b2 0)
(.win [0xb967be57d934e,6952289596448398,4960799161650430,0x3a21237901e6e8bb6d469ccfd883fd,0x11ebf45683acf30d,0xc3d73dd9ac7,0xc3cb61d9ac5,9010163047042254,0x7b6fdf52600a7c3d,0x3fbfcc8e600a7c35,8573464899895,5535945748855,0x18051be5894086f37e,0x25e6a20fc99cce] 0x23beda95bc4c43d5d76abda1b9fcf8463bf2c2512783517aa231a30a529b014707b39aa85ce0fe006031501b7eda22ea4ed21e542c3d6b2107008f9aafb3473449973db5691f5df36c77c5019f49c90ae2824bf49547f0facae48e6fb56d00a0828d89896f33bc83ab419eff09c004c3e5205bb61ca3398abb5cd31d00e81f7e7d05a7a7cac5e3e209244fbbe65b99c1f5985f2a7c91f05665b87e740b193c01e77c210dfe71f7e778a160931 0))
(.cut 253091567453
(.cut 390266731227
(.win [0x6333809019e8e,0x766924a6fdaa2114c5589d52f80a2dd0996ef883fd,1466221828807,1452521134789,1250879441607,0x198bcd33e00a7c3d,0xb57ff99e00a7435,5152718483767,5649516491571] 0x27fbad60162f68ca651e1d75a51119d717668962251f54767efb1c85c100205096e0e568364a92866f95f45f23cc73b107d87476d95de78a48936ff1f90f96345e3cc90b58259b70ca27a64b31a04acf9790e0c1450a12b4e3214327d1d9b4828b64c72834bd16f84a7ba17963125654f3b455c6e931c5175e0fbfc248b26d9fa7d52ac624c90a5d2de8739807bcca7e8cf6b94473dccf2e40a775058d3944cdd83ceff56ebd0367da081307b6 0)
(.win [0xd5ec2e2ccc3c083fd,0xebf667f19ac7,0xe93c4d619ac5,0xe11864898ac7,0xfea5980fbe00a7c3d,0xc06058d33e00a7435,501401244168503,540964782633779,0x5d6db78f5f4637e,618662970104963] 0x5c40db62c41413d303404024732a9a972120eef414c7ff1e2a2c5a954b54cb7da117c2b92b251e07833adb37bd84aef165bbf23567f280f73ec36ae9f84605b4eb4fd954bfd5b0fc72819222b03df631b73a28f594a79f1847dfa85cab002c0012ab4d081b3d4087b55da223d073a4ad935d4f830e2af146f01cc12a4cd30033c9cf972349fbd4ba7e5fa060b75f8d5e611cca8e771ae0c7ec0ab1a8d34a1936c06ae48c98c67062d330d8d20c7a8dc8d52bd202d1b938b1b0250c0957d2e66447d1db7247546da121815689fef31843fb6344085860f0c569ae595299220e594574665c3501fbc69ab2a08c190b3b 0))
(.win [0x2246bd2c2199e8e,0x208497f0fd50cfe,0x767bed0fd50cfe,0x34a3adcb083a883fd,386037892094663,0x68cc6d886177,40781471390405,419016829930183,0xf1d6df082600a7c3d,0x5e35ff7e6600a7435,0x2acf9b7a6600a7c35,435363717346099,0x8ec657686179,0x2b77887c4e00a7c0d] 0x78b0ecfdc2ac2656bccf9e17fa08c5304a4e899c3895d716ee19d316918fe4706c361380b97118b51102402e8fe95c50972ac23ae39382d4f9961f58af7a4377a76c4be44c728267836e5286054717f419612f24f46bf383febd9a37e2cb954ce707d97c100608d7e638ac7f8b76709d1bec5d17af1bd6a124553987f78b3b3b25be6cbb4069e11dcae9e2ae891bb33301eeebb94335102b034f5b63c358c1083e356d1acd698da3d21bf521999ec508139c7a30f583df30a5af69051ed6d614c3591d9c009e2b9809dca413261ec9a050bc54c1216a40c25bdfb5d72af70b8dfc81a0b39 0))) (by decide +kernel)
theorem c159 : Covers s159 := fork s159 238059181805 (by decide +kernel) c160 c175
def s185 := a s184 390266731227
def s194 := b s184 390266731227
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c185 : Covers s185 := Rapid.close s185 (.cut 238059108205
(.cut 255243769563
(.win [0x63b4f29dbc69354099e8e,0x9f763a4bf7ef30f099e8e,0xda187ee05643dc2099e8e,0xe84047637638dc2117c0e,0x7648b9e05ee8636117c0e,0x398ee558f8eef5e92293400c3dcb2f570ab67bc6a5510a4a1a9883fd,0x714954693254b4e83acf30d,0x4e806870cba9bcc6539,0x5b735b9c9b2bdfd600a0cfd,0x71ccadc539c183600ff0e] 0x51e22aea388f97a79719b299be19c75b5bd4996419766c7127eb53e337c199b17fe2e6dc733a00708db0727cde34a09c16bba9a7f9bf54595d504bdfbe21f3e0ee70b6a4ee58e38bca32755aef5fd199c601c717d67742eef6d449ceebceb10f286a256f458db196c7aa35e686df6a94f5cc36a0ed19aad3481597567e8a7d45406155a0831736ee0ade47f22e2513e42c002f57a373f05ede393ff3889697985e0e360de907a3a6a5b0e8a08e1eb0b4b79e5ce63f8f315d1cca32e1fc3007d9ed0a689de2a8ff49350e4c2087d1ed5dbc0402eff2ad999865909a04b01a76978f0f63a4f55998da18783d4a1685f2283bac5b2709b18be820a5c56f1985942f21c1f3860c54bf28c1605a39ac3b8a6d411a40454a4b66625a08917a056bd74e419003be3dfd1c4d1018f23e98f8c20ad2487df2893d55c413f571dcb941f4dfa819238801d9f2e1fb4c78618e783c51267f0a3f0f2db861c3302b2e13016d9926c3cb53dd7c702104e5bbb6e159501a7697c933d1a4308f763c631a30ad2c8be49d94308c44e39e861c5bd1ae9713755a4451c3776dfd40ec366c3da93e84cd0e285efa85827626a0300c5607b25c11af30b1ba691a00beea8d34c42800c33183e 0)
(.cut 238059181789
(.win [0xb01f13d5ba0d9e8e,0x1a97054e0090d9e8e,0x610e0fb19c83fd,0xda364622986539,0x9e6f667258ac9,0x1dc1cdcee3f600a0cfd,0x243a04a30c6379,0xd5a0a907c6179,0x28bddf7d7395fe0e,0xaa8e654d73a19b4e,0x7a0bd3ddba15fc0e,7838464494862093,0x98299e652070cc6940cc403fdac9300770d,0x343db843498ce1] 0xe0344817b6bf2b7500b37599294d0ece01c1d599618da51f1f005c65c2f2078fe081cf3c4f4ebf825444306f8b86eac24c66350e84f2916572a4b11aa6cb1d6597e5c23e70d075adb2980c80d92aa31903b7233ddad028e1f61059a9b758700653c1d8124bc0780be24928d8e85d0a88229899ecf551a4f974dab023dc457e54ff45da3c28efe7eff04f9dcf7f7b35c85f77192b3ce7aac7e2a947b6aa44b1c8f776ef2971a4438b7dde34a7120c68c56bca4fcb7ff6f10a0406f4ed57c55d65d1ba8116d69df0c64e0645f78972df0dc7281e86fc8508f367b88bf35e3e6859eeacfed608980a3fa269d66a7fca200e31 0)
(.win [0x3984a5d738d9e8e,0x580db38090d9e8e,0x707bbeac83fd,680216320566585,35657300150985,0x74c22552f600a0cfd,0x758763cc6179,0x2405e257395fe0e,0x223f1761d6c5793e41da966d4ef2e66cbf8f70d,43092601310857,0x483c746c83a0761b93935006a45267e0e665fe,0xd0ba1cc0518eee] 0x5402daa4bdf01a142c35390eff3acc342e7bac27c3201a1ed73592edc4442169258808ce5a2a39c2bde65c08118ac8f11759229ee2a8767d6b9ee936d43c13f07763857937d59d5db64e5d33b6c866d634f48d2be4d58c797604ebd51dd5c07d9da34b5ec53877097e468c6f458a00ea8432761354194d5262cc2e280f7eb7b4adeb2dd3741774b8c0a754a31608a29e620eed63c68e7f200cb7e5f6644c7bc279b5884b0e48666d35690f409c20c73e35bc37cf34c71d40f19019c43ee600c151812f814444d8afb103e14be52096cf082c68bf00baa9ef84a1b0bb5 0)))
(.cut 255209690861
(.win [0xe6a61430753e,428896943969102,33908322046798,21586047732990,0x8ec836117c0e,0xff2b6310853112f4974a76b12100de2b90d839883fd,0x88b8be83acf30d,215174899001,129883015881,930108488129678] 0x3b6b69a67f80792ed3e39f8728f4e5a1201a52c7f6cefaefef63f4c926bd4a74f8e186b0ce66b8cf53f25336ebbd1d662374595e977534f36da496dfa8819142f150158cae70a00f7287a503ec9ad450eb050c7fade166009f1a0217c5f6558cd08bd8a3bf3be2140fc521e1d0b803b031e265f368b42efa47400709b940b62d173c274c794497f3c819dcb390bfbaabc2ac91b679fa56da45ffab987c9e9f824428906a59d0090f34e198e13243185b7adba902a1e90807207505174a1e1610af5091b09480f05cb 0)
(.win [0x1df7a1a04b1430753e,0x1e77e13ea2c2099e8e,0x5016590c20fc99e8e,0x355a6e3c92c2117c0e,0x8bd614760d8732e8dd07eedd5f0b93a5ed32ac2792ca1a9883fd,0x2ca04ac980f0d9ace,0x25ae90c7d2c6539,0x73d56bf06218ac9,0xa9c15a172c2099c8e] 0x19296b2afa1b04be6a6a2f921783082477fcbdc5f304b748dcba2d11fa40ab56ea740670f8dbb02ef800477c51168f132ce16141a856750663a719065f028d280b0f010ca5014d1f7caf19f809fd97b8403fb1a34502919576554aeb8aa7d5d78b470d4aae31df116766dce2379ff843db4c0ac377792fec0994a2600f9eba51bbfb80a13486132be96549c3cf7d8805f37e162452c10b7667ef4c2402163bdc1ecfc451186c04c84df56c8c00bf0ddcb426f8e5422226a31feb81834526272265ff35c7bf340b5ecdb24f6711ff6e233a9fa06468dc1e068e417f7044d3bc7a5f2635690994071a246fc00e15f222883cfec2f63837440c213d29c16e4374819c36d07ea104c3c3443130277470a73f2963743e78db4ef42eb87f259846d43775e714b33a5e38c8cd16b8f810b8a580d0a25b405618882410bb 0))) (by decide +kernel)
def s195 := a s194 390233241435
def s202 := b s194 390233241435
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c195 : Covers s195 := Rapid.close s195 (.cut 390228532059
(.cut 238059633515
(.win [335014704477502,817872699159870,0xc6fe3a91934e,0xa0c989157c0e,413486318589,0x4a4ee40619ace,122874596041,407663917163390,547979369606,793395432135,932436016189,209576557621,279151215301,154157743117] 0x124ded453be4b85859f1eae8dbd5645c3742d7686d94fbe02f23ec2dfd1b80ac53e0c79a972b2307c135669932a2c9fff92da5c83558ecd326076b26c723ea59fb1f35f5b94e657fc8c69d292c1b1297b4ec58eaa5c41a72057ccb5dd5e8f131806336b91e75cf1519f5b41a499c623d912d31c7cc914f2812a9b0d26bb62ad895f83aa0a4ce749398508dfe9850578c1194665f58151242ce1858f585da842400c40382125010811073b 0xcb5491cadd72c2eb6c7148e3b654a6e472b7a48c1c103)
(.win [0x4a375d0b441da8f6a8753e,0xe1d1013279bad73a1934e,0x2e934e62578dcba91934e,0x1232b749feff61a6e90cfe,0x6cf28b5e46b128c83fd,0x1742fd466894498b43c4f30d,0x9ad0668ec01a1cc0619ace,0x2ed01d81fcf80e758ac9,0x2446c9ca8e52377600637e,0x3f7886bd6aafc49c08637e,0xea312c0d4027b26f8637e,0xf4c22c03da940459c86,0x2412f1ae5e55df2c7c3d,0x18d65655ac88d4ec7c35,0x38a1834af85abcc7c0d] 0x1f711256601301d6331b50dc1bce8c816c172412c7fc9b589c70eb5d2ac1c1b8755a13cc35f4590ffd665067bdf85ffd199043548bc579159e0668a259c66d3c4cac24db80d87499e6dc7d00300864858008162920da0af38d79a40977c50d5437b9a63c56a50241f0dd23248d21ef58cc42528d1f5df98aadd332135e70eaddd7d4b5f7156c7b842491faab4af39d436deafba8a84b87122b674da4f2c151e71e733211422bf5aea50dc242556720d2ae04d089995ca646b99a50a8e3452f9e61d2c23540627dfc88a8170e3c33f174fd707db830e1ca50caa7bf1370a0fd1cf1331151de3d37b28364c745b45f1b5170c6a878691eeffbc2fbcc1c77899d2862f5fcbe4f42db2d7136b46c2e7dc0f4ebe52504dbb08f734730437fee6a3a7d89abe758497967cf05244c3d360ce1181c8df3e5ccd826fb9897fa1895926c164708f2f6e267c1ab510f624e8fcc5bce8ddb7e5e1aabaab60e8221ca33ef3ef8f58464fd0f28473d8c2d21da8c5707da1e7e11ea4a2c0e037adbe8b36ea6124d92450e0e002144b7755b1d8dfdbaac194adc22142948638e9edb7f8ecb707609b61889d335732dc49eeba94f30a975397fc847e251c8e4bef063f9ce202579378ac0c100247942cedbd6bb7050b608827afee8ab42a3b276f7645c3505d6f85990aa173692bf11baaec13af64d708dcdc273dc0d32c9ac05cb140ce95bb312268258212d0e431f02e944e35d05b08361947 0xcf8cdd6d5da0b1c5238ed909012012db8c0e472b7a48c68102))
(.cut 392414214875
(.win [331782363313470,315636403434814,377056161534798,544986405108750,0x982f7743c4f30d,806621708131022,506064299321,0xb840f600637e,512076651654,302712399100990,565943968758846,265414345673,0x6a68b901dc8e,440171766651,180672633995] 0xad5a43fe3f3d0b337994ae7637be847484360d20d108f9ef2ea147cef211f40401f9e31be68c41906aa7b65d8aa302ea9fc8ec708722147ee162299b07db014e232855de600e22141590c5428f950c1efa4887dde056f200663c0223055846466535fa422ea665978a879680c24fb12331881602860954001424a70e32558558e85043126cd042836931505d460472804c1106b2 0x48b3b9eaa56e457edc92d6ec9244232572b764ac1c103)
(.win [326937640203582,549851285787470,388134699863294,0x59e9989157c0e,0x29fceaf43c4f30d,0x588dd73919ace,4456521426233,21719481082750,1899542191238,0xff5cb46176,853397539945534,391835117976638,0x572c799387c3e,1795333391305,251345792185,0x3f005a6ec237e,0x4de24a6ec237e,652041028602,103248157830] 0x5f7580c32e872f30fd832d1f798acd8f9549b0b2ba84d3cdf6e3f3e814a00139a22cddd8602318debe3dd5ba286d1ae259e8717d10997350de192f0c28548c9fcee85f04a10dce2125abd292cad99b7a93c424f6e8f0cc78ff47d6b730fd1cf0cc0ab8271abc6061f3ab4707363d43689f3ed0a4f4fcf437bafdaa61f1702d3f322c6c182d428898124481acc222b0040c6500911a7d02a144e2c01b2d0b98646917d90567dc0410839024dd9c2c821938c130837 0x9cd1dcf552b7207634bae923ad30e77724b5bb2495fd32572b764ac20104))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c202 : Covers s202 := Rapid.close s202 (.cut 390501619549
(.cut 373350578909
(.cut 238063900379
(.win [0x93ad4cb8753e,0xff8ad8219e8e,523390354038414,551634058976910,20566066924798,325684418935822,0x1d033f403d883fd,454143796537,0xbf2c8e50637e,204247949686,0x399f53e00a0cfd,343779450060558] 0x19a220d2e99b75730fef371273c269d5c6dd4d875202b22aa3c2d085c8975360e2fd6097397081eaa2379318c1edf72371b87d01400dd56c8c3def5a1d9008966e1d157042e12bed29000d09018d7406c0e8c6ce0057d827c78411125890ea0cc4a1c21aa92886922c30015e38586b23082ce41a944026870a0638212406e206730000efe86b5041811d2c5719a3c5c20e7208031104d5045f64d0452a054343c49e00cc1006ba 0xdd125b2b7248c2b1e9a57248e09dc494b26cedca996b95ab2d89ff2572b764ac18105)
(.win [0x5d060bfd33f54cb8753e,0xea9bd34fa1bb20219e8e,0xd1fe93c8b4b550219e8e,0x1e6a2be747b01883fd,0x13554e41a03d146539,0x7158026cacf48e50637e,0x1e6a2be747b9007f0d] 0x75df89449c0caf49cfb3afc9248c2cc71ed687dd1e77236ae29f54f97e09035f7e9c7e5463b9b348d760d474626fe9534297a7878684689583181207db85948f48b0f3b8ea7fec226f4b62bcf921d120122b9521a99c73405dc3e3a121b38f407df9f7fdc745f890bd50a4969c09ca3551ec66252fac1845d31006dc367b2629bdd5f96ee47cc0b98b92ee3b492718bbcf58c0867ef2e31e13a8f23d18086922411ae7268e41e6191cbc543c69a95530b0eca61cb900fbae24980c4ee1aaf80e42975a4be36d22089912b55ab794d6d973e5fa6cc2827d37de5f68117ef2accd742ae37404cd863993f1664455c0472fc84023a431cd27d9b9a2e69b757d9a7639c31faec9f7fa131f0c1784db07687d9291fc01b4e920ec4610691cb41066bdb305353b86cc6758e75db388d6ae8398d4a775179407142bb698f109fbacf9ccb3558f36218d16ec2f86a6e73a3b9de463ba822d452256c1b2df5031e583be78e021192f338aa808d69c75194cc0b708872637408d69c75194dc176e2cfa07903918535e78cb94cafd754f2bcc46854dd644d3305cda9bbfadcc10f035516f309a2d8cfc056dc3740593710a40a2e15c2 0))
(.cut 254974801645
(.win [429405866660686,0xb1bad8219e8e,9278918036734,0x6638550197c0e,0xcb3550197c0e,82212631956980733,0x1e7cf7403dcf30d,2348224374073,107646388937,0x8aac8e50637e,2699627094910,1374860450950,857754067318,0x1df7f53e00a0cfd] 0x13b7fa57bff5128bf9b87e14fe722243759bb2fc1b74d0db4182a6090544d060e524aabafe86cab9c2ce4afea6c27151ff91d7a565ec4aff6bdb0ddaf8c038b075709c3cee2816b7f0ddfa6d329d37a44926a9ffa17098774644c27994e29444295e58d7ee5579293cb0b3c2d4dd70f5690d37f91696989fc324810ca4ca21895442990fc989326c04c350e9e0c5f3e29fae93f0903464683ec03c348085594fafa282f6cb5738820b23c48efc21c119e47b94208fda0bfa318cc908304c624c00127e08a120744 0x25063763b649241eae5b347329404d5adcdd8ea6080491cb1576c156624a593676be492572b764ac1c106)
(.cut 254937520989
(.win [5149291739641150,0x484c82748753e,0x615f90dbc753e,537685826048846,0x7a3f017259e8e,5577209875710,0x91060171d7c0e,0x743a9171d7c0e,0x1217bb7c43f083fd,2874042321609,438499629097854,507509050205054,4825272392838,0x97432ede00a0cfd] 0x13c6e16650a138494288c3124e89d6098f990e46f4622cc3d91c9da57c6bb855d7f232f81defc7a0306389b118ef8eac8a08a4391bf1e189c2dd631414797814c6a9d496a76535eace76671b26add467eb4e126c618975856eb6d4affc8437206b6b2937cc5b4caba8b9aebe056c3091e38e3787adfa16917ece28e59e184668022b3c3286257034308804f44708013a86072d2e00acda7474f8002b808603707d6901125867af500815d34a1107b9 0x30f6c4bb4543cbc4c4f378a88b67aa48665b0af2ef350d50f2e9079aa669de61e59c1e184)
(.win [633803642795326,86684195197774,0xaab6bca59e8e,302164222516878,31043702295806,898168243715086,75335844930552829,0x9e1f4fc3f4f30d,694816367929,308576357065,0xf8c026a0637e,712722193542,50483454326,0x1e4fe57e00a0cfd] 0x311ea4a13a9d53b77c7f55a9b990c740126c7393ce42c382e66e096d7a943dd05ce26d23849db37b9fe609ecf1a17ef42de64b72abbd8163165f37946db3f3ede940e1b795582212959d1fef67a5f3dabb8f638313e5b4511049808ecb453f73849abda7504c486c66d3750acf3206484a35c9040c16331b978c782f1b2b87865cd4fd1c0a12bd4d622cc3102ab001d970ca100634 0x486625da2a1e5e2614cb15116cf5490ccf9a976688a88789908eb54cd3bcc3cb391de225e25de6225c1a185))))
(.cut 238030280429
(.win [54020764103998,0x77a0f6a8753e,0x6ea43f61934e,0x84db3f61934e,342921078733838,452701684333582,0x68a8b543c4f30d,52463999752910,428689693830,252552962422,0x7ef0bc600a0cfd,293023975238974,67240283368766,204994012472] 0x52e1f4774e49cf02a6bb0cfd85209391cb49fcc48ea6a7f58163aad331796603e9e0353add8071d3394642980ecf8318e4621a867b621e0060a5f6a7b7ca9716f5e860e0c202e3d168e024f1493fd498c44ea80124322195780dba76fe9725729efdd439146e9001bcac017e8bc17f0706e89ca8b76ba7ddea2069d74ba3ea641d58a1d33166a074feec52c8649e7f948100635 0x7b1256f355eac14101)
(.cut 255239575259
(.win [0x32da39dacf54cb8753e,0x7205931a88a1b25934e,0x1513a8b2d68550219e8e,0x2228089e82c50197c0e,0xebaf6e6d1b550197c0e,0x5b923adc32d70197c0e,0x3996ad01cd91379cd74f5e5f4987bbb26cd883fd,0x21a894a3e02d8059ace,0x453c7f6a2f5046539,0x6893bbef5bf53e00a0cfd,0x1241df237c01cf307] 0x1287fad7fc9bc21d77d8cfe6b5a2c2dadfd3e5e57d6c99f9c66a0f41deb2cf1e6fad9b0a352244148952c3e7b1028c3e96d17ddc8835462685d734811eb403e3163c238a4eb460303d06134c6045eb9408909ad07e605d031278a62da7617a863f6a5c3f21f60b4ab5b94f6247334f5ed4c0d916932da1b7b0828efe4541c70724a5f1dc779a8a92aa1bb20bdc8bb45ef585e639e41fc38ef578d48fda035477500300a83cbe24fe209a0834ccbca0ea5a0bc7f8410297a7c4708cac585fb6e580ee1be78c0d2cfce74b1b860f4494823f788a21713f4c80e1691e121de0e6fd1c91880175631675d445ea742fbffa812eb869f1c100ab08a5b4e638221ceddce400df27afc708c08873b773900fc69d9db9e093f52a48e5aa51f07227d269bd9f3709b95cb0a2379e62bd42cf62945c7744ffd96c96e109f032206e071105a923daf060431fed0ee08da689c8a3d2135dba81a79a32b1617edb4432fdbd7e8dcfabe25662abc01c989641ef10331a91bcee084d76ea069d4306a52442386030996d3420046131444acc19a4ce4625b821b7c8fd3b8e0cc2a13c3 0)
(.cut 390501153629
(.cut 238026086253
(.win [0x15421898ade299e8e,0x5357c3afaa217c0e,0x1b8663487362877e36b87f155c93f69bec50bf883fd,0x10df78aa53583f0f30d,0x6aadb2080c6539,0x114a821b568600a0cfd,7487565280865593,0x6e94175dec21fc0e,0x89363766cc6533,0xc43199e8c6d33] 0xb8b809032cdbdd6b482f86cacf2a38a21bf65f8e548396df6b92107ba4eee3029bc11e4ec35b27bc3a403e077e0e077ba7e6f5d68df50dab2ec7257605c617cb8c6bb069a233868b352ed20a1a4ce40bd59ca1a3ac218753c8fc8d3812edb6f041c6e30c5b34c4e2984dac011c4317594ec5648cf4ba48eab7251e2a1762d8ae7151a2507145f72f854dfc9db2465c7c7f60f907098288e1266fdd743d6e404a6f356f94b17ecfb8cfa0b7bfef9c2ab30e616cad82bdf9a5daa2a8ba1c700acd48b9cff7045c8748e0840e2da1c2b8d749f9a2dd6dcf04a53cefe682863901e3ab0db07b46f0569304f2803d2005a7b713c0a9a0f6284651022d34305b66a20ce0f0cb590a18e4078f1f101bf18e09b46e78f159ca7d28f954839a7d3da672c2e7f27ce74b823d7c3046c8b3827bb13bf00154ceade0cc1f0dc2 0)
(.win [0x9a1d4deddc2a1019e8e,0x241cc2f80c3cde019e8e,0x16aa2ab5c744065dcb6bfd124a06ac3d86883fd,0x2e3817c9400c0583f0f30d,0x4ab2f7d8d2c806539,0xe223c6d88ad38600a0cfd,0x6ce3a4c2e1c0c6d39,0x6f92eec25cdec21fc0e,0xc088fc08cbd606576] 0x702e47829de40094d5cc8b4cdd749dc095654058cd3c026c4768d0cb12e1f86684597e558368a4a15c864cd39197f7bb5e8273880ddec5cbeb7266d003aac9ec52ac6adeea35e874e74ce6053ffba5f73c28f6205395b1c6c7fa3177ef21b8bcfa0de0fef847ce297e3cbce22de9c1984ee383a1f2563e5e97cad9808199b5a09a094cce86ca572ad48c2fecf555d73a3d2b17fe121410f70a99dcde8f215d6dde979c631e0fdc4cd0e716bb5fd8e6a441f1bead2249fed013eb29d3dabdfc79317a4b24783241a9311a5551bd6f7a7b8e720377a251bfc0b2dfc4f3fcc9fbfe5826b176a55c49f088ab7587c47515e46ff31a629325ce08c2d1c430055746434c08437e4505a38b3892c6bd36a6dbb742300849233edd7c925484039cbc0566c0b82f0858a245c079e8b55ecac6d2818430fa4c0fbe1423ccddc61e7823ccddc61f08805241cb1e79bcfb70647e9053cc51ce73e4c6eaee42306003a50de0d1e00510a2f3bc861461e78f8deb66da78af90e8608ca377152566849a5d61867e5cf0f0d0e11e002bbed562a686c3e5098db65f3c4dea326ace108270b0097e68251274233e7187e5615cfe0051430918796147f047c93f630e2ab34dfb6e0cc2c1447 0))
(.win [0x3e4264a3afebca59e8e,0x7c0fbc827ac917259e8e,0xd062cbfdb824248d62ad0fdbb90d751883fd,0x21763a1fd847d18ac9,0x843875aaea0206e00a0cfd,0x246157e0f3a8406d39,0xf6949e92eb53f7591ffae0afe69d90da69fe,0xae367e337bd26e7a33260beabb5b90de7c0d,0x11c63520b4426e06fbc7ab780bbec1500f70d,0x1d405a83d3444c7502,0x84ba5bfd2b268407d2e,0x93903041deeb77979fe164afe69d90da69fe] 0x89c0d8d858725a6128135442df8b876d93e6077882146ac732b720989e1a33bd08aabc36c3c8d5d13296485632735f930d42ef3e8e46706e79d3b2b23589b5c4934fcdde037c3678060b0641b7c8334ae8ff6958ee51e9fef488a82c4fffae7cc4d9937a339934d1376df561b89e3ee26b084e45d657db90c3b06367146fc0e97fd50d831c7a0fcb9c6fff95b87d98fb63c60f2536f8dbb6d4daff92942e751997f3be07f813a9ef2a30031d212bed8398dd989b74ae17c63caaf7b38f2bd6f92954084f62dd8d3f78c16e039f737b5af4f4eaf913f4ad7447fbf044ce0fec95fa30ee35bc02459048653f019c3b3b9c27383801652be9212c3e165687be5adf38e22f6390a76d2f16951359f9716e4bd61653ea6cd7ae7be186dfc615ea669323352f13e61d7b02912614c89aa5fb67fbbf99f027a380a1500c0f9a0caef62a37e80a87ac8820ee18b409a02cea7144170a8667f5b6716579caa7c218acba6ab5e505c4c92720bf3d78063205fcb4f45da697b9c806a16321df7530d8ce14a0ef94a2e153b 0))))) (by decide +kernel)
theorem c194 : Covers s194 := fork s194 390233241435 (by decide +kernel) c195 c202
theorem c184 : Covers s184 := fork s184 390266731227 (by decide +kernel) c185 c194
theorem c158 : Covers s158 := fork s158 238026086125 (by decide +kernel) c159 c184
def s222 := a s221 252823131995
def s247 := b s221 252823131995
def s223 := a s222 390228532061
def s234 := b s222 390228532061
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c223 : Covers s223 := Rapid.close s223 (.cut 252789577581
(.cut 237761379181
(.win [0x601630f0d934e,7532030905389902,0x623b50f199e8e,4743916210127870,925312688620542,734492160771,0x415c25fa983de,956923648246750,555927538867,0x2edc85df52e00b03fe,0x672075b4ee00b03fe,0x14a6e6df52e00b03fe,0x70711561ce00b03fe] 0x8ab90703dcc558d9b492c64399fd9ffe3771918bcbbb07ac8135eeb6a1f258c8fc72be154da0c1109e1065b273d33bbc90db610e8daf487669809a622a76a780ed9623d983fa53a7e11a9b7738ce2d918ec070e185c7f9268f35731b21fd4ebabef6dc437dea7e4a9da6f99e044231ad58b4ce09962997278a23a35185b916528fed2ca345c7cb1be4e82e3761b102db39a661de1595977b42fca1334ba8dfc53f8a90c2d289688b01f59d0270f802d019bf78247015b4338cee2a1414b4881a71e7a69bf5dc239f43056a094cefdae9cccd7aa065f8c12d4fc6caebdd619d5b7f9f39d3d2abe285d079481407cb 0x73d1bea5ab41e081)
(.win [0x66a530f0d934e,5233914164384590,0x56d250f199e8e,0xfebf1108c83fe,618711067427838,1409003352835,639307486954462,824157619192798,493801508019,0x6382b5b4ee00b03fe,0x20cac6df52e00b03fe,0x437f5561ce00b03fe] 0x21b5c6e205770d3e2ec066ad0cf8ca5a47cca7dcac446153f5e0104ebda0804c91fceb25fd40b0e3f2f642aff2357cdd4ef24ae43fb05d496f7348cd04b7bb513ad3dda24ff665da80b6ca68c7a31d116d28054a30408bf2020dd1d355f980c63c45c19e87ffff0a10be605e05807d9660172145854158336c6b325c62815f9c123ee808911ae5d9c31e5da810b2e0073cb7e024502c1c2491c0845249b127d24e447860c763a41938f1c7630c0a6d048b38206e108300020b38140ea641410f54286ea04102180cc130740 0x638bbea5ab41e081))
(.cut 235610168155
(.cut 392678004461
(.win [506195512423742,490075748633854,404459224335358,18471062635518,0xea15088349,82329006851,1293779764084,693783854084,325539890041,1335498443955] 0x75ad122c61db8e9ba216a24db7c5d26abcc3b67b8696f598aebf6cc6fd6661f86138710504e0503abc9990cf24eabb94fd0f88748edcb2ca503f235c5faa664d573a0dac604fb18cbd97d677a3266ac6868bd26d2b30b742e494b4a12ada15254013ad931c6e0e7f62077004b4cf86e93026654c551408d7b073ea402f0cd0e570099c889166cc65bb60cc0f05b2 0xf0b646e5963918db6ed762b25fd0eeb6a6e59016103)
(.win [0xc9b6f59183074753e,0x8b927aa3853b4753e,0x3cc5c423726d10cfe,0x3283d1c2368490cfe,0x43dbd4113212083fe,0x1b16296b490640934e,0x2b5f1cbde508374,0x308d9fbd5457c04,0x63546080ec10cb3,0x89a4d8dc4c05d83fe] 0x7e9cb372ba7b7cd015a921a36bdbdbd904064455b4645516129a3c20e539e8f24232170842277f3abc946fb06a588b3f62b61780d91976da33ab13438091b664f43df6b00904ab2e9e6b7c0bcd104602353e58484b3dd30b516953403c4d404a34ed5f43b68838fee5e5483aa935846afb37daabb56303e0a749c4e18203942e1d0deec77453f776415e06b183d6fb1a63f9240f70a13e7f7164dfc09e47cb6f807b235028260f31f3653660d595ea5a2e9a00afb9fe3c3dd4597e796181aa0d5e3aa4df57bda9ac8ee1028d2494e8db50a7c1073a576f1c9dd3aaddf1fc3711a25c117088510a54c330e0fc763930ee6a7f4278f71fa00541d714db97436dbecd45cf67d4801067ba28ff23d2fc6589db15d3be507fbfc3add738587ba496ab87794027e5ab05b27698d77832f151889e1c7579f6c3c08a7a1bf37ad0fdebcd6f12127369f1e4cc230f40 0))
(.cut 235609709421
(.win [0xf769b074753e,4803471011320654,0x478aa891d9e8e,0xe59cd8b1d0cfe,977549594231806,493279146705918,0xe2d4a10c83fe,347912331363326,873346953987,2762193535860,398453734404,0xdb6c5a6ec03fe,486473333764] 0x2a401606d3bcb8c56b151f2efb3595f773f0e256adb9af0fe826b2110036a9cbfa3ed8fbb7d43a4c9b8b04971419b96cddcb1e124f9cccc1903534159c0a80f18fa60ec3c1eef3440001e2db1aadad527207689ac27aec5af820acb3fe36979ade7091e0800b6b8665f13af5cacaa1633ffffe291af904c8cc1e93fc4644e50d1af25b56d826d7541f3260bdd210474baa6e6820cafe287fa3a5e57cda217e997b6da17ec80216144586433aa01d60f44482d02135400920fca6e944ca12073d 0x176e39ebaed95c2785399d525d6338b758eb39cac1c103)
(.win [0x6faa9d3b4753e,5762726187078478,0xbd97a891d9e8e,0x714e58b1d0cfe,0x44fac8b1d0cfe,0xaf6ca12083fe,4950424507679742,2719441548035,0x8c3e405d83de,336607978292190,712961249377294,4303816754172,2231760681996] 0x3debf2097b2772b03860369435a410efbc92b76fc52fb1f6b4391f39a23923657da4c6264d78dccff76c95c543d1a3e4c14c7652ddaa8f95176bd941620b622645d54a075596d883abb5f98e56e227bf48d5be33ce5e68cc1583ec3a3645923aa48224680021dc06174ebc143323684d9a0b617614519d00bbd68807e2412a7c88394e813ffff814c6d14103fd02e3ce0835ac2806c604497f4c00db0cf5874ccfa2c10307c604b52213d00ce8dffa09312ac2612804528d8241090423c525e69c7389424106a18414c13083f 0xe65b9ebaed95c3f4d399d525d65b39758eb39cac1c103)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c234 : Covers s234 := Rapid.close s234 (.cut 390262085339
(.win [0xa7bf5c1934e,54868921654926,45322914530302,6861388022782,31600494019582,91305841421] 0x13c3729e910e5b9fc8f03e246a1d2e3df6bb334186f07add828473c4da6124074230e793ebd6dd2de71cf1e2500b7ce0836da0ee5f7ebea49bcb72a2cb357224888487449963bcc231a4b59085c06ea32ac482cac6dd38a1871b1066389c80d04a8 0)
(.cut 375502788315
(.cut 373052783469
(.win [19962800217742,94225292959374,79838749199614,0x9748b050cfe,0x779c90f883fe,56848651011,0xaf1afc57d0e,0xc7189057d0e,99699717891] 0xd000030268fa2acda31d34d5561cc2fe6daac11ae6bdd5f729cbc5ad3c3a4e1edc9d6e3c6a5dfbbbc2d5d36e2c493d35588337b12d69116ac80f09d5690ab0e0d97051360263861988224e92060a840f4c91b41bc80149629248b1030c6c01a9062e041cb60205d040cc082b082b88a822c40cc0e05ac 0)
(.cut 253062141805
(.win [0x52baee415934e,0xda0550219e8e,777528308206846,0x71628115883fe,133003277059,0x3a72d70107c2e,21845273785,91907259394,472439161801,988237632259,676847722797902,321011426360590,1460475100165,427794172151,957938987783] 0x93c2eab193c139668b02fca44b6ed8a524ceaeade3fff93c5a93db39b3c513d3b47f2f8f6260dc17c9833bb674efa87dabf563a04334179fc8fc04b5d389e59d5838dee73d28962bd943163a805d2b8c338fea967f6cc3fc92895d1bb81f23ae2a3ebcf944f449b119194b57b58c15f4f37043ef449773b55a2b0b9ca4a5cade5ca617b7ca8fbb8c076ed3e3ac8551b76742febca5b9030344f86a86120734 0x257fcdaba4ae38211d8ed7238e52d36375cb64cebbbb23ad58e5901c104)
(.win [0x5632ee415934e,894626296564990,0x6a8a8115883fe,436437687763966,0x87ac50107c2e,0x41f2d70107c2e,198232343513,310547606713,317795695618,425328739273,1183927079683,232005070003,556451199556430,301220217060622,1641669032965,1199530898183] 0x1e962bd67179483b603804404ae693f30d1153a23ee02315164987fd8803cdcf615a94996f558f68abfbb79d55eb21654bcfc2b89962c59c8affed57d860c1e057f3d7e1c2f4e070d4ed6fc641210b720746089292d5908e1fd6012b27b7564f253e363a7c3e7ffe44c86091cd34a9b650b19f4e23f63989a21d01a656c40b8f99ef8ee2ffb7cb285bcd6fed6b5aa4620f00798a129e085dca0c2387347fb1548120736 0x6e06495c924ce210b9b57495c738c2b1dae471ca32546eb96c99d069fe92a8e46e25c723ad58e5901c106)))
(.cut 252793699181
(.win [0x27662aeed12567f39d9e8e,0x4465fcfa4563b58b1d0cfe,0x23b8494a2bcd64e8610cfe,0x22594f8ce0004b10e883fe,0x10a75edaa5a16e8f303,0x52f35cf7491398583d2,0xa0a16ade7969da99303,0x1e2db57035f931bf519b4e,0x3deedf91c47539d7d02,0xbc1ee3adc62c38da00b23fe] 0x2cae7c51b73fc64c14bd95f5a1307d86f37c40aaffbc8d628a06be42a770f2a9b385c4626c49f1f16c0c2207251f1e9cc9ff7c06908cd9480ad060f64f64afa144c9450cbd76d977c312c7e2882175dc2bac76eb1a05b0a67b140a61a18895f3cdd9f19d62ef89ffca303bb333d27b5a46bbf69d533dd4ca849e9921f2ad353b007a9acf4dfd0cb665e768c4d737dbbd9faa5d652f1389d9bb3536fa232c2f48905791b0a378d167fc15da919597e1d4714584d74155bbdfbb41b64dafb285622e9b534cd4e63d26021e998de35dd819355ffb27d071e7e4aa0ca5fc0b9979f05531d703ab5872acad65d2dc27800ae1b922fe06b7f27c54dfaaedb867fbfbc609a2c665b701f2b17802790e409e5f4839fd1754363eda5e78dd1946636d0e91a5a16859199fee6de59f90694edeb3e406088b9429f76dc455510cd4ecb5d6b28e1cb092e243a79f57c5f6f47c49168125a0b23d66c652f4508b4ebe000544b3aa2b273741497854287202674a8a9848071bc527a4f9c4c62e0192d9d758db020f005d7930ed81ba2954ca2640937a2fd375f935e215400a6fbe458c030214c29b88bdbaa8d0e6020be3fa75f3f509a7e6a88c08893c9be7075794665ffdd19e07d2c8efc54bff6e3cc10709b079743bce5540914657c473ce35ce394f9d661827ce064ec6c401219c97bfb55682fbb1d7cff785002deaa8b96bdc2092786b2fbf6e4e0b421abd418328e032d8e3dc3e5a1eb0739afc7901266ab11573bf941110d8fa2f66b40647a8762f4a1f08a34184c 0x825046331a81d95496496412823198d4164b1c925705c102)
(.cut 235610168171
(.win [0x4c8257706a9d0cfe,0x741ba6f0114883fe,0x2e429d16146cb9,0x95909fa31183d2,0x47aa64bf9183c9,0x246b39706a8c6cfe,0xa6ea5c678d9303,0xb2ed8904946cb3,0xbbf6df2954cb3,0x9aff9b61897506,0x8d47cb0e087d02] 0x1a30098c823da0dd1de29c1f85606e7ad27789983367e1a8d9273270ade542f30b064bb6fee786cd226f9b921e5aa26442624611c9c20d5511e68113cf3476a0ac1d80c8f33cf9d9a87214ffeb947a117becd122c473ed26410b320000355f1091df9e85237a414420cefd5e64d7daf8d05fb2394b398a82036c71d6d7922ab6efc929362c29a79b84470f7713f3906033dc27a2226cb8477d0d1e24932a90dd4da51702c461b0facf12ae852558dbf2a00311ac0cef617bba33b559b027b39ead9a7f13f5001df00e558059458b4ac39802c6359d118fd56d213812ed9fc99c829def4248c9a7ff34715244ef6470a9c953459906475c3748ddfe006b7197fb7214d4cc13b6b8a000e428b08a77ca70d59bc211f366437433a86f62684143f0cc32dbc06199a3e359aaf54a200dbe 0)
(.win [0x5a8c3e2685b33bad8219e8e,0x13ec18c94eb7aea86a9d0cfe,0x714f1bf0236dff0114883fe,0x151287e9264fc779cf303,0xfcc3d4f96fdff450107c2e,0x4bc34c937c98e4b1183d2,0x30976bace9840af918349,0x38268588030a6578d9303,0x383ee99e9fadffc946cb3,0x2ef1fee7a723c76e4159b4e,0x215e20addfa9a8e097d02,0x1660b8ea3fc55a9897d06,0x349037b6a4d6fb1897506,0x65757ef16190279cb303] 0xac4c1efbb406a385452373759c7925442e3a35dfdf1bb626eb186f7a6a105845fa46352f10a228ca9834b76a9c53c26c78a2c21181570401b162b6d7bb5e8d5a5bd68b2522a4ad3c6876f61ea3e3c31d0d0c79f4c03364b739f0d547f1243e13db475d1137e79f7bec2e5cfdbd941be413df43e90312e6aba38ae17ca88337535aecd685e7a1b2d872a9caca089b7d8a75a7f4d09a5ff4ab613bce389f023648a99f78f5340451eebe46a4c960d6c3ef578923f7dc616e8f4efadcc4651e727213d04284e302009462efb1c98e8d3373dc3ba42e1692d9d7fe177b01b6bb6b6081b42020bc81cf36552db82c734dde1c21647063a05acafc215efab0ff2f72704f45dbf5f8b8c568128392c0d96810d12bd90b64fdb86a80088a458772f39b7f134b64737bd3540885090106f946d0e398f04bd5643baf49278756f0485a00597f0c290c18c08239c83023488974e1b6e8610612af1cce92e6c0129bbfd2b95627ae0d9b21ced195b5d871ab1372b871723381c88c12372a34d3362df320968b479e7026fe1773ff31e977c2c2b61b24d89dc214acd0b1d8039dbc032e847b79053bf8c48eef0f3091ad300284997b8d3131e1022c0eaa9d7686861c196b315a59981469d398861865a7a0540891defed79817c60c7137a28d774ad871315e25e6d03432c1b5443a0e9eefe10dcfdf49ce1470d3233cd01ece31dd820c6996fc2df2e138122a64bcce0dbbb08b50e811ffeb0da08c3c1bc1 0x21950d25c366387655259259e352e864a3677164b1c9257070102))))) (by decide +kernel)
theorem c222 : Covers s222 := fork s222 390228532061 (by decide +kernel) c223 c234
def s248 := a s247 235614354285
def s271 := b s247 235614354285
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c248 : Covers s248 := Rapid.close s248 (.cut 390266271469
(.cut 373354780381
(.cut 238025627501
(.win [289652386927438,0xd2b9891d9e8e,530194570939646,0x993614640cfe,110222504707,0xad51dc36a600a03fe,0x8c2ca6ec637e,130873057654] 0x7db11934785a07a96c8167c9a0d58c4c9dad0e6ab1e100483749d428bd83205dd7392dd4d91a3f8a35ccae4fb40c763629628efe7eb8d6f6197c0cbe58d7840ce1eaf26f6801b07e11441810329c567cdf5f9c3bc684bde3020fde26d8b035365d9365f671bd0b379ab450b1cf3d61b8d358c03534c5bf827e1524e21418890a449a0dd6020c54181ed4036c986d7438b1dd32414c1784414dca2f546324e05b88825d3460314c2266451150994608a1006bf 0x575f4cfbaf8d3ea9a6ac1a082)
(.win [0x127aa30bab35e8540cfe,0x13a3ac653368540cfe,0x2f68bc1a2430b100cfe,0x3055dab8c866df303,0x1324814e8ff52e19c8e,0x1357159447aa9a43ac0374,0x12c0acb3f6d31be00b9c04] 0x458574aab3401dd6b75dd6b8e0a1f696f9539e3ffc848acd6fa5110200078340c31913d38489d424905c0a59c535d8c80107b3ea4bbc1a1ac27b98623907430a3404f3fc550d631814d7822042ffdc78f356da771dbdaf36ccb73828d8a049cfd2e95ecaf005aeb2e64399efde929f421b6a13bd213b39a2c2d7f19584dd54a385837f095ed324a7df1dd791c971e9f25ea8870c77300cb7aaeb2ed0f84fcafbd754c336f8be8c45191c1eb1515f5cce9d096eeca764607ac39eb9c2fc08bdc6155a70d7e8b5d915ddec942187a63e923318f1c59b4fcddf6ebb8895164bb4029309dad9b9d9fa80d882d80241480d738b379ab3c7b557ab5c29cf80ab7e2daaeb49699831c6778fca5805202beb4ce1b4f4c7807b7a8da1ef88e325d70514d5fa249197b6b4025c9a2b092ac61e7c07321e00fafcc6a0235ad9d8d72482a116595745e5ccb18c0ddd17bd2a5e502d9e7d0387dd379870b0852b2d980fa19f944d8386f02dc01b71d0ad53c6268ebfcdfbdc75e5df2f4fd7827810117bca9788b84aaf47f90b84aaf47f915e38a6acf982135e09177d43145e8936bac7a04689717f496fc1fa7989918ac3bbd81b02ca25c988423dd8f0fbad7b11b0db388593c926039054d0d1ad5e8b88f2590338c4b5900b50ea5d2b639e289882a1350 0x11a140a6750ea9a6ac52081))
(.cut 253062142829
(.cut 254941191021
(.win [0x9c23a1b25934e,0x9ca86a910cfe,0xcf7f80b500cfe,1852029661955,3574455364787,0xd686043bbe00a03fe,0xab36067bbe00a23fe,0x69c36067bbe00a03fe,752741607644814,20525887834622] 0x7ecbfbb0f775e390c9294e05bad9584095b2e6d4a5d4b9b8b909d1fee0b5524dfb6182610349423c7366492a13f780dceb9e2765033dd2b87d0d48baaab8b948d62803b4a461021a3402876dfa6be5a59a8c73ea304a4ac51e380cea09016a824a144e0496fcc584d2783266801b1c8a092ac0e1923e6c5e6247882ef011eed31621c8a2c9860a1ff2301db18d90bd68712e30323939038cf40331a82557f8c373a00c118c0e68086feb40a6c81a0d7001487a94014e8017e2c9834b50d682610c13073e 0x380add92c9258c2ef0e47afb2330240d23d24aec741c2b6b75c72bb4d77d2395d92390c03f2592b724af29296491c8e49422107)
(.win [0x84acb2f8753e,634118016963406,79912817427454,698157311724798,214036509443,837219019955,0x19896067bbe00a03fe,0x6084f001360e,91806102279,9814723062,250049297414] 0x14f5272afc02281f460051d0034c45fb4970c75ccda71642c52e01f449fd144c55a54f5e2d19c1f717b499de76b117f914aebd6f03e5172a91cb63c19d28af68d8eff58bf747cb12c898dcafec8d3d274fa0cac3c6b56b9e857028f4db74af61bef3aeac18da1fcf2452e2b9ce733deb6a0f6b64fd125370a11ec6efc890fa076f1ac5c0fa13824a2fd07f8e7268f213f69730f029f1e482acacb2e1ac5442fe8c86e8881006ba 0x2d4723d7d91984c9dadd71caed1c6757236db9a7fbb6491c8e4941c104))
(.win [0x6d66f3a1934e,0x8bd9e3a91934e,0xa6aef39d9e8e,0x42c43864483fe,528807216055294,202777324733,0x46585e8540cfe,953301128449278,0xea1aedf303,2778483158195,0x41755a0e6600a03fe,0xcd238c36a600a23fe,0x119b8744d9600a03fe,0x9b85cc36a600a03fe,1775448718342] 0x218fbf6c9852429c2d6a98aa1f8a716436f3c6786ad76b6395af280bb4d5467a02ca6b965a78d64a6ddf8948a56b465699c2f1351f90563479e88e8b15be58c488c71c2a6b703e98b21914f5390299327d936cd1d2b51bb4eea050555bd539a16325500df60a2a2db918d53bcee80dda52f06e0e72290660c75ae90b26bd3bf5cddb22d6aac19b5024b76f0fdd297b5d94a36c5e092709c79995b38bd48a6d5b53955a4818a852b7988120738 0x1bc6a472bb24721a04eae46db73441dc92c95b925792e76491c8e49420104)))
(.cut 252789577581
(.win [632930017244478,558699445588814,0x55d76e57d934e,286627898957454,0x46911108883fe,0x7db6e56083fe,533336793056254,0x4594d0fcd6cbe,868414035332350,157703336707,351727807667,0x2141a5b2c600a23fe,792373774812030] 0x846636fa0bdbbe26b5b7599f5d8a2b91f8f6cf753f130581f95cb2d9a7f45c524a8bde117f0ffadb9e887e36d8f1dd92a11181113beeb20ed7ad6b5eb8c043e65da81923c8d7611350c7b24ef3fbec743db97404bad9eb73cc4f2e6dade2c6f01ab5c33944e1664707ac914fb5c5e17466f929ea1d902200eab0d0a76565f55884d0d3e4efc02e6ab380516a60b407913ea943747dd76915aef653c093df705dce5c132e861f58039dd024c2f04811073d 0x8269ea9a6ac20081)
(.cut 390232718189
(.cut 252827261661
(.win [0x390ad4cb8753e,962264051512638,386679733326670,737970527507278,287545109880462,488752617201294,44822719677,0x92ef80b500cfe,2750675452788,445789076484,66540817587,175381787395,0x8ecf67403c80374,349327954691,0x4dc1038510cfe,0xa5f9c96110cfe] 0x119163a896a7ec3d6e31ee2b1b287259c57e78d7c830ee247809bb0ab88aa9cb6895e60a563924b3c313579e56c059d4831c374aa533397e3442b3ada9b3ecf5c7a463654055494cdfea011b9c042f4d2dc561ed80955ce4381c373551ebafe5e00a2dd1ff905045c5a69bd3a5f2818f261083fdb2a74b77b8a08bb26882da0ba28130f5a137dac4533a30e4720c6698087aec004b49881207b2 0x1e62dde21e1e21ea00505e65a5a5a21e247245e625e59a9e69831b1e4d9ddeae229c37da61e6a1d9e229c73c261a61aa1e5de4e5565e622221e22265cca65d9e22626220b475e61e26225e2200dba62221e21e22242018a)
(.cut 392414214875
(.cut 235882339165
(.win [0xadf2aac0753e,95265239364926,54036741854030,0x6c8bed790cfe,143054892221,295122797428,104964652036,7624157661950,27685309619,153644274435,0x7ae8dc995600a03fe,84989287193742,0x6af1e183ec2374,0x5bafa183ec0374,0xf2d31c590cfe,421552024784126,0x9cdc628083fe] 0x2d31d5a577a39654d8bf61a2ea5c7f3c9a880272e5a3b2d64ee669c5bcbf6fe00ce0d3f7442aee2f9690f6282ef6481dcd394a28062e23c6925e9acfecad65d40550ca396337cbf328656007a235f2b2d94092c3a5eb7ee8db619f52e65060207e3898419836484060093ce449ecbbe19f00201200159c143d4a2ebdc18de5d3d6002bce112914a0f0633 0x55f321d66ad29da4d4a261aaa9a1a1d9b8e221e5e65e21a4799e4d9ddeae229d17e61a61aa1e5de75a665d9e22626223bf1e61e26225e2232265e221e61e222018188)
(.win [392473660126526,0x6ac84aac0753e,0xc5e71c5d6cbe,1206048812221,6284012256398,2329360237428,772121132036,576358345181950,756575474435,0x2c12f5c995600a03fe,0xee4425c11600a03fe,0x4398193600bdc04,0x909163ab10cfe,543555533702142,880256196611326] 0x3dc0b9d6ed862400ef38ac8e554ef29fde0f45ed85d632261cb9e527beabfdfeb95e9d00e557ce1bced3f68bb329d7dd3ca776d8dff19b7a6e62aaf905e27272b74bb3ae7c118452b027c972078eae6a5cd8c11e9c3e2be658069b155cd3046f15f8354ce59e2814288903895a12452be0ff1c613cf4828d8a15f4b0435bc10e54e443445405eab041828d14b4011c6f213b84130598083b414c3c801e31292c06c1962503738e08d5624a1307b8 0x168071c526ce563f2495db2391d213a48d3d6b7269dd2475dae45437bb1dd1a726707758ac5a3add8146d69c965927b32ec72c95c901c108))
(.win [0xa11e704c08753e,0x626d10dbc753e,0xc7c75fbb9934e,7772207566921358,0xcabb72b450cfe,0x62938759350cfe,0x3dad331abd0cfe,0x318a50c7ec83fe,0xb4e64391b883fe,0x9a8d8006cbd,4627136220237054,0x3f64aab9800cfe,21121744075780,0x3d88b601b98afe,21407674503939,0xaf807aa6a0e00a03fe,0x153e3a2334fe00a03fe,5169472325034878,0x4d6eb3a894237e,7857603468426] 0x729214d744c05083e08d427b2d5e002bdece778e2f71b968595f7802bfe52029fd330fb10a13caa767cd19f961a453b5c66cfdd802cddf87b82d86928a091034155c1a4ffb3ba644ff58e10869ebc1f19e3b5575e2f63108292dd6346e48eb86b1696e12c01974113b16dc0ead52aed8c6a8549005b45af5017688dc70b098de0a70b6eb8f17e898844242a97905c877f853346434ca0cb5ba95844d94aba3bc2892ab02544907f00419be2023a780c3b9ce01118ea090a0a540e7676074e4ab62ab57837955e28a1609b8 0x36f30ec8ecb648c8e2c962db28a356545c91d76b91544ab6c77469c99c7a1162b168eb7424105)))
(.cut 255239050989
(.win [916088338806078,0xc7fee425934e,139143189325,4232841823092,1703274970116,224706753287,462675344389,444707088135470,0x540f54c04751e,0x4f05c126c05488379,0x56c157004752e,0xbaae093005646cb9,0x355266018800f8349,0x7689038510cfe,5637868648205566,309465297667] 0x331bd4ff5f524dfb01ab6ddb2d797aae9beba0af28eec955a35c5253cd4f99d8dd5982de1a78a28d441b23397b5bbc2a98dc8e84c10191a5fca7ba401fc0388b938d3bc9c9692c036fd48362f03e6229c90289b5aa5feee9d6553d0a6a27580853699953bd6d9af910c8a6de2eb8409aae9aada06c4b2c8195d6a972fc5a0953509811a9131551f956e00e2537a852ff181538836830c714f92c2505fe0149718d7038480d142e40d30a02d6ef45712151a8e0c812073c 0x150765e225e1de2264c36443c4354bcc3488cc6579768b7a78c128170f30f2ef0f102032259d6266e1e1dfe34bcc44443c444d49f99767889898888612f30f13112f1101ce65e221e61e22201e189)
(.win [0x6e742b7c96010cfe,0x9ae888d94934d,0x3b2a13fc96097c8e,0x2fa6d8f9088374,0x5e3168b197c04,6275731588221687,0xc0bc1c1997c05,0x690e64180f337,0xab68158383240f333,0x9fc7b1e90be00a7435] 0x9726b111c16e4af960e13c5358a2cf54f0008a0c91ec37dff542d0a46c8801f9c6634d5092e0876a09325b5a943a339104a43ee3e61c5b37b2190241376aaf0a9d8b9b19f69864b36f4877b5b392277bdbc0293edd887488a4095d6f3421633bec062ad55435a93ec552ecc89f1005286a2bba3b022db0c4491a89bd805f2d81abb0580970d3f93ede5040eaff96a49415849498185dca4c0c2c161097c649a29585b12d3837aec61e25d6d31231d159db3348a1ce01c41bef06dda4a30effe1139a038837c52ef058e886c40f07f63000e7d247ed6fc008217046245f958070a11a5cffb3135f569c09c8538658d10888b020754d5801718c5fc3987eff76042bcbfb702262db58c610e12d327ef56e50c1d0cbe 0x1fc3270da9e6a832081))))) (by decide +kernel)
def s272 := a s271 390266272475
def s317 := b s271 390266272475
def s273 := a s272 390232725213
def s286 := b s272 390232725213
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c273 : Covers s273 := Rapid.close s273 (.cut 255210215147
(.cut 390266731227
(.win [0x4fa2c8ef8753e,0x9cf48ef8753e,297646870863502,1691371213645,639138819261,784142961917,6142358285,579695360711310,0xfb6d0c6579,1360250112713,0xbd38a66019c8e,0x58a0496019c8e,76485446108158,0xb6322d825934e,0x182056a2a6500337be6c9b0163c46022c76166f33e,322657521792830] 0x1577c9b11a1ed334de5d3c3e99426d79d306e13d28e1978d4a1c59051c1caf30d080b5961d9587af5d2936b381e6d9177cddd60d351f33f01e553a2a5c691edfabdbb72202f6b39b34fcc8ddf52cdeed9f3cf4ca010cbd46bbb35038193dff5d8b0468756d8c849da5a0f90dcf2ca898e6e5185b162c1def8565a9c62600b40659bdf39c35409a372f0f7e00d011a429ce848113a4f1199f8dc82242e472f197e671a06a84cb9842d360403c00325004812073b 0x43c6ac733764ac265b7eced8593b1abb64cdd92309f23324b249685936591daa4741c105)
(.cut 255239050973
(.win [0x3945e02b38279b9240934d,0x1b5e3804e81f9c70906cbd,0x169f3fb2dba5a3d9ebc919a8e,0xc649d5f6bfb9961d2898637e,0x7138c5870d116223b59c86,0xae621ef3604f0b2806176,0x2c28accde8b313d4006576,0x61c29adbfef9faa6086539,0xab99663995c96f8767445218419b70e0db9245,0x45abf7dfb52ea97408c0f31e,0x2dcc2f3b79d1fc8dc10ce1,0x1247ae6854513f9a28f301,0xcbbc3d2ad4365529d9886,0x29ad3c0576cd49bb28b0a3fe,0x529be5c379eb12a408e9b34e] 0x26c0995ff22aaaa8af7f34ea5c3894853e27d193879bbbd812fca3e8053a64527a9c410021b1abf7a455c80000471988d2d068046a27728c1f0a1ac232a5bc7e9876d59bff3e4a74dc166a952461d5d21b59803060e953bd7a4a4174540f794079f1c88575e922d504e5f0fbabc4778752670a3357af39cc2f573e54263682c8afb2c790b4c4981b21267f978d891139147c0941119765457407e36fc817e637c75adb931eb09049c5ad3cd41d763e7e49802e6ce7a3c18be694b8d19dbb073530bd89042703e4cafceaabd6b4fbc6c8ab8330c887c10d94188f9e7412b81a73ddd90800dee3dcef91695d6e174ad0bf351ab5de442fd4a5068999de8f8e2326577c2b908681575f5b2e9ba2e33fd87394847f21be58bc986507aa0dca7ba0fe3766a57afa00fc4a5c2e45fa80f2dd9987a3416355ce10f8f2061fb87a677bb23bd926c0febcf65bf8b7658e04190e52dbf42e7c1a77abadd90d227804b8e1c82a8c30aa6885f3e7e2447eb85c5527434a0484fab9318d4704ae85d2056eee10fdd868c13ca56f194e4234f71294e93a52aa137facded1e14aacd9a22838b251910236f5adad23485871572c6aa3ceb73e0fc9208a8d43dee3ef3494b4d454b13711cb059ad5b70dd7c23fb6a045ff21b64e78b00e6c245a42d870a7e899f9f3e02da7182c2614a2e65225ec53ce45d97f1bc228681908ce1410359553b50fc74a43e40193f3193f28aceb6f22ac47fe605835d3b05d5eb582e3cd0b544224bc581322f9a6138066427c6807b6201ff076231b0f0331829e12068665bfddeef5c1bb515afa98e7e265f6bfec37b177fc9a49e8e5a08322ea8aed91f1e4ac7ed23e65e8bc54b3667f468f2603fb88401e48 0xd00c6019aaaab8652c4e4addd8e2c37980e703076c99bb2469d36da150dd47d16591daa47478103)
(.win [0x173aacc6a83ca9934e,0x5d6a502da97119e8e,0xbaa425179c0934d,0x4a28bf2a0206cbd,0x188f37e9277eb19a8e,0x388992666ad88637e,0x16d7a660255d9c86,0x75a420702f06176,0x126ef2a88d086576,0x98015f685f06539,0x58bf6ae6c84a888cd3e603580959311f9245,0x45e38524e9d9210cee] 0x15c4905b36fd1dcd5f66d76d8cea15c3fbe6c217202404ee54cdb536eedf94cd8b2a3bc9f8bfc83dd476516c3967a1743e669734b7730b775ea114bbfd90659b6933bbf9cedc22581a978fb515ba359593cde1c00b30ee5d4549c579920887d86cd70d045b356456389995e6dc818ff64c51d220b0aaf33e9f47185a037e35b4de203ec467b1c1a43c88a9833d54d6fe960c9db723ea9b7caf9d2daeea3aafaca5cc9ecc25036860f2edd42d82eb51bfcf72ef019fa9089e5aaeb7edc67737151852ce27201f00aa18365c50b9677341ee5047c282b7f19c16b8cd10bb704ee88fa21ce1f5932f312425982562feda2f53b1e5bae60e4709aeecd4913da4419486af27b17b530ddb7e0368e9715913da7d5cebf4f414ffa47b15a92e8984b0dd9a859be81a1d2242ea4cceb4688a63e6c9766c4f6672ce6bc67d27cd25bc611490fedd0901f517747b77719592a98fcb9150df1cb642e02608c41fed113d72ca9a7980a1907f64fa6461322ac460d84320a3079817e328db118c18926640925bbb5fee1c7107079f482510ca 0)))
(.cut 390266206939
(.cut 392682714843
(.win [0x19af3d3a460a97059e8e,0x2c47036d8b1d9410cfe,0xa68efb18cc370934d,0x940bcc16a83940cfd,0xb7bbbe933fbd0f30d,0xe15436f739a858ac9,0xa813b5d0690d46779,0xba249765efbc2b3506774,0xb16cc8dbfeb942df0eabe39090db9245,0x1b59caf946afcb359ece,0x17108208d2088601fe0e] 0x1c7d3e9fa558940c2278172a03e3a8ad389abe7ce5a86ae590caf508ad5f9bc3c9590e912a892c98c6b8a35740e6144e84ddb90fb517fdedf317094c6da8a7ccd67e7eae5405aeccb10149b4bbf3144ef36e1ee49b2a73c3cbc490979c2fb122dc662ac151f2d25d0eb67633f53baa1c92386d80659f35c5eda9b1cec2c8c3f9ef71021b340755d213987786f6d25a1af0b4f75b1c38f35fbdf8f2f2e4bd79d24683dbf37edbbda3217073264e7a0cbd582fb57edfda344121e6b82be1ff85451e03cb1b36136263e390a63743399213219338f73fb0d1732ca8128612fcda2038c8650a993c41f64995fabc338b4e11ab3d3489b16c968e01dbe3684637900c5b87fc6e6be9d8cd6cf0233bfdf44588a787a81ad29162191b832608fbe92fcc2389756d19db7cbe22e042d97c1ad67bce964496968c0771a86d8d153389cf89918caecf11421daaf2ccb9ad803d89e55cdb2a5ada3fd4f97ed40b50a3a346de3605bd6dbe56cb93dfc03f5439a1eb3e69306c44637a191c38679a0748f13a60f29258e49141cca9071423bff38514c22cdd067cb3219b9e468ccc00f813d30330c2441da0f4d08082d14c3 0)
(.win [0x11ee96f1a748753e,0x9d046da97059e8e,0x81eb631d9410cfe,603852737613053,0x9e8620518f30d,930113588062068,0x10947627cb359ece,0x41dcba4319e04,0x4f9c4eefc04f5] 0x70f8e2e7d22ec5c74335c4da55b4272617d3e308d834b857593f2ec4739c5f1a91d69b4b2206edd56f9d4eb67af1d68f44ae606decde9b04f41395623f9ba9cd986c31adb5b30c37822efaae19ba661e337f65930dd43b80d2305751d4ef888359bd23d1a9fcac5137bd589f620574fe5e9ed9950b72c1194425643e5fd77516af96316b7f7907a5df3b7916c83bcdc38092d22e46823603c016be07c12693aec3023603c616b060cc11a1579cb046c07b24de9688c2399b0f36f809e3004c8efb00324b3e60d038647c8aad1639ab3e2d668407c307843e2d66921a164c8261e72591641f922a84c1b0c37 0))
(.cut 373053307755
(.win [9237344916302,49641210093198,0xbb8917119e8e,29413432467086,41143936517118,51768224957,17624730877,61708723574,0x60ff59210cee,74398626589] 0x32e5aa143f2399f60e270ca7b02d13db513765afbf5d79182b75d2ecea08b1479378c2eab16dbaa75ceffe65e365f27e0a53d861eb4ccab5b0aea0045dda32d0125a9bc7f8965bb1ace1c2b50710ad158061008927a1c8a705ac9421d862c440a801190008b022302db8a5e701703196b300a6062e0ecb20e2cb8acf10384329600d47ac7e8044f11ca0d0538 0)
(.win [2774687847245,2566931614973,369534792997518,537629395657,4797372589430,0x596173ccb5fd0419b70e0db9245,389179575521,2630926529281,5132385374019214,0xfecfd9319e8e,645461252801534] 0x1c21a9d2223dd8d8d77b0a980ca84c4c4b403973f9f9de2891fdeba6602fc9b81ee1ee0c20e38d9d4230dcb2595d1f0fd22fc86476b5a5a0cab999e95c993a9e26b09a867fc52804fe563dd9d30424a20b47e50584e0a969c6d8bd67e2b1d621e69b094222caea6d9eb110b6e8a605e2ab1ff85af95debe5154deacc4c9db101beacb3454da752cd65a048491b07d80198eb2a52725feb8cdaf40e53c156d6cf4ce524e91af98dd55a1737fe82910a692a417f0d6a820a1307bb 0xf0aed76d2e194183112766adcd4572aab92b965b2fee72c9a395a6c82db5bb668db7022f4e4cd9f6c7036f76e96471b6cc2bee492b7659022108)))) (by decide +kernel)
def s287 := a s286 390266795739
def s288 := b s286 390266795739
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c287 : Covers s287 := Rapid.close s287 (.win [7340541282980686,640289219911310,0xbe9d189019e8e,486617653740542,688455896040446,2447276272829,2886263901437,3087709303565,719219017226894,0xded2f3d699a8e,749275735417,0x97b16f3819e0e,645006695664894] 0x3d1abf76f5adbbcc02be0d1ca5387032225430929a98a1fc226990e0eef0d765ae6ab19ebd3e8f63f282b5c3b1e83a4eac6c64abb23ed6d7d37007b304a11f82da42b849d5aec33d663ba7a9934b29276997524d4d2dd4e646a30379127adf5e673da693462ec2c861bd82d7bd24738d0be97bf5b34ebd6604f13ae9d6ef4568444f600632760f66069d4c2fba523755d44bad629280e921771c74a1dfa8a3d19bfcd34fa125edd221f74d4bbe18107080dedf980ea06243ce76597e08cce28c813083d 0x29e6f3a21a19e61447fa6a216a61a6268e105e65e261ea21de73225e221e61e222145e1da69e1a1ede67133662aa62221dd9bf12262221e21e222420187) (by decide +kernel)
def s289 := a s288 390530520795
def s302 := b s288 390530520795
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c289 : Covers s289 := Rapid.close s289 (.cut 390233242459
(.win [753337922778430,88343569342094,381291514105086,79563887437,68132826301,492402642173,406625252109,677357914825,751616237060,812327507440398,44909193442062,462191086845,24386852720334,347618968440526] 0xa7a723a9ecea06e66f9d3aae4d6e45eba6554b30d777cfe32d9b4daac9b892822332da1fcfd7f8826275ab59a6cef9192778cd29b16eabd12531e519e4ea74591cf08be19eebc02b0466cc8ba82859b499837fbdbbf3d1a63488a12059c74f221b5d1af8d318242b5f7ea981e4ef99ca3070d03681880a86eee541d4c6e9a07189582420181429db11adc8c6eaf4b7f8013a5148110635 0xa6e89997a76a98760062f12f14ef4f30e4116621db2d5a6664065bcccbd3bd44c3433d97888798788880afaed34f0d0f6f3270ea62aa62221dd981e187)
(.cut 390262085339
(.cut 252794296173
(.win [41091414652222,72669499821310,200727596285,270168858116,226478286196,49856530379070,120164290249,16419152249,103694229817,156851278605,9652956405,234579661317] 0x42b8143b33c2cadbb412fe14b2ff79563332218be0138fc6f5bf05317591d8c499ba4432cfa514603ac81a4320a29f9f0d4b0841219bfd5b3367aa2c73a3455a8122ffc126b2c7e2a41051a316cd19a00896a0429a2e26929407dc88688c43c0e4068348481b70c14c0d0429 0xec98a975b8995563a5111112ef2f310e39e25e29de9e61c17cc43b65ab4ccc8f479997a77a8986503315531110eecdf2262221e21e222416187)
(.win [0x2a23c3352199e8e,0x16f4889f3bed0cfe,420827055262973,8540706398335757,0x555639e70c0461fe,9459917648928260,0xcff229f86574,0x5e543ae4a0c8713e,7178438025252553] 0x14dcfa03ccdf303940d2615edea727d2e53af2c166cd2cbc5557367031d82f1f6a21022c32224e36ad73d9b31985dca48d0c4fa52b13a4ca297297a2df95f75d962580a9adb9ef1820107568394980cb5d647ce343d71b6acda2d0dd5b23e2a0c65b3669e9577de6ddbaeeeef3a4f5a33eb67a843d5fe7eac3d68ca1826093740e86bb73d815ce33562909cf7c864a80b1144d4fe3292c9ee39573968bb6537aa11e3825f8f79c416268a5809988594c18bac01e51291ce5e0d1c9b5860dd2e04f80573e69800879c8c10a5b5c1cc9374a4fc1b3106e2c5bf2441e90c1c0cb2 0))
(.cut 238059181789
(.cut 238026151789
(.win [0xd5cb4b0c1f00cfd,0x53a9ec97ffc6579,0x120c49e85b759e04,0xb753bd2f73c6574,0x83734e5216d8ec9,0x12b53975dc89930a,0x33dbe49eb504cfa,0xbb1c9ee23ccf301,0x4d2b72d00fc6539] 0x8f768a532b04d3c4eaf3435e92e2264962c96f9dc4fa6f2dcfd8257833c7b9394a10c2cdb77eb854d07fae0d30872f5b67cb813b1058126dac3448e48297f170ddec338e5afa8960e27b4503e1c9810a9d379eb63fd736004cadfe0a4ad2a8c9be8f7c370b55900c3b04fa23a51fafc35fdf0e1324ab57144f740d77e958c0e5ba610126a5d63dd73d5cab975811c18d63c7a0eaa09d6b32df8576b41209a4a9b5ff019a333534e59f4e658a18b1004b2d5537045a1cfa03b2525da395c4cf83cd8a36eee6b43b969c290e3670a3774ad37383b8956e88628c922664127a884c52112aff607d0419d46d308a5ef54d7bc3194c9729943b06abfeebf7bfa603cc3ed8966421bed87cf88f4f1c0c7f41878443d7c6dbcc2e01ebd9e6830dfbfcf142daae17c03e3206ff4ef0ad5fe705f943e57865bc13bee6dcbe8047f652d7f9d46461557540e967d87dc06725ed7e10feed63d1c38f29b49a600891e0e74e0083dc2ca9e2cc2410c3 0x59040dcc1556bbd60400b900da9e6a846082)
(.win [0x1f55b7ef1f00cfd,0x1e23b23d7acf30d,0x242b029e40c4461fe,0x2a4869c7c959e04,0xbd843def206574,82037615524417225,81761798424687361,0x1c6a8bd86606539] 0x297462a6bf9e857b5d34f727cb14043f1d9b730195e69039ef829fbd527fa11b660dcff422209aef26b998da1c6b5ca990da1a81ac0ed85f60caf0a89abb0350ca40002a2ab178a81751453a08cc330fe8784b5cd6574c8070c16bd91bb2f89daf86017355610c448ecc1b3daf0896800dc1d1457c4b7ad22033733f7e2f7174cf1b6bbb0ae34cb76af73e5e089d9cad6eb056ded47d0dff2f66cee36f70c8fd2cb7e62885a0ecdf9cdf888fa68b1c30a57903b578af31ad2ce53eb68bca2c5c1026faa8c6c7f15554886cd2b001dbf7acbb5f39c1f6fec324748ec04a84b0fccbc1c36a8dc6f722625823b59c9c4adf7226258a17c89896b6de6580da4b75228d4eb61268fea79a802b2b59830623acdd4935a7deb045d1b103e3096cf32ce049990557884132886639afa29ed821fa7be47d88eb5e3f1a14c210f3f 0))
(.cut 390266279643
(.win [0x306b6e648ef7c753e,0x77e6192966a35934e,0xbe71d0126c1d9e8e,0x173d98ed171ed0cfe,0x4023643fef00cfd,0x2c7c337f1f59e04,0x1e8aeff7a3c6574,0xde20bf7dfc6139,0xb4cc65e589930a,0x33030f0ead8ec2,0x64b14944fc6539,0xe8d6f10dad8cc2,0x9e15fb586a019b0e,83354955764047365] 0x2953fdc372e1892f63367bab18a3c998b64197770e220cfa17cafa2c2f17ad9ba7bc3a7cfc58fe95e0d5b09a5830e84dcacc40d0e84bc5267760fe01fe9036d0e33d86fdefb71d5ed84c374ee7ac46d71ba73366c50d06eacf73d8250a712e4a18132b4eeab8ef15a8a1e0f8d307c9b7e687f2f325f83307c9b7e3102ca22c38d284e975e71d56102bf47c0d813e2821a1f8ed916abc569e10244f5f3bc3683f6abe68422d6edf870eee377ef0d98a103840c8e2904e2d222cf7390103dbbfe01545d81782177ff98ced47bc2e643d513407685e044fa95d8f8118813855e0d4341ac9e83d931537e2dcaa726ba4730cb9ce019e165f38435defd5be5c2df5fa98c2102fd5e6144b1fd14f83307a6f3d60cc220f36 0x824f4570b6d724b236c60ce10166d6491b4840102)
(.win [0xa88be1f00cfd,0x9047c9759e04,60339181949706,38888318202642,22938005638850,0x8039f57c6539,0x1a197440c3064fe,34132046486282] 0x12d5a36b075bb73cd71551c1d9bf8c35d4ec96c2918e54dc80505b42841d7875702d318a2e0bc1d5f6fa6d76555ccd20fc01360a5a3e0786513df89fe65b0cc3646794dd0bd4296ab75341e67904f0e96fd7c49b2529a8cbf7d53ef61c88288cee3ef8aaef90621a9ee057e0cab3d6646c7c40c2217cc3d9f43461be041a0a407841c38b07e1f63871cd33054d637e207585af00e6fb2910be16b853b676c4de0a6803136469433adae6c023c7990be16d13b3686c48135621a99fe11a922e18e19fec06269be0423911254c180a35 0x17e5f8ff6ae942a081))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c302 : Covers s302 := Rapid.close s302 (.cut 373053307755
(.cut 390233242461
(.win [0xa3fa003f78c5880cfd,0xc0cb9830a5703d9e04,0x36b6332aa5a3e46574,0x860822a5803a89b30b,0x976cd37d7dbd780cfb,0x19a7d73fb8064f31d,0x123256ea979fe1b309e906ec4afe15e0df0cc2,0x8585c8e5e24eb99303,0x1170f047f3a6d912f7c544d4b408bd6bcf312,0xe90d0053a2c1746539] 0x1f31bc2d16b1cd307c17fe5ceb7c52f6ad3c360191d6dc1d5173f4d4030cf9ee81ec5a3d7fc5d37e0f27ad17923a26d1771d29b8eb3a3abcbf61a2a30d7f211d14d51b9a37a199be1f581db9606d36411db6fd2026dac3e3a1518448c96af7dadf50d66df762b853ed4d6abc0b92a8b54bee600eb6f4fd5046ab0b2c8f819207bcf61871a1c0e9d556ee6f2d7e1e6b22d2d4b86b11124516bd1dd8f89730c46dd25a3dfdd7ce616e9c22bc70b32db08c0f6e717b2a4ba14f207d14260efa8853b4d12a37affead90f1bb044f317a7102d8dbb61bc950b2bfb2b4f7380ab074681360f5e04fc16648a7052b2b0f43b91af50f3b6dd411e945b3fd866006fc19c486824001e8eb809b52e365a1db45235161698fd641a59203592eaf2f54a7e0155e7e38df098a8aa7afb1379c2e8061caf14fa9c365cc12addf250c7cd8b89c5c6d1c33d2a4c62bc8d37678a66246c5a172444ec79629e5ebe709c3a221eaa4517cfd38218600a54466d9739b99a3739465a5aea30617a2b039822772aed8cef1175c520d68a2d3eb4c77a26da68b8a1965b4bddddc472c1064c432d223f9e61418dce61c27cae70648e687d2a12025f4939906dca6aa8b26dba1a30b1abcebaab38c83015c3 0x2c6af3aeaad0e49729a48b378c2d65b0166d6491b4820d6d6141e15bb1dae4745a103)
(.win [0x40fd4d6f8480753e,6087082011790589,8484801872764420,0xa49251a046574,7272197051124987,0x5218bb4d10cc2,0xbac1911f99303,0x7fccec3a4f312,0x66fbfbb146539] 0x1ce395f6daec1d0994af4bcbf66c86ab07ef8e401d165d86fbab945558d3ec6543919c34f24b12d66238cfad46f394cd4cc57d878e5e91633bb5b066ce476d05c8c4224795b0bdd3803c7b53c80d06d4450380699bc3ca7003ed409bdfa6f47f02448341d4b7321a8050a6f92b8a6a84f404e2b3b107db5c9b20b32785f7e7cc15320b9f8677617e55d776470e21f25db0a3cbd54b02d657b79853b01ef8315816fd9b6778c4d3048692f61147b4b1029be5a3b644fa978006e635ce03731ae181b98d7706991b382147f705851913f7d9b5cd162de16806a3c19091940c2ac44dee68503bf360c951b516ccc1c0cb6 0))
(.cut 390228523869
(.cut 252794289005
(.win [0x31b193e2680ee9d271934e,0x9e46e252491d3fdf799e8e,0xdc37bd58e1178f8c1883fe,0x1c97d775f6f8e2fa40083fe,0x10f542a97036668240cfd,0x6863c2edf5ef8540f30d,0x8f79495c069129a86579,0xe14d496e107d6f158ac9,0x1535a3593ac7ba9619e04,0x16d11ff5c0f4a2f840cfb,0x9d43456090ede570f301,0x9d34bb93a78cb85c7d21,0xc25613bbad4454fd82c1,0x3846631d6deddf258ac1,0x3f74fad63f0144d05b19b4e] 0x3231b89b8e3df94219f4448abd6737310e7292dd4faa8f344511c0faa879ca86f952bb1f239790b297235dff7f49bb8061a1596ae3cb70fde104a21a86f5617a34e91b42557960e7d53aa77c96eb7cbfd33611ab8cdc46223d8804dc5ff5b25200fc7c1a05365b97060e2743afe79e3896a43538f803646fca947da2a7343065ab13e7a60aaa58d7a3697ea72a43696ee50e08d2b33f528f9f6fa1c89e6f0e9b4adf4cd59d77070205603221f2e05a530711dc06b61ef3f1161a8183cdcfecf03667e24de0ccc19d49b74c084295a1ca58cef7cf5202c2c03d40c3f423d3a75162fd6daa42e76adc4025b82978170be7f90799b338119ef044eecd5a4c88a8da0867143bb918df871dc965596192613700d68e21bcb9a4c29f7bba59adef60b8b9c67277bb4c4cec598b2d3c273499542c082aefe387f5b76588fdf48aa6a7969a45aa0206bac4587f2355be7b142def14c7dbe4f2378f74b892577693e27ab4b093adca100cdca739a1bdd65886b17df69a624a5975437b01ab2786b9b30e7fb6ab6286381b0897d37a31a1af34745ee6b0388be7b825dd45fd4da70819f32547c3b19bf6776a07e0e70820c62233e733571b0c749140aa308b3a7719dc5c1d90d7b4ce928939a65e271546b16d8278353e1407e45b55dedbe3c830e1a02de9c3ba04230b9070efb6b8196aa0889aed42a08391b3f 0x566ee097e3b3d0da9e6a86e081)
(.win [0x567bf172300cfd,0x8172ad8c60f30d,0x5b8733a4906579,700004933929673,96126351162580484,0x6bf8f362780cfb,9306224768119553,0x47bad7bf047d21,0xcab0e9035d8ac1,0x2b1b46cf957c05] 0xe24e781186a0e630c3a1bb20a576da76b2f5ef51e1c91196e0481fd6586fcbc8f087e7bc9de72a829ca1857130becaefa439c63ab61131512d071fc0fb188075f1b4d86e69c55266df0442f9d5f06f3a0219366fbf4fbf2017ff42839a0186a2451b11556af233fd017d016a9780119e23c64c66da877cacb9ef52a3c60a4effc69936efbfd43660a061d0ed219fbd3298edfb130da0eab4e6e73fb9c3b4128b3837813e0cbc4f80da2780ebf8d921c80324e7e04c753299aec4d2dc53fc34ba3c100eba22bf9510f6790b79e3bb12076266705d5fa7c8a5438e3645c2bd96a3b3e861fb792110777d374c874711107d139393359cda6e3dbdd548117e6f04e81f0e36 0))
(.cut 238025627501
(.cut 373321816797
(.win [0x39bca6a35934e,560079348539022,0x5d220c5883fe,0x3c288a3e883fe,1106143122253,3439580941565,65190793943694,465409645845134,1488762538697,1215139520004,2318036395380,1310287049475,884848309003,1952249285883,2162038731521,0x4afc7bd087d2e,608058586201390,374223386737966,727458356358,35470991734] 0x207cef0c3821633347486b960f0c74f76edc8737965fe97e00265c9079988bfee3189affb4ec1e714ce7546fee0d9264ff413cadf4018dcfd065740cb4049ae9734bc617ea91b61ad48c18edef8fde1af6739db00cbcef63d73619b72f0bae17b21cf0d4fe2bb6148e496b37d07d202fe16d409d03d2bf6a5f2a1529a9306bcc6aa4a775204a9b76de77527d42d30edf90fb8fa52089d8c36758b081107b2 0x9c91a655739bdaccbc9543bc2d4b43c54ce5ea9e25de61e202424f0a8cb53b93bb3189a67a869899732acc554c4443bb35d165de61e65e21e41a187)
(.win [0x1859793c91c4934d,0x6c7f3d1d0f800cfd,0x63fd3f21af759e04,0xb04ce0df803c6574,0x219e94ed1d91b30b,0x19925cc3d9a00cfb,0x24e1c5fb126d0ce1,0x57f47f1b4c8cf301,0x49312c08c4b19303] 0x701b941439e26ec633f2da4b20095b8e7ae2f5ca77759a20b8663c0bffe80ef1aab0457bdeb7618daec3cb1374b45cb956c67ba22a8f181738eb7508cc7ff0d0be001c249065c0e7463d27e4f284127e917de887c67f917e88fc7fad582492ea3a547b27d96748fe641b1fbbbda973b97ff22618f103e67db2f849e46d70c96ff4f4ed8b853e33451f0bb255e7d2be24d10bb5677cad494ddc77e698e1b8d053794d8eb36d237503faaa9bc67cf17840681fe82f9a9d81077f215dc208d39ceb59838750eda5b41832068ca29aeb14cd5f48c74ff140c8c865ab69232f930c72f910db2e5f26e84061e4287250a3bf9f74eae38934cc285e2ca8eb3ff6afdc9c5ab6c2f19a350d3aa9d4184adaf5eec7f20b11bf0bb16728bc4da964a607930f3b10dabb047deba85192489cdbfbc1a3fbf91ea732357462b65b6ff1810152f69128fc80f7050c70009e441221a2ecbfd9fdcad4ed060c48e2e2a2384a31773702c2e34799fb74c1ca8a49469ef54f9cb605a02a0a2bd2e9892cda51a762211a34b598a0f21c71aa02728c373b91c51991f441573b5d68f28a6d3c58913c8271249 0))
(.cut 235610233709
(.win [0x142fe12c84520b7fd7b760c5883fe,0x13c9fa8ee3c65964b7139800cfd,0x2e3ec0737459c5d9b991acf30d,0x8ce85922f2f1ca3158bba98ac9,0xb836832dd5221d51d8d9359e04,0x39efb5f7ffe37647e30f3c6574,0x1936573ff51087e73ccdb1b303,0x5bc3349ce37f284983f191b30b,0xa9b114548e0eb6ce3597a00cfb,0xc26da9e7963ef9e956348cf301,0x513768df522252de2e7be4087d2e,0x42810c4a97df54755411a2859c8e,0x187074ef0794c8c80a29a46374,0x3b3c002bc6a38693f4d3359c04,0x7365ca45abd021a9c30ab19303,0x18705bc5f68336b09b665c6539,0x26dd3a46e9ce5b839d3db44cb3,0x1b500da34fe894ae17601bd087d2e] 0xd7546c66c22ce1088dc16a38e884648ca466434210d2ac577823bf34eababeced0f37d26e4a1dfab1a54fbf49bba30c2cabc139f69cd1f125e1909bfc985585e55078b4112a670f895e5cb1abba40b02e9efdd8127ef1a1de4b62e9f032ce82f4b1d906197fc37cf133218107a917f660fab5898ccdbedcb5b5c17f0866bd61f7f955766fffbcaf1fb12c80685277174b02c1eda208005ba91dbb5ed2e2a3e8ea8f770302e8d857801bdb8430b324a87f039d9d239a56c1a8c72a73f8414c296b2610baaf68b317318d0f8bb5087492af4777595256306039b7facf0c3a2a90e9d2b0624c9ebcd25b355eeb395a9b5c46708668b7e1708a732bb62b872c79a7f413ec81f9cc798d705f09495454f83f7689e62980311a3854d8d156bf9e855b6e38c5ab8dccb4974af0da68017c351766b6e6d55bcc37bbbf149c81765a32ad2b0b19b969ba1f3840c808a7fec84d7fc926c5a35d97b9ab6f76cf69944b0a872af10531a214a04d84f687be676caf574b5e4ec824b7a3716914b984f51794e1b353e74b51fe67529439b02ef7f9c9322bf8b57388bc5303192fd88019157af6f2ba7ddb0a7a898e12aaf5f2189c7a380cd3f90c749506cf8f9410598b4983baf0f033a9f670b311ca7fb538447ed6d42e1e9fcc3a13ec982d0d4ddafb52261d851e542865430d2ad601e540820b8f30d1bafb05467ed17f21580152508fea1d67b19a41812e3ade495458d74f854ce8109b271a74eec3e2e0e635df06bc9e37728d1d693fa3fc86f63bb13dba19be90d6c5cd344ebe186d47625dff7a53f5717ec6032b8406e26043eb109e1d6b73231494e293a3ccd79cfcd4d6c92cd1178b4e93b9502f0f03d6f96557e912b39b14c469f0a5d40f9bdac2cec4d52c6c148483d31e1070a28307a884f7e643ebdca9daa08bd5b5f61c562326d8946979c1c8edbade8e29bacf43b030e2629aa51263f 0x107b36feaa7a6a71516116a461663f2ec6c5ad66c349ac883a089798799788987f14f3a29a1d42b37c582262225de6221c6a8a9b3dec1cb0ad6889565699888bb9116d639a9493fd4d74a222565e5dde1e4727d009d5cd5f824b90877a96996987893b065faece7d63df68262aa62221dd989c187)
(.win [0x1db641704800cfd,0x1b07511d1b59e04,0x1bd0aed6ebc6574,0x179250d0611b30b,0xfc0897220cf301,5235081609583620,0x80ae3ff0b19303,0x2042a2b0e5c6539] 0x428ca2c3319a6416dd5a6e143b421ea909c61cc30b5d5e48198b9ae912c2d4a53f5453c4735471801095862b94be2764ded5f462a2c5916e381ddab305963ed75051292064beecfd62a2c473ecbb55f77fd3bc6950b65ca9423046b4aa4730a1ee25efbaaa0b4bb862f089872306144420f5cf9d3ec85ba66b61eee3afaf558a2bbef2263b4c585b30d9077e7e40f15a39a7764a7de7053cc2d89976b1562f039f54159b75d053dd461b89d9f4671e83406a15d63eb80ddf011bad34242a7c28113bcebe8b635c1c4c9b1635097d66c1e0146983f199e1c077a22c480919cdb0e4bd66db8055310ca900fb6bca7deddb80db7a450be4a9c90ede8063e1433e048417e0f00420bf07c40103311d41a7c4e46087450cc7614b68ceb784a7243b78e509004bca0b894bf6c48d493645c391b9763bcea9c1a78e507fa833a20cc200ec1 0))))) (by decide +kernel)
theorem c288 : Covers s288 := fork s288 390530520795 (by decide +kernel) c289 c302
theorem c286 : Covers s286 := fork s286 390266795739 (by decide +kernel) c287 c288
theorem c272 : Covers s272 := fork s272 390232725213 (by decide +kernel) c273 c286
def s318 := a s317 238025627501
def s433 := b s317 238025627501
def s319 := a s318 238059632365
def s364 := b s318 238059632365
def s320 := a s319 252789578589
def s325 := b s319 252789578589
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c320 : Covers s320 := Rapid.close s320 (.cut 237757717355
(.win [601811464779070,0x7cb84b54753e,357689390036286,30861637030734,0x6a5a88e9934e,0x88c2b98d0cfe,355982500201470,715214032125,642101043575,0x8c03a8a0637e,611863781750,360822928344030,0x7bf78c7d483de,0x3d00e3ca99b4e,0xd66b4b9f457cf301] 0xd98f143dd024f714715c93c58c21ac5a7b8f6a42909ddc30dc9aeec0c504fdbc8c11f7a20869f19443af99fbb2f02ce6493be110bf2cc27a53ac4f5b7d880af399519599e2b8d6b51958abbdcb7ae81f9f134bc70bf9831239ddf3389668e64012e2038c8450754841dec228993150f619b033142890455284a80c265cb2156e18a15755b6c0020c686e39144b3c6373e409fc849f1c836560133ec9ba4d110278887d401957031cda51f0ea863ea1c4f2c5c33a0088102226600c3e00b03808a110743 0x14c56b9a4cdc6962b25925923727f71c96392b75c1eecb247258e29125ce5aba70613555638e47b974ee8ea7a58c1a107)
(.cut 373351111387
(.win [0x617763f331bb36cebee4753e,0x82db9740aac6e4aee464753e,0x60f9a28d8e555342a12d934e,0x188b8d660a7077642ec299e8e,0x3a1c2118c877782a1299e8e,0x243a26033012cf3cde299e8e,0x357dca019aad404be80cfd,0x3db7a7d12618032644f30d,0x468b904b28b5c63a2978637e,0xd36f50ad298db87319c86,0x8d19c448dca17b4aa86176,0x15b838c095ba5eb7d8bc9,0x1a5d741cfcce9f7d233083de,0x9c3e7e680406897d297083de,0x249869142c9a92efed8bc1,0x146a6288f498ba9d6233083fe,0x149902b6a5816c416297083de,0x41434a3b310d70f60bdd0cfe] 0x11f81cc09f861a8f93e27e374a0d7f7fd4523a088f10d3bf03f217f0e58fe7c5ff97bbb30dd1175a780b583a5ef81503b786883643c7eb53352422d5adf6222c6436f75a38be8f83e34a9007e3fd4493bc40260eaf125c97b409898dd8522394bcf33159d1ff089ab70ff476ac58c0590f7448b4407de4e177526e7a5f75eda8a518649060a5b46ffeb2ea73f965f324cffff2956ddcd43c321b7999358dbe97f2ff0b27dfc894121b652bf1478511bd7178785a3f9d95bc9487684dda25cf310de258e156e995495a6c3ff580f04b6c344a47e795ba5fd93bcec413f891d1c55c0d6cfef633d054733d63ca1856016a71bedd90b84db5e942202a72fb3909fbb864dd89c7f6a1002701bf182cf96d64453174b927e62d4c46222b5e4570185a4588e02fb85040f8965d279c42aced59c28937364accff9c93dd43e02d6126cd809b0687dc85b9b5c1b1f10446756e76d8374f0c20649e54b76a7b8e3c10bac9e27c03c9699ee48f90b017773200750e6e3d9aa6636409d30b89a72bdcea091259520cd6a36c9d70acea6c2f17cf698f044bcb6379fd48a472492d6710b6fdb03740356e83e881f89be6346e812bd5aac483540a53d0dff5c728ca7931a8af2debe17481f2a2175039e3ebcf08e4510513dab8252ace096ab0c1d7e8d7ece20c8dd1d930597b5e21707c07479df331fc791389c6996c7fe7f89106d586cd39ca4ed06348d5725b9441b2e14b95bd2f2c1d444dc489985b07bbad1dbc91b0d0329b8faebbd71a7734b1d416c6e9a514161c8eb3c25ef840424b9b5fe9c21f9803f22ed09d8a5ff9c3f1dff5e815b8893164b7a6fb1cf8b3b1224c3f1e45 0xba8c1bfc3bd58f095ea99c78081)
(.win [0x209b4ac70fcc74ebee4753e,0x185046dc2518faee464753e,0x1ae3aa679ff8c842a12d934e,0x1777bf4e233c9e82ec299e8e,0xa6369d2d0aecf2f233083fe,0x3a83056e969b4c7e80cfd,0xfc386df54f408e04f30d,0x3a5f1699c20c498786177,0xb3b5dcbecf4f63a2978637e,0xf3b9844b37697d233083de,0x28abf1dd56849d9d297083de,0x2f9a3bd6b0d28d5626883de,0x1360662e4538390ad8bc1] 0x45e1fae1112d65d2d168ad24f4888f88bee74afe071b847efe8632e4cc006e48e95a933336d4b78bb161af836234a59d8a602d498f5fed3f46c9b776babd70eec96bdd6f6ae8b83eb8c0c818782e87aa045929290b3ffdb6adc688c666213fd401f48a5c6e6cc2080cb826a9ec9fe53c8077dab69ade098f2ea07d88244f97b4a514c5d2f704cacb448bf4f0114b40570327d06730ce08f217a3850284afc8a39b3a20e7fb197d25d99f686f1be77bad2b4a94b9b21f0f3e126d86534a9377361e18316eef128d7b4f6cd2958b9f399f871aeaa0ae4c81dce0a052016134507fba528821f69146878c73cd3e405248f0b3a04dd414971f4f529594b3f6a53d4d7fba6d8157f8f81f60df759fada522f0e236296723e2e5a8708061837e76401c53dedcccc102b791313712e20501855ea7704e4c57d5f728976d93d81901b00d0ef46a0ccf8e1d4f27cca65d5b5356adc87045d73c54b62e4f3e19424e9ec814c31c2183435ffcd307f80daa6f0bfe7be17f9f2657aa5098b4a10aca97bacf58640c710db8062b5f8ebe9633ebfee13fbbde7fc61a263a59b37e2e68d7e4a23d4b97f7c1220305fa02800d9a6144e62f0ea107fb559e00a57557e84e324c57080fc8592c8403b998e59002f8471abb6d9b820ff805ad7240b0754e600a0dc388c022b17c928092d8a8e687ae86104803c94c25491147e951f0e480f7d6e946860077e164acc2ddf84aef734ddd857662d4624eaeb21c42be06a96815e4146860077e164adc2ddf84aef734ddcc2cfe0d408e8c6b48a3c1c45 0xdbaa8c0b93a35095ea99c70081))) (by decide +kernel)
def s326 := a s325 252789513069
def s337 := b s325 252789513069
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c326 : Covers s326 := Rapid.close s326 (.cut 235609709421
(.cut 255239050973
(.win [0x2547d177d74753e,0x361db728c1d0cfe,0x9a30450c0cfd,392229362622839,0x731ceabd7c02,95212578505523710,0x37ffd2d05b19b4e,0x5d11fef8bf803fe,0x2eae777925803fe,0x333554852719b4e,0xc4e01738f301] 0x2d7fd04aca3d5ccda6dc7c624b281521a99fb8bfa9a310be0745639d384893ac90cdb80f97e13d1690c52b7d4721e142a5481994a62bee5f184b1ede03c626d874d2409436b697cf4c7eec6bc4cd9213a9a14c1f9fa0d103022429115e3d0164386193704df51139d40726958813a1f36192c38d0942c601c60d58cc51fdd711765120966f5cac240b41067f9160254051460233583934b548c9db099c526aa202897120871c55e6c2db801c1bd2dcc2c26b902b01a610454602cf920a0c18bf3240316d668494a7b15965fe93c66de1315ca13f88237b2a02e89958015edfc01a227f01a502120cef9c9e31986450cf11fa89f49c3e7b23d9201bf9760431eca2ce18870885be60010842cd906cbc162c49c0600ca190b48 0x11b11b241878a48daa458f31e5e29665a5de5e8c99888889866b798347a0a26221ea9e59e610bb68688588779aaa404e526aa9de21e5de42c186)
(.win [0x2c7c0f7d74753e,0xbd4a6d271934e,3982142500029,0xc8483059df30e,0x9922f840cfd,4803043848973,0xc0cea5c6177,0x7e67925c81fe,0xeb05505b19b4e,547020141341,776040115257,0x2a52e9125c89fe,0x32f709125803fe,0xa1547125c89fe,0x7be1b059dfb0e] 0x66951adc76eadaa1231dd22e373f05539e5ef27c12a056daafa6e541e084ee77564b21e0c897eaeaa37d99619e89f34c702b30e6460a6e73679593efd328b33dbbdd3549c8decc763a221b7c4515643bd9bb06a81f8d357b29f4eb98edc9a40ad3089e3f76e324b8f83520f36cc9082c96279d9779e21ec4f3a1078a5abe85dbf771126d7a666b4fe324f0c596843026884169b41d445a4324b5f25bbd49c6b33c891fbdfe007d151a6b4b711bb6d26a60bcc24c9ec58dba1450b5d2aa410b6c46ef64010e122481508bc 0xad4688987898797890c615920c3c5246d5170a1e5e29665a5de64fc11111130cd6f303325898887aa7967949dd43442c43bcd5532eb1e6a1e59ea261c22187))
(.cut 373350587101
(.cut 238026086125
(.win [304543622526270,0x6a5d7735934e,20497399127694,79392956791,0xdf26ef88637e,119194615298,78054425596,41116003509] 0x1201c341b930571dcdc962168df9e6385092ad875461fc4a692e6f34ccb8d1883c100da139ca0dca3c10cd95690b83d8beee80f9a24947af4e263942b5edeef32da9a8102f273408d85e6cddd5ca781a0142cbe315383597ba19d3b066cac54982aac3cd7236669f69862c9d965051e28cebf04ffb1480e05b0 0x18cebb1daec746a2a972fe514128ea95cb1c92f9392c92cae4abeee8ea7a58c16105)
(.win [0x50a222a21d09e414753e,0x982c66b716446c319e8e,0xedc7703c4c20c5d0cfe,0x19c97a2016902cf30d,0x27b60eb2f153106177,0x2ba7c046875f06176,0x185b36872a48958bc9,0x853964380f18d7e02,0x79c29b4575f06a359b4e,0x4916438734a26803fc,0xf49c72b33574d7e0c,0x25b453baa8c7a06539,0x183cbb82460c606533] 0x6dc17aa92234d6931c2baf6bf47b248d8eb27c35243a1b0fceb2618d610fe99da9c005ea445a38a7491350f461e3a733217e2786547d6ee986ce0b8e2d4fd1c1984cd0501baf7034e8edc8ee5fe580669eae6b4e26aa617fa1318dbee45f2d2661cc0a300ab8b4b5962a078054aa5c5eb95ebcc0d3539976a288aaf4dc32b7e3bac64a574ab5b5948de4ff8348196c30e086cd434ff7e8d6fa7d6111874e9b263754af68d808e5bdad1874c645a75f244f7db39ac763121605c7cbd450e453a371d0975f05fac8f033b18539cf3854bd6ddcf63f25bac1e656822b91b382d157c4aa39f4294c9af02516bd6189f6efb94c10a0552c8385e9e329e779cf1f8ffed28a776cd7752e3685357e3c25abe6019906f82919d3a283042b59c6c5a761dca713a8c4791ca579f7816c223f8210107ceef91f78df217632b9986355c2a2143a03b5db54a005048589384075f3d5281aebc9f58f122ef09ca87792ff3a04a8055c6c38dc64c99da7642304844dfc2374248a6a69559dc186be882e153a 0x20ee2257248bf99d9454081))
(.cut 390262609627
(.win [8589501178082622,4630163255227710,0x45d786a21f30e,6073620630781,171759694605,819745102471,0x9caa8906177,1514405469318,900333403138,0x242f306a359b4e,0xcd00ab809fc0e,0xae87ae803fc,3049473801740,4208014492617,779675939670526] 0xfee734b22cd26bc4b1a6e547102223df939dfd3d0bdef65b7745cab39a544361c9e83d3469137891b6684ad03e58358010add63fca98a0f6b06aceb28914189fd3bf2647e4402a3ec88b3d492f88601d46156ec83b5425c802cc8f9bddd5a23f0e8136deb6b0c6b2ca41af638000a963ddd912cc542a7601fbe0e108d30657faf4ca72bc48a37e05149c01a4daf042e12b8cf9dfc52e9881cb52406f0980b48c0ff1a9047b59481ace8591e90351a40050f0037ac00c605b009fde10a1408ba 0x1c6b8ead4af8eb2f7d6e98887897897987206ecb3bbc44bd3d403d5619d62a261e668d2133111130f2d30e20b078a878997b688088d43442c43bcd55140cde6a1e59ea261c22188)
(.win [0x251473280896b8319e8e,0x3b186c0624020c5d0cfe,0x16ac0989a8586a21f30e,0x724babe9dc000cfd,0x2a81841d88d2cf30d,0x4973434bb9b906177,0x355aa92041706a359b4e,0x7b8864a9cb8b809fc0e,0x10090fcd07dee803fc,0x5b18eeaa6dfcd7c0c,0x52c7b43a8eddc91da00e6539] 0x1f64847fe86cd25f846f4eb0645afb887559c2012a85cf13c51d45a785a4ab888f5d58b8692e5d5de6b926c842a38309dfde7a2b99e9cefd25d3bba88d6dca88777ef89e91450aae3ac81b7f3534d51a7e20e0cdfa403575773a6b14de7688778c64e403f109e7b3cac606f08f7b395b29368eccb4b446bcb5994028f4614330f627e96df1eed66d12653c592fcbde81f5376146b52d4c90bed7ed469b943fc9a17b5802189540fef6b2135bd04e70fe1ab9a4d6ff3bee7863753904264f748ce7f82ad373563d4dd5f8e1c9ff4ebac7f696f129e1600e98bcb4b4be6cfad07221920a3627357faeee07ac5836044e9f39ec63982c6939fd2670e12707b6e10906a24bc0b9a9871a401bb05979310e76338d9c829ba674942e710bdf4a2b7f002e98edccaaa005fb8bf199ce0d107593b0f115475b2c39f003c387c48bfb160bf3cf41a3b6020a5ed70b4437218f207ee09e061a2ff690025adb953353021de1862419b06d7e1972b4c331cfda0226ef091065054c740937e0cafefc0199732729c3877fc4db0e4ec92e45ad1532e40652686d4aee7c6c507db9ad23c50b5b14cd061cc2c14c2 0)))) (by decide +kernel)
def s338 := a s337 390534641373
def s345 := b s337 390534641373
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c338 : Covers s338 := Rapid.close s338 (.cut 392380733163
(.cut 235882863469
(.win [0x366863319e0cf3e7091684753e,0x73469ce8d2425225eab8319e8e,0x9bb4378cab9669100000cfd,0x1615d6ac4511ee038aacf30d,0x16bdbe4221d4dbab89168c657e,0x302ed2570f6a1d6051d9a87,0x20c99481ba9ba735da106177,0xac5c045dc73156a3d999c86,0xb5350c9af120f2118706176,0x1800018ba933777f8546cb9,0x1e6586755145edd86e5083d2,0xe113290d27d152d0a897c06,0xa04be8a004e969d2706a35934e] 0x136aee776b6b837e28b9166ec7b8af9945f50f4007cb230243f258e2e81376bb1df7af14a19ca295435e6c220708ce3f5ef4a3f74642871992dffab938325994bc30463d89ce30085f97c54335180b9efc403d71be81180a10ecbf7c93a379af1994468d84629707544c95dcb2066d09f7bf43f264923e50b45d6e5c25a0c332bf271477b736ffda7c02c79d85f2c7d548e70b03bb03103c7b0b87bf14a95ef490760442804763a1f56e7921de99f5a1db08caf3e0e6fdd06e0c80f76eea07220e3b5096f0aef954473d61eaf0db533f178c1e2b9131aba1045969c4e7bc411d91f7fbb522a2fd3a0469f195668751b8c87cfef0dc5924694fd2bf9092ccf227ba43fb96ef354bf29c448ba6133be890fa54cc086b77017f0d23b0f7a06b44a15bfab4505075d23c55723941dba7690a9b82ee178332b16d55dc8cbfaa508d8aaef16ea2c54423ebb0b4fd611520983d5ce1d339f5b883e68f9c69424301696b6d16534766c61be926785cfaecaa8eb7dd84661f4caad5925086ad656cfb663c670d66a6c1301e1dd62a87439673c150426b8bd62db7dd084bd3ab02868ae72f2295d3f5c675b756645916a3b7f501f4a2752869ae11864f1196e3f747ef82fa51965d79c30b978e55352ffb923b1b9dbefe78f2471a29bd7e67f2a9471dbc847a18a5a7dd4d8b722411cbee7015c9a89574a875442c9711e2db2ff83ec6e560d109aa9b58a0b64136059512cb32a8d351aa3cc64290cdd7c51920ac88ebb926127dbce6957bf14426a19eb38129e0d16a554e4c8c09a6d51cf8639a20104eac1947ec6a8e821678038da0615638b06151ea9304e7baa536286d2e2f8448f35b19f34f6a75029cae426db2de7e67bcaf413bf21ce451dd4c978937cbd3c4bb0b0d4177eaa99f85d886bde6176788172841fbf02b70acfe76d325457c951816f4fcfdd51dc5c51d50a41ae635164ba834dfc071d1db79e75bb72ecce378e2a4520ca 0xad87212c7c2a3e7064d556a56d10cda07c665413a01df6492c8a6e26c32fe33ad0ed15db6491b6c84103)
(.win [0x113c87a491684753e,0xbcca7c46e00cfd,88221128604840717,0x75879becd906177,0x6d65b5228999c86,0x4010ddba65083d2,0x5b98c494c097c06,0x2211841023583c9] 0xd873886a63a3142937d272de21cbbf44199565cb44af28d082cc4ca806e8ba8b5b9c60e6f97ed20a624b4ea3c713e95bc42bc58d6c1884978736431e00038dedb62335b2232d95e4b2a1ce4cb7bb8fc826b132d851b52bd61779a6a7fba8f3898983e5bb10be24a57e009b424b05785fac763bbd79c211f074dff238401cab0eff499a38eb3e60a3e93028132e7a9a869f6c39247effc25d2c71a843f595eec8ddc8f2e30dd30b06f661c1574521cb5b3752fd65c901c6cffe73741f6f7e51d61843e0ddfcf29e62eadf53f9a92c29b16bfd7975177f7554603f3db2f402047850f8f2c6843f787f0794182c8c1d8caa7ed6525f8655e5ff09f758f23b2a86d3b9088fc5c0a25c85b39d61fdc35b5816996790509ef82caf2b0742772cce388dd10011ec0acfd72e823f928f221508a4d8b012c8a146f39578e40d70b5c942dbd10bf7d48f8ca68c7c6220f5362b512e8c98d758c46a91e359ae7b4eda851abbf7ec5eecd61dc46a12073fc65e9307f90d312631f79687018a318b201301b4bfb1be4f91138916878440fe816b848ca1a7a18c8220fcf 0))
(.cut 390228532061
(.win [0x7736fb18c9c23c0648ef84753e,0x229bbce19539e6c90c91684753e,0xaa5a4801b7d3dfc3186a21f30e,0x6b9cf6bcb4097655dd000cfd,0x93cad434ac0a44d2a92cf30d,0x42851f2e4d058ddd79906177,0x2beb1b69d1f680d4586ef88637e,0x4b690657f10abd57b62b28637e,0x41b2e5517073b72e57f06176,0x11950052f1efe8a429b5083d2,0x49f0226b173f7afda9097c06,0x89dac61dc8c41874306a359b4e,0x1ad8f6372cd931261906a319e8e,0x6b63c76b0723477b210b8319e8e,0x4ae43ca32109ffbaa1c0c5883fe] 0x2266954a3bc4f5c9b58e107f6b3096bdbfd5178a1fc7ee660211ba7a5560529eb7ba40f4fef8e21335cfbe372d475d75db3d1dc8f11f56e031889d3bc5067752708ce84dcc6a0cf1ffd6d330e1442e9f623c4a29c0e81db6d8e423886fc9ed9f5cb0de8bc8b129ad310b954a9796c321002c9d0b4e7c8e15dbccd7bf308b286a0ce5c25ef7eb75e168e20e712cac466f22d1418c5bf3f47032821ad3bfa4c87d4505467e0c67899cc6309bc152ed2b860bdef9d49477c53444a7f2d8d22da12258dedae664992d2fc551aa51b93ee5ccc76aebe267a879def7a3504806c25b3eea4ca97327f91ea6e11bf6b9813b9fe76a86578a5a0eb1b8cea11fa7c9549c644c1162cf93b21abd85ac76e0eaf5698d2e51a6ab1c36e665fa4f3f38f4a04f4b2dbf61671851a7af724c5551908d12645c5d4320774dd13d218205732de0ff65487ba743c2134124fadf5e1629bb545548ca6c50bdeaf0019973a07ce0e26cb9cf8d993e9aea06c84d753d2bcefca3ae6599f62e289506f8566642d55fe759c9badd4402fd6960f8c6ae5bfb5d1f9500bf7ca5d8d6cef08ba892f31a56dbeac77884f0880998bb737610f2a759cd89de0915aab8e5b008f41e624cb63ee10db94d7cf76ee839ce2067302df7ad7fbb769a869f550b6a91d96f4f598570050ada6bbafce78faa704b503a044e70c0a9553900fe8bb12df75bf2d1973b3e293222887af720851c1f5fdd36afecb284e43a811f90af0e1f18489b2946346e6af8f2167014984f2cc05f8f906ae17a9a97e36dd0a744f1588bfaee31eb95f58df0587f1e14b849c7106a128d38a43a914a76078244b5f4e97787a7286ee20f2483993cc6f506632ccd42f9c80d61f1c44017836e6c4d3faef145994449fe6cf92ad777427c11663574d49a167dc3b6ad32218ab91757f2c537e614f1f6d9b99e71459298300d5fe061ef18a4922c5 0x39f8005be8f99f89c0dfea9548c081)
(.win [0xcac0efd7e34a30a91684753e,0x57428e98d53429c97735934e,0x2369d20676d5e40cab8319e8e,0x99ff0d12dcf452b60c5883fe,0x5a3e24efa6a265d86a21f30e,0x46bec63083a3d1e3800cfd,0x453590d5cd61fc5facf30d,0x1f2c6e39bd35d8549d9a87,0x3827afa302a6df41906177,0x30faea5b9e00b5daf06176,0x767a4554b5b796e4c083d2,0x1ba95d5bd55e9d19897c06] 0x8343a7496c32838ce48d970461a27be1e5d2b08825ee5e2beea540dc47d84801661c6cae07fbeed9362eef1ed074e9b724f62bc3dfe07126c496df87f6b5dbc01427ed0bd10da9b323cf6dff24d4f56c7dcfb06424b9904f8cddce11dd22de490b2578546f1108d026c494989226da43c375863cd270793beb3dfd2d049e0a8b95449eb12a6ddfc734dee059af8cb7784907978b5c5ffcd6e4409791a9d24518ac55dbe2d36490cffdc3adc8676d220fc13f3d23e739c5e37c23f50863f2842c877c8a2eb54b3646d1cf4226c55772905b76379e16056dcc8ef2cb2d19df2ea36af60b42b8e9c923115c20b57419c042d02cbdc9c5cc7edcd9a7c63ab9872d9ead002cf70c1a9f27a17429a40e8ba914c6a6aa87dd3c00601e92e5c5a33f873d089b155db9190f5c5edba147d89aa5fc3bd26fb50af3a24b24275f4e31d0132f4f6c0228a955b15e6443892896f8a2f473e57e7043d86ac063914f8115f82bdbbab8f744d5e37d67bb635b68994d0b92ec5ec161766e7d707eac1de28664c0155fc73b2fbf2dd414a634f1b38ba522aaff769fca3d25bef6d4d1648e0093cc64d04dce3281b1c1752a5cca8d20275fae789b52ffd86e2221b266217d96c5be5acb7310d9febde06514a4258b22016298342924fa63ec33ce05ec52cd9662b17ff4442678c9e14d3e37714cdf398e08e358feec92361862cea9b7c3c0c1ef8874c9306d1e3b73ba42d88778a39115e85529cd45ac0f9464bf08812c06f0f5b73ef30068ee97f7cbd01750399b293d2e6222e2154de23393d22d236306eb9ced343d5a6a00754179075c0e05200862155b1b7cdd8a7169cfb5b8533482a1853d1f2faa4b9262794de23393d22d23658c3f1e48 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c345 : Covers s345 := Rapid.close s345 (.cut 390530520795
(.cut 238026086125
(.win [43684488836414,0xeabd7735934e,0x89446c319e8e,127947543373,125004180669,182883213687,74037370315646,137681199478,0x9947e414743e,245369502722,248177589254,86508352269,85063920821,430976558133] 0xcaef4353cc232666c812bdfb95fca1f7a0537c03980d78cb7122f6da3a8673cc71a59d28c9cca8117c606a021eb3c59b08b6c317a862e3082b2c1cd448b2c803c9c1851c635c1c62095825fa5c8d80822e1190d86794389ef03138403c4c194e11aeb640444031a4108783127812c9005f50064221fffa145c634c0e05af 0x39a1a1e1d9a6a2a641ed672de622e2198c6a621a261a9665c115d5f5721df1edd6e61a21621de6aa818185)
(.cut 390262609629
(.win [0x852af8118753e,0xca9d41bf9934e,0x31c4a833359e8e,2312569918285,1151952514237,5340434795773,2807072617229,0xe6c022c6177,2467177536646,3316774625654,25298776916946,17849541032966,0x5957f64e89b30e,9932116112141,29400176026937,21929097717043,8410902850617] 0x361aef8d8a4f2857a60cbd9f190f494d274b6754d31967351b11d207c446c44adff40903f94d23f2988a6b7fdb5b482824668a2a3febe0a27c91abb339ce497aa647cef7dca62baa01b48eb4b33575540d181e8d6a258ed5233caf90383364563abf2f1d7692b637c857a435e36f62fda69223196961527ad76842ec94dbac34295412d3932b8021339e01d54aee3beec2f8cc5fde95475abe68ac58c1f169b8d1e0ac7cce69eec3cd8e84c1797260e0987224f0d265c4ad2904c47cb64151567b8709eb2c09fa5308a16093a 0x10ce4899866789899a30f41e6a661ea221a16ce19789779a6978901ad59d635daa1a1dc901595768897689aa2c525e1e9de69a9e1cf47f88688788788990099dde26222629e1f83ab68787669a8a9906009672de622e2198573b98868986a5997164be1d5e6221de6610d9b98878788878893d36e1a21621de6aa82418e)
(.win [0x62ac0c8af9f36f00cfd,0x4cb562d440b87f46177,0x2169d01796934cc6176,0x3a355597543e61483d2,0x17899f5adfd115d7c02,0x65e6fd80dee7f881f6,0x5bc71bfeb02ee3d7c06,0xd5187e2af09eb183c9,0x5a20f56aae71cf8b30d,0xdcbbd0779613a746539,0x621ee112aa1f25c6533] 0x34b3462d8bd153ba9a765dca77fbf157dff0bbde36017e6cdabf5b2311619cb58ad9c55821ca653525a3630d3574575372685fb798141f8dd9f876fc1f8f7af402ccbe7790ec3a844f001169b593a55eaa7e03afd4af5c0ffc63cc678fd539169733f364f0398fc07b99f56521cb60bce58c42dd212a5a79563dd645898646da2a4b4a6820dc3348ae9e51f1bde69eb314839129d6590d15a9841c9bcbdf8a682193bea7017ee2b926df64c01a34b0594e860df86a899c5ec6a8e95f5d9e1deca3b3da7f00b37223f3a4c09ba8f942c30f3e93031b53a6b7dd7f5cefc5b02ba658d8521082041f7789720f2d68c09300ee53208928875df06288358545bce3e60c83064accbd990668777153cf747fc58833aee28918f77e116ad518978d11f1b7e63892d2af6494fd4b8051160bda4b206282ff88f6016db8f5f20a44672111c71dde4fbb2506540be95fbffb11deff1997e99f522ecc91c8c400082da92513e1c3a9ef4027f68becbeb2a4552715bfe080cb28e2db2386b9805104881f3a2744260bfea3509c65562e1bb820a8acf9711db467369f8130261f3eabf3b0e26719d18eefc6340248a87e0e2c22f03eb4715bb88106c5f39e39a776337680b4deebc1469abc3b9044c184ae951c3df3820905e7e9d57ab3a3047185cef23e0dbfa6e036d41c12fbaa0224c65a62629bd7b087d103a18d3b78c4121cc3317c7 0xf6c5127ff2511c724764accefe529c01b14b5256a5dbd8c4759ebc712291c8e4b5510583e2c270dcb24b338c62104)))
(.cut 238026086125
(.win [29390183363902,324197392872766,0xdbbe400753e,0x94697735934e,41876247315454,198723267773,266526024055,217070985590,273722997762,181546875910,194252139699,279636710147] 0x1524588adff534bfadad5f7787bc08e39079870ed6c1b9ea579378e0462a711045d46e6594320c20cdaacb4023e9ba054ba70ff0db8eaf0fe784f003e506358028d35704402f3d56c6f3bf92dfac1384d306c09d7320e4f144222c72fa50500525042bfb4d8514df2bc94b9c80e052a 0x65b9f48ee6db5e2e46f379eacc4c764b24ae4f4aa38d2ba6b703576d9246db3d52c91ecea74d7c52191bbb60a0ee8ea7a58c16108)
(.cut 390501088109
(.cut 254974736107
(.win [0x7fdc09660111d78050cfe,0x14840e787ee3c5d139883fe,0xa39e9981d6f478380cfd,0xb2346bf8fda935e86177,0x449b384bfbee09819c86,0x40d46458e746e6b883d2,0x515b3aa367008db17c02,0x70a45bd4e09a943481f6,0xc2f01e01496f40a17c06,0x122dc1e31c18859adb30b,0x76c4e2982a581fd80cfb,0x54338583a640d48c6c39,0x1092628f137008c7d9303,0x20704e633607408586539,0xf0ac18f4810739986533] 0xa0f9b894ee93e5191aee0907ecdf3e300d80cf5d602bc01b7476fe611bb8f0e7289c108a4dfd7c1b29b746c4572efab52f6b3af240771e5ee5ac7db1333834744ed099b31e11d7115132f2cb8cafe7b6515773930c51e3dca6d476488c48c542e1d4ff74d4368b8d5226e249056a102332cdcf7a8271bb6e50c8be6928823ef62cd9a5377d8606e4eb580879193e5eee6911a03b898ff1c6da5d5963d6531f682818ff33ac0082516bbf4a47384b69fab258f968c9aee0c5d48aa30eabde431d417221f5b0a7dbef6107d4b801439f69a6774e2af7b5e4eb21e54dc31739b1d8a4171e03278005c5b2b8d64d18d4cee8f9f3a5a2129275fa3aced8e5130e3493932f68961d57dee6f1b6b0eee0330066b66e8647dd72a2eefda2a89ce71c3daeca4f431fc28e889161eb850a8e29f103a65f07f0805c177fa9d6f80a25b77b8e13be480bf6132232cc9b4eda5523d77dd4d795862518d347b11b8e10b03b77f5880179bf73092cb7d8e1c4ebcf1b042e72826b326ab1c8c4352ee79ded835b996b5f244fe2662011a89c09cf67b32e870779f67785672efe7e78273580bedc8294b96ee653adcd9079f94e3f272b69d65825fac2004f9358e83c7393490812f5ec86f88e0e9214202d0710b0f83a680d10f97b63853fa08c335bfd7e0c9f9c179cf3ecd8904a6142899031b98289800f8bd05e84cb1670541699f14e50b8633665c5cd9c566405bc54e8cbf3a818d1d54f045254b0e68c3a1b43 0x59bab5c95e0c206a96ee86e081)
(.cut 375229699805
(.win [0xff208d1883fe,1481703689469,200267635335,2104876097911,377724625270,2284175262674,376251646454,1830387284998,303040064691,2019259691787,988294966329,777588413187,3765327127865,1218315052339,480779733671566,0xbbfd0d1d0cfe] 0x23eafc745af6320dbb6721672f13e1d5a582bfc8c2461e34c038e7126e6b7535eff7c7214b4d15209850956b3f1ab1721368f05396e1fb9dff4727f416d5ef98fd5b9ac1c7d6c4b18c1c3e6cb9df61b1a099e87aa2c33913c68b28e1a10ebd81c0d94a6ca7814f2030498a0427b78f0a1da4c838643f528c9f48090d6001f9d059f7650903349de8209543067c73e09f8c3a8ee30c1206b0 0x6ec45342abcccc5d92647879988a8977808b96e692f2cd2f5806526b26a2aa55114915c354b5dbad3ccf1d0888986997878939572eef32ef2d3101af65612699a9a6648cd3c5d443cd3bbbbfcc68787669a8a9924b152ef4d34cecd0f0b21a21621de6aa81e18c)
(.win [484638659212606,1104242543869,450736747277,2541018177911,845757652102,154102686070,122354691257,2495109432274,1101040484854,2475877563398,143199941379,315727834291,2141379474187,628162825467,1824101788729,1492861424387,3616245835065,1478414329139,488273577053438] 0x1663a6e0ba4747c7c6624b48708ff8ae6690ee92448df6d656d45668e9f580472418201b7836eb40686cd0e4e99fd7579be30446e7318fa74862e9c450bd12a9075706ce775cc72a96cb7670b1ea2c1975648c16a78aa96f7f770d543d1768e191a91f7b1c58e02871447f9e478db6f4ef9a1bed44257d8c71ff1f29e5edb1aedb147f6082ada111f1ea2882e003c2f01d3516ba7025490db6f10a1206b3 0x5ada29a155e6662ec2a55e1e6622a25de02bbedcd25e59a5eb0354a1e5e221ddea2040fa1aa5aedd69e6673b222261a65e1e2400b456eaf5e1f25c8c65e5dde65de5a62024bde2ea21e69dddd38e9a1e1d9a6a2a658baa1a21621de6aa82018b)))
(.cut 390229056349
(.cut 255243179755
(.win [0x79f8ebb20753e,0x7a8208d1883fe,2179531017469,4525096760077,8083987521911,771045482870,222270876857,1811555845074,1906542738434,3840012747254,8640547617798,664984466179,2096773491891,4458283273467,6524920425529,0x934be019303,8577163748665,1210385196339,1235532968711] 0x8699d73bd625383686357e07b627a4ec0a64188a09a44896b552a6958dd9d5100ad99856b900234786555ec0c20739c4a360496f4f03483dd685b5b1c4f2159a4d8acd14f58888edabcfc2020494b4d0293a392254b4068e9e100d6a9809322c719ae5199c9fc94218441d9e80184d1505c7dacc0c8187b557317f0677d40c07d678d48280dd31b835ffffc2c385ddc4c64800ac4c05c440689460cc1848fbccc629f814e1307b1 0x2b06662e6aaa1dd55413ca57338c55ed0e81cc757c859979a7991022444c4bbdcc3abbe0fa5e2266a165ddc455530b14ef310f105972a889a6897785721ab44bcac552e3cd5da55e2221de26262082dd12f14f130eef003de78877a77a7a9757d6c3442c43bcd5504479e6a1e59ea261c2218d)
(.win [0x623b6bb20753e,3215170211069,3882749813111,775774825657,747369169874,1173824044034,2019317809654,5723946580998,427088786179,0xf30c89b30b,2080912444667,3641624783929,8188831830787,4217328919865,923324409139,1451225051911,0x5f37513f883fe] 0x3098c13fb649a56fbc41c1cdf386368b41c9609537f9c4525b06a8056d3cb19ab0adca7b48e26bc98a09cc666287b0d52701050dca96f130ca26fe83147a539b6c0cf2a24ca3f4ad03cdf8459324b9d3faf1be0ab2262b3465dbbbe5055fd8388e419d41844a536368eb18ab9d00d27423cb8a8966bd2988d11a519dcc4f87d86203cce11c5eedef5ae4c669bf4c18d936e594b44711c023eea08e9c3881307b1 0xe91262e6aaa1dd55414a4ae6718abda1d02fe15f21665e69e660e325e2266a165ddcb1be61629de621e207aeea2269a25de15c5cc225e562a971e687c1e5dde65de5a62132f9a1e1d9a6a2a64375aa5de9a699d9a25e5a1a21621de6aa82018b))
(.win [0xd7d7b3105b4cb80cfd,0xae367622945ca86177,0xc5116e3e3a8bb17c02,0x18a3a76ad940c1481f6,0x1418e216eb04ea17c06,0x17cb01bbf4327180cfb,0x6af07ce5ad44bc6c39,0x2a223d4918b211d9303,0x3cc4c57972a84d86539,0x1b0214c45539ff86533,0x15a7b596129c2a4f307] 0x1c7cdf65be0c30f5c08efa1254c724c769948c98d541148b09077e017670c06cfcbbce8f5b48c30e7e7fd66b8f8a0bc62b69a549c00c2fbd1ec91e7732127752edf1cd3baa222fab6d06edf87bd006baa77658de8182bad6deed30e922778ff1e88c9708a55658d42eb54f2b14a9c419558a7416d5077b446d74f5d6a23eb3f873abbb55bb99902be0da99eea6ff61be2ccdd184507de3224e82238c194240d3982d528aaf064ef9ccb8e5ec53af39cf434dfa668790c2efd963533fc7fa6ac6bd173964bbdfa7040a1edbe1a76379bce6fbbcbf929bb4befaf8266fc3d995364a82d3ff56bbda4d1a3f2ee71f6e18fc1be73dc74e2d492597cedf05c7842e6f4fe2f09e950c771356eb7c5bb046c4519331b26c7b803e9ffebab8e8aa057aa309bfaadf5d930d0fbc544f2a796310ef136525ea658d23dff0219b571e186ab81238ea91ecfbc1056a92b2b67e00b25f2bd924f0417c0f58a3cb821f7e6d8cdafc0069fe543f04ee0482dd40c4ab718d2a30c3f623c24ad1d0cecd57c28636865fe5bfe0430834d7709371a622b6c9042f860f7863197d5c312149219d7fae0cd71d584aeef0423e2f4c249439f0bfe1b0e11f1c3b87576dd230648c3116c0 0x3629bafb2101a4b94adc2c5a101))))) (by decide +kernel)
theorem c337 : Covers s337 := fork s337 390534641373 (by decide +kernel) c338 c345
theorem c325 : Covers s325 := fork s325 252789513069 (by decide +kernel) c326 c337
theorem c319 : Covers s319 := fork s319 252789578589 (by decide +kernel) c320 c325
def s365 := a s364 390233241325
def s390 := b s364 390233241325
def s366 := a s365 238026086125
def s375 := b s365 238026086125
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c366 : Covers s366 := Rapid.close s366 (.cut 253091567453
(.win [488529464234830,0x5cbfdc4d934e,424880336569342,1601990071117,323934252221,293838785789,821950062027646,331875458182,1188930543990,1220307350581,473432431303,1146908860727,225732563653,313217843245918,0x9e4d2968b35e,71196436116318] 0xcb4518f0407dda75264cea7c27dd680e962686adb3c3ba8755e76742825768525ff46f3d504b135307e393fdd3ad3529375ec367d75c881e751706b2886c69f308fb75147c3ffff142a48089788743db436a6fc48d6aac9860fc80e37341e30027fc2091bae4fa50478330b8f0014381660070c2b9918b824f126f0aa1a48e62628c6f434d6a2c4dc0c5fc3101d43119c8216d08a100635 0xcef2556299d7166272395ccec6756c92c5b28dd721e3723b656ec6a3148646eed81c105)
(.cut 375234345691
(.cut 255238986605
(.win [0x5598bd3255ed8fa2ad0cfe,0x5f4c728305b384a8934d,0x29f32ebec275d3f46cbd,0x1c9c71c4112c07106177,0x6634ebc01317d5199c86,0x21cbcd38e12eaf747435,0x24fe029a6db5dc0d9ac7,0x3c44982bee1388106137,0x176bf026fd444c946cb5,0x16c0e555f65251946c35,0x1a9542ccce56f5c4a37b,0x1fcffb4183f393c4a374,0x2c9f79c351c668391c8b,0x4790de110055bc4237b] 0x52407e7409748fbb75d9570b85a02608bcbac6b9909fb55600324cac85da987ccf8a0f57749ab2dcb1ce7434217cb7988ca853923ecc6597bcb49ffc192b5f7bfac942b917e6cd474a5bb0ce4d823395216dd915a82e4ecfb91f54c31b80cd86ba2f9adf01bf16879ef3c2d22d6f785fbde944d69082914495fc1b01ada082d3bf9fc179c30b9c56a14bf2235612790b93e114b95baa419cb2c755677ec6a233c4f9d631499e078941df7ec0f72a7c3e7a6807a7567a94be5cdae91fb712266328459e86660691522a4930c7cf85168a7189ff78e9cf16b6e910e7032d422099d12d6794e6820d9f093ef5bdcdfbce7ef341e73c74a687988296e25f818f6f4d37c0bcd4c1953411a85f8e0ae966a5aea7d2dbaa082a4a4e804fffd81c4cae1ca8b756604c153ef85011fbdd94cfffd0c7b841b74d35260140832aa71fdc200af878e2e99da008b6c400cb3dc71639451b6f29b4ee05141f506a24fd2ca9380aba25cf4d9a0b93d1f4e2015b0211e7cade08f4862d28cc180d5449c306bd75ac3303b9e11141529fbbb2f2a4754042602ca2003ee7f78bdb8c6c3808a71a0b959998411f05e7f638f54109839bdda2a36445a1de6386dfafc28d119d4bedc3f9a1c5275c6326b700ffb167f6c018668efe825575bf3c404dca0ec0c1a51b10d3d461f3fba87cecb6d5377fd1be20c3719c1 0x46369be7efde43b15d1d8e3aa73af871655892497455ca52cefcab88d512556299d70b3c3a4f9a21025cdc91476966af61acb7c8391cae676326b68e13e12e88dc8ed95ba5fc380197ae6166b1caab7468107)
(.win [0x8e044b7a0819e8e,0x24e031b26c019e8e,0x3c20558aaa6883fe,0x940b137746cbd,0xb5fad06199c86,7739948499231031,0xd6e3e5f2d92c5,0x41d97311a2894cae,0xebe909c28b35d] 0x2c4e2ef3a9b9926649d9e3fb9de8eb7e3963301fc8e3f20e1888b4ecc094e18e610a2876c6a01a6adea86e3ed6df44c7076bc9d5bbe2508c5c806a0be82b8f75e5eb71af80bff7b555970ea66a88d730f9c3dc8c41775afaad3cd485bd4ebeaa690e4c04bb690e4c521aae232a04c2f6e91b61254580fe00ff7952e43cecfbfdea930dca98fa88de4a9784c755d75b07e9ab1ba4d33340c6875110981ad2f569d0a50e67d1985307c0d0e1a330921966fc6def2943402751a5a5f1b04c24f6979dfa8354a3cf79f6b514e0a35ea29bfed33838a7d04c0297305c8081e90e0e29d87be787b9bcf0d572955d4a4730802513ce144be9b85c89a77908e4904f116cbfefdab030afb89ab9c3f28a2fa50611219ceae24cf23178c81d0cc1 0))
(.cut 254971067243
(.win [0x7ce4c0ab7b2aa8934d,0x283a2809af00f46cbd,0x1e77cd82fb4e906177,0x4af8d5873061199c86,0x43f794cade4f706176,0x2930a7a2cbe2747435,0x9650b18f4e12d8ac5,0x546e5d9622be8d9ac7,0x47fd16abbdad906137,0x2eac3014596b946cb5,0x23186aad940f146c35,0x14a9b35df4bc455c82,0x34540f47430728a352,0xd8292637464ad9245,0x62cbba2168df44cbd,0x1233b048b47bf44cad] 0xe97e197ce021689e0381a64e05e61388fe884bf2dd2b9474bcc1f7a83ebd20383b9ee1125d7c8d748830ea880e05683957d8756aae535f239c2d2ce913461adf8140849388ce1ec14b5b554e11513796a1a1d145239b8e0dcdc2b3c0b5533c8f5ff22d6f2f936f46dfa5f137cf66f3b0813427be9d82caf0018885447c245e73fe3a84f4073411b7ff9581043e88b82495c169ba0ac39ab7c8a9fe7db99fbc4581c3e43d105dd7e3ebf92e77a0c7e0721f7f06deb5400c51e45b432326f0240360bc80e0a37eda2e363c3ce78d3d15d5d1ee9fc512e7a0931a7eb0fbda89e6b33dbd7c37b9d77c0788351a4705655c31408bb2b6eb8412e13f3d2a0e1dd27d0a092cc6217c4ea5617827d5cf7e99df581276f9405c2407505f5218dd8121c995b7d14e2cae81706bc0d315dcb202f9136651cffd52a9610883303aa49185128ad92fe3562569e0a286d0e7008bf9dc5dd8444cbad74d6f202018e9ca9a9c787fd4ce1251963e46cd7c39e655bd0569aec8cc127aa912769800ba68aab43b589e64b6f3ddfc98bfa1db07568c60889baaf570046b8d215a2618c2e15be 0x10c236b7efe0ec5747638f23a2a1581512492e8ab9584ece9f2a10e472b99d8c97c9e2c1c211b91db2b745a104)
(.win [8956296400497853,0x2a7d6a07199c86,0x2c45e0e8706176,0x3b13c76c0d9ac7,0x3dcec7a1106137,0xebfb15d946c35,0x2a47bf91a2894cae,0x3581550c28b35d,6729668078427266,0x2d5aba42a8a352,0xee8dbd52d9245] 0x16275a2812d5962c47b662077fe5e598e1661f02376f4e7b3a47fc9c32add9b2fb858cfa2e576954ca50f52ac872e2808eb27122d22a49e9f68207580b978398150dc4be15d42ca0c5235d9449d8f5474a2bafc206fc8b941af23510982b2d7793f34b7a5fdb413157d7ab41129e6b173cc5245bf2f809865411e6c1456cf267337b7b2d2da0a89372333c7fce4525fc7fc1dcd4daf1ba5b55b059e43ee45ba3cf7730a66154c8b7b196ce6d9893b4967f0fd03443760d4772152e26c5c1c4fffbd8de15af0d5614b071d62f5978ea1e6479597377c76dbdf603c9225181100c506e4d7045cf9e22a1aa262478b305f8552e5710e8c56c9c5840e4ce3ce142a01a1b24205517ef56584f58e740ba065917f88bda94e589ee09823cdf866b5b27618643055b916b5b27630b864fe18b06400c680c1e0d43 0)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c375 : Covers s375 := Rapid.close s375 (.cut 390229055195
(.cut 373351103325
(.win [0x6f4fe85b1934e,0x72329d271934e,496462022083582,6304583684941,5437181684925,0xa0372aa50637e,5424987085958,4164794212726,3942326498357,0x5220685899ace,0x2cd88dc3199ace,638146078009,740613582807934] 0x49e0feb2dd24a441f057d1f456185174e0244813e6b4334809da5404075c3bcdde322fd8fd51c23404ca4cbdfa5ecdb3894ef677b807106fe3850e291ef92241199cba4db81c0a1da25eeb0f28facf099cb9d8b732573da07ffa2451c89b021feab336b8821cb16667a19fb153cb9ba2637caa82d8e2483903bbe1134f8914088fa049e10390650938e87fe580a2e1386b24c3398132d7ad252295c22b0ca0955109b730f25574403670c252210d5dd6f44a02056c6d08d4bd06915a08a13083c 0x126632eda291b935b1dc8e5733b19055b654aef95d243d8dc8ed95bb46b7148646eed820105)
(.cut 254971067243
(.win [593989417334078,286742388511566,0x93099d75934e,22222476968958,716282565453,451069373629,245559725309,0x8c762b28637e,519197793414,207147262326,48147756085,506283934194382,97351508007630,517224184781518] 0x3bede9720027a86f6f5515ee8479e8cfe5f783dd1685b89004658bcba860352746d005a8322a3df38a667ed79c62f77dab8c3c07ca0c8b376a6dee1901869c0c1187004c50c4fe7e888af7105e2c0de12b35061a4ea28202c3be8100ac73ec5a48a576488ec03259845bd0877c515dc00bb8424b1900310750e7147543bf14471064ad9cc6ac002d300ca100633 0x245626aaa1a21de227bb32cf3331130cc40ca899a57a947568b2cc4cc3ccb4bc421561a21621de6aa81a185)
(.cut 238063827821
(.win [669149605426494,494395006227278,0x6e1765d10cfe,428954653517,574644317373,78390234365,0xd9b1ac00637e,359708073094,586342490486,133964002357,0x5d594e919ace,931447485602510] 0xc101280c44e88895447876d3e22a112c3a11a29fe158dc2f2def66f7038faf7a6898dae7198195c62bca0cb9c7326a16a6efc9c31720b35484bbb3a21e937e75baf32906db3c7b01c4e22702a72ca8723bbcf5e0d0461ac47a809a834d22043265a2323b235df8a559b01239268cf65c9580038821bc21047b007222159248370f8ddc0937e08c0f0631 0x19fd1caab8f5b062096592d71bbab8b91cae59240cea5db45237208f9249258eb94d1bb53b6c96241a2596c76aae442263723b656e85f5148646eed81c109)
(.win [0x76597194e4e8888753e,0x10df57623c5ce81934e,0x1667a6bdbb4fdd1934e,0x18808483d0ef8934d,0x29c8a57a5bb706cbd,0x2b37e56db00dd9c86,0x3023964c872246176,0x2d201eb90fd84819ace] 0x93403946190b4c69f8002692612af807851184957a55d1caccda712cc46c60d5973b0b6b7c10834b670609016e4c6c342af4a0d7e8ebe5e033c4ccb4ddebffa4acac28ebc6a2ba5edcc0aa5ca1aafb3fe8fbd98e1ff74fef59e54ccf87a1046fa71cb2f829cdb91a797ab8f83766fcc208b4b36b7ce8cef8dd9fdc138040413b04f6af0bb52a311c28e1ab151344589344f1274d9ac9482e999d7b8ff6d15a0a6b8a69e0e9bbd5169fc27170ad8b3a4ec0192b9e73e84c37077609f8ab08a100024798f41acfe72fa0935cecf4037c4391522dd3963c5030ea4d5edd9997393a38de9335ebaedf9e0c3e1dc217f2e2c0ee9d7a835bfa2e18a3932fc39d5a50de81a9253c71c44d45aca787d8396d1e3cbadce6d4563e2f73a8b899122eb1943192f61f9de13ea57930a2b784464112dbcafc7f11d95df09365d97a48bb1a1cb6557130a9953a8cdaa67a61bdfdf4174af1576f88bb6d9bc75f3f57bd201a9b89f52d1c418d999095af0c110ff61a0c30af3527782e05b7dc2f2ab881d44db827bc28efd3d87ab18aad4c9d6d9a54d596de7de20c291343 0x67c2b36da2496495c9298ae14fc503baba64d34ccb51213d0b53b6c96247effc374d11b91db2b7450104))))
(.cut 392414214875
(.cut 255243245275
(.win [0xa33b1738753e,0x3f3566a35934e,0x78b159d75934e,772447573218126,0x3b58212d883fe,0x63908aa6883fe,3290779915085,1120211856573,1881556389117,265326228237,312082456951,2723682032774,684903653750,2652415747385,2366194158281,969881183539,195722844803,2265473195147] 0x1e59449969cefea85e6b76f248aca9251422ed27f809c8cb846a8189c672cc9b151ac516535e494127a8456737ceb052d8dab615d5dd5f295ed43d7ebc36646aff26b0e19824adb56dabf04ed30f4b83d617662405519ec3ad81a44930cb57c34e4d3d2a07490eceb2eb71f530f5240dd710c3fa12e3ed4e6d709bf24aaacf16dc927ffc73b8344d543fe2040511099195047a295538916c3702c70081207b3 0x5ef4b5d655aaba438dcb222a5a9dde665c5594f310f30d3512e28fd89888976889989e71bc44443c4c4c4201a9de65d9e2626645bbaf10d12ef4f1300b7287788799897790898cc54c3c4b4bbc94a561a21621de6aa82218a)
(.win [0x6c3366a35934e,0x660159d75934e,0x68088aa6883fe,5693738619725,2174961872061,2052795141373,757232329079,4441903832198,190135165302,1956337444153,6225104833225,1400854308147,2451188587659,0x95f1c12d883fe] 0x1020fd7b9f2e2d6c2a8ac3bc1c560f550b53d2e4b45132418bb589acecfe703925d448a08d2b22c872986242938e204075efa393c83e4d720ace729a4adc244afe432a25b9c63d41af47bbc9f73d27febed10d90690bd15b7dbd47f2d2c695ce054eb992f0945e99538c281471634a1bee249e28335c7a9a7f28b53c867c5c611bac12384b95a4a0a8ece1152f6089d711ca120730 0x13dfd3153332ed0d101e92758867985c99b369b44443d4344ccb8171666a65a6165de04deb0eeb29354d0d24aed8978987897888f43e3c44443c4c4c42b7b9de65d9e2626648462f10d12ef4f13004b9a899a57a9475609514c34d344c3c34333fa1a21621de6aa82218c))
(.cut 390228532061
(.win [0xa13766a35934e,0x99497735934e,801031440405326,0x3a06212d883fe,1354236203853,1786518990013,176093662461,191607141133,1120292149895,928770974071,0xfbed059c86,786839921014,1505516873017,2537732803273,534655034675,476053232690046,0x72cf62b14237e,582991862918,99267649910,0xd2b7a3c183de] 0x4c7799b2ad2f62fdac26d3918acae49060efaf081f2d5b1950e4bacec0da7bf1f74d2eeb2b11ccb07dac43aa0b9a4c6b9a3fdf336e424d6abdb04c06bc209fdbed100a60a4e0d46d30527f3d2c81a6b70f7d59e7855eb9cc8a87a38f20db7f19ef2e7d2f6fc68b8689a4456dd68ada6f97c221af88a9e396d9da40218c62c08e6e7e61bea92fbb2a01c317404449425d6115b708556a72685c827fa80fe2a0ca1207b4 0x28770f36f330bad1036bf9788879978878cd9fbc44443c4c4c40978e22222261e5e241e0f11130d54d0ef204f577568979b897900bb4c54c3c4b4bbc961fa1a21621de6aa822188)
(.win [0xa2d766a35934e,0x776a6a35934e,465357411554126,0xd2646c319e8e,665213440918526,0x7728aa6883fe,424133553341,621243534589,402840679181,867810959735,391605755014,378549592438,564384074437,1129833063737,630960261833,456682923315,626129645085566,86805699718,347360731510,506444893944878,182883478713,443734916098] 0x2bd5df2f513a5ad3b2de21502d0645e0e383e7a1eabe8822546764beec1f73548fa327bc2b441aff77c1877be9d6ba137ae18a8b9c44d13424a0a75aea5fd4609af76bf6c0c4692807bc15fa4e7625e813873e57433e8a25e577a32ecc4825b92ac62b92fade275c3c9a1bc5b51233db058f9102429ac8120728 0x91e879b79985d68877525e221e65e21e063b78868977a78989dc9e21e25e29e61c4e777568979b8979d7421a21621de6aa81c186)))) (by decide +kernel)
theorem c365 : Covers s365 := fork s365 238026086125 (by decide +kernel) c366 c375
def s391 := a s390 238059116269
def s398 := b s390 238059116269
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c391 : Covers s391 := Rapid.close s391 (.cut 255239050973
(.cut 390530520795
(.win [0x605e020c8753e,0xa4cc7572c753e,438665720468302,0xe0aae85ad9e8e,0x6fb17927883fe,1343485381885,1742776890125,2813420921207,1311990112630,635766410953,1785077494529,466757810762510,465279929597] 0x1d94dccdfa96923b101eef82d262e173397bb044f81771beb5d651392a5760ac2f6eab747a36cf17048fc02bc1687e7b886c4581f5ab87c1c40ae176ea6f74f87ec6469bd5e2d0f7fa2825d3990829d3ed63b35e78c7838b5c2c34b71507177d9d72f8c2ca70691b3674121f7ae1faafc3c0019928210a09c98b9efa5165c850121a617fbbf8ac3744402a5f00290a54b49ac531f57f87a34e3874f093d3ef033ce323848372809c6524afbcd110aed08f130d958081207bb 0xc177a86969996878aecaa2622261e1ddc13d7865858977b9cb42a1e262225e5e231a898557bb75b899574222261aa9a1de41c186)
(.win [5741478471562558,0xccbdf572c753e,4840529277256702,0x4bbbf927883fe,3135353654525,1122492805901,819863329415,5243486364023,2588547062918,2371564102006,232119176905,607099357819678,2745341644001,1791895859969,0xfa44c1b303,1933875720971,4504533177091] 0x117332a3d0ecbe7d2b092acb605e14dc8d89e87307943b6df43cfc180f55279b3a21a2f7f8f30d59f84b1b14ef9f2867e7ea8d42d009b86f14ee21b69e38ce925ca3e86a6f2257a42099437e1a4ebcc7aa0bbe13a2f5a484ae8171e6b04598be09ab3e2424600b2cd201b28207a8c8517e1471b3f08819d361afd885f01c76d8ab0943f084d4361462b080eef0097201109e0818433c208f448ba2804ed1a040c2600a9fb82fa0418d5d1813b13a44d02284d9f51c2c8e07e79062378e865ffa1e1dd24a13083f 0x169de6dade2220da09e761e26a626565983ad6da2a2265a5e1c0fb9ea5d9aa56e22c8d35ea1a5a665a1e39a42a2622261e1ddc91766155eedd6e2647bc1e625a5e2266a5ebaa22261aa9a1de684ae1a21621de6aa85931e6a1e59ea261c2018b))
(.cut 390530520797
(.win [8087870644974910,0xdb627572c753e,0xa8fc685ad9e8e,6423177902005902,5339948181390334,0x9ff18940cfd,6849917416205,7166265418103,4126611366262,0x58afcdf650cee,2199658492690,3767829066525,799166198546,2833740008642,799747995368766,5449532411529,0xdcdf85271934e] 0x8f4f3622bf164879b811d3a1836936277ebaad0797a00754f2af2ee5e2648f1779ea4f1f67c4a3a7d7827ad055ed76c3f9caa645b5bf7512000d3e2b4e6823e6ead161e33a8da80e9c13a23f6e056e27104145014fe3ac5e2719428a0390199c90efe7ca2351180ab7020ee0a1497aaebd160059152186ec3d11cc17aa18fd434467000a1edc73c9fc06ead47904b6c08674e8116c75ae28d10033775211369d55a60c7c73e0ed38a1045401eb5f16563352ca140837 0x5e8de261e1daa6260469e8997a87797776894e9e1de21e21ea601dc97865858977b9c161d1e621a61e266a00d0187898889797882fabe6155eedd6e264508198a98789697794d0f61a21621de6aa824189)
(.win [0x571c7820c8753e,7059239775008062,0x2b86a8a52d9e8e,5960278897886206,20716950129917,1500227891981,0xec207546177,8037625782646,0xb4b9cdf650cee,0x7829020fd0cee,5358059057949,6660206693570,2258537385609,0xd3202599303,6488543834891] 0xc78a7f0298b8bd5b6a8a8a76adfaa21bccfc0c990b5a11bebebc72fa66cfc2bf9a1dcc59a2958ee7317676acc845a786f708f84a5021c2abcc5b9521ba84eaecda78e1067923f201d8c4346b8b93f349222080dc64c8ed376e0739d87eddc51458b0049b89acb19c7eff5b19f76d4d27061b03eaae2afe9533afe1498aa54a94a28e45d1864433c2188e84411648a9e49eaa3c6146007f00484fffc1891ad83311602ee83e88492d915bc2be08a1a3c33a0157e26f270d4d40559530bb554339879c10033678616b47062d81805560308a1408be 0xb0de9c6e4723d60fdc8ec8ac72dd0ac50b097fb3e5b01093b2aae4b7527bd6cd639556ed076d148646eed824106))) (by decide +kernel)
def s399 := a s398 238063826669
def s408 := b s398 238063826669
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c399 : Covers s399 := Rapid.close s399 (.cut 255239050973
(.cut 392682649307
(.win [408175401006398,493934513517886,65128427451710,493776992047950,0xc388aa6883fe,0x8f822b3883fe,54173633789,163361692295,48394953079,306546580614,387380249417,0x963aedd4f31e,506410110177,68078596865,48258903097,704856982524,123340422156] 0x46f0ffaf3fa5642e1ba7320bd0dd30de316bda565515d65abce3ad316293cd00b771081b00ba1f2006e03c0670183c049e3d2c6d9603dd812c600b1700858702cada43f5c8003e2108b348ed8257dc21f4e1930f381dd84145c400f698893143cf80180383705c839c650207182fb8023dd02d9e2037b202ce3029c3f9636130ad078015dc20c55c08b54c496d2ca98ae1055f6067d8208dc30aabc2883ec69f9e38ab7685798c531c10a03c08ce1c2ac9600c1006c1 0x4294a4ddb1dbb181a49658db6cdb95d91d8f2747d1247a4b4c70bc9612ff67cb522124b16ca3740a966b1caab74750ee8ea7a58c1a108)
(.win [4907102103958846,753006940812606,0xc71bbe4c8753e,0xa5af66a35934e,0x742a6a35934e,0x823fd7735934e,990678971686542,0x856562b1083fe,102321384637,6454975139069,2007756544647,1229452844166,67241431825470,4874320839497,0x88a5aedd4f31e,2362146360545,2051405574913,0xc0e620c3003fe,5301716533642238,0xfac22b1003fe] 0x1399da094f286250490fdeb8f0d53b365ba76b07b5d8cebfee9dbb31240a36f87522188ac16ae94c854b06147d4916b581e29c21c35ea4feedc17578c18e333d32621026700087f3039b6c8e0fa435ae320255081a326d6038f0c86a091b7ac308d5726a144f08051e83e8d0848d8208c4b40a2f5fa09082a96c0d8498fa1a08fc8a2209501805643b3134416b2c68dac6b608442358a0ca130830 0x1cb4f57247558f4ba1a49658db6ca3b15d91d8f274088d612ff67cb4721924b16ca37414e71b91db2b75c897148646eed8c71976cdc8eb7425f36491c8e49422109))
(.cut 253062142829
(.cut 392410020571
(.win [496151837832510,0x7327f81cc753e,0xaf4d033359e8e,149026794685,4247396814077,863242576247,290489998470,2664549417801,0x4b64527510cee,1717448012573,0x87670aadde00e83d2,0x3f2ef0c9883fe,0x73757133883fe,0x74b3e9bf9934e,0x54d1c3048753e,0xf379e06c39,323074741608078,359346838667] 0xaeba0705d3d6abe84ae795bfac9300ce679d67004ca0d028b8f6787f98b354f89edf14b7bf883ad9284536a20d5cded668aefa6225eef7c114f7d55d1d9fbf43d8024c1bb4f02d618cc5dba7c6f6caa3c68254392c2f7d432cd1c3188250d96acdfdd1c44ba123c75a634e36624f1f5928cfb545e645b693959690562dcac487083a4cc67b47b55a641bbac09c292a43b210094421a3380881207b3 0x6f0a61e2e5e619dddab2c3c3c4bbc44cb02e9787987998878976c4f51131112f0ee0d9262225e29de1ac34dd453accb273cd7a456877797798aa805474d1312eef132cbcf2221ea226561e00aa56bcd42dcbca2c7ec98557bb75b899aa6b0d10b10ef355449e5e6a1e59ea261c1e18d)
(.win [0xe5f4781cc753e,7523684050116238,1545170087101,9041116663037,1599605072247,636580371590,0x5bad62f887c3e,6941342794569,0x5cc8527510cee,3483245277981,0x14277d14f9e00e83d2,0x5d009a7c42c7312,7507117824574462,0x6635e9bf9934e,0x87c0bceb9934e,0x8578cda0c753e,0xa5f9c3048753e,131159583801,0x4a427a7510cee] 0x28effd2d88d21162e4953905189c76a61571a0c77e57887d9c178b26a86404ae524826377ac37034d7bdfbc1eceddf5426b216c4195e37e58d594137849fbd10e5ac8d4c6364e66daa3981b3c07a3b94a293965d7b0ea48297f58bdb7be67e325e32a58a330999462d0b7a7ae28b1c85a27b11070694e82eeef188d5f0a2f3309560c300e9b0343a2c95b700d7ca123818211210c03ce28a130830 0x1e0776a87877a9962381cc3c5cbcc33bb90a161e1e25de226580a828cb7170f34f46389d78798799887895e103d444c444bc3b832f662225e29de1ae1070d0eef2ef31550052698ca9ca5885733bbc4443d444cac3c05d46221e2dda6261d49fd30aaf76eb7132c7638688588779aaa100bbcd43cb3d44c38989e62221e21e22242218f))
(.win [0x4291bbdc8753e,0x8189b1738753e,4544401360057662,0xfc8497735934e,590426859213646,590482475425422,0x83fa46c319e8e,0x40d420c5883fe,0x558c212d883fe,884877847741,6135725690109,235552437005,1436298535287,1684526439558,472494024195134,4101688099657,0x71602a4250cee,1172635448093,0xb38218c63000e83d2,95256881654,3953897602054] 0xa26d8d8bbc66efbe5272a0496f5282418115303c79eaf61b5dbba7f36f53b57314cf5cf4a415bebdd3dba551f04808b45d3df0ed6b231702b70f598745ff6f73d7c7d17bb9ea91e2ead4cc2f18f44c98793bca16d48a2bc8f3490bbf58f67352e89fa8ae12b505a97b925c7ecf5e80954b53a2da0939bea8ed8c4501eaa1dd5339e8310dee932521095604e84638db803717345c8ffbd8fbdb692036e61ef5e1add1e051a4b318150051200261f108130839 0x23dea29d665939e6b4db1a1dde5de62aa0150a632a7296215cd239a221ea226561e07c4ab5e6a16e5e514ac92221e2dda6261d3b7e6155eedd6e2642f0a22261aa9a1de62c2e1a21621de6aa88cfde6a1e59ea261c2018a))) (by decide +kernel)
def s409 := a s408 373053307629
def s410 := b s408 373053307629
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c409 : Covers s409 := Rapid.close s409 (.win [32329693689150,358112321180494,0xd4da52d9e8e,0xa818a52d9e8e,493233496984830,337218212531454,136688210765,55913770173,632907653495,48100802061182,597584354438,5591294326,564627081927] 0xce2585adc01930c89b968c5d117a50bea8dbb0d9a7defd4b9ff9aca222a5df926441b2a040e386aea3a23ab4275faf09c0284fe8666e4f593e001b2fa3a9485b6b6ae063cc415ec41334216f205054834d75ccb60086191297a629362bbcc00e72c5e3b04b411176862f3a2bfff8e5a508a2c400041468f0115de71b4a44a0f062e 0x11f32473b5658e945d955725ba9d4d9ac72aadd3f98a4323776c28376cdc8eb7418105) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c410 : Covers s410 := Rapid.close s410 (.cut 373052783469
(.win [0x5efaf038753e,0x99846c319e8e,0xb9f612d883fe,161617022205,180238705015,0xdbaef88637e,4419772790,182975040199] 0x16fbbb3ac4f793d52e0455dcd2bfef9b31cd79e6dcd5716688e809fbb58e84eb1ebfa4ea0a8c74a0edc823479deb9989ca2152f025040e4b4ce30f40c88e873a90a4c4a0c1e4293c21018a5889ca0e16103e4317db29092873590e50946c322695f2817ffe55cb781470005c2002f3414dde018d418c0e062b 0x116b5e6a16e5e5165988878b76989876aa6155eedd6e26414183)
(.cut 253062666077
(.cut 373354773357
(.cut 392413755245
(.win [8143769492886350,8563298265043790,0xc3056b8890cfe,23127096595277,0x562298adb0637e,37627601722502,30395401527670,0xdfd773c7435,0xc4e960d8ac5,46920901882167,6685055617735,0xc87c59c7c35,5486032552645,18488071097523,3224398525187,9289437874423,25643658572551,0x8b25c40ce483fe,0x6ac7a513f883fe] 0x180d0373198ab0d87cd6631ca6b37623af16a23de948ff4c3da98ca883dd95813932e780c249ec039ad7115a2fd7a1a10a17d50830d89bdc4a1a416379f7f1494ac4321c297f3171b925817694e1e460d0893ef31610ff29c3d314fc498b4c8056d65f0f21793508a646d7123578d9eea675fc97023f483706cec4e8676c107fa073adbbe89ef1e8476293dcac8c57d2947197e90146eb0e034f2b680756c2e09880c8dde3304128d8dbddcd1043c49410c160932 0xa553cc44444c443c84e34b83566ac6b879cbbfef3110ef33111079b9a2219a25a226a4a1b4d34cc34cbcb44007e77aaa996a8977641d5f2f132f32f0ef0075f61d565ab5e24e829d55ab2bbd34b4d38bb6d989a87986977852f530f74f0ecf31524d1a5e61e25de9e65c54a9cc2abddbadc4c8af78888986aa687791461d0ef10f3312ef2bd3ea1a21621de6aa826190)
(.win [0x5a4e7b430491270678ce483fe,0x15b8996a15ef8299d08934d,0x4dabc7396894c1120adb0637e,0x30ead395958883826ad9c86,0x1a80e694533140f868d8ac5,0x67dae92d48927082ac87137,0x3cd437a4fd6ab7a6958ac7,0x7643310e0cd4a9c73c7c35,0x3dfa96a8bcb0f0ea2210cb3,0x1cdcb92803732a09400f303,0x442e6e5cf6ff096ba8f307] 0x1be0c93ff04eb3d8ac2faf2c7d480eab1675044ec6ad29dfced949078c7cff4881bcc5ab494a19832558987623c4e1e7ddf7b08fa45f9369ba2d787c76996fb65b01f8dab02348e44c61769efad37e9d13fc387cea8d62dc85555e3e6d4a6afd1c1c62894c5cd8e65028d8a288b338189bffa09b08a99a12d81eb787ed4fc0efcaa843fc62c3ff58afb44bfcf06c4b96114af355154ecaf94c368c2ac1841a57aa2590d3d472d11f9477b57ae67e024be253e042f6b3e86a45df7e4c6efec754f2204627304e7d139d38e50f060759588cf12b9922a57aad69c04fad368c38fef390f3981f259e81465ef21ace2bdd3aa09039180c7f80e35942207bc57d9113328e5b2663b9a899167115a50e351aad341ad7a3d92ba3b75dd03da57d65e65bbfd11940bb2c35774765da081da8bb5403278603c500410cb7051c0fbdcdbbabf5a6e4038d87172878c656dbd646878a4c7127dfd0b7f880d0bf9d4d6a2c9f3dbc723830212cd038ad6eb328639acd2e926c5916fbb32c16e4541c6f1fa667652d0a72beab2b92cee1cb82e7aea6f2566a1c5ef3abcd4eecbf3b2c8e181506870eff0cda56d671ac6a62872ef08dc08ef6c6fd880e6638c50dcfb6f7c10481971ae5103a5a03ee23f222d7d837cd8bd6d4ece2f4b3b16bdf4e4ad6b1636b57ddad02dabc5d62b87121f4cd39a71460a2cdeae201d4af11ed0af5bbe02d40965d25b112c38318aa91fd02ce7ecb3868b925eaa3438727029289f8a58a60731d85645600d516861f30cca2e965d2dda904c5044edea37e36cf13f58566199796f5a2e5ae317d0c7ef1d2192be7064a159f5859988d91811557571ad298b3cfc0aa431fd25752f0c3102875dae277dfdfb7b5240300660ec7f45bc08eec2df3670a2a54605db518c94f248574803af8f2eadc88116208b69fee9790df99996267e5d5e3d0f59b608c411f4b 0x5ffe2f1981304ee2e0d59ab1ae1e79c89ddc27d4fa8c1e6221de6622204feafc76d2b14741e61e25de9e65c80183))
(.cut 253091567451
(.win [0x6bb08d61dfe0934d,0x6aca89facc506cbd,0x88cad7d35cdd9c86,0x4e41e52fb0858ac5,0x113a0065b18a87137,0x8c2f533c972c7c35,0x7000982ed9d10cb3,0xeece4b4cfd8f303,0x1c71ffa82d108934a] 0x38af1a668f97af95692df9bb6c315d5b5ab0e8d2751d0d16d1779a3ee5ecc919b5fae0e6f8825a83644cf5a2bb1934b583c38bbe8e6bf1d23bcf560ef63dee4e2d946e9211d9475300216e90bd7e9c36e4be8870352b9bfd832942708e44d306a6bef1b231bcb4e0183cb868225491e0bfd724d07699657627bda933f844220684a7483cfdd11951f7fb2e490406fa20b96060a9a062dbe10c6b7a7b0321f3d99fc077fcdcbc1f884a971f1c8885eab561a99497040499916a40d197822f09acb3b4dfc7b67fd7e78310f5a083f581bf8d51d723f67cb3d700839205e864fb6ea09126cf8ee058b3801a53ef13f035e6bcdbafa078821c9b0f49151924a93eb4602f34ffa066f60df98868ca18ca83be3f27bf4939e17e2e08a7b0220a89459a62cf98b80440c1a549fe893c809ed53b1df831fadc9df0b3e2b142df4a6143e4051eca794df2eba26006c895e03628aaee36dfecc8af316e6318d4841bc94bf2238d66dd84e84c27123e 0x36f7cc6c4965aec875904a101)
(.win [0x47edda71527478ce483fe,0x28391d4f65880adc083fe,0x47420767ef0ca48934d,0x2706879e18d9619a87,0x1bf09ba56f8f71d9c86,0xab970c6313cbad8ac5,0x4bfbc455dd0d1707137,0xec868b83d026547c35,0x1137920a96b54f90cb3,0x1459f12211147e8b34b,0xd5a737717492390cbb] 0x214ea034f8907921c3db1238b51c7a6e442cf5e6ecdc580a0250b70dca32d52f6504d011469c66f877d30f13e4fc42b17c62063d5a32bdc25dd88babf1eaddb8e937a3e9caf616aa1ddf23d5f8891ed1153659b5f424daa96579761f079d095feea49e4c5b3f8959c982d87aff90a9c06127af7ee852c111749ed6cc0b403971e2a404968bf22ca510bd4c64159bc33d44a9a9292087a545d396c35458250699c61f4d72bf8ec486f359d6e7097b9dcad160cd658b063f46c6efb3056269a424bea7c8b77f4994b0a37560790810cf675a464cf7eb05d92b36f5a83054a79867dff72f8fae531c274220429ef4b32ad4e42ac544eff58fdc3c182d3013b88bc5a99dd05b56dfdb5e0f9f905a48988c2d460d30a57fd1c7710e0fa0735601f7134fd860c8e11a968d0e1542f836083f2c0d93c014e4a4e9b3642d5fda5a861798ca32e890a9c391726ed6e1ed03f4696f78bccc3c7aaf53024b31cbb9b436c5df1e1de261715f7db7a7793484e5c7b8dc0092f7f3fdad7683c21b7e32e5c42a830ed1c5c93cf539e36dd99c00287519bfb3714443c4176cb0f995a36ce2a2b4e315d4aabcea54f1e20860e1856638528f0c7adb3b601104a09ee6aaa0000202b65b5798c311741 0x36392bc510f8596bb21d645cd347a80620e49ab9d3685e102)))
(.cut 238026086237
(.cut 390534708061
(.win [0x45a869294753e,565725562508110,693533971277,2296807224077,66970044097406,0xb58b2db0637e,5441902189702,7007084241270,3517842295493,8384973664567,1478312168135,5636485315637,1183539334323,2014587980023,342660018951,7437045326971902,0xb4d4d2dc083fe,0x664ece581934e,0x9e99a97c1934e,0xde14d40ad0cfe,0x4501c060483fe] 0x3497c76e4e609bb96c4ae2bac6c6e63742b4c8f0018bd7d8f574eb6fbcd40ecfb1f8e514297b65929cfb2ad9784fac14f62ccf02cec66f5fbe687c6b3d6961bc8347c96eac4bfd547a2751fa8d3bcb4acfadd62b193f9392f89f9eb487a35e0e624e84f3bae4412349e871d0a2a8aebb63463776b83c3ba99bf22f060b6037878e539d2110ccbda8f013c2042099d16d1d242426cf42b0001db901d464cc8c3cef17dbc03694218140043e1787596508a1307b6 0x33c25e62219e5e61dc611d65d661de672d6c3de1e25dea9e1a4b0f2626221a25e25c78d2a95aa66a1e11a74a2626a1e61a5de0505a1ee9e1d9e62a5527de61e25de9e65c3cfdd6a69a5a95664455e25e25e2e5dda07125e15e5a6a221e44a596a9e299e62662107a6155eedd6e2653ef61a21621de6aa82018e)
(.win [0x2558fac5bae8cc388934d,0x18b260180812212e59c86,0x2b4de69b9020ceb0c6176,0x208210b27d92eaff47435,0x1169fb92d906202587137,0x2c187854262a261cc7c35,0x22a5dd54c89fd5a010cb3] 0x46b89aa8511e30cc564f5f93d33aa2811a2b412a1f6664c38dd9853b406cda89f70d2ea7e0e6d9804d2e62937d482124091bb1e09f1cc2c08c537cc3c000f4e9e7270170fa2ef9f0a2b246e60263b778ca4ddb5cd9aa07dc22a866417ef8b2a5a28fc5b7231b9bf8e52019668f3d54973e741024f1650afac505d8641069ae5949ea12781f792edad73407b77af8c77346321bf83c74f999308d8032820b50b18dd38a3629297edad1c443f84db28c3a4aae993889ac6949d5d88824712b725c64a995d88d7c036f0854dece33e935023606d4848bb5eeeadf8e9f0160f35ebb3fe25a049d578b585b8b1a62f777a79380fa5c48a7dc86ad62a5e6cae1ccfe4d45e66808908ae33685944e25850ba5b1d868481ec4bcab25885d7be874fb06ee38ab74e1649ed93553ecbc511050fee5d823dffe1c8317771e94391d9d605a0de4d76e2b247b3395b1249cf791478fec33c4b15d8d5cb9f93072b60273ede4aed095a1273a8e12fa78b19353aef8e8f04472d93cc34d94e0cfec546a51a314a08836b7755bd0b0ccd50c5a1111d6670409e8131a1ec720516b21a24ddbeb0d4b8024d07baeb3557bd8aebad4fbba013f067a9595cf421c0eba32cd9a6a6238b471891136f006f1d09850ae80f651c6145b0c1357d04153d5d34e2e5d824d15f1c8d0a57da222ad4eae16772c92ea5a0bee1d8d9c1197a96c39ab81dcb2d3f094e50e8f7e11f6ef781e110e6a142190caf4317d628c3a3ccded4566a0bec5bfa9462daf68a391b45 0x364126d48a77425e62219e5e61e1ad3fd0ad5fb43acbacc3bcce5d0bec0bbaba21c886878b7789890904e65afcf938f0f12ef54f0d2700e21f40ce972622a62e525dac6e185))
(.cut 390266795739
(.win [25486734496590,378817818497870,19754919236430,295698851536526,0x7fc0860483fe,0xcd4f860483fe,369995846477,100322774269,163675960077,268031597702,39592948789,163298704437,58839106245] 0x2e36d3ee7fddcfdfd4c219c5b46c49f71a9717f299f75442b18e8e2c538003b2edfc3d9c6182fd21ae8c7399c3e28712b6211a7cf5d7a7f25316f2810caee868d584090fe7d14071f89a2f2c8baace272effa864780c82d1521430503325165410210217ac5205d811e4d0242721caf4286c83060642b41ce0b231550a112359604c0f062f 0x3807988956ac58773053115317292ed7b161ee9e1d9e62a57a3cc3c4bbd3ccb89dad79a85b9794531f30aaf76eb713222a62a61e25a5de416187)
(.cut 255243245277
(.win [527847835337726,7779951771681790,972295478215678,2220128244557,0x9a5a0700cfd,2557036262157,1203857547639,5636677540998,2104831795574,1302123540791,1991306218183,1606541738693,1412490392323,8224545330197822,0x72c6d5178753e,724262394334462,0xadd7dfc45934e,4570601289519950] 0x6dc9bb21d043f2f8cc70810ee44692d68f175dc42b32d96ccf841d143ca6f4ac67aca20970b043fa41918f4832cbf591b3d582ac0a587705e7ce0ee01a3b80854d8a68bda0913e9176e223fc65574e9043dfc04810308e8e22893d03d2327301ba798604620c28f5683252e14080818410282b29ec01741a810982e6165132e4c6627c32e221cd78790b4440e26808ce360974a820c13082e 0xcc2db057257ad2c61339dd268eb29d96b18fcc54d3cbbc3337f358978b9899666727aaf090f4b3517500ae2626265dde261955e4b3c33e32d44de1dd78767977979b903fb0cf0ef50d5116d1c1e62255ab161dc7a73cabb1d4c544f1f879a9bc87b866545dd130aaf76eb713353d5e625a5e2266a41e18e)
(.cut 373321226989
(.win [0xda40dcb1c753e,4965690491041086,600187149776190,0xe497694b883fe,4881238092186622,4364682433357,0xc06778c0cfd,458729036423,0x5d67af60637e,7797026430086,1131398586742,4309855339205,2349154497287,6602932461060,2161809093395,398987162397,4251747159203,442920340717] 0xaf0909dbfd8dee888a0f308ac87f26459496bacf898a70abaeb962b8f1c039ef04d603f16df5d6a9098488937d7c3cee1f76f395bc4145b1b97f7ea9393fda4ca881bebf2f00c5ca2f1c4db3cdbad728ba61024907acfb1cde92108b796ebb907867ef4445fd0c6a77d7a4016ed902448a4d9ff57fb0e7e0841e30765df57b502bd260a7a7d321059ab7b8a0d1e42074e024e514d10597c00f2c08689c80cf0683b3351089e0351664053d01096a3430ba5534a1307b8 0x3a131e21da1de266e9021d999d5da2a2b2184fa59e19f196a26d4c99e1d9e5de5e6e51a59a19e25e2626a5438de62255ab161dc2e42a95aa66a1e1182dd6a191e2d5ea2284f7eb5e6a16e5e5144e06221e2dda6261c199a6155eedd6e26464fde625a5e2266a451b2222a2225e5e25f61e1a21621de6aa82018e)
(.cut 235912149853
(.win [0x5e30192e0753e,0x78e810dd883fe,747947433690110,351367789577214,512056136525,1689693719805,1601994595462,0xebcbc86176,275079265333,539951727301,635116778247,404436655620,155632335645,453455182615,1765531258019,937491591697230,0x3a62653cd934e] 0xd0aee12f519add2a0d30089e9d1a4b417b3cc35ca4b858f82a2127a333e72bb44444df9e7ae4395356072224fd6492bde579b87af74d8d3479944021236b0423ce431d2203d907002ace083b8e8111d29ac2dc5350b08788d6f3d0c934048de40736020cc6003104284660875a2229c4a0c3ac2108c7800692c027a78b14042829f067c0a20c12072b 0xad5ab68c99a966353f31e9a1e1a6de6609d09b9aca9a96539bdf1e21da1de266e9c30967867c65a89b4fe9a19e25e2626a4557867877a86a88b73e9e62255ab161dc4269a9bc87b86654316e626a1e61a5de02ab75a9a696a559908a26155eedd6e2641c18c)
(.win [0x586908218753e,6977919865877822,0x84ea86f6d934e,7842546211914750,7645284052009982,0x2782586f6083fe,8496347910989,21825911786749,22307889323142,5894242860085,5674096493253,3982507968759,4753367560967,8647993040388,5792102637940,0xa67dd9d0ca3,3134529794845,0xd9e34c54d934e,0x2a041653cd934e,0x24088382187d3e] 0xd1785874ce2af0d86b26423011d5f449e9b11574c4fdf10e7bae85bfbed3e1c76ee7097d6208e7533d08d18d99391e7b5b79efdc552dc3c02b6a5b2b5d356bf2725fd62f9c909ab80e9ba3885876943f3902051d28854d02c644a2212c528944e4d7e5c743a0b2cf23838ddba6fc1ebd988b1409cb65c04b9c1087b48e1a117c83142a2404b4acea23c84102a014e50a285eab5de9870a1460a94961cf86fb4003c82967ffa47144250c150931 0x16decd3be5b5d3c1c2a81aa2a22661a1de04b015151358cb2ab09990ab68c99a9663565803d343c34dbccc5c401e21da1de266e886b8ccceaed151591c89a967867c65a89b2c9e3cc44ab562c3b87f8a6a6f21ee199502218a)))))))) (by decide +kernel)
theorem c408 : Covers s408 := fork s408 373053307629 (by decide +kernel) c409 c410
theorem c398 : Covers s398 := fork s398 238063826669 (by decide +kernel) c399 c408
theorem c390 : Covers s390 := fork s390 238059116269 (by decide +kernel) c391 c398
theorem c364 : Covers s364 := fork s364 390233241325 (by decide +kernel) c365 c390
theorem c318 : Covers s318 := fork s318 238059632365 (by decide +kernel) c319 c364
def s434 := a s433 390232725229
def s457 := b s433 390232725229
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c434 : Covers s434 := Rapid.close s434 (.cut 390266272603
(.cut 390233176795
(.win [0x9fc188e9934e,37859006976846,96733550449486,29413433478398,10277358845,34464312958094,0x8d6d01b59ace,0x2e4f1c40870c8c] 0xb89efacaa5135b753c97082259e338ae1fa436bf255e59b2a56e812fcf088a25081445069960467aa71e209a184cd79f539d00445b38bddf2332f837a99181183fcbbeabc23cc884b60ad8c87dc1431438f1fbbca5af523a52361c4cf4e9b6005d32074024042496a1a611c9f1428521b3010ba618888ac80f05ae 0x376bb23d147203c916b5b6fd601b6471a925951cb648dc92458ecb9b91d7259d6491c8e49414106)
(.cut 238059116269
(.cut 390266795739
(.win [317808348074830,0xa17ed271934e,0x8699d271934e,0x7b44df890cfe,15269629181,22008623885,58615523992958,0x9b25a5159c8e,0x8e6b0c759c8e,143346918707,115940287353,345845891440142] 0x66b3eb5f005c1252712661367a383d0bf8c05cee33630bd5af3b46e6ab4afd0033e6910c7944e0a136aff5f302ecaff2d114d17c36afdaed453404c24fe4b1f361d11eb09eae371440159802da3067f8a3d8d52e9e2953e1d7a0057a85286228028061ac4dd0f65941b173156de12dc4038bc08bd904a0e052d 0x69b6cb1a6b582f3246ec4edb5286bb23d14720a6d8f577289d75e96c91b92494ab6491c8e49418106)
(.win [0x8b98f5728753e,0x9cbbe85b1934e,0x3e66fafb90cfe,5198644810573,5763151695101,151557567245,313806578039,0x653d3d2159c8e,837322827065,3637077370163,3897511742601,1577797837689,2035991994745,6747588238852,1322764231540,2700074049908] 0x7ed452ccd8df055bd70d22a1bff22d40f881c76d2a5d611ad96c084f77841499da2f4074bc12766c441fdf7b1e814fca2b0b73cfcb72347ca4ba2eb5fdbe098d980de71dabcdf32f46ea9e3504b43ebb0fa9304b1c768e0b7eb1e30f7a0d74f3af961baa85aecad5fe22f2bbf332fd0f2af9d2b8dcf02839d5fe90c508c61e1f18a054004ae403418022d5e18b7da0da44546c0334348a732898787c65f036523dc333ad20a1207b4 0x1d57236eb96392a96f596c96c89c4c5f96c6ddcf2808c76556e4a9b041a6466c7338de90cc91c763ae597d092376276dabfeb66b2c71b8c92b2bb23d1472178458f577289d0e3c48b5adb7ea0a6565cdc8eb902010c))
(.cut 255239050973
(.win [0x3edcab85b1934e,6536832086020942,0x72b2e85b1934e,589615880052366,5562715250131966,28990649176909,6477716393213,6153028344455,9213137150327,0xac28da5159c8e,0x94f634df759c8e,8457662260087,3402311689529,9638534548169,0x92b59e46533,8514814446279,633699860017950,18707134876897,3928744850177] 0x3b5929d9e9a3ce2fc611e727bc24401b72018cd19e3469041a28a9595d6135099d0a0cbe5e893006ee7b69a431160372a5766644bcfdb6f28a1fd76c1343bd58d14f75312249971a58274064790d5a964daf6c01f3ee350a8187345db1de8d0bf2117785aefd04e770aa206efda52e7d46005450846eea78065072c782c889b461e91b2eb9fb5b993e2973f6f2b4f69c2b52435ee6efb2cc82b991006966520e895e57864ac7efc47e6ccc13046e8d3532a1508b4 0x36f8ef58ea76e8c8f38714765b6487a4d472396cae40c73ecaadc95362ac7b2336399c6f0c5f92376276db082dd7647a28e411c0122d6b6dfa84e8562d25a63d424109)
(.win [0x3de77df610cfe,3574510162765,1562771197181,1393835663735,0x88ff5a5159c8e,0x63d7cdf759c8e,602905273207,3566098287305,720180634931,0xece3d18c89,1205541823353,396775682359,717331729095,840157993095,529813733444846,795023248621,0x94d85271934e,0x8aff505b1934e] 0x253aec7d80a41518221041b58240e32c424e1ce042fd5ed929abdd45f922bc55be18616baae9dd70a8d33674c1a98bee7ff5a24f159dd70463395cf42ed29965553183f04552032f696629647086456393390a09e0e054b239d1dcf00472e71f035e602180851a9c00c487421718a007f326f7fffe0c14b86750cd85cb2851026214ef40c1f5463412c04023cb9270ca758b400c12072f 0x8b9491b56d91c1ce4e376379d850f259a58e471c76fcf58ea76e8c767d955b92a6c5ae52336399c6fc1bc91bb13b6d060166b2c71b8d3f2d7647a28e4042d63d5dca27440c245ad6dbf507dd65cdc8eb901e10c))))
(.cut 373086862043
(.win [64734394086718,0x68d917019e8e,91707639139582,84918911438078,39281791821,39153890061,0x613059219c8e,17651756213,21579752308] 0x1e908d99288cd9c1b5978c98ad5e830786e9fcd90a2e4e1a753f83ac7a11e5dbb056a05963d853a7c21be47fcdb2192e400fca5a7ea44ec1fa5d8bb5745256260e8e98fd504f84533d1f94bb27050936d0ed03621aa7c70984ee2e6099546f1b598cd285913f2325f9cb83d4d78caca57ff8480c04b1 0x40a79cb4a976565cba222221dea21dc14182)
(.cut 254937061099
(.cut 373355363037
(.win [0xb48893d730753e,0x89dc0350934d,29204639935677,59431735106247,38769547647685,19552428125365,0x6ba5de151c8c,76923463295868,50050922771202,66595242970322,82854132870197] 0x16b4c75b5baecabbb3cbc9a3345365ab60773270229e03c0b2a2034df79fa39695c0f47b1e3f86e1b6cd78b5a9d7a5d8551f3fb3fe490608ead3517cc2ade0afb35f56a916ea437eac50a1bd09c13bd969e63d6a1009baf5b0deec6baebda9239ac71cc3d23beedd93014fd1d8c8ef8eadc6258ccaa39c5636de93b4993989e69b78dc550d71b29f5e23bfd325c76b3eb219901e72f5f9204743174196acf8612a85d122535762c59d50418dbab48f0bffad3ae2c1e71101bc116acf940f9fff62e2c1e18c1709b5 0)
(.win [0x63ae4298934d,0xd3bd3e06cbd,37630693448391,0xe7a922c6137,50567859215500,58472939676540,0xa69c720f302,44821474774226,60567623593013] 0x2c9ba528f8b0c907977f08dadf981940a061e0e4fe62c87a9af0cc7ebf1471e6fd5e5b3e109e26bff57a9f920aa10592a4acb044e348206dbb73735bb10106b99d36fe5dc2c4b18c31df4a6ca9bf7d312f3cf4b964afcbe45aabed833006df470ee3bafd8a4e264c2361d92da5a4c530a9e61f5dc87146f30fa498be4ea2a46438067270ed779b3d0aafa3a74edb0e9510a0aef8d8db8bcfc09d85ce0cc052c31c989e25c1a0c5378bf82507e31cc417eb81666d01a2bd6f4c1509b4 0))
(.cut 238059117419
(.cut 253091567453
(.win [0x72d03a2ad0cfe,6421005767501,687821057213,340543933693,531492045954190,224103261047,2655415460151,556084075205,306330234037,2099688793141,83333812642686,5074022374540,3306100908924] 0x2a79951cf169f9922c361ed9d5726c444cf3b256de7c68cf7420f11b0a72c809ee548e5e2c23635053a00ec39bbddb1482687c278820ffab548b0f77961b4a9b21961c3626aa4919f975b0c69fa9d11ed29da49e63fd75c5f97686f136d47d06bd179caea990229819e155b3b72318f7e57471e14666a52302531fa5d2f2e159edfb53f18d27664972428f9d9d010f8c063d9e20190089d618424d2436dc1428c1207b4 0xb9978767888a9986ab590f33512f0cd0e1d2a1e2222a5a5e261e2ccdd3c33b4ccc82bb8986c433e3a580ddeceeaf135530f0b9ba22229a5e1da21fdfcbccc44cb44449b9299989977778981e3730f52f34d0cf2014661aa226561ea41e18b)
(.win [374224518673726,0xb3b63a2ad0cfe,9337160373069,609603579069,665191451901,0x536afa2999c8e,659329409911,3547132879159,1782372735685,595535883445,4192176727093,699747518964606,8852125588620,4247436944252,772987204445] 0xf3e22eb2f9e5b75bb7408c62acb77fef202247cf900925b471d2820b2ef2975329aeecb7c5c53862d337a1b4577c36cdf73ffb86a4f4c7395feabb46e10d2daec0cc8a09d8035fc6075cf22bac5be6ed5c87183e59a6daae5505f03db4113d19ef8d1d14d81fd67d960da706a07eff6b36331c8094aa40eff172d75566d32733ca33750aa87604304ecc8dc0077e2d8b819ead4690a3000236f1139ac791156095c21099e2c495a48213c1030c120837 0x879cc3ccd44bc33439c60666e9e19da666402e3130d8867c74b064578888a6978768850d04bccc44cb44448fea6666265ddde26022186))
(.cut 235643788123
(.win [36872017442110,0xa343a2ad0cfe,2221853152077,443980999869,58426658045,356394819230862,588445672311,64150936261,79502273717,1185288578101,0x642aaa4ce37e,2113917492364,372931847036] 0xf767c4385fe635d2b1ff488328b51470c04cf542be4b638d1364e90ef926fbbb05f0a5ca3b0b866bd7ed0fba342b2bd48464251ecb36566b1daba9a4c7b70abb7d6e064c5e3809f794c7c7490c6148dd14ccac02030014588abde03046df7e9880ce0caffbd5e0232a5d59b90b854041d9ef016724011798ce83be6a57a647050d9dac93b99422d82483d00a1006b0 0x35070eef0f313110e7568ba98a5669ab905944c36219f1d2c018d9dd5e26aa61e240d11114d2f0ed11be497998899688890aecc3d4bcd3433c80e261aa226561ea41a188)
(.win [0xc6e8748ef80753e,0xa2a896aaa75934e,0x2a10bd1a2ad0cfe,572614783570765,71418449783997,0x31a0848ef80653e,334024374590149,0x6a040a346cb5,0x674527ecd1c8c,580430151050108] 0x209ee289348eea35e07c81d40f5b4a7f9500b7cfa3a740b94358673786fd9e5e93001f18f8f6b8c31cb60ff75edfda3197c4d077372c7aec360045a5e54e04a77fcbc7d58cb3168a4567429302d47371c25e66240d0d7fff73c8943af06ed9c5a039e37011189089c283302fc979fa93fb34a856ef669862e9c4c245ed058c72c369235e76844b0522c8bb0e903f947b4c11a1156ee57e0b3dac51f83955e4be3c8d03076240911462917535dad570bb7096dddc7c328bf51958c98eab93b9050176f133fb231c8a73c0d00718103f21665a2335c602e661880eea87b0236b257e84c1b0bb6 0)))))) (by decide +kernel)
def s458 := a s457 238059116269
def s483 := b s457 238059116269
def s459 := a s458 235609709421
def s462 := b s458 235609709421
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c459 : Covers s459 := Rapid.close s459 (.cut 375502845659
(.win [0x514b48488753e,0xa7e4aa08753e,430332655541902,0x6424cde119e8e,439381431117,2826149825789,420900827917,1423574065527,22870897722366,0x6555ed0e85900cf5,51145352052,0xf75fddd7400e02f5,0xf955c00374,916386797128958,0x1d0f247d5057dfc05,0xe00d2dad934e,284196395127630,3932519430] 0x15d138edf8f78a3513d6fc6f6688a25ce0dc7abd2a2c9c4f36d5281108d8a1bec50b9ccdb80e05d086d2a084198e39508788ae1a58c4bc0f2fbc033e03138a82d236687c8743e85078c154a2bc46593855192f8107e52a190540db30ddeba81824d526d4683728e753156f55b22bc72e7d0f1c23b61817756fce7e3db187610c149db79beadb08da2e42bccd029af0423a485331808110733 0x43ec91cb13934046595e6ed715caee0e34e372dd8c452472c9239244a0492476b8e52a88b35b258da605c55371dceb7420107)
(.win [0x928748488753e,48641490095358,815558071117,3609960385789,992374747917,879625265527,333028129796,0x1db5ad3ce85900cf5,0x8cd2dfae859004f5,901880843401,308046472052,0x5350299a2e3c1af5aafe0da02f5,916390832873102,0x659a9a1119e8e,651816811695358,0x49e99fe38a87f6cb3d52dfc05,675920779706878] 0x243aa924999bc824719438e4393a05bfc806eb25c482637338c9e3186f4213d82670fae7294e46a7ec172179f9f42919105b6ea9af5bccf287b3feb94bf4861877d24f5c8e5861bec5c652276e4a9a0f26c744303ce66da2487ec33d0277f694b114b5064106a27a4ac80e1f98a24f010713489c566b669d64848b9c5c604aeea28fc48df0d27149481106af 0x20b189bcf471b8171b2472c4e4d0149a579bb5c57025a4ba48d575a614071a71b96ec376f2396491c9238c24923b5c72946659ad92c6d309afaa492d755802af65cdc8eb902010a)) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c462 : Covers s462 := Rapid.close s462 (.cut 238026086125
(.win [90110636881214,0xee33bed8753e,766815347477758,714528812221,1590063067917,1268778033527,0x5d7dade119c8e,0x5a2b1bee0713e,578081022841,433876728844,812647473463,511183711413] 0x4b338702c0efbc529327bd6d12898b0e5d1d2c519080c24d1e9de90024796d86a9024eba9079c5857a3172c7e35a4eab0a4895213022a13c1d30a1c0db195029ae602cd90c22fd12329c4140fcd22942053980b11a2188380cf8904274c0684d8c0d95a10303631d821226079fda2374e106ea002ba744249b9aa144c1503c6cb48e00415e3ca1206ad 0x22992eb337a368258ebaea71fb46952e92355d6bc7ee34e372dda6372491dae395c8b66b64b1b4d94554925aeab01a107)
(.cut 390232718173
(.cut 390497426139
(.cut 392380734299
(.win [0xe5511bf9934e,876663051085,5331600280829,2126868181773,3506782364023,593732330359,409502322377,441958294393,1118104978428,126877459763,5757021484321,0x41fbc1e399b4e,821983937332222,4615327616704142] 0x348baef40da167ed88b3ded3958238672be7211c12aa4d5b85d555dad80894bba78ad1405c05dbccd25de076f71210f61739117dd08fbb99f4c4d523eca134d16ddef4178ffaa2d4aa9339c16a6549425a6956c63cede0925057dc31166b7fb35676dc21039aeb9e0e2aeef08f2e55979c8679cf19e155d8d852e1b4310bde20783339a728158156a982a615482e411307c0502c610a1207b0 0x20f5e2265e22225e2127f26222e6621d5d871aa219e1ea1e1ea46616219e62225a62180c26222a2221d9dcbc662e65e51f1e59823fa19529e5dda66c3e569ee69aeda19147752226225de5eddd182de1d9e1de266a8331222221e65e1e242018b)
(.win [0x5cf4326755f499340,0x38edb33ee0a699e1d9e8e,0x8dffec8f2bd7ec0cfd,0x55e314f00c8fd8f30d,0x1a198b57e1abf46177,0x164ff14d5579546379,0x1b608e5a39837c6139,0x77affb41d65cf803fc,0xb31dfc8dbf25146533,0x133006f30b47a707521] 0x3754c835dc0d3bf64e3a021035b9a7b3a7e1d834bc0ce6f5d200fbdad29648bca6fd6189bb6d06cda6dfd83094c3bab09aed3abd1d53368945afa0dd23c0087729b5299900ed721428ea8eb48e78abfd5daaae4c85057b3a5bd8daa02ea6286f267dcde8f8fb98f7dff52ea8ee5f2d26f4e8e6c0abdc479fa69937bd64d7ab95dc7d4dd1abbae59ef981a26490d290dbbe367da20a09f7f50fb5dbbf379b813f215c7c39391ab797ef6ea55f2bcfbbede865ee1b57faa94ef575ec2e0e526e59c7e58081ce217d59c5b18e1a7d45651e2d683ff106b18d92c9153c31cc40774b652b25f33480763db3a45ab7d3946f6c767985aa319d312f8ff12e345343d4ad631773bab97416f397d8d3908cfc30a42f5f8505820c6a366b3a7002c8d3ba4f47cb8da85e739fff064dd448aed6f00a6a9108895012144d65b71fa06ab0f44b79f2004b609859a640540dedd787bc6450b08ff3c524119d898784ffc06315881be24e0d8344d1597fb181ae71a8e23d00cc2e15b8 0))
(.cut 392380734171
(.win [0x24769d8fb4ebf600d94eb9934e,0x30f9a034e000a9e7c1bf9934e,0x1887273ff62d970d98c9883fe,0x9cfef5502273d446fdc0cfd,0x5af9ed9a2bffe7713746177,0x2a99ce471f64e2f1b446379,0x574d351cb0bf126161e11fc0e,0x8a97b47a6ffd34257b003fc,0x2a3d1d24c3b976e4d457c0c,0x2257f89657accff8add8ac9,0xfe9e3e1fe3beb32d4a87521,0x1884e2f3b075b6f8cdb31d9e8e] 0x2eb49fb31dabafbf1dbfcea3fdb30b2261ea3da4d50162555cfc3f96b0fb202c21082b5ca94fe141cf69f9957524665bc54f72019c7fe3d5a5db1585b06e3c7ef2aeeffaf2d2a9cadf6c970251294e02fb1ae099b6a645c7daefc2f532ef1001ea689c01563760841bba59b01109e80fc845189bb6fc07ff275f68224f15f1981e7a584fa41c8582d6d08587201a4567bbf180d0e357935931488d175ec13849cb25944249ee0330066336ad624afd580585ec32838649adeed5b6696309d1abbb4b55a220ea8210633f9214012c12960fc194c0f3496876ad2b45a61b02a8b242b7fa67768440d2a542cb5ad35697c5af0d9a6cce365e765948550105533a5dc1ac7441bc6b8e935d689b03014df63b25a948d13851d68d38097c5abd619cb79630fb9b3e30a32adb76ef43554b683b78511f62c26b2ab4e0e02a35837b9247a6a84ac9394ca4776365831b0229ef5f95232734f615fc291cb16f3f418e3c6ba1ae6e6b76aee44bdf4209358a11d358d289789e14822daca5df589a2e3808ae832ce39da0913484e368344b7f0d8039beed2598f957482f150eb47c407d322f82ab650b347347765e58bf6042787f3b0ce80af51096fffb99dc8426c80422567f51e6877928cbc0f45ed348ced974d67003e7a8cea7da1907926c31d21d7a15445898df428566f41a30bebea1d99a62e8a9a96e900bc06a70c7b1252fb645149f8d788cd9a8ee9f409a188d4bf9376dd933638d180b6e6bf0107413c19ca72e4ebfc0402eeb673fb97f52858425961a102704494ae0cc421fbe 0x923b25433713dd3848dd8e552d26b1b296a16d07322a6e9d5476c0f99b04e8486616165ba5b1a4884103)
(.win [0xd4094c9c4b39a6040cfd,0x4f7b642c8a8aa518f30d,0xe8506f582c53f599a87,0xc6b57b2690ae2b946177,0x8427334814362ac46379,0x12b9864c5050a9d2003fc,0x9f7283e1d248a73d7c0c,0xd587242954eb04958ac9,0x12c20cb76dc540f387521,0xbab1da447f4d0bceb99b4e,0x121e4c9de22a0e5b31d9e8e] 0x4aeda99e2fa52a92498a6416b7f7a405aa4d3b328707391dbbe6cd0d20a530f8cef976b1602e545e3c0af60bf035adf5591c39b6e48463f1796bc5e062241228b6d698adceb571d93913096d67dbd4100338015f60cb9fbb9ccc1c531c719d386175b04384c6966301279c82b3c09b6fa7d871c49bd96415a0b532a52b16339b51597c1c28663c716153208a7eba66aa637f22347cad5d70510c01d8768da2ce184e73f0bc588d8f8a59e2700c1b42deb64487ec72f5d022f0c6ded36e2b104cf1eb817cfae47d51804e63a54e54b8957b0aa8a0cdea7ee69179b185df537990ea4f61dd4d979bc8f21eea39d3383434ef00b6a9c84ce8245117eb9706271da7c900701f037617a4e86324c779f0f391df8258d664870d87e8ef324afc9761ea0b97949c4c06efb3166ab8698d3c2ea8088871fdceb4c029ce5ec536d148c9076efbf974303650386649a9870cd8f96c200818719bdf2c779509d9803dd29500abfb2156cd8af734aa3d5f088940c2ecf834d27f5547daad0fba694a4107d190597d6f18c2d55e61f47fee3a6c62aa7555404971cc3834519163826d27d25c2e4d824dfd2604f7fe921cd180eb2efe1effe418c68eeaa5dc5d59b8b8a187a041ac7cc57d37204b2b908c29043f80883eeb051faed74b4a5774169825e04d2681100cbbeed226cf21822d3db912f607112217817a6e87019be94a6cd7354a20cde5cbe9d8954182f8fca63562fa69d8e2d3346bb0508afa6e4096572120684db2773219138a381ac6 0xe513766a739e7965ba5b1a486e101)))
(.cut 238063834843
(.win [0x601fbbd04753e,0x8ae46c199e8e,751256933829886,0x893612d883fe,0xedba000cfd,2156504347405,1346983453047,0x5a3906c199c8e,350439080956,399868787724,527402820921,85063203845] 0x84026b6a5bdbddd0304554f27b9002f90a068c2fc614be9aa2fe292f933a74fa1707faa1be3d36d7a8804367f9038a6ab741677cbfe7d2d3c94eafa33e0c1df49d0ee31e55c6e067e13a26c29b774b24eddc2ccdef32b3bf1b978e44fe1f40e0671556fd9a87c523fccd1f3a88748a24576c4d66d0073ac0ad628018c9432c6011bd000a11072c 0x36cb9a99abd2c31d6c6bc6a37195bf2592b75f6ca6797599bd1b54ea38d38dcb76a63e4923b5c72a29754925aeab172296c91b92482ebe9546d49252532a6e3b9d6e81a96491c8e4941c10b)
(.cut 238063900379
(.win [5981203019101502,0x49bd94eb9934e,0xf5ac1bf9934e,0xd9a094e9d9e8e,0xdc89e4e9d9e8e,0xdf1ca65d10cfe,1237480674125,8581904338173,5855807861517,821977258631,6363868848503,2935447618556,5600887274508,5695083930937,1259235736834] 0x633dff1033c012212b2d35d0f5b106a265f3b9d1787e6cd017a35b7a64c5b0d40c636a3cfe71980b2e7340486762ad29c9a0c541732020dd67c83685ef06d8687f11855e6882b913f9c01d40c9302cea2f796d32ad225154e2315f98fc58848e92da34ea412702c5271a3b7cff668b6f4cf7428a068c818805592c1d3520d4f841137bec09166c215faa45c0b391a5cdc0d8c001a7d415fb1c014eec810eab38e34a500a140832 0x47eb47247aaaad06707353357a5830ff2b71caeab8a89ec6bc6a371ad704964add7db3ad697599bd1b4191aebaea71fb7bd69c69c6e5bb1b4759ad92c6d3bf5096c91b92483c7f65cdc8eb902010b)
(.cut 235878079341
(.cut 373053307741
(.win [0x6fa8db864753e,0x4b07fc1259e8e,3785716141309,2101729096461,1127916265847,515731383159,887162301084974,1681159881722,206436163076,567808910196,2588564889092,2367970899202,89472421137630] 0x2eb1632056a1361f8bedefa665a5f1d7dadde19a54392cac4cd6646fb2b264ac43d8bd70008f41d5628767bcffa799d533fe7051e90392c90ac7f4b6ea0925ff776a2f9134abe83c5ee324b1ed9a66a324a9624e36310b1538eeeab9fb520b6d3a788b0d4cf54fbc27ef9962c55e3444a8ac008806b2f5151019c34ba1212d5a113ac1b7d21965f723de08182e212a57827184ea55401c07019af008a120734 0x82ea5e1e9f21259e0baed3b3e3dcabb338d7889aa58988a69813850f110f52d2d320dea9ee69aeda1915ffdbc3b3c3bc4cd5469a8888879978789a889315331130eece66f66269de21e5e201e189)
(.win [0x1b706e993c1837ec190cfe,0x2eb2c0096e0dd60c0cfd,0x1977baf4b9e01098f30d,0x1bcf1363232f569c6177,0x349f370117f98eec059c8e,0x59819a71d0cd6003fc,0x2142518d95a951646539,0x14544fae0402bf687d02,0x2b0e27695abc369d9e04,0x43243673dcf0bc87502,0x117ebf4efa882ce581934e,0xd17efca3ddf028801fa,0x1160448c2f0b8d13f883fe,0xa93a0813c34f350f302] 0x2d3b680c30c54e9ba3c48282bd7246739c8e273bd8ca7345060c3717d5e67a5cce40d2f9e654bbd0f0993190392c7769ba76679c0bb6010a58dc9d10224d465fb3195835a4a1bc23fc91c35841678354dc727fbdff8118a572d4edccdb537751350be0c6ee902339fd824f859ea8e2ec68902df97623d261b2d410889f05587115e2ec9979164a3a7b7843a357dd75b0e62ce24c561bb4e35f5c30e2ee803419dca37b06342a77e868e581c0d379191c1362a7b41593515a9014ef42cdc48ba83395863c516bbe4a25b772f9dfbc80b894b7d40aaf19189d998220767ebc828605551eb7b3474e702dcc600d8b113fd8dbe64d6cdf6ce6b5c7850b5027c5f244896f8300c81d7c34caac65133aaf775181d05d3d56ddca3f5325f9258f7d7ffe36aecbc1bbe4fbbfee013997249759396cc38831ededb64053d02bff5fa58624e36cfdb68aa85adb2eed8a76c96b3fb82c2e65f1b906feb323c85688d8c56afb24073cddad1e9233c613797d8ec0c361930 0x2ca6c4a184ee3123724924b41b64b94aac2a0ab724931d9d7166ec69c4416495c9236cc714a4ed423611c91eaaab46a104))
(.cut 390501619549
(.win [0x1132744b2f560667d45bb1c6b5f17c1934e,0x9fd09e1a036daa4f6e287139aeec190cfe,0x4a4fa3373278fe89c6d3e4a9e08d1883fe,0xec0c07079f7e6c49bdee074d7ddc0cfd,0x7d0df7d7cf8b1bb8eca567a32fa0f30d,0xd10f545f6b57f0e22260a612ca346177,0x1caac1d53d72e614fa6d654b081c6139,0x3b5aeb90d81ae48bb338bc0680f003fc,0x2033b0b68be060492625fa338ef46539,0x449d0a6d1f31ebb4725cdd9c6bb10752e,0x46c2982d9849ca3281f134110691d0752e,0x40019e4a6d2c02d8782abadb3a98ad9,0xe113513be6388c1e33b6bf6014587d02,0xa57303252eef1f5a13a20ebd5146529,0x2f1b6f5be1b824f84af6b754fcc41259e8e,0xf360eb61708d747523f9d6f09297a59e8e,0x1940c6276b722bb2cc7e4d43dce581934e] 0x1e5325c2f32d5131ee1c51db1487c2b2f862a26fd6a0e5ff59a2ca1209262744a88ce210fbefc5a4db858e8b95e3366c038e77cca1bc3be9df612170832ea6e211efd78ed04c65c3fae97d0bb7a932bddae0154e535ac042f97d8bd2c9551605d9e1b8daf83f3dd25990e21c6a537cba497b22a1303b3cec759f033aeead9268a0c1642529869c5993b544906ebf82c4b6b1307466bfba2e09ac7070e594e167316468c446e9c03f4769d6b03364555ee7008a40da1cb12de67fdab1021a8024eaea16cf8e1ab6c0f62f7e3e72e1e92a7b69dcc0bb75d21b6c470b575d49e7060e05ef493ef599444e1764f09d94369d95f56aa17e5045bd659ad2ea750e0c3f88c70ee967689bc288c51588b80d349418e516b2ee15b3498e2d886ad3608bc99751d30e9dbf362870d1de4f4451803f5ba7e81ab54338e0a0b675873be635b09351474f7127a3c9b900ae4db190e98bac967bae4c625d7bc6027a5f769f284d2af274f6c29102b655ac40efe606c6ca18ad839372e89861a3543c40d476f80f31d2b7c353a0589caf99ad1f388d8155303473953394e1005830dba554088261be13444c915723397d33272502d0bd78aca753198fb2d461d292134cee8d023e9672101cf36be8dbaaff97d0ec9d95f659b211e88c3079a3958bf15c0336973abc7a1a730a4146a69fa5cb0981f71418ebc4393de24121047c9c4ffc1add2537af3cbc0500f77af5edf247be728853c5ab0bcc4ac1ec4fb1720258e96fd975a8f8825da9da7c23083a149633901022a6b5b8b0c7c7cc6079e1d25590b89529e2ccb1115cde93a2f300d1314c566eb7e6e82b1d3996c34d5883f524a5e88e694f23fed68f83e861340894ab7726f2bcca5dc2c3bf1a2fce2b4fa5aace8c494367660566c1626a886a2c261009deea806316eed402d23bd0d6a320432bfb37ebff7569a0b4c42a87ffe2ca589c6acffcad608d6ebe3bd2982b2bb68d96265afdf28f6dd36a0d96bc01d5e41322685c6cfc00e88247785366675101b2eb3db4c1da6dce069283a95a4fcf51b47462990dc33722c28ceee41743e8694c755fdd2f274aae66fe5a1a1a031666fb8344e7a6481af3080e1d07a43e20c85ac2c8b777c2ce2984ead35db282292d418b9f72098e02c027007de012b84967c2cc747790fac2512452a93645a778c417bceff086381fa045e4b72661d50e617c20fb7c38f77aa1e08b3565cccf08a6931bf 0x20b67861f0f30cbc50536dae04bc472d43aa3284fcf53453f4d117857664a4822b31a5dea294c15292d628e3d97e7d8e4cdc41750f6952ee6ae57812cfed893016858b43d27089aa58988a69876f8c887377693cc2f2ca04504c444bc4443bb8e26842533cbee32a4d61faa825e22a25de1ddaab477a2434505ba09584827c10f110f52d2d323fbfbe00c76324b4e711517b0a7b9a6bb686452d060c20c3160758c36d0a95044d4443b4bcbb45973ccc224d21dbd8daaf9141e1d9e1de266a8ca18a)
(.win [0xa319603daeb7c8c1259e8e,0x3bd8fbdaa6020eb8890cfe,0x413ae0dc41dde9e40cfd,0x2840c5a3c78e38f30d,0x2c43bba9fa7201046177,0x6399a11f9128bb803fc,0x58303f40c55485387d02,0x156fe1c0ec4989785fe0e,0x9187af57bf5b2a97c19b4e,0xf86406835541ce5819b4e] 0x59681ec8526796aaf2ebcdfd53cadd91fbcf34a752351396c74b64c3faf9ab4eea5ceb2603adcf3f4979c37b5d4121183dc06fff12bcf9c179e12570fbb92bcd9597cac733ea34aaa3809a1948cdbbd8b59b2aa823922212b08f6920cd30cad4e5756e07be1d9fe1172a9372d069afb2a3e39c7206d620c0f287f79f7b967033e3938f136442d358c3c98fe3cf894bf94f4fed5f26cd64e43713e6aac6708944e94899cff9984c68ed8577dcb8f82b46d5b9fc696ed93968ddcd6e7b83eba97d0a0020b5a5376dadca08201c0633289a05c44d8a122f07061079f133cfeceaa7493a987dc44e28559495fcc0d398fb4e43dd87296e6ca7fe3c58c5047d3ee18928f91a08f01433f741baadab06f37d2fcd931a97cf3a3a89ee305a56523d645e4e6a6f4d06718bf8ae97c2a377e681e93246fb17265fba1acb768b0f674a052985f5d32ee1c4d30c8c35eae3a4bd05b36fc355f960b3b2b808af967c28b42f1bd2fc707931485eb7b99b8d46b30e7ea2346705ca23248afc0ee4893d01d491909a83af752cd70008bd8c3946efb1b8a731f14130fe0098e289dcbba124d79d7c3be43686769b0778ca636e4fb840c65f32394f6c4cfe08abf3886e88ed1fa3bba9d1752dda946720ace454627ab98d21b29c1d7f559a4c19b692a6d981c74ca009222bbf97c0274ca3619c0 0x3728e0b93d9744b248ed8e4d61d82504c7b8b24ae491b703085933411711c91eaaab468103))))))) (by decide +kernel)
theorem c458 : Covers s458 := fork s458 235609709421 (by decide +kernel) c459 c462
def s484 := a s483 252789577581
def s485 := b s483 252789577581
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c484 : Covers s484 := Rapid.close s484 (.win [0xf4284c08753e,0x69055bca9934e,6827664562819918,0x41968c7f9934e,706206589621070,842340689054974,0xa508b8b7c83fe,648933346673662,288425536701,836060318973,362617084551,1606352134519,309669421948] 0x161688ba3899492b5e4eb57dfcd6940029677fd2c522103f90f742442ca6b60e1e6a2c81bba2215933b3ea3462c11e9e0a4b7651e4771c81ba4ba8eb9e549124dba0a7060d95222b80ce7f135e77f35a13269532d90e90fecb7a1ee365b804df083ec8028f7b6ef1f66e74e3650ff1cd78cf56c0af15fc965ae667878fd14a4f71736fa27e1b8fa0ee85c4517f42b66d82a848a071637ffff69878b183df80cd3d8ccaff05ad9b1481207b6 0x7c4aa492d75594e75371dceb7418102) (by decide +kernel)
def s486 := a s485 238059632365
def s491 := b s485 238059632365
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c486 : Covers s486 := Rapid.close s486 (.cut 390262085339
(.win [32333705278782,88415429301070,74425962962574,28639818509,30056741892] 0x1e466ab0b852f02ae21ff07e23d822392c4fc98e00744996540795014db4c9079e02c1855792a41f2176a9f7573f06570d933e0aedc5ac0794671c338e284a3823900117a6840c044580281bc50a038a59458d00253416da211311ca0e0524 0)
(.cut 235609709421
(.win [0x623b1678753e,0xc07be408753e,0x84646c199e8e,0x8e163d1d0cfe,38634033997,194523434237,96622932749,36941429764,164805055235,90761882803,340032765297662,75218680836] 0x4784db0cb5dcbb5d5c8b5bda88ecd51a02359eb93c331405d623da00d2792a2c9d76ac61736982fe90ee33fd8dbf585f52c8342daf4c9d6e4316c8d2545087226b8ac6e7270892da105948d6b5ec39c3b6f1be85811ee03c210ebb5ad5c3b49d917a4206b80b23c0b25690617b4c414b28d2e77edd7d0033ecd6256a8121cfae7b374c600dc1f6259b9c687d1c703fa9055b2172b749840b010269a25238084ca861e8a3b0d002f3c3059c0c61c0119e30ca0f0544 0xfd3247649246c3db258a46e6b427123924ae596f9324b64b1c6c30d1bb1ece294ead66b64b1b4c13f65cdc8eb901a107)
(.win [8941482337137982,7199447050646846,0x524c23d1d0cfe,1732755362637,7759235910909,1508626985741,129200841079,9803575694083,612466191539,8072512668668,4095665077260,6055879931174542] 0x2037f6312b56399b78053a5db024bb8ec0ffded15a03ccfb1b43d2b57a5abeb65ebbf82bab66e73969a16465c93489dbf7c59cb2175534b0ffbf8444a49e928dd15ccee41db9881af115dc74c394210ec43acacb7beaf4e68e50401cda872e194fe59c9f73079c7e879bd29139b044ce20b63f8508a8362e4612bc41af9a2a94fe651b2ef826998ad5b5a8e866a5c12c657d809586cb4816bd729c21947cc1071e6fa9268243bd7e5c3d6f18a98f0a14f96c369875f7eac75845bf5938416fe426ac6d85e045d4198446838d3877dc20ba139c8140841 0x5b1a73a7add1c06fc6d9148a59600a7725ae699c6b82f4964b248e367bffc91d92491b2156e4b148dcd69b2d124b64b1c6c42ad975b2c7136018f46ec7b38a50a192cd6c963698034565cdc8eb902410b))) (by decide +kernel)
def s492 := a s491 238063826669
def s501 := b s491 238063826669
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c492 : Covers s492 := Rapid.close s492 (.cut 235609709421
(.win [0x2b6d5bbdc8753e,0x7e49af038753e,0x28c47be4c8753e,0x2e983d7735934e,9073511984073982,6724216412769534,0xa745b44934d,46725444144381,5944531284749,4874778999102606,0x3ad84fa2999c8e,1650295671495,0xd7cf7617c04,0x6c928212b003fe,6871633222660,371432366964,7294291379017,0x105440fd7d000e01f6,0xa202f36c805b1fc06,0xefa02aa4083fe] 0x2fcca5fad331fbaa94fc5a1184cdd2f618a56f77499c090f6db4479a1ff97da95a05a0f33090de40df0511d637904bc9afe2962fcf4e0070b1a9f102fa65ec35492256beca84eae036caf6de86749d4711cdfa2f62186799ea36f2f54a79f64ec7de716b056241decccb551f5cf9f65df589471e522bf9327ce33be33507e3965ea5305a5a06c6c8b386571f90993e0c4744da942234f55fe0e0672de22a1e86819a836cd95c51e37e90688d6eb5e02903c22c842df2914a1cc3844470e2532cbb052013008160939 0x4ddb2a5e5d659e5e6907b97988978a88679c8c7e22265e25e21e013d66787568779cac352a29de1e21a29e5c2bfd976788a8797878b8ea2265a221aa6653d86877987aa78689f2e2a62a662261dd9c63959677879a7977984ac262221e21e22242418b)
(.cut 390266730203
(.win [0xaaf81cc753e,37250720699214,6144193293,31817973472398,16202955788] 0xed582e47c4f79a4cadec92ac8a0a05971125e537763a0843028d03fd520e1dfb2b8ccbedd502f6eab2372e138887a43345fc6fa0b54c4630eac53570fbfb8842d2a1989979d30b6bbfd7674936b56bc5c2040282000d694509892ba9317c10aa82880c08b600c0c04ab 0)
(.cut 390232718187
(.win [4711760742872382,0x4c13ec0bd934e,0x3a0a7aaa50cfe,0x6ee53ec1083fe,1948149125965,6331230063869,749410251533,0xd28d5fa219c8e,1120968934260,3513577374716,1990588464140,4672511116105,3631183404036,5020600792338] 0x5b7d52597967947e71529af3890bea240096f88086c656b5d912e6632ff8eabddb5b654bd8aa7748ed423847f8e4d43e02fafa461f2146128c80e873b46bee92fac33cfc17c88059228a09ee9a95ca88d996c98c2e11777c94cd570ce4808d519c94eaeaaa03a2a7c7b9bf9ba0d1ebda596a1a5f59a9084991cf5eae89d360b7755e95199140565b0a6af68aad69c03419e4ae9527a29821f031e08a64212303020169f42d40c2b438063ac30854c930a130837 0xb71e1e1e25da6265c0366d9dae2a5d6198431a21e22265de62555fe2225de222262234125dde1a5de9e24b42e22265e25e21e0b8f99e1d5a1de72b3026e2265a221aa6641cfda619e61a65ea0693a5ddddea9e5a6984da62a662261dd9c2018b)
(.cut 392375941981
(.win [994880080082238,773772208010558,0x9126bb04753e,93427043697662,1389717359869,0xb6c8c1259c8e,212896613236,1118485349372,452091804684,964733010761,1394328837124,72664702285086,133252280599,586576124023630,0xbc040ce483fe,429751946251518] 0x27ae1b3ad02f7135387ac490ab191ec68459457f6271ccaf5f68c043cca9300460ca6b5c005f865d07896e190d954304012f120cd5b5c77fc60f4ad0b04808cef605fde03118388867043cdf2c02cb2f1d104c12c6aa8930f1221a5010ee3809b5e4543b7a83319030bf6c08b523e4a4e7ca4c58c07dc71318c06c870e3d30828b013a4638c1106ad 0x71dde26165e266668230a2622a95e5e25c10ede19aae2dada623c12262262221e1dc615a5de19e1a266a41a2a2626622a1dda0136e2265a5de626a0282a5dde1a5de9e2425959e1d5a1de72b00c05a21a29daa62200ec62265a221aa66409c65ddddea9e5a687b3a62a662261dd9c08aa6269de21e5e202018e)
(.win [6250370906486078,5904543787545918,0x51767b8890cfe,0xa30ef840cfd,1690966225677,0xc0f78c1259c8e,2174397215031,2150953419636,564782267396,1351277638709,8450430206972,4937218358284,7425979679561,0xd2b0f499c04,0xcccb691c4751e,802532126999,7684610876085070,5488676362814462,7524007127092478] 0x1091ccb064b8672026514cba5ec32b907a1af56b97a3cde9b23088e68d274eb12c679ea813ca690a3613a98ac69002a234a4a6a400b1f30183cb449198e124cef7a14664e20cbca2085d35702fa05a131fac40114ea8c965e0c4adfe84a6a3005ffffe25b5080006df3c126328d39bcc8162d300136b400b915e31f98258030d2c151af83581680097923c9f88d2a88ef7708902bcf843c208c1408ad 0x64034b3ce47bbcbc8da59789859789999a08a17131154af2f12f6c64a262262221e1dc0501433cc3d53c4b400b8d778a78888a8970ef732ef0cf0d133520390ad9dae2a5d619893534444bbc4444c40fca0977786977a7890ef00cf0ead0ef3958030d9e5e9de69de5e40ccecbb3c4543cbc386810889968886a999025530ef30f54f0d122c8c262a662261dd9c26190))))) (by decide +kernel)
def s502 := a s501 373086862043
def s503 := b s501 373086862043
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c502 : Covers s502 := Rapid.close s502 (.win [474283537626430,740540073221774,0x68c3a2819e8e,0xa90c3a2ad0cfe,0xf9560c5883fe,586849901380606,309409911629,0xf5a12cf30d,57791511370894,567192160967,211506201460,904479210500,0xb2e72f40870c89] 0x1d0da6ab78fba091bdcaed56924cff1cf91b710dcbfbf9f334e7feb6e655201c71877a7492e812ae9372a94d0b47a8831755c7b7f8a122b17e6c85bac751a23eb9ee41376803b7a54e7772685cf3a3ce45335dce5c1b68549b89a18d071a208b13818cdcc420d048af2806b240050fa0a5a98127736c06143255be14c7ba0a41b002851224c11072c 0x17e8ea4e49a3b6b9925aa48b5b47fb2eb658e26c7711bb1ece2941a104) (by decide +kernel)
def s504 := a s503 255239050973
def s525 := b s503 255239050973
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c504 : Covers s504 := Rapid.close s504 (.cut 373086337885
(.cut 375502780139
(.cut 390232718187
(.win [74053763568462,159927766269,34853118839,59439155911,59631275233,0x7ea8145883fe,0x82300a45934e,0xa6f788299c8e,292603065618] 0x1fb03b4eac9ec56403a050125aab0560dc6abd25d75699cbdf5c0df3d3857b8e6669c4112430f5ddc8f14fd0767ffdfa52572e8ac1b6b4496e5f8f2cbfe80a1a184361d9651a4c3c70d560c860668ce80051e02d8082808210f41394100db96a5c22743272b17ea03ab42464b1d1a1982108f9028510314800b3f10a0e0530 0xa358988a8898776803dc554c52ad3d42818e19e5622226ae412ce90ed0eef575900c9888988888777062c33b3b543d3cd2a1e2265a221aa6641a187)
(.win [5298040499893566,0x94f1ff4934d,0x95ece700cfd,5248537916173,5110397166455,2864552117108,4898415250657,2872452117249,2172356166610,0x278ab788299e8e,0x2501680d5883fe,5740513838341262,0x94af6af299c8e,0x8a14a5800751e,9402242528474398] 0x69503d6919170c4afafff8435d1c3a21b4b3ce04cc97c9566e68cea3b7bacf6f570498c7806bf5904f957a9d24c324160b12ded26c78ac91b6c9affdcb35063aaaab3b6ddc570d3cde87108d4c7840a195c9e6257dd1b7a317ce9445343eb0418d7dbc1a5ba2772493cc083ac22a9c2cef47f6abe35e90d4159887ce2687e41d41e09288f3fddfbf38de4500e36733f7820fdffa1082eb9cb834a4e23dc52187a237df55cc2884a31aad5f1da15123bb91fa652adaa8c0d18a1408b7 0xa68615ab1afd5e301581a2aa629569ea141168e19e5622226ae42cab6226aa265ddd5c13e15d21da1ddeaeb20fc8a6222622221ddc16bae19d9daa1e9e68591a22265a221aa66432d2a62a662261dd9c28189))
(.cut 238059640555
(.cut 373321743085
(.win [0x77f35ca44753e,6337229525837,6209417252093,1981429343095,1695046984572,5733807616769,4118911419220,0x77d6df504752e,0xbfa55ca44752e,0x6cf170f1be00f8e89,1555274957525,7331486880341646,4985131010690302,0xd5033148483fe] 0x30906a4d29bb48c47ec4206582b9747de7fc1c92834e93ee4b7d7145a1233654a139a56d0173929b919f2f985ac2d1626ab1f43711c4fc9e392cffd23c4a2988c23060924a0b6a8f4dc2ee74ef372236317c6449dae1028903b02ffa2b4986e0a7d450889e3f0fe388520a641038af442d58916f951dca00a099be3d08dc472a2c032ac1d5198084a494d7dcab842bc43d9561d258e66cb00864edf10e779b14885bf0a7470b4a292b18a1307b5 0x884ee2622a2221dd9c217f8a55684bb9b6a187ba1de1e265e62641dd5b96697dc495560288a9e66a2b1dd55c20d4748768777abac136ca1de1e22226266cea498889888887771f615e5de2222622202160867676a87a79a1ba262265a221aa6642418b)
(.win [6217179007841598,809750830355278,0xeb12520934d,22660967566589,6304688268151,1386907245708,2732424717180,0xe49ee18f301,22164855096148,0x4218e5ca44752e,0x17e5322943e00f8e89,2590949278421,0x352d0acf2d9e8e,7208101059861646,0x27b80b430d0cfe,7027851035706366,3878672724739] 0x9682e0c5c88b7b281a0745a5ac1d65c02288b76e62c4609556426f3b9929080e5ffe027d5fdc589883d56151b84e9172ca9b921246849e58034d19d9dc68553de551df8a705892fc349b29fc292a3a546bd0a2842b159fa85e30db6119f06591b4705bbb80c10c51c12166a11847cd2bf5a2051ae30eb4fd0009b3e44bb6423890cb08aecc300a11fcea68ca093a92181ae6d5f0bf14c090401824490f08138c4e5e0b45179b038c1508b0 0x28a172a96093db25547cd62622a2221dd9c2a9b62955a12ee6da807982e59a5f71255580a5261629e225e66682196a5de222e9a1de42e119d21da1ddeaeb23977a6222622221ddc4a0fde5de222262220039fa1da5a265ea62829b3e19d9daa1e9e6843f022265a221aa6641114226a66261e19dc169ee5ddddea9e5a682818e))
(.win [7699373909112126,0x673095178753e,9796488334740734,649279016567806,4967061736686590,7945118323533,0x980e0700cfd,2787219665677,9840666108791,4320902546292,6437075520197,3180114025612,144806798204,0xdab024d0ce1,1280898298625,0xa9cd3dc8354,8549610583329,0x42c6b788299e8e,9706145224954702,0xc8da8276483de] 0x9cbe36c60686220da77aea6e98992be9757540a987e074986016757084084b83a1340926a50dce2065eab707dfe83c453fc365c919b3a71306b916ae59a1ab5d0807d883e347fab7405abdfeb297857e2331e83223a41daf5ab0264ab71d69c56aec8bc49e46d360155e171359ffec6d985b270bc0f568967764e97796325e982ca201e0d21107070c53f8a1260e411722c10fd1b808ac0f28a15092b 0x32175a62226261e1ddd1c94a5e21e221e6264007026ae1e25e21e183c1d22622621e1e21c06c7ee59a5f712555800741dda1e26622628053561629e225e666801eb59de9e1e226a280fa31d21da1ddeaeb0060821de1e22226264033ca2a6665da5da1c571da2265a221aa6640cea226a66261e19dc149e659de1e69e5de42818e)))
(.cut 390228523883
(.win [0x5bde9294753e,346679981667646,0x8c0e17c1934e,660395874423630,0x946e42859e8e,0xe528860483fe,460338236669,84377400077,76276105059470,71659447159,241196960453,161711422738] 0x5aebc93f69f32d9b7ced9ea0a28f83d59d0cf761c246565bfc4f24d2d208af9a890510749b5872dfb26ecfa3075acc4961ad9b4edf1e509c60b30b521022cd1bc0e7d993749c4b0cc864ebc66486ca40675f6aed12d741f3d6ed020f8ec9c3409ca6aa020eb1c7ab69b8c08711186c42089e9c333f8011b425358e22db47a08e4d142062d641d0675b025e8607b54c000947fa0a140d829a404307e05fb100f4618ed008a1006bb 0x140ddd556226a6ae80aa86a978bb4989a8c226222622221ddc01c876968997a98aa96e2265a221aa6641c185)
(.cut 390228523885
(.cut 373317621469
(.win [0x561b51488753e,0x7a62eaf09934e,69439672914766,0x4cd9ec30d0cfe,0xbd97c30d0cfe,0x92a5ce8c83fe,1879404745549,1201386818813,335584303094926,543182136646798,618699973495,553551425847,1589733524340,2785408261260,436225729404,1316861047553,897759345685] 0x84480de5bc1fd0c357369fcdf17c7369f7908e14f7bf1a7f0efe010e94fcaaecff2d0505b20e0c040865d319eae05791024b22cb40dea5b1e834a692d74323eb9c5a2af38d92a4135f4dcdbe85742f34225363fc689198915e5827c3ca375b1f0c9a234355f26bcca9ce0ff88eb46ca82b4070004e7340937a95cd606724d1052f8ba3dae9048e284057d924c801f0a1079c408a1207b0 0x2c578889889878788103714d14f332ecae854a62622261a1e240dbcad54c4c33cc38428a4aa9ac93a6781c31150f8f2d0eac841dddd556226a6aea40244ccd443c3bbb2d9b797788889888892b11132d110d533218b9e29d9e21ea66c1e18b)
(.win [0xdd25ce9c8753e,5290803052705086,7860083266381,0xffe47cc0cfd,1933765047053,32016014613646,7035626499972238,3654179644279,0xbd366e08374,1301600373445,6047441689740,983347825889,8886822695681,0x6a7adca487d1e,7714813017109,0x6bb3960c9934e,8220615438340942,555083726689102,872300466177022] 0x55ecd180fbd33c915da6da2b2f499ce417e4af4fbbc582467b0b9b8d176dcede1793af8fe543583e43aa6eade54a8dcc4f944a929a47fe6b608b464017a7fd37fcb0ce7be7b57bdb2e4ee3d1ded757be159515f0f0cedc0c76cacbaa5a1faf0fe554bb4e62127935396af047c634c5d7d3c8497a15b5576e833830e86c7aa7866a441bda79e550230c4a7b0e50e0c9eb3336e9f5fb920f10c90287054138a70c59b610a130831 0x601f958977b85a6ab77b13bc4b3bbccd54a45fe2261da5da5e6c81b6d12ef0cf3353285358a68a799976574109cc4c444c343c481a0e92aa6b24e99e0af51150f8f2d0eac84bfe77555889a9abadb15c4ccd443c3bbb04c9a2265a221aa6642218b))
(.cut 375233887083
(.cut 373355363053
(.win [0xcf7353cd934e,451291263112014,357626493830142,2676121965389,381390484237,3215175741751,2653100999540,615474033717,391605156917,1480114904204,857827366990622,1292952204033,552104721413,0x10c8a4d840c7ed843987c38b851312308f7,404375503605,698319105006734,734186902457598,0x594ee443d0cfe] 0x10a546b3d754852d152ba3956e189516edb37ae471ca1bfb4611ba2a09955a09b3d9f0e063f4c8964f05e2a47ef8ed1403e155cfb5b7d99c0e2917c846b848d9fc331439b18900b1ecefd033d66926a9183db4e09d61462cf73ee4526b5ad835d3dd9e7744058ec4d4437e46b668b3fdf3476c73be0346857b0b22fded669e5a78b1d66e649fe7bc40d423bf9fab64d078daa6585017d08441c14a110733 0xf393ccc44b3c4ccc026757757887c77aa1334cd34af9296f580f521d96531e61564e0b4c4cc34c2cc44074d896797a888677de08ef10ef0f311520e4e2666255a6269806652554d649d33c15578a87c796875641af0eeaab1135357404b1b4c661eba19981e18c)
(.win [0x497c3417c4473fdcb2c934d,0xc7569b2ce146101924f30d,0x41ac140ea06070536287137,0x2e67eddfaecce2245018ac7,0x728b27cbca12d4133048374,0x649d37b14866f90f7fc7435,0x41c437efd9ba26dfc611c8c,0x3b7b55888dd8ff223d4f301,0xab5109fd24144e98017c05,0xc3aeeafc2daf4a7a73546c4408f08f7,0x6e89937afdf4583face2606a46cb5] 0x6a4bdc4a2e8ae75c5c3051bdc09ee48cb3784c61a51a8169b02e1b4ed66f5c247579850535d13bc68b2455a4dea9b4f95558e04de1a33499fdd0fce3ad897fbc5ab7f54b21736e59269e030d0b4febd1351ca892a4b1ca06fdb93a41dbd043f9046678b4b94a087ac52bdbfe242526c0f6a96d5b48dcecd001ed93835cde72b4134be8a6d6944993165ad38162d6a798ca7bc520075ea8afea3583ae58c0efd69cef647b6dea9668e4d42599d0f5bc91c3e6a996533222b331d3a1698c3a3a58e5987f027e2c1fa2a298163157765b13d94f2c778454f174d6ed5260b2e343fe0f41c3c4fcf3bf3b540b2401883c30692bad54a9656425f6572d1028430b5aa51c7ceffd633a7a1643daa4da37e4f1095da299bf011c08c1b7c1004d311f15a10c3ff5c4e154ee4836304a064aec67d15bb6514a41791b2686bdabc199327c9149fffcc478ea40d62e2750194ad8eeded01ac047e0c8c2072ef5ae6e8d704e2ad965e71977e91434261723ec7e2e12eb98d02875db94ff8741dc15e02a885e4ffddf740a88833c979c22d18521d4f38420899ff18869f7f28f0c7645fc71999de5cfce33181d2bb8adf944da84f2f046a9f03ac874f9bacc0613b7b92214d9870861b6e00248ac4f6d10ebd16bf5640459f445974aed1951026d58125c2333fcf8b67fe0049924fe6d02eed4b12627a350b6cd7831f95740d5aab71fb9b0e08f2175909e1a8a21a44ceae3a523dcc78e80c411f3b 0xa0f3b85646db301da15a2d9e5b3a15db281e5dadf5c2bbabc43e3bd516a7bedefe9c0270669a57c94b7ac6e43bf4e603bb170ef10ef0f31152c3567d1fa0ea3e222a1f1e5a1d5907e185))
(.win [0x288d737fdf532b5d72610cfe,0xc7f1114330505c2f0934d,0x3a7790c6359d7e058f30d,0x53952704edad04cc6177,0xa531e5855eb9766724d9c8e,0xb21b433def400b546377,0xd6e59aa7105b9386c7137,0xcbca7e2f244db49b88374,0x26fb3475e3bef7b287c35,0x490a9ab3673eab5dd1c8c,0x16fc2b002c477fa6734f31e,0x1397a254eb52eeff8f301,0x21f8179856548743d7c05] 0xf25ed6953ef07bd5aa4ec594850df67ae23b689a5b8ec843a3a8db1dd2acb679797dbcfd039feef24ec43d05eb7401cc0f67a85726f1f80e20e06ab1079d72ab28f2efaa03a0f8ff7184eb3bdf079ca79ba6f32c355987236d6b3156f10cab36f32133cf05d086858ccf1e4472c4109a1b9353292242e29c935d210c867883c9880f7bd9e8aa5347ca062d9776e24a00b7401baac71d48606b0ccd6fb80184ec6b09a8bc377aa9b8a21ae6375980842ef6037e7ccd113c6518d383082dc619f11a28aa7f6bbc424b623872c69a38be01dedb9bd1d4a87bee6c29770124b5e009c3adc6e6c757be0447eccbfebb76347ead1ceb70a9867484932aacaa4e1b4c5ef8a36cbdcdaf7faf57300559a7aa47d9c79239d55ff182f0835baeb58be2318a1b376238d8189f29cc412ef265d848290dcc2f252ffa178deb7d3059776fc825a228b96798934cceb75b47343109e3d6cbd79f498a3ad31025532436e785df449773a2604cd533332ac1eb0927a909e0085f40948e93ffc5082c1c2d738d84b2a37af9b73a622eac198c44e9c241aadba72a6675b506be910d5e93eb8a2fcadfa89d0e9c62bebe271a8e8ca30861ea4bc1b1d2c93edf7d27b0719aa806c57ae860c909c1d9c69d7688d44d2a85a330bcda5ca4841226787f0c83715358dcb738d8215135aca2cdff5e54f5434cbcc7243c915094a7c9f79213221590b306e4c79278c3a1bbf 0x443ce7b32e4dae22265e1e1e6660e722b9911537409899869859888908603333912581de21de1e622a451d600b1022ce8a4aa9ac93a67836e49d4b87873826222622221ddc74185))))) (by decide +kernel)
def s526 := a s525 252789570413
def s527 := b s525 252789570413
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c526 : Covers s526 := Rapid.close s526 (.win [43509249242430,0x6e3ec0bd934e,0xe3d0ca883fe,229354507517,30355590319054,0x750b652d83ce] 0x204225345adeda66e8fbc5255aeab9fc6924380bea7429777d8405e3a5a930b2a0c80ed5e22e30c012178a92bc145e8e3ecf0aa60271c8329d6eba9187f0b3bf4c40a27098a05c420da108fefe94821215cfff8d14387b000420b8370c41f71e6bc11331470f459f6e1cb610230c11d4a34c0d052d 0xa42d2672e4d424ab6dbd9d575236491c8e49414103) (by decide +kernel)
def s528 := a s527 373053307739
def s529 := b s527 373053307739
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c528 : Covers s528 := Rapid.close s528 (.win [0xf2a29edfe08cf1934e,0x17acf045ba6ec059e8e,0x2636882faceebe10cfe,0x19fc68af6f307137,0x66d18faae3d08374,0x660f4156220cbce37e,0x1674b519c0ed7c05,0x2cceee38358f33d] 0x6e960e49e896cf236b47c9e1ce57e6c1b5f4fdeaeb67f51aad8e0150587839058fbf2163100d43f4d9cbe79a4fb84d2ec7128b58dc66c4494d89b9f8794bd8d0f7f5d68e417600a2dd88b80d46d26ae3ea0ff550d44fb582de3974ec798ef0a16e97460fa5bf8a20fb559f5a18ff4f64fbdb8ca683f7b3cb7b63e6fd4a14e04197be9368799759093df7c74c49bf5db3f31df00480e606cfb29b9591b6368e6f0564627d15868ba01414dbec24de4d277da52cbc4df927f22c317441185220b40c00725f3b427b4928a7eaaa6be7e641487f0b0684d7474ab5ee2b6bc946d4afc50a2aa2ed93cfb5c48c52adf6bf3a277f2916ec7b3eeb9e2a26c79dec4024ea6d32400942d01a7304ae6ae5d41ba0cbb0b71f12c0b82eecca74d6bfd672cbccbf02330066b37c094828edf6d0e8bfad1a8655b12c22b51903528d4981a1cfda18a5a795364d0dc4ee04c2611ba 0x2cdde063e89a6d7bc4c081) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c529 : Covers s529 := Rapid.close s529 (.cut 390232718187
(.cut 235915828059
(.cut 253057947501
(.win [4899361123235134,0x2b0cd0ad98753e,0xe2d50080cfd,6501443105549,1670626959735,7603471170772110,0xb584035719c8e,0xb2ca4806377,0xef83fa48374,4633480235717,2665322978444,1550723642141,7199930745589,0xd0af8e4f312,0x32970e16319e8e,8083807288198142,0x6533eb7250cee,7057546990128366,0x2a0eee440d0cfe,0x76333e0ed934e,0x2ca9f653cd934e,560840139707214] 0x5175aae42b24b3fd861191bca1362fb678a486936b87555313cd23636c0905705e5f0e93e45c8e37341f518a2418435aa5c424d9a7686521e2758a7f6f31f990eb9cf3f867ff4ab5248e4aca465ebb8559eded58e79c468843bb88154a572f3ef90a59ccd0ac68fd199ee22a60c3664a3ac28476852afa7ce89c250c0e00141b96be2514959a2f16c18413f716296fc70a3393c2a03eb95534a08c15092c 0x14568c5ef8c6128be0e7bc091ddee83213aa1d0659e0170957d28ea52688bdef0122b9c64f6526b4ce1468634bb9ef8362e7ca539484cff60e7bd908bdb29d28015a2f741cb839d29ce92d448183e107c22f7c611880bd4cdf08c6128ba0e73c28209)
(.win [0xcee7192e0753e,746508283069,6550555462909,852296528653,0x6485116319c8e,0x3de473b719c8e,899470127635598,1266738553719,1240203365063,4894769841012,1631654611653,1439549693068,425540485877,4511649559314,573279668930,0xae9ce16319e8e,0x7e3ce0dd883fe,0x529feb7250cee,0x4045e440d0cfe,0xa72256f6d934e,0x4faf4c54d934e] 0x9f3e51c467ab710d92cb79daa950e87a2f7d12ed0d3fb205293d96f3184ca49c1aabeaf3081e0545564b5490396e9bd80ca6befe5bf0922f5dd20ed478a7ff8d2d66245b7758cdf0dc904ccddcbc9f48037fe36071bb2f29f274b0b38bae86dca8101ff44209a62047fa41128d33085104385c804e15000af6844e2c70a3e42c7217014fde456f64c22c800eb9c8198a38a1307ad 0x9dd117be3184a2f839ef01cc5ee83213aa1d0659e02a6d5f4a3a949a22f7bc08088c28f6c1cf83e72880c0938c9eca4d699c28d0ae9dcf7c1b173e529ca425b041cf7b2117b653a5007987ba0e5c1ce94e7497070507c20f845ef8c2310242e6f84630945d0739e06d245ee7c21283e2f83c2420b))
(.cut 373082209003
(.win [0x35875353cd934e,0x6b3310dd883fe,6120711002817534,23759023508733,0x747e116319c8e,0x503e73b719c8e,0x27f83035719c8e,645743610565,0xd0269991c8c,0xae80bb7250cee,277328753437,3210068720645,6809817255106,0xf7a3e4f312,0xe1e7aa87512] 0xc2088809fa02b6d7c29c738f019e7462c031e24a82f2ee922682f466f9b711dd2f7cfb49c4ddcb39a3b5a045083c309e3d8375ca0e74b392d28290e8b99986a4fceb585219494cd0b1026c5b9806c4ab99ec5cda91ec8b0fe4a7fb49debb02618867fd0a07c9823559067b427176f315c48a7aae1d3618b42995dba30f2002ceee10f83860fbdf903e63fa2b0fa20862511c40200c0c800006720386ca50a14092e 0x160d59e29a222266ac06e7619dd225d6af3309e9e1e21e25de62642c1aade2662a5a199c0b04ea2229eb1dd56019d41e5dde5da626a40a69de599e222a1e643811a2265a221aa66428188)
(.win [0x39eb10ad98753e,0x71575192e0753e,18364276446029,62743955115261,6032269009271,8027981544004750,0xc9466116319c8e,0x9da96035719c8e,8037601403767,43872646628212,8522162795573,30078449846981,4037486910604,25819027934402,0xd90d7a4f312,0x3e8ff56f6083fe,0x3497f5682083fe,0x54d9ae440d0cfe,0xa0b13653cd934e,0x2a8a356f6d934e,0x2d253d35550cee,973265591370750] 0x341ef94d348873b5a56cbb060b1625a2f1d600c2729d79a593c27fe8082bc225b2f0bc567bfa45a9f5772b3c62d04f17cb4084045fa60e224949639fee1832d9963e97a0c191f33075d5bc9e3ec0ce70db2f6b464b26ec051c9cc7561ffb0d6f477c9c9553fd023f3e8f38f5b1cdc6dd794fad2518cab056296f3df96c7e1dbc816a4731d24f53ba85b337993f6c51da5fa6c604b3a5c63e656096c0c38d75cee38a48d801999ee0c2479f9364bae6ecaccd1b11ca9610c160932 0x2a20b97868a74b97801d3e34e53c2bc4e3c0b93f21e219a61e62a8287a97110f98a74f0c0a99878a8796688b9904a5c4bcdac3c2ddd48247c315a6a2f165220102694b0c918a54fdd544587888787998999019ce4c44444c3c3c400672155916262de364237190cee912eb5799d7c3c8788789779899067ca544453d63baac0112925ddddea9e5a682a18f)))
(.cut 373321750237
(.cut 255205955291
(.win [0x6d25100cabf16c934d,0x31942c3b394ae80cfd,0x9f76139e052206377,0x3f989d751ded087137,0x21e899a1cd31448374,0x4cb7ee45d1689c7435,0x5b08af8ea369191c8c,0xf84d0e17e7770637c,0x14b51dbaf9b99082f5,0x17544cb97903e4f312] 0x2140be6ee91dc80d377653e8aa58bee5a21c2fad8e7409778aa3f57f32f2969ceaac234fce8c9a05f73905610413c333a3633fd8bb7272b972d8d74e231d0c2493c36b9977e53b941e7184973e32ba2cd9639e5b5d0bcadff63b3be03e648ac00ab2a92bf2bfe4ed541b3ed52ba67610b8457da4414d629a2972baff5e3df99d7c954adbb808b87c8946d34ce585d13a7383beae5c995d4dbaff57ed6403c611890b76288f54b69aef8679c2a92c77d57ec430eaf293b1f4ff8d06daa65eeebc0841e6c45c85193ef051c5dcd517989e530e718c12f8d7ec9f7605d9d5de2c8a4d345f6406290d6fd4003155e44e9a2cb2879bfb6d50e6abf4abd9d2143adf2271ec4fab71c328f54eb53559deb97772284cd27d0506596b0f44d5fb9c7f168a768906cc047188a22861ac3d1357edc79d87c50c0e9a09793a5dd3bcc0bb96bcad5eb268d85031a5b23585330d2784582d28148f6f4031b412cdb6fb524c6fd3357c5c895db2e5ebff84b0571c4815821c65c0e9d48c0adfef827cd31461f863e09f79524bcdc676b5d8928f83f6937664c2d153d 0x1f86bf7b22c26222a29de159e5e01d366190878878977989900786ae17e82a2229eb1dd5605c183)
(.win [913631458391358,849860513789246,0xce8c86f6d934e,0x6862b16319e8e,5361679400242430,1760333139197,1545432527629,0x3e3eb16319c8e,0xe20ca35719c8e,0xefe8c06377,6774879191924,3795555480629,2444861447308,1608684430204,502781803525,415415252055326,0x51f986688751e] 0x12627cd3fd8435fc959f82a6532b7e46c878e50560a378fff4aa542d0f488d0789cdd677bdb9692f49b7cc9b6fbe3d8a4fbfecc0e345af184f6346e9c702f9524e5664e8452b87c3f65969031a01a1844a57fc6f6fc98d3d873b13d8107efc3166673f0dc944c85d6a29177027484069a86004f8a392b84117801086070d40d50e110da0215e41444f21c5f748c3c7c024497c28c13082d 0xf22589778878988880692ee2672221ddd0cc3479888a8a7785670469e295aa25a9d614181379767878a8989006e5da18e19aaef2bb5a8878878977989906e4a26aaa221dddd404b5a888a7ac775580013619d9daa1e9e683ba3976788a87978700fb22265a221aa6642418c))
(.cut 237757717211
(.cut 254936995677
(.win [0x56f472864c17009cb0934d,0xa47048d398a6e9cf986cbd,0xbbf1a3ebb79d9e85ec7137,0xc66b215c94a391d3158ac7,0xff69aa3403a4b449688374,0xacfdf1f2b38cef34507435,0x20e995ec0b1e8c27107c35,0xf99a47ad1d3644f5b0f312] 0x747517808209fa6ce32961666cba3118852215aaeba412d5596a1b03995414cff2b53ec2837bc8860a3d6eda3f9900940cdeb2ce2eab654e3036d89b83211a58c5169d7700e92739182c4df7323e289257cc15d8e650de4ce6cb2f6ab0dd5221854373835fdde663c6eac4dcd12e9de1272bf3f0630e05387c200a415a4ead1d26966cf139c79e0e483c435bd384b4c78343c4edd43cc33d11c65ec6a52e8424bfc7a1e02fb7fdb516b6a197d43878368fb1d8f5f3f4994b9ffac1244a3223a608dca406749769d36467b79ed8c652566b1e78a1e7e5103e599533a4e24c8bdbcc416785b036a20cef0e98c1b32561a1a18c4868fea97c739881107faf741ed1c24fd56b5d10ee6bc288dc6649adf8d14640bf0dbbc4a71b89a2267657692dac42659255c71632ea7cdbb0ab73a4e45a909a1dd65cf490539e4f73b6e65b360fe1b7fe7990ff3c7fc70edd7338bfa4aca31ef11de50430e1ff64d9a25af98ce42f394516c3c28f5866d8578b07516d389728cc6a2dbd580404c688f015fac0e82a178abc00e1575a0b02c6978001c2b38f189d79f00548900cbef4c1ef51f20f1aa650a40c3143642318c179e922403f4d201cef2dafce350ff2145d167ed8002911e569ced5df297dd10fcf371e985eed8a43a100befb9fc156f162eb6f06b7984de520c4a986b5f57929ed884a88a268241366943de874056f04dc249cfc3900b2582cd16b7a0f7d860f1987b5f54a8b0de7e03dc1ab7b999f095c626544329dfe98af8816f81bc10f914eba817834be1e85913e12ddbc597f1e7246d94a3e1e42 0x815e5f703e00ee126b9ee8562da35f014fbc1482e9a6a881a982ba2c5d6bcc53290357aaf949441d2942128b61084878203)
(.win [0x9b286f891934e,39436662444878,704400280063230,4947316007832830,507985826637,2099303705789,929422208507022,2160950800695,1597256862407,5899078894452,5091974738997,491032443957,2610220571788,670319280885,1264916462597,3858273727250] 0x2ea77703af7685ac87c57a1fc80601a2477935014fa616fd84ff3bea9e29cdbff99a2a5be704287b2f69374a91dc91c9434098ebd160110f0442aac06e2229c2d4e8d887d65b9b7a9d76329a83b8b022ca83c9cf83ed2a788e84c11bd280d6572a7118bc0535906702830fff88699e003707b76597c04d8d8c7a783040434919c72c4854603146008c12072b 0x2fd924b98d75b5084a804feba2d7b60d8d5f39480a2a81a982ba2c5d6bcc00220e84df39492d9328902919b1635b15bef1959c075dbe1283a0c846139c80a58941f09c2507c1ae601b94e7d2718c94e7ba6fb819a0f841f08bdf184621b87423294a1083def7b403668c6569421273dce800fa508c6118be107c5ee007f21194e307bdf0841c06ed41ef8c1f293e0e8442420e))
(.cut 373355297499
(.cut 375502845661
(.win [0x2eb798cc10753e,0x744d215d883fe,4475777749837,0xf395346cbd,20137287617789,3377129648909,4203797308279,1393306995399,19348681163636,1445904806965,1847994186757,7136557724434,694009254147358,0x3be0e4a4399c8e,4874395383599950,0xdef03bbb99c8e,0x5ef74466d0cfe] 0x7b7a9336fd106c953350922157d2dc01b13af269607a788378c2508ff1bf9968b768ffd276d10a1a376c75e2dc426f430881d5968d51b6c7ae80e8aee2b1933729008174ea4701370bbe276e3e715822b09d82cf7a2cefa9b35dcbba3a32928250238af9e387912a19228308dc132846bda9012cc3d1276a5580d21b95e0414cd04dd633995234e14db6b420a1408ab 0x234a41b393e3462e309c02b1839ce8360f84a12a482a91c23184a0f745ef83408e1c5b07c2155b22f93c8c8c4a2e746308422f7b401c12e8f7be0b661b1a3c4919465084a10741ef73402854a0e7ca13841ed64008fcd233ac63379a5073446ad4a0f84e1283e0d7301de8be2f73e0f84a118440f95bdd072e0e74a73a4a8da8c1f083e117be308c40542423294a1083def7b402814a10849f2a3ded6c02620f)
(.win [0x29b1589f10753e,9286306833134910,8882244115862350,508084717196110,8586615100237,18933102939389,5200393597709,7142536405879,32718717223796,6846175845516,1300699308924,2627500866565,8067064066834,800494520551,0x41c284a4399c8e,0x449634466d0cfe] 0x5825da8774687bcee6df9b96a24b5886791fb118ac5d0cee62f369385c11098d7baeee17b01485bbf2418f4b052ac563e7137f4fa98489f266e64d32438f51507a667dba4953f920b7c41d7f4e89cce9cf48627b6ecd9d28e6759151e6484bb49a0cbb503a1874331022c8405452700e45238213e3d5042b104019bc5f11d608d92902888f24e70d22c83f32197083916f700ec0a387853103bcc013228d8505842cc3db60e75400773021d27510a1508b3 0x1b001d08bdaf742519c68072e2e73a0d83e1284a9202b2c8b60f842ab645f2787d5fca2e746308422f7b41d62e12942308c5ef7ba019593194212841d07bdcd0a10d941cf9427083dac8016b2d233ac63379a5073403ba6117c68f7e28c726774a9307c20f845ef8c23105fc784652942107bdef6859c7c2307c6107c5ef8382820c))
(.cut 390232718173
(.win [5049570850110,268394662599,0x74f4466d0cfe,0x6604a4399c8e,0xb2e3bbb99c8e,293518431519742,74960118844126] 0xd9901e91333cee41ad35034cfb26c35f80bc71e04820ae0b722d5339d981a03c82e933ec22e85a181d30c0cab3ad1c627240a8f2a0470e8fb7558f3c199b41fd48dfc3728937838f9e5f815b90253316044cb3acae4dd9748260ebc0975a78074807f07e55d10d91394248ecf2348538536e4b7d061fac32c1884a81940f11c7f7284652226651e49753cc66b608a7e1e421411d2c08b5a14a0e05bb 0xd8ba88b8a8586453dda1e5e2222266dcab78998a9686677da19d9daa1e9e6bf289a998987867796e59de1e69e5de414186)
(.win [0x2551f7ded0753e,0x636df8cc00753e,4894788719437,87154506075389,29759691580279,0x6f0fdeec8374,20286173115445,0x868701835d0cee,0x8c721bb9d0cee,50464965559029,0xc2ed8097c05,9669560306882,45466624258834,0x33e8f89f10751e,0xbded54466d0cfe,0x1d50084a4399c8e,0x2c7603bbb99c8e,0x676d9415d883fe,45589150856229,18376087859495,0xc976b1c7117,78994535796282190,0xa4273bb115934e] 0x61f52b4c71b2009584d7de383107c3b3a34ad20882f6a83d6c041e9e82020b561f36ae127817a109674d9a5052b203ea80c62fc79b390db6d4d39efeaea05926919edb9d95c3ef863ac9e7fcbc2b6b42d4067791ccd75199689c9a8f0e4cf5671952b2ca81420576ff38b361263ae0e4243cf354393b1b616443e271083fe984a71a0ac8fdd8ed4adbd5b63df1f6a3b5428de09a32520d849b834134b6890aef37843ac9ec97ce1b908afe986b6c7c2a1709af 0x4a90a50835f0a2d71846015f5e41f18b20e842339cc030039b1cc842757d18cc0f96fd39421384a0d8398d00598aaa961b5ca0348da200fa6d9afcd1f0d3e0a4cc005408c62ea466d739ad600147898455184cb6536b20192d9d56bed05d74c69dc01a4cdcac8b61c912cdac819a4e745ef7c191a425278a3fad194212841d07bdcdce36660f841f08bdf1846209cb2c23294a1083def7b42c20e)))))) (by decide +kernel)
theorem c527 : Covers s527 := fork s527 373053307739 (by decide +kernel) c528 c529
theorem c525 : Covers s525 := fork s525 252789570413 (by decide +kernel) c526 c527
theorem c503 : Covers s503 := fork s503 255239050973 (by decide +kernel) c504 c525
theorem c501 : Covers s501 := fork s501 373086862043 (by decide +kernel) c502 c503
theorem c491 : Covers s491 := fork s491 238063826669 (by decide +kernel) c492 c501
theorem c485 : Covers s485 := fork s485 238059632365 (by decide +kernel) c486 c491
theorem c483 : Covers s483 := fork s483 252789577581 (by decide +kernel) c484 c485
theorem c457 : Covers s457 := fork s457 238059116269 (by decide +kernel) c458 c483
theorem c433 : Covers s433 := fork s433 390232725229 (by decide +kernel) c434 c457
theorem c317 : Covers s317 := fork s317 238025627501 (by decide +kernel) c318 c433
theorem c271 : Covers s271 := fork s271 390266272475 (by decide +kernel) c272 c317
theorem c247 : Covers s247 := fork s247 235614354285 (by decide +kernel) c248 c271
theorem c221 : Covers s221 := fork s221 252823131995 (by decide +kernel) c222 c247
theorem c157 : Covers s157 := fork s157 375502780123 (by decide +kernel) c158 c221
theorem c87 : Covers s87 := fork s87 255239050971 (by decide +kernel) c88 c157
theorem c1 : Covers s1 := fork s1 238025561965 (by decide +kernel) c2 c87
def s553 := a s552 373086862043
def s650 := b s552 373086862043
def s554 := a s553 390266795739
def s563 := b s553 390266795739
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c554 : Covers s554 := Rapid.close s554 (.cut 373053307757
(.cut 373053307755
(.win [0xefcb5fa4753e,0x584b407c86cbe,486751681670334,0xc61f07c86cbe,0x4588ce40870c89,88503486605892612,807232149757454,0x62f12465c087f35e,901719247097070,801252048440558] 0xfe46fcb46e8282ab67e7f54166c5114eb4324c35ca88e14abd32638926a7938eb800e59b0e0bf158bab90d2d392400df1bd1aa9800194fd2eac5e2565bb8631bee7edf57869a39ac091e200e139eb72f2287dabe78376f1f6cf13d19482eb0cc3f02167e07ede4406f7811bf71a5e33a5a52cdb52ab92cbb06a006dad2819739ff150bbb37c5eaf0f6f5f98de39f04772cfd02b2cddbd3a4adbe1cc60ccf5b1f3f42e4ac842b099cc853388d30c1965e18db06531294654d82c8110740 0)
(.cut 375502780123
(.win [835209251026238,7476741475465,0x41d19a4c0871c04,0x2cfaba340d9e0e,0x437fa33990cfe,2150877170913,1922474504961,0x2f80fa34017c0e] 0x4be107bf57d8cd13d57bbfaf6492e49f3a6471b805b0e2d185c618093c604dbffbf62ed66adcf17fa384135d60bce1780e26125a44879722488ce7b601b174436581bf28d3001ec2f98280532af135e95765e0b90e51c8c85427ac87b45895966ba9c6b141cbbd7207d22b60d1d01349bbf249c0109f312b56d15a2a2ef7b62e9a40657065fdd3334fb186d4e36a6ed7fead6e55c9e42fe75d523b296ea2bd8a9dd4a7205da3deeb45b27549aac464c78df0888140838 0)
(.cut 235647456989
(.win [413509600177342,0x3bb54fb119e0e,0xe305b4c90cfe,0x7af70a7cf31e,89252760801,662538351361,566538316127374,648529855415294,0x90b337c39d9344,309068127236,659306684193934] 0xb1bc947e6e913c33d94c64e62657cbe03a9402ce669cdc8a3a1d7e8c9ba995ad9d750aff78a7fb861a5c4897cee2c0e079f7d2a3f475b85d1ec618ffe014344bf8b5066a8857fc4b5fc7b0a3576d88172f6f1c1e90b08afc3fdd45e9f66552032737945607c02783ec9296322a3b0519d37df4f42005ff52923465626838374349501e3630fad618a63aa35fbacd58b5672d16937e0d4a386a56e28b5eb317d18aa41e0a898daa833f46322050ce3bdb24408c77fe9c4af0881006c3 0)
(.win [439601526500542,0x43b522a919e0e,348569693916414,744311295201,518149436161,430517315470334,392941108228,0x38d7395c39d9344,139198815236,0x6424accb59c8e] 0xaaf8b16450fb67dd43dfa07a3b6c61b925898f9df5a045f731189801a16b8e2ee005cbc3d32e573d4b7fd7032ae41033fedb6a5950f43a35bf25118790d3e0d96f69a5cd2ce156269004f37ada0450d7ed67de2bc1a426b3ab71091e720d7e40643b3778227cd89d6322322cb86aa925cd1fd12127a9ed850970682027f4dfc4dae5fc364998e0b86f05004e39781043855464e245da93262fd6bb004a14c493e3090e74101f258243f57d521d82a04ff63f4f0e05bd863b66857b82d8041f415076108120743 0))))
(.win [599541516629310,958876188964158,0x9e5231446cbe,0xf4d7c10c89,0x663d4a6059e0e,0xffcef749664f4dd04d30e3f30e0e37d2e,72615406400270,0xb60df0780f30e,748170812388110,1258756836601] 0x3268db23db776e72c8040e1cec1566682d728823605284a902b559b09bcf782631df1d7d77a26357de827fc8529584293ad4af4def8caaba12f8946fe805cdd4fadfc3974f391aad6230e47ca9530a8db137dccddb3eff81959fce39706201900f766f2986f33a0345636acd0f0ef39272eee6cc4117723002045b4941a5281e389507af944c5a234124e46b5c6a8034062778421116990c650384dc6564ca1328057fffe119d0af2d8b671f91051184311476f102330063198406c416a643238ad1f8f8110568515d34174e111997509bb0b2a1d121b8a401fa386819b1a74b495e60881207cd 0)) (by decide +kernel)
def s564 := a s563 255239050971
def s569 := b s563 255239050971
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c564 : Covers s564 := Rapid.close s564 (.cut 375502780123
(.win [0x123a6f93bbf64753e,0x9819c8bbdfa4753e,0xd14fb047599e04,0x3dbf8c8eb3ec4f30e,0xb64a401a3d0cf9,699078578109440] 0x62f0452e0c5f641142a2f9d8e102229d7a04b052cca2a4fb26cba2d256a28dd0e797a3943a435a4fb1e0407fba9b986be9a1a36710e488017d3382867df7bed2fe450d09b261dd5d5f699e42a44a8c4439b1c4cc3491d0b836aa4f0dccb6b64431acf808531beb2e2941b656f727fdddd18e809a1340282203358014e4a88befb08236fa3ae848fc1d15b484b8947254ce05be5df321d5812a49a698a9a69de37a7f0b02de2b342a9aa95829e53627e6ba4be2109197bb7ccd1bfde0f7c04e5f29e04ae2ce4e02e55e2d9269fba0a875c207f747dc33d607ca9a9d76c3ca525b73e9b88ed6264f492d06d1af0b937e69907aeef8f049b5c358fb1610730eb5c8d099baaf41e3855f8e3ed03fdcd380f4e3f2ad5acc9e416738c049aae0bfa22ac2c661904d449be1451101a2db91e9df1be77cbe4cb4be03ccad6b710ec946ec06200ec4 0)
(.cut 373053373277
(.win [0x682a17bc3aa0dba8753e,0x1de8f40c7b708d9e04,0x1968d0ff6731edb08f30e,0x2d6cda45ad15090cf9,0xd6013da701a1ef483fe,0xe32525c6838857c04,0x44803cd32d8589810ede] 0x1acf216723998e2eb8ec1ea0ccd2c66bbcdca6a70a6b5bbba108f12879702736fdcd8314748cb344833a7dec172b8cf821e7de2220d5dd275b0cf4462a4fdf60300059a95c40b62ba788920bdeb28a282963a0368cfa7f781536eb697b3b42bdb90d2d27dae6f4b50cd92e7247bb9a8a7d7e68d5d7e3fc019bbcf30fb6bb14dcf2322e4e76870d6e60dd89173d5c250ca7a70da6129ffbf39b4171e2c53f771f624620206abcd6ebe1637029aa9752cb2d53229d0545159ec8c494178f8114ece2d2799a3c4c1da28ec11ffcee589608fa2c0a4f9f44600bac2142cbb15a94deaedfcf89154c32b3df41d7cd7e9a8a2778cf03cc205400a62528157a319e9771dbc3853f2139973c4e0804fdd10ab5055ec2c99ec580ee1039a0f60b1304204b7420fc54e81ea386088bd71c1b29061ecbca254f201e60c6ba21bc121a2a8a93f4806026a3cd7a50011d4488a51600f621fb4afc41047512229458815b99970248326344b28c108325420d4ddd45874381357cf010f980334007a98f108805effae0e78333a87d8f8840a3b11712701815a2e3bbe44650614e3dd9dc7862c6e79984b33c01d3c873b4758a0c4cb1644f5f1a33e9afa9bdf65c315835aeb86c4a6c7b8ba34f801607ce0f3b41163d9db16585e01781dbc08d0c216a0864a8e7c408251da232c14612f14135fb1edcc2f15cb 0)
(.win [0x18253ae0dba8753e,0x9e728dc33a46cbe,0x61c39f58d9e04,0x4f8d0a9edb08f30e,0x73d5825890cf9,578075176041476] 0x17046f0b52bdb11166286a9790ded2a2ed3ab368b21714e5c30d95e029330eb620e7cdaaab27c4f3fecf50a8497f02efa02510f73170192c9e06ceb20cd855916318363e173d2ee2b4b1aaa8de16096f1d85c5ee8983347683396602ac487a72a466436540ec6c92df371e1c59946605d44e545e9e9abd191196f08855edc3e4128c8a6895962cc04743e9264763517d4320948a40bb60001861a682b2ff642eacb9a042564dbc044ac93a002eedfdc15e72f7c004795a3a15e2057e00d831da09b2743a18d831da0836893e000532bc0871a5618a4b8a00feac955afea0b12311e049a5bd1e0c572677e0438783e28370941e0431fa5e40caaf7e11fd0a5ec0260637e7c9947fed04076a7e0d6fc5fe819ea5fe0198d17e00d6807e803e4648e14c1c0c44 0))) (by decide +kernel)
def s570 := a s569 235614354285
def s579 := b s569 235614354285
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c570 : Covers s570 := Rapid.close s570 (.cut 373053307629
(.cut 373049178989
(.cut 375502780139
(.win [0x269af1ed115a8940870c89,0x5c712f06dbcf88e374,0xccb85f7d9eb8b59e04,0xc8673c9d71fb335f40cfe,0xde505a56649935e00bfc04,0x22e418a2c0ee1a3a27e00a83fe,0x19608718d06c11be2be00a03fe,0x24e2f7452a88635ed06fe,0x674d2bca9538b803bc0f470389e4490df8c89,0x6d12072af337a4b99cce,0xbc83957d0ce635f44cfe,0x2268736f84d6dc2017c2e] 0xefe901d8a6f8e550acbbb11ab66b53dbed88c11a1c561ff58f2bc9bd0d3552b435000ec498ec1d743fb309851ef23c0754422cd71458a9da50c16a79ec4cc54a03c235cf1062c798c2cbadf595c812728e65463109cde729a2c64d4826f9ec7bbc01102ffbe82f043ca7f4b2b0bfefc85ea87a817261aaa7504d0b3f9fb2ac11b0386a09f61c0a28193588ef2d9008ec7e596ac799c67b9aea3621cb2b9ae648056bab63add1b5634fba44b4ac752e655c97a4d391adf06d7e4e2ead06c3cb6ad75860b1328441413daa345868e38d53477dbdb277a33a4c6d5c30c37543a026edd00447d04e48955fe9c4863394693a946e2d4b3144d10a977276ed547f063cadbed3f113a5bd9dcbae5e0bad5caa50ad303cb3da6a6bb8569f9fa1bf98584a69fdef03414b18bd4272cc9ee0ff7064accafc261be0cb505d937d841bd87457f9f64b416ffbf393084e7b4983031f89d1b7d75712fae780feca1a0e4920655991597d849869d27d37ef4b95329cdeb449c1a26a17201ed017e084771a3f21a7cb318dae298c5db663843b0127389c8a66c3353a37ce692295ce50bef4bb512de459f87f36a1ee86d74969c5bee0b7c8cf293b8ac79474ba77103aed216d44a1a755490f67526cb261e9716b6bfe1bb2c90905c102e7a8dfa51fa3c273345eff2e428fee24631f5f28529fd70f40b850428c284d05a88311749 0)
(.win [0x132f4141ea5e58753e,0x3f49032368698e374,0x1e747c103ad359e04,0x1b0e30dae0f335f40cfe,0x61f061bf4e6205883fe,0x12418e4055a335ed06fe,0xf6083da2df135ed06fe,0x127dca3359b831fc1d7470389e4490df8c89,0x2f0b2ddb6a9359c04,0x1abd47cfaa635f44cfe,0x99c05cea13abe2be00a23fe] 0x4802678382005b51863a38bdcf3352546ebe4dcbc080533d7409fe3840e390c97a0603a1322c43492d59edab410fc55673ebef2a9ba83bafb06ce4c45e89988c51737fa13ab5ddbcd93425484cdca22424319f541c074b7d59042cc4cac070d42e5171f58befb8c80dd2a20f4eca350799f6e36b9c31b89cdaa74a73a3098ea196b9b36410ed582e162fc7ec6365d7676a917fdc5b0e71a0d8c297ffc58ff696c5de2dd5a9b9d6987bfb06871e81d9721d892f29c0910a498157e54f9589c5836c1573f45d41ce312c3b5588c4f942714f148d0f9b9a9b34d9486903964f242d688fa17d8ec3ac32de202b9413e31d9047f973031c89cdd2b030e480094be1f9589dfe5cc0c71efd7e17270a7e8c15397db82a7955af11c54596ea019bcc6a0a20e21d23a78e73e4341b9f307bfc9e99f37439c302cf97c1ccc2631625b48863070558c722bd80c3e1cfc354fe183a1df6eb065f32e898ababcdeb84ffaf9b810e044f4ad7043918c7293da9f42dce7b86e7911d4c6344be40ae5f0c70bf844a8acef15ec4050288e8f81d55913241f00b65187d26fcd9ee29ac9ee20dba1d765cb8c82c1444 0))
(.win [0x5f6bd0a17ce374,79684186788175364,0x246f4a1a4cca50cfe,0x104b402a6faa00bdc04,92413325538821880,93561731246322440,0xb9c28627f8da00bfc05,0x10490747adba1cbf823e18fb26ee206379,0x16ff04103899c04,0x2b2313dc67004f8,0x26812cd736b438402f5] 0x277d1c4b9db0e522df5a88b91d2c5973215cf9450b98bd0f344d3600ee50763009e3968c485dbb3d44468013fa0dc19dd574a903aa617a8aec5b14b79a10976fdfa71edbaa3fba4a5c6620329a4c032b24c38e002d012027ace2a3cefb012cec3a263b6870d330923dade2930f28be4770e96e8186e0510f54d27af0b5db8813e7af4ba2bd6f0e4d243f38843e33128137000c9ede4e5d50b290e3c242a74bcff767f2222f94fbc87c861204c6e30eb779b23c372f06e871b9011ff3263578207112da8c32fcfcf835728eca785418529e8ae61bf2cbbb51ba0a2201ddb02ed444251ff4f4e82868eb3dc0af74702fdc6f5de080eea28521f3671b529a6a73f6cdacc9085f71b758359e58c3c096082377800c889458f06280c1d3e106b19471d50d554bb59214eb2179f364162f56e19ec05e4ec2089a42ef7c3171da57f0895caf4ee005adc1b7c22940dbe18062254a8708c18b1e56b0c230fc4 0))
(.cut 373053307755
(.win [0x35592c4bdf7ec753e,0xa9f5ed73019e04,0x56d307ac73ca00bfc04,0x29bb7b6118d0cb9,0x14c5179d4cca10cee,0x44f8836b18e090cee,0x1e3b5bdebe8f313,0xe732f94f1c443988374,0x30d6991092c0cb3,0x179bf135a42718cfe] 0xffd79e1c6ded6c90d5731e89e89edef23c8281ca7d5b1c5dec4dc4539b1132916aef56858c41affeb5a07620720626f9f06f8fd220d985ddeeaaab4e0a7a0570401ac8d4caa10ec2a38226952b12663017ea78727e37ff5377bba1b074a11286d707d6ce387087f9896ccfeae1f06c43c6b70001e8ba8f8ddc90351038e14ddb52e44074f39ca7b4a87577035a3e196e3b4b0dc1917496ad1d37961e3ab7cb883d00db33f8542fd349f9f5e19f92546dc040959e703a30c7d1999db88cc4d938427e422f2c0cd4fe72f369418c5790287826bfdac711bc9dcdfe60c98f3f8e66ee48daf6b2e262fab2faf1901718aeae6c715eff89bcdd86d75349104d88ae3edc066a0e90796e75a6667a0546e98560c9a5a730ea5358b4a0560d226837aa4eff6b7ee0e1b171f8f9a689c2a83d299745153de8c8b524c3b75c94b267bc3894f38b14e3a036d5c6c8c0812d78b95ef0e177812c33747afcb3093be8240fc5 0)
(.win [0x3c9cdf7ec753e,1912209476745,1895223631364,0x99685b4c50cfe,0x7872d8a940cfe,605526141701374,910125930122494,0x67762c121c200a83fe,0x4760831c0200a83fe,2384564712195,3437730788097] 0x3da42f91d877dff0fe92f491ec28f3748f289da1559d775fcc07e669aecb512f3f98b0f88c3ffc1620f36323961e035f032ff395d932011712a088f2596fe3bfb2ac0d4d7e50521e577f6c5a858fc96a2b441a4b4ec63fcc5c1e65bf029e975e27a47837166513c0882a14904aa185068c3c3f97828618587009f08986a01472820423709172ee02617c80c6d8bc78b115d96f14ccffffe2dd6d010d4d28b5e395c104e01c77e3069b6ea40b9751a1b3002d332a81bb968015f7e0a174365499b0226ea940ca575258ccc0cc1307c0 0))) (by decide +kernel)
def s580 := a s579 254941715163
def s591 := b s579 254941715163
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c580 : Covers s580 := Rapid.close s580 (.cut 390233176939
(.cut 390233242459
(.win [0x768636b0753e,0xb87336046cbe,0x24324940870c89,572901658004734,302937862925,0xd3e60fd99c8e,32650605727438,412705983175] 0x96d59be8d84f8c1f94c7caafa288bdb2b6782975795c9708de7a0f8f05a48a55133d47d59094c1b3d04a7a11bb96defd8f6f15e5bf616160d34fbd0ae864a542c15f775020d06cb977b932f83427c5fd455afae52a8108024386aed0b8b9931bacfa7330553395009c8ce5a011a43c3a63e8af5bafc260530537f0f01dcf592498005f87467eb63bd57d997129fc2a7477241cea4ca5ea201dddacf312ecd38810063c 0)
(.win [0x30a6ce21b1380753e,0x1edaa3fcf959e04,0x2e22902abec0cfd,0xbca5cfe180f30d,0xe10334d2d59c04,84445956785934018,0x6283073d247312] 0x411909aff682dbdd0112510926a2dff8a7abab8851a07b0e0ca741d2301ebe191b5ac177dbbdefa5f1753d5216d21f315e7d176768f910a04b8b2e404eb017b17e13e6c831ce5358bf6599bef0d7152d3ff6fca4066a61823cbc01153511dec49a64f4914077b52f6a0c324146805d51e13b864c14ba3bbe0c6938443c2e07bfffd2ddf5a9b1443b1a8870f774ebced2c6560feb55495336a0151651706662bba2d87a869feff42817deb94a40c79aad74c3af2f5639316047d7b6b7f4a96bb8da7cad7f679f4e4fb958675d6ed5c4112dfab9ebd8a5449b4688efb9bfc0c408a7bae94b3f261d57ed41f6feec44410de7fc7868a78e022ab2f542322a59e2c413ee7df5e7a9dc63a30a8b07a5630ee4ccc304d64620c1cd35b2eef0e31685a60eed7367a2a4566d4144605e75346103085abbfb09492cb9bdc3961ba2a525796bcd8438339dee46af18e10957eb39b0f38889090c6f989e1fe5fbc83181a65a8649fa497ac8a0bcc79b4887eca19bc808ac6f5948220fca 0))
(.cut 392682649307
(.cut 237761313517
(.win [0x3fcdd82b9df76a8753e,0xaa24ab18c7b19e04,0x3d32f022cf5b7290cfe,0x616126845104f30d,0x380f70a3e6c4f301,0x124c521ea5e18c89,0x3d2d04df25ba05fc0e,0x1a1e0ed5e073905fc0e,0x198f8407ab5c6339,0x3bf7a11784f56aae78efac64f4b85a531d8163bc0b,0x3211972fca585be7c9a8c11f690da6539] 0x30d6f98453041a5bbc3251582b792938d5d2b3ddcdb4deeebf0286c40ef93aded49bf4f8477cb3fcf082b229936670877b6495d2d2f3a0484ebc4955db39d0db4fa142936bfbf760fd92b8ff1bed8eedd6112dc1231101661497a216d15c46a928a61c76ad8cf013a92da9a173c54511aefe5bfb8e5f804c759ecc580be6e2ec3fc378f1b5228d1422d70c15c94a7eab974ac78bbd9d0fa4a09753f2d9258f2b41fea792ab2760173005322c8fb7402a4f3c55f0b66ec571616bb9fe5cd66be7816d115b32ea97626c6a34b2cbfbbc4e929184d2f4a1a9695d8f2d733a9f15050c197ff22919dd224f1b852a1a688ee2719cf4548149dc3a893de7f1f8f956ce7ddfb0487af559c23ad7c5fc3ee61f0a07b1e6d6533ed492dc5b63f742437459a9eded49721353a9db18e56d7609644ed154793b523dc2abda112c596105f7d7894fefd68430cb5f335968c9d233b81970d2d33b819641d18af6019ee005842a0c16441553d7a1e8bf37e2999c0bb9971899c01ec91df95f83b2548b7999cfccbb2975a0b46c5e4e5968b7114cec760cff0a8fc761451339d8750e6f21d90eed27ae4074ddd6052912591c4369598de989c829134a 0)
(.win [0x723c9b074753e,0xb550f6a8753e,1477976366596,3094706916605,644032557837,294343773417,492387798153,68613076024334,0x6e0418905fc0e,1477852820225,668304958265,652212800713,1415436147716,133311302881] 0x1e358cde0d1743cc977426251b01a2eb33ada105c3432cb43ef3b8a5ebbff1b8a572505a7739d7b42262589dc9a221daa447c29d7e8857f9dcc8c599235b0bec9819f83c69defb945b64da89f8674c0bbf12cef544c94c1b6dc4eb8c939430cfa41668713d9412b5bb93aaeb1bd20fb7fe10652a81610852a0c356c828e58609cb6a1ba6b2929806c6485c5c100e49291a2d414a40700687cb21baa3aab5a389acc39d3ef6a92560dedc0c86eb04b8be14575a0ca0ed14a11073e 0x317faa9a69c1c081))
(.cut 390501087965
(.win [0xe4414bc98c99e04,0x2f3d8b65be100cfd,0x7f0af11ea04f30d,0x8d9bddf1d8cf301,0x285a6b2838698c89,0x7431969cee986dc959e5c462aed2287c84201fc05,0x1fb9445b9942374,0x2a060206952c7301,0x10c5c03b7853c8858d9ab08e5d0d6a9482216202f5] 0xf64ca855f2b0703b02e3448868d8404128f2422a5fe30f510ca279b8d41a2c46cf869e77b98b30eadc33ccafe8a921e878785932f30d11b2ca833990bd9d7050022d3fc8f17b8dc6061feaa05f53dbb9f2a16d0cae89c7070166eaf18ed32afc57972a414b0d98fcf0ff632550c246f2eba0e8b2c3f27dd07087ce13ebd97cf46e1a15d4699541f6ee7e521356fc6a9fc3693f3c89d4c245928c64cf6c2a730479a3147d93e234757685266f011918040a3fb24e700bf2860332cf80325eb74dd238a7f18ee7d482df5a12dd12d2504833bdd8fc63dee2d49720684f6073186fb6906184486e4909c01001b438000a663eb3610a9254f778c251ccf02c22e272ee9e016b0da3af006c8a8f174026a4300701a0d09ec0e482adda4773e92f26a46eebf1e8690d660277f09270019dd7d5df84b72d447a8414e45ca0ec1565788e0082d156794c89d27cf40f808a6be567561e491933e50e390219b00452a8889f0c1341d1158436bc2834c41ccba028cd12c55a4b4e5b15ff018b20a251146 0)
(.win [611163921741118,869546037114174,857206791684,2512156364029,216674398989,250333990121,789910450945,443513187365694,926694870153,503969086468,0x89109c86fa09514209043680909fc05,0x74ff52fd9e8e,274508555124,1147779445505,0x442fe8a5d39e59c2106fb45311e02f5] 0x3c3a0fe53e93439472dcb24f6ff095eee7c3561c3f353b1248ae6693bdb22f917e691407dfc432f6669efb0ff850f371108b5f12ed96ca0bd5260140e8612c5f9927c2cbdbfaace0dcd28cb9f36de02432d564459ecdf0cf513250544cdc38cd0dd06f280f34d4473d1afdbcc1ac0b3ba8b3fb2efc4788b44a3d5eebe13962900959b308066736d375144ce7e7d0890ee1cf8b615b0faa807cb90f2fa2103f04c08943ecab898584b4c203d8fef8d5335a3c811073c 0x1033a36ddb549418101)))) (by decide +kernel)
def s592 := a s591 390530520795
def s605 := b s591 390530520795
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c592 : Covers s592 := Rapid.close s592 (.cut 238059181789
(.cut 235614419821
(.cut 375502321387
(.win [0x4fb5ba610f48ef8753e,0x6e4e0b8d41c1d9e04,0x177ea13a1090c0cfd,0x6ac242819ac98f30d,0x35e4efad6b2a06374,0x89f0b867e63187301,0x43b7231836c098cc9,0x5f462ca60d98c4cf6,0x6024354b67c1954a4e00e23fe] 0x2ccb212202134c888b0b0183b1850203591b6affb08eb62dc0f8a1734b5001b410a52c5a5df62ae567ad7bda5e8b480c0c2cae2b90455ae7e58c6904c2e61471d57d22a42d92aab535010614ce33c48f4f7c748866d2e8c583bcea081aa9bb3e48b76a0ece6193b69659c5fde17c9df5051fe7621f90aa3f7ba9ce84140d414c517b2b845f6209cc183a88ba9207f982c2629c32e3417a67ce132dd3f491e41b88370ca51831b3e2dd14cbf3e2833c39782d027f4ecfc4e0eb15cc41e7b8a9d798fae63b5cbabd8c187b5149535a5cf8226712d15d0609426d45a7f5c93b358e247527af8f20f8cd05721557968d171aa55336e8f9f721b6533865f9d1838bc3b2e83a3950ee16ff418c4bd8a57c4e5c3cb1c420b0311f117b7c6a4e3260d09e8aed96e23066728b0818991e507af2c13ac198946b049c829fb1a6603da9d6d9067086ef51ea11460ddea3d4228010b450d1ddd921629f9f12279e5f24869f9b0967fda595b6a2237972b56ea10c8d11b737c70e7b71668480971c4484d7396a5a6d97f6618aa4aa367ca4d2c6684e58c11aa951597bb217df711f90f820935d624f2f8210deb7a636892098796d02a08ae9889d06430888a199946f20a6e75836fc65172bb5c41a00eddb508f05a20f9a56c44918a2d144b 0)
(.win [0xeb19b6062c1d9e04,0x107bc1928990c0cfd,0xb2c0e7df1498f30d,0x8ba8a7baaee40db30e,0xb7d2ca6feaa06374,0x50a6843bd3206319,0x1282ce02313187301,0xa9cb6be5cc098cc9,0x6fb40369618c4cf6,0x1bfa4123f1c1954a4e00e23fe] 0x21487738b6cf1154e2c401ad231809b6cc0eeb3cf367740170f36dea7ea6c359a1035072394495b198ea0b1fb826cb69161c4e9182580beeb88a644c5424400a1bbb3b48f7c3d78ac3ae817178927cd9c7c72e30e4cf6ae3a9a61d48edd53845a2d00ee619c9e4d456f96b875f78b764f7de9779e1f278712436771a854aa9037d2d407939c28e31d462696b94d266e9abe60e278957a0bd6560f7aa9c071f87818273021314c09783bba895097d66917be43832b6ac46c7c0afde78a5f361d9e02b245eff7e20d5f6b6437edb6b2bcc1b6878a9f226ecdbb908a137f7ae68abfd2ea642e18514030f9e5bc74d1ec70070169238978028e5157a7cb26d2d31aca373dac78e03656042db169366d01c7e58d8b591e617d40ace028f6a64356726af3c9144ba683ba04b0463e5fd0ce1b6cd17a0e651c371423fa0184c0b4eb660562df3101504027b6418da02c3be24581120fcf92ecafd304a93e1bd9ea9972914bff50920a93a655ec5798e8e6b78e154086916c4909b833dc3ce0880af30350f1455fdb73cf382115167cb2dc10930ad5a896183afa7bd8020436367b0c83860dfdb84172d14add29d91e6056b8072b26489085d503d31c08305dad748b646af27d08a2a12cc 0))
(.cut 238025554797
(.win [0xdc5f54cb8753e,24628080778756,21913745493245,4922461975309,0xa49a3187301,3612001012937,7206699811763006,1245557559037,0x95f83200dbb0e,0x92374819f0a] 0x4057a4c77a25cc45847527010f8146ec359b24f9a35f4332be8e9620307eab54afcf62202fe3f10a7f58eb7682fab22095d2af6cfc8b142e99d62446e9b92d0c6396c1cb8139b4efafe7face7c0fe569c7957f3ee341d05d085b80f0d500c6081e45c18fab3860b0b2e069a5fe784037bd05a3b4202dc6bc1981c107ceb8a2ce0b020f9d61c9ed35908fc571234bbe28213b7a88464f1010837d353a9188348ef0c1059ec84e15092f 0)
(.win [0x37788f54cb8753e,851213060775428,0x42e2d19040cfd,0xc2e38198f30d,0x94f98aa06374,37306675258169,463490508157697,82904881925321,0x46556748e48733e,0x201dd7d50219e8e,669063430643205] 0x15a378e08921a91e3c32692da4e6b4b62e3c33152a2b1396ea15144030ce97a872fab87797ab173567478f6784056aaa3c75fb97d7a6a7afc1334f69be36cbbc8eb77fce111b1198f42ea34fc6adcfd01bd0e364e51eb7193b3404b2d87b15231a1f20e6c46de7596abd4509968067098e7fada9d56b8ef7d2d4f61341dea1bb0c5f5c34c1eb58d1b1a183fc029dd29861b5a2c0beaa56704ac103cfca6d6daee0165ec2ec9f8c1c93708ec6775e8ec8d305e620275fc03ee35089cb9f92bd9f3ba12345e8326814bfc22700eb00985c5c605c64f7cf0fead601f408b8c0693ecf02a586fc003d2443f50f6f38702129b2ee5cc1b0b3b 0)))
(.cut 390233242459
(.win [320481126544702,501380841540862,249126456573,128605549325,0xea0ff389b30e,65054199034,400894827524,0xc85952fd9c8e,546659732167] 0x244b28fb5dcfce785850458d411ee4bdd096ae6622752da7e50de33aa3aa40320c80644ea069677ef5b6344fe8561c8403a09eb391c7f94cbf660d2457db7768070a0e84d7571fbc782e880167a47d1f67054490eefcb063bfc37cd5b716c60fbc77c721c4c7f8ccd080cc0ac84ba35cc4e1350de50d42a291a2d2864fc4610062f 0)
(.cut 237757127533
(.win [0x25f34754c04753e,0xb8943748e44753e,0x9f882cc019e04,0x67413f90c0cfd,0x10504302d80db30e,850179071429882,0x35bbcf54c04713e,0x1281def48e44713e,0x5ed071887312,0xe6808481be05] 0x4ee71ce51568aafc61a85d3a9af20133d295edf8379b18da04de7196db2a4d0e474503bf35a08b98def0fa0b49ce28c23a27b163b14f599744696419760a91c266b6928df7ff0917ef3c116dd41e93bcc7183f1357f324b4c5d1aa07e449f11ae104610629e555d2965f07932c88452bbeed67c47effc5da0b67f0c0260a5aed104eafad516a3bdad564a5cf9ff1d26d31d0c640fe7ee4214dbca47540fc8829cd5bef686329fd667df3a37662bdec1f0cece3107f29e3034acaf40724b5e10337a0be540792be1887f225ec434acaed19499a2f4c441e33ec450d7cce0df161fe096f37ce10ec5d0e298499de58368697eacc1c0c39 0)
(.win [0xf66d8c1d9e04,324351787011325,53807577582842,8117691456516,0xbe5e754c04713e,0x3640d748e44713e,8697510465225,58793833034514,48342568558905,0xe22d801d9e0a] 0x2d51e08a40cf4d82e3920cbe6db3aa60bba8f0d83f55b2414f0fd07b5bbd53ecca8d02ac283a785b6e09d169d3d448e464553a506ea3b13d98859e1e32c45490ebc9b6097403c46e9925033ad741a97f71ce373d916853e8256161c322596dcbbb6e2a403b77c73289adf78ffd7552bc36a737ed10bc84f75bfd6988dded965207feb8a43779ba8fa00c2410870880ca7ba4ecdd7bf713d37f819bbb8b31703ca47d9bba550f8e1ad0d3ee482d59e7c6595bcf1e094fc9e259e31154b96fc8c10c2ba0ec190ab2 0)))) (by decide +kernel)
def s606 := a s605 375502780123
def s619 := b s605 375502780123
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c606 : Covers s606 := Rapid.close s606 (.cut 238026086125
(.win [78241250702654,0xc69d300753e,83561094148,60312229608462,8602064878606,0x3c694c0866435] 0x9911c1fb471d6178fa86158275149adfe4bd2cf8d2625ca1134923d968af4e0622955c300f89448c03002adb82763b2f4317718bb922f62a7340c06887441ca0c051a 0)
(.cut 238063834843
(.win [0xfaadb1f54cb8753e,0xe90fc4c9aa0e374,0x73abe55a41d1c04,0x1703f6580c1d9e04,0x23e4ecb87c96190cfe,0x896ed3dc9140cfd,0x11db65f29798f30d,0x28378b28c940cfb,0xaf4fef98b550097c0e,0x262dff6f25046539,0x52f8a8cf570007d0e] 0xb48c8a4ce7f2193e30abf0664db10dc77ce8f0070cf2c6497d0cd50f173ba034ee864c294f22f045dadac71869d3eb54e0f3c579d24bfa2f342cf16a58bfe2aa412b385b1bd7bd0b0f95ebfd0a78915dc9e51cc4d952fd31224842ca4d38435ad0c68d68b1e827df102ec31bbf2a7bf016335a1d8403220035058c2ec3e3e98294900ead3fcd4d27241933446e975f294ecc604a5c7bd9fa333dd714fb71c84646b19a644f2055ae1e8ab75e707a621da70ac1f07d9567629ef66474cf08362d107ca057fe2d10d445663c745b3dc6f8174a426350d6ec2369ab0d5db7c105d3b91b34a235688d6334c6d111004885d5a14391ffb1cf318c9a27628ac4d54ddf02126e1677f8d11a789f44cdb2d8b16ff480e4ca97348b4f225239a59f0e5b4bc184ed43dde28499ec30f70278e9c70784196e9282c409831fb1e0145890cbf08325f058fb99204cf0d2bc3b789ea5fa21c253448e630613e7caa43e569d82910bc3862de0996e1464fa2e8f0434a0d7895b5091327d81c18a5da09146044641b005d0a2787f12b6853e9a490d540aa48dc901e0cc2510ca 0)
(.cut 373321815901
(.cut 238063834859
(.cut 254936996717
(.win [0xaaf9709623b319e04,0x2679806569c580cfd,0x39452a77d83c4f30d,0x59344e67172780cfb,0xfbe113f937f786539,0x12ef9df49b5219c04,0x5401b54e49a482fd,0x6278ef94abc1c7c0d,0x250cbea02847047d2e,0x6845e9c1b64c7047d2e,0x2460018cf8546374,0x3808a38c2769483fb] 0x2762d4dee102a57b7fc5377771ebae1bf4187f8e003452962fa41457a86f718916a3e912ee3c74413a2b352bcec438b51822aed95fd97205f07c9aef1b596439e3ae00bf88d8e9a81d334facc0ffd3323a5b49ed3b4a87b42d2d558edf59b7c82eb6d53c05c129518c2b86ce0b71236fe73e8df55606f0b293d925d64226954f18ed25d882abe47b44b761705860efadfa31d41ec36472f7722d6d86821028f84db0182f51b4b9293caa666a3d30ca39a7e358b2019908a8d34e22c864217172136689aa8668ed2eafa6de1a799b11917fbb8ab7c97c00cfc4029b480cfd628041bb6597809e9683693a730e90548dffb52a676d5341ad0ba3babb4dd5925d66bb4b3cc6442ac34c24afdec065336c087c32d0dd33324821ad32260baf9abd869fd4f15b3a31f7f793c8b13d985f917e390847f9569d7faa9e422ff247db58fc09e2b34b3f2d5ade989c02a0c0bbe1839eee2fa01718f99aa00457ede76976ad4844a75028dd326b1cc13376f722c1aa1a8cb17d47b9c30b65671690f74345cccc20b0747fa16dce3a53ee9df33033c6f692b6b180512912fc81e3a0ea1f690cfa2a5fe154094e6f6490600c783f1b98c67d7888c49d8800b79b26a36070168a6c9e5100a13bc975db55ac6caa049091d1d48ae108a2c144b 0)
(.win [0x29b9dc5ed1b4519e04,0x8bd6ce89a5ba80cfd,0x1705b1a70ae624f30d,0x5182fcc9e532bbdc4cfe,0xaf465b29e86b00cfb,0x3daebfc779ed25157c0e,0x48f0392c5481686539,0x712b1bfc732719c04,0x18700f3f864d9c82fd,0x146489edb400347c0d,0x29f090dbfb25252d9e8e,0x1de2cca8aa9847047d2e,0x38429ea87884e6c41083fb,0x12f86481d17e819e0a] 0x170fe0ef775c3c88929bc9de4f12b9039c4fe06f047697ed639cbe9a136305da616e2627bc7f0f6047b0e2febd99bdbce2a500272dd763efa26f8dfaddbdaeb71f32e3faba21dfa91c01768abd42a64649e403a022033d9f8c27ca9ade6d4178ecc7522d1c5687340afe1fb9beaba23ae5ad7a7d633c7422a7fbce77bb4d0d60d1c68d3f50089ba7973b9b8c65a3e8877a6779c867468057f29c296bcb8bb3baa25f20591f8f5806adfa7023b2b042cfe120bf1d3a14b3ae9a069b6ea4286b5289c6ec3169ba6373048411c3788d082ddc3496359821c476f2a0a48a3f37bbb55b0a0b4a4c249f59ea3ea0f41c520f906c06a61ede6ee4bb03410520b292fc69c77e9e11849da00ed70328f91f170d392fa0c5eb316665033bd8c0674a84386367efc04e1a78ce85196a4eebedc7aea553bb3b4da9489505caac04c9be6cae8a90090412f8f6a7b3ae05e348f413e10f0dd2425813fc9a94e368f18620952aa2b574d216e4006ade8ee88aae64a409a1756af5726151c060bdd41376e0d44b9ee9394c0583f7b43a3084cee7306ee2d4d3db9a471012be64085dc44cf70600627404b87123769b8e579fe9b7ff6005db7f429d5ac7cc3b32179780a374280cb7a0cd9d67e94ce40da04ce0e1470c66b875956bc47ab3f69e4c328a2e15c8 0))
(.cut 392414213851
(.win [0x2c0c713d74c61fe,5452921237511684,0x7a3b9de100cfb,0x24234660886539,0xc7f1995fc7d0d,0x9f65bfd200bbc0b,5380077643399933,0x5bd36e31c6374,0x5054392431586de,6346293184142859] 0x2666aa82b61dd473f86c60ce7a57a8122bd640646fd67d06dd87efac134019248638cfffae0d8233025b908e7308e24e4c06475f2eeea22f72679072ef31562f15a2be7261531a58a1a6e067d9a2c0a0fc3e5b989a24f2e89924d3b168161c04e5742e19d0522c4e371be5c6bc4058281058ce25ac07505bd54815b21cf8c2823c95910c4bf7aabaa1d2354b717f3d51895a19c74dafcbfa4a90306cf63492b8b38f87dacfcf4f4484ce446f3b1762b711c9f0b83296b7bab09a704b144af804ac1072fab17896a81b92801abe200c28f1c3f00bf301f779f4948fcb3fac141337202a66fd714b2c617613bb49fd0a1d0cb6 0)
(.win [0xe166546599e04,298247792997131,0x581a3d5200cfb,0xdeb1c97306539,382136788745485,0x3ea5742799c04,0xa1f12614482fd,788427997740321,88181923144564,81218952262945,862542453398538,0x3f8d8693c03fa] 0x29828b76bc2861392dca4b9286253f988dfbc97a552910f9696cf23d8890424fef9f641fac1d30d8d72b031bbabf18d3131d59688d29b12b53614a4e4fd7e317a024863d7cb76c55b0ca17d53f3415b2c218309d53bf52bcfa8742480d437254edee3d9eb53e35e3f28a8f05a615e0b3543c32c1f46799ba8ea0865554d5b02997b8b2f8d517a291c30f6d9664c0892098f0edde051920558a233cf9c5fc2fdeab68aabcbac085429546dfd5c318eea94396a02eb4d2eb30699218c21f40968c4f0bb622602b09a36aa06f12a6b45130291c81af8b7d597290b1e23593bce1ff151ce7045d8324aa5b2a5149a52a074b98bf99e4188378a1c0cb9 0)))
(.win [0x5b08a4c999e04,488401708518653,0x4947848200cfb,0x3c5aff0b06539,0x54ee77a4c7d0d] 0x121c4729fd250841b9b6849efa26a78438583ac49ae5cb56f0d4fc205b7d7543d1032ae4ae6c88a5d303a1e4fa767bac612910a29e48b8ae015f9a28f6b342c602fb474fe107aaf3dfa6ea6f0458906c2c5b37eff8f00863b189dfd364b4c7c53047d25a4df085b71b40bb6bbdb5b7150520417edf87be8cdff8c2ecae128fb745b7ca172d08155a5bdf6867cbfe445580540c4ce701dba1b21078b0825e82db6c38a3c0e32ff3dc5ceb18d11c40b6725e83ef8af67fc259d674d2604a5fb03347a89b67d3b1be748b454bb1dc98455017b11086576d270a1ec22c0dd994f4497f90a1b0c36 0)))) (by decide +kernel)
def s620 := a s619 253096220381
def s637 := b s619 253096220381
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c620 : Covers s620 := Rapid.close s620 (.cut 390233176939
(.cut 238059706203
(.win [322332614489406,0x6ebb1ad06cbe,82055076868,219267309060,0xec57593d0cfe,290967784701,170096128781,171354206987,168785612027,0xcc228b8883fe,98419702788,131150224388,0x6afafa88be78f333321092794c4d1b0d956451ab8c89,0x877859258cee,0x99cc1aad8cee] 0x575fc9efce2cfa361379a1b4d9d6aedb97fb27149375948c57c71a67ecb58324d9d5ff62ac146b6e72d3d99881d60b7329cf33b3cffe9b6ce85793e79b46134b197799875a757485b9d4539a50856844978898dd75eaf3b63769ba1275a7eee3f819a6aeb998ad0ea7c57f960d4fd92e3870c605a4ee404e45cd66c556af6c251b0659eab0ff863c2ffd96ac7011619192e37292caa20e9e1c3dbc1099cac810063d 0xa0d355d75a2d8da9a99c1a082)
(.win [0xf69e5d34e99e04,0xde6ca782b00cfd,0x2588f9390cf30d,0x671f98d6f80cfb,0x48d2568d57c04,0x59a6d8b099c04,0x2995710c2524f876163b8241ae0df8c89] 0x3fd8e748c4e4ae2db94542f99e7ee3cdffad8c872d7b4ed60371950f12786b26af0569c362e466e010c1cd0800b7ba05aee48eb59592accedd454b77f6ce3438be053d942ce358d29e087f38edcaebd632032e47be74b3c55590c02709308dc8f565c77a235b3a54abf133d3512bf294872091b3f70e037a736d75e6342abeec59a8875e434818cedb8c212ae4f909a060750586f578139c28d21d9d72518024db5841704d4041f2e87feaa9c39f4ab0a2c66ef968a85e8d08cc3e562adaa72da922e05e1f13022b02e5e203f0016df1ea0767620403da9f0592e310cb2b0d459dea239eef63992afc97522a76e02338cc92d109463a51d118b3a50ccdd6e595a1f6bec8ab68ec394bd96f5e87a8f2d5f32ffc49a887ebc8e0c30a10e30825aafeca3f56be4faa5bab15e9d32fd82e0936008e65bd0b241c90a2f225046b196ddd6486078dec62c1076c9da52687e76e138a6e13f0b936ec335b25b4254b4f6a24cc6d89c3c097e83315590f5923c2caa89a59cf79883565c6601ee9126088210e52 0))
(.cut 392682649307
(.cut 238026086125
(.win [76363425412414,0x8d21e4846cbe,107741777033,25168289284,0x695f3ab90cfe,26320975973630,67111328772,79799373558558,60347708161,36755235641,53880029576206,6786219061437493] 0x181a4463450904aac869e1aa4982efa3bd9f813bfccff32878d3ba4ba41ed50b595f3981a3230373be9ef3672a323654498504e8b9c526c7c59b03dbd4a2c4604121f442340a1869a5aeb3080829e399a55161c370511acb051c08a1e50a0723c511982a5e10c422c80e05a9 0x1a6ac5ac75dac10101)
(.cut 255243769707
(.cut 235878660973
(.win [0x86e5aa7fdcad9e04,0x437e43db9d640cfd,0x525a9023e348f30d,0xa497b2a8d4840cfb,0x1a44b8f9f62d9c04,0xbe18dafd50287301,0xd5dd229a864c03fc,0x1cab81f2d6f97c0c,0x26b26c6537cd7e00bbc0b,0x646fe6a0e5486539,0x4ff350b364918cc9,0xf2c884b7c23cf026fe] 0x14635415860770213c4231165d27bca6e683c6ce0964ad33a8e3485fcbe764d90c0a7b748bab66ebdf8307db17c5fa949e1279d7f7654a1e7fcc1b1a66d9787a1eaf52cf04d23fd7eb243b9d268ab8d450624848909204d8c3e382a56aebcf30176a62c0c83073c310a862342e9223bf72bc5a0d00152fc73dfb99afa497aef37eeb76200669908cbe8a793baaf7bf58e660e63008eee44cd184aef1012dd1a34e3eac583c9280b1b6f5d683db6e540fe5172418e41ea6f092b10b4b7268fbe93c8607c944ffb4f153a44b20ab5fa6e4b52fa6461f8c332ae961c34b2da11c5c7a784abf0e109e90bb241cd20939287e7a47e9396d8a859c4b95bbb50c2219bd48528b51ba1d1d90808d24d52fa409d406070dfd977546261fc2ec8cdb5b80849248af34dedf61cc35d2f9f32e9506261bde94cec6cf39c30c7bab44cca3962f2e25cc3935a6f6261471168db5edd9e00910cdc47deb157eb581331bfba29b91645925130ce5d8b35c6af4d76a7640f64fc95f7678f83c1d4da71b189eeeafdfc247328c08f48ab23777cea25e5a2c12b04413b920de41088fdfebf102ac08f7c647139a59443124a2711ca 0)
(.win [0xd447d1ba82aad9e04,0x49102902ffde40cfd,0x6ce4d29a860c8f30d,0x837780c32c1040cfb,0xb1e2752863aa87301,0xd0b83599de7cc03fc,0x66f9c9e8402397e00bbc0b,0x103665abb375486539,0x3e8de55c694918cc9] 0xe8d1857f95209edb4f1c073acb4dc1751302b22b3a9460d616c1fcbd67dbab576bee36cd6fe8cbbefa34f71097ee00716683acf7c511faf4584cbc0776ec11df831b5ca5dc4474f5d3a23d29e29f455e42b05576f87c8955eeb23c94b0fe868cfd413fe1432399fbd6e1595ffeeb98b298dd78db74add353afe37faabb2b14155558cd830d43cd101e2343250af09da59ef8cd717b7b3d4f433c6fe7f03568841a32e07621ffacfd770fbac06e965315f42c2eaf73aa4dbfb28c1e2f27f9a1dd42545e40f42dc13b6029bab68c1eb9d0cb8af3f0f29c9a0a2d99e9183aa3505a643c3fb030cc6338bdeceecd2d538f4e66f31d9c02bc6b87470ee176f2f87b636621b7643ef2e397326d30df76e60aee29eadf14c84015b995d39d0913fba8186a77b4f0ba82c1c7efc36ed1da9adb35b2f05b7c51ef9f3ba6105f3dcaa865141a1cfc95fae526da13e6574e7423fc14cae9ce84a6c17807923b4a832b7ddae362c404eb892473da4703d3145a13982895294dae353bb8956474b5f55f3b3307e2eaf1b284bcc37c0142a2d8934603db2b8ad68c0823df298c513410bd5ae638b8f1ea1cede0c3b8c8c2e3b48b95bb63a53806718421613c0026558d5dced8c2c14c7 0x3b16ecd8c005fabbd454081))
(.win [0x8b6b04d0a14819e04,0x3082fdee5d0500cfd,0x2cc32776af8f0f30d,0x5e1bdfbe21fb00cfb,0x1af4426ed59f99c04,0x1e2b6e88b7158c89,0x5af9f0288f3607301,0x76e79693508d803fc,0x1dc7d2f7554bd5200bbc0b,0x8311b5b2cde7c6539,0x4751eed57fbc661009e] 0x68dc92cd6ce88828d001c090a340d6d06275de245f4c0ff134e0f1a20b16627108c81f0f3b82d1ff569d99683912400510bda64e02273ea45454632680e39dfad2108ae6969e5a84aaa22859366f948d893d479b7abb57b69bc2d48213253968ad21f0314276488414361c63ff71508ae4ea145088c0c299bf500294b28e39bcfa9072c14b7fa8590801302346822351503806835d93233df03130d928ab2824842e649714e2d6b0f226381dd56a4616ea28050d3aeac32ea9d1acf312b2a4773475045c82b8761cffd18d4ec4a6bbe318f5662aafd6796064d613efb11519b5463ee74e3b7147d9e000ed8d7cf78010229724070003b635f3de18f2b64d1a2f8171bb000c7f34dfbfca251e31881c7bd21fa923949b33a0e5468be38f76b872e1a94da0b9026822adafbd48fae75191e306852eb1d91f80aa90e47b4f8321dbd6a4577851e1fc0276e413265c0efd30a1366f202ee19858d0a85bc809a9c0394675e251e1b86be10c2a13bb 0)))
(.cut 235609701229
(.win [47006825181966,59163372440830,61605675254] 0x41ba2daeb14cedfffd0868029b1f6a3070f57951e32522a750ae10ccc147b71a5d15b0e625e3d3d16a1923ec4d2c1d04bd612a8ca5e02540e3a1ccc318f5e6944c8d0a2ac403e7d0fa228d1fb2271fe41b185e8c67ebdca82481bdcba3d97086f3843b4f196cba533055ca896b993dc22260c1f915c9880d0531 0)
(.cut 392414279403
(.win [0x5e4e92843fd4dd19e04,0x8620613f6db69600cfd,0x433c0578ca9a9f4f30d,0x2c1b17137bc76680cfb,0x23ae5ce892b20a99c04,0x2159fa7c4fb55658c89,0xa3e87a2425052cc7301,0x3c41386be1d6a846339,0x252ff4cc6f29b79dc04,0xa8ae61af686cf5402f5,0x49415859d7ae571fc05,0x298066d5e3a0af58cc9] 0x9c8141f64a8da65e5aae88e8809ec6c1b77199e7ad379fbe05b427bdf475325d067d25237d0f596eb4afcbfec904002f43d79801aa1ba96421227eb57c7210208d74b6a28de395897a0d61b56f720fd3cd1320253dd2966d2217966ba8acb09ba3dc59f0fdc29ab51e3af00bae3c81a0bcd7a5e57b0776a62d750f70fe091182fa516508916a8b9717f23fc3a7a05e3c531f89da455305461dcf1cb765250d506b128e79557316b46299777c2be3573483b836383d54d666852d2c7f714617fae4a59f16edb718f4d53d2c293959a5760b05dc0b1825e096bbc634bb877b6d260231df799c46785200258e1028a73fde088848df09412dcfb4e51262a332bef737a2397bfea8075b762bab340a80e6239467d996b726927672c06a7906c690654a86f7ab2f6eedfd242ba89ba5d8542be34fbb6fa2b6b75a689950586c7450dc9ee570652c5a1e8ef34182b491477b6b6dc4cbc4809f3bfdc51e387d703a5cdc7ef5be777e745d600acbd5433801ea0479cc9b7e9e34b4e7903a7df3166070fb69bc978dfb35ad376d4655d184b81272d83ca4374cc1094dc557f0ddd1cd40c0c5b50411894d4bf610077232e5e292426df825919cee75d438623c18f4797f7b205620a66393f51a490ca0d958284c87de8fa5675dc28268a6ba7b4480b64f893a262bf3897cce6964878798a0bf24a321746 0x18e230e1cc5809b6bb9862081)
(.win [0x55f8898b134a184753e,0x238b739ce83e99e04,0x27b0f983ecbf00cfd,0x142db73a72f54f30d,0xbf7c3a1671880cfb,0xd26cc53741f58c89,0xd95414f892bc7301,0x1e550323d74446339,0xc659cec2e70bfc03fe,0xb4ac1c67e723e403fe,0x6a61758098d9dc04,0x2be3897e6ce2402f5,0x10bff695190b1fc05] 0x101cfd18f409e2020da28b5ac8e8019a3a77b13eba34e1bd777013b39c37709cf477dc93027421e909fe23cc980e2ea82242de819b29e71faf92df47dbaa444fa198dbe00b1066c77c0f27cc42c5262f29b315660071ca7ceaef26f122fcd2b8065f59648ffa119fa3a22896b64467323fb4754d965897fb989fe680390db592bade35a004e7d03012ba984ffd68e4cf32ab47a069ea0dec39ed7794ea4f713cf03dbe4f401b0b1077953018f67061a6a1b8b3d50e2454d3caa011027af2283e1fb4e7a8674ec4cbb820d574bf3f1c88798601cc8e39a4dc3e024a6f48000a2119561793151e523494604addc841ec6cf276e17ac5d6d521c5dbb31ae9c4125f3ca5933a8d9e5faa71477a8f14a75fcefab3bdad0b4c0bba9bcd53f51159d623c741774975ed0f560689c155c2670ab608b884828aecd2e01a7f5a501ef37802f11879f66d4b348a62712b9 0))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c637 : Covers s637 := Rapid.close s637 (.cut 235878669147
(.win [287713667872062,0xdd42b40870c89,112542161924,136702696964,500244376259838,0xffb496190cfe,8968837074174,82293558525,62941360909,24285917963,0x8a780b4883fe,11073584132] 0x3b169b2f218f9a174a21052846e1d8e9f1122b952e9922feb3cdf368a87d835254efa154ddf7dd6b4fed1f654ddb90f4e82dc8b19957a0ee70284f018f280623cd59944ac1e4409179bf2bdfb7a258cd937ce5ad2cede72996a2b062c441245869c78cb9800f70c4daa08ca34c1e1a40e017390163d25f1084c00205028aca801f31e450cd102491c0927924a0e05b5 0xdd3ab9b69c18081)
(.cut 390233176939
(.cut 390233242461
(.win [0xea9a58667d0c05f8540753e,0xc74d08d6ae9bda3ac46cbe,0x83a842a35ded6ad059e04,0x6acb71e39bbc4fd7c0cfd,0xbea9e025d7543e10f30d,0x4c3f53a90c8a6d10c0cfb,0x8a6746234e9642f0bc883fe,0x31c0124d3679e71459c04,0x2b850d95318dcbc1c418ede] 0xb514403333631da80736230a3e5b2e29fd546cff2991ec70a5fd95916e223a7fb72af4b51d99d0bd72a8d36303ac7b33651c2d9576b3c5f1c585b6302029099f7324a66c778127d607cfee5d8336da3a6d59e52e6e7305c0766fffd454b1961409b4849eaf47a05d8e87d5632fce337d372e612b77267391e7f2a2ae9aab69b2ee407a14eea81f5706dc0be98dff81302b87b1c2a18a754bc4b56b79d4900291919b0b6b4c68d9813816c7069a137e3d314cf8a3c9a85f0147250a9e7365a5b36859c9e0eb30df7818cb9e6efd1fff98f0daf6b589037daaec0d77a9558476d44aa6f82c223194bb4203fd7d3bbf8492e93da1298f99fcd4e3c317b628c8ef8da367963bc9dda899196d69b8b5592af0c00fa3cd123aa85a32310eb64b0c97f9bc3d92a2dac78b72701623d2c0b6c0089a43775f03ea01e52be6c8fd4350bd4d3be56f1edcdce32956e271448d1ee1047db8aa32584d7a62a4e1b7ea6c07e4d4168c0232e7875218134980fd54d25ecdbe6f4c5d7af5bc0cb789f78f3dbc8f473b5139d2adc8299dbbe81ed3fb63d352fe18436724f3ce5bfac2c382bdf23308c8c070f654ed145adea1f14f28ac2060626fa58835118716a470f102dcfb7b95d1a30a93869248f23f164fdc750d0ffd7aa8ae45e990c701be5c7ca117b11de3c6219115992c7103cba63cc7409fcc69bfe8b2ec71ac73c6c6c954d42e95dc33f922820f9029311bce07c9d9697ec454cb4d93366e770152c4eee61ae93d8293b3140dcc2571933db08b400695c202f7ed9466053fa8384c42c55d08d5c117170180a2612b71c253386067cec3dc311e16d9f5a6884304359f950c929038c50d157c339b4baf00a3b1bcc 0x36263d25428380ea9b6586c081)
(.win [0x9e9d665c859e04,0x8f4a5059fc0cfd,0x2c24ca5cd0f30d,0x35bacd476c0cfb,0xeb6ee2af17c04] 0x38a648ebef3b65e1568c2dd776daedac6b787f7db2476f72f7c27b93e3bf6faf9c450cb8f7a755456ba6b0160d92ab9b601ccbaeb4d3cb4ef5510ab171b7393e9bc607a3769b5d20dca86b993fd5d269414ec303c8faa8c34c016ca5bbb1dc3499e4ca268a5ae58c0f3228c78b873ed5af38fc5dea9cdc9249783d1df66e41b4d750866deaaea3ca7bbc9a6749f769e9e8875f1ac5dbbf8a631bbd69a9b2c1fb1852622d84fffcbecdf74191ce4df0c34a9a08dc8813f1b824100e3710e06eebe682fff38be386d61639d94f96b4f00282e3ae18456a3f6cd889a845f8334ca23f50c8e726e480322c0d80616fdf3a917fec5f0494b724690465485ce3b7b762daa47d0f5375a395d07ce0c2535cfcc28e4d2ddf9d282e3af00dae368ec8c1f0dbe 0))
(.cut 238063834859
(.cut 238030345965
(.win [0xc7f48d89c6424cbd7e8753e,0x9203c549ee8304b399e04,0x59bf86fabe8e310280cfd,0x5d2f757d8a9f678a00cfb,0x14c5752e5eba8b91d7c04,0x632a483bc1609dd18ce1,0x3d06ca17b674b7c64f301,0x187b7204b07bf2ca0c47d2e,0x1262726e8ea4c7490c0883fe,0x1d4ce66033569cde46319] 0x254aa7f0c9c0a87e11677ee1cc258806f7bddc477c13308493db77b64276092b25caf33a6c0fa8b3451fda1b06a0a9e5e3e0918f9f6148f4eb80dce871accc066a9afbd8460dbf42a7d331650d3325c96bcd527bbdff7e3a444ef5c95c6cef2ab75b65d9328fd5b4a947b2acc9beffa5f69c07619983d395fc8e0637c3d6dbe35c1a70bc1285f7484d3d961d59d009a49d568f428ae7006bc039414c3bd3e5c25c5ae5ae6d572f1a890e2e2beb8838444fdf4ca9a3054077123130c67ac4b2fd3383fd211a1a9209687eacd02c11df086536d27702cc31ca3632819376cafb38050be2e2368c2f714fa44d7e3ae1f416e16930a14de929f45c0866eddf3f5a2f595543bedf861f25c86948a183de6f06cda1cd25961bd3a2e9cb97126ff85aa3023a9b51db180908eb6e20dd9a40f1b390f99d5bbcdf2d7c00333d47a16933203848ee0f632808ed0bcfcba71559fda04e50e360c861ef8223e9cd5fb4a59ca9e51d393b285a413cd10874db5d2d92d957791e62844c33a753537831413f8f0cda28e796113cf0d14bb3adcc41c9e1b1dcb26ddc42006a7f9cbd81f084abad57948aaba4361ebaa48efe40da0643e70b317df9b08d5d02e167ecdb2a1047c6c752233c3d2c3ca7cc495f6cfe8ee15fb855e25aadd334b7d55c834ab94d4eb1ef27a183b1854a553ff3504e1c34b9d150274c9ed986e8001d15a014b903ede9845b610e720d0024b5e1b670c0363ad0cbe91511888a2edc5c243bab61a5ee774686c94e54198cfdbc00725c764ab660edfe4ac2cf11fba496de45c6130c57f20fd0e0a3714d146814a8322dacf1c61aa3b8b266cc1c73aba550e555c2c8825b3f16a4ec4cf20a3b1c4b 0x472d497529f0d089897c96888a724aec6b355955453c444444b44c6de555fcc9b904262221e25e1de072183)
(.win [0x10ca13ad0470199e04,0xd97b7e30e7c880cfd,0x7d113998fd56cf30d,0x476507f139a280cfb,0x101beb281a2718ce1,0xd588e8632554f301,0x361738dd107548374] 0xda674faa0d279f01b5f4648676a05606568ed6d877cbd063fd1a9600e0347ec98c21cebc66fdede96f14ef90fcc58495c9e3fca056694e41af736951f8134abe82430bd56310e05615d4a27a1edb6499c000637be980ca2b44ed2b5129cf0a1298cbef3df1f8e9a90e52fa79a19bd1e818e06ea759ad0191171b4172738d028b7ce63de46567316ad01cbccbcfecc85c5851a6d3ff28067cc77f80f7c95ddba9da62baef8e65552dff758733d1727105405fbeaf39199396adca609a5fd6d93a28094567fd2b4783ec789b69c141bde9911892e47e99f28c6070449331d864c1a1616c99b7e39dc515da0b1fcfd56604d080a115ebf4221076859fdbeb648c993da40608dd6d3ac36c010e929cb0dd0dedb1ef3fcf2107237afc89a27d175d285308e68f13f93e21befafae4fdc00371a9fa9f0ab3e54093fa060df4cc3c2fb742c99526df4c85bde45d6ea0a94a7ad7cc8655e5ce94339056b9263115c30927bfcff380061a7fdff738aec06dcd2cc911b7d78a06f6c9a712a48f2008819bc22158240dc81cf1318aa650c722fc323411ed41d34456b9263115dd25a663a1bd70c07962db7ee213c990159b98a931722541f584378eb38a6c140bcef4171e0061a7fdff708a2b1449 0x1869ff7fe0ea9b6584a081))
(.cut 375502845659
(.win [0xbbda109363d7e8753e,0x12e4b7ff81eb19e04,0x504b9557dd200cfd,0x391486f76a54f30d,0xce1289245f980cfb,0xdeb849f224319c04,0x5777a95251d4f301,0xb5496ba0e27c7d21,0x1118a8e04ef0d8ac1,0x35edcfa57090c0883fe,0x33d0ca2024357c06] 0x8a37a53f89376fb85cdc78d2ece0c2f4fe37cb989886d095ccc5ce1b986fb2a63c6ad575a624512f76f4fb6ad190c0ab5f1ff1c1740e967ce2b0217be14d23da178fde7255e8885a6d85004dcc210c99423f6b3ff4162b3b466b01aa5e5b92aff01ef77331e20f2cebeba7e97185fdff5643694fc80884d78afdd82895e3ba03e4ef4789f15a4e5e5bcb0b8c0a238e8c8b65aaa6e81ea293e6fa27a7807eaad49e77478cc3cf1a13c826e0a2ce097d1710a7a39fd333b14a1fd9232d1e80da0157e7dcb2941c17aa8dc523a0357afb73c67742fd3e87741ea3e1397ce01faed5624a24713870c57254b9bcbb468bf8346a9052fedd1051990a36631de4ad7d4c7b782de38a672146716a519b2bd4a2b44f69cb45cac6a3810d8b51c3f4f3e5caca8f2cf0bede4146a40109a1f9bec800b6bd9b8db473c2bf6099683903c9510910205e9ea6971a856d3d0840fec17328bf26301a18d28db9f4be735355f2a1a73814b9f8e0701616442c6738e59d64cabf389682e7413e90dbe405bbd82dcb08f7d38e35ce2fa99f5ca2812c3 0)
(.win [0x57c452210dcb99e04,0x229a57116fb980cfd,0x1e0dd76d65decf30d,0x35370c5399b580cfb,0xaaad7fb4fa797c04,0x84c1773cb0b19c04,0x11bf918afce44f301,0x1ff406a1850bc7d21,0x4edcd658b7acd8ac1] 0x54d7bf33f2d4d5d96e6ec16597596cea24c511fa0b9d2830a3481099d3528924edbddeda17af714d1894f1ea961b0376db2b23b1a9075523ac106a3c97e795697ac43a21eb61d6829b479772210bd6384f68a5fcb705ddc38ccc8705477a7e9ef2dd5237b390976cfe37eb6a102e1bd93ab7ec67c5992130962272762ca33a3fd5c004acb8a6989d2456c2a517ccd00a96284f7bcb8dcb24b564384a3b807f7e011663186f783712f342965c48d2e170769681c535bb7e65284279b65787c28de62b873226bd9ef8e2463d9f47203cc5fed1bdc5697c4b98de31586a982b9cc4f3debec1609a59904f29c22b94cf3b2fc02ed88163bd9109b31aaa3a60cceece384d84153ebe2289e342b797eaa098f274f4bd94e0035a6bec1b1e10d900dd44deec81540e330ba90ce5440e6e088cd3d19f5c412030a94766342b797eaa098f274f4bd94e01feab36f6dba09354c5d3e082e2d2b5131851a6a866d1de1424a81436bf853c330d9d8e484f868297ff9b0d6f750a6628ae533cecb804f9e2eff9628c2a1340 0))))) (by decide +kernel)
theorem c619 : Covers s619 := fork s619 253096220381 (by decide +kernel) c620 c637
theorem c605 : Covers s605 := fork s605 375502780123 (by decide +kernel) c606 c619
theorem c591 : Covers s591 := fork s591 390530520795 (by decide +kernel) c592 c605
theorem c579 : Covers s579 := fork s579 254941715163 (by decide +kernel) c580 c591
theorem c569 : Covers s569 := fork s569 235614354285 (by decide +kernel) c570 c579
theorem c563 : Covers s563 := fork s563 255239050971 (by decide +kernel) c564 c569
theorem c553 : Covers s553 := fork s553 390266795739 (by decide +kernel) c554 c563
def s651 := a s650 235614354285
def s722 := b s650 235614354285
def s652 := a s651 238026078957
def s669 := b s651 238026078957
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c652 : Covers s652 := Rapid.close s652 (.cut 390232718189
(.cut 390228990827
(.cut 375464580955
(.win [792343750407486,20779287997630,0xcf560e180cfe,0x18690bb2fa00a03fe,345302068913342,0x8d4ec2798afe,0x5d7e7ef98afe,0xccde5b23e200a83fe,914377948335358,56244980747518] 0x1bf45c31fcbe1b6ae70ef4ccbeb675d27984603599b84ca4ac8b6bee1b92c0479148fb06469a4113da92e16012a9ec5aee8317c7d8d89978ad8237d3ce11125d29bacba5d505d0eed79f6c7cc769e0bc44f66ba28d8f1b54796a77e6de924d372bb4866e55266f3b8348aa216f98ae696ab844e7448de07a29acb261c879722fe6d4050f323570a40d61959220d64820d39353b948100636 0)
(.win [390334245270846,0x7d489e7c8753e,0x6722a99ac753e,6483651303574782,0x8fd3e0e180cfe,0xdc1b4e72864be,0xa0b10b4c864be,0x7f386c2798afe,702646089779966,0xf82f1232a00a83fe,0x77570b23e200a83fe] 0x2b65b6c85ebc8a52dbbd326a9b4c616b26940d136aa41c164fe3323fcb0d8b644f0438d3ce3f1ee9357027af13e80b9b34c1efb82b13ab04b33efcdf887c0a4aa037c16b04cc1078c9f65ab823fa02e1d4b1e00c71bbf954f5533bdc91026006355a3d4719ce944bf1468821102ffef09e008909bf467ffff75229601022a0c8426484966c1d22602a37c250b3c10558801e4bc00d36a0c8d800eb518a43c4959947400bf18025057920b400f15b86793208a130839 0))
(.cut 252789578589
(.win [0xba41c608753e,517411590141246,0x60e20b4cc0cfe,0x2f8237af299b44,464486967348478,0x1864151232a00a03fe,336199833387998] 0x18ced0de7ca539e7a1cea22f0cc24ea10d7efc86fbfb0a31a6d39dc340bfae717dfc72a10089a5c6b023fd48faa6266df4239b7c99b87b5977a03128f25c391ec8c728d6935ac93a2afb5441bf10c5e6506a9c31fc4fe593a28047d6d4a102ad629f0712bd6ae89c891483c244ef89526d72e5037086eeb76ece9c86aa0a3b607ef29de53337c2e2590059d348640d7c10e2d578a96b246fd5ede00a96d59b15cf3134b13646234d03800960aa24c992e68840f30d2798b7b4a42eaf649400040508584d0b916869aa1453c0183d0029f988120748 0)
(.win [424350386255166,0x84eb10e180cfe,0xe440b4c864be,0x7aeaccb10cfe,0x11cceed018aa9cbc2b635f304,0x1c880a9b8ba00a03fe,0x11801e1232a00a03fe,0x87e50b017c2e] 0x29edc03cb27f30dc5d6df037972d994a3e640c8208a1c4a72a373ab0e9c09964411c9ab30ab109e2ea56719eb549fd3428194c2ebd8a3350af683d40a24edfd93db5184d874de068a76ee141196e0b740decf36c796299c182a97fbbc9743f87d97ccf688ae2159a688dc96cba9d1a8f5ed6e097c80d0be83a23e062a72f42167493ba446aac96fc4802b48c11cb6ee6591b463bbad00d17ec40142cf80b348963255de45c0786de5f03be1cfc053d69c8f171c72b8154180249f2483428262e03bc31450a5861d5cc8120745 0)))
(.cut 238059632365
(.win [33942505813310,79297914107198,5008105671934,30709882031358,85153331831998] 0xf595127c3c4b4ebf0087e3e0e27764b9b5b75b2f654aed089b632dcdfac3a3319b38685adfd3111956c5140a4400dc700d080517143051475164640850335260828574d8003040da2005676c94d154270ca0d04a2 0)
(.cut 253058013037
(.cut 255239050989
(.win [0x1af95b084e42a80386cbe,0x184f84374ffe691406cbe,0x7da3a1710b2691440cfe,0x1d1e83c22ba260fd50cfe,0xc0c29c0f8258fd8af7,0x1a0f3b11bc8f9587435,0x45b7382e081c887434,0x29c8cdd56d9ebe564a37e,0xfd51c35ef0a3f083a582f5,0x2aa437d35c2e61380f33e,0x690bed168f234a80f33e,0x159ca01cff2d7879028cfc1ec490450d14df303,0x6de56a048052a35fd0cfe,0x2b2042aa9d1ab138c751e,0x711c223679f691450cfe] 0x3bb3a17cf1eb0b249e2842c7b77f94553bc9ac715c36f4608e5caaa2bc1553460873c7840f826d0c9f8d4adffd7f659a043b4a3f973a529f8577f4c8f7e69279751be786e4583281cbbabb560ef197f1e381a5b2b4a690d36f88e9efaec12c964229af8b77c58d480e837f3e5dd39563e5f5a4520508eff69a8855148397344ac839847823eb7e0ccc3a287a0f6ec8f0e7ef37c6e1dbb42f811e446278d19f208356eba086813e3df35d8d7e5d07286e9af53a77713c4fcaeb2b2afa6db4dc065cd3dce25b3f243cbe00c4b67e487979e14c741b5a5efecd3a0c878c9847ab11b467bc8409fdc2aaeb738e9d3ef693d65057c16005c340aff7f38048d1411ef426015350192ed33800ad79469c397e259511c692ad58c203cda899f161080f36a267c5a0625242111a36187ab27504a038e256d44e3b1be0032d113680f7800fef1b89367e18e9fbdd01c97845771d63894be69d0dba8ffb8ef9d45a296690b84e2dd2a3a4153f782136419950f51e05e32c995dfe78c131c814c43aed06499730953c7911ed3bb0ac86e08207938ca86dbd712c28c89190ae3cd36d024ea27800664be3c61be0891564660cafa80ccd4e128959f25335b24f1707a01eac9d41280e00d7c9f9857a09811cbf4dbe781f60598de873245f801bf96fd54fae08c321745 0)
(.win [1289116027639,5839919805493,0xd52abe564a37e,0x3842567600a7c05,4620981347880190,952993116979] 0x2f33bc6d88e4a4d60316ef9655d568e443d10e641e2bf4b8aef6cbc3a1e24f37f5694fc363575ecb4b235c5e4f1816666425158cedc602a1b777d4a80248ee28b3da91dfde78920c56e83adea9a6c044f9d7d79e4ea29ea473b134ba92b2176fae1746e84f1550f824146ded7bdc433de5f25a8918dc47dbc9f5fbb782fc29dd99d5ba0e8bfd479706843b41609a0d6058eecca9a0d9002cf603920e048a92f68e7a3955ca7481c51e0c53e2cf922bd816ffd002241e1d666c2272db023eff023bb7644c1307be 0))
(.cut 373053307629
(.win [93962571642174,29160683894078,0x720335e90cbe,95378603052222] 0x1e3c53b81e3a0d183c11823c1dd2a8d1d0ba774712df26bf8c2347f26635f87e4dd83a9d34138b60b21fad0e482202b731ac53ce924b59988c3ab22967fcc61d1e0b8e51f2192ec155ce152c9480c0521 0)
(.win [691224998965,134333625396,325197276027,211919903883,89473140426243076,0x60d30e8839c8374,251905209381,791283627750686,1919371250867] 0x13b3b145acaa16542a12ed4c6fe52a3444ddd580ae5e37dfcfcc76042bd55ef24b3c4e9aefa0666493f1ef4e55742012c200d66119534380b60aa6c0f4ec9b6fd5551271dae6dd15f10d2e557773d3d1d2daed9756fe27e55cf593e4b102c9f9ab1dca9ef904ef813907e5428d181135c409aea9a8f143858c0923032a0d6fc0a70f00f03b815edf764623d9b2b6d90a27e8c1206b1 0))))) (by decide +kernel)
def s670 := a s669 390233176939
def s705 := b s669 390233176939
def s671 := a s670 390232652651
def s674 := b s670 390232652651
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c671 : Covers s671 := Rapid.close s671 (.cut 255239050973
(.win [651640055559486,334655498775742,0x844d90e180cfe,0x1b732fbb2fa00a03fe,653534807563086,674241286984,0x7dc25bb2fa00a23fe,649844559073,752757050604] 0x5fea64343fcdcd9ddab477c9624755666b0cf9be4c681c85656d440db35aa0b59cef8bc9bf7767ef32bc8755c6697cc4bb8ba9b9c115df940c545c92c2eb79ff0e372f7381341b1593c6f7ad5b33d15ff1e4f1f5f4f45118374e8a46008ab46e55cbb184fa9d0d00a3889263809b32d677aefefa20d145fdb9ddf24e62ad6420557c0586dd6d8edbedc0f6641290da596598df03454950925bc11bb9c3d0a39ed1835c481a02496c919c2e99b3ef8c368b39aed13619494305e1e81e31be531c8d27b8c05dd4a5ffc00e5578a7a10081207c4 0)
(.win [0x920ad4608753e,0x65a818e206cbe,5375035135495422,0x6d300b4cc0cfe,0x511737bb2fa00a03fe,917932994304846,1197651104584,0xcb137b21c0879ece,0xee7a9bb2fa00a23fe,0xabbe26674200a63fe,283678872767726,0x4d34de3d90cee,0xc3aee0e090cee] 0x6ecfcec8ce3d765a26cbaa63bd773618f3def65b5e9be9f43a3ca5603f5c79c0406a6755965cd462a779ebf24b158aecafe635111bbbdf50836106403daa76233424303f86db11ada4124bdf70ae46816d5cd8e6d096d3b4869bc9a9a5126fe72a85e6ef64ff9a862719cfe0d018a12f4b12541b0a28fe1f29703b598673e495603842d642d79f1ddc5689efb06e6424c28ea5106251738cf68a2f3eb85c6d2f8f9523c7c04a6467e8192d5092b52061b54030fa950b137eb022c6a205315c409b0a903614b841bda8068ab35879d14430bd834c130842 0)) (by decide +kernel)
def s675 := a s674 390534706925
def s690 := b s674 390534706925
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c675 : Covers s675 := Rapid.close s675 (.cut 373317556957
(.cut 238025627501
(.cut 392414214875
(.win [0xda02cb2f8753e,0x61ba897a46cbe,0xa47786a9c0cfe,0xeadf8385c0cfe,0x37356067dfe00a03fe,1186369737544,479011655748846,413350195727598,881449935070078,365216718414718,0xe8884ea5fe00a83fe,0x190260eedfe00a83fe,2908791776123,1436264275083] 0xa755b30d00894fbdde178c091f739742bddaabc53193c859544a2d050bad807af3295a42e2288253e984411b497528101d786d4ec43faa2c52b524dd3e62ace594484882050e75c6933350c97e3eb3682158cc50ec88c4b543027d2f7d965f8089ac01763c3046022380ca8318b859927d6b6e701ce87080018a2a00acb346126f40c60d54791b05408bcc1616f1c646124018918204f710362c608262468d140a17c891a1013a045f6023fdd8407c0083a3020673cf2c578a68f2101b8f60d4630607043a1d90302275921c1e00009a4a5b12f404c20208c1307c5 0x33303aa66aa56046abaeb420082)
(.win [709926132938046,5499399387510078,0x8a6a897a46cbe,0x5c7a838646cbe,874629683743998,7029694178004222,0xd0560eedfe00a03fe,0x71016067dfe00a03fe,1767398282056,0x93e2897958cee,280373594343,0x7e1fc8e40637e,0x109b84ea5fe00a83fe,0xf8460eedfe00a83fe,839992813298558,4834525326615422,0x6cc7827c0237e] 0xa2efae56142d4d13ea128a547a9fd727a88ec579ba9f42315297ec9654dccf4fbbbbb61fe9ec0a2654f531a45b0de8e9a5f40fa952ad7a8624b61570631cd4ccdbd30d744768ca2da8f98e40f32e9482a91deacaeb1fd2736ff9f2c10ebe767364a57a33b1b143efa5424aee2666f231640f26ae60c677f671fcc4b8921f2c66473c72d1bb6c358db523e23a54034c5c8325c08ca7f1e308249402b96306b158f0f34c12136c83c2a9766b23780033d88e50c281f3142f658268370c1409835b41631b8d040e586876b6514b58219f6c021590802156035ec504e07d526681cf65510a140847 0xccf0754cd54163c6abaeb422082))
(.cut 254974744285
(.win [4042851382590,612619353879870,373458540457150,0x552786a9c0cfe,589304818306302,0x77760eedfe00a03fe,0xfd56067dfe00a03fe,421731341128,35410228382958,648886202240238,234446156567,594517713788,0xea98f403ddb304,97857582908961540,0xda29a18bcfebe01283fe,0x2c31977e00b9c04] 0x530c908df69bf74c728678222a31e49c53871e5fc5ec67481bd58c68fee2fd9ca80c37a3671ede5691d40b1c7b3eccdc405e16ca87b57568534f1bf91fd0623ad9054a397f9b58a2a832819a8a065849c2d2eb742e5332cbe16d7b901768b02c3c1e29c0438402d02211eef8f4e49adf0060ca00c342064680564df10555e6cdc9184af8a4e5460a67a52303047e60f0f2c21dbe2c50b9c05b4a0205d6af4f8e5c3c9077478b3e10738020631a2cc1206bb 0x5619554bd6ca5b6abaeb41e082)
(.win [350386434635070,0x712897a46cbe,50200523861182,0xc4f8979c0cfe,747634492706046,0x68460eedfe00a03fe,0x9a56067dfe00a03fe,297311507272,0x717097958cee,128145715991,61798506405006,358965601148,0x83a8f403ddb304,0x955a18bcfebe01283fe,0x6c90979c4cfe,0xec4977e00b9c04,96330045000958] 0x757569364339ed0eea415982fceadac55f946c0fd1618a4c0fb5145a22e6d3e46d406d8e9a294dde1f8412ecebe1a86290d5bd4c67392fa666c845db61ccc831b849ad257d0a7b11ed2f4eedd1731617d4424a714f424fbdc01e4fac0e269ad415e8b565e4f75243a3c88242c40af5c09b9b0ecb07370500a173723b587ac41f9d69c0cd254565438055039e804e258c0c70cea04818c2034381ed0812b2c44c02029c007ea9f2718837ea070cb4d1f012fec2052b4308a9c5119e845b31f380042305a43403ac800ae08a110648 0x28f7aaa5eb58df6abaeb41c082)))
(.cut 373052847853
(.win [0x3a25ffe986cbe,0x5841d14786cbe,0x6f92d14700cfe,452881604676862,0x2c0896c38da00a03fe,1663305016504,2967311323976,0x5cf0514698cee,645410422099182,0x8f6394698cee,1622646223639,0x1e5949d4baa00a23fe,0x1dacacc38da00a23fe,0x190449563200a63fe,0x1339b6a109a00a23fe,0x8b61d372c4cfe] 0x4baa574d401e908bc252641fe4722885561fe9105f1e342cbae8e7a5a74fec49e698e2e94135bb1f709fd24fa86d37ebc8bc9f7711a497a776c881446154bce377945061564125721b05fa4438e90708df6c180ffb7f09c957acf62c4f70491f6a0b4bb7054925c01b09d979112ee65a26421c56259e5df7e4024847a6531802043b08948a22ccb2fc043c1644911af751d0838bdd83827d505879578708860437fae349589959c92265ecfe05c1c712804d071a08f1e6c24089c48e5c0601ce96257b0025602a5cc1307bf 0x15c9fea9a7ac22081)
(.cut 237761837805
(.win [327296086471998,0xabacb2f8753e,0x6facb2406cbe,0x3db78385c0cfe,0x52560eedfe00a03fe,0x28566067dfe00a03fe,280397714248,0x42e2897958cee,45267101437118,0x5a6a897804cbe,360123052872] 0x2428630d73eccf92ebdbfed45513f677ccda8be7da2cad3bcafe22d00a8296ef146909060accc3691675bc39e357eaa7744b04f438dc5606f984c4e1130935a4ccbad8dbe587237ca6ea5df7a6782486033486197f081243c49b078568fceb566bb96d496a9ae4f2b50822cec54743733a56c4216936a9587075924aebecf348bed2a923eba24174a01e4f290920b282390a7ba335fbbeac8ff6655ceaa41b34ac657c24f484d73083919279e7a3890b6d558fbc6c5895b2ced63019ef134d562196b205bd04e4c0081206c5 0x55db5d4bdd6f55ea9a7ac1e082)
(.cut 253058014045
(.win [54632643065150,0x6ef04c08753e,0xbb4aecd80cfe,7260836990206,35884901076222,0x44cda58f8a00a03fe,127322919752,0xac2c1ac18cee,0xbb408c5b34e,153832672442,32757617482,99474338563,28980654851,69661900737790,0x702e3a6c5a00a03fe] 0x21e4be815beddf331c5c8bf0a8da70d5cd232518b791c9d7553d369b740ddf78deebcc25576ec1cf856e3cc00de94e3e81c3c5a5abc4b5151aa21235231618a4e12f08a41a3620c540e5c05ef3b5fed9f4650aff398a88ae9d3b428805f3c50229878d90005bb0758c143324028b01446280c47dfdc0d8016f06044241d6101b3a9c14784569ea2f78c2c91010c7826931ee8e117409454003a860164c8c3e303d68a049a0105b0c0e21624886055cc08380168185fe7056c10649a22f0c87a18c1005c9 0x1f3a9a7ada29bd752f75308ea9a7ac1a083)
(.win [613596866835774,0x4f3084c08753e,0x7a56b1ad06cbe,5309004458233086,743006685367550,0x3fd59358f8a00a03fe,1961417085768,0x967cc1ac18cee,477246621927,216646316823,0xf5fc08c5b34e,0xf7b8bc4cba,167450874698,395295978243,561459606275,0x520ae3a6c5a00a03fe,349266321169454] 0x29ff8459bcf7175ba723141da2274d9877c15032a498ea75204db7daf0eb16329d9a3fd20aab93bb0779c0cd408915a714b3b8d71e063c9bffa12e54b8e305654fb61dfaa118f8c375ca4c5244185dfc08a61021b6f100450f51428a0042d7c78ad8410089e209da0c046df22049f0438592cc14361e00c764fe442a0319ca53481652c29a97c59054c5041ded8c51e02012f718187e390c0c204e98000df260f2be885752680d7200231f393a40203646d2c6054b058a658172a009ccc39a748213408190b6a30c14083f 0x1a56e9a7ada233f5752f75339fea9a7ac22083))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c690 : Covers s690 := Rapid.close s690 (.cut 238059116269
(.win [0xa5f61380753e,523871617316158,379827870526654,0xfc0335fc0cfe,78865339208,0xa83913d8cee,206420150503,205286830871,0x957dddf52e00a83fe,0xec560fd50cfe,0xb5aa91450cfe,0xed81380713e] 0x327d5bb4acffc2c3685939dabb12e283f725b1e250c63e8d392825181e808681b8db1ab1cdcb8041a80867824d2a182f5d394d8681f0de0fc0ad635944d45f3637927dbe37f199653684862e9bfc31d5f91c23babb2f075b6c0770c2fd18aea704c18510e39086ea652c6b51efc7d6d31c3b96ca34548c43a835657a4250809ac93cda2f6e6214a9dd6ee0d1384da266229e2f9c534913cb3025142e0c9f94108720cc306162200810063e 0)
(.cut 390232718189
(.cut 390501095261
(.win [401513121346878,328945957893438,0x3f6a897a46cbe,527149650177214,353665456071550,668677411966206,0x3b460eedfe00a03fe,826397791048,0xc0fc96158cee,0xf0f097958cee,796172323047,227198399255,0x43b84ea5fe00a83fe,0x19da60eedfe00a83fe,0x20b56067dfe00a83fe,0x681c961d0cfe,0x56310979d0cfe,1747867693367,345538923207,927506968153342,614199266708734] 0x15c2ba3c636a1b8c3e94d79c2519cdb01b58bbe3e6f6d9d13dcdd1f28c6fa78212d68b0fd9d294aab736ad040d2dca25c6e64afd1ed592ad44b775523a26657d290eb9348e378f68a965421c3513475b5e0617f1e7794203c3082981a546b24d482c998a144e047f4801e6e18b81006fb60865f0e486c9080828183c0c03147ac1e16c52b5454221e28401f5c60a8de18278a0dd28016f00286438ef0908e2a678cd029a1c08e862c4d4b4a8277a01058c20e1ac26048c8062f32204ea8465147823f94048550e0d2b00406184092218c130744 0x9c7cd56dd6d17aee65af81e082)
(.cut 238025627483
(.win [310526585367742,26617680712,0x9b541ac18cee,146178148583,0x3e5d4d848200a83fe,0x3914658f8a00a83fe,24204737580286,0x60f2ecc18afe,91442579868414,381151705855294,58059758771,191341556499] 0x197e4f1a7a3129f44c246cde10dc1b8f496be59e4e96b5800d9327e1a9df48a2e263b4e28a53eb1a9c1b1ab5e337d81032b3b040865e33863647483cd89093a09f5e3113dddcb548bf18f28e2c95d0b3d9c095fb20c3a765742f4f9e7f95768f3b8325030732d8b9a458408620e0aaa9c55c838d8ea33b038d8a416d82676c03c20a650a14242d814c0f0533 0xcecaeb59e97e5aadbad520ee65af818083)
(.win [899796098378942,329046483799294,166346199880,414911469554926,128529232663,0x77395d848200a83fe,0x5d6c458f8a00a83fe,96653293980926,699337605451006,179960049975,105829993159,332200881261310,0x41df53374a00a03fe,642113918760254] 0x2ca27690899b48ad945f627914a57af0ce5a4e25dbbf9842868dceaeec02e3cb69369093aa2011787c5bb4d1d14217b48676cb94fb872d0e289242f3f4d15d2f7885da3b8668126665f232d3e7b59806c5d14a98a72ed7a40003b0eed7d2bb7b9908208a02fb1559c31d9e64f1644729f33a4db2740f1cc048c2197b3fa195d43871b45c59201ca1a604ed678ee83825b22452f05c1e20052ee0c5ba974a8a09bbc181640029f01cc10063d 0x477ebad67a8cc6d56dd681d9ee65af81e083)))
(.cut 255239050989
(.cut 253058013021
(.win [4876523497614526,1819170935624,1710783230743,0x502cb6d848200a83fe,4635712171347198,4933661594553598,6082648633655,86807292130200309,749048820487,0x4a1e02690f33e,712921365934910,551622195836206,0x7344d2d84a35e] 0x16b36477d869b609b26dbede1e1c2f787d2b2e2fe113ed86d6f6c5c3eaac40145302942a7c6518ec77c9941861839d49a6eae887a47b9dd3c3dd495e00090dfc7843188e5ffffd940d941828a41e50e4b15737f1833c1202049c088a8980447c0d01ce9c700c3f9620f9a8203b68851b9dbd8800c9cc595007599090885e3089a5e80ace541901f70008801c1a4b4073a16810a611818de9f0da903079b15c3444620a309b002bb8000e130834 0xe9dd1d96a565ac7719915b1dae4ca7b658e3725b01e103)
(.win [435136240317758,0x3b7941ad06cbe,528030171688126,857435902792,0xe96c1ac18cee,464555897623,0x1acba5d848200a83fe,0x58907d9410cfe,0x54d439ac90cfe,1777499664695,325699856823102,310534469907262,0xcf288c4f33e,600447384057134,386306119130286] 0x3d535a422df28c5f6d82ea462920e3cd8ff820b7e973c7a0bba769459626920d3ad24fc79ec5a7f1f0cb51f591c5701bd2537029fbbf906e756fa41c14aa33908c10ee6ffb2af387a20bc82b199a04d08c644b02dab7558106e9949f8404d75a367645d73f994454578b918270e5d20cbb0cd6cf1d5add8e8b023321051ccfdd259a28466110e3a0423220b695cd045bd093db25874e9226924019e1c2986018500a7ab2005dfec10c5f455b2488048410c12073b 0xf914765a9596b3478c8ad8ed725487658e3725b01c103))
(.cut 253091567453
(.win [0x64c77b47f4e37e,24189424732391,0x510751d9250cfe,33747636089143,0x2d91abb5b3558af5,35025308453623,71743671431987,25118432369795,0x16597d734600a7c34,0x91b7f0c6600a7c35,0x20bb3f398f8a00a83fe,0x214624694094207f6683ea76a90df7cae] 0x11cc64ccb42e437f5b02fed0caa6e258c6ba92f45863475d51ae7a78e93dc76243de89e85782f14c494eefb9d50b8c928e4df3cd14abb5ba79e54b48260c73a0a48a8585d63b0ee899280742a370187c5856a893912df7fe711c4571ccc3a39856c563ec145b82f98e415d58fd7be017e2542a49be1293bdac11632b4ce41bf9a8320c9e0583e930472471c4572b3a04a16f5c36cf7edac75b0438c5868af4436e95633c335dd2b15b2568f8c2df77c93471ba36b7c977fb67a5872efdc34715621c98b4aefa5e008b96f280a72e4826d15605240a60170abe183c70060505d0ed0faafc604d23f6e1c9e1ae382034ea3cce9ee114996ea039c76684c180a44 0)
(.win [83231188888904574,0x24a286d81848200a83fe,0xa4afdf9d9250cfe,94520730218807,0xe8c3c745b3558af5,98538843900663,50936941441843,0x34c6c8164600a7c34,0x8e8f7a9a5600a7c35,0x2e53fe50c49a00a83fe] 0xb66aaa8ce17621631ea7ce2afe61309a0154b863f71556cc04d10c27930219c74ea338b7f09cb13e6a29b16d2279b56347ae914d4ad68d9c7f4f53b6a99ac7493019f09460bbb199750460c5efe56f5defb18c34b42db2cca323515812850db5c2377adce0828abb493e2653988622cd160e7946347212166d78834d2433513c085279f360e6b959a3f9b411f31bfb3dbaac46d4293c7bc5f34e09ff09aea9a3ee0fe5ce3fcc76cad7b40fd7338567a9515504319b701a28a2d52700c539a0938002534c9216af5e05177998034c51ec390679bf5502fc9801f4c2e018613fc23d701342a1ee6063cc190b3a 0))))) (by decide +kernel)
theorem c674 : Covers s674 := fork s674 390534706925 (by decide +kernel) c675 c690
theorem c670 : Covers s670 := fork s670 390232652651 (by decide +kernel) c671 c674
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c705 : Covers s705 := Rapid.close s705 (.cut 235878144861
(.cut 238025627501
(.cut 235878143853
(.win [0x49fb55e58753e,427441877970110,8398374702334,0x75e730adc0cfe,0x3dae725b4ee00a03fe,0x443b29344731e,520379298561,470121000739806,349993229624286,0xd58ce3a3ee00a83fe,0x574712618237e] 0x1c4a3ed2bc1d2fcbab441e3b4c76aeee7a20f050ee97b68dd6c3baccf5fd3c98eda0af5ff76d8c7c9ab4cd8ac2cf09a86b8493a25e07e3d79210ad5d7adb1c550d59a950bc606231e58753a8945760545c48fc70b6aa4dd205e012bbc41a2f10763484849ac8f8e12c9548c60bbc8112e06470ad82461a50f1702c16bce4a3f116918a230c51846a4765f10a7b70355b059934ebd0eda66cc230bc1e16f73ea125304d58b43f93842b0ec3255000a1207ba 0)
(.cut 238059640555
(.win [0xd5a1afc0753e,0x7a8ffe986cbe,0xf47514786cbe,620630142356734,66744854354766,0x41057d750731e,0x881b92278a00a83fe,377607168891,0xfbb568610cfe,302593517358334,0x7060d2278a00a03fe,331305722708,94990031286696964,0xe769b5c3b00374,0x9f49d300752e] 0x7174e4ab6929446e6e3870dc1dc9f8db070ed3563d5c1680db7653610349489384b7354512d185920c207cfe0c6c51ba13799673f4cbdc33f1fb935356bf28a6425e3a36b34e00511538a55f2c7efe540e09c145e1781c467c75d58bed50961e14e2b36030e03096ea307be52180033f60225a91588b1c0ec1194402c98e24a1006ad 0x44dea6afa681e081)
(.win [0x5b788f6a8753e,301081845853374,4561005763890430,0x421f5b72c0cfe,21700877493214,0xb1a262278a00a83fe,3147907212155,68483906342142,0x6658992278a00a03fe,706547032916,0x4cef7fa200bfc04,0x443d2cc3b00374,2100988244737,581404297921] 0x43d1dab9951e5c515d49222d2f616fe59b80cdd20a0bbffde7cb3dadb14fe943096810376112c809b979062d3aeec391420fbe7ea0f6dc1c7afa5e243c746f9e34289c5825e92090eb0a23b3c144790129ae1e1ee36629e78189e059147521b16690c115ae142a76a0aa4c26100380e561d21cda734386fca0322f415268d0b8684c008eb42016a03a04b89c8d17d0b1023040a3765272fc18c1307b1 0x1060fa6afa6822081)))
(.win [762968592381246,419695851236542,4753659243793662,880458444049662,0x181ce431d6a00a03fe,759931884903246,537231518178126,525675553976,0xdd67bdc8731e,1934435152641,395028537121934,0x6fd694ca19c8e,2324071736121,1438629032705,0x5ece4b6db2950f0a48ab4af601e0de02f5,318553223937,1619114091289,0x9442ec580ea0f601283fe,3485506313220,40367563636] 0x7ab3d644e9041b329d29fcdd8de556c26c3a4db753bc428ecfb552809b5bc50fd12f09129c27ca0d2884973506e6f7e859ee12d9c34973cf81a8aa5e430e77ebcc5caca4ca519fb6e66248722cd75b867ff0373f3c5b2c1d376bca25ea44994bec870edd2c358a005a4c206948475c954bfbf82c95dc4011b860d6b72e1a9f444e97c81848fc01212e00233ece243d74a1b4314081070278588869e4416d7313340a2815712846b20cb862f024b675cc413a2cd671c2572926597e0e1f10444c1307bd 0))
(.cut 238026087149
(.cut 390266731227
(.win [0x614055e58753e,0x55c01914c6cbe,6709920938069246,0xe0f354119b4e,1922748671160,0x4bf529344731e,0x421334a8c731e,2006966465281,0x127d7df4e00bfc02,0x1a21fdbe42e00a23fe,1426776758853,2018011800757,3462490518273,0x111aed7620f9a601283fe,0x54ab91be42e00a03fe,0x866e09c04d86cc0192da7cd388e1239c04,235192290441,0x496d14ce00bdc04,0x77da5741cee9a601283fe,0x62986c2019c8e] 0x16dcb87be8e1894a64879a18c3bd5a3ac6b98f523f635386374475e2d1983b12582069719ee2cf0eb01d994ab9cba21a937104bdda66d734cf0469c0acd4c36481eb799b5981a15085125ce42fd800932c19248c42173adee5dece3efce5ca2043ac83e7b683164556e0f46fc009d9adc40c4c7427f32b6539cdf490d57c8a00d71e53532476ec32513c2cd4a2d15b1a529aa35a4fc90d605de0e5851a7cc43f5ab3e6a13aae4eb22d8472a53f66c62aa9043bab69028de492515f8aa142e1481307bd 0)
(.cut 255205955309
(.win [603086266070334,390221244429630,0x938919546cbe,0x4c99514786cbe,0x53d9c8b1c0cfe,129911514296,326724326216,719347363115806,339487591649,0x39bb2de200bfc02,74942768921435138,0x15f4a7a109a00a23fe,0xae3f75fc65be,0xf5657464b5,1477902365441,0xe7068a109a00a03fe,66735033574270,0x7bdf7f4c3b803d2] 0x590b74ed16f7203ac47d0443a219230ce72b0dda340517878243ad3a28fbf6a312aa7815319bfdae98a834d1215304be61e5b6f1c415d38119a3f0f642ef2a790547552cd41d0b436b77187e932c4df1a99dc5be89acd2efd1a886f4c2f81195084c9b03c9cf12ce3ce006e332b94cd12e8ef62bea14ed3574bf285ca72af348dee28e16450fc96511453451e3cefee890bb807134217ded00f88c8e7e44104b210ded676ed886f99c06ed2890250674af1970a23a4c80acd24159780813083e 0x3d5aea6fa681c081)
(.win [0x6600f6a8753e,940904771253566,0x76a4514786cbe,0xa31248b1c0cfe,0xfd8b0b1c0cfe,405551735992,0x41c461c0c731e,0xd75e7e85dc2e,0x6aa4cd0200bfc02,87428427829468162,0x107624c38da00a23fe,1961960432821,2244599116545,0x35700da109a00a03fe,0x902bb77c3b803d2,691428756169,49849886004] 0x4402353c8509c9689951f725f99357d5c32ece718fdc219cb958b66e1186c2141327926c46b80a55f4d48634396d8d01466f37501d74fbb357357f02f683b3095cebac4b9b83276bbeedba51ad7949856e8066c2980a4ca8f62548287a69bcee4de597e2df894e660711e59485ce478163422a56ff40386056672892d6411e2356ca114c09c1e2de2f8c0f4316472af8741ec088421866021071156143d29c8b084582d21203ea269c086b04430cead0422e7490b71c240d1065900482f7fc52c0b2065661716185a411dce191100732c00328184a99e1fa710a1307c8 0x50bdea6fa681e081)))
(.cut 373086402267
(.win [0xebb72340996b8c6cbe,0xb05f586931a80446cbe,0x499f904e3660adc0cfe,0xc138bb5eb284a8c731e,0x328f2afbe1a5f301,0x8f5e35cd3d93ce00bfc02,0xd225cdfaf980f019a4e,0x2bc3d826c7c5065b8,0x13e72dd3a279c083a003d2,0xa8eb19df94954839865b6,0x16f1e41548f30e5f8,0x16998919b6215f308] 0x12dd31848507e736da758d083174605b5e671f9e23930203431655ac862693630d3fcf3681b5bbbb3ba5a9970f1e71810de917ab87f416c18a38d323d6c5a2c7b16fb27c349b512c0af6aebfa46114f4b940382eed8f86103b0f2967728968661fea9809da4b37d238b5f23426b7aad01203fccb51613f57b5e5f4ad350ea7cdb7afcd02fddde75887acbde0045fcd3b41ac01f0b86cdd91e4ebef704049866adf6c51613c6f23179208ba85296b22914b83e8265168080b22eb07825102fd179fd0829baf1a28de2a02bdb8783478ad4ed9edfec51128095ffb0667cb018fd013352b2791bdf4c5789ddb551d4e74c97650375a20f3cf2c5dab7f485e5a51401f0fcd6bb990eea76ab1ea8f75ad0c8ee65d99bb6759139caede728353a5e924171799f3e724214da75ed8b95a44607b5443992769184faec96162ffe3e1e0abd88799331b984d41f6e4e0c6d2eb86fde7e67c9c306b3f76365fcae5b2bc881b1b89ee2494a99506880b964f96ff3aebdacd68b82155cbd59d957fab45525e661ed455df2db20b853e1439e97fe0d9378c35e6dfc6c14190d71d95b0c534ea985a5c9a1b91d93b0a1e0afb8a3875090de2d14a958ad8e38e290b4e05e110460ae793e0800efab8ece086d18abd6be007bd6b3c6fae5d1c4d29485fe5cc2c144d 0)
(.win [91451507782479038,95222699869367486,0x31423d10adc0cfe,0x9b6d430f059b4e,0x912dc79a859b4e,0xab97c2d9348,87879165105435422,0x81a9f34a8c731e,0x62b34205f301,0x96b0396b79dc2e,0x3801da47ce00bfc02,0x13981dcddf52e00a23fe,0x16e32180f059a4e,0xd72161d465b8,0x32048a72083a003d2,0x831801247301,0xfea3204f301,0x1c34ea55c839c65b6,0xc5fc7d5be42e00a03fe] 0xe59756e0385c321423a33788ec655be4f2311853c1544519eb1d1c72b9bf531cf4cc80df53ae4928071ac6f45b994a83e99f4a6a3f91aa6433893967ed7d23b00baacddf781cd8f34b1c8ac92bf54e80d3609ecb5a2663c2b77ca50242497549ffa672eb4aa4a181a6fe42b145d66bd4e2a10bdfa839e189c85adc55108633cf8c594e5d536cb00814659c87ceca7528ddd3f374a5ad7fb1a6ff72e48421b0f3d04a926d52c6fdfe54e14ada702f1ba868087552a11817080032019a06346b598d50fda241a5e77262a70c78109b11451bfffffe2c27ad50ce4b66f801206dc38da6962c5033ed6e043f23f22e2bac6cbf101f061f82c03c46c2fdfe906179e92c88ac1fe30cae060484465c00ae890e0cc190a46 0)))) (by decide +kernel)
theorem c669 : Covers s669 := fork s669 390233176939 (by decide +kernel) c670 c705
theorem c651 : Covers s651 := fork s651 238026078957 (by decide +kernel) c652 c669
def s723 := a s722 238026086125
def s768 := b s722 238026086125
def s724 := a s723 238063826669
def s735 := b s723 238063826669
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c724 : Covers s724 := Rapid.close s724 (.cut 390501095261
(.cut 375469226715
(.win [0x7289c568753e,0xd1bd8806cbe,0xf524e7346cbe,0x47b3e9c0866137,6893056372925493,370041080282174,0xaa4276647200a733e,0x2938efb79a00a733e] 0x1000bccdd4cedf9301c2ee518ebb11e2e5472e5600804260e8d3a55d904d24ffeba609d9407fc06b01c2dd1357fc377d9efe75b0a9bd355c27a90512bf90475032027b5f936ba1bfad946ef072b072be7856607ceb99179347327bb79a371ae4424a63a710ab18bc7a94704f5a20ab1b8a60a59584e69ead17bb009b8850a224b4b263319e7dd41944a2a212d3bbf7b45d84215ee925001528880f05ba 0x1636ab9f69c1a081)
(.cut 252789513053
(.win [433583395466430,821015215369406,0x6b06e578e37e,0x6c499a95f30e,9029177411476167,0xd13f22c0866137,0xec5f930399ac5,0x137b5e9ab3e00a733e,0xf4ae79ab3e00a733e,0x3715b8eafe00a733e] 0xa07eda3c37d93fd010e90e0b6880a6105d22184cbb6d3b49efb5590123b81290fd8353da4098711f85a47a8dcde90edbbe229d6b98cbc4c9e2a91dc370a5303f9403a809a5a4c81560f12d689b0a1dfb991c9e5bbc29ba51e1aac0741a0838981ae0b0f187cbe479e41d364151727843b49ee7ff9ce608764897b57dbbd43ef6632002526ed6f5c8b35776b7657e0c190743bbdbba0307c3407de0085222c03de80b4424bf5f18494b0a468c009ae0062e20a12073e 0xfb5ccad6ec965df924b1dae4741c102)
(.win [0x4dd5780446cbe,0xccc580446cbe,0xa3155dc0e37e,0xeb13a2c0866137,0x35c6d930399ac5,0x1c75369ab3e00a733e,0x4d4d79ab3e00a733e,0x281a78eafe00a733e] 0xb104731414b9dc168c836dc3ad210b3e7a2834aa9ee6fc8de00943ab287bcb8950e85f976308b906984f08e8b411e56161897c0f35ca5d2d07bafc5ceabe40918fefb67e1d717f078b93dd284df735feb3fa09033882c6223420409c8023880bad4922601d3aa009f5011fb010ec08295744a365074de44a63014336855e47383b6295931021d02422a45c397104af3824caad2c00660c44107ff20244c5daca00a8a01fd1504133932430779804eb9a4688a046664500b10a1106c1 0x3531ccad6ec96718d24b1dae4741c102)))
(.cut 238025627373
(.cut 375469226715
(.win [498582850925886,54449451595070,30741232905406,392989061211006,87325428616160309,0x8c18780347c3e,311979406029630,0xbe62933c633e,0xa17c9d302d9cc6] 0x38daf6636be1006179ccf4c49c47759b8beb1e2bd11860da38f32ffddd440eee8bc0344e6eec317c97d7e9f8d9bbe2d7e19cad34f2b254efd2eee2b2a741109a7f8dcd69a00215a44d5e39fed46fecee50e7fdaad4535e84665b0b6b3cd5c21d988d0a8494d5a15e7aea31c1dfb69d31a72a86464c90adc21b3794e56ecdd0aa5152f2b9888a00459f535b08e5f5504f83d41524677d42ae84cc9652c2f432420654c77ffff609ff14811063c 0x3674aab5eb41c081)
(.win [852428606172350,33901748478846,0x62679a95f30e,0x278b02c0866137,0x9a7ca3c0866435,481197401865278,0xc85c4a84733e,52868324025150,0x267e32c0866136,22847523165054] 0x9e2e56bc8f97c89c03ff3dc11b7d7d314e3292c0de2bcd9daed24013ee5002622bacc4d8223cba44a02535f3b090b619eed13d6258af11567aa535adf73990ec8094b0604b18021c411ac7388411c2699a14c7b44192998a54510ce9e260c0369ae808cb822ec84421b9220857d2b20f8e4adb1effc4c67ce1cac119a19b45486e048a621cc8288f31fffea4cba10fe10588dd24ccab905eae16e7bc80f05bd 0x48fdbb7ad58cdaab5eb41a082))
(.win [0x399b9c568753e,0x5e859e728753e,17702872736638,0x6af9bfb79a00a733e,27305170803918,0xa3bce8d200a6c34,0x3d3205439d9344,0x65c458143846339,0xf96f8e206cbe,540218423012542,3673083374782] 0x560efe83ad01a3223d8575a073f8b3ff1abbba9c14e47da0a8ab077bad08c74e72e8c8abbfe6825e02be0e719f434d4f05b02e04d4be762359660e12ccb207e6104c01132fca6c253eaacd9044762a518dd18da86a6859a58ff2f2dc9fd2b1615c384db1ce610a7c798fee1763a8a0438475e455648d26a408ce7105f48043c1688f3743269208f4060a66d99bfd586e93a6e4315a2695b6b573ca3e0a7697099acb80459d8c209d8c81206ba 0x4fe6aab5eb41e081))) (by decide +kernel)
def s736 := a s735 238059181805
def s749 := b s735 238059181805
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c736 : Covers s736 := Rapid.close s736 (.cut 390530971485
(.cut 253095696093
(.win [732503949735230,980650559827134,377267264197,107685450564,0x477475db0733e] 0x1ad638597e7194d9444de7bfd5a5e65841cb02bef4e42c6de5c0e1dee4c90cab774654d648390a47139842da64093e4921f56b71e674b6b4c5c53adb35fe049dbfa949a7aa837619a10baae6eb8695f0fea95b326e1fadf8c35eeb0c303314cbe21dcfe4e0f93d54dd9c0e73928c2a3abc5806260693c201ad3ad9807f75c5fce6c9c8598c919f2f64dc90bae523fa075e7b2d11bf28d0b2abec2b090885192074f891760223100d1038e20203821b7a4733a71e4a1c271e11129248100646 0x8ecd5cfb4cd66eb9f6ac1a082)
(.win [481196823311678,0xc9e58038753e,0x5de780446cbe,939556312739006,43391609529214,0xd912630e37e,265218529989,0x7db61388733e,719859565491006,213100819509] 0x1609187dfa2678c3e7eee21d0054e72a8c5ff518e2947e1a20fc0c4420b17888ceedf148be97ab69374f2c49b5db104c4badf7775761a4517089cd38d6e6c1cc55ba8cf97cf9c4a04aea321bed0fc8d82991ed73fd56647e11e4e43aef9cf27559dfe3f59a345ce08c79bee01e56233a686b90a93d693d7911b484b2d44f2c5ce714bc4a6537a961fc0bf2bb096f5cfaf79f58cd4098dc85d689200c81005ba 0x1a44ab9f6981a081))
(.cut 238059116269
(.win [0x6f2780446cbe,25785126382782,33902328835262,28965586628926,0xb9e75da8713e,31135469253] 0x1614910e3d519ac742313b6fa2cdeedec6d89533922e9dd04aefbb3b20ec07212d19c1bfc59641285dacbe5b19c7063ba98cdf6d841d1d5468f89bbe8d60c962784337aab6cccf01607c4ef619fe6ac4e38d991fc920c1f22a3fd7f0bfa45368c70714270cbe80cd641ca0d04ac 0)
(.cut 253091567453
(.win [0x4a7d0f608753e,0x420b11948753e,543318001347774,565204327111,974129488183,430932597445,222465987396,496493241594686,1437390369079,3457158508854,3208279780404,854800887493470,0xf2cf1bfcb35e,751465719182174,887089640813406] 0x1af9fb19cd42ace4f15864921069c5f2e1b1d914d61f3acb3bc5fe5262fa1fb36d6c1943a4bcd8e9b021f51047054a91d0d1debc268a6e951e5e3ebbdc62537a2e6ea204f11e70bae61cebac3f3e69022498025c7af91d7b33fc9f9910af751ba0126ed3fa2f02b80563e18b6c0fbade6efeb8050c05b3012f4684f25f67b1cf8ca6ef8a1469683b3a46ca4f4824c9b38d62cbca57af609f56c01e1310a1207b4 0x2224b268f651b892e5b6bb23765ec31c764b248e2440e472396c901c104)
(.cut 373053307757
(.cut 390534715117
(.win [307159331007678,107078326983,173897179447,185202742084,146178673349,73191944503,497311124167,1256427122998,0xf641a86c34,0x85e724914cae,0xc95059294cae,83236914023598,0x8ee2b9710cfe,0xb25859250cfe,0x876bb9710cfe,552801432629] 0x1dffde8b1444ae8bf08525462760a1abd7cfa3bac2f36adb942f1e294381d2010678a7f7a2a2312154f14149ad6a9c7374560ecb88ca4e12c544be22c96cb1728573127a248eb057f7c8a07628fc0a2ab8ffdd2e40cbc36fb017d4c534622d016de318d54d1816a369563ee08b8f85effa55de2e4b1846623a4f228734d212a52a120a4762f0495c508df8e4c6f34a1005b3 0x17af2e92a725b26cc92391cb2489d4c9aa8aab6e13cab923b5b8ee6f8e472396c901c105)
(.win [0x61c491997799344,0x1ad2ead822c7137,0x9765eda503d8ac7,0x1364571c08cc7136,0x1126b929d8486c34,0x5d459092be80cfd,0xf4ab7e380987435] 0x8df0d72d669f480c114a5283b63291ec151f47e6a33ab9f036ccb341de88af1d4195d069e25716ba5b612dd3f0e56006d0584204bcc44d359a422225ba3ee74b13524198a79acf45c072f9542d458602c286652d29305bd59910d7d33ad440f76cc131584d15c2eb7c500f615795a158a1ac2753eb73fbf8e8f94d2e36479227d6d0fde2c20eef3460999cf6903104b9ce16cc5b06d357cc02d2aad22e9150c45caf038f1a5a7c00b8d1aa1c53fb6d2f9cc0d07c0aa7b93915fafbf1613c9af8b00642b2bb06347a2658fbc9a45d409d995657cde2143a8ad90d8314224d01d4f4c696e4aae3940b2cac628504f2fa8c18966aed6d5084f09904816763f2d29210c0dbcf80462dd4e38a5db5f4018e1ec59a0de011e91d77b86b05ea793002e9d5b19e2c704e85bf0859225f45499e08cec8cc126466b3c504cb39ebdb1fcd4054c00fa092247896fa19fadb878a4db97016591a681622cc231042 0x16fd80610492691d8db6fbc83aa25d254e4b67a2ef0279247239649044103))
(.win [4566222638708030,0xb9bfb199ac7,0x385782211583ce,0xc9ccd947c34,0xb31f9147c35,21314597843255,3605811268295,34701155266870,2471536725190,20902759918644,0xad4f391854cae,0xb94f54c00f30e,7730941440859,4973194710203,790030781611] 0x6d5129bd84c6a27430f354ebc44e4894cdd0f8c15a5a06fbac52250284e8d3bf3b39ebfb8c4206316f6556049f99a383af4becfb363d25234f9fba31aa23f4a2100695ce2ebc7bad5ae770474a3b3716a960940282c6a0290a5eb1714242f3d27382e12cf9211ed71ded3c4669cec70d3d05e789f346f69ded3bf76b0291e0696e1bd8c72382f3f1ed0dd235ccb4818a3c4bcf39ac73e00426079908906982d1df9b0be45e0427889b339cf363581ef80408ce50c160933 0))))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c749 : Covers s749 := Rapid.close s749 (.cut 390233176795
(.cut 373053307757
(.win [0x3f875a80446cbe,25156678425285,2857967057972,26237228389188,0x52df920fdd6cbe,5622503076917,19678517031223,0x67ad87a1c58c8e,0xc32e8c38eca7103335ec733c,0x2c84f335e90cfe,0x3102020fc10cfe] 0x11e2ec5510ca78bb614e5172902d418409a2bbd3edecca665974e7b2d716321e3599fc2a9c24c38c2b77eae7089893031789a075ad89a9f0d58f728177b6f854595b783a9b791e93b2e200c47e7c32da43480d13c957b5af7df11ae61c51f45a4961cdc53250d8dc2d553b4874c8d0e1e48ef7d6a99947a302e438a0a81e6490fc691e47d16216f854cbceb9ced894e00ecc23a9cc3babe2b757a2ee1d472f82464ae00bd3c52a8b177836909e78de98516e8917a155396200d15821454acf948e7e1cf329f062186c8160c6e00c15093b 0)
(.win [0x49feda80446cbe,34775071038151,89235241671365,0x77fdf17c7c34,0xb4d0cf0d9344,0x19bbf120fdd6cbe,0x658aa36c7435,0x6d578fc47137,0x97accff10c8c,0xd4201f84733c,0xe193e110cfc] 0x6e6d9d8f733ad8a751964770e0a4ce313f7ebe12f72646c70b9a8feb49162fb30122c261fc81314005529b0216a3a2da85008f1873992371831679de9899fd4a2e2994c8499f2fdaff28e78f65d34d7384c45947d6fe4a811de875f30f84d3e0549f35ea25d720ec3cdd41882964164708a261ba8974213bd63ea9218bba2928cf25b389d04b3407a6e2803f13c1adecbef050fb41dc84bf44f32622563d8c17a1f0674be3c005b2bf280fff4cc025bc13ab4dcebee07390f5603cccc091f7eb06095ffac6c443a30c69ac25c9443b42f0107016d50e190ab7 0))
(.cut 253058013037
(.cut 375200791277
(.cut 390266796781
(.win [0x1d54fe5d9e199ac7,0x3db0b738d9106137,0xc106c6551146435,0x1653797317a59344,0xe10d3120f998ac5,0x1184be9ea9107337,0x318330e05e198ac7,0x2cb4c07f69147435,0x3c357cab9107137,0x7c4e91c3ec907333,0x2e3c3236a98e48a37e,0x6dfef14e45946c34,0x6dc24c29b496054cbe,0x5f56c5fca838454cbe,0x4021af88fc96054cbe] 0x59921e9c9a282e4c0f1c286a7ce62bee70458bccc259f2a1a09a3e9b745472007c8a2e79957338be4d329689c26ac6fcbfe948e9d7481a90f00d7c903358ecfbe79c317171bd8d2264ea1825eb71eb6f959981396b218ea66c0f93263f9ff3f1886f613ae1a96ca9ce34f8f732cc1a4a65bd9ea3f16d1193ad63f1a365cbb45800070a8dab141ddbb48fde0c370fbc56ca06eb1561fc40a1580c53a03177c88660001c2a36ac50431aef2eb830dc3ef15b281bac5587e3068aba8f6d40d1e267cc78112419f7b2716ec83a07d74877be82cdc013c58bd518824eb8d07fb8adc9742a601134eadb2d4122851aa5ee2269d5b650444d3ab6ca00f0dff8dacc047f34155f8f0ae90bec8b0276a39b76e297f749736c104c3758f5a211392962bf02282065759e04c4531dceac19dfdddbbed02f38b926030a28daca5d5a04ff97dbcacc0a668b03f62810c7903f139b6bd43a7da228c2711bc 0x2269d5b66244e3aec72501e5496112491dae4744c102)
(.win [5919104146119,0x6397602211583ce,585981330747703,0x2a452298e48a37e,0x7d8282e2708a37e,0x2cdc6fc96054cbe] 0xbf2b54ee62db23dbf53f67bd9ab8157ec731509368e94f570a29ce287dcc63651bc3e8717799af25d432becbd5457e0ebdf0628e880003d34246376d215e2a16e756b335faf117739bfaa2de985e4c8163c2a66423e656771b083a6c6d8a301506f6d7e35bf1ceee17e13fafab5d5b5d3eb1ec693696a179a964b90e4030b9b076b3dc0033b86fe8a38a6d08b6d177ccc8e3bb6d0a688b15eee283539ac6734ca617f44a0fa7cae55f6e23d870a3eda18a769b3b91392623e9d0b7bbcc54e0d54e58be53ceb524281283af5c9357f8ed7753c3ae8f7e210dc15ae9290ceb3b8fe50e8763131b948feae06431b91d8d70607898dc8f390be251e1fa3bad3623e9e45cc61a0ac2 0))
(.cut 373086862061
(.win [210337035063,535278154039,341929128755,367447534644,257522224314,327384666954,74893839545] 0x17d51f80d26edd93491645d31fb424fa550d740480deaa1523eeb35c93f4f158f86c679b8d06890b06c6435c6d254525e982cc60bce2211093b283b1d06ca06c093cd9cff0ab0758e8d68fce7d5bfc7315a18d7c73f11fd927ef60d9f78fc5d93c52e95c82ad5b6f736831fc5579a94b23169183d96948d4a90a075c6d27b6298b709fbcbb04d4d0d8e142a7e0c2e84422b05428448fca460f05b8 0x117d6daa3ae5b52272391db23921812491dae47524eec724764901a104)
(.win [947736729191374,471206562503,554605769781,680233300279,1164549583667,1220265987258] 0x2f06e75fa2b194c8e0c2f61d90a3854a28ee03c6866afb798db896c3eea859b3c50cd92e8db8ebed062c66eb50d6a55c73b14bef753d4ff6a14cd89ffe684910372e83fba4bfbbac800bb9b95b3c7a35c89cb27a1d97ab834cc6ddab3cd4b7e06a5d6e5d2381f75fb50253286ce0a1b4c71836097a82f4610018c580903722903fe49e4f0c702c306a300fb3d6081ae7cc110731 0x4970aa9f69c1e081)))
(.cut 252823132013
(.win [0x6272514786cbe,651515252731070,1638886118212,1861274596151,2437985700551,1585634636853,4265598546231,3091158299443,689273348987,604581993611,5217673833524,312701395833] 0x504b0a8e1b1d3c5501b6c20e81e5705da9a6d8e4f0709045db19ae29cdefa8b85d37f62b2ed61e8cc90ad96124dca44397028d0cf4b954c6129720c7c5294a3582bb54d5bfeeb3389108e91410984e1c64f2680042d4e6a0f4d777f22f73f35f1594b6bc088811e1a6f402de5a90d5cfe88ac23201b0fcb3a40862dee9bb8ae24feb44fe066f27eeef399a935fa3acf27fb45ff593c4f2092c2bf6768bda19e1c25a54ae1322ab5218b908597bce7be858439379571a01e03a20bb4b04d9bcc1368218a1307be 0x2060ecb34e6d942a30ad72b9648ceb52da964b6b8eaf732491dae47422104)
(.cut 373053307755
(.win [0xcd43815947c34,0xcf8b5c7a59344,762153775954997,0x57708fc96056cbe,0xf1465e6198ac7,0x8015919147435,0x9eb2489107137,0x7b1a160d8c83,0xcbb53c4907333,0x3c2373c08a37b,0x6d6da03211c8b,0x15c114fc96010cee,0x151efcfc96010cfe] 0x181f2bfa8014ceab1a9e3d37c5ce8c00493dfb914a4ab18a35ca34158c61fcf9ace40f075a9c059667051376f0f63efbb92ea81cc60452b34b1da40b675427cfba494f330a246bc2e3f417d174cfe00cfba47f9f2a9e3f54cdf53d290b334a1fcc861e4e6afce516c9ad57a4b3ecafa7e2be3dc2ae0f0491072fd234a0cfc33640bfe00989364ea44251fa6ac7a6097b8586d078a1fda4339560d753c137f39ce30cf3d06e3c5aa47df75a9214ce0585663afe5b1b2b704390ddab0e0281cbaa6ab2eab8b347eea7fd24a534bb5064f09d318dbb7dc5bcc1f6ed874db3be6c7c0e97008722c38042d20dcf1e8475e4917c210e345aa47de54c1c0cb9 0)
(.cut 373053307757
(.win [0x128de9605b47e983ce,77694097213127732,0x16f663a38907c35,0x83836e251d9296cbe,0x2e968eaa1e58ac7,72517315370447925,0x65f90d36e947137,0x4bf0f20dfcd1c8b,0x250e2dc55f86c34,0x3b740ca90e844f31e,0x2a194f1f7d0cec,0x5b0fe8f8c7c733c,0x1093d9777859210cfe] 0x16aa7bfc6329a495f1b84c827ce127763df9796fafb0e534013cea34a2f83c4dd77ec6b1fb89095adad0f58ad5eb0c275364aafee79a263e3e6c395a22c28ad8223cadd304956a8dfc54541182f8a06dc533d402d54b17514bb95ddfa4b98dcd83bc42748886c3217a7e8f55a9e0c8732cf918e1df8cf847ae49eb6072bfbff6ca85fb90b5b81214b67adf31b83bd5cc8f27f65bf79954678b94134cec57dc7742d869457c0bb83acedbe4d395055e8447838af9dd2b60c80f04cac6d01e79280f2e7c9115d90d78a137cb320e7c50822115e128560d7677d176fefe1811dfd199162d077568acc0ccd9f3d71e5a8ba126e88b831d4bbb350077a2e15f5fdba9c111225c658446e99b3de0c5a80aa1c52b441d27841af86dceec501bfe61c917eb00ea706fafedd4e00c220fba 0)
(.win [4139141405381,0x8aca9f81c983ce,0x3f5f2d347e983ce,0xa2be55887c34,0x9e924b107c35,0x405e9c1d9296cbe,426119243598535,0x6e3172907435,372720341381431,0xd5530cf47333,339215606684811,0xc88f1fb86c34,0x39793a6840f31e,543906479764284,28328512261372] 0x282d87fe3cf0f75a817771b0226bce2ad4db3a7e11b05697d2a84f982eb799ef12e11cc44b8dba578aa2b38fb572ca7ce639de5f09f592459dcb262b3979743961878ec74a93a91c24704f520298567375d7cb057a0fa47637f6bdde3780dcb4e903d33e08f057ca41281bca02dcda923915fdeb8942a88ec74bc757bed95dd3dc8ab3c0d7b50dce1e8f5076dbe2467518366724e48169f4f6290d7adb1ed815dd8f612e7ec4e45a980768dccae173a98cc03a14487969eacdcbcfd5d93137f95f660e41957beae7e6d6bf45577425e3a2a1eba5ecf68c1a0b35 0)))))) (by decide +kernel)
theorem c735 : Covers s735 := fork s735 238059181805 (by decide +kernel) c736 c749
theorem c723 : Covers s723 := fork s723 238063826669 (by decide +kernel) c724 c735
def s769 := a s768 238063302381
def s846 := b s768 238063302381
def s770 := a s769 390530520795
def s785 := b s769 390530520795
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c770 : Covers s770 := Rapid.close s770 (.cut 390232652651
(.cut 390266803931
(.win [852981915425486,3569980826937,673509903049,0x87e234a89b30e,2060312923386,0x4f969762e9686a317d747e0da63fe,412646405906,0x24cbe7f3d3f090cf8cc2,2249030208750,56065463000846,4227657211662,68979766959886,0x6fa2c2019f0e] 0x41ceb89084e4bf5249f30e71bd7950c77383db2a648a23fecf9cb05526e7cc5fe570e44b2da30ac1681736ba97f02483e57312492356bb71b91aedd82a0a378754c6b592aa4e063d54d2876ba70b6bb3536c2ed4ab472cef019a917be7e9e7f03d7be920f4e491a8aa27c54b239c8dd5ad2ed54c004333ad5fd0609b020e4ca88e53284710c143b450e3dd28b65f057b79818c4408216ab47d183b774290a0e672d81d3ae34028002015810038704089a58e7103b6e8d200e65871312ca12073f 0x25a8db9b6a81c081)
(.win [67598621369657,22304462572233,61742181272826,6859004213486590,33244034922258,39578754976450,55438655725322] 0x1f008f6d4b7c7090b195b7279e14658375412aecc720c3332fad3a0b0aeb8df8437c67e23c3f96587cdcd57c9451153d9ae7d6a8a8915f0fef9d19a4c26de7aa7e0af455bfec414ee6ca3ab3a4cb955ab9a59cc65a8976188e364a75bd2280465a9cdde66d488e4519dabcff14e924f4f1502d91cc310be1e1c608bef16c68966a5561d537dc9014ef907d6f37412f8021429dffe58be6d80152fb00f504e903e115c59049eba52d3e70475b4611367f4606e199910b927144028e78c1709b4 0))
(.cut 390266803931
(.cut 235878079341
(.win [0x4c241afcdf30e,19229911049529,6176560745161,9919479690408718,8306465459450,8033579392328702,0xcc1b1afc8771e,0xc10ed748771e,549782053746462,0x75785ba059f0e,469361530085134,955475755900686,803322192994814,7025375960581] 0x4ec585437622233391a670290bac7a77bad83e2e1f24295584dbaf4876978e3bf6867ca873d347357387f37496d0f1157d5805156561300da49e8eff50fee22b63b9c06d174ed3cd799226bdd5ce32ca03c77b17ba7bea1594d1e5d6c2ed90ad12ce74e683bb9a8d71cb56a1c1d980bd73ca5c84624858a71eb781df887d764067eb562ff3c8896a9d8000650871edae24ba53ecaed64ee9cf7fea5a1d32b73659bf66f1fed994c017d753ee4598bb7f4e3aa82cd74944ee2ba5e5679e9cee8fb28ce79fd978c900dc12c22cbc81408bf 0x26324dab658ec6d06a9a4adeaa392a092e492b7a58c22103)
(.cut 390266730219
(.win [0xd7754c11f30e,0x3988320199ace,0x43002d8199ace,4672338814265,0x69c7a6411b30e,0x61d3ad811b30e,394906741879566,1133293620474,148682150730,0x50ac48cd6969865db104be0da63fe,751148508935966,0xed8b2005de0e,817063036050958] 0x2b00876b91f5cd1edf75fe49a88e916339fdcd78ee1aaf648f2f544aa13b8507deb734b10b4ae16a660e250f6a3f0fb6aa9d8d27e31a66d6381fc993182cc33f5814f11b518a50aaae7e23e0c1e7305db563e0faed76301abde52fea65cd0eb15abaeb41159566ba0588368072fb67ee0e8772a602e29912fa3ed379f93ed66ead7867c9a9c83036b938c30bff5c64ad0b5991788809a3ffaa03c30dc076cb671e0311818f106bd590291c8588281eb699bc89f95803f3c24812073f 0x13ba1174e397bd9663602fc60f83df18ba108c47d546526c5ef7c1d08459b041f08c1f18be11840c8046127c20f8420f8406103e108422f7ca1183c1e206)
(.win [0x43f0320199ace,0x3fd02d8199ace,8625990427961,4760311501533966,0x852bad811b30e,99687869821710,0xfb7d904cfa,0x48ff48e4063fe,345784864841486,358669766483470,0x60b145005de0e] 0x8c800d2f39bab4bda70b67b42d3b60f0ed4b0a2423274f5b6144130fd5f2b58557801518d182b111551a8c73933bc3232370753adb1c7f0420b74e477827577dcb9052a2366cb4773988ce471ed3e43f33b91ba6297a861c9df591b5b1cc3fad83bb912f82b3eeb3d951b6a66c0cb1ef03026fedb52dbab9dda337ee83720c18a5c5ed5f34ddc850993ee2b04563c25aec6a269be670b5804043ea2c3eb4820a6054b930301a71ec3ef4e5da666c5a52f583471df97eeb6cdef503084ea104fd4881307bf 0x2675c2108422f7c61084006bba1174e397bd96636f35460f83df18ba108c4948c6526c5ef7c1d08466fe41f08c1f18be118416b0c6127c20f8420f8401e206)))
(.cut 238059706075
(.win [83143057316558,142404773177,0x6d27d74db30e,0xbc7ad300770e] 0x4ff208a794982d8e8474b791fa36d4fe770fdba0c5b06e47748e86309c7889036529fe8145e74157d2fe5c2f2d398da6c48293ee9d05a6cddf370917c202ac641f2d45b96ea12faf0a4f410d3b0c5c07650ff687babdc71b0835d04ad25c7741c4e0a4db91460004d938d9384c81cb763c73a353a93dfff0ca0d04b0 0xbb7dbaea810081)
(.cut 255239575259
(.win [0x4bc5ba55186539,0x436880a9b98ac9,0xc0e782b104cfa,0x332ac5d6099f0a,0x340e54db1044fa,0x4aedfd5bb55f7e00a67be,0x8782cd700b4588fe,0x35d8290c847701,0x31a01d3804770c] 0x3dbda02a003180da0bd8f8f58a882d02aafbff68c3da4598e18bd5cc451677fc9412e845b0ba0412931c3ddb8feeca80ff1b0a9a10f87a7e7f756c1329bd8c66011127ee642c96d6fae64f82e823b6c878d036c51db0e077f37040c8b25bf0f01856abaf103eec138de7615effee9316630b35bedfdf2ea90b40137366c2bdf70144839f77029e84388d8209f9d9ec68d99af256ac19e45712bb4be90fc7372b8663747b1a00bf3f37821ba5ff78c2a0ffe3f622bf8e2708b9804bb0c2bf8e2720b6383671cf81073d6d50ba5ff650415f486c89a1bc6ac09c5728b38534405d58643773698413afc35861661ad7f1af1a3ad704a81630b5c2f68bbe63cd07793e3073f072fa128eaf4ed8c1f0e39 0)
(.win [411586801460537,354583402089161,900031160074,438454337946874,0x85b6ac807701,398660575753997] 0xae7ad99c1f1b8a31a6372f220a65b4c23e6d88e2fd354dd2bf8332364832de5d6f2db00e4d090fd20b0f504c367448181f6e7eeaadb5da501220a1256ed21d81ac3f5accf4c460ecc99087a530eb2982506537c347a90d1fe174053385988d71b9e445d077fd5e173ae6425d1e6354efd19828258ab5c92c6f62fb1250ca64a58072735e90792c7d9ffb16c494817a5df628e69897247312724a79f732e53c80ddca90f2f08532096e6aae326cf6901f39f28fdecd3add5fbfa16b65121eebd8aa32e1a46269d9f0a54aeb8601094c6066f7aeccc190ab6 0))))) (by decide +kernel)
def s786 := a s785 392414213851
def s805 := b s785 392414213851
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c786 : Covers s786 := Rapid.close s786 (.cut 390497418091
(.cut 255243245275
(.cut 238063900379
(.win [0x42ff7e06915186539,0x1005b93ba91b98ac9,0x80169afdc291b30b,0x155439093ae1c0cfb,0x79e031b985051969865db104be0db9c0b,0x2fa5af46b7a64007f0e] 0xbf61cc2ceb9325a82774eb0a6ca3d95d53563d1f40b080bf0617c62fe6271f34c841fc541a1d9371c0604c61ec6df83943aaa72e6d7b61c81c87a138eebc5d7cb7d9c84d30d787cc336fbaab90e9b53fad3f0ced2326e36742933a7c68ac2d91ad1a3e0acf8e494f898120208c9df817f8afd86db25dc3baddc64a047504f1204f8d01749897b47971f7695e56444ba2676c0a69ca3c5ad7b72c731cad6f94698261be1a7a27a7aa2340bcc84a876ca824deeccefb2e99ef77dc9bf84cec78252162c70e953111733440e95c0c98b60b9b735a48fad53dd27f1f76be03c3115b5d46bbdb9da8d2f07424fefd688039654815d56332ce9ba01a60fa04233f73cc4e5482ab264eff2e867be6dfc69f0f0ae93f7848fc409b154d9ba02b06d97cad7f21698e8ff8b300e30f3b41195515bde9e4cf474be81c1a49f68451697dc66953f923f5762c6ba673e8e2ea3b8c8d3387b41195515ae81c1a49f3ceab8c483d504605fb0670581145e1ef8a9e05fb067065ae76af668b8da79ce07326ed52cbd1bb6688686c26112c1ff538b7db90358a7e7221f4d8a6668a0082f307215bd9432b1de0b161482a1347 0)
(.win [0x2ef6ee754c1df30e,0x3080702d186539,6709932811979465,950996533621515,0x26eca3a61c0cfb,0x14886cf54c04fb0e,0xe331e29807f0c] 0x56292d4150ef39161d242fd2c9c76e8ed17405c735919d67e12aceaac9ab3bc1b782b735a2b77c7c942724917b9590e071ad021b75d45ec0e099740c54fef787a7d85bdd69fea1a31b72f4869e033dd0f5f69d842b0e644557a15bf4ad860ee453c0b6c8d162766319f05f37934100418c4b1a30dd6f8aad030a17feb86bcb9c2372e701982224dcc7dfdc68a564d4f1931ec87cba70f2635d209f9277b27be56fbd9a6a93b36b83a429df27b5300739a5cfbe5f81ed3d4b34f4521ad1ad7816d0cf172652a9ca685c66973f0976e941e907346fea61b420dc5d7fa6b0eade281602a7fe9ac3ace0e5607ebef21372460bc16d539f8f799793aa1e0d37 0))
(.cut 238063834845
(.win [0x7b5d5b1d186539,6724477852945097,0x38e78e4e1c0cfb,0x26f32b2284fb0d,0xcc7dcd98f403cc03fd,0x81679c26f1969865db104be0db9c0b,0x8ebf582d80dde0e] 0xa69dbbae93ff517ea4e34d9480a3ab9ae0fb3fc5e831acf14bf802747193a8eb1cbe474983be38e5323236707a434568504b410f23efb7171d84d3cfcf2f00709fd90b8f1ff0e4fb849095f3dc6a568d0d2e8895b06e9ef57000de9992711e02e7ddad0e8a88f90a3db84eb4061131c0c24015a8f0641c554594265fc5a38f646dde232b6c7895f5f56516fd21c079bb758929cc07f23f388fc450fb4b9da48903a00719487c4c698c8e5086417792e958394a484b72118173760411c8917c34bb1399f939cb246302170db0f6b6335d794c24c9edb58f06e043c5350ceae09e06a0bdfacc1117571b9290690427030379df6102381cc1c6c437c93ba48675704f07505efd6409efe57c78e1e0d39 0)
(.win [0x3e469e25186539,5169129669102281,9805922211466491,5539519072107277,5306797059214589] 0x1b2d79fb3e690f024dfc7cbfbc3d91afb618d06736ecc11130c5899d2e2b0451240518033cddd5c84da5b61d092cf8897cadb1130c204e80c9226c4ec9f2d73edacf203e540517cc2e8743fab9236037668f41bbe3bbf5936a4392024de2b9b169d00bb6688f31c8e04a6a2cfa5f292bc2b7e138079b71cf152233bbe05f3bb9fcfbf0425aff0ccf5bbbe05ed8b9fcfbbe3a9eb163cf00a55dbcc92a48c43ec46496a9e4037bd60ec1c3319107c144e7879c7933dafece0b3f9f1d582954fb3c1ca9e565c1039a2afca8585078bccc1af3afca8585078bc9466c15ec3166803fd50ee0a15c084f58b1c10531401c784f58b1c286ec96cfc8ce1f0db6 0)))
(.cut 390266803931
(.cut 238063892203
(.win [302557669125310,602785105681102,3137022223673,820367690441,619210574155006,1171898086155,207871544571,0x79a2c500ddc0e,0x2686fb8792632261c7451cc23fb,0x1f92c31969865db104be0db9c0b] 0x1a91d551fecfd364cb1b41ac869c20fd269a825ddc027968e1d4a390072141ac27d5ec972a6e9d49053e753438ac11465c92e8e05a6346516fe0395b93a2813bb420ce0469418ed7fd075bfb853abeed65313b72267216d33d901cee223290b27c075ffe6e241ebffedb636c78f83f2ce61d30f5302cb13bc4a2b81ec6e81518a7efad54370c3642144e2c3b7d1ced1163d7ec1b19c522f3a0a60ed6b4063def0fb0c3bfea84447d17580379edae5b0c6fbc9f6581b3714b1b884127738882d0986fe35c7118090ab206732c8cff61289a8110749 0x2666e22221e65e222007ddd9d55de6766a4636a62221e65e222010665e95e2621e5e02682e97662221de1c44a21e221e65e5de423b2262225de6222020187)
(.win [0xc67cb2646cbe,4198818669881,1232281897673,813824132271358,1319269151499,175256636667,650615068679182,0x5a9ac500ddc0e,0x3f6c098792632261c7451cc23fb,89811591733006,587917940858638] 0x13b2631a905db7ee89367cdd51d78e962dc97ef97a8729cbb8aba33858bda2ecca03ba6603ce22caf62162c4c783af69110e377a75de5e2fca822c9b189f7985f26692bc6ffb1231519217314c8705317359cb7f2f0fd69ee5ba7831bdb07fcf91359d0d6b1051980a1d6f06072f93d7e00f37904a640392f1c45b934967fb4a8c216fe0394df4384285dc29344347b2418f4d02210ce1ec3012a3ee2bce10c6d8823b6212fe41a2c50845918ea9c8e034f7052531c248f8a78b040a95a39b3b08a120740 0x266f11110f32f11100ae1d9d55de6766a73cfcc4443ccbc44403ad76798898a9a881a3774bb31110ef0e81ce1e221e65e5de41e186))
(.cut 375502780123
(.cut 238063834859
(.win [86224856586413369,0x7608ce650d8ac9,0x4cea9842580cfb,0x4cea983db023fb,0x6f9e570f299f0b,0x3df819cc3197495e3c8efd7bd90de7c0d,0x30f01b45819e0b,0x43ab67ea68457d0e,0x4825672967007d2e] 0xb97a5530e4db648c73d2ea4cc84aaf3eb19387a35986274bd790eb56cfe2cdccc71f8d3628bb9771a86908eebc84e6d1c54a5134a7af25d12db21b0d0f6406c6a332f73d7878b3dc8a217dd234a2897ca0846384d4bc330b5b3134e3480284613f12fe6294ac6512cd750b2ac013e8c55a3038c650df5ff9fcc0f0241c7c7fd1a669c7e8429ad7ded681b2828b8a7068ad53058381363db7c53d41ce2d47ab995c69bbfef3ffb3d68d0ee2511fe2b9595495592c31ca6635e952c8549ed448f43c18ee04ce52fae9c916655e9db6a12488b0848a79cef88e10c863c10933ca6bb674e03e700eb943de5253a847fe1643359d8a56a5dc379fbed37e533fa0c6e628d4dd0e5221347f57443d656db769d380f9f608ad98e7ae4dcfdf718a200e3b 0x9b9fbf12591dc5b7436101)
(.win [0x28bfaa15646539,0xa19c3ebad8ac9,0x39fc278400cfb,0x93c6eb10023fb,0xda05b9de99f0b,0xab679dc387c0d,0x7ffc09c299e0b,0xaff196a68457d0e,0x7b716c9a69465fe] 0x9727d6ff907237c11e8a776a7941e6a3d8a1010edc7f175bd6078ea30e65053348dee3d3ae61c0ca6453d8fb89d43f8967bd84c79979a6cb318d415b35a35c0046a254acd33e6af932a073957ba41176ba01af06312b193075ab8bc61b9207c59c8002dbc671008972dc6a30108a35e6bec5aae16ede660feedf60ced04d58822739184f07bbf565c9ae7c7f79a9938c24f851f92ea499b95474ed0c8e8a4881de41a2b1202cb1247191e054de4326dfefc1a121b2b18ebf0fffebae2d732f53bc1890f05144cf87bc1a3f3c3d19679825c79d1a5080dda5ee8862efef147fa6ab08fb4d018610a350c809f9ae6c0c1d0cb6 0))
(.cut 390266279771
(.win [0x3f189ef2946539,0x9e22ea7858ac9,6314939919633659,0xc499c6b8023fb,8785989659884556,0x7e1529cf8a43dd9b0b,0xbe3a2d08803fc,0x4d38616ebc819b4e] 0x3d98995efa9fb7edc00317c977b84fc79578eea165273341797d440472fc14b227426bd7ea07a98845d14a1d772e2bc39eced518fb7aef6ac3ae65c2b546275e847c01570d7df00fabf24530fdbaee6638097b3786ee8bf327ac85bd8748383b0ea82da58cd7baa8830ae03b34ef938bf4000d3435959882a3416c22d8b6d7edc1268b535bd01672a443f0ebc65df3d36adbf4240fe7b0f8e0b1fd05f8fb6ae9acccb79fd82c9ea9f008e8e74d8a1c4ae6e60653cf08ba96fdd5e72058e336843a31be3118d5f17390436fbd62c8c8cc186425ac22308c112a0c26309f4cf76f8b8b0397889b80bd6ea4dacf33040fb3ba0948d64ec23e7acbe56bf507ed0b50f642eb7ea0af79ed4813b02c42f81be3e29d7bbe637625c634f787f73e29d7b20a1d0d40 0)
(.win [345994199065913,89189787208393,0x694525280cfb,23286880150523,51430268968715,80168667296431374,72490251811852,0x2963d6bac43d59b0b,92458765517820,0x747dfdcc6534] 0xe24635e403eb5cd7b1e98514b5237803967a29f4828b1bdee8766cbfb364c159c4a3fc89731edae39233e5bd41fc5b22388209855ca7180d3e4851256d80c26a44a760683d7d17120b2fca35f6986b2a8482bcb3d98238358a917718adbffa85bd243faa7e4a1f74a1ddf383021897c2d257422d2c9d46a8a63a8dcf71f5faaec1557907bcfb3e0c83e3c98a08c0cbbbe760b8029e22e08f0fbd8e00c916610da558a211316d28b639feac91c7fb6166046086a2bf826ae2ce108e60b9e1a0c9628710fbac2854ae783cc07ba4faf0ea08682f9070769e88c190b37 0))))) (by decide +kernel)
def s806 := a s805 235878079341
def s813 := b s805 235878079341
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c806 : Covers s806 := Rapid.close s806 (.cut 238025561965
(.win [0x3c07dd18c7c6539,0x1a08fdf590db30b,82898393713609979,0x146633d448b0823fe,76617124078001795,0x43ed680227c6533] 0x429e7db5176840d0aa81c884948d4d541ca939075b7a4376508f1f309e1c2b6dc39efc58d081dcaf227125a212daae0b4f76bfff3aa70d4238ba9338475cfd7a66f002b68179a9a022c64c3be5b924ff701591a92b9abd5a0e9a751fcf6e6a82f1f4ac908829bf0668e6409faded268211261aa35185f2576e7b73e7cefbb0735604122e5a641e76acc1d911bfad1a11560547d8c79aa17fcb08197be08e3c6e378e0bc94026e14b53ea4786720415fe08c23c5878c4e7c884609a4975cbf8497a12e7e05439117d8c1566a236e7c3c43bfe78d0b949a9f7fc74855c35ad08685bf1e34db19bbd826354d445e8ce254bc19e6cc4564ea83e7ff05800375d763b039ee84cf810162562628338d25eb87232ba33e20827f66f8628bb127668277f1291890375d762216244bef78107dbf9ee09a3447d7801b1bc35e00363b9938801662dbe1055ab80f800823c1bce0418fff9b822d4fa91e99147a3c18e58c47fde00c220f47 0)
(.cut 235610233709
(.win [8487874561176334,22388273603897,462312822557950,0x8ac7838504cfe,5606317601547,3116638145787,6312468243031038,3302612033908,0xb1b28114007fe,5490201959940] 0x10c9ae246ebe2ad15d87947465c5e884e17071de1afd141d938904343df70fcff1196d02f10bc69a9a4caca5ac5c20d2ade9c967d8b42513130dde4244d4d5687b65076e709c149b0d40f41a3660edf3a52d3dc6a0eff24fcdb06be1717353a551795d810bc9bb647c871b39ce47046a800e106c778ca411869257a6f8b14c6c0ed087e558dfe4fb78e204f62d25d70229591631754cea90f2a42fd4ee2c767639d348406762a3434a9e340e68780ce0601c44901f24189d9c01e931a04d8121c587030203c906d7f40ca393c1c4936815f9921070f1204477ac7c036251338d084528181744e826e7214725a414c14084a 0x64dc8c1f083e107c1f1880b7c5478c631642909b8b99a5283df26b64e7ce0cae318be107c60f83e1119f27c211842318420f85db3c60f8bdf193a1084420206)
(.cut 373053307757
(.win [0x2ddab6d2cf7046539,0xe1b1bc77cacd8ac9,0x62cd5a8bc95b30b,0x148a2091bc1c86174,0xcf5e23a774ec07fa,0x15746a18d9f75de0a,0x18a15b92a8500f30d,0x10fa61bd632280cfd] 0x9d91560595101f9e322ee148c02b438d1dc23e54ca77c8b21a0683af31b712f893a44703c8e5fe773cfb49e70d9f2a430bad37250b69b505cdd331372da71e9143f6690af8316022161b62eda6c121da848e32473884b5d5b9a49b965e298325d2405bbf201f283d79d788f9f7ba6ef903606f11eac6acdf608fe4f2f254c4d5a9848382736ed17e0a28350279b7b049cd0edb0e540ba494674caf40b3c0daf46e30db0447cef39610ba21cd3baa83ba99fb821a54c313838cbb64051ba302c47e65b768608a288dd9407a8dea7ac24e90d311c605b2a11716e6de19083011eb80a7f86e7ff5ebd35de8ac08dfbbdb44d9258ce9168389228bf64628f2aa120ed539da197185ddf0b42b8c2eef291b17c9641cbd115654244781747349799c32f364862b610503d2f5f0b0e3c0506eabd9108a863e9f1d1ae92b3b1bee02d91a410db7a3d1ec72d98018b1e64ef0c2855bfa6e6a6343c36147a3f223deda23867c1117d1db48cd0ae42865716d4c2912be 0)
(.win [0x98ec6c26bc6539,6827233826409161,0x6a533d3935b30b,0x2bfadfdcf00cfb,0x4702d9b8b8823fe,0x237465fd0b8823fe,9557680034177396,0x24581fe96c07fa,5750629197012490] 0xa3557c91a13bb4ac1467b6ece21c9271e32d673d1cf0699186788894c9ecd2b36450e05da2ee8b0cfc3a9a6de8bdeb35b4b6fc5b02bfd23598c6759cccb00378121594d302a3541fae0e34b9aefa4cf15d277ed556e29a935315fac1e942aff947e03a920062afe6fb6fa0ebcce5fb329a1707afe5b207363a69340fbbdce9dff8173a31800888742a53995b715374a4777b2809d45432978b49a11b5cec14998c8a42b8bf6ea61e82c1c0a6311d99ad19308daf6e1318dbf60c05514ece17a836984028bf534c4ef7bdafcd2633d1c01754bd386084f02f0827e6186e5c0a2fd4c60a2d314b995146b04d025395a2ea2c65de51c60145fa99a6f907076c9c2e51d23478a779821252d1d060849265a1abfc1dd808135b949200d0af68c19e13b5f0a15dea32a040f08e7c92be981e880e31bc990eb72a7bac0c1f0dc3 0)))) (by decide +kernel)
def s814 := a s813 390266271579
def s825 := b s813 390266271579
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c814 : Covers s814 := Rapid.close s814 (.cut 390266271451
(.win [0x5f3ad81df30e,28788697985806,161816274233,0x622b91904cfe,48564039339262,207946363659,0x9829a4cc23fe,157035650054,23177749944,251356276216,96712287734] 0x2f7637f3960d83a468b49c81166a40cae8af8f1e5359a7497da0cf23a0873593b7eea53cdfcf960c8734ff41ac6b7441f7edc9e822bba6b38c4b5a3b8925a3801825db329f5cbb7b0b53df706bf57b9938d5944ec629f5fdf5bf96e21f707caf00d557137c43ba0ecc0acd1121d0414520421c84975b1922b512cb2c3cc0f05ae 0x2cb58ec72b8e510b6d6e58e395bedb24ad572c5716491c8e49416104)
(.cut 392682649307
(.cut 237761910635
(.cut 237757119339
(.win [0x1065b80e16f06539,0x4476f2eacd1b30b,0x7d0e432a2300cfb,0x4f57446134c21f6,0xa70d3204799348,0x4b30d6979599a03,0x45335ffb46865b3,0x16e713b81e1dc0a] 0x64fce81d89912cfd067fbd942785ab69d6c93c0d7ce2bfdac8ba6dc34159e2a20e4efd9f67cebf3259a8a8aa610bed91107d1a3f507140441e6e79e697a0e050c7bf67e8670569e41285c0b657b73c5a071c633c6ec2a43488400dc8008d46aac14ebf6fb3b39790a7e7b094cefc959cd32ac4d3d248595bb32801126d0b96a8bb198c8993b1b3ebfdb4c49360f46ccee12310822e21ae9a183e0c7ada29ebd20d8cf3b82b0e771645473c1af95ef8b092887bdfa0ef773551c66880515b5e678d8fbb03656158f2ba08362f2734c03dd10ace43a4cd2f2cee4e624c1b14b257040d674583b917f13c5a3a26a7c9bd3d7baf438a20507e7b04c1e26d86ee95b0c65176e3bad41b0046685e15c095b3fccaf0a526707f6191b38f23c0194bd21d901fa1bdc6ee4c220fba 0)
(.win [0xdb5ca0e9f30e,18303167784249,712221294611710,7323193815819,4158029040891,0x52821273c23fe,534721602038,0xf66a51dc06,889436792248,4662506134019,7676197103027,6791134760795150,926094984186,1361000913930] 0x188b1362e79f6a7d6b25b269d67102dedb2f03a1baf16d2bc74ca854808aba5a30aa0d7a057c5fa49310d08a609aec2d96dc121e468a120cea0c95550547a83b009498ab66967f70f4e9d4bb683b512df520ba8d81975caaa2e6bf80b23bde2000ac0fe8feadfe81c338290ee08305c8a80c8c081e43db670b274301e1400c735c899f361359c19830260d086a0439c442c28c9c942c7ae887c543ddbea8008804826cec7c54054344e3b40447c4e5c693040278e000572819760392308403ea246c1b2a106374b03c3850c14083d 0xfa3622261e65e25e1cd56661a225e22224a15a1a5de9da1ea61a9c5de622222225e2235d9e5e299aa2a1d16b269de21de61a641ed1e6a1f11adde1c20187))
(.win [0x848616b3df84a5f30e,0xd0ae546346ac6539,0x256bcde93a6f084cfe,0x499ca355ee69b30b,0xa5ca73429040cfb,0x5126ded2be9eec23fe,0x1eadbca4c2ec11de0e,0x11735a5c7d2021f6,0x10cd71c2a495dc06,0x7e1cb4930da10d9a4e,0x9d2994bb930c65b3,0x4ea0ff101faa05fc0e,0x3c69b40ad75403fa,0x2d34d086bce5dc0a] 0x3de0f1c193987325ae4e1df62a39f4a483076f487f96d6518af580e4170182acf24e6aef431268bff244b69a2c0a310c517a3ff4d63cbcd13db9900a50113a850b578903286f3f9f0088312ba717a6833a286d6deb5c8133821ee537fe31f26b9e017562a8e1893de77fb5d5510287a108c7e92fdf30b7557bac0e6bdf4a2eeb1a803e07d4292b7a35c9079ba5279e17d2ad31aeb65f611c356300c62e981cef47ccba1734b81f18661942ce768e54eb3cc49347bd622407a02342f3260c024c88baf80a4e726a1f71a8375943215435df456ecd6ca937760f0c3ae314e1774893ea3aaccbbd782d5dac4c40c8e65bf95c80e6c2fa00664ba886c809a0731efe902b3b31c4571a0428e104bc67533cfe0fc01a21242b46880b9a974272445954bafbc02555a7889c113d13e29de20b3febacdf0c57a232f8786323be4bcec10d6a692c5a09c01e1d2ff208ede55c003ed05e1d5ebbf1060254bdb7e5c2e9a3072cf1e4f44f8a779a2ac21b87e410efbe86e7ec8c2912c0 0x215c82c6c0a79f6a84c081))
(.cut 390501686109
(.win [71191733497022,0xd70f84a5f30e,2713138783545,339209343749374,1196924973835,605712289019,244083090872,731463390024,0x69aebee065fe,2271531001267,897541380768766,1268882209798,626551423478] 0x17747189a4234555ecfb897d6ccc025f7f577bbda50b2cf66b947989074243cc63c4cdf8211057d322889949029c421fd7b8800a8001420ba0cebd07b3cb509cba0f59bf31eaad62ee138c7d4723672e74ca71d7c9f8e05e1ad754aa36a0cdfd5c278b3c2ae0fa9782215d3c50475a2b526b1ae047b9a77d6b1af57d9fa7f998fc001c15607b0407b2900d44e3dffff8116e9a2d9c2de18e8c3db0c103c3c39f6704637c48d44a67bae0153b2007aa1034aac0cb104cc12073d 0x603e22262265e25e264e7989887998688a485e262299e5e61d205779a788988a681089e6a1f11adde1c1c185)
(.win [0xd292bb19acc6539,0x4817106cde9b30b,0x6cf354f8b840cfb,0xb538c9fac5dc06,0x2547cb141d9348,0x621be3090999a03,0x659f6621bec65b3,0x24487fa5505fc06,0x63a162346a001f6] 0x10c18814720e670515f17207d7e089d7f4c06c8efee04f5db777ac91eed56557ed9da122a69ccb1b4321b9b6c692acc5010df09f9d48da607b614e906a2fbe91bb165b0718c5b8598d6c7a3e24f64fd075e5bafc4146a7383a63a30df6805f86afd215971c3741c14d50e2926748e7477e13c00e48b1346ff3017b93daa868e3f75cbf2b575a44f3699329f05e21d658bcc837efb28c31d4d6641e72091ad22509f4bb24ee2344f9b9031c1a524c5d970842c0059c494c032071d61b54fed52ce9f4a5d17f963588ccb3b8f3f3d27bd2e641559c0a2d10112d251338eb13e2d30c5198ccc63e006f1378a4ebc5dff04d0781587e58ba440807dab714e61e119ddf2dde418f56b89b0229240a25c0890460b630ac36ce4de18ea669aec909c7b244f064e8fadaec8c220fba 0)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c825 : Covers s825 := Rapid.close s825 (.cut 235882797917
(.cut 235609709421
(.win [0x5c9026b0e37e,0x9ee90e861f30e,9822487733561,0x57992b9804cfe,1807865983755,1464132963579,68417328276478,741328913441790,482050713068542,3201244978182,3100515788084,566225444013054,0xc8872a89403fe] 0xf572172b174811940f16f972fbaab4fd4bd674dfe2094429e25a4818a4fda42bc70c9de0fb5541e1d083a883a4d31482749a852cea0292d0a7fa19a371a8009070d81db08c9908a55127e66b198d001e4750aac69d0d990407fe0847a389701a88c78e58c93c035469c03c60033dbd104630b347e1c2ce1c289d26324606489adcdce27297d9bf7041dff1c225e395da7d144e840034183e614a94060402c5004506a04cd98558ac0070c208aaef216a89147c3a90536f0d54d51410c800c1207be 0x2b4cc8e476b925046dfeaf3751ac7893b56895b6b1120db79c72c91459d8ec76a8e5dcd96c92b55cb01e106)
(.cut 390266803931
(.win [600352754103054,3850845054265,0xf1c129b30b,908488609019,0x9fde9eec23fe,517865879643134,0x3b2009eec23fe,544055090182,499594926660,831077246260,658009086986] 0x2d00422f4ac5204ad3abb6b621b067e8c82f4b96ce852d58c760698cb6a4407edb41261e5029e971c9131abacfa101e25aaad26a3e4023ab0bc4b4d9a8c47b9d206a6c26fd127258d1bb2bb42f2dba6f20a76d3605a0c22c6991c2ce90a2d0632ab591e4776a22077f316850564303a30492ecc101ebf16540d593ca1454187c2502d0e06172005ec8217688f87e8e8ef70c50b602584025510832ac8901300857240f9b9a41c2035c605169808c1006bc 0x26f5da5ac2b54b5ca9625da9daed659e7a5110f10f32f1112d2c99888976978980873c4b44444cc443c59e61e221e65e201a186)
(.win [0x169bc7626f84a5f30e,0x8e599985d8406539,0x3157adaf02a9b30b,0x117e8bb9d2040cfb,0x247c27cc8d75dc06,0x4085a3d19cd9a44,0x4cfda187b0b06534,0x2bc5d360b4d403fa,0xa4d9a4cbee5dc0a] 0xdac6ec3ae0a15be0ccc727158e1dfaa6a3e325c75638b1b82e51d3c8e30e7d80ad96aafe44bfc30a14ff06d4884c05b33e7cfe564d0815e16e0ac63d86bf1845eb638d5d42fafd38c8a2f2e7325bf1e8ddfaced204c3b37438d14b387a7a0ecff0b49010e1f7c6d1d8438021795a678a7f7b558db499f107216578fd5381f51648ef586760dcb18c0efd4bb2539213e49742738a93c295d0087f63ff9bfa282139575e7373f95bd7d8d4b9a6e1092fe1c3f06c8cc8450c8b66ea8562296cdd50a5a2b537825a23ab03a2fdb46d16a423f635e635361a21fa0e656e243af32ac1781814cd2da34b66c932736a4c21b559c3fd8a64b14f21f18e444dcfcbe4882d7a4ffa207cb606e3184a78aac064d8bcd7b041940efec71470c9fc3e08de108ebf66efce0e86fb27bec11c101e95e7d512a1270e008ebf66ef8a5992278e31c23d40fd261166489e38db08ebf66ef842f19e5b1104364088af5c08e04e44d1532331d52a34cf8f077031ba62af4c556f0024c43baeec79ccb606fb823892a16d72414106cdf630f1f3f9d3d50d94a162950ab3244f1c610c2611c9 0x2465b5575aaa9f6a84c081)))
(.cut 392677938907
(.cut 238063310557
(.cut 252790029165
(.win [0x2d927a3c43046539,0xf756ba9a5ddb30b,0xd1502b0f7080cfb,0x2277a4ab2f8c0c23fe,0x10f421403181dc06,0x173cad99b4d46534] 0x68857fc2b6d6136d13252d1bde668e3495393253d472f753d00ce3689aa282025610c3b85fc10fcedad5774241cab1101c8359653fa457c188a4f6014ac9047d27070612a1d8542c3cf3e41cf38091b719b57e764953eba6deb8e3aac41aabc86737acf9b030d96d12b0696bbb55b07ac7a031035e5712acba78a1e797d338416e87d21fc7196bf3a463338b3937340387cd5e7886089e067b859233ee78fb1b114705834822781c785648cfb6d1c75740a4f0ec15fc62ba43e971f5fc632f4032cdc1951cb6bcfd68bb3236f8e5ba9a55b46388a7a940b0cb066c3f1961a099831d8f0b4d2b67d31485242cb28ac38d1416a43a3ece8fc8443dd9e4f0a746086f38025c7aaa8d208ab0f3d9c88b8ae3d7dca85c51b8064857eb66d700a18342338623fb87c0b85049e214fcc116c3844ed0edcfc76fe7434086ce720e3d6c8d58c17d6bf3c1990b8a3700c6347af5ffe1053f7efff000fb6a88b8c3afb13ddc8353aa594ef0c2410c3 0x99206018092495bb24807e2aae8122555924b448102)
(.win [0x40d9c44fc7ca0c9f30e,0x5510f3ddeef4c6539,0x7eacceab8b85b30b,0x17c58621893f00cfb,0x63ca84ad73f8c0c23fe,0xc795095beb5215de0e,0x1ad9494dfdde9dc06,0x10f59d52a4cc19a44,0xc50a88fc7f1c6534] 0xab5c85326dcf4a8e5c6517bf64155e0051aa72f2b797af6f0288b1f90ec6f245ffb9c4a8c1f50092c93410558fe3323abf25ba8c60ec21f6c136ab1461947c27904cbfd19276cb265be6b8587493f40346eaa0444bd47646998faf490a5fc32e8df310a6977cc39e2dcebf84ae30fb847d569b2344352f40d158ce05c28a4656243acc07758216f35881d838bd9ba15b9a992ba28610fed132a603ec3ac6ffe85fc2b1042a6079459b002b967ed1f08fcdde1dd162f84dddebed48b45272cfecc7a28d6ee0995307abfab7689eb465c6faa2a8a17b43710a0aee96d11ffeb6e638cda6c6f8b03961866d1484a0412085c701259d318b272ce1622e325a05bffe671e0dd4d8685cf46d92e1f9bc2126ea85d383887b0e14f63c54dba50f51e6ff3dd0aa62d6dca605cb527095718177720e15f99163fa6412bda936633f6b5e3cdc4e759371814c2dfa24b8d0f51e6ff3f208b8ab48346e4c2912b9 0x39f09373384924add92422aa765a8122555924b44e102))
(.cut 390534715099
(.win [0x10f0c0c9553ac6539,0x406fd263f475b30b,0x7380c8f751680cfb,0x31a468e2239c21f6,0x53c8a7372e89dc06,0x2a7ccafb7d599a44] 0xc92ef94b16a337690677186689384069c7bf765042217a75ab1821c6c94c565c531364bbe76f6032d400e7b2b07147aae800f1927901c0ee45ec48f06a7b56e9ab5f12a0062eecc9bbc08dfcbab34196cfa0d6e76142479c577331766ead530b2483926717eb1f114559f4d82156b13a0f80a742cae3d037b73c8a00db0b43d66ffe57106c25efc9aa88991c8c2b47e20a4f85f6fc0329d6f81077362511e602c835da97781615a7659e7a2917b8211058569d943f34e37f4b329e6e6c497c1d02c2b4e8d69eeea4e4e9c769d2beecc7338670d47870f290d3c5f4a18cf9700ce3461cf18f10c188d209cab9ad0e2c02ed1b327d0fa1107811d3f868edb02ea1b218a413c5ba2d7241c96a796ee0daeaea8cad407b18491ad9b43b08251fac2a3640f3be1da09d2211f03cd2ee1c3807acf741170c12caeee9161409538a04cc053d60a0a7a967671f20f2022fa3ca8f625fedd0cabd5149063a799a134f96d4274622f84c9562141b3592dc307f10d495800fe21a92b041fc435256a09c60cef94205d37ada2b83641548b4b002a9383d47e04c2711c8 0)
(.win [0x231b854e04746539,0xedd428769e80cfb,0x6d9a7b0294c21f6,0x6d9a7b027b9dc06,0x30dda492bb19a44,0x97f465660e1bb0b] 0x33023f948c1d067bbefdee7bb949c4c24ae9ea0f049bf789070d0c3adef212d1f05fdcef1243c8b91334c8720a325df6eff2484aa1110220e1bdf7fc1cc3cdcf3f726095b312d0e059f83776a889d652a86b3a6cb1e4b08ea7d099d4cd56d654011b80935a6ce35d18a17dd4ecb678cc900841b788c6eb4084ba4d51e82cd1b00fc2e94c9c6345d71975631b6770134a70b225e5f200215faed315a687c18ca771f8bcb48ce5785d0d61a3c929e3c7e1c4fe35035e945406fddb63477e4c39b60c96c66cdeb008738bcfe82fc57e81edcf6a80842902b126fe164d7299a777202568dc99f5d102a710619615daa6610145f8baf682d7f6a04604340d9d5a6045ac9678611a841816e3062a99ce640bd73046ea0bbfa4912404d1f386262558ed803679615daa6699b2a2515638497cc80560c21c1dc7e60c736b323ee84b7c11466e0c24103d 0)))
(.cut 390232718173
(.cut 255205948141
(.win [2087732405561,1194846958347,300197874939,675420717720574,0xedd7b9dc06,2858368132404,710529780982,507233203489,55950281409] 0x25b42e2910360a3bda4296a2859377cbeaed741a292d2a540274ff227183232fd0020263430eb6d1bf57a31d30bbcc732a93be249686f3c14b62c6f5b0f5fd4c7323dd70437d899a3515fb91dd7843a031ab572d301ef958984305397257934e8e99ab44a6523fe1a0e0bc5dd244dd3a2bbc107560411b412d400003fc00b550cad25b10d1003cf1c2c743c3eef9d0a1601176022baa18aad1869b2594b20e1274181aa9a0964084310c6cfa808f380336608c11073d 0xd2b65b26ae250446dd95ab5d55d369d722535cd64563b56a9c91d93ae8b46dbb0901229299a3ceac922555924b613363b1daa396f536c92b55cb01a109)
(.win [4947354871097,2193055658763,765210397947,0x4b097a3f423fe,2090646232070,5116610766132,1291454516470,121370153800] 0x84dc9c1ee4941da88d90fe465d5b3749c4d6707a67b4ed4fcf7724b19900b02c9c062d520da8cdf0b5e54f04138bb318bc3b830572fc0642f93e8a9752dbe40352e9687d6c0d6a66934922a1f4410e00a3ec9cc92ccfd96fe7991f0b8409a2e7401106914f7e3d8d02d0263af6fbb7ae19238e8cb6f59870012769424d34100a3f0ca4b210b8c8c272117101178031002300e059fb2a4e2641820b428681247e04396a327690c27b4809c8903542609a23ecb1642482268bbbc817cb18a1207be 0x4b3165b26ae250cce6ecad5aeaad2f275c894d7381dec76ad5392134dae8b46dbb00a291494cd1e7b64489556492dee523ae4924ae4e016c92b55cb01c109))
(.cut 237757119339
(.win [0x183b233fd946cbe,0xe02471146539,0x9a78a911b30b,0x74073ad80cf6] 0x78326f9dbf4cd2974ec070547c6eb855ee3f6d39c005d256046bd08365a912ab08485a22010e3bc971f8d63bfd6a71e4eb5f736b6f42a240a5cccb4fd716f7ad99d52cc0c1a7722c0872cdf0fd7f5afdef78acb005791465e8223d6aeef72171be81ab51e5e9752d37b82fb38669c2fef0901b408a78b02bc4fe74efff88b30ebd8c69843cba0da554314f7248a8993d545895aac1ce5aeb19cfd21856dafb4ae46988a8e2fc4531cd8b951ebe3a04f7ef64f8f62faa4dfe5c2af5adbe26c117536f1108bd4d29db3cd176bd340ad72ee36c213fe7f82fbfc11ceba33daec309913996ce84140fc684e36915470b91ad9440a0e61b953f912b8e71373439ec8180a45 0)
(.win [0xb3a3f7d946cbe,918997305683134,29456731497785,0xb4e6fedb30b,8536783326459,0xefc0fc21f6,9263566674950,5958129523268,0xc9059946534,9469402025206,0xc17aea0c47d2e] 0xb6f284d90756a7ace73cc89dbf44720b4296e676db7a31dd2538c073584be45a918c366cf28e2acdcb13e007afd936887d277d29db040b4e74493c60ac0c11780ddbd83d0db8f73f43f9491a0370fc1244480a1eeee1b45d84e392cea7a87cccd59c312d510b4ee89d2c40ca7ef9c93288b521c32a3a0c2fb0809fea31965fc0c868882c89ce802500775beae70240fedc7f5ee12ee8e8ed63c35c126985892b89c426b533bb011dd400609c28359010e26d294ed609b974105f3ca8f252c344223804b814482308815181e787d3cf0b648083193c0cc140842 0x6b55d6496d695881cb6c963953935c8ec76ad53920e7d6ba2d1b6ec3512912aac925b7b2163b1daa39420106))))) (by decide +kernel)
theorem c813 : Covers s813 := fork s813 390266271579 (by decide +kernel) c814 c825
theorem c805 : Covers s805 := fork s805 235878079341 (by decide +kernel) c806 c813
theorem c785 : Covers s785 := fork s785 392414213851 (by decide +kernel) c786 c805
theorem c769 : Covers s769 := fork s769 390530520795 (by decide +kernel) c770 c785
def s847 := a s846 390233176939
def s884 := b s846 390233176939
def s848 := a s847 390262078189
def s873 := b s847 390262078189
def s849 := a s848 390266279643
def s858 := b s848 390266279643
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c849 : Covers s849 := Rapid.close s849 (.cut 255239050971
(.win [6038865595364670,0x63a0e14786cbe,0x4cf7919546cbe,0x3a0e514786cbe,1782348277049,3271915047625,0xeb7614658cee,0x4d9ce86dd8cee,425239274744,2846764929864,0x676c1bf40f30e,1778995760380,898726916892] 0x1d3ff8d1fe0a8de5abf2aa8aacd67c78a55c6a9ffa6ab7f82b9384f9a7cf2564831cf85a4fce6d5d2f5c7d9215a7a478d3160aed2c6ca8d0f1d276c142e6863bfb9377fd17aa913ebe1c72bf2def7f39b2b268f181fa8c45a98f5c86155d55f87ce22b1fb60d7ced0ef0ab25406f53269fc3e33c17c111f8957a4ecb32ab59233720032726c6cfb6587fb7d28fe5a6482a0cf2303527094fea442cd011e0885c4e4140aa872b291602b266b07c1b0c24116d5313621a948b09446df2c1c8935c6638c0b4790a5740081407c1 0x12b16e472b96c907a425d6d8a29205f23b1b91d91d37b7724b5cb2555d8b2492b7649020105)
(.cut 238025627501
(.cut 373053307755
(.win [0xd4002748753e,299074264266046,344212179545278,0x51c5c1ad06cbe,310606609357518,1453882369337,1280407603913,0x782e4b318cee,0x6be859218cee,0xeb13d19348,351211621629,566455293731710,0x6282f59210cee,317427086109] 0xd3dcc9fbb9b59e3875cb31b58a0e51106555d61ec8cf497a019ba353644ac8b4fa5880cac93e8830a74d35bb1d09b7a26e68e5b19be5f5d7cf78cf64cd840398c3e95715b1bb8b6d8dac0142f7a11c61acb10008e7adb19b3d866c8cd653af9f0adddc630de984740c20fe34b0a486ba7357b2f17ed9b05b1cdee00d1c9237bb21a6b55c2f4302383ac363ae13038e82aac26fea401e88b058032d108110736 0x2652a5932765a84568ecb356a4580f391cae5b2463a65d6d8a29211d72492b764901c105)
(.win [0x4b1302748753e,0x65f7724b06cbe,0xb673c1ad06cbe,866203578768078,5863513023801,2701610289865,0xc6eae4b458cee,3442940154696,1501820357885,0x500d02690637e,618634968327038,2066976371484,684847074529] 0x188a0cc544dc54e965cab3a5f6b6be95ba3c45ad7070ae15dfac8bdf207dbc7e23108d68a67b2263f86d764d01d2b76eaf16704423bf92b05d20245cc6413c46b020002abf76a85a46d067594bc10a614c18e2fd550071d2a6920d6755bafcb5f0aa70469f04f9a9089fdeeb5290e9b369761dd36ebb4130014342c430e7b9fb77f8ec616d1a6a1da23059809f1916c5b039d3e544e7a43e835248384268bf0d805c7a17b5c53467f63329261a199a970fd895ff894a40dad22e28ba8429a7a4d170081207bf 0x2c4d91b924b24903b04a5932765a809211d966ad4884688ec6eb7a58d003ae472b96c9075bee496b964a895bf2492b7649022107))
(.cut 390232718059
(.win [38112051361086,527714491591870,29440870292174,991897085241,722752342729,0x7fd64b458cee,0x93b859358cee,477205674953966,298419065672,32780686265598,181475537677,164958309629,0x8a8f06059c8e,0x85f117059c8e,88365867572366,216747762556,0x38c65eec3fd9344,0x2d14b243d86374,61939672248] 0x128af3cc2b8d84073afb332474e81810d71159414b0419c82848c56b6e5375a8788e759b18a41b910e9385e12afef4ffa9a7cc2b0e9c83510f305ad77b4cc891cc53ffe2a2028490f63644ce99159a015bd70a4a618d1a18779a22c2e0e0c2412644a090b00243fcad4fc01138a3317b892bb0295b88c32cb82977d4895ba08c1006ad 0x1daed72b76491076ec723724b8c89218d5b6c976c76591d8e475ff72dd6b8e372be2ec6eb7a58c9b92eb6c514901432492b764901a108)
(.win [292027325248830,632099376753854,900003554617,864998492873,0xee1059358cee,968108905288,138675811085,512391384317,401495038467214,391723115388,0x4ad6c1fc3fd9344,0xf9bb4443d86374,0x38ffda3a00b9c04,0xb5439abd8cee,697733732469998] 0x128e8bb9628e854bc126d2bee74a78cd6086035043e5201bbd53945834c645d1d882629e7d444974a2b3238f8c44fe28050fa3884b67b14959d359b04e31273acfe0301d54a152b60879a4d9955baa03c2baa0f0af02566e5cdc5734a0076e3b744c9df013f24d300f1b89e0f9e11d8b3013b4e0e57f61279e6bef9ede30243d66a20572b1c85503cc02f9e5811e44010cf20a1106b3 0xb7cbb1c8dc92e16f6431ab6d92ab536591d8e4750e596eb5c71b9596bb1bade9630485c8e572d92328b2eb6c514901c107)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c858 : Covers s858 := Rapid.close s858 (.cut 255239050971
(.cut 238026078957
(.win [0xc5f2d4cb8753e,813830573681854,7705726655182,1420511700281,1675603053257,0xb32897918cee,0x6d0269118cee,573356189741838,2731297541372,176388338460,0x3e40cc63be00b83fe,0x57528384064be,930279955268,329774556468,1367411811380] 0x48a25ebb13bc2e6b673a38bd69df2743cecf6fab472dc13c69ab0220d272826f0714e9b76d7bc407eda072eba2447a3d60828b9604e5ebe1215a1f94e4da5cc7b433b87bc06ba131484620012d207c7c9b00bb98883e61e332439965f0f3fa600f5d967072082bd3074363826c80727271b5065024a46289aa0027387052293354d4119ca82130d805f4e00126ee07148e34c000c120732 0x27ee596d9639134afae492b96c8cd03cad98e5bafab8b2492b764901e104)
(.win [0x3ccb2d4cb8753e,0x23a6ac8ef8753e,0x3048acb2646cbe,0xaae4d186539,0xb7261b98ac9,0xc5286a918cee,832263370673390,799276423210238,0x2f0af6e404f30e,17882734202108,2092212187932,0x240f0cc63be00b83fe,0x64a76e4019b4e,3069651739832,6456546267976,4168718771379] 0x1e135e82d936984c326df198390eadfc35989a70ea42db8fd0c1454b124799f38e3f64b90b3019bcefd9c21b9c727bd0fe000103d775bec4f2a2ec0e6718ea536e8f9bb6b866c7066dbbad3f44aadc1fea4de30bc170cacd114a24646acb5e39d9371f6b897ca8f172119b9d04c8b3a6830514d46cb1e460c24a2b179a650ab1750eef41925795b4d362e95a04ec933b8a00e462f4a61b801060f851866cdd38798572d40d0157e0913929880c143023d1b445c4c7843ed140d4f1579c20bf9342b76b541bd9f243643d1421c480ca15083d 0x10cbe4964924b1d2d5765b658e44cb61b91d6f651cb2c553924ae5b233115656cc72dd7959292492b7649024106))
(.cut 237761837805
(.cut 390233242459
(.win [281925562168638,0x413782748753e,455339778274622,530889286118590,663588014793,26071714335982,0x61241abd8cee,1311739219197,72923065896126,744902395448510,0x65bbb9704cbe,399250404171,188850113787,0x79b64b318ece,17628041154254,253034334919] 0x2b9bca47decaa001e2fce29f07455c4819cec3e48e67b88803a83a9859de05ccb5fd5c36b1715f980da071d088d85e54191b3464f684f2736026c5ee1cd6a47f2e3c44d302fbfab2409f45894bcb8cf900eda4b59f1a12d9e8b3c7c32309c6ccf7e045cfbc51f5e644e48fa19606d5639ae9e9367c39b473e9e203629e0591ede66a5c26028786104a43d4a7cf82a778115949092588b84bb0ea6c141af3852ef0a41f47978ef23406e17410ff4aeb64561e1d2925c6055b8083e990cd4628a1206c3 0x17332d9258dc716e9659258dc8f05563b1dae49381325d6c924481cf1576a765aeb36e492b96c8c1a106)
(.win [88308424144190,627065871955262,507318505598142,1393510606137,41198051462398,0x846859290cfe,0xecd4700cfd,303581620882622,66400641895614,751718740811,269414305019,236785864386,391671549641] 0x45f155557c170860f5756330274913bdfbb4684448ee6364f2ec2ab2f0cd55d7e2be1b6b0e2f40b2f4ef59dca28b73bc612a8e86629a8274272832a0ecf3c9dc9538c720faea28d85ff3ea604a359477acb5f1f5cd872710edfad34c6f0d372450ae58c2bb020668516beb8ce44c0f87e09ba12c8b30ba3880990a1125e29ab09d80901cc2837e92106fe105b978101a050a95e485ae08a120735 0x1382b2c92c6e469b158ec76b92447ca4bad9248940c0e492b96c8c1c104))
(.cut 390232718187
(.cut 373053307755
(.win [593477500433726,0x3c013e4846cbe,2876036739854,2232105854265,389506239177,0xf1622d618cee,1236011322621,316172422330,0xf9576d934a,454858738370,545409781009646,0xfc3f9dd10cee,183736791837] 0x1b37facd69dd5f04fe50bb9d52afd6f4d87ebe38cb74ed51d1551b85502c11552e9ce0ae7bfee5978ca4bc9089b703135018413001810104d732a23ab9f17e58bb1fd00b984509b7182c7410f099818c902f840031b4f1af8901b86109b4782b5017267b883b3c41070438dfe85d12e840050e86d7c0a3ec6f01a72c07529034328b73811b8f408e483169e30c5dc23a2b382bd4008db544fe470d40404432120aee00c110738 0x419e1e221e26622455e79a87b77a89778e8e66661e61de1e104279979988887790dbd9a6b169e4da65a01889a998888866ce9de22225e26621c3408977587899a9be182222225de622201c189)
(.win [780738074539326,0x68573e4846cbe,4902042494265,1529832639177,418304807767278,0xca9d2d798cee,39558378253,3507567725821,540305542330,2455033975626,271266903314,966039538370,759064235244,627836482332] 0x1df1334e07a7ed39a4d994d9cd8ae9f45405f59e4930d2723152dea897329bb8a702d0d00f20cc764931248725998413701187c5d7bcb274cb3868d98d7f65dc17fa93e1d988b98e030a9512bcd57e088dd60307522521a29340dd440a497b74f6729e5979f1ce1338fa3a6089e3f2eade7f4205013d31f8b99080d1706b756ff0d32b207c2d18e5b88cefa0a82594c32d630114960653a1a2d85010da1428dbf098ea8810af871552e32c0e8a120739 0x59061e1a6a62259dc6a61e6a1eddea25dd820666661e61de1e02cc59a6b169e4da6595ae226a662222198fe95e22225e26621c1dfe25dd61e266a6e3cde222225de6222020188))
(.cut 237757643629
(.win [4647926615536958,7616393893932222,840635124575422,1541435057465,3701683358409,0x7298c1c598cee,0x923bf9de98cee,0x57a4c1c4d0cfe,5735791725821,6229907575626,5893471076644126,0xcd648484751e,2541643729639,2909826216727,0x202d98fb8db87286534,31614929127,34314763019,2297694522619] 0x30541db52bb9c18881ee88e3deb37f24641709d449df292cefc7e6155b4f1f7d5e5fa91077c3b0ae48efb5cf796cf911fa0f96a22229276fee3cdc3b894c1c73ff0ad8ec616d40aee14ee7650fcbd12c863514e7aebc85fcba4c0157447c062cea8856c7e9c40af11e2862d4f39ef6705c3122020545f53a0c0d71611366007fd2105524c5d47c7382d76986908b96a642144bc3053d1f2da2e2202bd231dae53867fd06493a0103e8a488a0a68545d2456d183069c018c140839 0x3f4ae2665e1de5e621126b2f10ed31112f20986798886669799b8d7a4cccc3cc3bc3c1f28a61e61e65e22203a70cd358b4f26d320dd58697996798997484abc4444bc4cc438b969e25e25e26621c22189)
(.win [0x2bd1e3bedc753e,0x3facb3e4846cbe,6083079857465,0x98e08658ac9,0x527822d798cee,0xf781c1c598cee,9301935444823278,0xd6cac1c4d0cfe,17770822765821,1612474502330,0xe8e83ad934a,9922150400292126,0xa11448484751e,3430311889639,0xbb041487317,0x4986142255b87286534,494299089127,8188172715258] 0x75b228cb04d34ef549b8d132ff13cc2a273f878c544bebddd801baf84b5231a0c592a02b088f213c673ece59868c866e52ced518d64c7f916815db6f0c933045849337220ca01354c00d4c59be4448dd51b785b5463ea5d573a0f30a5f839cc471b4c8d7195ef9a1cd0dc057299d6374f45cb1e2a2b8a66ee36e99f18862c13aaffd62eec837018aebbdc15e9c5957ce44e69dd2bbdc70b13460a7e225b965e2b997ab8dbe4a2867de00ebecb1d4243814418e030c796f4844dc8c8c7b840723449320124275938a15083c 0x1a535e9e1ddde5e66836678b998a8797668192da61e1de69e1de8424b7987898788889c32862665e1de5e621a83c978876988897900dade622199a5e66fb72e99998798778782afe99a6b169e4da653af8889a99888886621841e22225e26621c0a058977587899a9b09a65e25e25e26621c2418d))))) (by decide +kernel)
theorem c848 : Covers s848 := fork s848 390266279643 (by decide +kernel) c849 c858
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c873 : Covers s873 := Rapid.close s873 (.cut 390233176923
(.cut 373053307755
(.win [293023987037502,438890689335,326635457223,0x269e06f43cd9344,0x63d6c644618ac5,0x1ec9f8e600a7435,109975466295,501128535543022,99217641639150,76660114263278,0x23114dd600a7c34,412459984817406] 0xca50f80f1d43892372d7cf73ef6cfd72f1f3facb47814a4dec1d901d01cb1a5fc779d6449fe4c647ced7bfc1b11cf48205508448daa06a4b1a3df9fd1476823e6050d4daee6256419e33696876437794b75f7caa0b5ebfd666e845b1f12fc693f297d15c976239527c6f8a64cde1fb108c4a5b9b86f14760bf990e4e29f979e137c7fecfd7600226c00474833ab453dc812291efbf84502081d670aaa9249bec5893e4527a402c44402d3c1e7a8a26232ca1006c0 0x1e61147a49637353ee492b765ad23f5d923725706b353b5daebaa8dce572b7648c1a105)
(.win [938987068355902,481968779719998,0x84d9d3b4753e,0x5d07d14786cbe,1387417334583,0xee61cd8ac7,0x61a115b43cd9344,0x7866fd544618ac5,0x7c60ab7600a6c34,0xfde1a9ed600b83de,2093890171191,0xf34f53016cbe,0x61e1bf40f31e,1516045929708,1481276945212,30112248604] 0x3875a31f7d181573e3e738982b6c3d4866f681244df15a65ffae697c4bec0b4837905854e1dda0fe3bb81afa2c3b7ef7e824bd30f881216f2dca04e4cc6a96dca2eee561d21696780ecfe61e3070bbeda7ad1ed30f5bdfef27d58042c12e75ee90285eb7b1ed0aecf0ff4832f56306312de89105aedf5269f0ebe18d90b326bbe6b2654722c39c63df6735fd1d15b18f37d3bd5ea18711c897fda50ef9081207b3 0xccbd715965893c2432572b75db0805a6a5b25b2b20eb53b5daeba81e4e923adc9739c2ae476b76b8c1e106))
(.cut 238030272237
(.win [356662928697,61873641065710,0x5ea8f5f8733e,61456354498,96152089362,304122313600062,90459182024] 0xc42aeb8aec234dfe0dc296abb9700b4858a6a52bb8900964d6da132c5d8b115ff1b6e9e338f0ceb3a1fc01e4477d9430d217d75cbb056edfddfb4bd1d255ab25108fc4f3563a363f7ad8413ef47c03d641e600e59032302c2bbdb4b342c24b1162830f6301708b15a202311a53383b0707e21a024420c370a2a0199656941e01485083083624f608510a195a2ca99990f56045f70529c024c0e04bc 0xca472c76396427b759247237670c91bad696b5a0e572b7648c16104)
(.cut 390534649565
(.win [8489520655267134,0x4882cb2f8753e,0x618ad70b8753e,0x3f07897a46cbe,0x9b4a897a46cbe,2300118141641,309188623437038,0x7bca897918cee,0x61bac8e48733e,0x675f48e48733e,658439244994,4481581347602,2458424470580,3261518418756] 0x8a87345c88933b01cdaf0e5388590326885e6df58be2185325c2b128f0e2eb4dd6727ffe019da10c822e68cec7826f5a8920316ca77054b683a0ae1df5dd63d0d00e50e5cd5b1d5e76847e17dc28029dd6b0b4a7d4978607a4aee1116ceb34284e5e7cdeff7768f65b7685d90c83f12959257fcaee261fa04c028585cfbf0516be8cb1eba93b603018855e89282121a6b1f3afee1aafaef42855a30b068196558e0254b2281d4d469d258622f7f69c948a9a5a0ab3855409612e46633b4a020b2083e26ebfd60583c232002081307c3 0x12e564b1c8e47609b0e396c92b8d66f5246eb5a5acf7e6e572b7648c22104)
(.cut 255239050971
(.win [566458555594046,384623570351422,579928189596990,330730111528126,293496261321,0x6be859358cee,387793580818,0x13bcefa9f600b83ee,430772350004,444415972164,54510026067182,419314076924,206447080220] 0x1914dc2e791e47b2dca3e9e4bd5788b1abd3818c2d0f413cc397b313a912b189e63c92f8b0e9309697697a73890ad3881f0d38fe6866d1295ca267baf11e5705f1ef03237ff3ed1a7a8fb0ddf2712cc6bd99539920972e3e5864561d0e43428654497df002ff8a56b1a21f820b87202e3d2e0f78c090d51c7e010ba0040bf0582c4017638556840f1004f780093106825e907243c92f0068241063400c1006b8 0x23f7647ed55b65041aeb1d4dd75818db6e3b65b44ceed52b75c96cb7246eb5a5adc952492b764901a106)
(.win [0x534e02748753e,780276574221630,0x520f90dbc753e,0x50b841ad06cbe,394201500361,0x478841abd8cee,733134385083198,1271482053394,847440276532,1163199615812,63031756000510,595421826301] 0x11704a4c21527284ca98a9f2a8ce95adea304affc97b44d1623bbfddd943d89e7922cdcb1b70d3c82e56092253459a5a2ff1254fefce1c3f930c350523d347d3a4e85c72d3f9ccad4799cd1bde09a6fe5141b354e4c94e698f038d0da1e97396284b9a8ab9707e57101e15aa1e30c0b2597930c0d39a52f1d7280d2b0151d716dd8ae6da6014be16c9511718a7196b661d13f38e4a2e2b84fd0c0bc8f39fb633dd1377d481106b8 0x1043647ed55b644c26bac75375d1afaf492b7649200536db8ed96d2bf6ed52b75c9640fb8e5b24ae37b77246eb5a5ac1e107))))) (by decide +kernel)
theorem c847 : Covers s847 := fork s847 390262078189 (by decide +kernel) c848 c873
def s885 := a s884 238025627357
def s890 := b s884 238025627357
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c885 : Covers s885 := Rapid.close s885 (.cut 253091567453
(.win [0xe9855e58753e,0xabb580d8753e,46542069984446,65513288133822,308972962814670,0x2aa0344086231b,0x95f49338b35e,0xa899a80b35e,0x69632618b35e] 0x178625f64f94a5a03ac8fe406eb7e76c21f89b95a372c37c5312e4c41fb08de572c33521af4f2a293ecce5de985a8fb227dd8d87ba862c5458f701ca9668e617e3e99551609b5a8e5f96ec1bd30719bff0aa2296415f15b27b5dec011d13221ed7ad84ac59543f0251933f6d37add0c525a5f62063e14319944df0441724980b57a8942931c23bcc24b742099eae88ceaced28c9a38c80e053b 0x341eaad7ba809ab9f6a818082)
(.cut 375200790251
(.win [0xd389fdc0f6a8753e,0x4f2a070e40659ace,0xb1004a8919ceb,5985388559703270,9209915818160987] 0x35e12d1a97a3872b755587b89ddc4ebe95c145747e8f4f682f0bf6311d7c34d3d1924d5ddf498a6bc9ba7910c45de05222db8fa7739f7934ef5a68345f42d720a169cf0587cf38f889fa9b3199ceb9857c90ca9bde21eb2d6b8d2b415ce423b39f33a816a1ba07422f6862e28bd09694528796fceab83a5ac70f9027f4dad5f0a055e48c941820ea755e0901460156f547be852756f4be425a5229412ed7d52dc6b057f3dd398c60f7bb8ef0d1ecbc211e731d30d41a1916865f612ac474fc58a2b8ff3b79ef752068deb9264f9d4b38c43ba388b2187241d34a748f036c805688d14f945106b8b704e6abe951c7ddfd5212d5b4c6e6364827264c6c1c60a15965d52bd329b11a95cf98b49de7026660bd1918ed51ca33209dfb51de06031d0f54d3a9a0bea95e87aa23735769c29a216bcbe6f96455e2a382ef550f66e8c331c07bb7c461d0d49 0x364e968aab5ee834081)
(.win [0x1ecd9079b86f8f6a8753e,0x110746f3fa68640659ace,0xe3607912060619ceb,0x18cab72cedb2519ce6,0x19cc262570fcdcb35b,0x40f890ca8eed64b354] 0x679595d01ff6a8bec1303c13431ffaeff7f5b1dc9a3a3ce19a50c7e48fc53875b6a39bbdabffa0861e7a3c20a830c8b79ac0a84d819c68727e756d806c37564542d6274d9ab9447c57bb1794146bfde54c44ea6905afc1a5ec44adeaf69ded3439e5686e7c7a66c58586f99c21329ab931a0ceacf29ee0287269a2735f9765aca85fd152d7bd39e2e78be928d0e2158f63136739298ef9092f346e9d1d0b3aa5ffc47d35abb7204064c920178f1a470ecbf2b5d30e55b9715adc8ca5684d75dd0e199453c45d453211c6388b3d64eeee6c2796b94fb1dd27d0eafea0ba7115d86200d15198ac8d33ae8b390e526bdc9f3a8a67c3216b36108a1fc56f10ee891b1b79d585ede20d5a951ca4e8b6a6b0143297673f5c5c885bbeaded1be80da37641ca07b640010fbd74389ba68d5c09cd19e5e9322db648a5418ca451f1f6a27d5ca8279ed61b3e8f0ef8b2ec5b904ea6cfe32e9789d3a1557e0eb3574cca85e151e966d1a797f63d582fb85d7ce9ae008ad6dddbd9f158207309158c030e8cebd257087cc5130c0938e5828c979914c730e8cebd25708a1e148fc9ac4109b9c4460179a839d5b6fa790410ccdace96008063c2a22dbed12c30d7d9df2216895136dff0a2e15c5 0x194889e4e2e8aab5ee85a081))) (by decide +kernel)
def s891 := a s890 238059116269
def s902 := b s890 238059116269
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c891 : Covers s891 := Rapid.close s891 (.cut 255239050971
(.win [0xb98614786cbe,904853898685630,89858219569934,5167701058873,59115932905,0x20c1f0295c5459344,0x10089a12105386534,0x46122afc0f30e,0x5d951afc0f30e,0x3ccfb3f40f30e] 0x104648683688bf0310f874e309c345108c62c0c174c3860def546cd18e7e2178b2f03c3494f3f1be3b451ff2c1176b31a76a6ee5be22f89fd0d63637f365a18e74123cb01626addb2add1297722d25b6f04dbd3f941540271a69fe189c403b403b7525933898b57e8f1646fcc138d6495874b65937714ed0ad65b1050eec45859636be5e841ee673bc12f7b63d1dfc22c5d767055ec2e1347ffffc305612282eda04a4b60453e8a0b0981053e42a428e0ff8b05c64217f2d86e509860fa43674c35ecc0045c20bcc2287cae167810ecb60ca1206c8 0x1f37ea5eaa7b46ab6ea71a1ab9f6a81c083)
(.cut 390228523885
(.cut 392682649307
(.win [0x7a003ca1f30e,18251644691769,1978962119913,4278894563017,0x93f7ca595c5859344,0xc987291f885786534,3539995259661,4590953565437,3601600148225,0x77acf0601fc0e,0x6d8c88601fc0e,0xbbd302f43d403fd] 0x33a1e37a1afc984e96465057b124042b4927f0941aa4795836bbda071407282a7b6a595841921073f9bd759dd011328f87242c63dbc621b4d19025b1534921c8259cacc396a89428ab246a1eb9557d17a35bc3ebbab66c0c9d0086e7c224703e59f8d35ac924ca400fa749979950c8ce49d182a3f5a73e3ff09c8919b5bc8947234c5e6567693e579de4f9e9f1fcbb64c105ffffc538916833948237300869a1d256ce146739cf0a08324cfabe1e9f9042160d542c340d16ec21ce68021b66317fb1c0b08a00e1103f788272630757000695204fdee0a87204a1307c5 0x78732fd3279f644079655235559873af549659258dcde12dbac92228ca84ec92a7ac8fa8731db24924710a62ed92376491f7ad24b1dae49022108)
(.cut 375502321387
(.win [476420233260222,4900889060665,458962864841,797050506473,70989745865,0x22f91a59205a59344,0x52609bcf785986534,0xf2f99cf30d,946420845821,0xf0d20cf301,596457917665,0x61e1d232c03fe] 0xbcecfc1b0e060d075b0f7ef19ca2515b877955be222a29cb0728bfccf2dc4e4c904183c5df902605101afac1cefcd72dd5774fd802cdfbc3c017e587b673ccf979ffad5bab81b23e3ec2c7928c0aba4ee96d29fa41c424bf8d5a324e6686957157cef715c1d50885c6eda9578dddab13ea80c0f51f0d69aced37793f56fd4c6e826a32b9b9dd0c4417859de400cd2c5f509fd088addf46c541b8c0a6833031f4851931a3c0496762088781cfaaa010f0198c55e143038a1207bd 0x157d2672a765907e63d638e592544995caf276691018d96391c964886eec92a7ac8c95acadc76b8a61d5eed923764901e107)
(.win [467830298668222,4219314660665,1279395466473,1698903985865,0x18de42e7205a59344,0x56321ff3785986534,1473486058253,2262383725821,1978034615041,0x4d14d0bbc03fe,0x913ed296c03fe] 0x675f3d3cc8419fd13a50f6f66772841a49e22dcebea57166e1bb2de30b452806350636ae5d0a2625bd74f1976981f8f09452d0b0866066170785a3a5a94ef561ea6c8bf4e71ce775353c8072d9e489af498cc40c62bb1084b200599021f2396275101558a7a162e06053440a174786c12877bc0286700285aba111c1041bfe604581d45694a0c5345c28eb6064e4e0cf12c10c1207b0 0x68bd72bc9d9a45876b2c72392c882372dbac9222a1326b923b1c8e887f4adc76b8a622f791bb2495c66deced9237649020107)))
(.cut 238025561965
(.win [494059325519166,20752884855582,4114324157214,99499904253,8963177610510,0x6ebf268c617e] 0x1f5168f5ad1162f6c69f4ed8412a6b2df5c6fc02e46c35098ada556f43f569a71a9b9b03294a0161e9be9ab570548c7dd13688823211580ec686bbdfeafc2b3c5a284c3a339a2dc8de3085548e3140ab9db5ea945a515354ca23aa6e3bb50d6807c54efefd5e81f0877df3d750d6e31d99338627529f9755c24213a1460e0531 0x1031c76a775a810101)
(.win [4842868331541822,0x4c9abb9946cbe,0x3d01826b0e37e,936833982194558,0xce1e0546539,2458596172569,3121966583017,0xe16dcdbbc5859344,0x5ca59afaa85786534,7979837485837,6126708460797,8109418410753,679813156065,83257542868238,0xbd13268447d0e,8457654280232590] 0x68d7b475a35ea74dbc9da2e8da793369b1ac4040b3e5e7924acf74b9e8a5bc947f7eea8d47e29e81dd1bb3d01a37b3a172c42cdf7d1712b556531e6b6269211b1121065c7ce0da3cd0ff5318d2cdc4a1d264af83b81f9c7b9389a5c5dcd142ac12842dc45f98ae13f529957d43a8aae20c8905c0b72d2e3bd8041cccb82cab72f566015abfb1220b6605da610049ec9b3349f02ffffe0596da018e74d8d2048a023ed1515876fc198d8c0161e300abd070020c438490a0ce9e0624de184374e0f278811505f02bf7ec057d77c18eb4d037cb89aeebfc40c1307c2 0x8a8238ed4eeb50c98ea29a5aebad776dae48ec723ab1dbc76c92491c40b0e56e3b5c534fe94ed9237649024106)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c902 : Covers s902 := Rapid.close s902 (.cut 238030272237
(.win [50783667645630,31392257305790,20395123598206,36310733920974,877831415097,299269496533790,294436995625758,75048262671598,123972455657,0x935a19346c3e,0xb0b8fe786c3e,356809544647] 0x14f51d7c6b8ed05638d5d4f2f062c9c87c893e134847f1be3e4b52db392b1e615743e63f584e27c3e178832f9ecc7ce4468ca17b05a5faf6a62c187823f629a5418228a2e7c509c2cedad6cb1357b8b6dbc247c095b7239ff99a076941a70b259c22bd0f835575099026fabdd54f2173c9a63e84024aa4c6d98962237c0f4d09632f9a1133305dc0e28e084a665f0e1428910d16c48100637 0x1146226225de62620448f52c8d31110d858c79978977989884f03c4444bc4c443cc2222261e65e22201a185)
(.cut 252827318125
(.cut 375502780139
(.cut 375502780123
(.win [6166412934802622,0x47d2568c8e37e,18728827774265,4193215679177,5499823693787934,1375103902489,72222346473,2082840612070,2541567710020,0x1a2ee25c4fe00a63fe,0xf1a2ade017c0e,5846870681287694] 0x3ca9b0f12ac6d12401825de83c1969d7b6ca94cf3e07ce35e6b22db009fb25b4892823549f3b79184a1012b7d50f6955f580e493aa625172e78ce54deaf6a54d5e66a9e5585aea703b3e33be56aee5a98cda8e9f712ebe572988aa1ff0e9c93991c5cd808b27ddf8b589587b8adb8992c718898f2c63d9361423500243953f181ae50fa73a8a54c7b7600a2f2283bc3582157f2867a498bf9c303a1dc28838af7a5d8241baa6063ed138182985222b19021cc78061ed0b025a7010c1407b9 0x95032dfb3a9d2aba771bb1eae3908f4f658e491c742c375b9dbb62482928db7727a6adc61724b1dae49022106)
(.cut 237761837805
(.win [401856423816382,4798714504505,1876667763401,0x55b220a5c731e,163803139305,669699116262,387390214980,777072505093166,507340225538,1579160732626,0x146a374dfc5997c06,551112438038,594609408855230,0x78292e5644cbe,1313484682059,840025246971] 0x10cf5b72e7cdb5f4c75732dcdc457dbd259c1bb2ecf40031811b1d187f96cea15da06e0e8bf6709bcea412681549e73bb25330130f7fed07019cbe1a19af442e35f4af3f22028125af080b25b0b46c137e4b5141ca336968ed27a82f3380b83f7064c4f4efd586c86f138844ef0d9f0122dc433aa5f5bfd65820a8084bd19fb7e0275ed5c6f428512729b50a2719804786a000a14618d087e418da918a120733 0xcdb46ea563aef1e57a89c6f3d2b108ab96b96b88e3292652d56cbe6346ec7ab8e464beb73b76c4923ecdb7727a6ac1c107)
(.win [0x4d90305a9f30e,35347719021881,8325477796553,5665895260910366,6805139631141662,1718390459625,7688524500198,0xc199a719344,0x93772a3e083fe,7792055321554,0x12fa386e25c5997c06,0x82a698a41b34e,0xa83e1904cba] 0x9ab044ef7ebbb1d6ba9d1da23001b7445976702e8d05e062cff8e69d5171b49e848590e6e1f594b6418e688d9ade5ba55f968f9f76f3efc76022adc1e619958f7813a7e78623d2aea0a412bd25530e68d3865147dc4faec5de71962d13b3003b15d4b170363b4b8e22b64072c5503f0a6cc678d4e4f101f39074c5c18de9ca526e4e0d13f69c78b12d96b5694296c219429c1e8779cda18e4747ac5e6c16e6947c6d804dc1985918fa4b763c0396c6cea19f8d5577fc25554710bbb5226953ef537355014d0cfcafa99ec0392c0f363878159821991881408c1 0x1ba1db6c5254d61c33a3752b1d778264fd44e379e94e2b155cb5cb5c43a874b7ecea74acfd423763d5c720660f5b9dbb624824107)))
(.cut 390530520923
(.win [768776079799054,8236811736707854,29670718334265,4232537279177,0x2f929f7d98731e,4159047306473,4304522021575,1981915172070,0x91f395d9344,0x2f528d232c83de,0x2bce8d296c83de,8871059492038,0xd5d64904cba,9412283306826] 0xd6fd1374ea9265c972bba01b30bac079e390f6fd95608c43d9a2e3b3294a28b70f454949ff713d354fb736646955c3cc768584555baaf468daeb25d2e85778d57f0229520117af930a4a6f2f9f4fd686c75e091bb112773b06061c3f473c2a283dffd31c6f692e0a84dfff4ef5af30ef11fa071e7d30ddef0850397c54644a0f08e08ecde08b7d28a3be5f19376b007016df620858c096638c397c826050d904155aa25017c312bcc07bffffc5bd90f20518380cb7e8c256734ad511d12c2ae400352fc09250c413c94410c1408bd 0x1c9378586a7a6ca7842d5d3310f10f0f5506e69e5e261a61e22268eb2c4444cc43cbc38c5faa77886a97869906ec94f12ef32ef2f433e421de61ea5e1e2026187)
(.win [0xf45e1e4586cbe,0x39750a1219ace,0x52a6fe2819ace,0x88471e2819ace,21809019774265,546867408040734,5849876106473,505938734132,2793223066436,4397572132038,0xc0e86232c83fe,5322874644090046,3944192521035,7749212680971,1371171483926,0xf1716296c83de,7173240219534302,473173015501518,0x90aab8498731e] 0x1cd3af79dee2817f9d67aeba3b4e82dd39adae58ba3d6f9667fb2b934ce95297afbc5bc5538a9cc73054745029bee1abd41fe3dc1a97ceef10117dab84624d89d0facc8c52262e3d85cefa5b6b259041368c13018f36bc406584924c9d2aa037090a800220f1888fd3977522e72d38917eabe8bb9eeaaeab1be875b6c2b1bf5731b01c5e6168ff1c10f249571e0ceec75a7f474d419b9bc5d81edcd93daad5f49e2aee5ed6ddbbda57bd233f155bfe06356e8296de6fd1c6a35d77de4e02ebc197898353821d24e74c57914112231d31093f9ac8140841 0x2689c4bd4cc4b54431df7ae65ea5da5e2d2264311113310f2f0efb52a77886a978699145453c4bbccbbcbd06b7a1de61ea5e1e2022186)))
(.cut 392380724971
(.cut 253058014059
(.win [0x5b8c48540753e,0x4f3e3bf98753e,8034079473169726,0x802af9dfc6cbe,8050664639177,0xf76817d98731e,508676901575,3649202843958,2663489572070,0x93369fc6c34,1877032670020,8194779803926,529786866527422] 0x5acb499bec9c20969d7166e1d6a30caf5756538221efb7ddff4aadbe3b7f124449f013501f1b25f94888a91058b325f6c6a7b1e1def904ba370a8109511750bd7f92ce81349cc943a143260ef4740886307673a7867751d1593cb0520db196c20b2902e7520f80b65a7380f7745b500dd5b75afd7dd6914c8a967518cdcf5a485cc4f9cdd4c23e224409f9a9603d020607e4d5c55b32d6b2ab625ec83a3f996032426cab9f03d3cd9154ae396a6df1e4638610932f2c48140839 0x12ffcf130d2f0f313220e67779989a67897177fcc554cbbbbcc3252b621e61e65e5e216dbd1152f12ed131243998998996798897fbad4443c43c4c444013de9aa25e1a5e21c1276cf3775309330a2ede9778b7799866616ad3bbbcd33d454b8fe11e65e25de626202218c)
(.win [0x5db23bf98753e,0x45933e518753e,309777166789822,668834768121022,370119792684222,0x46c01e2819ace,699874174265,452420799177,0x422528498731e,369911413109534,0x61fb1bd60731e,169200421575,786590363958,2485414292532,125910750020,714448932038] 0x2298539be06efb351c3c23fdb0114ca9aa22579b2c19914b96c758b25b57d051e55b063b85d4e7a74314418b15154c2be201da5c6861543418655689bad4400ef8c043c01f4fb4b22ae406c9d90d64d89437387e4e0e626ee1959692dd07c45a57a120dfb2895c9bd3afade66e8889256da02e05187e50fb61c6487571a4b6c414e9977fd8a86a063fe0dedab458bd06b14114df78e4bd499ae4c72e1610e0c74a703aeffd3cd988b2bf87e05fdf850f98d358a7b825f4f425e09e5e4605032088110742 0x2306f2f0d150d6f32092567977b779a9960f754454bc4bb44c486aa62662659e6225e5373110f10f1311101a369778b779986660032bd4b234c4443604799e65e25de6262022188))
(.cut 237757193067
(.cut 255243179867
(.win [0x3d4e02184753e,454645237970238,0x5106f7e28753e,820867590810814,30587992273678,0xe786520dc731e,552557569667870,1882015500999,1891736513588,73748550468,0xcd12433ac087a3fe] 0x6ea2b4ff4b73631fddaa63ce24707d0fe202d1dedbfce17242896bee5536a7abe03019d975bc7c5468e5438711ce07eb9da344f24f4d4d091bdf2568512752410414de89363c412b805d020c001d9c2f485043239886004952e3d883eb03e00a06148660e054d21bdf2053043d621fa0510aec1afde384d4001b9b1d0900708d54543fb70e371f0d12f245a0c0a8402e3a08000088181897403cc1106b5 0x2313314ef30b110f22dae2619e5a2626e0aad3cccbccbb4c4c063278699889897977869110f32ef3110e449de9999dea662685e4cbbc4354c43cbdc22888788789888801c6cf3775309330ab8865de2dde6619981e18a)
(.win [0xd9782184753e,522986757584190,0x5de077e28753e,565024978922686,0xdd76d20dc731e,0x84fd0a5c731e,1729284115143,2000830360628,87385281348,0x7ee723f18ede,0x63cf2406c087a3fe,0xb332a0ad06be] 0x1e4f269524d600f4045394db60030a51fb244a1187ac300988831ec49eed5a863e93b1bf5d00964651617f49add05b8cf900e4899916aecdf250b159069b3b4b2af6e7ba98ea017fec2e1d692f72f7bfbc423fb4859c9dc6c3ad1c7b0af9d30054bc3a60613c14705633246547190124af65a9f71826283dc39008f10056e005bb0848c21bbcc80b7bc910c0e206022478e5bc5419bd8e675534f1c18d696e88d05752f942542d1d0a208a1006bc 0x65c4b13aa597c130576d76b565828ece2b64b2bac0ede48ed6ec9184e53c926f5b2ea7aa92391cb24866175b9dbb624820107))
(.cut 375502845659
(.win [0x816ff7e28753e,0xda96847c4753e,0xb33a821286cbe,8862460306745,0xc41f1d86319,0x9c4b3dd8ac7,808793771238,9854223674420,3387474154308,0x912b6a0dc731e,5035159986139934,0x5b149a1286cbe] 0x721a71d1bcb54aa7e393d4e8301e3c96ed216a4ae8dbead755e06a5a6e5c77cf7290771983b123b40d5e922b5f7de6e62b431b1d7ef7912a48e4e0bd19abc6eccee2f80b80b47eff0be09815c912027806817af12838b703fa3b542eef442e6f5b36ed3887332f0ccb357117b8524ece87448b8277ffff065b6e11caf03fbabc8025170476ae003c8f00bd5b80524e68354e20ce1c0214347834c371c5f6652c0e20109e50c7b5f0c948d12c40b80095c48f11c6312251e07c3088a06d52a70e3fc02dc0e08c1307be 0x2ec6266665e61e95835fc889a879967779114825e9de1de1e6285de2899878788888905186666ae22215d9d4e47888977988777a0273e62a1e19a5e5e562e5888799779888700f81e9999dea662680ceaa89967887888a182f65de21aa621e5e18f78887887898888004959e6eea6126614eb969778b77998666137a1e65e25de626202418f)
(.win [813879685051710,0x56e7847c4753e,0x3d4a821286cbe,0x7da6b21286cbe,654392960511166,0x40fb385a9f30e,6251026343225,0xc68dd20dc731e,5628067603225,6508958288583,465148153062,3474960968756,3979308274500,0x519e5d740733e,0x54590d955cfa00e83de,0x5283923dc83fe,0x18e3df78727a00e83de] 0x464d13d5c6979df9b0c7a44574067921b5d3276266758ba1810400aab06c1a19d30154efd93d1f6b1c432f14ba288b3e797575ce27702ab52ce1a1ea4efe06187dceec64a0635b97ce9b7920e3d0be4aa942fb592fab977752970bb135472e44d0e300766e95bd5e008844011d34d0e3098295b6122eed20c42756fa39c9431a412a6694783c5c0b846d8e66d70c4bcbcd48e5880e9c50d22d3f0636b502cc1307b1 0x19676666ae22215d9c21511112ef310eef455da98a8786697979e97ac443ccbbcc44385beaa2659e21e22280540cf3775309330a724c788798779989732834bbc5bbccc33300f71ea591a62221b022189)))))) (by decide +kernel)
theorem c890 : Covers s890 := fork s890 238059116269 (by decide +kernel) c891 c902
theorem c884 : Covers s884 := fork s884 238025627357 (by decide +kernel) c885 c890
theorem c846 : Covers s846 := fork s846 390233176939 (by decide +kernel) c847 c884
theorem c768 : Covers s768 := fork s768 238063302381 (by decide +kernel) c769 c846
theorem c722 : Covers s722 := fork s722 238026086125 (by decide +kernel) c723 c768
theorem c650 : Covers s650 := fork s650 235614354285 (by decide +kernel) c651 c722
theorem c552 : Covers s552 := fork s552 373086862043 (by decide +kernel) c553 c650
theorem c0 : Covers base := fork base 390262085467 (by decide +kernel) c1 c552
end SparseThirteen

/-- H2 for the displayed 13-site model, regardless of the sizes of the fibres
    or missing edges of the original graph. This is a subproblem of Erdős 128. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H2 := by
  exact SparseThirteen.of_cover SparseThirteen.c0
