import OMAReductions.R_mo_462058_R2_H2_R1_H2_R1

-- Reduction mo-462058.R2.H2.R1.H2.R1.H2.R1 of step mo-462058.R2.H2.R1.H2.R1.H2
-- Credit: @a458312

/-!
# Reduction to finite subset sum tests at each width

The original problem is GSofer's MathOverflow question 462058, formalized
by @Brean0. The mixed factorial pairing is due to @MonMothma1ABY.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380000

Remove the common zero padding at both ends of each row. This leaves
widths k,l and translations x,y. The six remaining factorials reduce
to rising products. For fixed widths the translations are unbounded.

H1 asks for an effective bound on the translations of any zero. A way
to prove this is to compare monomials using the first nonzero odd
moments of the two skew rows. The coefficient at distance u from the
leading term of a shifted weight is polynomial in the position, of
degree 2u with positive leading coefficient. A second comparison,
absorbing the smaller shift into one row, controls the larger shift.
In each comparison scale variables by (4D+1)(2D+1), to bound the sum
of absolute coefficients by evaluation of the unsigned weights there.
A squared Fejer kernel of degree 2d isolates the nonzero endpoint,
so the order of the first nonzero moment is at most 2d. The latter
argument still works after reweighting, since the endpoint retains
maximal absolute value. Here d = floor(sqrt(2(D+1))).

H2 gives a necessary angular condition. Normalize each shifted weight
to have first entry 1. Its ratios are (x+i+2)/(x+k+1-i); compare to
the geometric progression with ratio x/(x+k). On the first half the
sum of normalized weights is at most 2E by telescoping. The pointwise
error is at most 4E²/k. After folding both rows the reflected term
has distance at least min(k,l)/2 from either end. Thus a zero implies
a quantitative near-zero of a product of two signed polynomials.

A second, asymmetric estimate in H2 excludes a zero whenever the
farther row starts in the closed first sixth. Write A,B,C for
normalized weights and D(i,j)=C(i+j)-C(i+l-j), n=floor((l-1)/2).
For the farther first row 4x ≤ k implies 2(x+y)+l ≤ 2k.
Scale the leading signs to +1. For the second row with letters b
let U_i = D(i,0) + sum_{j=1..n} b_j B_j D(i,j). It suffices to
show U_0 > sum_{0<2i<k} A_i |U_i|. With Q=(k+1)/(2k+1) and
L=B_1 sum_{j=1..n} C_j one has U_0 ≥ (1-L)D(0,0) and, for i>0,
D(i,j) ≤ Q D(0,j), whence |U_i| ≤ Q(U_0+L D(0,0)).
The test Q sum A_i + L < 1 over the same i works for k ≤ 63,
4l ≥ k or n ≤ 2. Bound sum A_i at x=floor(k/4) for small k.
For k ≥ 64, 4l < k and n ≥ 3 use m=floor((2n+1)/3).
The first n ratios of C are at most 1/2, so U_0 ≥ 2^(-n)D(0,0).
Log convexity gives 0 ≤ U_i ≤ U_0 for i < m. For i ≥ m,
|U_i| ≤ U_0 + (11/10)2^(-m)D(0,0) by a shifted tail estimate.
The full A sum over 0<2i<k is at most 1/3 and the part i ≥ m
is at most 2^(-m)/2. Since n ≤ 2m this gives a strict surplus.

H3 gives a linear bound in the width for rows confined to two edge
clusters. One approach is to represent shifted weights by the even
moment functional with moments μ₀=1, μ₁=0 and
μ_{r+2}=(r+1)μ_r/(2x+5+r). Expand (1-s)^i as ((1+s)-2s)^i,
then compare the first nonzero homogeneous part to the absolute tail.
For the moment bound use a squared Fejer kernel at i(1-i/k), with an
extra squared factor (1-i/k) to kill the opposite endpoint. See the
team notes for the estimates underlying H1, H2 and H3.

H4 is an arithmetic question with only bounded tests for each k,l.
Fold the first row. The corner at i=j=0 is the only term that need
not have one extra factor x+y+2 after the common factors are removed.
Thus its remaining weight must pass a divisibility test. More generally,
at each depth m with 2m < min(k,l), only pairs with i+j ≤ m can
contribute modulo (x+y+2)...(x+y+2+m) after stripping common factors.
These congruences can be tested using only the two prefixes. Fold the
second row and project onto its first half. A zero gives two equal
subset sums of this one list, differing at index zero. The same-layer
exclusion is retained. The bound is deliberately coarse. One can
also check small widths using the signs of polynomial coefficients
after shifting into the two sectors x ≤ y and y ≤ x.

This reduction alone does not assert that every finite test passes.
-/

namespace OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1
open Finset

/-- Effective control of zeros under two independent diagonal translations.
    Each row starts at a nonzero entry. They may overlap. -/
def H1 : Prop :=
  ∀ (k l x y : ℕ) (a b : ℕ → ℚ),
  (∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1) →
  (∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1) →
  (∀ i ≤ k, a (k-i)= -a i) → (∀ j ≤ l, b (l-j)= -b j) →
  a 0 ≠ 0 → b 0 ≠ 0 →
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  let D := max k l
  let d := Nat.sqrt (2*(D+1))
  let C := 8*(D+1)^2 * ((4*D+1)*(2*D+1))^(d+d+2)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 →
  min x y ≤ C ∧ max x y ≤ C * (min x y+D+1)^(D/2)

/-- A zero must avoid both outer regions and give a small product
    of the two sign polynomials at specific rational arguments. -/
def H2 : Prop :=
  ∀ (k l x y : ℕ) (a b : ℕ → ℚ),
  (∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1) →
  (∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1) →
  (∀ i ≤ k, a (k-i)= -a i) → (∀ j ≤ l, b (l-j)= -b j) →
  a 0 ≠ 0 → b 0 ≠ 0 →
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 →
  let E := 1 + max (((x:ℚ)+2)/k) (((y:ℚ)+2)/l)
  let q := ((x:ℚ)+y)/(x+y+k+l:ℚ)
  let A := ∑ i ∈ range ((k+1)/2), a i * ((x:ℚ)/(x+k)*q)^i
  let B := ∑ j ∈ range ((l+1)/2), b j * ((y:ℚ)/(y+l)*q)^j
  (2*y+l ≤ 2*x+k → k < 4*x) ∧
  (2*x+k ≤ 2*y+l → l < 4*y) ∧
  ((min k l:ℕ):ℚ)*|A*B| ≤ 20*E^4+16*E^3

/-- For fixed edge thickness the shift needed to exclude zeros
    grows at most linearly in the width of each row. -/
def H3 : Prop :=
  ∀ (k l x y : ℕ) (a b : ℕ → ℚ),
  (∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1) →
  (∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1) →
  (∀ i ≤ k, a (k-i)= -a i) → (∀ j ≤ l, b (l-j)= -b j) →
  a 0 ≠ 0 → b 0 ≠ 0 →
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 →
  ∀ M ≤ max k l,
    (∀ i ≤ k, a i ≠ 0 → i ≤ M ∨ k-i ≤ M) →
    (∀ j ≤ l, b j ≠ 0 → j ≤ M ∨ l-j ≤ M) →
    let t := Nat.sqrt (2*(M+1))
    let R := fun n h : ℕ => 64*(n+1)^(h+6)
    let K := M+R M (2*t+1)
    let V := R K (4*t+2)^2
    x < V*(k+1) ∨ y < V*(l+1)

/-- A finite collection of subset sum tests for each pair of widths.
    The two subsets differ at index zero. Their other indices may be
    chosen among positions not already used on the same layer. -/
def H4 : Prop :=
  ∀ (k l x y : ℕ) (a : ℕ → ℚ),
  0 < k → 0 < l →
  let D := max k l
  let d := Nat.sqrt (2*(D+1))
  let C := 8*(D+1)^2 * ((4*D+1)*(2*D+1))^(d+d+2)
  min x y ≤ C → max x y ≤ C * (min x y+D+1)^(D/2) →
  (2*y+l ≤ 2*x+k → k < 4*x) →
  (2*x+k ≤ 2*y+l → l < 4*y) →
  let U := fun t h n : ℕ => (t+2+h).ascFactorial (n-h)
  (x+y+2 ∣ U x (k/2+1) k * U y (l/2+1) l * U (x+y) ((k+l+1)/2) (k+l)) →
  let I := range ((k+1)/2)
  let J := range ((l+1)/2)
  a 0 ≠ 0 → (∀ i ∈ I, a i=0 ∨ a i=1 ∨ a i= -1) →
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  let L := fun j => ∑ i ∈ I, a i * F k x i * F l y j *
    (F (k+l) (x+y) (i+j) - F (k+l) (x+y) (i+(l-j)))
  ∀ P Q : Finset ℕ, P ⊆ J → Q ⊆ J → Disjoint P Q → 0 ∈ P ∪ Q →
  (x+x+k=y+y+l → ∀ i ∈ I, ∀ j ∈ P ∪ Q, x+i=y+j → a i=0) →
  let R := fun t h : ℕ => (t+2).ascFactorial h
  let G := R x (k/2+1) * R y (l/2+1) * R (x+y) ((k+l+1)/2)
  let b := fun j => if j ∈ P then (1:ℚ) else if j ∈ Q then -1 else 0
  let E := 1 + max (((x:ℚ)+2)/k) (((y:ℚ)+2)/l)
  let q := ((x:ℚ)+y)/(x+y+k+l:ℚ)
  let A := ∑ i ∈ range ((k+1)/2), a i * ((x:ℚ)/(x+k)*q)^i
  let B := ∑ j ∈ range ((l+1)/2), b j * ((y:ℚ)/(y+l)*q)^j
  ((min k l:ℕ):ℚ)*|A*B| ≤ 20*E^4+16*E^3 →
  (∀ M ≤ D,
    (∀ i ∈ I, a i ≠ 0 → i ≤ M) →
    (∀ j ∈ J, b j ≠ 0 → j ≤ M) →
    let t := Nat.sqrt (2*(M+1))
    let R := fun n h : ℕ => 64*(n+1)^(h+6)
    let K := M+R M (2*t+1)
    let V := R K (4*t+2)^2
    x < V*(k+1) ∨ y < V*(l+1)) →
  (∀ m : ℕ, 0 < m → 2*m < k → 2*m < l → ∃ z : ℤ,
    (∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1),
       a i*b j*F k x i*F l y j*F (k+l) (x+y) (i+j)) =
    ((G * R (x+y) (m+1):ℕ):ℚ)*z) →
  (∑ j ∈ P, L j) ≠ ∑ j ∈ Q, L j

variable {k l x y r s i j : ℕ} {a b : ℕ → ℚ}

lemma first_site (h : ∀ i ≤ r, a (r-i)= -a i) (n : ∃ i ≤ r, a i ≠ 0) :
    ∃ x k, r=x+x+k ∧ 0<k ∧ a x ≠ 0 ∧ ∀ i ≤ r, a i ≠ 0 → x ≤ i ∧ i ≤ x+k := by
  let x := Nat.find n
  have t : x ≤ r ∧ a x ≠ 0 := Nat.find_spec n
  have bounds (i : ℕ) (u : i ≤ r) (v : a i ≠ 0) : x ≤ i ∧ x ≤ r-i :=
    ⟨Nat.find_min' n ⟨u,v⟩,Nat.find_min' n ⟨by omega,by rw [h i u];exact neg_ne_zero.mpr v⟩⟩
  have b := bounds x t.1 t.2
  have d : x ≠ r-x := by
    intro e
    have z := h x t.1
    rw [←e] at z
    exact t.2 (by linarith)
  refine ⟨x,r-(x+x),by omega,by omega,t.2,?_⟩
  intro i hi ne
  have u := bounds i hi ne
  omega

lemma sum_trim (h : r=x+x+k) (f : ℕ → ℚ)
    (u : ∀ i ≤ r, f i ≠ 0 → x ≤ i ∧ i ≤ x+k) :
    ∑ i ∈ range (r+1), f i = ∑ i ∈ range (k+1), f (x+i) := by
  let t (i : ℕ) := x+i
  have e : (range (k+1)).image t ⊆ range (r+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    unfold t
    omega
  have it : Function.Injective t := fun _ _ z => Nat.add_left_cancel z
  rw [← sum_subset e,sum_image it.injOn]
  intro i hi ni
  rw [mem_range] at hi
  by_contra v
  obtain ⟨b,c⟩ := u i (by omega) v
  exact ni (mem_image.mpr ⟨i-x,mem_range.mpr (by omega),Nat.add_sub_cancel' b⟩)

lemma factor_shift (x i : ℕ) :
    ((x+i+1).factorial:ℚ) = (x+1).factorial * ((x+2).ascFactorial i:ℚ) := by
  rw [← Nat.cast_mul,Nat.factorial_mul_ascFactorial,show x+i+1=x+1+i by omega]

lemma kernel_shift (h : r=x+x+k) (hi : i ≤ k) :
    ((x+i+1).factorial:ℚ)*(r-(x+i)+1).factorial =
    ((x+1).factorial:ℚ)^2 * (((x+2).ascFactorial i:ℚ)*(x+2).ascFactorial (k-i)) := by
  rw [show r-(x+i)=x+(k-i) by omega,factor_shift,factor_shift x (k-i)]
  ring

lemma zero_shift (hr : r=x+x+k) (hs : s=y+y+l)
    (ca : ∀ i ≤ r, a i ≠ 0 → x ≤ i ∧ i ≤ x+k)
    (cb : ∀ i ≤ s, b i ≠ 0 → y ≤ i ∧ i ≤ y+l) :
  let W := fun n i : ℕ => ((i+1).factorial:ℚ) * (n-i+1).factorial
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
     a i * b j * W r i * W s j * W (r+s) (i+j))=0 →
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a (x+i) * b (y+j) * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 := by
  intro W F e
  let c := ((x+1).factorial:ℚ)^2 * ((y+1).factorial:ℚ)^2 * ((x+y+1).factorial:ℚ)^2
  apply (mul_eq_zero.mp (show c * (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
    a (x+i) * b (y+j) * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 from ?_)).resolve_left
    (by unfold c;positivity)
  symm
  apply e.symm.trans
  rw [sum_trim hr _ (fun i hi n => ca i hi (by intro h;simp [h] at n)),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_trim hs _ (fun j hj n => cb j hj (by intro h;simp [h] at n)),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  unfold W F c
  rw [kernel_shift hr (by omega : i ≤ k),kernel_shift hs (by omega : j ≤ l),
    show x+i+(y+j)=x+y+(i+j) by omega,
    kernel_shift (show r+s=x+y+(x+y)+(k+l) by omega) (by omega : i+j ≤ k+l)]
  ring

lemma front_sum (f : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ range (k+1), if 2*i<k then f i else 0) = ∑ i ∈ range ((k+1)/2), f i := by
  rw [← sum_filter]
  have e : (range (k+1)).filter (fun i => 2*i<k) = range ((k+1)/2) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

lemma fold_skew (h : ∀ i ≤ k, a (k-i)= -a i) (f : ℕ → ℚ) :
    (∑ i ∈ range (k+1), a i * f i) =
    ∑ i ∈ range ((k+1)/2), a i * (f i-f (k-i)) := by
  let t (i : ℕ) := if 2*i<k then a i*f (k-i) else 0
  have e : (∑ i ∈ range (k+1), a i*f i) =
      (∑ i ∈ range (k+1), if 2*i<k then a i*f i else 0) -
      (∑ i ∈ range (k+1), t i) := by
    rw [← sum_flip t,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have u := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show t (k-i) = (if 2*(k-i)<k then a (k-i)*f (k-(k-i)) else 0) from rfl,
        Nat.sub_sub_self u,h i u]
    rcases Nat.lt_trichotomy (2*i) k with l|l|l
    · rw [if_pos l,if_neg (by omega),sub_zero]
    · have r := h i u
      rw [show k-i=i by omega] at r
      rw [if_neg (by omega),if_neg (by omega),show a i=0 by linarith,zero_mul,sub_zero]
    rw [if_neg (by omega),if_pos (by omega),zero_sub,neg_mul,neg_neg]
  rw [e]
  unfold t
  rw [front_sum,front_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm

lemma reflect_sum (h : ∀ j ≤ l, b (l-j)= -b j) (hi : i ≤ k)
    (F : ℕ → ℕ → ℕ → ℚ) (hf : ∀ n t j, j ≤ n → F n t (n-j)=F n t j) (x y : ℕ) :
    (∑ j ∈ range (l+1), b j * F k x (k-i) * F l y j * F (k+l) (x+y) (k-i+j)) =
    -(∑ j ∈ range (l+1), b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) := by
  conv_lhs => rw [← sum_flip]
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [h j t,hf k x i hi,hf l y j t,show k-i+(l-j)=k+l-(i+j) by omega,
      hf _ _ _ (Nat.add_le_add hi t)]
  ring

lemma fold_first (ha : ∀ i ≤ k, a (k-i)= -a i) (hb : ∀ j ≤ l, b (l-j)= -b j)
    (x y : ℕ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) = 2 *
  (∑ i ∈ range ((k+1)/2), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) := by
  intro F
  have hf (n t j : ℕ) (u : j ≤ n) : F n t (n-j)=F n t j := by
    unfold F
    rw [Nat.sub_sub_self u,mul_comm]
  let f (i : ℕ) := ∑ j ∈ range (l+1),
    b j * F k x i * F l y j * F (k+l) (x+y) (i+j)
  have e : (∑ i ∈ range (k+1), a i * f i) =
      2 * ∑ i ∈ range ((k+1)/2), a i * f i := by
    rw [fold_skew ha,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have d : f (k-i) = -f i := reflect_sum hb (by omega : i ≤ k) F hf x y
    rw [d]
    ring
  simpa only [f,mul_sum,←mul_assoc] using e

lemma project (hb : ∀ j ≤ l, b (l-j)= -b j) (a : ℕ → ℚ) (k x y : ℕ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  let L := fun j => ∑ i ∈ range ((k+1)/2), a i * F k x i * F l y j *
    (F (k+l) (x+y) (i+j) - F (k+l) (x+y) (i+(l-j)))
  (∑ i ∈ range ((k+1)/2), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) = ∑ j ∈ range ((l+1)/2), b j*L j := by
  intro F L
  let I := range ((k+1)/2)
  let f (j : ℕ) := ∑ i ∈ I, a i * F k x i * F l y j * F (k+l) (x+y) (i+j)
  have e : (∑ j ∈ range (l+1), b j * f j) = ∑ j ∈ range ((l+1)/2), b j*L j := by
    rw [fold_skew hb]
    refine sum_congr rfl fun j hj => ?_
    have v : j ≤ l := by rw [mem_range] at hj;omega
    have h : F l y (l-j)=F l y j := by unfold F;rw [Nat.sub_sub_self v,mul_comm]
    unfold f L I
    rw [← sum_sub_distrib,h]
    exact congrArg (b j * ·) (sum_congr rfl fun i _ => (mul_sub _ _ _).symm)
  rw [←e,sum_comm]
  unfold f I
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma integral_sum {f : ℕ → ℚ} {d : ℕ}
    (h : ∀ i < k, ∃ z : ℤ, f i = (d:ℚ)*z) :
    ∃ z : ℤ, ∑ i ∈ range k, f i = (d:ℚ)*z := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨v,e⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨w,t⟩ := h k (by omega)
    exact ⟨v+w,by rw [sum_range_succ,e,t,Int.cast_add,mul_add]⟩

lemma corner_triangle {d m : ℕ} {f : ℕ → ℕ → ℚ}
    (hk : m < k) (hl : m < l)
    (h : ∀ i < k, ∀ j < l, m < i+j → ∃ z : ℤ, f i j=(d:ℚ)*z)
    (s : (∑ i ∈ range k, ∑ j ∈ range l, f i j)=0) :
    ∃ z : ℤ, (∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1), f i j)=(d:ℚ)*z := by
  let g (i j : ℕ) := if i+j ≤ m then f i j else 0
  have t : ∃ z : ℤ, (∑ i ∈ range k, ∑ j ∈ range l, (g i j - f i j))=(d:ℚ)*z := by
    refine integral_sum fun i hi => integral_sum fun j hj => ?_
    by_cases c : i+j ≤ m
    · exact ⟨0,by simp [g,c]⟩
    obtain ⟨v,e⟩ := h i hi j hj (by omega)
    exact ⟨-v,by simp [g,c,e]⟩
  have u : (∑ i ∈ range k, ∑ j ∈ range l, g i j) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1), f i j := by
    rw [←sum_subset (show range (m+1) ⊆ range k from range_mono hk)]
    · refine sum_congr rfl fun i hi => ?_
      rw [←sum_subset (show range (m-i+1) ⊆ range l from range_mono (by omega))]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hi hj
        exact if_pos (by omega)
      intro j _ nj
      rw [mem_range] at nj
      exact if_neg (by omega)
    intro i _ ni
    rw [mem_range] at ni
    exact sum_eq_zero fun j _ => if_neg (by omega)
  simpa only [sum_sub_distrib,s,sub_zero,u] using t

lemma cancel_corner {d e r : ℕ} (hr : 0 < r) {q : ℚ} (hq : q=1 ∨ q= -1)
    (h : ∃ z : ℤ, q*r*e=((r*d:ℕ):ℚ)*z) : d ∣ e := by
  obtain ⟨z,t⟩ := h
  have u : q*(e:ℚ)=(d:ℚ)*z := by
    apply mul_left_cancel₀ (by positivity : (r:ℚ) ≠ 0)
    push_cast at t
    linear_combination t
  have dv : (d:ℤ) ∣ (e:ℤ) := by
    rcases hq with rfl|rfl
    · rw [one_mul] at u
      exact ⟨z,by exact_mod_cast u⟩
    rw [neg_one_mul] at u
    refine ⟨-z,?_⟩
    rw [mul_neg,← neg_eq_iff_eq_neg]
    exact_mod_cast u
  exact_mod_cast dv

lemma split_factor {t h n : ℕ} (e : h ≤ n) :
    t.ascFactorial h * (t+h).ascFactorial (n-h) = t.ascFactorial n := by
  rw [Nat.ascFactorial_mul_ascFactorial,Nat.add_sub_of_le e]

lemma split_weight {u v : ℕ} (hi : i ≤ k) (hu : u ≤ max i (k-i))
    (hv : v ≤ min i (k-i)) (x : ℕ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  ∃ n : ℕ, F k x i = (((x+2).ascFactorial u * (x+2).ascFactorial v * n:ℕ):ℚ) := by
  intro F
  unfold F
  rw [← Nat.cast_mul]
  let g (j w : ℕ) := (x+2+j).ascFactorial (w-j)
  rcases Nat.le_total i (k-i) with h|h
  · refine ⟨g u (k-i)*g v i,?_⟩
    unfold g
    rw [mul_mul_mul_comm ((x+2).ascFactorial u),split_factor (show u ≤ k-i by omega),
        split_factor (show v ≤ i by omega),Nat.mul_comm]
  refine ⟨g u i*g v (k-i),?_⟩
  unfold g
  rw [mul_mul_mul_comm ((x+2).ascFactorial u),split_factor (show u ≤ i by omega),
      split_factor (show v ≤ k-i by omega)]

lemma sign_int {q : ℚ} (h : q=0 ∨ q=1 ∨ q= -1) : ∃ d : ℤ, q=d := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  exact ⟨-1,by simp⟩

lemma outside (sa : ∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1)
    (sb : ∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1)
    (hb : ∀ j ≤ l, b (l-j)= -b j) (x y : ℕ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  let A := fun t h : ℕ => (t+2).ascFactorial h
  let d := A x (k/2+1) * A y (l/2+1) * A (x+y) ((k+l+1)/2)
  ∀ m : ℕ, 2*m < k → ∀ i < (k+1)/2, ∀ j < l+1, m < i+j →
    ∃ z : ℤ, a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j) =
      ((d*A (x+y) (m+1):ℕ):ℚ) * z := by
  intro F A d m hm i hi j hj ne
  by_cases ej : b j=0
  · exact ⟨0,by simp [ej]⟩
  have r : l/2+1 ≤ max j (l-j) := by
    by_contra! h
    have e := hb j (by omega)
    rw [show l-j=j by omega] at e
    exact ej (by linarith)
  obtain ⟨c,hc⟩ := sign_int (sa i (by omega))
  obtain ⟨p,hp⟩ := sign_int (sb j (by omega))
  obtain ⟨u,hu⟩ := split_weight (by omega : i ≤ k) (by omega : k/2+1 ≤ max i (k-i))
    (Nat.zero_le _) x
  obtain ⟨v,hv⟩ := split_weight (by omega : j ≤ l) r (Nat.zero_le _) y
  obtain ⟨w,hw⟩ := split_weight (by omega : i+j ≤ k+l)
    (by omega : (k+l+1)/2 ≤ max (i+j) (k+l-(i+j)))
    (by omega : m+1 ≤ min (i+j) (k+l-(i+j))) (x+y)
  refine ⟨c*p*u*v*w,?_⟩
  change F k x i = _ at hu
  change F l y j = _ at hv
  change F (k+l) (x+y) (i+j) = _ at hw
  rw [hc,hp,hu,hv,hw,
      Nat.ascFactorial_zero,Nat.ascFactorial_zero]
  unfold d A
  push_cast
  ring

lemma residual (hk : 0<k) (hl : 0<l)
    (sa : ∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1)
    (sb : ∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1)
    (hb : ∀ j ≤ l, b (l-j)= -b j) (ca : a 0 ≠ 0) (cb : b 0 ≠ 0) (x y : ℕ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range ((k+1)/2), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j))=0 →
  let U := fun t h n : ℕ => (t+2+h).ascFactorial (n-h)
  x+y+2 ∣ U x (k/2+1) k * U y (l/2+1) l * U (x+y) ((k+l+1)/2) (k+l) := by
  intro F s U
  let A := fun t h : ℕ => (t+2).ascFactorial h
  let d := A x (k/2+1) * A y (l/2+1) * A (x+y) ((k+l+1)/2)
  let e := U x (k/2+1) k * U y (l/2+1) l * U (x+y) ((k+l+1)/2) (k+l)
  have t := corner_triangle (by omega : 0 < (k+1)/2) (by omega : 0 < l+1)
    (outside sa sb hb x y 0 (by omega)) s
  have p : 0 < d := Nat.mul_pos
    (Nat.mul_pos (Nat.ascFactorial_pos (x+1) _) (Nat.ascFactorial_pos (y+1) _))
    (Nat.ascFactorial_pos (x+y+1) _)
  have f (m t h : ℕ) (u : h ≤ m) : F m t 0 = ((A t h * U t h m:ℕ):ℚ) := by
    unfold F A U
    rw [split_factor u,Nat.ascFactorial_zero,Nat.sub_zero]
    simp
  have bnd : a 0*b 0=1 ∨ a 0*b 0= -1 := by
    rcases (sa 0 (Nat.zero_le _)).resolve_left ca with t|t <;>
      rcases (sb 0 (Nat.zero_le _)).resolve_left cb with u|u <;> norm_num [t,u]
  change x+y+2 ∣ e
  apply cancel_corner p bnd
  obtain ⟨z,h⟩ := t
  simp only [Nat.zero_add,sum_range_one,Nat.zero_sub] at h
  change a 0*b 0*F k x 0*F l y 0*F (k+l) (x+y) 0 =
    ((d*(x+y+2).ascFactorial 1:ℕ):ℚ)*z at h
  rw [show (x+y+2).ascFactorial 1=x+y+2 by simp [Nat.ascFactorial]] at h
  refine ⟨z,?_⟩
  apply Eq.trans _ h
  rw [f k x _ (by omega : k/2+1 ≤ k),f l y _ (by omega : l/2+1 ≤ l),
      f (k+l) (x+y) _ (by omega : (k+l+1)/2 ≤ k+l)]
  unfold d e
  push_cast
  ring

lemma subsets (sb : ∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1)
    (cb : b 0 ≠ 0) (hl : 0 < l) (L : ℕ → ℚ)
    (zero : (∑ j ∈ range ((l+1)/2), b j*L j)=0) :
    let J := range ((l+1)/2)
    ∃ P Q : Finset ℕ, P ⊆ J ∧ Q ⊆ J ∧ Disjoint P Q ∧ 0 ∈ P ∪ Q ∧
      (∀ j ∈ P ∪ Q, j ≤ l ∧ b j ≠ 0) ∧
      (∀ j ∈ J, (if j ∈ P then (1:ℚ) else if j ∈ Q then -1 else 0) = b j) ∧
      (∑ j ∈ P, L j) = ∑ j ∈ Q, L j := by
  intro J
  let P := J.filter fun j => b j=1
  let Q := J.filter fun j => b j= -1
  have e : ∀ j, j ∈ P ∪ Q ↔ j ∈ J ∧ (b j=1 ∨ b j= -1) := by
    intro j
    simp only [P,Q,mem_union,mem_filter]
    tauto
  refine ⟨P,Q,filter_subset _ _,filter_subset _ _,disjoint_left.mpr ?_,
    (e 0).mpr ⟨mem_range.mpr (by omega),(sb 0 (Nat.zero_le _)).resolve_left cb⟩,?_,?_,?_⟩
  · intro j u v
    have z : (1:ℚ)= -1 := (mem_filter.mp u).2.symm.trans (mem_filter.mp v).2
    norm_num at z
  · intro j hj
    obtain ⟨u,v⟩ := (e j).mp hj
    have w := mem_range.mp u
    exact ⟨by omega,by rcases v with v|v <;> rw [v] <;> norm_num⟩
  · intro j hj
    have w := mem_range.mp hj
    rcases sb j (by omega) with z|z|z <;> norm_num [P,Q,hj,z]
  apply sub_eq_zero.mp
  unfold P Q
  rw [sum_filter,sum_filter,←sum_sub_distrib]
  apply Eq.trans _ zero
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rcases sb j (by omega) with z|z|z <;> norm_num [z]

lemma edge_support {M : ℕ} (ha : ∀ i ≤ k, a (k-i)= -a i)
    (u : ∀ i ∈ range ((k+1)/2), a i ≠ 0 → i ≤ M) :
    ∀ i ≤ k, a i ≠ 0 → i ≤ M ∨ k-i ≤ M := by
  intro i hi ne
  rcases Nat.lt_trichotomy (2*i) k with h|h|h
  · exact Or.inl (u i (mem_range.mpr (by omega)) ne)
  · have t := ha i hi
    rw [show k-i=i by omega] at t
    exact (ne (by linarith)).elim
  exact Or.inr (u (k-i) (mem_range.mpr (by omega)) (by rw [ha i hi];exact neg_ne_zero.mpr ne))

lemma trimmed (bound : H1) (angle : H2) (thin : H3) (distinctSums : H4)
    (hk : 0<k) (hl : 0<l)
    (sa : ∀ i ≤ k, a i=0 ∨ a i=1 ∨ a i= -1)
    (sb : ∀ j ≤ l, b j=0 ∨ b j=1 ∨ b j= -1)
    (ha : ∀ i ≤ k, a (k-i)= -a i) (hb : ∀ j ≤ l, b (l-j)= -b j)
    (ca : a 0 ≠ 0) (cb : b 0 ≠ 0)
    (sep : x+x+k=y+y+l → ∀ i ≤ k, ∀ j ≤ l, x+i=y+j → a i=0 ∨ b j=0) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) ≠ 0 := by
  intro F h
  obtain ⟨u,v⟩ := bound k l x y a b sa sb ha hb ca cb h
  have t := (fold_first ha hb x y).symm.trans h
  have f := (mul_eq_zero.mp t).resolve_left (by norm_num)
  have cond := residual hk hl sa sb hb ca cb x y f
  let L := fun j => ∑ i ∈ range ((k+1)/2), a i * F k x i * F l y j *
    (F (k+l) (x+y) (i+j) - F (k+l) (x+y) (i+(l-j)))
  have z : (∑ j ∈ range ((l+1)/2), b j * L j) = 0 := (project hb a k x y).symm.trans f
  obtain ⟨P,Q,us,vs,dis,o,bn,back,eq⟩ := subsets sb cb hl L z
  obtain ⟨ox,oy,t₁⟩ := angle k l x y a b sa sb ha hb ca cb h
  refine distinctSums k l x y a hk hl u v ox oy cond ca ?_ P Q us vs dis o ?_ ?_ ?_ ?_ eq
  · intro i hi
    rw [mem_range] at hi
    exact sa i (by omega)
  · intro e i hi j hj d
    rw [mem_range] at hi
    exact (sep e i (by omega) j (bn j hj).1 d).resolve_right (bn j hj).2
  · let q := ((x:ℚ)+y)/(x+y+k+l:ℚ)
    have e : (∑ j ∈ range ((l+1)/2), (if j ∈ P then (1:ℚ) else if j ∈ Q then -1 else 0) *
        ((y:ℚ)/(y+l)*q)^j) = ∑ j ∈ range ((l+1)/2), b j * ((y:ℚ)/(y+l)*q)^j :=
      sum_congr rfl fun j hj => by rw [back j hj]
    dsimp only
    unfold q at e
    rw [e]
    exact t₁
  · intro M mw a₁ b₁
    exact thin k l x y a b sa sb ha hb ca cb h M mw (edge_support ha a₁)
      (edge_support hb fun j hj ne => b₁ j hj (by dsimp only;rw [back j hj];exact ne))
  intro m _ km lm
  obtain ⟨z,hz⟩ := corner_triangle (by omega : m < (k+1)/2) (by omega : m < l+1)
    (outside sa sb hb x y m km) f
  refine ⟨z,Eq.trans ?_ hz⟩
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [←back j (mem_range.mpr (by omega))]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_462058_R2_H2_R1_H2_R1.H2 := by
  intro bound angle thin distinctSums r s a b sa sb ha hb sep na nb W h
  obtain ⟨x,k,hr,hk,ca,ua⟩ := first_site ha na
  obtain ⟨y,l,hs,hl,cb,ub⟩ := first_site hb nb
  have e := zero_shift hr hs ua ub h
  refine trimmed (a:=fun i => a (x+i)) (b:=fun j => b (y+j)) (x:=x) (y:=y)
    bound angle thin distinctSums hk hl ?_ ?_ ?_ ?_ ca cb ?_ e
  · intro i hi
    exact sa (x+i) (by omega)
  · intro j hj
    exact sb (y+j) (by omega)
  · intro i hi
    rw [show x+(k-i)=r-(x+i) by omega]
    exact ha _ (by omega)
  · intro j hj
    rw [show y+(l-j)=s-(y+j) by omega]
    exact hb _ (by omega)
  intro t i hi j hj d
  rw [←d]
  exact sep (by omega) (x+i) (by omega)

end OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1
