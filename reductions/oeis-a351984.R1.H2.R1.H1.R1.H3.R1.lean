import OMAReductions.R_oeis_a351984_R1_H2_R1_H1_R1

-- Reduction oeis-a351984.R1.H2.R1.H1.R1.H3.R1 of step oeis-a351984.R1.H2.R1.H1.R1.H3
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a351984_R1_H2_R1_H1_R1_H3_R1

/- Connectedness for symmetric binary inverse-score maximizers.
Stefano Spezia, https://oeis.org/A351984, see also A005312.
Based on our determinant restriction and diagonal toggle test in
https://github.com/lefttosolve2/open-math-agents/pull/390227.
Credit: @Aranduil for existence and the orbit reduction, @PaulClark4AWC
for the integer comparison and parametrizations at small orders.

Writing M(n) for the largest score at order n, we prove
  M(n+1) ≥ M(n)+2   for n ≥ 1,
  M(n+2) ≥ 3 M(n)/2 + 2,
  M(n+m) > M(n)+M(m)   for all positive n,m.
In particular no maximizer is a direct sum. The two colors of a cut
in its bipartite support must agree at corresponding row and column
indices by the diagonal inequality. This rules out even independent
row and column permutations into block diagonal form (done134).

H2 retains the unresolved classification among connected supports.
The converse reverse134 checks that it is necessary too. -/
open Finset
open OMA.S_oeis_a351984
open OMA.R_oeis_a351984_R1 (det_eq score_eq admissible_iff)
open OMA.R_oeis_a351984_R1_H2_R1 (exists_maximizer)
open OMA.R_oeis_a351984_R1_H2_R1_H1_R1 (cert127 restricted127 diagonal127 final127)

theorem pack134 {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (size : Fintype.card ι = k) (B : Matrix ι ι Bool) (Y : Matrix ι ι ℝ)
    (sym : ∀ i j, B i j = B j i)
    (mul : (B.map (fun x => if x then (1:ℝ) else 0)) * Y = 1) :
    ∃ C : BinaryMatrix k, Admissible C ∧ score C = ∑ i, ∑ j, (Y i j)^2 := by
  let e : Fin k ≃ ι := (Fintype.equivFinOfCardEq size).symm
  let C := B.submatrix e e
  have eq : realMatrix C = (B.map (fun x => if x then (1:ℝ) else 0)).submatrix e e := rfl
  have pr : realMatrix C * Y.submatrix e e = 1 := by
    rw [eq,Matrix.submatrix_mul_equiv,mul,Matrix.submatrix_one_equiv]
  refine ⟨C,⟨fun i j => sym (e i) (e j),Matrix.det_ne_zero_of_right_inverse pr⟩,?_⟩
  unfold score
  rw [Matrix.inv_eq_right_inv pr]
  simp only [Matrix.submatrix_apply]
  calc
    _ = ∑ i : Fin k, ∑ j : ι, (Y (e i) j)^2 :=
      sum_congr rfl fun i _ => Equiv.sum_comp e fun j => (Y (e i) j)^2
    _ = _ := Equiv.sum_comp e fun i => ∑ j, (Y i j)^2

theorem pad134 {n k : ℕ} (h : n ≤ k) (A : BinaryMatrix n) (ha : Admissible A) :
    ∃ B : BinaryMatrix k, Admissible B ∧ score A + (↑(k-n:ℕ) : ℝ) = score B := by
  let I : Matrix (Fin (k-n)) (Fin (k-n)) Bool := fun i j => decide (i = j)
  let B := Matrix.fromBlocks A (fun _ _ => false) (fun _ _ => false) I
  let Y := Matrix.fromBlocks (realMatrix A)⁻¹ (0 : Matrix (Fin n) (Fin (k-n)) ℝ) 0 (1 : Matrix (Fin (k-n)) (Fin (k-n)) ℝ)
  have sym : ∀ i j, B i j = B j i := by
    rintro (i|i) (j|j)
    · exact ha.1 i j
    · rfl
    · rfl
    · change decide (i = j) = decide (j = i)
      exact decide_eq_decide.mpr eq_comm
  have eq : B.map (fun x => if x then (1:ℝ) else 0) =
      Matrix.fromBlocks (realMatrix A) (0 : Matrix (Fin n) (Fin (k-n)) ℝ) 0 (1 : Matrix (Fin (k-n)) (Fin (k-n)) ℝ) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · change (if decide (i = j) then (1:ℝ) else 0) = (1 : Matrix (Fin (k-n)) (Fin (k-n)) ℝ) i j
      simp [Matrix.one_apply]
  have mul : (B.map (fun x => if x then (1:ℝ) else 0)) * Y = 1 := by
    rw [eq]
    simp [Y, Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.2), Matrix.fromBlocks_one]
  obtain ⟨C,ad,e⟩ := pack134 (k := k) (by simp [Nat.add_sub_of_le h]) B Y sym mul
  refine ⟨C,ad,?_⟩
  rw [e]
  simp [Y, score, Fintype.sum_sum_type, Matrix.one_apply]

open Matrix in
theorem split134 {n m k : ℕ} (C : BinaryMatrix k) (hc : Admissible C)
    (e : Fin n ⊕ Fin m ≃ Fin k) (zero : ∀ i j, C (e (.inl i)) (e (.inr j)) = false) :
    ∃ A : BinaryMatrix n, ∃ B : BinaryMatrix m,
      Admissible A ∧ Admissible B ∧ score C = score A + score B := by
  let A : BinaryMatrix n := fun i j => C (e (.inl i)) (e (.inl j))
  let B : BinaryMatrix m := fun i j => C (e (.inr i)) (e (.inr j))
  have block : (realMatrix C).submatrix e e =
      fromBlocks (realMatrix A) 0 0 (realMatrix B) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · simp [realMatrix,zero]
    · have h := (hc.1 (e (.inr i)) (e (.inl j))).trans (zero j i)
      simp [realMatrix,h]
    · rfl
  have det := hc.2
  rw [← det_submatrix_equiv_self e,block,det_fromBlocks_zero₂₁] at det
  have da := left_ne_zero_of_mul det
  have db := right_ne_zero_of_mul det
  refine ⟨A,B,⟨fun i j => hc.1 _ _,da⟩,⟨fun i j => hc.1 _ _,db⟩,?_⟩
  have inv : ((realMatrix C)⁻¹).submatrix e e =
      fromBlocks (realMatrix A)⁻¹ 0 0 (realMatrix B)⁻¹ := by
    rw [← inv_submatrix_equiv,block]
    apply Matrix.inv_eq_right_inv
    rw [fromBlocks_multiply]
    simp [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr da),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr db),fromBlocks_one]
  calc
    score C = ∑ i, ∑ j, (((realMatrix C)⁻¹).submatrix e e i j)^2 := by
      unfold score
      rw [← e.sum_comp]
      exact sum_congr rfl fun i _ => (e.sum_comp fun j => ((realMatrix C)⁻¹ (e i) j)^2).symm
    _ = score A + score B := by
      rw [inv]
      simp [Fintype.sum_sum_type,score]

set_option maxHeartbeats 2400000 in
theorem win4_127 :
    ∃ A : BinaryMatrix 4, Admissible A ∧ score A = (16:ℕ) := by
  let A : BinaryMatrix 4 :=
    !![true, false, true, false;
       false, true, true, true;
       true, true, false, false;
       false, true, false, true]
  let B : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, -1, 0, 1;
       -1, 1, 1, -1;
       0, 1, 0, -1;
       1, -1, -1, 2]
  refine ⟨A,cert127 A B 16 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

-- The independent-entry parametrization and integer score test follow
-- @PaulClark4AWC's card2 and card3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a351984.R1.lean#L156-L201
theorem tiny134 {n : ℕ} (h : 2 ≤ n) (l : n ≤ 3) (A : BinaryMatrix n)
    (ha : Admissible A) : score A ≤ (if n = 2 then 3 else 7) := by
  obtain ⟨sym,nz⟩ := (admissible_iff A).mp ha
  have cap : (∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j)^2 : ℤ) ≤
      (if n = 2 then 3 else 7) * (A.map Bool.toInt).det^2 := by
    revert nz
    interval_cases n
    · simp [Matrix.det_fin_two,Matrix.adjugate_fin_two,Fin.sum_univ_two,sym 1 0]
      generalize A 0 0 = a, A 0 1 = b, A 1 1 = c
      revert a b c
      decide
    · simp [Matrix.det_fin_three,Matrix.adjugate_fin_three,Fin.sum_univ_three,
        sym 1 0,sym 2 0,sym 2 1]
      generalize A 0 0 = a, A 0 1 = b, A 0 2 = c, A 1 1 = d, A 1 2 = e, A 2 2 = f
      revert a b c d e f
      decide
  rw [score_eq,div_le_iff₀ (by positivity)]
  split <;> rename_i eq
  · rw [if_pos eq] at cap
    exact_mod_cast cap
  · rw [if_neg eq] at cap
    exact_mod_cast cap

theorem average134 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : Fin n → Bool, (∑ i, ∑ j, (X i j)^2) ≤
      4 * ∑ i, (∑ j, X i j * (if v j then (1:ℝ) else 0))^2 := by
  -- With previously chosen columns contributing y, F is four times
  -- the expected squared norm when the columns in s receive fair bits.
  let F := fun (s : Finset (Fin n)) (y : Fin n → ℝ) =>
    ∑ i, ((∑ j ∈ s, (X i j)^2) + (2*y i + ∑ j ∈ s, X i j)^2)
  have aux (s : Finset (Fin n)) (y : Fin n → ℝ) :
      ∃ v : Fin n → Bool, F s y ≤
        4 * ∑ i, (y i + ∑ j ∈ s, X i j * (if v j then (1:ℝ) else 0))^2 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      refine ⟨fun _ => false, ?_⟩
      norm_num [F, mul_pow, mul_sum]
    | @insert j s hj ih =>
      let z := fun (b : Bool) (i : Fin n) => y i + X i j * (if b then (1:ℝ) else 0)
      have split : 2 * F (insert j s) y = F s (z false) + F s (z true) := by
        unfold F
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [sum_insert hj, z, Bool.false_eq_true, if_false, if_true]
        ring
      obtain ⟨b,hb⟩ : ∃ b : Bool, F (insert j s) y ≤ F s (z b) := by
        rcases le_total (F s (z true)) (F s (z false)) with le | le
        · exact ⟨false, by linarith⟩
        · exact ⟨true, by linarith⟩
      obtain ⟨v,hv⟩ := ih (z b)
      refine ⟨Function.update v j b, hb.trans (hv.trans_eq ?_)⟩
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have same : (∑ l ∈ s, X i l * (if Function.update v j b l then (1:ℝ) else 0)) =
          ∑ l ∈ s, X i l * (if v l then (1:ℝ) else 0) := by
        refine sum_congr rfl fun l hl => ?_
        have ne : l ≠ j := by rintro rfl; exact hj hl
        rw [Function.update_of_ne ne]
      rw [sum_insert hj, Function.update_self, same]
      simp only [z, add_assoc]
  obtain ⟨v,hv⟩ := aux univ (fun _ => 0)
  simp only [F, zero_add] at hv
  exact ⟨v,(sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)).trans hv⟩

-- Add a vertex with incidence vector v, and attach a single leaf to it.
theorem leaf134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) (v : Fin n → Bool) :
    ∃ B : BinaryMatrix (n+2), Admissible B ∧
      score A + 2 * (∑ i, (∑ j, ((realMatrix A)⁻¹) i j *
        (if v j then (1:ℝ) else 0))^2) + 2 ≤ score B := by
  let X := (realMatrix A)⁻¹
  let u := fun j => if v j then (1:ℝ) else 0
  let w := X.mulVec u
  let z := ∑ j, u j * w j
  have inv : realMatrix A * X = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.2)
  have xs : X.IsSymm := by
    apply Matrix.IsSymm.inv
    ext i j
    simp only [Matrix.transpose_apply,realMatrix,ha.1 j i]
  have xrow (i j : Fin n) : (∑ k, realMatrix A i k * X k j) = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply,inv,Matrix.one_apply]
  have wrow (i : Fin n) : (∑ j, realMatrix A i j * w j) = u i := by
    change (realMatrix A).mulVec (X.mulVec u) i = u i
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have wcol (i : Fin n) : (∑ j, u j * X j i) = w i := by
    refine sum_congr rfl fun j _ => ?_
    exact (mul_comm _ _).trans (congrArg (· * u j) (xs.apply i j))
  -- The new vertex is indexed by false and the leaf by true.
  let B : Matrix (Fin n ⊕ Bool) (Fin n ⊕ Bool) Bool := Matrix.fromBlocks A
    (Matrix.of fun i b => if b then false else v i)
    (Matrix.of fun b i => if b then false else v i)
    (Matrix.of fun b c => if b = c then false else true)
  let Y : Matrix (Fin n ⊕ Bool) (Fin n ⊕ Bool) ℝ := Matrix.fromBlocks X
    (Matrix.of fun i b => if b then -w i else 0)
    (Matrix.of fun b i => if b then -w i else 0)
    (Matrix.of fun b c => if b = c then (if b then z else 0) else 1)
  have sym (i j) : B i j = B j i := by
    rcases i with i|i <;> rcases j with j|j
    · exact ha.1 i j
    · rfl
    · rfl
    · cases i <;> cases j <;> rfl
  have neg (b : Bool) (x : ℝ) :
      (if b then -x else 0) = -(if b then x else 0) := by cases b <;> simp
  have mul : (B.map (fun x => if x then (1:ℝ) else 0)) * Y = 1 := by
    ext i j
    rcases i with i|(_|_) <;> rcases j with j|(_|_) <;>
      simp [B,Y,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_sum_type]
    · simpa [realMatrix] using! xrow i j
    · simp only [neg,sum_neg_distrib,neg_add_eq_zero]
      simpa [realMatrix,u] using wrow i
    · rw [← sub_eq_add_neg,sub_eq_zero]
      simpa [u] using wcol j
    · simp only [neg,sum_neg_distrib,neg_add_eq_zero]
      simp [z,u]
  obtain ⟨C,hC,eq⟩ := pack134 (k := n+2) (by simp) B Y sym mul
  refine ⟨C,hC,?_⟩
  change (∑ i, ∑ j, (X i j)^2) + 2 * (∑ i, (w i)^2) + 2 ≤ score C
  rw [eq]
  simp [Y,Fintype.sum_sum_type,sum_add_distrib]
  linarith only [sq_nonneg z]

-- Duplicate row and column i, complementing only the new diagonal entry.
theorem clone134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) (i : Fin n) :
    ∃ B : BinaryMatrix (n+1), Admissible B ∧
      score B = score A + 4 + 2 * (if A i i then (-1:ℝ) else 1) * ((realMatrix A)⁻¹) i i := by
  let P := realMatrix A
  let X := P⁻¹
  let s := if A i i then (-1:ℝ) else 1
  let d := if !(A i i) then (1:ℝ) else 0
  have sq : s^2 = 1 := by unfold s; split <;> norm_num
  have unit : (d - P i i)*s = 1 := by
    cases e : A i i <;> norm_num [d,s,P,realMatrix,e]
  have inv : P * X = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.2)
  have xrow (j k : Fin n) : (∑ l, P j l * X l k) = if j = k then 1 else 0 := by
    rw [← Matrix.mul_apply,inv,Matrix.one_apply]
  let B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) Bool := Matrix.fromBlocks A
    (Matrix.of fun j _ => A j i) (Matrix.of fun _ j => A i j) (Matrix.of fun _ _ => !(A i i))
  let Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.fromBlocks
    (Matrix.of fun j k => X j k + if j=i then (if k=i then s else 0) else 0)
    (Matrix.of fun j _ => if j=i then -s else 0)
    (Matrix.of fun _ j => if j=i then -s else 0)
    (Matrix.of fun _ _ => s)
  have sym (j k) : B j k = B k j := by
    rcases j with j|j <;> rcases k with k|k
    · exact ha.1 j k
    · exact ha.1 j i
    · exact ha.1 i k
    · rfl
  have mul : (B.map (fun x => if x then (1:ℝ) else 0)) * Y = 1 := by
    have mapped : B.map (fun x => if x then (1:ℝ) else 0) =
        Matrix.fromBlocks P (Matrix.of fun j _ => P j i)
          (Matrix.of fun _ j => P i j) (Matrix.of fun _ _ => d) := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> rfl
    rw [mapped]
    ext j k
    rcases j with j|j <;> rcases k with k|k <;>
      simp [Y,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_sum_type,mul_add,
        sum_add_distrib,mul_ite,xrow]
    · by_cases e : k = i <;> simp [e]
    · by_cases e : k = i
      · subst k
        simp
        linarith only [unit]
      · simp [e,Ne.symm e]
    · linarith only [unit]
  obtain ⟨C,hC,eq⟩ := pack134 (k := n+1) (by simp) B Y sym mul
  refine ⟨C,hC,?_⟩
  have diag (j k : Fin n) :
      (X j k + if j=i then (if k=i then s else 0) else 0)^2 =
      (X j k)^2 + if j=i then (if k=i then 1 + 2*s*X i i else 0) else 0 := by
    by_cases hj : j=i <;> by_cases hk : k=i <;> simp [hj,hk]
    rw [add_sq,sq]
    ring
  change score C = (∑ j, ∑ k, (X j k)^2) + 4 + 2 * s * X i i
  rw [eq]
  simp [Y,Fintype.sum_sum_type,diag,sum_add_distrib,ite_pow,sq]
  ring

open Matrix in
theorem padzero134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) (i : Fin n)
    (hz : A i i = false) :
    ∃ B : BinaryMatrix (n+1), Admissible B ∧ score A + 1 +
      3 * (((realMatrix A)⁻¹) i i)^2 + 2 * ((realMatrix A)⁻¹) i i ≤ score B := by
  let D : BinaryMatrix n := Matrix.of fun j k => if j = i ∧ k = i then true else A j k
  let b : Matrix (Fin n) Unit Bool := Matrix.of fun j _ => decide (j = i)
  let B := fromBlocks D b b.transpose (Matrix.of fun _ _ : Unit => true)
  let T : Matrix (Fin n) Unit ℝ := Matrix.of fun j _ => if j = i then 1 else 0
  let X := (realMatrix A)⁻¹
  let Y := fromBlocks X (-(X*T)) (-(T.transpose*X)) (1 + T.transpose*X*T)
  have sym (j k) : B j k = B k j := by
    rcases j with j|j <;> rcases k with k|k
    · change D j k = D k j
      simp only [D,Matrix.of_apply,and_comm,ha.1 j k]
    · rfl
    · rfl
    · rfl
  have block : B.map (fun x => if x then (1:ℝ) else 0) =
      fromBlocks (realMatrix A + T*T.transpose) T T.transpose 1 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · by_cases hj : j = i <;> by_cases hk : k = i <;>
        simp [B,D,T,realMatrix,Matrix.mul_apply,hj,hk,hz]
    · simp [B,b,T]
    · simp [B,b,T]
    · simp [B]
  have inv : realMatrix A * X = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.2)
  have prod : B.map (fun x => if x then (1:ℝ) else 0) * Y = 1 := by
    unfold Y
    rw [block,fromBlocks_multiply]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,
      ← Matrix.mul_assoc, inv]
    refine Eq.trans ?_ (fromBlocks_one (l := Fin n) (m := Unit))
    congr 1 <;> abel
  obtain ⟨C,hC,eq⟩ := pack134 (k := n+1) (by simp) B Y sym prod
  refine ⟨C,hC,?_⟩
  have total : (∑ j, ∑ k, (Y j k)^2) = score A + (∑ j, (X j i)^2) +
      (∑ k, (X i k)^2) + (1 + X i i)^2 := by
    simp [Y,Fintype.sum_sum_type,sum_add_distrib,Matrix.mul_apply,T]
    unfold score X
    ring
  have row : (X i i)^2 ≤ ∑ j, (X i j)^2 :=
    single_le_sum (f := fun j => (X i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have col : (X i i)^2 ≤ ∑ j, (X j i)^2 :=
    single_le_sum (f := fun j => (X j i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [eq,total]
  change score A + 1 + 3*(X i i)^2 + 2*X i i ≤ _
  linarith

theorem edge134 {n : ℕ} (hn : 0 < n) (A : BinaryMatrix n) (ha : Admissible A)
    (diag : ∀ i, A i i = true) (big : ∀ i, 1 < ((realMatrix A)⁻¹) i i) :
    let X := (realMatrix A)⁻¹
    ∃ i j : Fin n, i ≠ j ∧ A i j = true ∧ 2 ≤ X i i + 2 * X i j + X j j ∧
      1 ≤ ∑ l, X j l * (X i l + X j l) := by
  intro X
  have sym : (realMatrix A).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, realMatrix, ha.1 j i]
  have sx : X.IsSymm := sym.inv
  obtain ⟨i,hi,hmin⟩ := exists_min_image univ (fun i => X i i)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have hi1 : 1 < X i i := big i
  -- In the row of least diagonal entry, the sum over neighbors is negative.
  let N := (univ.erase i).filter fun j => A i j = true
  have total : ∑ j ∈ N, X i j = 1 - X i i := by
    have inv : X * realMatrix A = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.2)
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) inv
    rw [Matrix.mul_apply, ← sum_erase_add _ _ hi, Matrix.one_apply_eq] at e
    have one : realMatrix A i i = 1 := by simp [realMatrix,diag]
    rw [one,mul_one] at e
    apply eq_sub_of_add_eq
    refine Eq.trans ?_ e
    congr 1
    unfold N
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [realMatrix, ha.1 j i]
    split <;> simp
  have nonempty : N.Nonempty := by
    rcases N.eq_empty_or_nonempty with h | h
    · rw [h,sum_empty] at total
      linarith
    · exact h
  obtain ⟨j,hj,lower⟩ : ∃ j ∈ N, 1 - X i i ≤ X i j := by
    by_contra! h
    obtain ⟨j,hj⟩ := nonempty
    have rest : (∑ l ∈ N.erase j, X i l) ≤ 0 := by
      refine sum_nonpos fun l hl => ?_
      exact (h l (mem_of_mem_erase hl)).le.trans (by linarith)
    rw [← sum_erase_add _ _ hj] at total
    linarith [h j hj]
  obtain ⟨old,edge⟩ := mem_filter.mp hj
  have ne : j ≠ i := (mem_erase.mp old).1
  have d : 2 ≤ X i i + 2 * X i j + X j j := by linarith [hmin j (mem_univ j)]
  -- The two coordinates i and j already contribute at least two to the
  -- squared norm of the sum of these rows. Orient the edge accordingly.
  let w := fun l => X i l + X j l
  have wide : 2 ≤ w i + w j := by
    unfold w
    rw [sx.apply i j]
    linarith
  have energy : 2 ≤ ∑ l, (w l)^2 := by
    have part := single_le_sum (f := fun l => (w l)^2) (fun l _ => sq_nonneg _)
      (mem_erase.mpr ⟨ne,mem_univ j⟩)
    rw [← sum_erase_add _ _ hi]
    nlinarith only [part,wide,sq_nonneg (w i - w j),sq_nonneg (w i + w j - 2)]
  have split : (∑ l, X i l * w l) + (∑ l, X j l * w l) = ∑ l, (w l)^2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← add_mul, pow_two]
  by_cases large : 1 ≤ ∑ l, X j l * w l
  · exact ⟨i,j,ne.symm,edge,d,large⟩
  · refine ⟨j,i,ne,(ha.1 j i).trans edge,?_,?_⟩
    · rw [sx.apply i j]
      linarith
    · have h : 1 ≤ ∑ l, X i l * w l := by linarith
      simpa only [w,add_comm (X i _) (X j _)] using h

theorem edgeScore134 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (xs : ∀ i j, X i j = X j i) (i j : Fin n)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (corner : Y (.inl i) (.inl i) = X j j - 1)
    (old : ∀ l m, l ≠ i → m ≠ i → Y (.inl l) (.inl m) = X l m)
    (row : ∀ l, l ≠ i → Y (.inl i) (.inl l) = -X j l)
    (newrow : ∀ l, l ≠ i → Y (.inr ()) (.inl l) = X i l + X j l)
    (off : Y (.inl i) (.inr ()) = 1-X j j-X i j)
    (last : Y (.inr ()) (.inr ()) = X i i + 2*X i j + X j j - 1)
    (ys : ∀ u v, Y u v = Y v u) :
    (∑ u, ∑ v, (Y u v)^2) = (∑ l, ∑ m, (X l m)^2) +
      4*(∑ l, X j l * (X i l + X j l)) + 2*(X j j + X i j - 1)^2 +
      2*(X j j - 1)*(X i i + 2*X i j + X j j - 1) := by
  let U := (univ : Finset (Fin n)).erase i
  -- Isolate row and column i, counting the diagonal just once.
  have split (Z : Fin n → Fin n → ℝ) (sym : ∀ l m, Z l m = Z m l) :
      (∑ l, ∑ m, (Z l m)^2) = (∑ l ∈ U, ∑ m ∈ U, (Z l m)^2) +
        2*(∑ l ∈ U, (Z i l)^2) + (Z i i)^2 := by
    have line (l : Fin n) : (∑ m, (Z l m)^2) = (∑ m ∈ U, (Z l m)^2) + (Z i l)^2 := by
      rw [← sum_erase_add _ _ (mem_univ i),sym l i]
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp_rw [line]
    rw [sum_add_distrib]
    unfold U
    ring
  let Z := fun l m => Y (.inl l) (.inl m)
  have extra : (∑ u, ∑ v, (Y u v)^2) = (∑ l, ∑ m, (Z l m)^2) +
      2*(∑ l, (Y (.inr ()) (.inl l))^2) + (Y (.inr ()) (.inr ()))^2 := by
    simp [Fintype.sum_sum_type,sum_add_distrib,Z,
      show ∀ l, Y (.inl l) (.inr ()) = Y (.inr ()) (.inl l) from fun l => ys _ _]
    ring
  have rest : (∑ l ∈ U, ∑ m ∈ U, (Z l m)^2) = ∑ l ∈ U, ∑ m ∈ U, (X l m)^2 := by
    refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
    unfold Z
    rw [old l m (mem_erase.mp hl).1 (mem_erase.mp hm).1]
  -- Pair the two changed rows before summing over the other columns.
  have pair : 2*(∑ l ∈ U, (Z i l)^2) + 2*(∑ l ∈ U, (Y (.inr ()) (.inl l))^2) =
      2*(∑ l ∈ U, (X i l)^2) + 4*(∑ l ∈ U, X j l * (X i l + X j l)) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have ne := (mem_erase.mp hl).1
    unfold Z
    rw [row l ne,newrow l ne]
    ring
  have addnew := sum_erase_add univ (fun l => (Y (.inr ()) (.inl l))^2) (mem_univ i)
  have addx := sum_erase_add univ (fun l => X j l * (X i l + X j l)) (mem_univ i)
  rw [extra,split Z (fun l m => ys _ _),split X xs,rest,← addnew,← addx,
    show Z i i = X j j - 1 from corner,ys (.inr ()) (.inl i),off,last,xs j i]
  unfold U at pair ⊢
  linarith only [pair]

-- Erase an all-one principal pair, then add a copy of the old i-th
-- column with a new one on the diagonal. The three exceptional rows
-- of the inverse are obtained by changing basis in diag(A,−1).
theorem switch134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A)
    (diag : ∀ i, A i i = true) (i j : Fin n) (ne : i ≠ j) (edge : A i j = true) :
    let X := (realMatrix A)⁻¹
    ∃ B : BinaryMatrix (n+1), Admissible B ∧
      score B = score A + 4*(∑ l, X j l * (X i l + X j l)) +
        2*(X j j + X i j - 1)^2 + 2*(X j j - 1)*(X i i + 2*X i j + X j j - 1) := by
  intro X
  let P := realMatrix A
  have inv : P * X = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.2)
  have xs : ∀ a b, X a b = X b a := by
    have sym : P.IsSymm := by ext a b; simp [P,realMatrix,ha.1 a b]
    exact fun a b => congrArg (fun M => M b a) sym.inv
  let t (a : Fin n) : ℝ := (if a = i then 1 else 0) + (if a = j then 1 else 0)
  let u (a : Fin n) : ℝ := if a = i then 1 else 0
  let w (a : Fin n) := X i a + X j a
  let z := w i + w j - 1
  let V (a : Fin n) := w a - z * u a
  let W (a b : Fin n) := X a b - u a * V b - w a * u b
  let adj (a b : Fin n) := if (a=i ∨ a=j) ∧ (b=i ∨ b=j) then false else A a b
  let B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) Bool := Matrix.fromBlocks (Matrix.of adj)
    (Matrix.of fun a _ => A a i) (Matrix.of fun _ a => A i a) (Matrix.of fun _ _ => true)
  let Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.fromBlocks (Matrix.of W)
    (Matrix.of fun a _ => V a) (Matrix.of fun _ a => V a) (Matrix.of fun _ _ => z)
  have ones : A j i = true := (ha.1 j i).trans edge
  have sym (a b) : B a b = B b a := by
    rcases a with a|a <;> rcases b with b|b
    · change adj a b = adj b a
      simp only [adj,ha.1 a b,and_comm]
    · exact ha.1 a i
    · exact ha.1 i b
    · rfl
  have xrow (a b : Fin n) : (∑ l, P a l * X l b) = if a=b then 1 else 0 := by
    rw [← Matrix.mul_apply,inv,Matrix.one_apply]
  have wrow (a : Fin n) : (∑ l, P a l * w l) = t a := by
    calc
      _ = ∑ l, P a l * (X l i + X l j) :=
        sum_congr rfl fun l _ => by unfold w; rw [xs i l,xs j l]
      _ = _ := by simp only [mul_add,sum_add_distrib,xrow,t]
  have vrow (a : Fin n) : (∑ l, P a l * V l) = t a - P a i * z := by
    simp only [V,mul_sub,sum_sub_distrib,wrow,u,mul_ite,mul_zero,mul_one,sum_ite_eq',
      mem_univ,if_true]
  have ww (a b : Fin n) : (∑ l, P a l * W l b) =
      (if a=b then 1 else 0) - P a i * V b - t a * u b := by
    simp only [W,mul_sub,sum_sub_distrib,xrow,← mul_assoc,← sum_mul,wrow]
    simp [u,mul_ite]
  have tv : (∑ l, t l * V l) = 1 := by
    simp [t,add_mul,ite_mul,sum_add_distrib]
    simp [V,z,u,ne.symm]
    ring
  have tw (b : Fin n) : (∑ l, t l * W l b) = -u b := by
    simp [t,add_mul,ite_mul,sum_add_distrib]
    by_cases h : b = i <;> simp [W, V, z,u,ne.symm,h] <;> unfold w <;> ring
  have ti : t i = 1 := by simp [t,ne]
  have pi : P i i = 1 := by simp [P,realMatrix,diag]
  have mul : (B.map (fun x => if x then (1:ℝ) else 0)) * Y = 1 := by
    have mapped : B.map (fun x => if x then (1:ℝ) else 0) =
        Matrix.fromBlocks (Matrix.of fun a b => P a b - t a * t b)
          (Matrix.of fun a _ => P a i) (Matrix.of fun _ a => P i a) (Matrix.of fun _ _ => 1) := by
      ext (a|a) (b|b)
      · change (if adj a b then (1:ℝ) else 0) = P a b - t a * t b
        by_cases f : a=i ∨ a=j
        · by_cases g : b=i ∨ b=j
          · rcases f with rfl|rfl <;> rcases g with rfl|rfl <;>
              simp [adj,P,realMatrix,edge,ones,diag,t,ne,ne.symm]
          · simp [adj,t,(not_or.mp g).1,(not_or.mp g).2,P,realMatrix]
        · simp [adj,t,(not_or.mp f).1,(not_or.mp f).2,P,realMatrix]
      · rfl
      · rfl
      · rfl
    rw [mapped]
    ext a b
    rcases a with a|a <;> rcases b with b|b <;>
      simp [Y,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_sum_type,sub_mul,mul_assoc,
        sum_sub_distrib,← mul_sum,ww,vrow,tv,tw,ti,pi]
    · simp [u,eq_comm]
  obtain ⟨C,hC,eq⟩ := pack134 (k := n+1) (by simp) B Y sym mul
  refine ⟨C,hC,?_⟩
  rw [eq]
  apply edgeScore134 X xs i j Y
  · change W i i = _
    simp [W,V,z,u,w,xs j i]
    ring
  · intro l m hl hm
    change W l m = _
    simp [W,u,hl,hm]
  · intro l hl
    change W i l = _
    simp [W,V,u,hl,w]
  · intro l hl
    change V l = _
    simp [V,u,hl,w]
  · change V i = _
    simp [V,u,z,w]
    ring
  · change z = _
    unfold z w
    rw [xs j i]
    ring
  · rintro (a|a) (b|b)
    · change W a b = W b a
      unfold W V
      rw [xs a b]
      ring
    · rfl
    · rfl
    · rfl

theorem up134 {n : ℕ} (hn : 0 < n) (A : BinaryMatrix n) (ha : Admissible A) :
    ∃ B : BinaryMatrix (n+1), Admissible B ∧ score A + 2 ≤ score B := by
  let X := (realMatrix A)⁻¹
  by_cases diag : ∀ i, A i i = true
  · by_cases big : ∀ i, 1 < X i i
    · obtain ⟨i,j,ne,edge,lb,ip⟩ := edge134 hn A ha diag big
      obtain ⟨C,hC,eq⟩ := switch134 A ha diag i j ne edge
      refine ⟨C,hC,?_⟩
      rw [eq]
      have hp := mul_nonneg (sub_nonneg.mpr (big j).le)
        (sub_nonneg.mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) lb))
      unfold X at hp
      linarith only [ip,hp,sq_nonneg (((realMatrix A)⁻¹) j j + ((realMatrix A)⁻¹) i j - 1)]
    push Not at big
    obtain ⟨i,h⟩ := big
    obtain ⟨B,hB,eq⟩ := clone134 A ha i
    refine ⟨B,hB,?_⟩
    rw [eq,if_pos (diag i)]
    unfold X at h
    linarith
  push Not at diag
  obtain ⟨i,h⟩ := diag
  have hz : A i i = false := Bool.eq_false_iff.mpr h
  by_cases low : -1 ≤ X i i
  · obtain ⟨B,hB,eq⟩ := clone134 A ha i
    refine ⟨B,hB,?_⟩
    rw [eq,if_neg (by simp [hz])]
    unfold X at low
    linarith
  obtain ⟨B,hB,lb⟩ := padzero134 A ha i hz
  refine ⟨B,hB,le_trans ?_ lb⟩
  unfold X at low
  nlinarith [sq_nonneg (((realMatrix A)⁻¹) i i + 1)]

theorem grow134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) :
    ∃ B : BinaryMatrix (n+2), Admissible B ∧ 3/2*score A + 2 ≤ score B := by
  obtain ⟨v,hv⟩ := average134 (realMatrix A)⁻¹
  obtain ⟨B,hB,lb⟩ := leaf134 A ha v
  refine ⟨B,hB,le_trans ?_ lb⟩
  unfold score
  linarith only [hv]

theorem one134 (B : BinaryMatrix 1) (hb : Admissible B) : score B = 1 := by
  have nz := hb.2
  rw [Matrix.det_fin_one] at nz
  have eq : realMatrix B = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [realMatrix] at nz
    simpa [realMatrix] using nz
  simp [score,eq]

theorem single134 {n : ℕ} (hn : 0 < n) (A : BinaryMatrix n) (B : BinaryMatrix 1)
    (ha : Admissible A) (hb : Admissible B) :
    ∃ C : BinaryMatrix (n+1), Admissible C ∧ score A + score B < score C := by
  obtain ⟨C,hC,h⟩ := up134 hn A ha
  exact ⟨C,hC,by rw [one134 B hb];linarith⟩

theorem ordered134 {n m : ℕ} (A : BinaryMatrix n) (B : BinaryMatrix m)
    (ha : Admissible A) (hb : Admissible B) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (low : score B ≤ score A) :
    ∃ C : BinaryMatrix (n+m), Admissible C ∧ score A + score B < score C := by
  by_cases small : score A + score B < 16
  · obtain ⟨W,hw,w⟩ := win4_127
    obtain ⟨C,hC,e⟩ := pad134 (k := n+m) (by omega) W hw
    refine ⟨C,hC,?_⟩
    norm_num at w
    linarith [Nat.cast_nonneg (α := ℝ) (n+m-4)]
  have high : 8 ≤ score A := by linarith
  obtain ⟨D,hD,d⟩ := grow134 A ha
  by_cases big : 4 ≤ m
  · obtain ⟨W,hw,w⟩ := grow134 D hD
    obtain ⟨C,hC,e⟩ := pad134 (k := n+m) (by omega) W hw
    refine ⟨C,hC,?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) (n+m-(n+2+2))]
  have cap := tiny134 hm (by omega) B hb
  obtain ⟨C,hC,e⟩ := pad134 (k := n+m) (by omega) D hD
  refine ⟨C,hC,?_⟩
  interval_cases m <;> norm_num at cap e <;> linarith

/-- Strict superadditivity at every pair of positive orders. -/
theorem add134 {n m : ℕ} (A : BinaryMatrix n) (B : BinaryMatrix m)
    (ha : Admissible A) (hb : Admissible B) (hn : 0 < n) (hm : 0 < m) :
    ∃ C : BinaryMatrix (n+m), Admissible C ∧ score A + score B < score C := by
  by_cases first : n = 1
  · subst n
    rw [add_comm 1 m,add_comm (score A)]
    exact single134 hm B A hb ha
  by_cases last : m = 1
  · subst m
    exact single134 hn A B ha hb
  rcases le_total (score B) (score A) with l | l
  · exact ordered134 A B ha hb (by omega) (by omega) l
  rw [add_comm n m,add_comm (score A)]
  exact ordered134 B A hb ha (by omega) (by omega) l

theorem connected134 {k : ℕ} (C : BinaryMatrix k) (hc : Maximizer C)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (e : Fin n ⊕ Fin m ≃ Fin k) :
    ∃ i j, C (e (.inl i)) (e (.inr j)) = true := by
  by_contra! h
  obtain ⟨A,B,ha,hb,eq⟩ := split134 C hc.1 e (fun i j => by simpa using h i j)
  obtain ⟨D,hd,d⟩ := add134 A B ha hb hn hm
  have dim : n + m = k := by simpa using Fintype.card_congr e
  subst k
  linarith [hc.2 D hd]

theorem constant134 {n : ℕ} (C : BinaryMatrix n)
    (conn : ∀ a b : ℕ, 0 < a → 0 < b → ∀ e : Fin a ⊕ Fin b ≃ Fin n,
      ∃ i j, C (e (.inl i)) (e (.inr j)) = true)
    (p : Fin n → Bool) (co : ∀ i j, C i j = true → p i = p j) : ∀ i j, p i = p j := by
  intro i j
  by_contra ne
  let L := {x : Fin n // p x = p i}
  let R := {x : Fin n // ¬ p x = p i}
  have lp : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
  have rp : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨⟨j,Ne.symm ne⟩⟩
  let l := (Fintype.equivFin L).symm
  let r := (Fintype.equivFin R).symm
  let e := (Equiv.sumCongr l r).trans (Equiv.sumCompl fun x => p x = p i)
  obtain ⟨x,y,h⟩ := conn _ _ lp rp e
  have eq : p (l x).val = p (r y).val := co _ _ h
  exact (r y).property (eq.symm.trans (l x).property)

theorem colours134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) (p q : Fin n → Bool)
    (co : ∀ i j, A i j = true → p i = q j) :
    ∀ i j, (A.map Bool.toInt).adjugate i j ≠ 0 → q i = p j := by
  let M := A.map Bool.toInt
  let P := Matrix.diagonal fun i => (p i).toInt
  let Q := Matrix.diagonal fun i => (q i).toInt
  have hd : M.det ≠ 0 := ((admissible_iff A).mp ha).2
  have inter : P * M = M * Q := by
    ext i j
    simp only [P, Q, M, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    cases e : A i j with
    | false => simp
    | true => simp [co i j e]
  have rev : M.det • (Q * M.adjugate) = M.det • (M.adjugate * P) := by
    calc
      _ = (M.adjugate * M) * (Q * M.adjugate) := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      _ = M.adjugate * ((M * Q) * M.adjugate) := by simp only [Matrix.mul_assoc]
      _ = (M.adjugate * P) * (M * M.adjugate) := by
        rw [← inter]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  intro i j hn
  have e := congrArg (fun N : Matrix (Fin n) (Fin n) ℤ => N i j) rev
  simp only [Matrix.smul_apply, smul_eq_mul] at e
  have hit := mul_left_cancel₀ hd e
  unfold P Q at hit
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (M.adjugate i j)] at hit
  have eq := mul_right_cancel₀ hn hit
  cases hi : q i <;> cases hj : p j <;> simp [hi,hj] at eq ⊢

theorem mass134 {n : ℕ} (A : BinaryMatrix n) (ha : Admissible A) (i : Fin n) :
    let U := (A.map Bool.toInt).adjugate
    0 < (∑ j, (U j i)^2) * (∑ k, (U i k)^2) := by
  intro U
  let M := A.map Bool.toInt
  have nz : M.det ≠ 0 := ((admissible_iff A).mp ha).2
  have pos (f g : Fin n → ℤ) (eq : M.det = ∑ j, f j * g j) : 0 < ∑ j, (g j)^2 := by
    have ne : ∃ j, g j ≠ 0 := by
      by_contra! h
      exact nz (eq.trans (sum_eq_zero fun j _ => by rw [h j,mul_zero]))
    obtain ⟨j,hj⟩ := ne
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  exact mul_pos
    (pos (fun j => M i j) (fun j => U j i) (M.det_eq_sum_mul_adjugate_row i))
    (pos (fun j => M j i) (fun j => U i j) (M.det_eq_sum_mul_adjugate_col i))

/-- Connected support on two copies of the vertex set. Every choice
of colors agreeing along all edges has only one color. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ A : BinaryMatrix n, Maximizer A →
    ∀ p q : Fin n → Bool, (∀ i j, A i j = true → p i = q j) → ∀ i j, p i = q j

/-- The outstanding orbit comparison, using only matrices with
connected bipartite supports throughout, also as competitors. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let d (A : BinaryMatrix n) := (A.map Bool.toInt).det
    let S (A : BinaryMatrix n) := ∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j)^2
    let good (A : BinaryMatrix n) :=
      (∀ i j, A i j = A j i) ∧ d A ≠ 0 ∧
      (n ≤ 16 → (d A).natAbs < (if n ≤ 14 then 2 else 3)) ∧
      (let U := (A.map Bool.toInt).adjugate
       ∀ i : Fin n,
        let t := if A i i then (-1:ℤ) else 1
        U i i + t*d A = 0 ∨
          (∑ j, (U j i)^2) * (∑ k, (U i k)^2) ≤
            2*(U i i+t*d A)*(∑ j, ∑ k, U j k * U j i * U i k))
    let linked (A : BinaryMatrix n) := ∀ p q : Fin n → Bool,
      (∀ i j, A i j = true → p i = q j) → ∀ i j, p i = q j
    let top (A : BinaryMatrix n) := good A ∧ linked A ∧
      ∀ C : BinaryMatrix n, good C → linked C → S C * (d A)^2 ≤ S A * (d C)^2
    ∀ A B : BinaryMatrix n, top A → top B →
      ∃ p q : Equiv.Perm (Fin n), ∀ i j, B i j = A (p i) (q j)

theorem done134 : H1 := by
  intro n A ma p q co
  let U := (A.map Bool.toInt).adjugate
  let d := (A.map Bool.toInt).det
  have inv : ∀ i j, U i j ≠ 0 → q i = p j := colours134 A ma.1 p q co
  have agree (i : Fin n) : q i = p i := by
    by_contra ne
    have zero : U i i = 0 := Classical.byContradiction fun h => ne (inv i i h)
    have triple : (∑ j, ∑ k, U j k * U j i * U i k) = 0 := by
      refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
      by_contra h
      obtain ⟨prod,r⟩ := mul_ne_zero_iff.mp h
      obtain ⟨l,m⟩ := mul_ne_zero_iff.mp prod
      exact ne ((inv i k r).trans ((inv j k l).symm.trans (inv j i m)))
    have nz : d ≠ 0 := ((admissible_iff A).mp ma.1).2
    have f := diagonal127 n A ma i
    change U i i + (if A i i then (-1:ℤ) else 1)*d = 0 ∨
      (∑ j, (U j i)^2) * (∑ k, (U i k)^2) ≤
        2*(U i i + (if A i i then (-1:ℤ) else 1)*d)*(∑ j, ∑ k, U j k * U j i * U i k) at f
    rcases f with f | f
    · split at f <;> simp [zero,nz] at f
    · rw [triple,mul_zero] at f
      exact (mass134 A ma.1 i).not_ge f
  intro i j
  rw [agree j]
  exact constant134 A (connected134 A ma) p (fun a b h => (co a b h).trans (agree b)) i j

theorem compare134 {n : ℕ} (C A : BinaryMatrix n) (ac : Admissible C) (aa : Admissible A)
    (bound : (∑ i, ∑ j, ((C.map Bool.toInt).adjugate i j)^2) * (A.map Bool.toInt).det^2 ≤
      (∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j)^2) * (C.map Bool.toInt).det^2) :
    score C ≤ score A := by
  have pos (X : BinaryMatrix n) (h : Admissible X) :
      (0:ℝ) < (((X.map Bool.toInt).det:ℤ):ℝ)^2 := by
    rw [← det_eq]
    exact sq_pos_of_ne_zero h.2
  rw [score_eq,score_eq,div_le_div_iff₀ (pos C ac) (pos A aa)]
  exact_mod_cast bound

theorem final134 (connect : H1) (classify : H2) :
    OMA.R_oeis_a351984_R1_H2_R1_H1_R1.H3 := by
  intro n hn d S good top A B ha hb
  obtain ⟨W,mw⟩ := exists_maximizer n
  obtain ⟨sym,nz⟩ := (admissible_iff W).mp mw.1
  have gw : good W := ⟨sym,nz,fun hi => restricted127 n hn hi W mw,diagonal127 n W mw⟩
  have max (C : BinaryMatrix n) (h : top C) : Maximizer C := by
    have ad := (admissible_iff C).mpr ⟨h.1.1,h.1.2.1⟩
    exact ⟨ad,fun D hd => (mw.2 D hd).trans (compare134 W C mw.1 ad (h.2 W gw))⟩
  exact classify n hn A B ⟨ha.1,connect n A (max A ha),fun C hc _ => ha.2 C hc⟩
    ⟨hb.1,connect n B (max B hb),fun C hc _ => hb.2 C hc⟩

/-- The extra cut condition does not lose a single possible optimum. -/
theorem reverse134 (classify : OMA.R_oeis_a351984_R1_H2_R1_H1_R1.H3) : H2 := by
  intro n hn d S good linked top A B ha hb
  obtain ⟨W,mw⟩ := exists_maximizer n
  obtain ⟨sym,nz⟩ := (admissible_iff W).mp mw.1
  have gw : good W := ⟨sym,nz,fun hi => restricted127 n hn hi W mw,diagonal127 n W mw⟩
  have max (C : BinaryMatrix n) (h : top C) : Maximizer C := by
    have ad := (admissible_iff C).mpr ⟨h.1.1,h.1.2.1⟩
    exact ⟨ad,fun D hd => (mw.2 D hd).trans
      (compare134 W C mw.1 ad (h.2.2 W gw (done134 n W mw)))⟩
  exact final127 restricted127 diagonal127 classify n hn A B (max A ha) (max B hb)

theorem main : H1 → H2 → OMA.R_oeis_a351984_R1_H2_R1_H1_R1.H3 := by
  exact final134

end OMA.R_oeis_a351984_R1_H2_R1_H1_R1_H3_R1
