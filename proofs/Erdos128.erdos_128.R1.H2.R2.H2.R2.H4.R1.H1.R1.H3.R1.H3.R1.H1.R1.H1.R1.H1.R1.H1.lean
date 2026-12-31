import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! A weighted-cut bound for the five occupied palette cells. -/

open scoped BigOperators

namespace Erdos128FiveCells

private abbrev Cell := Fin 4 × Bool

private lemma otherColors (a b : Fin 4) (hab : a ≠ b) :
    ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  fin_cases a <;> fin_cases b <;> first
    | exact (hab rfl).elim
    | exact ⟨0, 1, by decide⟩
    | exact ⟨0, 2, by decide⟩
    | exact ⟨0, 3, by decide⟩
    | exact ⟨1, 2, by decide⟩
    | exact ⟨1, 3, by decide⟩
    | exact ⟨2, 3, by decide⟩

private lemma colorSum {M : Type} [AddCommMonoid M] (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (g : Fin 4 → M) :
    ∑ i, g i = g a + g b + g c + g d := by
  classical
  have hs : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  rw [← hs]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
  · ac_rfl
  all_goals simp [hab, hac, had, hbc, hbd, hcd]

private lemma cellSum {M : Type} [AddCommMonoid M] (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g : Cell → M) (hz : ∀ i, i.2 = true → i.1 ≠ b → g i = 0) :
    ∑ i, g i = g (a, false) + g (b, true) + g (b, false) + g (c, false) + g (d, false) := by
  rw [Fintype.sum_prod_type, colorSum a b c d hab hac had hbc hbd hcd]
  simp [hz (a, true) rfl hab, hz (c, true) rfl hbc.symm,
    hz (d, true) rfl hbd.symm, add_assoc]

private lemma residualSum {M : Type} [AddCommMonoid M] (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (g : Cell → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Cell => i.1 ≠ a ∧ i.2 = false), g i) =
      g (b, false) + g (c, false) + g (d, false) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, colorSum a b c d hab hac had hbc hbd hcd]
  simp [hab.symm, hac.symm, had.symm]

private def cutEdges (x y z t u v w j k : ℚ) (p q r s f : ℚ) : ℚ :=
  x*p*q + y*p*r + z*p*s + t*p*f + u*q*s + v*q*f + w*r*s + j*r*f + k*s*f

-- The masses in the arithmetic lemma are scaled by the total order.
private def NumericalBound : Prop :=
    ∀ (N a b c d f x y z t u v w j k : ℚ),
    ∀ (_hN : 0 < N) (_pa : 0 ≤ a) (_pb : 0 ≤ b) (_pc : 0 ≤ c) (_pd : 0 ≤ d) (_pf : 0 ≤ f)
    (_px : 0 ≤ x) (_py : 0 ≤ y) (_pz : 0 ≤ z) (_pt : 0 ≤ t)
    (_pu : 0 ≤ u) (_pv : 0 ≤ v) (_pw : 0 ≤ w) (_pj : 0 ≤ j) (_pk : 0 ≤ k)
    (_hsum : a+b+c+d+f = N) (_ha : a ≤ b) (_hmin : 41*N ≤ 250*a)
    (_hslo : 4*N ≤ 9*(a+b)) (_hshi : 2*(a+b) ≤ N) (_hord : d ≤ f)
    (_hc : 8*(b+c) ≤ 3*N) (_hf : 8*f ≤ 3*N)
    (_helo : N ≤ 9*(x+y+z+t+u+v+w+j+k))
    (_hehi : 4*(x+y+z+t+u+v+w+j+k) ≤ a+b)
    (_hrlo : N ≤ 50*(w+j+k)) (_hrhi : 1000*(w+j+k) ≤ 47*N)
    (_hrow0 : 1000*(x+y+z+t) ≤ 312*a) (_hrow1 : 1000*(x+u+v) ≤ 312*b)
    (_hrow2 : 1000*(y+w+j) ≤ 312*c) (_hrow3 : 1000*(z+u+w+k) ≤ 312*d)
    (_hrow4 : 1000*(t+v+j+k) ≤ 312*f)
    (_hn0 : ∀ s h : ℚ, a+b ≤ s*N → x+y+z+t ≤ (s-2*h)*a+h^2*N)
    (_hn1 : ∀ s h : ℚ, a+b ≤ s*N → x+u+v ≤ (s-2*h)*a+h^2*N)
    (_hcap : ∀ (q : ℚ),
      (a ≤ q*N → x ≤ q*b ∧ y ≤ q*c ∧ z ≤ q*d ∧ t ≤ q*f) ∧
      (b ≤ q*N → x ≤ q*a ∧ u ≤ q*d ∧ v ≤ q*f) ∧
      (c ≤ q*N → y ≤ q*a ∧ w ≤ q*d ∧ j ≤ q*f) ∧
      (d ≤ q*N → z ≤ q*a ∧ u ≤ q*b ∧ w ≤ q*c ∧ k ≤ q*f) ∧
      (f ≤ q*N → t ≤ q*a ∧ v ≤ q*b ∧ j ≤ q*c ∧ k ≤ q*d))
    (_hcut : ∀ p q r s g : ℚ,
      0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      0 ≤ s → s ≤ 1 → 0 ≤ g → g ≤ 1 →
      N / 2 ≤ p*a+q*b+r*c+s*d+g*f →
      N < 50 * cutEdges x y z t u v w j k p q r s g) ,
    N < 75*x

private lemma castRow (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (edges : Cell → Cell → ℕ) (ez : ∀ i j, j.2 = true → j.1 ≠ b → edges i j = 0)
    (i : Cell) :
    ((∑ j, edges i j : ℕ) : ℚ) =
      edges i (a, false) + (edges i (b, true) : ℚ) + edges i (b, false) +
        edges i (c, false) + edges i (d, false) := by
  rw [cellSum a b c d hab hac had hbc hbd hcd (edges i) (ez i)]
  push_cast
  rfl

end Erdos128FiveCells

namespace Erdos128FiveCells

private abbrev Form (n : ℕ) := Fin n → ℤ

private def evaluate {n : ℕ} (r : Form n) (v : Fin n → ℚ) : ℚ :=
  ∑ i, (r i : ℚ) * v i

@[local simp] private lemma entry5_2 {α : Type} (a0 a1 a2 a3 a4 : α) :
    ![a0,a1,a2,a3,a4] 2 = a2 := rfl

@[local simp] private lemma entry5_3 {α : Type} (a0 a1 a2 a3 a4 : α) :
    ![a0,a1,a2,a3,a4] 3 = a3 := rfl

@[local simp] private lemma entry5_4 {α : Type} (a0 a1 a2 a3 a4 : α) :
    ![a0,a1,a2,a3,a4] 4 = a4 := rfl

@[local simp] private lemma entry8_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 2 = a2 := rfl

@[local simp] private lemma entry8_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 3 = a3 := rfl

@[local simp] private lemma entry8_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 4 = a4 := rfl

@[local simp] private lemma entry8_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 5 = a5 := rfl

@[local simp] private lemma entry8_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 6 = a6 := rfl

@[local simp] private lemma entry8_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7] 7 = a7 := rfl

@[local simp] private lemma entry15_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 2 = a2 := rfl

@[local simp] private lemma entry15_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 3 = a3 := rfl

@[local simp] private lemma entry15_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 4 = a4 := rfl

@[local simp] private lemma entry15_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 5 = a5 := rfl

@[local simp] private lemma entry15_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 6 = a6 := rfl

@[local simp] private lemma entry15_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 7 = a7 := rfl

@[local simp] private lemma entry15_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 8 = a8 := rfl

@[local simp] private lemma entry15_9 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 9 = a9 := rfl

@[local simp] private lemma entry15_10 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 10 = a10 := rfl

@[local simp] private lemma entry15_11 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 11 = a11 := rfl

@[local simp] private lemma entry15_12 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 12 = a12 := rfl

@[local simp] private lemma entry15_13 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 13 = a13 := rfl

@[local simp] private lemma entry15_14 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α) :
    ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14] 14 = a14 := rfl

private lemma eval5 (r : Form 5) (v : Fin 5 → ℚ) :
    evaluate r v =
      (r 0 : ℚ) * v 0 +
      (r 1 : ℚ) * v 1 +
      (r 2 : ℚ) * v 2 +
      (r 3 : ℚ) * v 3 +
      (r 4 : ℚ) * v 4 := by
  simp [evaluate, Fin.sum_univ_succ, add_assoc]

private lemma eval15 (r : Form 15) (v : Fin 15 → ℚ) :
    evaluate r v =
      (r 0 : ℚ) * v 0 +
      (r 1 : ℚ) * v 1 +
      (r 2 : ℚ) * v 2 +
      (r 3 : ℚ) * v 3 +
      (r 4 : ℚ) * v 4 +
      (r 5 : ℚ) * v 5 +
      (r 6 : ℚ) * v 6 +
      (r 7 : ℚ) * v 7 +
      (r 8 : ℚ) * v 8 +
      (r 9 : ℚ) * v 9 +
      (r 10 : ℚ) * v 10 +
      (r 11 : ℚ) * v 11 +
      (r 12 : ℚ) * v 12 +
      (r 13 : ℚ) * v 13 +
      (r 14 : ℚ) * v 14 := by
  simp [evaluate, Fin.sum_univ_succ, add_assoc]

private def total {n : ℕ} (rs : List (ℕ × Form n)) : Form n :=
  fun i => (rs.map fun (w, r) => (w : ℤ) * r i).sum

private lemma total_valid {n : ℕ} (rs : List (ℕ × Form n)) (v : Fin n → ℚ)
    (hv : ∀ wr ∈ rs, 0 ≤ evaluate wr.2 v) : 0 ≤ evaluate (total rs) v := by
  induction rs with
  | nil => simp [evaluate, total]
  | cons wr rs ih =>
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℚ) wr.1) (hv wr (by simp))
    have ht := ih (fun w h => hv w (by simp [h]))
    simpa only [evaluate, total, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      using add_nonneg hp ht

private lemma evaluate_mono {n : ℕ} (r s : Form n) (v : Fin n → ℚ)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, r i ≤ s i) : evaluate r v ≤ evaluate s v :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hv i)

private def D : ℤ := 90000000000
private def K : ℤ := 900000
private def L : ℤ := 100000

-- The four independent size coordinates are a+b, a, c, and d.
private abbrev Box := Fin 8 → ℤ

private def boundary (b : Box) (i : Fin 12) : Form 5 :=
  match i.val with
  | 0 => ![b 0,-K,0,0,0]
  | 1 => ![b 1,0,-K,0,0]
  | 2 => ![b 2,0,0,-K,0]
  | 3 => ![b 3,0,0,0,-K]
  | 4 => ![-b 4,K,0,0,0]
  | 5 => ![-b 5,0,K,0,0]
  | 6 => ![-b 6,0,0,K,0]
  | 7 => ![-b 7,0,0,0,K]
  | 8 => ![0,K,-2*K,0,0]
  | 9 => ![337500,-K,K,-K,0]
  | 10 => ![K,-K,0,-K,-2*K]
  | _ => ![-562500,K,0,K,K]

private def massPoint (v : Fin 15 → ℚ) : Fin 5 → ℚ :=
  ![v 0, v 1 + v 2, v 1, v 3, v 4]

private def sizesAgree (v : Fin 15 → ℚ) : Prop :=
  v 1 + v 2 + v 3 + v 4 + v 5 = v 0

private def boxValid (b : Box) (v : Fin 15 → ℚ) : Prop :=
  ∀ i, 0 ≤ evaluate (boundary b i) (massPoint v)

private def raiseLower (b : Box) (i : Fin 4) (q : ℤ) : Box :=
  fun j => if j.val = i.val + 4 then q else b j

private def lowerUpper (b : Box) (i : Fin 4) (q : ℤ) : Box :=
  fun j => if j.val = i.val then q else b j

private lemma boundary_box (b : Box) (i : Fin 4) (v : Fin 15 → ℚ) :
    evaluate (boundary b (Fin.castLE (by decide) i)) (massPoint v) =
      (b (Fin.castLE (by decide) i) : ℚ) * v 0 - (K : ℚ) * massPoint v i.succ ∧
    evaluate (boundary b ⟨i.val + 4, by omega⟩) (massPoint v) =
      (K : ℚ) * massPoint v i.succ - (b ⟨i.val + 4, by omega⟩ : ℚ) * v 0 := by
  fin_cases i <;> constructor
  · change evaluate (boundary b 0) (massPoint v) =
      (b 0 : ℚ) * v 0 - (K : ℚ) * massPoint v 1
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 4) (massPoint v) =
      (K : ℚ) * massPoint v 1 - (b 4 : ℚ) * v 0
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 1) (massPoint v) =
      (b 1 : ℚ) * v 0 - (K : ℚ) * massPoint v 2
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 5) (massPoint v) =
      (K : ℚ) * massPoint v 2 - (b 5 : ℚ) * v 0
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 2) (massPoint v) =
      (b 2 : ℚ) * v 0 - (K : ℚ) * massPoint v 3
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 6) (massPoint v) =
      (K : ℚ) * massPoint v 3 - (b 6 : ℚ) * v 0
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 3) (massPoint v) =
      (b 3 : ℚ) * v 0 - (K : ℚ) * massPoint v 4
    norm_num [boundary, eval5, massPoint, K] <;> ring
  · change evaluate (boundary b 7) (massPoint v) =
      (K : ℚ) * massPoint v 4 - (b 7 : ℚ) * v 0
    norm_num [boundary, eval5, massPoint, K] <;> ring

private lemma box_split (b : Box) (v : Fin 15 → ℚ) (h : boxValid b v) (i : Fin 4) (q : ℤ) :
    boxValid (lowerUpper b i q) v ∨ boxValid (raiseLower b i q) v := by
  rcases le_total ((K : ℚ) * massPoint v i.succ) ((q : ℚ) * v 0) with hl | hr
  · left
    intro j
    by_cases hj : j.val = i.val
    · have he : j = (Fin.castLE (by decide) i) := Fin.ext hj
      rw [he, (boundary_box _ _ _).1]
      simpa [lowerUpper] using sub_nonneg.mpr hl
    · have he : boundary (lowerUpper b i q) j = boundary b j := by
        fin_cases j <;> simp_all [boundary, lowerUpper]
      simpa only [he] using h j
  · right
    intro j
    by_cases hj : j.val = i.val + 4
    · have he : j = ⟨i.val + 4, by omega⟩ := Fin.ext hj
      rw [he, (boundary_box _ _ _).2]
      simpa [raiseLower] using sub_nonneg.mpr hr
    · have he : boundary (raiseLower b i q) j = boundary b j := by
        fin_cases j <;> simp_all [boundary, raiseLower]
      simpa only [he] using h j

private def fixed (b : Box) : Box := ![b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7]

private lemma fixed_eq (b : Box) : fixed b = b := by
  funext j
  fin_cases j <;> rfl

private lemma split_fixed (b : Box) (v : Fin 15 → ℚ) (h : boxValid b v) (i : Fin 4) (q : ℤ) :
    boxValid (fixed (lowerUpper b i q)) v ∨ boxValid (fixed (raiseLower b i q)) v := by
  simpa only [fixed_eq] using box_split b v h i q

private def edgeForm (p q r s f : ℤ) : Form 15 :=
  ![-20000,0,0,0,0,0,p*q,p*r,p*s,p*f,q*s,q*f,r*s,r*f,s*f]

private def massForm (p q r s f : ℤ) : Form 5 :=
  ![2*f-1000,2*(q-f),2*(p-q),2*(r-f),2*(s-f)]

private def neighborForm (side : Bool) (s z : ℤ) : Form 15 :=
  ![9*z*z, (s-18*z)*L, 0,0,0,0,-D,
    (if side then 0 else -D), (if side then 0 else -D), (if side then 0 else -D),
    (if side then -D else 0), (if side then -D else 0),0,0,0]

private def capMass (q : ℤ) : Form 5 := ![q-1000,1000,0,1000,1000]

private def capRow (q : ℤ) : Form 15 := ![0,0,0,q,0,0,0,0,0,0,0,0,0,-1000,0]

private def extendMass (r : Form 5) : Form 15 :=
  ![r 0,r 1+r 2,r 1,r 3,r 4,0,0,0,0,0,0,0,0,0,0]

private lemma evaluate_extend (r : Form 5) (v : Fin 15 → ℚ) :
    evaluate (extendMass r) v = evaluate r (massPoint v) := by
  simp [eval5, eval15, extendMass, massPoint]
  ring

private def constant (i : ℕ) : Form 15 :=
  match i with
  | 0 => ![1,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0]
  | 1 => ![-1,1,1,1,1,1,0,0,0,0,0,0,0,0,0]
  | 2 => ![0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0]
  | 3 => ![-41,250,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 4 => ![-4,9,9,0,0,0,0,0,0,0,0,0,0,0,0]
  | 5 => ![1,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0]
  | 6 => ![0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0]
  | 7 => ![3,0,-8,-8,0,0,0,0,0,0,0,0,0,0,0]
  | 8 => ![3,0,0,0,0,-8,0,0,0,0,0,0,0,0,0]
  | 9 => ![-1,0,0,0,0,0,9,9,9,9,9,9,9,9,9]
  | 10 => ![0,1,1,0,0,0,-4,-4,-4,-4,-4,-4,-4,-4,-4]
  | 11 => ![-1,0,0,0,0,0,0,0,0,0,0,0,50,50,50]
  | 12 => ![47,0,0,0,0,0,0,0,0,0,0,0,-1000,-1000,-1000]
  | 13 => ![1,0,0,0,0,0,-75,0,0,0,0,0,0,0,0]
  | 14 => ![0,312,0,0,0,0,-1000,-1000,-1000,-1000,0,0,0,0,0]
  | 15 => ![0,0,312,0,0,0,-1000,0,0,0,-1000,-1000,0,0,0]
  | 16 => ![0,0,0,312,0,0,0,-1000,0,0,0,0,-1000,-1000,0]
  | 17 => ![0,0,0,0,312,0,0,0,-1000,0,-1000,0,-1000,0,-1000]
  | 18 => ![0,0,0,0,0,312,0,0,0,-1000,0,-1000,0,-1000,-1000]
  | 19 => ![5,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4]
  | _ => fun _ => 0

private def Model (v : Fin 15 → ℚ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ 0 < v 0 ∧ sizesAgree v ∧
  (∀ i, 0 ≤ evaluate (constant i) v) ∧
  (∀ p q r s f : ℤ, 0 ≤ p → p ≤ 1000 → 0 ≤ q → q ≤ 1000 →
    0 ≤ r → r ≤ 1000 → 0 ≤ s → s ≤ 1000 → 0 ≤ f → f ≤ 1000 →
    0 ≤ evaluate (massForm p q r s f) (massPoint v) →
    0 ≤ evaluate (edgeForm p q r s f) v) ∧
  (∀ (side : Bool) (s z : ℤ), (K : ℚ) * massPoint v 1 ≤ (s : ℚ) * v 0 →
    0 ≤ evaluate (neighborForm side s z) v) ∧
  (∀ q, 0 ≤ evaluate (capMass q) (massPoint v) → 0 ≤ evaluate (capRow q) v)

private def initial : Box := ![409500,225000,190800,252000,400000,147600,0,0]

set_option maxHeartbeats 3000000 in
private lemma setup_model (N a b c d f x y z t u v w j k : ℚ)
    (hN : 0 < N) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (pd : 0 ≤ d) (pf : 0 ≤ f)
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) (pt : 0 ≤ t)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (pw : 0 ≤ w) (pj : 0 ≤ j) (pk : 0 ≤ k)
    (hsum : a+b+c+d+f = N) (ha : a ≤ b) (hmin : 41*N ≤ 250*a)
    (hslo : 4*N ≤ 9*(a+b)) (hshi : 2*(a+b) ≤ N) (hord : d ≤ f)
    (hc : 8*(b+c) ≤ 3*N) (hf : 8*f ≤ 3*N)
    (helo : N ≤ 9*(x+y+z+t+u+v+w+j+k))
    (hehi : 4*(x+y+z+t+u+v+w+j+k) ≤ a+b)
    (hrlo : N ≤ 50*(w+j+k)) (hrhi : 1000*(w+j+k) ≤ 47*N)
    (hrow0 : 1000*(x+y+z+t) ≤ 312*a) (hrow1 : 1000*(x+u+v) ≤ 312*b)
    (hrow2 : 1000*(y+w+j) ≤ 312*c) (hrow3 : 1000*(z+u+w+k) ≤ 312*d)
    (hrow4 : 1000*(t+v+j+k) ≤ 312*f)
    (hn0 : ∀ s h : ℚ, a+b ≤ s*N → x+y+z+t ≤ (s-2*h)*a+h^2*N)
    (hn1 : ∀ s h : ℚ, a+b ≤ s*N → x+u+v ≤ (s-2*h)*a+h^2*N)
    (hcap : ∀ q : ℚ, f ≤ q*N → j ≤ q*c)
    (hcut : ∀ p q r s g : ℚ,
      0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      0 ≤ s → s ≤ 1 → 0 ≤ g → g ≤ 1 →
      N / 2 ≤ p*a+q*b+r*c+s*d+g*f →
      N < 50 * cutEdges x y z t u v w j k p q r s g)
    (hbad : 75*x ≤ N) (hsmall : a+b ≤ 91*N/200) :
    Model ![N,a,b,c,d,f,x,y,z,t,u,v,w,j,k] ∧
      boxValid initial ![N,a,b,c,d,f,x,y,z,t,u,v,w,j,k] := by
  unfold Model
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hN.le
    · exact pa
    · exact pb
    · exact pc
    · exact pd
    · exact pf
    · exact px
    · exact py
    · exact pz
    · exact pt
    · exact pu
    · exact pv
    · exact pw
    · exact pj
    · exact pk
  · exact hN
  · exact hsum
  · intro i
    have E : ∀ i : Fin 20, 0 ≤ evaluate (constant i.val) ![N,a,b,c,d,f,x,y,z,t,u,v,w,j,k] := by
      intro i
      fin_cases i <;> norm_num [constant, eval15] <;>
        linarith only [hsum, ha, hmin, hslo, hshi, hord, hc, hf, helo, hehi, hrlo, hrhi,
          hbad, hrow0, hrow1, hrow2, hrow3, hrow4, hN]
    by_cases hi : i < 20
    · exact E ⟨i,hi⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [Nat.add_comm 20 j]
      simp [constant, evaluate]
  · intro p q r s g p0 p1 q0 q1 r0 r1 s0 s1 g0 g1 hm
    have hm' : N / 2 ≤ (p : ℚ)/1000*a + (q : ℚ)/1000*b + (r : ℚ)/1000*c +
        (s : ℚ)/1000*d + (g : ℚ)/1000*f := by
      norm_num [eval5, massForm, massPoint] at hm
      linear_combination hm / 2000 - (g : ℚ) / 1000 * hsum
    have hh := hcut ((p : ℚ)/1000) ((q : ℚ)/1000) ((r : ℚ)/1000)
      ((s : ℚ)/1000) ((g : ℚ)/1000)
      (by exact div_nonneg (by exact_mod_cast p0) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast p1)
      (by exact div_nonneg (by exact_mod_cast q0) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast q1)
      (by exact div_nonneg (by exact_mod_cast r0) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast r1)
      (by exact div_nonneg (by exact_mod_cast s0) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast s1)
      (by exact div_nonneg (by exact_mod_cast g0) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast g1) hm'
    norm_num [edgeForm, eval15]
    unfold cutEdges at hh
    -- Clear the denominators in the weighted cut inequality.
    linear_combination 20000 * hh.le
  · intro side s z hsz
    have hb : a+b ≤ (s : ℚ)/900000*N := by
      norm_num [K, massPoint] at hsz
      linarith only [hsz]
    cases side
    · have hh := hn0 ((s : ℚ)/900000) ((z : ℚ)/100000) hb
      norm_num [eval15, neighborForm, D, L]
      linear_combination 90000000000 * hh
    · have hh := hn1 ((s : ℚ)/900000) ((z : ℚ)/100000) hb
      norm_num [eval15, neighborForm, D, L]
      linear_combination 90000000000 * hh
  · intro q hq
    have H : f ≤ (q : ℚ)/1000*N := by
      norm_num [eval5, capMass, massPoint] at hq
      linear_combination hq / 1000 + hsum
    norm_num [eval15, capRow]
    linear_combination 1000 * hcap _ H
  · intro i
    fin_cases i <;> norm_num [boundary, initial, eval5, massPoint, K] <;>
      linarith only [hsum, ha, hmin, hslo, hshi, hord, hc, hf, pa, pb, pc, pd, pf, hsmall, hN]

end Erdos128FiveCells
namespace Erdos128FiveCells

-- Left shifts pack certificate fields. Each reader masks out its own field.
private def bits (w start width : ℕ) : ℕ :=
  (w >>> start) % (2 ^ width)

private def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | n+1 => k (n+1)

private lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

private def signed (w : ℕ) : ℤ :=
  if w % 2 = 0 then (w / 2 : ℕ) else -(w / 2 : ℕ) - 1

private def scaleForm {n : ℕ} (c : ℤ) (r : Form n) : Form n := fun i => c * r i

private lemma evaluate_scale {n : ℕ} (c : ℤ) (r : Form n) (v : Fin n → ℚ) :
    evaluate (scaleForm c r) v = c * evaluate r v := by
  simp [evaluate, scaleForm, Finset.mul_sum, mul_assoc]

private lemma scale_valid {n : ℕ} (c : ℤ) (r : Form n) (v : Fin n → ℚ)
    (hc : 0 ≤ c) (hr : 0 ≤ evaluate r v) : 0 ≤ evaluate (scaleForm c r) v := by
  rw [evaluate_scale]
  exact mul_nonneg (by exact_mod_cast hc) hr

private def selectors (rule : ℕ) (target : Form 5) : List (ℕ × ℕ) :=
  [0,1,2,3].map fun i =>
    let term (j : Fin 4) := signed (bits rule (16+5*(4*i+j.val)) 5) * target j.succ
    let num := -(term 0 + term 1 + term 2 + term 3)
    (num.toNat, bits rule (4*i) 4)

private def compareAux (rows : List (ℕ × Form 5)) (r : Form 5) : Bool :=
  let t := total rows
  decide (t 0 ≤ 4*K*r 0) &&
    [1,2,3,4].all (fun j : Fin 5 => decide (t j = 4*K*r j))

private def checkAuxRows (b : Box) (r : Form 5) :
    List (ℕ × ℕ) → List (ℕ × Form 5) → Bool
  | [], acc => compareAux acc r
  | (w,i)::xs, acc =>
    forceNat w fun w => forceNat i fun j =>
      -- The residue selects one of the twelve size constraints.
      checkAuxRows b r xs ((w,boundary b ⟨j % 12, Nat.mod_lt _ (by decide)⟩)::acc)

private def auxCheck (b : Box) (rule : ℕ) (r : Form 5) : Bool :=
  forceNat rule fun rule => checkAuxRows b r (selectors rule r) []

private lemma compareAux_sound (rows : List (ℕ × Form 5)) (r : Form 5) (v : Fin 15 → ℚ)
    (hv : ∀ i, 0 ≤ v i) (valid : ∀ wr ∈ rows, 0 ≤ evaluate wr.2 (massPoint v))
    (h : compareAux rows r = true) :
    0 ≤ evaluate r (massPoint v) := by
  have ht := total_valid rows (massPoint v) valid
  simp only [compareAux, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hle : ∀ i, total rows i ≤ scaleForm (4*K) r i := by
    intro i
    fin_cases i
    · exact h.1
    all_goals exact (h.2 _ (by decide)).le
  have hmono := evaluate_mono _ _ (massPoint v) (by
    intro i
    fin_cases i
    · exact hv 0
    · exact add_nonneg (hv 1) (hv 2)
    · exact hv 1
    · exact hv 3
    · exact hv 4) hle
  rw [evaluate_scale] at hmono
  have hK : (0 : ℚ) < (4*K : ℤ) := by norm_num [K]
  exact nonneg_of_mul_nonneg_right (ht.trans hmono) hK

private lemma checkAuxRows_sound (b : Box) (r : Form 5) (v : Fin 15 → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hb : boxValid b v) (rows : List (ℕ × ℕ))
    (acc : List (ℕ × Form 5)) (valid : ∀ wr ∈ acc, 0 ≤ evaluate wr.2 (massPoint v))
    (h : checkAuxRows b r rows acc = true) : 0 ≤ evaluate r (massPoint v) := by
  induction rows generalizing acc with
  | nil => exact compareAux_sound acc r v hv valid h
  | cons hd tl ih =>
    obtain ⟨w,i⟩ := hd
    simp only [checkAuxRows, forceNat_eq] at h
    apply ih _ _ h
    intro wr hw
    rcases List.mem_cons.mp hw with rfl | hr
    · exact hb _
    · exact valid wr hr

private lemma auxSound (b : Box) (rule : ℕ) (r : Form 5) (v : Fin 15 → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hb : boxValid b v) (h : auxCheck b rule r = true) :
    0 ≤ evaluate r (massPoint v) := by
  simp only [auxCheck, forceNat_eq] at h
  exact checkAuxRows_sound b r v hv hb _ [] (by simp) h

private def wt (pattern part j : ℕ) : ℤ :=
  match (pattern / 3^j) % 3 with
  | 0 => 0
  | 1 => 1000
  | _ => part

private def cutMass (code : ℕ) : Form 5 :=
  let w := wt (bits code 0 8) (bits code 8 10)
  massForm (w 0) (w 1) (w 2) (w 3) (w 4)

private def cutRow (code : ℕ) : Form 15 :=
  let w := wt (bits code 0 8) (bits code 8 10)
  edgeForm (w 0) (w 1) (w 2) (w 3) (w 4)

private lemma wt_bounds (pattern part j : ℕ) (hp : part ≤ 1000) :
    0 ≤ wt pattern part j ∧ wt pattern part j ≤ 1000 := by
  unfold wt
  split <;> norm_num <;> assumption

private lemma cut_valid (code : ℕ) (v : Fin 15 → ℚ) (hm : Model v)
    (hp : bits code 8 10 ≤ 1000) (h : 0 ≤ evaluate (cutMass code) (massPoint v)) :
    0 ≤ evaluate (cutRow code) v := by
  unfold cutRow cutMass at *
  exact hm.2.2.2.2.1 _ _ _ _ _
    (wt_bounds _ _ _ hp).1 (wt_bounds _ _ _ hp).2
    (wt_bounds _ _ _ hp).1 (wt_bounds _ _ _ hp).2
    (wt_bounds _ _ _ hp).1 (wt_bounds _ _ _ hp).2
    (wt_bounds _ _ _ hp).1 (wt_bounds _ _ _ hp).2
    (wt_bounds _ _ _ hp).1 (wt_bounds _ _ _ hp).2 h

private def mainRow (b : Box) (tag arg : ℕ) : Form 15 :=
  if tag < 20 then
    scaleForm (match tag with
      | 2 | 6 => D
      | 3 => 360000000
      | 4 | 9 => 10000000000
      | 5 => 45000000000
      | 7 | 8 => 11250000000
      | 10 | 19 => 22500000000
      | 11 => 1800000000
      | 12 | 14 | 15 | 16 | 17 | 18 => 90000000
      | 13 => 1200000000
      | _ => D) (constant tag)
  else if h : tag < 28 then
    scaleForm L (extendMass (boundary b ⟨tag-20, by omega⟩))
  else if tag < 30 then neighborForm (tag == 29) (b 0) arg
  else if tag = 30 then scaleForm 90000 (cutRow arg)
  else scaleForm 90000000 (capRow (bits arg 8 10))

private def rowCheck (rules : ℕ → ℕ) (b : Box) (tag arg : ℕ) : Bool :=
  if tag < 30 then true else
    let matrix := rules (arg >>> 18)
    if tag = 30 then decide (bits arg 8 10 ≤ 1000) && auxCheck b matrix (cutMass arg)
    else auxCheck b matrix (capMass (bits arg 8 10))

set_option maxHeartbeats 2000000 in
private lemma mainRow_valid (rules : ℕ → ℕ) (b : Box) (tag arg : ℕ) (v : Fin 15 → ℚ)
    (hm : Model v) (hb : boxValid b v) (h : rowCheck rules b tag arg = true) :
    0 ≤ evaluate (mainRow b tag arg) v := by
  unfold mainRow
  split
  · apply scale_valid _ _ _ _ (hm.2.2.2.1 tag)
    split <;> norm_num [D]
  split
  · rw [evaluate_scale, evaluate_extend]
    exact mul_nonneg (by norm_num [L]) (hb _)
  split
  · refine hm.2.2.2.2.2.1 (tag == 29) (b 0) (arg : ℤ) ?_
    have H := hb (Fin.castLE (by decide : 4 ≤ 12) (0 : Fin 4))
    rw [(boundary_box b (0 : Fin 4) v).1] at H
    change 0 ≤ (b 0 : ℚ) * v 0 - (K : ℚ) * massPoint v 1 at H
    exact sub_nonneg.mp H
  · split
    · simp_all only [rowCheck, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      apply scale_valid _ _ _ (by norm_num)
      exact cut_valid _ _ hm h.1 (auxSound _ _ _ _ hm.1 hb h.2)
    · simp_all only [rowCheck, ↓reduceIte]
      apply scale_valid _ _ _ (by norm_num)
      exact hm.2.2.2.2.2.2 _ (auxSound _ _ _ _ hm.1 hb h)

-- Each row stores a weight followed by a row tag and its parameter.
private def unpackRow (width word : ℕ) : ℕ × ℕ × ℕ :=
  (bits word 0 width, bits word width 5, word >>> (width+5))

private def unpackLeaf : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | n+1, width, data =>
    let size := width + 5
    let tag := bits data width 5
    let payload := if tag = 28 ∨ tag = 29 then 15 else if tag = 30 ∨ tag = 31 then 26 else 0
    let word := bits data 0 (size + payload)
    unpackRow width word :: unpackLeaf n width (data >>> (size + payload))

private def negativeCombination (rows : List (ℕ × Form 15)) : Bool :=
  let t := total rows
  decide (t 0 < 0) &&
    ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List (Fin 15)).all (fun j => decide (t j ≤ 0))

private lemma negativeCombination_sound (rows : List (ℕ × Form 15)) (v : Fin 15 → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hpos : 0 < v 0) (valid : ∀ wr ∈ rows, 0 ≤ evaluate wr.2 v)
    (h : negativeCombination rows = true) : False := by
  simp only [negativeCombination, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hh := total_valid rows v valid
  have hlt : evaluate (total rows) v < 0 := by
    have hf : ∀ i : Fin 15, i ≠ 0 → total rows i ≤ 0 := by
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      all_goals exact h.2 _ (by decide)
    unfold evaluate
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 15))]
    have hh0 : (total rows 0 : ℚ) < 0 := by exact_mod_cast h.1
    have h₀ := mul_neg_of_neg_of_pos hh0 hpos
    have h₁ : ∑ i ∈ Finset.univ.erase (0 : Fin 15),
        (total rows i : ℚ) * v i ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf i (Finset.ne_of_mem_erase hi)) (hv i)
    linarith
  exact (not_lt_of_ge hh) hlt

-- Evaluate each packed row's fields once before traversing its coefficients.
private def checkRows (rules : ℕ → ℕ) (b : Box) :
    List (ℕ × ℕ × ℕ) → List (ℕ × Form 15) → Bool
  | [], acc => negativeCombination acc
  | (w,tag,arg)::rows, acc =>
    forceNat w fun w => forceNat tag fun tag => forceNat arg fun arg =>
      rowCheck rules b tag arg && checkRows rules b rows ((w,mainRow b tag arg)::acc)

private lemma checkRows_sound (rules : ℕ → ℕ) (b : Box) (rows : List (ℕ × ℕ × ℕ))
    (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid b v)
    (acc : List (ℕ × Form 15)) (valid : ∀ wr ∈ acc, 0 ≤ evaluate wr.2 v)
    (h : checkRows rules b rows acc = true) : False := by
  induction rows generalizing acc with
  | nil => exact negativeCombination_sound acc v hm.1 hm.2.1 valid h
  | cons hd tl ih =>
    obtain ⟨w,tag,arg⟩ := hd
    simp only [checkRows, forceNat_eq, Bool.and_eq_true] at h
    apply ih _ _ h.2
    intro wr hw
    rcases List.mem_cons.mp hw with rfl | hr
    · exact mainRow_valid rules b tag arg v hm hb h.1
    · exact valid wr hr

private inductive Tree where
  | close (count width data : ℕ)
  | split (i : Fin 4) (q : ℤ) (left right : Tree)

-- The low bit distinguishes split records from terminal certificates.
private def decode : ℕ → List ℕ → Tree × List ℕ
  | 0, ws => (.close 0 0 0, ws)
  | _+1, [] => (.close 0 0 0, [])
  | depth+1, w :: ws =>
    if w % 2 = 1 then (.close (bits w 1 5) (bits w 6 6) (w >>> 12), ws)
    else
      let (ltree, rest) := decode depth ws
      let (rtree, rest) := decode depth rest
      (.split ⟨bits w 1 2 % 4, Nat.mod_lt _ (by decide)⟩ (w >>> 3 : ℕ) ltree rtree, rest)

private def check (rules : ℕ → ℕ) (b : Box) : Tree → Bool
  | .close count width data => checkRows rules b (unpackLeaf count width data) []
  | .split i q l r => check rules (lowerUpper b i q) l && check rules (raiseLower b i q) r

private lemma sound (rules : ℕ → ℕ) (v : Fin 15 → ℚ) (hm : Model v)
    (tree : Tree) (b : Box) (hb : boxValid b v) (h : check rules b tree = true) : False := by
  induction tree generalizing b with
  | close n w d => exact checkRows_sound _ _ _ _ hm hb [] (by simp) h
  | split i q left right hl hr =>
    change (_ && _) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hleft,hright⟩ := h
    rcases box_split _ _ hb i q with hb' | hb'
    · exact hl _ hb' hleft
    · exact hr _ hb' hright

end Erdos128FiveCells
open Erdos128FiveCells

set_option maxHeartbeats 1000000 in
private lemma normalization (numerical : NumericalBound) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n e r m cu cv sizes edges A B T row er huv hn hA hAB hsumR hr9 hr2
    hsum hz _ hcolor hpair hsame htotal hemin _ hemax hrow hArow hBrow
    hermin hermax _ _ _ hcut
  obtain ⟨cd, cf, hvd, hvf, hud, huf, hdf⟩ := otherColors cv cu huv.symm
  have pick : ∃ cd cf : Fin 4, cv ≠ cd ∧ cv ≠ cf ∧ cu ≠ cd ∧ cu ≠ cf ∧ cd ≠ cf ∧
      sizes (cd, false) ≤ sizes (cf, false) := by
    rcases le_total (sizes (cd, false)) (sizes (cf, false)) with h | h
    · exact ⟨cd, cf, hvd, hvf, hud, huf, hdf, h⟩
    · exact ⟨cf, cd, hvf, hvd, huf, hud, hdf.symm, h⟩
  clear cd cf hvd hvf hud huf hdf
  obtain ⟨cd, cf, hvd, hvf, hud, huf, hdf, hdfSize⟩ := pick
  let C : Cell := (cu, false)
  let D : Cell := (cd, false)
  let F : Cell := (cf, false)
  let qn : ℚ := n
  have hqn : 0 < qn := by dsimp [qn]; exact_mod_cast (by clear * - hn; omega : 0 < n)
  let mass (i : Cell) : ℚ := qn * sizes i
  let edge (i j : Cell) : ℚ := edges i j
  have mass_nonneg (i) : 0 ≤ mass i := mul_nonneg hqn.le (Nat.cast_nonneg _)
  have edge_nonneg (i j) : 0 ≤ edge i j := Nat.cast_nonneg _
  have ez (i j : Cell) (hj : j.2 = true) (hju : j.1 ≠ cu) : edges i j = 0 := by
    have hc := (hpair i j).2
    rw [hz j hj hju, Nat.mul_zero] at hc
    omega
  have ez' (i j : Cell) (hi : i.2 = true) (hiu : i.1 ≠ cu) : edges i j = 0 :=
    (hpair i j).1.trans (ez j i hi hiu)
  have symm (i j : Cell) : edge j i = edge i j := by
    dsimp only [edge]
    exact_mod_cast (hpair j i).1
  have eqzero (i j : Cell) (hij : i.1 = j.1) : edge i j = 0 := by
    dsimp only [edge]
    exact_mod_cast hsame i j hij
  have diag (i : Cell) : edge i i = 0 := eqzero i i rfl
  have bc : edge B C = 0 := eqzero B C rfl
  have cb : edge C B = 0 := eqzero C B rfl
  have rowEx (i : Cell) : (row i : ℚ) =
      edge i A + edge i B + edge i C + edge i D + edge i F := by
    exact castRow cv cu cd cf huv.symm hvd hvf hud huf hdf edges ez i
  have rowA : (row A : ℚ) = edge A B + edge A C + edge A D + edge A F := by
    rw [rowEx, diag, zero_add]
  have rowB : (row B : ℚ) = edge A B + edge B D + edge B F := by
    rw [rowEx, symm A B, diag, bc, add_zero, add_zero]
  have rowC : (row C : ℚ) = edge A C + edge C D + edge C F := by
    rw [rowEx, symm A C, cb, diag, add_zero, add_zero]
  have rowD : (row D : ℚ) = edge A D + edge B D + edge C D + edge D F := by
    rw [rowEx, symm A D, symm B D, symm C D, diag, add_zero]
  have rowF : (row F : ℚ) = edge A F + edge B F + edge C F + edge D F := by
    rw [rowEx, symm A F, symm B F, symm C F, symm D F, diag, add_zero]
  have totalE : (e : ℚ) =
      edge A B + edge A C + edge A D + edge A F + edge B D + edge B F +
        edge C D + edge C F + edge D F := by
    rw [cellSum cv cu cd cf huv.symm hvd hvf hud huf hdf row
      (fun i hi hne => by dsimp [row]; simp [ez' i _ hi hne])] at htotal
    have hh : (row A : ℚ) + row B + row C + row D + row F = 2 * (e : ℚ) := by
      exact_mod_cast htotal
    rw [rowA, rowB, rowC, rowD, rowF] at hh
    linarith only [hh]
  have residualE : (er : ℚ) = 2 * (edge C D + edge C F + edge D F) := by
    dsimp [er, T]
    simp only [residualSum cv cu cd cf huv.symm hvd hvf hud huf hdf]
    push_cast
    change edge C C + edge C D + edge C F + (edge D C + edge D D + edge D F) +
      (edge F C + edge F D + edge F F) = _
    rw [diag, diag, diag, symm C D, symm C F, symm D F]
    ring
  have totalMass : mass A + mass B + mass C + mass D + mass F = qn ^ 2 := by
    rw [cellSum cv cu cd cf huv.symm hvd hvf hud huf hdf sizes hz] at hsum
    have hh : (sizes A : ℚ) + sizes B + sizes C + sizes D + sizes F = qn := by
      dsimp only [qn]
      exact_mod_cast hsum
    dsimp [mass]
    linear_combination qn * hh
  have castCapacity (i j : Cell) : edge i j ≤ (sizes i : ℚ) * sizes j := by
    dsimp only [edge]
    exact_mod_cast (hpair i j).2
  have cap (i j : Cell) (p : ℚ) (hp : mass i ≤ p * qn ^ 2) : edge i j ≤ p * mass j := by
    have hh : (sizes i : ℚ) ≤ p * qn := by
      apply le_of_mul_le_mul_left _ hqn
      dsimp only [mass] at hp
      linarith only [hp, show qn * (p * qn) = p * qn ^ 2 by ring]
    calc
      edge i j ≤ (sizes i : ℚ) * sizes j := castCapacity i j
      _ ≤ (p * qn) * sizes j := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
      _ = p * mass j := by dsimp [mass]; ring
  have rowCap (i) : 1000 * (row i : ℚ) ≤ 312 * mass i := by
    dsimp only [mass, qn]
    norm_cast
    simpa only [mul_assoc] using hrow i
  have neighborCap (s h : ℚ) (hs : mass A + mass B ≤ s * qn ^ 2) :
      (sizes A : ℚ) * sizes B ≤ (s - 2*h)*mass A + h^2*qn^2 := by
    have ht : (sizes A : ℚ) + sizes B ≤ s * qn := by
      apply le_of_mul_le_mul_left _ hqn
      dsimp only [mass] at hs
      nlinarith only [hs]
    have hmul := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℚ) (sizes A))
    dsimp only [mass]
    nlinarith only [hmul, sq_nonneg ((sizes A : ℚ) - h * qn)]
  have weighted (p q r s g : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
      (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
      (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
      (hmass : qn^2/2 ≤ p*mass A+q*mass B+r*mass C+s*mass D+g*mass F) :
      qn^2 < 50 * cutEdges (edge A B) (edge A C) (edge A D) (edge A F)
        (edge B D) (edge B F) (edge C D) (edge C F) (edge D F) p q r s g := by
    let weights (i : Cell) : ℚ :=
      if i = A then p else if i = B then q else if i = C then r else if i = D then s
      else if i = F then g else 0
    have wA : weights A = p := by simp [weights]
    have wB : weights B = q := by simp [weights, A, B, huv]
    have wC : weights C = r := by simp [weights, A, B, C, huv]
    have wD : weights D = s := by simp [weights, A, B, C, D, hvd.symm, hud.symm]
    have wF : weights F = g := by simp [weights, A, B, C, D, F, hvf.symm, huf.symm, hdf.symm]
    have bounds (i) : 0 ≤ weights i ∧ weights i ≤ 1 := by
      dsimp [weights]
      split_ifs <;> first | assumption | constructor <;> first | assumption | norm_num
    have hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (sizes i : ℚ) * weights i := by
      apply le_trans (Nat.cast_div_le (α := ℚ) (m := n) (n := 2))
      rw [cellSum cv cu cd cf huv.symm hvd hvf hud huf hdf _
        (fun i hi hne => by simp [hz i hi hne])]
      change qn / 2 ≤ (sizes A : ℚ)*weights A + sizes B*weights B +
        sizes C*weights C + sizes D*weights D + sizes F*weights F
      rw [wA, wB, wC, wD, wF]
      apply le_of_mul_le_mul_left _ hqn
      dsimp only [mass] at hmass
      linear_combination hmass
    have expand (i : Cell) :
        (∑ j, (edges i j : ℚ) * weights i * weights j) =
        edge i A * weights i * p + edge i B * weights i * q + edge i C * weights i * r +
        edge i D * weights i * s + edge i F * weights i * g := by
      rw [cellSum cv cu cd cf huv.symm hvd hvf hud huf hdf _
        (fun j h1 h2 => by simp [ez i j h1 h2])]
      change edge i A * weights i * weights A + edge i B * weights i * weights B +
        edge i C * weights i * weights C + edge i D * weights i * weights D +
        edge i F * weights i * weights F = _
      rw [wA, wB, wC, wD, wF]
    have h := hcut weights bounds hm
    rw [cellSum cv cu cd cf huv.symm hvd hvf hud huf hdf _
      (fun i hi hne => by simp [ez' i _ hi hne])] at h
    change qn ^ 2 < 25 * ((∑ j, (edges A j : ℚ) * weights A * weights j) +
      (∑ j, (edges B j : ℚ) * weights B * weights j) +
      (∑ j, (edges C j : ℚ) * weights C * weights j) +
      (∑ j, (edges D j : ℚ) * weights D * weights j) +
      (∑ j, (edges F j : ℚ) * weights F * weights j)) at h
    rw [expand A, expand B, expand C, expand D, expand F, wA, wB, wC, wD, wF,
      diag, diag, diag, diag, diag, bc, cb,
      symm A B, symm A C, symm A D, symm A F, symm B D, symm B F, symm C D,
      symm C F, symm D F] at h
    unfold cutEdges
    convert h using 1 <;> ring
  have hMassOrd : mass A ≤ mass B :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAB) hqn.le
  have hMassMin : 41 * qn^2 ≤ 250 * mass A := by
    have hh : 41 * qn ≤ 250 * (sizes A : ℚ) := by dsimp only [qn]; exact_mod_cast hA.le
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hh hqn.le]
  have hSmall : 2*(mass A+mass B) ≤ qn^2 := by
    have hh : 2*((sizes A : ℚ)+sizes B) ≤ qn := by
      dsimp only [qn]
      exact_mod_cast (by clear * - hsumR hr9; omega : 2 * (sizes A + sizes B) ≤ n)
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hh hqn.le]
  have hMassColor : 8 * (mass B + mass C) ≤ 3 * qn ^ 2 := by
    have hh : 8*((sizes B : ℚ)+sizes C) ≤ 3*qn := by
      dsimp only [qn]
      exact_mod_cast (by simpa [B, C, add_comm] using (hcolor cu).le :
        8*(sizes B+sizes C) ≤ 3*n)
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hh hqn.le]
  have hMassF : 8 * mass F ≤ 3 * qn ^ 2 := by
    have hh : 8 * (sizes F : ℚ) ≤ 3 * qn := by
      have hhNat := (hcolor cf).le
      rw [hz (cf, true) rfl huf.symm, add_zero] at hhNat
      dsimp only [qn, F]
      exact_mod_cast hhNat
    dsimp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hh hqn.le]
  have helo : qn^2 ≤ 9*(e : ℚ) := by dsimp only [qn]; exact_mod_cast hemin.le
  have hehi : 4*(e : ℚ) ≤ mass A + mass B := by
    have hh : 4*(e : ℚ) ≤ qn * ((sizes A : ℚ) + sizes B) := by dsimp only [qn]; exact_mod_cast hemax
    dsimp only [mass]
    nlinarith only [hh]
  have hrlo : qn^2 ≤ 25 * (er : ℚ) := by dsimp only [qn]; exact_mod_cast hermin.le
  have hrhi : 1000 * (er : ℚ) ≤ 94 * qn^2 := by dsimp only [qn]; exact_mod_cast hermax.le
  have hcutResult := numerical (qn^2) (mass A) (mass B) (mass C) (mass D) (mass F)
    (edge A B) (edge A C) (edge A D) (edge A F) (edge B D) (edge B F)
    (edge C D) (edge C F) (edge D F)
    (sq_pos_of_pos hqn)
    (mass_nonneg A) (mass_nonneg B) (mass_nonneg C) (mass_nonneg D) (mass_nonneg F)
    (edge_nonneg A B) (edge_nonneg A C) (edge_nonneg A D) (edge_nonneg A F)
    (edge_nonneg B D) (edge_nonneg B F) (edge_nonneg C D) (edge_nonneg C F) (edge_nonneg D F)
    totalMass hMassOrd hMassMin (by linarith only [helo, hehi]) hSmall
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hdfSize) hqn.le) hMassColor hMassF
    (totalE ▸ helo) (totalE ▸ hehi)
    (by linarith only [hrlo, residualE]) (by linarith only [hrhi, residualE])
    (rowA ▸ rowCap A) (rowB ▸ rowCap B) (rowC ▸ rowCap C) (rowD ▸ rowCap D) (rowF ▸ rowCap F)
    (fun s h hs => by
      rw [← rowA]
      exact (by exact_mod_cast hArow : (row A : ℚ) ≤ (sizes A : ℚ)*sizes B) |>.trans
        (neighborCap s h hs))
    (fun s h hs => by
      rw [← rowB]
      exact (by exact_mod_cast hBrow : (row B : ℚ) ≤ (sizes A : ℚ)*sizes B) |>.trans
        (neighborCap s h hs))
    (fun p => ⟨fun hp => ⟨cap A B p hp, cap A C p hp, cap A D p hp, cap A F p hp⟩,
      fun hp => ⟨symm A B ▸ cap B A p hp, cap B D p hp, cap B F p hp⟩,
      fun hp => ⟨symm A C ▸ cap C A p hp, cap C D p hp, cap C F p hp⟩,
      fun hp => ⟨symm A D ▸ cap D A p hp, symm B D ▸ cap D B p hp, symm C D ▸ cap D C p hp,
        cap D F p hp⟩,
      fun hp => ⟨symm A F ▸ cap F A p hp, symm B F ▸ cap F B p hp, symm C F ▸ cap F C p hp,
        symm D F ▸ cap F D p hp⟩⟩)
    weighted
  dsimp only [qn, edge] at hcutResult
  exact_mod_cast hcutResult



private lemma uniformBound (N S R E x : ℚ)
    (hN : 0 < N) (hS : 2*S ≤ N) (hL : 200*S ≥ 91*N)
    (he : 4*E ≤ S) (hr : N ≤ 50*R)
    (cut : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → N/2 ≤ S+t*(N-S) →
      N < 50*((1-t)*x+t*E-t*(1-t)*R))
    (cutR : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → N/2 ≤ t*(N-S) →
      N < 50*t^2*R) :
    N < 75*x := by
  by_contra! hbad
  rcases le_or_gt S (459*N/1000) with h | h
  · have h1 := cut (83/1000) (by norm_num) (by norm_num) (by linarith only [hL, hN])
    have h2 := cutR (37/40) (by norm_num) (by norm_num) (by linarith only [h, hN])
    linarith only [h1, h2, he, h, hbad, hN]
  rcases le_or_gt S (47*N/100) with h' | h'
  · have h1 := cut (19/250) (by norm_num) (by norm_num) (by linarith only [h, hN])
    linarith only [h1, hr, he, h', hbad, hN]
  · have h1 := cut (3/50) (by norm_num) (by norm_num) (by linarith only [h', hN])
    linarith only [h1, hr, he, hS, hbad, hN]

namespace Erdos128FiveCells
private def rulesBlock0 (j : ℕ) : ℕ :=
(if j < 7 then
(if j < 3 then
(if j < 1 then
0x38000400073a00000100b42140000020000010000008321001c000200741c0000100b43102000010804000000c889830
else
(if j < 2 then
0x380000000702000001007421000e0400000210000108932000080400000200000088832038000000803a00038088b820
else
0x380003a0000010038008b210000e040000020000000853203800001c000000700100764101c000000740000001006431))
else
(if j < 5 then
(if j < 4 then
0x803800001c0000067876400008400000200700108932102000400000210001c0893103800041c004000700100b641
else
0x20003800001ce001c0897500008001c0000067400008643380000008041c0040067b8640008001c0040000000888630)
else
(if j < 6 then
0x74000002000001004321000e001ce0000e740000964338000000e002000000087520000e03800001ce0000e79764
else
0x38000020000010000008721000080380000006702000874238000000e00000702000754201c003a0000200700100b741)))
else
(if j < 10 then
(if j < 8 then
0x20000000e01a00018008a520000084000f0200700100a321200001a0000010018008a21020000200071a00000100a421
else
(if j < 9 then
0x200043c000010001c08a310020003c0000010001c08a710020003c0000200700100a7412000021c002000700100a641
else
0x200000008021c0018088a8603800001c00000e000007765402000000803c00002067a87420000000801a00018088a820))
else
(if j < 12 then
(if j < 11 then
0x8800080400ef02067a832020003c000000e001c08a7500000838010000e002007a752020000008043c0001c88a830
else
0x88000803811001c88a876020003c000000e002007a75402000000e043c0001c08a5302000021c00000e018008a650)
else
(if j < 13 then
0x2100000e03c20001c08a9700000801c084000f00100a631200000008021c0020067a864000880008001c88400efa863
else
0x20000000e021ce0200e7a964000083801001c08000e0a765200001a00021ce001c08a950))))
private def rules (i : ℕ) : ℕ :=
  let j := i / 4
  let block := match j / 64 with
    | 0 => rulesBlock0 (j % 64)
    | _ => 0
  bits block (i % 4 * 96) 96
set_option maxRecDepth 10000 in
private def tree0 : Tree := (decode 40 [
0x2fb8b7bffc02f753f54d4f97e406500c5afe6203130d
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified0 : check rules ![409500, 225000, 190800, 63000, 400000, 147600, 0, 0] tree0 = true := by decide +kernel

private lemma part0 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 190800, 63000, 400000, 147600, 0, 0] v) : False :=
  sound rules v hm tree0 _ hb verified0

set_option maxRecDepth 10000 in
private def tree1 : Tree := (decode 40 [
0x128cb3ef1034d133dfe0553c8792808977ef0e5051b94a4f20f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified1 : check rules ![409500, 225000, 47700, 126000, 400000, 147600, 0, 63000] tree1 = true := by decide +kernel

private lemma part1 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 47700, 126000, 400000, 147600, 0, 63000] v) : False :=
  sound rules v hm tree1 _ hb verified1

set_option maxRecDepth 10000 in
private def tree2 : Tree := (decode 40 [
0x8bbf4,0x4c02069a267b7204d93f793a0b332bf8080a843078b208e194f85e0499acfbff31dfa1aa0a1b475274401259,0x99cf6,0xd344cf7f81480fde39052ed83c0204a3acfbbc09e690f165051b94a4f211,
0xa309c,0x69a267bfc095059f7402a10c1e03028f243c640dbaa9f8040a037ef195051b96a4f213,0xa930e,0x44ae2de0a40d344cf7fe05203f78e50285643c68012b4b3ef581e7b3af04f4155bb8a954293,
0x316860,0x98004096659f691c0afa99f0c2c0a0e7ef12ac0a0a90f128425264cf7ffe825a6e7d54968353,0x16bde2,0x980210e9d77bff0782cebc9c036faa7e5a019486ef3bc110f8b7a4d09528a7cef0153cafe3d249274a3a81b41ddad129de29b,
0x98010782cebd6342b2253f39f02901fbcb9c150860f13b0887c5bd56416da57f388a0ba6fff52e72d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified2 : check rules ![409500, 225000, 95400, 94500, 400000, 147600, 47700, 63000] tree2 = true := by decide +kernel

private lemma part2 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 94500, 400000, 147600, 47700, 63000] v) : False :=
  sound rules v hm tree2 _ hb verified2

set_option maxRecDepth 10000 in
private def tree3 : Tree := (decode 40 [
0x8bbf4,0xd7556,0x49cb0797f81a6899ebac053d2bf86c012b4b3effe03de8b781e81098e9e5fe16c694f938c876e979a820a0c06b8d52ff2d9,0x316860,
0x146132,0x26008602a87e57c1dc63af2240540abfbff0b28b27cac010dee5e4a0281358f2be0f401079570255183c944443ebe950ca82c295f29b,0x7474c,0x980204123a7a050c0550fc9d05692a7e9401dc63af4f80541abf9c10b634a7cff013f2d3effe654f534a8254205aa52a0529b,
0x11a38b7a2a15c8a9fa9004b83f7a5812b294f97a0ee31d7bfe055d2bfbee04b930797b32a7a7aa81e84b6ec952c259,0x146132,0x260020440b9796100a8857f4e28494393e6930a09563cd2611da8b79bb41d9b3af7ff813e8d3eb088887d749a862d0695b29ea69331b,0x7474c,
0x980204c030798602505fbd1f81516afefdc23b516f37612c614f9860766cebdff856cca7ea56654f4eca81f4241b952a3f29b,0xe6b6e,0x15bf29fa4204d93f7a06054eabfb92117b8b7a2a12a614f92404ae3079240ecd9d7bff32a7a62a81a8416f81503259,0x130020ec01d7bff8142ad3e7cc04d93f79d6045ee2de81815d6a9f9f381580afe8ba129094f90a4ca9e97aa818a0eb6f7e53ac2db,
0x316860,0x146132,0x4c000102b955fcac93868d911e47ae419356ef18da411b387798fb907848ebcf148042a9c9effffe221f4ffc2a83345415c29a7167295c29499,0xd7556,
0xa309c,0x9802115d8b7b05095e8a7cb801394fdeaa009ec69f5da0f091d7bfb0ade94fd7d81550afec6e654f4e5a81b42a9bffaaa829b,0x260002112b8b7a49302bc153f2e750525adde7fbe094e8a7cff7c10f9d77bfffc1e123af2e65815beafe42ea9953d312ea8168507fbdacc8ea7fbe41b,0xa309c,
0x158f8a,0x15ec29f9982201aef7f846dc1de6f07718ebd2a127f14fa0c28e56ef41815a0afe5e9521d44a82d085aa2a83219,0x97624,0x13002115d8b7a2a04a4a53e88e145bb77a2383b8c75e9e015c029f9f3815aaafe630050bb4fbffcec2ea3ea81ba1126c0054472db,
0x13002110c577bff84a0a53e89205782bf97d0450c2de9ce0ee31d7a77051b2dde89215d129f9ce4ec2ea3da81ba1126c6d54492db,0x158f8a,0x1496b779d8497653e7e0582abf938509311e5a11958779f83b8c75e8410f6d77bfca90e9ea82a106a453f1d9,0xaeb14,
0x1300215e229f9a30466a1de7ea1107d77bff83b8c75e9a8147db77a1b849ca53e86e05862bf967cec2ea31a81aa10e6aa354372db,0x9802126294fa1102c9d5fcaa0440b5deffc291c6ef4220ee31d7a5d0af994fcbd8462a1de86a7617512a81b4211aa52a1129b,0x146132,0x346c88f226844f22de8640853393dffe1d752bf94941ddf3af40186a8edde3158887d3d7a83450551ae82a550317,
0xd7556,0xa309c,0x49cb079058155eafee42113c8b7ac28572ca7e92e0eef9d7ba584ac053e4160501bf7a1bcca9e953a815a10e6fff54372d9,0x158f8a,
0x98020ca43779d70777cebcd0046201de70c24f929f3ae0deda9f94008732bbdff8158cafe46254874c7a81f41d9a6ca9d729b,0x26002149bb779f7c21ecaef7ff84a4053e7df0777cebcd2e15d429f972c221f16f529015c8afe4449d85d328a815507e1b04ca7df31b,0xa309c,0x158f8a,
0x13002127194fa0505204dde7fa113c8b7a77015acafe5a01408c4798103b3675e9f010fcd77bffca90ea0ba826a1026cbc540a2db,0x97624,0x26002113c8b7a75c221aaef383013bcfde73e0ae6d4fcfb0056dabfa214250c29f1e403b3675ef279d85d2c4a812d073dbffea73e31b,0x4c002147a377a1da057b2bf973a127614fa1da15dea9f9abe11240b7ac4a1108d77bffe0ecd9d7aad53b0ba8cda81d6843b6d74d50ed35b,
0x158f8a,0x98021a3644795a02c255fc9383290dde72c23100ef4280ecd9d7a2d09280a7cf8043cb5deffe54874e5a82341f1aa429f029b,0xe6b6e,0x13002149bb77a0501610afe50c126614fa0503b3675e988110f8b7af5857a8a7e5ae10fcd77bffcec2e9f5a81aa1026d83540a2db,
0x130020ec01d7ac40526edde81a141144797201656afe53c1103d77bff8494253e84c110f8b7b354ec2ea20a81ca10a6e5654262db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified3 : check rules ![409500, 186300, 95400, 126000, 400000, 147600, 47700, 94500] tree3 = true := by decide +kernel

private lemma part3 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 95400, 126000, 400000, 147600, 47700, 94500] v) : False :=
  sound rules v hm tree3 _ hb verified3

set_option maxRecDepth 10000 in
private def tree4 : Tree := (decode 40 [
0x8bbf4,0x191a92,0xd7556,0x155560f1601a6899eff05acd5fcb804d93f793c2af753f33d051b60a4f211,
0x7474c,0x980040d344cf7ffc09417ef276c2b0b53f329c162569f30c016c557f11da82776d89149db353,0x316860,0x98004234716f3fb4162c69f3cc009707ef35741dc63af75bc16f157f1a202b3253f415a83576fffd4d5d355,
0xe6b6e,0x9801026c9fbcba016d957f1bb08bdc5bcf501d9b3af7130ac854fce84161c69f30ca0ba6fff52e82d5,0x1d803af72142b4b53f33f809b27ef2bd0170057f2b8c22f716f39b815a260f18ce82bd6fffd4af4353,0x67fe900280207,
0x191a92,0x316860,0xd7556,0xa309c,
0x26002115d8b7a7802b1d53f45481394fde3e105b795fd2ce0f091d7b4180a4e90f290506e9bffea6e7315,0xc7f3e,0x16f257f2f8145d21e3002839fbc5a1599a9f95c25194cf7fd049b6ea48211,0x311e20,
0x112b8b7ae382c2ad3e7b60b892bfa3387a8253e41c0ef49d7b89856a2a7e9b404fabf7a0fd417e965a10b6fff541f10032d9,0x2b5d53f3305c655fcdc1dd23af5e088ec5bd340b0c99f38a0b6ff52c1d1,0xa309c,0xe6b6e,
0x162369f302822bb16f4588170557f1ccc09ca7ef309c1dc63af6b102b4853f39de830a6fffd4c27353,0x311e20,0x26002115d8b7a6d03d2e29f255856caa7e96d076a0ebdffe0b92abfafdc158660f2558135cfde831a82fd342a109b7ea15062200731b,0xb1099f36c229a16f408172c57f34c1d943af6a42b7253f30e82b6ffd4ac251,
0x311e20,0xe6b6e,0xaeb14,0x13002112b8b7ac1856b6a7e90a0ee31d7ba2813a8fde7c40aafb0790887a3453e4220b8dabfaebd417e97ca0fc6fff53e210032db,
0x1300215bda9f9d585202dde8cc0ee31d7a61079f853e8cc11180b7af00844d5deffe0b9cabf94f5417ea29a11e6d2e546610052db,0xaeb14,0x26002112b8b7a9a42b8553f3f90847d5de6a20f3c8a7c79e04ea3f79ca01da83af75a82e86afe778a82fd2e3a0e837ffd4e50200631b,0x4c00215d2a9f9cca0bb02bf962e1e6a94fa4281480b77a4280ed41d7ad3211180b7b2d0211ad77bfff505fa995a1265b83254850401435b,
0xe6b6e,0xaeb14,0xb0e99f3560ada14fcbf8223b16f49105c8d5fccfc1db03af609a0a76fff529c2d1,0x5d015fc640a0e7ef280ae214fcb0221516f4b076c0ebd704226aef22a0a6ff5281d3,
0xaeb14,0x2600085724a7e56cc174957f175a111d8b7a2bc07650ebd88c0847f5de45ac09ef7ef27ad413d5bfffa93d6395,0x260002211b577ae2f02bb253f285783b2875eaacd0f338a7c471c110a8b7ad9b8290e6ef3447d06891bfffea688f415,0xd7556,
0xa309c,0x16ed57f400227916f4bc2b3753f3a41ddf3af6400b1799f3ca8306ffd4c0251,0xc7f3e,0x5c055fc82c0a407ef2bb05831a7c8d41ddf3af5b30887c5bd41c2b4d53f33ba0af6fff52bb2d3,
0x31b2a0,0x980042b6a53f2f40154b60f128c1dbb3af5d380a277ef294c221f16f4c10172057f2bf682956fffd4a53355,0x98004220216f4ab84222aef1dd40a407ef2668172757f1b6c2b7753f2b4c1da33af5bae82676fffd499a355,0xa309c,
0x31b2a0,0xe6b6e,0x2b5453f25093e533dfc162969f1d0279dfbc80170c57f14a086df5201d1,0x24ef4cf7ffe0b99abf92ad0279dfbc3d5056fea7e445c0a9490f172140f4db859a8f4c391,
0xe6b6e,0x260020b17b4f9124171357f19e03b0a75ecb4089605bd07815b0a9f96d80a037ef278d04f1bffea4f1315,0x2600020eb59d7b38782b8c53f293382b44c1e244a05ce95fc9070112c0b79f2cc0a037ef2569504ad1bfffea4ad2415,0x31b2a0,
0xe6b6e,0xaeb14,0x260020504bf793881d9b3af5f18443e2de8ff0add54fcb0a211857790b8172a57f192504e5bffea4e2315,0x980044227aef1e9821fa16f4a30174757f18a82b9453f28fc0a277ef25881d9b3af5b5682596fffd4962355,
0xaeb14,0x3b0075ec178175057f16d20504bf792930ae7d4fca04884815de3dc8221f16f446941295bfffa9293393,0x9800107600ebd4ce83cc629f11550a469bbcc52821fa16f5aa1108dabbd5c582bbf53f24e7a0c536ffff5314a3d5,0xe6b6e,
0xaeb14,0x2600211010b7a3682b8153f28902e60afe30e02891fbc91a0ec29d7aec84230aef1d65048dbffea48d315,0x260022113d778d780a407ef23085742a7e4b605d395fc5f60ec29d7ad0421e016f48fd0461bffea461315,0xaeb14,
0x11010b7a1a41d6b3af5f4884815de36402891fbc8a615d629f9264175757f162d0455bffea453313,0x2600085798a7e449c1d6b3af5bde05203f790ac05dd15fc56e8846f5de31e021e016f457b410adbfffa90ac395,0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified4 : check rules ![409500, 225000, 95400, 126000, 400000, 186300, 47700, 94500] tree4 = true := by decide +kernel

private lemma part4 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 126000, 400000, 186300, 47700, 94500] v) : False :=
  sound rules v hm tree4 _ hb verified4

set_option maxRecDepth 10000 in
private def tree5 : Tree := (decode 40 [
0x1177e4,0xe8e94,0xb8926,0x16bde2,
0x146132,0x377d53f0c116c8779a084b793df86c7513e5e82a9318d,0x99cf6,0x2600843635deffc22f50ef2c21b99a9f9460d635bbcdd85b1a53e6ee837a9bb291,
0x26002117a877999c378853f26d84a9c53e7470d635bbce8e10e3d77bffe83a4a747311,0x191a92,0x316860,0x99cf6,
0xd19ec,0xa53307a5016b857f588529cdde941190d13dfe157a29fa0a84aa9420f,0x4c00895941deffe0d9a29fb7b5459e5b6a00d100d2cd,0xd19ec,
0xa930e,0x25828779bc2a2189f7f87af853e8b05b7d5fd2c0a66b07a2e846a8b20f,0x2600214a73779fec2b4953f329093e75defff088345bca281289a67b9583d5429f205507fdb99ca7fb315,0x98010f80113ddec49dfaef7ff06e214fca38198d6ef3d5a0f553d52cf,
0x99cf6,0xd19ec,0x158729fa6d0876c5bdffd4dde3cd4015b0c880528d,0x26004199c6ef3a11271abbdffc3d7e29f3a106ce14fca5c4ab60ef33ca0e853a12d1,
0xd19ec,0x17ec3a,0x2600214b3b779e94255729f217056c4a7e5a90877abbdffe10ed8b7971c25044cf6abd07a5b9d0a7a5315,0x9800893e75de8560ace14fca1814aab7790a421db16f17e04a0899efffadedc16ba086375a148522002317,
0x260020cce3779ea849dfaef7ff8956c1de7ac06e294fc9f21e9894f9eaa83d4a7aa311,0x67fe900280207,0x16bde2,0x146132,
0x346c88f0c116c8779a0d9a227ca0425bc9efe82a9318d,0xd19ec,0x158f8a,0x260044e73bef27308b9c3bcdfc346c88f1060d5b1bbc0702145e4f7ffa0a652992d1,
0xd7556,0x2600106f714fc9ba0877ebbdfff065d5bbcf53097d913de88a0f554f5334f,0x4c0010d1b223c71a845ea1de8ee019756ef286c27285f791f7087eabbdfff8494a53e818a840c2a062393,0x26004346c88f10c0852793dffc526fbef27908ad43bcf30358d6ef01ca0a852a12d1,
0x191a92,0x316860,0xd7556,0xd19ec,
0xc7f3e,0x529cdde8302b7353f3162100577bff0f4b4a7c7d0441a2ded581e123af409420dbcd2a0c293,0x17ec3a,0x130010a539bbcb96127b14fa0c42200aef7ff846021de808158d6fbc87a15cea9f90b28418a831313,
0x1300115852fbc8861e8314fa1a8293d6ef3130960a1de8081083abbdffe15b829f93168434a86a313,0x1300106f714fc70e272cdf78f64198d6ef2e4079e253e81812b283bd13620fd577bffe840ca818313,0xd19ec,0x311e20,
0x17ec3a,0x2600115892fbc9ef08876bbdfff0af954fc81509338a7d14f08c043bd1df0a505bbcbdea1151514f353,0x980043cde29f4728422caef7ffc5602bef27ec2bb453f2520220d16f697429316ef32a684736b21951ca355,0xc5f74,
0x17ec3a,0x980108bd43bd248292e6ef2e508866bbdffc24c229f44b15876fbca582bd253f211a113544b2d3,0x260022116577bffc291f6ef3220abf77de52f087d05bdbee15d129f93383cd729f472d08e5adf6a8e5315,0x2600214a737797684222aef7ff8ac537de51b087585bde4a1407c478fd43cb929f45e508bdb00ea8bc315,
0x10862bbdffe1e5194fa24c346c88f1de89c837de49406635bbcb0e2565077a836844aa893311,0xd7556,0xd19ec,0x17ec3a,
0x26000852cedde7db4250629f1e9210fc577be590aedd4fca9703bbe75e86c421db16f737341f6dbfffa9f6d395,0xc5f74,0x149bb77921856d4a7e52c2107d77a2503bbe75e97010ed8b7b1ed6f6e0b4a0926fff524310012d5,0x1e8014fa102b8853f230437e2dedb158a6fbc8214aab7797c4204aef7fd085af2a84213,
0x6671bbcb844e59bef1f10f38ca7d0301bdd53f1b6086985bdda441faaef7ffa1036c49540c2d3,0xd19ec,0x31b2a0,0x17ec3a,
0x2b175f7938295a6ef2d0442b5deff0a08623c7a125b14fa2021db16f755089af6a88213,0xe6b6e,0x26002210ed77bffc29496ef30f879a053e8a70ae914fc8d02b05df7935c21db16f737508a9af26a8a7315,0x2600215e629f910c55fdbef2af85292dde62d0f2a4a7d1d22116d77bffc21db16f7cb508e9b05ea8e9315,
0x17ec3a,0x2600214b3b77962c2211aef7ff8506911e3bf158cefbc9ae10e10b7be7024aa29f43b50879b12ca876315,0xe6b6e,0x2600215d829f913c421eaef5b20799253e2a30a555bbcc5a0ec29d7a46421c216f645d062dbffea62d315,
0x2600215ec29f8fe83ca229f44b8ac037de52d108b6bbded814aab7797bc21c216f7ffd0899b198a897315,0xcce3779460346c88f1ae0792a53e7ef10866bbdd8a2720df7912821a616f7ffd07f1b27ea7ef313,0x67fe900280207,0x346c88f038951c1de861256393dfe2d60ecf9ca82ca5820d,
0x1301d7f9ffc90028020b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified5 : check rules ![409500, 225000, 190800, 126000, 400000, 147600, 95400, 63000] tree5 = true := by decide +kernel

private lemma part5 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 190800, 126000, 400000, 147600, 95400, 63000] v) : False :=
  sound rules v hm tree5 _ hb verified5

set_option maxRecDepth 10000 in
private def tree6 : Tree := (decode 40 [
0x2e954,0x6b49d780f80d344cf7ff8123cc5e04f0256167dca40573c8792d40b7f87f0d950505b9e4a504313,0x16bde2,0x316860,
0x114db6,0x4c0040d344cf65e812cab3efff02031cbcb6c050f34f828409ba60f2af05b1a53e48190edd2c9a81c505b5b024a5b6319,0x146132,0x130021418ac781381542afeffe2e495c7b4383b8641e4f804ecb0785e040a75fe0560e69697aab4443eeb4a8aca048511f2d9,
0x45dfc,0x1404c1e7e05532bfbf83ac275e4215bba9fa383bf841e58125ca1f9504af853e6e05d643fa1cca9eb8a83a1053f1d9,0x1243ce,0x98020eb09d7bff091950fcc9013bcc1e8e4080c72f47215c7a9fa70094f0a7d0801572afeec2654f570a82b4239b47aa3929b,
0x13002056eabf9d4048c087e5ee128914f9b48577ea7e820041a3f79f3014b2d3ec4c0ea79d7bffcca9ea7aa824a0f96d8553e62db,0x114db6,0x146132,0x130040d1f4cf6b61401d078f70268983c68039d5a5e8d82ca2c9f0580533abfbff02079cbc35c443ecc9510681f28f7299,
0xd1f4cf7ff856faa7e6df0225dfbcc46054e2bf93982d8d29f1f20144cd3e9799953d259a81350625b21ea623317,0x146132,0x130045c86b8f6f214212c781708116bfc0c83b4c41e5540a3869f1560e64697ace02aa15fdffc443ef2751868122890299,0x45dfc,
0x2600215ca29fa6a0249743f30383a8075efff0958ca7cfe00556abf9de40a4e69f77f017950fe91f9953d51ea829508d9b5c2a8d931b,0x1243ce,0x130020521b4fa9d8488687e57c055fabf9d20112efde7220ea01d7bff85758a7e798129114f96c4ca9ea05a820a0e46dfa53912db,0x4c0020e979d7bffe122021f94b8127c14f949a044bbf799d2053034fa41015eda9f9a2a05712bf9a4732a7a7bfa81f2833a6e1014ce935b,
0x191a92,0x316860,0x114db6,0x15dd60f2501a6899eff05b255fc78041a3f793c2b0753f32d051b60a4f211,
0x45dfc,0x4c004252e4cf7ff82db8afe2f00ac6d4fcc280b15b0793540bac87f292504d5b654a4d5313,0x1243ce,0x581183cbe816f057f22207584ebdffc246543f324020d1fbcc902b3153f3d8a0c96fff53242d3,
0x311e20,0x4c008569ca7e6e004013f797402c46c1e5ce1ea194f92902e20afe7601287267bffd417e992a0bd6c4452e810032d9,0x98004171757f13b42b5b53f264c25014cf7ffc08347ef20e4162b60f1f32820e6df194839353,0x114db6,
0x980040d1f4cf7ffc16d857f1d4008977ef24bc2b2053f2dec15ef60f1f32824c6db41492f353,0x45dfc,0x58f183cc102b3553f3ac0925d0fcc1016eb57f1ba07500ebdffc0bca87f31ba0c16fff53042d3,0x1243ce,
0x980042b4a53f26c4161560f1bb416fe57f175408977ef20a424ff4cf7ffe820a6df594829353,0x31b2a0,0x2b6853f2f841d2f3af7ffc244043f297008667ef0c2c0ad890f2830171e57f33ee82976fffd4a5c353,0x121821f934c1d1f3af7ff8112efde16502b9e43c93a15baa9f95cc172557f2ff504d5bffea4d3313,
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified6 : check rules ![409500, 225000, 47700, 157500, 400000, 147600, 0, 126000] tree6 = true := by decide +kernel

private lemma part6 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 47700, 157500, 400000, 147600, 0, 126000] v) : False :=
  sound rules v hm tree6 _ hb verified6

set_option maxRecDepth 10000 in
private def tree7 : Tree := (decode 40 [
0x146132,0x4c008150ed3e2480eb290791e8395da5ec120563abfbff8b94371e9ec2e327779654443ef79a8caa04551142d7,0x316860,0x152616,
0x1300081570afecb901a6899eccc014e6d3efff816db0feb700c33865ea6c05b1a53e4860571ca7eb064ca9ec6daa103a14115410359,0x174ac,0x130042ba553f59a059c43fb2c0954ca7d4e81592afeff01d213af7fe055234fbdd0754c83cd84ca9edaf50aa853aa9d299,0x161c2e,
0x4c008577aa7e77c05373079ca83a4275e69805b943fa07815b8afeffe0ea99079c6049b887e586128994f97ccca9ec80a842a0e553952db,0x980081568d3ec75093a4a7ce4e05802bfbffc1d153af4b385006b1e89f074a483d36a1269a1f9bd00b7787f4dc4ca9ee28542d28450a89f31b,0x152616,0x174ac,
0x9802068fa67a8b02d121fd2681512afeffc618d32f60415b1a9fa380294d83cf6cca9eba1507683da9ed297,0x98002055f2bf9a41029e9a7d9bc817110fe906424d443f2ec812a714f9bad07480ebdfff85756a7e8b06654f526ea824f420a1b6c8aa0a239b,0x174ac,0xe9c9079e36c253929f0d8f03a0c75e89bf02b3d5fdfffe15c0b2f96f780b5187f30884ca9eb2d454196e82934a5268415,
0x158f8a,0x4c00815caafeffe2e2e7779e703931a5eb840e8a1079028b92971e788053f307854ca90ef39a887a03a50e82d7,0x161c2e,0x4c0083a7241e97a05c6c3fa4783a0c75e8d215d229fa390498287e68a054d34fb1c815c2afeffe127c94f9c1cec2ede5a84ea10954252db,
0x98008499e53e67302ae9a7d5c80582abfbffc0b9087f42b057a0a7e7ca092e10fcc880e87907a7cc1cfa3af4d5cec2ee2ed429283cca79a31b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified7 : check rules ![409500, 186300, 23850, 189000, 400000, 147600, 0, 157500] tree7 = true := by decide +kernel

private lemma part7 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 23850, 189000, 400000, 147600, 0, 157500] v) : False :=
  sound rules v hm tree7 _ hb verified7

set_option maxRecDepth 10000 in
private def tree8 : Tree := (decode 40 [
0x316860,0x152616,0x146132,0x98020eb29079240286d83c2d8b93571ea941caed2f5d80571abfbff17193bbc8fc443ef4f517a810a885297,
0x45dfc,0x142ffe,0x494e87e5583b4e41e6703a7c75e570175f0fe7a0574ca7e7b81594afeff84a4e53e650144cc1e73cca9ec16a0fa0e94e7259,0x980083a5e75e6570af554fce76127e94f98dc1d7d20f39201494c1e71702eca1fcefe124fa1f96140aee57f7ffcca9ec8854216838ca71731b,
0x158f8a,0x260008497a53e82781d3e3af44421412ac7a34402c0d5fdfff848b687e74681d8820f4f96053eb4fb75c0202dcbd1a24a90ee61350de28468aa34439b,0x142ffe,0x1300214073779d101602afeade0e9f1d7bff848b687e5b4127394f9af8576ea7e78805133079d14ec2ea8ba81ea0e86d7453a22db,
0x4c0002122ba1f958ce125e94f97e940e979d7bfffe1405c079a12a052530799c9415f1a9f99ea60592abfa559d3b0ba98d7a81c6e834256d9c854d09545b,0x146132,0x98020e831078b002c995fddb0390da5edf45ca1b8f23c2f5d5bf8c617193bbd99c443efff519e8102880297,0x45dfc,
0x158f8a,0x9800848c593e50c074bc83d196053bb0792340b1357f7ff83a4275e83f0a0d563ca18101bf2f955c0bb687f28b4a90ed96d430a82aca55731b,0x161c2e,0x13000849a653e60d01624afefff85798a7e719017690fe747014dcc1e6e683a4275e74d8492e87e59f83aa641e7db4ec2ecfbea0eda0dcd4dcd35b,
0x3a384,0x4c0081526c1e67215eba9f9a38172f0fe7020e8a9d7a0383a5241e84a125494f9698492287e57c058dabfbffcec2ed42a83fa0ce53392db,0x9800848e087e59409224a7cb7a0549b0799741d153af43283a5241e8b302cd95fdffe1403c7799740bb687f353cec2ed835420e832ea65d31b,0x311e20,
0x158f8a,0x260008168cafefffc08027ef300a0e97907a56f0807f97cada850bcb1e5d781d213af43140539b07975209190a7cba94a90ede2950c4e8301a980a39b,0x161c2e,0x4c002124994f965c0557b4fa31204013f797821229a1f94da05a3abf960a0e909d7bffe140d44798253b0ba939a81a283046db194c1235b,
0x51874,0x1300205a82bf9df017930fe58a1227a1f94183a2a75effe1411c47964048d253e52a0547b079644ec2ea37a819a0b26dc852c82db,0x26002122494f949c0acd69f3c101004fde50a090b90fca0a0e8a9d7bffc284288f2b2816d8afe50f9d85d46ca81950565b726a56531b,0x161c2e,
0x158f8a,0x4c0084035cbe4f4052a30795203a4241e8d8122b94f95201016e5e5680e899d7a0f8508cb1e5480592abfbffca90ed96a861a0ad52b52db,0x130002140737796018503eb1e56ca124314f94ad81692afe78121222a1f933c014dcc1e58060e899d7bfffcec2ea333a81a3a0b016de2452c033db,0x158f8a,
0x2600840595fe59022b3aef40614342c7964090a8a7cba03a0e75eac0080b72f2e80e7a907acb02d215fdffca90ef0950f682ea97429b,0x51874,0x122e14f9280bd687f280488487e480741cebdfe1413ac793c0ac969f37016a4afe4b9d85d43a81d051b7ea4f219,0x26002140737792c41d073af7ff8484287e46b02db55fc8e81420ac79280243c29f246015a0d3e6849d85d435a819504b1b82ea4b131b,
0x152616,0x146132,0x53734f8905c5ceef2403a9041e4c17236e3d640e51697b000ae857f7fc443ef9d46a810a20215,0x45dfc,
0x158f8a,0x4c008491087e5141403ac7998815a8afeffe05e6c3f9a401476c1e6620e901d799003ada41e716127314f96cca90ec71a853a0cc53312db,0x142ffe,0x124421f95017990fe720e901d7bf8571ca7e7a128714f99015a0afeaa05183079c4ec2ea5a82a0e6da5381d9,
0x26002057a2bf97300bcd87f34101516d3e9ba07448ebdffe127214f96b4248243f28505776a7e6a19d85d462a81d50655b73aa65531b,0x31b2a0,0x158f8a,0x26002051b30790ac282f58f24d8160aafe8050805797c96a040ab9791101d203af7ff848bf93e49b9521d4b2a82ad04b5b708a4b531b,
0x142ffe,0x15e229f9880a7a69f4301606afe5f090f50fc9c04333f797c1d203af7f8499c53e509d85d40a81d061b7ea5f219,0x260021403ac795a00b2757f3ec0494853e49502199fbcad00527b0793681d123af7ff8487487e4a79d85d3d5a81850569b868a56831b,0x158f8a,
0x26002122c64f91782010e5f23805070b1e45e07444ebdffe051db078ff0081f72f2068160eafe7869521d47ea82a50471b780a47031b,0x142ffe,0x13002121721f9250160cafe84215e929f96303a2275effe044bbf795b0498253e46605183079274ec2e9c6a817a0ae6e3952b62db,0x260021408ac793d0242b43f22c81652afe7240925ca7c80a044bbf793d01d043af7ff814a6c1e4349d85d369a816d04f5b956a4f431b,
0x146132,0x98020e751078a417173bbda5038f3a5ee080b2957f7942f5adbf8bb17252e3c81c443efff51b280ea874297,0x45dfc,0x31b2a0,
0x158f8a,0x4c00817870fe36e141fac7875848a993e39c053d3078ba840995fe1fc0e8a107b440b92971eaf8058b2bfbffca90ee88a876a07351ce2db,0x161c2e,0x13002058aabf9540154ed3e8720e831d7bff857b4a7e5d005e0c3f97e048f887e4c8125c94f9494ec2ea18a81aa0b76de752de2db,
0x124794f92aa123ba1f922805e1c3f95a0140bac794d40562b4f9d60059c2bf92d60e7d1d7bfff3b0ba800a8196829b6e0f54a6a359,0x158f8a,0x13002055734f89705090b1e0a20e831078a5040895fe0ac058c2bfbe58b8afddeffe0e48e97b5b4a90efa9a890a04251092d9,0x161c2e,
0x13002058babf9de8179d0fe56e053bb07952839f075effe125694f933057cea7e54a123721f91d4ec2e9fca81aa0a96e0352a52db,0x4c002123521f90f6056434f9b020e769d7bffe1410ac7933c059d2bf9198124114f916e05e7c3f93bb3b0ba795a819282676e2ed499e35b,0x31b2a0,0x161c2e,
0x158f8a,0x26008164eafeffc2015e5f274040ab9792c07418ebd1403a2841e930285058f2661216e4f9330296183c92ca90edc750d2827293a29b,0x51874,0x26002055734f9d380be287f285848f253e4c507418ebdffe05982bf942c243743f2378501eb1e5039d85d431a81ad0505b7c2a50331b,
0x26002120aa1f915c080c74f26081696afe4be02ad5a7cdb80e831d7bffc282958f259048b253e4aa9d85d43fa81ad04c1b7e2a4c131b,0x158f8a,0x482593e600e73907b281692afef6101257f98050e0b1e5c040ab9797839f475ec42f6adbfab4a90effa89a0c5301d9,0x51874,
0x2600205a9abf9900283158f2488152cc1e49102f8a1fc930122794f9160243543f21c839f475efff9d85d400a81950491b872a49131b,0x2600204063a791540b6e57f2180459d5de609090bca7c880120a21f90881cfa3af7ff85096b1e4489d85d40da819d0455b888a45531b,0x158f8a,0x4c0021212e4f851611575778722040fb9784e62e2bf77bfff2a43a29ea80c680b26ea6142c9355,
0x31d7c0,0x130000422d2aef0b864043fbf784c400911f27c23d38b8afddeffffe7617447a7a8073b405919bafa0a85916495,0x13000422d1aef0b0a122264f84450225dfbc2580b8abddefffe76174445a807340571bb24a8571395
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified8 : check rules ![409500, 186300, 47700, 189000, 400000, 147600, 23850, 157500] tree8 = true := by decide +kernel

private lemma part8 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 47700, 189000, 400000, 147600, 23850, 157500] v) : False :=
  sound rules v hm tree8 _ hb verified8

set_option maxRecDepth 10000 in
private def tree9 : Tree := (decode 40 [
0x191a92,0x316860,0x152616,0x174ac,
0x4c0105ad15fc9d81a6899effc0b2887f4bc157829fa8b05a35a7d770237a53e626a2cf4daa0f8d7a94f50802299,0x980041d3e3af7ffc24f243f35b016ef57f47800b6d87f0ffc2b3053f41cc0ae390f35b2835b6fffd4d6c355,0x174ac,0x161c2e,
0xb3087f2d42b1a53f2e81d213af7fc16b269f35a8256dad49424f,0x980040b3887f2b0825154cf7ffc2b4453f2a6816d769f30c682376dc8948dd351,0x311e20,0x161c2e,
0x130020b87abfa5982d30c1e8260e909d7bff816cb0fe962126e21f97b0569aa7e9a61ea294f9b65417ea50a10a6daf541310052db,0x22f24,0x980205a5c3fa3007454ebdff849a687e59c16d769f5120b8c2bf9660ad5d4fd1407a3a53e632a0bf51ba0f0db914ec080229b,0x260020e8a9d7bffc2b7753f3e482e6cafe7e305afd83cdd0125921f95903cff29f2f9816d70fe7e5a82fd46ea0e1b6e454dd0200931b,
0x161c2e,0x499e87e58c16a060f2c605b943f9920ad694fcce83a2675effc171657f1274165bffa963293,0x17ec3a,0x260020558b079ad41d073af7ff84a0453e5ab02c8d5fcfac05bbc3f9e4024c643f29f85708a7e774a5ebd435a80dd06b5b794a6b531b,
0x2b5853f3102dcad3e710741cebdfe05bbc3f97824c643f2a5055bfea54211,0x152616,0x174ac,0xd1f4cf7fc0b0e99f2ac0b4487f03c16c357f2f42b0953f2f4169c69f04e8256db1493253,
0x142ffe,0x2600416d757f4050ac7d4fcea00b1299f3b8093510fcbb01d203af7ffa0bb6fff52ec2d3,0x2b4953f3407448ebdfc24ca43f2c05bf55fce40b1b99f37a0b6ff52c1d1,0x174ac,
0x161c2e,0x4c0040b4b87f27c82dd4afe1c207418ebdffe0b57b0790c42b3353f28f50431b79ca431313,0x98000082e20afe51a1f02d461fc96c400e7d1d7bffffc2b2a65f278195040001b7fffea40000511,0x31b2a0,
0x161c2e,0x15b3a9f92005b25a7cb0049ea99effc0b7f87f23140fdb8228fb28f,0x22f24,0x15b8a9f964016ce60f27382e4cafe1b7092e10fc9ce05b243f96941cfa3af7ffd04e9bffea4e7313,
0xb1f99f2f382b9153f2954249843f25bc1cfa3af7ffc174357f2d32825c6fffd496f351,0x161c2e,0x980042b7353f2bc80b8d87f2a88172457f0f0c1cf83af7ffc16af60f26a824b343f26aa826b6fffd49aa355,0x22f24,
0x260021255a1f924c2b7e53f28f02e5aafe5a002c4a43c9260e769d7bffc0b7187f08e50495bffea493315,0x130004248a43f23300b7934f97560ae794fc980017210fe4d2c1ced3af7fff41199bfffa9198393,0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified9 : check rules ![409500, 225000, 23850, 189000, 400000, 186300, 0, 157500] tree9 = true := by decide +kernel

private lemma part9 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 23850, 189000, 400000, 186300, 0, 157500] v) : False :=
  sound rules v hm tree9 _ hb verified9

set_option maxRecDepth 10000 in
private def tree10 : Tree := (decode 40 [
0x45dfc,0x142ffe,0x980042b4553f2a3425144cf7ffc0baf87f2574168f69f35ee82356dca948d5351,0x311e20,
0x4c0020e979d7bffe0b91abfa6de05d243fa1d41e9814f9bdc15b1a9fa45c124fa1f970e0b38b079f87505fa9b2a1015b64d53f0c401535b,0x130004249043f2b100b5834f9f4c02eca1fcb6183a4075efffc2b7053f30f141589bfffa9588393,0x311e20,0x142ffe,
0x51874,0x98020b48b4fae505c655fccd03a7c75effc245b43f2cc15aca9fa380f470a7ce30178b0fe7e6a0bf545a0f8dae94f3880329b,0x1300204013f79c6056f2a7e7fc0e9f1d7bff82e6eafe62e1e7f14f9b30486a87e55e0b4cb4faa9d417ea89a0e86d76538c10052db,0x51874,
0x26002122ba1f953c174057f2e983a5e75efff02f1e1fce3c15c1a9f9ea016b169f4fe879ea53e66ba82fd4d9a0e1b6c994dc4200a31b,0x17ec3a,0x530b0799281004fde64e0e979d7bff8498e53e60815d1a9f9b10486487e51a05a42bfa2cd2f5ea6ba80ea0ca6d9453272d9,0x1004fdee205d795fd70121921facc65b322f55056eaa7eff0f35ca7db00b38b07b86b18752a872ae2215,
0x142ffe,0x17ec3a,0x2600215c2a9f9e30244c43f29f83a5e75efff09404a7cc1805922bfa5b808347ef36681480c1e672a5ebd47ea80ed06cdb702a6cd31b,0xb2930793c244c43f2a03a5e75eff0ad654fcc4041a3f7950173e57f165055bfea54213,
0x51874,0x9800105d1d5fcbd60244843f27b907480ebdfffc2b9053f2b8e02b8e43c9ee40bd487f0a94a09ee6ffff527b93d5,0x17ec3a,0x2600205a52bf9fec24bb29f2a605760a7e61d0299983caf0121221f931c1d203af7ff81068fde5c5a5ebd44fa80e505c5b760a5c531b,
0x176557f01c05afda7c9ec2b8153f20d020d1fbc75c24e64cf7ffa0766e2851d72d1
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified10 : check rules ![404748, 205650, 47700, 173250, 400000, 186300, 23850, 157500] tree10 = true := by decide +kernel

private lemma part10 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 173250, 400000, 186300, 23850, 157500] v) : False :=
  sound rules v hm tree10 _ hb verified10

set_option maxRecDepth 10000 in
private def tree11 : Tree := (decode 40 [
0x45dfc,0x311e20,0x161c2e,0x3a384,
0x130020b61b4fa83856daa7e81c0b962bf96c8170d0fe7e20e909d7bff8492e87e5721e8494f992d417ea50a0e86daf538e10052db,0x123aa1f94f02e94afe8240b4c3079aa03a4275effe15c6a9f9d4879d653e60a05d3c3f9c7d417ea50a0da6daf535410052d9,0x3a384,0x4c00082ea6afe521a15cba9f94be049e899efffe05c543f950a82d7ec1e4c401e7114f8f40d417e979ca09ba6c92852620100323d9,
0x17ec3a,0x26002123821f93f41d153af7ff817550fe6590aedd4fcc8605adabf9d6024b329f2b30155ac1e5f5a5ebd46ea80cd05f5b722a5f531b,0x13001091c10fd7c60bb8abfa4a8656622f547017550fef6b0f310a7da4215c429fbffc16bf60f73b5630e9e3d0e815cec2003319,0x161c2e,
0x3a384,0x98004248a43f28d416ca69f39301d133af7ffc2b7a53f2de00b9387f2ca2828d6fffd4a35353,0x17ec3a,0x1233a1f93a0499e53e58c15cd29f9a40166eafe55805da43f9988157cd3e89e0e899d7bffd2f5ea33a80ea0c26dcc53072d9,
0x246743f27405b45a7cd980bb487f2960adb14fcb301d133af7ffa09d6fff52742d1,0x17ec3a,0x3a384,0x26002124221f936424c629f29f81562c1e5e302d015fce8405cbc3f999c1d073af7ff85748a7e651a5ebd435a80dd05e5b794a5e331b,
0x4c00215e229f96e00558b07960e1231a1f92ae0e839d7bffe125394f943405ae2bf9b8c05db43f97374bd7a86aa80da82c26de554b0735b,0x3a384,0x98004248443f26c8175a57f2d342b7653f2bc40b9787f0a141d073af7ffc0af990f26ca826c6fffd49b2355,0x169716,
0x260020b59b0796983cbd29f298048c687e4ab05d915fcdb80e839d7bffc0bb587f2fa05700a7e64eace5d435a0b6b6f294b4c200431b,0x4c0021230a1f924815caa9f979a0b7934f9cb40e811d7bffe1e5494f93de0bbc2bf929805db43f96c959cba841a0af1b7be52b48400835b,0x311e20,0x161c2e,
0x17ec3a,0x51874,0x26002125e94f96cc245343f285817910fe65202a1d83cc3c15d6a9f9a041d213af7ff816a4afe7fba5ebd49fa80d50621b6c0a61e31b,0x9800204013f796ea090c10fc9b6816dcafe79080a8760f2dbe124f94f95f007484ebdfff8579aa7e5e3697af5273a80d5416edb6c6296ea39b,
0x51874,0x245343f5c805e443fbb205a6183dca02ed0afea54658c22f54e15bfa9fbff0f334a7dab5630ea1b43995ca0801297,0x4c0021e5814fb8b60bc2abfaa9e04013f7bb32121821fb1360b4c307bb1432c6117aeda15cea9fbfff58c3a938a1db5a00f57664400735b,0x17ec3a,
0x51874,0x260002057134f9e49c0bc987f2e228489e87e4cfe0af5d4fcb5ea0e8a9d7bfffc249529f29aa016f0afe4fdba5ebd46e9a80cb505969b722ca596941b,0x169716,0x2600204013f7bf980b8157f5db857c4a7efff090b90fdc36054d307bf78247629f79c0cb0645ed75a5ebd52da80f50fe9a010afe631b,
0x4c002123114fbd4204013f7bf0832b8917b66c05caabfabd61216a1fb9fe1407c47bffe0556b07bfdf4bd7a9faa80e68800680415fff35b,0x51874,0x1300040bc987f63981227a1fa8c705bc9a7dfff8cacc45e96383ca629f5a100bc7abf8ec20ae9d4fd9ce5630e9ae54306958208800a399,0x169716,
0x1300204013f7afb02f32afe3d8121721fa978cacc45e9e41e4414fadb02dd0d3effe15d8a9fb27d630e9c2a17f680355f610012db,0x1300204013f7bdb8caa645ed1a0b5fb07bd9878e853eec81216a1fb6e0578aa7effe0bd62bfa665630ea34a1ef680457b710022db,0x161c2e,0x17ec3a,
0x51874,0x4c00205a9abf94ae05eac3f9720125894f95621222a1f92e60562b4fa00015dd29f97c80e899d7bfff4bd7a8cda80e282d66dcc94b5835b,0x130002124914f93538484487e48e0056634f9bdb857b4a7e555c041a3f7950a83a2675efffe05b82bf940052f5ea103a80d3a0a856defc52a153db,0x51874,
0x98000416d869f0142024e44cf7fffc0bd587f00ef0176e57f203240b1d99f237802b8b53f202d281d2f6e2d0d474bc455,0x15a146,0x4c00215caa9f9786121121f92380b4630794721e5494f93d4041a3f795920bbc2bf9bd40e899d7bfff59cba83da0ae9b7c252b24400835b,0x98002121121f91d20f254a7c97c05752a7e58241d0d3af7ffe0b503079393020d1fbca5302f18afe6822b3975024a0a70dbf6d4a530800f39b,
0x17ec3a,0x51874,0x169716,0x26002124494f93800bd687f2a20488487e4810741cebdffe15e7a9f95380b6657f3660153cc1e52ca5ebd435a80dd052db794a52c31b,
0x15f229f93e81562c1e4f605eb43f943048ea53e4ac05bcabf99803a0475effe1220a1f91ad2f5ea10a80da09f6def527b2d9,0x169716,0x4c002123514f91c41401c77935a05c1abf99640e839d7bffe1210a1f9176041a3f7934a054f30792594bd7a7eaa80ce826b6e07549ad35b,0x558b079228245629f2330484087e46707408ebdffe05cb2bf982008347ef2528503911e4c8a5ebd3e3a80cd04c9b838a4c8319,
0x51874,0x169716,0x4c0020b59b0795340bc12bf9a0a05eb43f959615cfa9f96de122121f92041e4f94f94040e839d7bfff59cba86aa0ab9b79552a68400835b,0x4c000215d9a9f957c805eb43f94b880e811d7bfffe0bcaabf9201a1220a1f91a8e1e4614f933320b7c34f9ac6159cba8418a0a4a9b7be7528b204007845b,
0x314340,0x169716,0x130021e4094fb9701036fdef361210a1fb5702f38afe9f615dba9fbff8cac445ecea0b57b07bb35652ea15a1e86835579b10022db,0x40dbf7be202f5eafe97a0b61b07bc705796a7effe121021fb7a8ca9e45ed781e3714fbaad652ea0ca1f3683657c410022d9,
0x169716,0x4c0020bcfabf91be120d21f90e215dea9f93f80e809d7bffe041a3f7931c1e3f14f91ae0b7734f982959cba7baa09adb84552638400735b,0xb7f34f96a615e8a9f92bc0bd9abf90f61e3594f90ec120d21f907e0e7d9d7bffe041a3f7924f59cba78ea0945b8715249c4007359
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified11 : check rules ![404748, 205650, 47700, 189000, 400000, 186300, 23850, 173250] tree11 = true := by decide +kernel

private lemma part11 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 189000, 400000, 186300, 23850, 173250] v) : False :=
  sound rules v hm tree11 _ hb verified11

set_option maxRecDepth 10000 in
private def tree12 : Tree := (decode 40 [
0x45dfc,0x31b2a0,0x142ffe,0x260020589ccf9b18248843f0dd83a4075e53105c295fcdb4127d267b9a02b5253f32350555bffea555315,
0x173157f315615be29f969807448ebdfff8490487e50a00b1b99f32b541429bfffa9428391,0x142ffe,0x2b5f53f2e0247943f27c0bcc87f28c1d113af7fc169c69f3ba8286ffd49f251,0xb5eb4f94b902f361fc777049c699efffc2b8953f201b40e89b8bc28e8738f,
0x31b2a0,0x142ffe,0x51874,0x4c004243d43f27402e4eafe61402c6667cc600e901d7bffc2b7253f2c8504e9bffea4e8313,
0x241743f25bc08667ef25bc165a60f21e02b9253f29481d203af7ffc174557f14b6825c6fffd496f353,0x51874,0x98000817c50fe39f20ae714fc7cac0b5f34f9483424e14cf7fffd03999b8ccca3999411,0x17ec3a,
0x4c002120b21f91ee15de29f962a055834f9ba804333f795300e891d7bffe05a62bf94c6125794f92a34bd7a7b0a80da82a66e13d4a9835b,0x130004241643f23dc15c6a9f93b902c9a67cb1f83a2475efffc176b57f28fd411edbfffa91ee393,0x142ffe,0x51874,
0x4c004172e57f011049bc99efff05a91a7ca3015bfa9f8fe0081e7ef1c6d038db8e4a38d313,0x260008573ea7e4c00174b57f14240e889d7bfff0225dfbc8ce8481087e4674166260f1de94119dbfffa919d395,0x31d7c0,0x51874,
0x9800408027ef22c4175157f0014242b43f22c42ba353f25581d043af7ffc16c169f313a822c6fffd48b1355,0x480e87e43016c869f2900bb7abf827021fdfbc8605786a7e4581d043af7ff410dbffa90c293,0x39fa75e5f90225dfbc0780598ccf86405c83b8f5c4d0185bffea18330f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified12 : check rules ![409500, 205650, 47700, 173250, 404748, 186300, 23850, 157500] tree12 = true := by decide +kernel

private lemma part12 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 173250, 404748, 186300, 23850, 157500] v) : False :=
  sound rules v hm tree12 _ hb verified12

set_option maxRecDepth 10000 in
private def tree13 : Tree := (decode 40 [
0x45dfc,0x31b2a0,0x161c2e,0x3a384,
0x980040b1d99f23b00ba087f0114173a57f22d02b8753f209824e64cf7ffc16a860f010281d76e28d475c355,0x17ec3a,0xe831d7bfe05e0c3f976122d21f92615d3a9f980126194f94c059cabf9440560b4f9ff4bd7a86a81282d6de54b4259,0x9800424df4cf7ffc2b7853f20240bc187f07040afc90f1c8c175757f216281c96e3714723353,
0x17ec3a,0x3a384,0x26002055ab0795c80b4257f366848ee87e48a02e8e1fcbb40e7d1d7bffc2bb153f2e20497253e4e8a5ebd400a80e50575b7fea57231b,0x98002122b21f91810af454fca76017870fe54e40ae169f377805af2bf928f073e8ebdfff8493653e4bbe97af5000a80e341471b7ffa947039b,
0x3a384,0x98002126ea67bfff05bc9a7c961017470fe3cc42b8253f1f8140e25b8ed28e25391,0x318d80,0x245643f2300b2499f2b8177b57f2742b9b53f25c1cfa3af7fe8236ffd48c251,
0x9800416ce60f1ac00bc387f1bc82ba153f1ccc24d14cf7ffc177e57f087281ac6e53d46b0353,0x161c2e,0x3a384,0x98004174157f0d680bad87f25e81cf83af7ffc16af60f23a8246e43f23a82b9353f26fa823b6fffd48ea355,
0x98000042bb353f244714244c43f225ae00bce87f2345a4175e57f0c79801cf83af7ffffc16af60f225ae28225ae6fffffd4896b8555,0x31d7c0,0x3a384,0x130004246a43f21ee0bb22bf938c0aedd4fc8eb839da75efffc0b2a99f29e5410f9bfffa90f7393,
0x17ec3a,0x2600205afabf9194248f29f236015c4d3e66602f261fc9c015eba9f9338244943f20b839da75efffa5ebd3cba80e504b9b868a4b931b,0x98004178157f0a2416d260f20b80bc987f21c4244943f20b81ced3af7ffc2ba753f2302820c6fffd482e355,0x5c8ab8f57b41ce73af34640b3499f0cb80bcf87f01ba80c26fffd430734f,
0x31b2a0,0x161c2e,0x17ec3a,0x51874,
0x4c00205aaabf93a805f143f952e056434f9d920e831d7bffe15e3a9f95c6121ba1f91be125294f94154bd7a862a80ee82a26de754a8735b,0x15a146,0x2600205afabf9ac0241543f2240490c53e44502199fbc9b4053eb0791701d063af7ff857a4a7e4f6a5ebd3b2a80d504ddb89aa4da31b,0x2600205b8abf992008667ef25283a0075efff0af9d4fc94c123914f9058241443f2170151ec1e42ca5ebd39fa80d504a5b8c0a4a531b,
0x51874,0x980008572ea7e3c7302f8a1fc6fc60b6f34f92ebc24d94cf7fffd0378db90e4a378d411,0x318d80,0xaf590f1a705e3d5fc76824d34cf7ff02135fbc1bc2baf53f1caa06c6e4f51b02d1,
0x10ccfde01540b2d99f1f740bc92bf8e220aed54fc6e98499a99efffc16a860f009940d21b97028d1f393,0x17ec3a,0x51874,0x169716,
0x15ee29f93602f8a1fc9a016d0afe6600aa260f266121aa1f90e073e8ebdff848fa53e49297af500a80f4135b7fa933299,0x4c002121a21f909e05f143f9280140247792760573b4f98da0e7a9d7bffe123494f919a05bd2bf91894bd7a7d7a80de824f6e0c9493b35b,0x169716,0x98002122f14f8fd502b79a7cb02810ccfde474428098ef23f6120a21f907e073e8ebdfff81708afe466697af4e2fa80c9411fdb8fd291fb39b,
0x2600020576b4f9589c244a29f1fa10482687e42da02199fbc895805cb2bf911481cf53af7fff8505111e4788a5ebd37b7a80c5504789b9090a478841b,0x51874,0x169716,0x2600040be287f21fe0aead4fc8ff0243543f21ca073e8ebdfffc16ee69f2d0ea08736ffff521ca3d3,
0x318d80,0x4c0021e4294f8c0805ee43f8ee60b7db4f934a15dca9f8f721266a67bffe0bcc2bf8b575a53a537a0771b43951d704005359,0x13000416ce60f199a05f143f8ce005e6d5fc1f48577ea7e356424c84cf7fff40ccdb99928ccd393,0x318d80,
0x169716,0x1e3d94f90a02de2d3e5a015e1a9f9310109afde498120a21f905039f475effe0bd12bf9135694e9d3a0956e2c524c10022d9,0x980021e3394f8ff70af5d4fc8f78482687e3ff0170169f2a500426bf791a1073d4ebdfff82f6cafe4206b4a74e52a08ecdc6b548d08800e39b,0x169716,
0x260008166133e3ce42bc953f1a280b7a34f804c05e955fc6ac010ccfde010024c64cf7fff40cadb9a9a8cac395,0x2600020bdcabf9491816ce60f1e8a010ccfde4404073bcebdfffe1206a1f8f7f42bde53f225a078c853e3c46ad69d363fa089e372701488082003b41b,0x161c2e,0x31d7c0,
0x51874,0x1214a1f908d008027ef211a039f075effff0af354fc88140b55b0790848177857f0bde504235bfffea4234413,0x17ec3a,0x4c00205b92bf97fa1203a1f8ffc0e7c1d7bffe043fbf791e014022c791e0123d14f8f7e0548b078f9b4bd7a6cda80ca823c6e4ed48f035b,
0x240743f2001cf83af7fc179557f0e0087f7ef20016ab60f1bc2bbb53f21a8206ffd480253,0x9800040b0990f0993408977ef0283c5c55eef7fffe80ae16f51e942b8544f,0x31d7c0,0x17ec3a,
0x51874,0x4c0021406ac791ba04013f791ba123894f910e05bdabf96d60e769d7bffe055b30791b0121421f8fcd4bd7a791a80e282376e23148dd35b,0x2600021203a1f8f464245229f1c7f0172eafe3f28021fdfbc838c0e769d7bfffc282858f20e3015dcd3e4c8fa5ebd3451a80c25041c5b9c9ea41c641b,0x51874,
0x2600081004fde3f34170169f29020bcfabf8009073b4ebdfff8485087e3f342bc553f20bf40fcdbfffa8fcd395,0x169716,0x98004240743f1e8c0b3599f253417a857f20a41ced3af7ffc2bcf53f1f5681e96fffd47a3353,0x26000857c8a7e3c0c16d260f1a1c1203a1f8ef4021fdfbc77a02f78afe17201ce83af7fff40ef5bfffa8ef4395,
0x980008167b33e18741722ae3d5ed20e739d79a32c08977ef01f7d01835bfffea1835411
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified13 : check rules ![409500, 205650, 47700, 189000, 404748, 186300, 23850, 173250] tree13 = true := by decide +kernel

private lemma part13 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 189000, 404748, 186300, 23850, 173250] v) : False :=
  sound rules v hm tree13 _ hb verified13

set_option maxRecDepth 10000 in
private def tree14 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified14 : check rules ![409500, 225000, 47700, 189000, 400000, 205650, 23850, 157500] tree14 = true := by decide +kernel

private lemma part14 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 47700, 189000, 400000, 205650, 23850, 157500] v) : False :=
  sound rules v hm tree14 _ hb verified14

set_option maxRecDepth 10000 in
private def tree15 : Tree := (decode 40 [
0x316860,0x114db6,0x146132,0x7474c,
0x13008482687e728490b93e7003b1a75e6681522afeff8107ae5e6385044b1e7283c4241e830141ad3ebdc443ed92a24a0e54e525b,0x26008468e2de94c0ac357f7fe1107d77b5507634ebc99050a0b1e7581e2120f4fe0420ba79c10919327cf9c443ee2d513e83ea9f329b,0x7474c,0x4c0021209a1f99e612a894f99b40ec69d7bffe04dd3079a3215d429fa4ec04793f7a2900565abfb7fb32a7a885a81f684526dde9514835b,
0x158f8a,0x26002127494fa3d4280888f4308468e2de83007634ebdf5e0570abfa1cc084174f472044615defff9521d6cea83b508f5b478a8f531b,0x10579e,0x980204cb307a810a255bbd4084a2253ea04234716f45615c5a9fa5902b795fdff83b1a75ee967617572a8234281b462a8129b,
0x4c0020ebb1d7bffe15dc29f9d6a11a38b79c8604b83f79c0004dd30791b2127314f91b205812bfabe93b0ba6d0a814683806eded4e0035b,0x146132,0x7474c,0x15a6afeffc1d613af3d4100457f9c00916727ce00107ae5e6601dc320f4c2142fac79bc088febbd5fc443ee4f514683829c0299,
0x3ac275e648234716f49a0582abfbff090d727cf78445b5ded241dc320f5941446ac79d002105d3cea4443eeef516683e29ef299,0x7474c,0x1243ce,0x4c00215eba9f9f220eb09d7bffe1208a1f97f2040fc379f9604ef3079e9c127e14f9e340577abfb35b32a7ab4ba829683f36d2d14fcb35b,
0x158f8a,0x980204123a79b702bc95fd7b813dac1e714241043f2f6125314f9bf0a08223cda83a9e75effe5487566a83141c5b4ca9c529b,0x9800215e729f9a840280983c9c98482087e57280b1357f4ea804793f799d30753cebdfff849a453e4cea76174f30a816b419d5b867a99d339b,0x311e20,
0x158f8a,0x13002124794fa30850b911e7980eb09d7bff8468e2de8f21448377a038449f5deed205922bf9c1ca90ead3a82fa1186de554612db,0x1243ce,0x13002125e14fa16814b8d3edd415eba9f9d603ac275effe11a38b7a0581648afe7061444377a16cec2ead3a820a10b6dd3542d2db,
0x124914f9edc234716f3ed0503f11e6b10a221bbcf020ea79d7bffc2271aef62b81690afe6619d85d55ca81e507b9b7cea7b7319,0x158f8a,0x260021435c479d001d503af7ff8463e2de9380a279bbcf6205932bf9aac224baef7360490453e8779521d560a82f50879b8f2a87731b,0x1243ce,
0x260020ea81d7bffc231f16f35d057caa7e61002c995fcd5604b83f7982c24af29f1e9044bb5de6509d85d327a812d060dbc66a60b31b,0x13000205a52bf983f0512adde729c0e9f9d7bfff8463e2de8176124294f9dd3844dd5debfd01417447998f4ec2ea8d5a81e6a0eea6e42d53ba73db,0x114db6,0x146132,
0x7474c,0x3c0a41e6901530afeff85066b1e518109ee5e478476a2de5581344c1e4783ad075e4b048f193e51c443ec52a1da0a54a3259,0x130021430ac797081592afe74a117b8b7a09848ad93e63004263a796a03ad075effe1104577ab84443eb18a854a0c66e2e53182db,0x7474c,
0x10579e,0x1300215caa9f9fd81282fde74c050eb4fa4a0476a2de61205572bfa1904a6e53e4f40eb41d7bffcca9e9b5a81ba0ea6e7253a62db,0x2600215e229f9b881d533af7ff815a2afe785028e5a7cfd604a0bf79a88250d29f2408476a2de5b79953d34ba81ad06a5b9fea6a231b,0x158f8a,
0x123b64f99b08bdc5bd0e844535dea3c0ae757f3e0141544798002131d3cad03ad075effe548758ba83b419db7ca99b299,0x10579e,0x2600204d93f79ac822f716f3cb049ee53e3ca0268d83c79415d329f9cac0ae357f56283ad075efff9d85d2daa813506b1bdf2a6b231b,0x8017c,
0x130020ea99d7bff845ee2de72404bfbf798d01484d3e6a005762bf9d005762a7e692126694f8f54ec2e986a814a0c76f56531a2db,0x130021458377a1503aa675effe15e9a9f9c08495a53e8541120d77b9b845642de9fc0583abf9bfcec2eab6a824a10a6ed5542a2db,0x146132,0x7474c,
0x4c00815b2afeffe111c577ab383b4c41e9f80427b97988850deb1e6a211da8b79bf83a8075e7941225e4f9a8c443ee71a8aea0d453512db,0x909727cc2117b8b7ae42225aef7f8513ab1e0407500ebc04122094f8be221f636c5950fa00c231a5ca0421b,0x7474c,0x31b2a0,
0x1243ce,0x4f230791902bc95fd3901232fde61c2be553f310127114f91908ed45bcac83a8075effe654f4daa81b4189b9ba987299,0x158f8a,0x9802140fac796802125cbcb4015e8afe9ec1d2f3af7fe11da8b7947027c983cb40491853e5a25487550a8314169b65a96829b,
0x26002053734f99d41d2f3af7ff81232fde596092e0a7c80811da8b7946c2bdb53f2d48162cafe6239d85d347a814d0595b9f6a59631b,0x158f8a,0x260020429b9791741d2f3af7ff847062de56402bdd5fcc42112b5779d2c282858f26c848c993e4d99521d535a831504d9b70ea4d931b,0x1243ce,
0x126b14f8f60aef14fcbd83a5e75effc09417ef2d611c18b795902bd55fccc814aad3e67276174c2a815416dbb0296b299,0x2600204a0bf794c8238316f28d83a3e75efff092aca7c70e058c2bf9730280052f299014e2d3e5a59d85d2eca813d0531bb2ea53231b,0x31b2a0,0x158f8a,
0x260021124577ab54287b88f2eb05158dde59b08bdc5bd1ec05942bf99581d403af7ff8488d93e6cd9521d51ea82ed06cdba12a6cd31b,0x1243ce,0x14064479700896abbcb88494453e37822f716f36a05942bf99502645fbcb583a8075effe76174b6a8134171bd9a970299,0x2600020e979d7bfffc283d88f30a8845ee2de8577089aebbd73ee1451b779b4b40b4c57f2df3848f053e731d9d85d4d91a81e7d0731dba530a731d41b,
0x158f8a,0x4c002145d37785c4121fe4f86282e2bf77bffe11680b7817e112257789f32a43a28ba80c280d46eb854352357,0x1243ce,0x260020e979d7bffc09b27ef2a9044ad5de54b0a07223caf411680b79bc8249629f19501654afe5fc9d85d28aa81150579becea57a31b,
0x98002145837799e1091aca7cdd10509911e5c501d1f3af7ffe11680b7a2450899ebbd6770169aafe56f27617525ea81e741ba1bb9d29ba239b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified15 : check rules ![409500, 186300, 71550, 157500, 400000, 147600, 47700, 126000] tree15 = true := by decide +kernel

private lemma part15 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 71550, 157500, 400000, 147600, 47700, 126000] v) : False :=
  sound rules v hm tree15 _ hb verified15

set_option maxRecDepth 10000 in
private def tree16 : Tree := (decode 40 [
0x316860,0x114db6,0x146132,0x130020593abf92e048ea53e8200c9ab779b883b1a75e9961a67c47980043f95deffe11b3877a0f4443e9e7a831a1046ae454102db,
0xa309c,0x158f8a,0x26002115d8b7a9580b1557f3048443b5defff0a17223cda20ec69d7aff828e56ef4038494a53e8a79521d4c3a829d08a9b4b0a8a731b,0x10579e,
0x4c002115d8b7a89a058a2bf9a26126814fa3d60ec69d7b3e8146cb77a3d615e7a9f9cc81118577bfff3b0baa4ea81ee847b6d70951eb35b,0x97624,0x115d8b7abd075d8ebdff8516edde93024a629f498058eabf9e00af694fcf38447f5deffa761757fa825424dba9aa4c299,0xebb1d7bd68503111e720124314fa438446d5deffe11430b7b0881670afe6f8146cb77a38cec2eadfa822a1226ef454872d9,
0x158f8a,0x980205a52bf9430a4b5bbce8048c453e854232b0ef4a20ec69d7aad08826bbdff8516111e6265487510a8254215aceaa1529b,0xaeb14,0x26002112b8b7b2f00b5457f2f78492053e8e90a10a23cd920ec69d7b2f0222daef7ff851f6dde8769d85d50ea81e508e9b992a8e931b,
0xa1b223c84091c0a7d181586efbcbb0a471bbca408c543bd3b0888ebbdffa119518251,0x146132,0x260020eb09d7b288351e88f341844335defff064d5bbcd7405b52bf9468241629f44b846ce1de9a58887d476a83950899b05aa89731b,0xa309c,
0x158f8a,0x130002145bc479d82845762dec1e60eb09d7bc67816b4afe6368111ed77bfff8489853e92ae1472b779f45ca90eaaa5a82e6a12566eb58549573db,0x311e20,0x1243ce,
0x26002115d8b7ac9c247c29f47383ac275efff0893ebbde1e05adabf9a4c28cb6ef43c0507911e72e9d85d5a6a81fd08e9bb6aa8e731b,0x4c002115d8b7ab9e1435c479b0e122914fa1361130d77b6881465b779e500ea79d7bffe05bfabf97f53b0baab8a81e284276ef5d509b35b,0x1243ce,0xea81d7bfe114d0b7ade14264479b61126577ba6123794fa26146cb77a0405ae2bf9913b0baaca8228456f39513259,
0x4c002122294fa00a143d44799c40e9f9d7bffe114d0b7acca146cb779ce405c02bf96c8112ed77b4f53b0baa35a81e684016f515500535b,0x158f8a,0x15892fbcce0a4b5bbc88088a6bbdff08cac3bd5a0a40e23c8109020a7d1ba11d51b251,0x1243ce,
0x98004225716f7314291c6ef2984223daef7ffc55febef33b0289b88f2330243c29f495684956ae255255355,0x26002112b8b7be00291c6ef2900449f5defff09048a7d2e81462c47924855efbef37750975ac6ea974315,0x146132,0x1300045c5ceef7ffe113c8b7825c0853393ca4d06a8edde124a221f4559a812140761bad0a8762395,
0x114db6,0xa309c,0x158f8a,0x2600214813779edc227916f5d1050fd11e68d0885abbdffe124514fa22c0b1a57f2dd03ad075eca19521d48ca82ad088db8b4a88b31b,
0x10579e,0x4c0021400ac79ac0113c8b7adac058cabf998a1114d77bffe147a377a364125b94fa3640eb41d7b8553b0baa23a821a846c6e9ad51b235b,0x97624,0x130020ea99d7bff844f22deb84111c577bbc0502111e6ba124694fa1f01642afe6c41469377a184ec2eab6a824a10f6f66543e2db,
0x13002141d4479ac83aa675efce1117d77be8048da53e8bc147a377a1601678afe67811240b7b554ec2eaaea823a1186fff545e2db,0x158f8a,0x1100d77bfc19486ef37846201de9b0d33e23cbc122394fa0c1d683af5b0169aafe4e9521d42a82d085ae8a83219,0x10579e,
0x13002149bb779fe8442b5deffe142dc479830169cafe54c110f8b7b75048ee53e8860eb41d7b1ccec2ea3da81ea1116f2454432db,0x5b92bf956149bb779f40ea99d7b7a1447447992122694fa2e1112d77bf8110f8b7bb53b0ba97a8228466ffd517259,0xa309c,0x158f8a,
0x4c002146ac479c4214813779dfa113c8b7b614121894fa3fe05aeabf97c80ea01d7bffe111ad77bfb52a43aa3da830284806feb951ff35b,0x31b2a0,0x1243ce,0x130021124577b8d048c453e84c113c8b7af4850b711e68605af2bf97c03a8075effe14733779ed4ec2ea8fa820a1096f9b54262db,
0x2600205c12bf9598225aaef66383a5e75efff089e45bd6f21444c479878243829f3d8851ccdde6db9d85d4d9a81ed07b1beb8a7b131b,0x130002121ce4f869a851e8dde18e8112b5778a698b8afddefffe112c0b782884ec2e8a2ba8087a038b6ecb850e2d3d7,0x158f8a,0x6521bbc840351e88f1f109f450bd1d84e2dbef32008c403bd63c2221aef7ffa117545c2d1,
0x1243ce,0x26002145dc47909829376ef2728484453e8fe0887c5bdffe2b045f7998c2235aef7f5508fdae9ea8fe315,0xa4ddbbc91c2247aef7730a39223c820221f16f7ff157e6fbccb027de42f463a1166ba754582d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified16 : check rules ![409500, 186300, 95400, 157500, 400000, 147600, 71550, 126000] tree16 = true := by decide +kernel

private lemma part16 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 95400, 157500, 400000, 147600, 71550, 126000] v) : False :=
  sound rules v hm tree16 _ hb verified16

set_option maxRecDepth 10000 in
private def tree17 : Tree := (decode 40 [
0x114db6,0x7474c,0x10579e,0x16dd57f0c20b1b34f98b0948133dff85638a7e5c808f27ef24f4129b6c2927291,
0x75d8ebdffc241243f30c05951a7cf80170457f0f40ad1d4fce8408f27ef30ca0c36fff530c2d3,0x311e20,0x10579e,0x130020ad6b0795807a8453e56011a38b79e483b1a75effe15a829fa6182e22afebfe04a7bf7a055417e9d2a1066ec9540a10042db,
0x8017c,0x98020ebb1d7bff08d1c5bce407a3653e57809127ef3c40aea30795e05c695fd66056b4a7e8c6a0bf4fba0f4dd394f1080229b,0x260020ebb1d7bffc3cfd29f264045f62de7d705ce15fd4b20aea30793202b7a53f40a8129efde731a82fd393a0ea379214e62200831b,0x10579e,
0x260020ebd1d7ba6c231f16f37482b6cc1e37d025c1fbcb0a0b8c2bf942c2b5c53f33650585bffea585315,0x8017c,0x260020eb21d7bab8231f16f3458126efde21e02aa643c9240b90abf9a182b6653f30150539bffea53a315,0x577583c65822d716f37407590ebdc38173f57f21c025c1fbca0c2b8753f2c8a0a16fff52832d3,
0x7474c,0x311e20,0x1243ce,0x4c0021284267bffe04653f7948015b229f979e0b922bf997e1e9794f8be60afdb07905d505fa426a0a65b367529004009359,
0x68cd4,0x130020b4134fa72010e2fde714120821f95c856dca7e8100b96abf9a587a1053e6320ea79d7bffd417ea47a0e76db8538a10052db,0x9800404653f79a5c08e905bcb80879d453e5424174b57f32dc0ea79d7bfff0ae394fce7c02d14d3e8176a0bf501da0d72dc5c94d2e0802239b,0x1243ce,
0x2b7153f30c1d503af7fc23e716f2b0167269f340172b57f0cc08f27ef2b282b6ffd4ac253,0x68cd4,0x980042b7b53f2dd01d3f3af7ff023e716f28dc168869f3518089d7ef28d0173457f07d2828d6fffd4a34355,0x17ec3a,
0x50d307925074fcebdff85736a7e68c0b3857f460126714f925023c9fbcc1846f02de5be97af4e9a80d4185b9fa983299,0x74fcebdec02b6e53f2cb023c9fbc9d0237816f2c305d495fc6b0162b60f1dca09d6fff52742d3,0x311e20,0x1243ce,
0x8017c,0x260020eb09d7bffc174157f4dd079e853e4fb08d1c5bcd7604893f79b7415fb60f27d85708a7e7a0a82fd3c4a0dfb75414dba200831b,0x17ec3a,0x26002126314f914c0b4957f4a803ac275efff08bec5bcece15d229f9be809ef60f2298129efde681a5ebd378a80a50681bc90a68131b,
0x130021e6b14fa5b02ebeafed2415bb29fbff845f62defee0afdb07a5b0cc4e45ec2804a7bf7b8b5630e8faa1c66c43571610012db,0x17ec3a,0x8017c,0x4c002125e14f920605a9abfa314050ab07920611a38b7998e04893f798d415d729f9a5a0ea79d7bfff4bd7a751a80aa831a6eaf14c6a35b,
0x12beb6,0x2600205013078fec249d29f1fd85772a7e64708bec5bce0c0ea79d7bffc0b5c57f43d8129efde5fca5ebd35ba809d05fdbc9ca5fc31b,0x4c00215e729f9790124494f8f440ea31d7bffe117d8b79b581146577976a05b7abf97bc04a7bf796f54bd7a696a809a82de6f2994b7a35b,0x8017c,
0x260023300117b0d8176957f3948468e2dee8e02449fbdcaa0b4934fbf403ccc29f53405700a7efffac61d253a1cbb59155caa200231b,0x12beb6,0x130020bb9abf9c50cc0045ec341e5714fa4b845f62deffe0b45b4fb8605714a7ef3a04a7bf7b735630e8d0a1ba6c3556e610012db,0x1300232f6917b0d02c46c1e90c15cf29fbac845f62deffe0bc32bfacd8793653e90c04a7bf7b66d630e8bba1b46c2c56cd10012db,
0x1243ce,0x8017c,0x1d503af760508c7c5bcc6842b9153f2b6f05d215fcbcd40b1699f3232a09ea6ffff527a83d1,0x17ec3a,
0x4c002116b8b79d94125d14f8f660ea81d7bffe05a5abfa2a404b83f7985e15d8a9f99c804fa3078f674bd7a644a80a2830c6f7114c2f35b,0x581183c60822d716f34807540ebdc682b8253f2a8025c1fbc98c176657f1d9a0996fff52632d3,0x17ec3a,0x8017c,
0x125814f90000a1a60f20003a7e75efff08c7c5bccc605aa2bfa0a409377ef2e785776a7e615a5ebd34ca80ad05d1bbf8a5cf319,0x12beb6,0x26002116b8b79c142bc653f2e883a7e75efff025c1fbcb3c05af2bf97ac249129f1c6845015de58ca5ebd309a809d05a1bdc0a59e31b,0x4c002116b8b79b6005b8abf96960e9b9d7bffe04b83f7959c1144d77950a15eda9f95e4123e94f8da94bd7a5faa809a82b36f7094ace35b,
0x8017c,0xe9f9d7bb3edc2b8c53f29a0e0463e2de5e9d7024ddfbc37c1a0bb7abf95803c0ac990f2176b504b991bffffea4b98f513,0x12beb6,0x4c002116b8b79c140b48b4f95f81e5414f8e700e9f9d7bffe15cb29f98e00bbcabf96f604b83f796d759cba601a0b81bdd352dac400535b,
0x1300020bc6abf95e58792853e3782116b8b79b6083a6e75efffe04b83f795f505754a7e5da2214ed7794be5672e97a5a0b106f74c52bea100163db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified17 : check rules ![404748, 205650, 71550, 157500, 400000, 186300, 47700, 126000] tree17 = true := by decide +kernel

private lemma part17 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 71550, 157500, 400000, 186300, 47700, 126000] v) : False :=
  sound rules v hm tree17 _ hb verified17

set_option maxRecDepth 10000 in
private def tree18 : Tree := (decode 40 [
0x114db6,0x7474c,0x10579e,0x260020b21b4f9a8009417ef2d30566ca7e6df08ed45bcbe80b762bf89b41d683af7d8d05a9bffea5a6315,
0x31b2a0,0x260020ea99d7bed809197ef2a9856a6a7e64205c2d5fc8e60af33078f5023b516f2ced0555bffea553315,0x4c004171257f327047062de58302c7e67cc680ea09d7bdc02b6053f2de504f5bffea4f5313,0x31b2a0,
0x10579e,0x24f44cf7ffc2b6953f23c4171f57f0fac09917ef1f3c164f69f1faa81f46e0c147cf351,0x8017c,0xaba90f19c2b7353f21c095b7ef0c0172857f25024ea4cf7fe81e6e1d478251,
0x130004174657f189404c8bf78e870579983c45a049c699efffc2b9353f1fc140e89b8bc28e87393,0x10579e,0x9800409b27ef1d902b7653f216024e74cf7ffc172657f0fec165569f1c0a81d96e26d4764353,0x8017c,
0x4c004097f7ef1c6849bc99efff0ae014fc7ee0b97abf8c1c15ef60f118d038db8e4a38d313,0x1300042ba053f1da804d93f78dc205d315fc5de049ae99efffc15ef60f0f9540dc5b91ea8dc2393,0x7474c,0x31b2a0,
0x1243ce,0x2b7e53f22381277a67bfff02465fbc7a602e64afe2e90160d60f15ff40f4db859a8f4c391,0x68cd4,0x980041d2f3af7df00b1d99f2fe0173b57f2e242b8853f2a3423b516f283682636fffd498a353,
0x17ec3a,0x260020e979d7bffc09197ef2d10143ec1e40d09308a7c81a15d429f9814234c16f2df01674afe81ca5ebd344a80bd05a1bb42a5a231b,0x980041d2f3af793409197ef0c90175857f2ae80ad890f2130234c16f2b842b7a53f2946824c6fffd492e355,0x1243ce,
0x74bcebdef0161560f19702505fbc960238316f29b0ae294fca58173957f1d0a0966fff52582d3,0x68cd4,0x15caa9f9368174257f2aa847062de4f2023d9fbc2cc0e8f9d7bdfc0ae790f20d50475bffea473313,0x2600004175f57f1f4ba02505fbc2475c24d34cf7ffff0aed54fc71d680ae790f18150a06c086e4fde51b0214d3,
0x31b2a0,0x1243ce,0x8017c,0x9800040b2199f21e54095b7ef01a642b9e53f1f1a0174f57f2155c24e14cf7fffc160d60f0113e81ccd6e333147333455,
0x17ec3a,0x4c002113a57795ca04c8bf796d8125694f8db015df29f97d811590b79dae0ea01d7bffe05a6abf983d4bd7a5a9a80a282db6fbc14b6c35b,0x9917ef0e58176c57f28e00aca90f1e0c22b216f33e41d403af6fe42b8e53f275a823d6fffd48f4353,0x17ec3a,
0x8017c,0xe979d7bffe04adbf795b8125214f8e2e117b8b7998c050fb078e2e15e429f966e05ab2bf9e4b4bd7a5eda80aa82b76f4994adc359,0x26000205b92bf95fc81d2f3af7fff8490a53e327c02645fbca89011435779389822b216f383505000a5e5448a5ebd2bc5a809ad05449bee26a544841b,0x8017c,
0x2600020e979d7ba61c095b7ef0ce002eecafe4fdd08bdc5bcba74056c4878f74c2b9853f2674d046c5bfffea46c2415,0x318d80,0xaec14fc90a41d2f3af70a905e415fc39a422b216f317910a7abbc7d5409817ef2223a08896ffff522233d3,0x429faef176c04c8bf78d1f0933533dfff8576ca7e373c179357f0b8140d21b97028d1f391,
0x1243ce,0x8017c,0x26000424d54cf7fff0585583c4348097f7ef1b430aea94fc7444175657f156da06d16e4bc51b433d3,0x17ec3a,
0x4c0040e979d7bfde04d93f7954a125094f8c0e05a7abf96d811470b79d9615e529f95f41138d7793494bd7a50ea809e82a96fffd4aa535b,0x24cf4cf7ffc2b9a53f1cbc09b27ef1a80177357f0d04428daef16fa81a86e57d46a0351,0x31d7c0,0x8017c,
0x2bce53f1af082ef2afe25bd058e183c42a61266a67bfffc096d7ef1a3dd0347db9708a347b411,0x17ec3a,0x4c0021141d77921e05b9abf94cc123c94f8ba61403c4793ea0e8f9d7bffe04d13f793c611470b79c4d4bd7a50da8096827d6ff5d49f535b,0x980042bbd53f2154179657f0e841d1f3af6f1c09a27ef1fe442a0aef1ba0228e16f30c681fe6fffd47f9355,
0x98000409b27ef03c6c0ae790f085105c55eef7fffe80ae16f51e942b8544f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified18 : check rules ![409500, 205650, 71550, 157500, 404748, 186300, 47700, 126000] tree18 = true := by decide +kernel

private lemma part18 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 71550, 157500, 404748, 186300, 47700, 126000] v) : False :=
  sound rules v hm tree18 _ hb verified18

set_option maxRecDepth 10000 in
private def tree19 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified19 : check rules ![409500, 225000, 71550, 157500, 400000, 205650, 47700, 126000] tree19 = true := by decide +kernel

private lemma part19 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 71550, 157500, 400000, 205650, 47700, 126000] v) : False :=
  sound rules v hm tree19 _ hb verified19

set_option maxRecDepth 10000 in
private def tree20 : Tree := (decode 40 [
0xa309c,0x311e20,0x10579e,0x97624,
0x13002115d8b7a4582b5ac1e4a60b972bfac407a0e53e4a604c13f79e483b1a75effe15b7a9fa27d417e9b7a0f66fa653c910042db,0x980021e7494f906a056b583c8350450c2de9aa01d8d3af7dce0ba62bfa8b10ae414fcfc98135cfde7332a0bf4c97a0e9cdfffd4e660801b39b,0x17ec3a,0x97624,
0x26002115d8b7a23c1d763af7ff8499e53e4350ae694fcede05a02bf9cc409827ef36d814bad3e6f5a5ebd356a809d06ddbe78a6db31b,0x260020ebb1d7bffc28c16ef4bf8496253e97f08a185bd832112cd77bf340b5d57f37985774a7e808a5ebd5fca81150981bc98a97f31b,0x97624,0x13002115d8b7bff8cc9a45eb2e04c13f7b3d02cd0d3ece81e6f94f9fd056d8a7eeca0bab2bf9edd630e8cba19f6ce8567a10012db,
0x980082ee6afe52b199348bcf8011430b7bffc3cc229f39485716a7ebb4156b6fbc52c2134577ae7c09ae7ef54ed0bb9b474abb9319,0x10579e,0x97624,0x1d7a3af6b98229a16f3d100b1299f33bc2b7c53f2d98173557f318a828b6fffd4a2b351,
0x17ec3a,0x260020ebd1d7bcbc2245aef30305738a7e6fd02729fbccea11338b7a55424cd29f1c001672afe6f5a5ebd2c8a80950675bffea67531b,0x980041d7a3af6780175357f150c09ca7ef27202b6f53f2c80226716f3f9c4258aef235a82726fffd49c8355,0x17ec3a,
0x97624,0x260020eb21d7bffc0b4257f36a01342fde66d08a685bd11a112f57798b82ba753f36f8498653e3bfa5ebd304a809d066dbfaca66d31b,0x1467377a43816beafe6980eb21d7bff844ab5def2a15e3a9f9db844ce2dec4a125294fa43d2f5ead9a812a1226f8454872d9,0x97624,
0x980041d643af6c9809a17ef1138229a16f3a0c2b7853f2b880aa990f1f7c175c57f2cf6826b6fffd49aa355,0x7590ebda282b9753f288109a6bbc82c09ca7ef2540899c5bcf24177a57f133a0956fff52542d3,0x311e20,0x10579e,
0xaeb14,0x17ec3a,0x13002112b8b7b1f0497653e93215d829f9e3016a8afe6580ec69d7b67851c2dde932111fd77bffd2f5eab4a80fa1266e9c54992db,0x98010895c5bd91c3ccb29f4b80ae054fcbb028d66ef3561571afbcc30424eaef7ffa12e6a8454b82d5,
0x9800455f3bef30a04245aef7ffc29016ef32182bd053f26243cad29f4a5c223016f6dd284a66b0515297355,0xaeb14,0x17ec3a,0x26002112b8b7b5f02250aef7ff8492653e9780af694fc9ee2aed5f79aa028e16ef32850979aad0a978315,
0x112b8b7b60425faef7f8794853e9b0aea54fcb6146b3779b055b7bef35509daaea9b213,0x260010abc97de6928281788f2648212bd77bfff0f218a7d32a85202dde64b0223016f769142655ad0aaa655395,0x10579e,0x17ec3a,
0xaeb14,0x13002111e577bff85778a7e74a0ebd1d7b8d016aaafe64c111d8b7b4e051dcdde926125794fa49d2f5eaafa811a1256f4154932db,0x98010af714fc8c0249029f47e157defbcc302232aef7ff088545bdce0290e6ef2f6a1206b5f547e2d5,0xaeb14,
0x980042b8d53f2d6455cabef30c4223b16f6a80424faef7ffc3cc429f4ba428e26ef354e84ba6adb152e9355,0x98011091abbdffc55d4bef30e0a401bbcce43ca629f4a7088545bdd202bac53f28da12a6b6754a72d5,0x17ec3a,0xaeb14,
0x9218a7d2d055debef355088ec5bdc8428ee6ef31c08932bbdffc2be753f25fa12d6b0f54b42d3,0x2af4df79a02243aef7f848d053e94088545bdf0141444791c290e6ef2f5095ae8a94213,0xaeb14,0x260021e4e94fa6e8223b16f72e0ab757de6ab10982bbdffe14713779b1c2bb553f2c3d09b9ac52a9ba315,
0x29006ef34855c4bef358221516f7d83c7f29f4cc2bd453f27c4258aef7fe84d6bad533253
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified20 : check rules ![404748, 205650, 95400, 141750, 400000, 186300, 71550, 126000] tree20 = true := by decide +kernel

private lemma part20 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 95400, 141750, 400000, 186300, 71550, 126000] v) : False :=
  sound rules v hm tree20 _ hb verified20

set_option maxRecDepth 10000 in
private def tree21 : Tree := (decode 40 [
0xa309c,0x311e20,0x1243ce,0x17ec3a,
0x97624,0x98002115d8b7a0520af114fcd0e83ac275efffc09827ef3258125394f8f75089cabbcc58016ccafe67de97af4ce0a80954192dbe6ca992c39b,0x9800215f229f9b5209224a7d0dc05182dde86e01d613af7ffe11430b7ad0b02e0d5fcc90844d55deda3e97af5697a8103421b9bcad2a1b839b,0x97624,
0x98002115d8b7bfff05df55fcdcd01304fdec9b82b9453f6e1c2141577b03b0f2e0a7cf7b8cc4e45eb2f2b187452fa193ed9aed59370800439b,0x980042bb353f314428b76ef391c3c9a29f5124228616f6a44427aaef7ffc559dbef3a3685126a5a15449355,0x17ec3a,0x97624,
0x1754ea,0x115d8b7b30500f11e86330b1179d044e55defe1450b77a7816f0afe46123494fa851e8e9fa81a1469f5501d9,0x513adde71f022bb16f66f215eaa9f987a15652fbcfc1045095defffc247f29f526f42939a7bf2a937393,0xab617de7a9028c16ef34ea11430b7b8e5089f2bbdfff848c253ea2d0282d88f2cb9428b5aa122a8b4393,
0x97624,0x12beb6,0x9800845762defff198008bd10e04c13f7ad405582bef15385752a7ec1305e415fc9942145d77b0f83c9129f3fc50c59b25eac56319,0x98008aaf37de25c08aec5bdffe32f6917a34c09827ef5a28577aa7ebc610a56bbd7a00bd22bf92ac3c7d29f3e7d0c29b254ac28319,
0x26002145bb779d4c428daef7ff8450c2dee4f0af6d4fcc202ac5df79f9c3c7329f53950a75aa22aa72315,0x1243ce,0x17ec3a,0x97624,
0x9800215e8a9f983207540ebdfff81342fde5e90229a16f409205b42bf98a9089bebbcb0f8493653e372297af4ba5a8095417a5bf91297a439b,0x1467377a0320a02e23ccec83aa075efffc226716f5c6c123e94fa07b0899ebbda6801708afe5f9297af5581a81154207dbe24aa07b399,0x97624,0x11c8e6,
0x260020ea81d7bffc09a17ef2ff0796253e37e08a685bd024213d577960c2b8d53f34c02ee0afe61cace5d2e0a0c137f454bfc200331b,0x4c0022141d7794e204d0bf797081e4e94f8d6e0ea39d7bffe114d0b79f6c15d0a9f98cc0bc1abf974759cba5a9a0b99bf9552e10400535b,0x11c8e6,0x980082f1aafe3d70f24ca7ccce0ea81d7a99055a0bef2bb01394fde79f109cabbd47615d5a9fa078226716f747d09e5bffea9e5319,
0xa311bbce382bbf53f2fb0f200a7d4505598bef3bb0899c5bdccc427baef7ffa1456ac655142d3,0x17ec3a,0x97624,0x12beb6,
0x2600214573779cb41d3f3af7ff845342de98902ded5fcb74113c577ad6c2be7a4f2f8848e653e72da5ebd51aa810d072dbc28a72d31b,0x5c6abf95e428ae6ef3690502d11e5c3074dcebdffe114d0b7a5c42281aef56b848be53e6f3a5ebd4faa810506f5bc5aa6f3319,0x1754ea,0x98010a339bbcc60243d29f4eb156d2fbcf4c226716f7820a0f223ca742267aef7ffa13b6ae454eb2d5,
0xab437de7c02279aef7fe11338b7bc30a07a23cb185190dde6b8245529f5114289ab9aa88293,0x97624,0x12beb6,0x1d3f3af583c09a17ef4380229a16f7700179757f1ea0428caef5aec3c8a29f3b482bb553f47205586bef331e85776fffd55dc357,
0x74dcebd62009a17ef420155f6fbccc82bc953f44208a685bdd844296aef57905ea95fc7543c7629f39fa1566fff55582d7,0x26000214623779d3f0558fbef3f34878d853ea76c10a3abbdfffe15f3a9f97898226716f796a50a76dabafaaa76c415,0x311e20,0x1243ce,
0xaeb14,0x17ec3a,0x26002112b8b7ba28246a29f4df0ab957de71d08986bbdffe1411c47944428e16ef327d09bdabaaa9be315,0x895c5bdd03c7c29f501569afbce82bd153f2c0a359bbcdc4272aef7fa146af5501d3,
0x2134d77bffc29016ef31d8abab7de6f4088c05bdfe61425c4794083c5f29f4efd09e1ae0aa9df313,0xaeb14,0x17ec3a,0x98010895c5bdf502274aef7ff09108a7d418285388f2a7156eafbcf1028e16ef323a1416b2455062d5,
0x98010895c5bdf84281688f2d415652fbcf9c28d66ef3850f154a7d4a04285aef7ffa14a6b2955282d5,0x143cc47938829016ef2e38ab897de6e2109f2bbddd011180b7bffc3c3729f4bdd097dae14a97b313,0x1243ce,0x17ec3a,
0xaeb14,0x26002122f14fa6c8223b16f7b0851dcdde62e1573afbce1e112f577bffc283388f27b509b1ad32a9b2315,0x2255aef79c285b88f23c244029f48c55d9bef34c221516f7fc290e6ef2ca8496bbd523253,0xaeb14,
0x109cebbdfc223b16f7b0af754fcac3c7629f500a389bbcdc55aabef3aa146b55501d3,0x29006ef3203c5829f4ac426aaef78c281a88f26455b4bef364221516f7fe84b6bbd52b253,0xaeb14,0x17ec3a,
0x90d8a7d350286288f282089c2bbdef0223b16f7ff0a3b9bbcbe055bebef39da1356b6e54d42d3,0x260021412c479580223b16f7ff8789e53e9eb10a1abbdeb414713779ac45598bef3b6509edadbaa9eb315,0x98001109fabbdc1c4288888f248b0f0c4a7d1ef4221516f7fff15722fbcce4c290e6ef2b40a11ef6bbc6547bd3d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified21 : check rules ![404748, 205650, 95400, 157500, 400000, 186300, 71550, 141750] tree21 = true := by decide +kernel

private lemma part21 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 95400, 157500, 400000, 186300, 71550, 141750] v) : False :=
  sound rules v hm tree21 _ hb verified21

set_option maxRecDepth 10000 in
private def tree22 : Tree := (decode 40 [
0xa309c,0x31b2a0,0x10579e,0x97624,
0x113c8b79e1c173c57f2e08137efde231075a0ebda7815c4a9f95100aa890f1e4d04c5bffea4c4313,0x17ec3a,0x26002059dabf99882ba953f320844902de90a0279dfbcbb81120d7794d424c129f18083ad075eea9a5ebd26da808d05ddbffea5dc31b,0xaded4fca48175a57f14d10966bbc7d4224816f3ec0279dfbc92c1d683af65da0936fff524b2d3,
0x17ec3a,0x97624,0x2600215d9a9f98d4225aaef2b383aa675ef97089e45bd0b205a22bf994824b729f1a00137efde5e1a5ebd2a8a809d05e1bffea5e131b,0x260020ea99d7bffc0b6057f323844a55dee8309264a7d13e15e9a9f9b8c224816f640851b4dde89fa5ebd56ca813508a1bf8ca89f31b,
0x97624,0x980042b8553f28401d533af6af8227916f3948176357f12b04272aef200809bf7ef244682446fffd4911355,0x1d533af670224816f3bc426aaef1d009e77ef2302ba353f258178057f1328236ffd48c253,0x10579e,
0x97624,0xaba90f1bdc2b9653f26bc09de7ef101c1d553af6848225816f3b44174357f2a9682396fffd48e4353,0x176057f1004259aef15c24d34cf7fc2bb653f1c40a037ef1b281b6e4d46c251,0x31d7c0,
0x97624,0x9cf7ef1ac109cebbc5b824d14cf7ff0aee94fc700176657f0e4a06b6e5351ac2d1,0x13000424cb4cf7ffe15ed29f8d2d109aabbc53e813eafde33f8178457f0e7740cfdb980a8cfe393,0x13000117157bbdfffe0565c8783d240a037ef047dd015c5bd47aa15c240f,
0x31b2a0,0x10579e,0x17ec3a,0xaeb14,
0x125194fa4585792a7e708111c577bff8443e2dee000eb41d7bb4051f4dde91605ababf98f52f5eaaba813a1236ff0548b2d9,0x124214fa3c291a6ef2e8445f5deff087e85bdea2afe5f7984280188f21d091af2a8f213,0xaeb14,0x980044250aef1c9c2b9953f26640a097ef235c177757f14c4221f16f41201d683af623a82366fffd48d7355,
0x9801087e85bdef42bb853f2791091ebbdffc55d8bef30d0a435bbcce43ca029f4a9a12a6bd354a92d5,0x17ec3a,0xaeb14,0x260020ea99d7bc100b7c57f2da848f453e8370887c5bda921407c4798bc28fa6ef410044935dee0ba5ebd517a81250839bffea83731b,
0x98010a469bbcb28245c29f4750a0e623c87c21fa16f7ff157b6fbcc90223faef7c0a11d6bf354752d5,0xaeb14,0x2600085782a7e55dc4261aef7ffe14773779b13156fafbcd578443e2def4083c9629f4df3426f9adf0aa6f9395,0x10fd0b7bfc3c7929f49857c0a7e4a0a435bbcc82ae45f79984258aef7ad095afca93213,
0x10579e,0x17ec3a,0x26000844042dea9b82234aef51ba1409c47905707554ebd5b00524edde5af4249629f10854170dbfffa970c395,0xaeb14,
0x220216f4002ba553f234177d57f1444251aef1900a247ef2101d553af60a8216ffd484253,0x5788a7e4a84248aef7c22aee5f797b0f264a7d2205232dde63c21e016f7ff4245b0a2a44293,0x31d7c0,0x17ec3a,
0x9800211010b7b6440a485bbceee81732afe4d402245aef6be20ea09d7b7690a10623cb5b048dc53e7d5e97af51c9a810941f59bfffa9f5739b,0xaeb14,0x9800417a157f121c1d413af6230220216f3d500a167ef1f842bc753f20984262aef181681f86fffd47e1355,0x98011572afbcc1c4259aef7350af9e93c8903c7229f455087805bdffc29136ef2f2a1156c2854552d5,
0x4c000102901fbc134b8b8abddeffffc0acb90f072d540570dbd47aa8570a48f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified22 : check rules ![409500, 205650, 95400, 141750, 404748, 186300, 71550, 126000] tree22 = true := by decide +kernel

private lemma part22 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 95400, 141750, 404748, 186300, 71550, 126000] v) : False :=
  sound rules v hm tree22 _ hb verified22

set_option maxRecDepth 10000 in
private def tree23 : Tree := (decode 40 [
0xa309c,0x31b2a0,0x1243ce,0x17ec3a,
0x97624,0x98002124794f8c0c089e45bcfd8816d2afe5bec09bf7ef2b900ea01d7beb00af794fcb00844d95de4dba97af4a53a8093415c9bfffa95c839b,0x4c00205c2abf96ba123894f9f641131d77b36011240b7afac146d3779eb8140dc4798b00ea01d7bfff4bd7aa3da812283ec6feb14fb235b,0x97624,
0x318d80,0x26000844f22de6d2809b07ef228c21425778f3c05e195fc42303a8075ed7ec2ba753f24f541149bfffa9146395,0x980041d373af6b34226816f36202bad53f2370178a57f10744284aef1ca009bf7ef215a82156fffd4856355,0x11c8e6,
0x109cebbd1582bb753f3900f234a7cae0224816f6d305e515fc73409e77ef36307500ebd4a055a4bef256a1186fff545f2d7,0x1d373af52f83c7929f2a8c2bcb53f3690559bbef2568224816f6c38427caef42e809e77ef34fc17a757f1b9a84466fffd5117357,0x17ec3a,0x97624,
0x12beb6,0x26002145d3779b50246729f37383a5e75efff02df15fcade113c8b7a71c2275aef57c8501b11e5a1a5ebd4d9a811506e9bd7aa6e731b,0x26002145d37799ec227eaef53d8504d11e57b089e45bd360122994f9ac01d273af7ff8171cafe52fa5ebd4b8a810d06b1bdaaa6b031b,0x1754ea,
0x98010898ebbdffc224816f7f5090c4a7d38c28da6ef306156e2fbcf30284b88f28ea1396b4f54e32d5,0x489053ea1055a5bef3d811240b7bff0a355bbcd28505b11e56c2276aef7fd4285ad52a84293,0x97624,0x318d80,
0x12beb6,0x260020e979d7bf18227916f3c68851b5de47e026c1fbca541e4194f8bbc179a57f29785776a7e568ad29d28ca0a6b7ffd4a54200331b,0x9800844f22dee0210a5ebbd34004d83f79da83c7029f33082f5aafe367155fefbcb540e939d7ab6c2bcf53f3cd50995bffea995319,0x980010af554fc820c226816f33c705ec15fc3c684297aef1a9a026fdfbc7f941d273af6c1da07f96ffff51fe53d5,
0x12beb6,0x980045592bef25641d2f3af535c2bdf53f3454224816f6b4417ba57f1a784286aef407409e77ef33dc3c6629f29a6842e6fffd50b9359,0x980044290aef7c1c28d06ef38443c5229f516c280e88f2d305589bef3e68224816f7ffe85176b53d545b355,0x1243ce,
0x31d7c0,0x17ec3a,0x97624,0x2600215f229f93f009cf7ef27b83a5e75ef3c0920ca7c556113457791500b6a57f2a4044b02de7b2a5ebd251a808d04f9bffea4f731b,
0x260020e979d7bdf4222a16f5d4844c15debce02e195fca681411c47966c28e16ef37d848c853e72ea5ebd4b1a811d072dbffea72e31b,0x97624,0x98004178d57f10702bb353f221009cf7ef20441d2f3af6a78225816f35c44285aef1ade82046fffd4811355,0x980041d2f3af66e42bd153f1fe8427daef186c222a16f384417aa57f10a809f57ef1f2e81f36fffd47cb355,
0x9800045c55eef7fffc0ada90f07bcc0a037ef044ee80ae16f51e942b8544f,0x31d7c0,0x17ec3a,0x97624,
0x26002122d94f8ac009cf7ef24c83a3e75ef2c02e3d5fc990112c0b79e7c282d88f268844f75de43ba5ebd23aa808504d1bffea4d131b,0x4c00205d5abf92ce1429c47950011150b7ad1c0e8f9d7bd881139577aa781470b7798d8121e14f9a974bd7a8d4a810683536fffd4d4b35b,0x97624,0x13000409cf7ef18d40bd9abf86120930933dfff885315de28282bdb53f192940c6db9caa8c6a393,
0x13000110a42bbc4d1c140b4478c65c17d157f0c6f844542de01f8092f533dfffe04fabf78c1fc3c5f29f009ad03199ba0fca3197417,0x98000040b4099f0bf7245c55eef7ffffe80ae146f51eb542b85254d,0x31b2a0,0x1243ce,
0x17ec3a,0xaeb14,0x26002112d577bee0245229f4bb0508711e4c41574efbcdc6110f8b7bffc28fa6ef2f6d0979ae9ea976315,0xa469bbca421fa16f7f0a1aa23c842251aef72090d0a7d1055ddbef31a116bf5441d3,
0xaeb14,0x26000884e95def8f8280288f290a14773779ae00f1bca7d38b8443e2defffc55aebef38a142719ae9faa717395,0x9801087e85bdffc3c5229f468109aebbdc7c290d6ef2ec0a0aa23c8e855b8bef32ba11a6bf354682d5,0x17ec3a,
0xaeb14,0x260021438c479290242a29f488844db5dee9a0887c5bdffe2ae15f79b2828fa6ef2bed0911ae9ea911315,0x148d37793055cdbef310512f11e4008992bbdaa120614fa0c21fa16f7fd085afca83213,0xaeb14,
0xab397de6f03c4829f4ae147737798f10a1ebbdce8443e2deffc283488f2834259aea2a57293,0x9801087e85bdffc55a6bef31f0f0aca7d0e8427faef69e0a435bbcadc285a88f22ea10f6bf3543a2d5,0x1243ce,0x31d7c0,
0x17ec3a,0x98004220216f7ffc29216ef2b182257aef7618287288f229455e0bef3164244629f46be846c6be3551af355,0xaeb14,0x44042deffc4274aef7502ad85f79a90a3d1bbcc88501511e4c83c6929f499424daf8aa4c293,
0x9801156eafbcbf021e016f7ff0a0ca23c85429136ef2ba0f12ca7d098426caef6b1a10a6c2854262d5,0x4c00021e3294f823ce05203f785342143d4478041e213ad77838ec10fa0b7801022e2af77bffff5377a0fd8a02e3dbc4e350b6504002a459,0x17ec3a,0x4c0004220216f08d28514d11e0117089a6bbc62422e2bf77bfffc29276ef0f110483c53e1e50a5ebd1456a804f502041bbbeea2040419,
0xaeb14,0x220216f7ffc3c4229f4670284388f255455a0bef33ac4289aef6c8828fa6ef2e7284676be35519c353,0x3c2529f3fc29196ef28855aabef2e821e016f7fc286988f2084280aef63a8406c294ff253
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified23 : check rules ![409500, 205650, 95400, 157500, 404748, 186300, 71550, 141750] tree23 = true := by decide +kernel

private lemma part23 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 95400, 157500, 404748, 186300, 71550, 141750] v) : False :=
  sound rules v hm tree23 _ hb verified23

set_option maxRecDepth 10000 in
private def tree24 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified24 : check rules ![409500, 225000, 95400, 157500, 400000, 205650, 71550, 126000] tree24 = true := by decide +kernel

private lemma part24 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 157500, 400000, 205650, 71550, 126000] v) : False :=
  sound rules v hm tree24 _ hb verified24

set_option maxRecDepth 10000 in
private def tree25 : Tree := (decode 40 [
0x152616,0x146132,0x7474c,0x4c00844bf5dea981004d7f9b103a7c75e9300eb2907ab085138b1e6b4041eb9799f8485193e6c4058b2bfbffc443ef0aa8b5a0d853622db,
0x1300213f3a17a5b8449b5deffe11a38b7acec443ecb6b178a87984b668e72d3,0x7474c,0x311e20,0x158f8a,
0x2600020e9f1d7bfffc286a88f35ca045055deac3302cd55fcc650123d14f9b460240f43f309f0103ce9e63269521d5462a82c1d06e8db5768a6e8d41b,0x142ffe,0x26002140147799301d3e3af7ff85088dde6bf0929ca7cd58059aabfa7b4240f43f2d281442c1e6c29d85d516a81cd06c1b5d8a6c231b,0x68cd4,
0x130020e979d7bff8502111e5ba120721f946048fa53e5be0407ba796e0167cafe5d6054cb4fa2fcec2ea77a81ca0ba6d8852e82db,0x130020e979d7bff847482de5ee05ad2bf96985088dde5ce122e94f9860453b5de91c141944796ccec2ea6ca81ba0c36dc6530c2db,0x142ffe,0x158f8a,
0x4123a796e01628afe6260e979d7bff847ce2de586142744797e844db5de9f6123614f98c4a90ea87a82ca0c66d7a53182d9,0x4c0020e979d7bffe11f38b793d61409c47967a059babfa0ee04793f7960c124d94f9124051330791253b0ba707a815282cf6e3ed4b3d35b,0x158f8a,0x1300204123a794a847ce2de57a122014f9760166eafe598113fd77a4983a4075effe143c44796a4a90ea65a82aa0bb6d9b52ec2db,
0x68cd4,0x1300205a02bfa17047ce2de50a1418377960848e053e5aa052530796a83a4075effe140f44795a4ec2ea4ea81ba0b56db252d52db,0x26002114d577a34c28526ef2c40508111e56d02d6d5fcaba0e901d7bffc237816f30b848a053e5e19d85d49ba81bd05e1b824a5e131b,0x311e20,
0x158f8a,0x1300020e9f1d7bfff8486c53e796c11a38b7a23a05120dde66c21139577b07d816d4afe5d241457c479aa7ca90ea8b4a82a9a0f2d6e25053cb63db,0x142ffe,0x8017c,
0x130021141d77a98848ce53e6ac05a8abf97f83a7c75effe11a38b79c9050ccdde66e1414c47981cec2ea8ba81da0d66e0753562db,0x130020e9f1d7bff845f62de86c1426c4798285110dde674122394f9bb016daafe5cc113dd77ab9cec2ea8ba81da0dd6e7453762db,0x8017c,0x260020e979d7bffc234716f3888452d5de9890a199bbcba6121e94f9940285588f2dc016eaafe57a9d85d4d9a81b50651b892a65031b,
0x260020e979d7bffc287788f2db845f62de84809074a7cd0414443779750228eaef4fa01722afe54f9d85d4d9a81b50685ba3aa68231b,0x158f8a,0x980020e979d7bfff08c7c5bd18e044dd5debc20242929f3a82144f37798740a2f623ccb1816d6afe58a654875364a82a341d41b9d529d4139b,0x142ffe,
0x8017c,0x122d94f99e05a9abf96c0e979d7bfe143a377988118f8b79d6141bc479701140577a873b0ba9ba81e8346e4d4cf259,0x13002116b8b7a2983a5e75effe144ab7798a0487653e6ae05b72bf961050b711e5c4113c577aa4cec2ea6ca81da0d66ec153572db,0x8017c,
0x2600205bbabf94c828746ef2c58463e2de73d090c0a7cc26143144795b82293aef49b83a4075efff9d85d49ba81bd0615b9b0a61331b,0x26002116b8b7a1dc288588f2b70482053e6410a255bbcb1005c92bf94281d203af7ff845175de99b9d85d49ba81bd0641bb66a64131b,0x146132,0x7474c,
0x130021141d77bff81048e9e02e1004d7fa9304f2a61eb5005ac2bf84d03a4275e0522e32777838c443eda8b197a891a006851950182dd,0x1300211a38b7afb84f1a85e53605c52bf88784dba61e7321139577bffc443edf7b190a89985012d5,0x7474c,0x311e20,
0x161c2e,0x158f8a,0x980083a5e41eaab09084a7d05405ac2bfbffc240e43f40103a4275ea760a121bbce4e1448c479f0c2294aef645ca90eed8d43968424a84731b,0x68cd4,
0x122994f9660a0ee23caf8481c87e5340b6357f2aa0e909d7bff02ad9a7d0585046dde55a7617528a81b416db6ba96b299,0x1158d77a18047482de5e0142e44795a85088dde546121994f97183a4275effe05bf2bf94b4ec2ea50a81aa0b96de352e32d9,0x158f8a,0x4c008516b11e76205bdabfbff83a2a75eb7e1206a1f9f683a0441eab213dd187a0785090dde6841154577ae2ca90ef20a877a0fb53ed2db,
0x68cd4,0x1166d779e200b8757f274050c511e53b090a4a7caaa0e8a9d7bffc240d43f29785046dde4e39d85d46ea81950569b722a567319,0x4c00205d1abf930a1440c479494120494f95e211d20b797461422377933c0e8a9d7bffe11635779ed33b0ba8dda818e82bc6dfb54af135b,0x161c2e,
0x158f8a,0x13002120994f972047ce2de5ae142bb7793c045235de8ce05acabf9488513d11e55a0e899d7bffca90ea33a826a0b96dcd52e42db,0x68cd4,0x2600205b22bf944423e716f2820509111e52608ad6bbcf8c141837794101d133af7ff8488c53e5639d85d466a81a50565b734a56331b,
0x260021157577a07028526ef2830484c53e59008de05bcc0e0e899d7bffc286988f293816feafe4ea9d85d466a81a50591b88ca59031b,0x158f8a,0x260021460c4794dc0b7c57f2b0847ce2de59f0a15dbbc9380e839d7bffc22a5aef42584f1261e6349521d4cca829d059db66aa59d31b,0x68cd4,
0x4c00211655779c9e11f38b793e0141837792480e839d7bffe05c42bf929e120e14f946e1437447938f3b0ba86aa8192828e6de5d4a3735b,0x4c00205d1abf92141447447939e13f22179534142937792560e839d7bffe11625779dd411bc0b797c93b0ba86aa819282a46e3a94a8f35b,0x311e20,0x161c2e,
0x158f8a,0x1300205c6abf9458468e2de7e813e22179b885120dde5660e909d7bff851a711e5dc1142d77a92ca90ea50a827a0d46e5253512db,0x8017c,0x26002143e44795a0241329f2f90468e2de6f302e695fca08143337795181d213af7ff845555de8b79d85d49fa81a505f1b8fca5f231b,
0x4c002144ec4795f013ed2179934117d8b7a09205daabf937c0e909d7bffe144437795681151577a4df3b0ba93fa81a2831b6ea714c6d35b,0x158f8a,0x2600205d82bf92c8279b42f3940468e2de7e00a241bbca5a0e8a9d7bffc28f488f2ee045335de9ef9521d46ea8255069db9aaa69b31b,0x8017c,
0x980021450c47952102ef95fc9408468e2de6e541d153af7ffe13e821797b60a199bbc9df0457f5de83ae761751baa818f41725b95b2972439b,0x5579bef47428c188f37022b8aef7fc27af42f5e422fb16f74828886ef33a85969b9564253,0x161c2e,0x158f8a,
0x118f8b7a08289e6ef2984f6e85e6d0a38223cb41140d77a881d133af7f8171cafe4d9521d46a82d069ba6a68219,0x8017c,0x260021153d77a1b828746ef2820463e2de71f0a22a23ca4a05cdabf9310240629f2dd03a2675efff9d85d466a81a505b9ba0ea5ba31b,0x26002114fd77a43822d716f42e0515711e54e0a255bbca5613e621799001d133af7ff8176cafe4a19d85d466a81a50615bbc2a61431b,
0x158f8a,0x2600205d82bf91d4231f16f40884f1a85e71708a5abbd3780e839d7bffc289e6ef27f8520111e5a89521d435a824d0671bad2a67231b,0x8017c,0x98002145744794600a1d1bbc9850463e2de711022bdaef407013e1a1797740741cebdfff8177eafe4636761750d5a819141695ba6ca969639b,
0x4c002116b8b7a12c144ab7793c6115ad77a2cc0e839d7bffe05ed2bf91121466c47952c13d121799ef3b0ba86aa819283046f0714c0f35b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified25 : check rules ![404748, 186300, 71550, 189000, 400000, 147600, 47700, 157500] tree25 = true := by decide +kernel

private lemma part25 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 186300, 71550, 189000, 400000, 147600, 47700, 157500] v) : False :=
  sound rules v hm tree25 _ hb verified25

set_option maxRecDepth 10000 in
private def tree26 : Tree := (decode 40 [
0x152616,0x146132,0x7474c,0x4c0083a9041e0061455ac780a0485453e38211da8b7a878483393e63e112c577bffc443ecd0b17fa882a00584cc684350142dd,
0x98021123577bff08bdc5bd8804f9285e99a221f653b17550fe129b4bd293,0x7474c,0x31b2a0,0x158f8a,
0x4c00020424b97915ce14302c7926e811da8b7936c2121d64f926e80e901d7bfffe113dd779b57c059cabf943272a43a9d98a82c82824dd6de1ed4937445b,0x142ffe,0x48cbf794870a06163ca438491c53e3b0823b516f26d80e901d7bfff02ce55fceda01456c1e3b0a76174caaa813f41489ba68a9487399,0x68cd4,
0x26002141f37795080b4257f3f88505711e5270293d83caf40e891d7bffc23b516f299048c853e57a9d85d462a81bd057db7c2a57a31b,0x26002122214f96b02297aef4470509d11e52c07448ebdffe05aeabf945c234c16f322050bedde5459d85d462a81bd05adb92ea5ac31b,0x158f8a,0x4c0020417ba7850e11c18b78044113c57788002e2bf77bffe121964f85532a43a2a9a80ca80ba6ea4942e7357,
0x31d7c0,0x4c00008125afde131c0114e57784ffc048a993e0e9522e2bf77bffffcec2e874a9a805e2a02c8b6ed92950b22d4d5,0x130004229aaef099604a0bf784b317157bbdfff848a193e0de276174378a805d40571bb8b28571395,0x31b2a0,
0x158f8a,0x98002120d94f9c080a2b1bbcb96045ee2de8fbc226baef5a920e901d7bfff0a32a23cc05816daafe54125487526ea829b41c09bb1d29c0839b,0x142ffe,0x8017c,
0x13002113ed77a720489c53e63a05aa2bf95a045ee2de7921440b7797603a4075effe142344795ecec2ea4ea81da0c76e9b531d2db,0x13002113a577a900485c53e670143544795f016deafe53e1451b7797703a4075effe11590b7a39cec2ea4ea81da0ce6f1353382db,0x8017c,0x260021148577a3b0287088f296045ee2de76f09090a7cbb40e891d7bffc28816ef2a3016f0afe4f09d85d462a81bd05ddbad0a5da31b,
0x260021449c4794ac2288aef4a603a2475efff0a28dbbca88120214f981822b216f45901726afe4ca9d85d462a81bd0609bc9ea60631b,0x158f8a,0x980085174dde18b0902727c31e2e2bf77bffc22d016f033044cf5de2839521d145a80c501adbae4a1ae317,0x31d7c0,
0x485993e0c0e1146d77846981344fde13ce2e2bf77bfffcec2e8607a804ea02c96eed550b233d3,0x4c00204d93f784dc1145d77843a2e2af77bffe121464f82df3b0ba16fa804e80ae6ef6142b8355,0x146132,0x2e2e777bfff81102e5e14a20e3ce97818e84e6261e19402f5adbf8b15c443e9112a81cda02f26e32650bc73d5,
0x7474c,0x31b2a0,0x161c2e,0x158f8a,
0x260021432b7792c4288158f21c03a0c75efff02d6d5fc87e120314f92c423b516f2750451d5de72d9521d431a826504b1b934a4b131b,0x68cd4,0x26002121c94f94cc283e6ef264845675de78707418ebdffe11da8b794ac285588f273816ccafe4d19d85d431a81ad0535b824a53331b,0x5c0abf92b0287688f273845575de7d807418ebdffe11a60b798c0285f6ef2638483253e55c9d85d431a81ad055db98aa55c319,
0x158f8a,0x260021432b7791cc0b7d57f24c85144b1e40008ed45bc96011515779a681cfa3af7ff84eae61e5349521d4c1a82b50475b842a47331b,0x68cd4,0x26002141f3779160287b88f2528476a2de51908b22bbcdce0e7d1d7bffc240f29f27501712afe46b9d85d400a819504e9b884a4ea31b,
0x4c00213eba1794f811a60b7986c05d22bf912a0e7d1d7bffe144dc4792ee142fb7791ae1160d779d3d3b0ba800a819682946e79d4a4e35b,0x158f8a,0x4c002114fd7787f20417ba7855611c18b7804813f021785602e2bf77bfff2a43a2aba80ca80ba6ea4542e9357,0x31d7c0,
0x4c0008458b5de139c0496bf784f90483f93e0e582e2bf77bfffcec2e872ca805da02c96edb050b233d5,0x4c00204a0bf784e4116257784b0120d64f83682e2af77bfff3b0ba1b4a805e80ae6ee4d42b8355,0x31b2a0,0x158f8a,
0xb8b9ddefffc2292aef13a01456377867509ea50bc372045ee2de05de54874559a80c340701ba8ea8700395,0x161c2e,0x8017c,0x144bc4793c022a4aef41c04fc285e59908bdc5bcea405ce2bf92241d063af7ff85102dde4d09d85d431a81ad0591bb24a58f319,
0x26002145c447948c229caef4748176eafe46809ef90bcc6e0e831d7bffc28a36ef281045642de8a09d85d431a81ad05f5bcf6a5f431b,0x8017c,0x4c002145d44793a8117b8b79d04115d5779f8e1440b77925e05dfabf90ae0e7d1d7bffe13db217972f3b0ba800a819682c16edf94b0335b,0x4c00213caa1799b61451b77931e05ed2bf903a146d447947611590b7a22a0e7d1d7bffe1159577a22b3b0ba800a819682f26f52d4bc935b,
0x130001026c9fbc28ac13e9a1782f085c57eef7fff8456f5de108f9953d0b82a805c501645bbc6ea1646415
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified26 : check rules ![409500, 186300, 71550, 189000, 404748, 147600, 47700, 157500] tree26 = true := by decide +kernel

private lemma part26 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 71550, 189000, 404748, 147600, 47700, 157500] v) : False :=
  sound rules v hm tree26 _ hb verified26

set_option maxRecDepth 10000 in
private def tree27 : Tree := (decode 40 [
0x316860,0x152616,0x146132,0x4c0021aafc479c460e9f1d7b9b213ce217a77a2fd552f93900c9ab779a8e11b3877a9e0111d577bfff110fa92da83ae848f6ceb5523d35b,
0xa309c,0x311e20,0x158f8a,0x26002115d8b7ae781d3e3af7ff8173eafe57d0a3d223cd761130577b57028d76ef33d84fb285e83f9521d516a82ad0821bcd0a81f31b,
0x97624,0x142ffe,0x13002115d8b7a75050e311e60c1139d77ad983a7c75effe121394f9c981710afe5a0145537799dcec2ea8ba81da0e56eef53932db,0x26002115d8b7bb24289988f2e004fca85ea5d156a2fbd0ea1143577bffc28aa6ef2ef50a55a8e6aa55315,
0x98004227eaef7ffc228616f7d8455c4bef3fcc240729f51a828cb6ef2c9828bc88f2bc6851a6ac71546a355,0x158f8a,0x260020e979d7bffc229a16f5fa844b95ded2f0a40623cd0c1472b7799240ba057f29c84f9485e8369521d4d9a82a507f9be4aa7f731b,0x97624,
0x142ffe,0x13002120d94f9b98510111e5c60e979d7bff8516edde628114d0b7a85044df5deb1205c4abf956cec2ea6ca81da0dd6f4253732db,0x130021141d77a8d04fac85e6ae1453c479620516edde5a4114d0b7a768175aafe4e40e901d7bffcec2ea4ea81ba0d26f5753482db,0x9800427e242f4f30227aaef7c2828d96ef2a7028ca88f29a455c8bef3d18226716f7ffe84eb6b14953ad355,
0x158f8a,0x98010a4b5bbc900294688f2561581efbcd14224daef7ff09e350bd4b8232b0ef5cfa12d54b62d3,0x142ffe,0x26002112b8b7bffc55dfbef381044c35defbc0a471bbca3213e5a17a77828ec88f263d0995acd4a995315,
0x26002112b8b7bffc55cdbef36405238dde51b089d6bbde7814874479408279d42f52e50995acd4a995315,0x146132,0xa309c,0x130021130577bff846ce1deb2a13a4217ae54443ecddb184a87d84dd2d1,
0x9c0d0bd8419356ef210892ebbdfc4e17bef310d65623c9823200ef5da1354b1d1,0xa309c,0x311e20,0x158f8a,
0x130002115d8b7ad6d845115dec4042ff2d2f928d0526711e6ac213c0217a37083a4275efffe146bb77978fca90ea4fea826ba0fe16f65a53f823db,0x97624,0x161c2e,0x980108aec5bde845596bef43b08a6ebbdffc27b742f59c0a2fa23cc6828aa6ef307a1556a4c55552d5,
0x8aec5bdf422b1aef7f1560afbd0c28e088f350a2a9bbcc8278e42f60a166a65581d3,0x9800422a9aef7968228616f7ffc279542f5a2855a0bef3d40290088f301428cb6ef2ce6852b6ad5154ab355,0x158f8a,0x4c002149fc4799d82ff2d2f91a6114d0b7aea61472b7796d413b9217a33a0e899d7bffe1142d77b02b2a43a8cda826683e26fbf54f8935b,
0x97624,0x161c2e,0x260021465c47987c28b76ef2fc8452f5defff08a685bdfda13d5217ad38559abef422d0a9daaa4aa9b315,0x26002145bb779800229a16f7ff851db11e66c09e050bd7c02ac35f7a02422adaef7c6d0aa9aab0aaa7315,
0x521911e5ad822a5aef744613c3a17ab960a365bbca9d844ce2defffc55a4bef39554275dac51aa75c393,0x158f8a,0xa4b5bbc9846561dec4297e88f2a139da17b015796fbcd044ed5defe852a8191,0x161c2e,
0x26002112b8b7bffc292e88f29e85238dde51b156eafbcd1a13b9a17ab68228aaef75f50995acd4a995315,0xa52e23cc4023350ef68b09d310bd97855a6bef38c0a471bbcb7422a0aef7ffa15855602d1,0x146132,0x1300045c5ceef7ffe113c8b7825c0853393ca4d06a8edde124a221f4559a812140761bad0a8762395,
0x152616,0xa309c,0x31b2a0,0x158f8a,
0x26004113c8b7b15428f46ef30c044b35decfd0a43e23cca40e901d7bffc0ba057f27b84f7685e82d9521d49ba829d07d1bfd4a7ce31b,0x142ffe,0x4c002145944796e8113c8b7ac7205d2abf93c00e901d7bffe120714f9c88147337798741136577ae053b0ba937a81d283916fbc14e4435b,0x98002113c8b7ab9009f210bce3e844ff5deac9c1d123af7ffe05e4abf92190a35e23cb2b051ccdde5b1a76175189a81b941b95bf39a9b9339b,
0x4c0010a409bbc36e044f95de2b28240129f0dba2e2bf77bfff089605bc17a0523b11e000a654f4515a80a340759bb43a8759399,0x158f8a,0x98010d57e23c9182245aef7ff06521bbc8c8276f42f54913842fbcc8423100ef5eda12954a52d3,0x142ffe,
0x149bb779240290888f2228abd17de62409eb50bd276112cd77b9d0221f16f7ffd08b1ae9ea8b0313,0xa4ddbbc91c55d7bef2f80a4aa23c8f0226daef6fe09e010bd364221f16f7ffa1166ba754582d3,0xa309c,0x31b2a0,
0x158f8a,0x4c002113c8b78e50147a377884a13b22178a701140d778e222e376e7bfff2a43a385a810281226fc694488357,0x97624,0x161c2e,
0x13002113c8b7a8504f3885e6e805e92bf9120518adde5380e831d7bff851b311e55a114a577a6acec2ea18a81aa0cc6fc053312db,0xab157de780227916f7fe1462b7796a0a3e623cc184ee885eb7422aaaef76b4289abbaa88293,0x291988f2adc55a8bef3580224816f7ffc22a2aef6ee428e66ef2804277a42f53fe84ac6b53d52b0353,0x148137786d8454f5de2862e2bf77bff844b02de0bc13c7217878cca9e8a3a80aa03b6ed050eb2d5,
0x158f8a,0x9801137bafbcc80226eaef7ff06521bbc96823100ef65809c7d0bd8e8359588f2a8a13e54f92d3,0x161c2e,0xa4ddbbc920294888f25608a0abbdb0c55c4bef2de0887c5bdffc275742f514a1166ba754582d3,
0xa4ddbbc92055b0bef2c40a59223c9c0273242f54f0887c5bdffc2299aef687a1166ba754582d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified27 : check rules ![409500, 186300, 95400, 189000, 400000, 147600, 71550, 157500] tree27 = true := by decide +kernel

private lemma part27 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 95400, 189000, 400000, 147600, 71550, 157500] v) : False :=
  sound rules v hm tree27 _ hb verified27

set_option maxRecDepth 10000 in
private def tree28 : Tree := (decode 40 [
0x311e20,0x142ffe,0x68cd4,0x1300021e7014f967c05732a7e6f9c0438bf799b283a7c75efffe0baa2bfa2f682c94c1e5b2c1207a1f94a9d417ea2e5a0d236dd1a533651004a3db,
0x17ec3a,0x4653f797b847482de5740e9f1d7bff85772a7e638125914f92e81536d3e71805ae2bf97ad2f5e9f2a80ba0be6e3d52f72d9,0x32ed117b0f02ee4afec0004653f7b9f847482ded200b25307ae405714a7effe1e6194fae45630e970a1d169e9573f10012d9,0x17ec3a,
0x68cd4,0x4c002125414f942c0530b0794720438bf7970e0e979d7bffe05b2abf9f84120721f93aa15e1a9f97f14bd7a864a80c282e26de6d4b8735b,0x14aae6,0x4c00415e729f965e04653f795ca0e979d7bffe11d20b794ce05b7abf9e2c124514f9164052730791654bd7a77ea80ae82b96e4d94ae535b,
0x4c00205c12bf9c5c0530b0790b004653f794ea11d20b794520e941d7bffe123b14f90b015f1a9f95054bd7a75ca80aa829d6e5514a7535b,0x68cd4,0x4c0020438bf7b2ca0b6034fbffe0bbe2bf9478120721faa9032d9917a9f815c9a9fb7821e5c94fac7558c3a642a1979a2df56594400535b,0x14aae6,
0x4653f7bb4047482dedec15cf29fbff82f0cafeb6e32d9917b3e8793653ebd20b2eb07af4d630e954a1db69f8576810012d9,0x130020bccabfac081194fdef2011d20b7b9e0cb4045ed7c15d929fbff8791053ec120b38b07b04d630e947a1e56a05579010012db,0x142ffe,0x17ec3a,
0x68cd4,0x2600215d2a9f98e41d2f3af7ff847ce2de4da02d055fd09e126214f9394089d7ef2e701480c1e4e5a5ebd3efa80cd05d1b822a5ce31b,0x980020e979d7bfff09298a7c868016baafe5a1408f27ef2c5e11bc0b795d60af154fcb7e8153cd3e646297af4e06a80b541631ba35a962f39b,0x68cd4,
0x9800416a769f30201d2f3af7ff423e716f26d02b7753f2bb4175b57f0714089d7ef26c6826c6fffd49b1355,0x13b516,0x260021e5e14f91241d2f3af7ff82ecaafe7ac0ae094fcc9604793f7969c237816f2ba82c7ec1e449ace5d37ba0b6b74854b4e200331b,0x4c0021e5414f90740b2930790740e941d7bffe15cb29f97a60bbcabf9cd204793f795b411bc0b7955559cba6d8a0af5ba5952b68400635b,
0x17ec3a,0x68cd4,0x130002124e14f91e4047ce2de49cc05b3abf9d17014ccc1e479015e829f95be8113afde54e40e901d7bfffd2f5e9e33a80c1a0a9c6e1d552a723db,0x14aae6,
0x15ed29f94a83a4075effe123f14f8f7011e4fde51811bc0b794c016e0afe7020529b078f752f5e9b0a80ba0a36e9a528c2d9,0x98002123514f8f0c0a02223c9e6814ccc1e3c300b8357f35120e8d1d7bfff023c9fbc9d2046f02de520297af4d4ba80ab413cdba80293cd39b,0x68cd4,0x14aae6,
0x2600211f38b79274166660f2490796453e49205dbd5fce7e15c5a9f97e8089d7ef2b603a4075effface5d3c2a0af370fd4ad8200331b,0x1300020bc12bf9b47047ce2de484415cfa9f967b8793e53e46460e8d1d7bfff8113afde535e0b3cb079191d672e9d8da0a876e27b529af1001b3db,0x14aae6,0x1300020b333078fc00792a53e3f0015d529f962703a4075efffe04793f794c702f18afe6bfa11bc0b794c1d672e9acea0a7c6e9d75298e100183db,
0x6ea34,0x130021e4094fada0cb3645ecd204653f7b9282d92d3effe15d7a9fbca02f22afe5c611bc0b7b9c5672e931a1ca6a40572510012db,0x2600211a48b7bffc659b22f6ba078e453eb290aef94fdebe04793f7bae817a057f52f82cf2c1eb29ace5d1f7a1d83586d5d74200231b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified28 : check rules ![404748, 205650, 59625, 173250, 400000, 186300, 47700, 157500] tree28 = true := by decide +kernel

private lemma part28 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 59625, 173250, 400000, 186300, 47700, 157500] v) : False :=
  sound rules v hm tree28 _ hb verified28

set_option maxRecDepth 10000 in
private def tree29 : Tree := (decode 40 [
0x311e20,0x142ffe,0x17ec3a,0x8017c,
0x13b516,0x26002124a14f908c1d3e3af7ff8468e2de61002449fbcb6615e1a9f97ac0b6657f2ec81528d3e645a5ebd386a80a505b5bae4a5b331b,0x5bcabf9df8468e2de5e804893f795e0490053e3f8051db078fe03a6c75effe15eca9f96352f5e9bba80aa0af6ebe52bc2d9,0x1754ea,
0x2600205c0abf91a0228daef7ff8cbe245e7f408bec5bd8c81409c47a47c28816ef523048be53ea72a3d1d3f4a80e50a75a5e0aa7231b,0x13b516,0x32f3117b0c123a94fa32117d8b7bfe05c1abf9a6114ad77b5215e529fb6804a7bf7b4f500ba30a80686a6c1d5a7259,0x13002114fd77bff8cba645e856117d8b7b2d057bea7e97605cb2bf90f848c253eabc143f377aaf5402e9f2a808a1576981555e2db,
0x8017c,0x13b516,0x1300232ed117b3902ef8afec060b1b307aa885728a7effe11a38b7bd781224fdeea61e5294faa8d630e90da1d66b3e575310012db,0x1300211a38b7bfd8cb8c45ed6404893f7bbe02f20afeb9a0b25307ab785750a7effe1e4894fab7d630e8fda1e06b56577c10012db,
0x13b516,0x65da22f61a15d929fb8a08bec5bdff8854d5ded24179a57f3221e4394fa3a0253dfbdad5630e8a7435db092b5a297,0x2600215e329fb6b822fb16f7ff82f5aafe5e3197188bd8682158577b3183c7329f4650129efded37ac61d11da1a7b60e15a6e200131b,0x17ec3a,
0x8017c,0x1754ea,0x4c0020e979d7bffe11a38b79aa01430b7797c605c52bf9566140ec47961c122a94f986a1154577a3e747a3a9b2a8116830d6e1c94c3535b,0x14aae6,
0x1300211a38b7bff845615def5c32e0117b5a81224fdee90123614faa481718afe69e15ea29fbb75402e903a804a1d26b4857482db,0x1300232d6917b5a0468e2deffe05cfabf98d045755deee804893f7b93848ae53ea661400c47b94d402e8eaa804a1ca6b3f57292db,0x1754ea,0x2600205d32bf905822a1aef7ff8486c53eac408bec5bdab2141fc47a5d028816ef5158cb9a45e847a3d1d3d1a80dd0ac5a654aac431b,
0x14aae6,0x260021154d77bffc0ba957f20c845f62ded2d09134a7d5ca32e0117a24c280d88f4c4850fcddeac5a805d3d7a808d0ae5a640aae531b,0x26002121c94fac3822b3aef7ff845f62deda90a1f9bbcf302aaedf7a4e8282388f37050b0da67aab0e315,0x8017c,
0x14aae6,0x260020bd1abf99142bbc53f7b88468e2defff02449fbdd860b5f34fbd1065b322f6b6078fa53eab7ac61d1cba1d935a7d5d86200131b,0x260021e3514faa3865a022f6b60468e2defff05edd5fcbbe15e829fbb9809127ef745085975deec3ac61d199a1d235a3d5d14200131b,0x14aae6,
0x9800878c053e90605f055fc86c117d8b7bffc42baaef677057b4a7ec4115556fbc5cc32d9917a538094f7ef60ad0d15afaead12319,0x98008858b5dec81196808bd34a1403c47b04022fb16f7ff8789853e8de05f555fc82e2aa55f789e8094f7ef5fd50ce1af9cace1319,0x142ffe,0x17ec3a,
0x8017c,0x13b516,0x260020e979d7bffc231f16f308816ceafe770024ddfbcab215e829f95ec0a2d60f1d78491053e3afa5ebd32fa80a50559bc10a55931b,0x4c0020e941d7bffe118f8b797b415f2a9f94a2049bbf79492123994f8e2c1151d77950005bd2bf95494bd7a646a80a282926f06d4a4935b,
0x1754ea,0x260021447377991822d716f41281704afe566074bcebdffe122994f99d4282188f2c8845155de9efa3d1d4d9a81350675babea67531b,0x13b516,0x26002116b8b79aac2292aef27e03a5e75efff0af5d4fca9004b83f794c4246929f1a401708afe563a805d2f0a807d0531bdc2a53131b,
0x116b8b79ec845395de9280e941d7bff8172eafe526140244795185114dde618122a94f987d402ea5ea80ca0c46eae530f2d9,0x8017c,0x13b516,0x980021e4f14f8efe05a9da7cb0a03a5e75efffc2ba053f2ee6118f8b79845024ddfbcae102f06afe564ab3974ca0a0af8de1014ae10800c39b,
0x7a464,0x13002048b3f7b8c82ca4c1ea4015d2a9fbcd82f0eafeaf6118f8b7bff8cb8245ecc81e4514fa905672e8e5a1c76b94571910012db,0x260021e3e14fa4b065c122f6160856b5ded3c024ddfbda9e117c8b7bffc179657f2fa05768a7ee0aace5d154a1aab5fd95a9e200131b,0x314340,
0x13b516,0x32ea117ae8422d716f7ff85770a7ed5210a9abbd8481e4014fa0ec095f7ef65782f3aafe5e2aca5d0fea196b6349595e2001319,0x26002116b8b7bffc2bcc53f670078da53e81f197048bd7422158577af38095f7ef64202f62afe586aca5d0d4a191363095908200131b,0x13b516,
0x2153d7793108b145bcd5012e0fde5202bbe53f2ac0bd02bf9450749cebdff878fa53e33eb3974b5a0a6df194a40801299,0x9800442b1aef61243c6a29f42ec5562bef3bd422c516f79f817b457f1c182bd353f49f009707ef48641d203af5c8285d96fffd5764359,0x17ec3a,0x8017c,
0x1754ea,0x4c00205c5abf9452118f8b79b50122414f97841415c4795061152d77a2bc0e901d7bffe1437377969d47a3a937a812282f06e61d4bc235b,0x14aae6,0x2600205c6abf9444231f16f2e20126efde4ee07480ebdffe15f0a9f93dc245f29f1b28455b5de4f5a805d313a807d04edbc2aa4ee31b,
0x118f8b796f0126efde4c20e8d1d7bff81740afe4dc1407c479358489653e35a115bd779355402e984a808a09b6f0f526b2d9,0x1754ea,0x4c002116b8b7a000144737796a4121494f98421426c47950c0e901d7bffe114f577a43605d3abf93b747a3a937a812283086ec994c2135b,0x14aae6,
0x26002116b8b7b7cc22a6aef7ff85114dde76f155aafbd1e0140dc479a58244129f56c50ad9a79eaad8315,0x22d716f7385561bef49022b0aef7fc283188f360288a6ef3b8242d29f58285869f9560253,0x8017c,0x314340,
0x14aae6,0x260020b30b07a7882bc253f74102f4cafea0508c7c5bdffe04923f7b7d43c7729f4f10cb5c45ecc8aca5d16ca1bf35d295bea200131b,0x2600232cd917b3202bd653f6ff878c653e9bb08c7c5bdffe04923f7b6fc42ccaef6cb82f74afe582aca5d13da1b8b5ced5b7e200131b,0x14aae6,
0x2161577931308c2c5bcb8b0126efde4e301d193af7ffe0bd52bf932c0af214fca18878e853e35deb3974be8a09dcde4c949c60800b399,0x980020bdeabf954e10b36bbd9a6857b8a7ed8203c6029f499011858b7bfff024ddfbdab10cb3245ec76ab39743caa1ab8d7afd5ab10800339b,0x188342,0x14aae6,
0x98002116b8b7bfff08ae2bbd6f4848b053e7fd009707ef5e7a2aac5f786190af9d4fd7a48cb5c45ea1b80bc057f243943159b16dab156399,0x9800232cd917a97c08b0ebbd65e0488853e7e8022d716f7ffe140ac47af53025c1fbd72a017a6afe45a8554ebef081b430adb142ab0ad399,0x116b8b7bff857c4a7e83c1e2c94f8f20aa8b7deba02163577954d77fe418a07a6a2f51e410012d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified29 : check rules ![404748, 205650, 71550, 173250, 400000, 186300, 59625, 157500] tree29 = true := by decide +kernel

private lemma part29 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 71550, 173250, 400000, 186300, 59625, 157500] v) : False :=
  sound rules v hm tree29 _ hb verified29

set_option maxRecDepth 10000 in
private def tree30 : Tree := (decode 40 [
0x311e20,0x161c2e,0x17ec3a,0x68cd4,
0x15a146,0x2600215ec29f95780a7460f257810e2fde548090390fc960124014f92781d213af7ff816f0afe72ba5ebd407a80bd0549b7f0a54831b,0x4c00205c5abf9b020438bf794460543b0792160e8d9d7bffe123614f91da1206a1f92741402c4794634bd7a7e9a80b6828c6e0594a3135b,0x1754ea,
0x980021161d779fa50a09a23ca7c047482de58d01d213af7ffe122594f965f0a105bbcac981726afe50de8f47527fa810741661b781a965f39b,0x15a146,0x53a307b28848c453eca204653f7bf5847482defa805caabfae98cb3445ee9815ef29fbffd402e965a806a1fb6a2257eb2d9,0x130021405c47ba081194fdee5a11d20b7ba60489c53eb9c32c4117b5c81750afe5a2056b34fbffd402e930a805a1d069f257412db,
0x68cd4,0x15a146,0x130020438bf7b3d82d9ed3effe1e4914fad602f1eafe4d8120721fad38cb1845eb2615d3a9fb77d630e97aa1a068bc567b10012db,0x130020bd1abfa94810e2fdef4632bc917b5a82d30c1ed8c1206a1fb65878fc53ed5e15dda9fbffd630e9aaa1ea68dd57a310012db,
0x15a146,0x1300204653f7ba3047482dee2a15e329fbc402f5aafe58e1e3a14fae70cb1845ed340b6b34fbffd630e925a1d269f3574610012db,0x1300204653f7bf1078c053ec9611d20b7be80caf245ee900b4c307b25857b4a7effe0be02bfa885630e927a1f96a2057e210012db,0x17ec3a,
0x68cd4,0x1754ea,0x1300020e8a9d7bfff8505f11e511e05ce2bf932f8481a87e4e621410b7793fc8488253e52be116fd779c7d51e8ea374a80fca0a786dc8b529e13db,0x169716,
0x438bf7bfc245829f6f8caea45ee802a6983dc405cf2bfabc240d43f7585000a5effa805d3aa80d101a3aaff219,0x13002122214faf5010e2fded34140ac47b5f0cac445ec3c1206a1fb2b81762afe496057734fbffd402e96ba806a1b068bf56be2db,0x1754ea,0x9800205dc2bf8fca08e905bd82d845b35defffc284e88f57b0121114faea71960c8bd36b05082ddeacf28f474f08a80d742ea9a1a52aea739b,
0x169716,0x260021170d77bffc08ca7ef715847482deefc090e8a7d7941410c47ba9c657522f6be01776afe544a805d22ba804d0ea9a7c4aea731b,0x2600205e72bf8ed423a416f62d0484c53ebf7195888bd466141ac47ad0022ecaef7ff8507eddeb5ea805d39ca80850bf9a1aeabf731b,0x68cd4,
0x169716,0x130021e3514faf5810e2fded8632b3117b07057a0a7edda1206a1fb1102f6cafe4900b7734fbffd630e967a1b268c456c310012db,0x57c8a7eff810e2fdefe8caa645ee802d7ec1ee18481a87eeb078ae53ede82f94afe965630e99288068e95fd257,0x169716,
0x2600204653f7bc0023a416f7990cacc45ee120a01a23de2e1e2694fb04042f2aef7ff82fa8afe524ac61d202a1e3b50415e2e200131b,0x260021e1c94fb10408ca7ef76b847482def9d1954c8bdc48217f577bffc281b88f7a002800a9e4cbac61d1cca1e8b503d5e80200131b,0x161c2e,0x17ec3a,
0x68cd4,0x15a146,0x4c002053c307907211f38b7919e15f2a9f939005bcabf9a9a044ebf79382123a14f90720e899d7bfff4bd7a745a80ba82706e2f549c135b,0x98002123014f902a08f9c5bc8ca0502511e4c700a8b60f20540e869d7bfff02275fbc96201718afe64b297af4e45a80b74131db8dfa931c39b,
0x1754ea,0x9800214273779490090fca7caca81728afe4cd8237816f2d8c1419c4793fa0744cebdfff845835de7a768f475199a811341595b879a959539b,0x15a146,0x1400d0792d848ac53e39205cb2bf932811e4fde4b41164577940846f02de4f40e899d7bffd402e9a1a808a0976ea5525b2d9,
0x98002122114f8e3a02ea55fc92f83a1a75efffc22d3aef275a04793f7922708de05bc9f48503311e4a7ea0174cd2a8081412a1bab42929f39b,0x68cd4,0x15a146,0x4c000211f38b7919e20bcb2bf932c01e4594f90ce615da29f95078044ebf793efa0e899d7bfffe0b6ab4f972e559cba73c2a0a125b8c61527df44006945b,
0x62fbc,0x1300211f38b7b6805770a7effe04363f7bce82f34afea5632ba917b6702d40c1ed941e3b94fb655672e9b7a1e968d4579d10022db,0x260020bd4abfa8c0657522f70e85790a7efff02275fbdef80b50307b43823ac16f782078d253ed0eace5d2d5a1f134d555ef8200331b,0x314340,
0x15a146,0x2600215e629fbfe0168860f60982f60afea670f1b4a7d826046f3f7be14658822f71a046f02defffaca5d21fa1f1b54f55f0a200231b,0x260020be1abfa6642be053f7b3011bcfdef46195d48bdc680b4e307af88237816f7ff878b453ebe2aca5d1e8a1e9b54bd5e8c200231b,0x15a146,
0x1300021e3514f8e3082f66afe5d920b463078e3083a1a75efffe15e929f9324046c42de4f8404793f792b85672e995fa09736ebf452570100173db,0x9800215f329fbb7408d885bdfff878ae53eb3e817c757f2a8632b9917b76c023c9fbddaa885d35def17ab3974634a1db6d5bbd5daa8800639b,0x17ec3a,0x68cd4,
0x1754ea,0x13000211f38b792d50505cdde4ae6141dc4792fc03a0e75efffe121a14f93d8845bb5de6c4c05ceabf923251e8ea1aaa8106a09ec6de5f527b13db,0x169716,0x4c00211f38b7911605cfabf97a40e839d7bffe1406c47923e044ebf79200122614f8f6a054f3078f6b500ba700a808e82486e405491f35b,
0x13000211f38b7912403a0475efffe05d92bf91740504511e47e8121c14f8f400113afde45761177d77944ed402e9b92a808aa08fd6e476523f43db,0x1754ea,0x98000205dcabf91a980a16e23c97ea8482a53e51cc81d073af7fffe142737792b8c08b5abbce157846f02de5a2ea8f4750d50a8105b414731b8d8b29473249b,0x169716,
0x130002121714fad4c845bd5def6dc32b8917b62e01778afe53a604793f7b843846f02defffe1416c47baea5402e8cc1a8040a1d756a991575d43db,0x980021426377accd08de05bda2c8cabc45ea0d0284188f588c120c94fafad08ba6bbdfff8179eafe39bea0174e12a808f42fada2eeaafad39b,0x68cd4,0x314340,
0x169716,0x260020bdcabfa72c2bd653f7ff847ce2dee5d195888bdcb20b57b07b6583c6429f6cb0110efdefb5aca5d2f6a1f83488d5f6a200231b,0x260021400b57bffc16c360f6e9047ce2deee305f355fd29432a7917bb903c5029f6eb0110efdefffaca5d2d4a201348b55ffe200231b,0x169716,
0x1300020b59b07b54d857b8a7efffe32b0117ba0f8113afdefcec0bde2bfa69b078c253ed53611e70b7bb9c5672e9505a1fb1696f457e76100133db,0x980021404447bfff05b1d83db038789a53ed81c654d22f76a6044ebf7bf7c08f385bdeb782fa0afe90f6b39749caa2012d2e415fff8800939b,0x314340,0x169716,
0x17d757f286046f3f7bb4195888bdc00501b11ef04237816f7fe1e2314faee10bcebbdf15652e8d743c5aa2abc1297,0x26002217fd77bc70282188f766011bcfdee4f0501d9bc9421e1994fae7c237816f7ff8ca9e45edb7aca5d16ba1da353e15d98200131b,0x188342,0x169716,
0x1178577bb00a04e23dd1817a4afe4e0656022f6c8121f94fac608d885bdff811e4fdee46b0e7455a80343a5ab32ba3299,0x26002117dd77b9a8242b29f57f817cf51e46e195348bda9011b10b7bffc08f27ef6e08505111ee53ac39d118a80150e55aaf2ae5331b,0x2180577bb00f10ca7d6c02822cde348280e88f6c22a865f790308d885bdff8caa045e99808f27ef6ab43a9aac2ba7297
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified30 : check rules ![404748, 205650, 59625, 189000, 400000, 186300, 47700, 173250] tree30 = true := by decide +kernel

private lemma part30 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 59625, 189000, 400000, 186300, 47700, 173250] v) : False :=
  sound rules v hm tree30 _ hb verified30

set_option maxRecDepth 10000 in
private def tree31 : Tree := (decode 40 [
0x311e20,0x161c2e,0x17ec3a,0x8017c,
0x1754ea,0x5d7abf9024284788f5190457b5defff08d1c5bd98e1430b77a9f4242c29f59b8cb5045e8faa3d1d3cfa80dd0b39a41eab37319,0x15a146,0x260021162d77bffc281788f5260488653eb5708d1c5bd93a05d92bf9020285e6ef58d8cb3445e94da805d3d0a808d0b59a410ab5731b,
0x260021167d77bffc234716f6880505911ea77196208bd2ec142f377ac28242f29f5c00178aafe3d8a805d3b6a80850b81a434ab8031b,0x1754ea,0x22b6aef7fc286888f36c5566bef4a822fb16f72c28816ef384240d29f58e85969b5563253,0x9094a7d6d022fb16f7320a13623ce7822c9aef7ff0a1f9bbcf485553bef4bba16d69b555b42d3,
0x8017c,0x15a146,0x1300215f229fb97878ac53ea6411a38b7bff885ad5dee5004893f7b940cb1845ed6a0be52bf95ed630e8b2a1ca6b3f572810012db,0x2170d77b9195e48bd20788453ea8552ebef2011a38b7bf0a04a23d981224fdec817de57f1d439ac2b8197,
0x15a146,0x50f6dde83042cfaef7fe117d8b7b8e0f0e0a7d700aa817de9a0281e88f3b542e1a6c2ae0293,0x784a53ebb0287b6ef420117d8b7bb0154d6fbd3b085b75deffc283388f3d142eda702aec293,0x17ec3a,
0x8017c,0x1754ea,0x98004234716f6e4c2401cbf5ca028616ef3b7422d3aef7ffc554abef5020286e88f3c6e85ca691c15728355,0x169716,
0x26002120d94faeb4234716f6c5850bcdde80a154dafbd4341420c479f2822daaef7ffd0bada45cabad315,0x980108b9abbdffc285488f40108d1c5bdc18552bbef52d0901ca7d7bc285e6ef40da17c692155ef2d5,0x1754ea,0x98011554afbd2fc288d88f3a808bec5bde0422ccaef7ff0a205bbce6c27ca42f5e7a16e69c755ba2d5,
0x2a9f5f7a7827e442f5e050e911e7a08bec5bdec1170577bfc287e6ef3dd0bda74abc213,0x8017c,0x169716,0x980082838cde3800a09e23d9d832b3117a604234716f7ff8aa477de36a02449fbd8d61e1794faa0c42ecaef6f650dedabf4adea319,
0x260021e0d94fb0a0285c6ef45b0507711e86808d1c5bdc322a8c5f7aa2042f8aef7ffd0c29a48aac28315,0x154aafbd403c1129f600a1edbbd0822fb16f7b10bcabbdfc285a88f40a1869d5601d3,0x161c2e,0x17ec3a,
0x8017c,0x1754ea,0x9800205d82bf92a508c7c5bcd7a050a911e4fdc22baaef3fae120f94f963a0744cebdfff850dcdde52328f475199a811341639b9e8a963a39b,0x15a146,
0x980021412c47a8820a1adbbd5d7845855defffc0bb357f1f52118f8b7b570196588bd2430486e53eb4baa0174ed4a809542d31a55f2ad2e39b,0x459b5defffc283988f3ba01435b779f7b08c7c5bdbb58aa897de9cd8242329f5bc742de5a5922ade3393,0x1754ea,0x1300102f315fc006116b8b7bcd0288e6ef374045675defff0a1d623cd6c13f3987ac40556abef4a551e8e801d0b0da848ab0e319,
0x15a146,0x26002116b8b7bbfc22bbaef7ff8aaad7de9620a229bbcefa14234479bc0241929f59750b31a830ab2e315,0x22d716f7cc2402cbf5b0554cbef4d4288a6ef3c0285a88f39022c6aef7fe85b6a2156c253,0x8017c,
0x188342,0x15a146,0x1300021404c47b60d045a95dece96122714fa5648463e2defffe049bbf7b5908cb1045eca9805e4abf947d561ce8664a800ea1b076bb0b56c1a3db,0x487453e983908c7c5bdfffe049bbf7b1274657522f51f70503f11ecae708b82bbd9da605ee2bf8f7905531bef112950d561ae134ad55f417,
0x5529bef10f0657922f54e817e457f2024231f16f7ffc09377ef66ec42e3aef6754280488f67583c5029f4c5e86c66b9bd5b18357,0x188342,0x15a146,0x45ae2def085543bef4c2121814fadf0a0ae23cea0459d5deffc28876ef40d42e1a83aadf293,
0x26002116b8b7be4c22d9aef7ff8aa717de9be0a10223cf0c120e94faea428876ef41250ba9a882aba9315,0x4c002116b8b7bffe1412c47a1822a985f7ad48216ed7794781e1914f8f035dff9022a0791a8bc51e044004357,0x17ec3a,0x8017c,
0x314340,0x1754ea,0x26002143a4479df028676ef3b00463e2dee6a1552efbd3c813ef217ae8822d0aef7ffd0b85a5ccab84315,0x9800428656ef3fa0231f16f74985538bef511422e3aef7ffc285a88f3edc240f29f5e9685e96977157a5355,
0x1754ea,0x4c00213eba179520143d44792bc11858b79aa81167d779ce00e809d7bffe1437377927a05ea2bf90c947a3a839a810282986eae14a6235b,0x481253ebcec286b6ef3f1e11858b7bc150a18623cf9a845c55defffc5539bef50cd42f3da6a3aaf3b393,0x1754ea,
0x8b5c5bdf60288e6ef3900a26a23ce7427bd42f5f508b26bbdffc5555bef4a4a16d6a2455b42d3,0x26000845ae2defffc27d742f5ea814404479dfb08b76bbdfbc85114dde79505541bef4d0342e89a8bcaae86395,0x8017c,0x188342,
0x169716,0x980008102ecde3d5b08c7c5bdfffe1175d77b1e285526bef0c6d0126efdec0bf195888bd52aa121394fa59dc283388f658d50d269adeccad269419,0x551abef53428686ef44c241329f610231f16f770284788f42422f7aef7fe8616981584253,0x26000885f75defffc231f16f75362a895f7a99d0f0a4a7d86a0505d11e871028666ef47c1430d5a5e42b0d4395,
0x169716,0x22d716f7fc285488f3d43c0b29f5e0552dbef4f028876ef41042e9aef7e285e6a31578253,0x26002116b8b7bffc286788f3dd87fbe85ebbc10bd6bbdeba2a90df7a70028876ef40250ba1a8bcaba1315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified31 : check rules ![404748, 205650, 71550, 189000, 400000, 186300, 59625, 173250] tree31 = true := by decide +kernel

private lemma part31 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 71550, 189000, 400000, 186300, 59625, 173250] v) : False :=
  sound rules v hm tree31 _ hb verified31

set_option maxRecDepth 10000 in
private def tree32 : Tree := (decode 40 [
0x31b2a0,0x142ffe,0x17ec3a,0x68cd4,
0x4c00215d929f96d6125c14f91440464bf7959c11da8b7936c0e901d7bffe0522b07914405a1abf9ebd4bd7a70ba80ca82b36e5cd4ace35b,0x9800205afabf955b02465fbca5d0493453e3b9c2bd253f2a620e901d7bfff08d305bcaeb01542d3e589297af4c9ba80b3414b9bb66294ba39b,0x68cd4,0x980042b8353f286008c97ef244c23b516f26401d203af7e08176257f086c16ad69f2a5a82456fffd4913355,
0x318d80,0xbbe2bf8af42b9c53f25e02cacc1e33b02415fbc8c00e901d7bcc0234c16f297d0461bffea460313,0x9800416b469f231c233616f291c09197ef21c81d183af78ac2ba253f2454177f57f0a9e821d6fffd4872355,0x17ec3a,
0x68cd4,0x13000215ee29f940e8492053e3f5405b42bf941c03a2475efffe0464bf793d08476a2de49ea055bb4f96c852f5e9b1ba80c0a09e86e6c7527a13db,0x14aae6,0x4c00205b92bf9a20048cbf7931a052bb078dbc0e891d7bffe15f3a9f931e123914f8dbc11a60b794c74bd7a615a80ae82636ee21498d35b,
0x98002115dd77938f0a05a23c96d048bc53e36b009197ef24e00e861d7bfff08d305bca6801708afe4c3a97af4bf8a80ab412d9bba3292da39b,0x68cd4,0x318d80,0x130004178557f265c15d2a9f928502c9a67cab883a2475efc4423b516f246d41149bfffa9148393,
0x24cf4cf7fe0b40b078a902325fbc6a05758a7e384178957f0e540d5b95a8d4291,0x14aae6,0x26000020b61b4f90f95809197ef2161a03a2475ef3a8e08d305bc9e34a15db29f9191b4179357f0a406d042c35bffffea42c34515,0x318d80,
0x4c0010af114fc73902f46afe3c8824cb4cf7ffe0b3eb078a4a02415fbc6f6878f453e1e9eb4a746b8a0704db12546f688007399,0x17a657f07a01232fde32b0931933dffe0b6934f8c9c2bca53f1a25032db9a8a32b311,0x142ffe,0x31d7c0,
0x68cd4,0x16b069f1e282ecaafe0dd0aee14fc7061268a67bffc08e07ef1ac50359b94ea358311,0x17ec3a,0x15ec29f93b60496bf7936605b02bf9ac4124714f8d8e0523b078d8e0e889d7bffe11900b795d74bd7a5d1a80ae826d6f17549b3359,
0x98004178257f0af8092d7ef20b41d113af77d02ba853f22f0232016f28e416b769f20e6820b6fffd482d355,0xb90171ebced02505fbc091e0e849d796d040b3499f0bf7501831bfffea182f40f,0x31d7c0,0x17ec3a,
0x68cd4,0x4c002124214f8e6211c18b7928205b4abf995204703f7928a0e821d7bffe15f1a9f92a205363078e634bd7a63ea80ba82516eac1494535b,0x98002115cd7792cc02e155fc93c0125afde47e8246629f1a34140ec47928308c805bcabc03a0875efffe97af4b3aa80a741285bc882928339b,0x68cd4,
0x98004238316f23f82bb253f222c08e07ef2054178c57f11c81d043af7c5c168560f191a82056fffd4815355,0x4c0004092d7ef191682f52afe101e0931133dfffe15e829f8cda416d569f183050322db9ba4a322d413,0x4a0bf782ad02bfe43c232839fa75e5f945c83b8f5c4d4060dbfffa860c38f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified32 : check rules ![409500, 205650, 59625, 173250, 404748, 186300, 47700, 157500] tree32 = true := by decide +kernel

private lemma part32 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 59625, 173250, 404748, 186300, 47700, 157500] v) : False :=
  sound rules v hm tree32 _ hb verified32

set_option maxRecDepth 10000 in
private def tree33 : Tree := (decode 40 [
0x31b2a0,0x142ffe,0x17ec3a,0x8017c,
0x13b516,0x4c002123d94f8d16114bd7793bc04adbf7940a117b8b7984805b4abf951c15eea9f94440e901d7bfff4bd7a5bda80a682816f4bd4a0535b,0x980021405c4793850919ca7c669016f6afe50bc095b7ef269c117b8b797fa07464ebdfff845415de4c5297af4b49a80a141385bd3ea938539b,0x1754ea,
0x2600205c1abf9480289a6ef2fb0505f11e54a08a1ebbd3300e901d7bffc22b216f42f0488c53e635a3d1d49ba813d0635bbf8a63531b,0x260002140944793e9c09917ef271c03a4075effff09174a7c609211590b79b3b82299aef244e01730afe5023a805d2a5da8078d04fa9beecea4fa741b,0x8017c,0x13b516,
0x980010256dfbc871822f716f2c800591d83c58381d203af75460aeb14fc8fb8178957f171da08726ffff521c63d5,0x318d80,0x4c0021e4214f8d3e0bccabf93860b5c34f9306117b8b797b204a4bf793ba0e8c9d7bffe15dd29f94af5a53a5bfa09f5bd1b52774400635b,0x4adbf790042baaef1d82f38afe1807444ebdd211720b79582bc053f215041bfea40213,
0x318d80,0x13b516,0x4c0020bd1abf93cc1e3d14f8c400e901d7bffe11590b79ab615e2a9f94a62154577920604c0bf793ed5a53a561a0a0dbec2527d8400535b,0x980020bdbabf92e907464ebdfff878cc53e2f3422b216f342015eca9f937b10acabbc88d01302fde4cc2b4a74a99a09acdf5ed49980800b39b,
0x13b516,0x9800422a016f2eec17a657f0d8842a9aef1bbc2bcb53f207809917ef1f881d183af709a81f86fffd47e2355,0x9800211500b79a000f18ca7c590085675de40642bdf53f257c04c8bf7929307444ebdfff82f74afe4942b5a74a06a095edfa0149498800b39b,0x17ec3a,
0x8017c,0x1754ea,0x26002143d377958422f716f38103a2475efff08a8abbd0ca05c62bf9350283888f2808487853e5a9a3d1d462a812d05a9ba9aa5a931b,0x14aae6,
0x4c002122994f8c3a04adbf7928c117b8b79740140344792aa0e891d7bffe115557791ec05c72bf9345500ba58ca808282556f501495535b,0x5d0abf92708ad6bbc8d012b6fde47822f716f2e80e861d7bff090fca7c618503911e49ea0174afa8094129bd52927299,0x1754ea,0x4c002142dc479408144d3779586114dd77a3020e891d7bffe120e94f975a11590b7a0dc05d3abf92c147a3a8c4a812a82eb6f1494bad35b,
0x14aae6,0x4c0020e891d7bffe05d52bf92b2144bb779614121a94f96e21414c47938c11590b79f681151d77a1e7500ba8c4a80ca82dc6f0654b7135b,0x5564bef489c242129f57ac283f88f34fc28976ef3a7c22b216f7adc22adaef7ffe857b6a61955eb353,0x8017c,
0x318d80,0x14aae6,0x9800215e729f937710b0ebbc8ff878e053e32e422f716f2e3404a4bf792f605eb55fc95103a2475efffeb4a74b4ca0992de911497b0800b39b,0x13000215f129f9267845ee2de5a6404a4bf7924b03a1875efffe21675779118878ba53e311a0be02bf91ddd694e9644a093c6f49f52496100163db,
0x14aae6,0x17b057f093812b6fde3230931133dffe21625778b902bd453f199d0325b9b8a323311,0x1300020be1abf91588859f5de407804adbf791bf03a0a75efffe11720b7969285000a5e46fc1e2d14f8b96d6b4e9517a08f66f6a55237e100173db,0x318d80,
0x14aae6,0x98002215ed77aa540f14ca7ced603a2475eb86422b216f737a2aacdf79b0b0a01623d07c82f94afe341409817ef419f42a4dbfffaaa4d399,0x9800442c7aef53401d0c3af5bfc3c3f29f3b30281c88f41e022b216f741c554fbef359c17de57f18e809817ef400a853d6fffd54f6359,0x14aae6,
0x980021406447922f08a805bcce003a1675efffc09917ef23ee0be6abf919010afabbc7d2078a053e2beeb5a749e2a092cdfa3d49178800b39b,0x9800108a805bdbdc017e057f180f15546fbcc3701d053af5b7202645fbcee1442c8aef4c3b0a08e23cf6b43c3c29f3647a13896ffff54e253d9,0x142ffe,0x31d7c0,
0x17ec3a,0x8017c,0x4c00205be2bf93961409447932e0e889d7bffe123794f8c4e11680b798be114f577925e04b6bf792d74bd7a54ca809e82666f8a9499735b,0x98002114b57791cf02689fbc93503a2275effd0228e16f38ac122894f8bca0a0de23c9be01730afe4bea97af49c3a80914137dbfffa937c39b,
0x8017c,0x26000885775de39642bc653f20b40e889d7b9db05e815fc31b045a02de57c0096d7ef1f9740fcdbfffa8fcb395,0x2600020bdeabf86ab02be553f1ea001344fde3d1107444ebdbf6011470b79758042b4aef19ae503d11bfffea3d11415,0x4c0001026c9fbc0e76015e921e10c5c5c55eef7ffff40570dbd47aa8570a48f,
0x17ec3a,0x31d7c0,0x8017c,0x13000205d0abf91e98507f11e4ac2122394f8c4c845a02de62fc0e821d7bfff845655de474a04b6bf7918352f5e947fa8098a09586f95c525613db,
0x4c000108aaebbc23aa050c511e008dc242929f0617004d13f78535608a385bc002a8b8afddeffffe97af42e81a802b3405b4dbbc42a85b4d499,0x13000204d93f7854f850d111e00ca1158577845e839fa75e02262e41dc781310b8abddefffe122094f8306d2f5e859ea802ca02e56f2a550b963db,0x8017c,0x31d7c0,
0x14aae6,0x13000424bf4cf7ffe2162d778af305ecd5fc25b057b4a7e3198096d7ef187340c39b9e328c39393,0x4c0010f158a7c00e8500f11e3b981cfe3af746a0be32bf859708b405bca57085a15de34c4096d7ef1d9740ee9bfffa8ee6397,0x2600022168d7787a94097f7ef11a6839fa75e57540a03a23c2cd2115e0b78800c5c55eef56ebd6f6e00285024e1bfffea24df417,
0x31d7c0,0x14aae6,0x3c4d29f0080281388f185009a27ef17d8228e16f00b424ba4cf7ffc42beaef146c17d057f0a3a81856e86d4614355,0x2600021e1c94f8a8cc1cfe3af7fff885935de3b3002689fbc86dc11470b799fc8282a88f233102fc6afe415aadadd24d7a08e1b7fc7d48cc42002b41b,
0x4c00010f124a7c0219844f82de1f19842caaef0de7a04d93f788573073f4ebc94ab0506311e13db45c55eef5d15b408eb9bffffa88eb9497
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified33 : check rules ![409500, 205650, 71550, 173250, 404748, 186300, 59625, 157500] tree33 = true := by decide +kernel

private lemma part33 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 71550, 173250, 404748, 186300, 59625, 157500] v) : False :=
  sound rules v hm tree33 _ hb verified33

set_option maxRecDepth 10000 in
private def tree34 : Tree := (decode 40 [
0x161c2e,0x17ec3a,0x68cd4,0x15a146,
0x123414f8ed016f6afe4b40e831d7bff81192fde49411da8b791d8501511e4a0056334f94dd2f5e9a3a80ca0946e7a52502d9,0x13000205c6abf9794048a853e3a8c0e801d7bfff8503f11e48b40464bf7919d0476a2de476e0547b078ea352f5e99b0a80b6a09176e8225245a3db,0x1754ea,0x980021420447930607418ebdfff8172aafe492422beaef3b3811a60b797650a169bbc9c88486453e53268f4750c4a811d414c9b970a94c939b,
0x15a146,0x98002048cbf791bb09128a7c6850172eafe48fc281088f240a0e831d7bfff08d305bca1a8458d5de4976a0174bc9a808741205bbaea920539b,0x98002141344791be02465fbc889045a35de47d41d003af7ffe05d52bf9177090d4a7c679046982de50daa0174b96a8085411c1bbc8291be39b,0x68cd4,
0x318d80,0x15a146,0x4c0010f210a7c48802f32afe2d4c16d869f204a0459bf78e510aee94fc7810499a99efffeb4a747dea0738dac09472888008399,0xb523078ed30af394fc945078e253e3b4c1d003af7ffe0459bf7920f08ed45bc8a182f58afe5a2ab4a74d27a0922dcee949078800d399,
0x15a146,0x2db6d3e45c179c57f07011ce0b791502325fbc80039fe75efa82bc053f2154101bffa900293,0x17af57f0c28498899efff02325fbc64615ea29f8ccc16a860f140d0325b9b8a323311,0x318d80,
0x15a146,0x13000215ec29f927182d20c1e35a61e3394f8d6983a0c75efffe0482bf79226046982de4f780bdb2bf9681d694e9810a092b6ee225244c100183db,0x26000021e2994f8cf9401d003af7ffff8500911e461fb10baabbc8b20a0482bf79175f8234c16f26fda02f94afe43901ad29d2f4e9a08db737736e948c3f62002f051b,0x15a146,
0x1300020bdcabf91200466c2de4f6a048cbf79195885c15de44b60e7f9d7bfff857bca7e470c1e3214f8ca4d6b4e96c2a08e36f04f5232b100193db,0x9800021405c47911ce08cd85bc9ced01232fde43b2c42ebaef211580e7c9d7bffff05f355fc8306878a053e316dab5a74b2e2a08a6ade13ed488e70800c149b,0x17ec3a,0x68cd4,
0x1754ea,0x98002141d37791cc0a12223c9080476a2de4d441cfa3af7ffe121414f931808b6abbcd148173aafe45328f475000a810f41319b87da931839b,0x169716,0x4c002122014f8df20464bf790e411da8b79156140d4479158117157792e605d02bf913e0e7d1d7bfff500ba64da8092822b6e88d48ac35b,
0x13000205d9abf908e845db5de49b0121614f8dcc8505d11e444a0464bf790498476a2de45660e7a9d7bfffd402e98d0a808da08896e8f4522253db,0x1754ea,0x13000205dcabf90ca0481253e4e88116a5779b1e050cf11e482211a60b7970d839f475efffe142d37791c6d1e8ea000a810ea09d16e731527443db,0x169716,
0x130002141d447916f01232fde41b0116e57791830484253e334605de2bf90bc846982de509e0e7d1d7bfffd402e96c5a8082a08b86ef84522de3db,0x9800021427447914590a161bbc8bb0045cf5de65418240d29f259dc11a60b795feb073d4ebdffff8179eafe40542a0174fae1a80b29412cf1b9e02292cee49b,0x68cd4,0x318d80,
0x169716,0x26000215f129f916d408b37ef22a50476a2de43700f174a7c71c60e7d1d7bfffc17c057f2a5e82d6ec1e38e3ad29d3399a08c3373f5d48a942003341b,0x62fbc,0x260020be22bfa4f43c4a29f6f18ca9645eef408ed45bdf840441bf7bfec2be753f7ff82d96c1ede3ad29d2dba20134b995ff6200331b,
0x260021e1d94fb164237d16f7fd01166fdeec910c12bbdffe1407447bbfc654b22f70782fa6afe4c1ad29d202a1e13516d5dfe200231b,0x169716,0x4c00020b5db078d71a0be1abf946b00e7a1d7bfffe11ce0b790e680464bf790d36140029790d361e2d14f8d71b5ad3a61dfa08845ba866521a6c4006a45b,0x62fbc,
0x4c0020b673078dc40e779d7bffe044d3f7904614022c7904611ce0b7908e0be3abf93c41e2394f8dc55ad3a665a0841ba435208c400735b,0x98002140ac47906010c1abbc87f039de75efffc3c3829f1a4e0beb2bf8f9302325fbc804046cc2de47eab5a74c13a084add90d48300800d39b,0x318d80,0x169716,
0x6ea34,0x260021404c47b8d808df7ef70a82f9cafe4ce0f100a7d62411a60b7bffc42f6aef74d0cabc45ed5fad29d18aa1c7b568d5c6c200231b,0x98008463e2defff05f755fc64c0482bf7afbc5520bef1c80786253ea2a0a06a23d88232af117a39842f3aef6bb50d49aca8ad47319,0x6ea34,
0x260020bf12bf916c08df7ef6c98ca9645ed1508d305bdffe140f447b7fc3c2d29f57c086055dee3ead29d14da1c0b56195bfe200131b,0x98008aa2b7de30108c7c5bdffe217fd77b3e0282e88f6200120afdebb01952c8bd26e0a0db378c8c3c1e29f50450d15ac88ad15319,0x169716,0x6ea34,
0x4c002119b0b793520e7a1d7bffe047a3f79062217bd7790ac0be8abf8ffc140844790a81e1e94f8ca95ad3a5cfa086dbbe852150400635b,0x1e1714f8c2a048cbf7902c0e7a1d7bffe0bf02bf8fbe141044790b6217a577901611850b794c35ad3a589a0875bcc45216c4006359,0x6ea34,0x98002119b0b793530a09223c83302fcb4be3d5c08f47ef1f9e1e1494f8c8b073bcebdfff886075de4112b5a74b70a084cde00148330800c39b,
0x980044300aef67343c1b29f501809197ef4d041cef3af5a8c5516bef49b4142566f1678283488f5140230a16f7ffe865c6f6f9596f359
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified34 : check rules ![407124, 205650, 59625, 189000, 404748, 186300, 47700, 173250] tree34 = true := by decide +kernel

private lemma part34 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 59625, 189000, 404748, 186300, 47700, 173250] v) : False :=
  sound rules v hm tree34 _ hb verified34

set_option maxRecDepth 10000 in
private def tree35 : Tree := (decode 40 [
0x161c2e,0x31d7c0,0x17ec3a,0x68cd4,
0x122e14f8d40503eb1e446116a577925047062de46a0e7c1d7bff811c0fde44605c72bf90dd2f5e981a80ba0896ec852232d9,0x15a146,0x260021161d7791b0092d7ef2140172eafe451073e0ebdffe121e94f8c80232016f29d8506511e460a5ebd2b7a80a50461bca8a46031b,0x260020496bf79000284788f2270485253e31a073c8ebdffe116757791440baa57f210046402de539a5ebd2aba80a5044dbcbea44e31b,
0x68cd4,0x15a146,0x980042bc653f1ff8169860f17f8238316f2258179f57f10241cf83af7c8408e07ef1ee281ee6fffd47b8355,0x9800416ed69f1f3c238316f218c1cf23af7c9817b257f07242bda53f1e9408e07ef1e2a81e26fffd478a355,
0x15a146,0x1300042be453f184a2170d778b79024b5fbc60c02f78afe0f3c24bd4cf7fff40c19b9f3a8c18393,0x24b5fbc74a085db5de370c3c4d29f00400e791d7bc350a0223bc75982fa0afe1180232016f24b940eb5bfffa8eb3395,0x98000040b4099f0bf7245c55eef7ffffe80ae146f51eb542b85254d,
0x17ec3a,0x31d7c0,0x1754ea,0x130001024b5fbc2818116c57784d005c57eef7fff8482993e0e4da3d1d0e4da803f501645bb6daa1646415,
0x68cd4,0x5d9abf900411c18b791dc1175d7791a8121a14f8d300e769d7bffe141ac4790be04703f78fdb500ba5cfa808e82186ec5d485f359,0x1300020496bf78f6c850a911e435a120a94f8c32045cb5de41d60e769d7bfff846402de52e805e7abf8f8ed402e950da807fa086b6f33d521ad3db,0x4c0008484593e0daa04a0bf784dc8b8abddefffe1174d77846e52f5e86d5a8035a02b86ee4850ae13d5,
0x68cd4,0x31d7c0,0x169716,0x9800108e0c5bc835417c657f1e66073b4ebdf22008e07ef08090a01563c76100b0790f1bb7a07616ffff51d843d5,
0x62fbc,0x4c0021e2214f8d1c1405c478fea11c18b790b604593f78fbc0b84b4f90e00e741d7bffe0be52bf8f4f5b5ba606a0811bad151fd4400735b,0x9800211a78b792090f0d4a7c63b839d075efffc08e07ef1f04140dc478ff010c1ebbc80a82fb2afe3c4eb6b74b60a0812ddd8947f80800d39b,0x98000045c8ab8f57b50408f67ef04d6ac1ce73af34657c0b1290f093e3680c1a86fffffd4306a1551,
0x31d7c0,0x169716,0x6ea34,0x4c002140b44790381e1d14f8c040e769d7bffe11900b79368217c5778fd00bea2bf8f7a0484bf78fdd5b5ba57ba0835bc7552070400635b,
0x496bf78fa8282688f2090785653e2e410bd6bbc7a40e769d7bffc22f516f29b02fc6afe3cfadadd29da08437a9948242003319,0x188342,0x98002141d4479011024b5fbc791817cf51e3b801ce83af7ffe11900b793b909064a7c5c1845f15de3c96b0e74a4ba804541011bcd32901139b,0x98004092d7ef4fc0282188f5278142f66f19303c2629f4d044304aef623c1ce83af6774232016f7aa05504bef476286506fffd5941359,
0x169716,0x4c0008b91171eb68c04a0bf786690b9534de04d60e739d79ade885f35de12721e1b94f83b6d6f6e8705a033d6ffff50cd2100093d9,0x9800204a0bf78677172b29bc0728b91571eb6e84306aef08fa0e711d79bec050e59bc0618784653e1192b7b7443ca0346dfffd433b8800539b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified35 : check rules ![409500, 205650, 59625, 189000, 407124, 186300, 47700, 173250] tree35 = true := by decide +kernel

private lemma part35 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 59625, 189000, 407124, 186300, 47700, 173250] v) : False :=
  sound rules v hm tree35 _ hb verified35

set_option maxRecDepth 10000 in
private def tree36 : Tree := (decode 40 [
0x161c2e,0x17ec3a,0x8017c,0x1754ea,
0x98002120994f956802ec15fc8e1850f4dde4e3c22f716f37541430c47930507418ebdfff8456f5de7b328f4750c4a811d41569baf32956839b,0x15a146,0x9800205d9abf91b5090aca7c61a012b6fde452c22f716f2e940e831d7bfff08afebbc8ad8506511e48d2a0174ac4a807b41235bd6c2923439b,0x13000211655779c988508f11e4890117b8b79a4803a0075efffe120b94f946b050eedde4c8405e32bf90f65402ea0c4a80bba0a356ebe6528d63db,
0x1754ea,0x4c00205e62bf914013ed21796a4144d37793d21158577a0720e831d7bffe11590b7a05a1441447934747a3a862a811e82ca6f2854b2935b,0x15a146,0x555abef4a422b8aef7fc285488f364240d29f59028976ef3ac22b216f7f68596a79564253,
0x260021161d77be7427e042f590050d111e6da0a25dbbce7611590b7bffc554fbef49e50b09a9eaab0a315,0x8017c,0x318d80,0x188342,
0x15a146,0x9800422d2aef6840244229f4b4422f716f7e4c09497ef4db0553dbef450c281088f4ef01d063af618c0bc957f1a62864d6fffd5935359,0x98004282588f4ec022f716f7ea81d003af617809497ef4bd80bdc57f19405532bef444422ddaef65e4242f29f4ab2863a6fffd58e9359,0x980008789253e92bd154aafbd0c921405c47a78c422f716f7b8401292fde9c7405f9e97c670c0e831d7b11d842e4aef6325d0c635bfffeac636419,
0x15a146,0x7a464,0x49e3f79124280688f22802f90afe43708b905bcb180e7f9d7bffc3c4629f17a885b55de40dad69d2baa08bb7add48a02003319,0x9800845802def0d154fafbcee8216bd77ac9c281788f45702faeafe2fe0256dfbd0f61e1c14fa0701cff3af5c550b0dbffeab0d319,
0x7a464,0x49e3f7908073e4ebdff8786653e2f017db57f2042172d778fe0a06e23c88045c82de58ab5a74aba08adec14880801299,0x2a9a5f79d808b005bde3012b6fde844282c88f4520e7c9d7ae10f090a7d01885c55deae4140566f17142bdbffaabb297,0x318d80,
0x15a146,0x980021e1614f9d7e07418ebd6f6085a75dea188141866f18a811590b7ba4d15516fbcd468506511e839409817ef3e8142989bfffaa986399,0x42deaef7b443c1829f5a7c553abef4b68288d6ef3ec022b216f7ffc284688f39f685a86a7ad569f353,0x15a146,
0x8a805bdbee8142166f18171551afbcc15c42d4aef497d0f0a4a7cd80009917ef3a170a0e223cf6241cff3af5b59a13536ffff54d4c3d7,0x9800108a805bdc0643c1529f35be0a13623cf5801cf93af5b3a02645fbce298145866f18e8154eefbcbf8c42dfaef4623a131d6ffff54c753d9,0x17ec3a,0x8017c,
0x1754ea,0x1300021166d779ce6050f4dde48e4117b8b79b4c84fa085e54ea05eaabf904f039f475efffe1443c47927f51e8ea000a810ea0a5c6ed28529703db,0x169716,0x130002120164f93bd017b0afe410a117b8b79a01050eedde48760e7d1d7bfff850b511e4654116ad779b2bd402ea000a80b6a09de6ec885277a3db,
0x9800108b86bbdfffc27d642f60100a1b623cf9a822f716f7c490a1ddbbcfc805531bef5005a179569df455e553d5,0x1754ea,0x28a688f3790289a6ef36c827b042f5d8c5558bef46a422b216f7ffc22c6aef7c6285856a7ad5614353,0x169716,
0xa1ee23ce022cfaef7a15512fbd2028976ef3908ac85bdfc27ca42f5aa166a75581d3,0xa23623ce428976ef39154e6fbd1c22b216f7f09ed90bd7022daaef78a166a75581d3,0x8017c,0x318d80,
0x188342,0x169716,0x98004283a88f4e88241b29f4a20081766f18e822f716f7f1809497ef49fc1cfa3af615c5527bef439422e9aef62be86276fffd589e359,0x15472fbd4e022f716f7e90a13623d060240729f60c08bd2bbdffc286e6ef43fa18369e8560c2d3,
0x26000845ee2def8e8286c6ef4750217e577bfff0f088a7d8728aa297dea68c283488f431b430e5a77fab0e5395,0x169716,0x7a464,0x9800442f1aef6114093c7ef49341cf43af5ed0283088f4ce43c1f29f49945525bef439822e416f7f98141466f179e860b6fffd582d359,
0x11600b7bca0f044a7d000aa537de7501cf43af5c004adbf7a050a10223d14885dd5dea68144166f18142b5bffaab4297,0x188342,0x26002143a377a114285488f3fd8480253ebd908b905bdffe2a8edf7a8d422f3aef7d950bd9a852abd9315,0x283a88f41c28726ef4603c0c29f5fc22e416f7fc5509bef52c42fdaef7d28606a1557f253,
0x188342,0x169716,0x13f2a17ac0286088f3885126dde78154c2fbd261171577bb822b216f7fd0b1a9eab0213,0x15492fbd2027d042f5a0a24dbbcf022b216f7f0a1ce23ce822eeaef75a166a75581d3,
0x15472fbd28442f7aef74e0a23dbbcf9822b216f7ff0a16a23ceb03c0529f58ca1636a7b558c2d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified36 : check rules ![407124, 205650, 71550, 189000, 404748, 186300, 59625, 173250] tree36 = true := by decide +kernel

private lemma part36 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 71550, 189000, 404748, 186300, 59625, 173250] v) : False :=
  sound rules v hm tree36 _ hb verified36

set_option maxRecDepth 10000 in
private def tree37 : Tree := (decode 40 [
0x161c2e,0x17ec3a,0x31d7c0,0x15a146,
0x2600022e445c7af75c1cf83af340d81344fde1a4b0907ca7c1e9a2e5853780ac80bd057f018e845795de10d8a5ebd0ed4a8037501a4dbfffea1a4b41b,0x4c00040be257f01d08481193e0f4308b1ebbc20720e791d79b0005c8ab8f5eb281344fde1a04a5ebd0f43a8038d01a25bfffea1a23419,0x13000409b27ef09d81209e4f82d717157bbdfff8458d5de0fb697af42d7a802d40571bbdba8571395,0x8017c,
0x31d7c0,0x15a146,0x2600021e2194f8b0b81cf83af7fff885b75de3c6f0a07623c88dc11680b796bbc17d957f203a012dafde4272adadd273ca08a4b7c8e5488dc2002e41b,0x188342,
0x4c00205eeabf8fa80e791d7bffe116dd778eee11680b796ac141944790b4121194f8aea04b6bf78fdf5873a4d9a804282176f94d485a35b,0xa06223d084140e66f17e0f0c0a7ce881cf23af61410b9ebbd37022d016f6d91548afbcd70096d7ef408a1476fff551b2d7,0x15a146,0x172a29bcaa2141244785f842dcaef1050788053e00f025fdfbc4aa0e789d7a6a422bc16f1b3d0265bffea263315,
0x141cc478032025fdfbc352885d15de16181cec3af36bc2e55d37a5c508af05bc49f0785a53e1072b7b743eaa035edfffd435408005399,0x31d7c0,0x188342,0x15a146,
0x98008aa917de59602f995fc5a0141fc479cac1cf83af5a8845935de8af02689fbcd6e11470b7b618241929f318d0901bffea900319,0x26002116a577ba18285388f34f8aa7b7de8d10a265bbce5811470b7bffc240529f54250a85ab12aa84315,0x98001154d2fbcac10283988f39910f098a7cc08042e0aef3e1d073e0ebd6e0009a27ef364908a385bda5f0146066f191aa11b46ffff546d13d9,0x4c0002113e0b7800402170d7783e9e04d93f7851422e2af77bfffe142d447801c61e1194f82e275bdba1630a02cd9bbe5650b1a04001c459,
0x17ec3a,0x31d7c0,0x8017c,0x116f57785d00e769d79c5611680b789542e5a537a55013ef217844e04b6bf786b94bd7a222a804280d76fffd435c357,
0x13dea17889c0e769d79d2c11470b78c9a116c5778b521450b77883e2e5cd37a5614bd7a375a806a81086fffd441f357,0x13000427d742f05bc04d93f784fa08b76bbc1ec0b8abddefffe97af42d1a802d40571bbdea8571395,0x8017c,0x31d7c0,
0x169716,0x188342,0x98004552abef370822e6aef5114081766f1744284788f43081ced3af5fe422d016f7298240f29f3cb4096d7ef3e4685376fffd54db359,0x9800885e55de948051299bc6382a8b5f79aa01ced3af6128783853e73b08b405bdb841416c47a108096d7ef3f1d0a1dbffeaa1b319,
0x188342,0x2a8fdf79b20214d9bc61045e55de9a81ce83af5fc11680b7b940a16a23d0b84fc685e790096d7ef3cf4295bffaa94297,0x98008290ccde3401542efbcd301e0494f9cbc284088f41e885ff5de8cd073a0ebd84411680b7b730096d7ef3db50a01bffeaa00319,0x4c000221805778477a04bfbf785b402e455c7849e80e739d782c282e58537808002e2af77bfffe1e0c94f8384d5bdba1b72a031ddbf2f650c54c4002245b,
0x31d7c0,0x169716,0x286788f11745cb6a6f3dcc3fe74bf186c09a27ef1ae85532bef16981ced3af2f58228e16f367842ecaef2096823a6fffd48e8357,0xa1ea23c47485526bef16290ff490bc638809a27ef1ae210be6bbc7fe81ce83af307008a385bcd9905cb9a6f3cbea08e56ffff523933d7,
0x4c00087fc885e0b5004d93f784fa085f55de0eca2e2af77bfffd6f6e85a2a02bf6ef7b50ae1100073d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified37 : check rules ![409500, 205650, 71550, 189000, 407124, 186300, 59625, 173250] tree37 = true := by decide +kernel

private lemma part37 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 71550, 189000, 407124, 186300, 59625, 173250] v) : False :=
  sound rules v hm tree37 _ hb verified37

set_option maxRecDepth 10000 in
private def tree38 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified38 : check rules ![409500, 225000, 71550, 189000, 400000, 205650, 47700, 157500] tree38 = true := by decide +kernel

private lemma part38 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 71550, 189000, 400000, 205650, 47700, 157500] v) : False :=
  sound rules v hm tree38 _ hb verified38

set_option maxRecDepth 10000 in
private def tree39 : Tree := (decode 40 [
0xa309c,0x311e20,0x142ffe,0x17ec3a,
0x97624,0x1754ea,0x980108aec5bdba0244029f5280a285bbcd4c5595bef4210a0de23cbcc2285aef7ffa14a6a1455282d5,0x98004289d6ef39c422bb16f6f005582bef4344245729f54fc2298aef7ffc281988f31f685506a169553f355,
0x980042290aef7ffc28c16ef34dc285b88f2ef0228616f7ab0559ebef40c8243829f53f6853f6ab7154fd355,0x97624,0x26000845762dedee02be553f348c2ab85f7a2370a265bbcf76878d253eae1042a8aef7fff42b85a8632ab84395,0x5579bef43028b76ef3b042a1aef7fc228616f7b0282088f31c3c4b29f5628566ab9558253,
0x17ec3a,0x97624,0x1754ea,0x22bb16f76c286288f3185582bef458241729f55028a16ef3542299aef7fe8556a3d554253,
0x26002144eb779cec22bb16f775845595defff155c2fbd1aa121794fabc4284688f34750af1a8faaaf1315,0x45495def84241029f540144244797e0a305bbccd8450c2deffc558cbef42742a1ab52aa0293,0x97624,0x115d8b7bc043c4229f59d8aab97de9010a265bbcf9c215f577bffc282a88f373d0b3da908ab3b313,
0x980110adabbdee428b76ef39808a185bdffc284c88f32d0f090a7d5705565bef444a1576ad5555c2d5,0x142ffe,0x17ec3a,0x97624,
0x1754ea,0x14573779a05599bef41845342dee908a0abbdfe121994fa90284588f2e50a5a9caa4213,0x2600085152dde7110229a16f75542ac35f7a1500a0a223cc3c0489653ea8f42294aef7fff42a3da9cc2aa3d395,0x980010a339bbccc44228daef7e19090b0a7d495c55a2bef3f710899c5bdfffc286988f2d4da14966b147552573d5,
0x97624,0x13b516,0xf18ca7d5805573bef43608a685bdd142bdd53f33810a82bbdffc28a56ef3cfa1586a6e55602d3,0x98004280b88f33ec229a16f78b43c4f29f5748556abef45ac42aaaef7ffc28a56ef3d8285756a85155d2355,
0x3c4529f548c28c46ef3980282f88f3084226716f7ffc557cbef412842a3aef7d4285496b1495523353,0x17ec3a,0x97624,0x1754ea,
0x98010a2b9bbcd10286f88f30908a685bdf782296aef7ff1561afbd158240a29f54ba1536aa1554b2d5,0x260021454b779c6822a9aef7ff8aae77de8c708a685bdf921429c4799c0242329f572d0ae5aa8caae5315,0x28ce6ef2f8289288f2c422a1aef754240429f4f0226716f7fc5590bef3e684f6b1553c253,0x97624,
0x14aae6,0x8a685bdf4842b5aef7ff0a08a23cd585560bef4750a295bbcf703c3c29f58ba1636a9d558b2d3,0x42c0aef7e0229a16f7fc5556bef480283888f36028a56ef3d03c2829f58e8596aad563253,0x28c46ef35c42b8aef744226716f7fc5568bef3fc285a88f2f83c1e29f5128516b15544253,
0x311e20,0x142ffe,0xaeb14,0x17ec3a,
0x98010895c5bdffc2288aef79709068a7d3ac287f88f2a5156a2fbcf2428e16ef2faa13b6b3554eb2d5,0x44ae2defc3c2e29f502ac15f79f0a11223cb051acdde684299aef77429acaa8193,0x260021451c4793143c1029f48d05202dde560156cafbcd982148d77b76c223016f7ffd091dae14a91a315,0x17ec3a,
0x98004225716f7ffc27d742f4dfc229caef72c429016ef2cac55a0bef38d428c988f298e84cb6b355532a355,0x225716f7fc28f46ef30c42afaef7003c0629f4d05577bef3a4289188f2b684d6b35534253,0x142ffe,0xaeb14,
0x17ec3a,0x98010a23623c9cc223b16f7ff0a3b9bbcb0c2284aef731156b2fbce40240e29f4a1a1286b6e54a12d5,0x2ac2df79d0285388f2a044762deff10a6ebbdc6147137798c3c2729f4c5099adaa98213,0x85255ded1455b7bef3301458c4791d088545bdff8521cdde5043c0a29f44f4229aef2a27293,
0x17ec3a,0x223b16f7fc27c942f4b455a4bef35028d788f274290e6ef2a42299aef6de8496b6d524253,0x42b1aef69c289f88f288557bbef36c29006ef2dc223b16f7fc3c0027f4928496b6d524253
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified39 : check rules ![404748, 205650, 95400, 173250, 400000, 186300, 71550, 157500] tree39 = true := by decide +kernel

private lemma part39 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 95400, 173250, 400000, 186300, 71550, 157500] v) : False :=
  sound rules v hm tree39 _ hb verified39

set_option maxRecDepth 10000 in
private def tree40 : Tree := (decode 40 [
0xa309c,0x311e20,0x161c2e,0x17ec3a,
0x97624,0x1754ea,0x22bb16f7d422aeaef7fc288988f34827d342f59828a16ef360556fbef47e8586a5d55f253,0x98010a275bbce8822bb16f7ff08b0abbdfdc555bbef4a409018a7d67c286e88f371a1686a68559f2d5,
0x260021460b7799085578bef40b8450c2defff08aeabbdd9c13e6a17aa7c28aa88f30ad0a55ab54aa55315,0x97624,0x26002115d8b7bffc5548bef4b20783453eb7b10b52bbdfb61429c479cd428996ef3e6d0b7da9a2ab7b315,0x980110b36bbdcd05550bef42e0ff910bd4c028b76ef3660a1d223cc90228616f7ffa14b6ad5552a2d5,
0x17ec3a,0x97624,0x22bb16f7fffc28ad88f380d4555abef46e1022d9aef7abb427c442f5cd0028a16ef37402859796a6871565e3453,0x260021169577b94028c16ef32104f4685eb1908a185bdffe146644799605563bef3ead0a55ab54aa55315,
0x97624,0x26002115d8b7bffc3fda42f5ab850f511e73c154cafbd24e144cb779e0042ecaef779d0b31a9a2ab2e315,0x98010a26623cd1c28b76ef36610b9abbdbd8228616f7ff0fee50bd5b05539bef40ba14b6ad5552a2d5,0x161c2e,
0x17ec3a,0x97624,0x1754ea,0x98010a2b9bbcd1022abaef7cc08a685bdffc27c642f583155cafbd120289688f32ca1556aac55532d5,
0x260021454b779b3827e242f55c050f711e6721557efbd16c114d0b7bffc22bfaef793d0aa9aab0aaa7315,0x9800428b788f2df428ce6ef2f4827bf42f5214226716f7ffc557cbef3c9022b7aef714284eb6b14953ad355,0x97624,0x229a16f7ffc286188f360c42d6aef77cc554bbef465828a56ef3a743c1429f56fe85706aac155bf353,
0xa311bbccd43fdd42f4f910b3ebbdb5c5553bef3e70899c5bdffc288288f2f7a13b6b1454eb2d3,0x17ec3a,0x97624,0x1754ea,
0x98010a2b9bbcd1022c2aef78b09e710bd70c229a16f7ff15576fbd09428b988f350a1556aac55532d5,0x260021454b779b38229a16f7ff845ad5deead15526fbd0da14504479aec27b642f59bd0aa9aab0aaa7315,0x980045567bef3a9028ce6ef2f4822cfaef6d78279642f55bc28d988f2ff0226716f7ffe84eb6b14953ad355,0x97624,
0x260008510d11e6d68229a16f7ffe2a9adf7a2470ff4d0bd5c4885df5dee30428a56ef38bb42aa1aab02aa9f395,0x9800428c46ef335828a688f317c3fb242f5334553dbef3c7042e8aef69cc226716f7ffe84eb6b14953ad355,0x311e20,0x161c2e,
0x17ec3a,0x26000844ae2defffc22b3aef6ef41480b77965515632fbcdbc051d911e56dc27aa42f51bd42655acd52a655395,0x26002112b8b7bffc28b688f2cd0aac37de7150a3d1bbcc201fe1217a7d842c6aef6bfd0995acd4a995315,0x17ec3a,
0x26000844ae2defffc5576bef35081480b7796570a43223cb5684f0485eaac022cbaef6b3b42655acd52a655395,0x26002112b8b7bffc28f46ef308051b111e5d81552afbcdae1fcc217a9a842dfaef684d0995acd4a995315,0x161c2e,0x17ec3a,
0x22b0aef6a0223b16f7fc28f988f2905590bef334290e6ef2a4279d42f4ee8496b6d524253,0x9800429006ef2ddc223b16f7ffc5565bef351442c8aef66a428c388f2a643fbb42f4c8684916b6e95245355,0x17ec3a,0xaaf57de634c223b16f7ffe1164577b3530a46223cab90521cdde549c277542f52954248dadba2a48b393,
0x9800442e1aef632829006ef2dd83f9142f500c223b16f7ffc554ebef333828e588f2c3e84916b6e95245355
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified40 : check rules ![404748, 205650, 95400, 189000, 400000, 186300, 71550, 173250] tree40 = true := by decide +kernel

private lemma part40 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 95400, 189000, 400000, 186300, 71550, 173250] v) : False :=
  sound rules v hm tree40 _ hb verified40

set_option maxRecDepth 10000 in
private def tree41 : Tree := (decode 40 [
0xa309c,0x31b2a0,0x142ffe,0x17ec3a,
0x97624,0x13b516,0x4c002145d37798a605d0abf93d6113c8b7a66a141ec47955e1143d77a81c121f94f99f40e901d7bfff4bd7a937a8106833e6f7554cfa35b,0x98002145d377976c089e45bd3020485653e6494285388f299405da2bf92f807464ebdfff845235de991a97af51fca80ff41925bdfba992539b,
0x143bc4794ec55a6bef3b7845135deedf089205bdffe121014fa69c28da6ef2f2509a9ad50a9a7313,0x97624,0x188342,0x13b516,
0x98004229aaef47b8227916f6d100bb757f1aa41d203af57f4280188f38bc09bf7ef38ac5577bef2ba4245529f2fc684926fffd5246359,0x45495deffc227916f7f8122114fab40a2c5bbcf00aadb7de89c281988f32b42b5abb2ab4293,0x1300021e2e14f8e6c085595de54562ab25f7a883044f22defffe15f2d1f9b7fd7c1e36d5a074b6aef951cd8100153d7,0x13b516,
0x9800428d06ef365c282688f2cc0429aaef77c45580bef3dbc3c3f29f4fc4224816f7ffe84fc6b53d53f1355,0x14683779a45576bef3d085495dee60f0aca7d38141ec47960224816f7fd09dad4a9c213,0x17ec3a,0x97624,
0x1754ea,0x26002145d377989c558abef422044f22defff09f950bd4501149d77bd74287d88f2dcd0a21abbeaa20315,0x980045576bef42a4227916f7ffc22a6aef7a2c286188f3038241629f52d828b66ef353e852d6aef954b6355,0x5593bef3a64224816f7ffc28da6ef2c9428a088f298027de42f4b80229eaef6f9284ac6b53d52b0353,
0x97624,0x188342,0x14aae6,0x26002121714faa7422aeaef7bc844f22defff0a0c223cc981458b779d205563bef444d0a9dabbeaa9d315,
0x26002115cd77bba8241a29f532844f22defff0a11623cc781458b779c345559bef439d0a65abbeaa65315,0x260008aaa17de9d70227916f7ffe1e1a94f8e600a0a623ce06085835de5192be0f1ae6a0746d5df547300800b397,0x98000428d06ef323f4556cbef3bae4286888f2c6a042baaef6dba43c1829f4c970224816f7fffe84c976b53f95325c455,0x142ffe,
0x17ec3a,0x31d7c0,0x97624,0x4c0021460b77973c142dc4794a005da2bf926e121994f991c0e889d7bffe1147577a666112c0b7a7b94bd7a8bca810683246fcd14c8e35b,
0xa1fe23c9855a8bef38088a85bdfc2286aef6f0a385bbcac241429f48a126b95481d3,0x4c00108a36bbc1e70510d11e0080242c29f04f811238b7800717157bbdfff81406fde145a97af425ca802540591bc1b28591399,0x97624,0x31d7c0,
0x13b516,0x9800409cf7ef1d8c3c5629f0044280888f1dc81d113af6c2442a2aef17e417c757f0e24225816f319e81dd6fffd4772357,0x9800409cf7ef31ac3c4329f2a24282088f33501d0a3af567417da57f1754556fbef25ac225816f67d842adaef3d8684126fffd5048359,0x42aeaef0cb4282788f08b83c5329f006009de7ef100c224716f0ee85c55eef62a81d093af1f8281126fffd4447355,
0x188342,0x980045583bef3908242c29f4a2c222a16f7ffc284b88f295028dc6ef31002299aef6f8a84a36b915528b355,0x787253e37042a6aef2882ab85f7a250a0ba23cbc844542deffec01f168a070d72146e0801295,0x17ec3a,
0x31d7c0,0x97624,0x144244780121460b7786602e2bf77bffe112c0b78212120514f86641151d7789774bd7a28ba804e80dc6ec594370357,0x260021453447939827d042f48a044542defff08a6ebbda922acadf79b7428e16ef2a2d08ddae44a8dd315,
0x13000422a1aef072a1201e4f826b17157bbdfff81406fde13e297af426ba802740571bc1228571395,0x31d7c0,0x97624,0x188342,
0x22b6aef728c28b76ef3540284c88f2f18242229f4f805565bef3f78225816f7ffe84f86b33153e0353,0x4c002216157793862aa8df7a52014184479a881e1794f8dc8112c0b7bfff5f8b8ca1a06fdaccc51b904006357,0x10aeebbd9d0556ebef3830a1be23ca64222a16f7ff0a359bbcbc03c1229f483a1216b9154832d3,0x4c0000442c3aef07052050eb11e007ea0f0b0a7c13da411238b780065c5c55eef7ffff81406fde1458eadedd096e8a02ce0b78366142c8262000bd519,
0x31b2a0,0x142ffe,0x17ec3a,0xa469bbc9f455bbbef3370900727d160221f16f7ff08a06bbdb1028c088f237a1166ba754582d3,
0xaeb14,0x26002214e577b5c83c2129f47d850c311e4ea0a3b9bbcba62ac4df79b4c221f16f7ffd08fdae9ea8fb315,0x288588f22021fa16f7fc290d6ef2803c03c9f40c5593bef3144294aef61e8416bf1503253,0x17ec3a,
0xa469bbc9fc2296aef68f09ee90bd23455a8bef31c0a39223c948221f16f7ffa1166ba754582d3,0xaeb14,0x1ff0a17a2fc42b3aef6490511511e4e00a3b9bbcb082abadf79acc221f16f7ffd08b1ae9ea8b0313,0x28ac88f23821fa16f7fc42abaef5ec3fbd42f438290d6ef284557ebef2fe8416bf1503253,
0x142ffe,0x17ec3a,0x26000844042defffc27db42f42a8113ed77b3a4156fefbcbf68519d11e42a829276ef2589420e5af8d2a0e5395,0xaeb14,
0x98004220216f7ffc558dbef32e43c1b29f439c286f88f249028fa6ef2b58429eaef64ea843a6be3550e7355,0x98010a24e23c8005597bef2e10ff950bcf684296aef5cc0a465bbc97c21e016f7ffa0f66c2853d72d5,0x17ec3a,0x26000844042defffc2292aef63fc2ad6df797250a3ca23c8b78524edde4afc27ac42f45fd420e5af8d2a0e5395,
0xaeb14,0x260022abcdf798ec220216f7ff8513111e4940ff690bd0ae215ad77af7428fa6ef296d0839af8ca839315,0xa2ea23c86442acaef59c1560afbcb2029196ef260087805bdffc3fb642f40aa0f66c2853d72d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified41 : check rules ![409500, 205650, 95400, 173250, 404748, 186300, 71550, 157500] tree41 = true := by decide +kernel

private lemma part41 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 95400, 173250, 404748, 186300, 71550, 157500] v) : False :=
  sound rules v hm tree41 _ hb verified41

set_option maxRecDepth 10000 in
private def tree42 : Tree := (decode 40 [
0xa309c,0x31b2a0,0x161c2e,0x17ec3a,
0x97624,0x1754ea,0x5174dde6285576bef4001451c4797f089e45bdff84f7085eaa022a8aef7714289abbaa88293,0xaac57de820227916f7fe14444479850a2d9bbccd84fa885ea5422bcaef73b4289abbaa88293,
0x9800428c488f2b545580bef388c224816f7ffc22b4aef6c0428da6ef2c8c27b142f4f1a84ac6b53d52b0355,0x97624,0x15a146,0x42cdaef7298227916f7ffc554ebef42b43c0e29f522c28b16ef3760285a88f321685236aef9548b353,
0xaa877de83c3fe242f516113c8b7bff10b66bbdbc05162dde6c4286e88f3234289abbaa88293,0x28d06ef305c3fd642f4c1c42d2aef67845557bef3a4c288f88f2cb0224816f7ffe84ac6b53d52b0353,0x17ec3a,0x97624,
0x1754ea,0x26002145d37798a0227916f7ff8aac37de7be09e3d0bd63a115fd77b99c28c688f31fd0a21abbeaa20315,0x515911e658227916f7fe13d4a17ab315532fbcfb845a75dee0028b66ef3374289abbaa88293,0x22ccaef6864224816f7ffc278842f52b0556abef36a028da6ef2c9028e688f2d4284ac6b53d52b0353,
0x97624,0x169716,0x98004288188f3334227916f7ffc5538bef40d03fcd42f534442e5aef6d5428b16ef363285106aef95441355,0x512711e68842f1aef6b8113c8b7bff0fee10bd5405162dde6c4552cbef3fb4289abbaa88293,
0x28b288f2ea428d06ef306842ebaef6410224816f7ffc5540bef38603fac42f4f8684ac6b53d52b0353,0x161c2e,0x31d7c0,0x17ec3a,
0x97624,0x26000845735de242828c16ef0c9a13e321786851715fbbdfff844b02de081e97af4515a804d406c9bb14286c9397,0x260021158d77b37428cb88f28f84f4885e982088a85bdffe2ac0df79a8c28e16ef2a2508ddae44a8dd315,0x97624,
0x188342,0x22cdaef6b05550bef3e027e242f4d028b76ef328287488f2e8225816f7fe84d6b31533253,0x4c0021e03e4f8de42a9e5f7a3f6112c0b7bffe142d4479b08216d57792e75f8b8c40a0709accc51bc84006357,0x980043fd042f48a4222a16f7ffc28d66ef2dc042d3aef62105558bef36d0289588f2a42846e6b91551ba355,
0x4c0002216dd77834b62e2af77bfffe1e02e4f826ba0501bf784f735377a135da02c51bc11d50ae1440033455,0x31d7c0,0x17ec3a,0x97624,
0x4c0010a305bbc44284f3885e24e022d1aef17a20e769d79d02089605bc7198b97d4de90be97af46e0a806740885bfffa8885399,0x260022ab65f799ac222a16f7ff851d911e55708b26bbd8dc13bda17a7c828e16ef2a2508ddae44a8dd315,0x97624,0x188342,
0x26002144cc47985c28b76ef32884f6e85ea1808b96bbd9e82a9cdf79e0c225816f7ffd0999accca999315,0x26002144044798c028b36ef34907f8c85e9ef15496fbcf42112c0b7bffc42f3aef65b50999accca999315,0x7f4a85e97c5542bef34e11150b7bff0a359bbcb6885d95debd828b988f2c14239ae42a37293,0x4c00021fe1a178281c217a577833182e2af77bfffe0501bf784fa55377a1350a02c51bc12a50ae1440033455,
0x31b2a0,0x161c2e,0x17ec3a,0xa469bbc9f822acaef6590a41a23c9b4278f42f4c415652fbcc04221f16f7ffa1166ba754582d3,
0xaeb14,0x260022165577b0a8555fbef33d051dcdde5840fed10bd25414584479468221f16f7ffd08b1ae9ea8b0315,0x42c3aef5b821fa16f7fc5569bef2e03f9242f46c290d6ef28428d088f2568416bf1503253,0x17ec3a,
0xa469bbc9f822c5aef6200a49623ca20276742f4fc155fafbcb98221f16f7ffa1166ba754582d3,0xaeb14,0x2aa45f7990428ee6ef2c207f1685e9940887c5bdffe1469447954842e4aef5ded08b1ae9ea8b0313,0x43f42defc5551bef2c1486b77940fda90bd2085bb5deac28f188f27421afaa0193,
0x161c2e,0x17ec3a,0x26000844042defffc22a9aef609a2acc5f7965809e050bd2560522711e48f829276ef2587420e5af8d2a0e5395,0xaeb14,
0x2600211010b7bffc42cdaef5bc07f5a85e8bd0a2f623c9942ab1df7981828fa6ef29750839af8ca839315,0x10b16bbd5a83f8b42f43b0a465bbc97c28de88f231087805bdffc556dbef2afa0f66c2853d72d3,0x17ec3a,0x26000844042defffc275a42f4cae2ac15f7958d0a4c623c9850524edde4b1422c1aef5d51420e5af8d2a0e5395,
0xaeb14,0x2600211010b7bffc554cbef2e8085cf5deb110a37e23c9fe147d37794b43f8442f491d0839af8ca839315,0xa465bbc98028fe88f24a0fd8d0bd1b45555bef297087805bdffc42dfaef539a0f66c2853d72d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified42 : check rules ![409500, 205650, 95400, 189000, 404748, 186300, 71550, 173250] tree42 = true := by decide +kernel

private lemma part42 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 95400, 189000, 404748, 186300, 71550, 173250] v) : False :=
  sound rules v hm tree42 _ hb verified42

set_option maxRecDepth 10000 in
private def tree43 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified43 : check rules ![409500, 225000, 95400, 189000, 400000, 205650, 71550, 157500] tree43 = true := by decide +kernel

private lemma part43 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 189000, 400000, 205650, 71550, 157500] v) : False :=
  sound rules v hm tree43 _ hb verified43

set_option maxRecDepth 10000 in
private def tree44 : Tree := (decode 40 [
0x146132,0x980205a4abfb6717c26dfc3e0b8c9ddeffc1c5ad2f71f110fbccc443e015518a80ba85c295,0x316860,0x18fe76,
0x174ac,0x18085e,0x98020576abfb6f02cfe1fc9c849fc65effc5ca5b8f5f615ea29f88902b19a7ca8cca9edf750b2820a904297,0x4c00839a841ee7e05a343f861052f0c9e1220585c878948b95571eb6c0588abfbffcca9edb6a854a06251892d7,
0x158f8a,0x4c00815b0d3e2080e3ce97ba381648afefdc0e6b1078758b95571e24e2e32777bcd4a90efffa88ba03d50f52d7,0x18085e,0x9800857c4a7e6af02df21fcee40e7f107a2280b2457f7ff8499487e59807424ebd156125f14f960c0ab760f352cec2ed6b542068352a6a531b,
0x13000815ead3e9938492853e604039a841ead3817010fe817839fc75eb248498487e65c0503cb1e74001690afefffcec2eed42a145a0e814e8035b,0x174ac,0x13000838d7a5e1c08b96771ede6016b2afefff816a30fe0d10395441eea20163721e205cca9eef32a197a04f944fa357,0x158f8a,
0x98020580b078560909327c0c816d2afee140b8787f0362e32777bff0712f4bdc04a90ef3350fe80d2866297,0x19f48e,0x13000848d453e3050b95d71ef8485080b1e052015fec1e28d016d8afefff839ea75e02d0395441efa0817090fe35b4ec2efd5ea175a060d460a35b,0x1300102cd9a7c4ce2e59dc7b8b41c8020f7b78170f0fe2b0090af27c51405c82bfbd041cec3af1314ec2efffd42fa8144a28a319,
0x174ac,0x158f8a,0x4c00838d9a5ee9e2e2e777be50397641e17c0582b078570b94b71e1ae059cabfbffca90efeaa894a03750db2d7,0x18fe76,
0x18085e,0x4c008b93171ec5415dca9f87801598d3e4b80e72907bff815e6afee3a05abc3f9124ec2ee2aa852a07551d52d7,0x98022e4e5c7ba202d761fc400397641ec201c75d2f256057030787602c595fdffcec2ef4550c28122891297,0x130008b8b9ddefff8392041e01a038bba5ee870164ec1e1390b94b71e017016b8afee46cec2ef4eea183a02f942f9357,
0x18fe76,0x158f8a,0x38d9a5ee98b93971e1d8b8b9ddef6815bad3e1d8397641e1881650afeffca90efeea25a039437255,0x31b2a0,
0x18085e,0x4c00817110fe7a605932bfbff815aed3e9760e72907a978496287e5e80e781d7aa10500ad5e6ea125294f977cec2ee72a851a0dd53752db,0x1300117272e3d9cc05a52bfb9b028246af060817190fe31502b7983c4da103c57f811424af32f7ffcec2ee995429a8166a2cd319,0x18085e,
0x493053e4d017290fe6201650afeff839c675e938157ac1e5a05020b1e5a039b041e938494887e4e4ec2edaaa13a0b54b4259,0x130020e57107b400489193e1fe2e4adc7bcc0172f0fe20405a5abfbff815c0c1e1c00e3769789d4ec2ef98a865a04851222d9,0x158f8a,0x98022e2e777bff070ef4bdc00482793e0840b6c57f6e82f945bf87d02e761fc11ca90ef43511280c285e297,
0x19f48e,0xe48107bf30486d93e278058d34f89c016deafefd605cd43f8a2039bc75e0dc2e50dc7bd4cec2efffa86aa04f513c2d7,0xb9257f7ea0593b0787307354ebc648483593e23c1c6620f7a82e52dc7b6102e761fc4b4ec2efff50d6812288f297
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified44 : check rules ![409500, 186300, 23850, 220500, 400000, 147600, 0, 189000] tree44 = true := by decide +kernel

private lemma part44 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 23850, 220500, 400000, 147600, 0, 189000] v) : False :=
  sound rules v hm tree44 _ hb verified44

set_option maxRecDepth 10000 in
private def tree45 : Tree := (decode 40 [
0x146132,0x4c008bf514bec300405b9780a0be136fe2302e32777bff8481f93e0280e2d697b8f4443ef32a8b9a03350cd2d7,0x18fe76,0x45dfc,
0x158f8a,0x13001071e74bc77c121864f89100b5857f7cb039ac41ecb502eea1fc4862e555c7bffc0ae469f16a4a90efffd445a815ca2b8319,0x311e20,0x18085e,
0x2600081566c1e6614248b43f2d680e7f107a60c0a09963ccc2848fc53e59740b5957f7ffe0e849d7a54c02eb21fcd934ec2edfdd5086a8330a998539b,0x3a384,0x26008505cb1e5d41cd420f4fa122a14f947073f8ebd44817230fe6640b6257f7fe056c307975092150fcad4ec2ee45508e82ea97529b,0x4c00839a841ebc21233a1f987815fcd3e86005beabfbff85092b1e66a0e7f1d7af28486853e5ca05d7c3f9b3cec2ef60a853a0cd53352db,
0x18085e,0x3a384,0x4c00848fc87e60e056db4fa4e0167eafeffe0e79107aaf8502cb1e6bc05cd43f9d3839f875eab0123914f97ecec2eeb8a850a0d8535e2db,0x980085060b1e5bb09148a7ca7405ad2bfbffc1cf220f4ea839f875e99902ee21fcc0a122fa1f95340ab760f2ddcec2ee205424a82dea5bb31b,
0x3a384,0x4c008398e41eb68123ca1f97185070b1e62a057db4fa05039e475eb9805b1abfbff8488e53e57605cec3f9aacec2ef1ba855a0c553152db,0x130008398e41eab3048b687e532850a4b1e563839e475eab9015b6c1e5638484e53e4ea817750fe5a6016fcafefffcec2eea5ea13ca0ac94ac735b,0x311e20,
0x158f8a,0x2600081004fde36645f00b7f277e1203e4f8dab0a28563c1a8839ac41efffc0b8c57f7168101bd7f8382172aae3ddf74a90efff1510ba81b628db239b,0x18085e,0x51874,
0x121f14f93b02acd83caa0489887e5000b7457f35205e5c3f9440a12623caa03a1275effe761750fa8194155b782954299,0x9800204013f7926d090b10fc9fd050d111e52440b9057f25300e849d7bfff09078a7c9d3845d35de6e3a761750eca817d41491b789a949139b,0x51874,0x98000839a841ec45b02e655fdfffe1431ac798fd40bcc87f336b0489287e621a02c11a7d02f60e7f1d7b0894241429f2e664ec2efad5d42b16831faa63f541b,
0x162692,0x4c0081004fde582139e9879d78511511e6621176d77a20839fc75ecdc0e5f907a9401740afeffe121521f998cdb6ef6aa85da0cc53312db,0x980021180577991002009fbc88881768afe491c1cfe3af7ffe121521f93480a1ce23c9a404f6261e4e0e7e7f514ba815541349b75a2934839b,0x158f8a,
0x4c0008171aafee3c42f7f5bf92ba8405f5fe0b5e2e51dc7bcb204fb461e33aa0405b978cbc85154b1e0ad60e64107bfadca90effffa88b3a065e519793db,0x18085e,0x51874,0x4c002121fa1f913605bb2bf96e805ebc3f926014252c792100e7e1d7bffe121914f90fa055bb0792113b0ba810a818282426e269490835b,
0x98002140737790e008b9abbcb3a8401bcbe42501cfc3af7ffe120914f90aa02e455fc7ee850c8b1e41b676175021a8181410e1b8c1a90e139b,0x51874,0x130002100d72f8fe6817af0fe411a0e791d7bfff81734afe3be214362c78f990480e53e3e641181d77943acec2e9efaa8171a08016e464520053db,0x162692,
0x4c008501cdde5141006f2f97d039e475ed120e59107a7c845d55de7e005d02bfbff84e0861e79c144b447973cdb6ef6ca862a0be52fa2db,0x4c0021407377904613bc187944c143f447925c0e791d7bffe05daabf92b6117f5779842120f21f92973f3fa8e1a817682536dc79494b35b,0x45dfc,0x158f8a,
0x1300213cb1878a98be576fe3302e59dc7aa3838f841ef3c05df43f8a28173cafee7c2e327779834a90efffa88ba050513f2d9,0x311e20,0x19f48e,0x1979a6,
0x9800840c55fe4b5090a8a7c9d4057530791d00bb087f29a0171eafefff073d4ebd724142d2c791d01caa20f5814ec2eeec5426e8274a4ea31b,0x98008b95d71ef170725483df6c120a94f8abc0afc60f11d050d6b1e00e073c0ebc25e05d12bfbdb40bb187f16bcec2efffd42d28158a2af31b,0x130008b96771ee2c8be9d6fe2e90390041ef6a84fc261e28e0178cafee03017670fe2ae039d875e263cec2efffea167a05154513359,0x19f48e,
0x1979a6,0x980081620d3e2db09074a7c55405c82bfbca41c9d20f7f4039d275e06417296e3df6014322c780500bbb87f165cec2efffd42fa8156a2aa31b,0x98008b95171eeca0a1d563c00a057fb0788580bbc87f14f839ca75e1900722083df46120414f8a040ba257f7bfcec2efffd42fa8140a28131b,0x1ce03af16c05df43f89e172b2e3db904efc61e2a80bc757f7100e39907bc417d36dfc584ec2efff50c28132898297,
0x158f8a,0x1300084cc861e3da0be576fe31e0b96771e996038f841edd60bfa54bedbf01016e5e25b8b8c9dde7204a90efffea22da04dd44db359,0x311e20,0x19f48e,
0x51874,0x1979a6,0x9800850e8b1e59509dc8c3cbc605d5abfbffc0bcc87f2df8488c87e595073d4ebda080e55107af242311aef38ecec2efd5d42c282caa59531b,0x4c008177aafeffe101cd7f93c0510cb1e4a80e4a907acc8179b0fe514118ed7797604e0861e6660e781d7b68cec2eff7a859a09e52782db,
0x162692,0x460b5de6081004fde4d840455fe4d81786afefd0392841e9e839ea75edc05140b1e4a84d0061e78cdb6effea19a09d49b259,0x260008485287eca28289388f651404013f7ab1c08c66bbdfd00ca4845e900026f430f7ffe0e7a9d7949102f655fcfd24fcfebe29504ca8651ab28a39b,0x51874,
0x98000840775fe49d802f3a1fc97a22ff152fbd6e81c8020f52d384d2c61e6f8c08cdebbca8dc1454ac7915f41cec3af6f86cec2effffd42ce6824eca49d841b,0x162692,0x4c0081004fde430118f5779438bfcf4bef3a12e2187a4f838d041e7880e761d7b9b040475fe4301461ac7902cdb6efffa865a08652182db,0x1300008516511e979101004fde7c96846675dea37104c7061effff8ca0045e5497839d875e906d0484e87e9791010becdeb7cacfcfed30aaa0cc6a12f2552f2245b,
0x19f48e,0x51874,0x1979a6,0x130008461f5de5f10405f5fe4e1817b10fe4f604e6061e5fb850fcb1e4a70393a41eb70039d275ed3e01758afefffcec2efd02a174a09c549c335b,
0x46395de58e1447ac791b0177cafeffe05ec43f92e04d8461e694101857f929839ca75edd80e44107ab6cec2effaa85fa09552532d9,0x162692,0x4c0084c9061e7de05e22bfbf30501cdde4a81006f2f92a05152b1e4880e749d7b7c846075de5f60e43907a5e4db6efffa86aa09552542db,0x1979a6,
0x14073778fa08c2abbcbb8511f11e480241d43f2480e749d7bff02f1d5fcba04d7861e6527e7f568a81f4125b4ba924299,0x4c00214073778f18144fc47916c118bd77964c1006f2f91de0e729d7bffe132e9879d2605ecabf9a933f3fad16a822a823c6cba548ef35b,0x51874,0x1a6f76,
0x4c00840635fe4521194577945017b10fe464132a1879cf839c075ee3205e82bfbed85140b1e41c0e39907a78cec2efffa85fa08a52292db,0x13002119b57788b8bfc54bee4a2e565c7b24838bc41ecbe12f318791d039b875e46205ecc3f88ccec2efffa85fa04551152d9,0x162692,0x13002118e5779eb8501cdde1401006f2f94e039c075e5382ff3d2fa788b95971e6cc12c5987bffcdb6effdb0cda86aa028829150a12dd,
0x1a6f76,0x9800846495de9ff0a2ba23d02814073779b8064fe22f2350401bcbe848020319bd6ac0e701d7a85025ff30f7ffcfcfed9a541da8424a84831b,0x98008501cdde5830803797cd8432761178adc2331aef34604b4261efff0a2f623cd300e6e1d7afd4085f66f6f5cfcfee4cd42168362a6c231b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified45 : check rules ![404748, 186300, 47700, 220500, 400000, 147600, 23850, 189000] tree45 = true := by decide +kernel

private lemma part45 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 186300, 47700, 220500, 400000, 147600, 23850, 189000] v) : False :=
  sound rules v hm tree45 _ hb verified45

set_option maxRecDepth 10000 in
private def tree46 : Tree := (decode 40 [
0x146132,0x4c0084f9a61e0422e2e777bff83899a5ee402f82dbf8868bf4f4beca2040f3978104443ef43a8c4a02f50bc2d7,0x18fe76,0x45dfc,
0x158f8a,0x1c6cd2f17c2e4e5c7bff0908327c458397641ed540bd187f1142f7e5bf8db02d6d5fde3ca90efff512e81428a0297,0x31b2a0,0x18085e,
0x3a384,0x48ca53e4e05d343f9785040b1e5805a0abfbf839ca41e98055d30796048e487e500e781d7a5cec2edea85a0b52c1d9,0x26002122294f9080245243f217817890fe4a20a0e963c8ee0e781d7bffc0b5c57f215015c8d3e6099d85d3d7a81850479b8d6a47731b,0x3a384,
0x4c0085084b1e5c405d4c3f989848da87e576121d94f94b0397641eb9405b2abfbff839cc75ebbc057eb4f9e24ec2ef24a85aa0b852e22db,0x98002120d94f8f210a17163c71f8178d0fe3ea40b0369f24f405c02bf8ef7080f2bfc75c039cc75efffe76174eb8a817340f21b94b28f2139b,0x18085e,0x4c001090ef27c370817a10fe1a881ce33af3c9e05aeabf812902b99a7c3b08b92371ebdce761746e1a80b7406e1bfffa86e1399,
0x4c0010908327c37101702afe0b345c95b8f5c6205e8c3f86d207368ebcfc9015c0c1e168e761746e2a80b7406e1bfffa86e2399,0x31b2a0,0x158f8a,0x5c9cb8f7ff84f2e61e2b7072ec83dab02f7e5bf8e70081572f13f8171cafebe09521dd9ea87b50281a4c2a27f317,
0x18085e,0x51874,0x121294f8ff205bbabf8fd21429ac78ff2100af2f8fb0117557795600e781d7bffe05f1c3f905b3b0ba7aea818682096e3ed4824359,0x4c0021436ac78f64120165f8fd605c92bf8ef8100472f8fee140e3778fee0e781d7bffe1172577955d3b0ba7aea818681ff6e4a147fb35b,
0x51874,0x4c002143b2c78eb805cdabf8e8e100af2f8f081180d7793240e731d7bffe13e51878f2c05f1c3f8f1b3b0ba796a817e81e16e51d478435b,0x2600021447ac78eb8422fcaef27a704011cbe3d140a071bbc7a260e731d7bfffc27c542f1f648176cafe351d9d85d3ae1a8172503d15b9b12a3d1441b,0x4c0000845ff5de162ec044bbf7850290b8afddeffffe1208e4f8453bcca9e88a77a808a7a02c8b6ec35b50b22d4d5,
0x45dfc,0x158f8a,0x1300213679878ba8b8b9dde83c05e9c3f8890173eafeec40e30907b9f0be516fe2da2e52dc7a214a90efffa896a04551152d9,0x31b2a0,
0x19f48e,0x1979a6,0x9800850dab1e00a1727ae3dee0120814f89ec1c9020f7eb015dec1e21802f1a1fc5220e6f1d782dc0b9157f7eb4ec2efffd4326813ea27b31b,0x130020e3d907bde01746afee9e05e3c3f89a039b275e1f62e50dc7b9d84f7e61e26e2f9a5bf8ba4ec2efffa865a04a512a2d9,
0xbe976fe29817910fe2484e3461e2c839aa75e35038cc41eeb0178eafee40b94b71ed64ec2effea19a049447257,0x13000102f4e1fc296a1201e4f85158233baef0c420b8afddeffff9d85d1456a8086d01645baac8a1646415,0x158f8a,0x130008b8b9dde93a84bbe61e43c0bfa54bedfd838c241ecf58be516fe2ca0103ee5e2070b94b71e79e4a90efffea258a04394436359,
0x31b2a0,0x19f48e,0x318d80,0x1979a6,
0x1300020404ba7879c0b93d71ebeda0e6f1d7a1f88404d5fe00482f94dbf89cd8178eafe092a13771878a25cec2e944ba80f8a03ce6ffff50f383db,0x980020404ba787d70809ebfc009839b275e8f305ca1b8f6076133f9878c4417cd2dfc4e5817b2afe113676174c44a812d407d9bfffa87d739b,0x9800213661878a8a0808abfc00c0b93b71ebde0080c74f0f182f99dbf898007360ebd142817b2afe0b3676174a8aa810b4078dbfffa878c39b,0x1a6f76,
0x13000204063a7882e81018cde1d242e51dc7b190839aa75e97ca2f9fdbf89cf040515fe006813091878f6fcec2e9edfa8184a04176ffff5105d3db,0x980022fa5dbf886f02031d3c45b839a275ea4c82028aff00382e52dc7b42709690c3ca60010becde368e761754c0a820b408b9bfffa88b739b,0x13000108ccabbc2a36044bbf7851585c57eef7fff84f6285e12459d85d1143a8072d01645bb0eca1646415
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified46 : check rules ![409500, 186300, 47700, 220500, 404748, 147600, 23850, 189000] tree46 = true := by decide +kernel

private lemma part46 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 47700, 220500, 404748, 147600, 23850, 189000] v) : False :=
  sound rules v hm tree46 _ hb verified46

set_option maxRecDepth 10000 in
private def tree47 : Tree := (decode 40 [
0x174ac,0x311e20,0x18085e,0x16670fea602e44afeff856c4a7e9d02dccc1e8804a1299ee707a6253e778d26241e7d5417ed528475440403257,
0xba34,0x4c00849fc99ea360b95abfbff8160d33e6ea1e8514f823856d8a7e61c3485107a755417ebcfa0b352ad10082d7,0x4c0020ba4abf9a16059d43f9f7015c629f9c9a1e7614f95460e7f1d7bffe127021f94f20b86b0799f9505fa821a0d41b7de533f0401135b,0x18085e,
0x1300040b3f87f26d00b94abf84fc0adb94fc92f039f875efffc16ee60f204341021b7ef29021393,0x17ec3a,0x130008168d0fe8a585732a7e7de049de65ef08839e475e8b5049e487e663015f8c1e73f0166cafefffd2f5edb8aa092a0e7d4e7e359,0x9800102d1a1fc93dc1cf23af7fff0adad4fc8d98172069f26b8a07be6e10551efa3d1,
0x311e20,0x18085e,0x22f24,0x4c0021e7b14f8fde0b9fabf8e660b7db4f9a00127ca67bffe15c129f961805a8c3f975f505fa5fca0a1db20c527ac400d359,
0x17ec3a,0x26002057834fa0cc0b4757f2868495487e51b07424ebdffe15d129f9a8824c829f2a6016e10fe702a5ebd43da80c5062db784a62b31b,0x1300215ba29fbfb0ca7e45e9821e6c14fb0802ebaafe7be0b73307b848495487eb7405b843fbffd630e984a1c3570910012d9,0x17ec3a,
0x22f24,0x4c00816a0afeffe057d3079c4039fc75e9800e7d907a5e0498487e5f215d629f9e10497c53e5ea05abc3fa1152f5edf1a822a0e253882db,0x9800215e629f973002c49a7ce56839fc75efffc24a443f26e405b6abf928902dd21fccbf8494053e4d6a97af5041a80bb4168db7df2968a39b,0x22f24,
0x1300215bf29fbd30ca3245e91e1e6714fade82e1ac1edac126121fad382eccafe66205abc3fbffd630e948a1b656d610012d9,0x1300085738a7ef4e0796253ec2d0ca3245ea0582e1ac1ee248494887ebfc816e90fefff82f08afe6925630e968a8716571244004359,0x18085e,0x22f24,
0x174657f2f760e7e1d7bfff092f50fc9f18571ca7e57680b1699f3259413e5bfffa93e3391,0x17ec3a,0x26002125e14f93dc249e43f26501692afe6a602df21fccd40e7e1d7bffc0ad760f2dc8575ca7e613a5ebd408a80d505b9b7eea5b931b,0x130004249e43f264e0bb22bf9611073f0ebdfff85700a7e55800b1b99f303141329bfffa9327393,
0x17ec3a,0x22f24,0x4c00215dca9f97620e791d7bffe125914f92d6057e3079648125b21f92ee05b1c3f99b405a92bf98694bd7a7bea80ca82c96e1054b2435b,0x980002124a14f922da073c8ebdffff817010fe5d8c00b6f57f2e7de057e30794f46092610fc921d057b2a7e5518697af4f7cfa80c63414f45b8418294f4649b,
0x22f24,0x2600020585c8792ef01cf23af7fff8496c87e4bbc0ae294fca73005b1c3f84d38176d57f2b2dd04bbdbfffea4bbc415,0x188346,0xb80b0795705ddd5fcb8016fd0fe5fc2b9453f2ec0e791d7bff092610fc920795453e4aab3974f8a0aedc1d4ab8801299,
0x4c000849b499efffe05c043f91b882f14afe302c15d429f90f682e56d3e4e4e1e4b14f8cd65672e95d2a08046ce4651fc1100143d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified47 : check rules ![404748, 205650, 23850, 204750, 400000, 186300, 0, 189000] tree47 = true := by decide +kernel

private lemma part47 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 23850, 204750, 400000, 186300, 0, 189000] v) : False :=
  sound rules v hm tree47 _ hb verified47

set_option maxRecDepth 10000 in
private def tree48 : Tree := (decode 40 [
0x311e20,0x19f48e,0xba34,0x130011a38c83cb7e15cb29f96a00b0890f299079c665e520073d4ebd6420ba92bfbffc0b2587f0b95417ec33d05794a642012319,
0x17ec3a,0x4c00816830fe83e05ad2bfbff839a641e9d4126c21f977039ea75ea4615db29f9ce8496853e59a05903079b7d2f5ee2da823a0dc536f2db,0x1300102d061fdffe1e6294faba464f222f46182e6ac1ed53093610fd65a15c3a9fbb08177057f28fd630e90fd0d595aa62002319,0x17ec3a,
0xba34,0x4c008162121e4b605b1abfbff8395641eb0a0e761d7afe816590fe14215e029f93ad2f5ec93a81aa097525b2d7,0x98008168f0fe7ab02d1983ccde15f029f99f024d043f1268395641eaaa0939533ddbe05c02bfbffc248c29f296d2f5eea5541328338a66f31b,0xba34,
0x1276267b06068bb20f5af02ef2afefff0ae454fcae8058848793ec0b2c87f0a9d630ec9f5051949f62007315,0x1a6f76,0x130021e4f14fabc816890feffe0bc1abf91d849a087eba43265917a4e05736a7ee7c0ba4307b57d630e8f0a1ad56af10012d9,0x1300205a3c3fbff82f2eafe3f0325c117a5e8499887ebe61e4514fabf8575ea7ee3a0bae307b5ad630e8dfa1ae56b510012d9,
0x19f48e,0x17ec3a,0xba34,0x4c008398e41eab0059fabfbff8163333e5f61274a1f90d039d275e6f615d1a9f94552f5ec48a81ba097525d2d7,
0x398e41ea0016990fe7a8495053e5501644c1e67816b6afeff8499887e59039d275ea705786a7e6b52f5ee3aa0aa0d14cf259,0xba34,0x9800424e94cf7ffc0b1999f2a541ce93af1014175957f272c2b7553f25ee82196ee814864353,0x1979a6,
0x2600205a4c3f9a6c176357f2c40499887e4af073a4ebdffe0b9430796382b7f53f31a8797c53e49aace5d3baa0b3b71154b1c200331b,0x4c00205a643f93840bbb2bf8c7a0ba2b4f93ae126f267bffe15c9a9f92001e5514f8d5159cba587a0851b35e520f04005359,0x17ec3a,0x1a6f76,
0x13000857b0a7e49d8164533e5a98393e41eb4d816dcafefff849c087e1a3049c099ea9d52f5ecc0ea07aa09154915357,0x2600205c0abfbd6c5cacb8f6ba0391641efff02d461fc1dc0e6e1d781a40b1b90f0f552f5eee3541628128a250317,0xba34,0x1a6f76,
0x260020599c3f97102b6e65f2b0839c075e96705db15fdffe12702678a4868b420f5aad672eca5d04dd49722008317,0x26002059b43f9cc83ca132f76f82ec4c1e5ea05e015fdd9e126e267bffc2b9d53f332d672ee3d506194bd4200b317,0x1a6f76,0x9800205a7c3f98100f25ca7c871039c075efffc178a57f26880ba7b079461093110fc8ea0574ea7e5732b3974e56a0a4adc6a54a308800d39b,
0x1174c,0x1300102d121fdffe0bb1307b57c64b622f4cf8790653eb1205e3d5fc7c81260a1fafb02bac53f71d5672e8e050d655abe2002319,0x1300215de29fb8d02ec4c1ed94325b117a840496687ec421e3a14fad8816a30feffe0bceabf8fcd672e8eaa1b356ca10012d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified48 : check rules ![404748, 205650, 11925, 220500, 400000, 186300, 0, 204750] tree48 = true := by decide +kernel

private lemma part48 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 11925, 220500, 400000, 186300, 0, 204750] v) : False :=
  sound rules v hm tree48 _ hb verified48

set_option maxRecDepth 10000 in
private def tree49 : Tree := (decode 40 [
0x311e20,0x19f48e,0x17ec3a,0x22f24,
0x13000816bb0fe89c057aca7e78c816eeafefff839a641eb4c01660d3e9158497487e67b839ea75ebce8492c53e63552f5ef186a0a2a0ed54ed435b,0x1979a6,0x98008493a87e5b50734c83d49a05bbc3f9cb40b0d60f32e857c2a7e66802e015fdffe0e7a9d7ab10247829f2bc52f5ee785412a832ea65d31b,0x1300085018b1e62c048c653e54d8397e41eac1016f30fe6f18493487e5a6039e075eb5981726afefff81640c1e62c52f5eebd6a09aa0c594c5835b,
0x22f24,0x13000205aec3fbe110794e53eb3923279117a5658574ca7ee4dc125d21fadf102f1cafe27c80ba1b4fbfffd630e921aa1ac656ae01000d3d9,0x1979a6,0x124ea1fae605760a7edec1e4494fad502e6cd3effe3279117a71816ef0feed20bcc2bf8a4d630e92fa1a6569310012d7,
0x1300215e229fbb002f56afe546326f917ab3878ec53ec400b9ab07b8e016f30feffe124d21fb31d630e934a1c8571c10012d9,0x17ec3a,0x22f24,0x1a6f76,
0x9800849be99efff02d05a7cf1c05c52bfbf7c1cab20f5b5016bf0fe785092d10fc44a140f32799f4246e29f2a7d2f5ef1854146833ea67d31b,0x98008168cc1e5e60a05563cbcc0e4b907aca01ce73af614016c50fe6cf092c10fcae8122d14f93c00b9d57f7ffd2f5eefbd414282f2a5e631b,0x1754ea,0x4c0085062b1e61405bec3f9b38168ad3e742121c14f94c8493087e5c80e761d7b4581748afeffe0e4b107b07d1e8ef9aa836a0c2530a2db,
0x1a6f76,0x13002326f117ad105010b1ee4005bdc3fbff8489e53ec3a0599b07b900493087ed4805d3abf9545402e940a805a1c8680f57202db,0x98008492a87edbd090eca7d8da05a3307b9e40b7d87f7ff8392e41e0381932c8bd6f205dd2bf93bc280d8ef73cd402e946d402e873cae7931b,0x22f24,
0x1a6f76,0x130020bd0abf88b8c99645e9fc1e4014fadd02eaad3effe15dd29fb93016bf0fefce125a21fb0b5630e903a1b556d210012d9,0x1300215e729fb8e02eced3efe6325c117a98078d853eba20bdaabf881016c50feffe125821fb265630e8f4a1bc56ed10012d9,0x1a6f76,
0x1300215ec29fb7b878c453ebcc0bacb4fbff816f70fef623265917aa90493087ec8c0bdfabf8905630e915a1b756da10012d9,0x4c008492a87ed4614103278658789c53ec4e05bec3fbff8c97045eb580be92bf90b05008b1ecb20bae307b8ed630e90ba1ca572410012db,0x19f48e,0x17ec3a,
0x22f24,0x1979a6,0x4c008579ca7e6f605b2abfbff839d275ebd0125d997b6d816cb0fe7ce124514f8cc8495e87e5dc059034fa1ed2f5eef3a82ca0d953642db,0x98008495065ecbd02c8983cbde125621f889c247629f160816d10fe6ce0936133dcb205bc2bfbffc2be353f2fbd2f5ee845414e82f8a5ef31b,
0x1754ea,0x98008502eb1e5b1072c883d53e058830796c41ce93af59b0492487e54602e015fdffe122a94f93b00b8487f329d1e8ee9e5419e82d8a5b131b,0x1979a6,0x5c12bf95400b0f60f268048d653e42c02e0a1fcab60e749d7bffc249243f22e857a8a7e4e9a805d3baa809d04d1b88aa4d0319,
0x4c0021402327927c059130792680e729d7bffe05ca2bf940e122b94f900c1247a1f910405c243f948b500ba754a8096824f6e289493e35b,0x22f24,0x1979a6,0x4c00105e055fc7da0573ca7e45dc172860f205805b2c3f929c0937133dfff8794053e344eb3974afba082ad9bbd48160800a399,
0x4c000105cf183c7cd305764a7e41f983c8d29f193be0bca2bf8ec3002da21fc8f25849b099effffeb3974ad68a07e0ed9d5a147cd308009e499,0x314340,0x1979a6,0x130021e4194fadf016f90feeca0bcdabf8a58c9de45e9fc124921faec0576ca7ede40b9cb4fbffd652e931a1a7569910012d9,
0x1300102dfa1fdffe0b9c307b93417ae57f2a1078de53ec740923d0fd9d6326e117ac482bca53f75f5652e93850e555c9a2002319,0x1979a6,0x4c0020b9e34f96f415de29f93e005c143f952a0e719d7bffe0bcf2bf8fb01e3f94f90a4124621f90e559cba743a099db8bc52604400735b,0x4c0010af414fc75e078d853e2ec4174e69f22001266a67bfff05ec55fc584817090fe3feeb3974a6ea0744da1c947310800a399,
0x17ec3a,0x22f24,0x1a6f76,0x980081716afefff09188a7ca6c0e4f907af101ce03af6518501cb1e62902daa1fce1a125421f969c0b4369f3b0d2f5ef4c541768314a62931b,
0x130008489c53e4a70503ad5e5788173cafefff8391641eb3c816d90fe63e8494a87e4f2839b875ec6701690c1e54fd2f5eefbaa0b3a0af14af135b,0x1754ea,0x391241ec4a0a0ed63cb3e05d2abfbffc1ce03af69f0485853e4dd02e1e1fcc7205a3b4f9acc248c43f2b451e8efa1541de82d0a59f319,0x1a6f76,
0x122194f8f5d07380ebdfff8168ed3e54600b8687f273e1409ac791b3092310fc8558174eafe3be6a0174e56a8091411b5b8ffa91b3399,0x28c3c,0x130021405d07b990491487eda63264917af10485e53ec8205d62bf93c01690c1ee3c05bd43fbffd402e92fa806a1cd57322d9,0x130023264917aea016b0d3effe14132c7b6c0170f0fef2805dd2bf87a8484053ec0a123e21fb53d402e92ca806a1b6684356d82db,
0x22f24,0x314340,0x1a6f76,0x130010f1e4a7d7423264917a8e4175869f7ff816cb0fefc2092a10fd8920bd22bf88d02bc053f721d652e90750db95b622002319,
0x1300105ee15fc410325b117aa803c6629f5ea82ed4d3eff102d9e1fdffe1252a1fb2e82bd453f71c5652e8f7d0df55bde2002319,0x1a6f76,0x4c0010933d33dfff82eb6d3e443c2bc653f1e561e3b14f8be902daa1fc86202f4eafe2cf2b3974a81a0766da0f947538800a399,0x1300043c6229f5fae325a917ab2705d8983dc08057b4a7ee36c0b6c87f7ffe125021fb35f05eed5fc805d672e8fa14382d5c0808007399,
0x314340,0x1a6f76,0x130010f16ca7d7f83264917ab940b8087f7ad02f84afe247092310fd95615ef29fb794175c69f7ffd652e918d0dc95b842002319,0x130010a02623dcfe124521fb658175f60f73f8789053ec9f192d88bd72a05c143fbffc17d557f2165652e90e50e855cfe2002319,
0x1a6f76,0x15f229fb77078b053ec1405c343fbd302ebed3effe1243a1fb2f0c99045eb040be2abf8925672e91aa1bb56e710012d7,0x98002124221fb64c0f114a7d94f8c96a45ebc8417d857f1f500bb1307b9ca02e1e1fdfff8501eb1ee72ab3974888a1cf4d03795ce50800839b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified49 : check rules ![404748, 205650, 23850, 220500, 400000, 186300, 11925, 204750] tree49 = true := by decide +kernel

private lemma part49 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 23850, 220500, 400000, 186300, 11925, 204750] v) : False :=
  sound rules v hm tree49 _ hb verified49

set_option maxRecDepth 10000 in
private def tree50 : Tree := (decode 40 [
0x174ac,0x31b2a0,0x18085e,0x56f6a7e44f02d2e1fc91c1278267bffc170269f27e503d9b850a3d730f,
0xba34,0x980042b6965f26a024e64cf12a01ce63af7ffc173957f28e00b3487f2922821b6f0e5486e353,0x17ec3a,0x15d2a9f97900aff60f2bf8498853e49302ce15fcc0a05a8c3f99e424c843f24c839cc75efffa5ebd3aea80d50581b8a2a57f319,
0x26002058bc8792642b7753f297816a30fe12205d595fcac6126421f92641ce63af7ffd0499bffea499315,0x18085e,0x260004173657f23590738cebdfffc2b8853f05240ad2173c74380b5787f21fca07446e2f151d0e3d3,0xba34,
0x5724a7e3d05d015fc8605944cf9141cda3af7fd039b8ea3820f,0x2600008497887e44ba80b5d87f27e9815d929f9229c07368ebdffff82e46c1e44ba8175d57f07dcf4112edbffffa912ea495,0x31b2a0,0x18085e,
0x22f24,0x4c00040b2199f2e9985736a7e50e1092c50fc954e0e781d7bfffc174d57f2c2cd04aa9bfffea4aa7413,0x17ec3a,0x57ab4f9c1092c0a7c9501696afe48c0b8887f2f01248a1f91f073c0ebdff85776a7e59297af4f6a80f4155b84a954299,
0x164d33e43642b8c53f1ede05c443f807b05bd583c037849b699efffc176a57f1f5340e05b8fda8e04393,0x17ec3a,0x22f24,0x4c00205aa2bf9146125314f91a605b743f9788125521f91bc0e731d7bffe15e2a9f956a0588b4f9a534bd7a75ca80d282956e28d4a5535b,
0x9800021245a1f9118b0af954fc9bc6015fec1e4da740b8c87f2ac2c124414f9109707398ebdffff816e0afe5778697af4eb85a80d0341369db8a3d29369d49b,0x22f24,0x2b9653f26a02e58d3e57502dba1fca18125521f91bc1ce63af7ffd0471bffea46f311,0x318d80,
0x980010922d0fc88c40b8687f08260aeb94fc91301ce63af7fff05e395fc964c0b1190f2231a088c6ffff522313d5,0x260008162f21e42241ce03af7ffe05c643f83ce0aed14fc8b882f22afe4870248543f211341089bfffa9089395,0x18085e,0x31d7c0,
0x22f24,0x98004175057f28fc0b2699f2b1c1ce33af7ffc24a443f22c02ba253f2562822c6fffd48b0353,0x5784a7e4580b1590f2180e719d7bff092150fc8602edaafe4c40b8e87f07d410dbffa90c293,0x17290fe03c1723ae3d5520e6e9d79b640b3199f0cbd0185bffea18430f,
0x31d7c0,0x22f24,0x249e43f21240af314fc88601cda3af7fff02dd21fc95f4172f69f28a9a08496ffff521243d1,0x17ec3a,
0x4c002123fa1f8ffa05b8abf9480123d94f8fe81401ac791f005c8c3f93a60e6d1d7bffe058030791f14bd7a6faa80d2823e6e43148f835b,0x247f43f20017230fe4607368ebdfe15dd29f90c173469f275041bfea40211,0x172f0fe03e1724ae3d4bc0e6a1d79c900b3799f0c950185bffea18430f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified50 : check rules ![409500, 205650, 23850, 204750, 404748, 186300, 0, 189000] tree50 = true := by decide +kernel

private lemma part50 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 23850, 204750, 404748, 186300, 0, 189000] v) : False :=
  sound rules v hm tree50 _ hb verified50

set_option maxRecDepth 10000 in
private def tree51 : Tree := (decode 40 [
0x31b2a0,0x19f48e,0x17ec3a,0xba34,
0x1300215d829f9a6816770fe78a0e5d907bb881682afeffe059230798f049bc87e394126f267afed2f5ee0da82ba0c8531e2d9,0x260008493853e2bb424b532f64660592307984f0af414fcc740498087e24d80b5d57f7ffe126ba67b6a502d5e1fce3752f5ee4ad50592830a2984f39b,0xba34,0x130004174260f1c6a0bb02bf82bb02cee1fc89705702a7e3f5c24de4cf7fff40e35b8e528e35393,
0x318d80,0x980042b9953f1de00b5187f206824d74cf7ffc174869f20c681b86e47946e1351,0x174260f220177d57f0642ba053f2481cd83af7fc24bb43f2200b5787f27e8226ffd488253,0x17ec3a,
0x1a6f76,0x130008392441efff857caa7e01c0166ec1e1f90b94771eda9816b50fe2b9016e0afedce52f5eed4ea0c1a04ad44ac357,0x2600205c12bfb61c1c7e20f7ff839a275e0dc17296e3da9a05a934f88a00b5c87f146d2f5eefdd418e8118a232317,0xba34,
0x1a6f76,0x9800424d54cf0fd0177357f22b01cd53af7ffc2b7a65f226c0b3e87f24ea81ea6f12d47a8353,0x2600040b2b99f247a0934533dfffc2ba953f1f9205e195fc83301cd13af0d8ba07656eff551d953d3,0x1a6f76,
0xb2d99f292507354ebdfffc2bb453f234905e415fc92b824b943f2174a085d6ffff521743d1,0x318d80,0x9800215e129f92fc05e855fc73302edad3e534c24b643f20b40e689d7bfff0f1f4a7c7a4816af0fe5572b4a74d60a093cdca7d49218800d39b,0x2bc853f20bc24b043f1fb01ccc3af7ffc177069f24000b5c87f24da81fb6fffd47ec351,
0x19f48e,0x31d7c0,0xba34,0x9800205a043f902705d29a7c7fb049a499efffc2bb653f1c4d40d71b947a8d70391,
0x17ec3a,0x2600205aec3f95b02bd653f2608492053e3ed02d795fc7cc125aa1f90680b3069f2dc039a475efffa5ebd35ca80cd04adb946a4ab31b,0xb5d87f063024cc4cf7ffc0b2490f19d8174660f00442ba653f1bf4178057f1ce681a26e5e14687353,0x9800102d8a1fc08641ccc3af3b5e1725ae3d42f40b3499f0c8ea03076ffff50c1c3d1,
0x31d7c0,0x17ec3a,0x1a6f76,0x2e4e5c7b73c1c8620f7ff81682d3e22f07328ebc01c05afc3f89fc0b7057f6d6d2f5eeed5419e8114a228315,
0x4c008b93d71ed240595c8787001706afefc20e39107bff816c50fe0c20e631d785252f5ef16a834a042510a2d7,0xba34,0xb4687f1ee0bc52bf81c05db183c678399475effc2baf53f1b740d1b9828cf291,0x26000215e729f9011c0b2b90f1f4d816c50fe0daa092b90fc7d360e651d7bfffc17a757f217ad03e9dbfffea3e9b415,
0x9800102cea67c319c5c9ab8f4ea307314ebcf5e40b6787f0224a03076ffff50c1c3d1
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified51 : check rules ![409500, 205650, 11925, 220500, 404748, 186300, 0, 204750] tree51 = true := by decide +kernel

private lemma part51 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 11925, 220500, 404748, 186300, 0, 204750] v) : False :=
  sound rules v hm tree51 _ hb verified51

set_option maxRecDepth 10000 in
private def tree52 : Tree := (decode 40 [
0x31b2a0,0x19f48e,0x17ec3a,0x22f24,
0x1979a6,0x4c00205b3abf8fce05893078ee61268a67bffe123f14f8c1a15eda9f8f1805b8c3f90eb4bd7a54aa809681dd6d0154773359,0x4c00205b9c3f9498123514f8f9805bcabf93a2059230792301401d07923e0e6c9d7bffe125021f90894bd7a6f1a80c682486e439491f35b,0x1979a6,
0x4c002140735791dc0589307919c05c1abf93fe05c6c3f93a60e6f1d7bffe124321f901e122f94f8fb34bd7a71aa80ca823b6e39548ee35b,0x260002124221f900000b2460f22408171f0fe4b3202e555fc915c0e6c9d7bfffc282258f22408489653e3c0ea5ebd378da80c4d04481b958ca448141b,0x22f24,0x1979a6,
0x9800105e1d5fc74200b2b99f202c0934533dfffc2baa53f1c8502dc61fc0300172f60f00a9a06b06e53f51ac03d5,0x318d80,0x4c0021e4314f900815dc29f93a00bcbabf928c0b9fb0792ae0e6c9d7bffe05b6c3f954c125021f90895a53a6f1a0975b90e5255c400735b,0x130004174260f199a05b9c3f8e7f05e695fc1270577ca7e357024c84cf7fff40ccdb99928ccd393,
0x318d80,0x1979a6,0x4c0021e3e14f903815e129f93240b9fb4f962a0bd0abf8f4a05c443f945e0e6f1d7bffe124321f90695a53a71aa0951b8e5524d4400735b,0x98002124221f90000af594fc8f7878d053e3e0017b457f23940b9fb07919c07364ebdfff817130fe4ddab4a74de3a08eadc87148ce0800e39b,
0x1979a6,0x13000424c64cf7ffe05c6c3f8df10af214fc68b82f48afe0a10172f60f195940cadb9a9a8cac393,0x5d0983c6ce02f70afe33b43c6529f165a15ee29f8dc602e3e1fc7780498699efffeb5a74a0ca06e4da5e546ce0800b397,0x17ec3a,
0x22f24,0x1754ea,0x4c008487c53e48a05a234f93205054b1e40005c52bfbff839aa75ed00103fd7f910816ef0fe51e0e3e907af951e8ef54a83ea09152452db,0x1a6f76,
0x26002124ea1f902c2801a0f22f048ac53e3bc02cdd83c8ba0e6a9d7bffc0b8c57f24d016eb0fe4eea805d368a809d045db92ea45e31b,0x98008488453e49902d59a7cc5205cf2bfbffc28136af2ae816ef0fe60c071f883d8120e689d7b530249a43f27ad402ef685415282aea55d31b,0x1754ea,0x260008508ab1e3e100b3760f1f0805d2abfbfff081aebfc863039aa75ecc440b9287f25e0120f94f914f071f483d79451e8ef411507aa822a2914f39b,
0x1a6f76,0x980021240a1f8fa602cdd83c839017230fe480c0ba857f224a0e6a9d7bfff0a07963c8390486e53e39b6a0174da2a809d41071b96e2907239b,0x13000214182c78fce848fe87e3d4a05ad34f926c017250fe452c0e689d7bfff8484653e377205ddabf8d365402e9ac0a8098a07e76e6c351f9d3db,0x22f24,
0x318d80,0x1a6f76,0x98002124ea1f902b0af314fc93a82f56afe45881cd53af7ffe1e3994f8f6705d4983c8f8816e10fe518eb4a74da2a0914dc97548f88800e39b,0x1300020bdf2bf8df6857c0a7e456a05b943f9384839a275efffe124d21f8fcf878be53e3b1e0bb834f93905694e9ac0a08b66e53f5226e1001b3db,
0x1a6f76,0x9800107340ebdfffc175660f1f6505eb95fc13782bd253f201a092610fc7d940b7587f237aa07d96ffff51f653d5,0x4c00043c5c29f15f482f82afe297d0930533dfffe15f329f8d638177369f1e43816ef0fe3c42ad69d27dfa06c4369ae146ae42002b419,0x318d80,
0x1a6f76,0x4c00021240a1f8fa6a14012c790eac05c5c3f92a6e0e6a9d7bfffe0be42bf90ab41e2a94f8ee600ba930790ead5a53a6d0ea08909b9336521d584006c45b,0x28c3c,0x13001091fd0fda921e2114fb1dc2803a0f71382ee4d3efff05f355fc44a325a117ae640b7f87f7e25694e90b50e315c4e2002319,
0x260021238a1fb7840b8d87f7ff8502ab1ee8a0f0cca7d9f20bedabf8f6864b422f62802eccc1ee8aad29d237a1d2b41395d14200231b,0x1a6f76,0x28c3c,0x4c0020e681d7bffe1e2914f8e8005c1c3f923a0bb1b4f92e60bde2bf8dec15f0a9f9080123e21f8f335ad3a6a8a084db957520c4400735b,
0x4c0010f10ca7c54205010b1e33340b9187f1c0a0be5abf89ff092f533dfff82ecad3e3aeeb5a749cfa067cda8c946668800b399,0x188342,0x4c0008497899efffe05aeb078c91817a2afe2dc2121a14f8a4e017250fe3700140dac78c91d61ce938aa8039a06496d512519233d9,0x130008787c53ec98848f287ed6482eecd3efff85006d5ee37817250fef8e0c94045ebd082fbcafe1e957c1e8f22871d571bc4001359,
0x19f48e,0x31d7c0,0x17ec3a,0x22f24,
0x4c00214062c78dfa1263267bffe059ab4f9106123914f8b7805bcc3f8fba05bd2bf8b3b4bd7a515a809a81bf6d2a946fd359,0x2600022e4cdc7acf8c245329f0f018172b0fe20bb0a09d63c04fc05cb2bf811ec1cd23af418781672d3e1f47a5ebd1b86a8066501e05bfffea1e0341b,0x22f24,0x980010af114fc69280b2490f194805d1983c004024c64cf7fff02de61fc1694179d57f1b57a06566e6a7519583d5,
0x1979a6,0x980042bce53f195c0b3599f1d9424c14cf7ffc173360f006c17a757f1a0c0b9387f0076818b6e749462d355,0x260008164921e3bec2be253f1e2405cac3f833407338ebdfff848f087e3bec17bb57f1f6140efdbfffa8efb395,0x9800102cf667c31ac0b9a87f01f807330ebced785c96b8f50bda03076ffff50c1c3d1,
0x31d7c0,0x17ec3a,0x1a6f76,0x1300022e4e5c7abce0489253e1d7c141c2c7808a01670c1e193a05cb43f880781750afe092c0e651d7a1d4d2f5e8daba8065a03b06ffff50ebe3db,
0x2e4f5c7ab2a02d2d83c31005094b1e01881cc63af44e4121a94f873402eed5fc10d817310fe1f5297af46d2a806740735bfffa8734399,0x22f24,0x1a6f76,0x13000424bf4cf7ffe15ec29f8c6c02ca243c61c816f70fe0a8817b157f19df40c39b9e328c39393,
0x17c457f1e840b2b90f1d8c0b7d87f0640280458f1d8c1cc63af7fdc248f43f1d8e81d96fffd4763353,0x1a6f76,0x17ce57f032c280d58f17d00b9687f19f024ba4cf7ffc175960f17d2817d6e87d45f4351,0x28c3c,
0x4c002123a21f8e561e1d94f8d7805c543f90b214092c78f200bb63078f200be9abf8e940e631d7bfff5b5ba656a07adb9cc51e40400735b,0x98002123321f8e1c0a08163c75a82ed8c1e3ad41cc63af7ffe0bf0abf8e200f0b4a7c6a2817310fe3ff6b6b74caca0778dcf31475a8800f39b,0x980008166321e147d1726ae3d3a8c0e629d79ebc80b9d87f040b501839bfffea1838411
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified52 : check rules ![409500, 205650, 23850, 220500, 404748, 186300, 11925, 204750] tree52 = true := by decide +kernel

private lemma part52 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 23850, 220500, 404748, 186300, 11925, 204750] v) : False :=
  sound rules v hm tree52 _ hb verified52

set_option maxRecDepth 10000 in
private def tree53 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified53 : check rules ![409500, 225000, 23850, 220500, 400000, 205650, 0, 189000] tree53 = true := by decide +kernel

private lemma part53 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 23850, 220500, 400000, 205650, 0, 189000] v) : False :=
  sound rules v hm tree53 _ hb verified53

set_option maxRecDepth 10000 in
private def tree54 : Tree := (decode 40 [
0x311e20,0x18085e,0x17ec3a,0x3a384,
0x980021245a1f93b20af094fcc0b016c8afe6ba00ad460f2e580e849d7bfff092a8a7ca378171d0fe65da97af50f5a80c34172db7852972c39b,0x178d76,0x260021235a1f92fc0b6e57f26a015d8d3e7430922ca7c9d805d5c3f97242bcd53f2ca83a1275efffa5ebd43da80c50571b784a56e31b,0x5c0abf98f057c4a7e53e056a30794d848ee53e4b81234a1f92983a0875effe05d643f962d2f5ea14a80ca0a76deb529b2d9,
0x3a384,0x1300085724a7efed8ca7e45ea798491687ec2a0797453ecde02dccc1ee8f02ef4afe7f98171d0fefffd630e9abe874c574784005359,0x130001194fc8bd70e41235a1fb3a2c3c9c29f6d4482dccc1ef0a30aec54fdfd480bcc2bfa0dc00bac87f7fffd630e9d6b50f1515e1462002c419,0x17ec3a,
0x3a384,0x188346,0x26002124094f92a80b7757f24a857aea7e561073f8ebdffe05c843f9730248543f2580160ed3e6d3a5ebd410a80bd0549b7dea54a31b,0x4c0021241a1f9256123694f91e2057d307944a1401ac7944a05c8c3f963805c52bf96da0e7c9d7bfff4bd7a7f8a80ba82896e03d4a2535b,
0x1754ea,0x1300021233a1f92de0161ad3e67c21410c47944281724afe47240e7f1d7bfff8175f0fe531a122614f925151e8ea083a80e7a0a216df7c528853db,0x188346,0x130021233a1fb6c848c653eda40573b07bc30175b0feffe15eea9fbce01728afe8343294917b12d402e9d3a808a1e257862d9,
0x130010a02623d9801232a1faf580b1d69f7ff8489e53eb8e02ebe1fdacc328b117aa1c0ba757f190d402e976d40368660acc0319,0x3a384,0x188346,0x130021e4994fb3982df4c1ee9605c843fbff8ca3245eb0015d329fbe78490a87ecb00bc72bf9cdd630e98ca1d4574b10012d9,
0x130021241a1fb3d8ca0a45eb4405c8c3fbff85774a7ef4e0b86b07ba6878fe53ece80bd12bf9a6d630e978a1d4574d10012d9,0x188346,0x130021233a1fb5d078ea53edaa0b7d307bc30175b0feffe328c917b040578aa7ef980bd62bf9dad630e9b2a1e3578610012d9,0x130021232a1fb700ca0a45ec5e05d7c3fbff878c253edb20b86b07bc502f7eafe6d015eca9fbd45630e99da1e4578a10012d9,
0x18085e,0x17ec3a,0x3a384,0x9800215e729f9607091f90fc93a0493a53e4c840b9a87f2e8a0e7e1d7bfff02be5a7ce19016ccafe4a2697af5021a80cf41575b7ef2957539b,
0x178d76,0x4c0020562307942a05b7abf990c0e7e1d7bffe05dbc3f9534123f94f9278122fa1f91d215eca9f94794bd7a810a80d282856dfbd4a1535b,0x122ea1f91901704afe5e01403447937839ee75effe123594f91d017710fe514056bb07937d2f5e9faa80da09c6e05526f2d9,0x3a384,
0x178d76,0x26002123f21f9274176e57f324039f875efff0ae294fcc201e5994f93a416da60f2bf017310fe5f8ace5d408a0b1b6fdd4afc200431b,0x4c0020bc0abf919e15cf29f96bc0e7b9d7bffe05cd43f96d60b8734f9aec123e21f920c1e5014f92d359cba7e7a0aa5b81852a1c400735b,0x178d76,
0x980020bc5abf97ef0aea54fcb07039f875efffc0bb787f2b76122fa1f91d20f258a7c97c82db4c1e52aab3975021a0a72dbf794a550800f39b,0x4009c,0x13002122ea1fb4c817530feffe3294117afe0575aa7efec0bc82bf9ff8790453edc20b77307bbf5672e9c5a1e1577e10022d9,0x130023294117a980489a87eb3c15dea9fb4982e26d3effe0bcf2bf8d4017710fed381e3994faee5672e989a194564b10012d9,
0x17ec3a,0x3a384,0x188346,0x123ca1f919c247529f231039e475efff02e721fcaa40584b4f99500b7857f22e057c6a7e4f1a5ebd3dfa80cd04edb840a4eb319,
0x980020e771d7bfff02e2d5fcab6848ee87e45280afc60f25da14072c792ed09184a7c86f0173b0fe51d697af4f3ba80c3412edb884292ed39b,0x1754ea,0x98002122014f91710916d0fc8fb0505911e4c501cf23af7ffe0575b07931402eea1fc98f01726afe58ce8f474f7da80f141315b8412931439b,0x188346,
0x980020587b4f97ac0916d0fc887839e475efffc0bb987f26dc05caabf90e40915ca7c87e0500311e4a26a0174f7da809d41289b8412928939b,0x4c002122ca1fb9e0122194fb88405d42bf9e34057e307bdaa05dd43fbffe3289917b41c1405477bdab500ba72ba809287b5681395ed535b,0x3a384,0x188346,
0x1300020b80b079424048f287e467a15d929f954a839e475efffe05ce43f95cc02f28afe57f21e4614f92025672e9efaa0a2e6e105528481001c3db,0x3466c,0x13001194088bd4700bccabf8b74247743f5cc878f253eba00aedd4fdb5a05c7c3fb918172d69f7ffd672e951d0d0d5a022002319,0x13001194088bd524123421faf343c6a29f5e98578ca7ed8305ea15fc5d40b9834fbffc0b9d87f70e5672e95d50d195a1c2002319,
0x314340,0x188346,0x1300105ebd5fc626122da1fae08651522f53b05796a7ed3205c85a7dffe05d9c3fb6203c6f29f5e25652e97350cd959a02002319,0x130023281117b2a078b653edec122ca1fb79057bea7ef4c05da43fbff82f84afe6c80b88b07bcad652e9a2a1e6579510012d9,
0x188346,0x980020b80b0792510af454fc95f878d653e43a817b257f28e005dcc3f9338073b0ebdfff848aa87e420ab3974f1aa0944dc39549288800e39b,0x13000848a687ec0d857caa7ed28878b053ec1e017750fedc00ca0245eb0d02f8aafe2f182e68d3efffd672e96ba8694568f44005359
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified54 : check rules ![404748, 205650, 35775, 204750, 400000, 186300, 23850, 189000] tree54 = true := by decide +kernel

private lemma part54 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 35775, 204750, 400000, 186300, 23850, 189000] v) : False :=
  sound rules v hm tree54 _ hb verified54

set_option maxRecDepth 10000 in
private def tree55 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x51874,0x1754ea,
0x4c002140c4479488122621f92e2122b14f931805e5c3f94a20e849d7bffe05c4abf92bc0579b4f9b3147a3a87ba80f282916de114a4435b,0x130004244c43f588c123694fadea02f2e1fd9600173cafe3b34654f22f51d01400297b14702c09a7dfffd402e9b69500f286292b147399,0x1754ea,0x13000204013f7ae1c8485887eb8ea05d2abf8f92815f2d3efffe32af117a9828506f11ec32e121b94faeab51e8e9cdfa80cda18666802f561973db,
0x178d76,0x4013f7b038485887eb44122714faea01750afe3d032a7917aa98501511ec2e057c34fbffd402e9c6a808a186680356172d9,0x1300204013f7be10485687ef1a056a307bfd8487453ef50329e117b7e8503d11effe05ddabfa4f5402ea31a80aa200680457ff2db,0x51874,
0x178d76,0x13002329f917b1c0489887ed760b69b07bd1878fe53ee4015dda9fbff82f44afe8d005e543fbefd630e9fca1ea57a310012d9,0x13002122521fb7e817970feffe1e3594fb9f82dccc1ef883296117b3c8579ea7efee0bdb2bfa13d630e9f1a1f257c410012d9,0x178d76,
0x13002329f917ab201004fdec70121621fad2078c253ebea0b8434fbff857b2a7eca00be02bf8e5d630e9b5a18f6803563810012db,0x1300204013f7bfa8485687eed01e2694fbd482fa6afe8860b73307bfd8ca5845ee181402c47bffd630ea19a201680457ff10022db,0x17ec3a,0x51874,
0x30f900,0x1754ea,0x13001194e48bdaa01224a1fbd500bc687f7d1015cec1efff02eb95fd194141c447bffc242d29f770d1e8ea15d40728800afff319,0x9110a7ddbe05e22bfa058244943f77a0178d0fefff0a08223dfee3294917b5640af860f7fbd402e9fbd404287fcaff7317,
0x1754ea,0x5e643f9248488687e490057430792f8507d11e4be0e7c1d7bff8175cafe580121394f91bd1e8e9fca80ea0986e03525f2d9,0x130004243e29f77ea05e22bfa0520a09a23dfff8ca5045ed73c0bcc87f7eac1221a1fbc4702be983dfffd402e9fdb5011688002bfff399,0x30f900,
0x1754ea,0x13001194e48bd5a81189d77bffc240e29f6088485487ec6c0a15623d92e05e52bf8df80be387f5ca51e8e9b25405e864cac97319,0x130010a0fa23dffe121314fbd640be157f3fe0485487ef6a194a48bdb8c057c307bffc0be387f78a5402ea0bd40428800afff319,0x1754ea,
0x26002329b917aba808027ef5b9850b711ec990901ca7d83e121221fb20c2312aef7ff81794afe380a3d1d35fa80c50c99a00cac9931b,0x9800204013f7b028194a08bd6618508711ece74242443f640c121014fb1b702f855fc6ac0464b5defffea0174d27a80734339da00cab39d39b,0x51874,0x188346,
0x130021224a1fb91017970feffe0b7d307be20ca3245ed3a1e2b94fb9f02f92afe7a615f1a9fbe75630e9dca1f257c410012d9,0x130021e2214fba0817990feffe0beeabf9b28488e87ee8e3282917b618501cb1ef8c0b86b07be35630e9c4a1f3681c57c610012db,0x188346,0x130021e1c94fbd501004fdef980b7d307bfd82fcf4be7c4328c917b858485487ef1e140cc47bffd630e9f7a201680457ff10012db,
0x1300204013f7bd28ca0a45ee101416447bff8784c53ef500a26b379e802e1ac1ef60121521fbdad630e9d2a201680457ff10012db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified55 : check rules ![402372, 205650, 47700, 204750, 400000, 186300, 35775, 189000] tree55 = true := by decide +kernel

private lemma part55 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 47700, 204750, 400000, 186300, 35775, 189000] v) : False :=
  sound rules v hm tree55 _ hb verified55

set_option maxRecDepth 10000 in
private def tree56 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x51874,0x1754ea,
0x4c0021412447934c122514f922a121fa1f91f405ebc3f92ec05c52bf97fa0e7e1d7bffe0563307934d47a3a810a80fe82696dfbd49a635b,0x178d76,0x5eb43f934090fd0fc8981588c1e4bc2be053f2620e7e1d7bff09184a7c8e81718afe5f6a017502a80b4131b7ea92f299,0x4c00214064479268121f21f911605ebc3f9280058234f97d80e7b9d7bffe05cfabf910c122614f9159500ba7e7a80a2824d6e061493435b,
0x1754ea,0x4c00002140737791bb6c05d32bf9144861421c4792bd4a121514f9267a0121021f9236f40e7e1d7bffffe117cd7798f37147a3a81062a80fab6825f9b6dfbe75497e6b55b,0x178d76,0x4c002140bc479232057d34f96aa122114f90ba05d42bf913a121021f91180e7e1d7bffe041a3f791c7500ba79aa809a82466e195491935b,
0x98002329c917b8b3090b8a7dd740483e87ef5240ad760f799e041a3f7bd4f0a0aa23dfff81776afe8fdea0174e8fa809344001a1982bfff39b,0x51874,0x314340,0x178d76,
0x1300215e0a9fbff8487e87eda00bd2abfa34817a10fefc0329e117b3102daec1ef5e1e3c14fba0d652ea04a1ed57af10022d9,0x13001194a08bda8e15eaa9fbfb817b957f4250487c87ee2702f461fdffe0b75307be843c6429f7605652e9f750fad5f422003319,0x178d76,0x4c00205eb43f93200bd4abf90cc1e3a94f91d40e7b1d7bffe121ca1f90b215e3a9f936c0b8434f983559cba7dfa0981b82052590400735b,
0x13000817af0fefff8487087ee4702f78afe845878c253eeed057b6a7efef0ca4e45ed7a82ddcc1efba5672e9fd287e457dd04007359,0x314340,0x178d76,0x26002040dbf7b33c17c357f1dc857bea7ecec090810fd770329e117ad60170b69f7ff878b453ec16aca5d33da19b34165599e200331b,
0x130021405c47bff81036fdefd03294117b920483e87eeec0b75307be402facafe8541e2394fbc6d652e9e6a201683757ff10022db,0x178d76,0x4c002329d117b94215f329fbffe0be32bfa3881e2b94fbb14041a3f7bfde120ca1fbaba0b6d307bc8d59cba754a2009a1a957fbc400735b,0x980021e2214fbb3b0a04a23dfff81068fdefb60241943f77f03293917b95105f655fd04a02ddcc1ef2eab3974da4a2018d0d155fff8800c39b,
0x17ec3a,0x51874,0x314340,0x1754ea,
0x4c00205e943f9184121ea1f91d20e791d7bffe057530792601422447926005d72bf9564121014f914b47a3a7bea80ea824c6e105493035b,0x188346,0x13002121ea1fbc9815d0c1effe05e8c3fbfd8ca4c45edd4121c14fbc48503311effe05d8abfa28d402ea08a80aa20057ff2d9,0x1300205e22bf9f8017a50fefa2057db07bff8505911effe121214fbc40487887ef743289917b74d402e9e6a809a20057ff2d9,
0x188346,0x980021419ac790c702f5e1fc88881628d3e55280bb257f1e200e761d7bfff090dd0fc7fd8486453e3f9a97af4f1aa80c3410c9b8e0290c739b,0x26000205e22bf92338284558f204f017af0fe41bc02bf183c813c0e741d7bfffc243643f1f640483c53e3d3aa5ebd3b64a80be5040a1b9220a409e41b,0x314340,
0x1754ea,0x980020e791d7bfff0a18623c8e18500edde409c240129f22ae120f21f91dc08c46bbcb6301794afe3fde8f474f7da80e7411e1b841291e039b,0x188346,0x1300205e72bfa1981036fdef1c120d14fbc7815d0c1ef963293117b900483c87ef9a141bc47bffd402e9e4a809a200683457ff2db,
0x130021192577bff81036fdec3a1424c47b4c0480c53ec7605f0abf8d08483c87ed1c3289917af0d402e974a807a1a6682a56982db,0x1754ea,0x9800214073778fbe090610fc8c3850cf11e45382310aef2cb60e761d7bfff09f8d0bc89881794afe3e4a8f474f1aa80eb41189b872a918739b,0x188346,
0x1300102f395fc6b6120c21fb1a02317aef7ff8ca4845eb310a0f623d9001406b77af90241429f62dd402e9a2d40428654aca7319,0xca2445eb5e120c21fb360509f11ecb013f2987b24846475deffe0e741d7803017c2afe3301406b77af5d402e995a808a19b566c2d9,0x51874,0x314340,
0x188346,0x130020be62bf9e80487a87ee72328a917b63017a30feffe0b7f307be90500311efa41e2894fbb0d652e9e0a1f657d210022d9,0x130023281117b74817a50feffe0bf02bf9c38787a53ef0e121e21fbc28502911eff60b88b07bfdd652e9c8a20057fb10012d9,0x188346,
0x1300082e02c1efd68ca2845edbf8789c53ef08017af0fefff8500f11efd68486e87eeaa02f9eafe7a55672e9e5e87f257eb44007359,0x1300021e1d14fb21a817af0fed142140d447b4cc8486c87ec7923280917add382fc6afe2f580b9cb4fbfffd672e978ea1a7c56999100153d9,0x314340,0x188346,
0x26002040dbf7b3a8651522f5f20503f11ed540501d9bc6a21e1994fb264241e43f65802e54d3efffaca5d2f2a1abb41655aa8200231b,0x4c0023281117b174040dbf7b4c00a2cb378e021e1014fb47e0b9d34fbffe120f21fb5da1419447b789594ba5aba1bd9a0b656f10400535b,0x188342,0x188346,
0x26002328a117b998241843f7ae0504b11efff02f955fcf32121594fbb500afb60f79901068fdef67ac39d32ca803d1001a19aafff31b,0x26002120c21fb724084566f1c00466f5defff09060a7da26041a3f7b54c650122f6570506f11ee19ac39d291a80350e19a162ae1931b,0x98002120c21fb6d81940c8bd9d88786053ed4c4146666f1dd21410447b96610cf2bbdfff81068fdede42bbff4a80a1cb8d0b915cb30800239b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified56 : check rules ![404748, 205650, 47700, 204750, 402372, 186300, 35775, 189000] tree56 = true := by decide +kernel

private lemma part56 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 204750, 402372, 186300, 35775, 189000] v) : False :=
  sound rules v hm tree56 _ hb verified56

set_option maxRecDepth 10000 in
private def tree57 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x3a384,0x1754ea,
0x260008490087e5d000b0e60f315c122114f95b502e6d5fdfff8172b0fe675c1cbf20f550c0e7a9d7ad910a0a223cc5751e8eeb61505f68316298ae39b,0x1979a6,0x490087ed7857cea7eea0161ac1eea048b253ece0ca0845ebc0173aafe6c017270feffd402e98aa02a1d55d4257,0x13002123f21fb190488a53eba205d82bf8a105024b1ed323278917ab50172b0fee64059cb4fbffd402e94ea806a1a6681e56992db,
0x30f900,0x1754ea,0x651422f5401231a1fb240a0fe23d9f8176eafe30c0b2c69f7fe05d5c3fb3d0908ca7d77d1e8e97550168682b3f297,0x48c687eec8487653ee28163ec1efa017570feff8179aafe6a0ca0845ecb0505111efa5402e9aaa02a1f55f4257,
0x1754ea,0x98002122ea1f924b02edd5fc80a8508b11e4b281cef3af7ffe120e94f911602cb5a7cb8e017630fe4a0e8f474f4ca80db412c9b859a92ca39b,0x1979a6,0x130023281117ab7048ba87ec6005d843fb5901774afe2f0121a94faf68165ad3effe140e447b405402e967a806a1a056802d9,
0x13002121094fb9b848b887ef5e3277917b4e8505d11efd805e6abf9a081640c1efd805d8c3fbffd402e995a807a1fb57ec2d9,0x3a384,0x1979a6,0x1300215e729fbc18490087ed400b90b07ba8878d653ecf03279117ae382f6aafe60405c9c3fbffd630e966a1d5575110012d9,
0x13002123f21fb1c8c9be45eae21e2c14fafb8172b0feeb80ba634fbff82f92afe28015f1a9fb645630e937a1b156c010012d9,0x1979a6,0x130020b9fb4fbff848c687ec581e2714fb060c9e445eb2005d843fb8502fa6afe2c01401507b545630e959a1ab56a810012d9,0x130021230a1fbaa0502f11ef78326f917b380787453ee0c0bf32bf96982e6ac1ef7805d8c3fbffd630e970a1f057bc10012d9,
0x17ec3a,0x3a384,0x1754ea,0x4c00000848f687e5c8b2c05a4b4f9c20ed85098b1e5e9fec0e761d7b5dc6a0392c41eca1b4e120c94f94cf7a01780afefffffe05cc43f99b696d1e8efe79c9a838183a0bd3fd52f4ff65db,
0x1a6f76,0x13002123da1fb93850251deef405e1abf9578c9bc45ec4605cb43fbff81666c1eef4121894fb4c5402e95da806a1de6822577a2db,0x26002123ca1fb95c0b4660f75b8c99645ec9b02f595fc86c120e94fb3ec283758f75b817310fefffa805d28fa805d0eb9a19eaeb731b,0x30f900,
0x1754ea,0x26000850c111ed80c27bd30f662805d6c3fb3e402f715fc6ae039d875e0b800b4c69f7ffe122fa1fb603193c08bd582d1e8e9a675016686c0ab60339b,0x9800214272c7b78c193788bd8b38482653ec970083f66f0e2a05d6c3fbb0802d75a7dfff848be87eda5ea0174af8a80594378da22aab78c39b,0x1a6f76,
0x1754ea,0x4c008167ad3effe13ca987b4a017650fecd23277117aa7048b487ed420e731d785b050ab11ed4205e52bf90451e8e9f9a80ea1a856a12db,0x13002141fc47bff817c0afe5e60599b07bff817650fefd8120694fba48c9ba45ed60122d21fbf3d402e97aa806a20057ff2d9,0x1754ea,
0x4c00848b087ed8414342c7b61017b8afe5320e711d78a3017670fee46326e117af004e2261efb405a6b4fbffd1e8eb45a817a1b056c22db,0x13002122c21fbc98168cc1eed41429ac7bc98107ecde5023265117b74017670feffe13da187ba4d402e9c6a808a1e5684057932db,0x3a384,0x1a6f76,
0x13002123da1fb7e8788853ed2805cb43fbff82fb8afe4e43265917b048501b11eee00ba4307bb85630e93aa1dd577010012d9,0x50cd9bc80123ca1fb843c3029f678c97045ec50a08563dd60bae307b9c0b9887f7fd630e9250eda10aeb217,0x1a6f76,0x260020a31b3788603c2629f65f02ec0d3efff1932c8bd88405d943fbb50282b58f703848be87ed8bac61d27da1c2342695c0e200231b,
0x4c002122f21fb8f01e0994fb496325c117b39605d9c3fbd2e141f2c7b9f00bb8b4fbffe0a68b37877758c3a4bfa1d05a1cc573e0400435b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified57 : check rules ![402372, 205650, 35775, 220500, 400000, 186300, 23850, 204750] tree57 = true := by decide +kernel

private lemma part57 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 35775, 220500, 400000, 186300, 23850, 204750] v) : False :=
  sound rules v hm tree57 _ hb verified57

set_option maxRecDepth 10000 in
private def tree58 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x3a384,0x314340,
0x1979a6,0x4c00205873079222123aa1f90e2122694f902805ccc3f93b005cf2bf93d80e749d7bffe140dac792234bd7a775a80b682446e325491135b,0x98002121c94f8f8a02e6a1fc973839ca75efffc0b3a69f2a32123921f908a0a0b563c8b681762afe3aba97af4ea8a80b34116db9102916d39b,0x1979a6,
0x4c0021237a1f905814102c7917405cf43f92d80e719d7bffe05cf2bf8f16122394f8fa2059534f958d4bd7a743a80ba822e6e40d48ba35b,0x980021236a1f900402e821fc90b039be75efffc243329f1e14059130790c90a0c963c86481762afe46ee97af4e45a80b7410c9b948290c939b,0x314340,0x1754ea,
0x98002122c21f91d30a12a23c9188165cd3e59640bb757f1f5c0e749d7bfff09058a7c84f8176d0fe46ee8f474ee9a80df41231b88b2923139b,0x1979a6,0x587307bcb848b087ee8605dac3fbff81774afe682121794fb7985042b1ef2e3280917b4fd402e9b4a808a1e6684057972d9,0x130010906ca7d854122b21fb3cc0bcd57f15d8c9dc45eb280a0ce23da8e059f34fbffc0bb687f6a1d402e9545403286a4ad47319,
0x1754ea,0x9800205dc2bf8df20a13963c8080482053e3b0c245243f1fa60e719d7bfff02ef21fc8668165ed3e4ed68f474e87a80e341011b95ca901039b,0x1979a6,0x4c0020587b0791341413c479134122921f908e121494f8fd80e719d7bffe05ddabf931e05ddc3f9151500ba743a809282276e2f1489a35b,
0x179cafe2bc8507311ed4b8167ed3efff8c9da45eb3f817790fed1d048a087ed0c8482853ec405402e9556a01ba1a995a97357,0x3a384,0x314340,0x1979a6,
0x13002123aa1fb5982f70afe5fc1e3294fb4a857aaa7ef043277917af5017330feffe0b92b07baed652e96aa1d8575d10012d9,0x4c0082f98afe56e1400b27baf82e70c1eeba05cd43fbff878a253ed30123921fb6a0499a99e006326e117b07d652e956a1d9575f10012db,0x1979a6,0x13000878c453ed50848de87ed828173d0fefff82e50c1eed0857b6a7ef028c9dc45ec0282f76afe5f8d672e96de876d576844005359,
0x980021236a1fb2950f138a7d8710c9b645eb4480ba087f753c14032c7b66605f3d5fc4e502ea4d3efffeb39749dfa1b44d01515b330800939b,0x314340,0x1979a6,0x26002122c21fb1e4174269f7ff8c9de45eb6002ed61fdc1e0beb2bf8a883c4729f61f05014b1ed57aca5d2b8a1ac340895aae200231b,
0x26002140eac7bcc8245643f73c82e70c1ef2a050199bca561e1a14fb7d064dc22f69d0176d0fefffaca5d2e9a1e7b41c55e64200231b,0x188342,0x1979a6,0x122921fba68488053ee5205e8abf9968502111ef860591307be18c9dc45ed2805ddc3fbffd61ce991a804a1f157c32d7,
0x1300117f9697cb96326d917b5bc242c29f74f0504511efd502ef21fdffe059ab07bf54245043f798561ce978d401e87eaafd5319,0x980021e2214fb87a05cf183de5a05018b1ef4b8141666f2b88122921fb95702ef21fdfff8c9b845ed28ebbff4b95a1e9cd02f15e970800339b,0x17ec3a,0x3a384,
0x314340,0x1754ea,0x13000848e087e5668391241ecc08481853e4da839c075ed9c81694d3e67b850a2b1e57581780afefff8173b0fe5e751e8efe6aa0eba0aed4aeb35b,0x1a6f76,
0x26002121294fb4b8247043f72581788afe5000a0a963dd90326d917b2c40b9c87f7ff81668c1eec8a805d2c8a806d0ec9a13eaec831b,0x2600205ebabf8680241129f620816b6d3efff193248bd816123721fb620283c58f6df0173b0feedba805d26ca805d0dbda1a6adbe31b,0x1754ea,0x13000848d687e4ee8390641ec13050acb1e4f5839b675ece38480c53e46e8166ac1e4f581780afefff817450fe55551e8ef72ea0e8a09ed49eb35b,
0x1a6f76,0x4c00205e22bf8dc01235a1f8fb205a5b4f93261417ac7902405d0c3f91600e6d9d7bffe120f94f8e77500ba702a808e82056e579481235b,0x4c00214212c7b70805ebabf863a120594fb1501234a1fb67e3264117b0c405ae34fbffe05d143fbb2d500ba4e0a806286e1687455b8435b,0x314340,
0x1a6f76,0x1754ea,0x980084eda61e5900722483d5bc0590b07954c245443f2a9850b711e55307380ebd9f005dbc3f945c0bca57f7ffd1e8ef3ad41ae82aaa55331b,0x26002122a21fbc8464db22f6ee017c0afe4bf09018a7dbe205dbc3fbffc284658f79b01668c1ef36a805d309a80750f39a222af3631b,
0x1754ea,0x9800850dab1e4d80914d0fc9b005ee2bfbb7c0bb887f28b0bebd6fe684071d483d6bc0e6e1d7b88c26e930f2fb51e8efffd41de826ca4d831b,0x98008168ec1eee109f752fc15a1229a1fbce8083f66f2c6850b2b1ef3a193248bdbee05dc43fbffc278c30f753d402ea155404e879eaf3a31b,0x1a6f76,
0x1754ea,0x2600213a298790bc244f43f1e7050c0b1e3ce0736cebdffe05913078f380bbd87f1fc81794afe4b7a3d1d42fa810d03cdb85aa3ce31b,0x4c0021227a1fb63405f02bf86e0326d117b1ec05dec3fb8a405a7b4fbffe1425ac7b634120013fb1ed500ba571a806e86c6688215b1a35b,0x1754ea,
0x489a87e4a613611879848bebb6fe64405df43f936817b8afeee414392c7929839ae75ee3c0e37107ac9d1e8efffa83ea09552532d9,0x2600084ec861eeec8244d43f7048041fb378e720a17963dc120177d0feea680b5f69f7ffe0e6b9d78351193208bd98d5402ea5a15017a8704ab82439b,0x3a384,0x314340,
0x1a6f76,0x260021e1f14fb4dc247043f6fb0c99245ec6602e721fdffe0ba6307bb2017df57f24585028b1eec8aca5d27ea1da341315d90200231b,0x260020bafb07ba0c64b622f6568785453ed3b0a09d63dd980a23b379004246e43f71f0173b0fefffaca5d24fa1dab42515d98200231b,0x188342,
0x1a6f76,0x4c0021235a1fb890121b14fb56605d0c3fbffe05edabf925e3264117b284140cac7bb7205a4307bb735873a50da802e876e682f95db935b,0x14162c7bb80c96a45ece404133378f9048d287ee68121194fb57016b8c1eeba05d143fbffd61ce92ba803a1dc685457702d9,0x980021235a1fb85c192d48bd92a8787653ed5f0176260f73f2140aac7bb84051699bc896017450fefffebbff491ca1dc6d05015dc20800239b,
0x314340,0x1a6f76,0x2600214182c7b870245443f6d90c99245ec8b05d8da7dffe05dbc3fbb583c2029f67a828e6cde215aca5d285a1c4b42b55c38200231b,0x260021229a1fbc3014e266f23902ebec1ee39192d88bdb9805dc43fbffc3c0d29f6fd85086b1ef3aaca5d283a1e8b44155e74200231b,
0x188342,0x1a6f76,0x1227a1fbbe0241829f7100506cb1ef4f02ef61fdffe042c33792ec64c822f6e481690c1eee4ac39d2c2a80350f51a1a8af4f319,0x4c002325a917b896120165fb8b21424ac7bd6a1226a1fbd4e05df43fbffe0463337914805ae307b9e35873a51fa803287ad688f95eb535b,
0x13000414f266f2e98325a917b65b0913d0fdf2402ec4c1ee970282f88f7ffe05df43fbfa90f074a7dd89d77fe93af440095fff88002399
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified58 : check rules ![404748, 205650, 35775, 220500, 402372, 186300, 23850, 204750] tree58 = true := by decide +kernel

private lemma part58 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 35775, 220500, 402372, 186300, 23850, 204750] v) : False :=
  sound rules v hm tree58 _ hb verified58

set_option maxRecDepth 10000 in
private def tree59 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x51874,0x30f900,
0x1754ea,0x13001194508bdabc05e3c3fbc24285b88f7ff817a6afe75d09010a7ddc2122321fbfc00b0c60f7ffd1e8e9d8540668800afff319,0x1300081012cde6bf8178f0fef6b8508911efff8163ec1eff00483853eee88488c87ef948ca0845ed675402e9be2a01ca20015fff359,0x1754ea,
0x4c0008488087ed0e413ec187b1ad046615defffe05e6c3fb077050c311ed0e40e779d7810b817a6afe35383289917ab90d1e8e9a0da80b9a1a1c568723db,0x1979a6,0x130023281117b71017aeafe72c122021fbea817990fef880586b07bff8482c53eefe141c447bffd402e9c7a808a20057ff2d9,0x130020404b379a28487e87eff61425447bff8179b0fef383277917b718480453eefc0590307bfbd402e9a5a807a20057ff2d9,
0x30f900,0x1754ea,0x13001090a50fda2c328a117abf8287788f68b04f9c85ece208cb2bbdffe040fb378c880be387f5cb51e8e984d4056868aad16319,0x98008485287edca08d02bbdffe1430447b72827e64bf6a38110acde39b073d4ebc0123282117af900be387f643d402e9905403686e4adca31b,
0x1754ea,0x9800204013f7add508caebbdfff84f9285ed048081f66f18fa1211a1fb4611944c8bd600050fb11ed1868f474c02a80ab43461a00bab46139b,0x4c0023281117af9a04013f7b188119fd77bffe1433447b72a13f0217b5900442b378e2a1211a1fb72b500ba617a806a86e5680355b9535b,0x51874,
0x1979a6,0x1300102f321fdace1e1814fb248282188f6bc0c9e445eb850509d9bc5ce122321fb378174369f7ffd630e96550d815af02002319,0x130020a433379a98c9be45edb01222a1fbe50179b0fef9a0b9ab07bc68783853eeea1419c47bffd630e987a20157ff10012d9,0x1979a6,
0x130021214a1fb7001004fded200a4fb378e30507d11edfe3279117b148868d5deffe1e0914fb59d630e97aa1c1680356ff10012db,0x1300221aa577bff81004fded6a0a793378f187fcc85edfc326f917b358509f11ee90121421fba45630e96ba1d36803574810012db,0x17ec3a,0x51874,
0x30f900,0x1754ea,0x10a2cde2b017910fec80488687ec204e3a61ee30bebf6feff850feb1ec2039d875e1c0c9e045eae51e8eaf6a05a185584259,0x130008c9bc45ec04817910fed6a84fba85eda48488687ee76050cd11ee760118acde352846bf5defffd402e955aa015a1ced5cec359,
0x1a6f76,0x1754ea,0x4c008467b5defb6121f21fb418179b0fed641438ac7b4184df861effe2ff352f96f8c9dc45eb880e731d78bfd1e8eb9aa81aa1a156832db,0x50bab1e1fc142dc47af80487c87edde13ed25fb580179b0fed2411a8577bff810cecde2f0326e917afb5402e969a806a1bc56ef2d9,
0x1754ea,0x4c00810a2cde7ee11a5577b1e0487a87eb2405e743fadc04d1c61effe14422c7ac9039c475e540326e117a51d1e8ec61a81fa16455922db,0x1300211af5779f18487a87ef9405e743fbff8c99445eea014382c7be504f8c85ef242fb85bfaddd402e97aa806a1f268df57ca2db,0x30f900,
0x1754ea,0x130008512f11ee170468f5defff81188cde36804f5485ee6f8484e87ee170c9e045eb69817c70fec0651e8e95eaa025a1c315c2e359,0x1300081254cde3ec8510311eee98c9bc45ec68046b75defff84f8285eee98484e87eee9817c70fed0dd402e960aa016a1dd55dd3359,0x1a6f76,
0x1754ea,0x1300204013f7ae98511b11ed9013d2a17b810484487ed9004393378c08c9dc45eb30119cd77bffd1e8e952a809a1b2680356c82db,0x1300204013f7b25850ed11ee46121121fb918c9ba45ec1a13dda17b9a0469b5deffe046bb378da5402e953a806a1c9680357232db,0x1754ea,
0x13002144e447b8281004fdebd804623378c78484287ee0a13ca217bb28468d5deffe326e117ad8d1e8e93ea809a1c1680357052db,0x2600204013f7ace0288688f4708c99445ead0090850fd8d213d5217b314288c58f1c40bee16fefffa805d229a804d0c69a108ac6931b,0x51874,0x1a6f76,
0x130021221a1fbf80179b0fef520a723379a70508911effe3265917b6e0781053eeee0ba4307b9f5630e965a20157ff10012d9,0x13002122121fb908179d0feea4325c117b5487fbe97ed900bc15bfbff850b6b1ee420bae307857d630e949a1c96897572110012db,0x1a6f76,0x980102009fbd580286088f5f31932c8bc0384362aef7ff05ddadfc06c242743f705152befbd87c3fd442f6dfa1c1680357052d9,
0x980102009fbd654287088f5e5192e08bc0403fc242f79515286fbda542023aff74e0a1e163c0604370aef7ffa1d36806574e2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified59 : check rules ![402372, 205650, 47700, 220500, 400000, 186300, 35775, 204750] tree59 = true := by decide +kernel

private lemma part59 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 47700, 220500, 400000, 186300, 35775, 204750] v) : False :=
  sound rules v hm tree59 _ hb verified59

set_option maxRecDepth 10000 in
private def tree60 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x51874,0x314340,
0x1754ea,0x26000213db987919580bd287f2099850cd11e470202f4d5fc80e40e749d7bfffc243a43f23810465f5de5720a3d1d3f18a80ead04705b81cea470241b,0x1979a6,0x130020587307bff817aeafe72a05e943fbd58482053ef14141f447bff8487487efc03280917b765402e9c7a808a20057ff2d9,
0x1300109f910bd95005e943fb258080966f1630509f11ed5e02d09a7dffe121ca1fb57864ee22f5c65402e9605403686aead5e319,0x1754ea,0x130002119757792d884f2c61e3f4e05ec43f8f97039c675efffe05e9abf8e850486a87e3d5c1434ac78f5751e8e9fa7a80f6a07ac6e39151eae3db,0x1979a6,
0x1300102f5d5fce480587b07bffc0bd887f7938508911efff090d50fdfb0327f917b7ac240a29f7945402e9c6d404a8800afff319,0x486887ed5e11a1577bff81012cde2e205ec43fb1b839be75e0223276917ae004fc097ece0142ac47b57d402e96ea807a1ac56af2d9,0x314340,0x1979a6,
0x1754ea,0x130023288917ab78463d5deffe1439447b2b817baafe30013e1a17b378483a87ecc41403b77ad451e8e97ca80ba19856622d9,0x1300109f690bda0c142dc47b490241d43f69d0500eddec0808cc6bbdffe3280917ae40083266f190d402e97cd403a869cad3a319,0x1754ea,
0x130010803797da721403b77ae20081f66f17c0c9fe45eb480a20a23d9f013d8a17b73c232aaef7ffd1e8e970d4056869cad39319,0x130010a1b223db441006f2fb79c27c842f7168110acde3570a01dbbd8da3277117b0a4233eaef7ffd402e972d403a86f4ade7319,0x1979a6,0x1754ea,
0x4c00214073778f22120ba1f912a05eeabf8eb013dea1791860e719d7bffe118ed77958a143c44790f547a3a743a80e282256e2f1489535b,0x130010905d0fda6a1430447b4342330aef7ff84faa85ed270a035bbd7e8327f917adfc083266f18b5402e9775403e869aad35319,0x1754ea,0x14073778ee02329aef2958482e87e44c0a22223c87c0e6f9d7bffc27ab42f23c0103ecde3aea3d1d391a80e5044db8dca44c319,
0x905d0fdb601438c47b61c233daef7ff84f8485ede6022159bc6643276917aebc280d6ef6145402e962d403a86d8adb0317,0x51874,0x314340,0x1979a6,
0x13001050d99bc5ee05e943fb550174669f7ff8504f11ed91193bc8bd77c1e1514fb33c243a43f683d652e96750d995b222002319,0x2600205e943fb950175669f7ff85074b1ee04090e50fdb720a4a337898c3c1629f69d8c9b845ecf1aca5d2d9a1c1b43415c08200231b,0x188342,0x1979a6,
0x13000817b10fef8701644c1efcc8484453ef2d8c9dc45edf10486a87ef7b8505b11efff8103ccde6a5d61ce9a8ea00fa20015fff359,0x4c002121a21fbe2205ec43fbffe326d917bae6141fac7bef8043e337967e059ab07bc2e120714fbbbd5873a673a803e87df687f15f7c35b,0x980020bacb4fbfff02f621fdc4682944cde2fe03c2729f6bc6121aa1fb6af193708bd953050291dee326bbff4b2aa1c6ad04755c648800239b,0x188342,
0x1979a6,0x1300023277917acb50509311ec926120ea1fb1d28112ecde0e0a041a3f7ae9d8481453eb9ac2fae5bfbfffd61ce9086a8025a1925684d9564933db,0x9800204753378ff50803797deef04fbe85eeaa408347ef70b8326e117b7910a16a23de88046a55defffeb0e7494ba802b43ddda1772bdde39b,0x150b66f06c3c0c29f6bc54b8bef524241d43f728284488f64c08347ef5e064dd22f1604357aef7fe87468515d0257,
0x17ec3a,0x51874,0x314340,0x1a6f76,
0x1754ea,0x980084db661efff0a1d963d8c605e9c3fb29c0be7a8f320039c075e3a908cf2bbddec3276917ab7c243843f631d1e8ebd9d40e68632ac6331b,0x130010a18223d8242fb1dbfbffc0bd387f5928c9b645ea3c09f490bd74c121c21fb048086766f038d402e91f5402a8608ac12319,0x1754ea,
0x9800810a2cde6c9099b4c3dffe05e9c3faaf464db22f45005110b1ea8317d7adfdad0121ba1faa0c1cdc3af2f8d1e8eca1541168542aa8331b,0x2600211af577a1cc287558f7d4817a70fefff193248bdd9a121ba1fbea427c042f7b50bee16fead1a805d2f9a80750fa9a3aaafa931b,0x1a6f76,0x1754ea,
0x4c0021219a1f8ec4135d187941405ec43f8f0205f3d47924c0e6d9d7bffe143dac78ec4119dd7791dd47a3aa0aa813a81d96db79476235b,0x1219a1fb6d8469f5deffe05ec43fb7b8c9b445ed021433ac7b6d84f9885ed620433b37865d402e96ba807a1b768b556db2d9,0x1754ea,0x1300084c9861efff8c9b245e7fc0bebb6fec8b010a2cde7740511ab1e9e70486487e9e7039ae75e69e017b30fea0dd1e8ecdfaa098a13cd53ce35b,
0x98002143d2c7bf0917dbedfd426846bb5de9430243243f7e123264117bbe209eed0bdf5a817b30fefffea0174bfaa807943f09a3d8abf0939b,0x314340,0x1a6f76,0x1754ea,
0x1300108ce2bbdffe1449447b5c0279f42f716810e4cde2f8090710fdb0a3276917ac6428076ef5c7d1e8e950d405286c2ad85319,0x130010a1f223dc4411a6577bffc64db22f5fd8483887ee380a01dbbd8f013db217ba3008d766f1ac5402e95054032871cae38319,0x1754ea,0x130010a28623dbe404623378cc0200de5f71b8c9b645ebb308d1abbdffe1403b77afdc278e42f7b5d1e8e9485404e871cae37319,
0x13001024a99bc7421006f2fbc00288b88f75b84f4a85efde193248bd9561403b77b3d0235aaef7ffd402e946540328780af00319,0x1a6f76,0x1754ea,0x130002144c447b56b8501cddebc4013cd217bbda0466f5defffe04393378c5c8c9d845eb99e100a57fb72f51e8e95e7a80aaa1b9756e5e3d9,
0x130008510311ee090482e87ee328c9b445ebe6046975defff84f6085eeb18501addec63011aecde34e5402e94c2a01aa1c655c65359,0x1754ea,0x98002120b21fbb380a039bbdd9c0c9b245ee4585f5db7f2b1614542c7ba6408d16bbd9d604f1285efffe8f474c63a80c143b39a4e7abb3839b,0x4c002120b21fb7ee049533783a811acd77bffe13cfa17bb021406b77b7ee144aac7b7343264117b5fb500ba566a806e86fe690755bf735b,
0x51874,0x188342,0x1a6f76,0x5ec43fb75014292c7b66e3264917b354121c21fb660120094fb3622fba5bfbffe05a4307846d5873a529a803286ce688ed5b37359,
0x4bb14,0x1300205e5c3fbb80c96c45eda6142bac7b9c816e4d3effe13ea957b698486e87ee720482337853d61ce91da803a1ce68c257392db,0x130021214a1fba401272cde1901432ac7ba40c96c45edf613e4a17b9a846e15deffe05ecc3fbb2561ce945a803a1d268bc57482db,0x15262fbd8f821bbd77bffc284a88f6270780397ed68090e10fdc6005ecc3fae3a871aae34311,
0x188342,0x1a6f76,0xa1ae23ce23c54b1bef51a908d82bbdfffc64c922f1895090710fdce2027cd42f6e550a1bd63cb21008347ef5f06a1ce2689e2573883d7,0x980004287b88f412b4200de5f7725464b622f1bf18236faef7fffc54a3bef51a3408347ef61cd8288258f271f027bb42f75d028772568a2c15dc95459,
0x98004286d58f085c286588f5954200de5f738c64b622f05004374aef7ffc549cbef631c3fce42f7428280a80f5b0e8739681d15ce3359
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified60 : check rules ![404748, 205650, 47700, 220500, 402372, 186300, 35775, 204750] tree60 = true := by decide +kernel

private lemma part60 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 220500, 402372, 186300, 35775, 204750] v) : False :=
  sound rules v hm tree60 _ hb verified60

set_option maxRecDepth 10000 in
private def tree61 : Tree := (decode 40 [
0x31b2a0,0x18085e,0x17ec3a,0x3a384,
0x13000205d343f9559816ceafe468a057db4f9a22857b6a7e50d0123921f9156039e075efffe124894f91f752f5e9eb8a80d9a09f86e147527e23db,0x178d76,0x4c00205b8abf9794122921f90ba0563b0792ba05e243f936c15f329f92c40e781d7bffe123994f915b4bd7a7aea80da82576e145495d35b,0x4c0020580b4f97541228a1f905e05c1abf906805e243f929c14082c791f20e759d7bffe122f94f909f4bd7a785a80d6823e6e27d48f935b,
0x3a384,0x318d80,0x13000424d54cf7ffe05d043f8eb005bc583c6d105748a7e3a80178457f077d40da1b92ea8da2393,0x130004246b43f218a0bc3abf929202cae67ca5685754a7e47841cea3af7fff410c5bfffa90c5393,
0x178d76,0x24cf4cf7ffc0b0a90f1a800bc487f06182bb553f1bec179157f1d0681a86e57d46a0351,0x318d80,0x980021e3d94f9126091450fc82e8177d0fe4d242bc353f265e0e759d7bfff05e895fc81602e2cd3e5d8ab4a74f0aa095adc3d5493c8800f39b,
0x9800215e4a9f8d140931933dfff817890fe3494171969f1ff740cadb9a9a8cac391,0x17ec3a,0x3a384,0x188346,
0x4c0021403ac7923e1236a1f90840576307923e0e731d7bffe123494f907205bd2bf959005d3c3f93854bd7a75ca80d282486e2cd491f35b,0x980021235a1f903202ea61fc95c015fec1e46281ce23af7ffe05c62bf93f20a06563c8c5048aa53e3f3e97af4e77a80cd4118db8fca918a39b,0x1754ea,0x980021227a1f8ffb0a0d163c8630178d0fe4574243329f1f0605ca2bf93b207398ebdfff815dcc1e431a8f474eb8a80f9410c5b913290c639b,
0x188346,0x9800214062c7912d0913d0fc7fd8172cafe52180aec60f225a0e731d7bfff0912ca7c7f50178b0fe4732a0174eb8a80a94112db8be2912d39b,0x4c0021226a1f904405d4abf93b205e343f912c057fb079122141044791220e711d7bffe121b94f8fe3500ba73ba80a682246e311489135b,0x3a384,
0x318d80,0x188346,0x4c0021236a1f908415dc29f93ba1e4294f90fa0b9134f976a0e731d7bffe0bcc2bf900005d143f94315a53a75ca0981b8a35258c400735b,0x980021235a1f903205ead5fc9b3817470fe4d941ce23af7ffe0b8c307920f0af354fc947878e453e414eb4a74e77a0924dc62149078800e39b,
0x188346,0x1233a1f900179b57f0782e10c1e4007380ebdfe15df29f9080ba787f225041bfea40213,0x9800102ea61fc1bf40b1790f1f53091950fc7d4c2bd353f1fff05eb95fc85001cdc3af7fffa07d56ffff51f533d5,0x318d80,
0x188346,0x1300021227a1f8ffb857aea7e47fc0b82b0791b1078d053e41b605dfc3f927282f6aafe4ef80e731d7bfffd694e9d70a08f66e28f523621001d3db,0x130000214013579102f0489a87e3e8900be42bf8ef13039c475effffe0b9bb4f94a0f078aa53e3f3b005e043f91b865694e9ced9a089e36e312652205e1001cc4db,0x188346,
0x1300020bdc2bf9313878ca53e3fc81224a1f8f7702e10c1e444c0e701d7bfff857baa7e451005e2c3f91b1d6b4e9caca08a96e353522261001f3db,0x4009c,0x4c0020bdeabf8eb615f129f907e1223a1f8f2805dbc3f913e0b9c34f93e61e2894f8f520e6e1d7bfff5ad3a70aa0851b8f5520cc400835b,0x4c0021e2194f8f1614042c78ff005e343f90800be5abf8e5e121ca1f8eee0b9d34f934c0e6e1d7bfff5ad3a70aa0819b90551fe0400835b,
0x18085e,0x31d7c0,0x17ec3a,0x3a384,
0x260021232a1f9028248529f218016d0afe42a0738cebdffe057e34f98102be153f250817590fe4e4a5ebd3a2a80dd0499b8baa49931b,0x4c002123394f9032140aac7914a0e719d7bffe056db07914a122321f8f9e05c22bf94e805e543f91d34bd7a743a80da82296e3a948a535b,0x3a384,0x98004171769f28dc2bb053f223c246543f20501ce33af7ffc0bac87f226282056fffd4814353,
0x9800082e38d3e3f090931133dfffe15e7a9f8cdd80bca87f19dd50322db9ba4a322d411,0x167533e1931723ae3d55205e843f80e01cdd3af36cd0185bffea18430f,0x31d7c0,0x17ec3a,
0x188346,0x13000205e5c3f87bc8504eb1e02cc05cb2bf82d5839b475e7d022e49dc7ae58848ba53e1e0c05773078682d2f5e8da0a8065a03c16ffff50f063db,0x130002122494f875a817990fe1e4205d4abf829f0b92b71eb6fe0e6b1d79fda05072b1e022605803078656d2f5e8da2a8065a03ad6ffff50eb53db,0x3a384,
0x188346,0x98004172869f263c246143f1ee40bad87f20d41cda3af7ffc2bc553f200681ee6fffd47b9353,0x13000424bf4cf7ffe0b8fb078c3902eba1fc67d057b2a7e31a417b157f053540c39b9e328c39393,0x188346,
0x130004244343f1de8059c4cf922607368ebdfff857c6a7e3c1c17bb57f1f5140ef5bfffa8ef4393,0x4009c,0x4c0021e2714f8a820b8fb078cb805dec3f8d4c125d267bffe14002978cb80be02bf8cc35b5ba4d8a0675b533519704006359,0x980020be72bf9148090cd0fc754817990fe3f583c4029f1dba0e6b1d7bfff0a03a23c7ce82e3ec1e3e76b6b74db2a07eedc93547ce8801039b,
0x17a30fe03a1724ae3d4bc0e6a1d79c900b4099f0c750185bffea18430f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified61 : check rules ![409500, 205650, 35775, 204750, 404748, 186300, 23850, 189000] tree61 = true := by decide +kernel

private lemma part61 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 35775, 204750, 404748, 186300, 23850, 189000] v) : False :=
  sound rules v hm tree61 _ hb verified61

set_option maxRecDepth 10000 in
private def tree62 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x51874,0x1754ea,
0x1219a1f90302e2d5fcac81592c1e44c243d29f20a1415ac7913073c0ebdff817c70fe4528f474f6a8114115b8aa913299,0x178d76,0x2600205c6abf968c243343f206048a853e43502b1d83c8cc1401cd791a41cf03af7ff817c70fe46ca805d3d7a80b50469b84aa46931b,0x4c002140c4479152122014f908205d02bf953e121921f90440e759d7bffe056d307915205f1c3f90ff500ba785a80ae822a6e1e948a935b,
0x1754ea,0x26000205d32bf90720241343f230905034dde42a10a13e23c8cec117bd7797c781cf03af7fff8483c53e46dda3d1d3d70a8103d04831b851ea483241b,0x178d76,0x980021209a1f904402b1d83c7b301752afe5490243629f1e2e04333f7907c073c0ebdfff8504711e4456a0174daea809d41115b928a911539b,
0x260002141b44790c20230aaef26ec0482687e410402199fbc7ed2121114f8ed500bbc57f1f77039d675effffa805d35b1a8099504309b949ca430841b,0x51874,0x318d80,0x178d76,
0x980021219a1f902f0f1c4a7c8a8817b90fe49742bcd53f254a0b85b4f974a073c0ebdfff82f58afe415eb4a74f5ca0930dc28d49120800f39b,0x1300021e2f14f9099817bb0fe46560b78b079164057c2a7e460e0bdfabf94298486487e3f540e759d7bfffd694e9e14a08d06e1eb522c81001e3db,0x178d76,0x260004242c43f1f540af4d4fc8000170e69f2810073a8ebdfffc0be387f1f7da07d56ffff51f543d3,
0x1e2d94f901f090ad0fc7a802f84afe3cf01ce53af7ffe0b8f34f95070af9d4fc866017c70fe4376b5a74ea8a0884dc55d486408010399,0x318d80,0x178d76,0x98000021e2a14f8f58120904d0fc7d42885006b1e43c91816de60f1f48740be4abf9417b902135fbc87923039e075efffffeb4a74e0e1da089510dc7fb994879230800df659b,
0x5758c,0x260021209a1fbc04280888f7ff82f9cafe8630f100a7def23292917ba6016f160f7e10101efdefdead29d40aa202340f55ffe200431b,0x26002140c447b758652522f66a02fb8afe3ce0900d0fda660426bf7b6043c3229f66102e40d3efffad29d2b8a1bc344295bac200331b,0x178d76,
0x5758c,0xbdeabf8a56125fa67bffe15f129f8d201e2894f8a2a04153f78d0c0b88b4f8fed5ad3a4aca069db53751a184005357,0x4c0020be62bf934e11ed0b78f5a0b713078e781e2114f8e7804333f78fee0e751d7bffe140544790175ad3a6ada0829b96e5202c400735b,0x5758c,
0xbe8abf92d05bd583c7a8501d11e4003c3d29f1e40e729d7bff090350fc7881054fde3f2b5a74e0a082dc7d4800801299,0x9800211ed0b78f5802199fbc7a9886475de46e81ce53af7ffe1e1794f8e3c05f7d5fc7650503d11e3f32b5a74d18a0802dcc7947e60800e39b,0x17ec3a,0x51874,
0x1754ea,0x98000205d7abf8e49b08c52bbca0310486287e3de9c284f58f1f8ec0e731d7bffff09050a7c7829817c70fe3f6ee8f474eb85a80f8d40fc75b943628fc7649b,0x188346,0x980021218a1f8f7a090b0a7c7b301764afe4cb80aec60f20500e731d7bfff0a0a163c814017c70fe40f2a0174eb8a80a941029b8f62902839b,
0x260002121821f8f3180aff60f1f1905074b1e3e3209060a7c768e0e711d7bfffc0bc557f239d817c70fe3e82a805d39dba80a4d03e31b9380a3e3241b,0x318d80,0x1754ea,0x120921f91281187d7795e8143644790d813eea17910805e5abf8f280e731d7bffe140a3778f5747a3a75ca80f282256e28d4894359,
0x188346,0x4c00205e72bf8f1c120921f901a1421c47904e0426bf78f38120714f8ed80e731d7bffe118b577932b500ba6c6a8092820a6e4e5482735b,0x120921f902027e242f1d9046455de4ac07388ebdffe05f0abf8e90084d7ef1d8050ab11e408a805d355a80950409b954a408319,0x1754ea,
0x4c00213eba1790e2140d3778eec143944790680e701d7bffe05e5abf8ec41187577957a120621f90cd47a3a72ba80f682196e351486635b,0x188346,0x4c00205e72bf8eb804333f78ea21424c478fca0e701d7bffe120621f8fac118ad77921e120414f8e1d500ba66ca809681f96e64d47e535b,0x4c0021190d7791c813ee2178e38142dc478fb204333f78e44120621f8fb205f0abf8e2e0e6e1d7bfff500ba650a809281f66e6bd47d935b,
0x51874,0x318d80,0x188346,0x4bb14,
0x13001194488bd6da0be22bf8cfc0bce87f6a48486287ec0405ca5a7dffe15f329fb3dc3c4b29f62d5694e990d0cfd59e22003319,0x260023289117b994280c58f7e9017bb0fefff05c1583dfa4121121fbb9c17d257f3c18787853ef50ad29d3f2a1fc340c55fa4200431b,0x4bb14,0x1300105f5d5fce00121821fbc20171860f7ef0502311efde193fc8bdc161e1b94fbc940bcf87f7ffd694e9cad0fed5fbc2004319,
0x1300102f761fdf501410447bffc242143f7b002e30c1efff05f9a97ce02327f917b96c3c2829f7bed694e9d4d100d5ffe2004319,0x188346,0x4bb14,0x4c0021215a1f8efa0b8430790140e701d7bffe1401cd790200be3abf92981e2394f8f7c05ea43f90695ad3a72ba0831b8ce52040400835b,
0x4c0021e1c94f8f5a0b9734f935a120da1f8ee00e701d7bffe0beaabf8e781404c778fc005f1c3f8fb15ad3a72ba0801b8e651f80400835b,0x4bb14,0x980020b9e34f932b0a05e23c7ef8786853e3cf417da57f1c8e121521f8f1407370ebdfff817a90fe3f4ab5a74e14a080edc7ad47ef8800f39b,0x980021e1294f8f3d0a09a23c7d282804cde4530241b43f1e2a0b8e3078f9c07370ebdfff817c70fe3c82b5a74e14a07f0dc7ad47d28800f39b,
0x318d80,0x188346,0x5758c,0x3289117ba4090490fde902e0ac1efc017e157f3d0140e447bff0f0b4a7def0101efdef8ab4a74f1a202d03d5ff8801299,
0x260023289117b49c282b88f7198480687edce0507d9bc7700426bf7b6583c1e29f68e0865f5defffad29d28fa1c7b44315c66200331b,0x5758c,0x26002120921fbe603c1a29f7bd02e30c1ef62193fc8bdea01416ac7bffc143766f3610101efdefffad29d3aaa201b43d95ffe200431b,0x26002141ec47bb0c147266f1f78480687ee9c0f02ca7db4c219e577bffc084d7ef6ee0c9fe45edabad29d26ba1d9b44455d86200231b,
0x188346,0x5758c,0x1300040bf22bf912a05040b1e3c700b843078e7a0785453e39340e701d7bfff8481887e3a0a04153f78f1c56b4e9b67a07ac6e59051e381001e3db,0x26000411ed0b78f4f03c1b29f1bf1086615de413f02199fbc75b40e701d7bfffc142c66f1dfd8506311e3de2ad69d3357a07d837360d47bc42003741b,
0x188342,0x5758c,0x13002120614fb3f8c9fc45ecaa119ad77bff8100ecde33e120621fb628506911edb204153f7b3f561ce956a804a1b6684656d92db,0x11ed0b7bbc1199d77bfe327f117b7013f2a17b580422b378f004333f7b701421c47bb15873a43a80687668d15d8259,
0x9800828fecde1771531afbd094219fd77bffc08667ef6470505711ed1e0f05ca7da9c120621fb9d064ec22f2b6d0ec5a290aec2319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified62 : check rules ![407124, 205650, 47700, 204750, 404748, 186300, 35775, 189000] tree62 = true := by decide +kernel

private lemma part62 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 47700, 204750, 404748, 186300, 35775, 189000] v) : False :=
  sound rules v hm tree62 _ hb verified62

set_option maxRecDepth 10000 in
private def tree63 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x31d7c0,0x178d76,
0x26000205d4abf829e0244829f0c8081592c1e152a1723ee3d77640e719d79d8f8283958f00e6810fefde1ca4a5ebd1734a8056501ca5bfffea1ca441b,0x2600022f93dbf87148243429f0c4c839be75e789e021fdfbc385a056db07809045c91b8f5cc005096b1e0147a5ebd1752a8056d01c2dbfffea1c2d41b,0x130002056eb07813c8488453e16d82e475c7acb80be4f6fe15f42e54d37823b039ba75e72ee044bbf786ba52f5e8aaba8053a035d6ffff50d743db,0x51874,
0x31d7c0,0x178d76,0x9800408027ef1e3417b257f00101ce33af7ffc242643f1e342bd953f1ea8171169f266681e36fffd478d355,0x2009fbc6052125e267bfffc3c5829f002202e42d3e3c4e090950fc00801402c478c19c17c557f000d503069b9fbca3067415,
0xb91d71eaa907374ebcdb2058dc878524081e7ef03f50185bffea18430f,0x31d7c0,0x178d76,0x5758c,
0x4c002120321f8e9e1e2714f8e980b72b078eae0e719d7bffe04223f78fc014002978fc00be02bf93195b5ba6baa0801b94551f80400835b,0x4c00211df8b78f6814084478fa40e719d7bffe043fbf78f641e1f94f8db00be7abf8ee60b8b34f91535b5ba649a07f1ba0751f48400735b,0x5758c,0x120321f8ea0f0e8a7c7302df2c1e39c1cdf3af7fe04223f78f30a05223c7c02fa8afe486b6b74d4a07edcad47c0801299,
0x980020bf12bf8e1a08efc5bc7930785853e34e41cdf3af7ffe1408c778f1c021fdfbc76d0864b5de41b6b6b74c64a07aadd1f1478e0800e39b,0x178d76,0x7374ebcd808977ef0202d0267c305c8cb8f55a036ff50c1cf,0x980011723ae3d52881cd93af37620225dfbc115c0b1b90f09a8a03016ffff50c053d1,
0x17ec3a,0x31d7c0,0x188346,0x4c0008483193e17900e6d1d79edb010fefde1a582f995bf86e40b92771eb70a0577307802652f5e8bc8a8057a035d6ffff50d743d9,
0x120614f80758481393e15b22f9edbf87080b92b71eb4900e6b1d79f6e0b9674de0020043fbf786af52f5e8bc1a8057a035e6ffff50d773d9,0x980021192577810009068a7c2d20be7b6fe16a05c92b8f59000e6a1d79ea60225dfbc3528b95f4de035e97af457ea8057406a5bfffa86a539b,0x51874,0x31d7c0,
0x188346,0x4bb14,0x4c0021e2214f8ef81404ac78f8205ed43f8fba0e6d1d7bffe1212a1f8e7c0be52bf8e3c0b97b4f93075b5ba6faa07e1b91751f04400835b,0x13000204013f78f0f8482a87e39c00bec2bf8dfe8786c53e3ba414064778f3e02e62d3e4a7c0e6d1d7bfffd6d6e9bd9a07bf6e48451e7c100203db,
0x4bb14,0x980020b9fb4f91f20a07163c77502fbaafe35b40bda87f1e400e6b1d7bfff0f0c4a7c7338484887e38d6b6b74db2a0794dcae147750801039b,0x9800204013f78e78090550fc6fe85054b1e39e0174169f222a0e6b1d7bfff0f088a7c71302820cde3536b6b74daba075cdcbc1473c0801039b,0x2d1267c313cc5c92b8f52f8f07350ebce490c081e7ef01d2ca030756fffff50c1d34cf,
0x31d7c0,0x188346,0x5758c,0x98002120321f8e090a09963c74802fcf4be41981cda3af7ffe04223f78e900f09ca7c6be82e18c1e364ab6b74cf6a0766dce5d47480800f39b,
0x13000211df8b78e8c85068b1e390021995778e400783053e31c20e6d1d7bfff810fefde39000a1c3378dfed6d6e9849a073c6ea6351c801001c3db,0x5758c,0x260002141c2c78e09c240643f1b8e828a4cde384010d06bbc72940e6b1d7bfffc08447ef1c138782853e3401adadd32f7a0722b740b54704e2003b41b,0x26000211df8b787140433faef0e53039ac75e7ee1172ce9bd2f46043fbf786d14284658f00108780a53e17cfadadd17b0a0376b7fffd4368a2001c41b,
0x188346,0x1300022e485c7ac710866b5de168e0a22b3780c60b9594de04b21e1214f859a839a875e78be044bbf7869a56f6e8acea035a6ffff50d341000d3db,0x1300020e681d79f190782253e164a2e495c7ac4e0292ecde0400044bbf786900b95f4de022a21a1d77855cd6f6e8af4a03566ffff50d201000e3db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified63 : check rules ![409500, 205650, 47700, 204750, 407124, 186300, 35775, 189000] tree63 = true := by decide +kernel

private lemma part63 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 204750, 407124, 186300, 35775, 189000] v) : False :=
  sound rules v hm tree63 _ hb verified63

set_option maxRecDepth 10000 in
private def tree64 : Tree := (decode 40 [
0x17ec3a,0x3a384,0x1754ea,0x4c0002141eac7907b60589307907b6121494f8ed0c05ce2bf921b005d5c3f918d80e6f1d7bfffe1234a1f8fdff47a3a71aaa80f02820f76e5981483db45b,
0x1979a6,0x4c00205cfabf8ef205d543f91fa140aac790dc059634f94c40e6f1d7bffe1234a1f8fe0122094f8f33500ba71aa80a2821c6e449486e35b,0x1300021233a1f8f7b81648c1e408c05d92bf9157817570fe44be0e6c9d7bfff85050b1e408c121694f8e8ad402e9bc6a809ea08116e583520463db,0x318d80,
0x1754ea,0x9800205dc2bf9113091310fc7b0050a6b1e3e140bc287f20440e6f1d7bfff09028a7c72d01622c1e3e168f474e35a80e740f85b98a28f8539b,0x1979a6,0x122621f8fc302f061fc84a039bc75efffc0b3069f27ee140b477904b0908ca7c78c01776afe3a0aa0174e37a80994104db9122904b399,
0x4c00205e72bf905e05e143f8fd00591b078f360e6c9d7bffe141f2c78f36120714f8e161225a1f8f05500ba6f1a809681e76e619479b35b,0x1979a6,0x9800205893078f4302f1a1fc7e6839b075efffc241c29f1c72122321f8edd0a11963c7a181776afe431e97af4dd3a80c540f45b99f28f4339b,0x13000205e72bf8f8f0178f0fe3cbc1222a1f8e9281648c1e3aba142c2c78eae839a875efffe120414f8dadd2f5e9b23a80c0a07576e77251d5d3db,
0x3a384,0x318d80,0x1979a6,0x4c000417be57f1a9c02e58c1e36f40931933dfffe05d243f8ebdc2be153f1bac078be53e2cebad29d28a7a06f2b692a146de820028419,
0x3466c,0x130010919d0fdb680be1abf95740b9787f7ff8c9b445ec4b05cfd83dd6615f3d27baec3c4b29f6a55694e95750ebd5d662003319,0x13001091650fdbe805d2c3fbffc64da22f66e82fa4afe56c05cfd83dd8c1405357bbb43c3c29f6d7d694e96750ef95dda2003319,0x1979a6,
0x4c00021e2d94f8af741260a67bfffe05d543f8e3b80be12bf8cede15f3a9f8d5d00b97b078d5995ad3a4fbea06c25b4d7051ab3040056459,0x3466c,0x4c0020ba130790141230a1f8f061e2414f8e9e1401ac790140be32bf90c20e6a1d7bffe05cec3f91635ad3a6c8a0829b93d52028400735b,0x980020ba13078f9e0a04563c7cf0787253e398c245343f1d9805d5c3f90a107350ebdfff82faaafe40d2b5a74d91a07ecdcac947cf0800f39b,
0x318d80,0x1979a6,0x4009c,0x13001091310fd9300ba334fbffc280788f6b40c9da45eb8b05f355fc5a005d943fb8483c4129f639d694e95e50d755ad02003319,
0x130010a05a23dae0121ea1fb33817dc57f168017830fedad193b48bd7741e1914fb2a0174869f7ffd694e96450d7d5ae02003319,0x4009c,0x260021e1714fb84064da22f6b502e7ec1ef2602ece1fdffe0bf0abf9480281a58f7930489687ee80ad29d2eda1e6341955e4c200331b,0x260020bac34fbffc64da22f64a017850fee530509d9bc4901e0f94fb3ec243c43f6b085050b1edc8ad29d2bea1bab42355b90200331b,
0x1979a6,0x4009c,0x4c0010f0f8a7c5350501ab1e32b424bc4cf7ffe05dc43f8d5105f415fc61f02e5ec1e32b6b5a749c5a066cda97146568800b399,0x9800205e343f8fdd07360ebdfff8487087e3a94281b58f1ea61e1794f8e8105f7d5fc83202e5ec1e3d4eb5a74dd3a07c8dca5947a98800f39b,
0x188342,0x4c000214172c78f05a2ff2d2f8cea605e3c3f8f88e1222a1f8e92c05a8b4f91b1a0e6a1d7bfffe121014f8e0455873a6c8ba804fe81e0b6e63ed4782d45b,0x260020ba1307bcbc0bc787f7ff8785653ee720a05d63def01222a1fbb6464c622f6e98286ecde530af83d2bda1efb416d5ef0200131b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified64 : check rules ![407124, 205650, 35775, 212625, 404748, 186300, 23850, 204750] tree64 = true := by decide +kernel

private lemma part64 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 35775, 212625, 404748, 186300, 23850, 204750] v) : False :=
  sound rules v hm tree64 _ hb verified64

set_option maxRecDepth 10000 in
private def tree65 : Tree := (decode 40 [
0x17ec3a,0x3a384,0x318d80,0x1754ea,
0x9800205d443f9033091950fc79501782afe3e6827e530f1b58059b3078f2a07354ebdfff850b6b1e3caa8f474daca80df40f29b9da28f2a39b,0x1a6f76,0x4c00205e22bf8d4e141a2c78f821232a1f8f2a0e6a9d7bffe05a634f9260120c94f8dfa05d3c3f9097500ba6d1a809281f06e65947c135b,0x9800205ebabf8eef02ea21fc7ee048c687e3b602402cbf1ace1423ac78edf07344ebdfff81692c1e3b62a0174d60a809140ee1b9d6a8edf39b,
0x1a6f76,0xe681d7bffc0bc457f1e68509cb1e3640904ca7c6c8059bb078d90202be5f1bd017590fe3c3a5ebd354a80c5038db9dea38b319,0x4c000817aeafe05182e515c7ab9b0175b0fe1e0805aeb4f86e00399875e8a8413ec987872c52f5e8e58a8065a03886ffff50e213d9,0x318d80,
0x1754ea,0x260002143b2c78eb480bc387f1e8a8489287e3ad217d76dfc9eb205ee2bf8d2181cd53af7fff84e3c61e4454a3d1d4454a8115503ad5b8536a3ad241b,0x1a6f76,0x980021224a1f8eb402cd983c75a017c0afe3f100bc287f1e920e6a9d7bfff0a14163c75a04f8061e38cea0174e33a809940eb5b97ca8eb439b,
0x260002139e18790278286358f1cd3817870fe3bdf020fd9bc6daa122421f8e69c5f6eb7f2327839a275effffa805d409ea80ad5039a9b8a2ca39a741b,0x1a6f76,0x4c000839a075e874a05e443f874484fba85e1c7405f02bf80328b93f71eb0fc2fb0dbf87e8d2f5e8e12a8063a03846ffff50e123d9,0x4c00040bc887f0e920107ecde01621728ae3d5c4413e5a17874345f6eb7f0f468399875e8a48a5ebd1c36a8063d01c35bfffea1c36419,
0x3a384,0x318d80,0x1a6f76,0x3466c,
0x260020bebabf9238246543f6fe817330fefff0f0e0a7daa414082c7baec64c722f64982ea4c1eebbad29d281a1d8b40f15d76200231b,0x26002122ba1fba7417e557f2568785253edea1931c8bda3a1407c77bcbc175260f7978174f0fefffad29d29da1e7340e55e5e200331b,0x3466c,0x4c0021231a1fb6de0a06337870005cd43fbd841e1214fb348325a117b1701411ac7b8b80bbab4fbfff5a53a473a1c6da0fe57170400435b,
0x260021418ac7bbe40ba887f7ff848ac87eeaf0f054a7db6c325a117b5b0146e66f20182eccc1ee88ad29d26aa1e0b42f15df2200231b,0x1a6f76,0x188342,0xe681d7bffc0b5e69f238048c087e3ae090a8a7c6f205edabf8cec282458f1ea017590fe412ac39d354a805503d5b99ea3d4319,
0x4c0021406ac7b7ce123021fb51e3259917b0040bb434fbffe1e1a94fb2b40a002a787de05d643fbb5d5f07a44ca1beda05d56f9c400235b,0x188342,0x3466c,0x122f21f8e6816bac1e3ae05d043f8fd8482e53e3561414ac78eb817beafe3a80e661d7bffd61ce9a2a805a0766e7151d72d9,
0x2600204133378f680b5d60f7740c96645edbf02eb61fdffe120414fb76c245043f7788506eb1ef0dac39d276a803d0f0da1a8af0d31b,0x4c002122f21fb8161e1094fb48c0bbcb4fbffe05d6c3fbd721410ac7b9d23250117b2d00a4133787275f07a411a1cf1a0f4573a4400235b,0x318d80,0x1a6f76,
0x4009c,0x260021e0d14fb858244943f766017690fefff0511d9bc9343263917b6e0282d58f79502ea4c1eed6ad29d2bba1e6b42bd5e54200331b,0x4c0020a4ab37937a121da1fbcec141dac7bd9005e143fbffe1e0594fb9f83263917b9540ba9307baa95a53a5b4a1ee1a1d157b20400635b,0x4009c,
0x2600214202c7bcb8244843f78a8297ecde43902ed61fdffe1e0394fb86064b422f6ff82eccc1ee60ad29d285a1e7343e55e5c200331b,0x260020a81b3786f4284e58f756017870fef3c05de5a7dffe121d21fbab03fe445f6f00c96845edd2ad29d26fa1d6b44cd5d58200231b,0x1a6f76,0x188342,
0x4009c,0x122221fbc4c240d29f71e017750fefff02d2983de7a3263117b834283258f7a18100acde473ac39d2c8a80450f45a186af43319,0x5e443fbfe14202c7bde13f325fbac05a5307bc2121b21fbde042c33792e3263117ba95873a5ea80687c687d5ef259,0x488887ef2017910feff85054b1ef78c96645ee18782e53ee702eacc1eea8294acde4d57c1e94687c68555ef257,
0x188342,0x4009c,0x260021422ac7bd1c0b5d60f7610488487ef4709f892fdce23259917b914087d66f214017770fefffac39d2a4a80450f49a1f0af4731b,0x2600205e443fbb80285358f7330c96645eda3023199bc31c11b8d77bffc243543f73304fa885edeaac39d271a803d0e69a264ae6631b,
0x2600205e443fbffc244243f7c38780793ee810a0f963df0e0bb4b07b92064a022f74082a26cde460af83d252a1f1b43d95f0e200131b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified65 : check rules ![407124, 205650, 35775, 220500, 404748, 186300, 23850, 212625] tree65 = true := by decide +kernel

private lemma part65 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 35775, 220500, 404748, 186300, 23850, 212625] v) : False :=
  sound rules v hm tree65 _ hb verified65

set_option maxRecDepth 10000 in
private def tree66 : Tree := (decode 40 [
0x19f48e,0x31d7c0,0x17ec3a,0x1979a6,
0x13000205e643f87680b92f71eb492121a94f873281626c1e18ac0e691d7a07585096b1e018605ddabf826cd2f5e8da2a8065a03996ffff50e653db,0x5e72bf821b0903b2fc36d8b93371eb0ac0bcd87f0de4059330785b9172c29bc0450399c75e833a97af46c2a8065406ddbfffa86db399,0x3a384,0x1979a6,
0x4c00040b2190f18108497899effff02ec21fc144a14022c78c08417c557f18d6503021ba020a3021413,0x3466c,0x14025078f903c4529f1c7048b887e3a105d1983c7c005d1c3f90a417c957f2060399c75efffadadd34ca07eb72cd47c82004319,0x980020bec2bf8f85091350fc72402e8cc1e3c24281758f1e121e1b14f8df007338ebdfff817630fe3fa6b6b74d2fa07a4dcca547848800f39b,
0x1979a6,0x4009c,0x4c001092dd33dfff8787653e28ac281258f18a005df43f8cda05ccd83c62802fa6afe2f4eb6b74991a063edabc146280800b399,0x1300020bf12bf8fb8017990fe3cc41e1614f8e0f02e66c1e3b101410ac78ec40486487e38960e691d7bfffd6d6e9ae1a07816e61751d881001f3db,
0x4009c,0x98002121fa1f8e120a09563c74d82fccafe32ac0bbf87f1e761e1394f8db807338ebdfff82eb8d3e43eeb6b74d2fa076cdcd69474d8800f39b,0x1300020baf34f8f5a82890cde35b41419ac78e338486287e377405e6c3f8e988399c75efffe1e0c94f8d85d6d6e9a5ea07386e71451c671001f3db,0x9800040bd287f01db80b4599f0c4cc1ccc3af3b5e85c96b8f50bde80c1c6ffffd43072451,
0x31d7c0,0x17ec3a,0x1a6f76,0x980022e4e5c7ab7c02f361fc3880b9674de0200240d29f0dbe0e651d7a19517f8697c0080bec36fe1f1697af46c9a8065406e1bfffa86df39b,
0x1727ae3d59784fc285e1b7c083f66f009605e743f870117db6dfc3b90398c75e89da97af46d3a8067406d5bfffa86d3397,0x3a384,0x1a6f76,0x3466c,
0x1300020bee2bf8ed4817490fe3fd41e1894f8d9805036b1e3b7e0e651d7bfff82eb2c1e3b7e122d21f8e3556d6e99dba078e6e6f251dbf1001e3db,0x980020a093378c8f091310fc6ff05052b1e39d80bb287f1e920e651d7bfff0f08ca7c6b282ed6d3e4112b6b74ceda0758dcea5473b0800f39b,0x3466c,0x13000214172c78e49848b087e379405d2c3f8f5002ed8c1e35e60e631d7bfff82870cde39fe1e0f14f8d10d6d6e9958a07426e7f851c931001d3db,
0x2600020bb63078b8d00bb387f1d570398c75effff0912d0fc6d98141e2c78de483c0f29f19bb0292ccde3e73adadd32b0a070fb7429546f242003b41b,0x1a6f76,0x31c530,0x9800022e4e5c7ab4cc052b99bc10908b9674de031481cca3af42e101e0a14f86e4805d5d83c2bd4017950fe1c6c6b62f46c13a03816dffffd4372408007949b,
0x980020a5b33781180f04ca7c3638179b0fe1bdc5cb1a6f01742e4d5c7ab2905db9a7c3298398e75e859eb6b746a6a0372dfffd43638800839b,0x31c530,0x1300020a8e337817f0b93d71eaca205e5c3f87078b96d4de00260e631d7a2708780253e1b4e0bbeb4f85f656c5e8da3a03796ffff50da71000f3db,0x4c00117272e3d59007fce85e1af0178bb7f0d5005e743f86e8054919bc0580398875e894eb6b746baa036cdfffd435d08008399,
0x98000205e9c3f8010b1726ae3d3a8c8398a75e7af206f57cff0e03d4060e1bffffa860e1491
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified66 : check rules ![409500, 205650, 35775, 220500, 407124, 186300, 23850, 204750] tree66 = true := by decide +kernel

private lemma part66 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 35775, 220500, 407124, 186300, 23850, 204750] v) : False :=
  sound rules v hm tree66 _ hb verified66

set_option maxRecDepth 10000 in
private def tree67 : Tree := (decode 40 [
0x17ec3a,0x51874,0x318d80,0x1754ea,
0x1300021217a1f8ee88465b5de495a0e6f1d7bfff850dcb1e3ba213ea2178e7f817a8afe334c05ef43f8f0f51e8e9c6aa80e6a07746e6dc51dd13db,0x1979a6,0x5ebabf8a8017bb0fe3c81217a1f8ee8508eb1e3be0e6f1d7bff8be956fe546120214f8e45402e9c6a80aa0786e5b51df2d9,0x980020404b378a32090b90fc7478bead6fe4f541cd93af7ffe142d2c78e8f09f650bc70c817bd0fe3ad2a0174de3a809540e91b9b5a8e8f39b,
0x1979a6,0x1300021214a1f8e6a050c2b1e39a805ebabf8cab046675de466613f325f8de1039b075efffe05f1c3f8e7cd2f5e9bb4a80c4a07356e71751cd43db,0x4c00045c9db8f59b981012cde005517d56dfc414613e9a178731c1cd43af4272817c70fe1c51a5ebd1c2ca8063d01c2dbfffea1c2c419,0x318d80,
0x1979a6,0x1754ea,0x4c002118e57794c405eeabf8e5e0e6f1d7bffe13dba179162100472f90aa143ec47903c140a3778ea347a3a71aa80ea82156e395485535b,0x130002120921f9072850cd11e409a0e6f1d7bfff85028dde3b3213e7a1790908465f5de4d0e04193378ef4d402e9c6aa8098a08396e395520e53db,
0x1754ea,0x4c0021194d7794341446c4790801208a1f90ca13d2a1791b00e6c9d7bffe040fb378e54140a3778e7747a3a6f1a80e282196e439486535b,0x5758c,0x13002119ed77bff8482287ed8413de217b770500701ec1a3275917af5850d311ed7c0425b378c0d402e95fa807a1b1680556c22db,
0x13002143bc47b59046755deffe13d7217b9b8480687eda20442b378cc0c9d645ebc2140a377b02d402e962a807a1b456d12d9,0x1754ea,0x2600022e4edc7ad4b02328aef0f3805034dde1d3607360ebd0770040fb3781278200aaff006204f6285e1ee9a3d1d1c74a8078501d39bfffea1d3641b,0x1979a6,
0x98002119757790a60a1b223c7da810ccfde380c27c942f1d160e6c1d7bfff090310fc7da81064cde3a36a0174c65a808f40fb5b9cd28fb539b,0x9800022e4edc7acdba0a069bbc39dc8110acde051c4233caef0e62613dba17879af07350ebd09d5840155fe00c2aa017470b7a805054073b9bffffa873b949b,0x51874,0x318d80,
0x1979a6,0x4bb14,0x130008504911ed808485e87ed0982e94d3efff8784853ece38c9da45ebf082816cde2dc8179f0fed59d694e96a686c656c044006359,0x1300102f761fdebc0a293379b7c172c60f7b78782a53ef7f090810fdf583276917b97c283288f7ffd694e9b45100d5ffe2003319,
0x4bb14,0x26002140dc77b8243c1029f6b30485c87edd205d69a7dffe05e843fb7f464da22f667028e2cde2bbad29d2cda1c2b41795c12200331b,0x260021422ac7b8ac435baef7ff82960cde270193688bdb68121021fb8a03c0129f6dc017bd0fee50ad29d2fda1c7343e95c56200331b,0x1979a6,
0x188342,0x4bb14,0x260021214a1fb44c0bd587f6cf017c0afe26b0a0a563dab6120b14fb34864eb22f64501686d3efffac39d2f2a804d0d5da118ad5b31b,0x11a2577bff8483487ed5e120394fb470507111ed763275917b110103ccde2f805f1c3fb31561ce971a804a1af56bb2d7,
0x260021214a1fbda43c2129f7a48c9b245eec80a08563dfd60a30337986c172f60f7aa817c70fefffaf83d335a1fe342195fd6200131b,0x188342,0x4bb14,0x1300102f561fdea8059bb07be80283b88f7ff8480397ef5b193608bdccc041cb3798ec242843f7fdd61ce98e540268800afff319,
0x4fb885edc0509311edf8483487edf8c9b045ec9010f8cde31846a55deff817c70fed0561ce95ea01a1c15bf257,0x2600221af577bffc283458f71f0781a53edae193188bdb00121421fb84014be66f131817c70fee50af83d2aca1c8b42f95c7c200131b,0x318d80,0x188342,
0x1979a6,0x98002120921fbbf909f990bdb600509f11eefe464ed22f6c50044bb378f1e02135fbdb9e046875defffeb0e74895a802d43bf9a220abbf939b,0x9800117d9edfd17d42351aef4efe0a18223dc3b0241143f7fff193688bc903854bfbef4eec02135fbd985427d442f785ea2000687dc57fff3d9,0x9800110d66bbd1ba8284988f7011193688bc943454b8bef51080f018a7ddb9c176eb7f4b680802397dfd20084d7ef68e6a20006881457fff3d9,
0x1979a6,0x188342,0x5758c,0x2600211a1577bffc27e142f6cb0481887ee38020a9fbda723275917b434284688f71c010becde364ac39d283a803d0e39a11cae3831b,
0x9800846815defff08f685bdde604333f7af9827d242f6ea0112ecde16e193ac8bca542a66df7a1e0285588f68050ebda2d8aebd319,0x98010a0f623db5864d922f30502199fbd9b03c0329f6d7090310fde4014d166f0d4152e6fbd028434daef7ffa1e568a857962d9,0x188342,0x5758c,
0x26002142bc47bb1864d822f6a804f9c85ee6808d42bbdffe120621fbb1808b766f1c281054fded7dac39d24fa803d0ec9a122aec631b,0x9800847b42def61023a99bc3441432c47b684234eaef7ff810ccfdec4015302fbd002326c117972427c042f73fd0f29a2eeaf2a319,0x3fd842f75c54acbef440435baef6fc08667ef740285158f72c64c622f3bc200aaff7fc1770b7f18288069555ff257
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified67 : check rules ![407124, 205650, 47700, 212625, 404748, 186300, 35775, 204750] tree67 = true := by decide +kernel

private lemma part67 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 47700, 212625, 404748, 186300, 35775, 204750] v) : False :=
  sound rules v hm tree67 _ hb verified67

set_option maxRecDepth 10000 in
private def tree68 : Tree := (decode 40 [
0x17ec3a,0x51874,0x318d80,0x1a6f76,
0x1754ea,0x4c002119d577914805f3d4792b60e6a9d7bffe14402c78e461216a1f8e46134c987948005ef43f8e6b47a3aa40a814e81c96daa5472335b,0x26000211a75778f3b427c742f1c31850d8b1e391907354ebdfffe0433b378d7a8242d43f1c8c817bd0fe39aca805d3687a8092503919b9f46a391941b,0x1754ea,
0x4c0020428b37982e14492c78cd60e689d7bffe101457f8d6011a45778cf41315987981a05ef43f8d8347a3ac0da818a81ac6d38946b035b,0x4bb14,0x26002121621fb7b40bd087f722850e0b1eded09ed50bdc103263917b540235caef7ff8110ecde142a805d2a6a80750deda31eaded31b,0x130020462b3784a8483e87edf4143f2c7b7d046b55deffe3263917b6104f4e85ee7605ef43fb865402e958a807a1be68e156fa2db,
0x1a6f76,0x4c000839a075e874a13e0a1787520b93f71eb0fc0433b3780388bec36fe1f8205f1c3f871252f5e8e12a8063a03846ffff50e123d9,0x462b37806a2e515c7ab8813d821787782fb75bf87900e661d7a29205f1c3f87174bd7a387a806680e26fffd4387357,0x318d80,
0x1a6f76,0x1754ea,0x98002119b5778edc09e510bc797810e4cde34241cd53af7ffe1007d7f8de90a26d63c6b605028dde37a68f474da2a80df40de9ba3928de939b,0x5758c,
0x1300211a5577bff850f311edfa1208a1fb808c9b245ec0c13d5a17ba80500701ec520451b378c85402e94aa807a1c0680557012db,0x130011531afbd7761201a1fb5c0288788f57605028dde9a409e750bdcf811a4577bffe86b8ad70313,0x1754ea,0x1300021456ac78d6001188cde370811a25778d1a84f0685e3cbc100472f8dc3039a275efffe140a3778dc2d1e8e9ac0a80d9a06e16e9df51b863db,
0x5758c,0x13002047db37846846b35deffe13cd217bca8500701ee22100472fb890c98e45edfc14462c7b7f5402e95fa807a1c4690057122db,0x9e310bde00480687edac54b9bef5de144b447ad30a051bbd39846af5deffe86dab6b291,0x1754ea,
0x2600020e681d7a241808c466f02de05034dde1d451728ae3d5ff81205a1f8030c278e42f1014046875de1c2da3d1d1c80a8078d01d45bfffea1d4541b,0x1a6f76,0x4c00020e681d7a1d14140d3778739613d2a1787bd82e4fdc7ac4081205a1f803022fb0dbf8818c046bb378037f500ba3846a8050280e736ffffd439cb45b,0x9800002140d37787eda2193148bc0c70c8b94571ebeab60279442f114e3e11ac57787ccf00902d0fc01a628399875e78e0cea01746789ca8049b1407eda1bfffffa87eda259b,
0x51874,0x318d80,0x188342,0x1a6f76,
0x980022fb9dbfbf3109f750bde97050aeb1efd6c2362aef20883263917bc81090b50fdfad817bd0fefffeb0e74c0aa803f43f5da2c1abf5b39b,0x2600022fc05bfacee0242c43f7eb8050d4b1efd7009f310bdf288325a117bc9242370aef3e05017bd0feffffac39d2b9ca8038d0fd71a35baafd7041b,0x130000087fca97edaa710509f11ebceb8086f35defffff8a9337deca6b00485a87ee3957850aab1e07b1a817bd0feb7864d7a0e8053b6871cb2571cabc400006559,0x1a6f76,
0x188342,0x4bb14,0x2600213ec217b738284e58f7110113ccde1e302f561fdcd01213a1fb88864c622f6ca846c35defffac39d2b1a80450e25a234ae2231b,0x26002046db378748285d58f71c046c15defff193188bdbba120ca1fb8e027ca42f725817c70fee4aac39d2bfa80450e39a2a6ae3831b,
0x260020bbe5bfbffc3fe242f7600c96645eea90a11d63de8221b65778b88242743f7a0817c70fef55af83d2a0a1e8b44555e82200131b,0x188342,0x4bb14,0x260021430ac7b9d40bd687f75c8c96645ede509f190bdcc41213a1fb9d42370aef7ff81208cde177ac39d27da803d0e75a2ceae7531b,
0x2600211b7577bffc64b322f41484f7085ee620a1bd63da52120ca1fb82c54a0bef2c4817c70fed3aac39d176a80250e0da2ecae0b31b,0x130010ff38abdb641213a1fb904437baef7ff8c94045e9f30a16963db742a465f78f000be387f6e657c1e89e50e45a32eae41319,0x318d80,0x188342,
0x1a6f76,0x9800117dcedfd303c287088f72eb090450fdfffc27c142f7ac002135fbd9830235faef467e152cafbd25dc64c722f277ca2000687dc57fff3d9,0x144044798ea08db6bbdfff8a9497de8b3827b042f76e8100472fbc9702135fbd9d80c96845e5870288758f3af743c99a3fb2bc97397,0x980022a4edf7a3dd0a1aa23c97907f9285eea104376aef7ffe100472fbd5302135fbdad7850e4b1e910864b422f2def43d55a4222bd53399,
0x1a6f76,0x188342,0x5758c,0x9800846bd5defff0a1a223cfaa13de217b908286b58f2448481687ee46152c2fbd5b404153f7ae3464c622f139d0e49a1f0ae46319,
0x47b42dedf0287688f5a813d7217ba6152cefbd8505032ddea3c235caef7ff4371a062b70293,0x980082ef96fe04d192cc8bd09404333f7ba303fc642f7438481687efb01527afbce7421b4d77bffc286458f74650fb1a5e0afb0319,0x188342,0x5758c,
0xa9457dea808db6bbdfe32599178b027aa42f760481687ee8020a9fbd76143eac78fc287888f46d0e9a20ae8217,0x980108f685bdf38288b58f5040a21a23c86864b322f3e502199fbdb5854a4bef38409e750bde40236baef7ffa1ec698157b22d9,0x9800886f15defff0a1c223c4b004333f7ba4c3fb442f7668a91f7de5f70a1dd63d8fc1205a1fbec464a022f4a5d0fb1a5f2afb1319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified68 : check rules ![407124, 205650, 47700, 220500, 404748, 186300, 35775, 212625] tree68 = true := by decide +kernel

private lemma part68 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 47700, 220500, 404748, 186300, 35775, 212625] v) : False :=
  sound rules v hm tree68 _ hb verified68

set_option maxRecDepth 10000 in
private def tree69 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x31d7c0,0x1979a6,
0x5f49b7f0db84fc085e17b1725ee3d646043fbf786bc1cd23af40101064cde007a5ebd178a805d01b1bffea1af317,0x4c00117266e3d5f98beab6fe1a74088566f007613e72178607021fdfbc35c8399c75e829297af45dfa8057406b9bfffa86b9399,0x4c00117d52dfc32684fb685e16a8088566f0072044bbf7869607330ebd0238b92d71eaf9697af4597a805740695bfffa8696399,0x51874,
0x31d7c0,0x1979a6,0x4bb14,0x1417ac78e5805ed43f8e8c0a153378fe80b99b078dac1211a1f8dec0e691d7bffe1e0f14f8ddb5b5ba6b8a074db99d51cb04008359,
0x26000204013f7870e4241543f0de78507ab1e0110172c69bd32e821a8577884dc1cd23af40d30781e53e1b95adadd1b2ba039737fffd438722002041b,0x31c530,0x2600022e4cdc7ac47c0be7d8f0db70298ccde04d407338ebd071a21afd778673c5cb4a6f00c28781453e1b60ad8bd1b1aa037b37fffd436c02001e41b,0x9800204013f786c2172ca9bc02b8781253e1af85c98b8f581a0bb8dbf87500732cebd07e0299acde00f6b6b746afa0370dfffd43610800839b,
0x1979a6,0x980022e56d37810305d9edfc3810783653e19e8175469f00762e4a5c7abec07330ebcfee8103cfde1ab6b7b7464da0366dfffd43568800839b,0xbb9dbf86e029b6cde0121e0394f8668b9614de0102e4b5c7abd0399075e836040f3f786a56f6e8cca0366fff50d410012d9,0x31d7c0,
0x1979a6,0x188342,0x4c00084fb685e17ce11a0d77859d8b92f71eb23e043fbf786ba8112ecde04ca0e691d7a00ad61ce8bbfa8026a035d6ffff50d753d9,0x98004434faef1968240643f7ffc284388f75b43fe730f716464d822f400c087f7ef6dd054babef37481765b7f7a86880068dd55fff359,
0x188342,0x4c0008b93371ebede11a7d77863484f9085e1a56043fbf7874d0399c75e7222326b917816cd61ce8a83a8022a03a66ffff50e9a3d9,0x9800454adbef2f805c99b8f6c54285488f65fc64c522f47443fd542f737c435daef7ffc087f7ef6e8c2005aff6ec287f56e9cd5fd5359,0x4c000221af57784cec1ff2a17859b6044bbf78695a0a9eb37817240e661d7a04702e4b5c7abe5b5bdba2cb9a0358dbffff50d2b440038459,
0x31d7c0,0x17ec3a,0x1a6f76,0x5c9cb8f56784f7885e18a021fdfbc3600e651d7a1645f61b7f0cb011aecde019a5ebd179a805d01b1bffea1b0317,
0x1254cde025a2e4f5c7aa9b8bedb6fe181e043fbf786bb84f5485e19100e631d7a20052f5e8bc1a8057a035e6ffff50d773d7,0x51874,0x1a6f76,0x31c530,
0x4c00045c9cb8f57a702efb6fe1c210ff7d0bc37320a92337808ec0be687f0db38399475e8763ad8bd1b59a037ab7fffd436b22001f419,0x4c00102009fbc35b82a56cde01bc3fdd2af0d662e4d5c7ab990731cebd0de82efd6fe1bbab6b746a1a036adfffd435b88008399,0x31c530,0x4c00082f156fe1cd01fed22f871f0b93d71eb1c23259117807c017cd0fe1c240e631d7a10556c5e8d0da03916ffff50e0b1000f3d9,
0x4c0008b93971eaf9404013f786d90c96245e01520bc5dbf87020398875e85001fe515786d5d6d6e8cb7a037b6ffff50db21000f3d9,0x1a6f76,0x188342,0x2600022e4e5c7ae3e4235daef0c960a9677de057d021fdfbc39b80e651d79e2442005aff007e84f6c85e1b8eac39d14b0a8022501dd9bfffea1dd841b,
0x980022e4e5c78bde1527efbca578c96445ead403fc342f74e6043fbf7bcb508016bfdf12850d2b1eea30436baef7f4944001abf02bfff399,0x188342,0x4c0008b93d71eb9a213d2a1786dc8c96445e05a4043fbf78755046d95de17f00e631d79dea561ce8a7ca8022a03ab6ffff50eaa3d9,0x980045c9eb8f548c5490bef5a50287588f549c3fb242f69f0087f7ef58901cc63af38cc2005aff621c437aaef6dae86f76fffd5bde359,
0x9800022e4d5c7a751907314ebcf5e40112efde004f46f57cff0dfbb4060e1bffffa860e1491
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified69 : check rules ![409500, 205650, 47700, 220500, 407124, 186300, 35775, 204750] tree69 = true := by decide +kernel

private lemma part69 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 220500, 407124, 186300, 35775, 204750] v) : False :=
  sound rules v hm tree69 _ hb verified69

set_option maxRecDepth 10000 in
private def tree70 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified70 : check rules ![409500, 225000, 47700, 220500, 400000, 205650, 23850, 189000] tree70 = true := by decide +kernel

private lemma part70 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 47700, 220500, 400000, 205650, 23850, 189000] v) : False :=
  sound rules v hm tree70 _ hb verified70

set_option maxRecDepth 10000 in
private def tree71 : Tree := (decode 40 [
0x1cd6d6,0x146132,0x260107f60e7da517193bbdff1cf0297daf8887de64443e0baa35a005405253,0x2e954,
0x316860,0x1be0be,0x2600205a3b0781340b2290f09003873a5efff02ed15fdf4a0e719d79ffc5cb9b8f4e84ca9efffd43aa80e8a1d1317,0x260023dec2bfbe3c6f3fcff12e039b675e60b070ac83dffe2e5f5c7aa58778e87f0074ca9efa7d43828102a203317,
0x1be0be,0x260020e14e97bffc5f64b7f0548176aafef8f07338ebcff42e555c7a6a86f52cff094cca9efffd440280d2a1a5317,0x98020e06697bff1cf595fdfe0398e75e8406f4ecff0dc2e57dc7a5817dfedfc054ca9efff510280d2869297,0x316860,
0x1be0be,0x158f8a,0x130041c16d2f4e80e719d79ff0202613c3304a0261e6285cb9b8f4e82fa1dbf8791c0299bdc5ca90efff511a80ea874299,0x45dfc,
0x311e20,0x1300109a5cc3c6d605dac3f89901ce33af26b8101acdee15172e6e3d8820e2a907b6fc5f66b7f119cec2efffd42d28122a244319,0x4c008b96371eb88131a1878820488065eeea05dfc3f88c8101acdee340e6c1d79540b9994de04c2fb2dbf8844ec2efffa85fa043510d2db,0x311e20,
0x51874,0x1300084b7461e68b81134cdefff839c675e5570407b5fe0db0b97371eb04038aa41ea550ef9f0fe2254ec2efffec080a859e810c8066d442e35d,0x260008e1aacdefffc08027ef1c56101257f8e2b0738cebd82e8c9da45e0660257b30f4aa03e6bac78da90715483c9634ec2eea8d5095a81c5a8e2b39b,0x51874,
0x4c0045cb1b8f55c0389241e9921c2419bdffe1019d7f83201cd83af2de04af061e7201df661fc3ef3b0bbfff603ba85f501f2017ca1f031d,0x130008501cdde31984a8461e9a08389241e460106995de0038e178cdefff839b075ecac0f9b4b1e2fa100355fe319cec2eed1ea145a0635463335b,0x13000917977be22d039b675e77e90970cde99884a9a61e63e8385641ea3110856ade6b0848e687e0498b97d71e99acca9efffea1d5a0439443a35b,0x1be0be,
0x158f8a,0x13004243a30f7be2fa05bf8671cf815fdd88112efde1a4278342f0460e671d79fe172aae3d354a90efff512e80d2869299,0x31b2a0,0x45dfc,
0x1300205e4c3f8800bec96fe1e40406b37b9684ba061e42e0e671d79710b95571eb6a0e1e107b244ec2efffa865a03e50f82d9,0x4c0023852337b8f8129a987a438100af2f80520e671d7ae62140e3778b322e555c7bffe0e1e10796133b0bbc54a859281666d855459935b,0x4c001095b0c3c9690bec76fe12805ca3b8f63023845b378ed00225dfbc4090398675ea58a761752d2a81f340811bfffa8812399,0x130024229b37bfb906fb6fe0121243187b1d0382441e39a45e5def86e0398e75e8104057dc7a62cca9efffa880a03550d62d9,
0x980024201337b91620ea1a7c06d8380241ee7c86f49cff0dd640645c7804a17193bbdfffc876ef3c75137680cea8675397
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified71 : check rules ![409500, 186300, 47700, 252000, 400000, 147600, 0, 220500] tree71 = true := by decide +kernel

private lemma part71 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 47700, 252000, 400000, 147600, 0, 220500] v) : False :=
  sound rules v hm tree71 _ hb verified71

set_option maxRecDepth 10000 in
private def tree72 : Tree := (decode 40 [
0x311e20,0x1be0be,0x17ec3a,0x1b65d6,
0x1300205a4c3f9a1039c675effe05acb079168519ac9e57a124114f95e8390441e8bc05c9abfbdb52f5ee2ea823a0af52bd2d9,0x2600205a643f8adc0ba657f6bf039be75e26202db183c3bc2e5cdc7b1881c6e20f7ffd2f5ef1ed41468126a24b317,0xba34,0x1300082f42afedf0816650fe71105772a7e610849c699efff8d12841ee8402f06c1e5c7d630ee2f282f652e3c4012357,
0x1b65d6,0x1300215e229fb7d02edec1ed7405a4c3fbff82f56afe3701e3b14fac18499087ec263252917a6e5630e8cda1af56ba10012d9,0x1300205a643fbff857b0a7edb81e3114fac382f7cafe2ee1262a1fb1a82f06c1ed803248917a7e5630e8b9a1b056c010012d9,0x17ec3a,
0x1300081798afed47839b675e39c01724c1e1ce816a30fe2a08b97d71ebbd038b441efffd2f5ef47aa0a7a04754476357,0xba34,0x78da65ee04059c43f986839b675effe0be42bfb4e857c2a7e5100bd53079425630ee3fa0a6528410052d5,0x1c5ba6,
0x1300205a7c3fbff85006d5ed8c0bcb307b6082fa4afe2741e2794fac70498287eca0323f117a8f5630e8a5a1b256c62d7,0x1300105f955fc3ea140ab57b6543c3b29f5970c8d645ea8505ea983da9805a8c3fbffc24be43f651d630e89050d995b2a2001319,0x1be0be,0x17ec3a,
0x1b65d6,0x260020e3b107bffc0b6269f111839b075e1a502e515fdac405aa43f8a885cafb8f668d2f5ef0e5416a8120a23e317,0x4c008b96371ec380591487872038c441effe0e6a9d78b30174eafef6e05abc3f83752f5ef36a82ea04551152d7,0xba34,
0x1b65d6,0x2600215cab2f93803c8d32f5eb039b075ec570936133c1420bc9abfbffc0b3987f2b5d672ed15d049d48f02009317,0x130010935533dffe059e43f98e8687a20f4f4078f453e46e0af154fcab00bd3abfb7f4178960f2945672ee4bd05554a50200b319,0x314340,
0x1b65d6,0x130008169f0fefff878e053eb3a0c94645e9f802ef2d3ef3e02f5cafe1b98497a87ec4b05794a7edf85652e8d0286c956c684003359,0x130010f170a7d67e0bc3307b65417c157f1750c92045ea36092e90fd91805a8c3fbffc2bde53f6dc5652e8bc50d995b2a2001319,0x1b65d6,
0x980020bbe34f94620af414fc950878d853e3c8c24b843f211805aa43f95570734cebdfff82f62afe392ab3974d81a0930dc9f949178800c39b,0x260008399e75ed7742be453f2ca80be22bfbfff1a1d883d8370496a87e52603c5929f25060bc4b07963d02d5e1fcd01d672ef729417194b1e8803639b,0x17ec3a,0x1300081798afed8e8b96f71eb810389c41efff816b70fe273839a275e41a81726c1e1b8d2f5ef602a0bda04354436357,
0xba34,0x1c5ba6,0x130008167f0fe509049a299e04485778cbe460878cc65ec5602f74afefff839a275edbcd672ed89e822c5217c4014357,0x1300082f9cafee02016850fe554878a653e39802f60c1e3b6078a665ea420399c75efff8514ac9e4725672ee5a28250523904017359,
0x314340,0x1c5ba6,0x980085132c9eda10f120a7d7580bcf34fb1dc0b5487f7ff8496e87eab405f555fc7fe0e689d78a8c647d22f523d652e8eb50da95b42200231b,0x1300082f60d3e39e05038b1e2890786a53e2b4053c8c9e1b4016ad0fe4f70499099efff878a065eb3502800a9ed9fd652ee6f68234521ec401535b,
0x1c5ba6,0x4c0008788a53e33540bec2bfbfff878c065ecb3a05acc3f9782851fac9e5098125921f8db282f42d3e40ce0e661d7ba90d672ef3c1a0a7c5284c100693db,0x2600082f66d3e10742a4764f211e3427907a7e5050bd9bdfff816b70fe4d1824c34cf3ef00e641d7a0810f0c8a7c7ae5672ee6ad4114948478802f39b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified72 : check rules ![404748, 205650, 11925, 236250, 400000, 186300, 0, 220500] tree72 = true := by decide +kernel

private lemma part72 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 11925, 236250, 400000, 186300, 0, 220500] v) : False :=
  sound rules v hm tree72 _ hb verified72

set_option maxRecDepth 10000 in
private def tree73 : Tree := (decode 40 [
0x1be0be,0x17ec3a,0x22f24,0x1b65d6,
0x4c0081760afeffe1413ac796a839c675ecc81256a1f955016c90fe68605acb0796a8390441eb9c122314f92fd2f5ef41a829a0b552d52db,0x980081786afefff0a0e963cada0e6f9d7b5a00b6c60f2b68495487e533071b883d81e121914f922c0b6687f31ed2f5ef865415a82b6a56d31b,0x1754ea,0x9800838d841ec2d02e021fc9fc0e719d7b67c0b5860f1f5040ff5fe46802f255fdffe142aac78fa8240f29f23cd1e8efa2d41b2823ca47931b,
0x1b65d6,0x98008505cb1ee51192e08bd77005e6abf91b0242729f6260492487edd602d6583dca20e4110783080b7f87f7ffd402e975540368728ae5131b,0x98008492087ee190904ca7d89a14202c7b9540b8087f7ff817c0afe3e502db183dcaa3252917afd41c6e20f0845402e980d4036872aae5531b,0x22f24,
0x1b65d6,0x130020bb7b07b78857c4a7edf81e2c14faea02f90afe38c1256a1fb36816c90feffe3252917aa8d630e8e1a1bd56f110012d9,0x98008501ab1eccd0f114a7d76e0bc5b4fbca4289564f08f02fb8afe19a092a90fd9e23248917aba00b6687f7ffd630e8cad0df15bd6200131b,0x1b65d6,
0x260020bb7b07b9443c3b29f62a8502eb1ee5105f9ea3c6a6124921fb65c64a522f5cd816ff0fefffac61d1eaa1cb341515ca2200131b,0x26002124821fb768149066f17905054b1ee5502e021fdffe1e1394fb15c178360f6f48c92245ebdbac61d1b8a1cbb42695caa200131b,0x17ec3a,0x22f24,
0x1c5ba6,0x98008b97771ec7c0a13163c0240e6d9d791f40bd657f7480483a53e26702da21fc5840e2d107bc0c0b7f60f0fc52f5efffd416e8134a26731b,0x9024a7c480403b37b981cd83af2b81724c1e1b172fae3d740e23107bb00b6b87f14d2f5effd41a812a24217,0x1754ea,
0xe21907b7701068cdef1c13651878c4039b675e5be05beb0783f0b97d71eb8205c243f89bd1e8efffa839a04651182d7,0x1c5ba6,0x98008c92445ec3e09f60c3d9141429ac7b9740b8287f7ff8491a87ee5d0716883c22e042d3378ec40b7f60f7045402e98a54036872eae5d31b,0x9800841075fec390a19963d53e0e6c1d78dbc26fc30f7ff81724c1e8b0192008bd6f6047fb379e540b8487f6ca5402eafe5406a861cac3931b,
0x22f24,0x1c5ba6,0x98008494e87ecf605e5983daa60a273378adc282058f66b052e2c9e11d0f0c4a7d79205b443fbffc647e22f59ad630e8b4d0df95be6200131b,0x13001054a99bc3840bd7b4fb65c282f6af6ff8c8d645eb850f074a7d7bc125221fb3fc0b6b87f7ffd630e89e50e055bfe2001319,
0x1c5ba6,0x260020a9a3378a34179660f6ca0782653ec5f0a0f563dcba05c143fbffc647e22f6118491a87ee21ac61d187a1cc343815cba200131b,0x4c00841075feda20aed33790607fba61ee8e3235917b9905568c9e11a0bd5307a7a050a0b1eb8205c243fbffd630e8daa1cd573210012db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified73 : check rules ![402372, 205650, 23850, 236250, 400000, 186300, 11925, 220500] tree73 = true := by decide +kernel

private lemma part73 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 23850, 236250, 400000, 186300, 11925, 220500] v) : False :=
  sound rules v hm tree73 _ hb verified73

set_option maxRecDepth 10000 in
private def tree74 : Tree := (decode 40 [
0x1be0be,0x17ec3a,0x22f24,0x1754ea,
0xb96371ec405088b1e028484453e0e8175cafee7039b075e40016e30fe2a816cad3e24048b465effd1e8efb6a0fa04d44b259,0x1b65d6,0x13000838ec41ec5285038b1e5870487453e4ad016df0fe64a039b075edaa0494487e54201762afefff816ccd3e65ad402efa32a099a0b114b0e35b,0x98008484a53e46b02f0d5fdffe1417ac794ec1c6220f651039aa75ee2b02dc61fcbe005bbb4f979424a043f288d402efd35413e829ea53b31b,
0x1754ea,0x98008b96371ecf402e2e1fc51005b434f88ac1cd83af1f08480453e24c02f255fdd1e0e30107bca4285f58f000d1e8efffd41f28126a24c31b,0x314340,0x1b65d6,
0x9800838ec41ec340906ca7c8e81419ac794841cd83af6b28179aafefff02d6983ca421243a1f940c0b8487f2d9d402ef8cd411e8290a52131b,0x9800816dac1e4e70a11563c9ce05f02bfbffc1c6220f64f0170d0fe56f07354ebdc0e120394f9104248543f26fd402efcd541268274a4e731b,0x1b65d6,0x5070b1e52e05b4b4f97b8482a53e48405e6abfbff839a675ee1e0e38107b380490487e51405c4c3f96e5402efeda828a0a652972d9,
0x98008490087e4cd0733cebdce00e2e107b4080be057f7e1817170fe54c09004a7c8621425ac793380b7a69f2b35402efffd41428266a4ce31b,0x22f24,0x314340,0x1b65d6,
0x130020bbe34fbe9878a453ebdc3251917ab882f96afe1d4125121fb3f816d30feffe1400297b7dd652e8e3a1bf56fb10012d9,0x98008787c53ebea192408bd65a146c3278488281358f66e82fbeafe1a0092810fda060bc734fbc740b6b87f7ffd652e8ce50e055bfe200131b,0x188342,0x1b65d6,
0x13001092750fda3405b7b07b7f8244a29f600816df0fefff02f1d5fc73a3251117ac7828056af708561ce8e6d40128708ae10319,0x9800205c1307b86102f695fc57f816e30fefffc648f22f5aec124d21fb5bc0a06563dc308486e53ec06eb0e74680a801f43861a0b4ab86139b,0x130008493a87ed2102fc4afe2ee05002d5ee180c91c45eb150789e53ec08816e30fefff82f12c1ee14d77fe8c9a870d570c04001359,0x314340,
0x1b65d6,0x503ab1ee50c94645ebd0786853ec782808cde188490e87eda82efed3eff817090fefe5652e8fa87368355ca257,0x2600214182c7b9b8178660f6f80784253ec91192408bd84c0a543378ba80b8687f7ff8490a87ee04aca5d1c0a1ceb42c55cdc200131b,0x188342,
0x1b65d6,0x2600205b7b07b9e80be457f19d85044b1ee7a192888bd832124121fb7a0242d29f655817130fefffac39d1f6a80250e79a0fcae7a31b,0x4c002124021fb8c605c1307b89c04403378b3605c5c3fbffe141aac7ba0a3247917b182120c94fb2c75873a38aa80228741686295d0535b,0x130004648e22f60200a60b37887502e2e1fdfff8786253ed0f0281b88f7750124121fb91905e4da7dfb5577fe8da743bad5dd408002399,
0x17ec3a,0x22f24,0x1c5ba6,0x9800816e70fe28502e0183c3a8120894f88e41c4e20f77d850acb1e00a02f595fdd500e689d793785cb4b8f612d2f5efffd419a811ca23931b,
0x130020e1d107baa8b96f71eb4c0403b37ba28399c75e5e813da18788b81726c1e19605bac3f895d2f5efffa833a04251092d9,0x1754ea,0x13001172dee3d62813229878df4083466f790039a275e638070dc83da7847c4b4f83d8778e87f11d51e8efffd41f28104a207319,0x1c5ba6,
0x9800081700c1e1cef081e6bfc76400e27107acd80285d58f19fc817190fe411e09d50c3c8acc0e689d7b5fd4085a66f7fffd402ef56454126a81d90a3b2041b,0x260008387441eb1607c6d58f0d502e5bdc7bfff081eebfc3cb84cf061e7a24647e22f2174047fb37bf9f1de3a1fca9ad402ef363504868269a934d39b,0x22f24,0x314340,
0x1c5ba6,0x13000828decde19d8493a87ed0a05368c9e1208785653ec000504cb1eceb816dd0fefff82f40d3ee6a0c8fa45eb7bd652e8b7e870857060400235b,0x980082a96cde2f505eb583d8b83235117af283c1729f60885072b1ecf40aa4193c240124d21fb4400b7087f7ffd652e8a050e195c28200131b,0x188342,
0x1c5ba6,0x4c00205b9c3fbffe323e117ae7c041cb37838a124c21fb6d21415ac7b88205ce34fbcf0121194fb02d5873a2e2a801e8710684dd5c4135b,0x4c002124aa1fb7dc05d734fbb84120814fb050048ab37820c141f2c7b8a23234917af8a05bac3fbfff5873a27fa801a8714687055c5135b,0x1300020bd8307b5790493087edad23233917ae6405050b1ee28e1e1414fb05282adacde22b005bac3fbfffd77fe898ea1c546848857147100023db,
0x314340,0x1c5ba6,0x260021241a1fb920154d66f0700170f0fefff0f034a7d9261421ac7b9c8647d22f63482f44d3ef38aca5d18da1cf343e15ce4200131b,0x980082f66d3ebcb057cd9bc6201fcd987b8b83fe233f0b3040f75fee7a191a88bdcf4142b2c7b2c80b8987f7ffd652e95050e855cf4200231b,
0x188342,0x1c5ba6,0x4c002123f21fb9da14242c7ba1a323e117b29005c643fbffe05cf34fbdd00492b3782f4120294fb2d15873a323a801e87436885d5d0d35b,0x1300091f5ed3ec3f040ed5fee8f04e8861e6e40f8b0b1ecd704fb667e8ea01394cde2d20c8d245ee8f0ef1d0fefffd61ce9546a00ca1d1d5d1e35b,
0x4c002123f21fb9ba0bd8307b5ec3e21ac7ba3c3233917b2741e0514fb2f648fa33788a03bc743fbfff5dffa299a1d21a1f357478400135b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified74 : check rules ![404748, 205650, 23850, 236250, 402372, 186300, 11925, 220500] tree74 = true := by decide +kernel

private lemma part74 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 23850, 236250, 402372, 186300, 11925, 220500] v) : False :=
  sound rules v hm tree74 _ hb verified74

set_option maxRecDepth 10000 in
private def tree75 : Tree := (decode 40 [
0x174ac,0x311e20,0x1dccee,0x17ec3a,
0x130020935133c0162e625c7a984775587f138839a875e6031c28d9bd4aa1219197bffc700a56f274d2f5ef995415e810aa215319,0xba34,0x29aacdefff85006c3e0938788a65ece8049a887e3588503ed5e384039a875ebc30167d0fe4eed630ee022821e520c04012357,0x1d51be,
0x130010a09dabdb420a8ab3785440b5487f7ff8497687eca80f09ca7d686322c117ab4c17c069f6a1d630e87a50da55b422001319,0x98008c88845e7081f0d1abcd3c2e625c7abc8775587f5230497087e61b0f0c0cbd36c1e0a14f9cb091f466f7ffd630ecdcd08e15186200731b,0x4c00916997be2844a0e347b449019171e8c80e669d7a008783c65effe48fa3378b45417efc2a054511010102d7,0x17ec3a,
0x4c008384c41effe40605c7a878e080cdef62379d67f8370399475e69a3bafc3f85bd2f5efb1a831a03e50f92d7,0x1dccee,0xba34,0x1d51be,
0x1300102d161fc7e6059648782b43c3f32f5160787e53e2aa07328ebde260bf0abfbffc2b3964f1edd672ee045040947b6200b319,0x130010f0accbdffe1263a6782385cbcb8f4f182b3acde3a70731cebcc140a06347af300b4887f1315672efa7d02394400200e319,0x1d51be,0x1174c,
0x1e1e9978261e1094facc322b917ab40a5433784a14132c7b641258a1fb4c05a8c3fbfe0be2b4fb7759cba30a1b55b2257,0x98008782653eb841915c8bd6980abc3378994283558f6e50494887ed9102d7a1fdffe0be2307b3903c3c32f06a5672e8e1d0dd15b94200231b,0x98008c88845e6c8172f2e3d59e125721f98fc682b20f4c88781c53e74b1bd7ef7d36c3e1e2c7996491f466f7ffd672ed03d088550c2200931b,0x4c008c86045e04c4a0c2b7a13116997be3e040605c7bff8783053e2d04c181a78a50783065edc648fa3379575672eebba06f51a310062db,
0x1dccee,0x311e20,0x17ec3a,0x4c0008e048d1ebe7638a633792188485e65eecf440625c7a62084e6061e1e2e0e6a1d79d0a0494487e06163bc243f8a3552f5effffa82dca0498512603db,
0x22f24,0x130008f880d5ee0813f96c1ebc08494487ed038eedb0fefff8c8b045ebcd8781453ebec123e8cde2c2d630e88528705570404002359,0x4c0087e0261e4881fea99fac78f8a8b1ec76322c117b9913f78c1eaba404357fb99123e8cde37a3bc243fbffd630e928a1cd573210012db,0x17ec3a,
0x130008e03ed1eb570384c41ed388e234cde5029017771e94a8498099e1c604cd261e3478399475e62b117130fe24f52f5efffea0cda042d442e35b,0x1d51be,0x22f24,0x104957fb5258c8ae45ee1e651e334faa228eeed0fefffe3e22357b0f18780853ee2d048fa33789d3d672e89d4a1c6357168100093d7,
0x4c008c8ae45ee7a1fe819fb0c148acb1ecae1f5f9878eb13f78c1eaf0403e57fb9e923e8cde37c45c4c3fbffd672e92da1d0573d10012db,0x26008c88845eb9480bbb8f2b6404a57fa802a0f9abd2293f96c1e4d48b6a87f69e1f6a187bff247d19bd215672ea9b42e9572880129b,0x1bfffd4001a0009000080030b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified75 : check rules ![404748, 205650, 23850, 252000, 400000, 186300, 0, 236250] tree75 = true := by decide +kernel

private lemma part75 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 23850, 252000, 400000, 186300, 0, 236250] v) : False :=
  sound rules v hm tree75 _ hb verified75

set_option maxRecDepth 10000 in
private def tree76 : Tree := (decode 40 [
0x31b2a0,0x1be0be,0x17ec3a,0x1b65d6,
0x260020594c8787145ca8b8f653038d441efff02e555fdf300e671d788540b5f87f06752f5ef26d41968110a220317,0x4c008166d33e2100e2b107bff8399475e34a2e555c7aff8174eafefa205b0c3f819d2f5ef4fa834a04151052d7,0xba34,0x318d80,
0x1b65d6,0x2ef8d3e670167f0fe6e82f2eafef08576ea7e608499c99ef10499c87e258790e65effd694eeea83052e0402257,0x130008499499ed9885796a7e44802f54afefff8165933e51e878e665e1f88d0e641ea4a5694ed6ce822a521404016357,0x1b65d6,
0x130004177c60f199a05a243f8f4f05e695fc0c00577aa7e358024c84cf7fff40ccdb99928ccd393,0x9800105e49a7c6e5824c54cf7fff0af454fc673c0b4787f1e0ea064e6e6c8519373d1,0x318d80,0x1b65d6,
0x2bd653f1c802f68afe2b302d661fc82a1264267bffc3c6929f16e02efed3e3e9ad29d28fa071b68f547002003317,0x188342,0x98008502cc9e53109138a7c8b80e36107afd01cca3af6c08177aafefff092c10fc97a05c1b0794500b5c87f305561cef575409a8298a53131b,0x9800878ac53ea71261d8d3d5a415e929fb844178d60f6e102f8eafe14b092c10fd72a05ae43fbffe86e0adc2315,
0x1b65d6,0x13000215ee29f912302f6eafe35d61e3314f8e410495a87e3de80bc134f92da816bf0fe4e7a0e641d7bfffd6b4e9999a08936e666521dd1001c3db,0x1174c,0x4c0021e2914f8dbc0e629d7bffe05aa43f93260bde2bf8d3015f0a9f906e125521f8f300bc9b4f91d55ad3a64ea0845b9b1520a0400735b,
0x4c0021e2214f8a861403ac78cd00bc83078cd0125ea67bffe0be52bf8b2e05b0c3f8ed15ad3a4e8a067db517519a04005359,0x17ec3a,0x130008388441efff81728c1e1a00398e75e4988179aafedd3816cb0fe2448b95f71eb42d2f5ef78aa0d3a03f143f1357,0xba34,
0x318d80,0x1c5ba6,0x1300082f7aafefff878c053e06d816890fe4cb878c065ec1305784cbe42a8398e75ee1c5694eda6e8217520104016357,0x1300105ecd83c54e05a3c3f93ec17d157f7718789853e42e1a13083d3840e619d7bffc296d64f2175694ee7050461485c200d319,
0x1c5ba6,0x130004685c20f64f405a543f92880930533c1558578eb9e3e6c2be7a4f01080e609d7b62005f015fdfffd6b4edbab4106147cd88032399,0x130008789253e30a016990fe4eb05468c9e4268789265eb408497c99e80a8397c75e85002fa8afefff82f6cc1e1cfd6b4ee9fa823052134401d35b,0x318d80,
0x1c5ba6,0x188342,0x172cc1e4f8487653e2f848ac65eda8398e75ee18495a87e4b017a0afeff816bd0fe5c05028b1e4fd61cefa6a05a0a149f259,0x130021e2114fae2057caa7edd40bedabf8480495a87ed060bd234fbb28c8ce45eac605af43fbffd7a0e88ea1b956e52d7,
0x188342,0x1300101752c1e41f8388a41eb728504eb1e41f8bfc94bee108484e53e362816c10fe4c58495487e0f38497c99efffd61ceef46a048a0841483f35b,0x4c008522ac9edd20bd9b07a560c8a645eaba05b043fbff8785e53ec320a303379b08495487e84e125f267975d7a0e8e5a1ba56e92d9,0x1c5ba6,
0x188342,0x130008494e87e21f81736d3e28e0486a53e3018398275eebf816c70fe4f6017a0afefff85388c9e44d048a065ebc4561ceed5ea050a089d489a35b,0x130008494e87ec7a0505ec9eddf02f46c1ed380c8cc45eae38787e53ebc98398275e0cf016c70fefff82fbcafe2dc57c1e8a2286f056ef8400135b,0x188342,
0x130008487a65efe98484253e1180175ad3e1d50b95771eb7c85054d5e0198bfc94bee6d816cb0fe2600397c75e590d61cefffea05ea0421442135b,0x13000852f2c9e0c40c8a645eb398502cb1ed2302924cde1df0785853ebbe016cb0fefff8494a87ed1902f6cc1ed5757c1e877686f456f38400135b,0x1be0be,0x31d7c0,
0x17ec3a,0x2600205bb34f87a05ca3b8f63001750afedae0717883dffe0e619d78a880b6687f128d2f5ef3f541ae8102a204317,0xba34,0x1b65d6,
0x178060f1900b4987f1d82bc353f19c1cc33af7fc179d57f02e8196e6d464251,0x26000816990fe3ac42bd853f01300bd82bf8d220aee573c6330498087e02541cc03af7fff40c69ba1728c66395,0x1b65d6,0x2be253f1e0178569f2140b6487f22824a843f1e01cc33af7fe81e6ffd478251,
0x1174c,0x4c0021e2794f8d5805acc3f926615f3a9f8fc80e601d7bffe0bdfabf8e361252a1f8eb60bc9b078fc55b5ba625a0801b9da51f88400735b,0x9800214063578c9b05f355fc58f0497099efffc1cc03af01941e2094f8a7005e4d83c63a016cd0fe39f6b6b749c3a0664dad01464d8800b39b,0x9800102cde43c28cc5c9fb8f4c49072f8ebcff5c0b6b87f0445a03086ffff50c213d1,
0x17ec3a,0x130008b95171eaee8386c41efff8179aafef8e0397875e52c8168b33e1d3816e10fe05a52f5ef916a0eaa03ad43ac357,0x31d7c0,0xba34,
0x1c5ba6,0x24bc43f1a00b4f87f09017c357f1e00b3590f1a0286664f1d01cbc3af7fe81d6fcd474253,0x188342,0x4c008b95171eafa0e1c907bff8178eafee1c05d5307862016a30fe22c0e5c9d7942d61cef8aa819a03b50ec2d7,
0x2faeafe31b82bc95cf187015f3a9f806102d461fc7320497299e08301cb93af7fff40c39bae9a8c38393,0x1c5ba6,0x1174c,0x4c00085022b1e314a125ba67bfff82f4cc1e314a0be92bf8a668787853e28b805ae43f8e5456d6e9323a06406d5db518a5100163d9,
0x98002124aa1f8e230a07d63c75a02f4cc1e3ad017e157f19440e5e1d7bfff02da21fc86e8785a53e3266b6b74c08a0776dd1b1475a0800e39b,0x188342,0x130008483653e1f58b95171eb590387241eef18bfc94bee9181754c1e1a38397275e5b385064b1e00d816d70fe23dd61cefffea069a03ed43eb35b,0x4c00020a623378c2541e1494f8a2ec140d3578c4180bde34f89ff2125a267bfffe0e5c9d781b9005b5c3f8e01d5f8ba4e1fa062a1b637f5188304002545b,
0x168b33e183072dcebd08e2e525c7a4f00b7087f02450185bffea18430f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified76 : check rules ![409500, 205650, 11925, 236250, 404748, 186300, 0, 220500] tree76 = true := by decide +kernel

private lemma part76 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 11925, 236250, 404748, 186300, 0, 220500] v) : False :=
  sound rules v hm tree76 _ hb verified76

set_option maxRecDepth 10000 in
private def tree77 : Tree := (decode 40 [
0x17ec3a,0x22f24,0x1754ea,0x4c008482a53e22a2e5b537810038a841ef2405bdc3f89b816b6c1e1ce05d72bfbd50399c75e41e2e555c7b1ed1e8efffa844a04551152db,
0x1b65d6,0x9800838d441ebce0a09d63c98c124c21f85e80b7987f2af0498699efff090b4a7c7e005d8abfbea00b5c60f2635402ef28541468262a4c631b,0x1300081788afefff838ac41ec62841075fe3e1816dec1e378816f70fe47785072b1e3788399475edf00483253e3fb5402ef99aa0ada07f547f635b,0x1754ea,
0x980084ef061e11109130cbdffe05b4b4f884c0b9587f12e0399c75e49a172aae3d85e1434ac780600bca57f74751e8efecd421a8114a22a31b,0x318d80,0x1b65d6,0x98002141eac78f4402f355fc64c0399c75efffc0b6a69f22f0123ea1f8f110903ca7c6b10171d0fe431ea0174d2fa808f40f45b9dfa8f4439b,
0x13000838ac41ec8c048f487e48184f5661e436817c0afefff816dcc1e481817210fe4f08399475ee3e050a0b1e481d402efd76a0a8a0905490335b,0x1b65d6,0x4c002120494f8cea123ba1f8e8605ca43f8ffc05e6abf8e401421ac78ea40e641d7bffe05ae3078ea5500ba666a809281d56e859475235b,0x4c002103557f8c9c05bdb4f8ca605f02bf8d9c05cac3f8dc00e629d7bffe13b41878e74142aac78b47500ba73aa80a681936e4fd464e35b,
0x22f24,0x318d80,0x1b65d6,0x1d1c4,
0x1300105f0d5fc6e815f2a9fb7e464a122f5858789853ebf405de583dbde124c21fb4180b6787f7ffd694e8e3d0df55bde2002319,0x26002124521fb590280b58f71202fa2afe359192848bd7161e1e94fb12c177960f712016e90fefffad29d1dca1c5b40a15c48200231b,0x1d1c4,0x26002124aa1fb52c648e22f5a80787053ebfc05f595fc2d205b4c3fbffc281058f6fb82f26d3ef43ad29d19ba1bfb40e55bee200231b,
0x4c002124421fb6ae0bca34fbde60bf2d2f85063247117af3e1e1494fb14205bb43fbffe140f2c7b8b35a53a35ba1c69a0da57164400335b,0x1b65d6,0x1d1c4,0x4c0020bbe3078ffa1e2414f8dca1401ac78ffa0be32bf8efc05b643f923e124921f8efc0e641d7bfff5ad3a666a0819b99f51ff4400735b,
0x980021408ac78f8d05df183c7c68787453e36580b7987f22fc1242a1f8ec307320ebdfff82fa8afe3a06b5a74ccda07e2dcdd947c68800e39b,0x1d1c4,0x98002124821f8eba05e4183c7b78502ab1e3dbc1cc53af7ffe05b743f91940f0d4a7c6a802fb2afe3766b5a74c9ba07d2dcedd47b78800e39b,0x13000205bdc3f90d30784c53e346c0e629d7bfff85048b1e3bf60bcbb4f904f8490487e39f80a002a78c11d6b4e9937a079a6e7dc51dfb1001b3db,
0x318d80,0x1b65d6,0x28c3c,0x260021e1714fb2840b8187f7ff82fc0afe32f192848bd8180bbcb07b964281a58f72c848fa87edc5ad29d1f1a1cc341815cb2200231b,
0x4c0021237a1fb8a03250917b2560bbcb07b98e1e0f94fb3f20a1ab378cd814142c7ba3c05c743fbfff5a53a40da1d2da12a57478400435b,0x28c3c,0x2600214162c7b984247a43f7050783653ecab192388bd8a60a35b3785000b8387f7ff82f2ad3ef89ad29d1c0a1cd342895cc2200231b,0x260020a6d33784f03c0c29f682048da87ee6f0a0ed63dd2e3247117b3700b9087f7ff82f2cd3ef99ad29d1d3a1d3b43715d2e200231b,
0x1b65d6,0x188342,0x121094f8d3c091dd0fc743817c8afe30b40b9487f20ac05beb4f90c207320ebdfff8505ab1e3bdeb0e74ccda804d40ef9b9efa8ef7399,0x260020bbe307b99c247743f70c0289ccde3350f0aca7d9f405ca43fbffc281758f7538c91845ec6baf83d1bda1d5341595d4e200131b,
0x188342,0x28c3c,0x26002123aa1fb92c080366f087817110fefff09034a7d9943246917b27c0b8d69f7f405064b1ee76ac39d1c8a802d0e75a172ae7631b,0x26002123421fbaac284058f7558172b0fefff022019bc21213f3a2fb4a0648d22f6928171cd3eff9ac39d1d7a802d0eada1e8aeab31b,
0x26002123aa1fb96c179969f7cd85054b1eeab02e561fdffe1e0c14fb3f4647922f656829e6cde136af83d189a1d5b42795d56200131b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified77 : check rules ![407124, 205650, 23850, 228375, 404748, 186300, 11925, 220500] tree77 = true := by decide +kernel

private lemma part77 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 23850, 228375, 404748, 186300, 11925, 220500] v) : False :=
  sound rules v hm tree77 _ hb verified77

set_option maxRecDepth 10000 in
private def tree78 : Tree := (decode 40 [
0x17ec3a,0x22f24,0x1c5ba6,0x980081704c1e1b10710883dde805bec3f89245cadb8f5de817acafeebf0731cebca7e2e5cd378038240529f105d2f5efffd41c68106a20b31b,
0xb9794de0261215997bbd81728c1e178137618786b0100ecdeea62e57dc7aab0398675e66c05bfc3f887d2f5efffa839a03d50f32d9,0x1754ea,0x1300212e01879090ef2f0fe206380eb37bb90385441ec5e0e639d79ae0b95f71ea9c47c4b4f84e51e8efffa844a03b50ee2d9,0x1c5ba6,
0x318d80,0x980084d9e61e4c40710883d54014312c78c2c0b9187f1e0840e15fe36d0731cebdb6205c0b078668085a66f7ffd402ef58d413e81b6a36d31b,0x13001172a6e3d6d205cbc3f8864268c30f17a81718d3e03307304ebcb5c0e1e107b77c085a66f7e8d402efffd416e80f6a1ee319,0x1300084be661e8730e1d0cdef5d8ef2f0fe4968f8e2b1e141040e55fe16a8385c41e98c0b95f71efff8c8fa45e3c75402ef206a0a2a0871486f35b,
0x22f24,0x318d80,0x1c5ba6,0x1d1c4,
0x130008784a53ec1605040d5edff8281acde26f8c8f645eba382f40c1ed850492487ed1a816d70fefffd694e8b76870356ffc4003359,0x4c0021418ac7b8d40a5933788b005bc43fbffe323d917b0540bd0307b7481e0b14fb16a1242a1fb7bd5a53a2f9a1c75a164571a8400335b,0x1d1c4,0x4c002124821fb74e0bd9b07b6421e0894fb0280a8ab3786bc141aac7b82005b6c3fbffe3234917af575a53a27ca1c19a17d57040400235b,
0x2600214222c7b900248343f71e82f66c1ed8b0f0072fd8c40ac733786f8646922f62f816f50fefffad29d14da1c8b43e15c80200131b,0x1c5ba6,0x188342,0x1d1c4,
0x4c002120b94f8ca40e609d7bffe05ce34f8fe005efabf8bde1246a1f8e6014142c78eac05b843f90ad5873a62da804a81d56e875475635b,0x26002124021fb8bc0b7d87f7ff8506cb1ee49020e59bc198323d917b178240829f63c0173ad3ef65ac39d185a80250e49a18aae4931b,0xa69b3788ae0bd1b07b75014102c7b92605bec3fbffe1e1114fb1523233117afa61246a1fb7795f07a26ea1c99a0ea5724c4001359,0x188342,
0x1d1c4,0x260021245a1fb83c0bae69f77481108cde07e191a08bd836141dac7b8700b7287f7ff8480853ec27ac39d142a80250e1da1aaae1c31b,0x48fc87ee50284958f7283234117b0d024559bca204e9661eed40baa60f6740e5f1d786502dfe1fdffd61ce9f5500e872ab94299,0x4c0021245a1fb8940bdd34fbb240ad7b3781fa3229917b0b81419ac7b9461e0714fb16805bfc3fbfff5f07a206a1ca9a1765728c400135b,
0x318d80,0x1c5ba6,0x28c3c,0x26002141fac7b9a80b8587f7ff8780e53ecb2191ec8bd9360bd0307b6ec247843f72982a4ecde250ad29d18da1ce343a15cd4200231b,
0x260021235a1fba6c157f66f11b817230fefff0a13563dd361ff0157b42c647b22f68582f40c1edc2ad29d180a1d4344ed5d36200131b,0x28c3c,0x13000848ec87ee6e02f66c1ec8d850a4b1ee6e07fb855e54202bc8cde3e10170d0fefff87eb261e8b78c8d245ecba5694e942a873c57370400535b,0xbd9b079768a3b869f49d0f8b6b1eea30ff34abda321234a1fba8c646922f68c8ef270fefffad29d106a1d5346c15d462001319,
0x1c5ba6,0x188342,0x28c3c,0x5088b1ee7e13cd987b79017150feffe05cf34fbce0c8f645ecce04603378850398275e01a1239a1fb9fd61ce955a804a1d0573f2d9,
0x4c002123321fbad014292c7bad005cbc3fbffe05cfb4fbf3013e9957b4d0323d917b4d00492b3780cd5873a2b1a8022875a68bdd5d6835b,0x26002141eac7bacc159866f05c0172f0fefff05ea9a7deb83233117b3dc3c0429f682048e687eea6af83d153a1d6b43995d66200131b,0x188342,0x28c3c,
0x9800848e287ebcf23ebda7d4da3234117acfc7c5658f5e78ef170feddf172aee3c902135f987bffc097c66f370d61ceaf654046864aac9431b,0x980091f5ed3ee93191a08bda763e2eac7bacc779787f7ff84cb461e47e091910fdd6638cd337895427c02af543d61ce95f54022875aaeb331b,0x130023e242c7b450c8a645eeb23bcbc3fbff840dd5feeb248fa33785687fb255eeb20bdb307b1a57c1e880a1d6689557592d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified78 : check rules ![407124, 205650, 23850, 236250, 404748, 186300, 11925, 228375] tree78 = true := by decide +kernel

private lemma part78 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 23850, 236250, 404748, 186300, 11925, 228375] v) : False :=
  sound rules v hm tree78 _ hb verified78

set_option maxRecDepth 10000 in
private def tree79 : Tree := (decode 40 [
0x1be0be,0x31d7c0,0x17ec3a,0x1754ea,
0x4c008388e41ef16120494f8800b94771ec2405cd43f88a8b9674de01a0e619d792a01794afef0005ae30786b51e8efffa846a04051002db,0x1b65d6,0x9800205e72bf811a09084a7c38705090b1e00f00b9987f0f522e505c7aaa30730cebd17e016d6d3e1b46a01746d2a805340711bfffa870e39b,0x9800205be34f86871728ee3d502017c0afe04780b9a87f0f0e120694f86f007300ebd1d5850b4b1e005ea01746d9a8053406f1bfffa86f039b,
0x22f24,0x1b65d6,0x1d1c4,0x4c0021e2294f8d6814042c78f740bc3b4f911c0be4abf8cc005b8c3f918a1246a1f8e860e619d7bfff5b5ba63da07d9b9d251ee8400735b,
0x98002123fa1f8e4b05f5d5fc62e016fd0fe4334281658f1e0a0bc434f909e0730cebdfff8786e53e34d6b6b74c7ba07a0dcf6547828800f39b,0x1d1c4,0x4c000816e70fe370a125b267bfff82fb8afe296e140dac78c260786453e281e0bc9b078c2656d6e930ea06296d64d5184c100163d9,0x13000205c043f902b85052b1e39f40a0c3378d370398075efffe123ea1f8e0b0784653e32ee0bc9b078e2c56d6e9893a075b6e89c51cfa1001d3db,
0x1b65d6,0x28c3c,0x4c0008504ab1e2fa805c643f8d1f02fcd4be2418125a267bfff8785053e275c0bc4b4f8d2a56d6e92e4a060b6d6f2517d4100163d9,0x2600020bc03078caf4283358f1c5f817330fe3d9d0519d9bc749e123221f8dddc1cc33af7fff8783253e3333adadd31eba07353743e54717e2003a41b,
0x31c530,0x98000214212c78025a0f054a7c37f70b94771ea8114179a69f0bed60a80337817cd07300ebd1d5d817310fe1e6aab62f46d95a038ecdffffd437f708007b49b,0x980021e0994f86ca02e6a1fc3ae8b9634de02ec150c66f03ca0e5e9d7a33b17286e3d4ad82f26c1e14d6b6b746a9a0374dfffd43650800839b,0x9800040ba087f002385c9fb8f4c49c1cbe3af3fd746f52cff0e1ea80c216ffffd43085451,
0x31d7c0,0x17ec3a,0x4c00022e545c7a9b52385b337829e413b798787f8a3bce43f879540e5e1d7a545447ce34f85cb34bd7a3fc5a8076280e036ffffd4380e459,0x22f24,
0x1c5ba6,0x31c530,0x26000205c043f87db817aa69f0bea05072b1e00df0f07ca7c38520e5e1d7a449414e366f02e18b94b71ea560ad8bd1b49a0394b7fffd438522001f41b,0xbd330785545ca3b8f511817050fe1e5053d19bc0d01e0e94f86d01cba3af4710b95f4de048adadd1a7a037b7ffd43682002319,
0x31c530,0x2600020ae0337825685ca8b8f50e282f70c1e12b902e061fc3d441e0594f86dec1cb93af49738b9694de01aead8bd1b2da037eb7fffd436f62001e41b,0x980022e5953780611729ae3d43182ba0cde07cc1cb73af49460bdeb4f84f80f028a7c363017090fe1e1ab6b746b4a0372dfffd43630800839b,0x1c5ba6,
0x4c00020bd3307849d42e5b5378009a05ce43f876320ad8b37828260e5e1d7a445a1e0094f86d382e52dc7a95415b5ba368ea03799bffff50da704003f45b,0x4c000105ee983c239b0b95171ea2868779c87f0ec661feb15786d38072e4ebd272e923e8cde09d46b6b746b40a03796dffffd4369c08007d499,0xef430fe0051bd3b3fc38a0e5b9d7a11c5ca4b8f49e50185bffea18430f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified79 : check rules ![409500, 205650, 23850, 236250, 407124, 186300, 11925, 220500] tree79 = true := by decide +kernel

private lemma part79 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 23850, 236250, 407124, 186300, 11925, 220500] v) : False :=
  sound rules v hm tree79 _ hb verified79

set_option maxRecDepth 10000 in
private def tree80 : Tree := (decode 40 [
0x1dccee,0x174ac,0x17ec3a,0x2600239f32bfbe741c1a20f7ff8de939fe2101ddc61fc01c0e601d79c705cb5b8f4eb52f5efcad41e680e4a1c8317,
0x31b2a0,0xba34,0x1d51be,0x26000205a7c3f819e85cb2b8f56900167533e1eab05f9e97de34a341c907bfffc1cc03af2a40d6b4ef8b45022e543da220105417,
0x130008784a65efff8397a75e6208497a99e0de0eea30fe2410b96b71e98c1581eadec64123e8cde33456b4efb42811650f504021359,0x318d80,0x188342,0x260008494e87e0ad8717166f50e2380b2b79d6a070c483d70b8f87cb1e391c24bb4cf7ffe3bb1c3f913609050a7c61e561ceefa55024681dda8eec39b,
0x130008494e87e5d68783653ec970f84cd5e72b0c88045eaeb966bec9e6b40497699e8c08eec70fefff923e8cdefa0d7a0e903e86f156ef8400135b,0x188342,0x130009016371e3578e27ecdea400496c99ef120e026ade85c8385641edc10eed10fe3de8481c53e2e00f882b1e2a0561cefffea05ea06c146c035b,0x980008c88045e530b092d933d1f141e0c14f9abec3c3432f356f8494487e63041dda21fd31ce3e14357a155491f466f7fffd7c1ec00050861d50aaa2003241b,
0x31d7c0,0x188342,0x1300020e5b1d79a7a0e020ade9d242e56dc7a6d78496c87e02261213197bfff8eed90fe218e388733796e9561cefb22a8193a03ad50eb23d9,0x1d51be,
0xba34,0x130008396c75ef530167f33e0a78786653e2768786665eabf016a90fe36d054c8c9e37682864cdefffd7e2ee44a81c751bb4400c359,0x4c00020e5b1d7a1a44321f917815901e0a94f87a1851e734f8687c3bb643f88b602e555c7abf1a3e16ac7802915f8ba31a9a03d6dbffff50f4304001845b,0x13000232161178a2c8d03e41e73be2e56dc7bfff916d50fe32ac48fa337925057e2ea4a0a059b6c7eb51625100113d7,
0x396275e88d172a6e3d1ea37a4e7f871c777187f002d0185bffea18430f,0x17ec3a,0x4c000084b4461e66948426db37b228c9082ed1e38aa64059dc7a4ede0491c87e176a0120c197a74c48398075e6b89a45c4c3f87aa152f5efffffd86efaa83df980b1da50ddf530377d00377d4e1,0x1d51be,
0x31b2a0,0x22f24,0x188342,0x318d80,
0x980084e6e61efff0822abfda543e262c7ad648fbf69f49f8eef70feec61c6759bcc06322b117b2c81cc03af138561cea325402e8696ad2a31b,0x410b5fe701f13d63cc20e5d9d7a4c1c2b20f2c84da861e9a191548bca038be337bfc777f87f3ed61ced3540a838a70219,0x4c008c88045ee50104557fb930f872b1ec525b68b2780107f7461ef0048fa3378a002f94c1eb143bbfc3fbffd7c1e8cea1ca57282d9,0x980087cf861e4120ff20abd7c65c2b2c7b340645622f73d100e75fee7a247d19bc4fa4fe034fb0308b8987f7ffd6b4e92cd0e855cf4200331b,
0x31d7c0,0x396c75e98c44fe5b0783500b95571ea38c1fab9878821123e8cde13a645c4c3f87ae56d6e9042a038d6ffff50de7100133d7,0x4c0020e589d7a65640535c7a8e04fe5b0782ce1f92987886e48fa33785b445c4c3f87815bdba437a0379bfff50d904005359,0x4c008c88645edfa404557fb4e87fa455ed7c541f357b0997f96c1ea2a45b543fbff87ce261e0ca48fa33789dd6c5e878db80d1c056fd31c0100101c02e1,
0x4a08b47a34d202dee3d1f38782465efffc8b4cbdf10fe0e5d1d79fca092e90fc049123e8cde70902518f2f91695377bf6c6c4e050e58609c040528027039d
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified80 : check rules ![409500, 205650, 23850, 252000, 404748, 186300, 0, 236250] tree80 = true := by decide +kernel

private lemma part80 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 23850, 252000, 404748, 186300, 0, 236250] v) : False :=
  sound rules v hm tree80 _ hb verified80

set_option maxRecDepth 10000 in
private def tree81 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified81 : check rules ![409500, 225000, 23850, 252000, 400000, 205650, 0, 220500] tree81 = true := by decide +kernel

private lemma part81 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 23850, 252000, 400000, 205650, 0, 220500] v) : False :=
  sound rules v hm tree81 _ hb verified81

set_option maxRecDepth 10000 in
private def tree82 : Tree := (decode 40 [
0x1be0be,0x17ec3a,0x3a384,0x1754ea,
0x26000840d55fe47c80be557f7ffe13b118794b9071b083d7df017350fe4dd8287158f20160e719d7b85702d6183c805d1e8efe9f50706823e291f239b,0x1b65d6,0x26002120494fb168080866f09d048ee87ede50a12963dc04325c117b0f80b9987f79a816d6d3efffa805d241a80550e01a212ae0231b,0x980084f0e61ee6c091d50fdd80142e2c7bb000b9a87f7ff839be75e00e02db183dc363252917b40c088c66f24c5402e9c7d403e8760aec031b,
0x30f900,0x1754ea,0x260008bef16fecec4288858f58b21015f2fae580738cebc8ce8c99645ea1680baf87f621a135a987bfff022519bcc20d1e8ebfad5035e85cb2ae5839b,0x1300008bf156feffff81238cde1967850e8b1ed9590c97045ed95904057cbee31d04fae97e4f260175f0fef06584eae61ea4c1d402ea09a6a020aa1c63d5c63a45b,
0x1b65d6,0x1754ea,0x4c00850f4b1e9a0102757fa9c8104ccde6623265117a4c817690feb040e6f1d796804d1a61effe2fb5dbfb10d1e8ec54a81fa14e55392db,0xc96e45ed4a022b99bc5e4122ba1fba3c286658f747817690fef5b02db9a7dffe13e7a179bb0272f30f403d402e9f5d40468748ae8f319,
0x1754ea,0x4c008c96e45e67e2fbc5bf9f20409f5fe8541304987bff8176b0fe8c80e6d1d7a1b01128cdea6014462c79eb51e8ed58a826a10b542a2db,0xbf156feff81238cde0e84d5661e51850f2b1ed604f7c85e920176b0fee18c94845ec3848aa87ed65402e9d2a02a1ad5ac259,0x3a384,
0x1b65d6,0x260040bb7b07b838247743f72d85068b1eebb02e661fdffe1e0e94fb41814b766f1d98c94a45eca6ac61d216a1d8343115d76200231b,0x26002123aa1fba883c0929f684817350fefff0a11d63dd800bc1b07b6ec649122f67582a76cde33bac61d1e0a1d8b44315d80200131b,0x1b65d6,
0x130020bb7b07b7802a7ecde404122e21fbca850a2b1ef2a1ff3a5fb73017690feffe3252917b715630e924a1e6689b579510012db,0xbc934fbff82b5acde09805dac3fbeb048b487eee03248917b62050c8b1eee01fef22fb6b5630e8eaa1dd68d0577010012d9,0x17ec3a,0x3a384,
0x1754ea,0x98008f914b1e33f0710c83cf60325311780381cdb3af61d0ef390fe3b51c32d9bdffe101bf2f8dc0261730f30951e8ee995417a81b8a37031b,0x1c5ba6,0x98008c92445ebce024419bce342e5ddc78dbc0b9c87f72c84dc461efff0a1bd63d93a1239a1fb2740b7f60f59a5402eaf55406a86a0ad4131b,
0xef390fe9f0098f8c3dffe3e3bac79bb08f9c69f27c8c90045e92f081babfcf8e2e5f5c79d94716d66f4bf5402ebfed408e8498a92f319,0x1754ea,0x980084b5a61efff192988bc9240e6d9d7a9e470fd66f7848ef6b0fe73b20e0ebbc57e402b57f9b747c9858f32351e8ee185415a836ea6dd31b,0x130008f90ab1ee8e8c92445ee8e84c9e61e4bc0e308cde3790ef6b0fefff84057cbef3604f6685ec6a90730d3ee5bd402ea07ea023a1e6d5e6c35b,
0x3a384,0x9800087fba55e08f50fe2cc3ddaa63e312c7b80d4779c87f7fff82f54c1eb885191f88bdc06a101bf2fbb50891f466f27b15630e991cd0edd95da842002541b,0x13f3cc1ed987faa8beed0f8e0b1ee88ef6b0feff84057cbef30c8fc45ee8923e8cde1e5630e8ca87a68f55e6257
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified82 : check rules ![402372, 205650, 35775, 236250, 400000, 186300, 23850, 220500] tree82 = true := by decide +kernel

private lemma part82 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 35775, 236250, 400000, 186300, 23850, 220500] v) : False :=
  sound rules v hm tree82 _ hb verified82

set_option maxRecDepth 10000 in
private def tree83 : Tree := (decode 40 [
0x1be0be,0x17ec3a,0x3a384,0x314340,
0x1754ea,0x9800817caafefff0a1d963c792137f18795e42061aff218817410fe48407360ebdc9c0e30107adf00b5960f1e4d1e8efed541da8218a43131b,0x1b65d6,0x2600204043378f24246c43f76804f9261eda3192d88bda6c05cf43fbffc284f58f768016b4c1eec8a805d2d4a806d0ed1a17eaed031b,
0x9800816f8d3ef5c091a90fdcc605d043fbe0064a322f632850c4b1ee6309c90c3dffe0e6a9d788c4088c66f2735402eacfd406a8732ae6331b,0x1754ea,0x98008beef6fe4b50a1e963c768102ed7f905426cc30f2da017caafef1e02e961fc8c00e699d7ba1c1c5a20f5a851e8efffd41f2820aa41531b,0x1b65d6,
0x4c0021233a1fbba413cb987ba36040433791ec325a917b580142a2c7bba405adb07bb8005d243fbfff500ba733a80928775680995dd235b,0x260008399e75e3388246543f6b5a05d2c3fb9871928c8bd6cb050ceb1ed6b426f230f7ffe05beb4fb867022319bcbcf5402eb3af5020a86b5ab5ad39b,0x314340,0x1b65d6,
0x1754ea,0x980084cca61e6b3020999bdeea1228a1f91e05f6ab7f28a817730fe4b00a1fd63c8f00e6c1d7b9c41c6020f524d1e8efffd41de823ca47831b,0x115ccde0c0bef96feff848a287ecd8c96c45ebc84e1061e62017730fed7850d6b1ecd84f9485e745402e9c6a02a19d59b259,0x1754ea,
0x98008beef6fe0f707354ebda4a044a337bffc0bba87f1c584bc261e7070812ebfc6c21448ac78c801c4b20f3ddd1e8ef17541a681b0a36131b,0x1300081238cde0e004d0661e4b68c94645ec4884f7285e9b5850fcb1ed5a017750fedff048a087ed5a0bf136fefffd402e9d7aa022a1ab55ab435b,0x1b65d6,0x1754ea,
0x98008104ccdefa7098f4c3cde21022d7f8fe80bbe87f2138bed56fe4120a21163c7680e699d7ba741c5a20f4f9d1e8efffd41f281fea3fa31b,0x980008115ccde4f7617df2dfdddcc122621fb2fa464b522f583904dc061effff0a1c163d97d205df43fb53681cd33af1c5b5402eb7be5408be865f4acbe941b,0x1754ea,0x98008beef6fe0d2096e4c3ceb00e679d7b4d41c4520f3a98177f0fe361022519bdffe102357f8cf4289658f181d1e8ef15541ba819ea33d31b,
0x4009c,0x4c00846fb5deffe046d3378b8050e8b1eee83251917b7284f6885ebc6132d987917017650fefc21225a1fbba5402e9fda80aa1dd57742db,0x13002048e33781d8487a87ee623251917b6004f4c85ee7605dfc3fbbf846f75deffe14412c7b98d402e91aa806a1cc68ef57312db,0x3a384,
0x314340,0x1b65d6,0x123621fba082ee6c1ee123251917b3c0782e53ed3e05cf43fbff85074b1eed00a65b378e8d652e90ea1db686e576810012d9,0x260020bc3307b718246a43f7670c92045ed3c02e821fdffe14262c7bb603c0329f6a302a9ecde333aca5d1e8a1dc344855db0200231b,
0x188342,0x1b65d6,0x4c0021233a1fbad605b7b07b93e141fac7bba405d243fbffe3251117b4c6120794fb59404553378e1f5873a446a802a8775687855dd235b,0x4c0021232a1fbb6005d2c3fbfa414292c7bb60049733783943247917b56205c7b4fbffe13f1957b5635873a3afa8022876c68a455db035b,
0x4c0021233a1fbaa23247117b49805d2c3fbffe141e2c7bbb41e0a14fb5aa0ab1b378e140bc4b07b6b55dffa3bca1ddda1cb57768400135b,0x188342,0x314340,0x1b65d6,
0x260021228a1fbcfc27df2af7010126acde3b71928c8bdc0405b7307b864285658f79f817730fefffac39d228a80250f41a2e0af3f31b,0x2fcddbfa8140b8260f35c8c92045ee0a02eea1fdffe13e6157b828245043f7a1850d2b1ef43ac39d1a1a801d0f45a3feaf43319,0x1b65d6,0x4c002122621fba94049ab3783cc05df43fbd24142dac7ba9405c0b4fbffe3251117b62013ec957b6215873a3faa8026875268c495d4a35b,
0x4c0022fcddbfb4aa05c13078c3605dfc3fbffe13e4a17bf543247917bd5e102357fbd5e14372c7b9135873a463a802a87ac68c915eaf35b,0x1300021ff0957b867048a287ef580142cac7bd600177f0fefffe0bd05bfb6168c91e45ee19c0bc4b078ecbd77fe8f57a1eb368bb757ac0100033db,0x17ec3a,0x3a384,
0x1754ea,0x98008f91cb1e263172dee3c2f63bd343f8c8825b430f35a840cb5fe2a71c28d9bdffe0e689d7afec1c3720f3d4d1e8eef9d41b28176a2ed31b,0x1c5ba6,0x3466c,
0x1700c1e748117ecdea0017330feb1850d6b1e93040c75fea3839a275e6084cfe61eff8c92245e8f5402ec2aa05a149547259,0x1220cdebc2131c187bff8174d0fe9ba143cac7a12040b15fe91605c6b4f966039a275e77832489179e1d402ecc8a818a123548b2d9,0x98008b96f71e9821c5199bd5aa3bd343fa07825da30f7ff8f8f6b1e54108196bfcbb047ce34f8d9c647e22f3cad402ecafd40be83caa79531b,0x1754ea,
0x98008e1b6cdefff09574c3d5c04026d7f8f3077bf87f1fa8c94845e1151f27163c7020e689d7b08c1c3720f19fd1e8ee855419681e6a3cc31b,0x1c5ba6,0x17a092,0x98008e23ecdeb2808e0abbc6983e44ac7928c77bf87f396040995fe504172d2e3d4b032489179b8425ae30f7ffd37ced0ed40ea8370a6e131b,
0x9800847195dee5b09ea50bdcba3bdfc3fbffc25ff30f1d70f8feb1ee2d08132bfdeae3243917bd5c716366f19b5488e9efd404687acaf5731b,0x2600907396feffc279942f6641226a1fb7a2155d9bc18117557beed4b87e58f6f412bd9878b5191f88bd9ad402e9b1501286f2b7a29b,0x1c5ba6,0x3a384,
0x3466c,0x26002142b2c7baec0b9987f7ff848d287eebb191f48bda5e0ad733789e03fd933f6b182f3ac1edacace5d1a6a1d8345115d76200231b,0x260021fe4957bbc40ba687f7ff850cab1eda00579d9bc3d2102c57fbbc4647d22f77882f3ac1ecb2ace5d168a1deb475d5de2200131b,0x980023e3aac7b8b50fee8abdeaf8ef7f0fefffc204caff7abe323e917bd5f247d19bc24b82f3ac1ed9aab39744d9a1eb8d25d55eaf8800439b,
0x26000950b6d5ed9dc646a22f780e45d55efbfff08196bfdb8907d6a61e1a0c9fb469f5b061fe2157b784247d19bc65d5672e8cbb43c215e038800639b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified83 : check rules ![404748, 205650, 35775, 236250, 402372, 186300, 23850, 220500] tree83 = true := by decide +kernel

private lemma part83 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 35775, 236250, 402372, 186300, 23850, 220500] v) : False :=
  sound rules v hm tree83 _ hb verified83

set_option maxRecDepth 10000 in
private def tree84 : Tree := (decode 40 [
0x311e20,0x1be0be,0x17ec3a,0x51874,
0x30f900,0x1754ea,0x980008403fcbe986f17de2dfd05361451ac7a4ed81ce33af36780c99645e7afb09904c3dfffe0487337a968c0bca87f4e8051e8ecefdd410b284c38a986f41b,0x1b65d6,
0x13002136498786b817930fed2a2fbedbfbff8c97045ebec1220a1fb30050fab1ecc013e025fae95402e990a806a198685556602db,0x130022fc55bfbff85120b1ed2013d4a17b590407b5fedfa132d1878980c94a45edfa05e543fb9ad402e9a0a807a1bf687956fd2db,0x1b65d6,0x1754ea,
0x4c0081160cdea0a05e743fa3b84c4061effe32651179be039bc75e7ca101bd7fa2d0512cb1e8382fb5dbfa1bd1e8ed37a825a116545a2db,0x13002325b917bca846db5de7a82fbedbfa630179d0fef9013da217bff8406f5fef2a14412c7b955402e963a806a1e568ee57952db,0x1754ea,0x98008c96e45e6f117de2dfc8ee3e532c793542038aff28f04b6461efff172d6e3d4260487337a99077cf87f38fd1e8ed29d41268378a6f131b,
0x130022fc55bf91a8f926b1ee1213d2217bff840715feee83252117bba046f75debba3be7c3fbd2d402e939a805a1dd690957742db,0x1754ea,0x1b65d6,0x260021458ac7b71408027ef6e28c99645ed3f0245d9bc0b211aad77bffc242643f6e284f1285ee9ba3d1d2a9a809d0dc5a4eeadc531b,
0x4c0081004fdefd6101257fbf58c97045efd611b2577bff84ef285efb23e5a2c7bd104b2061e4a2389db3791351e8ead5a814a1fb57eb2db,0x26000204013f7bb7242024aff76e48c97045eedc909e7d0bdfffe11bcd77bef4c7ca158f729c8e340cde0bbaa805d2b47a805e50edc9a4ac2aedc941b,0x51874,0x1b65d6,
0x2f1f6fe88087055de978179d0feff87f9885eef8488287ef90c94a45ee8850dcb1ef95630e93687d68dd5f2257,0x130021fda9579f6887235deffe101ed7fbe30f8feb1ee9a3248917be307f7685e8103be7c3fbfcd630e8eda1f2692157c610012db,0x4c0022a49df78c3004013f7baac101257fbc7661c6d77bffe3e46ac7b87e3252917b0481fd8a17bfdd58c3a3eda1e49a40b578ec400335b,0x17ec3a,
0x51874,0x1754ea,0x4c009007d5fe52e45e5def9558c94c45e2ca0e6d9d7abb04aca61ee843890337bff9494ab1e4dc41bad77812d1e8ee18a82ba0a652972db,0x4bd861e4283249117be2107155dee62401f57fbe204f3285eea445e5defbff8e328cde3ce5248ac7ba45402ea31a80aa1f157c42d9,
0x1300241be577bff917977beef85c532c7b910c94c45ee444012d7f9d10484a87e74413bfa17bfc52f5e92fdba2d1d1a807692f574431d101d12e1,0x13002401f57fbe218f375defc845e5defbff970fcb1ee901fd5a17bac8c8fc45ef881fd115786f5630e8eba1f268fa57c410012db,0x1be0be,0x17ec3a,
0x51874,0x314340,0x1b65d6,0x1754ea,
0x980081160cdeac517daadfcf5e12ff987bffc1cd83af43a05134b1e7c4080cabfd05a326411799640bd487f42bd1e8ed75d41468416a82d31b,0x2fbe5bf983192d88bdda04f5e85efb8236caef632121b21fbeb0a21d63df5817a90feffea0174ada80743eda43abeb299,0x1754ea,0x98008b96371eac509644c3dffe2fbbdbf8f4c64b622f335040675fe4821f2a163c88e3882337abac77d487f34651e8ed60541428336a66a31b,
0x260023251917bb402033aff76804f3c85efff08deebbd8b63e4aac7b83c5f89b7f1dc8efa90fef1da805d26aa805d0ed1a430aed031b,0x1b65d6,0x1754ea,0x130008513eb1e74b81160cdeb858405d5fe7a58bed56fe6e584bbc61efff839a675e91d0c98e45e5b9817b30fe7c3d1e8edb52a0b1a0f4d4f4b35b,
0x980022fbe5bf9506192d48bddf98486287efc2427aa42f7fd214462c7bf0908daebbda76017b30fefffea0174adaa806d43f09a469abf0939b,0x1754ea,0x98008399e75eb73192d48bc6f0101757f975c2365aef0f304ae061efdd1f2a963cb24387ab37bffc77d987f2f6d1e8ee835419682eca5d731b,0x4c0023e4bac7b83a13cca17bffe38b4b3781c0101757fbaf03251917baf011bd577be783becc3fbbd7500ba4cea8062875e690fd5d7835b,
0x314340,0x1754ea,0x260008f96cb1eef4425b630f26be1006f2fbd090a01dbbde8384efc85ee79464c822f77a241b0d77bfff1c4899bc86cd1e8eadb5502aa87a12bd0939b,0x4c002040dbf7bbcc1006f2fbbd038c3b3781d8325b117bb083e51ac7bb0813ca217beae41bb577bfff500ba491a8056877a696795de835b,
0x1b65d6,0x1754ea,0x4c0021407377b80e3e5bac7b618388ab37818611a9d77bffe100ad7fb80e13bca17bf0e3263917b74747a3a580a80ae8702693cd5c0735b,0x4c002325a917b11a13c7a17be922a54df7872c11b4577bffe100ad7fb9001406b77b7ca3e52ac7b5df500ba472a805a8720691c95c8035b,
0x130002120aa1fb8828c96a45edbf012d798780609500cddee20a41b9d77bfff9716ab1ee0b013bfa17bda252f5e9455a8082a1c41693e8571053db,0x51874,0x188342,0x1b65d6,
0x4bb14,0x5e643fbc83251917b7a14352c7bae04b533784811c0577bfe121b21fbae13e2a17b9b5873a49a80687668c95d7259,0x2a485f79371928c8bd4084f6e85efa42026aff770143c2c7b6708dfebbdff817b30fee66b0e7469a80343b9a34abb8299,0x4c00213d715794d83248117bd6e3e41ac7ba4c1019d7fbd6e13da217aad011c7d77bffe3becc3fbe5f5873a3d2a802687ae691b15eb735b,
0x98004547cbef4c507c6388f6be84395aef7ffc3fc32af755c648f22f1e5c201ae5f788077d987f65ce8788684595e20357,0x188342,0x5758c,0x260021006f2fbacc0be7d8f72d8f914b1ee231928c8bd7f02a495f78a28838baef7ff84f5485ef78ac39d1f3a80250eb5a3e6aeb331b,
0x98011f22223d224800daff79f09e710bdf9464a322f200020d1fbd90c5494bef5021f24563c8fc8384aef7ffa1e868a7579f2d9,0x9801151fefbd2e0200de5f7b71f1ca23d108c78daef7ff020d1fbda84648f22f2691f1f563cb083fac42f7bba1ee68b057b72d9,0x17ec3a,0x1c5ba6,
0x1754ea,0x4c0084a4661edfc121a21f913117977be46c325211786897148b1e44c0e689d7ae9906e15de03e427fb37bffd1e8ee4fa831a08952262db,0x1300213c7a17bb90486887ee6412d518780c117977beed23248917b6997122b1ee6441c2577bffd402e90ba805a1cd68fd57322db,0x1bffd406200d0008020b,
0x130024fc830784998f375def941fd2a17bf20486887ef8845e5defbff8c8fa45eeb85c3eac7be25672e8eca1f268f857c410012db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified84 : check rules ![404748, 205650, 47700, 236250, 400000, 186300, 35775, 220500] tree84 = true := by decide +kernel

private lemma part84 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 236250, 400000, 186300, 35775, 220500] v) : False :=
  sound rules v hm tree84 _ hb verified84

set_option maxRecDepth 10000 in
private def tree85 : Tree := (decode 40 [
0x1dccee,0x45dfc,0x17ec3a,0x4c009017f71e36e42b1337bff84b3061efbc5c40ac79488c90245e4d60e6a1d79dd900dd5fe5c445c4c3f9c652f5edc3d99bd0cda825533630cd00cd2e1,
0x17f5ac1eac2a135abd9e322c117b9c806eaff6b923e8cde260fed8abdce45c4c3fbfeb2a74276e7a3a6862b9cc7403a21d,0x6ffd406809002018b,0x6ffd406809002018b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified85 : check rules ![404748, 205650, 47700, 252000, 400000, 186300, 23850, 236250] tree85 = true := by decide +kernel

private lemma part85 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 47700, 252000, 400000, 186300, 23850, 236250] v) : False :=
  sound rules v hm tree85 _ hb verified85

set_option maxRecDepth 10000 in
private def tree86 : Tree := (decode 40 [
0x1be0be,0x17ec3a,0x3a384,0x318d80,
0x1754ea,0x130008489465efab017caafee15017550fe24b850feb1e01604d3661e17d0beed6fe24b8399c75e4d28b95571ec28d1e8efffea103a0451444e35b,0x1b65d6,0x13000205d4c3f8f9981010cde37dc123121f8e9d850b2b1e3a7605b6b4f908a0399c75efffe13b31878f27d402e9e4fa80a2a074f6e44a51d3b3db,
0x3466c,0x9800848c087ec750a17963d8ea05b7307b06c26c030f7ff81058cde7f907328ebc8ee3251117a9700b9d87f6bc5402eba8d409e863aac7531b,0x4ce461efff8409b5fea04017550feaad016dcc1e7d7050d8b1e93e8399475e63f0c94445e8c081118cdea06d402ec552a05da14095408359,0x1b65d6,
0x4c00081010cde0e8805d743f87a70b94971eafd20e641d7a40b04e6861e232a05ae30785ffd2f5e9195a807ca039b6ffff50e6b3d9,0xb94d71eb3e13471878b68398a75e97805d7c3f87e8bf116fe1ac0446337855d2f5e96da80aa03c6fff50ef2d7,0x318d80,0x1b65d6,
0x1754ea,0x104ccdefaa130a9879cc85110b1e39605e243f8fe838a841e99a2fb4dbf8fb0399c75eeb21020d7f8f5d1e8efffa841a07b51eb2d9,0x4009c,0xbef76fee690911d0fd7f804313379630286758f5fe04d7061efff07338ebc924325a117a8c40bb687f64ed402ebd2540a685feabfc319,
0x26002045733783a0287558f716017890feeb309ec90bdc40121ca1fb8b0236caef7ff8c96845ed5da805d268a806d0e2da350ae2c31b,0x1754ea,0x4c0084b2261e7c005e243f8ce8387e41e6d2102157f8c70beed6fe0b0044a337bff8399475ed44144d2c78ba51e8ef12a839a063518e2db,0x4009c,
0x9800811b4cdeadd098d0c3dffe1222a1fa6c4237caef41b050f2b1e9b102ede1fd4620e651d79d1464a222f3c75402ecd5d40d284d8a9b131b,0x26002100df2fbd180bc487f7ea84f4285efff17e22dfc94011bdd77b1c064a222f76e0510eb1eedca805d268a806d0f45a404af4631b,0x1b65d6,0x4c0008115ccde02282fbddbf874a017930fe1d0a13dd217875f8b94971eab940e641d7a32cd2f5e8e12a8063a03846ffff50e123d9,
0x4c00081238cde032e05e4c3f87420b94d71ea97613d4a1787818398a75e8ecc2fc45bf86e6d2f5e8e11a8063a03846ffff50e113d9,0x3a384,0x318d80,0x1b65d6,
0x3466c,0x260020a4fb378dc43c1129f6ad848c487ee8e0a0d963dd9005ce43fbffc64a122f69082ef2c1ee3cad29d21da1da343315d90200231b,0x2600214222c7bb480ba987f7e8848a887eecb192848bdb1a1e0114fb650178769f7ff829e6cde18dad29d22fa1dbb44095da4200231b,0x3466c,
0x1ff2957b580246043f76605092b1eecc192388bdac00bcbb4fbee8153166f08f8173b0fefffad29d1dca1dab447d5d982002319,0x4c0021229a1fbbd43247117b6de05d543fbfca142bac7bbd41feb157b6de0abbb37828e0bcc34fbfff5a53a367a1df9a319577a8400335b,0x1b65d6,0x188342,
0x3466c,0x2600205bf34fbffc084e66f0ac05076b1ee68091710fdcbc05d0c3fbe08240329f68a8c94045ed0bac39d216a80350e69a1b4ae6831b,0x260021227a1fbc44284958f78884fba85ee0802dc583dcf805d743fbffc64a022f6f081154cde36dac39d238a803d0f11a234af1131b,0x260020bbe307b884283458f788848b887eee002eba1fdffe0a83b378e4c3c0e29f6d98c91845ed82af83d1e4a1e2b43255e22200131b,
0x188342,0x3466c,0x2600214272c7bb28245b43f7650c91a45ed7102e3da7dffe13eca17b69808e166f07a817450fefe7ac39d1e5a80350ec9a24eaeca31b,0x4c00213e4957b618142e2c7ba9a1226a1fba9a05d7c3fbe26049733780cc3246917b61805c834fbfff5873a2faa8026875368e255d4d35b,
0x260021ff1157b9d8202be5f78e82f36d3ef380a11d63dcec05d7c3fbffc647922f73b02b16cde10daf83d1aaa1e4344755e3a200131b,0x318d80,0x1b65d6,0x4009c,
0x260020a9c3378f043fdc42f7250488e87ef320a14963de643250917b878177960f7030176d0fefffad29d246a1e7b44fd5e64200231b,0x260021430ac7bbd40bc487f7c202ae2cde14d090e50fddea3250917b8683fcf42f73b887135defffad29d245a1dfb45cd5dea200231b,0x4009c,0x260020bccb4fbffc648e22f6fd050cab1ef03091150fde061fe4157b7e80bb787f7e502f456fe053ad29d18aa1e1347dd5e06200231b,
0x4c0023247117bae0100df2fbc8205e243fbeb81fdf2179a261fdc957a1d21439ac7bae021cc577bfff5a53a363a1e51a42e57904400335b,0x1b65d6,0x188342,0x4009c,
0x26002142c2c7ba9427d042f703811eccde13202ef21fdea205c0b4fbffc244143f7528c94045edb1ac39d231a80350ea5a294aea531b,0x26002121a21fbaa00bc987f7908126acde10e09f090bdce414332c7baa02380aef7ff8c94045ede5ac39d239a803d0ea9a2feaea831b,0x260020bbe30790d00bc987f7ff82f2f6fed600a14563df001fec157b9f8244143f7c00c91845ee7eaf83d1cca1f0b45f55f00200131b,0x188342,
0x4009c,0x4c002122021fba5c11c8577bffe14352c7ba5c13dfa1795d605de43fbd0c3246917b6a013dd957a1b15873a318a8026874c68f695d2e35b,0x2600211c7d77b8f4243343f7c00bf356fe2fa02f261fdffe3246917bad8287858f7c004f6285ef91ac39d213a80350f81a3b8af8031b,0x2600205e4c3fbffc179060f3ae02f496fe849080f6bfdf00323c917be00286458f74707f8a55ef80af83d155a1f0b47fd5f00200131b,
0x17ec3a,0x1c5ba6,0x1754ea,0x9800848bc87e00d1bf26f7c5d212a8187a1805cadb8f7ff8385441e80f192888bc4f4385d337b258702356f0bed1e8ef02d41da8168a2d231b,
0x318d80,0x3a384,0x13000081220cdebc760ef570fe92f284c3661effff8398e75e7fbd8bf2d6fe582b8c91e45e7090040b55fe89fb8f8fab1e7d90d402ecfc42a06ada113f9513f745b,0x1300084b6061efe30f916b1e667040875fe6dd0ef890fe71e847175de1618398e75ea278e284cdefff8c91e45e4d7d402edde6a07ea0db94dba35b,
0x4c0001172a6e3d77fc8df937be20c985f96b7f05e320e609d7a9276097a8c3c81ad0e262cde3607aa0175035aa80b8b407f15bffffa87f15499,0x5c482c7898b04aec61edbe04292337bfff917557be30ac402dd7f948f0385c41e039c0e619d7ba5152f5eefa9d8b6aa83168124a69a18516d4305b5005b53df,0x3a384,0x188342,
0x1c5ba6,0x3466c,0x1837e2,0x9800850c2b1eee4091790fddc813409878b880ba387f7ff81232cde41109f192fd8f6323d917b5f80b8c60f6e05596e98dd402e8772aee431b,
0x13002122f21fbb9017470feffe142b2c7bb90172ec1e1fc3238917b5f81740d3ede813e5157b5fd6a2e88fa801a1dc68d857722db,0x1300022fd45bfa82e048a287ef1a805cbb0799368ef610fefffe3e35ac7bc6a0c8f645ede1613e0217b9d5d61ce8da8a8028a1e3568cee578d43db,0x41d3307a3020eb5a7ca6148d0b1eda08baabdf7fe402dd7fbc009edcabde00c8d245ef02b0e7436a80343c1a452bc0299,0x260002122f21fbc6a49fae60f1a4787fa455edaf21f15963de3523bd843fbfffc9fb469f63bd0c8ce45edaf2af83d11bca1e38b466655e3522000741b,
0x1c5ba6,0x188342,0x4009c,0x4c00265cb307a898122221fbd3e13d6957b91411d057796403bdec3fbffe323d917b9143e392c7bd3f5873a1d4a801687a8694b55e9f35b,
0x1300213cf1578729006d5fef8041cdd77bf88df937beffe13d3217bab8f8f2b1eea8323d917be0561ce8e3a803a1f068f457c02db,0x1300261d457796913f3ec1e92e1021d7fbe007f6855ef803e32ac7b9d8df937beffe3233917be057c1e865a1f0692257c02d9,0x260097f3ec1ef00244343f7801fd0957b7c22eaaf7dff87f5485e010646922f6fe5c34ac7bc0ad15d07f6f068f06948af00c7800f029f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified86 : check rules ![407124, 205650, 35775, 236250, 404748, 186300, 23850, 220500] tree86 = true := by decide +kernel

private lemma part86 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 35775, 236250, 404748, 186300, 23850, 220500] v) : False :=
  sound rules v hm tree86 _ hb verified86

set_option maxRecDepth 10000 in
private def tree87 : Tree := (decode 40 [
0x1be0be,0x31d7c0,0x17ec3a,0x1b65d6,
0x4c001022b99bc03d0179d0fe1c0827d042f0dfc2e505c7aaa60730cebd17f8bef56fe1c8a97af46d3a8067406d5bfffa86d3399,0x4c001024719bc05e8b94771ea81427be42f0e4c2fc45bf86c207300ebd1d68ef9f0fe1c1a97af46d9a8067406d9bfffa86d9399,0x3a384,0x1b65d6,
0x31c530,0x2600020bbf307852f43c0b29f0db582a22cde089417282e3d52fa0e619d7a2c445cb4a6f00d6817630fe1d04ad8bd1b1ea037cb7fffd436d62001e41b,0x980022e4f5c7aa3e172ca9bc02b8781253e1af0151b66f02c605da43f871b07300ebd16182f1ad3e1746b6b746ada036edfffd435e0800839b,0x31c530,
0x1fef95786d7e2e51dc7a9fba05d943f873be0bce34f856d00aca33781c4a0e601d7a3a455b17a3641a037b5bffff50dafc4003d457,0x159e66f04f017690fe1c6072f4ebd1ce2e50dc7a9cc3fe345f0d882f26c1e128adadd1ada03737ffd435e2002317,0x1b65d6,0x4c00002324f91780921205e743f873fea1fea957870faa2e505c7ac21e60e619d7a149020bcc5bf8701ff5b5ba3393da0396d1bfffff50e1f544003bf559,
0x31c530,0x4c00021fe1157879ba3be643f87d3c2e51dc7aeacc0bc8b07865e20e601d79e7fe324691781c095b17a2e83a03dadbffff50f37440034459,0x3fc12af0de02f4d6fe1ab072f4ebd1022e50dc7ab10648c22f0100ef9f0fe1c7adadd18fa038b7ffd43782002317,0x9800045c9fb8f4c49c1cbe3af3fd746f52cff0e1e877d487f0021a80c216ffffd43085451,
0x31d7c0,0x17ec3a,0x4c0012029ae3d7e2917977be20ac712066f1f940e5e1d7aa2e20e76dfc13504b7061e481a97af5206a810d407edbfffa87ee399,0x1c5ba6,
0x3a384,0x4c000105e9983c23a28ef6b0fe1cac81cbc3af485f01fe615786cd917296e3d49d6123e8cde09ceeb6b7469cca03762dffffd4366c88007b499,0x4c0004647a22f02dc93f3ec1e18d722f2ef7c3d461fd7957876fc1cbc3af3fe41014b71eb44aadadd1707a03c5b7fffd43b7e2001b419,0x4c00127eb983c3159014d71eb2308baabdf0fc41fdc95787651919c8bc0b08397275e820eb6b745cfa03c0dfffd43b288007399,
0x80a2b8f4a1bd3b3fc381cb73af41a036ff50c1cd
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified87 : check rules ![409500, 205650, 35775, 236250, 407124, 186300, 23850, 220500] tree87 = true := by decide +kernel

private lemma part87 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 35775, 236250, 407124, 186300, 23850, 220500] v) : False :=
  sound rules v hm tree87 _ hb verified87

set_option maxRecDepth 10000 in
private def tree88 : Tree := (decode 40 [
0x31b2a0,0x1be0be,0x17ec3a,0x51874,
0x318d80,0x1b65d6,0x1754ea,0x980021215a1f8dc7022c19bcfe20bed36fe2af428a458f1b8e0e671d7bfff096f4c3ced0017bd0fe37aa8f475da0a81e140dc9b250a8dc739b,
0x4bb14,0x260021215a1fb8b827a442f74785106b1ee2e02f461fdd060476b37831064b422f6c9046d75defffa805d271a806d0e2da3b6ae2e31b,0x260020492337825c279742f776046d35defff090790fdc46325a117b6dc289158f711817bd0fee48a805d278a806d0e25a41aae2331b,0x1754ea,
0x9800840555fe5381f2ad63c9fe12a7187be7c70e766f7ff8beed6fe1a907328ebd7ee325a1178b3477de87f2a2d1e8eea9d41b2829ca53831b,0x98002100af2fbbe11f26563dd4f84f2885efffc5f88b7f0c283251117ba9f08deabbde248efbd0fef1d6a017497fa806743be1a47c2bbe139b,0x1b65d6,0x4c0008bef76fe1cae13cfa17879681248cde02962e525c7aae50399075e8cb205f1c3f871252f5e8e12a8063a03846ffff50e123d9,
0x4c0008b94d71ea97613c7a1787b80e29acde070011bcd7785f10398a75e8ecc3bf1c3f8711d2f5e8e11a8063a03846ffff50e113d9,0x318d80,0x1b65d6,0x1754ea,
0x4c00023865d37a3d4a120821f8792e13b9a178870a0e671d7a37143e5cac780262140a3778792e11a957788e9147a3a3a69a8076a80f266ffffd43c9745b,0x4c0002120821fb7be611b3d77bfffe3e53ac7b6064325a117b21f62a555f783a06140a377b720813c4a17bc9c1500ba482da8060e86f7d6920b55bdf345b,0x98002120821fb8512a019bbdc288399475e03ec277942f7cac325a117b6e12e2d163dbfd906e15defffe97af4a13a808943851a56e2b85139b,0x4c000043863537a3506841b6d778727b604333f78707e64005d7f8383f41205a1f8383f40e641d7a2f60013c221786f8e74bd7a32334a8058be80e0fd6fffffd4383f355b,
0x51874,0x318d80,0x188342,0x1b65d6,
0x2600021215a1fbf5c05f8db7f2c8b04f7485efe3c192848bde514143eac7bf5c0237faef6476017bd0feffffac39d270ca803350fd71a3f5cafd7041b,0x4c0023e42ac7bbf62fcd5bf87803247117bbf613d4a17bffe100af2fbd4011c7577bae23bef43fbdd75873a442a802e87a868ff55ea035b,0x151f2fbd976090ad0fdd681f19a23da3f0ff050bdd4810e5ebbdfff1df7a1fd7cfa1d695d68351,0x1b65d6,
0x188342,0x4bb14,0x26002143a2c7ba880bd687f77304f6a85eed5025a99bc1be121321fba8864a022f709846ff5defffac39d241a803d0ea1a364aea231b,0x2600211bed77bffc5492bef18504019cbee75192808bd67e14412c7b75c27a742f7a3817c70fee15ac39d1cda802d0e75a39aae7531b,
0x2600221c5577bffc3fbf42f3200484c87ee7e192308bdbe214372c7b9f83fbb2af3f9817c70fee91af83d198a1d0347d15cfc200131b,0x188342,0x13d2217bc3638e0b3780163246917b81e1212a1fba463e43ac7ba4611c7577bffe3bf1c3fba915873a3f5a8032874968fbd5d23359,0x130021fd415781687f5c85eeb421cd577bff8c8f245ee341212a1fbaf8f8e6b1eebe3bf1c3fbb4d7c1e8d9a1d868dc575f2d9,
0x1b65d6,0x188342,0x5758c,0x260023e472c7ba80241043f77104f3e85ef2308df2bbdffe3250917b3985494bef0df81054fdeea0ac39d176a80250ee1a562aee231b,
0x98008f91d11e52b09e490bdf1604333f7b834240343f7d80c94245e8e708deebbdffe3e4aac7a67c5496bef300d0fb1a5bcafb0319,0x10e1ebbdffc241043f7fc02199fbddf07c8158f5eb15202fbc8e83fa642f798192348bd5a87c7888f1c8a1ff698757fc2d7,0x130025c472c7ba898f195deffe54424478118c91c45eea2120821fbba07f2c85ef8e440d3f7bb856b4e8d8a1de693b577410012db,0x51874,
0x1c5ba6,0x17ec3a,0x13000245e5defbafd17144b1ee51c3251117b6df8485487ee51c13c2217bcba106ff5defffe12b4187809c52f5e928fa8083a1ca4691c75728e3db,0x13004c79baef7e445e5defbfd27e4583c1d87f4085effcb87b58f7be323d917bb5090a90fdefd6b4e8eb43e1a3d2bdf299,
0xdffd40c403400401cb,0x1bffd406200d0008020b,0x1be0be,0x31d7c0,
0x17ec3a,0x1b65d6,0x715566f01904f3285e198021fdfbc35e2e505c7aa141cc33af4508bef56fe16ea5ebd178a805d01b1bffea1af317,0x4c0012206dfbc36a046f15de16785ca3b8f53cc42a433781a807300ebd1c904f1285e1d6297af46a5a8063406d5bfffa86d4399,
0x51874,0x1b65d6,0x4c00010fee0abc398e81004fde1cd60438caef0d4e6324f91780f6017282e3d68720398675e802a6b6b7460a8a03a8cdffffd439ac080070499,0x188342,
0x4c00081004fde1df413cfa17880f8b94771eb7c211c6d7786e10398075e7e663246917816bd61ce8c81a8029a03be6ffff50efa3d9,0x2600204013f7bbb07c7558f77613f22c1e025090810fddd81fd5a17bd68c39aaef7ff8c8f045ee72afc5d1b4a1de3471d5dd8200131b,0x1b65d6,0x4c0000110e2abbc2e3570c93e45e0595e03fa142f0dcb5a043fbf78756f017282e3d6efae8398675e79e9aab6b7453bafa03b7a2dfffffd43ab780800615599,
0x13002440dbf7bba18f195deffe54424478068480c87eeec1fc8a17bf39711ab1eed23246917bb4d6d6e8d8a1df693f577610012db,0x1013f71e8f017157bbc2320e5f1d79de86f52cff0e350185bffea18430f,0x13001212f29bd13e45e5def86e4bf9160f08798f355de09c20082bfc35a0e5e1d7a3a03f912af0d6d4a5e8c3ec37f40dedfff50d6981bc4008006f321
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified88 : check rules ![409500, 205650, 47700, 236250, 404748, 186300, 35775, 220500] tree88 = true := by decide +kernel

private lemma part88 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 236250, 404748, 186300, 35775, 220500] v) : False :=
  sound rules v hm tree88 _ hb verified88

set_option maxRecDepth 10000 in
private def tree89 : Tree := (decode 40 [
0x37ffd403100340010024b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified89 : check rules ![409500, 205650, 47700, 252000, 404748, 186300, 23850, 236250] tree89 = true := by decide +kernel

private lemma part89 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 47700, 252000, 404748, 186300, 23850, 236250] v) : False :=
  sound rules v hm tree89 _ hb verified89

set_option maxRecDepth 10000 in
private def tree90 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified90 : check rules ![409500, 225000, 47700, 252000, 400000, 205650, 23850, 220500] tree90 = true := by decide +kernel

private lemma part90 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 47700, 252000, 400000, 205650, 23850, 220500] v) : False :=
  sound rules v hm tree90 _ hb verified90

set_option maxRecDepth 10000 in
private def tree91 : Tree := (decode 40 [
0x146132,0x260021325187812c086f72f0160b8c9ddefff17b7edfc4e80e2d697b8545fcaa5f5d44443ef33545c680cca19a317,0x7474c,0x311e20,
0x18085e,0x158f8a,0x51ab11e700138a987a528457b5dea9805cf2bfbff839ac41e9761206a1f9db85090dde5f00e849d7b324a90ef68a87ca0ee53b72d9,0x68cd4,
0x26000213f3217944a8288688f27c8845c75de6f0d090350fca4220e849d7bfffc28236ef23b401758afe482b9d85d43d7a817cd05211b7850a521141b,0x162692,0x1300232bd117a3f0514911eac011d20b7b0f05088dde9a413d6a17b0781764afe3981164d77bffcdb6e9b3a815a16d686a55b42db,0x260021421b77a8b823a416f64a8cad845e97f09f1d0bd840116ed77bffc0bc757f1c98511911eb0b9f9fd375a81150bb9a1b6abba31b,
0x158f8a,0x9800851a8b1e4ed02f055fdf1e0e7f1d7b57822d3aef3ac85090dde55d099c0c3d1320e54907a578200aaff2aeca90efffd442e82aea55d31b,0x68cd4,0x162692,
0x4dac61e8ea1453c47997039fc75ed7a1173d77a348481887e68e0e5f907a5a05046dde57e05ddabfbffcdb6efa3a860a0d253472d9,0x1300085044ddea7c8512111ebd5845f55defff8ca9045e9fc04f7c85ec928481887ec31017a0afe35b4fcfe9a36a040a18615862359,0x162692,0x4c008518911e9be11d20b7ac485088dde8680e7f1d79a68caae45e6281170577b81017acafe9a41342987bffcdb6ecbca83ca14a55282db,
0x4c0021421b77a89a1456c47adce11d20b7b41204063378c9432a4117a5e213d0217b44c117a577bfff3f3fa637a80f6861168715584435b,0x18085e,0x158f8a,0x9800847ce2de5d402e7d5fdffe142bb77974c22baaef42c039f875ecb50a2ed63caa20e64107aa4c26e430f3efca90efe9d444e82eaa5d331b,
0x68cd4,0x130002144944792e284fb485e4fe811f38b793b785060dde43c411705779ac3839f875efffe05d62bf91284ec2ea041a8180a09d96dfc8527653db,0x162692,0x26002142937791900bb357f22104f4285e5a7073f0ebdffe14584479390237816f2f50458d5de7669b6dd408a81ad0541b942a54131b,
0x4c002144c447930413dd217956805e42bf90a80e7e1d7bffe11bc0b796fe14283779188116d5779bf93f3fa810a8156828d6e4e54a3635b,0x158f8a,0x98008393841edb208f9c5bc07805e0abfba0c22d1aef1950b94771ef05073c8ebc294142bb778ab8263e30f2564a90efffd445a8158a2ae31b,0x68cd4,
0x162692,0x4c00411f38b793aa141837790440e791d7bffe13521879d0e1459c4792dc11725779a8c05ddabf9a1536dbac73a829682756ce3949d235b,0x9800211f38b7931c0a0bdbbc820039e475efffc27b242f285c05e82bf8fde0a26e23c92a045f15de647e7e7f4f7da814741319b843a931739b,0x162692,
0x26002142937790e022deaef390839e475efff02f595fc7e213be217977828d088f271846f02de5e59b6dd3dfa819d053db992a53c31b,0x4c0002145c44792fb004063378fad00e791d7bfffe13ca2179630e11795779ab5a11bc0b796e40142837790d5b3f3fa7be7a81462828a76e62694a29e45b,0x311e20,0x18085e,
0x158f8a,0x4c0021157577a6361489447975c11a38b79f3e144837793d013ba2179da605e9abf91520e849d7bfff2a43a87ba823a83476e8214d1b35b,0x8017c,0x162692,
0x1300232bd117a15045855deffe11a38b7b5d850ccdde94605e6abf8cf0518711ea5813c7217b1a4db6e993a814a169691555a52db,0xaa917de99428636ef39211a38b7b7508b5abbdff8515511e7c027a742f63542e9a47aae7293,0xaac97de8ec22cfaef7fe117d8b7bc40a221bbcd504f1085ecb828e188f3b542e1a722ae0293,0x158f8a,
0x980021162d77a226097ccc3da130525d11e5d28234716f3e08144837792fd073f8ebdfff81052cdeb0ca54876a62a858b41a05ad4e29a0639b,0x8017c,0x162692,0xaa8d7de928234716f6f414333779b80a38a23cff84ed285ed5c22daaef7ff42eda47aaeb293,
0x260021431b779d90234716f72684f0485ed5c0a32a23d0b02a98df7a65422eeaef7ffd0c01a49aabff315,0x26000845f62def99c22e8aef7ffe2aa75f7a3b90a221bbcdc504ec885edb6c28ff88f3fe142f9da7652af9d395,0x18085e,0x158f8a,
0x4c002118f8b7a00e1155d77a580148f4479696144f37793260e7e1d7bffe05e9abf907813b42179d5f2a43a810a823283346eca14cce35b,0x8017c,0x162692,0x26002143a377923c231f16f383039f875efff08afebbcff805e6abf909428cf88f28a84f0285e6429b6dd408a81ad059dbac0a59d31b,
0x98002145b44793b708c7c5bcd9f850e2dde48b8279b42f2f2c0e7e1d7bfff08b4ebbcf0e017c6afe40d67e7f5021a8155415c5baac295c539b,0x162692,0x22d716f7a428956ef33022b8aef7fc28ed88f390276242f66c5568bef43e8596a19564253,0x98010a35223cee422d716f7e008b32bbdffc277b42f66d1554efbd1c028916ef36ea16e6a2655ba2d5,
0x158f8a,0x13000213a2a179e72045855de8ca0118f8b79fe48527511e5a4e0e791d7bfff8513cdde49940414b379026ca90e9efaa821ba0cbe6edd8532f73db,0x8017c,0x162692,
0x4eba85ed8022d7aef7fe143a3779b308c7c5bdd1851db11e7e05549bef47d42e9a5daae8293,0x980045534bef4afc231f16f77d028716ef3a80277642f6c0c22ecaef7ffc28d688f420a85fc6981557ef355,0x162692,0x139fa17b7422d716f7e8aaa57de870a255bbcd214854479e822d0aef7fd0b9a8aab8213,
0x45ae2deffc275842f6ca1479c479f708b96bbdf60aa797de8b428916ef37b42e9a8baae8293
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified91 : check rules ![404748, 186300, 71550, 204750, 400000, 147600, 47700, 189000] tree91 = true := by decide +kernel

private lemma part91 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 186300, 71550, 204750, 400000, 147600, 47700, 189000] v) : False :=
  sound rules v hm tree91 _ hb verified91

set_option maxRecDepth 10000 in
private def tree92 : Tree := (decode 40 [
0x146132,0x98020e15697a9709400c3c7d8e04ecdeca4086f72f0802f84dbf86217193bbdffc443ef33517280d2866297,0x7474c,0x311e20,
0x19f48e,0x158f8a,0x4c008b95d71ed7012e598795f845d75de2d40e3e107b0c8bfc94bee1e14243778a1840155fe02e0e7a9d78d8ca90efffa886a05151432db,0x68cd4,
0x162692,0x4c00845ff5de7ca14634479738392841e77c100557f982839ea75eeba1411b7793884c6061eac605ef2bfbffcdb6efeba864a0c153052db,0x1979a6,0x1300102f895fc5da1411377a9e0652422f4fb84f3485ed49090310fd8cc1450447b0282307aef7ffcfcfe974d40768632ac66319,
0x13001194488bd4ac1411377aacc2313aef7ff84f1085ee3b020c59bc5f4100557fb37428af88f62fcfcfe96ad4072866eacdd319,0x162692,0x98008ca6845e36b08e905bd118041fb37b11828446ef32184be461efff0a38a23cf14117cd77a5d01cf53af4ef4db6edc05424683fca7f731b,0x28436ef3ec23a416f6b45512bef50c230eaef7fc277d42f6fc28cc88f49a8646875590253,
0x158f8a,0xbe576fe0385cb3b8f5d012931879e91c1b19bdff05090dde2401cec3af2d8100557f80a0714083d284a90efff510e8122890299,0x68cd4,0x162692,
0x46335de3f028e388f2560e341078e5073b0ebdbe040155fe4dc28236ef1e612c5987b13021a59bdffcdb6ef2950b68272937299,0x1a6f76,0x1300108c86bbdffe1411377aaf8087a66f17e0ca0045ea3c0902d0fda5a13bc217bab428be88f6684fcfe94fd406a8696ad2d319,0x1300108cbabbdffe1411377ac38276742f7e80c9dc45eaae0802abfdb8c1466c47b50c08c366f1944fcfe945d406686e4adc6319,
0x162692,0x980084e8a85eeb808e905bdb86118a577bffc28446ef3e084abe61e1711f3e623d3402a875f7a79c70be66f0944db6e87854032866aacd331b,0x5086dde82c2329aef7fe2a7cdf7a8909d6d0bde1847482dede07ce388f4ef433da1e2b3c293,0x158f8a,
0x13000084b3261e5ab58b8c1dde93dc047ce2de033b0e0b2cdef7cc850aedde2519838de41ebd8e8b95971e7a54846055de0ed74a90effffea22cca04ced44ced45b,0x19f48e,0x68cd4,0x162692,
0x8f9c5bd0585060dde27c25ff30f7fe0e749d7a8c0a34623c60045fb5deaac0bde57f52736dbbe7d865a86740ca0a1a8c829b,0x1979a6,0x4c00205f12bf8f001455c4791fc11f38b792be1417b778fa6118257798400e749d7bffe13c721794933f3fa775a813a82576e235495c35b,0x260008517711e827023e716f43e81417b779bd207394ebd37c01062cdeb818650f22f232e1188d77a85609848c3dfffcfcfed78b50736843daa1eb39b,
0x162692,0x1429377903e041fb37aab4117bd7797f40e749d7bffe1476c47938a12e3187adfa11bc0b7978336dbb402a842a829c6b5394a70359,0x1979a6,0x2a8adf7a7422ffaef7f84ee285ede08de05bdb81464447a3828506ef3e50c5a32ac4213,
0x276042f7345508bef4ec237816f70428d788f49c28506ef3f0230caef7fe86468c958f253,0x68cd4,0x162692,0x4c0042317aef27f84ab461efff08f9c5bcb1414183778cb01ce03af6bc851dd11e3f6021a59bde2136dbbdcf6072a8635041e02d8a41d31d,
0x1a6f76,0x260008c9fc45ea170087a66f177811f38b7b48e08c7abbdfff8505eddea96425bf30f003013b6217bbe20a32623d941cfcfe949d501b286902b48039b,0x4c000847ce2ded9841417b77ab07046595defffe146c447b44d0c9d845ea40413ae217bf2184ada61e00580461b378c16cfcfe9376a80cda1b2956ca63db,0x162692,
0x46255de26850a4dde3684a6661ef0839c075ecb0fa0111e438aa237de06846f02de530e154cdeffcdb6eea2a16a095494259,0x6ea34,0x2600213a8217bce454f8bef5160464f5defff0a0fdbbd05411bc0b7ba247ce188f4efd0ce9a342ace9315,0x46922def4c274242f7b62a7ddf7a7d1f3a623d37050a0dde81c8325aef7ff4339a4e2b38293,
0x311e20,0x19f48e,0x158f8a,0x8017c,
0x1300212b79878e7845bd5deffe11a38b7b8d84e6085ecfc042533789e4a90ef1bb1dca87785f62d5,0x45af5deffc5562bef4141389a17bb10a52223cfb045f62def3c28906ef31542e9a73aae8293,0x8017c,0x162692,
0xaa5d7de90234716f7214333779c0a3fa23d104e9085ee422f3aef7f431a4ab0193,0x2600213afa17b98828636ef3d20468e2deecc15466fbd3281474447a3dc2308aef7ffd0c69a4c4ac6a315,0x98004274242f7518291a88f43f422fb16f7ffc28886ef38785537bef46d02302aef7ed6861a69e55586a355,0x158f8a,
0x4c008e15ccdeffe387553798c0fa9311e0fc11a38b78d485120dde2760e761d79e8838a041e3cc1275987af64a90ef54a87ba05951642db,0x8017c,0x162692,0x980109ca50bdee0830daef7ff15456fbd2947d0a88f49408d1c5bddc428666ef3bea1906933563f2d5,
0x9cfd0bdee828636ef40408d1c5bde9c8323aef7ff1f3d223d32454ffbef4dba19b693b566c2d3,0x4189577be0272342f79045f62deff1f47223d1614443779cc551dbef45d0c5a78ac3213,0x19f48e,0x158f8a,
0x13000022e545c7adf1f8463e2de07404144f377892ad045b75de29ce0044bb3781870039d275e848301392a178b634ca90e8f700a810c9a049566fffff51255a4db,0x8017c,0x162692,0x9cf10bdcc28746ef3808bc2bbdfc231f16f78154cafbd1c290988f43a186985601d3,
0x275442f740231f16f7bc551cbef4ac28716ef3c82306aef7fc28f388f46e863698d58c253,0x162692,0x980108b5c5bdffc28956ef3581f48e23d00c22eaaef7cb154eafbd098271f42f747a1746a2f55d02d5,0x980108c02bbde4822d716f7ff09cdd0bdc405524bef4371f43223d05028916ef37da1746a2f55d02d5,
0x158f8a,0x4c009529911e0c238705379959512adde2420e211078b78463e2de3241262187b34039c075e7be384eb37bffca90ef73a882a05051412db,0x8017c,0x162692,
0x271d42f7c028746ef3b0231f16f7bc7d1188f47c8306aef7fc5518bef48a863698d58c253,0x980120c72bbdffc231f16f7f70a1c5bbcfe05502bef4be1f3ea23d2c4273442f7c3a197699a565d2d5,0x980108b5c5bdffc271842f7572a47a23d094a91ebef4252a235bbcdc8830caef774a1746a2f55d02d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified92 : check rules ![404748, 186300, 71550, 220500, 400000, 147600, 47700, 204750] tree92 = true := by decide +kernel

private lemma part92 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 186300, 71550, 220500, 400000, 147600, 47700, 204750] v) : False :=
  sound rules v hm tree92 _ hb verified92

set_option maxRecDepth 10000 in
private def tree93 : Tree := (decode 40 [
0x18fe76,0x146132,0x260022e2e777bffc088172f0238bdb76fe25a0979cc3c1240e26697b7ac5fcaa5f609c443ef435462280bca179317,0x7474c,
0x31b2a0,0x18085e,0x158f8a,0x4c0021432b7788a02e4c5c7b30405cfabf857411da8b780ec0e781d7a050115bd778ab813591878c812a43a5d1a81a681146fffd445035b,
0x68cd4,0x141f3779060116f577964e05d6abf8e1e13e6a1790d411da8b791400e781d7bffe1443ac78f5d3b0ba7aea8186820c6e72d4830359,0x4c0002116bd779c3cc13d721795cae05e42bf8fde211a60b79852a145e44792ea80e781d7bfffe142fb7790f8f3b0ba7ae1a818268290f6e8de54a43a45b,0x158f8a,
0xb93971eea428656ef14605e0abfba808b3abbc618476a2de0441c8e20f6a40e731d786e09834c3c9b4a90efff5122814a8a3299,0x318d80,0x68cd4,0x4c00213d321790ac11da8b7906a05e82bf8c98117b577948c0e731d7bffe1452ac78eb8141bb778f953b0ba75ca816a81f26e91547ca35b,
0x9800211785779a94020319bc773050b2dde40a0278842f2c9c11a60b797e40a35a23c95d039cc75efffe76174eb8a81694142dba80a942a39b,0x1300022e4cdc7ae6e81018cde0466117ad7788ea839c075e7eda13d02178875847382de033a142fb7787d9cec2e8e35a80b3a03ed6ffff50fb33db,0x4c000204a0bf78515613e0a17839782e2bf77bfffe1179d778492732a7a1b9da806ea80b236edf5d42c8b455,0x31b2a0,
0x158f8a,0xb8b9ddefffc275b42f0f081456377867508bdc5bc0bb8457f5de24be54874559a80c340701ba8ea8700395,0x18085e,0x8017c,
0x4c00021168d778bc4e117b8b78b2e01440b77887c40e781d79ecb82e61d37a5e6c13c7217895333b0ba3b20a80b9e810f86ffffd443e2459,0x4c00109dbd0bc4ff845935de314828a36ef119211590b78cbb073c0ebcf518b9914de93127617475aa80b9408c9bfffa88c9399,0x8017c,0x4c0002117b8b78b2ce1440b77887b613b521789b462e65537a492c0e731d7a01ee1174d778b62b3b0ba3b1aa80b9e810f76ffffd443db459,
0x13a62178a642e67d37a3781451b7788c611715778be211590b78cb60e731d79fed3b0ba3aca80ba81196fffd4463357,0x130001026c9fbc28ac1173d7783df4278242f06688b8afddeffff9953d0b82a805c501645bbc6ea1646415,0x146132,0x9802124e9879d60706b4bce08b8b9ddeffc088172f0942f82dbf8881c0159bd91c443ef43518a80c285e297,
0x7474c,0x31b2a0,0x158f8a,0x13000846015de139050cadde22c8b8b9ddea4f0e08acdef470476a2de03b038c241eb458b94b71e6a084ad061e60a4a90efffea242a0485448635b,
0x19f48e,0x318d80,0x68cd4,0x4c0008461f5de282c2e63537a588039bc75e85e611da8b7884984f0485e2308141bb7787dd4ec2e8edda80b6a03ef6ffff50fba3d9,
0x4c0008b9974de92101184d778a79050b2dde208c0e6f1d7a16404eca85e257411a60b789a44ec2e8ed3a80b5a04126ffff510463d9,0x2e4edc7ad410be676fe1e1a1187577822884efa85e232a11ce0b780ce839b075e8392142fb7787da4ec2e8e36a80b3a03ed6ffff50fb43d9,0x318d80,0x68cd4,
0x4c000839aa75e8b4411da8b788450b99b4de90b4141bb7787d904ec285e244a119557789b04ec2e8ed5a80b5a03ec6ffff50fb23d9,0x4c00109d150bc4d20e1a14de8d6028596ef10240e6a9d7a28308d305bc4c80464b5de281a7617475aa80b540811bfffa8812399,0x1300020e681d7a23a8e1bacde05ec1194d7787e50b94571eafca11ce0b780cf050bedde1f7813ae2178925cec2e8e3da80b3a03ef6ffff50fbc3db,0x4c000204a0bf78515611945778445a13bba1783e442e2bf77bffff32a7a1b9da806ea80b236edf5d42c8b455,
0x31b2a0,0x158f8a,0x138ca178b6214563778908117b8b78be40e6f1d7a1ac386b537a2ee4174d778c1f2a43a3bda811281216fffd4484357,0x19f48e,
0x8017c,0x5cd1a6f46c5845ee2de2cbf07378ebd0a821440b77887dc2303aef160684e9085e286f9d85d1d95a80ba5021f9bfffea21f7417,0x4c00041cde3af422a05146dde23191c35a9bd128e1395a178ad1c22b216f196f045fb5de2de19d85d1d61a80b8d02319bfffea2319419,0x9ca50bc54109ab4de89022f716f1660e6a9d7a242a235bbc441062d5de2b27617475a80d4089bffa888297,
0x130002139ea17878885174dde18fa4187d7787fa0b8afddefffe11680b7819d4ca9e8a2ba80a3a035d6eb9950d753d7
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified93 : check rules ![409500, 186300, 71550, 220500, 404748, 147600, 47700, 189000] tree93 = true := by decide +kernel

private lemma part93 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 71550, 220500, 404748, 147600, 47700, 189000] v) : False :=
  sound rules v hm tree93 _ hb verified93

set_option maxRecDepth 10000 in
private def tree94 : Tree := (decode 40 [
0x316860,0x18fe76,0x146132,0xa309c,
0x8d9c3bd7c1381217b5c228aaef7fc443ed358d2a230a620f,0x137dafbcc0326adde4835c388f2c1361a17b8089debbdf846401deca852a8191,0xa309c,0x311e20,
0x18085e,0x158f8a,0x980109cd50bda1c236e0ef61a1568afbcec0294f88f33a0a35dbbcaf0229eaef7ffa157555b2d3,0x97624,
0x26002115d8b7bffc556ebef42684ed085ecd308b22bbdf68147fc479c4428aa6ef32bd0b31a9a2ab2e315,0x9d250bdaa1160577bfc23550ef6905196dde64155defbcfe148ec479be85aab4211,0x158f8a,0x15636fbce8456d5defc271442f6e11b7077b20a5a223cd851aedde5a85aac191,
0x97624,0x980108aec5bdffc22e1aef79509d150bdab85557bef4020a47223ceb428aa6ef32ca1666a6855972d5,0x980115586fbd000293988f3c408d543bdb6028cb6ef33f09c9d0bdcf022daaef7ffa17655d62d3,0x18085e,
0x158f8a,0x98011569efbce68295b88f32f08a685bdffc229baef7fc0a395bbcac8272842f697a1556aac55532d5,0x97624,0x260022ab8df79f1422c5aef7838516edde6000a42e23cd60114d0b7bffc275c42f631d0aa9aab0aaa7315,
0x980109cf10bd7c0557bbef36d08af6bbdc10292a88f3080a365bbcadc226716f7ffa13b6b1454eb2d5,0x158f8a,0x98010a5d223cd40270842f6dd08a685bdffc5591bef3790a395bbcacc22b2aef7b8a1556aac55532d5,0x97624,
0x26002145bb77980022deaef742045342defff1556efbcf021493c479bd0273942f67550aa9aab0aaa7315,0x980108b5ebbdb105564bef34e0a365bbcae0226716f7ff0a51623cc9c271b42f630a13b6b1454eb2d5,0x158f8a,0xa4b5bbca7845495deffc26f642f7202adfdf79a808cac3bdaa8fb4111e646856aab4291,
0xaeb14,0x98004225716f7ffc272942f5ec47d5c88f2ee022d2aef6a3028fb6ef28d05586bef321e84cb6b355532a355,0x98011f5c223cda422caaef7ff09c290bdd5c291c6ef30315646fbce6423150ef73ca16d55b62d3,0x146132,
0x4c009054f5de19e0e25107bad84d8e85e48811b38778ed039ea75e53a427ad37a6b19a12dde33a4243b37bf04443efffa8cda067519d2db,0xa309c,0x19f48e,0x158f8a,
0x26002115d8b7bffc26f642f7600aaf77de72e08b3ebbdf1a1472b7797247d7788f391d0b31a9a2ab2e315,0x97624,0x45762defffc5543bef3d84145bb77997d08bf2bbdd468fa6b11e7888272542f6f2542cbda9a1aacbc393,0x980109c210bdaa07d4888f36620bc2bbdb78228616f7ff15532fbcdac28d96ef2eba14b6ad5552a2d5,
0x1300108aec5bdffe54a64479edca8956ef307952997de7b709c1d0bdcda4181577ba176b2fa2cc6a68aacb8c59802cc31b,0x980108cd43bdc9882deaef7ff2a3cdbbcc1ca97fbef3b609bad0bdf6ca97f88f3b6a17855de2d3,0x146132,0xb8b9ddeffc227916f084414c5778bf0d51dbbc3f84dd285e2aa221f455a8134089bb22888295,
0x18fe76,0xa309c,0x31b2a0,0x158f8a,
0x4c002113c8b78e50147a377884a1157d778d30138e2178b622e376e7bfff2a43a385a810281226fc694488357,0x97624,0x18085e,0x44f22deffc22c2aef72a13a7a17afd0a45e23cc98518adde5a85575bef3a14289abbaa88293,
0x44f22deffc555fbef3801499c479a309cb50bd8e8518adde5a822dbaef6ed4289abbaa88293,0x7d5088f2e6822d4aef673c273042f5b98557fbef31f0224816f7ffc28e66ef280684ac6b53d52b0353,0x13a121788385204dde1b6116c5778968b8afddeffe112c0b782f4ca9e8a3a80aa03b6ed050eb2d5,0x158f8a,
0x6521bbca4136ea17ba423100ef6d09b917de6608a76bbdfe68d8447986856aab211,0xaeb14,0xa459bbc9307d6c88f29b09c410bd62822ccaef6101563afbcb04221f16f7ffa1166ba754582d3,0x4c011f60223cd20526edde5e026f042f774415ed77bff08bec3bdd60ab357de6de859aacd293,
0xa309c,0x19f48e,0x158f8a,0x9801089e45bdffca8f36ef29c2a5fefbccd0a97f88f33409b7d0bdb8c82c6aef721a1446aef55102d5,
0x97624,0x4c0002113c8b78e77613872178bb5c0e6f1d7a0964386cd37a1568417a5778c1ce1469377892853b0ba39e0a80bfe812516ffffd44942459,0x2600952a111e614a950bef30a1378a17b19089205bdff905c55deca8a8e66ef2a14255ad52a55295,0x37ffd403100340010024b,
0x4da885efe2a3cdbbcbe54bfdf79d0a97f88f3a046361dee720b42bbdffb5cd172ae0c5c02e217
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified94 : check rules ![409500, 186300, 95400, 220500, 400000, 147600, 71550, 189000] tree94 = true := by decide +kernel

private lemma part94 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 186300, 95400, 220500, 400000, 147600, 71550, 189000] v) : False :=
  sound rules v hm tree94 _ hb verified94

set_option maxRecDepth 10000 in
private def tree95 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x68cd4,0x1754ea,
0x130000102f055fc7845a120c14fafe570240d43f5eb9905042ddeb20da08bdabbdffffe32af117a94774285588f5e160d1e8e9ce53d40668a861062ac20c4519,0x178d76,0x260020438bf7b4a4243029f6088481a87ed250a0a623db7232a7917b1a422fdaef7ff8178aafe44fa805d2aca80650db9a2faadb931b,0x130020438bf7b44817b0afe4081184d77bff8ca7845ec90120621fb640483853ec44141e447b7a5402e93fa805a1bd68bd56f42db,
0x1754ea,0x9800211d20b7b3a308bc2bbdfff84fc085ec20c0bdd57f1c6632af117a81f0a1ce23d6ab05082ddeaba68f474e0ba80c943021a1c1ab02039b,0x178d76,0x13002120894fb09047482decce1424447adb045ef5deffe05f0abf8e08507eddeb5032a7917a99d402e9bea808a184686f56122db,
0x2600211d20b7b4f027e542f62f850b711e8d308c0ebbdffe141fb77a240550ebef57f50c55a1ccac55315,0x68cd4,0x178d76,0x26002329f917b35408717ef6ea82e1ad3efff0f10ca7d8a40beeabf9090281088f7070481a87ed3bac61d288a1c2b46415c1c200231b,
0x130020a10b37905010e2fdede61412447b9b0481887edd21e1794fb2b8ca5845ed24218dd77bffd630e92fa1ce68c9573610012db,0x178d76,0x3c2529f64c5506bef2ec653f22f42408ca7ef68823a416f7ec430aaef7fc143f66f168282f88f6de87a69dd5e8257,0x980102329fbd9c03c1129f64208e905bdffc148166f17e0a10a23db94652c22f456153eafbcaa84316aef7aea1e469d8578f2d9,
0x17ec3a,0x68cd4,0x30f900,0x1754ea,
0x4fae85ec90ca7245eaa85034ddeb1850e511ec3017ccafe358461d5deff8481887ec851e8e9aea03a191590257,0x260021190d77bffc285b88f68f810a4cde3c6090310fda84120414fb3dc652922f5d50502901ec2ca805d339a806d0d5da07aad5e31b,0x1754ea,0x130008ca6e45ea998461b5defff8480c87ec7e817ccafe34d84fa285ecb605042ddeb0a050f111ec21d1e8e9a62a02fa18fd58fd359,
0x130008ca5045eb6e85040ddebe10480393ed090480c87ed1d050c111ecbc010a4cde3af846415defffd402e9b16a01da1a3d5a3a359,0x1754ea,0x98000423a416f6a93027b942f6839c5516bef546b02308aef7fffc289588f479f428416ef41302863546873f558d4f455,0x188346,
0xa1b223d2423a416f6b09f450bd985502bef5708c42bbdfc283f6ef45a196875641d3,0x11d20b7b6b8287e88f4bf84f7c85ed4f08c76bbdffe141fb77a37054f5bef57f50cc1a1dcacc0313,0x68cd4,0x188346,
0x130020438bf7b89886515deffe0a353379118ca3245ed9c120621fba68783853ed34141bc47bbed630e91da1e068cd577d10012db,0x9801052cd9bc35008717ef60110cd6bbdffc650522f2990a12623d9e8240c43f7571536efbd0b83c0829f6a0a1d968ae57642d9,0x980010a0f9bbd196c23a416f705c0a19a23d38e054eebef5c2e10cc2bbdfffc282f80f04750ff992fda3c0150566f0049a1a2f687a1568ba3d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified95 : check rules ![402372, 205650, 59625, 204750, 400000, 186300, 47700, 189000] tree95 = true := by decide +kernel

private lemma part95 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 59625, 204750, 400000, 186300, 47700, 189000] v) : False :=
  sound rules v hm tree95 _ hb verified95

set_option maxRecDepth 10000 in
private def tree96 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x68cd4,0x314340,
0x1754ea,0x980021413b7790ff08f9c5bc938850b711e47e00bc157f21900e7e1d7bfff0902ca7c950845e95de62928f475021a80f1412a1b7f1a92a139b,0x178d76,0x26002117dd77bffc23e716f6ca8505f11ee0209090a7d86832a5917b3a40bc557f2370110efded59a805d279a80650e01a3a2ae0231b,
0x26002329c917abe0241029f633017b0afe37d08f9c5bd86c1421447afd428266ef5ce0460f5defffa805d36fa80850c65a006ac6631b,0x1754ea,0x4c002120165f923c05e0abf9062141737790801430c47917a0e7b1d7bffe1179577982211e70b792af47a3a7dfa80f682476e179491e35b,0x178d76,
0x26002117d577bffc282c6ef5c90506b11ebae195248bd56411e70b7b090241e29f6180178aafe3a5a805d385a80950c31a0a2ac3031b,0x26002329b917ac100bd857f1bd8509111ebec08c1abbdffe1416377ae182404cbf6370479c2decb6a805d36da808d0c71a0aaac6e31b,0x314340,0x1754ea,
0x98002143cc47925902f755fc827039f875efffc28476ef22b811bc0b7960d09f510bc9fd845dd5de686e8f475021a80f141395b92ba939439b,0x26000022a8d5f7ab489828456ef434a5850c311e8ac1008c06bbdffffe11bc0b7b72570240529f626e950c4dd5a31694ac4dd2515,0x1754ea,0x143fc47920805eeabf8fea0e7b1d7bffe1427377911213e721793e211b10b7965c117657799e547a3a7dfa80f6826c6e68149af359,
0x178d76,0x2600205f12bf8db0285488f59f84fce97ec1e0a131bbd64c11b10b7b7dc22f4aef7ff8ca9245ea4da805d367a808d0c19a3b8ac1831b,0x1180577bfc5510bef55850cf11e8b09f4d0bd901426377a1c236216f7150c5a3cac4213,0x68cd4,
0x314340,0x178d76,0x26002140b447b9cc23e716f6d982fc0afe442194f08bdabc2188577bffc3c3d29f6450110efdee21aca5d251a1cfb47b15ce6200231b,0x4c0023294117b6d211f38b7b95e1e1494fb3c00a1633790fa218ed77bffe1415447bb700443bf7b8f1594ba445a1dc5a3df576e0400435b,
0x188342,0x178d76,0x4c0021186d77bffe329d117b6ae05ee2bf9160044ebf7b954121a94fb1fa140e447bafa11e70b7b9d75873a416a8026875f695055d7d35b,0x26002118cd77bffc242129f6650506111ef0a02275fbdca211e70b7bc04652722f6f281032cde434ac39d1daa80250f09a546af0a31b,
0x98004281788f69e054efbef3838431eaef7ffc3c3a29f6714089d7ef677423ce16f745c652922f36b0143766f11328775693455dd4359,0x188342,0x178d76,0x5508bef1cec283b88f6cac653c22f4e50083966f1a3c241d29f5b9008f27ef66402308aef7410237816f7ffe87456a7155d14357,
0x98001153f2fbd6380284e88f493308c56bbdfffc284a6ef48e208de05bdc25c240a29f64fda193f68c9c564fd3d5,0x98001194ac8bd53ac283688f6ee910c66bbdb510149566f1dd60f07ca7d6c6008f27ef68ec08de05bdfffc54f5bef16c1a1d1f6a7ba5747c3d9,0x17ec3a,0x68cd4,
0x314340,0x1754ea,0x2600041413b77901dc287e88f2371047ce2de497802f9ea3c7c260e791d7bfffc27cb42f25cb846195de5e19a3d1d3df3a80e6d04965b843ca496541b,0x188346,
0x13f2217b2a81012cde34e11f38b7b28046275deffe3293117ac90504cddeb94142ac47b0b5402e9a3a808a1946802564f2d9,0x1300211f38b7b45850cd11eca004293378d984fa085ed641413377af20ca2645eb561190577bffd402e98fa807a1a2680256892db,0x1754ea,0x130002144244791668505cdde3f5405f3d478f22846175de5d160e761d7bfff8479c2de4a7413e2a1792c9d1e8e9e35a80eba09106e2c2524423db,
0x188346,0x260021189577bffc080966f19e8ca4845eaff0a16e23d8321416377ae0023ce16f67804fbc85ecbba805d336a80850c9da0acac9a31b,0x3289117acb850d911ec8a04293378d585058ddebb2118fd77bff8479c2ded6613e5217b5d5402e988a808a1a2682d56872d9,0x314340,
0x1754ea,0x5517bef536c27ad42f69442306aef7ffc28476ef40c0237816f6f8c289b88f4732863168c8158c4353,0x2600021422b77a2b645503bef57398510711e94c108de05bdca6013e2a17b4b98231baef7fffd0cb85a3356acb84415,0x188346,
0x1754ea,0x512111e8a8284e6ef40411b10b7b8308be6bbdff8aa317dea4c27a742f683430da3c2b0b293,0x8c36bbdffc27bf42f6830a131bbd138236216f73615412fbd580287888f485a19068f7563f2d3,0x1754ea,
0x260021450c47a3e42305aef7ff8509cdde82a09e510bdb002a865f7a924236216f723d0c5da3d4ac5d315,0x26002118cd77bffc288988f4ae0a9f17deabd0a131bbd17a11b10b7ba9827ac42f6bfd0cb1a3ecacaf315,0x68cd4,0x188342,
0x188346,0x1300020431b37919d8464d5defffe11f38b7bd7c0ca2a45ee5321421447be7d8113afdee976120a14fb553d61ce8d6ba801ea1f3f6927357cfb3db,0x98004650222f3e6c08ac66f13942333aef7ffc23e716f7c88285488f70c027e730f6c4c54debef3480089d7ef674a87c66903d5f1a359,0x980044338aef7ffc23e716f7c88283d88f73c014c966f155c089d7ef6cb03c1629f6dc054d6bef33b4650422f41a287ed691315fb4359,
0x188342,0x188346,0x98004286088f4b982322aef7ffc284a6ef49cc237816f739854f0bef59ec27de42f67b2866a68cf559a9355,0x1439447a7054e3bef5985094dde9508de05bdd413e5217b58232faef7fd0d1a34ad0213,
0x260022199d77bffc3fe042f69a85090dde9ae08de05bdd822a6e5f7ae10285a88f4efd0d19a34ead1a315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified96 : check rules ![404748, 205650, 59625, 204750, 402372, 186300, 47700, 189000] tree96 = true := by decide +kernel

private lemma part96 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 59625, 204750, 402372, 186300, 47700, 189000] v) : False :=
  sound rules v hm tree96 _ hb verified96

set_option maxRecDepth 10000 in
private def tree97 : Tree := (decode 40 [
0x311e20,0x18085e,0x17ec3a,0x8017c,
0x1754ea,0x980045534bef5020234716f71cc28616ef3d6422eaaef7ffc27c142f6358289188f40da85f86925557de355,0x26000850f311e878827da42f637011a38b7ba6e0a179bbd0700aa417dea75422feaef7fff43105a4b42b105395,0x1754ea,
0x26002117d8b7be1027a142f65f05102dde774154f2fbd2fa14584479f8422e4aef7ffd0bd9a75aabd6315,0x26002144bc47a0e822fb16f7f7850fcdde7fe1549efbd3d013dda17b2ec22f8aef7ffd0c29a78eac28315,0x8017c,0x142e377a340286088f46c8468e2deedd15432fbd59e1e0394fb23c4311aef7ffd0c91a4caac8f313,
0x26002143db77a170287f88f433045f62defff0ff410bd9022a89df7a870430caef7d350c35a796ac34315,0x17ec3a,0x8017c,0x1754ea,
0x260021459447a2d8279a42f6b00468e2deeb30a185bbcfdc1181d77bffc551dbef501d0c55a4bcac55315,0x980042317aef7ffc5508bef5394234716f78a827b342f6ae8285e6ef43e4289b88f48ce86546936d594f355,0x1754ea,0x980115492fbd2ec22fb16f7ff09df10bdb5c28816ef3d80a33e23d0e422fdaef7faa18669e5561a2d5,
0x260021189577be1c28b888f44b845f62defff1543efbd33a13caa17b53c287e6ef402d0c35a796ac34315,0x8017c,0xa9e97deae8288388f4be142e377a4508d1c5bdef07f8e85ed6c432caef7ff4341a4fab3f293,0x26002143db77a1743fa942f683845f62defff10c9ebbde402a7d5f7a72028a088f45dd0c35a796ac34315,
0x18085e,0x17ec3a,0x8017c,0x314340,
0x1754ea,0x289788f40428676ef3cc231f16f76c5535bef4f027b442f64022e7aef7fe85f698157c253,0x9800428656ef414422fbaef7ffc287f88f4334231f16f7a385521bef528827ce42f6446861a69891586a355,0x1754ea,
0x98004289d88f3ff822e6aef7ffc230b16f79e827ae42f64d05537bef4e44286e6ef3c9685ef69af157be355,0x510b11e858286b6ef40c117d577bff08c2c5bdf484f9085ec945523bef51b430da6eab0c293,0x1754ea,0x45ae2deffc288e6ef3a21170d77bf109e550bd958aa7f7de92428bc88f3d742e9a8baae8293,
0x260008aa557de94fc22d716f7ffe1451c479f3d08bd6bbdebb04f5c85ec590288a6ef3cab42e89a8bcaae86395,0x8017c,0x178d76,0x9800428686ef45cc231f16f7c04550fbef55a43c0129f6330285a88f44b84307aef7ffe8633698ed58cc355,
0x28686ef46f05503bef55c8286c88f47404314aef7ffc231f16f7e383fd542f66d2864e699615937353,0x178d76,0x26002116b8b7bffc287988f3f08aa2d7de99810c06bbde3e1443b77a0083fca42f5fed0ba1a8bcaba1315,0x45ae2deffc288b88f4062187577bb715426fbd2d8510edde8003fb642f61f42e9a8baae8293,
0x17ec3a,0x8017c,0x314340,0x1754ea,
0x260021180577bffc28b888f453050cedde7de08c7c5bdec02a8f5f7a788278e42f6c050c49a62eac49315,0x28656ef4388231f16f7e602315aef7ffc5509bef529828a088f484427a742f6c02865069969593f353,0x1754ea,0x11858b7bec22ffaef7f8aa417de9c09e210bdb0145f447a24286e6ef3ed0c5a6eac4213,
0x260008aa177dea1a428a688f47081435b77a12b08c52bbdfa2046162defffc27a142f6b55431dda712ab1da395,0x1754ea,0x45ae2deffc288e6ef3a2117d577bd00a36e23cff8aa4f7de8d8277042f69b42e9a8baae8293,0x26000845ae2defffc5512bef48041188577bb580a229bbcf2a0518711e81e4278942f66d342e89a8bcaae86395,
0x8017c,0x188346,0x1434377a3c4321aef7f050fd11e93153dafbd54118f8b7bfc3fc142f6a50cda66acc213,0x1434377a3c288f88f4b0463e2deff0febd0bdb02a74df7a9c432faef7d50cda66acc213,
0x188346,0x260022a7e5f7a510431caef74e0513911e83608b5c5bdffe1fd1a17b1f828876ef401d0ba1a8bcaba1315,0x26002116b8b7bffc28ac88f42f8a9df7de91c0fe450bd97a1443b77a00c432aaef72dd0ba1a8bcaba1315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified97 : check rules ![404748, 205650, 71550, 204750, 400000, 186300, 59625, 189000] tree97 = true := by decide +kernel

private lemma part97 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 71550, 204750, 400000, 186300, 59625, 189000] v) : False :=
  sound rules v hm tree97 _ hb verified97

set_option maxRecDepth 10000 in
private def tree98 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x68cd4,0x30f900,
0x1754ea,0x130010a24e23da3c328a117ac1c2328aef7ff85034ddeb7d0222d9bc712120621fb5ac27b142f703d1e8e985d405686b6ad6b319,0xa1f223d4c82a715f7ae38281a6ef4ac046795defff09f250bdb02120621fb4fe86a0ad3f311,0x1754ea,
0x130004289988f682a120321fb5970222d9bc6fe84f5685ee2e828216ef5b3e1193d77bfff1944c8bd5e5d1e8e98175015686b32b597399,0xa081bbd28c120321fb4ec27c342f6d40a9c77deb8308ceebbdffe1441447a94a869ead3b311,0x1754ea,0x516b11e9a0c23a416f6e461191d77bfff153f6fbd51d04f2885ee06828416ef437943365a1e02b364393,
0x1979a6,0x260021447447a75023a416f6f38a9d37deaff0a0fdbbd20013d6217b724232aaef7ffd0cf5a1e4acf5315,0x980108e905bdc40279a42f72308cdebbdffc54dbbef57d0a0fdbbd24c289e88f517a1a5687b56952d5,0x68cd4,
0x1979a6,0x260044342aef7ff0a07dbbd3fc64f222f02a090310fdaac54cebef5cb0ff8917da84285a88f552a1ab680a56ab2d7,0x980115306fbd870286b88f5720a07dbbd4584350aef7ff0802abfdb643fca42f710a1b656d92d3,0x980010a0f9bbd34ec23a416f73e910d32bbdfffc3fbf42f70a615352fbd6fbc288788f53c0a1b02687e256c073d5,
0x17ec3a,0x68cd4,0x30f900,0x1754ea,
0xa2ca23d550a069bbd200902d0fdab15372fbd6209e390bdd008d0ebbdffa1ad5ab251,0x130010a27223d64a140d377a6a027a542f742046b15defff1531efbd71c1205a1fb6c686d8adb1313,0x1754ea,0xa2de23d5242342aef7ff15376fbd65828216ef48008016bfdad0278942f768a1ad56b42d1,
0xa28623d61028206ef4d109e7d0bdda42005aff6df15322fbd7502357aef7ffa1b856df2d1,0x1754ea,0x11d20b7b8c233faef7f84ee485ef01538efbd523e66c47a9028416ef4650d5a1ead4213,0xf96f11eac02354aef7fe11d20b7ba70a0fdbbd2c0a99d7deb10278942f7874369a202b68293,
0x68cd4,0x4c0000110db6bbdfffff8511711eb846c8281f6ef530a061fdc217bb8db2152cefbd8808a840155fee2c79e87163d2b8b1e7593,0x98004283e6ef507823a416f78043f9c42f7910436aaef7ffc54b8bef5c807ca088f59da86fe688295bf7355
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified98 : check rules ![402372, 205650, 59625, 220500, 400000, 186300, 47700, 204750] tree98 = true := by decide +kernel

private lemma part98 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![402372, 205650, 59625, 220500, 400000, 186300, 47700, 204750] v) : False :=
  sound rules v hm tree98 _ hb verified98

set_option maxRecDepth 10000 in
private def tree99 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x68cd4,0x314340,
0x1979a6,0x1754ea,0x130021447447b1d0504eddeb1e3288917aab846335deffe11f38b7b3984f4c85edcc0420b378c7d1e8e975a80ba19c680256712db,0x26002143bc47a82c54e4bef5bb047ce2ded0508cb6bbdffe13dea17b65c28266ef49950d01a006ad01315,
0x1754ea,0x1413b77ad342326aef7ff847ce2ded5a0222d9bc66e13ca217ba40289e88f6730c9fe45eadca3d1d2c5a80ad0d59a006ad57319,0x260021444447a99823e716f69d046755defff09ead0bdc241413377a55c54d7bef5b950d39a006ad36315,0x1979a6,
0x1754ea,0x26002144a447b1602317aef7ff8505cddeb0609e810bdbb211e70b7b4c8651022f54281082cde30fa3d1d2dca80b50cdda0b0acda31b,0x54e5bef5a8232caef7fc27b742f6d0282c6ef49023ce16f6a8287d88f4fe868682d59f253,0x1754ea,
0x260021452447b33464fe22f5598505cddeb370222d9bc65011e70b7b6b0278e42f7510464b5defffa3d1d2b8a80ad0d51a0b6ad5131b,0x98004288d88f52bc27a642f710c282c6ef4a5823ce16f6c6854d8bef5aa82339aef7ffe8699682d15a66355,0x314340,0x1754ea,
0xa2ea23d31c2321aef7ff0a11dbbd0bc237816f736153fefbd4e0278942f714a19a68cf56682d3,0x2600008466d5deffffc28a488f4fdea1422b77a3dc209e810bdc584046f02deecf8c54eabef572b34349b9a35152b49ba495,0x1979a6,0x1754ea,
0x1189577bffc5500bef5240509cdde84c08d885bdd0a1458c47a52c278342f6fe50c95a3e4ac93313,0x26002144d447a6d8279a42f70005098dde8e408d885bddd01193d77bffc54ebbef55ed0ce9a3feace9315,0x1754ea,0x260022a79df7a928284e6ef439046c42deec709dc90bdd041460447a68c2320aef7ffd0ccda3f6accc315,
0x28a988f5042335aef7fc54debef55c284c6ef484236216f790278942f74286969055a4253,0x68cd4,0x188342,0x1979a6,
0x9800211f38b7bfff0a19a23dd8f84faa85ee2b464ef22f45c011a0d77bf7b023d99bc5870113afded45c54d1bef2e0f43ff1a4332bfef399,0xa0adbbd3e4287688f56608f9c5bdb14234eaef7ff09f090bdc2054c3bef5eaa1b1680256c42d3,0x2600221aa577bffc3fd742f6ee847ce2deda40a18223d5d41415377a93054bcbef61350da1a006ada1315,0x188342,
0x1979a6,0x2600084f7085edea4233caef7ffe2a6b5f7ace50a129bbd30e046f02deeeb0288288f5121434fda357ab4fd395,0x8d2abbdffc289288f54109e990bdcd4284a6ef4d808de05bde5454c8bef59ba1af68d956bc2d3,0xa9837deb84287c88f54e1fdd217b8d10d42bbdff85090ddea04237816f7a34365a36ab64293,
0x17ec3a,0x68cd4,0x314340,0x1a6f76,
0x1754ea,0xa2ba23d4a0a09dbbd1b08ccebbdff08f9c5bda31537afbd5e09e0d0bdd2a1a55a3251,0x2a64df7adcc289788f563047ce2ded7309e690bdd261413377a6082348aef7ffd0d71a006ad70313,0x1754ea,
0x260021413b77a41823e716f6ab846835defff09dcd0bde2e2a68df7abdc28bc88f55750d55a006ad53315,0x260021453447ac9023e716f6d6846ad5defff0a099bbd3522a5e5f7adc8278942f78c50da9a008ada9315,0x1a6f76,0x1754ea,
0x260021417377a3482332aef7ff84efa85eea708f385bdade2a705f7ab6028b388f52050d15a0b2ad16315,0x144ec47aae02347aef7ff84f2885eea71532afbd6a41416377a5cc23ce16f6e3d0d6da0b8ad6c313,0x1754ea,0x980042340aef7ffc28c288f54f8282e6ef47cc276d42f796c23ce16f6d5454d2bef56b686a8682d95a9f355,
0x9800428ac88f58c82356aef7ffc54bdbef5aa4282c6ef4ce423ce16f7038278442f797286d5682ed5b53355,0x314340,0x1754ea,0x233daef7fc54e4bef540276742f79828476ef45c7cd088f51c237816f77686a68d55a8253,
0x1f2ea23d55c28456ef4ab1533efbd5ec277e42f79a08de05bde9c2352aef7ffa1b368db56cc2d3,0x1754ea,0x260008509cdde8b44233caef7ffe11b10b7bd301f34e23d4578a9cd7dea6c0276142f7a85434fda419ab4fd395,0x15342fbd5c3d0284c6ef4a9f608d885bdf68a07cbd88f5505209de10bdea16c2352aef7ffffa1b333690d5c56cccc4d3,
0x68cd4,0x188342,0x1a6f76,0x2600085056ddea21c23e716f6e501443447acc908d76bbdfff8a96b7debd6c27b142f749f43719a0072b71a395,
0x2600085056ddea49c23e716f701a2a53df7af4709e7d0bde340512d11eb954236baef7fff43801a0072b7ff395,0x260021440447aed023e716f70d87f6485eee60a0a9bbd54e21b8d77bffc54a0bef61350e19a008ae18315,0x188342,0x6ea34,
0x3e4fc47ace8283b6ef504846d15defff09e550bde6c2a5c5f7ae48237816f7dad0df5a384adf3313,0x2600211a48b7bffc7ca788f55a04f0e85eee6152eafbd5e81425377a6848366aef7bb50d75a516ad74315,0x10dbabbdfc3f9642f7915292fbd7028486ef5308de05bdf87c9188f5aa1c68e5701d3
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified99 : check rules ![404748, 205650, 59625, 220500, 402372, 186300, 47700, 204750] tree99 = true := by decide +kernel

private lemma part99 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 59625, 220500, 402372, 186300, 47700, 204750] v) : False :=
  sound rules v hm tree99 _ hb verified99

set_option maxRecDepth 10000 in
private def tree100 : Tree := (decode 40 [
0x311e20,0x19f48e,0x17ec3a,0x8017c,
0x1754ea,0x98004234716f799428616ef4190277742f7300231daef7ffc28d188f4ad85504bef50028660693955980355,0x9800428ba88f4e3854efbef53ac2333aef7ffc278f42f7310234716f7cf0285e6ef464a868d6941d5a34355,0x1754ea,
0x98011542efbd244275a42f71c08bec5bdffc2318aef7b40a205bbcf6028ed88f463a18669e5561a2d5,0x260021197577bbf822fb16f7ff84ee485edd60a1f9bbd00a146b447a3ac54f5bef4a4d0c35a796ac34315,0x8017c,0x1451c47a8c4285c6ef4b28468e2defff15366fbd5ca1fd1217b9b84348aef7fd50d6da526ad6c313,
0x26002145fc47a448287b6ef42f086895dee991537efbd2e4117d8b7bffc3f8542f6c650c35a796ac34315,0x17ec3a,0x1a6f76,0x8017c,
0x1754ea,0x980109d590bde60232baef7ff153a6fbd3f4234716f7bb0a185bbd0f47cdd88f4e9a19f693f567c2d5,0x98011534efbd4d8234716f7f008d06bbdffc285e6ef48a1f31e23d488276d42f798a1aa694756a92d5,0x26002119ed77bae422fb16f7ff85102dde7e41f3ba23d20813a8a17b98054f0bef485d0c35a796ac34315,
0x13aea17be58834faef7ec151b57dea5a2a16dbbd1d011a38b7bffca8da88f52d50d6da526ad6c313,0x8017c,0x98010a171bbd318234716f7ff152f6fbd5603f8042f77d1f2c223d508c761aef7c1a1ad694a56b52d5,0x3e60c47a54287b6ef44845f62deff1530afbd2a1fb2217b80c752aef72d0c5a78ac3213,
0x19f48e,0x17ec3a,0x8017c,0x314340,
0x1754ea,0x1433b77a098231f16f7f50aa0b7de9e30a35a23d29813b5a17ba24231baef7ffd0cb9a666acb8313,0xa195bbd110231f16f7ff09e0d0bdc6c2331aef7d20a30223d2fc54f0bef50ca199699b56642d3,0x1754ea,
0x98004230b16f7ffc5507bef4cc0231aaef7d9028dc88f4884286e6ef3f90276642f729a863b69c4958ed355,0x153c6fbd384286b6ef42508cc2bbde88230b16f7ff09df50bdbe828c588f49ca18f69c4563b2d3,0x1754ea,0x26002116b8b7bffc288e6ef3a504e9c85edbf1543afbd1223e7ac47a1202316aef75c50ba1a8bcaba1315,
0x45ae2deffc54f8bef45a1196577b940a229bbcf30f9bd11e868276642f6af42e9a8baae8293,0x8017c,0x1979a6,0xa1a1bbd1f8289f88f4c910cf6bbded4231f16f7ff0fe710bdba854dcbef529a199699b56642d3,
0xa2ba23d38028686ef47f08c7c5bdffc434caef7920fe2d0bdc2c54cebef513a199699b56642d3,0x1979a6,0x26002145dc47a21822d716f7ff886715dee1d1538afbd1e81443b77a00c3f7f42f67f50ba1a8bcaba1315,0x26002116b8b7bffc54d3bef4678868f5deddc0fdb90bda7e3e64447a2c028876ef404d0ba1a8bcaba1315,
0x17ec3a,0x1a6f76,0x8017c,0x1754ea,
0x9d2d0bde502329aef7e6153b2fbd35c231f16f7ff1f39223d328286e6ef428a199699b56642d3,0x1435b77a28233faef7a8463e2deff1535afbd3a13b1217bac7ccd88f4dd0cda66acc213,0x26002116b8b7bffc274642f6f0951e37de8912a215bbcf005478c47a2448339aef70cd0ba1a8bcaba1315,0x546d5f7a74231f16f7f950b6dde8720d26bbde4546d447a74275242f7850cda66acc213,
0x8017c,0x1434377a40231f16f7f98ec15deec1f2de23d3c2a5fdf7a803f7a42f72d0cda66acc213,0x98012a1fdbbd05822d716f7ff31d46bbdb643f5e42f6be2a30efbd1b8a8c388f46ea1746a2f55d02d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified100 : check rules ![404748, 205650, 71550, 220500, 400000, 186300, 59625, 204750] tree100 = true := by decide +kernel

private lemma part100 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 71550, 220500, 400000, 186300, 59625, 204750] v) : False :=
  sound rules v hm tree100 _ hb verified100

set_option maxRecDepth 10000 in
private def tree101 : Tree := (decode 40 [
0x17ec3a,0x68cd4,0x318d80,0x1754ea,
0x4c0021178d7797dc1433c47912013f3a5f920005e12bf8ffc141a377903411da8b792ee0e781d7bfff47a3a7b0a80fa823f6e32948fb35b,0x178d76,0x4c0020459bf78fb0120c14f8de211da8b7913e117cd77923e0e781d7bffe141e44790b205e2abf8feb500ba646a808a82166e8a5485935b,0x4c0021182d77963805ec2bf8f481427447905e1419b778fe6120194f912e11da8b7920c0e759d7bfff500ba785a80a282266e3c1489735b,
0x1754ea,0x4c002141d3778fe61436c4790ce1178577979413f0a1791da05e12bf8f9011ce0b793300e751d7bfff47a3a77da80fe82376e4f548dd35b,0x178d76,0x4c002117bd77916e1421447904a11ce0b7915e0464bf78f360e751d7bffe120914f8d3a05e2abf8f85500ba5f5a808a82096eacd482535b,
0x4c00205ec2bf8ee413f2a1790f0141cb778f8a142a447900011ce0b792460e729d7bffe1181d7795e7500ba754a80aa821c6e575487135b,0x318d80,0x1754ea,0x4c0021442c4791b605eeabf8f881175d77999a13e3a1793c6142a37790c411a60b796a80e781d7bfff47a3a7aea80fa82646e859499035b,
0x178d76,0x4c002142937790ba13f0a179266142dc4790e62ff152f8f7411a60b795a40e781d7bffe1179d779833500ba7aea80a682496e805492235b,0x26000850db11e8ad828526ef4360117fd77bfff09f350bd9390aa237deaa28234c16f745143115a489ab116395,0x1754ea,
0x119b0b796f0511711e458117557799484f8285e4e80e751d7bff850b4dde41c05ef2bf8f251e8e9dfa810a0976ea3525c2d9,0x178d76,0x13eda179244119b0b795ee2ff152f8f101430c479096117957797e80e751d7bffe142c377906d500ba77da80ae82416e9d94904359,0x98002119b0b795de09f190bc94d81054cde3d301ce53af7ffe142c377901208bfabbcb50050e711e423ea0174ea8a80a7411f9ba9e291f939b,
0x68cd4,0x318d80,0x178d76,0x62fbc,
0x260020bec2bf911c3c3629f64b8502711ee7205c4da7dffe11da8b7ba0408837ef7160ca7045ed7ead29d25aa1cfb4a655ce4200231b,0x260020bf32bf9138237d16f7ff81166fdee42194e08bdb881411c47bb183c2829f61c886235def92ad29d1bea1d9b510d5d8c200231b,0x62fbc,0x260021413c47bab0652522f6d38476a2deefd0220dfbdc34218fd77bffc140b66f2058784653ecd3ad29d227a1d6b4a755d58200231b,
0x51099bc4b8283688f68408df45bdffc652522f3c4022cdfbd8a8431daef7a2153defbcc183c1429f629a1d169f657442d7,0x178d76,0x188342,0x121494f8d0c0bdc57f1e5047382de43b02325fbc7c00e751d7bffc230baef2180505311e40bac39d2f7a804d040dbab6a40b319,
0x1300110c52bbdf563293117ba24281088f7b48786653ec5d08e705bdffe0464bf7bca8140466f22557c1e89d50f6da888af69319,0x188342,0x4c0002118bd778fd2211ce0b790e4c0464bf78ef080e729d7bfffe120b14f8ce3e141e4478fe4a040cb378f0835873a5d39a8044a81fc96eb42d47f2545b,0x98008a9cb7de44410c86bbde7211ce0b7bffc08c97ef6da0784053ec6c051359bc5f83289917a810282388f719d0f2da7f0af2e319,
0x318d80,0x178d76,0x6ea34,0x98008aa0d7de446050b99bc5a0046fbf7b01c430eaef703046982defff194e08bd1301419447b2a43c1929f58cd0dc9aa5aadc7319,
0x26002118f8b7bdc4430baef7ff8aa137deb0c0a10623d1a21428377a3d83c0a29f63b50c79a634ac76315,0x6ea34,0x9800811befdebc7194948bd1ee1422c47b2983c0629f578846982defff153eafbc754218dd77b554147366f17c50d91aa3ead91319,0x980108c7c5bdfb4285488f48e153f6fbd6584318aef7ff0a141bbd2243fde42f666a195699856552d5,
0x178d76,0x6ea34,0x98004430faef6e10233616f7ffc5508bef50a008f47ef51081cea3af54803c1629f575c143866f14f0283888f55da86b26eb495ac8359,0x98004430daef6228550bbef48b809197ef4ae8284888f50b43c0729f4f141cea3af59f0146766f1778230a16f7ffe86426f65d5908359,
0x6ea34,0x54fcbef4f98431caef688c233616f7ffc08f47ef4ec03c01cbf56141ce53af53e8147e66f15fc284b88f553e86956eab15a53357,0x260021feda17b2704319aef7d9050acdde8de08c285bdffe2a7fdf7ab84285a88f47450c71a71aac72315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified101 : check rules ![407124, 205650, 59625, 196875, 404748, 186300, 47700, 189000] tree101 = true := by decide +kernel

private lemma part101 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 59625, 196875, 404748, 186300, 47700, 189000] v) : False :=
  sound rules v hm tree101 _ hb verified101

set_option maxRecDepth 10000 in
private def tree102 : Tree := (decode 40 [
0x17ec3a,0x68cd4,0x318d80,0x1754ea,
0x98002118557796f60a22623c887017cf51e3b0027bf42f2540141a3778f8708ed45bc969839cc75efffe8f474eb8a80ef411ddb91ea91dd39b,0x62fbc,0x9800213eba179129020719bc7928463d5de5270286388f20ac11da8b791c707398ebdfff85046dde3d06a0174eb8a809f410e1b917a90df39b,0x1439447a5a8237d16f71f04f9085ed230a0cdbbd1942a7fdf7acc8231baef7ffd0cb9a30cacb8313,
0x1754ea,0x98002141d3778f380a23e23c85d017cf51e39742309aef2d540e701d7bfff09ee50bc93d047382de4c3e8f474e56a80f34119db98e2919c39b,0x188346,0x980020404b378e770a19a23c7fb85072dde3cd027d142f22740e701d7bfff08c42bbcaa6847382de48dea0174e56a80a5410d5b986290d439b,
0x130002141cb778eee010a4cde3d5a13df2179197047382de48f2118ed779390839b875efffe143c44790005402e9c29a80a0a086d6e69c521b33db,0x318d80,0x188346,0x1754ea,
0x4c002117bd77980e13d0a179418040db378f20142a377901211a60b7961e0e731d7bffe144b447915147a3a75ca80f282556e975495535b,0xa149bbd11c287e88f47e15416fbd54027b942f68908c2ebbdffc234c16f761a18f6927563b2d3,0x1754ea,0x260021453c47a3ac2304aef7ff850a8dde81d08d305bdd442a875f7a8b8278e42f6c950c59a490ac59315,
0x9800454f9bef550428526ef458c288f88f4a802318aef7ffc234c16f781827a742f6c6a8656692bd5957355,0x1754ea,0x4c0008466c2de266813cda17888d0b9814de95a20e701d7a010846075de28f2142d37787e4d1e8e8e5da8079a03f26ffff50fc93d9,0x188346,
0x98002119b0b795c60a21223c842046155de53181ce03af7ffe13d9a1792e60a161bbc7dc010d8cde404aa0174e56a80a5411e5bac4a91e639b,0x9800108c5ebbdfffc233616f7b2b09e850bdb3f028586ef452c0a25623d288454fabef541da1950695ed5653f3d5,0x68cd4,0x318d80,
0x188342,0x188346,0x980021192577bf44194488bd0e7010c6cde2920284888f6f860459bf7b3c008ed45bdfff8481053ecf8854ebbef2dd343d25a643abd26399,0x9800408ac66f162c27dc42f685c54dfbef275408b37ef668c23b516f7ffc2331aef798864ff22f47fc285a88f70b28797698e15e5d359,
0x98000414d566f1856c3c1029f67fac433aaef779b8284388f72b2008b37ef6b02c23b516f7fffc650122f4a88454d7bef2741287b22699aed5ec8a459,0x188346,0x188342,0x62fbc,
0x20b99bc3fc651122f37b153a6fbcdf82323aef7fa0a0fe23da58089a7ef62c08e705bdffc240229f673a1da698f57672d7,0x980109f6d0bd7542321aef706194448bd190086366f155153b2fbc83c284e88f67802325fbd7dc236616f7ffa1bd6a3d56f52d9,0x98008865d5dee740a0da23dc6011ce0b7bffc08c97ef6b60ca0045ea8a0f034a7d87c2a6c5f78de8149666f196d0ef1a7d4aef1319,0x188342,
0x62fbc,0xa9bb7de6309f590bda2327f1179dc285188f6b010f8cde2302269fbd8811ce0b7bfc2331aef7b50eda64aec217,0x1197577bfc286088f4f04f9085ed60a0e1bbd2e2a705f7ae0236616f77d0d1a3ead0213,0x98008a9977de2770ff850bd8681424447b920239c16f7ff81192fded40053819bc6de3276117ad24433baef6dcd0ec9a7c2aec8319,
0x318d80,0x188342,0x188346,0x9800454f1bef58dc286688f4b1c27d242f68b0234c16f795028506ef49502320aef7ffe8666692ed5999355,
0x50ef11e9b854e4bef58c1196d77bff09efd0bdb1846982def6428506ef4a94341a4d2b40293,0x54ddbef5b43fda42f6a44335aef7fc286088f4ec284e6ef4d4234c16f7c686969395a4253,0x188346,0x6ea34,
0xff5d0bd5e054efbef4df10ca6bbd924233616f7ff023d1fbd3a0285d88f56807380ebd56014c366f17da1a56ec456932d7,0x50d911e9143fc842f66c142b377a3710c9ebbded046142deffc54f2bef559431da71ab1c293,0x6ea34,0x98004233616f7ffc286f88f4f283fc342f6d404337aef7fd428476ef4bc054e3bef5b0a8693696c95a4d355,
0x260022a72df7aa183fb542f68e850acdde8e008c285bdffe143ec47a5184334aef796d0c71a71aac72315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified102 : check rules ![407124, 205650, 59625, 204750, 404748, 186300, 47700, 196875] tree102 = true := by decide +kernel

private lemma part102 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 59625, 204750, 404748, 186300, 47700, 196875] v) : False :=
  sound rules v hm tree102 _ hb verified102

set_option maxRecDepth 10000 in
private def tree103 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x31d7c0,0x178d76,
0x1300020496bf7869e8bfc54be03942e47dc7aded039c675e73ba2e59d3780490481653e1282117b57784dd52f5e8927a8044a034f6ffff50d3d3db,0x4c0008125afde1a7013efa1784a98be4f6fe16780e6f9d79da481054cde005a2e48dc7ad9652f5e893ea8044a034e6ffff50d383d9,0x1300022e59537801901282fde14782e475c780dc839ba75e02361180d77847f0b8abddefffe120294f8379d2f5e86eaa8036a02ca6f0fc50b293db,0x68cd4,
0x31d7c0,0x178d76,0x62fbc,0x9800211c18b790b30f0c0a7c6780503f11e3e881ce33af7ffe04593f78f2610c5abbc83002fbcafe3ab6b6b74bd5a07ecdd76947d10800e39b,
0x980022189d778f650a0be23c7d78469e2de48181ce33af7ffe1e1114f8c5602381fbc7790281ecde3b02b6b74b2ea07f2dde4d47d78800d39b,0x188342,0x120814f8c4011c18b7910214214478f7e0e6f9d7bffe04703f78e78118b5778f0a040cb378ea35873a584a804a81f06ed5d47bf359,0x9800211c18b7bfff0737cebd764086455deece83c1d29f61040a2c3378b7002381fbd7498505311ec24054e6bef5a3943af1ba9fabaf0399,
0x178d76,0x862f5de1430047b3f78675839ba75e717e2e55d3781198b91971eb3261e1694f842e56f6e87fca03456ffff50ceb1000a3d7,0x130002219257784e08b95b4de02f41e0d14f84ea028c6cde03762e475c7acfe011ecfde1a120e6c9d79d7156f6e8992a034e6ffff50d091000c3db,0x31d7c0,
0x178d76,0x188342,0x980020496bf78e990a13a23c7ea846095de36b41ce33af7ffe041cb378f6809018a7c5b8046402de4ed2b0e74a22a804340fd5bce728fd539b,0x92d7ef4dc3c1329f4c454f8bef4681ce33af674147166f1a8283588f524232016f7ac4311aef5d68646ffd58f257,
0x188342,0x496bf786f705500bef02b7039be75e6ad008c805bc037a2e48dc7b008427d942f0a97046235de156eac39d0f6fa8019d01d41bfffea1d40419,0x980082966cde388024b5fbd3462a765f7a36c284888f53107fca61e99a0737cebd9c2218ed77ace0232016f7cc50c79bffeac79319,0x9800022e59537805530f040a7c1da081282fde15d105c8eb8f05e080e6e9d781e3610c7ebbc247c8b8abddeffffeb7b743a4ea02fe6deea1d42f5508004949b,
0x17ec3a,0x31d7c0,0x188346,0x24b5fbc34d84f9685e13041cda3af3c962f995bf856b021b19bc0178b92771eb3b297af449ea80454069dbfffa869b397,
0x4c0008115ccde01300496bf7869b8be7b6fe14da2e4adc7ac59039ac75e7b8213dc21784da52f5e893da8044a034e6ffff50d373d9,0x13000409417ef09f42e2af77bfff09f150bc1c0846375de110297af4361a803540571bb96a8571395,0x68cd4,0x31d7c0,
0x188346,0x188342,0x4c00084fc885e14be0431b378116046475de14520e6d1d79e890b92771eb52404703f786a8561ce8a55a8022a03546ffff50d503d9,0x8e0c5bdffc14a166f18407368ebd75854d9bef58e02381fbd6b8283c88f60b0f028a7d7e8432faef708a1d06ea557402d7,
0x188342,0x4c000408ac66f0265846615de137617256e3d65a013e8217854bc1cd63af3e40011c0fde1aa5ac39d14ada8022501aa5bfffea1aa5419,0x98008867b5ded6408e0c5bdffe1427447b09c1cd63af5dd0a9997deaec02381fbd6681fef217aff814eb66f1a450e61bab0ae61319,0x13000021e01e5f83d2d811ecfde143942e59d37801058b92571e022560e6a1d7805e98b8abddeffffe219f57784944d6f6e879fda02cd56ef47550b0f41000984db,
0x31d7c0,0x188346,0x188342,0x2600020496bf786f98231eaef0a798a9e77de056b09f190bc2b1a0e6d1d79b4ac5c93b8f5ee6046402de01a5ac39d0f67a8019501d39bfffea1d3841b,
0x24b5fbd2c0432baef5351537efbd0e01cda3af67908c805bde78285a88f5270ff510bd31c14f566f1dea1866fff56182d7,0x188342,0x1300020496bf786fe8a9cf7de056c1195d7785210b92b71ebbc80e6b1d79bd104f6685e15fa11900b78064561ce87b2a8019a03a76ffff50e9e3db,0x10ce2bbc9a8092d7ef2300a1ae23c6545c95b8f53207358ebcc503fc142f23108c805bc9f454d2bef1f0a0b16fff52c42d7,
0x4c000204a0bf784fa4219d577841781fe8a178375a2e2af77bffff5bdba1b0aa02c0dbb97050ae1440022455
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified103 : check rules ![409500, 205650, 59625, 204750, 407124, 186300, 47700, 189000] tree103 = true := by decide +kernel

private lemma part103 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 59625, 204750, 407124, 186300, 47700, 189000] v) : False :=
  sound rules v hm tree103 _ hb verified103

set_option maxRecDepth 10000 in
private def tree104 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x8017c,0x318d80,
0x1754ea,0x9800428a488f3fb428746ef3c3c5538bef4d6822f716f7cf427a842f655422e5aef7ffe85ed69e1d57b6355,0x178d76,0x26002143cc47a0805524bef50b850e2dde80d08bdc5bdf921176d77bffc27c142f63c50bfda79cabfb315,
0x98010a22e23d0d028716ef41408bdc5bdffc27ae42f67108be6bbdfe85518bef506a18469ed56122d5,0x1754ea,0x143d377910e09e850bcad4839d475efffc22e416f36641455447920b08b92bbcd020106ecde3f668f474efaa80ff41421bc0ba9420399,0x178d76,
0xa20223cffc5526bef4ef0a1ddbbcfd022ecaef7e908b905bdffc27bb42f632a17b6a1455eb2d3,0x260022a8d5f7a6d827a842f652850eedde7ea08b905bdffe1448c47a0a022f8aef7c9d0bd9a852abd6315,0x1754ea,0x22deaef78505542bef444c289a6ef36bc278842f61b022b216f7ffc28c888f39e685856a7ad5614353,
0x178d76,0x8b9abbdd828976ef39154b6fbd18289e88f3a08ac85bdfc27a242f5ea166a75581d3,0x9e3d0bd805521bef450a25dbbce422b216f7f0a2be23cec22f3aef74a166a75581d3,0x8017c,
0x318d80,0x178d76,0x260008aa217dea674286088f4306117b8b7bfff10c26bbdf41850dcdde88283fe342f61a343095a7b62b093395,0x26000850e511e88c022f716f7ffe218ad77bd9015412fbd477850dcdde88243fcf42f63a543095a7b62b093395,
0x188342,0x178d76,0x980042300aef7b5028746ef4220286688f411827d542f608c5511bef506822e416f7ffe85eb6a14957ad355,0x9800428746ef421c5505bef4f1427c142f628c22e416f7ffc287888f4268230caef796e85eb6a14957ad355,
0x26000850e4dde87e04317aef77be1430447a14b0ff810bd7de8a9fb7dea12822e416f7fff42f5da8522af5b395,0x188342,0x178d76,0x8beebbdcc288588f3b0a24dbbcf022b216f7f15462fbd1c27bb42f5ca166a75581d3,
0xa25e23cf027a842f5e15432fbd1828936ef3c08c22bbdc422b216f7fa166a75581d3,0x287e88f3cc8288f6ef3dfc3fc442f5b9c22b216f7ffc5504bef47c84311aef708285856a7ad5614353,0x17ec3a,0x8017c,
0x318d80,0x1754ea,0x28c488f43c28746ef3d822f716f7fc5521bef4c8278242f6c022feaef7ea86169ed584253,0x188346,
0x98010a27223d12428716ef41409e6d0bda4c22f716f7ff08c1abbdf5c550cbef4f1a18469ed56122d5,0x98010a2b223d1745500bef4dc0a1c5bbd04c22f716f7ff08c4ebbded8278942f6b5a18469ed56122d5,0x1754ea,0x4c0010a1e9bbc413839c075e7fd05cc5a6f48ac13be217892408b905bc582045fb5de2aa28f474728a807940829bfffa8827399,
0x188346,0x260021182d77bd4028a288f42884f2a85ece90a1ddbbcfd211720b7bffc550ebef4c650bd9a852abd6315,0x260021189577bc3c28b288f43e050eedde7ea09e0d0bda562a80df7a58c22e416f7ffd0bd9a852abd6315,0x1754ea,
0x98004552abef41f8289a6ef36bc276442f65bc28e788f3c3822b216f7ffc22f8aef743685856a7ad5614355,0x188346,0x1180577b9428bf88f3c8aa2b7de8709df50bd8a144bb779cc22b216f7fd0b1a9eab0213,0x1186d77b845508bef428519f11e7b0a25dbbce611590b7bfc276b42f64d0b1a9eab0213,
0x8017c,0x318d80,0x188346,0x260008510911e8b9422f716f7ffe2191d77bc7d153defbd41c850dcdde88203fbb42f65bb43095a7b62b093395,
0x289488f4704330aef76c3fa942f67822f716f7fc54eabef4f0286e6ef44286169ed584253,0x188342,0x188346,0x9800454f9bef4db42319aef777028746ef4204288a88f43b427ad42f64a422e416f7ffe85eb6a14957ad355,
0xa26a23d14428746ef42109e6d0bd9a42327aef75508b905bdffc54ebbef4c6a17b6a1455eb2d3,0x26000850e4dde87c4288388f45362a725f7a6f410ccabbdcf287f7085ec6fc22e416f7fff42f5da8522af5b395,0x188342,0x188346,
0x260021453c479ee8279542f60485126dde78b08c56bbdbfa11590b7bffc54ffbef451d0b09a9eaab0a315,0x26002145bc479f802323aef6df85126dde78b09e0d0bd88e2a795f7a1f422b216f7ffd0b09a9eaab0a315,0x1447b779ec432daef6c0a9d57de8a08ac85bdfe14504479f83f9d42f5f50b1a9eab0213
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified104 : check rules ![407124, 205650, 71550, 204750, 404748, 186300, 59625, 189000] tree104 = true := by decide +kernel

private lemma part104 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 71550, 204750, 404748, 186300, 59625, 189000] v) : False :=
  sound rules v hm tree104 _ hb verified104

set_option maxRecDepth 10000 in
private def tree105 : Tree := (decode 40 [
0x18085e,0x17ec3a,0x31d7c0,0x178d76,
0x4c00084f6a85e0ffe1175577839f0b91f71eb65e0e719d79cb881344fde1a140449b37811852f5e8797a8038a03436ffff50d0a3d9,0x4c000408ca66f025f845ef5de0dc709e850bc20bc0e6f9d79d49c09a27ef0d100b92371eb42ca5ebd0f34a8038d01a21bfffea1a20419,0x13000409b27ef09f413d721782fe08bdabbc1db8b8abddefffe97af42d1a802d40571bbdea8571395,0x8017c,
0x31d7c0,0x178d76,0x188342,0x980022e5bd379f040a1b623c58a839c675e640427ce42f1e72117f577935c08b405bce3d8aa277de367c096d7ef1f1b41481bfffa9481399,
0x1feea17ae854febef4e850a911e800a1ddbbd0a2185d77bb022d016f7fd0b9a8eab8213,0x188342,0x2a835f7a60287e88f40050f4dde8009ee90bd801185d77bb022d016f7fd0b9a8eab8213,0x1433447a0828776ef42886315dee80ff250bd7a2a795f7a6822d016f7fd0b9a8eab8213,
0x1300010ff690bc18ea04bfbf784fa4431aaef07bc8b8abddeffffadedd0c49a02c03777d142b842000f415,0x31d7c0,0x178d76,0x980008aa357de27e70fef50bc5bf82e47dc7a9f981ce33af2d528860d5de346b02689fbc627411470b78f828288c88f0ea9504095bfffea4095419,
0x980010a27623c3bcc550dbef13a110c4ebbc66d01cdf3af2e370fea90bc5db809a27ef18a808a385bc7bbc5c91b8f5322a08126ffff520493d9,0x4c00081364fde13e8218a577839307f7485e0bd02e2af77bfffd6f6e85a2a02bf6ef7b50ae1100073d5,0x17ec3a,0x31d7c0,
0x188346,0x4c00084f1e85e10ac1182577833f039b475e77ba04d13f786868b92771eb18e0480b37814ad2f5e8798a8038a03436ffff50d0d3d9,0x2a8fdf781705c95b8f5c9039ac75e6db09df50bc27a04d13f786e422d016f012846235de115a5ebd0bfa803501d5bffea1d4319,0x13000409b27ef09f41188577839817157bbdfff84f1285e0c7697af42d1a802d40571bbdea8571395,
0x8017c,0x31d7c0,0x188346,0x188342,
0x980021448447898108c62bbc7e7039b475e5f405c93b8f52ce11680b79162153eafbc60584f4e85e3960096d7ef1c734129dbfffa929a399,0x2a72df7a60287788f428864d5dee40fed50bd82143bb77a1422d016f7fd0b9a8eab8213,0x188342,0x11935778f7d17256e3d47c04f2a85e3a6c1cd63af308e2a76df78bd808b405bc8ab8514111e26b4096d7ef1c7941299bfffa9297397,
0x1444447a203fa342f62850eedde8508b405bdfe2a6bdf7a544334aef7050b9a8eab8213,0x13000110cd6bbc1dec04bfbf784fa43fb242f067e0b8abddeffffadedd0c49a02c03777d142b842000f415,0x31d7c0,0x188346,
0x980010a2b623c3ccc4321aef192315402fbc4d203f9742f17d707368ebcbd0809a27ef18a608a385bc7b245c93b8f522aa080e6ffff520363d9,0x17256e3d453c54f3bef12f707358ebcc0b43f8542f184b02689fbc62a8228e16f1eb50a2f623c3de4432faef18a4a080d6ffff520333d7,0x130001026c9fbc27d21fca217831344331aef06e58b8abddeffffadedd0b45a02bfb77be142b842000e415
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified105 : check rules ![409500, 205650, 71550, 204750, 407124, 186300, 59625, 189000] tree105 = true := by decide +kernel

private lemma part105 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 71550, 204750, 407124, 186300, 59625, 189000] v) : False :=
  sound rules v hm tree105 _ hb verified105

set_option maxRecDepth 10000 in
private def tree106 : Tree := (decode 40 [
0x17ec3a,0x68cd4,0x318d80,0x1979a6,
0x1754ea,0x4c002144d44790ca13cd217930e0e6f1d7bffe141a3778efc11da8b79284118b57794fe0420b378f3347a3a71aa80ea82326e57548c935b,0x260000846575deffffc288388f4f78013d9217b6dde0a0cdbbd23140476a2dedac5c54e6bef59afb433e75a1650ab3e76495,0x1754ea,
0x119257792f028a988f21681116cde40807364ebdffe141a3778ea423b516f24d04f1285e4d3a3d1d379a80e50461b984a45e319,0x512711ea4802338aef7ffe13d0217b8d30a0cdbbd27b8a9b37deb33423b516f6f23434bda16aab4bc393,0x1754ea,0x4c0004283a6ef0f51046475de262609e510bc42e211ce0b78849c1cd83af42cb8b9854de94bea3d1d1cdba807a501ea1bfffea1ea2419,
0x1979a6,0x62fbc,0x26002143d447a7f854e4bef5ae847382dee060a0a5bbd24c13d6217b724232aaef7ffd0cf5a222acf5315,0x260022a73df7ac38288888f4eb85072dde90408c9ebbdffe11b30b7bb58279d42f6fad0ce9a3dcace9315,
0x62fbc,0x260021445447a960279a42f7238466f5defff08e705bdc7e1414b77a53054d7bef5add0d2da22aad2a315,0x289888f5182335aef7fc54dabef58428396ef494278c42f738236616f78a86968fd5a4253,0x318d80,
0x1979a6,0x1754ea,0x145b447a4fc277d42f708050a8dde84215406fbd45c11a60b7bb842311aef7ffd0c91a4a4ac8f313,0x98004289f88f4d4828526ef46cc54ecbef55102326aef7ffc279542f7080234c16f7a3a86726931159ca355,
0x1754ea,0x153d2fbd45c28546ef43408c7ebbdffc276c42f74b08d305bde4828c588f4cba199692e56642d3,0xa149bbd1fc54dfbef55009e0d0bdd2c234c16f7c50a2be23d4042334aef7ffa1a46936568f2d3,0x1754ea,
0x4c0008b98f4de90a8119b0b7899f039b075e854613bba1788ea8463b5de27b0142d37787e8d1e8e8e65a807aa03f46ffff50fd13d9,0x1979a6,0x9800108cd85bdf564278f42f711a0a161bbd19a054edbef54270a29623d33982325aef7fffa19c269650567093d5,0x9800108ccebbdfffc233616f7f870a161bbd1e88277e42f754215382fbd50bc28b488f4faba1a35696b3568d43d5,
0x68cd4,0x318d80,0x188342,0x1979a6,
0x260008467f5defffc286b88f52e013e4a17b6e208ed45bdc0505062dde9ba454d2bef5daf43531a16e2b52e395,0x26000850f911eabd827b742f71ba11da8b7b8fc0a0c5bbd3c98a9897debb3c234daef7fff43615a1742b614395,0x286588f56c28306ef5203fd142f6f854bdbef60423b516f72c4355aef7fe86d685d5b4253,0x1979a6,
0x188342,0x62fbc,0x2a685f7af4286388f5304f8685edc08e705bdca1414377a70233eaef7fd0d5a22ad4213,0x2a69df7ae2c287188f52284f6a85edf508cf2bbdffe141c377a698236616f79cd0d41a3f6ad3f313,
0x26002141b377a8e84349aef7ff87f9c85edd008e705bdd1e2a5f5f7afc8285a88f55150d75a236ad74315,0x188342,0x62fbc,0x26002143a447ab2c234caef7ff847382dee9c1530efbd7b41414377a7c027b142f724d0d81a238ad80315,
0x8d2abbdffc54c5bef5c409e8d0bdcec28386ef4e808d985bdef4288288f552a1af690256bc2d3,0x260021435c47ac1028366ef53307f7885ee4e08e705bdd9a2a585f7afc04357aef7ffd0dada240adad315,0x318d80,0x188342,
0x1979a6,0x1444447a858233baef7ff846982defad1535efbd6321428377a5e427ac42f709d0d3da4e4ad3b313,0x98004289888f53a054c9bef58c0279a42f74bc2349aef7ffc234c16f7f8828506ef4d1686ba693e55ae9355,0xa20623d5084351aef7f30a139bbd3e054c2bef5af0fed10bdc78234c16f7ffa1b0693f56c02d3,
0x1979a6,0x6ea34,0x9800454d5bef5990233616f7ffc287f88f50bc28476ef4be04345aef7db03fb142f6f568693696c95a4d355,0x260021447447a5cc28566ef46f846142defff15362fbd4ae1fd1217b5884343aef773d0c71a71aac72315,
0x6ea34,0x8cd85bdffc289088f5230fe7d0bdc5c4353aef7b90a11dbbd2f054c8bef57fa1a5696c56932d3,0x2600221a8d77baa43f9142f6d08a9957dea290a159bbd1be11850b7bffc289e88f4d0d0c71a71aac72315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified106 : check rules ![407124, 205650, 59625, 212625, 404748, 186300, 47700, 204750] tree106 = true := by decide +kernel

private lemma part106 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 59625, 212625, 404748, 186300, 47700, 204750] v) : False :=
  sound rules v hm tree106 _ hb verified106

set_option maxRecDepth 10000 in
private def tree107 : Tree := (decode 40 [
0x17ec3a,0x68cd4,0x318d80,0x1a6f76,
0x1754ea,0x260002046a337914c81cd53af7fff85068dde398508ed45bc934e1198d7790e64277842f275b0517311e42e8a3d1d3687a80dd5045e5b9a74a45e541b,0x1451447aa90278f42f75b85066dde96508d1abbdffe11da8b7b88054ccbef59a50d69a170ad68313,0x1754ea,
0x4c00042340aef129c85068dde1ef808ed45bc414413b421788e101cd13af463d0b99b4de8f37a3d1d1d5ca8077501ef9bfffea1ef8419,0x2600021419b77a64d423b516f730d04efc85ef4411f2c223d60e411aad77bfffc54bebef59bfd0da5da1778ada5d415,0x1754ea,0x4c00041cd03af45608e1934de8f960a0e9bbc3d46119fd7789378239c16f109404ee485e22bca3d1d1cdca807a501ea5bfffea1ea3419,
0x1a6f76,0x9800020e681d79e7190a0e5bbc3fe0847382de034e85c9fb8f5eb5c11a2d77887a615336fbc0c0c04f1285e24a7ea01746551a804834084b1bffffa884b149b,0x62fbc,0x515311eb182354aef7fe11ce0b7baf09de50bdea05052dde99c54bcbef5ad4369a242b68293,
0x26002141cb77a61454bfbef58c8f96711eaef08d985bdf4213b5a17be282352aef7ffd0d99a410ad99315,0x318d80,0x1a6f76,0x1754ea,
0x26002146a447a7b054e7bef515846595defff0a151bbd11211a60b7bd90275c42f78d50cfda4ceacfd315,0x980042342aef7ffc28526ef4938277342f78e054d1bef54f8234c16f7e7828be88f52fe86ac693bd5aaf355,0x1754ea,0x13a6217be854d9bef52050a8dde8c08ceebbdfe11a60b7be87cd688f51d0d5a4ead3213,
0x260021429377a57c2351aef7f384ec685ef9208d305bdffe3e60447aa9854c3bef55850d81a4fead80315,0x1754ea,0x4c00107340ebd12584eac85e24b8233616f13123865d37a3230a169bbc3eb906735de26028f474722a8079407d9bfffa87d7399,0x6ea34,
0x1f2ee23d49828496ef48408cd85bdffc834faef7c31533efbd520276d42f77fa1a5696c56932d3,0x2600213afa17b9b08347aef76a850b0dde88108c285bdffe2a695f7a7447cc388f4d1d0c71a71aac72315,0x68cd4,0x318d80,
0x188342,0x1a6f76,0x260008a96d7debb18235baef7ffe13d2a17baec08ed45bdcf685062ddea0ec288c88f58fb436f9a17a2b6f9395,0x260008f93511eb83c236aaef7ffe13ca217bd1008ed45bdd7805062ddea3e454a8bef5dab437f1a1812b7ef395,
0x1f21223d75428306ef5520feb50bde0454a1bef60908ed45bddc44373aef7ffa1c4686157102d3,0x1a6f76,0x188342,0x62fbc,
0x260021442447acb427a042f765047382deeda152d6fbd7b011ad577bffc28286ef50dd0db9a242adba315,0x260022a5bdf7ae302359aef7ff84f2485ef000a0e1bbd3fe11b30b7bf08289188f584d0db5a418adb5315,0x2a515f7afc4287b88f5b48506cddea940fea90bddac11ce0b7bc404366aef7ffd0deda24aadeb313,0x188342,
0x62fbc,0x260021449c47ae4c278f42f7aa0a94f7debda08e705bde3a11b4d77bffc28286ef524d0df9a24cadf7315,0x98011f27623d6c854a9bef5c708da2bbdfe828386ef51609e050bdf04236616f7ffa1bd690a56f52d5,0x1524efbd7f428366ef5660fe650bdebc239c16f7a91f21e23d7a04375aef7ffa1c5689557142d3,
0x188342,0x6ea34,0x1a6f76,0x26002144fc47aafc28476ef4dd0a9757deb1a08d305bdffe13c4a17bbac2357aef7e550d81a4fead80315,
0x2600211b3d77be0054abbef5800508edde9d109de50bde6011a60b7bffc7ca588f57650d81a4fead80315,0x1f2b623d424231f16f7ff20d82bbdd9428566ef48e09ded0bdcb054bcbef520a199699b56642d3,0x3e4bc47ab5243f9142f76530a94d7deb06730dbebbdeb9c142a377a8274234c16f7fffd0d811a4fdead810413
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified107 : check rules ![407124, 205650, 59625, 220500, 404748, 186300, 47700, 212625] tree107 = true := by decide +kernel

private lemma part107 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![407124, 205650, 59625, 220500, 404748, 186300, 47700, 212625] v) : False :=
  sound rules v hm tree107 _ hb verified107

set_option maxRecDepth 10000 in
private def tree108 : Tree := (decode 40 [
0x19f48e,0x17ec3a,0x31d7c0,0x1979a6,
0x4c0008125afde1a6e2fa4dbf84f884f4c85e13c82e4bdc7abc2839a475e7ddc0478337807052f5e893da8044a034e6ffff50d373d9,0x4c0004092d7ef0d350b93371eaca617d56dfc259a0499337809b4279442f0a140399c75e803aa5ebd1277a8044d01a6dbfffea1a6a419,0x1300042336aef083a04a0bf784fa09e810bc1d20b8abddefffe97af4361a803540571bb96a8571395,0x68cd4,
0x31d7c0,0x1979a6,0x188342,0x130002119ed7785ae847062de014813df21786080b92f71ebb6e2a6a5f7815b011c0fde1c4e0e691d79c9b561ce88d8a801da03ae6ffff50eba3db,
0x98004286088f2728238316f3558434baef38e45c97b8f54003fcb42f335c54bfbef2e1c08e07ef30141cd23af334a83ca6fffd4f29359,0x188342,0x1300022e4cdc7ae540a98d7de056811c18b7804c046975de163a0e671d79d25011c0fde1c5a13d62178623561ce88d5a801da03ae6ffff50eb63db,0x2e4cdc7a9810d66bbcdf050e111e4f8238316f3522a58df796a0fee50bcd08399c75e68808e07ef30141e5bffa9e4297,
0x1300004435baef08bd01fe421783e09023d9fbc27d20b8abddeffffeb7b743c0da02c1cddb3a142b8508004b495,0x31d7c0,0x1979a6,0x188342,
0x1300020496bf7870304f4285e165e2e4bdc7ae6e8a9b37de056811900b7805e039a475e7162119cd778503d61ce87afa8019a03a76ffff50e9c3db,0x98004092d7ef2308287c88f19d04347aef25e03fae42f23bc5c97b8f524054c4bef1e74232016f27b81cd23af323682c36fffd4b0d359,0x13000022a65df7815930125afde1c18c2e4cdc7ade8e87f3885e1670a0e671d79ce19086ab5de1344a11900b780579d6d6e87abaa03af16fffff50e98910008f4db,0x4c000204a0bf784fa41fd5a17839962e2af77bfffe21abd7783f415bdba1b0aa02c0dbb97050ae1440022455,
0x31d7c0,0x17ec3a,0x68cd4,0x4c0008e1894de8b1c11c18b78795046a75de18dc0e651d7a1be811c0fde1b4413c221785e0d2f5e8a94a804ea03686ffff50da23d9,
0x4c001024b5fbc3598e18d4de8758834caef0b1813b3a17856007328ebd095846402de218297af44afa8047406b5bfffa86b3399,0x68cd4,0x1a6f76,0x188342,
0x2600022e4e5c7adb94238316f008f04f3485e191a152e2fbc0ae811ad577857241cca3af3b9b011c0fde1c88ac39d11b1a801d501d89bfffea1d8941b,0x980045c9cb8f51f8288188f28a0238316f354c4368aef36f454a3bef2cac1cca3af356c08e07ef302c3fa742f356283cb6fffd4f2d359,0x188342,0x2e4f5c7ad2847062de0100e631d79e5811c0fde1c811b4d778550a9557de05613c4a17866561ce88da802a03b6fff50ec2d9,
0x980022e4f5c7a88310ddebbcd60847062de69947c8a88f28fa1fcb2179af307318ebcd9c0a9297de57a808e07ef301f41e21bfffa9e21399,0x188342,0x4c0001024b5fbc359a0e18d4de875b48362aef0ad1013bf217853d207328ebd095a046402de21806b0e744aefa801ed406b35bffffa86b34499,0x9800263b7577952c024b5fbc99e0f93511e3f9070c6a6f3a7c2a53df790240fe2d0bca3f0399475e72a4232016f3cf341861bfffa9861399,
0x9800022e4d5c7a4c7107314ebce6000b8abdde121486f57cff0e1234060c5bffffa860c4491
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified108 : check rules ![409500, 205650, 59625, 220500, 407124, 186300, 47700, 204750] tree108 = true := by decide +kernel

private lemma part108 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 59625, 220500, 407124, 186300, 47700, 204750] v) : False :=
  sound rules v hm tree108 _ hb verified108

set_option maxRecDepth 10000 in
private def tree109 : Tree := (decode 40 [
0x31b2a0,0x19f48e,0x17ec3a,0x8017c,
0x318d80,0x1754ea,0x2600084ec085ee0e02319aef7a82143a3779ed615422fbd284845ee2defffc28e288f467143095a7b62b093395,0x1979a6,
0x980108c86bbde5028716ef41408bdc5bdffc277742f6d80a2f223d1d054f2bef4c5a18469ed56122d5,0x260021465c47a44c54e5bef4b0850e2dde82708bdc5bdffe13b3a17b7c0232faef77350c25a7b6ac24315,0x1754ea,0x4c00084eb485e2626143d377882f046315de29540e6c1d7a143045c82de2c3c2e66d37a30c51e8e8e5ea8079a04176ffff5105e3d9,
0x1979a6,0x260022a7a5f7a4e828c188f452850eedde7eb09dc90bdad811720b7bffc2320aef76650bd9a852abd6315,0x260021197577ba2c28776ef3f6051a111e8cf08b905bdffe2a735f7a440276142f6d7d0bd9a852abd6315,0x1754ea,
0x260021189d77b818289a6ef3718f9f911e7ca15446fbd00811590b7bffc274342f69c50b09a9eaab0a315,0x980004275a42f66efc7ce588f3f59c28976ef3987c22b216f7fffc54fabef41200232aaef6d096858526a7ae156147455,0x8017c,0x318d80,
0x188342,0x1979a6,0x26002119b577bb1454ddbef4db04f1e85ed5408bdc5bdffe1452c47a43c286e6ef44050c25a7b6ac24315,0x26002117b8b7bffc54cfbef4c584efc85ed9508d16bbdd02145a447a4ec286e6ef440d0c25a7b6ac24315,
0x26002144ec47a50822f716f7ff850d8dde8c00fe5d0bda6c2a63df7a6f8434daef72f50c25a7b6ac24315,0x188342,0x1979a6,0x980042335aef735c28746ef421454debef4b1422e416f7ffc28aa88f4660278942f68aa85eb6a14957ad355,
0xa2ea23d1ec28746ef42015342fbd26c2344aef71409de10bdaa822e416f7ffa17b6a1455eb2d3,0x26000850e4dde87e428a388f47ec21a7d77b7e90fe510bd9d9845c82defffc54c8bef4b3f42f5da8522af5b395,0x188342,0x1979a6,
0x9800454e4bef42a828936ef3c54277242f642028c788f40402331aef6c1822b216f7ffe85856a7ad5614355,0x11a0577b4c28936ef3c8f99d11e821535afbd0611590b7bfc276142f65d0b1a9eab0213,0x7cb788f4180288f6ef3e70434baef68c054cebef436422b216f7ffc3f7a42f633a85856a7ad5614353,0x17ec3a,
0x1a6f76,0x8017c,0x1754ea,0x2600213a0217ba60287a6ef3ee8a9dd7de91008bdc5bdffe1193d77bc2c7ceb88f48350c25a7b6ac24315,
0x980047cd488f4964233daef752c22f716f7ffc28776ef41a454d8bef49c4275742f719e861269ed95849355,0x260025478df7a0888332aef6bf1510adde71e2a3c623d044139da17b56422b216f7ffd0b09a9eaab0a315,0x274742f7388342aef744a8dabef4aca85b6ef40422f716f7fca8da88f4ae86169ed584253,0x1a6f76,
0x8017c,0x188342,0x9800454c1bef4b142354aef720428746ef448822f716f7ffc276d42f6ec47cbd88f4ab6861269ed95849355,0x98010a1c9bbd1d87ca788f4bf08bdc5bdffc54abbef4c510d7ebbdc203f7542f6dca18469ed56122d5,
0x98012a1fdbbcf843f5942f67031d42bbda0822b216f7ff2a30efbd0d0a8c388f434a1616a7b55842d5,0x26009515d11e9b022f716f7fe63b0577b832a15dbbd189515d7de9b03f6542f6fd4309a7bab08295,0x19f48e,0x17ec3a,
0x31d7c0,0x1979a6,0x2a895f781705c97b8f5b901344fde1ba08c7ebbc21c13b6217850c22d016f011839a475e6fda5ebd0bfa803501d5bffea1d4319,0x13000213ada1785210b93371eb5162a82df7816f0465b5de107604d13f786ed0399c75e71ea11680b7808552f5e85f1a802ca03a66ffff50e9a3db,
0x13000409b27ef09f41196577837817157bbdfff84ecc85e0cf697af42d1a802d40571bbdea8571395,0x8017c,0x31d7c0,0x1979a6,
0x21a15778466422a6fdf7815a281fc8a17852b662e4bdc7ae141c11680b7806b360e691d79c213004b6bf786f5375b5ba1af0ea03a909bfffff50e84d04001f5559,0x2e4cdc7ad8c4351aef08907f0085e15015346fbc0ac0e671d79ca822d016f00c812dafde1beadadd0d7a03ab7ffd43a02001319,0x4bfbf786d221a9d7784162a705f781520e661d79c6a115e0b7806c2e4b5c7ad761fc721784f35bdba198a0399bfff50e3c4002359,0x31d7c0,
0x188342,0x260008a9cb7de7c8c28996ef38b011470b7bfff1f34a23cf3184ecc85ec06c233eaef64db429ddab12aa9da395,0x4c0023e5dc47a2862a67df7a3661fba2178f9811470b7bffe21a6d7790515f8b8e09a0701ab1251b904007357,0xe18f4de8180113e0b78a2181364fde19c661a7577844f87ee285e108e0e661d79f9556f6e874ba03426ffff50ce3100093d7,
0x31d7c0,0x44babf7869f901fb7a1784b9764265537a0c9dc0e651d7a0c9dc63afd7784cfe211680b78932f352f3a2138fa0364e1bfffff50d3f20400546557,0x4c00131d7abbc24f8398a75e827484c5a6f413a1fb6217848c08af05bc497112f8fde19b6a6ef43fca034cdfffd43368800a399
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified109 : check rules ![409500, 205650, 71550, 220500, 404748, 186300, 59625, 204750] tree109 = true := by decide +kernel

private lemma part109 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 71550, 220500, 404748, 186300, 59625, 204750] v) : False :=
  sound rules v hm tree109 _ hb verified109

set_option maxRecDepth 10000 in
private def tree110 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified110 : check rules ![409500, 225000, 71550, 220500, 400000, 205650, 47700, 189000] tree110 = true := by decide +kernel

private lemma part110 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 71550, 220500, 400000, 205650, 47700, 189000] v) : False :=
  sound rules v hm tree110 _ hb verified110

set_option maxRecDepth 10000 in
private def tree111 : Tree := (decode 40 [
0x18fe76,0xa309c,0x311e20,0x18085e,
0x17ec3a,0x97624,0x22bb16f7fffc279b42f60ef822f2aef76a985544bef448e028ce88f3a5dc28a16ef373ca859796a6871565e3453,0x260021460b77990c22ebaef6ea8450c2defff15532fbcf2014764479a74277c42f5cb50a55ab54aa55315,
0x97624,0x98004289d88f3c5022bb16f7ffc551abef46d04306aef739428996ef3c083fb142f5eae85976a685565e355,0x98010a2ee23cda84300aef6ba0a2ddbbcd98228616f7ff0fe450bd6a05521bef3e8a14b6ad5552a2d5,0x17ec3a,
0x97624,0x45762defffc28ed88f3cb813bb217b27d0a285bbcdce0aa597de8460230caef72b542cbda9a1aacbc393,0x260022a9a5f79d3028c16ef32104eb085ec120a42a23cdc211430b7bffc2306aef6ad50a55ab54aa55315,0x97624,
0x26002115d8b7bffc4321aef6fb0aa017de88d0fe2d0bd8a8144cb779e0c28bd88f3ec50b31a9a2ab2e315,0x980110c72bbd9f428b76ef36615422fbcf14228616f7ff0fdb50bd79028da88f38ca14b6ad5552a2d5,0x18085e,0x17ec3a,
0x97624,0x1754ea,0x98010a2b9bbcd10229a16f7ff1551efbd00828da88f37309dd50bd81022daaef74ca1556aac55532d5,0x2600214614479c0c28a96ef36684f1e85ebb208a685bdffe2a995f7a09422efaef71850aa9aab0aaa7315,
0x9800428ce6ef2f505550bef389428f888f31f4276f42f598c226716f7ffc22e9aef69aa84eb6b14953ad355,0x97624,0x260008515311e7200229a16f7ffe2184d77b6db0fea90bd6b80aa3b7de848028a56ef38bb42aa1aab02aa9f395,0x9800828c46ef33685524bef3a603f8b42f56c84303aef661828c788f3398226716f7ffe84eb6b14953ad355,
0x17ec3a,0x97624,0x1754ea,0x98010a2b9bbcd10229a16f7ff0a3e223ce5822f4aef70b154befbcf78275242f644a1556aac55532d5,
0x260021454b779b38230aaef6d8845342defff15466fbcfba13b5217b0c028e188f3a5d0aa9aab0aaa7315,0x9800428ce6ef2f58274c42f5d44291588f33fc2304aef65f45537bef3690226716f7ffe84eb6b14953ad355,0x97624,0x260008aa077de7fe8229a16f7ffe1fc2a17af4e0a32623ced40514adde71844325aef69e542aa1aab02aa9f395,
0x26002146237799b0550abef38487ece85eb4b10c7ebbd8a011338b7bffc28e688f35ad09d9ac52a9d6315,0x311e20,0x18085e,0x17ec3a,
0x98004225716f7ffc555fbef332829016ef2cb0292988f2f38275c42f592422e4aef679a84cb6b355532a355,0x26002112b8b7bffc28f46ef307851f111e6180fdc90bd5ba217cd77b25c5531bef34c50995acd4a995315,0x17ec3a,0x260021180577b1e8225716f7ff8aa8d7de63a09ce90bd7341480b7796987d3888f30d50995acd4a995315,
0x26002112b8b7bffc3f4e42f5a98fa1111e64b1545efbccda147a37798844316aef610d0995acd4a995315,0x18085e,0x17ec3a,0x22e1aef630275042f560223b16f7fc293588f2c85563bef2fc290e6ef2a68496b6d524253,
0x29006ef2dc223b16f7fc5535bef31442fcaef5f8290488f2e03f6b42f5368496b6d524253,0x17ec3a,0x7d3f88f2e0272e42f598223b16f7fc554abef2ec290e6ef2ac22fdaef5f68496b6d524253,0x98004551abef30444319aef5c2829006ef2e94223b16f7ffc7d0f88f2f8c3f4842f570284916b6e95245355,
0x19f48e,0xa309c,0x311e20,0x17ec3a,
0x97624,0x9800422bb16f7ffc275442f69002329aef6e945512bef40687d0088f3ed828a16ef37be85976a685565e355,0x98011546afbce54273742f6470a305bbccc0831eaef6791f44a23ce28228616f7ffa14b6ad5552a2d5,0x2600002115d8b7bffffc28b76ef3bf4c0867f5ded755e153b2fbd007603e71c479faf343f6842f669afd0b2f19a9a1caab2f1a515,
0x17ec3a,0x97624,0x1754ea,0x98010a2b9bbcd385515bef3c71f41e23ced0229a16f7ff09cc50bda142310aef6cba1556aac55532d5,
0x2600213a4a17b2ac28a96ef371845342defff08c9ebbda682a7fdf79ebc7cf088f3c450aa9aab0aaa7315,0x98010a339bbcc188317aef6381f46623cd5c272c42f60e0899c5bdffc551dbef35ba13b6b1454eb2d5,0x97624,0x2600261a0577b338229a16f7ff8a9d17de7cf1f36623cf501fb1217b13428a56ef39750aa9aab0aaa7315,
0x9801153befbcde03f4542f5e00a311bbcd20c730aef6071f3aa23cdc8226716f7ffa13b6b1454eb2d5,0x26002112b8b7bffc3f2e42f5e29524111e6722a482fbcce4546d3779778c720aef5fd50995acd4a995315,0x1300108aec5bdffe63a1577b5a0a8f1bef41e9510adde7362a3c623d07a1fa4217b5436b2fa2cc6a68aacb8c59802cc31b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified111 : check rules ![404748, 205650, 95400, 220500, 400000, 186300, 71550, 189000] tree111 = true := by decide +kernel

private lemma part111 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 205650, 95400, 220500, 400000, 186300, 71550, 189000] v) : False :=
  sound rules v hm tree111 _ hb verified111

set_option maxRecDepth 10000 in
private def tree112 : Tree := (decode 40 [
0x18fe76,0xa309c,0x31b2a0,0x18085e,
0x17ec3a,0x97624,0x1754ea,0x5174dde62822d7aef6f6113c8b7bff09da50bd730aa957de77c28e688f3414289abbaa88293,
0x44f22deffc22edaef6c22a9adf79e60a33a23cd38516cdde668278242f5a34289abbaa88293,0x22e6aef64bc224816f7ffc28da6ef2c98276342f56345553bef34c4290488f2f2284ac6b53d52b0353,0x97624,0x178d76,
0x514911e6ac227916f7fe1fd2217ab715482fbcfa85162dde6c442feaef69b4289abbaa88293,0x516b11e6d0227916f7fe1fc8a17ac50a2c5bbcd88aa277de7b0430caef67d4289abbaa88293,0x51a0dde60c44306aef60921fc2a17a97b154a2fbcd9c044902defffc28d388f309342561ad4faa560393,0x17ec3a,
0x97624,0x1754ea,0x4e8c85ec1422f1aef6b8145d37798a089e45bdff8aa657de738290488f3634289abbaa88293,0x26002113c8b7bffc551cbef3ab051d911e6e00a2d9bbccd813af217aefc2307aef688d0a21abbeaa20315,
0x274042f59d47d2188f3100224816f7ffc2301aef613028da6ef2c90553bbef32de84ac6b53d52b0353,0x97624,0x188346,0xaa0d7de78c227916f7fe1462c479bc0a2c5bbcd8886355decc03f7f42f5a94289abbaa88293,
0x51a911e71454f9bef3b6113c8b7bff10ca2bbd9087eda85eb8828b16ef3634289abbaa88293,0x28d06ef3070550dbef347c4323aef5d14224816f7ffc7cf188f328c3f6142f566a84ac6b53d52b0353,0x18085e,0x31d7c0,
0x17ec3a,0x97624,0x4c0010a305bbc442845d55de2db01ce33af3c942e62d37a2e709dd90bc4cf044b02de38ce97af46e0a806740885bfffa8885399,0x2600213ab217a980290a88f2c8045c75debfe088a85bdffe2aaadf798c828e16ef2a2d08ddae44a8dd315,
0x97624,0x188342,0x26002145dc47996028b76ef32804f1e85ea8908bfebbd9062a90df79d04225816f7ffd0999accca999315,0x430daef62428a288f33828b36ef3483f9e42f52c550cbef3b0225816f7fe84d6b31533253,
0x980045529bef3324222a16f7ffc28d66ef2dc028d988f2dec3f7e42f4f504307aef5b7e846e6b91551ba355,0x4c00022187d77831541fcda17829da2e2af77bfffe0501bf784fa55377a1350a02c51bc12a50ae1440033455,0x31d7c0,0x17ec3a,
0x97624,0x4c00108c16bbc58185182dde220c1cda3af3f082e66537a1ad089605bc71804ea485e281297af46dfa806740885bfffa8883399,0xfa4911e5c422ffaef5c62a9edf797f088a85bdff851c2dde544273442f5674239ae42a37293,0x97624,
0x188342,0x28b76ef3285507bef38028da88f34c225816f7fc276b42f578231baef60a84d6b31533253,0x54f1bef38c28b36ef3483f7942f564225816f7fc28c388f358432aaef5ee84d6b31533253,0x86495deb043f5b42f5282a87df798b088a85bdff851acdde5b87cf588f2fb4239ae42a37293,
0x4c00022195d7782fa01fbb21782b982e2af77bfffe0501bf784fa55377a1350a02c51bc12a50ae1440033455,0x31b2a0,0x18085e,0x17ec3a,
0x1559efbcb2c291a6ef27e0887c5bdffc294188f2a309d0d0bd4cc22dfaef5e8a1166ba754582d3,0xaeb14,0x10bfebbd6a428ee6ef2c1154c2fbcc103f6542f4ff0a3ca23cb14221f16f7ffa1166ba754582d3,0x7e8a85e9821fa16f7e2a9c5f7950a44223ca0521adde5042f9aef55421afaa0193,
0x17ec3a,0x9c890bd5a8291a6ef28a1f51e23cad822faaef5b31553afbcaf4221f16f7ffa1166ba754582d3,0xfd090bd4d47d1788f2cc0a435bbcb08c31daef5730887c5bdffc551dbef2d2a1166ba754582d3,0x18085e,
0x17ec3a,0x260008529b11e4f4c220216f7ffe139ba17a7f808b72bbd6780aad77de530829276ef2585420e5af8d2a0e5395,0xaeb14,0x2600211010b7bffc3f5f42f4c38aa677de59b0a3fa23ca6a147d37794b84302aef55750839af8ca839315,
0x98010a47223c98842fcaef5060fcfd0bd278553cbef27f0a465bbc98021e016f7ffa0f66c2853d72d5,0xaeb14,0x17ec3a,0x220216f7fc5548bef2a429076ef2687d3c88f298271642f53082f8aef56a8426be1507253,
0x2600211010b7bffc3f3c42f4f70fa1711e56031c76bbd4a22a8c5f795e428fa6ef2a0d0839af8ca839315,0x1554afbc988c70baef4ed0fc790bd33c21e016f7ff1f53e23c97c29276ef23da0f66c2853d72d3,0x19f48e,0xa309c,
0x31b2a0,0x17ec3a,0x97624,0x1754ea,
0x5174dde640227916f7fe4185d77b3f09c990bd918aa317de7147d0e88f37d4289abbaa88293,0x4e7a85ec348321aef650113c8b7bff1f3de23ce28aa037de73028b66ef3434289abbaa88293,0x98012a48223cc908310aef5f52a482fbcc90224816f7ff2a369bbcb70272042f5d6a12b6b5454ab2d5,0x97624,
0x18e815dec28227916f7fe3e704479cd0a2c5bbcd98a9d57de74c3f5c42f5e34289abbaa88293,0x98010fcfd0bd67ca8f1bef33f089205bdffca8cf6ef31b2a3c623ccfcc72faef5bba12b6b5454ab2d5,0x31d7c0,0x1979a6,
0x17ec3a,0x1189d778ab09cc90bc5c8b92f71ebb4a920bef030546d377891089605bc20039a475e72697af460a8074099bffa898299,0x98000951e37de1c161725ee3d436644f6bf78a830a8f188f0b9d844b02de320007348ebcc56e1faba1789d984339aef122ed0366dbfffea366a419,0x4c0010fd1d0bc22e1099d4de7e9cc73faef08ce44dbbf7868507338ebcfd3844b02de2b7aa5e743a8a0356dfffd434288009399,
0x1faa21783c011238b78af442665379f500e661d79f50639f57783d844fa3f786655377a199a0345bfff50cc84004357,0xfc890bd5a8c71eaef5712a48223cbb0a920bef2ec2a369bbcaa4221f16f7ffda2cd1166ba75458311601162d9,0x37ffd403100340010024b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified112 : check rules ![409500, 205650, 95400, 220500, 404748, 186300, 71550, 189000] tree112 = true := by decide +kernel

private lemma part112 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 205650, 95400, 220500, 404748, 186300, 71550, 189000] v) : False :=
  sound rules v hm tree112 _ hb verified112

set_option maxRecDepth 10000 in
private def tree113 : Tree := (decode 40 [
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified113 : check rules ![409500, 225000, 95400, 220500, 400000, 205650, 71550, 189000] tree113 = true := by decide +kernel

private lemma part113 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 220500, 400000, 205650, 71550, 189000] v) : False :=
  sound rules v hm tree113 _ hb verified113

set_option maxRecDepth 10000 in
private def tree114 : Tree := (decode 40 [
0x8bbf4,0x1cd6d6,0x7474c,0x1be0be,
0x16bde2,0x146132,0x4c024271d379d813802178f843ec52fb464176d779020fec1cfb480e719d79d01205a1f8c24213b9786d110fbffd86ea3680ad436303400d261,0x158f8a,
0x4c00484e3a6f3af108d0cdee682a0d9bbc38a1240987bb701ce33af39b106315de2210902d0fc65e1396217861654877fff61c5512c80b5a8714c0e20071321,0x1b65d6,0x68cd4,0x316860,
0x162692,0x1300214183778ce039c675ed841005d7f8d50464f5de1023e73ac78c2049cc61ee7a384db37bffcdb6ef29b004a85fa067800e519c2dd,0x311e20,0x5044ddee3613ac217baf0f9a6b1edba12a6187915846795deffe1205a1fb8d8c9b845ed92387ab378fd4fcfeaf1a81da1c7571b2d9,
0x980084a3461ee6e08f9c5bc826386fb37bffc282f6ef209046755de09c1f35963c7c2326d11785041cd83af613cfcfeea1542328208a41231b,0x4c0009066d5de42ea13a1217907c95066dde1e8811da8b78e7d0399c75e8caa3866d37a356cec2e9ab9d87a2a816280c3c6ffff50f44303d1003d13df,0x4c00109cf50bdf9c906675defffc23a416f707a5419b77a0c52a3c2fbd476151e111ea3b36d1ae8d1a687a6ad1a8c68d00d1a39b,0x980120d0abbdffc274942f7d82a36efbd540240b43f6b12a36e23d5a064dc22f0192e37163c064d40580f458db58d1ac680b56b131ac01ac2df,
0x191a92,0x316860,0x311e20,0x17ec3a,
0x1b65d6,0x68cd4,0x1754ea,0x980108d46bbdffc54c2bef58309db90bde9828216ef4ac0902d0fdb287cbc88f591a1b256ca2d3,
0x130011f29e23d7441410377a80854acbef5c2046cf5defff0902d0fdbde13c2217bd3e86f8adef313,0x98012a31223d648835eaef7ff08e905bdd94a8316ef4b609da50bdf94a8c4bef592a1b9688156e52d5,0x980241b6d77bff2e2e163db80c97045edc0277442f7d85403377b7f0902d0fdc09515f11e03297af4a2a8094381a512b8129b,0x2a26623d801505cddeaa83f9642f7b4544cdf7af50902d0fdca18eff5deffe872ab94291,
0x17ec3a,0x1b65d6,0x68cd4,0x1754ea,
0x47ce2ded90282e6ef4a211a8577bff09d8d0bdf48a9897deafc7cc388f57d4365a00ab64293,0x3e56c47addc23e716f6f50a95d7deb7b08d96bbdffe1416377a7ac277942f7d1d0de9a008ade7313,0x98012a31223d6208358aef7ff2a0c5bbd2b4a8c4bef58808de05bded4275e42f7f1a1b668dd56d82d5,0x98025c5b2c7b7608f9c5bdbe0c96c45edd88367aef7fe5403377b7b09da50bdfed2f5e943b6fb46fd4046944adecc6f80df29f,
0x9800423e716f7ffc88a67ef7d70a82e6ef026c64a322f7fc0b8a358f7fc03f9142f753cc77eaef77ba87fe6a9c55ff7357,0x68cd4,0x1b65d6,0x31b2a0,
0x17ec3a,0x1754ea,0x98004a8c488f574c275842f7e30834caef7ffc23b516f71d4a8316ef49cca8c4bef574e86c0685d15b01355,0x98004a8ae88f5b10a8306ef4f04a8aebef5b10276e42f7e1823b516f74a88361aef7ffe86eb685f55bad355,
0x88ae7ef6ff2a0b9bbc2603f8b42f7062928563de4064a122f79031dfabbdc8023b516f7ffa1e66ad857972d5,0x4c00098efb5de188e11c18b787741116cfde1ace1fc321786138398675e89744261d37a25d54dde8af6a03766ffff50d671001d3d9,0x37ffd403100340010024b,0x2a31223d5d0c76faef7ad2a0c5bbd270a8c4bef57408d305bdffc3f7042f7abdb60d1b0693f56c031b001b02d9,
0x67fe900280207,0xdffd403402400401cb,0x6fffd4006800900020028b,0x6ffd406809002018b,
0x6ffd406809002018b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified114 : check rules ![409500, 225000, 95400, 252000, 400000, 147600, 47700, 220500] tree114 = true := by decide +kernel

private lemma part114 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 95400, 252000, 400000, 147600, 47700, 220500] v) : False :=
  sound rules v hm tree114 _ hb verified114

set_option maxRecDepth 10000 in
private def tree115 : Tree := (decode 40 [
0x16bde2,0x146132,0x6a3d11e245255bef20116c8779a0d51dbbc08425bc9efe82a9318f,0xd19ec,
0x158f8a,0x2600422e70ef37f0d5b1bbc0704e47bef2310d47a23c5202145e4f7ffa0a652992d1,0x114db6,0x138e2fbcaae08bd43bd4e208866bbdfff065d5bbc98d0d33e23c78d09140a7d12fa1131512f351,
0x88eebbdff08bd43bd810d47a23c81065d5bbc9313872fbcc809f8d0bd25a125524251,0x26004351e88f14e0852793dffc5243bef23708ad43bcf30358d6ef01ca0a852a12d1,0x191a92,0x316860,
0x114db6,0xd19ec,0x311e20,0x17ec3a,
0x260010a1ae23c8b615826fbcb6a088f6bbdfff091f8a7d25508c043bd4d60a505bbcb74a12555255353,0x1e4794fa5b0424daef7ff8504f11e498088345bdec22af2df797d429316ef32d5096dae9ca96c313,0xc5f74,0x17ec3a,
0x9801088e6bbdffc22f50ef5530a4b9bbcb50285288f226091c8a7d2345603bef300a123548d2d3,0x1e4494fa5055debef310523edde640a03a23c9010fa0b7bfc424eaef7d5095b00a94213,0x2600214a7377948c287c88f1f40848b5dee7e0f1aca7d0d62b075f7954421d616f7ffd086db0f4a86b315,0xf150a7d20699f11e404e27bef2a0cc6b779512b283bd7084755defe84aa4191,
0xd19ec,0x311e20,0x17ec3a,0x90b8a7d382af5df79a423010ef608518b11e4b0a505bbcb21131577bfe84ea9c211,
0x260022139d77b94c55c4bef3090441a2defff0a21e23c90a1498b7796843c4129f47dd08fdaf32a8fb315,0x17ec3a,0x2600214a737792a028d488f1f78484253e845157c2fbcb38112f577b69821f416f7ffd0845b000a845315,0xf0e8a7d0fc55c9bef2d9109d6bbdafc293d6ef2a0087d05bdffc289688f21ca1106c00543f2d3,
0x1300110986bbdffe1a8f44791704e09bef3330331adde52912b283bdb261e0294fa6fa84dea9be313,0x114db6,0xd19ec,0x31b2a0,
0x17ec3a,0x98004295a6ef28e0288d88f1f1c5613bef2a44246629f43b421db16f7ffc2235aef77d2843b6c33150ed355,0x10579e,0xabdd7de59429496ef2f2211ed77bcf0a04a23c81043b62deffc3c8229f45f4231b0caa2f293,
0x78b653e85c55debef2c214a4b7795b0a12623c7d8849f5dee2421db16f7ff4219b0caa17293,0x17ec3a,0x2600214b3b7792c42231aef70d0ac317de4f30a27a23c72610e10b7bffc245a29f3f4d07e9b198a7e9315,0x10579e,
0x26002211f577b934282488f1e0078f653e835157cafbca6214aab7795f421c216f7ffd0835b198a835315,0x260022128577b528285988f1d48abc57de5260a555bbca1e10e10b7bffc3c5529f3ef507ddb198a7de315,0x98004423caef65a4199c6ef21b434cf88f19004e27bef22f421a616f7ffc3c4729f3a2683a26c9f94e89355,0xd19ec,
0x31b2a0,0x17ec3a,0x112d577b390295a6ef2248482a53e7c3157d6fbca961471c478e8021db16f7ffd07c5b0cca7c3313,0x1243ce,
0x2ae6df795c287988f1e85292dde500f0d0a7d0010ed8b7bfc4262aef68d081b0ca80213,0x2adddf795c29496ef250781a53e7b0876c5bdfe1452c478f04276aef61d07db0ca7b213,0x17ec3a,0x98010a59dbbc7e0240929f3a2157eafbc9f42256aef6120a3ca23c6a821c216f7ffa0e86c6653a22d5,
0x1243ce,0x785c53e78c288988f1c82131d77b160a555bbc958aba57de51c21c216f7ff41e5b19a9e3293,0x2ae05f79443c0729f3a052aadde45109debbd6e10e10b7bfc28b488f1c5075b18a74213,0x2132577ac0199c6ef1c86a3d11e2f13826fbc8c10d30b7bfc3fde42f36d06db26a6c213,
0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified115 : check rules ![409500, 225000, 119250, 157500, 400000, 147600, 95400, 126000] tree115 = true := by decide +kernel

private lemma part115 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 119250, 157500, 400000, 147600, 95400, 126000] v) : False :=
  sound rules v hm tree115 _ hb verified115

set_option maxRecDepth 10000 in
private def tree116 : Tree := (decode 40 [
0x16bde2,0x146132,0x45b21de6835476ef021096f27bf14886fbc706b2b11e2e82a9318f,0xd19ec,
0x158f8a,0x2600422e70ef37f0d5b1bbc0704e10bef1f00d65623c6242145e4f7ffa0a652992d1,0x152616,0xd57e23c98117a877b3419756ef2709bf97de6409dfd0bd5c1131577bfe84ea9c211,
0x260011375efbcc7f08bd43bdba509cb90bd9b5065d5bbca8b08a3abbdfff0d65623cb1ca14ed54ed353,0x26008a4157de3e82149e4f7fe115a8779e60d635bbc0706b2b11e32682a2951291,0x191a92,0x316860,
0x152616,0xd19ec,0x311e20,0x17ec3a,
0x1300115726fbce4a13dea17ab8823010ef6c5845175defff0a505bbcb6e148744795428534aa6a313,0x130010ff590bd5d42582877b77428d688f2d10ab3f7de7920a4c5bbccbe214f577bffe855caab8313,0x17ec3a,0x294e6ef22c55cdbef2b02288aef628291b88f20827ad42f44021f416f7fe8406c01500253,
0x2ad1df7960293d6ef25885415debe0a39223c8610fa0b7bfc3fcf42f41d081b00a80213,0x130010d57e23ca4026f35f799e4428eaef7ff8331adde58412b283bdd4e1fc5217ae32853caa76313,0xd19ec,0x311e20,
0x17ec3a,0x1300108aeebbdffe14a5c4798ec55a1bef393046021dee8a0a505bbcc4613b3217b36a8598ab2e313,0xa45e23cd22abadf79e43f7d42f670960a1deee0a4c5bbcda2168577bfe85cab8211,0x17ec3a,
0x14a7377918295788f23045715deb71569afbca013ac217a5421f416f7fd081b00a80213,0x2abcdf794842d2aef588524911e490a4f5bbc961fbb217a4021f416f7fd081b00a80213,0x98010fce10bdb6842c2aef7ff3464a23cc0c198d6ef2fc12b283bdfa04dbebef340a16955a52d3,0x152616,
0xd19ec,0x17ec3a,0x26000214b3b779058055d7bef279b84f3c85e83510a4de23c79a41142577af34421db16f7fffd07999b0ccca7999415,0x142ffe,
0x260022146d77ae8c3fc742f3ee052aadde487156b2fbca6e10ed8b7bffc28dc88f1e9d0799b0cca799315,0x260022152577acf43f9942f4200ab317de5090a555bbc90c10ed8b7bffc28ff88f20050799b0cca799315,0xcce3778e44292aef5206abf11e341379afbc841fbda179e421a616f7fd06db26a6c213,0xd19ec,
0x17ec3a,0x29676ef20b4274a42f4834297088f212c55afbef24d822b4aef57d821db16f7ffe83cd6c3314f33353,0x161c2e,0x26002215ed77ab5c291f88f21807ede85e8a50a555bbc90e10ed8b7bffc5581bef26d50799b0cca799315,
0x3f4942f48485569bef255c293d88f22f442d8aef538029556ef243821db16f7ffe83cd6c3314f33353,0x199c6ef1cc42c7aef4bcd19288f1c421a616f7fc4dbebef1e83f2a42f42a8366c9d4d8253,0x67fe900280207
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified116 : check rules ![409500, 225000, 119250, 189000, 400000, 147600, 95400, 157500] tree116 = true := by decide +kernel

private lemma part116 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 119250, 189000, 400000, 147600, 95400, 157500] v) : False :=
  sound rules v hm tree116 _ hb verified116

set_option maxRecDepth 10000 in
private def tree117 : Tree := (decode 40 [
0x1aeaa6,0x18fe76,0xd19ec,0x16bde2,
0x2600120ae6bbdfff1477efbccec08bd43bdd7609ba90bdde5065d5bbcabd366f223cc1ca164d564d353,0x191a92,0x18085e,0x316860,
0x17ec3a,0x980109c750bdd18294e6ef344155e2fbcdf023010ef78a1f5a223cd9822d5aef7ffa17355cc2d3,0x98010fcc90bdd545547bef3b70a4f5bbcea44b050ef7c21f4da23ce7c42eeaef7ffa18055ff2d3,0x17ec3a,
0x98010a59dbbc87c22cfaef54809c110bd3ac7d7988f22f0876c5bdffc5581bef236a0f36c3353cc2d5,0x260023ea3447920029556ef24d085e95dea0d0fc990bd2da10ed8b7bffc554fbef24850799b0cca799315,0x980010fc490bd55f8a92e6ef2716088345bdfffca954bef29572a55223ca55cc6fdaef57d7a10cd6bccc543333d5,0x67fe900280207,
0x980131b5ebbdf6851c0bef33b3361dbbcbb84aca0ef7ff366b223cc783ef342f790a16d55b62d3,0xdffd403402400401cb,0x6ffd406809002018b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified117 : check rules ![409500, 225000, 119250, 252000, 400000, 147600, 95400, 189000] tree117 = true := by decide +kernel

private lemma part117 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 119250, 252000, 400000, 147600, 95400, 189000] v) : False :=
  sound rules v hm tree117 _ hb verified117

set_option maxRecDepth 10000 in
private def tree118 : Tree := (decode 40 [
0x48e2e6f298951c1de861256393dfe2d60ecfa46836a6b20d
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified118 : check rules ![409500, 225000, 143100, 252000, 400000, 147600, 119250, 126000] tree118 = true := by decide +kernel

private lemma part118 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 143100, 252000, 400000, 147600, 119250, 126000] v) : False :=
  sound rules v hm tree118 _ hb verified118

set_option maxRecDepth 10000 in
private def tree119 : Tree := (decode 40 [
0x1301d7f9ffc90028020b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified119 : check rules ![409500, 225000, 190800, 252000, 400000, 147600, 143100, 126000] tree119 = true := by decide +kernel

private lemma part119 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 225000, 190800, 252000, 400000, 147600, 143100, 126000] v) : False :=
  sound rules v hm tree119 _ hb verified119

set_option maxHeartbeats 2000000 in
private lemma allBoxes (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid initial v) : False := by
  change boxValid ![409500, 225000, 190800, 252000, 400000, 147600, 0, 0] v at hb
  rcases split_fixed _ _ hb 3 126000 with hb | hb
  · change boxValid ![409500, 225000, 190800, 126000, 400000, 147600, 0, 0] v at hb
    rcases split_fixed _ _ hb 3 63000 with hb | hb
    · exact part0 v hm hb
    · change boxValid ![409500, 225000, 190800, 126000, 400000, 147600, 0, 63000] v at hb
      rcases split_fixed _ _ hb 2 95400 with hb | hb
      · change boxValid ![409500, 225000, 95400, 126000, 400000, 147600, 0, 63000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · exact part1 v hm hb
        · change boxValid ![409500, 225000, 95400, 126000, 400000, 147600, 47700, 63000] v at hb
          rcases split_fixed _ _ hb 3 94500 with hb | hb
          · exact part2 v hm hb
          · change boxValid ![409500, 225000, 95400, 126000, 400000, 147600, 47700, 94500] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · exact part3 v hm hb
            · exact part4 v hm hb
      · exact part5 v hm hb
  · change boxValid ![409500, 225000, 190800, 252000, 400000, 147600, 0, 126000] v at hb
    rcases split_fixed _ _ hb 2 95400 with hb | hb
    · change boxValid ![409500, 225000, 95400, 252000, 400000, 147600, 0, 126000] v at hb
      rcases split_fixed _ _ hb 3 189000 with hb | hb
      · change boxValid ![409500, 225000, 95400, 189000, 400000, 147600, 0, 126000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · change boxValid ![409500, 225000, 47700, 189000, 400000, 147600, 0, 126000] v at hb
          rcases split_fixed _ _ hb 3 157500 with hb | hb
          · exact part6 v hm hb
          · change boxValid ![409500, 225000, 47700, 189000, 400000, 147600, 0, 157500] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · change boxValid ![409500, 186300, 47700, 189000, 400000, 147600, 0, 157500] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · exact part7 v hm hb
              · exact part8 v hm hb
            · change boxValid ![409500, 225000, 47700, 189000, 400000, 186300, 0, 157500] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · exact part9 v hm hb
              · change boxValid ![409500, 225000, 47700, 189000, 400000, 186300, 23850, 157500] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 47700, 189000, 400000, 186300, 23850, 157500] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 47700, 189000, 400000, 186300, 23850, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · exact part10 v hm hb
                    · exact part11 v hm hb
                  · change boxValid ![409500, 205650, 47700, 189000, 404748, 186300, 23850, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · exact part12 v hm hb
                    · exact part13 v hm hb
                · exact part14 v hm hb
        · change boxValid ![409500, 225000, 95400, 189000, 400000, 147600, 47700, 126000] v at hb
          rcases split_fixed _ _ hb 3 157500 with hb | hb
          · change boxValid ![409500, 225000, 95400, 157500, 400000, 147600, 47700, 126000] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · change boxValid ![409500, 186300, 95400, 157500, 400000, 147600, 47700, 126000] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · exact part15 v hm hb
              · exact part16 v hm hb
            · change boxValid ![409500, 225000, 95400, 157500, 400000, 186300, 47700, 126000] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 225000, 71550, 157500, 400000, 186300, 47700, 126000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 71550, 157500, 400000, 186300, 47700, 126000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · exact part17 v hm hb
                  · exact part18 v hm hb
                · exact part19 v hm hb
              · change boxValid ![409500, 225000, 95400, 157500, 400000, 186300, 71550, 126000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 95400, 157500, 400000, 186300, 71550, 126000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 95400, 157500, 400000, 186300, 71550, 126000] v at hb
                    rcases split_fixed _ _ hb 3 141750 with hb | hb
                    · exact part20 v hm hb
                    · exact part21 v hm hb
                  · change boxValid ![409500, 205650, 95400, 157500, 404748, 186300, 71550, 126000] v at hb
                    rcases split_fixed _ _ hb 3 141750 with hb | hb
                    · exact part22 v hm hb
                    · exact part23 v hm hb
                · exact part24 v hm hb
          · change boxValid ![409500, 225000, 95400, 189000, 400000, 147600, 47700, 157500] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · change boxValid ![409500, 186300, 95400, 189000, 400000, 147600, 47700, 157500] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 186300, 71550, 189000, 400000, 147600, 47700, 157500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part25 v hm hb
                · exact part26 v hm hb
              · exact part27 v hm hb
            · change boxValid ![409500, 225000, 95400, 189000, 400000, 186300, 47700, 157500] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 225000, 71550, 189000, 400000, 186300, 47700, 157500] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 71550, 189000, 400000, 186300, 47700, 157500] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 71550, 189000, 400000, 186300, 47700, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · change boxValid ![404748, 205650, 71550, 173250, 400000, 186300, 47700, 157500] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · exact part28 v hm hb
                      · exact part29 v hm hb
                    · change boxValid ![404748, 205650, 71550, 189000, 400000, 186300, 47700, 173250] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · exact part30 v hm hb
                      · exact part31 v hm hb
                  · change boxValid ![409500, 205650, 71550, 189000, 404748, 186300, 47700, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · change boxValid ![409500, 205650, 71550, 173250, 404748, 186300, 47700, 157500] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · exact part32 v hm hb
                      · exact part33 v hm hb
                    · change boxValid ![409500, 205650, 71550, 189000, 404748, 186300, 47700, 173250] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · change boxValid ![409500, 205650, 59625, 189000, 404748, 186300, 47700, 173250] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · exact part34 v hm hb
                        · exact part35 v hm hb
                      · change boxValid ![409500, 205650, 71550, 189000, 404748, 186300, 59625, 173250] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · exact part36 v hm hb
                        · exact part37 v hm hb
                · exact part38 v hm hb
              · change boxValid ![409500, 225000, 95400, 189000, 400000, 186300, 71550, 157500] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 95400, 189000, 400000, 186300, 71550, 157500] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 95400, 189000, 400000, 186300, 71550, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · exact part39 v hm hb
                    · exact part40 v hm hb
                  · change boxValid ![409500, 205650, 95400, 189000, 404748, 186300, 71550, 157500] v at hb
                    rcases split_fixed _ _ hb 3 173250 with hb | hb
                    · exact part41 v hm hb
                    · exact part42 v hm hb
                · exact part43 v hm hb
      · change boxValid ![409500, 225000, 95400, 252000, 400000, 147600, 0, 189000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · change boxValid ![409500, 225000, 47700, 252000, 400000, 147600, 0, 189000] v at hb
          rcases split_fixed _ _ hb 3 220500 with hb | hb
          · change boxValid ![409500, 225000, 47700, 220500, 400000, 147600, 0, 189000] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · change boxValid ![409500, 186300, 47700, 220500, 400000, 147600, 0, 189000] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · exact part44 v hm hb
              · change boxValid ![409500, 186300, 47700, 220500, 400000, 147600, 23850, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part45 v hm hb
                · exact part46 v hm hb
            · change boxValid ![409500, 225000, 47700, 220500, 400000, 186300, 0, 189000] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · change boxValid ![409500, 225000, 23850, 220500, 400000, 186300, 0, 189000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 23850, 220500, 400000, 186300, 0, 189000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 23850, 220500, 400000, 186300, 0, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · exact part47 v hm hb
                    · change boxValid ![404748, 205650, 23850, 220500, 400000, 186300, 0, 204750] v at hb
                      rcases split_fixed _ _ hb 2 11925 with hb | hb
                      · exact part48 v hm hb
                      · exact part49 v hm hb
                  · change boxValid ![409500, 205650, 23850, 220500, 404748, 186300, 0, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · exact part50 v hm hb
                    · change boxValid ![409500, 205650, 23850, 220500, 404748, 186300, 0, 204750] v at hb
                      rcases split_fixed _ _ hb 2 11925 with hb | hb
                      · exact part51 v hm hb
                      · exact part52 v hm hb
                · exact part53 v hm hb
              · change boxValid ![409500, 225000, 47700, 220500, 400000, 186300, 23850, 189000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 47700, 220500, 400000, 186300, 23850, 189000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 47700, 220500, 400000, 186300, 23850, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · change boxValid ![404748, 205650, 47700, 204750, 400000, 186300, 23850, 189000] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · exact part54 v hm hb
                      · change boxValid ![404748, 205650, 47700, 204750, 400000, 186300, 35775, 189000] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part55 v hm hb
                        · exact part56 v hm hb
                    · change boxValid ![404748, 205650, 47700, 220500, 400000, 186300, 23850, 204750] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · change boxValid ![404748, 205650, 35775, 220500, 400000, 186300, 23850, 204750] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part57 v hm hb
                        · exact part58 v hm hb
                      · change boxValid ![404748, 205650, 47700, 220500, 400000, 186300, 35775, 204750] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part59 v hm hb
                        · exact part60 v hm hb
                  · change boxValid ![409500, 205650, 47700, 220500, 404748, 186300, 23850, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · change boxValid ![409500, 205650, 47700, 204750, 404748, 186300, 23850, 189000] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · exact part61 v hm hb
                      · change boxValid ![409500, 205650, 47700, 204750, 404748, 186300, 35775, 189000] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · exact part62 v hm hb
                        · exact part63 v hm hb
                    · change boxValid ![409500, 205650, 47700, 220500, 404748, 186300, 23850, 204750] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · change boxValid ![409500, 205650, 35775, 220500, 404748, 186300, 23850, 204750] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · change boxValid ![407124, 205650, 35775, 220500, 404748, 186300, 23850, 204750] v at hb
                          rcases split_fixed _ _ hb 3 212625 with hb | hb
                          · exact part64 v hm hb
                          · exact part65 v hm hb
                        · exact part66 v hm hb
                      · change boxValid ![409500, 205650, 47700, 220500, 404748, 186300, 35775, 204750] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · change boxValid ![407124, 205650, 47700, 220500, 404748, 186300, 35775, 204750] v at hb
                          rcases split_fixed _ _ hb 3 212625 with hb | hb
                          · exact part67 v hm hb
                          · exact part68 v hm hb
                        · exact part69 v hm hb
                · exact part70 v hm hb
          · change boxValid ![409500, 225000, 47700, 252000, 400000, 147600, 0, 220500] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · exact part71 v hm hb
            · change boxValid ![409500, 225000, 47700, 252000, 400000, 186300, 0, 220500] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · change boxValid ![409500, 225000, 23850, 252000, 400000, 186300, 0, 220500] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 23850, 252000, 400000, 186300, 0, 220500] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 23850, 252000, 400000, 186300, 0, 220500] v at hb
                    rcases split_fixed _ _ hb 3 236250 with hb | hb
                    · change boxValid ![404748, 205650, 23850, 236250, 400000, 186300, 0, 220500] v at hb
                      rcases split_fixed _ _ hb 2 11925 with hb | hb
                      · exact part72 v hm hb
                      · change boxValid ![404748, 205650, 23850, 236250, 400000, 186300, 11925, 220500] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part73 v hm hb
                        · exact part74 v hm hb
                    · exact part75 v hm hb
                  · change boxValid ![409500, 205650, 23850, 252000, 404748, 186300, 0, 220500] v at hb
                    rcases split_fixed _ _ hb 3 236250 with hb | hb
                    · change boxValid ![409500, 205650, 23850, 236250, 404748, 186300, 0, 220500] v at hb
                      rcases split_fixed _ _ hb 2 11925 with hb | hb
                      · exact part76 v hm hb
                      · change boxValid ![409500, 205650, 23850, 236250, 404748, 186300, 11925, 220500] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · change boxValid ![407124, 205650, 23850, 236250, 404748, 186300, 11925, 220500] v at hb
                          rcases split_fixed _ _ hb 3 228375 with hb | hb
                          · exact part77 v hm hb
                          · exact part78 v hm hb
                        · exact part79 v hm hb
                    · exact part80 v hm hb
                · exact part81 v hm hb
              · change boxValid ![409500, 225000, 47700, 252000, 400000, 186300, 23850, 220500] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 47700, 252000, 400000, 186300, 23850, 220500] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 47700, 252000, 400000, 186300, 23850, 220500] v at hb
                    rcases split_fixed _ _ hb 3 236250 with hb | hb
                    · change boxValid ![404748, 205650, 47700, 236250, 400000, 186300, 23850, 220500] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · change boxValid ![404748, 205650, 35775, 236250, 400000, 186300, 23850, 220500] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part82 v hm hb
                        · exact part83 v hm hb
                      · exact part84 v hm hb
                    · exact part85 v hm hb
                  · change boxValid ![409500, 205650, 47700, 252000, 404748, 186300, 23850, 220500] v at hb
                    rcases split_fixed _ _ hb 3 236250 with hb | hb
                    · change boxValid ![409500, 205650, 47700, 236250, 404748, 186300, 23850, 220500] v at hb
                      rcases split_fixed _ _ hb 2 35775 with hb | hb
                      · change boxValid ![409500, 205650, 35775, 236250, 404748, 186300, 23850, 220500] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · exact part86 v hm hb
                        · exact part87 v hm hb
                      · exact part88 v hm hb
                    · exact part89 v hm hb
                · exact part90 v hm hb
        · change boxValid ![409500, 225000, 95400, 252000, 400000, 147600, 47700, 189000] v at hb
          rcases split_fixed _ _ hb 3 220500 with hb | hb
          · change boxValid ![409500, 225000, 95400, 220500, 400000, 147600, 47700, 189000] v at hb
            rcases split_fixed _ _ hb 1 186300 with hb | hb
            · change boxValid ![409500, 186300, 95400, 220500, 400000, 147600, 47700, 189000] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 186300, 71550, 220500, 400000, 147600, 47700, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 186300, 71550, 220500, 400000, 147600, 47700, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · exact part91 v hm hb
                  · exact part92 v hm hb
                · exact part93 v hm hb
              · exact part94 v hm hb
            · change boxValid ![409500, 225000, 95400, 220500, 400000, 186300, 47700, 189000] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 225000, 71550, 220500, 400000, 186300, 47700, 189000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 71550, 220500, 400000, 186300, 47700, 189000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · change boxValid ![404748, 205650, 71550, 220500, 400000, 186300, 47700, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · change boxValid ![404748, 205650, 71550, 204750, 400000, 186300, 47700, 189000] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · change boxValid ![404748, 205650, 59625, 204750, 400000, 186300, 47700, 189000] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part95 v hm hb
                        · exact part96 v hm hb
                      · exact part97 v hm hb
                    · change boxValid ![404748, 205650, 71550, 220500, 400000, 186300, 47700, 204750] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · change boxValid ![404748, 205650, 59625, 220500, 400000, 186300, 47700, 204750] v at hb
                        rcases split_fixed _ _ hb 0 402372 with hb | hb
                        · exact part98 v hm hb
                        · exact part99 v hm hb
                      · exact part100 v hm hb
                  · change boxValid ![409500, 205650, 71550, 220500, 404748, 186300, 47700, 189000] v at hb
                    rcases split_fixed _ _ hb 3 204750 with hb | hb
                    · change boxValid ![409500, 205650, 71550, 204750, 404748, 186300, 47700, 189000] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · change boxValid ![409500, 205650, 59625, 204750, 404748, 186300, 47700, 189000] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · change boxValid ![407124, 205650, 59625, 204750, 404748, 186300, 47700, 189000] v at hb
                          rcases split_fixed _ _ hb 3 196875 with hb | hb
                          · exact part101 v hm hb
                          · exact part102 v hm hb
                        · exact part103 v hm hb
                      · change boxValid ![409500, 205650, 71550, 204750, 404748, 186300, 59625, 189000] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · exact part104 v hm hb
                        · exact part105 v hm hb
                    · change boxValid ![409500, 205650, 71550, 220500, 404748, 186300, 47700, 204750] v at hb
                      rcases split_fixed _ _ hb 2 59625 with hb | hb
                      · change boxValid ![409500, 205650, 59625, 220500, 404748, 186300, 47700, 204750] v at hb
                        rcases split_fixed _ _ hb 0 407124 with hb | hb
                        · change boxValid ![407124, 205650, 59625, 220500, 404748, 186300, 47700, 204750] v at hb
                          rcases split_fixed _ _ hb 3 212625 with hb | hb
                          · exact part106 v hm hb
                          · exact part107 v hm hb
                        · exact part108 v hm hb
                      · exact part109 v hm hb
                · exact part110 v hm hb
              · change boxValid ![409500, 225000, 95400, 220500, 400000, 186300, 71550, 189000] v at hb
                rcases split_fixed _ _ hb 1 205650 with hb | hb
                · change boxValid ![409500, 205650, 95400, 220500, 400000, 186300, 71550, 189000] v at hb
                  rcases split_fixed _ _ hb 0 404748 with hb | hb
                  · exact part111 v hm hb
                  · exact part112 v hm hb
                · exact part113 v hm hb
          · exact part114 v hm hb
    · change boxValid ![409500, 225000, 190800, 252000, 400000, 147600, 95400, 126000] v at hb
      rcases split_fixed _ _ hb 2 143100 with hb | hb
      · change boxValid ![409500, 225000, 143100, 252000, 400000, 147600, 95400, 126000] v at hb
        rcases split_fixed _ _ hb 2 119250 with hb | hb
        · change boxValid ![409500, 225000, 119250, 252000, 400000, 147600, 95400, 126000] v at hb
          rcases split_fixed _ _ hb 3 189000 with hb | hb
          · change boxValid ![409500, 225000, 119250, 189000, 400000, 147600, 95400, 126000] v at hb
            rcases split_fixed _ _ hb 3 157500 with hb | hb
            · exact part115 v hm hb
            · exact part116 v hm hb
          · exact part117 v hm hb
        · exact part118 v hm hb
      · exact part119 v hm hb

end Erdos128FiveCells
namespace Erdos128FiveCells

private lemma numerical : NumericalBound := by
  intro N a b c d f x y z t u v w j k hN pa pb pc pd pf px py pz pt pu pv pw pj pk
    hsum ha hmin hslo hshi hord hc hf helo hehi hrlo hrhi hrow0 hrow1 hrow2 hrow3 hrow4
    hn0 hn1 hcap hcut
  rcases le_or_gt (91*N/200) (a+b) with hlarge | hsmall
  · apply uniformBound N (a+b) (w+j+k) (x+y+z+t+u+v+w+j+k) x hN hshi
      (by linarith only [hlarge]) hehi hrlo
    · intro p hp hp' hm
      have hm' : N/2 ≤ 1*a+1*b+p*c+p*d+p*f := by
        linear_combination hm - p*hsum
      have H := hcut 1 1 p p p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp hp' hp hp' hp hp' hm'
      unfold cutEdges at H
      linear_combination H
    · intro p hp hp' hm
      have hm' : N/2 ≤ 0*a+0*b+p*c+p*d+p*f := by
        linear_combination hm - p*hsum
      have H := hcut 0 0 p p p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp hp' hp hp' hp hp' hm'
      unfold cutEdges at H
      linear_combination H
  · by_contra! hbad
    obtain ⟨hm,hb⟩ :=
      setup_model N a b c d f x y z t u v w j k hN pa pb pc pd pf px py pz pt pu pv pw pj pk
        hsum ha hmin hslo hshi hord hc hf helo hehi hrlo hrhi hrow0 hrow1 hrow2 hrow3 hrow4
        hn0 hn1 (fun q h => ((hcap q).2.2.2.2 h).2.2.1) hcut hbad hsmall.le
    exact allBoxes _ hm hb

end Erdos128FiveCells

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  normalization Erdos128FiveCells.numerical
