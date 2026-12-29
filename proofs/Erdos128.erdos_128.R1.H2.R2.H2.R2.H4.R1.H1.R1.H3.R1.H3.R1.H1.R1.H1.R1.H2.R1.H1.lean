import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-! Uniform cuts and exact rational linear certificates give the weighted-cut bound. -/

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
    (_hsum : a+b+c+d+f = N) (_ha : b ≤ a) (_hmin : 41*N ≤ 250*b)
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

private lemma vecAt2 {α : Type} {n : ℕ} (x0 x1 x2 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (tail)))) 2 = x2 := rfl

private lemma vecAt3 {α : Type} {n : ℕ} (x0 x1 x2 x3 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (tail))))) 3 = x3 := rfl

private lemma vecAt4 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (tail)))))) 4 = x4 := rfl

private lemma vecAt5 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (tail))))))) 5 = x5 := rfl

private lemma vecAt6 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (tail)))))))) 6 = x6 := rfl

private lemma vecAt7 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (tail))))))))) 7 = x7 := rfl

private lemma vecAt8 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (tail)))))))))) 8 = x8 := rfl

private lemma vecAt9 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (tail))))))))))) 9 = x9 := rfl

private lemma vecAt10 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (Matrix.vecCons x10 (tail)))))))))))) 10 = x10 := rfl

private lemma vecAt11 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (Matrix.vecCons x10 (Matrix.vecCons x11 (tail))))))))))))) 11 = x11 := rfl

private lemma vecAt12 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (Matrix.vecCons x10 (Matrix.vecCons x11 (Matrix.vecCons x12 (tail)))))))))))))) 12 = x12 := rfl

private lemma vecAt13 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (Matrix.vecCons x10 (Matrix.vecCons x11 (Matrix.vecCons x12 (Matrix.vecCons x13 (tail))))))))))))))) 13 = x13 := rfl

private lemma vecAt14 {α : Type} {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : α)
    (tail : Fin n → α) : (Matrix.vecCons x0 (Matrix.vecCons x1 (Matrix.vecCons x2 (Matrix.vecCons x3 (Matrix.vecCons x4 (Matrix.vecCons x5 (Matrix.vecCons x6 (Matrix.vecCons x7 (Matrix.vecCons x8 (Matrix.vecCons x9 (Matrix.vecCons x10 (Matrix.vecCons x11 (Matrix.vecCons x12 (Matrix.vecCons x13 (Matrix.vecCons x14 (tail)))))))))))))))) 14 = x14 := rfl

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
  if h : i.val < 4 then
    fun j => if j.val = 0 then b ⟨i.val, by omega⟩ else if j.val = i.val + 1 then -K else 0
  else if h' : i.val < 8 then
    fun j => if j.val = 0 then -b ⟨i.val, by omega⟩ else if j.val = i.val - 3 then K else 0
  else if i.val = 8 then ![0,-K,2*K,0,0]
  else if i.val = 9 then ![337500,-K,K,-K,0]
  else if i.val = 10 then ![K,-K,0,-K,-2*K]
  else ![-562500,K,0,K,K]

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
  fin_cases i <;> constructor <;>
    simp +decide [boundary, eval5, massPoint, K, Fin.castLE, Fin.succ] <;> ring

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
        unfold boundary lowerUpper
        split <;> simp_all
      simpa only [he] using h j
  · right
    intro j
    by_cases hj : j.val = i.val + 4
    · have he : j = ⟨i.val + 4, by omega⟩ := Fin.ext hj
      rw [he, (boundary_box _ _ _).2]
      simpa [raiseLower] using sub_nonneg.mpr hr
    · have he : boundary (raiseLower b i q) j = boundary b j := by
        unfold boundary raiseLower
        split <;> simp_all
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
  | 2 => ![0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0]
  | 3 => ![-41,0,250,0,0,0,0,0,0,0,0,0,0,0,0]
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

private def initial : Box := ![409500,261900,190800,252000,400000,199998,0,0]

set_option maxHeartbeats 3000000 in
private lemma setup_model (N a b c d f x y z t u v w j k : ℚ)
    (hN : 0 < N) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (pd : 0 ≤ d) (pf : 0 ≤ f)
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) (pt : 0 ≤ t)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (pw : 0 ≤ w) (pj : 0 ≤ j) (pk : 0 ≤ k)
    (hsum : a+b+c+d+f = N) (ha : b ≤ a) (hmin : 41*N ≤ 250*b)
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
  · simp only [Fin.forall_iff_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero]
    exact ⟨hN.le, pa, pb, pc, pd, pf, px, py, pz, pt, pu, pv, pw, pj, pk, trivial⟩
  · exact hN
  · exact hsum
  · intro i
    by_cases hi : i < 20
    · interval_cases i <;> norm_num [constant, eval15, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14] <;>
        linarith only [hsum, ha, hmin, hslo, hshi, hord, hc, hf, helo, hehi, hrlo, hrhi,
          hbad, hrow0, hrow1, hrow2, hrow3, hrow4, hN]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [Nat.add_comm 20 j]
      simp [constant, evaluate]
  · intro p q r s g p0 p1 q0 q1 r0 r1 s0 s1 g0 g1 hm
    have hm' : N / 2 ≤ (p : ℚ)/1000*a + (q : ℚ)/1000*b + (r : ℚ)/1000*c +
        (s : ℚ)/1000*d + (g : ℚ)/1000*f := by
      norm_num [eval5, massForm, massPoint, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14] at hm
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
    norm_num [edgeForm, eval15, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14]
    unfold cutEdges at hh
    -- Clear the denominators in the weighted cut inequality.
    linear_combination 20000 * hh.le
  · intro side s z hsz
    have hb : a+b ≤ (s : ℚ)/900000*N := by
      norm_num [K, massPoint, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14] at hsz
      linarith only [hsz]
    cases side
    · have hh := hn0 ((s : ℚ)/900000) ((z : ℚ)/100000) hb
      norm_num [eval15, neighborForm, D, L, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14]
      linear_combination 90000000000 * hh
    · have hh := hn1 ((s : ℚ)/900000) ((z : ℚ)/100000) hb
      norm_num [eval15, neighborForm, D, L, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14]
      linear_combination 90000000000 * hh
  · intro q hq
    have H : f ≤ (q : ℚ)/1000*N := by
      norm_num [eval5, capMass, massPoint, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14] at hq
      linear_combination hq / 1000 + hsum
    norm_num [eval15, capRow, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14]
    linear_combination 1000 * hcap _ H
  · rintro ⟨i, hi⟩
    interval_cases i <;> norm_num [boundary, initial, eval5, massPoint, K, Matrix.cons_val, vecAt2, vecAt3, vecAt4, vecAt5, vecAt6, vecAt7, vecAt8, vecAt9, vecAt10, vecAt11, vecAt12, vecAt13, vecAt14] <;> (try simp +decide) <;>
      linarith only [hsum, ha, hmin, hslo, hshi, hord, hc, hf, pa, pb, pc, pd, pf, hsmall, hN]

end Erdos128FiveCells
namespace Erdos128FiveCells

-- Left shifts pack certificate fields. Each reader masks out its own field.
private def bits (w start width : ℕ) : ℕ :=
  (w >>> start) % (2 ^ width)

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

private def selectors (rule : ℕ) (target : Form 5) : List (ℕ × Fin 12) :=
  [0,1,2,3].map fun i =>
    let term (j : Fin 4) := signed (bits rule (16+5*(4*i+j.val)) 5) * target j.succ
    let num := -(term 0 + term 1 + term 2 + term 3)
    (num.toNat, ⟨bits rule (4*i) 4 % 12, Nat.mod_lt _ (by decide)⟩)

private def auxRows (b : Box) (rule : ℕ) (r : Form 5) : List (ℕ × Form 5) :=
  (selectors rule r).map fun (w,i) => (w, boundary b i)

private def auxCheck (b : Box) (rule : ℕ) (r : Form 5) : Bool :=
  let t := total (auxRows b rule r)
  decide (t 0 ≤ 4*K*r 0) &&
    [1,2,3,4].all (fun j : Fin 5 => decide (t j = 4*K*r j))

private lemma auxSound (b : Box) (rule : ℕ) (r : Form 5) (v : Fin 15 → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hb : boxValid b v) (h : auxCheck b rule r = true) :
    0 ≤ evaluate r (massPoint v) := by
  have ht : 0 ≤ evaluate (total (auxRows b rule r)) (massPoint v) := by
    apply total_valid
    intro wr hm
    obtain ⟨⟨w,i⟩, _, rfl⟩ := List.mem_map.mp hm
    exact hb i
  simp only [auxCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hle : ∀ i, total (auxRows b rule r) i ≤ scaleForm (4*K) r i := by
    intro i
    fin_cases i
    · exact h.1
    all_goals exact (h.2 _ (by decide)).le
  have hmono := evaluate_mono _ _ (massPoint v) (by
    intro i
    fin_cases i <;> first | exact hv _ | exact add_nonneg (hv 1) (hv 2)) hle
  rw [evaluate_scale] at hmono
  have hK : (0 : ℚ) < (4*K : ℤ) := by norm_num [K]
  exact nonneg_of_mul_nonneg_right (ht.trans hmono) hK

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

private def mainRow (rules : ℕ → ℕ) (b : Box) (tag arg : ℕ) : Form 15 :=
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
  else if tag = 30 then scaleForm 90000 (cutRow (rules arg))
  else scaleForm 90000000 (capRow (bits (rules arg) 8 10))

private def rowCheck (rules : ℕ → ℕ) (b : Box) (tag arg : ℕ) : Bool :=
  if tag < 30 then true else
    let data := rules arg
    if tag = 30 then decide (bits data 8 10 ≤ 1000) && auxCheck b (data >>> 18) (cutMass data)
    else auxCheck b (data >>> 18) (capMass (bits data 8 10))

set_option maxHeartbeats 2000000 in
private lemma mainRow_valid (rules : ℕ → ℕ) (b : Box) (tag arg : ℕ) (v : Fin 15 → ℚ)
    (hm : Model v) (hb : boxValid b v) (h : rowCheck rules b tag arg = true) :
    0 ≤ evaluate (mainRow rules b tag arg) v := by
  unfold mainRow
  split
  · apply scale_valid _ _ _ _ (hm.2.2.2.1 tag)
    split <;> norm_num [D]
  split
  · rw [evaluate_scale, evaluate_extend]
    exact mul_nonneg (by norm_num [L]) (hb _)
  split
  · apply hm.2.2.2.2.2.1
    have H := hb (Fin.castLE (by decide) (0 : Fin 4))
    rw [(boundary_box b (0 : Fin 4) v).1] at H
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
    let payload := if tag = 28 ∨ tag = 29 then 15 else if tag = 30 ∨ tag = 31 then 14 else 0
    let word := bits data 0 (size + payload)
    unpackRow width word :: unpackLeaf n width (data >>> (size + payload))

private def proofRows (rules : ℕ → ℕ) (b : Box) (rows : List (ℕ × ℕ × ℕ)) :
    List (ℕ × Form 15) :=
  rows.map fun (w, tag, arg) => (w, mainRow rules b tag arg)

private def leafCheck (rules : ℕ → ℕ) (b : Box) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  let t := total (proofRows rules b rows)
  decide (t 0 < 0) &&
    ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List (Fin 15)).all (fun j => decide (t j ≤ 0)) &&
    rows.all (fun (_,tag,arg) => rowCheck rules b tag arg)

private lemma leafSound (rules : ℕ → ℕ) (b : Box) (rows : List (ℕ × ℕ × ℕ))
    (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid b v)
    (h : leafCheck rules b rows = true) : False := by
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hh : 0 ≤ evaluate (total (proofRows rules b rows)) v := by
    apply total_valid
    intro wr hw
    obtain ⟨⟨w,tag,arg⟩, hin, rfl⟩ := List.mem_map.mp hw
    exact mainRow_valid _ _ _ _ _ hm hb (h.2 _ hin)
  have hlt : evaluate (total (proofRows rules b rows)) v < 0 := by
    have hf : ∀ i : Fin 15, i ≠ 0 → total (proofRows rules b rows) i ≤ 0 := by
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      all_goals exact h.1.2 _ (by decide)
    unfold evaluate
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 15))]
    have hh0 : (total (proofRows rules b rows) 0 : ℚ) < 0 := by exact_mod_cast h.1.1
    have h₀ := mul_neg_of_neg_of_pos hh0 hm.2.1
    have h₁ : ∑ i ∈ Finset.univ.erase (0 : Fin 15),
        (total (proofRows rules b rows) i : ℚ) * v i ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf i (Finset.ne_of_mem_erase hi)) (hm.1 i)
    linarith
  exact (not_lt_of_ge hh) hlt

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
  | .close count width data => leafCheck rules b (unpackLeaf count width data)
  | .split i q l r => check rules (lowerUpper b i q) l && check rules (raiseLower b i q) r

private lemma sound (rules : ℕ → ℕ) (v : Fin 15 → ℚ) (hm : Model v)
    (tree : Tree) (b : Box) (hb : boxValid b v) (h : check rules b tree = true) : False := by
  induction tree generalizing b with
  | close n w d => exact leafSound _ _ _ _ hm hb h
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
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n e r m cu cv sizes edges A B T row er hne hn hA hAB hsumR hr9 hr2
    hsum hz _ hcolor hpair hsame htotal hemin _ hemax hrow hArow hBrow
    hermin hermax _ _ _ hcut
  have huv := hne.symm
  obtain ⟨cd, cf, hvd, hvf, hud, huf, hdf⟩ := otherColors cu cv huv.symm
  have pick : ∃ cd cf : Fin 4, cu ≠ cd ∧ cu ≠ cf ∧ cv ≠ cd ∧ cv ≠ cf ∧ cd ≠ cf ∧
      sizes (cd, false) ≤ sizes (cf, false) := by
    rcases le_total (sizes (cd, false)) (sizes (cf, false)) with h | h
    · exact ⟨cd, cf, hvd, hvf, hud, huf, hdf, h⟩
    · exact ⟨cf, cd, hvf, hvd, huf, hud, hdf.symm, h⟩
  clear cd cf hvd hvf hud huf hdf
  obtain ⟨cd, cf, hvd, hvf, hud, huf, hdf, hdfSize⟩ := pick
  let C : Cell := (cv, false)
  let D : Cell := (cd, false)
  let F : Cell := (cf, false)
  let qn : ℚ := n
  have hqn : 0 < qn := by dsimp [qn]; exact_mod_cast (by clear * - hn; omega : 0 < n)
  let mass (i : Cell) : ℚ := qn * sizes i
  let edge (i j : Cell) : ℚ := edges i j
  have mass_nonneg (i) : 0 ≤ mass i := mul_nonneg hqn.le (Nat.cast_nonneg _)
  have edge_nonneg (i j) : 0 ≤ edge i j := Nat.cast_nonneg _
  have ez (i j : Cell) (hj : j.2 = true) (hju : j.1 ≠ cv) : edges i j = 0 := by
    have hc := (hpair i j).2
    rw [hz j hj hju, Nat.mul_zero] at hc
    omega
  have ez' (i j : Cell) (hi : i.2 = true) (hiu : i.1 ≠ cv) : edges i j = 0 :=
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
    exact castRow cu cv cd cf huv.symm hvd hvf hud huf hdf edges ez i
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
    rw [cellSum cu cv cd cf huv.symm hvd hvf hud huf hdf row
      (fun i hi hne => by dsimp [row]; simp [ez' i _ hi hne])] at htotal
    have hh : (row A : ℚ) + row B + row C + row D + row F = 2 * (e : ℚ) := by
      exact_mod_cast htotal
    rw [rowA, rowB, rowC, rowD, rowF] at hh
    linarith only [hh]
  have residualE : (er : ℚ) = 2 * (edge C D + edge C F + edge D F) := by
    dsimp [er, T]
    simp only [residualSum cu cv cd cf huv.symm hvd hvf hud huf hdf]
    push_cast
    change edge C C + edge C D + edge C F + (edge D C + edge D D + edge D F) +
      (edge F C + edge F D + edge F F) = _
    rw [diag, diag, diag, symm C D, symm C F, symm D F]
    ring
  have totalMass : mass A + mass B + mass C + mass D + mass F = qn ^ 2 := by
    rw [cellSum cu cv cd cf huv.symm hvd hvf hud huf hdf sizes hz] at hsum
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
      rw [cellSum cu cv cd cf huv.symm hvd hvf hud huf hdf _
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
      rw [cellSum cu cv cd cf huv.symm hvd hvf hud huf hdf _
        (fun j h1 h2 => by simp [ez i j h1 h2])]
      change edge i A * weights i * weights A + edge i B * weights i * weights B +
        edge i C * weights i * weights C + edge i D * weights i * weights D +
        edge i F * weights i * weights F = _
      rw [wA, wB, wC, wD, wF]
    have h := hcut weights bounds hm
    rw [cellSum cu cv cd cf huv.symm hvd hvf hud huf hdf _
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
  have hMassOrd : mass B ≤ mass A :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAB) hqn.le
  have hMassMin : 41 * qn^2 ≤ 250 * mass B := by
    have hh : 41 * qn ≤ 250 * (sizes B : ℚ) := by dsimp only [qn]; exact_mod_cast hA.le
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
      exact_mod_cast (by simpa [B, C, add_comm] using (hcolor cv).le :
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
    have hh : 4*(e : ℚ) ≤ qn * ((sizes A : ℚ) + sizes B) := by dsimp only [qn]; exact_mod_cast (by simpa [add_comm] using hemax : 4*e ≤ n * (sizes A + sizes B))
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
      exact (by exact_mod_cast (by simpa [mul_comm] using hArow : row A ≤ sizes A * sizes B) : (row A : ℚ) ≤ (sizes A : ℚ)*sizes B) |>.trans
        (neighborCap s h hs))
    (fun s h hs => by
      rw [← rowB]
      exact (by exact_mod_cast (by simpa [mul_comm] using hBrow : row B ≤ sizes A * sizes B) : (row B : ℚ) ≤ (sizes A : ℚ)*sizes B) |>.trans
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
private def cutsBlock0 (j : ℕ) : ℕ :=
(if j < 32 then
(if j < 16 then
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x687c580ada530695c580acb53004bd800aa05300c095c02037e05958580a8d53007a1a408986e008f2400a665303944d016e016004cd640f2022005196411344c003458811b43a00a9e4000977e00481640f95220370cac072b0e02435b80a405301dc044003762
else
0xb64ef81af71602c014c032a5700c6e640ac55300505f801df6000cb55c1bb5160866ce82d8dbe0aa8888255f2b07b0d4c026d6902bc54c1b4716005c1f821c63a00921a403255702ad94c03285700a064000f27e002ad88027990006c9f8015a5906aec581e8753)
else
(if j < 3 then
0xe6d5c2dcbbe094ccac1ee95300d415c21e93a02c654c030c99008ba40020e7e00c995c0af2530d465300176600b6eaf826233407ac94c03575700729f80ade5308848e80311570093a4002cd6907aa54c2d1fd00aa10883015430b586f8008566009d1a41ed953
else
0xde95c2dc5be0977cd01f455300e895c1a50ae02d814c1a30160e76ef8024f690e74af80b435307bed4c251e2b0b676f803b15700745800b2c5300c426403645706a685821943a00d895c3de6340ea50880b2553006918001ae7e009a640033b5702c154c2af722))
else
(if j < 6 then
(if j < 5 then
0xe755c41f6be067e8580b2753008eda403355702c294c02247e07b214c2dc1be00925a41a791602bb54c21df3a00c5e6403165707cc94c25d0340b6baf80019660e736f81a68ae02d9d4c1a15160e70ef801ab6002d254c03845700609800b4053068ec5821b03a
else
0x8600e802666902d414c0b475300ded5c018960093b4ac2a672207c454c0285690945cac1eec530b68ef82a91220099da4216b3a00d9d5c0b3a5300985a41a58160d3bd300b33530079df801b26000d995c033f570d3e53002456902c4d4c1eff530061d802dd2be)
else
(if j < 7 then
0xb3db401edf53005799802446007c414c00bb6600af1a41ecc530ab848800b86600765802d3bd0092b8ac2da5be07d214c24d82b0b6d6f81f235300f295c01b36002dd14c1a61ae06780581a0216006e58003865708614e839d1be02d5d4c0b6e5306996b839ccbe
else
0x68eab80158600e7cef80b375300dbd5c3df4341082af8012e6000d955c0b2d5307d594c4b9553065f0584b935307bbd4c0b4f5306698580b14530676c580b415306748580b06530683458472b5306a143819a41612c094c15f71602ad54c06b30e11acd4c2a6022)))
else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x2e114c1f7e530972cd01a63ae0b762f839e1be0d354a40b9c530691eb834fb29068deb839efbe07d614c2df2be09780d01a67ae0689eb84220be06b0c380b8f530d430a40b715310856f81a30ae093c8ac2ddebe00995a41f2053107f6f819ee1602d514c3dea34
else
0x1082ef80b615310802f81a3bae02d114c2dd4be07e854c1a8cae096a8d01a48ae10816f80bdd530d30ca42de6be0694ab834df2907e9d4c41fabe0d308a40bbf5306b54381a35ae0b702f81f6953096f0d01a9bae0695eb819d61602e894c1a60ae067d05839e5be)
else
(if j < 11 then
0xd290a441f7be02001480bc253068e6b84206be0d324a41a95ae091bcac2db8be07dfd4c1f5b5306a0ab824992b0b722f81a59ae02eb94c19c2160d351301a5cae02ea14c39e0be02e054c1a4bae0b7eaf81f6e53068a6b84221be07cd94c03e057068cab819bf16
else
0x12f794c34f02906912b825cd3407e3d4c1a56ae0b822f81a1dae108e6f81aa70e0d3c4a40bca5307ddd4c2a73220b70ef824a82b0ab3488015c6607ccd4c0236600b46f401f625300781982dbbbe00afda425d73407c794c25a33407edd4c2dddbe06a16b81a4aae))
else
(if j < 14 then
(if j < 13 then
0xb7cef82593340702a201a36ae1087ef8085f880d244a41a3cae13906f819591607e954c2e11be0693eb81a15ae02f594c1a910e0d36ca4423abe14ed0b81a69ae0b80af81c438807f614c241c2b0b7aaf81a7bae111b22034a729138aef81a3fae06a24384e45be
else
0xd1f8033e57045a4e8011e62005616402e79000dfe1c353929068a83844286a06b72b852f92e187b2f853672e1883af85fdea306ab6b834bc29168f2f81a550e06578584b9d5315173b81fde530b792f824202b06bd6b81fc9a30d25ca44e26be0698ab81a74ae)
else
(if j < 15 then
0xd461300343570447d3003005700f1e1c03049902a794c02806907b9d4c25352b00e655c0b175300d395c350e4c00a8da402826908584e80af0530d1950c03245707abd4c02866000d515c25762b0a7dc8834b94302b714c352e4c00a49a403ac8702b254c02a990
else
0x75982a272200ab98030bd4307a154c02d8690a7048825042b07bf54c252e2b0a7ac8834434307b614c02646000d455c212f3a0d1010c02896900ca55c0afe530d3fd3035054c02bad4c02c96900f2a1c030e9902b114c032c570d25d0c21403a00a4da40ad853))))
else
(if j < 24 then
(if j < 20 then
(if j < 18 then
(if j < 17 then
0xc4a6434d44308480e803448702b0d4c02f8690a6888825612b00da95c1ec153084f8e80aef530d3c90c03235700db61c02e39000ca21c0ab45300b85800167660607f941eca530b406f82cded007a594c29ca2200c65802cf7be060df940091660b403402d26be
else
0xf3fcac0b1f530d34d0c0358870f514d002f86000b398021213a00d315c0372870d3710c0b165307b4d4c3521430a53488254d2b00e015c1ead6500c1e640338870d485300b025307b5d4c25583400c19a402cf6900e221c21123a0d3290c0afd5302b5d4c034157)
else
(if j < 19 then
0xbf98003775700c7e6434b84300e361c0b24530d3d53002f36900e0d5c251b3400d01800b105300c2da4035187083e8e835064c02abd70034b8708418e80aea5300d41a425383407c294c1f275300dd95c293e2209384ac0b3d5300bdda40377870d2c90c395922
else
0x2c0d4c02b5690d4513003af8707bad4c1e835c0a43c8854a1b80b247401ea7531526ae05464ee0a5b4882cb9d00799d9425023400f195c34984309428d01f055300dc61c03a45709414ac29442207bf14c34c14300cb5a434ab4302d294c03795700e421c20ed3a))
else
(if j < 22 then
(if j < 21 then
0x2cf94c02626000b8da40b5e5300e815c3432430f35cac34574300a85803d67340f3f8ac00027e009dd803435430f470ac39cf2200ae9a4345b4300f161c34a74300ebd5c1ef953095c8d034904300eca1c0b2a530f4c0ac03a48702c8d4c39a8220d27d0c02d569
else
0xe295c02cb6000e9e1c3d573400bc9a40386870b3daf81f30530a5dc882cd2d0000a19802f66907c2d4c2ce5d007d394c03a157092d4ac34244300b99a4298c2200df15c02ce6902d954c34e64c00e055c34484300f521c2570340a6d0881f2853009ed80344c43)
else
(if j < 23 then
0xe5448803b58700b198034844300dc55c0397870841ce802f99002d694c038b570d19d0c0b515300ed21c348a4300db15c21133a00e4e1c24c22b07d554c03b45700bd58034704300c05a403aa870f4b0d00b53530f4d0d002fb6900e2a1c3491430f538d0347543
else
0x2e154c03a3570d0c10c3cb02b0e6008803855702da14c34534300f221c3ccd2b07d094c0359690a488882caad00028198030e6007c754c2cbfd000f715c031e6909460d01f61530d1850c393d2202de14c3ca92b00e415c02da6000eda1c3cbd2b02d914c346343)))
else
(if j < 28 then
(if j < 26 then
(if j < 25 then
0x2e094c039a5707dd14c2524340a58c883c952b02e314c02b2600e5e08834224300a79803cb32b0e5908802f06902d6d4c03d5870d1150c3d3f34000b9980326690b30b4003cc570d0b90c02d7600f474d00bac5300f261c344f430f298ac030769092b4ac296722
else
0xab58003635702cc54c3482430d2210c033c570d3e9300b115307de54c033c600b382f801726600ca1a41f9a530940cd02ce6be02ecd4c3420430f1b8ac03b8570f204ac0b9f530d0850c03236907df54c0b955300c25a43441430f230ac3d1e3400f5a1c344243)
else
(if j < 27 then
0x92ccac02a96007d694c34164300a3980037e5702dad4c0b4e5300b89a403e2870d385300b45530d0f50c00667e00b96401f0f53094f0d0345e4300ec15c02e86000eae1c038f5709514d01ef35300f321c29972209464ac1eea5300af18003cd8702ce14c34e34c
else
0x7d194c2cd5d000b258029692200f255c2cfabe00e7d5c2ce8d00a648881f21530b35340031c690a5b8882cf8be07ced4c343a4300ae1802d0cbe00f1d5c2ce6d007c594c02eb690d01d0c0b725302d554c342b4308410e8001e7e02d2d4c02ca690d37930298722))
else
(if j < 30 then
(if j < 29 then
0xc45a403cf870d1a90c031d6900ec21c03ce8700e395c03ad87083e0e8346e4300b55801f6c5309438d003206902df94c02dd600d1590c03c38700e455c34dd4c00bed8003975700e8e1c038d570d37d3002d26000f061c03a0870a5e4882cf3be07ca54c2cd1d0
else
0xeb15c0387570d3653003289900ad9800b75530a490881f3a530b2a7402cbfbe060a794035c690b2b74029172200f795c033e6909310ac03b3570a5008802f3600d1dd0c291b220b2b3401f4d5300cf9802cc0d00d1f10c0311600d11d0c032269083a0e8344943)
else
(if j < 31 then
0xd04d0c3c672b00b718039362202ed94c03b9570f1ecac02c86000135f83949220d0510c25073407e254c03256902e6d4c34cd4c02e214c248b2b0d0550c03cb5707e014c0b92530d33d3003a55700bc5a434d34c00a89800b7f53092a4ac295f2207d8d4c343743
else
0x839ce82cc5d00b3a6f802fc6007ead4c29332202ef14c03389900f555c34274302e2d4c34284300f015c030790083c8e80b985300edd5c34294302ded4c2937220918cac2ce8be07e994c032a690e4c8880bb9530d0350c03cd570f190ac0ba55300cc26434c64c)))))
else
(if j < 48 then
(if j < 40 then
(if j < 36 then
(if j < 34 then
(if j < 33 then
0x9528ac1ed553085d8e834124302c114c03395700951a43d7e2b02b754c0310570e9b088185caf0b1775800045f07d494c02b1660615ebc007e5607c394c1815e50b336f803146007da94c2ce4be091a0ac00cd6600cf1a42cdfbe07d3d4c24872b00cf664548ab8
else
0x329f83d2f2b00889803411430e8788803615709424ac2d6dbe07c314c02ad6906b5c5821643a02cfd4c03149900de15c01f86006bec583cfd2b0053df83a4522004ddf83d1b2b009f1a403595702c854c218d3a02c614c034f5700a5a402d5fbe0a93488029d69)
else
(if j < 35 then
0x2e194c02aa690f5e8d03ccc2b02da54c02356002d7d4c3d983400449f83da13400f755c2d3cbe093d4ac02b36906de0580b5253084fce8009d7e00aada4036d5702cd14c21503a06f9c580b2b5306e90583cea2b001c5f83d082b0d0410c39f6220093180036b57
else
0xb52af8008c660b54af829dc22092a8ac1f755300b05a40b8d530e768883c942b0e57af8023a6002de54c39ee220f5d0d002266002dbd4c02c9900934cac0228600a814882d65be00df55c0b665300d7d5c1b1f1602d214c0212600b542f824ac2b0a7888802be69))
else
(if j < 38 then
(if j < 37 then
0x2ced4c022e6000465f80b32530b58af81f225309364ac2d73be0940cac2a3e2200e715c1efe5302d314c02046002d194c01917e0d3a9300b265300d4d5c34f44c00789802a14220b54ef802a46909460ac21533a00829800b125302bb14c020b60085a0e8257c34
else
0xe215c023f6000a99a4257f340b5a2f802186002db14c1ab21600dfd5c015b7e00a79a42d2ebe09298ac1f345309314ac2d28be07c614c02df6909620d002c5690b506f80b4253003d9f8211f3a00dc15c1b8316008cd800b395302d614c02b66906d3058031d99)
else
(if j < 39 then
0xb53ef8001e6607e314c2d58be00b19a40b995306abab81a8e1600e9d5c0b7c5300eb95c0b735302d594c34d54c005fdf802a16909584d01f81530095d802d55be00e995c395dbe0849ce80b935300e495c0b805300b464025693407d914c02bd690b53af80b7653
else
0x685f80b5c53009dda41a6716085e8e8036e5702cd54c2d83be00a45a4259b3407d5d4c3cc22b0e66ef803725700791803cdf2b0e6aef81a86160f6fcd00b2e530f41cac01ce6000609f81808af008f5981f31530b4faf801616607bb54c24862b07d1d4c257534)))
else
(if j < 44 then
(if j < 42 then
(if j < 41 then
0xa8d0881a97ae07e454c2d94be09208ac1a73ae0d298a439adbe02ebd4c0b91530f668d039a4be069f6b83cad2b0e6faf80b875302da94c39b4be0f32cac1f4453001299825a834008b1802d7cbe0a8b4882d87be092f8ac01fe60069feb80b7a53009e9a4037457
else
0xf1ccac3970be06ac2b80ba4530f244ac2d71be00ab9a4257d3402e694c398abe0f268ac0b7d530e60af83d8f3400a51a41f7b5309654d01f9c5309200ac2d98be06a52b80bb553069beb8349b2902e5d4c1a78ae0d2dca41a7aae0e6f6f80b8e53009fda40b7053)
else
(if j < 43 then
0x91d0ac01076606b2ab8246d2b07ebd4c1aa6ae02f214c3488290e5def83966be02ea94c3c762b0f5b0d0396fbe06a8eb824952b0b5d6f802b16906a4ab834ae2902e854c3c9d2b0e5e2f83a012202e0d4c3d89340e606f8004e6607e8d4c246e2b0e5e6f81aa9ae
else
0x6af2b80822880d1b0a43989be06a7ab81fc25309160ac2d86be06aa2b80bdc530d1d4a43992be0d248a40bbe5306a2ab82d82be09164ac1fdd5306afeb82a0b2206a6ab8399cbe0d200a4081a8806a86b80bdf530d1dca41a8dae0d274a40bb8530e64ef81f8d53))
else
(if j < 46 then
(if j < 45 then
0x2eed4c39a3be02e794c1a91ae02e514c1a76ae069fab80b77530e6cef825823407cd54c34cb4c0e666f834d14c068a85839a9be00aea4001de7e08554e8399abe0e646f80b6353069205839aabe02cf14c01bf7e0076d801fc45306beeb824332b090c0ac1c0052
else
0xe5daf8347d2906b1eb82d5dbe09564d01f9d530e5baf80bb05306aaab81aacae07e514c2d78be091d4ac0ba75306a3eb82d70be09250ac29ff220e602f80b8a530916cac258e3407db54c006c6602f054c39bcbe06a1ab821413a06a3ab839a2be06a26b839acbe)
else
(if j < 47 then
0xd228a41a9dae02f114c34c94c06a96b80290600911cac00a96609590d02d5ebe0e5d6f834bd4c06afab80bd45306b16b821183a0e58ef834c24c06aeab80ba3530e5b6f83988be02eb54c1f835300f095c039e5702e414c244d2b0a75c881fba5306b06b80bce53
else
0x7e614c02a8660a7e8881f1f530080d98016066009b5801f54530b56af824082b07f694c1af6ae06b82b82d6fbe090c8ac1fb6530e61ef808318806abeb8345a290202e20397ebe0d2e1301ab7ae02f9d4c1aa2ae0d194a4082a8806acab80804880e5fef80be253))))
else
(if j < 56 then
(if j < 52 then
(if j < 50 then
(if j < 49 then
0xa298002cc6900bb1a42d17be09258ac1f6b530e630883d40340f2c8ac399f2209280ac2d31be0e6cc883cbc2b0e71888024e6009578d003735707df14c2d1bbe0a640883d56340d0390c29b92209304ac03b65700b41a43d6d340f380ac340f4300975802c93d6
else
0xb3ef401f9b5302ed14c3d483406b22b8394bbe0f200ac3954be0f228ac0b96530f278ac00906602f554c3942be02edd4c3d46340e4eef824832b00089981f90530e55af83c872b0f294ac00e8660b456f803246907d9d4c1f8853094d8d02d1dbe02e814c3d3834)
else
(if j < 51 then
0xf440d0390abe001ad980008660f1a8ac2d05be07e894c0069660f1d0ac03e15702f014c3d363407e7d4c01686607f054c2cead000a95801adeae02f6d4c3c462b0e4daf83c592b06b4eb83941be02f1d4c03d75702ef54c392fbe0f4c4d003c3570e4e6f8027660
else
0xf158ac3926be02f794c1afdae07ec14c1809af007c1981fd3530a4ec882cc3d00e3f6f83c332b06c62b80805580e422f80bda53000a5980bd0530f140ac03046907eb94c2cd7d000be9a43c5a2b0e44ef83c6d2b02ea54c3c772b0f22cac2cefbe003b5981fc853))
else
(if j < 54 then
(if j < 53 then
0xf410d0390ebe06c66b81fe7530e4aef8081c880d140a40be4530e46af81afaae0f0f0ac0bd1530e492f81aefae0f488d05756b70706d601c1c8806c3eb8343629020fe203917be0e442f83c2f2b0207e201b15ae003f9981fdc530f484d008168806bdeb8392dbe
else
0xf1e8ac00f47e00ea95c39832200bae4003c15707dd94c2d19be02e254c2d34be0a6bc88249e2b0099d800b625300325f803985700a018002446615d56dc1b32ae093c4d01c288806c36b83915be0d0a8a408458802096203903be06c4eb834342906c1ab8081188)
else
(if j < 55 then
0xf595c1f8a530b4eef802b7690b46af81f5953091f0ac00646607cf54c2d14be0926cac02ff90083f4e85483b807e654c2d21be004b5f834c44c00ee95c02ab6000381f8210a3a00cd26402c86908444e81b201600b45a42533340b482f81f93530f1b0ac0ba653
else
0x6b4058016d7e09494d01fcd530b4b6f80be0530d160a41adbae0d1aca4393fbe02f354c1ad0ae094b0d01ae1ae0f4acd00bc35306b4c583997220e4e2f83c622b0e4d2f83d3a3400b49a42d42be0950cd039aa220f198ac0bba530e526f81ac6ae06aeeb83953be)))
else
(if j < 60 then
(if j < 58 then
(if j < 57 then
0xb412f800056606df4583d1a3400269f8395d2200b9da403316907ed54c00fa660e4cef80be6530e4f6f80bd3530d2e9301aecae0b4a6f802fc6907eed4c0bc953083f8e81adfae0d2fd3003c45706b52b802f49015157b83948be00b51a43952be00a098002ec90
else
0x91acac295b2202ec94c030290093d0d01fdf5300ccda4080c880f3d4d038fabe06c5ab83906be06c2ab80098660b3b6f824fa340f128ac3d07340f428d002ca6000f215c244e2b0b42af81fb95300bb5a41b36160e5b0883c532b0e446f839702200415f802a060)
else
(if j < 59 then
0x5b19824262b06cceb81c018e0b3d6f8342b290204a2038f8be06bd4581b11ae06c52b80802580d0e8a4392e220e3d6f80be7a40e412f81b07ae00c4a402ceebe09110ac38f2be02f654c02df6002f194c0340990b42ef803156909444d01fbf5306bf2b802d460
else
0x6cc2b81c15880e402f8082c880d0a0a40817880d0eca41b04ae0e432f81b12ae0703220391ebe0208e2034322906bceb83445290e4a6f8080e8806b9eb82d10be06c5eb81fd65309434d0344e290200a201af8ae0f470d00bd75306bb6b83923be07f194c036a69))
else
(if j < 62 then
(if j < 61 then
0xd074a40832880d0c0a4081e8806c0ab825053406c42b81c198806bc2b8391cbe0d098a40829880d0e4a43928be02052201ae4ae0942cd01fe1530b44ef834432902012380309900e486f81aeaae06caeb824e934070d6202cffbe06c2eb8341f290212e202cf9be
else
0xe52af81adaae07f254c24452b06b8ab82d4bbe02005901abdae0013d98346e2902f2d4c1ac4ae0f1a4ac1fb9a300c659803846015e1adc1c185807f654c01d66606ca6b853a52e0710a202d02be0d04ca408518806c26b81b2eae0b3eef81c22880e3faf81b0eae)
else
(if j < 63 then
0x901cac1c21880b56ef81ad5ae06adab80849880d144a41b35ae094b4d02d2fbe09484d01c16880b4e6f83950be06b46b8343d29020d62008138806b62b834592907f554c3462290e592f808088806b0ab8395cbe0d1fca41c08880b4daf8344829020ba203951be
else
0xe496f8085e880d064a4016966070ce2053c52e02162201aebae0d088a4393cbe06bc6b8343f29020de20539b2e070ba201b2cae0b522f81c5b88021ea203961be0d080a41c3088094c4d01ab3ae02142203446290713620539a2e0b516f81acdae0e58af8087388))))))
private def cutsBlock1 (j : ℕ) : ℕ :=
(if j < 32 then
(if j < 16 then
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x22f6201afeae0d0a4a41c75880226620394cbe06b96b8340529070fe201c3f5814d64b81c635806ca2b81c68880d0c4a437d6420221220340d2906c22b8086488070ed601c41880d05ca4393abe06ba6b8083d880d0cca41c585814d5cb81b2aae0df9108087e88
else
0x7006201af4ae0e51af808198807f814c2d51be06b76b81ab8ae0d15ca4080f880e56ef8347429071fa201c7e5806d92b824e5340729e201b1eae0df81082d18be0230e2037b64206c0eb81c82880d078a437e14202282201c9a880d00b2c1b20ae0df0d083935be)
else
(if j < 3 then
0xd170a41c3e880215e203974be15d6adc01c46607011602d35be07f1d4c241d2b0b4fef81c31880e536f808438806b2eb8251c3406bcab82d37be0703e201ad2ae0d108a40820880e516f8394fbe06b3eb83959be14f80b81c248806bbab81aceae0e53af8083c88
else
0xd008a41c4e880d0bca42d25be06b9ab8340b290b47af8250134070b6201b0cae02112203931be07109601c4a8814cf4b81c19580d044a408888802196203955be0d0b4a43973be0d0d4a4083a880e5aaf82d4cbe06ba2b8343829071a6200881880e57ef8341429))
else
(if j < 6 then
(if j < 5 then
0x229e2008868806c06b83940be07162201c565809334d01b4cae070b560391fbe19ceb1837e74b06c7eb854c3a60224620341b290b422f81c618806c96b80871880df75081b05ae0d090a41c3a880212a20341c2906c86b8088a880d028a41b27ae0715620086b88
else
0xcce1c0ae65c0d425303d312b07221901c49580b1e7581fdca315eeedc1c9358074a9901c7288071a96052df2e0de9508392ebe023422037c642022c2201b1aae022b6203947be0df3d08393ebe06bfeb8340829022322037b24202326201b1cae0df4d0808aa88)
else
(if j < 7 then
0xd5e1c0b5d530d2a90c3d183400dc21c031f600f480d01f1c5300f6d5c54aab80a3348824f73407b017021093a07be14c03468700ca61c030b900d3c930033f8702ca54c20fc3a0f408d0033a870d3810c03496000e255c390a2200da55c0306990f428ac0b2253
else
0xe021c3c962b00ca98039032200dfa1c3caa2b00c59800b6d5300d2d8038ef2200d8e1c3cb42b00cd9800395570d2d90c0360870a4488824b62b00df21c349e430d2f50c03169907da14c035b690937cd03cf43400ca18034a44300dd21c3cce2b00ce1a434c243)))
else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x83a4e8249b340a26c881f7a5300d1e1c34d04300dfda40310900e2ec8820ec3a00cb21c24c4340a3108803418700d418034d8430f370d03ce33400c224038e32200c961c0191660b1ff401f535309300d01887af093a0d003786907cbd4c1f735309358d0349543
else
0xc6e401f865300e798024943400e01a43c9c3402e754c3c972b00d3e1c036d690d3110c03be5707d419428992200cda1c3ca13402d897020dc3a08380e838b42207c99701f605309304d0034c870f308d034c84300d49800349870f354d034cc4302d654c031999)
else
(if j < 11 then
0xf234ac0368870e320883ccf3400d961c034c690d2bd0c1fb35309174ac019d6600e7580037d8702f494c03856900d8a1c0382690d2d10c24b83400dcd8000526607e394c349d4302ead4c3cd03400de61c035d870f358d034ba4307d954c54b3b80a288882c67d0
else
0xe2848800586600de9800374690f16cac348c4302f154c24903400365983c983400e0da4036c870d2950c3c792b00daa1c34a84300d998024652b00d89a43c6f2b0d23d0c0bb15300e121c3cca3400e0a1c34924309210ac03d3570a3048803756000eb55c34ac43))
else
(if j < 14 then
(if j < 13 then
0xec95c34da4307c1d9424ee340838ce81ed65c15272e003179000e71a428c72207c0d4c28f12207b699434bc4300d3d8020da3a02cd94c03266000d59a420e63a00d35800334870d3c10c20f03a02c0994184fe50623ebc006e5609230d00bd8530f120ac038787
else
0x8350e80337990d1fd0c03918700d39800394870d2150c03768700d79a4248c2b00e321c03406900c4e40348b430a39c88035a6900cb180036e87093e0d003246000c9a6434db4c00c866434b14302d354c5495b807b817028ce220b1fb405457ee0d3693024c534)
else
(if j < 15 then
0x8344e8035c8700cb66420d53a0a25c88032b990d3550c037b6000dd98034c043092e4d034d74c02d0970033b8708378e82c89be07d2d4c1871af000a9581841e500dc98028c5220b20740004d6609380d01f5e530b203401878af0011d982c96d000dad805492b8
else
0xd81a420d93a0d2810c28742215296e003c76909264d0249e3400f9ea01f1f5c00cea6420c53a00d9e1c032b9008318e834ae4300e2d80035f8702db17020ca3a00efd5c037e690d3213034cc4c00c9a4003636000e595c34d24c08348e8032f9900e7d8024792b))))
else
(if j < 24 then
(if j < 20 then
(if j < 18 then
(if j < 17 then
0xd2050c3c9f3400dd5a4248e340f238d003846908340e803726900dd61c349a430f244d00367600e2b4881fa453092bcd0347e430f194ac038f870e2f48803546000d49a40353600f2c4d00389870e350880351690f1f0ac3486430d28d0c24b43400f515c037387
else
0xe761c347643090ecac1fd05300e818034744302f854c3c873400e621c03968700da18003df5700e99a428952200df180039a8708330e85496b80d1ed0c24ad3407ea94c34c14c00e561c03646900ddd8003249009228d01fca5300e9da4389a220f108ac039287)
else
(if j < 19 then
0xee21c03026000ede1c3d03340d17d0c0322600e458883ca02b00bb98000a8660b25f4028ed220f1d4ac0341690f24cac033f690d1ad0c3c9c2b00bfd803cba2b0e4c488038e870b13f40187faf061a2bc004c560a278881f7253061f2bc2c69d0000c958033190
else
0x199983c572b0034d982916220d0b10c3c612b000c59803cb870f1fcac03966000965982ca9be0b257401f8b530a3dc8824512b0a3a8881fac530d1650c03476900eea1c03366900ee61c3ce134000099824d0340d1e50c039c870f39cd01f87530f3c8d0345d43))
else
(if j < 22 then
(if j < 21 then
0xd2010c3c6b2b0b2c6f802bd66060debc181ae50b267401fe653020622038a2d00020d980802a00d0790c034b690f0f4ac343c4302f8d4c3c512b0001d980bcf530b2bb401fc0530d07d0c3ce6340d0f90c03d7870e4a888343f430f1e0ac0178660035998342a43
else
0xf2b8d0036969020116003bc870d1610c0358690f2fcd003bb8700019983472430f310d0039e8700d51a41c046a0b1a3401867af0098598038a690f248d003b3870f098ac011a6602049600364600201e200379600f29cd0010e66006119800ac660f314d003b187)
else
(if j < 23 then
0x706960081c8e005ed98388ed00f048ac012966020716038cf220f070ac0122660f0c0ac3cc0340d1190c00a2560b1d6f81fd4530704560185eaf00efa1c082b580f230d03454430f080ac03bd870f0a8ac0806a000e8a1c03a18700ddda41fd25300e1da42c82d0
else
0xe22f40083f580d060a4082c58020ae203897d00d0750c38dc220e2d2f83c162b00db1a43439430f2e8d000c46600f621c080e58060eebc1c309a070d5a80861580e23af837e64b0e20f4008488802135603876d00e2a0880843580f020ac0181660702e801839af)))
else
(if j < 28 then
(if j < 26 then
(if j < 25 then
0xf3a4d00305600d1450c03a9570f3b0d0030a9000f121c03a68707275902c7bbe070a1601c4e58074fd901c4588060cabc388bbe06037940866580df64a81b7dae02136203899be0d0710c0849580e1cf4003d9870e1ff40343843020d5601c128e060c2bc2c9bbe
else
0x60eabc184eaf00db18001016600f461c2c9ad007ef94c28e42200d99a4032d6000eba1c548eb800f421c20dd3a00c95801fb85309140ac344d4300f1a1c3cd8340e3ec883c682b09338d003a9870d1710c3c632b0e3a088346d4307e494c345243093acd0032769)
else
(if j < 27 then
0xe2faf800a2660047d982cb3be020099020e23a0f0dcac3431430f12cac2cd0be07f2d4c3c402b0e43c880bcc530f114ac02f1600d00d0c03d1570f150ac002a7e00cb1a4391e2200f8e1c03dd8700cada43433430f1c4ac03dc870e48888031b6906146bc017d66
else
0xf09cac38a8d000c698038f42200d12642cb4be08358e808039a00cf5a43c442b0d0950c28f8220b31af81fd7530b29b4024dd340b34af80be5530f0e8ac3907220d0190c007f7e0018d982cb0d00a430881fb45300c19803426430b2def81c098806d42b83cbe34))
else
(if j < 30 then
(if j < 29 then
0x2f5983c382b0b20f4028bf220f2a0d0344b430202960003e660f104ac010a66092a8d00367690e30488345a430d1a50c3c5f2b0609abc039860008619803866907055602c9bd00b2e6f86745c600c8e400342690204160389dd002086200821580e384883c142b
else
0xf4a1c03459907f928c3ca234020356003556000dada43c3b2b0e3348828bd2208338e834bc4c00d05801c1d5806102bc1c1a880e25c880831580f20cd0081d580d1110c3c94340e2a888082e580f218d03c1a2b00f0a1c081b580b1ab400212660f054ac3c242b)
else
(if j < 31 then
0xf040ac035d6902051601c02580615abc0080560614ebc1fc55300f4e1c6b57cf060dabc1c23580703e803403cb020d160342f4300e31a43f902e0f004ac08255800f021c032890020816038a72207012202c6bd00e24c880816580f078ac0803580f254d0008a66
else
0x20ed60387bd00d00f243870d00212d60387cd0020e160342d4300f7a1c53832e070c5601808e50e28af80842880d01ca4341a29020c220340c430e2bef81b6dae0e28ef85773b70e253403c062b06d7eb8082d880704a202c99be0704d603888d00209d60080c8e)))))
else
(if j < 48 then
(if j < 40 then
(if j < 36 then
(if j < 34 then
(if j < 33 then
0x702d60017e660b26af86744c61ad673c20c83a19d1b185494b8020a96038ba220e21740342343071656052c72e075c5901c508806e2ab80863880df09083887be02175600856880df41081b8bae0e216f837e2420e256f81b7cae0216160084e5815e66dc386ed0
else
0x6deeb81c40580b1f6f83880be02145601b8dae0df9114578bb7020f9602c9ebe070f160032a900211e20389ebe0df8ca838acbe0d03ca408475806db2b834012906016bc38a0be06d7ab838aebe020ce201c1f5800de18028a92207076202c78d00b232f82c84d0)
else
(if j < 35 then
0xa1c88854b9b80e2508803a56900cca1c34e34300e8da41c206e0b07f581fdaa30b1def82c3fd607e594c1861af07cb2d42c33d007b21702c64d007405901c3888060a2bc1827af0705d601c126a00f15801c5e580219a203883be0df150837df450e24af8085b58
else
0xd661c34b74300ed9800342870f14cd00bb05c00edda438662200f2da43c69340836ce80baa5c0f1b4d0000054152c6e0032290091c0ac2870220f1d8d03c893400d521c0393690e1e888033c8702e25700b796508360e8388d2200ce61c24723400c8a641fa053))
else
(if j < 38 then
(if j < 37 then
0xdae1c386d220f0c4ac080758021399003b560006f1981893af091acd0081158006899803a1600f160ac00e0660d2b50c03668707ddd70284c2209130ac1fd15309124ac2849220d36d0c1f9c65152fae0082f640f0d4ac035b870f140d003ca600f18cd000a666
else
0x224190188baf07f968c08c1640205d60038b870f1c0d008036a0f0d0ac00fd660d21d0c3c733400e8980036f870f214d034a24300e39801c166a06262bc2c1ed60620ebc09da64020e5603fdd2e0f04cac08216a0091d98348d43024a99038592200f31a43c1d2b)
else
(if j < 39 then
0xd161c032c900d32930383f2200a319800095f0e114886f55870d2ed0c801e581f7d19054c4b80f114d008d56400cfa1c2c34d01ef8d4c1890af1e079a877cd691c0d5a83c4c341be3a1c34834302099a83c0d2b00eeda40298660f138d0081e6a00ee9a43c6034
else
0x6216bc803c5821e261c80296a0624abc3c3b341bdda1c189aaf1c0a5a86f6d870f104d02820221e0cd906b3acf1bd7e1c18a9af20071a83c0e2b1ad7ef4033a6602055a83c3d3400d7a1c03de600f0acac34c74c152f2e0080c6a0e0ac88099d6400d221c3c3f2b)))
else
(if j < 44 then
(if j < 42 then
(if j < 41 then
0xee1a4034a8700cf61c3860220f148ac03a3600e1c0880361870f1fcd034b04300e51a434b3430f1c4d038732202df17034ce4c24f814c2fe01d26eb194881c6a21d32f434cd4323322e03c1e342507d60241e3424425903c2f3421daa1c8c9daf220b5a83f012e
else
0x82f0e80337901527ee020be3a091a8d01fbd5300f29a40b95650d3013020c03a00ed18034c34c07e1d94244b2b0a12c88189caf090a4ac2847220d31d0c54afb80a1bc8801e566091bcd003c860020256008926400ee5a43c5d340e1308820c33a02ed9703c5e34)
else
(if j < 43 then
0x711190186eaf09050ac3c68340d1e90c03a9690f06cac3c2e2b00e3d80347d430e21c88037b8700e59a428212209128ac54a3b80a128881f685c082dce854a4b807f894c1894af0a1188824282b0f110d0080b6a00edd8054a8b807ea57024463400cf26420b93a
else
0xe200883c282b061eebc24673402006383c322b00e5da434b94c1e09d601872af1e515906b44cf200ed606f97870fd64b80830580fe6cb83c5834020896034784307049601cc66409028ac0826580f0073409af640f044ac08166a02045a83c5a340701238032d90))
else
(if j < 46 then
(if j < 45 then
0x6117946fa1871ad3b3c2440341e0a960795e640f100d0346c431be721c1869af1ad2b3c08335809108d003cd69020a5603846221ad233c0335900f150d06b52cf00cca401866af07039602c51d0060d794286e220f190d06b4dcf00e65a4080c5800e4180039987
else
0x23262bc3c1f2b152b6e0381f22082d8e838332200cfe640832640907cac7809580a07c887896640f0d0d06f68870e088883c222b1bd461c800f580e0d88820bb3a06286bc6f63870f0dcd06f4c870e094883c252b082f4e854b5b81c03d600335990e0e48878038e)
else
(if j < 47 then
0x14f80bc8cb7b822045a83812220d463c8901c6a09074d08fe5602322abc8825580f9c4b88fb666220cda88fd660231cebc8f20660df8ccc802c5806206bc6f89870fee8b8188aaf0d2390c6f7f87082c4e854a9b81ad273c6f71871e0316078c8640f0c4d06f6c87
else
0x23f15803c5b341be6a1c80435827f298008525800efe1c3406290d1410c385ad00fed8b803a5870f1f8d0793d641e0ae68783b580df98cc6fb587060af94804c6a20169603850d00f184d080416a0e17740038d600ff78b83c092b020bd60093b640f210d0080ca0))))
else
(if j < 56 then
(if j < 52 then
(if j < 50 then
(if j < 49 then
0x23e7d808077580df14a8386abe060cebc8068581bf661c085c580d0d90c3867d015e9edc9fa1600df44a87c6b8806092bc8078581c1a1606fcf870213a200857580e1ab401833e51e0d9a87840580b143408c4daf20165606fbf870e133406fa6870fbe8b8804b58
else
0xe15b400855580e18f40084158073f990182ee507099601859af020e9603c75340e20c883460430ff34b80837580d1890c0824580f1e0d078e2641e0e5601c0c6e0d1bd0c8845580f904b88c6eaf221b5608c3eaf22165a887cbbd1e14e20785e581e61190387cbe)
else
(if j < 51 then
0xe14b401c2c5806142bc340c29020f5603455431ad3f3c54a0b81e60190784558221316087aabd0fa0cb88c5baf0df60a86bc9bd1ad1b3c9fb6600df74a8704a581bec21c3f282e0d010a41c44580610abc1d7b64070f22037dc2a0e153400844580e1874037e22a
else
0xdf65140853580e1cef81b9dae0b0d740903b6a25119603e512e0df34a88fc26022119608c39af23ecd803845d0201616037c32a06116bc804a5819cf3183ea22e1beea1c9fb7601c109603ef62e0df80a86baebd1bf521c7848581e0fe20705858060e2bc37d62a))
else
(if j < 54 then
(if j < 53 then
0xb18af87868581e151a8785f8823e7ab83874be0ded108841b7e1ad433ca3369027e8d8080675806e6eb83871be1c1996037c1420604abc6be1bd0df30a83870be1e166207863581e675907c6c88201d96037d24523e69803878be1bf8e1c0862580e1d6f81b9cae
else
0x14ee0b8084c880e36ef834232906d36b8012d66020be2038f6220e2974038d5be0039198081d880701a200171660b35af838f3be020a2200809880f10cac38eebe0026d989b7eb50bf88dc7bde531e4519078445807089b88c2aaf29cbb1888605829cba401810e5)
else
(if j < 55 then
0x9350d03410290e3fef838f9be0d0b0a408468800be598180aaf07051601c3a580e32ef8085288021022038d8be06cfab85768b706d0ab83cd134020463838add015daedc38e4be06cc6b81b24ae0e3c6f83ceb340e37ef83c292b001459838ebbe070b2201c2f58
else
0x2106205775b70714d601c3c6a071dd601b69ae022362037c4420e38ef81b43ae0e376f8086f880df8d081b48ae14df8b81c4f880713d60340e290e3aaf80839880d084a438f7be0719e201c6c580df45081b45ae0e39af8088788021aa201b49ae0e382f81b4eae)))
else
(if j < 60 then
(if j < 58 then
(if j < 57 then
0xdefd08389dbe021a6201b7aae07189601d4464021d2201b68ae0df1d0837da420e2f6f81b5aae0df912c38abbe06d76b838b9be1e1ae207987641e1e1607c898806e22b838a5be0df010837dc420d02d0c1c5758074719038c1be0df95081b6aae0214e20389ad0
else
0x1f2a620379f4223dbeb838c8be1f2662037994223dfab80890880def1081b65ae0e30af87897581e22a20786e6a1f2a22037ab4223dd6b87c98880de910838a9be23e12b838c6be0222e2037c84206d9ab87871881e66d90787d5806e1eb837b5420e286f8087988)
else
(if j < 59 then
0x7119601b4aae06cf2b81c2788020ee203416290e30ef81b40ae0e342f81b4fae14f84b82cdbbe0707a2038e2be020d2201b2fae06c8ab82cd5be004ad9824da3402056203cdb340e372f838e9be0f0d8ac0801881e15da852712e1e142687890881e6a990789b58
else
0xe2da40275660700d601c50580e316f837d54206ceeb838d2be070cd601c32880d0132438ccbe020fa2038c0be06cfeb838cdbe0b2c7401c29580934cd01c2a8806cb6b80826880e3b2f834272909360d02cd7be0206e201b6a160e36af83ce53414d38b81c4488))
else
(if j < 62 then
(if j < 61 then
0x71b2202cc8be021ee201b44ae0e32af81b36ae0df2d08341229021da202ce2be071262038e5be0df79081b1bae0b32ef80892880dee1082cc5be021d6201b46ae06ce2b837d74206d1eb808708806c9ab81c3d8806d2eb83401cb0e3a2f838f4be06c76b81c8d64
else
0x1e18da87877881e205607c8a8806e1ab837aa421f1ee201b89ae06de6b8086e88071b5601c668806d9eb837ce4206d62b838babe14c4cb837d8420e2a2f838b6be0d00ca41b5cae071a5601d1d64070bda81c415806d8eb81c8a880df51080898880deb108340929)
else
(if j < 63 then
0xe2fef81b55ae0dec508247e341e505903898be1e1ea2078835819cd3187c8b880e26af88f81ae0dea5081b78ae0e25af837bb42071c62037e7300b29af81c7858021fe2037b0420e2def81b57ae071696038b1be021862038a4be0df35081b5bae0df7ca838b2be
else
0x222822037a7421e276201b82ae0deb9082cb0be1f2ae203788421e236202cabbe06e16b838adbe06d8ab87c9b8806d4eb838bcbe2a25d60906f6a24232208f78ae22296f888a5880de390837ba420b2baf878968806e12b81b60ae0de510838c4be1f2aa20089688))))))
private def cutsBlock2 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0xddd908379b420237620391bbe07195a81c9258149f4b81c8788072b6202cd4be06ceab808c7880e3c2f837a6420722e202cf0be07286202cd1be023062008a48806d06b81c7f88072056008a1880e436f80882881e57d90788258091e0d078788823e5ab888a0be
else
(if j < 2 then
0x241b5a851a12e23e2ab8379142222c2f888b08823daab888debe0dde50888de880b2daf81b83ae1e2c6207ccb8823d5ab83771420e35af87cba881e2ba2078b7581e5ad9078d4880b3f6f837b74223cb6b83919be1f3be20376e421f3762078cd8806cdeb87cee88
else
0x1e32620390fbe0de05087cde881e266207974641e281601c586a0de5d087cce880b34ef808b5880e416f837bd42022ce201c8588022522037a3421f3322038edbe0726e201b61ae06cf6b8379a42022be2037ca42071e6202cecbe0223a203901be2424a20a8a258))
else
(if j < 4 then
0x6e6ab8a89e5823d76b83762422234af888d28823dbab8accc880ddfd088f7dae0de71082cb5be23d66b83777421f2f22078bf581e2f2203914be23d1ab87cf2880ddf9082cfcbe0de790878d18823d5eb88f31ae1f382203775420de2d087cf18823d36b81b59ae
else
(if j < 5 then
0xe71ef81a88ae0a9748839c1be069aab834af2906962b8786d881e1e5608c0baf14498b89040882a13160903a6a0916cd090576a0df68a89063be23e86b88872be29061f88872880dea1088880582221af8888688220b5b88f93ae2b1ea20387bbe1f1ea2037b942
else
0xd134a41a8bae0b5e6f853cd2e0b666f8347929071322039afbe0d210a41ab1ae0b656f8343e290e676f839b0be0d190a41c0288095d0d01ab4ae0b6cef839d7be0d1c4a41a77ae06992b839e7be0d258a425843407ec94c2d9fbe069f2b82591340b6caf81a84ae)))
else
(if j < 9 then
(if j < 7 then
0xe712f8089e880d0dca42d6cbe070e620537a2e0701e202546340b606f8087d880d18ca4084f880e6baf834492906aaeb8256e340d16ca41a70ae0e75af82da6be09118ac19a8160d240a41a75ae0e71af81a79ae06a06b81ae3ae094f8d008b9880e716f8088f88
else
(if j < 8 then
0xb6aef81cd08813796f82debbe0d14ca41ccc8806a7eb81c78880d21ca44e08be0b6e6f81cfe88072ca202da2be137aef8451e880d054a4346729072ae202de0be14e3cb81c57880d178a444cf8813836f81c1e5815d9edc2cacd607212202539340e6c6f808c888
else
0xe5a2f83400270d094a478f8880e56af87d3e880dda9080924880e5caf824db34072f6201ce6880240a201cd988023f2201cb88809420d00904880238220399fbe06c8eb853282e071ce201ca088022fe201c9288022e2201ccc6407291601c4c5807472202dc4be))
else
(if j < 11 then
(if j < 10 then
0x73f620455f880de85084dc4be1e2d62078bc5814784b8791964071d9601cb1641e422201b51ae1f50a201cd0580735a202d09be072a1601cb4880243e203798420233a201cd388072ba202d69be024462037a042023be201c8e88093ccd01c7f580b55af808cc88
else
0x23c16b8376c42166d2f8b57288124216044866a18716f8528b2e16806f852052e1e3f9607906881e235a8b1788823c76b84dbdbe1e4ca20378a4223d0eb82d7ebe07462208ef1ae1f5ba2039b5be0de0d08794c880b55ef84d96be2c5f220374d420750a202d8cbe)
else
(if j < 12 then
0xdd31087d19880e49ef88f2aae1f416208f3bae0ddad0894f45824255a890f1880dd15088f26ae2b4f2208f38ae1f456203765420e4b2f88f49ae1e39e203784420dd6d088f23ae1f40a205a372e2d4f560b5446423d9eb85a2b222d51620b89e6a2e50a2051af2e
else
0x909f88241a1a828b222144ecb88943882250ef837584223d4ab8a8f15823c5eb8893788224def8372c42))))
private def cuts (i : ℕ) : ℕ :=
  let j := i / 32
  let block := match j / 64 with
    | 0 => cutsBlock0 (j % 64)
    | 1 => cutsBlock1 (j % 64)
    | 2 => cutsBlock2 (j % 64)
    | _ => 0
  bits block (i % 32 * 26) 26
private def matricesBlock0 (j : ℕ) : ℕ :=
(if j < 1 then
0x603800001c000006787640006038000000670200087423800001c00000070010076413800041c004000700100b64138000000e00200000008752038000000e0000070200075423800001c00000e0000077654380000000702000001007421000e0400000200000008532001c00000074000000100643101c000200741c0000100b43138000400073a00000100b42138000000603a00038088b82000060400000200000088832001c0041c000010001c08b310400000200000100000083210
else
(if j < 2 then
0x20000000601a00018088a82020000000e01a00018008a5200200043c000010001c08a3100008800060400ef02067a832200001a0000010018008a2103800002000001000000872103800001c0000100000087610020003800001ce001c0897500200001ce04000001c089530000e03800001ce0000e797640000740000020000010043213800001c00000e00000876500200000c6038000010679874000e0400000210000108932002000400000210001c089310000603800002000000888720
else
0x200001a00021ce001c08a95020000000e021ce0200e7a964200001a00010c6011067a98400088000603811002067a872020003c000000e002007a754000083801001c0800100a7612000021c000010018008a6100000801c084000f00100a6312000021c00000e018008a6500000838010000e002007a752020003c000000e001c08a7502000021c002000700100a64102000000603c00002067a874020003c0000010001c08a7102000000060200671a000a842))
private def matrices (i : ℕ) : ℕ :=
  let j := i / 16
  let block := match j / 64 with
    | 0 => matricesBlock0 (j % 64)
    | _ => 0
  bits block (i % 16 * 96) 96
private def rules (i : ℕ) : ℕ := bits (cuts i) 0 18 + (matrices (cuts i >>> 18) <<< 18)
set_option maxRecDepth 10000 in
private def tree0 : Tree := (decode 40 [
0x4c02003f8f2003782c002f84a0027a42001f84a0017bfe000f89a000784b92bf9305094409259
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified0 : check rules ![409500, 261900, 95400, 63000, 400000, 199998, 0, 0] tree0 = true := by decide +kernel

private lemma part0 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 63000, 400000, 199998, 0, 0] v) : False :=
  sound rules v hm tree0 _ hb verified0

set_option maxRecDepth 10000 in
private def tree1 : Tree := (decode 40 [
0x1bef10033dfe004f928008f0e5051b94a4f20f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified1 : check rules ![409500, 261900, 47700, 126000, 400000, 199998, 0, 63000] tree1 = true := by decide +kernel

private lemma part1 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 47700, 126000, 400000, 199998, 0, 63000] v) : False :=
  sound rules v hm tree1 _ hb verified1

set_option maxRecDepth 10000 in
private def tree2 : Tree := (decode 40 [
0x8bbf4,0x4c0200a7886009f93a00978e0008f8e200879ca007fbfe00778e190f784fa095ac6527440225b,0x1c312a,0x99cf6,
0x9802006783e005fdff800be060003f03c00b7bde0057c1edd86e4e2d6e540f0807297,0xa309c,0x67bfc013f190037e03006bcea00cf994018f195051b60a4f213,0x316860,
0x4c00803beffe00e7b59dd86e4ca6b35201210122cf,0xffbffc01ef5f35e0ae45860075ae9e201d30d,0x87dd80107bff57a729721ed4720b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified2 : check rules ![409500, 261900, 95400, 94500, 400000, 199998, 47700, 63000] tree2 = true := by decide +kernel

private lemma part2 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 94500, 400000, 199998, 47700, 63000] v) : False :=
  sound rules v hm tree2 _ hb verified2

set_option maxRecDepth 10000 in
private def tree3 : Tree := (decode 40 [
0x8bbf4,0xd7556,0x4c0004025f01260049e3be90033dfffe00a780a58023f132b8045ee2bfc87bc0065a09d9b72fe149db220003419,0x1c312a,
0x316860,0x7474c,0xcf7f8053e7100a3cc2013f918026f10d051b60a4f211,0x1a4db2,
0xbfd1bc02ef3fb00b7cd5c02cf75b00afce7402af187a0d66fff53572d3,0x4c0100d3d05805ded78033f19001978d000c7dff8061e53f07172d3c84540d1a45a8d0299,0x7474c,0x2600201d7a44c039f3378071e45e00dfcaae01b79b1c035f7d3d0671bffea66f315,
0x1a4db2,0x9800403ef3d4c03df3c94035f713403cf397003bf3a8a82e86fffd4ba2353,0x4c00201f7bffe020f96380207af7c01ffa29e01afa1f3838b914fc82da81be6e2bd46fa357,0x130010123c562023fbffc046f46a808be3ef0113d642021f82a4042f06beaf4e572e440a8162a2c5319,
0x1c312a,0x316860,0xd7556,0xa309c,
0x1a4db2,0x98010087d3c004df1f00133d2cc04bf683012bd194049f290a0dd6fff53732d5,0x4c010087df900a5e390051f40a02879a2013fdff809de29f07172c2c84340e5a9828e4299,0x1a4db2,
0xc7f3e,0x57f18015bc58055f2c0153cbc053f7fa096db5241d1,0x1df4eb802df9bcd016bd81b80b3e76ec058f3c7541795bfffa9794391,0x1300200efbff80a5e31a03078b500bfe21a02f79b000bbe31a02e7b3760e2e4cac839a0636b35518d2db,
0xa309c,0x1a4db2,0xe6b6e,0x26002010fa2c4063f24b80c5e7580137c67c0167b584061f3ee50615bffea613315,
0x311e20,0x4c004010fb2ac034f98cc0347a11e033f92660337bffe032f901803279c3d68ab8ba3a0dc9adb253878401635b,0x6ef34c06df36c06cf31806bf40806af6a682b6ffd4ac251,0x13002010fbff80e7eea603978cd8067e366038f9f180e1e1d2037f8cde0e2e597c842a0676a68519b2db,
0x1a4db2,0x311e20,0x195bd2,0xaeb14,
0x26000803befffc02cf35ae03b7949e01d7cd1300e9e7d46c3e71a26a05f0dd205461788014397,0x2600080f5e4dfc02cf32d803cf9c1f01e3dfff80efe6132c3e7184ca05a0dd65145c508013397,0x4c00200efbffe03f799ae03ef984803e7adcc03df8742032f8ba36f63932ac81ca81746b35545d1359,0xe6b6e,
0x4c001020fc5e28105e771c081f7ffe04079b3d01dfcc6300ffe207ad36718c6a058eddac945e28802a399,0xaeb14,0x4c004087f325810de2d70217cef8040fbffc06af3838109e1cfb4d9c64ba055b779145ae200b319,0x98008117e5d6022bc8bc044f9acc06af3548111efffb4d9c5d6a051378854562200a317,
0x4c00401df7ff811febb7023bcbde046f999c08cf0be80dfe2b7c1c5c995c839502c1acd4a2c1319,0xd7556,0xa309c,0x1a4db2,
0x94f4b024fd00092f630247cf0090f3ca0c6ff5301d1,0x1300204bfa740129effe04979a3012de6fc04af95760e2e37ec825a0646e3551922d7,0x1a4db2,0xaeb14,
0x2600201278f1c092f5b30135e6a70267ce0a04c78c4801ff50750575bffea576315,0x26000813de563c09df7ffe04e79ab7026fc97a0125e5a62d577158fa0536dd8d545698801a397,0x4c00205179ee8050f8b0c0497971000ffbffe050797b404ff8747838b8bdac81f681616e89d4586359,0xa309c,
0x1a4db2,0xe6b6e,0xa6f13c014befff0293c6a6051f9440018f1fe503fdb806a3fc311,0x31b2a0,
0xabf7ff8155e4ab02a7c7a6054787d80a7f1b5503d5b858a3d3311,0x260020587b3840aff162015de5a902b7c77205679f2c018f256d04adbffea4ad315,0xe6b6e,0x4c00816be2e804a7bff8169ed88059f9bc0165e330058f92ee0e2e510c835a05d6aef51742d9,
0x4c004094f7ff8173e2b800ffcd8005c78d800b7f673016de438c1c5ca20c835502b9abbea2b8319,0x1a4db2,0x31b2a0,0xe6b6e,
0x4c00102f3ce0a8177e1e800baf166201af9b3a007fdfff80efe5e3ed577178fa0550de1e5459888024399,0xaeb14,0x9800817fe708021fcbf805f791980bdf387803fefffb55dc5fca0523795d45662009317,0x9800817fe6a40277dffe061799400c1f2148181e58bb55dc58ba04db7a2d451a2008317,
0xaeb14,0x4c0010323dfff818fe29c40c6f0cf0062f9ad70313cb3a0187e690ed7871674a04fcde7c545388801e399,0x4c002065f978e0657903e062f996e064fbffe03bf94d56bc38a6aa04b9bd5a513c8400e357,0xe6b6e,
0x68789fc0cff2da8165e2fa033bd5a200ffbffc0cdf0ba0199e27fc1c5c8b0c82dd0281ae9ea27f319,0x2600201c789380d3f12b01a5e58c007fdffe05c78c8c0d1f52b8119e13bc1c5c8b0c82dd0255ae9ea25631b,0xd7556,0x4c002010fbffe06c7be7a06bf913006b7896006af86f406a7a837abd3965ec884a81956a6854655359,
0x1e14a2,0x4c004021f7ff808de9a60117c89a06dfb90c0daf07d01b3e28fcf33cb2ec86c502c5a9a2a2c5319,0x4c04021f7f81c1e3e037fd3406f7bcc0ddf0d81b9e13dca1cb2c8a5025a9aa26219
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified3 : check rules ![409500, 261900, 95400, 126000, 400000, 199998, 47700, 94500] tree3 = true := by decide +kernel

private lemma part3 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 126000, 400000, 199998, 47700, 94500] v) : False :=
  sound rules v hm tree3 _ hb verified3

set_option maxRecDepth 10000 in
private def tree4 : Tree := (decode 40 [
0x3d866,0xe2f7e070fbfc87bcb08088118b,0x1177e4,0xe8e94,
0x98020727bff038fd73e43de406d7f0807880f28f,0x1cdeff81cbe8be43de35db28201840624d,0x1d1eca073fbfe574e52d053852051cd
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified4 : check rules ![409500, 261900, 190800, 63000, 400000, 199998, 95400, 0] tree4 = true := by decide +kernel

private lemma part4 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 190800, 63000, 400000, 199998, 95400, 0] v) : False :=
  sound rules v hm tree4 _ hb verified4

set_option maxRecDepth 10000 in
private def tree5 : Tree := (decode 40 [
0xe8e94,0x1c312a,0x316860,0xd19ec,
0x260020757ab680e9f7ffdd86e43335e64803e201f30f,0x260020767a3cc0ebf7ffdd86e3ba3622c8038201c30f,0xd19ec,0x1dde9a01dbeffde0ae3cf0036c3040324d,
0x1e1e7f8077fbffde0ae360c00b6c9f100b2cd,0x1e3eb2074fbfeaf4e43c866bc1cb,0x1c312a,0x316860,
0x737bfff03cbceb05d86e35c2d947880320806438d,0x7a79a803cfdffde0ae30b8015b3d080528d,0x4c0081ebe7de0737bffeaf4e35cc8506ca32cd
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified5 : check rules ![409500, 261900, 143100, 94500, 400000, 199998, 95400, 63000] tree5 = true := by decide +kernel

private lemma part5 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 143100, 94500, 400000, 199998, 95400, 63000] v) : False :=
  sound rules v hm tree5 _ hb verified5

set_option maxRecDepth 10000 in
private def tree6 : Tree := (decode 40 [
0xe8e94,0x1c312a,0x316860,0xd7556,
0xd19ec,0x1a4db2,0xc7f3e,0x4c00103e7cb0981f1e2e180f7f128207b79b2703a7dfff8097e56fad1571613a0580dd09145c308022399,
0xc5f74,0x4c0040fef16601fbe59a03f3d46807df88580e9f7ff81f5e597b455c866a05335e654598200d319,0x98008207e52a040bdffe080fa518100f2af01ffe49db455c7e7a04e360614542200c317,0x4c00820fe2b8083796b80c1e2b6082f91b81d3effe0827a9fe0e2e433c832a0576bcc515c2d9,
0x1a4db2,0xdd464,0x260008215e58540ebf7ffe084f9374012fc9c80211e4a12d1571374a04f4dd6f5452f0801e397,0x4c00410ff595021deb4f0437dffe08679de010bf313da2ae367505fd4c4e200a315,
0x98008227e8b503afdffe08979360111f2830221e3ecc1c5c774c82c50269b116a269317,0xd19ec,0x1a4db2,0x311e20,
0x195bd2,0xe6b6e,0x98008197e5fa045bc85008af9d540e9f7ff8229e866b0f9c549a08335e6548502004317,0x98008235e8660467c81408c79698117f37701d3efffb0f9c538a07fb5e6548142004317,
0x9800823de9650477cb1a08e790ac11bf2b281d3efffb7b1c866c8195028daf32a28c317,0xc5f74,0x980008245e44c20203cc18a090fbfffc120f2b19023fe5fc5b4d9c5632a04f0b783114539c20092417,0x92f90a04079700927bfe08a7942091f95b69b38a1a04dbc75140401255,
0x98008253e56104a3d33e093f95b8126f1ce81d3efffc1c5c866c83250269af32a269317,0x1a4db2,0xdd464,0x195bd2,
0x130020977ae6025be5de09679ca0257effe0957a98d87ce36fa0ba52ef10012d5,0x265e774131f30c075fbff04c3c74025fe4f6dec7129c80d40e9b1128e8295,0x4c004136f501826beb4f0437dffe09a79ab4133f2ecda2ae34d505b14bb2200a315,0x98008275e49204e7d00c09c78d200ebf7ff826fe506c1c5c774c82c50225b116a224317,
0xd7556,0xd19ec,0x1a4db2,0xc5f74,
0x26000827be506c13cf240e09df980c024bcabe81dbefffed577141ba04f6ddc59452588018397,0x4c002049794820a0f917a0a07bffe09ff92c809f795b76abb8964a04bdbbf3513a4400b357,0x4c0010287c4f88265e51d4143f31c60a17861a024bca6081dbeffff07171475c81af409f1bb2d289f1399,0x1a4db2,
0x13000208c792eb028be44e8049793e381dfefffe0a27917b5aaee22f6a049a6f1c25130e1002a3d7,0x98008195e3b9051fc8f60a37946c092f25e01dfefffc1c5c47bc817d0245bbf6a245317,0xd19ec,0x1a4db2,
0x31b2a0,0xe6b6e,0x98008293e5aa00d7cc3e0a4791240edf7ff8229e515b55dc515a04cb7a1545082008317,0x4c0020a6fb2240a67919a0a5f97aa076faea00a5796276abb8b13a050dbfff515444011357,
0x1300020a878fdd818be620e0a7f9473029defffe08a79343daf0e2687a04906f76c51312100343d7,0xe6b6e,0x4c004154f46c02a7e36602cbc5a00a9788bc151f26481dbefffc1c5c799c82850231b0cca22f319,0x563c6302afe20c0edf7fe05c78bd055bc9482abe87f07171e6c8294085b0ca883297,
0x1a4db2,0xe6b6e,0x4c0020ae790740adf98960ad79b020acf8dfe077fbfff6abb87eaa06d9b27e51bfc4009357,0x4c0020b07972e0aff8d960af79b02077fbffe0aef8fa76abb87d3a06a5b27e51b2c4009357,
0x4c0020b2792800b1f9c660b179042077fbffe0b0f8c07838b8d81c823a80f86c9f943e0357,0x316860,0xd7556,0x2d1e59059fc700b37950165f5401d3effd5e9c86c86d029af2a28215,
0x4c00808be3300b6782b02d7e7420b57a6c81d3effe0b4f86beaf4e433c869a0426bcc51072d9,0xd7556,0xb8f93e0b878900b7f8a60b7785a0b6fa5006af870076fbffabd38f3c85a8126c31448259,0x23799e0b9fa240b978be076fbfe0b4f86006e7827abd38f3c85a80f6c3143c257,
0x1c312a,0x316860,0xd7556,0x10033c,
0x1a4db2,0x4c004178f5b602efeadd05dbdffe0baf98b8174f32eda2ae316506094c5c2009315,0x2f9e4b417bf3b00bd78e8039bdff82f3e42f07171aec829408db28a88b295,0x980020c0fbfff0603c1fe82ffea0b417ef04a20bef83febb0dc9f19412888094393,
0x1a4db2,0x4c0010617cc888309e6548176f7ffe0c1fa8bf060bd6055a2ae2cb9418c94ca908022395,0x10033c,0x4c008313e6d40c4787b8067e2c80737bff830fe3f00c378c2e0e2e35cc828a03e6ca350f72d9,
0x98020c6f8d70607dff8319e52818bf25e0c57ac800cfc9760e2e531907e819a8cc297,0xd7556,0x10033c,0x1a4db2,
0x130020c97acf0323e5f00c87bff831fe5fe0c77aa0daaee2eaa0bc52ff10032d5,0x9800832be4430653c7f40c9f8e3c092f23201e7efffc1c5c3fac8155021dbc9ea21a317,0x98008331e388065fc700049790dc196f7ff82ffe389bc15c380a03ab7ac5440a200c317,0x10033c,
0x1a4db2,0x98008339e619066fcb80079fbffc19af1ba8333e373b55dc321a06cb67ad46e62004317,0x98008341e2ce067fc6d00cf7917c0f3f7ff833be624c1c5c614c820501c5b3d6a1c3317,0x9800830be327068fc6600cb7bffc1a2f2970343e53abc15c2d0a061b69e94660200a317,
0x316860,0xd3f9060d378800d2f8a80d279ba06bf8a60737bffabd38d7c8568106ca1440257,0x4c00106a7d63282dfe0da40f3f585e06a7938906a3c87b01b9e10df57a71480c83cd40689bfffa8687399
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified6 : check rules ![409500, 261900, 143100, 126000, 400000, 199998, 95400, 94500] tree6 = true := by decide +kernel

private lemma part6 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 143100, 126000, 400000, 199998, 95400, 94500] v) : False :=
  sound rules v hm tree6 _ hb verified6

set_option maxRecDepth 10000 in
private def tree7 : Tree := (decode 40 [
0x146134,0xb8926,0x4c0041abf7ff8355e60dcae9c599d02e36998e0b8405c311,0x1c312a,
0x130020d7796e030be5800d6fa3d02f5e98e0d67bffdebde274d013a0a452dc38132d7,0xd7556,0x4c0041b2f0f18363e320035fc4760d5fbffc1b0f2d4035fe266d5e9c599c842d01a5b4cca1a5319,0x4c004045f141030be64706d7c46a0da7887c1b3f0f40357efffd5e9c599c842d019db4cca19e319,
0x13004185f13e0dc781106dfdff836de6bb550f23cd068a044e1a1030295
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified7 : check rules ![409500, 261900, 190800, 126000, 400000, 199998, 143100, 63000] tree7 = true := by decide +kernel

private lemma part7 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 190800, 126000, 400000, 199998, 143100, 63000] v) : False :=
  sound rules v hm tree7 _ hb verified7

set_option maxRecDepth 10000 in
private def tree8 : Tree := (decode 40 [
0x2e954,0xdef80f800cf7ff8379e04f06efdca40dd792d41b9f0d950505b9e4a504313,0x1c312a,0x316860,
0x114db6,0x4c00400cf7ff8383e6e90703c9b00dff86841bef2f8504edb624a4ed313,0x45dfc,0x1a4db2,
0x9800838be6990713dffe0e1f9d5c1c2f292504d5b654a4d5311,0x130041cbf7fe0e579650727c4a0391e4581c7f2b40e379a9070bcbde0e2e2b5904282ca965299,0x1a4db2,0x1243ce,
0x743d28c1cff7ff073bd0b41cdf3240733c0d01bff324a0c96fff53242d3,0x1d4f2bb01bff22901d3f02201d2f7ffc1d1f308a82296dd6d48a4351,0x260020ebfbffc1d6f23a0395e5340757c49e0e6f9dbc1c7f357837fe57dc1c5c666c8265057da092a57d31b,0x114db6,
0x45dfc,0x1ddf7fc1dcf2c01dbf0301daf2bc1d9f36c1d8f04a8256db1493253,0x1e1f2e283c1e6270023c8f60effbffc1def067d047db708a47b311,0x45dfc,
0x1243ce,0x1e6f3db0797d1081e4f3b6078fcc101e2f7ffa0c16fff53042d1,0x980041eaf7ffc1e9f2cb81e8f2ed81e7f227282166de95485a351,0x1a4db2,
0x1243ce,0x4c0041eef2ab03dbe0c30023c8280f67954c1ebf7ffd0415b7d6a414313,0x9800107c7cc3381f0f7fff07bfca5bc008f0bff06ebc9e80066f3379a0a5c6ffff5296f3d5,0x1243ce,
0xfb78fb07d7ce603e9e7b40fbf16e0f9fbff0023ca783e5e473071719ac8234151a19a94f299,0x980020f7fa1df07ebcbda03f3e7ed005ff06a60047945307e3c78b03efeffff07171ca2c825b41455a1892945339b,0x114db6,0x13002100f8710401e82e0fff84003fde0d20fef8ad83f9ecb80fdfbffeaf4e528c87aa05b516e2d9,
0x45dfc,0x208f372103fbff081bc6b040be118204f140101faf6080bc156af4e59b910a811a88c297,0x13004208f41a106783e081bc7f0417ec28205f0881057bff0827c2deaf4e5e5911a811a88d299
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified8 : check rules ![409500, 261900, 47700, 157500, 400000, 199998, 0, 126000] tree8 = true := by decide +kernel

private lemma part8 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 47700, 157500, 400000, 199998, 0, 126000] v) : False :=
  sound rules v hm tree8 _ hb verified8

set_option maxRecDepth 10000 in
private def tree9 : Tree := (decode 40 [
0x1c312a,0x152616,0x316860,0x174ac,
0x2600400cf7ff083fcc30055f0ce083bce3c20df276a09e6d8952762d3,0x1a4db2,0x2600210afbffc214f4780427e6b6084bd0b6108f87fc210f35b506b5bffea6b6315,0x10cf970427e7810c78e842fe1a108f99041be5810b7bfe0e2e2ec82a0b52c1d7,
0x174ac,0x1ddf7fc21cf2bc21bf33c21af3068256db149324f,0x142ffe,0x4c004221f4058441e705087fcee010f7976421df7ffd05d9bffea5d9313,
0x1a4db2,0x226f3d0897cc0224f7f088fcb0222f39a0b6ff52c1d1,0x4c004229f7ff8451e9f90897cb42111fa0cc227f34960e2e345e4116828ca516315,0x316860,
0x174ac,0x1a4db2,0x1167967208afdfff844fe5f9422af300b41281b6c02927f38f,0x4c008467effe116792f0465eb6a118fab28461e160117fa0d045de5b2116f91ce0e2e40fc830a0eb53ad2db,
0x1a4db2,0x161c2e,0x9800108e7cbdb4238f7fff08dfc3f60236f35c508d7cbdb4234f3c08a0bdb6ffff52f6d3d5,0x22f24,
0x13000847defff847be9438479e6650477ead4009de1898475e5795a2ae3a7a82a652bc84016357,0x195bd2,0x130008489efff8487e7120485e60d0483e99b0481e7e5847fe3a8587ce3f2e82a852af04007357,0x130021247bff848fe15812179670483e9a612379fb848be34211d793edbd8e3f7c815a09f527d2d9,
0x130002125f98e28495ea6cc124fbfff8485e5f2811afa4c860e2e3961c82a8a0a8d52a343d5,0x174ac,0x161c2e,0x943cd9024ff2d7093bcd7824df7720933c4c404ef352a0b66fff52d72d3,
0x1a4db2,0x4a9e51094fca4129792c251f7fd041b7ea4020f,0x4afe0f012b7a6784a5e5ea12af94184a3e93202e7bffe0e2e373c824a0a152832d5,0x1a4db2,
0x161c2e,0x98001096fc8a0025af27010967dfffc258f2989a07d76e0a351f5c3d1,0x31b2a0,0x26000425ef2c360977cc45025cf27370947dfffc074f2ef7a09ce6ffff527373d3,
0x98004264f2498263f2b74262f09a0261f2820260f7ffc25ff249a82496fffd4926355,0x161c2e,0x134f8cc09a3ce904b7e56c267f7fe1337a410997cc260e2e3a5904e827a93c295,0x22f24,
0x4c0084dbea9c1367bff84b9e98a135f94c84d5e0d412af92560e2e3e5c829a092524a2d7,0x260021387ad2c261f26c04dfe0c509bbd3c412af91ac104f7ffe0e2e430e41628236a46b317,0x152616,0x2600213b7bffc275f5e284e9e2db09cfc9ee1397acbc271f1256af4e72be4552810ca219317,
0x2600213dfbffc27af0b204f3e32909e3caa213a7a964277f62a6af4e750e456e80f2a1e4317
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified9 : check rules ![409500, 261900, 23850, 189000, 400000, 199998, 0, 157500] tree9 = true := by decide +kernel

private lemma part9 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 23850, 189000, 400000, 199998, 0, 157500] v) : False :=
  sound rules v hm tree9 _ hb verified9

set_option maxRecDepth 10000 in
private def tree10 : Tree := (decode 40 [
0x152616,0x45dfc,0x1a4db2,0x142ffe,
0x9800427ff2dd027ef32f827df7ffc27cf257682356dca948d5351,0x311e20,0x142f9168284f30f0507efff0a0bce4a140fa1f8280f3eeda2ae392d05814b68200d315,0x98004288f2b101faf3b28287f2d8421df7ffc286f352a82b16fffd4ac4353,
0x130008519e82d0517e17f0515efff850fe5ac041be55d8513eacf60e2e367f20a2a0abd4abb357,0x1a4db2,0x311e20,0x142ffe,
0x51874,0x9802148f92c0a43ce8051fe7c428ef3fe02cfbff0a37cb3da2ae3a1414d4ad8803297,0x52be4d8529e550521e7d848fe2381f9eff8527e548525e84da2ae3ee82952a8402257,0x51874,
0x2600214c7a338297f2a28105efff076fcae614b7b22c22ff0f65a2ae405505094a8a200f317,0x4c00214a7948a14ef9bbc14e7bffe1417a2aa14df800c14d7a47e14cf92ad68ab9150a09c5a00552914402035b,0x142ffe,0x195bd2,
0x15079501f0f7f8393e2906ffca814ff99429ef27d055bfea54213,0x1507a2812f78961527ae8151f8280dff94e1517bfe150f93d6f638f6c81682a68254a7259,0x51874,0x26000854fe58900bcf2f58153793dc0877dfff8421e4f702a5f0a95413ddbfffa93dc395,
0x195bd2,0x2abf01b82aaf26dc2a9f21e01bff1d702a8f7ffe81d76e28d475c351,0x158fbfc2b0f02055fe410abbd2c0dff92c2adf2f8559e91b7b1c8dc81d04da08a4b219,0x142ffe,
0x1300210cf9328569e3781477b1d8567effe137f821837fe1321597a1ee0e2e5a2c843a064680851912db,0x130010a63dc9815cf94382b8f7ff841be2310adfc6a215b797b02b5f06fe0e2e6876426e813ea27d319,0x45dfc,0x1a4db2,
0x311e20,0x161c2e,0x3a384,0x130020377bff8579eba015df9c60575e5ee0f1fa405a2ae3d2a0a452ac10072d5,
0x26002160fb1802c0f4ab04c7efff0affc34a15f794e82bdf2cbda2ae41f504fd4a74200f317,0x195bd2,0x3a384,0x58deff858bec28589e6c8587e5b8585e9dd87ce4368295298401253,
0x4c00410af7ff8595ea350b27cd14164795702c7f679d87ce488d04ed4a0e2007315,0x1300216778dc059beffe16678508591e53e165f93b048de8b81617a8d5bd8e45cc81aa09d52762d9,0x161c2e,0x3a384,
0x2600216979468239f28d05a3e1a502abcc761687bffc2cff2ca5051dbffea51a315,0xb5bc30c2d5f27408e7c9d02d4f2e30b4fca582d0f7ffa09d6fff52742d3,0x195bd2,0x3a384,
0x980042dcf26c82dbf2c042daf0a142d9f7ffc2d8f26c82d7f2d36826c6fffd49b2355,0x169716,0x1300217178f205c3effe1707a868557e18e16ffa4685bde50a16ef93258bee48da096526410032d9,0x130010ba7d5221747a6282e7f7ff85cde3a40b97c2c2172792a82e3f274d8bee4c55049549542006319,
0x13000085b9ea58e05d9e616a05d7ec79605d5effff85c7e51d45bd8e47d9f205e6a09b7949b79455,0x161c2e,0xbc3c64177fbfc2eef3e85dbe1008c7c90169f8801e3f65e0e2e56e42281ca37217,0x130010bd7dffe17a785f8203f70f05e7e5860bcbd2d8178f814c2e3f06360e2e6abe427a8130a261319,
0x1a4db2,0x311e20,0x161c2e,0x195bd2,
0x51874,0x130010befd1ba17d787182f9f7ff85f1e9ab0bdfca820fef94582f6f224587ce46ed04fd4a2c2007319,0x4c00217ffbffe17dfa60e17f786a814a793a417efa7f817e791b00fef939b61f39302a0999a00552748400e35b,0x2600214a7933c2f8f4ff8251efff0c07c7f01807a4ac0cdf0b5857de4ccb7b1c928c81b504d1a004a4cf31b,
0x195bd2,0x51874,0x13000860be5028609ea8d8607e4058219efff8481e9b88605e643d87ce4dc6825f526d4400f357,0x980021857853f0a53c94b0613eae74308f25181207801c0c1fdd05860defffec3e72992a090cd0029494b0802039b,
0x2600214a7849c30df0300609ee930c33c67e0bdfbffc30bf4bc848de5c9b7b1cd6bc828502fda002a2fe31b,0x161c2e,0x51874,0x15a146,
0x4c004312f3368623efff0c43c9da187fa64430ef68ada6ce4745049949aa200f315,0x130008621e4ce83e9ea000593e6220629e40b8185efff8627e954da6ce4aa6823c525bc4020357,0x195bd2,0x15a146,
0x2600218bfa6fc2e7f7ff862dea170b9bc83c172f87881bff25a062be475b17dc980a093b40fd4968200631b,0x2600218d78fec319f7ff862dea8b0c4fd45e0dff925026af0d98631e457b17dc9f2a08fb40f54928200631b,0x18efbff08e7c86062dea4c1bff23618e7b490c6fc14819be176dec726ec81b411da07a91b299,0x51874,
0x195bd2,0x169716,0x260021917b6b4321f2578641ea740c7fdffe18f785c82ddf24d58bee4e1d048549342006317,0x260021937bffc321f24685d1ea330c97cb801927aba4323f1e158bee519d046148f02006317,
0x13002136fb650643e4661947958064feffe1907aab5bd8e4fcc81aa08a52282d5,0x195bd2,0x169716,0x196786185bfea9e195f8f60655effe194fabf037fe47016ef90d58bee532a08b681e523810032d9,
0x4c002197fbffe1857856e1747ac581977add00dff9126196f8eca1727904362fb95baa0861a0725224c400d35b,0xccfc590665effc329f79e198f9ae0cc3d385bd8e75f904e8122890293,0x13000219bfbfff866de11b2105fbc9805dde925c118f94fc866be208019a78353e0e2e756ec8570a046f511bc3d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified10 : check rules ![404748, 230949, 47700, 189000, 400000, 199998, 23850, 157500] tree10 = true := by decide +kernel

private lemma part10 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 47700, 189000, 400000, 199998, 23850, 157500] v) : False :=
  sound rules v hm tree10 _ hb verified10

set_option maxRecDepth 10000 in
private def tree11 : Tree := (decode 40 [
0x45dfc,0x1a4db2,0x142ffe,0x2600219df892c25df3560675e6710877cdc019cfb0a4338f365d0555bffea555315,
0x31b2a0,0x98004224f7ffc33ef2e7c33df315833cf285003bf32b682856fffd4a14353,0x980040f7f0a88342f1ddc341f2344340f7ffc33ff1d0e81d16e2f14743353,0x142ffe,
0x130010cefd0081a3f949c346f376868be3eb0d13dffe042786ac343f28160e2e376e41268282a502319,0x3a384,0x1a6792b0d2fc9f0695e15033cf4401a4fabe0d23dffe0e2e3b5904e825a92b295,0x1a87bffc34ff5d9069de8d40d37c2741a17929c34cf243e0e2e400641528244a487315,
0x1a4db2,0x31b2a0,0x142ffe,0x2600021aa79773c353f274204c5e58520d4bc2c001a8f9311821df7fffd04e85bfffea4e84415,
0x51874,0x358f2208357f2704356f1cf8355f7ffe81cd6e331473334f,0x195bd2,0x6b9e47c352f23e1127bff0d6fc8086b5e210359f2914121bffa91f293,
0x4c0021ae7a70a1b07a62e1a9792a01aff8fde1af790ba1aefbffe03df87c96f639224c814e8254683cd495035b,0x142ffe,0x130004363f21b41b1790e50d87dfff8011e38d407ff04d340e35b8e528e35393,0x51874,
0x260021b3f9460366f22c86cbefff0213c33e19ff90dc364f22cd0459bffea459315,0x2600085fde0ae036af26161b4f90c20023c86106d1e4c00365f7fff410c1bfffa90c2395,0x31b2a0,0x142ffe,
0x130010dbfc42e1a9fb5d4346f20686dde3100db7c21a1b679cb036bf7ffe0e2e651e4236813ca278319,0x375f3a21ba78a20dcfc8686e5e348371f7fe1b87b820ad7c0b60e2e69d90968132897297,0x1b3f92,0x142ffe,
0x260021abf8bc8309f66806f3e0a10de3d1ca1bbf9594008f05906edefffbe69cc1ec832d02c1a036a2c231b,0x130010d9bdc041bffbffc37ef3fe06fbe1f10df3c96c1bdf83cc37af134df34e6b4641be8126a24e319,0x130021c1f9118613ed901c178a48699e1de1c0fbff8701e7b615af836e290e678c852a048511e2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified11 : check rules ![409500, 230949, 47700, 173250, 404748, 199998, 23850, 157500] tree11 = true := by decide +kernel

private lemma part11 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 47700, 173250, 404748, 199998, 23850, 157500] v) : False :=
  sound rules v hm tree11 _ hb verified11

set_option maxRecDepth 10000 in
private def tree12 : Tree := (decode 40 [
0x45dfc,0x1a4db2,0x31b2a0,0x161c2e,
0x3a384,0xe13c7ec0aef23a090fc9b02a8f7ffa0766e2851d72cf,0x130004388f08ba1c3fbfff0e1bc722870be3b680c3f216340e45b8dd28e45393,0x3a384,
0x26000438cf7fff0e2fc712838af074c0e27c798813ef20b4a07126e3b551c4a3d3,0x195bd2,0x260008723e4e50390f23021c7f91810e3bc916871be1478251f7fff41181bfffa9181395,0x13000871fea79071de49c8729efff8727ed1d0725e58d5bd8e4c972058a08e148e2355,
0x161c2e,0x3a384,0x26002076795680fbf0b28731e4bd0e5fdffe1cb791d4395f23ad0475bffea475315,0x541e44c39af23414e793f0e5fdff8733e14c395f2274115bffa913293,
0x3a384,0x39df220739e550e6fc90044f938260f7fd045bfea44211,0x169716,0x9800410af25243a0f20b8260f7ffc39ff29b039ef2192820c6fffd482e353,
0x3a3f2003a2f27c3a1f7fc11ff23839ef20e8206ffd480251,0x31b2a0,0x161c2e,0x130010e9bd02a134793282edf076070be1ab0a8bdffe1d2fb3b43a4f16de0e2e5a9641fe8194a328319,
0x130021d5fb61071de1ac1d579428753e84a1d47bff85e3e0d41d3f8aa60e2e5f4c843a06151842d9,0x1b3f92,0x161c2e,0x75fe36d875de1298735e49c82dbefff872de9ad075be89c8759e47e5f34e44e7208fa08fd48fc357,
0x130008227efff873bedb18767e8760765e53f0763e0418761e335073de17d5f34e61f320cba05d545d5359,0x130021dcf91c0771effe1dbf9eb076de2f41dafb9705e3e0421da784d6290e6e3c858a03c50f12d9,0x1a4db2,0x31b2a0,
0x161c2e,0x51874,0x195bd2,0x2600086ade01bc3bef1e181defbfff0ef3c8540777e01b83baf1f6340de5b90e28de3395,
0x13000870de48086ade4878787e3f50785e95e0783efff8781e9ea077fe1555bd8e4af32056a09014901359,0x195bd2,0x15a146,0x98004352f1b003c6f7ffc3c5f184038df0bac3c4f1e2e81b06e4fd46c0353,
0x3caf1cfc3c9f7ffc3c8f02e4352f1a803c7f1f9a81a86e57d46a0351,0x1e778ede1e6faa781a97918e1e6781d8192f94481e5fbffe1e17a9956f6393e5c816e82326839548c7359,0x51874,0x195bd2,
0x169716,0x130004356f21fe162796240f3fc9580525e4394251f7fff410e5bfffa90e5393,0x28bf076e1c878d1f0d5bc69987a3e38dc3d0f7fff40d21b97028d1f391,0x1300087a9ede786ade4418525ead287a7efff87a5e541dbd8e51ff205ea08754876355,
0x195bd2,0x318d80,0x169716,0x260021ed786283d9f1dc87b1e3f30f5fc88e1eb7abb83d5f5938247efffb201ca9aa085b4151488e200631b,
0x26002185785803dff5ce87bde3950f77c79c1ebf907c3dcf5b207b7efffb201cb13a080b4145483e200731b,0x169716,0x980043e2f1b283e1f1e743daf1a202c9f0094352f00803e0f7ffe81956e6a54656355,0x4c0021c878e901f3fae6c1a9790361f37bffe1f2faf0a1f2785b21f1f8df364879663a07eda0d45206c400b35b,
0x980021f6795ea0fafc3c807d5e97703e9f7ffe1eafbcfe0fa3c56c5bd8e778d9044a8119288c9397,0x161c2e,0x51874,0x980010fbbc84683edf25260e5fdfffc3bff0a730e57c806c364f211aa08466ffff5211a3d5,
0x15a146,0x17ff91c369f200589e470fbfc141cbfbfc008f205041bfea40213,0x980010da7c7cc83f1f7fff0f33c3168008f1f320fc3c87a0395f1a7ca07cc6ffff51f323d5,0x31d7c0,
0x51874,0x169716,0x98004294f07203f5f22d4260f7ffc3f4f1f983f3f20e83f2f1f9681fa6fffd47e6355,0x98004294f1ee432af215430cf26403f7f00103a1f7ffc3f6f1ee681ee6fffd47b9355,
0x195bd2,0x2600043f9f1ff40da7c7a343f8f25130f93c7d98260f7fffa07a36ffff51e8d3d3,0x30df06921b4fbc840ffbd42b07fbe07443fcf0d4e1fdfbfff0febccf15bd8e7831903fe810c2885f397,0x980008803e18741003d5ed21fff9a32c008f01f7d01835bfffea1835411,
0x161c2e,0x51874,0x26002202f8a94268f1de8809e9d0100fdffe1e07b958402f0b360e2e6c66423a8118a230317,0x13002205787d84d1e4e61e6fb918813effe2047a45080fe1c62037821e0e2e6fdc849a04251092d9,
0x1300021d5796b80819ef3520bdfbfff8767e94a812af843e8817e186619a782e660e2e771bc84e3a03da50f6a3d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified12 : check rules ![409500, 230949, 47700, 189000, 404748, 199998, 23850, 173250] tree12 = true := by decide +kernel

private lemma part12 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 47700, 189000, 404748, 199998, 23850, 173250] v) : False :=
  sound rules v hm tree12 _ hb verified12

set_option maxRecDepth 10000 in
private def tree13 : Tree := (decode 40 [
0x152616,0x4c0002208782284207fb6eba207780c04206fbfffe139f950f01397a98c7abd39b75dc8a2be80f5f68030943d7e459,0x1053dce209fbfc411f7beaf4e73e45680ca1820f
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified13 : check rules ![409500, 261900, 47700, 189000, 400000, 230949, 23850, 157500] tree13 = true := by decide +kernel

private lemma part13 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 47700, 189000, 400000, 230949, 23850, 157500] v) : False :=
  sound rules v hm tree13 _ hb verified13

set_option maxRecDepth 10000 in
private def tree14 : Tree := (decode 40 [
0x114db6,0x7474c,0x1a4db2,0x10579e,
0x1300220cf9fb07bfe72420c7925882feffe20b787b004de63a20af9c05a2ae2bfa0c368c1531d10042db,0x41df7fc41cf30c41bf3f01c0f2c4026f12841af3b28316ffd4c3253,0x845e86210f8c87bfebc210791883fe2c20f7bfe0e2e5cc84a065181d5,0x1a4db2,
0x10579e,0x9800100bbce11c02df151a109bddbbc425f3b9e1093cdefc423f2774a0bce6ffff52f383d5,0x8017c,0x260022167a23c42bf316805dea3310abc882214f9ac4428f11f084fefffb455c6a3a0c0b4e414c5a200a31b,
0x311e20,0x260022167a400430f21704bde4b610bfd798217790b8341f7ff885be649b455c6e5a0c33539d4c92200d31b,0x98004435f3748434f70e4433f305c432f3300431f2d4682836fffd4a0c353,0x4c004421f1f4005deedf10e7c64221c7a24c437f7ff886de491c1c5cc7ac84a50321a4caa321319,
0x7474c,0x1a4db2,0x311e20,0x1243ce,
0x21ff97c10fbc93087be4bc43cf42212d7bff10efd040875e3e2d1571bba0b8d1354be0803299,0x68cd4,0x13002222f95e0889e4b807b7bff8887e8482217a098883e4da22078bfda2ae3c4a0a8684f52bc10072db,0x2600216b78d0c363f7ff887fe594111fd3642217a424446f2398883e473b455c7e8a0ab347254b28200f31b,
0x1243ce,0x1e1f31444af7fc449f2b0448f35033ef0c0026f2b282b6ffd4ac253,0x68cd4,0x26002227fbff8449f28d889de51a1137cc98226783a844bf31cd0519bffea51a315,
0x260002229795878388f0a73089fef618009bc9d02228f961a0450f2e2e504e81bfffea4e81415,0x72bc59e21e7b3f0455f080838fe3e20597dffe22a7a388453f14b60e2e6626425e8168a2cf317,0x1a4db2,0x311e20,
0x1243ce,0x8017c,0x26002153f8ff843df22701d9efff00bbd58022bf97b8456f52a0877e300b455c765a0b734d6d4bdc200e31b,0x13000222cfbfff8561e436021ef9056885fecbe422c7a80b8877e3cbe216f9891da2ae3d53a0bd76a89f53123100723db,
0x195bd2,0x8017c,0x2600222e790bc45bf7ff805deba8115fcb862217a7200c6f1e288b5e42fb0f9c834a0b5b4dd54b86200631b,0x9800222ffbfff0f23c445885fedbb0442f1fc022f797321177d4ed085be5f2ac3e721f0a0bb2d53f14be50801a39b,
0x4c0088c7e88223178b70813ef5a230f93a805deffe2307904dbd8e6b5c828a05b694a516e2d9,0x1243ce,0x195bd2,0x8017c,
0x26002233f8e9444af76008cde63410afc9ea232f9798464f1b5504f5bffea4f5315,0x10d7cd20469f1c7112bdc6802df26311a3caf8464f182a0996fff52632d3,0x4c002236f8bd023678bd02337bffe235f92082357a118201fbc5e03df85b36f639991c821a817a699b945e835b,0x195bd2,
0x8017c,0x98001113fdd9f43bef29dc119bcbd3842bf0df011bfcac0046ef2176a09736ffff525cc3d5,0x12beb6,0x2600221afba04473f7ff88e5e45600b7cba4238fa78c38df21408e1e3adb17dc867a0b7b58694ba4200531b,
0x4c00223c7b32e23bf91f821afbffe1e47849c23b789fe23af9c8e23a789ff62fb9743a04c9a8bc513fc400e35b,0x47df40588cdefff11f3c97a23df8ae047af73888f3e3dbb7b1ccc8c821d02b9a66ea2b8317,0x4c0020b37df790395e2b9002ef7ffe24079e4f11ffd17388fde11f3071735b1c84fb40b85a52728b84399
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified14 : check rules ![404748, 230949, 71550, 157500, 400000, 199998, 47700, 126000] tree14 = true := by decide +kernel

private lemma part14 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 71550, 157500, 400000, 199998, 47700, 126000] v) : False :=
  sound rules v hm tree14 _ hb verified14

set_option maxRecDepth 10000 in
private def tree15 : Tree := (decode 40 [
0x114db6,0x7474c,0x10579e,0x98004483f3c6c039f2d34036f2fa0482f1eb0428f2204481f7d9282d36fffd4b4d355,
0x1a4db2,0x98004486f7db0039f2a9c485f1cf0036f2ce8484f36381bef212682aa6fffd4aa7355,0x4c00448af1e104f7efff00dbd92e244fa0c4488f20e090fe2c7c1c5cbf3c83f502c9a148a2c7319,0x1a4db2,
0x10579e,0x48ef26c048df1ab0023f1f3c48cf7ffc48bf11ae81f46e0c147cf351,0x31b2a0,0x4c0004492f11f10923e477c1243c77ce247fbfffc07ff1740d03be9b8830a3be7413,
0x130004023f1c6a249f90d502efc59e090be202c361f7fff40e35b8e528e35393,0x10579e,0x2600224c7a0d803ef7ff892fe30c125bc7de24af8648482f1860929efdac1c5cc24c8405030da7b6a30c31b,0x4c0022297905c24df9fee24d7bc90245790a401f7bffe24cf8b4f838b9849c83fe816a69ed945a7359,
0x7474c,0x1a4db2,0x31b2a0,0x1243ce,
0x9800449ef16000abf7ffc49df1e980f7f151449cf256681e96e16547a6353,0x68cd4,0x4c0041f0f7de8941e5fc03efcada24ff9710036f283d04c5bffea4c5313,0x260008947e55d01f0f793424ef925d128bc9830943e5708399f0b594125dbfffa925d395,
0x1243ce,0x7c3def0039f258129bca6c4a5f1971293cb5c0a7f1aaa0966fff52582d3,0x68cd4,0x255795544a6f2790953e16612a3defe0dd790684a7f28750475bffea473313,
0x459f1f4039f09034af1d83c6f7fc1baf18281b6e4d46c251,0x1243ce,0x2600081b7efffc4adf36dc25678f2a00dbda6f8957e85ff0717322cc841f40ac1a15928ac1397,0x68cd4,
0x4c0083f3e462258f89d0961e84801b7b56095feffe25778d5e0e2e655c843a04e6857513a2d9,0x4c008969e866259f8a283f3e4b6156f8db0943ef8a2597bffe0e2e68fc845a051693651452d9,0x1a4db2,0x31b2a0,
0x1243ce,0x8017c,0x1300044b6f1ccc078791000d57dfff8109e16344b5f1c1340e69b8cca8e66393,0x195bd2,
0x980044baf1574490f23d04b9f28e04b8f33e41e2f6fe44b7f1b2a823d6fffd48f4355,0x9800897be3b60553d9b225e79a444b8f7ff8977e6fcb7b1cb0ac819d0285a9eaa284317,0x8017c,0x195bd2,
0x2600083e1ee9844c0f27ee25b791b000fbcba7097fe30e04bef171b411b1bfffa91b0395,0x26279c38987edfc26178e8807deffe260f9e85bd8e612c81ca05269ed51462d5,0x195bd2,0x12beb6,
0x980041f0f70a84c7f2558490f0d644c6f26184c5f1cc44b8f317a82226fffd4888355,0x4c001132fc2998995e82f04b8f7ffe264fa6ba1323d1e3097de2db6c80720bca059adea4145b68800e399,0x4c00430af07a899fe690133bd89c266f89444ccf3658971efffb7b1cb0ac819d0251a9eaa251319,0x1243ce,
0x8017c,0x980044d3f1fec2faf0b984d2f7ffc4d1f1b444d0f190281b46e4b946d1353,0x2600043c9f7fff1353c7808023f1a7f1297c3bfc26af135fa06a06e58051a7f3d3,0x8017c,
0x4d1f097135bc7584d5f1bd06ebc5a83d0f7ffa0696e5b51a42d1,0x195bd2,0x2600089b5e45404d9f1a50011f8ff212a3dbc789b1e61884d7f0ecf40ff5bfffa8ff2395,0x26efa248951e95426e79f209b1effe26df8f1dbd8e3e4c80fa0566f6e51572d5,
0x1243ce,0x4c0011387dcf2807defffc4e0f37d20f978a49137fcf8989bde107707173093c83fd40a69a7b628a69399,0x4c0008577e32980fcf9265007defffe2717898988a9e78b81ca7b773e0e2e6126c83fda04c569ed9513133d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified15 : check rules ![409500, 230949, 71550, 157500, 404748, 199998, 47700, 126000] tree15 = true := by decide +kernel

private lemma part15 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 71550, 157500, 404748, 199998, 47700, 126000] v) : False :=
  sound rules v hm tree15 _ hb verified15

set_option maxRecDepth 10000 in
private def tree16 : Tree := (decode 40 [
0x114db6,0x272f82e87bfec36100fa5389c9e1a2271fbff83fde4520fef85beaf4e5fdc88ea054514f2d7,0x980021047a9be081bca1d89d1ed2d44e7f0cb0102f8327139bdfffeaf4e696b913868128a8944397
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified16 : check rules ![409500, 261900, 71550, 157500, 400000, 230949, 47700, 126000] tree16 = true := by decide +kernel

private lemma part16 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 71550, 157500, 400000, 230949, 47700, 126000] v) : False :=
  sound rules v hm tree16 _ hb verified16

set_option maxRecDepth 10000 in
private def tree17 : Tree := (decode 40 [
0x114db6,0xa309c,0x1a4db2,0x311e20,
0x10579e,0x97624,0x13002010fb3389d9effe275f90409d5e410274f9a78899e56820afa3d5a2ae333a0ce6b35534f10062db,0x98008927ec3e13bfcd862777bffc4edf33b0083e499b455ca55a053356a945c62013317,
0x195bd2,0x97624,0x13002269fbff8043edd42167a6a89e5e52e278f8ff89e1e3fe274f9a0d87ce393a0cd6b56534110032db,0x4c00227a78ad221678f02278f8ad226a7aed22777bffe279f9a541c6f861f61f394aba0529ab54515a4401035b,
0x13002010fbff89f1e73027bf90f09ede6c627afb455bd8e597c821a0596a6851642d7,0x10579e,0x97624,0x4c0044fbf6b909f5e5ca01afcf4410ff99e04f9f318d0515bffea515313,
0x4c00227df9f281637a068277f9b9427ef92aa27e7bfff69b38dcaa0585bbe55178c4017357,0x195bd2,0x97624,0x98004434f6c98501f238c500f123c4fff26a806bf3a0c4fef2cf6826b6fffd49aa355,
0x21a7a030a07e47c279f9be09f9effe28179f558bee37ca05a6f1a516f10022d5,0x4c002283f8f7228379b2c035fbffe1f7f857a1e0fb128282f8aa028278aa16f63954fc81c281546aac1455035b,0x43effe2867b580a17e14c28579a70a13e2b428479d860e2e597c842a05a6a6851672d7,0x1a4db2,
0x311e20,0x10579e,0xaeb14,0x4c00401df7ff8a1feaf710a7c86c2877989050df156882be371b455c995a04cb59a9455a2012319,
0x4c002289f8fbc28978a06288f96782887a7b003c7bffe20af8d5f68ab91eba047dae145140c4021359,0x195bd2,0xaeb14,0x9800803befff145bd4fe28af9878514f2fc830de3f3b0f9c995a04cb59a945042007317,
0xa35e6211467c7b028c7a3d4517f30d00f1efffb0f9c5c1a07935c2947b02004315,0x4c00803beffe28ff8eb8a3de39828efa9f8a39e5e628df898dbd8e4cac81ca04c6b3551312d9,0x10579e,0xaeb14,
0x4c00227df9d5a040fbffe28779972290f915c29079ceb69b38cb9a0535bc67516304016357,0x4c00227df9bca292790920447bffe291f979a291799f169b38bcda04f1bcd6515004014357,0x195bd2,0xaeb14,
0x98008a4fe687149bcc24040fbffc525f1eb0a29e922b17dc600a07935b7547ac2004317,0xa31e884088f7fe295796e14a7cbb8a51e3aac5f715ca074d7794750801295,0x4c004507f1c78a5de9e314b7c48c040fbffc52cf2c98a57e372b7b1c922c81850249adbaa246319,0x26000803befffc034f306c2987ab0607a3c6bd8a5fe5ef307172655c838f4099dacd52899d397,
0xa309c,0x1a4db2,0x311e20,0x1243ce,
0x195bd2,0x97624,0x4c002010fbffe29a7b218299f9c4829979b5e298f908b61f3965ea0531a9a1515d84011357,0x4c00229bfacd629b7999829af8a162777bffe0ac78f4221df8fbf61f394aba04cdab545142c4010359,
0x98008043efff14ebcdfc29cf8f0c327f6428a71e6c5b7b1cb2ec82150295a9a2a294317,0x195bd2,0x97624,0x43effe29f79b80a7be3ac29e7aff8885e44e29df8a2587ce597a04d6a68514410042d7,
0x4c0022a0f98d60ae7aaf82a078dc02777bffe2217908229ff895d61f394aba0471ab54512b84010359,0x26002010fbffc422f3648a89e1071187c8cc220f8934543f6018a85e262b7b1cb2ec82150261a9a2a26231b,0x1243ce,0x195bd2,
0x97624,0x11c8e6,0x4c004546f34580d7efff12ffc2ca2a2f9ab8520f60d8a09e292b17dcaa7a04f3556145242006319,0x260022a5789e806bf7ff8a93e6961523c8242a3faf68495f0a108c9e27ab17dcaa7a04c3556144f4200631b,
0xa9be5e44536f4eb82a678f82152fce4a09f9efffec5f71a8da07a2d628d47c108010395,0x4c0022a8789da035fbffe235f90362a7f9a682a778e4c1e9faf196f63954fc81c2813b6aac144ed359,0x195bd2,0x97624,
0x12beb6,0x98008aa7e68b149fd730035fbffc552f33f0aa3e387b17dcaa7a0493556144c42006317,0x4c004477f22100d7efff155bccca2aafad70554f125035fe357b17dcaa7a0463556144942006319,0x4c0022ad795c42acf9b7c2ac78ec227e7bffe2abfa75b62fb8d4da0741ac5251d844008357,
0x4c00224df99a22aef8cb62ae78912035fbffe23e790fc2adfad336f63954fc81c281226aac14489359,0x2b07b130043effe0e578880abfe2660e3f90d89b9e6f82af7841e0e2e597c842a04d6a6851332d9,0x1a4db2,0x311e20,
0x195bd2,0xaeb14,0x1243ce,0x9800803befff1593cbd42b1f8f74562f3528ac3e995b0f9c654a079359a947ba2005317,
0x9800803befff159fcaf62b379990565f1d80a8be995b0f9c655a073b59a947602005317,0x2b5f96b0ad5e8ce2b4f8f20ad1e5d003c7bffd87ce2d5a0776b8551e410022d5,0x4c0010077dfff8ae1e5bb056ff11b22b77a6c315b7c64b0ad9e3da6dec72655c81c7408d9acd5288d9399,0x1243ce,
0x195bd2,0xaeb14,0xae9e920573f1d6040fbff15cbcc80ae3e5a6c5f7180a074d6dd4758801295,0x130022bb795f8ad5e8862baf8e102a7e5780447bffd8bee2b6a06f6bbc51c210022d7,
0xaf5e97e2bcf8870103effe235f8ee0af1e5682bbf8c6dbd8e491c818a0446b6e510e2d7,0x195bd2,0x40fbffe2bf7981c2bef8edc2be7a3b82bdf962d62fb8ba5a0755adba51db84007355,0x4c004581f0f90931e53e11f3c7c8040fbffc580f4910affe2c7b7b1c922c818501f1adbaa1f2319,
0x4c00401df7ff8b09e9f1160fc5622c1788381c7f1f00977e5b5c1c5c995c8395020dacd4a20e319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified17 : check rules ![404748, 230949, 95400, 157500, 400000, 199998, 71550, 126000] tree17 = true := by decide +kernel

private lemma part17 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 95400, 157500, 400000, 199998, 71550, 126000] v) : False :=
  sound rules v hm tree17 _ hb verified17

set_option maxRecDepth 10000 in
private def tree18 : Tree := (decode 40 [
0x114db6,0xa309c,0x1a4db2,0x31b2a0,
0x10579e,0x97624,0x4a79e1c587f2e08b0de4c41207da78253f8ff8585f151504c5bffea4c4313,0x4c0021a5786702c4fbffe2c479a3616bf9e8c240f9f042c2f8b2b6abb8d1ba0545bcd1516544014359,
0x97624,0x4c0004492f1731090de88d10757c30c004a7bfffc58bf39d50b15e8568b55dc73aaa0574379b1545cc4200b0419,0x4c0008925e2b7819678586890de803c2c4fbfff898de76562c679a825aaee3504a051e6f55d515bc100513d9,0x10579e,
0x97624,0x260022c7f8dec2dbf2858b1de2041637da1205679da0074f2a9d0471bffea472315,0x4c00448bf16b8b23ec0f01e7cf781e37b5d42e5f0ce8b21e6aeb5e1c6aea056b7ffd45ae2009319,0x97624,
0x13000450ff1e9c2c97bfff0c7bc547090be1bec58ef1ac140d61b94fa8d60393,0xb29ed5e164fcd462c8fafe8158f20d8a21e759b5e1c6a3a052b7ffd456e2009315,0x10579e,0x4c00227c79a441d7f8a2a04a7bffe24b78e3e2cafb1560e8f8f11838b9441c835681456aef94515359,
0xa75e6610253dffe2cb7986435df5e688f3e357c1c5ca20c8355025dabbea25b315,0x1a4db2,0x31b2a0,0x10579e,
0xaeb14,0x4c0022ccf90822cc79b4c00ffbffe240f9d422cbf98376abb8c1ba04fdbd40515104012357,0x4efbfe2cdf986240f9ba291f9662cd78fd6abb8b3a04dbda5140401255,0xaeb14,
0x26000890de791459ef30fa2cef9a721673c7cf003fefffed577187da04d6dee11452188025397,0x4c00224379ca004efbffe2d0f8ef42d0796ac2cff97bf6abb8b56a0495be1f513684011357,0xaeb14,0x10579e,
0x98008191efff14d3ccd62c6f9d3c597f2dd830de3edb5e1c5bba04c37c5544fc2008317,0x98008191efff1693cf1a29e798e45a3f1da8b45e5ccb5e1c5cca049b7d4d44d82008317,0x1300022d3f96230b4de55182d2f8e9f0b1be6ecc064fbfffdaf0e2a8ca047f6f9f5512e41003a3d7,0x10579e,
0x4c0022d5795e42d4fa7a028e795922417883c2d47846800ffbfff838b9160c82de81176ba7d445b359,0x4c00224578dd02aef8b5228efa6102b8794f02d5f881600ffbfff838b9160c82de81036ba7d440b359,0xa309c,0x1a4db2,
0x31b2a0,0x1243ce,0x97624,0x195bd2,
0x1300022d6f9d458129efffe28f790f40b59e813c0f17a3205900e3a8ba05866f5395167b100193d7,0x129effe2d8799182e7eb6a2d7f8940b5de3da21b78d7dbd8e510c817a04a6aef51282d7,0x195bd2,0x4c0022be79ad42c4fbffe0f17a0f22d979cb22d8f901964038d6aa0531bdc9515184006357,
0x4c0045b6f18e8b6bea3316d3cb542d9f8884589f7ff8b5de3aeb7b1c957c815d0221ad50a221319,0x97624,0x195bd2,0x2600008b73e76a105b8f3ed540f87a3d2e0253dffff8b6fe3fa9ec8071da84a05542ded3f1456d60800ca497,
0x98008129efff16f7c5fa2de7985c5bbf3148b75eaf2b7b1ca20c81750221abbea220317,0x195bd2,0x4c0022e0799d02dffa5602c4fbffe2df78dfa2a8f94b564038c92a06e9ad4f51bf44005357,0x4c0045c4f0fb0b87e3d811abcafe2c4fbffc5c2f4e58b83e2c9b7b1c957c815d01f9ad50a1f6319,
0x1243ce,0x97624,0x195bd2,0x980041f0f6a7858ef20445c6f10a85c5f23600acf35c452bf198682046fffd4811355,
0x4c0041f0f4490931e7001723cf922e3f84b84a5f14c8159efffb7b1c700c80dd0299bdf0a299319,0xb95e65c1f0f41e2a078ea1727cd88b23effed787197a04cdf5d4500802295,0x97624,0x12beb6,
0x4c0022e77b7262e6f8f542e679f7c0567b0da2e5f9d516bc38ea8a0509bfff515644014357,0x2e8f8e300567bffe2e87a3ee2e7f9c561edf9dd56bc38e2ba04bdbec3514204013355,0x4c0022c8fb0042eaf9a9a2ea7b4802e9f8e222e979b256bc38d4da04adbfff513d84012357,0x1243ce,
0x11ef5a98129efff1763c1e02ebf98601f2f1018bade633c1c5ca20c8355022dabbea22c317,0x4c0022ed7871404a7bffe0fcf90702ecf87f22af7834e2a1fab8223ff9813838b9441c835680fe6aef943f935b,0x1a4db2,0x31b2a0,
0x1243ce,0xaeb14,0x260008bbbe6d085dcf68d62c5f9a46176fc7c8003fec18ed5771a46a04f4dfffd454488028397,0x260008bc1e542409df7ffe279fa062177fc6a78bbde4f96d57714e9a0668d7e7546a788020397,
0xaeb14,0x1300020f879fe90bc5e64bc2e6f8dda0bc3e63ee00ffbfffdaaee322aa04896fa50513561004d3d7,0x4c0022f2f8d3e2e579f7c04efbffe2f2795602f1f93316abb8a3da0661afce51a7c4010357,0x1243ce,
0xaeb14,0x191effc1f0f3e22c5f977179bc6f82e9e60ed787177a048df8944b8802295,0xad7e35a07c3cebc2f3f95cc0c9f7ff8b19e572b5e1c572a04437ec144782007315,0xaeb14,
0x4c0020647aea02f5f983c2f5797b42f4fb2a62f478d696bc38bfca0469bfff512a44010357,0x98008bdfe76e17bbca1c2f6f925c0c9f7ff8bd9e327b5e1c4cfa061b6145464e2007317,0x1243ce,0x4c0041f5f1cd8be7e288007fdffe2f9794505f1f0ee8be1e925c1c5c8b0c82dd01ddae9ea1dd319,
0x4c008befe4ec0fcf8f10bede1b42fafa33803feffe2fa789060e2e458c82ea0366ba750da2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified18 : check rules ![409500, 230949, 95400, 157500, 404748, 199998, 71550, 126000] tree18 = true := by decide +kernel

private lemma part18 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 95400, 157500, 404748, 199998, 71550, 126000] v) : False :=
  sound rules v hm tree18 _ hb verified18

set_option maxRecDepth 10000 in
private def tree19 : Tree := (decode 40 [
0x114db6,0x1e14a2,0x4c004021f7ff8bf5e1a117e7c260100fa5005f8f69003fde44ccf33cb2ec86c50261a9a2a25e319,0x4c02010fbfe2fef8f82fe7b7e1bf7a500fef8342fdf85bb943965c89e8106a6943f259,
0x10fbff8c01ed1a102f8490bffec262ff782f6af4e597c884a03e6a6850f72d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified19 : check rules ![409500, 261900, 95400, 157500, 400000, 230949, 71550, 126000] tree19 = true := by decide +kernel

private lemma part19 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 157500, 400000, 230949, 71550, 126000] v) : False :=
  sound rules v hm tree19 _ hb verified19

set_option maxRecDepth 10000 in
private def tree20 : Tree := (decode 40 [
0x7474c,0x1a4db2,0x311e20,0x142ffe,
0x195bd2,0x68cd4,0x1300216df8b2088be54a1487a3b8203effe301f9238c05e912300f92cd87ce42ba0a6684d52a510032db,0x4c00221ff9586223faa2214878964172f8c341b47bffe3027af0e300f912d61f39176a0a8da39b52b0c400d35b,
0x2600207afbffc43ff2908c11e992181fc7e43017a6dc606f08b8c0be5afb7b1c889c819d0521a212a52131b,0x195bd2,0x68cd4,0x260023057b31c1caf241088be515135bdffe18f7896c609f4f30505e15bb0f9c930a09f3424d4a2a200731b,
0x98002160fb1240cb3c53c09b5efffc1caf20d421ff9491111fd6d08505e2736c3e7265fa0a0ed1d094a488801d39b,0x130010c4bc54e0a17823060df7ff86f1ea0e1827dcf2306782dc60bf2eadbd8e722e41568144a289319,0x142ffe,0x68cd4,
0x195bd2,0x980041f0f7ff4311f2d2060ef1554449f26d044ef26c429ef20b2826c6fffd49b1355,0x1300203e7bff8893e9521c5789c8547e1be22779358c1feba6150f9055bd8e447c816a09b6862526b2db,0x195bd2,
0x13b516,0x13002234f8d00c25e3fa154fbff8c23e9ea013795008a3eb2c30878fed8bee453a0a5694352a010032db,0x2600215e7ad70473f7ff804de5240e37c60e228fae80613f16e053de3e6b17dc914a0a234a314a48200531b,0x13002151f94802d5effe228fbe60c2be2aa30a7a2e8c0de106150f8aadbd8e6edc824a05568e051552db,
0x68cd4,0x195bd2,0x14aae6,0x2600230bf9068449f4fc077de0d812b3cb902277937446ff7ff8c2de9f6b17dc932a0993431949ba200531b,
0x26002224fa98405ff067063fefff113bc97a30cf8784618f63e0501e583b17dc9a0a09534305497a200631b,0x4c008893ee0230ef8d10c39e8c0156794f8c37e27230d7bffdbd8e6ffc825a04e680251392d9,0x195bd2,0x14aae6,
0x2600218d78f34319f7ff8791e14d187bca9e01379410451f6098c2deab9b17dc982a09db4a454a08200631b,0x4c0021ed78a66310fbffe3107af7430cf8bf001379388228fb23430ff8ecf62fb93eda0995a52d52710400c35b,0x1300215df8d20c49efb6228fbff8c47e7fe3117a2c5bd8e71ac825a04f68e5513d2d7,0x18a3c15e313f8310219f2bc0c4de2421897dffe1597a7f0602f712e0e2e6f7e42968140a280317,
0x1a4db2,0x311e20,0x142ffe,0x195bd2,
0x8017c,0x1487aa3c02ef64a88afe58e1357c69c2e2fbffc629f2040c03e408b0f9c909a0aeb4e314b1c2007319,0x13000214879309885fefffe2e4fb3e48c57e772c1f2784230c55e28c2300f8a30d87ce61a9a04ce69e56514611004b3db,0x260023047949802ef7ff8c5de29d0a4fc528316f83f0454f4228c59eeb7b7b1cd6cc8285029da526a29d31b,
0x195bd2,0x8017c,0x4c00020177bfffe318fb876631879f6bc317fa084a25778defd61f39ad91a04cd5a526e5147c840148457,0x319fb1c631979cf0217fbffe2f9f8ca818779d3761f3986aa0461a795512a44013355,
0x4c008c69e0a0162788d005deffe1bc7a7d0c17e5c62f87b885bd8e6b5c828a04a694a51282d9,0x142ffe,0x195bd2,0x8017c,
0x13b516,0x260022337b54842bf2b600bfe37d1847d54a2a3fbffc635f1de0c21e3bcb17dc8f5a0ab351754ad8200531b,0x4c002145f8d0a31bf8e9e2337b73a31b7bffe215f9536309fac2214f78e9f62fb92c4a0a71a8d952a6c400b35b,0x13b516,
0x4c0021ed7841e21afbffe310fb22231cf8992308f926031c79c243087899362fb9743a0491a8bc51324400e35b,0x4c00221afbffe31efb11231e79bfa31df8ce431d79bb962fb9743a0461a8bc5125c400e357,0x4c00118ffd34d08cdefffc2a3f2c7231f7b76618b7c142095de270adec73322c821b409b1a66ea89b0399,0x195bd2,
0x8017c,0x14aae6,0x190bc1d88cdeffc555f6ce320f9eb1863cf00c81e26ac5f7331a04ad33944d0802297,0x191bc1a08cdeffc645f6ac32279e4190fcf00c3fe24ec5f7331a046d3394498802297,
0x14aae6,0x4c004435f7ff8c95e2311927c60e32479b48647f6038c2de4cfb17dcba1a042b517944622007319,0x4c004435f7ff8c9de2d81937d79030cf939864cf10b0c97e6bbb17dcba1a03fb5179442c2007319,0xca3ed4c31a784b0ca1e96a2337bff8c9fe18415679645bd8e664c822a047699b511a2d7,
0x4c004219f2c98ca7ee7a00bbdffe1597a8b420df0a70ca5e15fc1c5cd6cc84fd0255a526a255319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified20 : check rules ![404748, 230949, 71550, 173250, 400000, 199998, 47700, 157500] tree20 = true := by decide +kernel

private lemma part20 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 71550, 173250, 400000, 199998, 47700, 157500] v) : False :=
  sound rules v hm tree20 _ hb verified20

set_option maxRecDepth 10000 in
private def tree21 : Tree := (decode 40 [
0x7474c,0x1a4db2,0x311e20,0x161c2e,
0x195bd2,0x68cd4,0x9800217df85ae1117c9a70b8fe1f6c609f561e0fef91201733dfff8ca9ed532c3e72846a096ad08b949a70801f39b,0x17dfadec43ff26e088fec51195fc7c032b788dc1fdf1f00cabefffb0f9ca80a097b474949b82008319,
0x1300232d783406fdea30304fbc58601e60c32cfbff8cb1e11815f7873dbd8e770c82ca04c51312d9,0x195bd2,0x68cd4,0x130002222f921e0cb9e19e432df8f770611e40141f2fae9d0481eb8080ba7bfffd87ce57eca08cc684185243c100433db,
0x4c00232ffa212223fbffe32f7a2d632ef82be184788fa0aefbba561f39dd2a0449a22d512884017359,0xcc5e0d8597e190cc3e100cc1eff8617ea507cbefa848de64dbd8e7bf20ba049447257,0x161c2e,0x195bd2,
0x68cd4,0x15a146,0x4c002145f887e331f8f86224fab4431b7bffe18bfab3a2277926818af8f8762fb942ba0905a178524d0400c35b,0x26002321787bc449f5a00ccbefff0c4fd67a33278f0044ef2398631e3c0b17dca8ba08b342d948e6200631b,
0x15a146,0x4c002197fbffe33378e5e18bfae3c1f278996013792f4228fb41218af8e5f62fb94d3a0949a535525e8400c35b,0x334f8c0a189f9774323fbac4228fbffe3347892e333fa15f62fb9c6aa0455a3955125c4011357,0x4c00108e7c36d8893ef16066bf7ffe18df9a4119abd5ad0cb1e119adec73c49c827b40951a007a8952399,
0x195bd2,0x68cd4,0x169716,0x4c00232ffb52e1fcfbffe323782be16ff87fe224faec2336792bc2277912962fb9602a0861a15f52250400d35b,
0x32e78660893ec241747b088cddeffe22779080cdbe37a17278ddd8bee5bea0816854521010032d9,0x169716,0x2600216ff97f4671f41c0ce1ee6819bfc14c228fbffc64cf11585bbe225b17dce34a0413472d4456200831b,0x260021747987c675f40a8ce9e20b19cfc480228fbffc672f71a05c9e043b17dce34a03d347754416200831b,
0x4c004449f7d68cf1efff1987c20833bf9b3c676f57f8475e17cb7b1cfa9c82950225a008a225319,0x4c00866de10033dfbff8cf5ef3c33cf84905ddeb04118f994e0e2e79ec85aa043510d2d7,0x1a4db2,0x311e20,
0x161c2e,0x195bd2,0x8017c,0x4c0010befcb0d8cffe252467ef3f2e0177bfff19f7db1e0cf9e3092c3e735b1a0452d293944a488029399,
0x260008d07e7afc682f63da217fbfff1a07c5da8d01e677ec3e730d4a0426d3cad447188025397,0x4c008d0be11c3427b65005deffe1bf7a6e0601e5c415f7856dbd8e6b5c828a042694a51092d9,0x195bd2,0x8017c,
0x4c0011a27cd7c0d11e243802ef7ffe343fb7691a1bc5bc8481e640ac3e735b1a0434d2939448708029399,0x4c002346f938634678f4a217fbffe345fa4ac3457ae8561f3912fa0771a79551e94400d357,0x260020177bffc690f1260bede05a0c2fd0e8347f84b8246f3210d1dec98b7b1cd6cc82850201a536a1fe31b,0x161c2e,
0x195bd2,0x8017c,0x15a146,0x4c00234a7b4562337bffe349f9dd034978b98348f9e0762fb9991a041da66e51168400f357,
0x4c004698f66a8d2fe7531a5bc56c2337bffc313f2ba0d2be211b17dccc8a03eb4cdd44222008319,0x13000221afbfff834be4d0a34dfad928d35e884434cf8e94d8bee423aa07236a2f151d29100273d7,0x685f048d3be1c119bdfe34e7b3031bf2c8cd5e93b7b1cccc825021a66a20217,0x195bd2,
0x8017c,0x169716,0x980088cdefff1a87c5483507b40069ff3ed8d3de6bfb17dccc8a03db4cdd44162008317,0x98008d4be9c01a93d8d82337bffc6a3f2460d45e394b17dc964a06fb4cdd47282006317,
0x26000886befffc6a9f25763547ac1e1a9fc7508d4de8baec5f72083a072ad45e5475088013397,0x356f8900466f7ff8d59e0131aafc46c33bf9260676f3b60d55ed50b7b1ccc8c821d01fda66ea1fb319,0x4c00866de0d20177bff85dde9b4118f9640b01ed6a357784be0e2e6b5c850a03b694a50ed2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified21 : check rules ![404748, 230949, 71550, 189000, 400000, 199998, 47700, 173250] tree21 = true := by decide +kernel

private lemma part21 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 71550, 189000, 400000, 199998, 47700, 173250] v) : False :=
  sound rules v hm tree21 _ hb verified21

set_option maxRecDepth 10000 in
private def tree22 : Tree := (decode 40 [
0x7474c,0x1a4db2,0x31b2a0,0x142ffe,
0x68cd4,0x260002359794f586b1f244d006de4c810877df830358789a406aff1d01d0489dbfffea489a415,0x195bd2,0x1277c8c04c7f1560877de604a1f2970f13c9c46b3f192a08c6fff52302d3,
0x4c00235b7a1b82d4fbd9635af944a35a78a62250fbffe14078e556f639b01c81f2814c693f94531359,0x68cd4,0x195bd2,0x26000080bfe23c20224f7e2461adf8dced1ac7c8a40806de48d746b7f2630f411481bffffa91481495,
0x4c0022a8789e21b07958435d7834835cfbffe35c7a32e1af789e201b7bbbf6f639c59c820a813c6861944f135b,0x195bd2,0x14aae6,0x260008997e477849df0ab035df8f300893de748943e4f184c8f247b410b1bfffa90b1395,
0x6ea34,0x2600235ff8e54527f7ff8d7de4bd1af7c51c1adf8e544a1f6960d79eb1eb201c9f6a095b4cd9497a200431b,0x260021ed78ab449df26888cdee5d0d6fc6ec360f8dd86c0f7ff8d79eb7ab201ca20a098350f949a2200431b,0x4c0020a17830836279eb4361fa0bc1af7896e250fbffe3617bb076f639b01c81f2812e693f944b7359,
0x142ffe,0x68cd4,0x2f9f1eac1d5f07246c5f1bf8592f7ffc4a9f1ac281ac6e53d46b0351,0x13b516,
0x17f785a4039f20b8d91e3e61b1fddf21b47928c6c6f28e50419bffea417313,0x45ff2360fbfc8646caf77f1b1bc9f86c9f26fa0806fff51ff2d1,0x31d7c0,0x68cd4,
0x980011aebc3f40319f239c129bc8fe06ccf19171b2fc8158365f7c5da08156ffff520563d5,0x195bd2,0x1300045daf118a367f8c8b1b3bdfff8ccbe358c6cdf0e3d40c8db9ba28c8b393,0x4c002368faf203677bffe0a1784023687ab6636678c8a3637b6416f6395b3c817281916fc994645359,
0x1cf82ad1b53c2328da7e5f946d2f5c4d4060dbfffa860c38f,0x142ffe,0x68cd4,0x4c008593e3061a379350dafeffe36b7a1b806dedf836af89560e2e6a1c846a04a685b512a2d9,
0x1300236dfa198db5efc01a379468db3e25e250fbff8db1e0c41a1f892e0e2e6c0c847a04c693f512f2db,0x4c00118a3c23a06e7e612c327f7ffe1a6785f70dfbd4df806def0e307173926c84b1408e5a189288e4399,0x1a4db2,0x31b2a0,
0x142ffe,0x8017c,0x195bd2,0x13b516,
0x980044b6f21c403ef2c80495f0cb021df75446b7f25506dcf1fbe821c6fffd4871355,0x34df09a0463c7184b6f1a40f43dffc4dbf182a0696e5b51a42d1,0x296f89601f7bfe36ff83635af92e36f7b5836ef9da357f8976f63984c81e81369ed44b259,0x195bd2,
0x13b516,0x4c002370f916e2ca7bc083607a67c3707a3f225c7b419640391f9a05f9bfff518604008357,0x6e6f2428dcbe2251b93d724371f9a104b8f7ff8dc5e305b201cb0aa042b53d5444a2005317,0x37479a6316f832373f9a425c7bfe097faf2357f8876f63961c81a8116a79444257,
0x8017c,0x195bd2,0x14aae6,0x7a464,
0x98008dd7e74200fbdffe2a5fb4486eaf38f0dd3e319b201cc24a04534f6d44782005317,0x5b8f6200ddfefff1bbbc974376f9b58649f1798dd9e222b201cb91a042351b944442005317,0x13000237978ba1807defffe378f9cab0de1ec9c434079c7ad900e6126a042069ed951125100293d7,0x98008cd3e2c719efd9b810079ccc03ef7ff8de7e70fb7b1cc24c81c5021da7b6a21e317,
0x195bd2,0x14aae6,0x4c00237bf8e1637b7ac2837afa07425c7bffe37a7939164038fcaa06f1a9eb51c2c4007357,0x98008dd7eb0a1bebd00037cf8d986f8f2538971efffb201c7f0a06b353d546cc2003317,
0x98008d2de2871bf7cd2237e7ad606fbf3328971efffb7b1cb0ac819d01eda9eaa1ed317,0x142ffe,0x31d7c0,0x8017c,
0x195bd2,0x98004621f220834df2174700f1b986c7f73b46fff2be06fef0af681f96fffd47e6355,0x4c004701f1620dbfe1021b1fd44222a7a30062cf4cc8dffefffb7b1c8c0c812d02c5bd38a2c4319,0x13b516,
0x4c002381f8e9a38179f482aafa158363fa6ba26c7bfff6bc38fa4a04e9be6f515244018357,0x4c0023827a10c2f9f8eba322fa28826c7b2882ea7b95b6bc39086a0509bfff515ac4019357,0x4c0001008fc0e760e0de10c5c705f7ffff40570dbd47aa8570a48f,0x8017c,
0x195bd2,0x14aae6,0x130004709f7ffe384784db1c1fc53589a3e30e43dbf19bd40c39b9e328c39393,0x260008e19e926c70bf538234dfa3791bffdfff8e15e39baca172379a053cdeeb5454d88009397,
0xe13ef1b1c3fd36e38778f1c6fff6bf0e1bea2cb7b1c9b7c813502e5bffea2e3315,0x14aae6,0x260008e27e8594712f443826c7b3101c47dc750e21e389ed7872165a04f0dfffd454b0802d397,0x260008e2be8018681f19e8385fa6b41c53d00b09b1efffed7872006a0494df36544ea8802b397,
0x142ffe,0x4c0021a3794b201f7bffe1bc7a44c3167b54238b784b81a1f854b838b9849c83fe810d69ed94436359,0x4c004373f294807defff0dfbd1bc38c7862c717f6658ca5e0a1c1c5cc24c840501e5a7b6a1e4319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified22 : check rules ![409500, 230949, 71550, 173250, 404748, 199998, 47700, 157500] tree22 = true := by decide +kernel

private lemma part22 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 71550, 173250, 404748, 199998, 47700, 157500] v) : False :=
  sound rules v hm tree22 _ hb verified22

set_option maxRecDepth 10000 in
private def tree23 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x161c2e,0x68cd4,
0x195bd2,0x15a146,0x28bf0590463c718719f1c31ac7c6903d0f7ffa0696e5b51a42d1,0x62fbc,
0x2600238e7b3d054bf7ff8599e1e11c6fc8a201b7af3c3bbf1d38e35e1e8b201ca8ba0883451148a2200431b,0x260023217881c71df67c0d63e4631bb3c7021ddf8e04517f7ff8e35eb95b201cab3a08a3491548c6200531b,0x4c0021c3789402ae789422977bffe01b7be4e1e17978238ffa39e38f782976f639d90c821e81286865d44a135b,0x195bd2,
0x318d80,0x15a146,0x260023917aef83def1ba8e43e4ad1c83c6ea1f2789ac4a1f6f487b7efffb201ca85a092b4d91495a200631b,0x589e2d039278898e47e7dc250fbff8e35e5a40ba7b7ad900e6c0a041693f511310042d7,
0x15a146,0x393f91e8e4dee7624ef92a87cdeffe392faf907c9e1581f1f8d6d921e54aa09369f1525510032d9,0x4c002344f9e7c3937bffe38778ada37afb6101207961e336f884b64879a4da03f1a5b251094400d359,0x1c378830e55e21e394f9fc8e51ee2a1e179638943effe32c7828dbd8e6c0c81fa044693f510f2d9,
0x68cd4,0x195bd2,0x169716,0x62fbc,
0x26002396fb4e072cf1c20c7befff1cafc36638df90a0036f62307ade1f2b201cb02a082b45114850200531b,0x260023977b34c646f06e8e3bed791ac7c8723787bffc227f22e07ade294b201cb2fa084b49294872200531b,0x9800021c878d0ae0647dffff8cb9e1b53c72ff1a31c358f9064500dbda36507b9ec700ec8072e74ba080aad17dfd4832288013c49b,0x4c00457af7e40e65e0900e2fc40801b7bffc731f46f8e61e869b7b1cf2ec822d021da1a2a21a319,
0x195bd2,0x169716,0x260008e69e7bc4733f14d637d7b6731287dfff8d3fe7cbac8073603a03e0d27f1440d88017397,0x4c00239c7b6aa250fbffe39bfa04439b79cfe39af8a0364039b01a03c5a4fe50fd0400b357,
0x98008e77e7ac1cebdb401c179ed0739f1248943efffb7b1cd80c81f501e1a4fea1df317,0x161c2e,0x31d7c0,0x68cd4,
0x195bd2,0x260008c85e40244a6f225a39ef90520e5fdf218d97e112c73cf1cf740f71bfffa8f71395,0x3a0788f129bdff8cb5e89873ff12039f79721967dee8e3de0a2dec7398c81f4091a33a890299,0x195bd2,
0x13000046cff183123a0f8b11219bbc63258ba9effffc656f0755540c189b9f3b28c189493,0x3a2f9de8e89e2883a1f9d40e85ed583637bffdbd8e666c81ba040699951002d5,0x9800004746f0bf724705f7ffffe80ae146f51eb542b85254d,0x68cd4,
0x31d7c0,0x195bd2,0x169716,0x98004646f06bc747f1e944a6f20dc260f7cac6cbf1d8c302f1d9681d96fffd4763355,
0x4c00232e782fc2537bffe1d0fb0503a57ae523a4faf063a478b31650b9729a0575bb645166c400a359,0x260023997822074cf42c894defff1d2fc3fa1fe787a0660f76d87f5e608b7b1ce61c81ed01fda33ca1fd31b,0x9800004400f57b5044a9f04d6ac3fff34657c74df093e3680c1a86fffffd4306a1551,0x195bd2,
0x169716,0x980008ea1ea2dd0983d64a03637bfffc74ff51450e9de3687b285ca28aa0533b7960d454842002a417,0x6ea34,0x3aaf8fd1d53d3b0ea7e32074df0023a978031b1bdff8ea3ecbeca17275a064d33d4648801299,
0x98008eb5e3211d67d2903ac7afc4757f7ff8eade3fcb285c91da06334f8d46422002317,0x4c0023af7871e3aef886c3ae7b33e12ff80381fd7964e3637bffe3adf9cd96f639999c819280e4699b5438f35b,0x161c2e,0x4c00440af0a304d1e6571d7fc21a185faa5c036f7d68cb3efffc1c5cee0c84e5020da19aa20e319,
0x4c008ec3efb61d5799d0cf3e0a001b7bff8767ea8e3b0785860e2e797c850a03a686850ea2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified23 : check rules ![409500, 230949, 59625, 189000, 404748, 199998, 47700, 173250] tree23 = true := by decide +kernel

private lemma part23 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 59625, 189000, 404748, 199998, 47700, 173250] v) : False :=
  sound rules v hm tree23 _ hb verified23

set_option maxRecDepth 10000 in
private def tree24 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x161c2e,0x8017c,
0x195bd2,0x15a146,0x3b2f9cb43b27b16801f7bffe3b1f8ae23b179c0564039849a03eda7b651050400a355,0x4c0023b478d9a01f7bffe3457b0803b3fa41a3b3791e764039204a06b1a7b651b344008357,
0x3b679be8ed7e2663b57b17007deffe3b4f9c3dbd8e612c81ca03d69ed50f32d5,0x195bd2,0x15a146,0x4c0023b878d6e3b7fabb43b77a01a3b6f921425c7bfff64038fd3a069da9eb51adc4007357,
0x98008ee9eac112e3dffe3b9fa084772f1ae0ee3e473b201c7d8a06a353d546b82003317,0x130023bb78910eebeb2c1ea79b18c39e5e825c7bffdbd8e584c819a0396a7b50e42d7,0x8017c,0x195bd2,
0x169716,0x4c0023bd7a4963bcf8da201f7bffe3bc791a83bbfafbb640391dfa06b5a7b651b444008357,0x4c0023befaef001f7bffe3be7a51a3bdf8da63ab79163640391bca06b5a7b651b4c4008357,0x4c0087d9e5b83c0798a0effe2323bf7b19807deffe2fb78735bd8e612c81ca03969ed50e62d9,
0x195bd2,0x3c1f91e68f05e37c825c7bfff8ccfea6b23c0fa121d900e3d4ba06df6a7ae51be41001a3d5,0x98008f0fe2321e1bcf483c2faea04b8f7ff8f09e48fb7b1cb0ac819d01c9a9eaa1c8317,0x161c2e,
0x8017c,0x195bd2,0x15a146,0x260008aede90b8789f477e3c478dd90e5fd4d40dffefffeca1723bfa0518dee4d452a88009397,
0x980023547add61e33c66a8f17e88f878af00461f8f807017d3c8720dffefffeca1721ffa0666d49f946788800939b,0x4c0023c7f9b0a343789263c77ae6637ffbffe3c6f9a416f63970ac816a80e76a3d5439c357,0x195bd2,0x15a146,
0x98008f27e3341e4bd49e26c7bffc791f3cc0f21e454b285c771a065b562546682002317,0x98008f2fe4401e5bd44a3caf8cc84d8f7ff8f29e7b4b285c763a065b562546642002317,0xf35e6ac6b8f2a03ccf88e1363dff8f31eabadec729dc8154071ab12870295,0x8017c,
0x195bd2,0x169716,0x4c00232f7ad083cef8d0637ffbffe3ce7a2b83cdf90e9650b90d7a0671a8f551a0c4004357,0x4c0023d0fac503d0790a43cff8d0437ffbffe3cf7a333650b90b8a0671a8f551a084004357,
0x4c0023d2788ac3d1f95a63d17afb22fb7870e1fd796ce37ffbfff6f63970ac816a80e26a3d54387359,0x195bd2,0x130002344fa74f8f4fe34f23d379f6a0f4be442426c7bfffd942e39bda06906ac4951a791000f3d7,0xf57e2283d578780f53eb323d478fa09b1effe1fd796c5bd8e53bc814a0386ac450e02d7,
0x161c2e,0x815e0e4134794b007deffe185fa290f5bec523d6783e60e2e612c840a03669ed50d72d7,0xf5fe0ba3d77b090755e52801f7bff8767e87012af827e0e2e612c840a02f6a1350bb2d7
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified24 : check rules ![409500, 230949, 71550, 189000, 404748, 199998, 59625, 173250] tree24 = true := by decide +kernel

private lemma part24 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 71550, 189000, 404748, 199998, 59625, 173250] v) : False :=
  sound rules v hm tree24 _ hb verified24

set_option maxRecDepth 10000 in
private def tree25 : Tree := (decode 40 [
0x152616,0x33d7b907b1f0e84e7e5709cbd5823d7bfc7b0f00eaf4e726456810a20215,0xcf5ee7104fdfe3d97bc0412f09eaf4e73e45680ca18211
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified25 : check rules ![409500, 261900, 71550, 189000, 400000, 230949, 47700, 157500] tree25 = true := by decide +kernel

private lemma part25 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 71550, 189000, 400000, 230949, 47700, 157500] v) : False :=
  sound rules v hm tree25 _ hb verified25

set_option maxRecDepth 10000 in
private def tree26 : Tree := (decode 40 [
0x152616,0xa309c,0x1a4db2,0x311e20,
0x142ffe,0x195bd2,0x97624,0x87dfff8521e48347b5f5c243da78d311ecfc4ab88ebe6abac3e72cbca0468d4d0d44ab88022397,
0x7b9f3860f71e545155bd4ae2777bffc7b7f0010f6de3b4b0f9c70ca074356a147682005317,0x43effe3defae28c11e49a3de788b8f77e2f43dd79a55bd8e597c821a0466a6851172d7,0x195bd2,0x97624,
0x4c002010fbffe39c79f9c2f2f8f043dffac5a3df7949361f38f9ea0755a9a151e08400c357,0xe0fe51d1f0bc7682777bffc7c1f39d8f81ea00b0f9c6e6a074356a947682005315,0x4c008043effe3e27ad10311e204305f9390f87e6343b378a9dbd8e597c821a0406a6851022d9,0x142ffe,
0x195bd2,0x97624,0x13000234a79e5f8f8fe540a035fbfff8f8deaa7e3e2f8ed558bee3b59a07476aac051daa100233d7,0x98008dc3e50f1f2bc7123e4fa7247c8f35989f9efffb17dc6a6a06f358a547122004317,
0x4c0023e5fab723a5f884e035fbffe151f91c0260f98de38578b4d6f63954fc81c2810a6aac14427359,0x195bd2,0x97624,0x4c0023827aa0c035fbffe3e779e1c3e6f93ba3e678e5f62fb8ec4a070daab051cbc4009357,
0x98008fa5e9791f47c9d63e878e307cff36f89f9efffb17dc682a06fb58a547182004317,0x98008fabe6d71f53d5ca035fbffc7d3f2c68be9e29cb7b1caa7c81c501fdaab0a1fa317,0x98008043efff1dabd6c63ec789b07d7f34d8fade690c1c5cb2ec842d01fda9a2a1fd317,0x1a4db2,
0x311e20,0x142ffe,0x195bd2,0x26000803befffc7dbf2cd63ed799ee1f67c7c78aafe91c6c3e71809a07a2d66a947c788012397,
0x4c00401df7ff8c11e4791f7fc3fa3ef7a7a47ddf2640fb9e2bdb7b1c995c81cd01fdacd4a1fd319,0x195bd2,0x26000803befffc7e2f2b583f0fa3491d6bc7c50fc1e6a0ec3e71776a07a2d66a947c508012397,0x4c00401df7ff8ec7e2a71f97d4c43f27889c60bf27b8fc7e3a6b7b1c995c81cd01fdacd4a1fc319,
0x142ffe,0x195bd2,0x260008b7fe8a487e8f2b22040fbfff1f9fcc540fcde3b9ec5f716afa0758d6dd147738800d397,0x98008103efff1fabd330324f8ac47e9f3300bade43eb7b1c922c818501f1adbaa1f2317,
0x195bd2,0x260008abbe53687edf32683f67a1780207dfff8fd7e3b92c5f71621a0758d6dd147720800d397,0x98008fdfe8891e33c6cc3f779a40081f7ff8f11e48eb7b1c5f7c80fd0365adbaa366317,0x4c00401df7ff8fe5e20a1397c8ec10cf92007f1f5058fe1e251c1c5c995c839501e1acd4a1e2319,
0xa309c,0x1a4db2,0x311e20,0x161c2e,
0x195bd2,0x97624,0x98008043efff1bafd5783faf93f07f4f1e08fe7e81cb0f9c7aaa0753534547822006317,0x98008ff3e7661fe3c9f02777bffc7f7f1db0fede9afb0f9c6c0a074356a9476c2005317,
0x10fbf8ff9e081bf7998601e583fdfaf0ff5e0a3ab787dbd8e59c82a046a65101d9,0x195bd2,0x97624,0x98008043efff1ccfc9a83ff7a134774f5338ffbe3c1b0f9c785a075b534547822006317,
0x98009003e3b82003cf2c2777bffc778f2660fffe961b0f9c6a1a074356a947682005317,0x10fbff8fdde9de402788d0617e528123797e1007e10c4017886dbd8e597c821a03d6a8150f32d9,0x161c2e,0x195bd2,
0x97624,0x4c00238afa8bc40379ed8035fbffe402f8e643497932962fb8e7ba0711aab051cc84009357,0xffde708809f1c64047a4b13f3dff900fe4c2c5f7198a070d6294718801295,0x4c002346f87a4405f94b4035fbffe18df944c3fd7819433579a6c405797716f63954fc81c280e76ad31439a35b,
0x195bd2,0x97624,0x3cb7a7700d7effe40778e6101be4a040679f9d8bee38ea0716aac51cc10022d5,0x98009021e39b203fce823b17a3844fcf7ff8f37e499b17dc64ca06fb58a547162004317,
0x4c00240a78a98409f8980035fbffe4097a030408f835a33bf911233b79b956f6393b8c81a281176acd9445d35b,0x4c002010fbffe19b7857440bf8d7040b7a02417779dcc118f93a240af80fd838b965ec842680d16aa95434535b,0x1a4db2,0x311e20,
0x161c2e,0x195bd2,0x4c00200efbffe40df9b0e40d7a23240cf94e840c78f7f61f38b75a079dacd551efc4009357,0x1300200efbff8969e8c040ef8de1039e714350f91f5bd8e320c813a06f6b3551bc2d7,
0x195bd2,0x4c00200efbffe410f901e4107a10440ff9c2240f7944361f38b68a07a1acd551f084009357,0x1300200efbff9049e73e313fa1d9047e37841179155bd8e30fc812a06f6b3551bc2d7,0x161c2e,
0x195bd2,0x104de3bc081f7fe3ddf94218ebd03104be676c5f715ba076d6dd4770801295,0x98008103efff20a7c8cc30a7a10c828f35b904fe365b7b1c5d8c80fd0365adbaa365317,0x195bd2,
0xe2be7d0081f7fe3a0f93720afcd79055e3eac5f715ba076d6dd4770801295,0x9800905fe6e620bbc87e416f8da8081f7ff9059e7fbb7b1c5bfc80f50365adbaa363317,0x9800200efbfff20cfd3f885dde2f54231f0d924197836d20c7c3f39061e57eb07172655c838f4074dad0c2874b39b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified26 : check rules ![404748, 230949, 95400, 189000, 400000, 199998, 71550, 157500] tree26 = true := by decide +kernel

private lemma part26 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 95400, 189000, 400000, 199998, 71550, 157500] v) : False :=
  sound rules v hm tree26 _ hb verified26

set_option maxRecDepth 10000 in
private def tree27 : Tree := (decode 40 [
0xa309c,0x1a4db2,0x31b2a0,0x142ffe,
0x195bd2,0x97624,0x13000204a7bfff8ec9e724841afa8830adbe4ffc41a78e0ed900e382ba06ef6aef951c1d100183d7,0x1071e4d8b13eff906fe360b9fe93906de65d900e32281b6b5546c253,
0x98000869fe63ed0253dfffe41dfa8d6883af2ed99073e2b14b7b1ca20cc8173501f95abbe6a1f93417,0x97624,0x195bd2,0x4c00241efa7ca04a7bffe3b478db041e79c9a3ee792e364038df2a06c1abbe51b604006357,
0xd6de5b61b079198129effe0c47871907fea2241f78965bd8e510c817a0396aef50e32d7,0x195bd2,0x4c002421792d62c4fbffe408f8d86420fa3ce42079a1564038c41a06b1ad4f51b0c4005357,0x4c00908be1c61b079209089e9b02c4fbff88a9e478421f896dbd8e4abc815a0386b5450e12d9,
0x142ffe,0x97624,0x13b516,0x4c002423f8db2363fa4140567bffe42379c8c0ba79d6f6bc38e46a04a1bed6513b44013357,
0x4c0023657a43809a79d140567bffe42479cc23df78d336bc38e61a0485bee9513444014357,0x1300023f0f99530d05e69f6383f8d300b23efffe363fa2f95af0e33d1a04806ff0851318100463d7,0x97624,0x195bd2,
0x4c00242679218425f8d1042579b100567bffe424fa589650b8d19a067daccc51a204003357,0x10a1e61484ff126427794602b3dff909be9bedec7266c8134071acca86f295,0x195bd2,0x980090a7e873214bcc583caf8ce8591f7ff90a3e483b285c5c2a066b5c8946742001317,
0x98008f85e30a1fe3c82242afa234591f7ff90a9e65ab7b1c60bc80c50309ae44a30a317,0x142ffe,0x4c00469df1228129efff0d1bc89842c79750857f53c90ade1cdc1c5ca20c835501cdabbea1cd319,0x4c008129effe1b9f91386fde76642df86490b5e03042cfa8860e2e510c835a0326af450ca2d9,
0x1a4db2,0x31b2a0,0x142ffe,0x195bd2,
0x4c0023a9f8e3429ef94a642ef976842e7a0b600ffbfff64038aafa0709ae9f51c684005357,0x4c00242ff8d4624dfa14042f7983200ffbffe37a7926f6f638b59c80d281a96ba7d46a3357,0x195bd2,0x4c002431797ec430f9faa2def93f800ffbffe43078e3364038a6ba0709ae9f51c644004357,
0x2600090cde8094865f23b243278d47007fdfff90c7e634adec71637c80cd40d49ae9fa8d47397,0x142ffe,0xaeb14,0x4c0020647bffe3f1791c44347967e433f9f963ecf8cbf6bc38a98a0625af8d5197c400e357,
0x10d5e7311ffbca5a434f8ca00c9f7ff8dc5e471b5e1c4b1a0623614546502006315,0xaeb14,0x191efff21b7cb8640cf913486cf3d210d7e330b5e1c52ea062b5f1946602007315,0x437f8ca10dde54c32779130193effe23af9bd5af0e24aa0626c28519410032d5,
0x142ffe,0x260023f97828868df0d5068de3bd0de3c81200ffbffc870f4580fc7e1cdc1c5c8b0c82dd0185af0ea18531b,0x439f8e34373f2101027e19421cbcb18438f81fc37ef295003fefffc1c5c8b0c82dd0185af16a183319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified27 : check rules ![409500, 230949, 95400, 173250, 404748, 199998, 71550, 157500] tree27 = true := by decide +kernel

private lemma part27 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 95400, 173250, 404748, 199998, 71550, 157500] v) : False :=
  sound rules v hm tree27 _ hb verified27

set_option maxRecDepth 10000 in
private def tree28 : Tree := (decode 40 [
0xa309c,0x1a4db2,0x31b2a0,0x161c2e,
0x97624,0x195bd2,0x4c00204a7bffe43af9d503887925e43a7a6843bdf8dbf64038da9a06c9abbe51b7c4006357,0x4a7bff90f3e48643c79b910efea9a43b7891dbd8e510c817a0396aef50e32d5,
0x195bd2,0x10f7e4890dbe6a8ddbe8a90f5e360b13effd900e30281b6b5546c253,0x980090fde6e91627dffe43ef8c7887cf4670e9de406b7b1c65fc80ed0321ad50a31e317,0x97624,
0x195bd2,0x4c00234bfa54c04a7bffe44079e04350f91bc43ff8dbb64038d67a06c9abbe51b744006357,0x98008129efff196bd2ee3caf8c88882f1f09103e7c6b7b1c71dc810d0321abbea322317,0x130002442f90e49109e6f463c4fa1890b13efffe441f8d885aaee2ff5a067b6b53f51b10100493d7,
0x161c2e,0x97624,0x195bd2,0x4c002443f9bc03c47918444378d103227a4580567bfff650b8cd9a067daccc51a204003357,
0x4c00244479c96399f8fbc3fa78c3e361fa4bc0567bfff6f638d77c80d681886b331461f357,0x4c0002445790ae8440799c8a444f8ce522c8fbfffe325fa0b276bc38b833a06341ae45a519ca4400fa457,0x97624,0x195bd2,
0x98009119e725222fc6983457a328829f21d0159efffb285c656a067b599946862002317,0x1121e31088ff47044779d502b3dff911be3cedec71a8c80d40c5acca8c4295,0x13000244b79fa2112be000e2c8fbfff9129e33b4449f90259125e0038448f9a5ddaf0e2d16a06386b932519d31003d3db,0x161c2e,
0x815e0de13479140129effe44c78138617e73444bfa8860e2e510c835a02d6b2a50b32d7,0x2600204a7bffc89bf32f0755e324226bc8a41d9f9490255f0a61133e2bcc1c5ca20c83550175ac7ca17331b,0x1a4db2,0x31b2a0,
0x161c2e,0xaeb14,0x4c0023d3f8d6444f798f444ef916a00ffbffe44e79f696abb8acea0671ae9f51ac84010357,0x98008b07e456227fcb7e04efbffc88bf1ac0dc7e722b55dc4caa06635f9d469e2007317,
0xaeb14,0x451790c9143e36a3c979e5803feffe450799c5aaee2aca0676ba751ac10042d5,0x98008ed7e42e0277dffe45278dfc8a3f2ff10e9e6e4b55dc4caa06635f9d469c2007317,0x161c2e,
0xaeb14,0x98008191efff22a3cecc453f90948a6f196914be5e5b5e1c512a06235f19465a2007317,0x455f95e9155e6ba064fbff9153e33a3b379095af0e244a0626c28519310032d5,0xaeb14,
0x191efff19fbce4a45778d288adf30f9159e401b5e1c50ba062b5f19465c2007315,0x98008eabe3ff22c7c6c0458799f48aff2dc0193efffb5e1c487a061b6145464c2006317,0x161c2e,0x2600220578510268f2349169e53822cfc820185f913401ff7ff9165e0cfc1c5c8b0c82dd016daf7ca16e31b,
0x8b6f36c116be2a00eabc80c1d9f9a5401ff7ff84abe029c1c5c978c831d0125af12a124317
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified28 : check rules ![409500, 230949, 95400, 189000, 404748, 199998, 71550, 173250] tree28 = true := by decide +kernel

private lemma part28 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 95400, 189000, 404748, 199998, 71550, 173250] v) : False :=
  sound rules v hm tree28 _ hb verified28

set_option maxRecDepth 10000 in
private def tree29 : Tree := (decode 40 [
0x152616,0x13002010fbff9173ecb845c7ad4116fe1023d8781beaf4e597c884a0316a6850c52d7,0x26008043effc8bbf20c45d79e9104fd9e0825e08b57a72efc88d404da9a284d297
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified29 : check rules ![409500, 261900, 95400, 189000, 400000, 230949, 71550, 157500] tree29 = true := by decide +kernel

private lemma part29 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 189000, 400000, 230949, 71550, 157500] v) : False :=
  sound rules v hm tree29 _ hb verified29

set_option maxRecDepth 10000 in
private def tree30 : Tree := (decode 40 [
0x174ac,0x1a4db2,0x311e20,0x18085e,
0x13001119fd3b44607bffc8bff530917de88022f7dcf045e79038643f59fda2ae551d083151002014319,0xba34,0x4c009189e92a2247bff9187e622385fa8d9185e6ea460f84dda2ae3cfa0a452ad10072d7,0x26002464fac508c8f32a810befff231fd530463794ec8c5f075da2ae41cd05014a76200f317,
0x18085e,0x980048ccf26d08cbf27dc8caf7ffc265f27ae82046dfbd4810351,0xba34,0x467f8488cef2207e3e182337dfe24e794c440f26d045ba8a44213,
0x8d0f0a5c8cef27503f1f7ffc2bff2b6421ef27500bdf2e5a82756fffd49d4353,0x18085e,0x98024667a172353dad09abe7608d3f37a4697b6f2347dffe0e2e50d907a837a9bd297,0x468784919de2a46c7bf91afe1046b7ae9133e4846afa8e0e2e5dc84a065181d7,
0x1a4db2,0x311e20,0x18085e,0x22f24,
0x4c008867effe46d79518447ea0c46cfad084a5e63625bf84c5a2ae402a0a152a310072d7,0x1300091bdefff86f3e11d11b5e52191bbea6a11b9ec0111b7e5d55a2ae452682715290c4020357,0x195bd2,0x22f24,
0x260024627a3548e2f17a91c3e62c2383d5ea2347bffc8dff2f9587ce46ad04fd4a2c2007317,0x1300091cdec8a11cbe4eb91c9eb5691c7e590823fefff80f7e104587ce4bd682675275c400e357,0x4c0048e9f7ff91d1e59c2383d6a8473faf008e3f2b9dbd8e490e40da8268a4d1315,0x18085e,
0x22f24,0x98004491f2f748caf7ffc8ebf27c422ff2c648eaf325a827c6fffd49f1353,0x195bd2,0x1300048ecf264e170f961102efcabf9195efffc03bf303141329bfffa9327393,
0x4c0091dfe8e04767aa291dde2fa476f94d11c3e5a21d47bffdbd8e470c817a09452522d7,0x22f24,0x188346,0x11cdebb91e7e4d91e5e0f11e3ead91e1e5985afeffda6ce472825526c402255,
0x1300091f1efff91efe4ba11ede94e0d7be0ca8483eb5191ebe57391e9e2b65a6ce4a72823d525d04020359,0x195bd2,0x188346,0x1300123f3d30847df94e8598f7ff8695e11409bbd67047d78be08f9f256d8bee4c250499495a2006319,
0x130012403d76417f783b48fff28891ede9f416b3dffe47f78b308fdf24558bee4fa5047549142006319,0x4c009205effe47bf91911ffe4e8480fb1804ddeb781bdf82ddbd8e4ddc81aa08d52322d7,0x18085e,0x13002482faba91dbe538482794f8447ea80481fbffe0e2e431c832a09552542d5,
0x13002485780a1213e5b84847bff91ffe180483f9bf920dee2e46af8e2e0e2e717c854a04251092d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified30 : check rules ![404748, 230949, 23850, 204750, 400000, 199998, 0, 189000] tree30 = true := by decide +kernel

private lemma part30 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 23850, 204750, 400000, 199998, 0, 189000] v) : False :=
  sound rules v hm tree30 _ hb verified30

set_option maxRecDepth 10000 in
private def tree31 : Tree := (decode 40 [
0x174ac,0x1a4db2,0x311e20,0x19f48e,
0x195bd2,0xba34,0x13002487788b81f7e5e8486f94c9219e8b012cfac808a1effe485f85cd87ce433a0a3529910032d9,0x260021c478360912f3069223e50a2443d70e487fae58520f7ffd87ce485504f14a142007317,
0x4c00875de53648a78740bf1effe21979911227e8fe12cfae0dbd8e458c81aa09e52782d7,0x195bd2,0xba34,0x239fbffc38af2b59231e4fb245fd6bc48b7b060915f0a9d87ce49f504e149f62007315,
0x13000922fe9e70a4fefff9237e5b89235ec810c6be2331233e55d587ce4f3a825752668400f357,0x130009237e13588abe4c01231e4b2922dec7d123de68c123be4bf1239efffdbd8e4c572071a09654965359,0x19f48e,0x195bd2,
0xba34,0x98004921f22cc920f259c91ff7ffc4a7f21e681dd6e2294775351,0x1979a6,0x4c009249e5b005df83a9247eb8a4917ada0b15effe1d3f93258bee48aa096526410032d7,
0x260024947961c927f5e60981efff0d2bc18a4937af88925f25558bee4c15049549542006317,0x13000124a3cfc9e495f9aa6c607f24f50599e707424abdf662494faa59491ff7fffdbd8e622ce4101e8354ea6a9b419,0xba34,0x195bd2,
0x1a6f76,0x26002250797b492df5fc8973efff23d3c1ea4967a97c084f29fd8bee4a5d04a549722006317,0x4c009263e7324987bb7925fe5ea2637bb3925deffe358799bd8bee63da0b952f510042d7,0x26002498f9c58934f30a9267e6df04a3dc70496fbffc932f7545bd8e6356410682eaa5d3317,
0x195bd2,0x1a6f76,0x2600249c78870937f2ad926de52d24d7d8c42d67bffc92cf4fa58bee4fa5047149142006317,0x49df93a84cdece0129794c1275ec4e49cfbffd8bee532a08a523410032d3,
0x4c00927deffe49ef91008abe05249e7afc926beca81297940dbd8e517c81ba08852202d7,0x1287efff9285ee029283ef7a84a5e0e91281e109927fe20c60e2e7017214ca05054504355,0x1a4db2,0x311e20,
0x19f48e,0x195bd2,0x22f24,0x13000928de5a49223e4db928bec579289ebeb0a45efff877fe0c9587ce4d9e825f526dc400f357,
0x980024a57b1332447c94f0799e0ba8949f7ffe4a47b45e251fca78d87ce52f541221494f08020397,0x260024a77b11494df2401299e0932513d89a4a3f947494bf7ffdbd8e501e40ee8246a48c317,0x195bd2,0x22f24,
0x4c000922fea96a31cf891512a3e54e64a8794778a55efffe4a7fb3a6d87ce54b5a08f0524c3100413d7,0x9800248bfad242553c9c512a7efffc6ecf12b84a97935e09bbda9dd87ce5a49410e948b988022397,0x12b1eff92a9e4c12afe1d92ade08129fed4123beae12abe40dbd8e573208a089488257,0x19f48e,
0x22f24,0x195bd2,0x1979a6,0x4c00495cf6240293efff256fca9c4ad795d8959f5e758bee4ded048549382006315,
0x130008b37efff92c3e0b712c1ec4912bfe25e92bde52392bbea2c124be47bd8bee51628232523dc400c359,0x13002306fbff92cbe2364b2782092c7e9f24af793d12b3ec0e4b17914dbd8e4f9c81aa08a52292d9,0x195bd2,0x1979a6,
0x1300092d1ed090b3befff87dfe0ca12cfe4e992cdec2e874fe469d8bee533a82285234c400c357,0x1300092dbe4ea12d9e27192d7ecac92bbeadc92d5efff92d3e4bad8bee56e682145220c400d357,0x13002368fbff9299e0824b7789212c7eaa24b37b1c92c5e40e4b4f923dbd8e551c81ca083520d2d9,0x22f24,
0x195bd2,0x1a6f76,0x130011aebc12c4b9788b4971f27992e1ecc724b3d5442d97bffc96ff229d8bee5515043948a62006319,0x1300092eded1612ebe4a712e9e4c612e7ed4a0b3fefffd8bee58c6820a52174400d355,
0x4c0092f1ecae49ef8fc12efe0604ba792592e1ed0c32cfbffdbd8e56dc81da08152022d7,0x195bd2,0x1a6f76,0x260024be792842baf24512f7e23f25ebda624967ad60979f7ffd8bee5ac503fd48302007317,
0x260bdffe1697b6c4981f1061301e45c25ffd79c4bf781e097df1f2d8bee5e7503d547e02007317,0x4c00927be3944ab781d1301e42c3a17bff92f5ed744c1fb5d5bd8e5c9c81ea07951e22d7,0x4c0022977bffe4c37a78e4c2f9a8c4c0783304a0f9a1e4a07a9164c278071838b9f7cc85d680eb6801943ae35b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified31 : check rules ![404748, 230949, 23850, 220500, 400000, 199998, 0, 204750] tree31 = true := by decide +kernel

private lemma part31 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 23850, 220500, 400000, 199998, 0, 204750] v) : False :=
  sound rules v hm tree31 _ hb verified31

set_option maxRecDepth 10000 in
private def tree32 : Tree := (decode 40 [
0x174ac,0x1a4db2,0x31b2a0,0x18085e,
0x24ef268034f92c2627c1e1311effc987f2a34105b9ba904291,0xba34,0x4c0042d1f0538551efff1293c8ec4c5f8eb898af23ed03adb8a2a3ae313,0x1300044d3f2b164c6f958b094bcad6124de499898cf7fff41269bfffa9266393,
0x18085e,0x4c00406cf068131fe46b263bc7441a07bffc8dff21fd03a1b8baa3a2313,0xba34,0x105e4313ebc7e1de7914990f7fd039b8ea3820f,
0x1325e44c946f27e1c4782e237bc9f9321effc991f2274115bffa913293,0x31b2a0,0x18085e,0x4cafbec24ef489329eff1357d044c47bfc993f5460e2e61642283ea7b215,
0x1333ebd04cc78638491effe4cbf84b84a5e2024cb7bb060e2e5e8c842a05e51782d5,0x1b3f92,0x18085e,0x1339ee11337edd9335e68081beff897fe7311bfe79df34e55f20ba0d14d0255,
0x128de7f49a1f4584d07b9c12c7c3b133fe74099ef404047fbff2677d1b5f34e68b906e83729b7299,0x260024d3791a09a5f0a61349e330268fd94e4d17af3836bf7ffe290e797e430680d8a1af317,0x1a4db2,0x31b2a0,
0x18085e,0x22f24,0x980049a9f2e982a7f299c9a8f2554988f7ffc9a7f2c2e82556fffd4955353,0x195bd2,
0x980049abf21b450ff20102abf1e7439cf0118225f00f89aaf7ffe81c06e3f54702355,0x260024d6fb0a02b0f07b8db5efff26b3c922112f94342c2f5595bd8e492e40aa8248a491317,0x22f24,0x195bd2,
0x980040cbf28209aff23789aef28640c6f07648ddf237898cf7ffe82376fffd48de355,0x130009363e9579361e54282d5efff935de52411bbeb4108f7e299dbd8e4abf2056a09094907357,0x195bd2,0x188346,
0x98004391f26409b3f22309b2f22302c3f08082e5f257c98cf7ffe82236fffd488c355,0x3c9f7ffc516f1d049b5f1d2c9b4f1fda81a86e57d46a034f,0x13000936fe4ff1363ea031365eba1136be4be136de2b082abefffdbd8e501b205ca089d489d357,0x18085e,
0x22f24,0x26002080f9464257f078131de458266fdffe4dc7939c8e4f22c50459bffea458315,0x260008215e4c142b0f07004dd7924b263bc8609337efffc9b9f2183410c1bfffa90c1395,0x31d7c0,
0x22f24,0x980048ecf21248e8f2694598f255c990f7ffc8e3f257e82126fffd4849353,0x4def8ffc59bf22e1379e4602643dffe4ddf8ffc0cdf05150401bffea3ff313,0x5b5e03e2703d4bc4dff9c909bef0c950185bffea18430f,
0x31b2a0,0x18085e,0x130010ee3dffe4ca79264225f14b1387e09d26a3da6c4e179d8c9c1f19ee0e2e570641ea81baa372319,0x90af0224e37bff2717d37936be08c996f32246ef8bc2713d8ae0e2e76390a680e2870297,
0x1b3f92,0x18085e,0xf9efff9375e4c61361e518938feb9f11c9eac9df34e48272096a08c148bf353,0x1300048ecf6fbc4e5f8c2104a3dfff9395e50c09c9f3daa16d7899b2723c10ddf34e5e179061e8199a8cce399,
0x130024e878e0939feffe4e779da139be01e4d279299347e79a4e679fa6290e767c85ea02f680150bc2db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified32 : check rules ![409500, 230949, 23850, 204750, 404748, 199998, 0, 189000] tree32 = true := by decide +kernel

private lemma part32 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 23850, 204750, 404748, 199998, 0, 189000] v) : False :=
  sound rules v hm tree32 _ hb verified32

set_option maxRecDepth 10000 in
private def tree33 : Tree := (decode 40 [
0x174ac,0x1a4db2,0x31b2a0,0x19f48e,
0xba34,0x4c00049d3f1c6a93a5e44b823cbc7bf44e8fbfffc079f0575d038d5b8e54a38d5413,0x195bd2,0x9800114d3c7b449d4f7fff0ed3c80008dff2030a06e16e47a51b853d1,
0x130008599e08893afe47113adebd413abebba0c35efff91bfe531dbd8e4c7b2057a08e148e2357,0xba34,0x195bd2,0x9800049d8f1b4384d2f7fffc912f20bac1d5f033a045ff1e39e81b446e4bc546d0e453,
0x980044edfae010c77dfff89a5ead3c934f24924ed795992767c3295bd8e4e1d902ce8230a9184397,0x195bd2,0x1a6f76,0x1300042fef23ee4eef94932773dfff8b8be495c1c6f2175410b9bfffa90ba393,
0x9800012763c82d103eff03bfa14f3c8c5c88f1f20b44277fdffffc9def26073a082d16fffff520b444d5,0x1300049dbf538a4f0f90a81477dfff93c1e1cb41c6f66821d8f813a277bc9af5bd8e538b902fe8215290a8399,0x19f48e,0xba34,
0x980049e5f213c9e4f7ffc9e3f114c468f23109e2f257281e86f2c547a1353,0x1979a6,0x980049e8f7ffc2b0f1bcc9e7f19c89e6f00548f0f062c520f1dae81a26e5e14687355,0x980024f578e51151fc71e92a3e3b209e9f7fff40ccdb99928ccd391,
0x31d7c0,0xba34,0x980012343c7e949edf1a85088fc0d289ecf7fff16b3c0e849ebf1ba7a06a16e8c451a853d5,0x1a6f76,
0x980049f0f1f4c9ecf7ffc37bf03009eff1f4c9eef24444c8f223681f56fffd47d3355,0x2600084c9e3d249f2f1e924a8f835627c7dfff8b65e41643b1f1ee140f49bfffa8f49395,0x9800127d7c319c275f4ea327d3cf5e49f3f0224a03076ffff50c1c3d1,0x19f48e,
0xba34,0x2600246878c109f8f7ff93efe05c27dbc45c1b8fba78278f6bc60e2e6bc6423a8144a287317,0x4c0049faf041930bed2e27e7df204a8f8b004f5f7ffe0e2e6976422a8130a262315,0x130004530f7ffe4fe7bf02157fc0bf93ebe23189d9f0b3c4f9f81a527efda4ce0e2e720b9095e8115a88ae399,
0x1a4db2,0x31b2a0,0x19f48e,0x22f24,
0x195bd2,0x1979a6,0x2600093b5e4058592f7ffe18f78e3609afc0300a21e3b40255f00a940d61b94fa8d60395,0x260004a00f257214dfc8f749fff264527fbdfffc9fdf2111a08446ffff521113d3,
0x9800250079331275fc8790c49efffca03f61be5017b1e32807c0fcdbd8e51d1902ee821ea90f2397,0x195bd2,0x318d80,0x1979a6,
0x26002503faa9054bf7ff940de4f90897c956502f8a4ca04f624d900e5525042148722006317,0x2600216e7b31ca0af2099413ed7a0f33c14031efbffca08f2405900e58c503f948262007317,0x1979a6,0x1f07bff096fc6f8a79e364a0bf1dd40cdb9a28cb28f,
0x130009421ecdd8ac5efff941fe25d0799e09b941de460141beb3e9419e3fc5921e59f681f351fe0400b359,0x4a6781f275fc7e941de464a12f7fe5027b252847da75bd8e57590328202900295,0x22f24,0x195bd2,
0x318d80,0x1a6f76,0x13001252bd9ca50a790986baf0479427eadf2527dffe29ff88808dbf25bd900e56fd040d484c2006319,0x260024ec78ff43f7f038846de48515cbdffe50b7b59ca15f6a1d900e5ab503e147fa2007317,
0x1a6f76,0x98004a19f7ffca18f239826ef1f6414ff2154a17f237a81f66fffd47d9353,0x130009201ed7a0b4fefff9437ed5d8485e4679435e4575921e5bc281e851f40400c355,0x130009295ed3993c3e3d81439ecfe92efe05b8485e46c0cd7efffdbd8e59332066a07d947d8357,
0x195bd2,0x1a6f76,0x4c00001287fdaadc3143dedd0b207b5f7ffffe4de79129aa2877c8da56d900e5cf2e540f5c6d47d5b588013c0595,0x1300025117b05a13b1e3b664defb7629443e1fe45107906b12fde071a33efbfffd900e60b4a075851e03100293d9,
0x4c004a1ff6cf144bedc22883c8005127bffca23f1f4dbd8e5ee640da81d4a3a8315,0x19f48e,0x31d7c0,0x22f24,
0x980001289fc00408a26f1947f0f83dffffc947f05a5124e7c6d988a01f19cdea065606e6a7e5195814d5,0x195bd2,0x9800128abdfffca29f1af028a3c71d859ff19dea062d6e74b518b43d1,0x130002516fb2b99459ed72a4baf914a9453e43ce515fbfffdbd8e58f8c8179a07c651f173d5,
0x980011007c31aca30f01f828bfced78a2ef50bda03076ffff50c1c3d1,0x31d7c0,0x22f24,0x195bd2,
0x2600022eef8cae4709f7fff9463e001f27cbc618c4aa7829d43f7f18de5030e5b9e34a30e5415,0x980024ac7bfff28cfc8221465eb5a8954f22062b7f876d259bda96dbd8e5ad59030681e628f31397,0x195bd2,0x1a6f76,
0x1300045c0f187251b78cf728d7c5f38e23efffca34f031540be9ba0c28be7393,0x51d7b7d4a31f1c11473efff25fbc0d451c7b910a37f1ed5942e62bd037947182005315,0x28fbdb665197b054a3df0f512ade06928f3dffe51df8d70a37f1eb5bd8e60ae40ce81c4a388317,0x980009481e147d09d7d3a8c4fa79ebc8a3ff040b501839bfffea1838411,
0x19f48e,0x22f24,0x47df865493cf4c7948be2b52913dffe521fb9f8a42f2091483e00bc1c5ce7ec84c501d9a002a1d8319,0x518781948be68523fb3148de0250278c1485e9e4a5fbfe0e2e7bc85a0350c1d7,
0x260024ac7bffc94af27793f9e6c62927d3e45247aecc9fbf039947fe0d6c1c5cfefc853d0191a0c0a18f31b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified33 : check rules ![409500, 230949, 23850, 220500, 404748, 199998, 0, 204750] tree33 = true := by decide +kernel

private lemma part33 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 23850, 220500, 404748, 199998, 0, 204750] v) : False :=
  sound rules v hm tree33 _ hb verified33

set_option maxRecDepth 10000 in
private def tree34 : Tree := (decode 40 [
0x45dfc,0x1a4db2,0x311e20,0x18085e,
0x195bd2,0x3a384,0x1365eac149be4f9499e379497e940a05eff8d61e141495e57587ce4a2827527c401257,0x13000949feb20949be4c807dfe12c149de3979497e9f007e1efff8385e516587ce4f82825552640400f359,
0x14c3dff9365eb1ca50f2d046a7b2d070bc9fdbd8e4c9903a825a92c293,0x195bd2,0x3a384,0x980024627a89e294bcb5814a3e32ac9bcf29664dcfaeda048fdfffd87ce513d4126949730801f397,
0x1300042d5f60a24627ab57050bc1be94a7e343812cf7ffe13e7931f2397c904587ce56af41185490408021399,0x1300104e7dffe52b78334a55f45584f9e2192953cb0c4dcfbb708c6f17a5bd8e6716413281a4a349319,0x18085e,0x3a384,
0x195bd2,0x178d76,0x2600217d7853ca10f5558e5becb3030bdffe52bf92e4a37f29158bee4a9504a549722006317,0x26002518793f8149f7ff94b3e9bf0e97d64052c78ce8392f2e0d8bee4dfd048549362006317,
0x4c009421eae6204fbff8e77ec9a518793514b5e4724f5f83b5bd8e4c4c819a08e52392d7,0x195bd2,0x178d76,0x260021fafbffca5df26214b9ed7609abc26e52dfac18a57f244d8bee4fd5047149122006317,
0x26002530fb6fca60f5be0659e1101677dffe52ff9278a5ef232d8bee535d044d48ca2006317,0x4c0091dfea32529794693c1e32e52ff91d94c5effe52dfad15bd8e519c81ba08852202d7,0x3a384,0x195bd2,
0x188346,0x26002532fae5c59bf7ff92c3e0ff2993c9aa531fb5008f9f23bd8bee5185046148ee2006317,0x130008757ec148d75e0db11edeaa492e5e2e50297efff91fbe455147fe4aed8bee5526821e522a8400d359,0x4c0094cbebda533f82a11efe42a3167bff94cded2651ff920dbd8e535c81ba08552162d7,
0x195bd2,0x188346,0x4c004a6af2958e7befff0a3bd7f2534f91d4a68f705d8bee5715042548802006315,0x4c004a6df63a94d9e4e029afc8924a47b950979f7ffd8bee5acd03fd482e2007315,
0x1300253878b5051dec3647bf8f414ade0b8535f90814dfeb185377bffdbd8e58cc81da07e51f82d9,0x130004a76f04aa53af820a29d3c9d714e7e7034a72f7e06538f90ec080fdfffe0e2e78f590b3680f6a87b3399,0x1a4db2,0x311e20,
0x18085e,0x195bd2,0x51874,0x4c0008667e5abe1507adf614f1e4b8253bf8ed69497ea9e01edfbfffd87ce54f0a08e9524a9100413d7,
0x9800214a7916229efd7b2149be4490a7af1e863897bfff29e7c21e1497eb53ac3e72d45a086cd002548b10802339b,0x2600253ef83dc294f0940541ef2e236bc4ac53e7981c3b3f4d60e2fefffb7b1ce06c829d02d5a002a2d431b,0x195bd2,0x51874,
0x1300048c4f5c641a3f91970e83d8ea94ffe0e50a7ef1aea09a7bfff2397c85dd87ce5c654108d488c88023399,0x980024627801c0a53c72b9503e0e80759f7ffe472f8eb02a03d955121fef272c3e73081a0774d001d47bf0802539b,0x1300214a781f0417effe52afa9b0bebefb852a79a99505e0a84637845dbd8e7bfc82ea04251092d9,0x18085e,
0x195bd2,0x51874,0x178d76,0x13000950beaa98643e4681509eb610ccbefff8b8fe1201507e39c94afe45458bee554e821d522a0400d359,
0x260021fcfbffca87f5ed950de43e2967d63e1f1f8dbc3e8f29358bee58fd041148582007317,0x178d76,0x4c002542fae223a3fbffe0a1784d21977afa80dff908c33478e2a52bf8fb162fb96a3a0811a06e52118400d35b,0x26002544fb190a59f05e94f3e11c06ffc7ea5447ba88749f7ff94bde3b2b17dcbcda07b340d547ea200731b,
0x477f9974a7df07d9509ef5b2a2fd36e52d788a01bff0829515efffb7b1ce56c825d02b9a01ca2b6319,0x195bd2,0x51874,0x188346,
0x130012a3bc68647e7ae54353f62a950de4162a37c1b25467bffc8f9f201d8bee5cad03e948082007319,0x260025497923ca86f1f49523e31323dbd8265487b360a8ff7ffd8bee609d03bd47b02007317,0x188346,0x2600247e782fca95f085928beed506ffc77054a7bffca93f66511f3e364b17dcc3fa074b40c94780200731b,
0x2600254bfbffca96f4fc1503e0bf23dbcd8e0dff8068a93f7ff91fbe1adb17dcf83a03eb40054434200931b,0x4c00254d7bffe54cfa94647bf844e54c7be74541782c60dff81b6537f9b5f6f639f1fc828e81026802d440935b,0x130022bd7bef8417e14a54ef80e14e7ead8538f9a29539e0ce54dfbafe0e2e7ffc85fa03550d42d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified34 : check rules ![404748, 230949, 47700, 204750, 400000, 199998, 23850, 189000] tree34 = true := by decide +kernel

private lemma part34 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 47700, 204750, 400000, 199998, 23850, 189000] v) : False :=
  sound rules v hm tree34 _ hb verified34

set_option maxRecDepth 10000 in
private def tree35 : Tree := (decode 40 [
0x45dfc,0x1a4db2,0x311e20,0x19f48e,
0x195bd2,0x3a384,0x153fecb03867bff953de2d0514f9359219eb105147947587ce588a08a523810042d5,0x55178300b83da21223e40caa1f75438a7bff2a83c8dd87ce5e341054860802295,
0x130012a7fdef04a6f8ab8aa3f0609393e8d2215fdffe489f9738aa0f10c5bd8e6bee41428190a31e319,0x195bd2,0x3a384,0x98002516fb6812a9fdfff954de3e3caa5f71b05527825e28dfc88f587ce5f9b40fa1481908024397,
0x1a6f76,0x1300248bfb139557e26455578111553effe55478e7050fe3e652dfb66d87ce627a071682551d810052db,0x2abbc77155bee2034ef6f62bf7bff2ab3c5fd87ce64f40d146c0802293,0x1565ef41563ea31561e6f955fe049559e088407e97923be6ddbd8e7ff20ca035433257,
0x19f48e,0x195bd2,0x3a384,0x1979a6,
0x130008581ec92956bedce9569e4831567e4e70b3fefffd8bee58d282095216c400d355,0x130012a3bc50a1c27914cab7f04d956ded132577d72c5467bffc925f20158bee5cb503e948062007319,0x1979a6,0x4c004abbf67b9575e4982ae7dd3c3a4fbffcab8f20f58bee5e9d03d547de2007315,
0x4c00438ff6b5157feed82afbc79655efbffcabcf1f4124be06db17dcc43a0743404147782007319,0x1300042c0f7d2e551f80fd2b0bdfff9579e1ea4ac1f18564b1f981e2b03d1e75bd8e6e899048a817fa8bfa399,0x195bd2,0x3a384,
0x1a6f76,0x595ed90bc1eff9261ee59589e421587e4558bee60681e51ec401253,0x130012b1fc4245637bffc97ff627872dedd52a93c1044bef8d70ac5f1e158bee63450379472e2007319,0x1a6f76,
0x130008d05efff9595edba1593e2459555e0971591e3361259ec3892dfe342d8bee649681a851b68400f359,0x980042f8f71ecacdf188c97ff121caccf7ffcacbf646897df1786c5f7417762fb9a1ea05a1a16051784401035b,0x26002567f9a082caf16f159ded732b37c06849979b8ca42f504909be88cb7b1cfffc82a50161a038a16031b,0x1300255879b615a5e014568f9139283e4da4a079e80407e9ae5687bc4e0e2e7ffc85fa02a680250a92db,
0x1a4db2,0x311e20,0x19f48e,0x195bd2,
0x51874,0x1979a6,0x4c00866de0601a3f8f60f17effe4d878ff95a9ef02569fb47587ce619a075680851e610052d9,0x13002488f8e215b3effe187fb560685e3aa56c7b1b15afe2a656b7808587ce636a06d683951c910052db,
0x1979a6,0x260021f77b4d8294f15f066de31a1a97dffe56df8b24adaf0621219ec14b0f9ccaaa0663400546aa200a31b,0x2600214a780c4911f0e795b1e6972b7bdffe56ef8024adcf4d907e9efffb0f9cf5ba03ab41c14408200c31b,0x570f9c4ae0f6b0417e292537c0a4e4fa98adff411227e6db7b1cffc835019a06a17219,
0x195bd2,0x51874,0x1a6f76,0x13001245fd8300fa7b6dcaa8f17a0ef9efff0d0bc520571f8920ae2f051587ce6665030d4666200a319,
0x260025737a40c320f7ff900dead20e6bc0d0572f9954aa6f0ff15c9e52db0f9cef1a03e34165443e200b31b,0x1a6f76,0x2600248bf9a10ae9f4a690dfe0272ba3d59055478758ae7f29c07edefffb0f9cf39a03a3419d43fe200c31b,0x2600257678da8aebf73495cde00a1fe7d51257578970aa6f17d07edefffb0f9cd06a05ab415145f4200a31b,
0x13002439f9659563e9fe105fa1095dfe780577795b95dbe48c48ef9b2dbd8e7ffc82fa02a680f50a72db,0x19f48e,0x195bd2,0x51874,
0x1979a6,0x4c004af3f79e15e5e0762bc7c7505787bffc370f695074fe382b17dcc66a06fb40e547322007319,0x1300095e3e2cd1095efff95ede27f95ebe3bb15e9ed8012bbec3858bee65da819351a24400f357,0x1979a6,
0x4c00257e7abda57df931c57d7a43257cfbffe57c798d857bf85be1d3f867f62fb9f11a0361a0f750ea4401235b,0x4c00257ffa68c57f79bf457ef804e57cfbffe4aef9aca4207a40c492f86c762fb9eeba0379a0e150f0c401235b,0x2600254d7bb2cb02f7ea9603e196258fcd2e5607a748b00f04a12c5e109b7b1cfffc82a501a9a090a1a931b,0x195bd2,
0x51874,0x1a6f76,0x98004b05f3eb0af1f0748b04f7ffcb03f7ffc92cf421896ff0e1ec5f741f962fb9e34a0381a1b250f20401335b,0x980025847914d214bd75912ffe66743c0f7ffe583fa3dc25f7c395960de019ac5f73c7aa038ad050d43d28802439b,
0x1a6f76,0x130009619e3ac1617edcb9615ee7d1613efff9031e2d4d8bee65de819551a3c400f355,0x4c0025887b13a587fbffe5877b8524bff8df00dffa084586fa4da4befa4db62fb8c4fa1395a3fe54ec0400735b,0x54d7a8a1629e9ea589f8851625e3ba49979b51623e5705217a7d5bd8e7ffc82aa02a680e50a82d9,
0x13002105fa2915dfe73658bf8a7962de21c4a0f9709281e90e58afb2c60e2e7ffc85fa026680c509a2db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified35 : check rules ![404748, 230949, 47700, 220500, 400000, 199998, 23850, 204750] tree35 = true := by decide +kernel

private lemma part35 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 47700, 220500, 400000, 199998, 23850, 204750] v) : False :=
  sound rules v hm tree35 _ hb verified35

set_option maxRecDepth 10000 in
private def tree36 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x18085e,0x3a384,
0x195bd2,0x26000089a5effffcb18f00dd24ed7904fb0e8bc0406063de39640510f1e31540da1db92f1a8da1c495,0x130009631e4af9359e46084f3e9c8156deb0a0c37e31e88f5efff87e7e0e55bd8e4e43205aa08c148c1359,0x195bd2,
0x178d76,0x3c9f7ffcb1af1a803c8f1c64516f1d04b19f061a81a86e57d46a0351,0x4009c,0x2600258f790b0b1df5b81639e10318dbdffe58dfb7082def2335900e541d041d48582004317,
0x4c004b20f28387c5efff2c67c86a58ffb8ac324f5cfd900e56f503fd481e2005315,0x130009647efff9645eb681633e44e9359e4271469e0d21643edb05bd8e53c72060a084d484e357,0x3a384,0x195bd2,
0x188346,0x9b3f210b24f2104d5f2303d1f23c98cf7fc2bdf07a8216ffd484253,0x3466c,0x26002527fb02895cf6c70c43efff0ebbc1a04d7f9060a30f238d900e5605040548302005317,
0x130012ca3c87e593fb0dcb26f16d935fe3fb2c97d62e2e3f831c14ff7ffd900e58bd03e947f62005319,0x130009651e45a9649ebfe94cfe0a21653ed758c7defff9317e4145bd8e557f2062a08294829357,0x195bd2,0x188346,
0x4009c,0x260021827afa8a6af2711657eaf91997dffe59578c4c2e3f21d5900e57cd03f148082005317,0x1eff60d8ac5efff2cb3dce8470f92ec28df2055900e5aad03d547cc2005313,0x13000092d1ee90f165dec97f165be40cc135fe3e980285e0bdd0f6beffffd900e5cfda81eae51f4c04009e457,
0x130009363eb648609ec5e9661efff965be3f914ade0b1965fe2dc9317e3b8dbd8e5b272068a07ad47ad359,0x18085e,0x31d7c0,0x3a384,
0x130004a50f26e40e6f90290fd7c8e89337efffc1c2f226341029bfffa9029393,0x178d76,0x98004326f1b5c6cef7ffc918f19140cdf19dc1e7f059681916e6e94645353,0x130004a2af7ffe0a5f8d3228d3c1371663e31681e7f197940c59b9d2a8c5a393,
0x13ebe1932cd3d552599f80e0b32f36cd0185bffea18430f,0x31d7c0,0x3a384,0x188346,
0x980042e9f1ee4a06f246459df215c398f20d4990f7ffe81ee6fffd47b9353,0x260004709f7fff299fc0f14b35f19f426efc61c496af19dfa061d6e78d518723d3,0x195bd2,0x188346,
0x9800430af1ec41f4f1de83f8f244c990f7ffc59ff1f5281de6fffd477a353,0x5c0f1870347f187c142f047cb36f17d0711f7ffe817d6e82d45f4351,0x130004b3af4b321a3f843a07d3dea794ade0448b39f7ffe59c799652cdfc512dbd8e7267903ca813ca89e6399,0x1677e03a2703d4bc4dff9c90746f0c750185bffea18430f,
0x18085e,0x3a384,0x2600259f7bc08994f32f967be00d2957d45859e781482eaf7ffe0e2e7816427a80c4a189317,0x4c009329e66e306fbff967be0465a0781b94abea4459ffbc960e2e792c850a03250c62d7,
0x1300024ccf85531649e0b5409cfbf0a1393ea88059df80511683ef2944cb79b4ee0e2e7fffc8541a02df688fd50b7c3db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified36 : check rules ![409500, 230949, 35775, 204750, 404748, 199998, 23850, 189000] tree36 = true := by decide +kernel

private lemma part36 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 35775, 204750, 404748, 199998, 23850, 189000] v) : False :=
  sound rules v hm tree36 _ hb verified36

set_option maxRecDepth 10000 in
private def tree37 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x18085e,0x51874,
0x195bd2,0x318d80,0x178d76,0x260025a37ade8b45f1c81689e4322d0fd5c81837bffcb42f29bd900e5725040d484a2006317,
0x130009691e4088259efff968fe4eb0535ebf39511eebed900e5ad681f151fe8400d355,0x178d76,0x4c00253dfbc5858d793285a57b9b02e3f93ea28bfbffe5a4f844764879498a0969a84052650400a359,0x1300082b9efff86cdec03921deedf9697e4cb9693e3e9d921e5bfe81e751f24400c355,
0xb46f5e214d9e4ab20c3dcf82adfbffcb49f1f85bd8e595e40ce81f6a3eb313,0x195bd2,0x178d76,0x5758c,
0x260021effaf44b4ef0158c8befff2d37c6fc176792a0b4cf1f09687eb97b201cb6ea079b40a947c2200531b,0x260025a97bffc352f1e516a3e35e2d43c6ce0a1784f4b4ff6171687ec25b201cbc2a0773418d4794200531b,0x1300025aa78cbc07bfecac058f78d7606a5e3d042b37bfff94f3e13665a9fb1b9d900e6056a07776831d51e82100293db,0x2600254978980b56f4d007bfefd528f7c3685aafbffc279f2f45bd8e7c46411e8100a201317,
0x51874,0x195bd2,0x188346,0x13000118cfdfffe595faf75cb58f63cf951be0cc20817c7a685abf8ce0cb49f1ecd5900e5eebd03c0947a9620051419,
0x2600085fbecee8aa1f7ae053ff831c26bfc71716b7efffcb5af00545acf800a2d27c759d900e62bf40e4d47500801539b,0x130012d77c1264d8f9318b3af3948f97ef822d63dffe5ae7918498bf0c6dbd8e79b6411a80f2a1e3319,0x195bd2,0x188346,
0x1300022f5fbfff8839ed0a854af847b1657e15d81a978d70840be30be4a47b8e55900e63b5a06e8682be51c4a1002a3db,0x5758c,0x2600220e7b47c9aff17d95a9eefa2c97c1165af78348b4cf17f906defffb201ccc2a06534081467a200531b,0x4c004b4ff7c816c3e2332d83d3225aff9d2479cf7ffd900e7c2501c543ba2007315,
0xb63f0664d8f9a02d8bdfb0839effcb3af4e2541782c262fc29dbd8e7db904a80ea873297,0x18085e,0x51874,0x31d7c0,
0x195bd2,0xa53c78d0b65f1e24266fdfffc6dff07002d93c78d0979f1f4ca078d6ffff51e343d3,0x14a7824f2da7c18416d1e9d9cb67f33ca5b37bfff2d93de559663e1ee2dec73a5cc81ef40941a000a893f399,0x1669eaa92ccbcdb249ff8524364f03f50185bffea18430f,
0x195bd2,0x31d7c0,0x178d76,0x2600096d7e3a74142f1d7848c78e2b266fdfff96d5e0e08a8cf1dfb40e9dbfffa8e9d395,
0x4c0025b6f8c4c2f07bffe5b5fb3505b2f8c5e5b67b3025b578e7053cf84df650b9896a070da0eb51ce0400a35b,0x980011127c713cb6ef1c5e2ccbdffe0008f07d729e7c712093ff19b6a07126ffff51c483d5,0x178d76,0x584f7ff880be24c2dafdf065b87a0b8b6ff486dbd8e7b6640f280f4a1e7313,
0x1300096e9e6ca14fbe0b016e7e07a96d7efd216e5efff931de15a96e3ea24dbd8e7dd3207ba0391438f359,0x51874,0x31d7c0,0x195bd2,
0x188346,0x980024c179de72ddfc9550529e3e04b76f1de0546f80082643dfff96ebe39f6ca170deca07b4dc84d47c08800639b,0x130008529e36294ffe0bf9573ef7916f3e00c96f1efff966de34d855decfed942e648681ad51b78400b359,0x1300096bbe0949675e7f70bebefa01377e1769671e56116ebefff96f5e34a5bd8e7b432083a03a543a3359,
0x2defc313cc9c0f52f8f26ffce490c364f01d2ca030756fffff50c1d34cf,0x195bd2,0x31d7c0,0x188346,
0x1300096d7efde952be0ae96ffe02116fde9e48eddefff96fbe18496f9e751d942e7e3280e450f18400d359,0x980025c27a6362dafdfff9707e9110b61f0ec05c179c8b2e07cf1a1701e0342ca173f9da0364d03c543990801b39b,0x18e2e2,0x9800d7fff10002800309,
0x188346,0x449f1b0a95f044b86f1ac9bff7f4008f1b0b85f1b281b6ffd46c253,0xa19f39be2e23c2d40b87f00762703d4910008f022ca03016ffff50c033d1,0x5b5fbfff24dbc1de1717efe74991f04ca59c79b6f2e2bd42d9713e084edec73f9dc81f1406a5a0ab286a4399,
0x18085e,0x130012e37c0ea4ca7973c40cf7e914abe9462e33c2185b37bffcb7af0e7e0e2e7bee428e80dea1bc319,0x4c008313efa24e4faa1971feffe54e7828132de6d25c7780960e2e7ffc854a02b50ae2d7
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified37 : check rules ![409500, 230949, 47700, 204750, 404748, 199998, 35775, 189000] tree37 = true := by decide +kernel

private lemma part37 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 47700, 204750, 404748, 199998, 35775, 189000] v) : False :=
  sound rules v hm tree37 _ hb verified37

set_option maxRecDepth 10000 in
private def tree38 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x19f48e,0x3a384,
0x195bd2,0x1979a6,0x3466c,0x130010cbfdffe503facd4a64f22206dbe0af0957c7e25c8fb218b90f1505900e59ad03dd47e22005319,
0x130010573dffe503fae4c2c8f2080dbfe0a70957c7a05c97b2e466df155d900e5c9d03bd47a02005319,0x13000085abed38b0c67effff9729e46788697e415e1727ebdc116afe2797d900e5ee0a81e0f51eb0c400a1457,0x328fbff275fc73172de09034bf1fe5c8fb3f2e57dc05bd8e5d1903681e28f0295,0x195bd2,
0x1979a6,0x1300021507b46f940fec1ce5cc782a7165be3dfe2b37bfff84abe3b3a5cbf8afcd900e60e7a075351df1100293d9,0x4c00083b7e3a645cdfbbf40ec1e2cd2506784531735ed7b45ccfbfffd900e63c3a06e56814851c3c1002a3d9,0x5cefa5a1739e6741507bf583b7e13e551f82913afe2060d47bffdbd8e751c821a04e51382d7,
0x3a384,0x195bd2,0x1a6f76,0x980020e6fb6f2284fd8b29209e41c4b9ef121a0aefbfff070bc7c4d900e62cb40e49474d08015397,
0x3466c,0x13001288bd9264ec78d182e0f6fa8709e39e2e83c4045cff81c4a94f7ffd900e64dd035146c82005319,0x13001288bd9104ec78c3838ff7031743e1f91d67dffe1cc78c48aa4f03ad900e66950319465a2005319,0x130024edf99493c3e22c0e6fbfe8731e1b65d1fa400d39effe5d17823dbd8e72ec821a05251492d9,
0x195bd2,0x318d80,0x1a6f76,0x260025d378948a14f1ac8741ee19284fda1c5d2f8de0ba4f7ff9079e06bb201cd11a067b41bd46b2200831b,
0x4c004a22f17393b1e2a72ea3dffe5d3fb03c38ef160854dee61b201d072b201cd58a050b42f1454e200831b,0x1a6f76,0x98004bacf7ffcbabf6e9c2f7f19b8baaf7560a35f18e4ba9f031ac90f4045648799c6a0605a0ee518e4400d35b,0x98004baff1b349d8f13d8baef7ffc2f7f1480320f73c8badf5d26c90f420f64879b09a04bda191513d8400e35b,
0x130024edf9ba9765e4da4f0f81a8741e3c85d8fb1f1747e9d85d87aa85bd8e7ffc825a02a681250a92db,0x19f48e,0x31d7c0,0x3a384,
0x195bd2,0x1979a6,0x130004bb4f7ffe5d9f8c080e6fc65f8dbfe0830979f18f140c09b9fba8c08393,0x260009305e3b04a26f1cde593f8e852adfc742976befffcaa0f062d40e85bfffa8e85395,
0x1300094c1ed108f79e2681719e40390afefff976debd99541e3d55bd8e5ecf2064a073d473e357,0x195bd2,0x1979a6,0x130008bc1efff83dfed35868fe3a41771e2b19361e420176fec5d5942e62ea81ba51c50400b357,
0x4c0025de7bc945ddfbffe5427b62e1a178d985dd785a85dcf88a7650b9962a0671a06a51a74400b359,0x130012e77d318513f87781eff7f79547e09d0d0bc2185defbffcbb6f34f5bd8e775640fe8122a245319,0x980004bbff01db8bbef0c4cca2ff3b5e8a2ef50bde80c1c6ffffd43072451,0x31d7c0,
0x3a384,0x195bd2,0x1a6f76,0x4c0025e17bffe5e0fbb0651af8d84143f8e8c5e0781c85c97b733650b991da06b9a01951b88400b359,
0x98002518f8cb027cbc005178becd34abbf70825e27bfff2ab3c6b39787e1efaca173346a0632d05c1465c8801639b,0x1300128cbccec5e3fbffcbc6f47f9559e17428efc40a5c97bffcba2f043dbd8e747640fa8134a267319,0x195bd2,0x1a6f76,
0x1300025e57808b9793efffe543fb79a0685e30b251af8bbd9791e0a8e50afb9e9d942e676da05f9684fa518921002c3db,0x4009c,0x26002518f8a18bcdf0db93e5e0522f17dad25e67bffc353f7241797e2b1b285cd27a0583436945b0200631b,0x98012f4bda28a31f3c22f17d9b8bd1f7cf2f43db6039af7ff2f3fd1c0bcef109a1f4686857cf2d9,
0x51979c32f57da5950fe2d0bc6f4e851df80e2f53c7597a7ebcadec73ffc8234051a04284f299,0x9800025ebf8010b09d7d3a8c93e9e7af20bd6f0e03d4060e1bffffa860e1491,0x19f48e,0x5dff80e2f6bc03948be6d0bd9f7165c8f882290bd4817b1ef8f07173ffc8554055a00a853299,
0x4c0093f9e6a05ee7bce039be3945ebf8159493ea245edfb3260e2e7ffb001c854a0248004680450912dd
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified38 : check rules ![409500, 230949, 35775, 220500, 404748, 199998, 23850, 204750] tree38 = true := by decide +kernel

private lemma part38 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 35775, 220500, 404748, 199998, 23850, 204750] v) : False :=
  sound rules v hm tree38 _ hb verified38

set_option maxRecDepth 10000 in
private def tree39 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x19f48e,0x51874,
0x195bd2,0x1979a6,0x503fb26c8cbd0f69d259741e2c5b42f7bc3759412af879e78bddf7ffff9693e36939b201cc9b23a069ee34147b146c9b820055b519,0x4bb14,
0x2600218878be8309f6c097c1efff2bd7c4265eff89f8b93f6589419e14cb201cce2a061340c5463a200531b,0x4c004be2f492865defff2f87dffe5c9f9e54a0cf0cb1693e084b201d038b201cf7ca035342814382200731b,0x130025cef9aa1739e4905e87bff93afe1825f2f80b97c9e4e45f1fbc45bd8e79fc823a034682550d02db,0x195bd2,
0x318d80,0x1979a6,0x130012fabc36a20e7be38be9f407940fe7b02fa3c0e25f3f81e0be6f7ffd900e7a3d01c543d42009319,0x4c004becf1df0879efff1a2fdb3a5f5fbb7880ef1815900e660d032946902008315,
0x1979a6,0x4c0025f878ad65d77a7c65f7f8d8c5f77bffe12af8b9a5f6fbe9364879a56a0599a0f951734400d359,0x1300097e7eee897d9e3c717e5ed9b17e3e31f17ddefffd921e65aa819b51a80400d355,0x260025cefa308bf6f02f9739e7c22fd7cc544ebf85547f1f50517e9efffb7b1cfdec824d019da09aa19c31b,
0x51874,0x195bd2,0x318d80,0x1a6f76,
0x98004bfaf3bccbf9f7ffca14f0c40a13f45d8bf8f7ffcbf7f05d2c807425764039e8ea0301a1cb50d2c401335b,0x2600251179b8c9d8f4f594f7efff2ff7d0985fe7a5e0bfbf7ff97efe911b201c6ffa140344cd5420200431b,0x1a6f76,0x980025fff97942ffbd284946be19f83f6f7ffe5d4f9acc1fcfd4359693e011ac90f3d80a0348d059143868801f39b,
0x9800975fe6622763d8e46017bc04c01f20795d5ee7a0fdbde026007a41cb49f78a51001a248afff319,0x130024edf9af13c3e18a405f8ee8819e2c05d1fa660f0bece45fc7b7bdbd8e7ffc825a036681c50da2db,0x195bd2,0x1a6f76,
0x9800026037b1e5b10f3dffff980be8362ca13f3c2161a97b2fe43013dc6951807eec6c6c807081cda1beaad299c55bf1908003749b,0x5758c,0x9801288bc720c0bf2f4302bcf6cc09f76e3023dffcc07f56a2fd3de58b4cf689a1e6688d57962d9,0x4c004c0ff1da181dee082d3fdffe606f8dc0c0cf747d900e6525034546b62005315,
0x260024edf9bfcc13f5ef9825e0023047c5205d1fa7b0bf4f7961821e191b7b1cfffc824d012da03aa12e31b,0x19f48e,0x51874,0x195bd2,
0x31d7c0,0x1979a6,0x9800214a78b0f1a0bdfff95e5e0a0cbb3f17e860a7b56c2edfd9129787e2a4eca173388a0610d0019463b8801639b,0x13000214a7823e944de049460bfbfff982de7a8a60afa3e59775e189e60a7bfffd942e79aba03c46873950fe0100343db,
0x18e2e2,0x9800d7fff10002800309,0x1979a6,0x9e7f00860cf85c3063d44145fe758364f01f4061bffa860291,
0xc1cf042306fc248a2ef4ff306bcf00364f00ba0306fff50c02d1,0x1979a6,0x2600261079e24c1ff7b8183de03a3077c7464f378558bb6f2a19829efffb7b1cf70c81e5018da056a18e31b,0x130026137a30984be166612796a1847e6e060a7bff9845e7f6610f8a4dbd8e7b7c81ea030682350c22db,
0x195bd2,0x31d7c0,0x1979a6,0x4c00130a7c7bb96d7efffcc28f79c0613fb5aa2183c6795942e65db40cfd46aa08016395,
0x4c00260b795bc6177b8f25b579fd6616fa7146167a28e615fbffe6157aa43650b8cb7a1339a40b54d30400535b,0x18e2e2,0x9800d7fff10002800309,0x1979a6,
0xc30f05104f3f85a61127c0338011e07fcc18f5e5e517f97cb30bfc110d963e00e1406fdbfffa86fc397,0x98004449f4ab4c33f3f50c2df5534008f4784c32f47a8a2ef54b4c1af37e8c31f4c8a85756fffd55d6359,0x61079f252dafdfff984be0d9cc36f04dc5db7a22630d7dfce9869e0b96dec73d45c81df406d9a314a86d7399,0x31d7c0,
0x51874,0x195bd2,0x1a6f76,0x980010a53dbb40aebf790130e3cccb8316f7ea321ebdede0c37f6ed028d7d56b0bc8f0154a20006871857fff3d9,
0x14a7b8528c7d49978be09cc3cf76c194fbff30efdc29875e638c39f7bf4401a27abff297,0x4c0024f97839051979e8c61f7bdd218b7bffe5e378f8651df82fc61ef91696f639d77c81f680d768db1435d35b,0x195bd2,0x1a6f76,
0x4c0026217a9d0620f9d685b57aa8c6207bb6261ffae265e47a296615fbfff650b8893a175da59755db0400435b,0x13000981fe398988bee029889ee919857efff9887e375d942e654a81a051ab4400b355,0x4c0049f2f0b69465eb70311bdfd65e37946ca3bf0119857efffb7b1ced7c81fd01b5a54ea1b4319,0x98000213afa751927d3cf5e40011e004f4bd6f0dfbb4060e1bffffa860e1491,
0x19f48e,0x4c009895efce624f94a9891ea36522f9b41485ea42623f80ae0e2e7ffc854a022680f508a2d9,0x9802626f88727f3cd69493e9d440cf5a840b7a633133c851897e46307173ffc8554041a02284129b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified39 : check rules ![409500, 230949, 47700, 220500, 404748, 199998, 35775, 204750] tree39 = true := by decide +kernel

private lemma part39 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 47700, 220500, 404748, 199998, 35775, 204750] v) : False :=
  sound rules v hm tree39 _ hb verified39

set_option maxRecDepth 10000 in
private def tree40 : Tree := (decode 40 [
0x2e954,0x18fe76,0x4c00989fe14c13a7bff989dee64481fbb16af4e732c8aba03350cd2d3,0x13002628f8881205ed846287b9904e9effe51ff8316af4e732c8aba03350cd2d5,
0x18fe76,0x1300262af8eb98a9ed08629fbff98a5e7ee101fa1b6af4e7f2c8bca02950a42d5,0x4c013163c131561e4a8c57f7fe62b7bce080fd6feaf4e7c391728092848295
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified40 : check rules ![409500, 261900, 47700, 220500, 400000, 230949, 0, 189000] tree40 = true := by decide +kernel

private lemma part40 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 47700, 220500, 400000, 230949, 0, 189000] v) : False :=
  sound rules v hm tree40 _ hb verified40

set_option maxRecDepth 10000 in
private def tree41 : Tree := (decode 40 [
0x174ac,0x1a4db2,0x1be0be,0x311e20,
0x195bd2,0xba34,0x4c001316fcb930a97efffcbaaf5f1c62d7b46a3167ca2bd87ce51094127549780801f395,0x98002494795683177d59f18b9e4d74554f0e842b97bfff249bdb06d87ce567d4118d490888021397,
0x13001318bccae49478220c61f13b18c1efff317fd4d41a07890cc5ef68cdbd8e76c641628136a26c319,0x195bd2,0xba34,0x1b65d6,
0x26002633798d0c65f7ff98c9ee991323db6a1dff9778c63f357d8bee645505654b082007317,0x1300098d3ee5718d1e63a93b9efff8b65edfd98cfe52807e7e55f58bee64ba828552940400f357,0x1b65d6,0x18d9ec9618d7e4fe91d7ed6512d5efff98d5e4a6d8bee56ea82145220c400d353,
0x130008bbbefff9467e46418dbecd61289ede891bfe4cc58bee5a928200520d0400d355,0x638fb4f418e1e1eda637f832f98cbe22381fdfbf8918ddefffe46ff83ba5bd8e7752c8273a04b0512bf3d7,0x195bd2,0x311e20,
0xba34,0x13000422cf30dc33378fbb31d7dfff98e9e5084559f69d8639fa85e31cbca10d87ce63f7413894a1088026399,0x1300096ddefff98efe45104cdee9204a5e4f018eded23d87ce5e128207521884012355,0xba34,
0x1c5ba6,0x130009199e50918f3e46698f1ec560dc9efff93bfee0158bee589e820b5217c400d355,0x260022e07b530c7cf2aa18f7edda31ebc8e45dafbffcc72f23958bee659d045548e42008317,0x1c5ba6,
0x260024c17bffcc81f68c9901e03c31ffc93263f7b9c8c7df1f3d8bee5e6d03d547e22007317,0x9800990defff3217c06633cf8680c84f231929fedc427a7c25a641fb458c82f11b58bee61d503a9478a200731b,0x1300013233dce78645f850a4c8af7fff9913e4d853223c411c64278acecc87f61ba5bd8e7fffe4150681292a2523419,0x13002647f87e191def16646f88e1909e296335fbc7990fe6ec13a7a8560e2e7ffc85fa04a51292d9,
0x1a4db2,0x311e20,0x1be0be,0x195bd2,
0x22f24,0x130004c94f21902bb7bfff3177d70d1927e1decc92f0312648fb7bf3243c9d7d87ce5c3541095489008023399,0x13000264b7bfff992be003a64a78fca98bbec0ba5dc7879411ffe469a4b37b86bd87ce605da079f6822d51fa21004a3db,0x1300247ff88a9931ed3064bfbff9923e1523d6fba05bd8e724c82aa03e50f82d5,
0x195bd2,0x22f24,0x1c5ba6,0x98008519efcc327bda8c64ef8614c9cf7ff9937e16f326bc7c864cf816c95ef262d87ce6a3504014852200a31b,
0x13002651f85c9945ed9c650f8e01749effe4727bf11941e14064ff918d87ce6cea07551eb10052d9,0x1c5ba6,0x13001327bd93a653f859cca6f7ff994be053259fc78a64d78aacca4f708d87ce64ed033d46c4200a319,0x1300126cbcb44655fa928caaf0e79953ef0b328bdff6654785c0969f139d87ce7ffd0205446a200c319,
0x519e76995def6195be8f9959eff92d3e165bd8e7c320ba039437253,0x1be0be,0x195bd2,0x22f24,
0x1b65d6,0x26002659792405c0f7ff9963ed5832c3db9c38f78174caff20158bee5c9503e948062007317,0x2f07bffcc92f02b84d7e46127f7dcac65a7b66ccb3f1e458bee605d03c147b82007315,0x1b65d6,
0x1300132e3dffe65bf874ccb6f03718c9ec4432d7dc40657f8e4ca08f20fd8bee6225039d47762007319,0x4c00265e7828e65dfbffe65d78ff665cfbaa24dcfbb7c659f8dfd62fb9a09a0701a07d51cf4400f359,0x2600265f7bbc4cbdf7ff9975e24a160bc3c4658784d0c6ef7f9dbd8e7f9e4152810aa214317,0x195bd2,
0x22f24,0x1c5ba6,0x500791bc94af7e61777efff3307c7c66607bbd8cbff0b958bee6c3503cd47d62008315,0x130009989e03d142dee719987edc61985efff9905e2a9142fe3ba58bee659a819751a64400f357,
0x1c5ba6,0x6647b83331fdff998de1549b5f1be63c7b343317c55d8bee66940c54658802295,0x13000943fee129999e21a1997efff9995ee2f1993e32e58bee68da8163517244010355,0x4c004ccef43e9295e7c932b3dffe666fbe10cc9f0ac5bd8e7c26414a80daa1b4315,
0x2600930dedd8c8ef33e6687a8032b7c67999fef8ccc9f08b838b9ffd801c85f4066001286529b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified41 : check rules ![404748, 230949, 23850, 236250, 400000, 199998, 0, 220500] tree41 = true := by decide +kernel

private lemma part41 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 23850, 236250, 400000, 199998, 0, 220500] v) : False :=
  sound rules v hm tree41 _ hb verified41

set_option maxRecDepth 10000 in
private def tree42 : Tree := (decode 40 [
0x1a4db2,0x1dccee,0x174ac,0x195bd2,
0x311e20,0xba34,0x9800264e79abe3353d5ba043de50e8cd3f7ffe6697a1073347c53ed87ce772b40801445a0802d397,0x130004cdaf1af45bff83c63367da4819b1e4830cd7f7c4866b7bfff3357c1ebd87ce692140ec547b288028399,
0xba34,0x1d51be,0x3383c44c66ff8d38cdef0ab99bbef133373d56051cfbffccdbf1edd8bee604503c147b62007317,0x13001339fc3a267379b90ce5f52a19c9ec53338fddcc67178f44ce1f13ed8bee7ffd01f1442e200a319,
0x1d51be,0x1300099d9e02b99d7efff99d5ed5f1351eed899d3e3fe99d1e2f7d8bee647281aa51b8c400f357,0x4c0099e1e8fc677fbff99c7ef8c677782b93e1e766676f89258bee7c6a03a50fc10052d7,0x19e9eff99e7ef799a9ea0937fe6e19e5e1299e3e12dbd8e7bf20aa04143f255,
0x195bd2,0x1d51be,0x22f24,0x311e20,
0x4c004cf8f48f99efef9932c3cc6667b78954cf5f7ffd87ce77ad01dd4416200b315,0x4c004cfcf7d919f7e8dd33ebdffe13779a28cf9f11858bee786d01cd43e02009315,0x130010cefce98680785a0cfff46499b3efac33fbde2e66af8740cfdf125d87ce7ffd01f944262007319,0x4c004d04f7ff9a07e244340bd010140f9ee4d01f7fb587ce79fd01e143f62006315,
0x9802683fb9232c3cfd9a05e86cd06f7fe682f86b33f7c3edbd8e7c1905280e2871297,0x26000026867b44d48d0bf141ef1a15e803703427d191006847bffffccd5f167c2da2ae7c28f501c0b5443eda2017ae517,0x4c01343fdc81a1dee80cf2f0de13a7bff3437c08e0e2e73390ae80d2866295
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified42 : check rules ![404748, 230949, 23850, 252000, 400000, 199998, 0, 236250] tree42 = true := by decide +kernel

private lemma part42 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 23850, 252000, 400000, 199998, 0, 236250] v) : False :=
  sound rules v hm tree42 _ hb verified42

set_option maxRecDepth 10000 in
private def tree43 : Tree := (decode 40 [
0x31b2a0,0x1a4db2,0x195bd2,0x1be0be,
0xba34,0x1b65d6,0x260002688f8ec7c537f03768439e46b82587c7da8688787bfcbb5f7fffd03b21bc7bea3b1f415,0x5d1c,
0x260022cefbffc99ff22b13d9ed6c32d3cd34689796009e2f284d900e55b5040948342005317,0x4c00491bf2609a27ec793173c88c2e4fbffc8ebf6d2d900e588503ed47fa2005315,0x318d80,0x1b65d6,
0x4c004d15f23b0c7befff3453dafe5d6fb300c7ff2625900e58a503fd482c2007315,0x2600233ff85d0a33f2190c8fefff345bdc086897ae309def247d900e5c6503d147d62007317,0x1b65d6,0x130009a2fecdd9a2be4590c63efff9923ed9493dde49dd921e59da81f251fdc400b355,
0x130009a37e16d9a35e3d29a33ebb21469e04411bbee1782e9efff9a31e46bd921e5d9281dd51e94400c359,0xba34,0x1c5ba6,0x5d1c,
0x130009a3be4c78e7befff98f3e42a99cdedf29a39ec5c5900e596281f251fb44009355,0x4c004d20f65c9a3fe406347bc9184a27b8a4655f7ffd900e5c3d03c147a82005315,0x260002494793cecd23f6f839a45effff174bdab64690f90b7cc72f216fd900e670a504181485be20058417,0x1c5ba6,
0x130002692f8fcc9923ee9a047af915e1a49ed50433efbfffd900e609aa075e51e1d100293d5,0x4c0008d11e10e6693fbfff8cf3e0354691fb4fc1a4de0fc84adf913711bbefc9264178df8d900e69f8a074e51deb1002d3db,0x1be0be,0xba34,
0x130004332f7ffe48df938634a7d30902afe2780d10f6b5e6947906131cbc0435bd8e55419030e820c29061399,0x130009a57eb5d14e1e15f82c7efff9a29edd79a51e3bd1a55e03b9a31e473dbd8e5aeb2068a07b547b3359,0xba34,0x1251e069a5deff99cde161a5be2f137de201a59eb61515ef75bd8e76f208a041440257,
0x4c009a61ec446977bf41a5fe12c2b77bff92b7e234648f912dbd8e7e8c824a03d50f52d7,0x6a7d2e8699f883c728f76a92b7e26734b3ced269978858d31f79ae0e2e7ffe42ce8116a22b317,0x1a4db2,0x1be0be,
0x31d7c0,0xba34,0x1b65d6,0x924f1d8d35f190964f014d34f7fc939f1b28196e6d464251,
0x4c0004928f1fc11a71e3a7434dfc2e5869b7bfffcc72f1acd503599bc322a359a413,0x195bd2,0x1b65d6,0x3f8f2461e678f71b93c7d92e1e3c0d22f7ff40f1bffa8f0291,
0x260009a35e3adc6f5f1e4069b7bfff28d3c08312e7e3adcc90f21d540eb9bfffa8eb7395,0x1a77ecf81a75efff92e1edef9a73e3d49921e445dbd8e5cc32062a0771476f353,0x9800134fbc28ccd3df4c4934f3cff5cc9ff0445a03086ffff50c213d1,0x31d7c0,
0xba34,0x195bd2,0x1c5ba6,0x98004992f1da0937f22fcd1ff1f206f0f1ec4d3ff7ffe81da6fffd4768353,
0x1d93c604d41f1c93503dffcc72f17ba05f6e84517b2cf,0x130009325e4409a89eb6d0ec3edda9a87e19904a5e2431a85efffdbd8e770b207ea03d943d7357,0x195bd2,0x1c5ba6,
0x130009901e0351945ec559961eeb81a8be3849473efff92bde4130d2be12b5942e62ae81bc51c6c400a359,0x130009a8feda11a8defff9943e3358503eee5193fe3c45942e65a2819b51a5c400b355,0x260026a5fbffcd4af6339961e42d3527dfcc6a4784a4c9ff10cdbd8e7f36410e80eaa1d6317,0x177de1833537d08e6a67a4f08dbf02450185bffea18430f,
0x1be0be,0x130026307be69aa3e1ea6a87b2d9a9fef5a6a7786f1a69e41264ff897e0e2e7ffc854a04251092d9,0x4c010b09effe6a27a901aa5eff25da7997177de1b646df81560e2e7b5c851a03750dc2d7
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified43 : check rules ![409500, 230949, 11925, 236250, 404748, 199998, 0, 220500] tree43 = true := by decide +kernel

private lemma part43 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 11925, 236250, 404748, 199998, 0, 220500] v) : False :=
  sound rules v hm tree43 _ hb verified43

set_option maxRecDepth 10000 in
private def tree44 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x1be0be,0x22f24,
0x195bd2,0x1b65d6,0x1a2fed8e84ddedf51aa7e42f928fe4528ba5efffd900e5eb281e251ec0400a353,0x130004900f73f868d78e5d3553c8391925e051cb9ef0c066897b1580577dfffd900e62b140e55475388015399,
0x26002695fbeb4cabf77b1aa9e23309bbc1b02f8f8754ad0f7ffdbd8e7d6e412280faa1f6317,0x195bd2,0x1b65d6,0x4c00026ac7870d24dd78f7826abf8df7465b780cea6ab7b8f2c6aafb1d465ccfbffff640398ea3a06eb9a051f51c570400a945b,
0x28c3c,0x260026adfb9f8d5af0039a35e33f0897c73e6acf8604af0f7ff9a25ecb9b201ccb9a066340e5468c200531b,0x4c004bacf7ff9649eebe346bc5ba6ae7b04ca29f18f9a25e251b201d044b201cd22a058b41dd45ba200631b,0xd2bf7f66b0fbca28a7c3d1abfe0e4d56f0046af7bf93577c39dbd8e7ff904a80ea874297,
0x22f24,0x195bd2,0x1c5ba6,0x2600026b1fbfffc954f1e221a8be2f9a3267c08644b37b9e98d62f6f16d900e651750347946ba220056417,
0x1d1c4,0x260021447ba98d65f07f9ac9efff348fd9c8650f8b54236f1c2d900e6725030546362005317,0x6647be7cd23f70d9ad1efff359fc2266b3784e8c82f14b8373e37cb201ce1ba06134051463e2006319,0x130026b5fbba1a5deffe6b5785692cde4c24837aea1ad3e1260dcf883dbd8e7ffc825a03b50ec2d9,
0x195bd2,0x1c5ba6,0x28c3c,0x4c004d6ef4f18587e2f73473c8966b6fbffcd45f1579ad9ef20b201d06ab201cd50a0533422d455e200631b,
0x4c004d70f7ff9adfe0b6293fdeae16d78a00d1cf6d29a8be24cb201d0a8b201cdb3a046b43154498200631b,0x9800251f7bfee35d3c2861ae7efffcd72f1090691fb86035c7c00a1905e2136c807342ba05bed1ffd45ea0801639b,0x1ae5e106bbfb79aede7c6b67a01959efe6baf86dbd8e7bc82a0350c1d5,0x1be0be,
0x31d7c0,0x22f24,0x195bd2,0x1b65d6,
0x1d93c6048fbf0073507c708d79f00435e3dffc71ef177a05f6e84517b2d3,0x4c00264f7b2241697ba3e68d78d8a47ff8f52649781206bdfbffe6bd785c1650b991aa06bda00851b94400b35b,0x130009afbedf11af9efff91ffe1ea1949e0798f5bee91dbd8e72cf207aa036d436e355,0x195bd2,
0x1b65d6,0x6c1f84f1b05effe6c0f88b9b01e39a6bffb2b156dee4e6bf786c5942e656a068681951a910032d9,0x2600021657bba58c9ef1b979a35e2d102f27dfffe51878bf74d85f570c1b09e071eb285ccddaa06193438d54644a2005741b,0x260026c5f80a0d8af3281461e0903627def66c47a424d87f52e9b0de7d3b7b1cfffc82250169a0b0a16931b,
0x980004384f00238d3df4c49cd3cf3fd74d8cf0e1ea80c216ffffd43085451,0x31d7c0,0x22f24,0x195bd2,
0x1c5ba6,0x9800219dfbbf0363bc0689789efffc967f1b32651787893637d8279a8be3042ca17331ea0646d085146708801639b,0x4c00026a2784e346c978951c6c8fbfffe5027bfffe6c87b83ea6c7f84afe4b4f89877650b9a276a06155a550651906c400b245b,0x4c00433bf24f9b27efff32bbde8e5247aa74969f0efdbd8e778e40fe80d8a1af315,
0x195bd2,0x1c5ba6,0x4c00026caf863646ca7bfffe6517bac4e5327879e86a2f879161cb7bfffe4fdf8af77650b9ac4fa05f51a8d365188a8400b645b,0x4c0026ccf80886cc79ddc6b9fbfc66cbf83866cb7a5dc6c87bffe6c7f8557650b9e02a03ada41f50f78400d35b,
0x4c009b39effe6cdfb789b2fe1bc1cb79509b2de9b46cd786adbd8e77cc820a03350cd2d7,0x1b3de0053677c38a6a6fa11cd4cf49e50185bffea18430f,0x4c0026d07bca6679f81826cffb6046cf7838a6687a6e248378da0698f9af5838b9fffc854280b86803542e035b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified44 : check rules ![409500, 230949, 23850, 236250, 404748, 199998, 11925, 220500] tree44 = true := by decide +kernel

private lemma part44 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 23850, 236250, 404748, 199998, 11925, 220500] v) : False :=
  sound rules v hm tree44 _ hb verified44

set_option maxRecDepth 10000 in
private def tree45 : Tree := (decode 40 [
0x1a4db2,0x1dccee,0x174ac,0x31b2a0,
0x195bd2,0x318d80,0xba34,0x1d51be,
0x698f7fe6d17863347bc5a9a6fe1f4da1f6804eb7b4e336fc755900e62340e54750802297,0x1300136a3c4b66d3fba80da6f0fe9b4be7433693d3d46d1fb374cd5f1a9d900e7ffd01d943fa200a319,0x130008519e66019dfef8d9b57e95f9b55e23e1b53efffd900e78f280e750f904012355,0xba34,
0x1d51be,0x2600249bf8af89f5f0c01b5bed2036b3de8a2f3fbffccdbf1c8d921e6355037947222006317,0x1300131c7d38a6d8fbffc25cf3b29b61e09036bfc4886d77b3d4cd5f19e5921e7ffd01cd43d82008319,0x4c00136cfdfff99dfef9a8cb0f34426817a50636cbc4565921e79574071543c80801f395,
0x130026dbf8681b6de5ac69bf9cb1b6beee26d9788a9b49ea266da7a97dbd8e7ffc825a03c50f22d9,0x31d7c0,0x195bd2,0xba34,
0x1d51be,0x130009b77ef531b75ed359b73e07d18d7e39699b7e3769b71efffd942e644a81b151bb4400b357,0x1300136fbc1066defa678cd8f1171a29e78836f3dffe6d77b430cd5f192d942e7ffd01c143b82007319,0x1300024a579aa919dfefa766e0fbfff9b81e216e6dffa4a2d942e79b9a037550ea5100343d5,
0x1300136dfc1066e1fa1d0dbdf4fd91e3e73b3703c42c6dafbffcdc2f3d2dbd8e7ffe411280eaa1d4319,0x1b8fe88d371bd1ea6e2f871cdc4f002d0185bffea18430f,0x195bd2,0x1d51be,
0x22f24,0x31b2a0,0x2600267e7bffcdcbf0751b95e8b83687de986e4f9bd0dc8f10a5900e7abd01c143b82007317,0x9800216e79fe0373bdfb71b75efffcdcdf48906e2f83e13357c00c1b99e129aca173cbba039ed180943bc8801039b,
0x1b67ee7374fd9e6e97adcdd1f681ba1e10373fdb867efbfe874ae7213,0x4c013763d639047ed84dd7f6886eb7ad7369fda61a07effcdd5f06466af8363753c15edc0d1c0ae00c7000e029f,0x130026ebfa121bb5effa6ecfbff9b93e7ee67ef870dbd8e7c4c81ea03350cb2d5,0x4c001377bd1c79bbbea874d0bf111e6ee7bfff2513d05219abe55ccddbf8ad16abb9f6c6c30750e726061040258018439d,
0x13004ddef47a687fbff343bdfe1bbfe00cdc5f0f269b7a2233f7c01e0e2e7ef90aa80d2869299
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified45 : check rules ![409500, 230949, 23850, 252000, 404748, 199998, 0, 236250] tree45 = true := by decide +kernel

private lemma part45 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 23850, 252000, 404748, 199998, 0, 236250] v) : False :=
  sound rules v hm tree45 _ hb verified45

set_option maxRecDepth 10000 in
private def tree46 : Tree := (decode 40 [
0x1a4db2,0x1cd6d6,0x45dfc,0x311e20,
0x195bd2,0x1be0be,0x3a384,0x1b65d6,
0x4c004d83f1cf8757edf03787dc4a6c078e7cde0f7ffd87ce63c50361470e200a315,0x260021607bd58c94f18a1bc9e1d1378fdffe51878facd7ff7099bc5e1b1b0f9ce13a06e340e1473a200b31b,0x1b65d6,0xc5df6aa2c9fdd60ca9f7ff0b4fc598de6f1543797c2a2c3e742b587ce6aba0506875515410052d9,
0xc94f0e06f3f8f12b9fdff85bde184d7ff5905c97bffb0f9d116c3e73a3a034d13d4398803299,0x3a384,0x1300026667821b1b2fe27a46f4fbfff8407ee3026f47bfffd87ce7395a0452512a9100583d5,0x260026f7f81dcc9ef3a71bdde12e37b7dfe66f67bf04debf05a9bd5e9f4b0f9cfffa0383404143e4200c31b,
0x4c0026f9788b66f8f821e6f87b480524fa72862ff9b2c6f77836a101fbfff6f639fa9c82f280d468081434f35b,0x195bd2,0x1be0be,0x3a384,
0x1b65d6,0x98004d98f732cdf3f65b8284f1b18b82f7ffcc64f0dd4caff1942c5f740fb62fb99afa0615a10e51940401035b,0x130004c69f2bd41cefbc1a37d3c58018e7e8ed8b03f7ffe659f8a43b17dd0ab2c5f735bca04ded0d9145218802239b,0x1b65d6,
0xb1df7704afef7ffcacdf136cc64f6ce8df5f0970caff129ec5f7433362fb9b58a0465a2045129c4011359,0x130004c69f34986fd7bd1237e7dfd79bf1ee0d8df7f79786fb7a08032cfdfde58bee809344001a2812bfff399,0x3a384,0x3466c,
0x98004dfef23a0dfdf11b8c78f4f44dfcf7ffcb91f7cc0dfbf105ac5f7440b62fb9be9a03d1a22551058401235b,0x4c004e02f0ef964fefb131e3dc4e700f8198e00f7ff9bffe1c0b17dd123b17dce3fa033b44cd4380200931b,0x98004304f3cd0e06f47fce05f7f40e04f0504e03f0a84c78f7646c5f745a362fb9fffa0115a2d55059c401535b,0x2600027057bcaa4d98f07179c13ef1dd3823c1f54702783760c6ef37f19c0fe9ca4b7b1cffffc82a0d01a71a0202a1a7041b,
0x1be0be,0x195bd2,0x311e20,0x51874,
0x1b65d6,0x4c00262ef98d21cd78020706fb3bc70678c42705fa2a66f3787721927bfff61f39deba0391a08950fac401735b,0x4c004c94f09503dfefff379fc35a707fbffcd7ff6ba1c1de10db0f9d191b0f9cef9a01fb46a9425c200d31b,0x4c00270a78a28709f8c7662ef81f07097b066708fbffe61e7b8e07087860361f399c4a05eda081518ec401435b,
0x51874,0x1b65d6,0x98004e18f78c0801f72b0e17f78c0c64f3348e16f4630e15f07cccaff786cb06f7a9a880068b1d5fff359,0x98004c69f6b38e1cf14c4e1bf42f8e1af7dc8292f4070e19f013ec5f7468b62fb9fffa0089a3455036c401535b,
0x4c0027107b7127097b16870ff8b4c587fbffe70f786ee632782ce70ef8b4d62fb99efa05d5a09c51840400f35b,0x13002105fbdf9c47e5d262ff9ad9c45e854710f8770649e046703fa645bd8e7ffc82aa028680850a22db,0x713f8240c9ef3839c4de1f02a13daa2712fbffce24f06e9bd5e994b455cfd7a027b404143362018319,0x13002715f9f31c55eef6714f87499b3ef387147a0219abe21067ef887da2ae7ffd862d03150f53031100c00312df,
0x98021d5f87e38bbc65991de6b4e2df684716783f3343d390407ee5707173ffc85f4061a01286229b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified46 : check rules ![404748, 230949, 47700, 252000, 400000, 199998, 23850, 220500] tree46 = true := by decide +kernel

private lemma part46 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 47700, 252000, 400000, 199998, 23850, 220500] v) : False :=
  sound rules v hm tree46 _ hb verified46

set_option maxRecDepth 10000 in
private def tree47 : Tree := (decode 40 [
0x1cd6d6,0x1a4db2,0x45dfc,0x31b2a0,
0x1be0be,0x3a384,0x195bd2,0x318d80,
0x1b65d6,0x4c004b28f18a9c63ee88355fc5c87187bffcd55f12e1c5fec36b201d052b201cd1ba058b424d45c8200831b,0xe34f790719f8380b23c4e9a25eda8e32f7fe659f894b201d0bac80736ba046d0e144a0802299,0x1b65d6,
0x98004e36f5de4b27f7500be1f7ffcd57f15c0e35f1754b35f171ac90f418964879a8fa0539a13f515c0400e35b,0x9800268d788b80a3bdeba9c6fefffc27cf113e6e2f84663467d0829b0be658ac90f342ba05b4d1da545ea0801b39b,0x26002695f9c1ce3bf0eb1c75ed5138e7dbd271c78b4c27cf04f9c0fe9c0b7b1cfffc824d0165a020a16431b,0x195bd2,
0x318d80,0x1b65d6,0x980043a3f7ffce3df2a18b19f096cd57f0cd8d55f50f8e3cf7ffec807436364039db9a0305a21450d40401335b,0x130013903dc9871ff9dd030ff7ad9633efee344bcef871f7bd6ccb3f7f8d900e81151001a2c8afff319,
0x1b65d6,0x4c0027217bffe182fab3a6abfad1071af9ad44537a5c0720fa43c1927bfb164878b0da169da22d55ad0400635b,0x13000860beff003dfef719a35eff39c89ee749c87e69c9807ef719a33e8665921e81b2880068c455fff359,0x26002695f9b60e48f3c90747e5e7391fd41e723784cce07f4bf1c8be6fcb7b1cfffc824d012da020a12e31b,
0x195bd2,0x1c5ba6,0x3a384,0x3466c,
0x130021a77b770713effe57f7bb91c95e13468e7b151a8beee4724fb275900e81ba1dc687857722d9,0x726fb4963bee47267bc1c97efe6c6fa19a39e566a2fbc5900e83a1e68a5781d7,0x4c004babf7ff9c0befff3943c23e68e7bba4e4ff03d9c9de127b201d107b201ce82a02cb474d42fa200731b,0x4c004d23f7fa1cabee9f3953c31a729f8080e52f7ff9ca3e160b201d11cb201ce9fa02b3448942ea200731b,
0x4c009cafe2701a77a8b9caded8c728783f1ca5e55c6567bffdbd8e7c2c824a02e50b82d7,0x1be0be,0x31d7c0,0x3a384,
0x195bd2,0x1b65d6,0x2600000214c7bfdf3d8e59f1357f4182feff7cf63607c2f3492169f85dc96cd7ff7fffff9cb1e8e1ee9b285cdf3b63a06b06c368b850d46dfdae2005edd61b,0x980004c9ef75278e5cf69a70d1af72ea8e5bf71f00d50f564482d3f798cce5af70ab8d84f0f1ce880006dbed15ffff459,
0x2600272f7bffcd8bf05485a7e07f0ed7d7d66c479bc8e5df27b9b0dea03b7b1cfdbc821d0199a27ca19731b,0x195bd2,0x1b65d6,0x9800272cf89283607dbfd8735ee6f8c2ef6dea43ffb4f335ffde4c9521edb64e58f710344001bd8fabfff399,
0x98004c9ef4d2cd1af76f8e62f74e4e61f7bd0e60f79c4e5ff32d0d84f0270e0ef7ce6880068e895fff359,0x260026c5f8314e64f5a19cc7e5073987d7546c479998a90f2a39b0dea6eb7b1cfffc82250179a2e2a17731b,0x980004d3df4c49cd3cf3fd74d8cf0e1e8e65f0021a80c216ffffd43085451,0x195bd2,
0x1c5ba6,0x3a384,0x3466c,0xe69f7b0acaf750e68f07ce67f688ca2f694d9df030d45f78ce66f7fe87b68b95ec257,
0xe13f750e6ff78ce6ef748e6df03ce6cf064ca2f76ce6bf7fce6af71a87d68f15f4257,0x98009ce9efe739cfdd1473978584e24f7db9ce3eeff328bdd3c7387bd0cd9df06151001a50cafff319,0x98012c8bdf04e78f00139b7c140e54f7ff39dfdb3ce76f7803643dc78e75f7c2a1f1690a57c22d9,0x1300273dfa551595e5aa71278399cf5effe1dafa8b9a93e71073cf8185bd8e7f2c81fa02c680350b22db,
0x1be0be,0x31b2a0,0x195bd2,0x51874,
0x1b65d6,0x4bb14,0x98010c87dd68366f7ff39fbdce0d57f6bc3947de9cd55f0e839f7dafce7cf15da20068b957ff2d9,0x98013a0bdcc0d57f7eb3a07db94e80f0162a4fdffcd55f0dd39ffdf80b49f73aa20068d257ff2d9,
0x98004d1af017ce1af7d4c40cf7ffcdc5f0b14d12f7d4ce83f02a6c807428d64039cffa02cda59650c00400d35b,0x980027447b1573a1fc3fa0887efffce86f1682742f8c083557c0e59d09edf66c80733f7a05d8d04b946040801639b,0x26002695f9b64e8bf24e9d15e9710d9bc8202067ade4e89f10f1c0fe980b7b1cfffc824d012da020a12d31b,0x195bd2,
0x51874,0x1b65d6,0x4bb14,0x98009b03eea50ca7dffe601fba94e80f0bb9d1deebf3a37def07467b058d7ff1b151001a372afff319,
0x98009b03eb743a4fc7e07497b1b8e91f70f1d21efff3a3fdf9c6bff8d80364f73350fcda3beafce319,0x9800274c7821b327bdef99d2fe16b4e96f049474af825f0cbbdfff9d29efffeca173732a044ad356144668800e39b,0x4c0013a6fc6f09d11ee558b6bf7ffe74d7b96b3a67c693d942e664b40ca5466d0800d395,0x980027507bfff3a7fc40f1d3dec7cce9df15d46c37b78f3a73c11d9b19e1cc6dec739c7c81c340725a5a72872339b,
0x130013a93d056751f8364ea2f7ff9c49e0843a87c1b268e7bffca80f415daaee73b6c33b40ced31250f09819c40220067321,0x4c002753f8ca07537b4ce752f83b0718f8ffe71d7b04e6687a6ea698f9afb838b9fffc854280ba6803542e835b,0x37ffd403100340010024b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified47 : check rules ![409500, 230949, 47700, 252000, 404748, 199998, 23850, 220500] tree47 = true := by decide +kernel

private lemma part47 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 47700, 252000, 404748, 199998, 23850, 220500] v) : False :=
  sound rules v hm tree47 _ hb verified47

set_option maxRecDepth 10000 in
private def tree48 : Tree := (decode 40 [
0x1300275578119d53ee7a13a7bff9d51ee4c6c6786ceaf4e732c8aba03350cd2d5
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified48 : check rules ![409500, 261900, 47700, 252000, 400000, 230949, 0, 220500] tree48 = true := by decide +kernel

private lemma part48 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 47700, 252000, 400000, 230949, 0, 220500] v) : False :=
  sound rules v hm tree48 _ hb verified48

set_option maxRecDepth 10000 in
private def tree49 : Tree := (decode 40 [
0x7474c,0x1a4db2,0x311e20,0x18085e,
0x195bd2,0x68cd4,0x1d5defef1d5be21e1d59e92b149be23b07cbefff9497e67a9d57e09dd87ce7e5681125129c4018357,0x1d77c5a8088fefffceb0f37ce6d378944292fcea09d5fef886c3e73ba5a0448d116944a20802e397,
0x13002759fbf89d65e0ee46d785714f9e6821f2fbff8767ea76758f821dbd8e7e4c82fa04151022d9,0x195bd2,0x68cd4,0x188346,
0x130012313ce5220578818eb6f3f415afe1f63ad7c11c5f77bee4eb4f7ffd87ce7c4501f9444c200c319,0xebaf02850378863ae7dff95c7e090beef7b675c79ee3adfd03587ce79f407d4430803297,0x130002223fbfff9d7debfc075efb8009d79e3fa275df92d3d87ce5897a07b1688b451fd1100443d7,0x13002760f9701d81ea4e52afa9294a9e6d05f77bff9d7fe0104637864dbd8e7e6c82fa03a683e50e72db,
0x18085e,0x195bd2,0x68cd4,0x178d76,
0x26002761f8248a85f3628893efef2a47c44c7617a494a8ff7ff94afe21ab17dcfeba04034011444c200931b,0x4c004449f7e31d8be84d3b13c42e39cf8a38a59f39b906defffb17dcfc2a03e34011442e2009319,0x178d76,0x4c00276478a58763f9c3a2b47ba58228fbffe7637a36762fb9c6aa03e5a395510a44011357,
0x98009d95edb01d6bc7463e0facf4ec9f23a08a3efffb17dcab9a0713472d47462006317,0x4c0048eff3790893efff35afdff6503785f8a8bf5781d97e066b7b1cffbc82a501e9a09ca1e7319,0x195bd2,0x68cd4,
0x188346,0x26002767f87e88fcf3379d9de14d1127df7a75af8018ecdf7ff9d99e9a9b17dcfb9a039b412143e2200931b,0x4c002224fbff054b7a7e87687896247b79b0c3fbf83645b0f81fa3e7fbfff62fb9e4da04a5a008513b8401235b,0x188346,
0x98009da7eb622bf7c748228fbffced2f6bd1da3e462b17dcaa7a071b472d47482006317,0x98009dabed43208fc74a44c7913ced4f5c288a3efffb17dca91a071b472d474a2006317,0x2600254cfa3e8449f7ff91efe1a23b5bd01875ff81fca6ff3f11899e867b7b1cffbc82a501d9a0f8a1d831b,0x4c0094ede12a539fac01db3e018538f9a89db1effe76bfbf5e0e2e7ffc85fa034682950d22d9,
0x1a4db2,0x311e20,0x18085e,0x195bd2,
0x8017c,0x260008f49e4c7cedcf658a0177bfff3b6fc7c81db5ea6f2c3e726d0a078cd293947c80801e397,0x4c0023d5f92da76f78f40217fbffe76efad124067a59561f390e9a076da79551e80400d357,0x1300272478c01dc1e20a0177bff8315eb2a53e79100767e6d276ff8e25bd8e6b5c828a03e696450f72db,
0x195bd2,0x8017c,0x4c002771faac60177bffe7717927c6fc78f8c770fb12961f3931ea078da52751f18400f357,0x4c002217fbffe773f8fa07737923c772fab967727a6cf61f390c8a0771a79551e88400d357,
0x26002774fa30c02ef7ff8d4fe0e73ba3c96452afa1b0a54f2af118de1fbb7b1cc8ec8255022da62aa22d31b,0x18085e,0x195bd2,0x8017c,
0x178d76,0x98009dd9e9e23bafc72a2337bffceeaf61c1127e47bb17dc951a07034cdd472a2006317,0x980088cdefff3afbd40a3f87919ceeef1c99ddbec05b17dc942a06fb4cdd47262005317,0x4c00221afbffe409f9212771fa3c633afaabc724f8e9b62fb8ffda0729a8bc51d344009357,
0x26002477f9bf0ef1f08188cdefff2263c41e7787ade0a8bf2e59ddfe238b7b1ccc8c821d01e9a6c8a1ea31b,0x195bd2,0x8017c,0x13000277afae9a1de9ea3582337bfff9de7e3ba0779791a858bee489ba073f699ba51daa1002b3d7,
0x4c00221afbffe77cfa52677c78f2877bfa94877b7918162fb8ff5a0729a8bc51d384009357,0x4c00254cf9ea22337bffe45a7ad4477df86063c17852a537f940677d78a776f639711c81e6813b69b2944ec35b,0x4c0094ede09277ef8ca005deffe539fa6b94e3e5d677e7abb60e2e709c853a02e696b50b92d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified49 : check rules ![404748, 230949, 71550, 204750, 400000, 199998, 47700, 189000] tree49 = true := by decide +kernel

private lemma part49 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 71550, 204750, 400000, 199998, 47700, 189000] v) : False :=
  sound rules v hm tree49 _ hb verified49

set_option maxRecDepth 10000 in
private def tree50 : Tree := (decode 40 [
0x1a4db2,0x7474c,0x311e20,0x19f48e,
0x195bd2,0x68cd4,0x1979a6,0xbf0f06c7807a6a2433cd217ddeff8be7f05077ffbff3bfbc48587ce77b40994510803297,
0x2f4bc6f97d9e430f01f6b86147bab2fbbdffd87ce62940e54760802293,0x260009e09ed8bc447f7ffe77a7b1303c0fc7fb9e05e48dac3e72bbaa07b2d116947f588021397,0x4c00929be01c4e4fa9d9e0deca2782f8cd9227e6e276c7bc55bd8e7ffc82fa02b681850ad2d9,0x195bd2,
0x68cd4,0x13000278478ee79811e440a783fbfff9855ee3ee3f07b6e1d87ce6124a076d51edb1004a3d5,0x9800888fefff3c33d97a785f9154f0af6951e13e414b0f9cafea0793445947d62008317,0x558fa869e1fe25a78778c315fbe016783fbc3123be6c6786fab65bd8e7ffc82fa02a680e50a72d9,
0x19f48e,0x195bd2,0x68cd4,0x1979a6,
0x98008893efff30cfda82788f914cf10f785185fe3b9b17dcc50a073b401147722007317,0x3fcfb5c224fbfe789f8847897bb2616f90e618f86b62fb988a075a0151dc401257,0x1979a6,0x98009e2de3b03c57da1078a790f4451f7ff9019ebbeb17dca91a0713472d47462006317,
0x98009e33ebf63c63c85478bf8f04451f7ff97dbecd1b17dca93a0713472d47422006317,0x4c004449f77a1e37ecba3c6bc68a4b1f9becac0f52e92c5e01db7b1cfffc82a50159a068a159319,0x195bd2,0x68cd4,
0x1a6f76,0x98009e3dee8b1127dffe773f8f3cf1df6d91e39e42eb17dcc42a073b401147722007317,0x607f9067907b7c575fb92224fbfe78ff8f962fb988a075a0151dc401255,0x4c002791f90567867b0c079178f8c790fb226228fbfff62fb9509a0731a39551d80400c357,
0x1300279378a08893ef0e40778121265e6f0792f8c01e49eac45217a875bd8e7ffc82aa02b681050ac2db,0x311e20,0x195bd2,0x8017c,
0x19f48e,0x4c0027957af88794fac480177bffe79479014793f91e561f39310a0791a52751f24400f357,0x1e5deb70f2df1fe7967aeb00bbdff9e57e422c3e726da074d2954770802295,0x4c002798fa84a76afaa0e217fbffe7987904c797f914d61f390c3a0775a79551e9c400d357,
0x2600279a7842cf33f0e41393e97900bbdffe6fc780fc913f31e1e65ebe9b7b1ce7dc82b50179a578a17831b,0x195bd2,0x8017c,0x19f48e,
0x260009e71ea998466f7ffe79bf8f863cdbc88a1e6beb41ec5f7244ba0740d3375476b88016397,0x1300279dfabc9e75e3ce2337bff9e73e3ec7857ac6d8bee4a3a06d699b51c110032d7,0x4c00221afbffe79ffa68679f78fa879ef908279e7a80562fb9001a071da8bc51d08400a357,0x4c002603781127a1787662337bffe7a0f8bfe4b1f98147a07a4da5607a3bf6f639b96c824680b769af142db35b,
0x130027a2fab197ddef084a0f9ab9281ea24786f8ad9e89e0087a1f8aee0e2e7ffc85fa028681050a22db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified50 : check rules ![404748, 230949, 71550, 220500, 400000, 199998, 47700, 204750] tree50 = true := by decide +kernel

private lemma part50 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 71550, 220500, 400000, 199998, 47700, 204750] v) : False :=
  sound rules v hm tree50 _ hb verified50

set_option maxRecDepth 10000 in
private def tree51 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x18085e,0x68cd4,
0x195bd2,0x178d76,0x98002761f821f3d23d12e16a1e1f94036f7ffe7a3f88113d1bde659687e6942c8073cbba03d4d0d1144088801a39b,0x1300023aef89d69e97ef82601b7bfff9e95e93287a4f9eb35900e7978a03d4686875101d100343d7,
0x4c009e9de89a7a6f81e9359e1b001b7bff9e99e8682c07bcbdbd8e797c823a03b686850eb2d9,0x195bd2,0x178d76,0x260009d59ed2a884af54587a7f91501287dfff8ee5e378ac80728d3a06ced27f146f108011397,
0x4c0027a97b3ca3c178dee250fbffe7a8faabc7a87911764039442a06d5a4fe51bdc4009357,0x4c009eade2247aaf8751ea9e66013cf9ac8943effe7a9fb7adbd8e6c0c81fa03a693f50e82d9,0x68cd4,0x195bd2,
0x188346,0x1eb1e4433d5fdd6240ef8e30036f7ff9d5fec45b201cbc8a06f3434547182005315,0x260009dc1e432cf5bf638c01b7bfff3d6bc71a9eb3ee732c8072ed7a06f2d0d11471a88014397,0x4d8f9c12cebd2d9eb9e454036f7fe75ff80b2c57d601317e166dec73cbc8234069a282868299,
0x195bd2,0x188346,0x4c00275b7b2fa72e78de47aef90c6250fbffe76d7ab5364039425a06d1a4fe51bc84009357,0x4c0027af790823fcfabfc41378e00250fbffe79e7b2256403940ea06d1a4fe51bcc4009357,
0x260024d8f9c34b3af3681ec3e0af3d83d10c250fbffcf5ff2c79317e178b7b1cd80c81f501a1a5c4a1a131b,0x18085e,0x68cd4,0x195bd2,
0x31d7c0,0x178d76,0x4c0022537bffe2f17b9c27b17a100772f9fda446f8965650b9cc4a0399a33b50f1c400c357,0x54bfbaf27b1f9c302537bffe3567893e491fa37d650b9cc4a0399a33b50f20400c355,
0x18e2e2,0x9800d7fff10002800309,0x178d76,0x130009d91e3211ec9e3f2954fe3730953e3671d87e0e91665ef805963e003281b66fffd46da357,
0x4c0027b27bffe4ff7b182764f8d267697abee7b2fae71658f9698a0541bcc95157c4008357,0x4c0008eebee8ee7a6f81db094defffe4c7786b39ecfe865e7b379e7fdbd8e7312c81c1a03a168ced50e833d9,0x195bd2,0x178d76,
0x4c00027b57a7fde7b4fb1ae07b478d3e83637bfffe4117908e3650b933c7a068b9a666651a7d04004f457,0x1300024347a8921d8bec3627b5f904b0d8defffe43078d3f5942e4c6fa068c6999951a7e100143d7,0x1300027b7f9e9e96cfe50e47b7797659edbe171c7b679d058d8defffe75df86b8dbd8e6666c818fa035269b8550d473db,0x68cd4,
0x195bd2,0x31d7c0,0x188346,0x4c0027b8f901c2537bffe57dfae8c7b87b788413f8d63650b9646a068da33b51ac44009357,
0x4c0022537bffe44c78fe47b9faf327b97b69a43d78d69650b9622a0691a33b51ad04009357,0x18e2e2,0x9800d7fff10002800309,0x188346,
0x260009ec9efffc7c1f5a8657ef8d113dd3daed1da3e3efacb1f2b2ea066cd204146888800f397,0x4c0027b27bffe44c78f747baf8d185affb4f277ffaddf658f956ba0671a40851a304007357,0x1300022537bfff9eefe81fa4c8f85a51d7fe058a59c79c3c9715e84227bb79a5bdbd8e7312c81c1a03386903e50ce03db,0x195bd2,
0x188346,0x260009d7dea474c2cf1a707bcf8ffc1b1bdfff9ef1ec04aca1725fda0688d3335469c0800a397,0x3ff7a9e1ef7ebd07bd78d81dc5e3f03637bffd942e4bea069699951a810012d5,0x2600027b0f83584ef0f47a09323e177f2ce3ce1b23637bfffcf7cf246e1715e5cfcb7b1cccccc818fd019bda720ea19bb41b,
0x18085e,0x4c009effe11a7bf78209329e6727befbcb94abea4a01b7bffe0e2e797c850a032686e50c72d9,0x4c009cbded184e4fa8d9f01e26c01b7bff932de6a05c77833e0e2e7c2c852a02a688650a92d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified51 : check rules ![409500, 230949, 59625, 204750, 404748, 199998, 47700, 189000] tree51 = true := by decide +kernel

private lemma part51 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 59625, 204750, 404748, 199998, 47700, 189000] v) : False :=
  sound rules v hm tree51 _ hb verified51

set_option maxRecDepth 10000 in
private def tree52 : Tree := (decode 40 [
0x1a4db2,0x31b2a0,0x18085e,0x8017c,
0x195bd2,0x178d76,0x98009f05eb8d00fbdffe345fa598f81f2239eb5e369b201c8cea06b34f6d46d22004317,0x1f7bff9da9e9827c278db1f07eb5c401790e5900e45da06c69ed51b610022d5,
0x4c004ef1f1019f0decee00fbdffe7c2f8888279f351066be481b7b1cc24c81c501cda7b6a1cc319,0x195bd2,0x4c0027c47a2127c3f9140416f8e0425c7bffe39b7a85764038f21a06d9a9eb51bcc4006357,0x7c4f8f08fdde8c63cff8ca0971effe1987a8f5bd8e3fdc812a0656a7b51942d5,
0x8017c,0x195bd2,0x188346,0x98009f17e4253e2bc6f401f7bffcebdf5961019e9b2b201c8baa06bb4f6d46d62004317,
0x9800807defff3e37d3c8410f8e28f8cf2089ee1eafcb201c8bba06b34f6d46d22004317,0x1e31e3a300fbdffe7c77acb088ef50090c1e32cb7b1c909c814d032da7b6a32c315,0x195bd2,0x4c002767f90ac7c87a36c7c7f8e9a770fa6fc25c7bfff64038f20a06d9a9eb51bd04006357,
0x7c8fa799067e906416f8cb1063e3a025c7bffdbd8e3f2c812a0656a7b51932d5,0x18085e,0x8017c,0x195bd2,
0x178d76,0x4c0023537a3a63a57ab9e37ffbffe441f8d047c97905f650b9098a0671a8f551a084004357,0x4c0027ca7aae23fcfa442409f901a37ffbffe7c9f8d25650b9088a0671a8f551a044004357,0x260009f2de3cd8f95f636a594fa24e3b8bc4338dffefffedec72e14c816940711a8f5a8711397,
0x195bd2,0x260009d91e41f4f97f40d83ac7a6072287c6c589b1efffeca171c99a0692d589546a108007397,0x774fa1281f57a6707cc78c5626c7bffe77378ebd6f638edfc80ea818b6ac49462b355,0x8017c,
0x195bd2,0x188346,0x4c0027cd78fd8771fa4f87ccf8d6a7697aa2837ffbfff650b9086a0675a8f551a0c4004357,0x4c0027cefa5b47ce78f907cdfa9707c7f8daa37ffbfff650b9089a0671a8f551a044004357,
0x1f41e320f9ff4b837ffbff3e7bd4f9e4fe396dec721bc81140c9a8f28c8295,0x195bd2,0x260009eb1e3facfa2f437a77afa4ba1363dfff9f43e385eca171c9ca0690d5895469f88007397,0x98009f4be38e3e93d11e26c7bffc40bf4a41f47e326b7b1c761c80ed0315ab12a315317,
0x18085e,0x4c00807deffe7d3fa0d1329e55259ef82d14abe87c7d37914e0e2e643c842a0296a1150a42d9,0x4c00807deffe4e4fa25132de5907d4fa799f51e3205c77804e0e2e684c844a0236a00508e2d9
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified52 : check rules ![409500, 230949, 71550, 204750, 404748, 199998, 59625, 189000] tree52 = true := by decide +kernel

private lemma part52 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 71550, 204750, 404748, 199998, 59625, 189000] v) : False :=
  sound rules v hm tree52 _ hb verified52

set_option maxRecDepth 10000 in
private def tree53 : Tree := (decode 40 [
0x7474c,0x1a4db2,0x31b2a0,0x19f48e,
0x68cd4,0x195bd2,0x1979a6,0x260009f59ee364b0bf64dc7d5f8e3b00dbdfff9f55e4232c8072e8ca06f6d0d11471d88014397,
0x260009f5de39cc7fef66ae7817904500dbdfff9f5bedfa2c8072e84a06f4d0d11471c08014397,0x130025cef9789739e8e24397b2193afe1987d7f84b9ddfe39401b7bffdbd8e797c823a036688d50d92db,0x195bd2,0x1979a6,
0x4c0027d978e407d8f90367d87b14e250fbffe78efacd764039411a06d1a4fe51bc04009357,0x4c0026187b0703f6fadae79bf8e8c7d9f8ff6250fbfff6403940ea06d1a4fe51bd04009357,0x260025cefa00cfb5f1a71739e57f3ed3d46a4ebf87d087af0858943efffb7b1cc79c81cd0219a5b6a21731b,0x195bd2,
0x68cd4,0x1a6f76,0x115de3aa3edfc7f85857b6f8036f7ff9f6ded14b201cba4a06f3434547162005315,0x4c0027dcfb5325887b63074cf8ed801b7bffe7dc78f8f64039754a06e1a1a251c28400a357,
0x4c00278f7af967de7ae8a7ddf8f687dd78ed0250fbfff6403940fa06d1a4fe51bc84009357,0x4c0024edf9c267dffb3247df78a9e7def837e5d1fa81843ff814401b7bf6d6f639fffc824a80b06876142c235b,0x19f48e,0x68cd4,
0x195bd2,0x31d7c0,0x1979a6,0x4c0027e178f7c2537bffe7e0f8d4c7e07b51a5dbf80963f3fb015650b961ea0681a34b51a984009359,
0x4c0022537bffe7e2fb0e07e27b4ca7e1f8dc677d78f59650b9611a068da33b51acc4009357,0x1979a6,0x4c0027b27bffe78b78d3c7e37b41a76a7aeb678a78f37658f9570a0669a40851a1c4007357,0x4c0027b27bffe5f9fb33678c78eec6077afa278bf8d75658f9575a0665a40851a084007357,
0x1979a6,0x4c009841e7024f3f833094deffe4f37829976de84c7affb985bd8e6dec81ba03269a250c92d9,0x4c0044a6f7ff984be05c3093d3147e3fb984c22f2c09869e12db7b1cd6ec81a5019da7baa19d319,0x195bd2,
0x1979a6,0x7e4fae71de9eaac606f8dc0d8deffe7e478f7d942e4bea069699951a810012d5,0x7e5fab79e59eb6a7e578e08d8deffe793f8f3d942e4bea069699951a810012d5,0x1300027e7fab6d912be000c7e778c9a1f9beb92a785f8dee0d8defffe7e6780165bd8e4d31c812da064d6999f519343db,
0x31d7c0,0x195bd2,0x68cd4,0x1a6f76,
0x4c0027e978f1a4467b1be2537bffe7e8fb3e87e878e0b650b9610a0691a33b51ad04009357,0x98009f73eca6129bdffe7e9f8e08f0bf1d19819ecd3b285cb18a0673467946942005317,0x98009fadeb103cfbc70e7eafad08fd4f1d30d8defffb285c986a066b4ccd468c2004317,0x4c0024f9786107ecf81fc5197b0d62537bffe7ec7b78c5e3789767ebf81596f6399a2c81b680e96a80143a335b,
0x1300004fdaf0028c7b278003900e7c00aa84ebe9e1cc9f4f3d1d6728f801192f5bc3810db11e00065406165bffffa86166499,0x26002745f85bce8af5bd9fb9e1033f6fc66c522f9988036f7e29485e99bc1c5cfffc85450125a1d2a12331b,0x1a4db2,0x31b2a0,
0x19f48e,0x8017c,0x195bd2,0x1979a6,
0x9800913dea1500fbdffe7effab28fdef2001fbbe39cb201c8bba06bb4f6d46d22004317,0x98009f8dea9a00fbdffe79f78ebc831f1f81fc1ea44b201c8baa06bb4f6d46d62004317,0x130027c578ce14e9eacc01f7bff9f77e3824147a945bd8e47cc815a06569ed51952d7,0x195bd2,
0x4c0027f278fd47f1f8eee7f17a5ea25c7bffe7f0fa4bb64038f3ea06bda9eb51b584006357,0x98009fd1e33b3f9fd34425c7bffcfe6f4ae1fcbe36cb7b1c7f5c81250315a9eaa315317,0x195bd2,0x98009fd9e3df00fbdffe7f5fa9b0feaf5361fd3e3c7b201c8b4a06c34f6d46e02004317,
0x98024edf96b3fbfc131fddea1c03ef7fe45278182e8fd029fdbe28edec7339c81f404da7e284e29b,0x19f48e,0x8017c,0x195bd2,
0x1979a6,0x4c002458f8df87f8f8f507f87a8b237ffbffe452fa66d650b9086a0675a8f551a104004357,0x4c0027fa7a8027f1f8e2e7f9f8f0037ffbffe7f97a729650b908ba066da8f5519fc4004357,0x4c0027fbfa7247ccf8cd47fb7a88e7faf8dd237ffbfff6f6390cfc810a818f6a3d5463a357,
0x195bd2,0x98009e09e8f830a7c77a7fcfa2ecff8f1c889b1efffb285c73da0663562546722002317,0x98009ffbe8dd3ff3c6a87fdf8cb04d8f7ff9ff5e912b7b1c779c80ed02fdab12a2fd317,0x26000a003e37646fff7ffe8007a7b93fffd3dc9ffde3662d787215ea0600d47ad465b0802d397,
0x980201f7bff2917c8ca00be2b9004f3f4801f8b3290bcd3a005e2cf0717346c8454041a7da84229b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified53 : check rules ![409500, 230949, 71550, 220500, 404748, 199998, 47700, 204750] tree53 = true := by decide +kernel

private lemma part53 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 71550, 220500, 404748, 199998, 47700, 204750] v) : False :=
  sound rules v hm tree53 _ hb verified53

set_option maxRecDepth 10000 in
private def tree54 : Tree := (decode 40 [
0x18fe76,0xa309c,0x1a4db2,0x311e20,
0x18085e,0x195bd2,0x97624,0x98008043efff1cd3d42478b78f35006f445911be4a8b0f9c76fa0753534547802006317,
0x9800a011e7e5401fd2202777bffcfe8f1f19127e4a4b0f9c6a0a074356a9476a2005317,0x13002010fbffa015e99c804f8661013e1387c678a894f9e4461d9f9b7dbd8e4fec81ea04d6a8251342db,0x195bd2,0x97624,
0x98008043efff4033d1c67b4fa6e48a4f1fba017e481b0f9c76ea0753534547822006317,0x9800a01be83713bbdffe7f1f902cf5df23c8e95e8bfb0f9c6a1a074356a947682005317,0x13002010fbffa01fe92678b78e39f4be40a8077a6d5bd8e3d7c817a0706a6851c02d7,0x18085e,
0x195bd2,0x97624,0x3527a6290dde82e035fbff9e9fe4787e1f8ebd8bee389a0716aac51cb10022d5,0x9800913fe78e197bd1267fdf8f0cf81f23909f9efffb17dc64ba06fb58a547162004317,
0x4c00272e78dca808fa1ae035fbffe7ce7907e8087a5f16f638e80c813281b96aac146e5357,0x195bd2,0x97624,0x7b8f91480d7effe7a47a4d2025e3d84507a20d8bee388a0716aac51cc10022d5,
0x9800a02be44c3fe3c7da80a79f684fcf7ffa027e846b17dc64aa06fb58a547182004317,0x4c00280bfa2dc035fbffe80b7a4967e1f8e2c7f9f8fed6f638e6ac813281b96aac146e5357,0x26002010fbffd01bf563a035e1434067c01e539fa130a71f293a031e045c1c5cc45c848d0145aa00a14631b,0x1a4db2,
0x311e20,0x195bd2,0x18085e,0xefbffa03de43280ef9d52039e7f64567938587ce2dba07a6b3551f010022d5,
0x3beffc77df3e2810f9274083cf2a03fe44ac3e7172a078d6694798801295,0x4c00200efbffe410f8eca1bd7a01e81179e4e7d5790916f638c0bc811e81c86b355471f357,0x195bd2,0xaeb14,
0x4c0023ec791ae040fbffe811f9c46391f9e4a7f4f8ff562fb8b03a0729adba51d084007357,0x9800a04fe456409bcdea812f9a49024f2020111efffb17dc500a06fb5de1470c2003317,0x4c00281579cd8814f9e6c040fbffe81478e8678a7901b6f638b5dc80f281ba6b6e946e8357,0x1300200efbffa05be17a81679a0a057e2e6539f99194e3e3c85caf86160e2e551c83fa0266b4750992db,
0x1a4db2,0x19f48e,0xa309c,0x195bd2,
0x97624,0x43efff40bbd26c7abfa5e0be7f2221fd3e40cb0f9c780a074b5345475e2003315,0x9800a065e87e40c7c85a2777bffd030f206205fe89cb0f9c6c4a070b56a947222003317,0x10fbffa06be98274cf8e5a069e3c8819fa5cdbd8e3e3c814a06d6a6851b42d5,
0x9800803befff40e7c7f881c79f5d037f1f5a06de7d7b455c61aa06b359a946f62009317,0x13002010fbffa07be3b281e78eaa077e98281d7a60da2ae3ebd8cad0656a6851ac3065100600652dd,0x9802010fbff4107c6ca081e05903ff47481f784c2507cca9281e52b0717309c8494041a9ba84229b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified54 : check rules ![404748, 230949, 95400, 220500, 400000, 199998, 71550, 189000] tree54 = true := by decide +kernel

private lemma part54 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![404748, 230949, 95400, 220500, 400000, 199998, 71550, 189000] v) : False :=
  sound rules v hm tree54 _ hb verified54

set_option maxRecDepth 10000 in
private def tree55 : Tree := (decode 40 [
0x18fe76,0xa309c,0x1a4db2,0x31b2a0,
0x18085e,0x97624,0x195bd2,0x9800a087e7cf0253dffe8217a410f09f1c91045e448b201c6b3a06c3577d46da2003317,
0x13002822f9fd8129effe8227a4a1859e32077b78efdbd8e380c810a0646aef51902d7,0x130002455f9cd30ce3e818e2c4fbfffa08de37d2768f904fdaaee2fada067c6b53f51b13100493d7,0x97624,0x195bd2,
0x9800a093e4210253dffe82478edcee5f45a208fe820b201c6b4a06c3577d46d82003317,0x4a7bfe5ab7a3474878d0825fa1282578e76f638e0c8128196af1464255,0x13000282778e861e23e3ed2826f9df70b13efffe82679f435aaee2fb5a067a6b53f51b0b100493d7,0x18085e,
0x97624,0x195bd2,0x9800a09fe7711e87d0fe41779058e99f1b80159efffb285c657a067b599946842002317,0x9800a0a1e78d222fc62a3a67a26100bf1d48159efffb7b1c68cc80d5030daccca30d317,
0x20a7e7a2414bc6bc2c8fbffcf5df1f220a3e6dfb5e1c5a4a063b5c8946722008315,0x97624,0x195bd2,0x9800a0a9e7bd3bdfd0667bcf8fc40acf7ff9fd3e395b285c656a067b599946862002317,
0x20abe84882ff3ec79178ce2f9fc718159effedec71a2c80d40c5acca8c4295,0x260009f85e3b98591f7ffe82bf8ded415bce441ddbe764ed78716a8a0628d722d46660801f397,0x18085e,0x4c004094f7ff9329e4a82cf7c03c52af9db8832f0baa0b1e981c1c5caf6c839d0121ac1ca11f319,
0x1300282df8558129effe82d78ae9393e7323fbf80d132de4aa82cf9c560e2e578c839a0246aff50912db,0x1a4db2,0x31b2a0,0xaeb14,
0x195bd2,0x4c0023aef90d282f79cc400ffbffe82ef8f5c82e79af564038a7ca06d1ae9f51b904004357,0x98008f01e74e4183c7787dd78da401ff7ffa0bfe6deb7b1c57dc80cd0335ae9ea333317,0x4c00204efbffe34579a5a831f8ec283179908830f8fd76abb8980a0679afce51ac4400e357,
0xaeb14,0x195bd2,0x98008191efff1ddfcd9483378fed065f333a0c9e3adb285c4f8a067b5f1946822001317,0x4c00283579b760647bffe834f8d56834799f8833f8e736f638a46c80a2818b6be35462d357,
0x9800a0dde63d41b7c78c836797d506bf1c50193efffb5e1c484a0623614546542006317,0x4c002437f80c24ca7902852af99ca710f8a788387985800ffbffe837f8405838b9309c832280956bbad425335b,0x1a4db2,0x19f48e,
0xa309c,0x97624,0x195bd2,0x4c002839f8f6e04a7bffe7cdfa23083978ee8838fa19b64038da4a0699abbe51a744001357,
0x9800a0ede36b40b7d12004a7bffd075f1a720e9e8a3b7b1c713c80e5030dabbea30e317,0x4c00283cf8e8a7abf9f1083c79ee82c4fbffe83bf8e456abb8c4da0629ad4f51988400f357,0x1300283ef8e0003feffe83e78df20f7e72e83d79cbdaaee2d6d8bad05d6ba75182305d1003005d2dd,0x37ffd403100340010024b,
0x9802820f8c60253dff948be5dd03ff40681f784541fbc0a1485e48b07172c0c83b403dabda83b29b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified55 : check rules ![409500, 230949, 95400, 220500, 404748, 199998, 71550, 189000] tree55 = true := by decide +kernel

private lemma part55 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 95400, 220500, 404748, 199998, 71550, 189000] v) : False :=
  sound rules v hm tree55 _ hb verified55

set_option maxRecDepth 10000 in
private def tree56 : Tree := (decode 40 [
0x1cd6d6,0x8bbf4,0x1a4db2,0x1be0be,
0x195bd2,0x1b65d6,0x7474c,0x68cd4,
0x316860,0x13000a103ee271889ee18a101e390a0ffe3e01e0fefffd87ce636a81bf51c94400b355,0x26000a003e39c5083f6c26796f8e39420bdb11806defffec8072f7aa0698d0d1146a088004397,0x421fd8e111fdf6421bd8e41a7df94217d694213dffdbab47568895d431d4075259,
0x6fffd4006800900020028b,0x1300508df7fe8467ad4422fd91a115eb81089f7d8783fbca4223c4b9affe25f6f2e8f2684eaf28c7900f229f,0x4c009091f185a121efff317fc03c847f83c4f07f7dc211dee0fb7b1cfffc81f50165a006a164319,0xdffd403402400401cb,
0x84af81284a790064779ca849f8148497afa783fbdc6687a35838b9ffc8568066805417259,0x6ffd406809002018b,0x6ffd406809002018b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified56 : check rules ![409500, 230949, 95400, 252000, 400000, 199998, 47700, 220500] tree56 = true := by decide +kernel

private lemma part56 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 230949, 95400, 252000, 400000, 199998, 47700, 220500] v) : False :=
  sound rules v hm tree56 _ hb verified56

set_option maxRecDepth 10000 in
private def tree57 : Tree := (decode 40 [
0x62a7bffd098f0bf1c5de4d0425fd1fa1f2fb201096f0dceaf4e793e459e8096a12c315
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified57 : check rules ![409500, 261900, 95400, 252000, 400000, 230949, 47700, 189000] tree57 = true := by decide +kernel

private lemma part57 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 95400, 252000, 400000, 230949, 47700, 189000] v) : False :=
  sound rules v hm tree57 _ hb verified57

set_option maxRecDepth 10000 in
private def tree58 : Tree := (decode 40 [
0x1c312a,0x316860,0x114db6,0xd19ec,
0x1a4db2,0x311e20,0x195bd2,0x10579e,
0x98008de1e56003a7dffe0627a19909af1f42133e682b0f9c52da07b35e6547d02004317,0xecfe5274273d0c684df98705dff1e381d3efffb0f9c525a07735e65478e2004315,0x109ef1b8ab9e2403a7dfe84ef8d4156f289449e8ab7b1c86c81d025af2a24217,0xc5f74,
0x195bd2,0x980082bfe3a4254fca22090fbffd09ff4000221e5ebb17dc4f5a0733600147482003317,0x9800a145e5401ca3d0c8850f93690a0f1a28243efffb7b1c7ffc8155021db000a21b317,0x4c0022f5f928628cf8e18851f962a0927bffe06279de169b38929a06cdb0f551c304010357,
0x98008f8fe2fc429bcadc852fa3840e9f7ffa149e513c1c5c866c8325021daf32a21b317,0x1a4db2,0x10579e,0x26000a153e61700ebf7ffe85479d121793c8f3a14fe3ba6d1571126a0740d88b547748801a397,
0x13000285679c162157e3bdc075fbfffa155e5ede0cd792495a2ae2119a07496c45a51dee100323d7,0x2161e7780ebf7fe857f94242bbc56a15be44707171ddc82d4079b112878295,0xd19ec,0x1a4db2,
0x311e20,0x195bd2,0x1243ce,0x2165e81c513f2fa074fbff1fcfca8a163e3cec3e713fa078d7994798801295,
0x1300285a78f2988be5642ce79712167e7d8074fbffd87ce26ca0776bcc51e510022d7,0x216fe39d0b6f29e7c3796703a7dffa16be80edec7151c81140e9af328e7295,0x195bd2,0x980008df3e3c4d42e3cedf42d1f970d0121f7fff9f6de5207b17dc4901a07743600014789a2002b417,
0x9b3e51e42efcf3085d78e0d0b9f2a88243efffb7b1c4eac80d50385b000a383315,0x4c0050bdf231a179e1ee071fc77834978a00bb0f44f81d3efffc1c5c866c832501e1af32a1e1319,0x1a4db2,0x1243ce,
0x26000a183e6c9d0c0f255a85ff8ef803afdfffa17de5bfed1571001a074cd88b5477c08018397,0x260008acfe58e40ebf7ffe2cbf9a50430bc97d0ef7e3bd6d1570f77a074cd88b5477a88018397,0x98008069e2973ed3d09a86278a250c3f2f281d7efffc1c5c774c82c501e1b116a1e0317,0x114db6,
0xd19ec,0x1a4db2,0x31b2a0,0xc5f74,
0x1305e54ed0c5f1da8076fbfff1207cd34213fe5392d57714e4a0482df00544c108020395,0x260008f9de4634140f7ffe8637954c0313ce230a51e35eed5771137a0688d8d9146bd8801a397,0xc5f74,0x2ccf8e1a18fe4f42c6f9a5829deffe33ef9405af0e27aa0456fb1512010032d5,
0x9800a195efff4327c66e86479470f65f2128189e6acb5e1c408a064364dd466e2005317,0x10579e,0x4c0050ccf241892de316284bd04e076fbffd0cbf0f40aefe2cdc1c5c799c828501e9b0cca1e8319,0x4c00448af19d0f71e2851473c8be0c478710660f3ec81dbefffc1c5c799c828501c5b0cca1c4319,
0x1a4db2,0x10579e,0x4c0020a6796947adf90102b4f8da485479a0e077fbfff6abb878ea06adb27e51b484009357,0x9800a19fe36b3e23c836867795e80eff7ffa19be64ab55dc3a5a06b364fd46d62004317,
0xb478dba1a1e4d626cf8a51089e700077fbffe0e2e360c823a0396c9f50e32d5,0xd19ec,0x1a4db2,0x31b2a0,
0x1243ce,0x2600082b1e5408c33f26d685c79d0503b7dfff8f6de378ed577120aa06bad866546f18801c397,0x26000a1a5e379056af3828868f94563e37c9ec01dbefffed5771186a06bcd866546f20801b397,0x1243ce,
0x4c0022a6f941286af8d3686a792580a77bffe869f9b596bc38873a066db19951a6c400b357,0x85a78d38279f9a740a77bffe86b792be2bbf93716bc38833a0671b19951a70400b355,0x1243ce,0x9800a1b3e7a74363ca1a324f891c0edf7ffa1afe424c1c5c799c828501a5b0cca1a6317,
0x4c0050dcf1a221b7e80f07e7c7583fc788d40edf7ffa1b5e1dac1c5c799c828501a5b0cca1a6319,0x1a4db2,0x1243ce,0x9800a1bfe6174283ca9a077fbffd0def21821bbe36ab55dc386a06b364fd46d42004317,
0x870f9798ad7e51c7cc78da01dfeffe8707910daaee1b4a06b6c9f51b410022d5,0x1300002871f9f1d7a1c5e5a89441cf89aa401dfeffffe85af8759ee0e2e36041c82378a038ad6c9fbe50e2b44d7,0x114db6,0x10e5f0eaa1c9e58f0807c6480ff785d80e9f7ff8e1be8cbd5e9c866c863d01c5af32a1c3317,
0x130023007a7617d9e006102f84e01d3effe8737a19eaf4e433c864a02e6bed50b92d7
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified58 : check rules ![409500, 261900, 119250, 157500, 400000, 199998, 95400, 126000] tree58 = true := by decide +kernel

private lemma part58 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 119250, 157500, 400000, 199998, 95400, 126000] v) : False :=
  sound rules v hm tree58 _ hb verified58

set_option maxRecDepth 10000 in
private def tree59 : Tree := (decode 40 [
0x1c312a,0x316860,0x114db6,0x1a4db2,
0x2153ea5b21d3e65682edefffa1d1e67521cfe986da2ae28fa831c532b44010353,0x10033c,0x4c004421f197a1d7e20f43abceb82edf8b14151f15b01cdefffc1c5c6b8c828501e1b28ea1e0319,0x13002877796421dbe6800c0fbffa1d9e944295fa1b60e2e2b2c820a0b252c82d5,
0x1a4db2,0x13000a1e3e8faa1e1e69621dfe64b02edefff8b63e99bda2ae25a2831753258400e355,0x10033c,0x21e7e48820dfc68e879797a40e6f7ff8fb9e485c1c5c3bac81650349b28ea347315,
0x130022e8f9f38303effe87afa2aa1e9e6c075e7962e0e2e285c81ea0b152c52d5,0x114db6,0x1a4db2,0x98008f85e3840533cba287478e380f3f7ffa1ede558b55dc2d1a06f367ad47082003317,
0x10033c,0x4c00287cf925e05079674079fbffe87c78f8487bf8c55838b86d4c8122818a6cf59462a357,0x87e79348ac9e4b087df8c421f5e3680cb7bffe0e2e15bc80ea0626d3d51882d5,0x1a4db2,
0x109ef2b21e1e3a2253c70079fbfd0fdf285aaee14d039b3ca38213,0x10033c,0x98009097e314211fc89087ff94f50fef20601e7efffc1c5c334c81150315b3d6a314317,0x13002880f8e1a201e4842b6f915032deffe617f8c2e0e2e143c80da0616d3d51852d7,
0x114db6,0x4c002100f963c88179ae00ff78a54441782f00fef81de0737bfffabd38d70c84fe80b66ce5142d9359,0x4c004208f2d5040de2bf4413c43e102f8231103f28401cdefffd5e9c727c85550141b356a142319
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified59 : check rules ![409500, 261900, 143100, 157500, 400000, 199998, 119250, 126000] tree59 = true := by decide +kernel

private lemma part59 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 143100, 157500, 400000, 199998, 119250, 126000] v) : False :=
  sound rules v hm tree59 _ hb verified59

set_option maxRecDepth 10000 in
private def tree60 : Tree := (decode 40 [
0xe8e94,0x1c312a,0x316860,0x152616,
0xd19ec,0x1a4db2,0x311e20,0x195bd2,
0x130002882f965c0a6de75f057ef8fbb0ba7e59a2074fbfffd87ce247ea07c26bccc51f761001c3d7,0x883797703bcf8e702f9f939c074fbffe21c79e2d6f638a02c80ee81ce6bccd4738355,0x195bd2,0x26000a20fe54c86e1f2b0272e78f0815f3cdf98243efffec5f71125a0770d800147840800a397,
0x3cef8e062d879c7241cf9320090fbffe884796356f638953c80c681c16c0014703355,0x4c004219f2402217e258442bc4a8074fbffc4dff12e2213e97dc1c5c866c832501e1af32a1e2319,0x1a4db2,0x142ffe,
0x4c00241c79566075fbffe5fef8ef0886f933c8867998568ab8771a074db11651de0400b357,0x4c0023e8f94aa075fbffe82978f922be798948877942b68ab8776a0745b11651dcc400b357,0x2221e920043f046075fbff443fce30ce7e25f07171ddc82d4079b112878295,0xd19ec,
0x1a4db2,0x311e20,0x195bd2,0x260008febe5350fbaf2170888f97f303a7dfff88ebe6e42c3e711eaa07bcd799947d78800e397,
0x980089cbe7102043c74c8897989c686f24501d3efffb7b1c4d1c80ed0395af32a395317,0x195bd2,0x4c00283af903e889f96e4349793fe26579a18090fbfff62fb887ea076db00051e044005357,0x98008dd1e6a71a8fc8de79478e6c121f7ffa229e5dbb7b1c482c80c5037db000a37d317,
0x130002346780789e23e23e488b7a120a22bea384074fbfffe0e2e424ec8312a03dd6bccc50f743d7,0x1a4db2,0x161c2e,0x4c00288c7951081e79054075fbffe388793ee88bf97ad68ab8775a0749b11651dd0400b357,
0x4c00288df96da3d2f932488d795ea075fbffe88cf910768ab8779a0745b11651dc0400b357,0x4c002075fbffe88e7968043ff8cec7ef78f283eb7983f838b8876c8192819e6c4594676357,0x152616,0xd19ec,
0x1a4db2,0xc5f74,0x142ffe,0x223be3507c7f2582f579bc03b7dffa00de512d57711aa068d86546a0801295,
0x4c002076fbffe88ff9ae0450794b888f78d323df792156abb8899a0671b0cc51a64400a357,0x2e5798b91f41e364e0a07bfff8c93e4b1a89079309daaee1e4fa06a66c6c851b27100243d5,0x142ffe,0x4c004fb4f43b068de40c442bc4143bc78889121f12581dbefffc1c5c799c828501a5b0cca1a6319,
0x2600289279fd9123f253905de1de0dcfc2821bf7889d122f06281dbefffc1c5c799c82850199b0fea19731b,0x1a4db2,0x142ffe,0x98009f65e37f4497c8ca859f96cc0eff7ff8bc7e4efb55dc358a06b364fd46d02004317,
0x98008bdfe57e449fc93489378eac0eff7ff90a3e4c3b55dc359a06b364fd46d02004317,0x142ffe,0x894f930894797a340f8fa077fbfe3b978bf838b87ec8168186c9d45f255,0x980088c7e5b93b7bc5e6351f8f0112af27001dfefffc1c5c3d9c814502f5b27ea2f3317,
0xd19ec,0x1a4db2,0xc5f74,0x161c2e,
0x98008e05e67c44afcad041f7917c0edf7ff9fa1e376b55dc44ba06736199469c2005317,0x9800a079e39f4497cb48320f99000edf7ff8eade436b55dc44ba06736199469c2005317,0x980008e67e45cc44b7ca4f641af97050140f7fffa259e3b06b55dc3c21a06a636364546c9c20047417,0x161c2e,
0x4c00213478aec775f84c4897f8416185f92407bcf8936076fbffe89779a79838b8ce5c821e810a6c491442735b,0x2600289978004894f1791e29e36e0ecfc008898f97b00edf7ffa261e651c1c5c4a8c818d02f1b0caa2f231b,0x1a4db2,0x130002899f93630ef1e47d480ff8fa581dfefffe2a9794c45aaee1a4aa06cf6c9fb51bba1001f3d7,
0x4c00289af944c89a78e36077fbffe3e1f95a6454f8c61838b8778c813a81826c9f94609357,0x152616,0x1137f32226de2903a7dfe139f8d8272f358f61e09d5e9c8dc86d015afca14217,0x1300289df842a275e51889cf8192271e368209fa4704f3e0b2074fbffeaf4e4adc86fa0216bcc50852db,
0x1c312a,0x316860,0x152616,0x1a4db2,
0x4c00513ef389a27be6c044f3d0c20bb7bffc5c1f472da2ae24bd06294c8a2007315,0x10033c,0x3d3f8d02a7f96089ff92e0737bfe43b790b838b871c81681a6ca1468255,0x130028a0f9cc0303effe8a07a042051e5ca40f79cc60e2e270c81da0b052c12d5,
0x1a4db2,0x4c004583f404a289e7f605dbdffe8a1f9e85142f3a15a2ae25dd06054c442007315,0x1300028a3793ee228be510e44c790132025e3a1a0737bfffe0e2e1aa0c813ca06c96ca3d51b223d7,0x10033c,
0x1a4db2,0x260000a295e4a4c1149f209928a47925ac451fc7c7601e7effffed5770a556a06e5cd9eb8546fe40800c4497,0x152616,0x98009e07e30f4533c9ce079fbffd14bf21a8e9de3efc1c5c307c8105030db3d6a30d317,
0x229fe48914ef19e079fbff11ffc96229be38707170c9c81140bdb3d28bc295,0x26000a2a5e3adcf3af1c028a8f902e065bdfffa2a1e4232f057092fa0634da7ad46728801f397,0x4c0028ab780ee8aaf82e48aa781d88a9f9a580737bffe139f8c3013979571abd38f4cc85ae808e6cbb5423935b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified60 : check rules ![409500, 261900, 143100, 189000, 400000, 199998, 95400, 157500] tree60 = true := by decide +kernel

private lemma part60 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 143100, 189000, 400000, 199998, 95400, 157500] v) : False :=
  sound rules v hm tree60 _ hb verified60

set_option maxRecDepth 10000 in
private def tree61 : Tree := (decode 40 [
0x146134,0x1339e6,0x1c312a,0x9800a1e1e5cc455fcfc8351796d50aef41f8359efffbd7bc424d010505354b6a7020317,
0x114db6,0x4c005159f02ba2b1e27b07fbc5dc87479c3c1abf7ff8eade20fd5e9c599c842d019db4cca19e319,0x4c004208f280840de26d3d5bc0568adf83bd15af2b18357efffd5e9c652c84b5011db54aa11c319,0x1c312a,
0x2600a2bfe71d15ef3248aef9cb06b3dffa2b9e66ef5ef103d01141414b01c08297,0x22c5e5d08b0f8429173e57c8b078318357effe139f83aeaf4e342c84da0206d3350802d7,0x4c00a1a5e0ba8b4790c22cfe10e8b37842036feffe8b2f8cb22c9e4488b1fa62eaa1e443d063518d38632db
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified61 : check rules ![409500, 261900, 190800, 189000, 400000, 199998, 143100, 126000] tree61 = true := by decide +kernel

private lemma part61 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 190800, 189000, 400000, 199998, 143100, 126000] v) : False :=
  sound rules v hm tree61 _ hb verified61

set_option maxRecDepth 10000 in
private def tree62 : Tree := (decode 40 [
0x1aeaa6,0x1177e4,0x1c312a,0x18fe76,
0xe8e94,0x316860,0x1a4db2,0xd19ec,
0xc5f74,0x195bd2,0x22d7e43a2d5e480ec5e6ba2d3e6701d3effd87ce26681d6bcd474253,0x8b778fc22dbe69c074fbff8e3fe6de8b678ebdbd8e28bc80da06a6bcc51a82d5,
0x9800a2e5e44c45c7cc100817bffd170f209a2dfe63bb455c45da06e3606147142007317,0x9800a2ebe44b45d3c8ea8b9f96946f6f2d601d7efffb455c3dda0703622d47302006317,0x13002408781594e7e6548bc782522efe796538f8f422ede15e074fbffe0e2e499c837a0296bde50a32db,0x1a4db2,
0xd19ec,0xc5f74,0x4c00244b798488bdf976e8bd78fd2076fbffe8bcf8ef56abb88a8a0661b0cc51a2c400a357,0x130028bff8f2a2fde57e0a07bffa2fbe59a8be78fcdaaee1faa0646c6c519910022d7,
0x130028c1f9032305e526077fbffa303e5268c078fcdaaee1c6a0646c9f519a10022d7,0x4c0048c2782224ca78e228297813e52af96908bbf9b688bb784f2076fbfff838b90a5c82be80936c439424c35b,0x8c47945230fe5148c378f501cdeffe8c2f8f75d86e1b8d8c7d0646ca351a43064100500642db,0xdffd403402400401cb,
0x4c028c6789862a798e8c5f9c88c57888074fbfe8c4f84dabd3924c86e8066bcd419259,0x6ffd406809002018b,0x6ffd406809002018b
]).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verified62 : check rules ![409500, 261900, 190800, 252000, 400000, 199998, 95400, 189000] tree62 = true := by decide +kernel

private lemma part62 (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid ![409500, 261900, 190800, 252000, 400000, 199998, 95400, 189000] v) : False :=
  sound rules v hm tree62 _ hb verified62

set_option maxHeartbeats 2000000 in
private lemma allBoxes (v : Fin 15 → ℚ) (hm : Model v) (hb : boxValid initial v) : False := by
  change boxValid ![409500, 261900, 190800, 252000, 400000, 199998, 0, 0] v at hb
  rcases split_fixed _ _ hb 3 126000 with hb | hb
  · change boxValid ![409500, 261900, 190800, 126000, 400000, 199998, 0, 0] v at hb
    rcases split_fixed _ _ hb 2 95400 with hb | hb
    · change boxValid ![409500, 261900, 95400, 126000, 400000, 199998, 0, 0] v at hb
      rcases split_fixed _ _ hb 3 63000 with hb | hb
      · exact part0 v hm hb
      · change boxValid ![409500, 261900, 95400, 126000, 400000, 199998, 0, 63000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · exact part1 v hm hb
        · change boxValid ![409500, 261900, 95400, 126000, 400000, 199998, 47700, 63000] v at hb
          rcases split_fixed _ _ hb 3 94500 with hb | hb
          · exact part2 v hm hb
          · exact part3 v hm hb
    · change boxValid ![409500, 261900, 190800, 126000, 400000, 199998, 95400, 0] v at hb
      rcases split_fixed _ _ hb 3 63000 with hb | hb
      · exact part4 v hm hb
      · change boxValid ![409500, 261900, 190800, 126000, 400000, 199998, 95400, 63000] v at hb
        rcases split_fixed _ _ hb 2 143100 with hb | hb
        · change boxValid ![409500, 261900, 143100, 126000, 400000, 199998, 95400, 63000] v at hb
          rcases split_fixed _ _ hb 3 94500 with hb | hb
          · exact part5 v hm hb
          · exact part6 v hm hb
        · exact part7 v hm hb
  · change boxValid ![409500, 261900, 190800, 252000, 400000, 199998, 0, 126000] v at hb
    rcases split_fixed _ _ hb 2 95400 with hb | hb
    · change boxValid ![409500, 261900, 95400, 252000, 400000, 199998, 0, 126000] v at hb
      rcases split_fixed _ _ hb 3 189000 with hb | hb
      · change boxValid ![409500, 261900, 95400, 189000, 400000, 199998, 0, 126000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · change boxValid ![409500, 261900, 47700, 189000, 400000, 199998, 0, 126000] v at hb
          rcases split_fixed _ _ hb 3 157500 with hb | hb
          · exact part8 v hm hb
          · change boxValid ![409500, 261900, 47700, 189000, 400000, 199998, 0, 157500] v at hb
            rcases split_fixed _ _ hb 2 23850 with hb | hb
            · exact part9 v hm hb
            · change boxValid ![409500, 261900, 47700, 189000, 400000, 199998, 23850, 157500] v at hb
              rcases split_fixed _ _ hb 1 230949 with hb | hb
              · change boxValid ![409500, 230949, 47700, 189000, 400000, 199998, 23850, 157500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part10 v hm hb
                · change boxValid ![409500, 230949, 47700, 189000, 404748, 199998, 23850, 157500] v at hb
                  rcases split_fixed _ _ hb 3 173250 with hb | hb
                  · exact part11 v hm hb
                  · exact part12 v hm hb
              · exact part13 v hm hb
        · change boxValid ![409500, 261900, 95400, 189000, 400000, 199998, 47700, 126000] v at hb
          rcases split_fixed _ _ hb 3 157500 with hb | hb
          · change boxValid ![409500, 261900, 95400, 157500, 400000, 199998, 47700, 126000] v at hb
            rcases split_fixed _ _ hb 2 71550 with hb | hb
            · change boxValid ![409500, 261900, 71550, 157500, 400000, 199998, 47700, 126000] v at hb
              rcases split_fixed _ _ hb 1 230949 with hb | hb
              · change boxValid ![409500, 230949, 71550, 157500, 400000, 199998, 47700, 126000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part14 v hm hb
                · exact part15 v hm hb
              · exact part16 v hm hb
            · change boxValid ![409500, 261900, 95400, 157500, 400000, 199998, 71550, 126000] v at hb
              rcases split_fixed _ _ hb 1 230949 with hb | hb
              · change boxValid ![409500, 230949, 95400, 157500, 400000, 199998, 71550, 126000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part17 v hm hb
                · exact part18 v hm hb
              · exact part19 v hm hb
          · change boxValid ![409500, 261900, 95400, 189000, 400000, 199998, 47700, 157500] v at hb
            rcases split_fixed _ _ hb 2 71550 with hb | hb
            · change boxValid ![409500, 261900, 71550, 189000, 400000, 199998, 47700, 157500] v at hb
              rcases split_fixed _ _ hb 1 230949 with hb | hb
              · change boxValid ![409500, 230949, 71550, 189000, 400000, 199998, 47700, 157500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 230949, 71550, 189000, 400000, 199998, 47700, 157500] v at hb
                  rcases split_fixed _ _ hb 3 173250 with hb | hb
                  · exact part20 v hm hb
                  · exact part21 v hm hb
                · change boxValid ![409500, 230949, 71550, 189000, 404748, 199998, 47700, 157500] v at hb
                  rcases split_fixed _ _ hb 3 173250 with hb | hb
                  · exact part22 v hm hb
                  · change boxValid ![409500, 230949, 71550, 189000, 404748, 199998, 47700, 173250] v at hb
                    rcases split_fixed _ _ hb 2 59625 with hb | hb
                    · exact part23 v hm hb
                    · exact part24 v hm hb
              · exact part25 v hm hb
            · change boxValid ![409500, 261900, 95400, 189000, 400000, 199998, 71550, 157500] v at hb
              rcases split_fixed _ _ hb 1 230949 with hb | hb
              · change boxValid ![409500, 230949, 95400, 189000, 400000, 199998, 71550, 157500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part26 v hm hb
                · change boxValid ![409500, 230949, 95400, 189000, 404748, 199998, 71550, 157500] v at hb
                  rcases split_fixed _ _ hb 3 173250 with hb | hb
                  · exact part27 v hm hb
                  · exact part28 v hm hb
              · exact part29 v hm hb
      · change boxValid ![409500, 261900, 95400, 252000, 400000, 199998, 0, 189000] v at hb
        rcases split_fixed _ _ hb 2 47700 with hb | hb
        · change boxValid ![409500, 261900, 47700, 252000, 400000, 199998, 0, 189000] v at hb
          rcases split_fixed _ _ hb 3 220500 with hb | hb
          · change boxValid ![409500, 261900, 47700, 220500, 400000, 199998, 0, 189000] v at hb
            rcases split_fixed _ _ hb 1 230949 with hb | hb
            · change boxValid ![409500, 230949, 47700, 220500, 400000, 199998, 0, 189000] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · change boxValid ![409500, 230949, 23850, 220500, 400000, 199998, 0, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 230949, 23850, 220500, 400000, 199998, 0, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · exact part30 v hm hb
                  · exact part31 v hm hb
                · change boxValid ![409500, 230949, 23850, 220500, 404748, 199998, 0, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · exact part32 v hm hb
                  · exact part33 v hm hb
              · change boxValid ![409500, 230949, 47700, 220500, 400000, 199998, 23850, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 230949, 47700, 220500, 400000, 199998, 23850, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · exact part34 v hm hb
                  · exact part35 v hm hb
                · change boxValid ![409500, 230949, 47700, 220500, 404748, 199998, 23850, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · change boxValid ![409500, 230949, 47700, 204750, 404748, 199998, 23850, 189000] v at hb
                    rcases split_fixed _ _ hb 2 35775 with hb | hb
                    · exact part36 v hm hb
                    · exact part37 v hm hb
                  · change boxValid ![409500, 230949, 47700, 220500, 404748, 199998, 23850, 204750] v at hb
                    rcases split_fixed _ _ hb 2 35775 with hb | hb
                    · exact part38 v hm hb
                    · exact part39 v hm hb
            · exact part40 v hm hb
          · change boxValid ![409500, 261900, 47700, 252000, 400000, 199998, 0, 220500] v at hb
            rcases split_fixed _ _ hb 1 230949 with hb | hb
            · change boxValid ![409500, 230949, 47700, 252000, 400000, 199998, 0, 220500] v at hb
              rcases split_fixed _ _ hb 2 23850 with hb | hb
              · change boxValid ![409500, 230949, 23850, 252000, 400000, 199998, 0, 220500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 230949, 23850, 252000, 400000, 199998, 0, 220500] v at hb
                  rcases split_fixed _ _ hb 3 236250 with hb | hb
                  · exact part41 v hm hb
                  · exact part42 v hm hb
                · change boxValid ![409500, 230949, 23850, 252000, 404748, 199998, 0, 220500] v at hb
                  rcases split_fixed _ _ hb 3 236250 with hb | hb
                  · change boxValid ![409500, 230949, 23850, 236250, 404748, 199998, 0, 220500] v at hb
                    rcases split_fixed _ _ hb 2 11925 with hb | hb
                    · exact part43 v hm hb
                    · exact part44 v hm hb
                  · exact part45 v hm hb
              · change boxValid ![409500, 230949, 47700, 252000, 400000, 199998, 23850, 220500] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part46 v hm hb
                · exact part47 v hm hb
            · exact part48 v hm hb
        · change boxValid ![409500, 261900, 95400, 252000, 400000, 199998, 47700, 189000] v at hb
          rcases split_fixed _ _ hb 1 230949 with hb | hb
          · change boxValid ![409500, 230949, 95400, 252000, 400000, 199998, 47700, 189000] v at hb
            rcases split_fixed _ _ hb 3 220500 with hb | hb
            · change boxValid ![409500, 230949, 95400, 220500, 400000, 199998, 47700, 189000] v at hb
              rcases split_fixed _ _ hb 2 71550 with hb | hb
              · change boxValid ![409500, 230949, 71550, 220500, 400000, 199998, 47700, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · change boxValid ![404748, 230949, 71550, 220500, 400000, 199998, 47700, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · exact part49 v hm hb
                  · exact part50 v hm hb
                · change boxValid ![409500, 230949, 71550, 220500, 404748, 199998, 47700, 189000] v at hb
                  rcases split_fixed _ _ hb 3 204750 with hb | hb
                  · change boxValid ![409500, 230949, 71550, 204750, 404748, 199998, 47700, 189000] v at hb
                    rcases split_fixed _ _ hb 2 59625 with hb | hb
                    · exact part51 v hm hb
                    · exact part52 v hm hb
                  · exact part53 v hm hb
              · change boxValid ![409500, 230949, 95400, 220500, 400000, 199998, 71550, 189000] v at hb
                rcases split_fixed _ _ hb 0 404748 with hb | hb
                · exact part54 v hm hb
                · exact part55 v hm hb
            · exact part56 v hm hb
          · exact part57 v hm hb
    · change boxValid ![409500, 261900, 190800, 252000, 400000, 199998, 95400, 126000] v at hb
      rcases split_fixed _ _ hb 3 189000 with hb | hb
      · change boxValid ![409500, 261900, 190800, 189000, 400000, 199998, 95400, 126000] v at hb
        rcases split_fixed _ _ hb 2 143100 with hb | hb
        · change boxValid ![409500, 261900, 143100, 189000, 400000, 199998, 95400, 126000] v at hb
          rcases split_fixed _ _ hb 3 157500 with hb | hb
          · change boxValid ![409500, 261900, 143100, 157500, 400000, 199998, 95400, 126000] v at hb
            rcases split_fixed _ _ hb 2 119250 with hb | hb
            · exact part58 v hm hb
            · exact part59 v hm hb
          · exact part60 v hm hb
        · exact part61 v hm hb
      · exact part62 v hm hb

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
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  normalization Erdos128FiveCells.numerical
