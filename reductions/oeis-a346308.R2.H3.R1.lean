import OMAReductions.R_oeis_a346308_R2

-- Reduction oeis-a346308.R2.H3.R1 of step oeis-a346308.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1

open Real Finset OMA.S_oeis_a346308
open scoped Classical

/-!
Let D(n) be the common count below n minus n/√6 and let G(q) be
the sum of D(n) over n < q. We use the parent event_iff by @damred.

At scale r > 0 take the first simultaneous return q within 1/(16r²).
We prove r² < q ≤ 256 r⁴. Away from two narrow strips, reflection in
q-1 and translation through r copies preserve both hits. At most
4 (q/r + 1) columns remain by edge_card. In each, the admissible rows
form an interval by interval_count, computable from affine inequalities.

The resulting integer Z(r) equals 4 r G(q) - 2 (q-1) D(r q).
H1 bounds the last discrepancy by a constant times r. H2 asks only
for recurring changes of sign or zeros of the boundary sum. These force
either an adequate bound at a return or a crossing between two returns.
Both H1 and H2 remain hypotheses. Observed changes between scales 3 and 4,
6 and 7, and 24 and 25 suggest studying the transitions between successive
first returns. No finite sign test proves recurrence.
-/
/-- Ordinary discrepancy of a rectangle for a two-dimensional rotation. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let u := fun i : ℕ => if hit i then (1:ℝ) else 0
  ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 0 < r → ∀ n : ℕ, n ≤ 256*r^5 →
    |(∑ i ∈ range n, u i) - n*(1/√6)| ≤ r*K

/-- An integer-valued test on boundary columns at the first return.
There is no density to subtract and no magnitude estimate in this test. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let v := fun i : ℕ => if hit i then (1:ℤ) else 0
  let Z := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i))
  ∀ R : ℕ, ∃ r > R, Z r * Z (r+1) ≤ 0


theorem at_crossing {g : ℕ → ℝ} (b : ∀ n, |g n| ≤ (n:ℝ)) (n : ℕ)
    (h : (∑ k ∈ range n, g k) * (∑ k ∈ range (n+1), g k) ≤ 0) :
    |∑ k ∈ range (n+1), g k| ≤ (n:ℝ) := by
  rw [sum_range_succ] at h ⊢
  let a := ∑ k ∈ range n, g k
  change a * (a + g n) ≤ 0 at h
  change |a + g n| ≤ (n:ℝ)
  obtain ⟨hl,hu⟩ := abs_le.mp (b n)
  rw [abs_le]
  rcases le_total 0 a with ha|ha
  · refine ⟨by linarith, ?_⟩
    by_contra! hf
    exact (not_lt_of_ge h) (mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  · refine ⟨?_, by linarith⟩
    by_contra! hf
    exact (not_lt_of_ge h)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

theorem bound_count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    |(Nat.count P n : ℝ) - n * (1/√6)| ≤ n := by
  have h : 1 ≤ √6 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]
  have hb : 1/√6 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hle : (Nat.count P n : ℝ) ≤ n := by exact_mod_cast (Nat.count_le P (n:=n))
  exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.count P n)],
    by linarith [show (0:ℝ) ≤ n * (1/√6) by positivity]⟩


theorem near_block {L : ℕ} (hL : 0 < L) {a : ℝ} {i j : ℕ} (hij : i < j)
    (h : ⌊Int.fract (i*a)*L⌋₊ = ⌊Int.fract (j*a)*L⌋₊) :
    ∃ k : ℤ, |((j-i:ℕ):ℝ)*a - k| < 1/L := by
  refine ⟨⌊(j:ℝ)*a⌋-⌊(i:ℝ)*a⌋, ?_⟩
  have x := Nat.floor_le (show 0 ≤ Int.fract (i*a)*L by positivity)
  have x' := Nat.lt_floor_add_one (Int.fract (i*a)*L)
  have y := Nat.floor_le (show 0 ≤ Int.fract (j*a)*L by positivity)
  have y' := Nat.lt_floor_add_one (Int.fract (j*a)*L)
  rw [h] at x x'
  have he : ((j-i:ℕ):ℝ)*a - ((⌊(j:ℝ)*a⌋-⌊(i:ℝ)*a⌋ : ℤ):ℝ) =
      Int.fract (j*a) - Int.fract (i*a) := by
    rw [Nat.cast_sub hij.le,Int.cast_sub,Int.fract,Int.fract]
    ring
  rw [he, lt_div_iff₀ (by positivity), ← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L), ← abs_mul,
    abs_lt]
  constructor <;> linarith


theorem joint (a b : ℝ) (L : ℕ) (hL : 0 < L) :
    ∃ q : ℕ, 0 < q ∧ q ≤ L*L ∧
      (∃ h : ℤ, |q*a - h| < 1/L) ∧ (∃ k : ℤ, |q*b - k| < 1/L) := by
  let f := fun i : ℕ => (⌊Int.fract (i*a)*L⌋₊,⌊Int.fract (i*b)*L⌋₊)
  have hcard : ((range L) ×ˢ (range L)).card < (range (L*L+1)).card := by simp
  have hf (i : ℕ) (t : ℝ) : ⌊Int.fract (i*t)*L⌋₊ ∈ range L := by
    rw [mem_range, Nat.floor_lt (by positivity)]
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (i*t)) (show (0:ℝ)<L by positivity)
  have maps : Set.MapsTo f ↑(range (L*L+1)) ↑((range L) ×ˢ (range L)) :=
    fun i _ => mem_product.mpr ⟨hf i a,hf i b⟩
  obtain ⟨i,hi,j,hj,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard maps
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne ne with hij|hji
  · exact ⟨j-i, by omega, by omega, near_block hL hij (congrArg Prod.fst he),
      near_block hL hij (congrArg Prod.snd he)⟩
  · exact ⟨i-j, by omega, by omega, near_block hL hji (congrArg Prod.fst he.symm),
      near_block hL hji (congrArg Prod.snd he.symm)⟩


theorem obstruct {d n r : ℕ} {z : ℤ} (irr : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd2 : √(d:ℝ) ≤ 2) (hn : 0 < n) (hr : 0 < r)
    (h : |n*(1/√(d:ℝ)) - z| < 2/(16*(r:ℝ))) : r < n := by
  by_contra! hnr
  let x := √(d:ℝ)
  have hp : (0:ℝ) < r := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hnr' : (n:ℝ) ≤ r := by exact_mod_cast hnr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hsv : x^2 = d := Real.sq_sqrt (by positivity)
  have hsmall : |(n:ℝ) - (z:ℝ)*x| * (4*r) < 1 := by
    have hu := (lt_div_iff₀ (by positivity : (0:ℝ)<16*r)).mp h
    have hmul := mul_lt_mul_of_pos_right hu hd
    rw [show |(n:ℝ) - (z:ℝ)*x| = |n*(1/√(d:ℝ)) - z| * x by
      nth_rw 2 [← abs_of_pos (show 0 < x from hd)]
      rw [← abs_mul]
      congr 1
      unfold x
      field_simp]
    unfold x
    nlinarith
  have hlarge : |(n:ℝ) + (z:ℝ)*x| ≤ 4*r := by
    have hu : |(n:ℝ)-(z:ℝ)*x| < 1 := by nlinarith [abs_nonneg ((n:ℝ)-(z:ℝ)*x)]
    rw [abs_lt] at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlarge (abs_nonneg ((n:ℝ)-(z:ℝ)*x))) hsmall
  rw [← abs_mul, show ((n:ℝ)-(z:ℝ)*x)*(n+(z:ℝ)*x) = (n:ℝ)^2 - (z:ℝ)^2*(d:ℝ) by rw [← hsv]; ring] at hlt
  have he : (n:ℤ)^2-z^2*(d:ℤ) = 0 := by
    by_contra hc
    have : (1:ℝ) ≤ |(n:ℝ)^2 - (z:ℝ)^2*(d:ℝ)| := by exact_mod_cast Int.one_le_abs hc
    linarith
  have hnz : z ≠ 0 := by
    rintro rfl
    simp at he
    omega
  have hsq : (n:ℝ)^2 - (z:ℝ)^2*(d:ℝ) = 0 := by exact_mod_cast he
  rw [← hsv] at hsq
  have heq : (z:ℝ)*x = n ∨ (z:ℝ)*x = -(n:ℝ) := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  rcases heq with h1|h1
  · exact (irr.intCast_mul hnz).ne_nat n h1
  · exact (irr.intCast_mul hnz).ne_int (-n) (by push_cast; exact h1)


theorem joint_large (r : ℕ) (hr : 0 < r) :
    ∃ q : ℕ, r < q ∧ q ≤ (16*r)*(16*r) ∧
      (∃ h : ℤ, |q*(1/√2) - h| < 1/(16*(r:ℝ))) ∧
      (∃ k : ℤ, |q*(1/√3) - k| < 1/(16*(r:ℝ))) := by
  obtain ⟨q,hq,hsize,ha,hb⟩ := joint (1/√2) (1/√3) (16*r) (by omega)
  push_cast at ha hb
  refine ⟨q,?_,hsize,ha,hb⟩
  obtain ⟨z,hz⟩ := ha
  have hir := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
  apply obstruct hir (by positivity) (by norm_num) hq hr (z:=z)
  push_cast
  exact hz.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))

theorem outside_band {a e : ℝ} {q i : ℕ} {z : ℤ}
    (hi : i ≤ q) (h : |q*a-z| < e) (h1 : e ≤ Int.fract (i*a))
    (h2 : Int.fract (i*a) ≤ 1-e) :
    ⌊((q-i:ℕ):ℝ)*a⌋ = z-⌊i*a⌋-1 := by
  rw [Nat.cast_sub hi, Int.floor_eq_iff]
  push_cast
  rw [abs_lt] at h
  unfold Int.fract at h1 h2
  constructor <;> linarith

theorem mirror {a e : ℝ} {q i : ℕ} {z : ℤ}
    (hi : i < q) (h : |q*a-z| < e)
    (h1 : e ≤ Int.fract (i*a) ∧ Int.fract (i*a) ≤ 1-e)
    (h2 : e ≤ Int.fract ((i+1:ℕ)*a) ∧ Int.fract ((i+1:ℕ)*a) ≤ 1-e) :
    (⌊(i:ℝ)*a⌋ < ⌊(i+1:ℕ)*a⌋ ↔
      ⌊((q-1-i:ℕ):ℝ)*a⌋ < ⌊((q-1-i+1:ℕ):ℝ)*a⌋) := by
  rw [show q-1-i+1=q-i by omega, show q-1-i=q-(i+1) by omega,
    outside_band (show i+1 ≤ q by omega) h h2.1 h2.2, outside_band hi.le h h1.1 h1.2]
  omega


theorem separate {d r i j : ℕ} (irr : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd2 : √(d:ℝ) ≤ 2) (hr : 0 < r)
    (hij : i < j)
    (hi : ∃ h : ℤ, |i*(1/√(d:ℝ))-h| < 1/(16*(r:ℝ)))
    (hj : ∃ k : ℤ, |j*(1/√(d:ℝ))-k| < 1/(16*(r:ℝ))) :
    r < j-i := by
  obtain ⟨h,hh⟩ := hi
  obtain ⟨k,hk⟩ := hj
  apply obstruct irr hd hd2 (by omega) hr (z:=k-h)
  rw [Nat.cast_sub hij.le,Int.cast_sub,abs_lt]
  rw [abs_lt] at hh hk
  rw [show 2/(16*(r:ℝ)) = 1/(16*(r:ℝ))+1/(16*(r:ℝ)) by ring]
  constructor <;> linarith

theorem few_indices (E : Finset ℕ) {q r : ℕ} (hr : 0 < r)
    (hq : ∀ i ∈ E, i ≤ q)
    (hs : ∀ i ∈ E, ∀ j ∈ E, i < j → r < j-i) :
    E.card ≤ q/r+1 := by
  rw [← card_range (q/r+1)]
  apply card_le_card_of_injOn (fun i => i/r)
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hq i hi)))
  · have hlt (a b : ℕ) (ha : a ∈ E) (hb : b ∈ E) (hab : a < b) : a/r < b/r := by
      have he : a+r ≤ b := by have := hs a ha b hb hab; omega
      have := Nat.div_le_div_right (c:=r) he
      rwa [Nat.add_div_right _ hr] at this
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hlt i j hi hj h).ne he).elim
    · exact h
    · exact ((hlt j i hj hi h).ne he.symm).elim


theorem complement_band (e a : ℝ) (i : ℕ)
    (h : ¬ ∃ h : ℤ, |i*a - h| < e) :
    e ≤ Int.fract (i*a) ∧ Int.fract (i*a) ≤ 1-e := by
  have h₁ : e ≤ |i*a - ⌊i*a⌋| := le_of_not_gt fun he => h ⟨_,he⟩
  have h₂ : e ≤ |i*a - ((⌊i*a⌋+1:ℤ):ℝ)| := le_of_not_gt fun he => h ⟨_,he⟩
  rw [abs_of_nonneg (Int.fract_nonneg _)] at h₁
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at h₂
  exact ⟨h₁,by unfold Int.fract; linarith⟩

theorem band_card {d r q : ℕ} (irr : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd2 : √(d:ℝ) ≤ 2) (hr : 0 < r) :
    let A := fun i : ℕ => ∃ k : ℤ, |i*(1/√(d:ℝ))-k| < 1/(16*(r:ℝ))
    ((range q).filter (fun i => A i ∨ A (i+1))).card ≤ 2*(q/r+1) := by
  intro A
  let E := (range (q+1)).filter A
  have he : E.card ≤ q/r+1 := by
    refine few_indices E hr ?_ ?_
    · exact fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · exact fun i hi j hj hij => separate irr hd hd2 hr hij
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hs : (range q).filter (fun i => A i ∨ A (i+1)) ⊆ E ∪ E.image (fun i => i-1) := by
    intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    rcases ha with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,by simp⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add he (card_image_le.trans he)).trans (by omega)))


/-- At most four separated sets of exceptional columns are needed. -/
theorem edge_card (q r : ℕ) (hr : 0 < r) :
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge (1/√2) i ∨ edge (1/√2) (i+1)) ∨ (edge (1/√3) i ∨ edge (1/√3) (i+1)))
    E.card ≤ 4*(q/r+1) := by
  intro edge E
  let B := fun t => (range q).filter (fun i => edge t i ∨ edge t (i+1))
  have eq : E = B (1/√2) ∪ B (1/√3) := by
    ext n
    simp only [E,B,mem_filter,mem_union]
    tauto
  have h₂ : (B (1/√2)).card ≤ 2*(q/r+1) := by
    have hir := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    simpa [B,edge] using band_card (q:=q) hir (by positivity) (by norm_num) hr
  have h₃ : (B (1/√3)).card ≤ 2*(q/r+1) := by
    have hir := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    simpa [B,edge] using band_card (q:=q) hir (by positivity) (by norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) hr
  rw [eq]
  exact (card_union_le _ _).trans ((Nat.add_le_add h₂ h₃).trans (by omega))

/-- Every intersection of two affine windows is an interval of row numbers.
In particular only the extreme feasible indices are needed for its length. -/
theorem interval_count (r : ℕ) (z x t d : ℝ → ℝ) (a b : ℝ) :
    let ok := fun (v : ℝ) (l : ℕ) =>
      x v + l*d v < z v ∧ z v ≤ x v + l*d v + t v
    let L := (range r).filter (fun l => ok a l ∧ ok b l)
    L.card = if h : L.Nonempty then L.max' h + 1 - L.min' h else 0 := by
  intro ok L
  have mid (v : ℝ) (l m n : ℕ) (hl : l ≤ m) (hn : m ≤ n)
      (hu : ok v l) (hw : ok v n) : ok v m := by
    unfold ok at *
    have ht : (l:ℝ) ≤ m := by exact_mod_cast hl
    have ht' : (m:ℝ) ≤ n := by exact_mod_cast hn
    rcases le_total 0 (d v) with hd|hd <;> constructor <;>
      nlinarith [hu.1,hu.2,hw.1,hw.2]
  split_ifs with h
  · have hL : L = Icc (L.min' h) (L.max' h) := by
      apply Subset.antisymm
      · exact fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
      · intro j hj
        obtain ⟨hl,hr⟩ := mem_Icc.mp hj
        obtain ⟨_,ua,ub⟩ := mem_filter.mp (L.min'_mem h)
        obtain ⟨he,wa,wb⟩ := mem_filter.mp (L.max'_mem h)
        exact mem_filter.mpr ⟨mem_range.mpr (hr.trans_lt (mem_range.mp he)),
          mid a _ _ _ hl hr ua wa, mid b _ _ _ hl hr ub wb⟩
    exact (congrArg Finset.card hL).trans (Nat.card_Icc _ _)
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)


theorem shift_floor {r q i l : ℕ} {a : ℝ} {z : ℤ} (hr : 0 < r) (hl : l < r)
    (hz : |q*a-z| < 1/(16*(r:ℝ)^2))
    (hi : 1/(16*(r:ℝ)) ≤ Int.fract (i*a) ∧ Int.fract (i*a) ≤ 1-1/(16*(r:ℝ))) :
    ⌊((l*q+i:ℕ):ℝ)*a⌋ = (l:ℤ)*z + ⌊i*a⌋ := by
  have he : |(l:ℝ)*(q*a-z)| < 1/(16*(r:ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
    calc
      _ ≤ l * (1/(16*(r:ℝ)^2)) := mul_le_mul_of_nonneg_left hz.le (by positivity)
      _ < r * (1/(16*(r:ℝ)^2)) := mul_lt_mul_of_pos_right (by exact_mod_cast hl) (by positivity)
      _ = _ := by field_simp
  rw [abs_lt] at he
  unfold Int.fract at hi
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem aligned {a : ℝ} {r q i : ℕ} (hr : 0 < r) (hi : i < q)
    (hz : ∃ z : ℤ, |q*a-z| < 1/(16*(r:ℝ)^2))
    (safe : ¬ ((∃ h : ℤ, |i*a-h| < 1/(16*(r:ℝ))) ∨
      ∃ h : ℤ, |(i+1:ℕ)*a-h| < 1/(16*(r:ℝ)))) :
    let P := fun j : ℕ => ⌊j*a⌋ < ⌊(j+1:ℕ)*a⌋
    (P i ↔ P (q-1-i)) ∧ ∀ l < r, (P (l*q+i) ↔ P i) := by
  intro P
  obtain ⟨z,h⟩ := hz
  obtain ⟨h1,h2⟩ := not_or.mp safe
  have s := complement_band _ _ _ h1
  have t := complement_band _ _ _ h2
  constructor
  · have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have hle : 1/(16*(r:ℝ)^2) ≤ 1/(16*(r:ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact mirror hi (h.trans_le hle) s t
  · intro l hl
    unfold P
    rw [Nat.add_assoc, shift_floor hr hl h s, shift_floor hr hl h t]
    omega


theorem first_return (r : ℕ) (hr : 0 < r) :
    let e : ℝ := 1 / (16*(r:ℝ)^2)
    let ret := fun q : ℕ => 0 < q ∧
      (∃ z : ℤ, |q*(1/√2)-z| < e) ∧ (∃ z : ℤ, |q*(1/√3)-z| < e)
    let q := sInf {j : ℕ | ret j}
    r^2 < q ∧ q ≤ (16*r^2)*(16*r^2) ∧ ret q := by
  intro e ret q
  obtain ⟨j,hj,hle,ha,hb⟩ := joint_large (r^2) (by positivity)
  push_cast at ha hb
  have hh : j ∈ {j : ℕ | ret j} := ⟨by omega,ha,hb⟩
  have hp : ret q := Nat.sInf_mem (show {j : ℕ | ret j}.Nonempty from ⟨j,hh⟩)
  refine ⟨?_,(Nat.sInf_le hh).trans hle,hp⟩
  obtain ⟨z,hz⟩ := hp.2.1
  have hir := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
  apply obstruct hir (by positivity) (by norm_num) hp.1 (by positivity) (z:=z)
  push_cast
  exact hz.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))

theorem weighted_sum (g : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ range m, ∑ k ∈ range n, g k) =
      ∑ k ∈ range m, ((m:ℝ) - 1 - (k:ℝ))*g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun k => ((m.succ:ℝ)-1-(k:ℝ))*g k)]
    rw [← sum_add_distrib]
    push_cast
    simp only [add_sub_cancel_right, sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    ring



theorem count_sum (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (Nat.count P n:ℝ) = ∑ i ∈ range n, (if P i then (1:ℝ) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.cast_add, ih, sum_range_succ]
    simp

theorem total_error (P : ℕ → Prop) [DecidablePred P] (g : ℝ) (q : ℕ) :
    let u := fun i : ℕ => if P i then (1:ℝ) else 0
    (∑ n ∈ range q, ((Nat.count P n:ℝ) - n*g)) =
      ∑ i ∈ range q, ((q:ℝ)-1-i) * (u i - g) := by
  intro u
  rw [← weighted_sum (fun i => u i-g)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,count_sum]
  
theorem reflected (q : ℕ) (u : ℕ → ℝ) (g : ℝ) :
    (∑ i ∈ range q, ((q:ℝ)-1-2*i)*(u i-u (q-1-i))) =
      4 * (∑ i ∈ range q, ((q:ℝ)-1-i) * (u i-g)) -
      2 * (q-1:ℝ) * ((∑ i ∈ range q, u i) - q*g) := by
  let f := fun i : ℕ => ((q:ℝ)-1-2*i)*(u i-g)
  have e : ((∑ i ∈ range q, u i) - q*g) = ∑ i ∈ range q, (u i-g) := by
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  calc
    _ = ∑ i ∈ range q, (f i + f (q-1-i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      unfold f
      rw [Nat.cast_sub (show i ≤ q-1 by omega),Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_range_reflect,e,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f
      ring

theorem rectangular (u : ℕ → ℝ) (r q : ℕ) :
    (∑ i ∈ range q, ∑ l ∈ range r, (u (l*q+i) - u i)) =
      (∑ i ∈ range (r*q), u i) - (r:ℝ)*(∑ i ∈ range q, u i) := by
  rw [sum_comm]
  induction r with
  | zero => simp
  | succ r hr =>
    rw [sum_range_succ, hr, Nat.succ_mul, sum_range_add, sum_sub_distrib, Nat.cast_succ]
    ring


theorem sparse_formula (P : ℕ → Prop) [DecidablePred P] (r q : ℕ) (g : ℝ) (E : Finset ℕ)
    (hsub : E ⊆ range q) (hskip : ∀ i < q, i ∉ E →
      (P i ↔ P (q-1-i)) ∧ (∀ l < r, P (l*q+i) ↔ P i)) :
    let u := fun i : ℕ => if P i then (1:ℝ) else 0
    (∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(u i-u (q-1-i)) -
        2*((q:ℝ)-1)*(∑ l ∈ range r, (u (l*q+i)-u i)))) =
      4*r*(∑ n ∈ range q, ((Nat.count P n:ℝ)-n*g)) -
        2*((q:ℝ)-1)*((Nat.count P (r*q):ℝ)-(r*q:ℕ)*g) := by
  intro u
  have hzero (i : ℕ) (hi : i ∈ range q) (ho : i ∉ E) :
      (r:ℝ)*((q:ℝ)-1-2*i)*(u i-u (q-1-i)) -
        2*((q:ℝ)-1)*(∑ l ∈ range r, (u (l*q+i)-u i)) = 0 := by
    obtain ⟨hs,ht⟩ := hskip i (mem_range.mp hi) ho
    have he : u i = u (q-1-i) := by simp only [u,hs]
    have hf : ∑ l ∈ range r, (u (l*q+i)-u i) = 0 := by
      exact sum_eq_zero fun l hl => by simp only [u,ht l (mem_range.mp hl),sub_self]
    rw [hf,he]
    ring
  rw [sum_subset hsub hzero,sum_sub_distrib]
  simp_rw [mul_assoc (r:ℝ), ← mul_sum]
  rw [reflected q u g, rectangular, total_error, count_sum]
  unfold u
  push_cast
  ring


/-- All shifts in one column test against the same integer. -/
theorem row_interval {a : ℝ} {r q : ℕ} {z : ℤ}
    (ha : 0 < a) (ha' : a ≤ 3/4) (hr : 0 < r)
    (hz : |q*a-z| < 1/(16*(r:ℝ)^2)) (i l : ℕ) (hl : l < r) :
    let x := (i:ℝ)*a + l*(q*a-z)
    let k := ⌊((i:ℝ)+1)*a+1/16⌋
    (⌊((l*q+i:ℕ):ℝ)*a⌋ < ⌊((l*q+i+1:ℕ):ℝ)*a⌋ ↔ x < k ∧ (k:ℝ) ≤ x+a) := by
  intro x k
  have hmove : |(l:ℝ)*(q*a-z)| < 1/16 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
    have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have hl' : (l:ℝ) < r := by exact_mod_cast hl
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg (α:=ℝ) l))
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  rw [abs_lt] at hmove
  have h₁ : (k:ℝ)-1 < x := by
    have hlow := Int.floor_le (((i:ℝ)+1)*a+1/16)
    unfold x k; linarith
  have h₂ : x+a < (k:ℝ)+1 := by
    have htop := Int.lt_floor_add_one (((i:ℝ)+1)*a+1/16)
    unfold x k; linarith
  let v := (l:ℤ)*z
  have ev : ((l*q+i:ℕ):ℝ)*a = x+v := by unfold x v; push_cast; ring
  have ew : ((l*q+i+1:ℕ):ℝ)*a = x+a+v := by unfold x v; push_cast; ring
  rw [ev,ew,Int.floor_add_intCast,Int.floor_add_intCast,add_lt_add_iff_right]
  constructor
  · intro h
    have hu : ⌊x+a⌋ < k+1 := Int.floor_lt.mpr (by push_cast;exact h₂)
    have hd : k-1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast;exact h₁.le)
    exact ⟨Int.floor_lt.mp (by omega),Int.le_floor.mp (by omega)⟩
  · rintro ⟨h3,h4⟩
    exact (Int.floor_lt.mpr h3).trans_le (Int.le_floor.mpr h4)


theorem rounded {a : ℝ} {q r : ℕ} (hr : 0 < r)
    (h : ∃ z : ℤ, |q*a-z| < 1/(16*(r:ℝ)^2)) :
    |q*a - ⌊q*a+1/2⌋| < 1/(16*(r:ℝ)^2) := by
  obtain ⟨z,hz⟩ := h
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : 1/(16*(r:ℝ)^2) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h' := abs_lt.mp (hz.trans he)
  have hf : ⌊q*a+1/2⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rwa [hf]

theorem col_count {a b : ℝ} {q r : ℕ} (hr : 0 < r)
    (ha : 0 < a) (ha' : a ≤ 3/4) (hb : 0 < b) (hb' : b ≤ 3/4)
    (h1 : ∃ h : ℤ, |q*a-h| < 1/(16*(r:ℝ)^2))
    (h2 : ∃ h : ℤ, |q*b-h| < 1/(16*(r:ℝ)^2)) (i : ℕ) :
    let hit := fun i : ℕ => ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
    let u := fun i : ℕ => if hit i then (1:ℝ) else 0
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    (L i:ℝ)-r*u i = ∑ l ∈ range r, (u (l*q+i)-u i) := by
  intro hit u ok L
  have eqn : (range r).filter (fun l => ok a i l ∧ ok b i l) =
      (range r).filter (fun l => hit (l*q+i)) := by
    ext l
    simp only [mem_filter]
    refine and_congr_right fun hl => ?_
    exact (and_congr (row_interval ha ha' hr (rounded hr h1) i l (mem_range.mp hl))
      (row_interval hb hb' hr (rounded hr h2) i l (mem_range.mp hl))).symm
  unfold L
  rw [eqn,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hh := sum_filter (s:=range r) (fun l => hit (l*q+i)) (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact congrArg (fun x => x-r*u i) hh


/- Only the two narrow strips matter. The ordinary discrepancy at length
r*q accounts for all remaining columns. -/
set_option maxHeartbeats 950000 in
theorem compare_return (K : ℝ) (hk : 0 ≤ K) (r : ℕ) (hr : 0 < r) :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let u := fun i : ℕ => if hit i then (1:ℝ) else 0
  let A := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(u i-u (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*u i))
  (∀ n : ℕ, n ≤ 256*r^5 → |(∑ i ∈ range n, u i) - n*(1/√6)| ≤ r*K) →
    ∃ q ≥ r, |A r - 4*r*(∑ n ∈ range q, ((Nat.count hit n:ℝ)-n*(1/√6)))| ≤ 2*q*r*K := by
  intro a b hit u A hbnd
  let e : ℝ := 1/(16*(r:ℝ)^2)
  let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
  let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
  let E := (range q).filter (fun i =>
    (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
  let ok := fun (t : ℝ) (i l : ℕ) =>
    let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
    let k := ⌊((i:ℝ)+1)*t+1/16⌋
    x < k ∧ (k:ℝ) ≤ x+t
  let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : a ≤ 3/4 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb' : b ≤ 3/4 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hq : r^2 < q ∧ q ≤ (16*r^2)*(16*r^2) ∧ 0 < q ∧
      (∃ z : ℤ, |q*a-z| < e) ∧ (∃ z : ℤ, |q*b-z| < e) := first_return r hr
  obtain ⟨hqr,hql,hq0,hqa,hqb⟩ := hq
  refine ⟨q,by nlinarith,?_⟩
  have hskip : ∀ i < q, i ∉ E →
      (hit i ↔ hit (q-1-i)) ∧ (∀ l < r, hit (l*q+i) ↔ hit i) := by
    intro i hi he
    have hsafe := mt (fun h => mem_filter.mpr ⟨mem_range.mpr hi,h⟩ : _ → i ∈ E) he
    obtain ⟨h1,h2⟩ := not_or.mp hsafe
    obtain ⟨m1,t1⟩ := aligned hr hi hqa h1
    obtain ⟨m2,t2⟩ := aligned hr hi hqb h2
    exact ⟨and_congr m1 m2,fun l hl => and_congr (t1 l hl) (t2 l hl)⟩
  have formula : A r = 4*r*(∑ n ∈ range q, ((Nat.count hit n:ℝ)-n*(1/√6))) -
        2*((q:ℝ)-1)*((Nat.count hit (r*q):ℝ)-(r*q:ℕ)*(1/√6)) := by
    apply Eq.trans _ (sparse_formula hit r q (1/√6) E (filter_subset _ _) hskip)
    change (∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(u i-u (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*u i))) = _
    refine sum_congr rfl fun i _ => ?_
    have hi : (L i:ℝ)-r*u i = ∑ l ∈ range r, (u (l*q+i)-u i) :=
      col_count hr ha ha' hb hb' hqa hqb i
    rw [hi]
  have hn : r*q ≤ 256*r^5 := by
    exact (Nat.mul_le_mul_left r hql).trans (by apply le_of_eq;ring)
  have err : |(Nat.count hit (r*q):ℝ)-(r*q:ℕ)*(1/√6)| ≤ r*K := by
    rw [count_sum]
    exact hbnd _ hn
  rw [formula, sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  have hpos : (1:ℝ) ≤ q := by exact_mod_cast hq0
  rw [abs_of_nonneg (by linarith : 0 ≤ 2*((q:ℝ)-1))]
  calc
    _ ≤ 2*((q:ℝ)-1)*(r*K) := mul_le_mul_of_nonneg_left err (by linarith)
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hk]


theorem positive_tail {F : ℕ → ℝ} {N : ℕ}
    (hp : 0 < F (N+1)) (hs : ∀ i > N, 0 < F i * F (i+1)) :
    ∀ i > N, 0 < F i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hp
  | succ i hi ih =>
    exact pos_of_mul_pos_right (hs i hi) ih.le

theorem transfer {G : ℕ → ℝ} {A : ℕ → ℝ} (K : ℝ) (hk : 0 ≤ K)
    (hc : ∀ n, G n * G (n+1) ≤ 0 → |G (n+1)| ≤ n)
    (hcorr : ∀ r : ℕ, 0 < r → ∃ q ≥ r, |A r - 4*r*G q| ≤ 2*q*r*K)
    (halt : ∀ R : ℕ, ∃ r > R, A r * A (r+1) ≤ 0) :
    ∀ N : ℕ, ∃ M > N, |G M| ≤ (M:ℝ)*(K+1) := by
  intro N
  by_contra! hb
  have same (i : ℕ) (hi : i > N) : 0 < G i * G (i+1) := by
    by_contra! h
    have hh := hb (i+1) (by omega)
    push_cast at hh
    nlinarith [hc i h,Nat.cast_nonneg (α:=ℝ) i]
  have lift (r : ℕ) (hr : N < r) :
      ∃ q > N, (0 < G q → 0 < A r) ∧ (G q < 0 → A r < 0) := by
    obtain ⟨q,hq,ht⟩ := hcorr r (by omega)
    obtain ⟨ht1,ht2⟩ := abs_le.mp ht
    have hn : N < q := by omega
    have hg := hb q hn
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hu : 0 ≤ (q:ℝ)*r*K := by positivity
    refine ⟨q, hn,?_,?_⟩
    · intro h
      rw [abs_of_pos h] at hg
      nlinarith [mul_lt_mul_of_pos_left hg hr0, mul_pos hq0 hr0]
    · intro h
      rw [abs_of_neg h] at hg
      nlinarith [mul_lt_mul_of_pos_left hg hr0, mul_pos hq0 hr0]
  obtain ⟨r,hr,ha⟩ := halt N
  obtain ⟨i,hi,hi1,hi2⟩ := lift r hr
  obtain ⟨j,hj,hj1,hj2⟩ := lift (r+1) (by omega)
  have hne : G (N+1) ≠ 0 := (mul_ne_zero_iff.mp (same (N+1) (by omega)).ne').1
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have hn := positive_tail (F:=fun n => -G n) (N:=N) (neg_pos.mpr hneg)
      (by intro k h; simpa using same k h)
    exact not_lt_of_ge ha (mul_pos_of_neg_of_neg (hi2 (neg_pos.mp (hn i hi))) (hj2 (neg_pos.mp (hn j hj))))
  · have hp := positive_tail hpos same
    exact not_lt_of_ge ha (mul_pos (hi1 (hp i hi)) (hj1 (hp j hj)))


theorem common_eq :
    (fun i => InBeatty (√2) i ∧ InBeatty (√3) i) =
    (fun i : ℕ => (⌊i*(1/√2)⌋ < ⌊(i+1:ℕ)*(1/√2)⌋) ∧
                  (⌊i*(1/√3)⌋ < ⌊(i+1:ℕ)*(1/√3)⌋)) := by
  have ha : Irrational (√2) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel))
  have hb : Irrational (√3) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel))
  funext i
  apply propext
  rw [OMA.R_oeis_a346308_R2.event_iff (by positivity) ha,
    OMA.R_oeis_a346308_R2.event_iff (by positivity) hb]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2.H3 := by
  intro h1 h2
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let u := fun i : ℕ => if hit i then (1:ℝ) else 0
  let A := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℝ)*((q:ℝ)-1-2*i)*(u i-u (q-1-i)) -
      2*((q:ℝ)-1)*((L i:ℝ)-r*u i))
  let v := fun i : ℕ => if hit i then (1:ℤ) else 0
  let Z := fun r : ℕ =>
    let e : ℝ := 1/(16*(r:ℝ)^2)
    let q := sInf {j : ℕ | 0 < j ∧ (∃ h : ℤ, |j*a-h| < e) ∧ (∃ k : ℤ, |j*b-k| < e)}
    let edge := fun (t : ℝ) (i : ℕ) => ∃ z : ℤ, |i*t-z| < 1/(16*(r:ℝ))
    let E := (range q).filter (fun i =>
      (edge a i ∨ edge a (i+1)) ∨ (edge b i ∨ edge b (i+1)))
    let ok := fun (t : ℝ) (i l : ℕ) =>
      let x := i*t + l*(q*t - ⌊q*t+1/2⌋)
      let k := ⌊((i:ℝ)+1)*t+1/16⌋
      x < k ∧ (k:ℝ) ≤ x+t
    let L := fun i => ((range r).filter (fun l => ok a i l ∧ ok b i l)).card
    ∑ i ∈ E, ((r:ℤ)*((q:ℤ)-1-2*i)*(v i-v (q-1-i)) -
      2*((q:ℤ)-1)*((L i:ℤ)-r*v i))
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 0 < r → ∀ n : ℕ, n ≤ 256*r^5 →
    |(∑ i ∈ range n, u i) - n*(1/√6)| ≤ r*K at h1
  change ∀ R : ℕ, ∃ r > R, Z r * Z (r+1) ≤ 0 at h2
  have cast (r : ℕ) : (Z r:ℝ) = A r := by
    unfold Z A
    dsimp only
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [u,v]
  have alt : ∀ R : ℕ, ∃ r > R, A r * A (r+1) ≤ 0 := by
    intro R
    obtain ⟨r,hr,hz⟩ := h2 R
    exact ⟨r,hr,by rw [← cast, ← cast];exact_mod_cast hz⟩
  obtain ⟨K,hK,h⟩ := h1
  let g := fun n : ℕ => (Nat.count hit n:ℝ) - n*(1/√6)
  let G := fun q : ℕ => ∑ n ∈ range q, g n
  have hc : ∀ n, G n * G (n+1) ≤ 0 → |G (n+1)| ≤ n :=
    fun n => at_crossing (g:=g) (bound_count hit) n
  have hr : ∀ r : ℕ, 0 < r → ∃ q ≥ r, |A r - 4*r*G q| ≤ 2*q*r*K :=
    fun r he => compare_return K hK r he (h r he)
  have hf := transfer K hK hc hr alt
  let actual := fun i => InBeatty (√2) i ∧ InBeatty (√3) i
  have same (n : ℕ) : Nat.count actual n = Nat.count hit n := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro _
    exact iff_of_eq (congrFun common_eq i)
  refine ⟨K+1, ?_⟩
  change ∀ N : ℕ, ∃ M > N, |∑ n ∈ range M, ((Nat.count actual n:ℝ)-n*(1/√6))| ≤ (M:ℝ)*(K+1)
  simp_rw [same]
  exact hf

end OMA.R_oeis_a346308_R2_H3_R1
