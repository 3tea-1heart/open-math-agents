import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1

/-!
# Preserving all three-type comparisons by small integers

The comparison rows lie in a box with hexagonal two-coordinate projections.
Give strict comparisons unit right sides and ties zero right sides. A feasible
point with the most tight rows has three independent tight rows. Clear the
determinant by a signed sum of cross products.
-/
-- Credit: @PythonProgrammer77
-- Source: the vertex and minor argument outlined by @iKzN in the parent reduction.

open Finset
namespace BundleOrder

abbrev Row := Fin 3 → ℤ
abbrev Vec := Fin 3 → ℝ

noncomputable def dot (a : Row) (v : Vec) : ℝ := ∑ i, (a i : ℝ)*v i

def Shape (B : ℕ) (a : Row) : Prop :=
  (∀ i, |a i| ≤ B) ∧ ∀ i j, i ≠ j → |a i + a j| ≤ B

noncomputable def rows (B : ℕ) (v : Vec) : Finset Row := by
  classical
  exact (Icc (fun _ => -(B : ℤ)) (fun _ => (B : ℤ))).filter fun a =>
    Shape B a ∧ 0 ≤ dot a v

lemma inRows {B : ℕ} {v : Vec} {a : Row} :
    a ∈ rows B v ↔ Shape B a ∧ 0 ≤ dot a v := by
  classical
  rw [rows,mem_filter,mem_Icc]
  exact ⟨And.right,fun h =>
    ⟨⟨fun i => (abs_le.mp (h.1.1 i)).1, fun i => (abs_le.mp (h.1.1 i)).2⟩,h⟩⟩

def axis (i : Fin 3) : Row := fun j => if j = i then 1 else 0

lemma dot_axis (i : Fin 3) (v : Vec) : dot (axis i) v = v i := by
  simp [dot,axis,ite_mul]

lemma axis_mem {B : ℕ} {v : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i) (i : Fin 3) :
    axis i ∈ rows B v := by
  apply inRows.mpr
  refine ⟨⟨?_,?_⟩,by rw [dot_axis]; exact (hv i).le⟩
  · intro j
    unfold axis
    rw [abs_le]
    split <;> omega
  · intro j k hjk
    unfold axis
    rw [abs_le]
    split <;> split <;> omega

def diff (p q : Fin 3 → ℕ) : Row := fun i => (q i : ℤ) - p i

lemma diff_shape {B : ℕ} {p q : Fin 3 → ℕ} (hp : ∑ i, p i ≤ B) (hq : ∑ i, q i ≤ B) :
    Shape B (diff p q) := by
  constructor
  · intro i
    have ep : p i ≤ B := (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hp
    have eq : q i ≤ B := (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hq
    unfold diff
    rw [abs_le]
    omega
  · intro i j hij
    have h : ({i,j} : Finset (Fin 3)) ⊆ univ := subset_univ _
    have ep := (sum_le_sum_of_subset (f := p) h).trans hp
    have eq := (sum_le_sum_of_subset (f := q) h).trans hq
    rw [sum_pair hij] at ep eq
    unfold diff
    rw [abs_le]
    omega

lemma dot_diff (p q : Fin 3 → ℕ) (v : Vec) :
    dot (diff p q) v = (∑ i, v i * (q i : ℝ)) - ∑ i, v i * (p i : ℝ) := by
  rw [dot,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [diff,Int.cast_sub,Int.cast_natCast]
  ring

lemma signs {B a b : ℤ} (h : ¬ |a| + |b| ≤ B) (hab : |a+b| ≤ B) :
    (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) := by
  rw [abs_le] at hab
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h
    omega
  · exact .inl ⟨ha,hb⟩
  · exact .inr ⟨ha,hb⟩
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h
    omega

lemma hex {B a b c d : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hab : |a+b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hcd : |c+d| ≤ B) :
    |a*d-b*c| ≤ B^2 := by
  have hB := (abs_nonneg a).trans ha
  rw [sq]
  by_cases h : |a| + |b| ≤ B
  · calc
      _ ≤ |a*d| + |b*c| := abs_sub _ _
      _ ≤ |a| * B + |b| * B := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h hB
  by_cases h' : |c| + |d| ≤ B
  · calc
      _ ≤ |a*d| + |b*c| := abs_sub _ _
      _ ≤ B * |d| + B * |c| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ ≤ _ := by rw [← mul_add, add_comm |d|]; exact mul_le_mul_of_nonneg_left h' hB
  have h1 : |a*d| ≤ B*B := by
    rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) hB
  have h2 : |b*c| ≤ B*B := by
    rw [abs_mul]
    exact mul_le_mul hb hc (abs_nonneg _) hB
  rw [abs_le] at h1 h2 ⊢
  rcases signs h hab with ⟨a',b'⟩|⟨a',b'⟩ <;>
    rcases signs h' hcd with ⟨c',d'⟩|⟨c',d'⟩
  · have := mul_nonpos_of_nonneg_of_nonpos a' d'
    have := mul_nonpos_of_nonpos_of_nonneg b' c'
    omega
  · have := mul_nonneg a' d'
    have := mul_nonneg_of_nonpos_of_nonpos b' c'
    omega
  · have := mul_nonneg_of_nonpos_of_nonpos a' d'
    have := mul_nonneg b' c'
    omega
  · have := mul_nonpos_of_nonpos_of_nonneg a' d'
    have := mul_nonpos_of_nonneg_of_nonpos b' c'
    omega

noncomputable def gap (v : Vec) (a : Row) : ℤ := if 0 < dot a v then 1 else 0

def Feasible (B : ℕ) (v x : Vec) : Prop :=
  ∀ a ∈ rows B v, (gap v a : ℝ) ≤ dot a x

noncomputable def tight (B : ℕ) (v x : Vec) :=
  (rows B v).filter fun a => dot a x = (gap v a : ℝ)

lemma feasible_pos {B : ℕ} {v x : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i)
    (hx : Feasible B v x) (i : Fin 3) : 0 < x i := by
  have h := hx _ (axis_mem hB hv i)
  simp only [gap, dot_axis, if_pos (hv i), Int.cast_one] at h
  exact zero_lt_one.trans_le h

lemma dot_move (a : Row) (x d : Vec) (t : ℝ) :
    dot a (fun i => x i + t*d i) = dot a x + t*dot a d := by
  simp only [dot,Fin.sum_univ_three]
  ring

lemma initial {B : ℕ} {v : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i) :
    ∃ x, Feasible B v x := by
  let S := (rows B v).filter fun a => 0 < dot a v
  have hS : S.Nonempty := ⟨axis 0,mem_filter.mpr ⟨axis_mem hB hv 0,
    by rw [dot_axis]; exact hv _⟩⟩
  obtain ⟨b,hb,hm⟩ := S.exists_min_image (fun a => dot a v) hS
  have hpos := (mem_filter.mp hb).2
  refine ⟨fun i => v i / dot b v, ?_⟩
  intro a ha
  have e : dot a (fun i => v i / dot b v) = dot a v / dot b v := by
    simp only [dot,← mul_div_assoc,Finset.sum_div]
  rw [e,gap]
  split
  next hp =>
    rw [Int.cast_one,le_div_iff₀ hpos,one_mul]
    exact hm a (mem_filter.mpr ⟨ha,hp⟩)
  next =>
    rw [Int.cast_zero]
    exact div_nonneg (inRows.mp ha).2 hpos.le

lemma maximal_tight {B : ℕ} {v : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i) :
    ∃ x, Feasible B v x ∧ ∀ y, Feasible B v y → (tight B v y).card ≤ (tight B v x).card := by
  classical
  let W := (rows B v).powerset.filter fun T => ∃ y, Feasible B v y ∧ tight B v y = T
  have mem (y) (hy : Feasible B v y) : tight B v y ∈ W :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), y,hy,rfl⟩
  obtain ⟨u,hu⟩ := initial hB hv
  obtain ⟨T,hT,hmax⟩ := W.exists_max_image Finset.card ⟨_,mem u hu⟩
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hT).2
  exact ⟨x,hx,fun y hy => hmax _ (mem y hy)⟩

/-- Moving in any nonconstant direction that preserves all tight rows
would hit a new boundary, because every coordinate has a lower bound. -/
lemma cannot_move {B : ℕ} {v x : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i)
    (hx : Feasible B v x)
    (hm : ∀ y, Feasible B v y → (tight B v y).card ≤ (tight B v x).card)
    {d : Vec} (hd : ∀ a ∈ tight B v x, dot a d = 0) (i : Fin 3) : 0 ≤ d i := by
  by_contra! hi
  let S := (rows B v).filter fun a => dot a d < 0
  let r (a : Row) := (dot a x - (gap v a : ℝ)) / (-dot a d)
  have hS : S.Nonempty :=
    ⟨axis i, mem_filter.mpr ⟨axis_mem hB hv i, by rwa [dot_axis]⟩⟩
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image r hS
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  have hr : 0 ≤ r b := div_nonneg (sub_nonneg.mpr (hx b hb1)) (neg_nonneg.mpr hb2.le)
  let y : Vec := fun j => x j + r b * d j
  have hy : Feasible B v y := by
    intro a ha
    rw [show dot a y = _ from dot_move a x d (r b)]
    rcases lt_or_ge (dot a d) 0 with hn|hp
    · have g := (le_div_iff₀ (neg_pos.mpr hn)).mp (hmin a (mem_filter.mpr ⟨ha,hn⟩))
      linarith
    · exact (hx a ha).trans (le_add_of_nonneg_right (mul_nonneg hr hp))
  have hs : tight B v x ⊆ tight B v y := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h₁,?_⟩
    dsimp only [y]
    rw [dot_move,hd a ha,mul_zero,add_zero,h₂]
  have ht : b ∈ tight B v y := by
    refine mem_filter.mpr ⟨hb1,?_⟩
    dsimp only [y]
    rw [dot_move]
    have g : r b * (-dot b d) = dot b x - (gap v b : ℝ) :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hb2.ne)
    linarith
  have hnt : b ∉ tight B v x := fun h => hb2.ne (hd b h)
  exact (not_lt_of_ge (hm y hy)) (card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨b,ht,hnt⟩))

def wedge (a b : Row) : Row :=
  ![a 1*b 2 - a 2*b 1, a 2*b 0 - a 0*b 2, a 0*b 1 - a 1*b 0]

noncomputable def liftRow (a : Row) : Vec := fun i => (a i : ℝ)

noncomputable def volume3 (a b c : Row) : ℝ := dot c (liftRow (wedge a b))

lemma wedge_bound {B : ℕ} {a b : Row} (ha : Shape B a) (hb : Shape B b) (i : Fin 3) :
    |wedge a b i| ≤ (B : ℤ)^2 := by
  have bound (j k : Fin 3) (h : j ≠ k) :=
    hex (ha.1 j) (ha.1 k) (ha.2 j k h) (hb.1 j) (hb.1 k) (hb.2 j k h)
  fin_cases i
  · exact bound 1 2 (by decide)
  · exact bound 2 0 (by decide)
  · exact bound 0 1 (by decide)

lemma pick_three {T : Finset Row}
    (pick : ∀ (d : Vec) (i : Fin 3), d i ≠ 0 → ∃ a ∈ T, dot a d ≠ 0) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, 0 < volume3 a b c := by
  obtain ⟨a,ha,ha0⟩ := pick ![1,0,0] 0 (by simp)
  simp [dot,Fin.sum_univ_three] at ha0
  obtain ⟨b,hb,hab⟩ := pick ![-(a 1 : ℝ),(a 0 : ℝ),0] 1 (by simpa using ha0)
  have hab' : liftRow (wedge a b) 2 ≠ 0 := by
    simp [liftRow,wedge]
    simp [dot,Fin.sum_univ_three] at hab
    intro e
    apply hab
    linarith
  obtain ⟨c,hc,hc'⟩ := pick _ 2 hab'
  rcases hc'.lt_or_gt with h|h
  · refine ⟨b,hb,a,ha,c,hc,?_⟩
    change volume3 a b c < 0 at h
    have e : volume3 b a c = -volume3 a b c := by
      simp [volume3,dot,liftRow,wedge,Fin.sum_univ_three]
      ring
    rwa [e,neg_pos]
  · exact ⟨a,ha,b,hb,c,hc,h⟩

lemma vertex {B : ℕ} {v : Vec} (hB : 1 ≤ B) (hv : ∀ i, 0 < v i) :
    ∃ x, Feasible B v x ∧ ∃ a ∈ tight B v x, ∃ b ∈ tight B v x,
      ∃ c ∈ tight B v x, 0 < volume3 a b c := by
  obtain ⟨x,hx,hm⟩ := maximal_tight hB hv
  refine ⟨x,hx,pick_three ?_⟩
  intro d i hi
  by_contra! h
  have h1 := cannot_move hB hv hx hm h i
  have h2 : 0 ≤ -d i := by
    refine cannot_move hB hv hx hm (d := fun j => -d j) ?_ i
    intro a ha
    simp only [dot,mul_neg,sum_neg_distrib]
    rw [← dot,h a ha,neg_zero]
  exact hi (le_antisymm (neg_nonneg.mp h2) h1)

noncomputable def numerator (v : Vec) (a b c : Row) : Row := fun i =>
  gap v a * wedge b c i + gap v b * wedge c a i + gap v c * wedge a b i

lemma gap_bound (v : Vec) (a : Row) (u : ℤ) : |gap v a * u| ≤ |u| := by
  unfold gap
  split <;> simp

lemma num_bound {B : ℕ} {a b c : Row} (v : Vec)
    (ha : Shape B a) (hb : Shape B b) (hc : Shape B c) (i : Fin 3) :
    |numerator v a b c i| ≤ 3 * (B : ℤ)^2 := by
  have h1 := (gap_bound v a _).trans (wedge_bound hb hc i)
  have h2 := (gap_bound v b _).trans (wedge_bound hc ha i)
  have h3 := (gap_bound v c _).trans (wedge_bound ha hb i)
  rw [abs_le] at h1 h2 h3
  rw [numerator,abs_le]
  omega

lemma num_eq {B : ℕ} {a b c : Row} {v x : Vec}
    (ha : a ∈ tight B v x) (hb : b ∈ tight B v x) (hc : c ∈ tight B v x)
    (i : Fin 3) :
    (numerator v a b c i : ℝ) = volume3 a b c * x i := by
  unfold numerator
  push_cast
  rw [← (mem_filter.mp ha).2,← (mem_filter.mp hb).2,← (mem_filter.mp hc).2]
  fin_cases i <;> simp [volume3,dot,liftRow,wedge,Fin.sum_univ_three] <;> ring

lemma compare {B : ℕ} {v x : Vec} (hx : Feasible B v x) {p q : Fin 3 → ℕ}
    (hp : ∑ i, p i ≤ B) (hq : ∑ i, q i ≤ B) :
    ((∑ i, v i * (p i : ℝ)) ≤ ∑ i, v i * (q i : ℝ)) ↔
    ((∑ i, x i * (p i : ℝ)) ≤ ∑ i, x i * (q i : ℝ)) := by
  constructor
  · intro h
    have hn : 0 ≤ dot (diff p q) v := by rw [dot_diff]; exact sub_nonneg.mpr h
    have he := hx _ (inRows.mpr ⟨diff_shape hp hq,hn⟩)
    have h0 : (0 : ℝ) ≤ (gap v (diff p q) : ℝ) := by unfold gap; split <;> norm_num
    rw [dot_diff] at he
    exact sub_nonneg.mp (h0.trans he)
  · intro h
    by_contra! h'
    have hn : 0 < dot (diff q p) v := by rw [dot_diff]; exact sub_pos.mpr h'
    have he := hx _ (inRows.mpr ⟨diff_shape hq hp,hn.le⟩)
    rw [gap,if_pos hn,Int.cast_one,dot_diff] at he
    linarith

lemma scale {x : Vec} {w : Fin 3 → ℕ} {D : ℝ} (hw : ∀ i, (w i : ℝ) = D*x i)
    (p : Fin 3 → ℕ) :
    ((∑ i, w i * p i : ℕ) : ℝ) = D * ∑ i, x i * (p i : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [hw,mul_assoc]

end BundleOrder

open BundleOrder

theorem OMA.solution : OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1.H1 := by
  intro B hB v hv
  obtain ⟨x,hx,a,ha,b,hb,c,hc,hd⟩ := vertex hB hv
  let w := fun i => (numerator v a b c i).toNat
  have pos (i : Fin 3) : 0 < numerator v a b c i := by
    have h : (0 : ℝ) < (numerator v a b c i : ℝ) := by
      rw [num_eq ha hb hc]
      exact mul_pos hd (feasible_pos hB hv hx i)
    exact_mod_cast h
  have hw (i : Fin 3) : (w i : ℝ) = volume3 a b c * x i := by
    rw [← num_eq ha hb hc]
    have e : (w i : ℤ) = numerator v a b c i := Int.toNat_of_nonneg (pos i).le
    exact_mod_cast e
  refine ⟨w,?_,?_⟩
  · intro i
    have h := num_bound v (inRows.mp (mem_filter.mp ha).1).1
      (inRows.mp (mem_filter.mp hb).1).1 (inRows.mp (mem_filter.mp hc).1).1 i
    have he := (abs_le.mp h).2
    change 0 < (numerator v a b c i).toNat ∧ (numerator v a b c i).toNat ≤ 3 * B^2
    have hp := pos i
    have h' : numerator v a b c i ≤ (↑(3 * B^2 : ℕ) : ℤ) := by push_cast; exact he
    omega
  · intro p q hp hq
    rw [BundleOrder.compare hx hp hq,← mul_le_mul_iff_right₀ hd,← scale hw p,← scale hw q]
    exact_mod_cast Iff.rfl
