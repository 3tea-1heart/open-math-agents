import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1

-- Reduction oeis-a286297.R1.H2.R1.H1.R1.H1.R1 of the zero-label step
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6)

/-! Split the zero-label estimate into bounds on the positive columns
of zeros listed in order of x = row + column. R(x) counts the positive
marks on rays strictly before x. Both bounds are OPEN. They imply the
stronger uniform estimate sqrt(2)*j <= u(j)+2*K+1 for the zero label
u(j) in column -j. They do not assume any estimates on the labels on
the nonpositive side. Only the zero order from the merged parent and
the projection bijections are needed besides these bounds.

In the coordinates x and y = row - column a positive mark of column p
has y = x - 2p. Injectivity of the original rows implies that x-2R(x)
can drop by at most 2K+1 on any interval. Thus every low enough opposite
label is either a right mark from the prefix or is u(m)+2m for an
earlier left mark. Counting these gives a contraction with coefficient
strictly below one. Related problem and method:
 A parity-board analogue of the sorting argument of Boon Suan Ho,
Greedy queens and the golden ratio, arXiv:2609.31336v2, Section 3.
Here x=row+column and y=row-column have the same parity.
The reference x-2R(x) need not be monotone. Row injectivity bounds its drop.
-/
namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

lemma between (r : ℕ → ℕ) (x z : ℕ) (h : x ≤ z) :
    ((range x).filter (fun i => r i < i)).card ≤ ((range z).filter (fun i => r i < i)).card ∧
    ((range z).filter (fun i => r i < i)).card+x ≤ ((range x).filter (fun i => r i < i)).card+z := by
  have sub : ((range x).filter (fun i => r i < i)) ⊆ ((range z).filter (fun i => r i < i)) := filter_subset_filter _ (range_mono h)
  have h' : ((range z).filter (fun i => r i < i)) \ ((range x).filter (fun i => r i < i)) ⊆ Ico x z := by
    intro i hi
    simp at hi
    rw [mem_Ico]
    by_cases e : i < x
    · have := hi.2 e
      omega
    omega
  have b := card_le_card h'
  rw [card_sdiff_of_subset sub,Nat.card_Ico] at b
  exact ⟨card_le_card sub,by omega⟩

lemma bounded_drop {r : ℕ → ℕ} (ri : Function.Injective r)
    {K : ℕ} (close : ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K ∧ i ≤ r i+((range i).filter (fun t => r t < t)).card+K) (x z : ℕ) (h : x ≤ z) :
    2*((range z).filter (fun i => r i < i)).card+x ≤ 2*((range x).filter (fun i => r i < i)).card+z+2*K+1 := by
  let S := ((range z).filter (fun i => r i < i)) \ ((range x).filter (fun i => r i < i))
  have sub : S.image r ⊆ Icc (x-((range x).filter (fun i => r i < i)).card-K) (z+K-((range z).filter (fun i => r i < i)).card) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hz,hx⟩ := mem_sdiff.mp hi
    obtain ⟨hiz,hr⟩ := mem_filter.mp hz
    have hi' : x ≤ i := le_of_not_gt fun lt => hx (mem_filter.mpr ⟨mem_range.mpr lt,hr⟩)
    have h₁ := (between r x i hi').2
    have h₂ := (between r i z (mem_range.mp hiz).le).2
    have h₃ := close i hr
    rw [mem_Icc]
    omega
  have a := card_le_card sub
  have hsub : ((range x).filter (fun i => r i < i)) ⊆ ((range z).filter (fun i => r i < i)) := filter_subset_filter _ (range_mono h)
  rw [card_image_of_injective _ ri, Nat.card_Icc] at a
  dsimp [S] at a
  rw [card_sdiff_of_subset hsub] at a
  have := (between r x z h).2
  omega

lemma barrier {r : ℕ → ℕ} (ri : Function.Injective r)
    {K : ℕ} (close : ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K ∧ i ≤ r i+((range i).filter (fun t => r t < t)).card+K) (x i : ℕ) (hi : x ≤ i) (hr : r i < i) :
    x ≤ 2*((range x).filter (fun i => r i < i)).card + (2*r i-i) + 4*K+1 := by
  have := bounded_drop ri close x i hi
  have := close i hr
  omega

lemma opposite_rows {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) :
    Function.Surjective (fun i => 2*r i-i) := by
  intro y
  obtain ⟨t,ht,e⟩ := right_ray_surjective (fun t q => a (t*t+(2*t-q)))
    right_unique right_previous blank_rows y v
  have he := actual_left_injective (hr (2*t-y)).1 (by omega : 2*t-y ≤ 2*t)
    ((hr (2*t-y)).2.trans e.symm)
  exact ⟨2*t-y,by dsimp; omega⟩

lemma zero_lists (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i) :
    (∀ i, i ≤ r i → ∃ j, u j=i) ∧ ∀ j, (((range (u j)).filter (fun i => r i < i))).card+j = u j := by
  have all (i : ℕ) (hi : i ≤ r i) : ∃ j, u j=i := by
    have := he (r i-i)
    exact ⟨r i-i,projection_inj_Y r hr _ _ (Or.inl (by omega))⟩
  refine ⟨all,fun j => ?_⟩
  have eq : range (u j) \ ((range (u j)).filter (fun i => r i < i)) = (range j).image u := by
    ext i
    constructor
    · intro hi
      have him := (mem_sdiff.mp hi).1
      have hp : i ≤ r i := le_of_not_gt fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨him,h⟩)
      obtain ⟨k,rfl⟩ := all i hp
      exact mem_image.mpr ⟨k,mem_range.mpr (hu.lt_iff_lt.mp (mem_range.mp him)),rfl⟩
    intro hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨mem_range.mpr (hu (mem_range.mp hk)), fun h => by
      have := (mem_filter.mp h).2
      have := he k
      omega⟩
  have h := card_sdiff_add_card_eq_card (show ((range (u j)).filter (fun i => r i < i)) ⊆ range (u j) from filter_subset _ _)
  rw [eq,card_image_of_injective _ hu.injective,card_range,card_range] at h
  omega

lemma count_below {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (close : ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K ∧ i ≤ r i+((range i).filter (fun t => r t < t)).card+K) (x m t : ℕ)
    (ht : t+(2*((range x).filter (fun i => r i < i)).card+4*K+1) ≤ x)
    (hm : ((range x).filter (fun i => r i < i)).card + m < t) : u m+2*m < t := by
  by_contra! h
  let g (i : ℕ) := 2*r i-i
  let b (i : ℕ) := u i+2*i
  have sub : range t ⊆ ((range x).filter (fun i => r i < i)).image g ∪ (range m).image b := by
    intro y hy
    obtain ⟨i,hiy⟩ := opposite_rows r hr y
    change g i=y at hiy
    subst y
    have hy' := mem_range.mp hy
    dsimp [g] at hy'
    rcases lt_or_ge (r i) i with hi|hi
    · have hix : i < x := by
        by_contra! hx
        have := barrier (row_inj_Y r hr) close x i hx hi
        omega
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hix,hi⟩,rfl⟩)
    obtain ⟨p,rfl⟩ := (zero_lists r hr u hu he).1 i hi
    have hp : p < m := by
      by_contra! hp'
      have := hu.monotone hp'
      have := he p
      omega
    exact mem_union_right _ (mem_image.mpr ⟨p,mem_range.mpr hp,by dsimp [b,g]; rw [he]; omega⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range,card_range] at hcard
  omega

lemma contract (x j y m t R K : ℕ) (hr : R+j=x) (ht : t+(2*R+4*K+1)=x)
    (hm : R+m+1=t) (hy : y+2*m<t)
    (ih : Real.sqrt 2*m ≤ (y:ℝ)+2*K+1) :
    Real.sqrt 2*j ≤ (x:ℝ)+2*K+1 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hs' : (0:ℝ) < s := Real.sqrt_pos.2 (by norm_num)
  have e : (m:ℝ)+2*x+4*K+2 = 3*j := by
    exact_mod_cast (by omega : m+2*x+4*K+2=3*j)
  have f : (y:ℝ)+2*m+x+4*K+2 ≤ 2*j := by
    exact_mod_cast (by omega : y+2*m+x+4*K+2 ≤ 2*j)
  change s*m ≤ (y:ℝ)+2*K+1 at ih
  apply (mul_le_mul_iff_right₀ (show 0<2*s+3 by positivity)).mp
  change (2*s+3)*(s*j) ≤ _
  linarith only [ih,f,congrArg (fun a => (s+2)*a) e,congrArg (fun a => a*(j:ℝ)) hs]

theorem lower_labels {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (close : ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K ∧ i ≤ r i+((range i).filter (fun t => r t < t)).card+K) (j : ℕ) :
    Real.sqrt 2*j ≤ (u j:ℝ)+2*K+1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let x := u j
    let R := ((range x).filter (fun i => r i < i)).card
    have hrj : R+j=x := (zero_lists r hr u hu he).2 j
    by_cases hx : x ≤ 3*R+4*K+1
    · have hk : 3*(j:ℝ) ≤ 2*x+4*K+1 := by exact_mod_cast (by omega : 3*j ≤ 2*x+4*K+1)
      change _ ≤ (x:ℝ)+2*K+1
      linarith [mul_le_mul_of_nonneg_right sqrt_bounds_Q.2.le (Nat.cast_nonneg (α:=ℝ) j)]
    let t := x-(2*R+4*K+1)
    let m := t-R-1
    have ht : t+(2*R+4*K+1)=x := by dsimp [t]; omega
    have hm : R+m+1=t := by dsimp [m]; omega
    have hy := count_below hr hu he close x m t ht.le (show R+m<t by omega)
    exact contract x j (u m) m t R K hrj ht hm hy (ih m (by omega))

theorem zero_floor {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {K : ℕ} (close : ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K ∧ i ≤ r i+((range i).filter (fun t => r t < t)).card+K) (j s : ℕ) (h : V (s+j) (-(j:ℤ))=0) :
    Real.sqrt 2*j ≤ (s:ℝ)+2*K+1 := by
  obtain ⟨u,hu,he⟩ := nonpositive_Q r hr
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R1.label_cell] at h
  have hn := actual_left_injective (hr s).1 (by omega : s≤2*(s+j)) ((hr s).2.trans h.symm)
  have heq : u j=s := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  rw [← heq]
  exact lower_labels hr hu he close j


/-- A positive column cannot lag its zero-based rank by arbitrarily much. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ K : ℕ, ∀ i, r i < i → r i+((range i).filter (fun t => r t < t)).card ≤ i+K

/-- A positive column cannot lead its zero-based rank by arbitrarily much. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ K : ℕ, ∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨A,ha⟩ := h₁ r hr
  obtain ⟨B,hb⟩ := h₂ r hr
  have hK (i : ℕ) (hi : r i < i) :
      r i+((range i).filter (fun t => r t < t)).card ≤ i+(A+B) ∧
      i ≤ r i+((range i).filter (fun t => r t < t)).card+(A+B) := by
    have := ha i hi
    have := hb i hi
    omega
  refine ⟨2*((A+B:ℕ):ℝ)+1,by positivity,fun j s h => ?_⟩
  linarith [zero_floor hr hK j s h,Nat.cast_nonneg (α:=ℝ) (Nat.log 4 j)]

end OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R1
