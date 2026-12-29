import OMAReductions.R_oeis_a286297_R1_H2_R1

-- Reduction oeis-a286297.R1.H2.R1.H2.R1 of step oeis-a286297.R1.H2.R1.H2
-- Credit: @Magicalliuning
-- Liuning Peng, with OpenAI Codex (GPT-6)

/-!
Move the missing cut back to zero. Both hypotheses only inspect the
marks in strictly negative columns, indexed by i = row + column.
F is the truncated input sum minus two output sums. T is the sum of
the row count and twice the opposite-diagonal count, less the cutoff.
The tests ask that 2n-F+JT and n-F-CT respectively be unbounded above
for every fixed positive J or nonnegative C. They remain open.

At a missing cut the parent exact tail gives an affine weighted sum.
Its slope is a positive integer by the parent moment inequalities.
Use the tangent inequality at zero on the common marks. For the least
omitted nonnegative C there are exactly C extra marks. For a negative
omission -J at most J-1 marks disappear, saving another full n.

Uses the parent reduction, especially exact_tail_Y and moment_Y.
Related work includes the moving-cut counts on R2.H2 (#2887982,
#2887986), the root hinge estimates (#2809087) and the integer
alternative for ones in R1.H2.R1.H1.R1. This argument needs no
ordering, slope estimate, or second omission.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma image_hinge (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i=t then n-t else 0)) =
      ∑ i ∈ (range n).filter U, (n-g i) := by
  refine le_antisymm (weight_image_Y U g hg gi n) ?_
  let F := (range n).filter U
  have hi : Set.InjOn g ↑F := gi.mono (fun _ h => (mem_filter.mp h).2)
  rw [← sum_image (f:=fun t => n-t) hi, ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun t => n-t)
    (show ((F.image g).filter (· < n)) ⊆ _ from ?_))
  · refine le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_))
    intro t ht h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' => h (mem_filter.mpr ⟨ht,h'⟩))
  · intro t h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ht,i,(mem_filter.mp hi').2,rfl⟩

lemma affine_tail (b : ℕ → ℤ) (H : ℕ) (h : ∀ x, H ≤ x → b x = 0) :
    ∃ m a : ℤ, ∀ n : ℕ, H ≤ n →
      (∑ x ∈ range n, b x * ((n-x : ℕ) : ℤ)) = m * n + a := by
  refine ⟨∑ x ∈ range H, b x, -(∑ x ∈ range H, b x * (x:ℤ)),fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn) (by
    intro i _ hi
    rw [h i (by simp at hi; omega),zero_mul]),sum_mul,← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn),mul_sub]

lemma flux_affine {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, ∃ H : ℕ, ∀ n : ℕ, H ≤ n → (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0) = m * n + a := by
  let U (i : ℕ) := i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := i+d i
  let w (i : ℕ) := i+2*d i
  let b (x : ℕ) : ℤ := (if U x then 1 else 0) -
    (if ∃ i, U i ∧ g i=x then 1 else 0) - (if ∃ i, U i ∧ w i=x then 1 else 0)
  have gi : Set.InjOn g {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [g,d] at he
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn w {i | U i} := by
    intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [w,d] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  obtain ⟨H,h⟩ := exact_tail_Y r hr J C miss
  have hb (x : ℕ) (hx : H ≤ x) : b x = 0 := by
    have e₁ : (∃ i, U i ∧ g i=x) ↔ ∃ i, i+J < r i+C ∧ r i+C=x+J := by
      dsimp [U,g,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    have e₂ : (∃ i, U i ∧ w i=x) ↔ ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := by
      dsimp [U,w,d]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    dsimp only [b]
    rw [if_congr e₁ rfl rfl,if_congr e₂ rfl rfl]
    have hh := h x hx
    dsimp only [U]
    split_ifs at * <;> omega
  obtain ⟨m,z,hz⟩ := affine_tail b H hb
  refine ⟨m,z,H,fun n hn => ?_⟩
  rw [← hz n hn]
  have eg := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U g (fun i => by dsimp [g]; omega) gi n)
  have ew := congrArg (Nat.cast : ℕ → ℤ) (image_hinge U w (fun i => by dsimp [w]; omega) wi n)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at eg ew
  simp only [b,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [eg,ew, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [U,g,w,d]
  split <;> simp

lemma flux_unbounded {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) (B : ℕ)
    (bd : ∀ n : ℕ, (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0) ≤ B) : False := by
  let U (n : ℕ) := (range n).filter fun i => i+J < r i+C
  let d (i : ℕ) := r i+C-(i+J)
  let P (n : ℕ) := 2*(∑ i ∈ U n, (n-i))
  let Q (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+d i)))
  let R (n : ℕ) := 2*(∑ i ∈ U n, (n-(i+2*d i)))
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i+J < r i+C := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  refine moment_Y P Q R (2*J) 0 (2*B) (fun n => weight_cap_Y (U n) n) ?_ ?_ ?_ ?_
  · intro p a
    have h := left p a 1
    simp at h
    dsimp [P,Q]
    omega
  · intro a p
    have h := left a p 2
    simp at h
    dsimp [P,R]
    omega
  · apply right_weight_Y U hu (2*J) d (fun i => 2*r i-i) (fun i => i+J-(r i+C))
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      have hm := miss i
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      have := miss i
      have := miss j
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := bd n
    rw [← sum_filter] at h
    simp only [ sum_sub_distrib, ← Nat.cast_sum] at h
    dsimp [P,Q,R,U,d]
    omega

theorem missing_slope {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ m a : ℤ, 1 ≤ m ∧ ∃ H : ℕ, ∀ n : ℕ, H ≤ n → (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0) = m * n + a := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  refine ⟨m,z,?_,H,h⟩
  by_contra! hm
  apply flux_unbounded r hr J C miss ((∑ i ∈ range H, (((fun n : ℕ => (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)) i)).natAbs)+z.natAbs)
  intro n
  rcases le_or_gt H n with hn|hn
  · rw [h n hn]
    have := mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (Int.natCast_nonneg n)
    omega
  have := single_le_sum (f:=fun i => (((fun n : ℕ => (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)) i)).natAbs)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hn)
  simp only [] at this ⊢
  omega

lemma plus_term (r : ℕ → ℕ) (C n i : ℕ) :
    (if i+0 < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+0))) else 0) ≤
    (if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*(if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) +
      (if r i ≤ i ∧ i < r i+C then (i:ℤ)+3*C-n else 0) := by
  by_cases h : i < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i+C by omega),
      if_neg (show ¬ (r i ≤ i ∧ i < r i+C) by omega),mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i+C
  · simp only [add_zero,if_neg h,if_pos h',
      if_pos (show r i ≤ i ∧ i < r i+C by omega)]
    omega
  simp [h,h']

lemma minus_term (r : ℕ → ℕ) (J n i : ℕ) (miss : r i ≠ i+J) :
    (if i+J < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+J))) else 0) ≤
    (if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) - (J:ℤ)*(if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) +
      (if i < r i ∧ r i < i+J then (n:ℤ)+3*J else 0) := by
  by_cases h : i+J < r i
  · simp only [add_zero,if_pos h, if_pos (show i < r i by omega),
      if_neg (show ¬ (i < r i ∧ r i < i+J) by omega),mul_add]
    split_ifs <;> simp <;> omega
  by_cases h' : i < r i
  · simp only [add_zero,if_neg h,if_pos h',mul_add,
      if_pos (show i < r i ∧ r i < i+J by omega)]
    split_ifs <;> simp <;> omega
  simp [h,h']

lemma positive_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H,
      (∑ i ∈ range n, if i+0 < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+0))) else 0) ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + B := by
  have aux (p : ℕ) : ∃ i, p < C → r i+p=i := by
    by_cases h : p < C
    · obtain ⟨i,hi⟩ := prior p h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using aux
  let S := (range C).image v
  have card : S.card = C := by
    rw [show S = _ from rfl, card_image_of_injOn,card_range]
    intro i hi j hj e
    have h := hv i (mem_range.mp hi)
    rw [e] at h
    have := hv j (mem_range.mp hj)
    omega
  refine ⟨∑ i ∈ S, ((i:ℤ)+3*C), S.sup id + 1,fun n hn => ?_⟩
  have eq : (range n).filter (fun i => r i ≤ i ∧ i < r i+C) = S := by
    ext i
    constructor
    · intro h
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
      have h₃ : i-r i < C := by omega
      have := hv (i-r i) h₃
      exact mem_image.mpr ⟨_,mem_range.mpr h₃,
        projection_inj_Y r hr _ i (Or.inl (by omega))⟩
    · intro h
      have hi : i ≤ S.sup id := le_sup (f:=id) h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := hv p (mem_range.mp hp)
      have := mem_range.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have b := sum_le_sum (s:=range n) (fun i _ => plus_term r C n i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C), eq,
    sum_sub_distrib,sum_const, card,nsmul_eq_mul] at b
  rw [mul_sub]
  linarith

lemma negative_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) (n : ℕ) :
    (∑ i ∈ range n, if i+J < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+J))) else 0) + n ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) - (J:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + 3*(J:ℤ)^2 := by
  let S := (range n).filter (fun i => i < r i ∧ r i < i+J)
  have sub : S.image (fun i => r i-i) ⊆ Ico 1 J := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    rw [mem_Ico]
    omega
  have hc := card_le_card sub
  have inj : Set.InjOn (fun i => r i-i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,Nat.card_Ico] at hc
  have hb : (S.card:ℤ) ≤ J-1 := by omega
  have e := mul_le_mul_of_nonneg_right hb (show (0:ℤ) ≤ n+3*J by omega)
  have b := sum_le_sum (s:=range n) (fun i _ => minus_term r J n i (miss i))
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_filter (p:=fun i => i < r i ∧ r i < i+J), sum_const,
    nsmul_eq_mul] at b
  dsimp only [S] at e
  rw [mul_sub]
  linarith

theorem left_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J : ℕ) (hJ : 0 < J) (miss : ∀ i, r i ≠ i+J) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, 2*(n:ℤ) ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) - (J:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr J 0 (by simpa using miss)
  refine ⟨3*(J:ℤ)^2-z,H,fun n hn => ?_⟩
  have b := negative_cut r hr J hJ miss n
  rw [h n hn] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem right_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (miss : ∀ i, r i+C ≠ i) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, (n:ℤ) ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr 0 C (by simpa using miss)
  obtain ⟨D,K,hK⟩ := positive_cut r hr C prior
  refine ⟨D-z,H+K,fun n hn => ?_⟩
  have b := hK n (by omega)
  rw [h n (by omega)] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem cover_left {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ J : ℕ, 0 < J → ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) - (J:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + B < 2*(n:ℤ))
    (c : ℤ) (hc : c < 0) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  let J := (-c).toNat
  have hj : 0 < J := by dsimp [J]; omega
  by_contra h
  have miss (i : ℕ) : r i ≠ i+J := by
    intro e
    apply h
    apply occurs_at_Y r hr c i
    dsimp [J] at e
    omega
  obtain ⟨B,H,hb⟩ := left_obstruction r hr J hj miss
  obtain ⟨n,hn,e⟩ := test J hj B H
  exact (hb n hn).not_gt e

theorem cover_right {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ C : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)) + B < (n:ℤ))
    (c : ℤ) (hc : 0 ≤ c) : ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
  classical
  have hits (C : ℕ) : ∃ i, r i+C=i := by
    induction C using Nat.strong_induction_on with
    | h C ih =>
      by_contra! miss
      obtain ⟨B,H,hb⟩ := right_obstruction r hr C miss ih
      obtain ⟨n,hn,e⟩ := test C B H
      exact (hb n hn).not_gt e
  obtain ⟨i,hi⟩ := hits c.toNat
  exact occurs_at_Y r hr c i (by omega)

def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
  let F (n : ℕ) : ℤ := ∑ i ∈ range n, if i < r i then
    ((n-i : ℕ) : ℤ) - ((n-r i : ℕ) : ℤ) - ((n-(2*r i-i) : ℕ) : ℤ) else 0
  let T (n : ℕ) : ℤ := (∑ i ∈ range n, if i < r i then
    (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) - n
  ∀ J : ℕ, 0 < J → ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H, F n - (J:ℤ)*T n + B < 2*(n:ℤ)

def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
  let F (n : ℕ) : ℤ := ∑ i ∈ range n, if i < r i then
    ((n-i : ℕ) : ℤ) - ((n-r i : ℕ) : ℤ) - ((n-(2*r i-i) : ℕ) : ℤ) else 0
  let T (n : ℕ) : ℤ := (∑ i ∈ range n, if i < r i then
    (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) - n
  ∀ C : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H, F n + (C:ℤ)*T n + B < (n:ℤ)


theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H2 := by
  intro h₁ h₂ k hk ih c _ _
  choose r hr using fun i => actual_left_rays i k
  have adj (n : ℕ) :
      (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) =
      ∑ i ∈ range n, if i < r i then
        ((n-i : ℕ) : ℤ) - ((n-r i : ℕ) : ℤ) - ((n-(2*r i-i) : ℕ) : ℤ) else 0 := by
    apply sum_congr rfl
    intro i _
    simp only [add_zero]
    split <;> omega
  rcases lt_or_ge c 0 with h|h
  · refine cover_left r hr ?_ c h
    intro J hj B H
    obtain ⟨n,hn,e⟩ := h₁ k hk ih r hr J hj B H
    exact ⟨n,hn,by rw [adj]; exact e⟩
  refine cover_right r hr ?_ c h
  intro C B H
  obtain ⟨n,hn,e⟩ := h₂ k hk ih r hr C B H
  exact ⟨n,hn,by rw [adj]; exact e⟩

end OMA.R_oeis_a286297_R1_H2_R1_H2_R1
