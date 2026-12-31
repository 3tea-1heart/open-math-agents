import OMAReductions.R_oeis_a286297_R1_H2_R1

-- Reduction oeis-a286297.R1.H2.R1.H1.R2 of step oeis-a286297.R1.H2.R1.H1
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6)

/-!
A first-moment alternative for ones in positive columns.
All sums in the hypotheses run only over strictly negative marks of 1.
Both hypotheses are open. Neither refers to zeros, the order of the
columns by distance or any positive-column mark.

On ray i = row + column let r i be the row of the mark. At cutoff n
write P, Q, R for twice the sums of positive parts n-i, n-r(i),
n-(2r(i)-i). H1 asks for nonpositive upper linear error in P about
n^2/sqrt(2). H2 asks for upper linear error strictly above -2 in Q+R.
All that is needed is liminf (P-Q-R)/n < 2. This follows by taking
H1 at half the margin on the unbounded subsequence in H2.

At the first missing nonnegative cut C the analogous half-difference
is eventually affine with positive integer slope. Moving back to zero
by a tangent inequality gives (P-Q-R)/2 + C*T >= n-O(1), where T+n
counts the rows below n plus twice the opposite labels below n.
The affine identity also gives P-Q-R <= O(n).
From that bound alone the projection inequalities and a contraction
show that S = Q+2R satisfies S(n)=n^2+o(n^2). Support S at n and
evaluate the supporting line at m=n+T, between 0 and 3n. Then
T^2 <= S(m)-m^2-(S(n)-n^2), so the correction is sublinear.

Uses the parent exact_tail_Y, moment_Y and projection bounds.
Related work includes the alternate R1.H2.R1.H1.R1, root #2809087,
R2.H2 #2887982 and #2887986. The fixed-cut lemmas also occur in our
higher-value reduction PR 400095. The single-sum argument is in the
supplement and root note 3317345.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R2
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

lemma positive_cut {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H,
      (∑ i ∈ range n, if i+0 < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+0))) else 0) ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*(((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ) + B := by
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

theorem right_obstruction {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (C : ℕ) (miss : ∀ i, r i+C ≠ i) (prior : ∀ p : ℕ, p < C → ∃ i, r i+p=i) :
    ∃ B : ℤ, ∃ H : ℕ, ∀ n ≥ H, (n:ℤ) ≤ (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*(((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ) + B := by
  obtain ⟨m,z,hm,H,h⟩ := missing_slope r hr 0 C (by simpa using miss)
  obtain ⟨D,K,hK⟩ := positive_cut r hr C prior
  refine ⟨D-z,H+K,fun n hn => ?_⟩
  have b := hK n (by omega)
  rw [h n (by omega)] at b
  linarith [mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg n)]

theorem cover_right {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (test : ∀ C : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (C:ℤ)*(((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ) + B < (n:ℤ))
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

lemma split_bound (G : ℕ → ℝ) (A : ℝ) (_ha : 0 ≤ A)
    (h : ∀ n : ℕ, 24 ≤ n → ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + A*n)
    (h0 : G 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |G n| ≤ ε*n^2 + B*n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3*A / ε)
  let B := ∑ n ∈ range (K+24), |G n|
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K+24
    · by_cases hz : n=0
      · simp [hz,h0]
      have h₁ : |G n| ≤ B :=
        single_le_sum (f:=fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have h₂ : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg he.le (sq_nonneg (n:ℝ))]
    obtain ⟨i,j,hij,hi,hj,hg⟩ := h n (by omega)
    have hn' : 3*A ≤ ε*n := by
      have hp := (div_lt_iff₀ he).mp hK
      have hk : (K:ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    have hsum : (i:ℝ)+j ≤ n := by exact_mod_cast hij
    have hi' : 3*(i:ℝ) ≤ 2*n := by exact_mod_cast hi
    have hj' : 3*(j:ℝ) ≤ 2*n := by exact_mod_cast hj
    have hs : 3*((i:ℝ)^2+j^2) ≤ 2*(n:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) i),
        mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α:=ℝ) n)]
    linarith [ih i (by omega),ih j (by omega),mul_le_mul_of_nonneg_left hs he.le,
      mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) n)]

lemma centered_control (G M Y : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (h0 : G 0=0) (h : ∀ n : ℕ, G n ≤ M n+Y n+A*n)
    (s : ∀ n : ℕ, ∃ a p : ℕ, n=a+p ∧ p ≤ 2*a ∧ a ≤ p+4 ∧
      M n ≤ G p+A*(n+1) ∧ Y n ≤ G a+A*(n+1) ∧ Y a ≤ G n+A*(n+1))
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |M n+2*Y n| ≤ ε*n^2 + B*(n+1) := by
  have split (n : ℕ) (hn : 24 ≤ n) : ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + 5*A*n := by
    obtain ⟨a,p,h₁,h₂,h₃,m,y,z⟩ := s n
    obtain ⟨b,q,h₄,h₅,h₆,m',_,_⟩ := s a
    have h7 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h8 : (a:ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
    rcases le_total 0 (G n) with hp|hp
    · refine ⟨a,p,by omega,by omega,by omega,?_⟩
      rw [abs_of_nonneg hp]
      linarith [h n,le_abs_self (G a),le_abs_self (G p),mul_le_mul_of_nonneg_left h7 ha]
    refine ⟨a,q,by omega,by omega,by omega,?_⟩
    rw [abs_of_nonpos hp]
    linarith [h a,neg_le_abs (G a),le_abs_self (G q),mul_le_mul_of_nonneg_left h7 ha,
      mul_le_mul_of_nonneg_left h8 ha]
  obtain ⟨B,hb,bd⟩ := split_bound G (5*A) (by positivity) split h0 (ε/3) (by positivity)
  refine ⟨3*B+5*A,by positivity,fun n => ?_⟩
  obtain ⟨a,p,h₁,_,_,m,y,_⟩ := s n
  have mono (i : ℕ) (hi : i ≤ n) : |G i| ≤ ε/3*n^2 + B*n := by
    apply (bd i).trans
    gcongr
  have hp := abs_le.mp (mono p (by omega))
  have hj := abs_le.mp (mono a (by omega))
  have hh := abs_le.mp (bd n)
  rw [abs_le]
  constructor <;> linarith [h n, mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n)]

lemma sqrt_split (a d : ℝ) (h : 0 ≤ a-Real.sqrt 2*d) (hh : a-Real.sqrt 2*d ≤ 4) :
    Real.sqrt 2/2*(2*d)^2 + a^2 ≤ (Real.sqrt 2-1)*(a+2*d)^2 + 16 ∧
    Real.sqrt 2/2*a^2 + 2*d^2 ≤ (1-Real.sqrt 2/2)*(a+2*d)^2 + 16 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  change 0 ≤ a-s*d at h
  change a-s*d ≤ 4 at hh
  have h₃ : (a-s*d)^2 ≤ 16 := by nlinarith
  change s/2*(2*d)^2 + a^2 ≤ (s-1)*(a+2*d)^2 + 16 ∧
    s/2*a^2 + 2*d^2 ≤ (1-s/2)*(a+2*d)^2 + 16
  constructor
  · have hm : (2-s)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (-2*a*d-(2-s)*d^2)*hs
  · have hm : (s-1)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (2*a*d-(s-1)*d^2)*hs

lemma projection_control (P Q R : ℕ → ℕ) (K : ℕ)
    (h0 : P 0=0)
    (center : ∀ p a, Q (p+a) ≤ P p+a*a)
    (far : ∀ a d, R (a+2*d) ≤ P a+2*d*d)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+2)*(a+2)+2*d*d+2)
    (gap : ∀ n, P n ≤ Q n+R n+K*n)
    (ε : ℝ) (he : 0<ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(Q n:ℝ)+2*R n-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let s := Real.sqrt 2
  let G (n : ℕ) := (P n:ℝ)-s/2*n^2
  let M (n : ℕ) := (Q n:ℝ)-(s-1)*n^2
  let Y (n : ℕ) := (R n:ℝ)-(1-s/2)*n^2
  let A : ℝ := K+30
  have eq (n : ℕ) : (Q n:ℝ)+2*R n-(n:ℝ)^2 = M n+2*Y n := by dsimp [M,Y]; ring
  simp_rw [eq]
  refine centered_control G M Y A (by dsimp [A]; positivity) (by simp [G,h0]) ?_ ?_ ε he
  · intro n
    have h : (P n:ℝ) ≤ Q n+(R n:ℝ)+K*n := by exact_mod_cast gap n
    dsimp [G,M,Y,A]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro n
  obtain ⟨a,d,hn,hl,hu,h₁,h₂⟩ := rounding_Y n
  refine ⟨a,2*d,hn,by omega,h₂,?_⟩
  have hq : (Q (2*d+a):ℝ) ≤ P (2*d)+(a:ℝ)*a := by exact_mod_cast center (2*d) a
  have hr : (R (a+2*d):ℝ) ≤ P a+2*(d:ℝ)*d := by exact_mod_cast far a d
  have hy : ((a:ℝ)+2*d)*((a:ℝ)+2*d)+R a ≤
      (P (a+2*d):ℝ)+((a:ℝ)+2)*((a:ℝ)+2)+2*d*d+2 := by exact_mod_cast right a d
  rw [Nat.add_comm (2*d)] at hq
  subst n
  obtain ⟨u,v⟩ := sqrt_split a d hl hu
  have hk : (0:ℝ) ≤ K*((a:ℝ)+2*d+1) := by positivity
  dsimp [G,M,Y,A,s]
  push_cast
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
lemma growth_control {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤ (K:ℤ)*n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(((2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+2*(r i-i)))):ℕ)):ℝ)-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let U (n : ℕ) := (range n).filter (fun i => i < r i)
  let d (i : ℕ) := r i-i
  have hu (n i : ℕ) : i ∈ U n ↔ i < n ∧ i ∈ U (i+1) := by simp [U]
  have hi (n i : ℕ) (h : i ∈ U n) : i < r i := (mem_filter.mp h).2
  have left := left_weight_Y U hu ∅ (notMem_empty _) d
    (fun n i h => ⟨by have := hi n i h; dsimp [d]; omega,notMem_empty _⟩)
    (by
      intro n i h j h' e
      have := hi n i h
      have := hi n j h'
      dsimp [d] at e
      exact projection_inj_Y r hr i j (Or.inl (by omega)))
  refine projection_control ((fun n : ℕ => (2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+0*(r i-i)))):ℕ))) ((fun n : ℕ => (2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+1*(r i-i)))):ℕ))) ((fun n : ℕ => (2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+2*(r i-i)))):ℕ))) (2*K) (by simp) ?_ ?_ ?_ ?_ ε he
  · intro p a
    have h := left p a 1
    simp only [U,d,one_mul,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [zero_mul,one_mul,add_zero]
    omega
  · intro a p
    have h := left a p 2
    simp only [U,d,card_empty,sum_empty,mul_zero,zero_mul,add_zero] at h
    simp only [zero_mul,add_zero]
    omega
  · simp only [zero_mul,add_zero]
    apply right_weight_Y U hu 2 d (fun i => 2*r i-i) (fun i => i+1-r i)
    · intro i j e
      have := (hr i).1
      have := (hr j).1
      exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
    · intro n i h
      have := hi n i h
      dsimp [d]
      omega
    · intro n i h
      simp [U] at h
      have := (hr i).1
      omega
    · intro n i h j h' e
      simp [U] at h h'
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  · intro n
    have h := upper n
    rw [← sum_filter] at h
    simp only [add_zero,sum_sub_distrib,← Nat.cast_sum] at h
    simp only [one_mul,zero_mul,add_zero,Nat.mul_assoc]
    omega

lemma mass_extend (r : ℕ → ℕ) (k n b : ℕ) (h : n ≤ b) :
    ((2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+k*(r i-i)))):ℕ):ℤ) = ∑ i ∈ range b, if i < r i then
       2*((n-(i+k*(r i-i)) : ℕ) : ℤ) else 0 := by
  rw [← sum_filter,← mul_sum, ← Nat.cast_sum]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  congr 2
  apply sum_subset (filter_subset_filter _ (range_mono h))
  intro i hi hn
  have := (mem_filter.mp hi).2
  simp at hn
  have := not_lt.mp (fun e : i < n => by have := hn e; omega)
  omega

lemma tangent_cell (r : ℕ → ℕ) (n m i : ℕ) :
    (if i < r i then 2*((n-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((n-(i+2*(r i-i)) : ℕ) : ℤ) else 0) +
    2*((m:ℤ)-n)*(if i<n then (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) else 0) ≤
    (if i < r i then 2*((m-(i+1*(r i-i)) : ℕ) : ℤ) else 0) +
    2*(if i < r i then 2*((m-(i+2*(r i-i)) : ℕ) : ℤ) else 0) := by
  simp only [one_mul]
  split_ifs <;> simp <;> omega

lemma tangent_bound (r : ℕ → ℕ) (n m : ℕ) :
    (((2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+2*(r i-i)))):ℕ)):ℤ)+2*((m:ℤ)-n)*((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ)+n) ≤ ((2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+2*(r i-i)))):ℕ)) := by
  have hr : (∑ i ∈ range (n+m), if i<n then (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) else 0) = (((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ)+n := by
    have hf : (range (n+m)).filter (fun i => i<n) = range n := by
      ext i
      simp
      omega
    rw [← sum_filter,hf,sub_add_cancel]
  have b := sum_le_sum (s:=range (n+m)) (fun i _ => tangent_cell r n m i)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum,hr,sum_add_distrib,← mul_sum] at b
  rw [mass_extend r 1 n (n+m) (by omega), mass_extend r 2 n (n+m) (by omega),
    mass_extend r 1 m (n+m) (by omega), mass_extend r 2 m (n+m) (by omega)]
  exact b

lemma tangent_square (r : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, m ≤ 3*n ∧ ((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ):ℝ)^2 ≤
      ((((2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+2*(r i-i)))):ℕ)):ℝ)-(m:ℝ)^2)-((((2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+2*(r i-i)))):ℕ)):ℝ)-(n:ℝ)^2) := by
  have hb (i : ℕ) : 0 ≤ (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) ∧ (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0) ≤ 3 := by
    split_ifs <;> omega
  have hl := sum_nonneg (s:=range n) (fun i _ => (hb i).1)
  have hu := sum_le_sum (s:=range n) (fun i _ => (hb i).2)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  let m := ((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ)+n).toNat
  have eq : (m:ℤ) = (((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ)+n := by dsimp [m]; omega
  refine ⟨m,by omega,?_⟩
  have h := tangent_bound r n m
  rw [← eq] at h
  have he : (((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ) = (m:ℤ)-n := by omega
  rw [he]
  have ht : ((m:ℤ)-n)^2 ≤
      ((((2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range m).filter (fun i => i < r i), (m-(i+2*(r i-i)))):ℕ)):ℤ)-(m:ℤ)^2)-((((2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+1*(r i-i)))):ℕ)+2*(2*(∑ i ∈ (range n).filter (fun i => i < r i), (n-(i+2*(r i-i)))):ℕ)):ℤ)-(n:ℤ)^2) := by linarith
  exact_mod_cast ht

lemma compare_zero (r : ℕ → ℕ) (J C n i : ℕ) :
    (if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤
    (if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0) + 3*(J:ℤ) +
    (if r i ≤ i ∧ i < r i+C then (n:ℤ) else 0) := by
  simp only []
  split_ifs <;> omega

lemma upper_transfer {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) (J C n : ℕ) :
    (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤ (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0) + (3*(J:ℤ)+C)*n := by
  let S := (range n).filter (fun i => r i ≤ i ∧ i < r i+C)
  have sub : S.image (fun i => i-r i) ⊆ range C := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have h := card_le_card sub
  have inj : Set.InjOn (fun i => i-r i) ↑S := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  rw [card_image_of_injOn inj,card_range] at h
  have hb : (S.card:ℤ)*n ≤ (C:ℤ)*n := by exact_mod_cast Nat.mul_le_mul_right n h
  have b := sum_le_sum (s:=range n) (fun i _ => compare_zero r J C n i)
  rw [sum_add_distrib,sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
    ← sum_filter (p:=fun i => r i ≤ i ∧ i < r i+C),sum_const,nsmul_eq_mul] at b
  dsimp only [S] at hb
  linarith

lemma upper_missing {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (J C : ℕ) (miss : ∀ i, r i+C ≠ i+J) :
    ∃ K : ℕ, ∀ n : ℕ, (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤ (K:ℤ)*n := by
  obtain ⟨m,z,H,h⟩ := flux_affine r hr J C miss
  let A := ∑ n ∈ range H, ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0)).natAbs
  refine ⟨A+m.natAbs+z.natAbs+3*J+C,fun n => ?_⟩
  by_cases hn : n=0
  · simp [hn]
  have hn' : (1:ℤ) ≤ n := by omega
  rcases le_or_gt H n with hn|hn
  · have b := upper_transfer r hr J C n
    rw [h n hn] at b
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hh : m+(3*(J:ℤ)+C) ≤ (A:ℤ)+m.natAbs+3*J+C := by omega
    linarith [mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg z.natAbs),
      show z ≤ (z.natAbs:ℤ) by omega]
  have hA : ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0)).natAbs ≤ A :=
    single_le_sum (f:=fun i => (((fun n : ℕ => (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0)) i)).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hn)
  have := mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg (A+m.natAbs+z.natAbs+3*J+C))
  omega

lemma small_tilt {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤ (K:ℤ)*n)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, ∀ n : ℕ, |((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ):ℝ)| ≤ δ*n+D := by
  obtain ⟨B,hb,h⟩ := growth_control r hr K upper (δ^2/10) (by positivity)
  let D := 2*B/δ + B + 1
  have hd' : 0 ≤ D := by dsimp [D]; positivity
  have hb' : 2*B ≤ δ*D := by
    dsimp [D]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    nlinarith
  have hb'' : 2*B ≤ D^2 := by
    have hD : B+1 ≤ D := by
      dsimp [D]
      linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
    nlinarith [sq_nonneg B]
  refine ⟨D,fun n => ?_⟩
  obtain ⟨m,hm,e⟩ := tangent_square r n
  have hm' : (m:ℝ) ≤ 3*n := by exact_mod_cast hm
  have hs : (m:ℝ)^2 ≤ (3*(n:ℝ))^2 := by gcongr
  have h₁ := (abs_le.mp (h m)).2
  have h₂ := (abs_le.mp (h n)).1
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hp : ((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ):ℝ)^2 ≤ (δ*n+D)^2 := by
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg δ),mul_le_mul_of_nonneg_left hm' hb,
      mul_le_mul_of_nonneg_right hb' hn]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

lemma upgrade {k : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k)
    (K : ℕ) (upper : ∀ n : ℕ, (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) ≤ (K:ℤ)*n)
    (test : ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0):ℝ) ≤ (1-ε)*n)
    (L : ℕ) (B : ℤ) (H : ℕ) :
    ∃ n ≥ H, (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) + (L:ℤ)*|(((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ)| + B < (n:ℤ) := by
  obtain ⟨ε,he,t⟩ := test
  let δ := ε/(2*((L:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ*(2*((L:ℝ)+1)) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨D,hD⟩ := small_tilt r hr K upper δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((L*D+B)/(ε/2))
  obtain ⟨n,hn,h⟩ := t (H+N)
  refine ⟨n,by omega,?_⟩
  have hh : (L:ℝ)*D+B < (n:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n))
  have h₁ := mul_le_mul_of_nonneg_left (hD n) (Nat.cast_nonneg (α:=ℝ) L)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (L:ℝ)*δ ≤ ε/2 by linarith) (Nat.cast_nonneg (α:=ℝ) n)
  have out : ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0):ℝ)+(L:ℝ)*|((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ):ℝ)|+(B:ℝ) < n := by linarith
  exact_mod_cast out

/-- Twice the input hinge sum has nonpositive upper linear error. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) →
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ n ≥ H,
    2*((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℝ) ≤
      Real.sqrt 2/2*(n:ℝ)^2 + ε*n

/-- Twice the combined output sum has lower error strictly better than
minus two times the cutoff along an unbounded subsequence. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H,
    Real.sqrt 2/2*(n:ℝ)^2 - (2-ε)*n ≤
      2*((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℝ)

lemma gap_at (r : ℕ → ℕ) (n : ℕ) :
    ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0):ℝ) =
      ((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℝ) -
      ((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℝ) := by
  have e : (∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0) =
      ((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℤ) -
      ((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℤ) := by
    rw [← sum_filter]
    simp only [add_zero,Nat.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  exact_mod_cast e

lemma input_output (h₁ : H1) (h₂ : H2) (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, ((∑ i ∈ range n, if i+0 < r i+0 then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+0-(i+0))) else 0):ℝ) ≤ (1-ε)*n := by
  obtain ⟨ε,he,t⟩ := h₂ r hr
  obtain ⟨M,hM⟩ := h₁ r hr (ε/2) (by positivity)
  refine ⟨ε/4,by positivity,fun H => ?_⟩
  obtain ⟨n,hn,h⟩ := t (H+M)
  refine ⟨n,by omega,?_⟩
  rw [gap_at]
  linarith [hM n (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  intro h₁ h₂ c hc
  choose r hr using fun i => actual_left_rays i 1
  by_contra h
  have miss (i : ℕ) : r i+c.toNat ≠ i+0 := by
    intro e
    exact h (OMA.R_oeis_a286297_R1_H2_R1.occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ miss
  apply h
  apply cover_right r hr _ c hc.le
  intro C B H
  obtain ⟨n,hn,he⟩ := upgrade r hr K hK (input_output h₁ h₂ r hr) C B H
  refine ⟨n,hn,?_⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self ((((∑ i ∈ range n, (if i < r i then (if r i < n then (1:ℤ) else 0) + (if 2*r i-i < n then 2 else 0) else 0)) - (n:ℤ)):ℤ))) (Int.natCast_nonneg C)]

end OMA.R_oeis_a286297_R1_H2_R1_H1_R2
