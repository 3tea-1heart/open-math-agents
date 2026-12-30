import OMAReductions.R_oeis_a286297_R1_H2_R1
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Zify

-- Reduction oeis-a286297.R1.H2.R1.H2.R2
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6)

/-!
# A286297 higher-value coverage from a right average and a left square envelope

Both hypotheses are OPEN. Order marks of value v by x = row + column.
Compare each absolute column number to its zero-based rank within its
own side, including the center on the nonpositive side.

H1 charges only positive advances beyond the one-based positive rank,
with linear total over all rays up to N. H2 permits the error in a
nonpositive mark of rank j to grow on the order of sqrt(j), with a
specified coefficient. Unlike the uniform conditions in our R3 these
allow unbounded errors. See also the average criteria in root notes
2809114, 2809161 and 2809278, with different asymptotic hypotheses.

The finite comparison sorts the original rows first. This produces a
monotone proxy for y = row - column, at a cost bounded by four times
the total advance. Small opposite labels occur within an explicit linear
deadline. The weighted count then contracts down to a shorter prefix.
Shift to the least omitted column, so all the positive distances to its
left occur. At each cut the square envelope bounds both incoming and
outgoing displacements. Its cost leaves strict linear loss in the split,
contradicting the weighted estimate. No coverage of smaller values is
needed in the proof.

Supporting prefix and slope lemmas also appear in our earlier submissions
400095 and 400593. No pending file is imported. The block proof of
the deadline adapts simondev-yt-bot and LRC07, via the imported parent,
to a finite exceptional set, following the idea in root note 2809088.
Source for the adaptation, Apache-2.0:
https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.lean#L452-L529
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R2
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.H1.R1.lean#L1412-L1477
-- LRC07, prefix comparison lemmas. Only the namespace is changed.
lemma projection_cut (U : ℕ → Prop) (f x : ℕ → ℕ) (xi : Function.Injective x)
    (hu : ∀ i, U (x i)) (n k t : ℕ) :
    n*t ≤ (∑ i ∈ range n, x i)+k*(∑ i ∈ range n, f (x i))+
      ∑ i ∈ (range t).filter U, (t-(i+k*f i)) := by
  let S := (range n).image x
  have sub : S.filter (· < t) ⊆ (range t).filter U := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    exact mem_filter.mpr ⟨mem_range.mpr h₂,hu i⟩
  have h : (∑ i ∈ S, (t-(i+k*f i))) ≤
      ∑ i ∈ (range t).filter U, (t-(i+k*f i)) := by
    refine le_trans (le_of_eq ?_)
      (sum_le_sum_of_subset (f:=fun i => t-(i+k*f i)) sub)
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have : t ≤ i := not_lt.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    omega
  have hb : (∑ _i ∈ range n, t) ≤
      ∑ i ∈ range n, (x i+k*f (x i)+(t-(x i+k*f (x i)))) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,sum_add_distrib,← mul_sum] at hb
  dsimp [S] at h
  rw [sum_image xi.injOn] at h
  omega

lemma exact_cut (U : ℕ → Prop) (x : ℕ → ℕ) (hx : StrictMono x)
    (hu : ∀ i, U i ↔ ∃ j, x j=i) (n : ℕ) :
    (∑ i ∈ (range (x n)).filter U, (x n-i))+(∑ i ∈ range n, x i) = n*x n := by
  have he : (range (x n)).filter U=(range n).image x := by
    ext i
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := (hu _).mp h₂
      exact mem_image.mpr ⟨j,mem_range.mpr (hx.lt_iff_lt.mp (mem_range.mp h₁)),rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (hx (mem_range.mp hj)),(hu _).mpr ⟨j,rfl⟩⟩
  rw [he,sum_image hx.injective.injOn,← sum_add_distrib]
  have h : (∑ i ∈ range n, (x n-x i+x i))=∑ _i ∈ range n, x n :=
    sum_congr rfl (fun i hi => Nat.sub_add_cancel (hx (mem_range.mp hi)).le)
  rw [h,sum_const,card_range,smul_eq_mul]

lemma sparse_prefix (U : ℕ → Prop) (f x : ℕ → ℕ) (hx : StrictMono x)
    (hu : ∀ i, U i ↔ ∃ j, x j=i) (C B : ℕ)
    (hs : ∀ t,
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+(C+1)*t ≤
      (∑ i ∈ (range t).filter U, (t-i))+B) (p q : ℕ) :
    (∑ i ∈ range (p+q+(C+1)), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, f (x i))+2*(∑ i ∈ range q, f (x i))+B := by
  let n := p+q+(C+1)
  have cut := projection_cut U f x hx.injective (fun i => (hu _).mpr ⟨i,rfl⟩)
  have hp := cut p 1 (x n)
  simp only [one_mul] at hp
  have hq := cut q 2 (x n)
  have h := hs (x n)
  have hc := exact_cut U x hx hu n
  have hn : n*x n = p*x n + q*x n+(C+1)*x n := by
    rw [← Nat.add_mul,← Nat.add_mul]
  change (∑ i ∈ range n, x i) ≤ _
  omega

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

lemma opposite_rows {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) :
    Function.Surjective (fun i => 2*r i-i) := by
  intro y
  obtain ⟨t,ht,e⟩ := right_ray_surjective (fun t q => a (t*t+(2*t-q)))
    right_unique right_previous blank_rows y v
  have he := actual_left_injective (hr (2*t-y)).1 (by omega : 2*t-y ≤ 2*t)
    ((hr (2*t-y)).2.trans e.symm)
  exact ⟨2*t-y,by dsimp; omega⟩

lemma head_diff (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (H n : ℕ)
    (h : ∀ i, P i → ¬ Q i → i < H) :
    ((range n).filter P).card ≤ ((range n).filter Q).card + H := by
  have sub : (range n).filter P ⊆ ((range n).filter Q) ∪ range H := by
    intro i hi
    obtain ⟨hin,hp⟩ := mem_filter.mp hi
    rcases em (Q i) with hq|hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hin,hq⟩)
    exact mem_union_right _ (mem_range.mpr (h i hp hq))
  simpa using (card_le_card sub).trans (card_union_le _ _)

lemma least_absent (v : ℕ) (c : ℤ) (hc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ e : ℤ, (¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v) ∧
      ∀ t : ℤ, t<e → ∃ n : ℕ, |t| ≤ n ∧ V n t=v := by
  by_cases h : ∀ t : ℤ, t<c → ∃ n : ℕ, |t| ≤ n ∧ V n t=v
  · exact ⟨c,hc,h⟩
  push Not at h
  obtain ⟨e,he,hm⟩ := h
  have hn : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v := by
    rintro ⟨n,hn,hv⟩
    exact hm n hn hv
  exact ⟨e,hn,fun t ht => (three_columns_Y v t e c ht he).resolve_right (not_or.mpr ⟨hn,hc⟩)⟩

lemma ray_label {r : ℕ → ℕ} {v : ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (hit : ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ i : ℕ, (i:ℤ)-r i=c := by
  obtain ⟨n,hn,hv⟩ := hit
  let i := ((n:ℤ)+c).toNat
  rw [abs_le] at hn
  have hi : (i:ℤ)=(n:ℤ)+c := by dsimp [i]; omega
  have eq : (n:ℤ)^2+n+c = ((n*n+i:ℕ):ℤ) := by push_cast; rw [pow_two]; omega
  unfold V at hv
  rw [eq,Int.toNat_natCast] at hv
  have h := actual_left_injective (hr i).1 (by omega : i ≤ 2*n) ((hr i).2.trans hv.symm)
  exact ⟨i,by omega⟩

lemma growing_loss (G : ℕ → ℝ) (B : ℝ) (_hb : 0≤B) (h₀ : G 0=0)
    (lo : ∃ D : ℝ, ∀ n : ℕ, -(D*(n:ℝ)) ≤ G n)
    (h : ∀ n : ℕ, ∃ p q : ℕ, p+q=n ∧ G (n+1) ≤ G p+G q-(n:ℝ)/2+B) : False := by
  have base (n : ℕ) : G n ≤ B*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [h₀]
      | succ n =>
        obtain ⟨p,q,e,step⟩ := h n
        have e' : (p:ℝ)+q=n := by exact_mod_cast e
        push_cast
        linarith [ih p (by omega),ih q (by omega),congrArg (fun t => B*t) e',
          Nat.cast_nonneg (α:=ℝ) n]
  have iter (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, G n ≤ (B-k/2)*n+C := by
    induction k with
    | zero => exact ⟨0,le_rfl,fun n => by simpa using base n⟩
    | succ k ih =>
      obtain ⟨C,hc,hc'⟩ := ih
      refine ⟨2*C+(k:ℝ)+1,by positivity,?_⟩
      rintro (_|n)
      · rw [h₀,Nat.cast_zero,mul_zero,zero_add]
        positivity
      obtain ⟨p,q,e,s⟩ := h n
      subst n
      push_cast at *
      linarith [hc' p,hc' q,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨D,hD⟩ := lo
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(B+D+1))
  obtain ⟨C,_,hc⟩ := iter k
  obtain ⟨n,hn⟩ := exists_nat_gt C
  linarith [hc n,hD n,mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma prefix_margin {r : ℕ → ℕ} {v : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) (miss : ∀ i, r i+C≠i+J)
    (U : ℕ → Prop) (hu : ∀ i, U i ↔ i+J < r i+C)
    (f : ℕ → ℕ) (hf : ∀ i, f i = r i+C-(i+J)) :
    ∃ B : ℕ, ∀ t,
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+(0+1)*t ≤
      (∑ i ∈ (range t).filter U, (t-i))+B := by
  obtain ⟨m,b,hm,H,h⟩ := missing_slope r hr J C miss
  let A := ∑ i ∈ range H, (((fun n : ℕ => (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)) i)).natAbs
  let B := A+H+b.natAbs
  refine ⟨B,fun t => ?_⟩
  have e : (t:ℤ) ≤ (∑ i ∈ range t, if i+J < r i+C then ((fun d : ℕ => ((t-i : ℕ) : ℤ) - ((t-(i+d) : ℕ) : ℤ) - ((t-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)+B := by
    dsimp [B]
    rcases le_or_gt H t with ht|ht
    · rw [h t ht]
      have := mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg t)
      omega
    have ha : ((∑ i ∈ range t, if i+J < r i+C then ((fun d : ℕ => ((t-i : ℕ) : ℤ) - ((t-(i+d) : ℕ) : ℤ) - ((t-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)).natAbs ≤ A :=
      single_le_sum (f:=fun i => (((fun n : ℕ => (∑ i ∈ range n, if i+J < r i+C then ((fun d : ℕ => ((n-i : ℕ) : ℤ) - ((n-(i+d) : ℕ) : ℤ) - ((n-(i+2*d) : ℕ) : ℤ)) (r i+C-(i+J))) else 0)) i)).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    simp only [] at ha ⊢
    omega
  have eq : (range t).filter U = (range t).filter (fun i => i+J < r i+C) := by
    ext i
    simp [hu]
  rw [← sum_filter] at e
  simp only [sum_sub_distrib,← Nat.cast_sum] at e
  simp only [eq,hf,zero_add,one_mul]
  omega

section Sorting
variable {N : ℕ}

lemma layers (p q : Fin N → ℕ) (t : ℕ) :
    (∑ i, (min (q i) (t+1) - min (p i) (t+1))) =
    (∑ i, (min (q i) t - min (p i) t)) +
      (univ.filter (fun i => p i ≤ t ∧ t < q i)).card := by
  have hc : (univ.filter (fun i => p i ≤ t ∧ t < q i)).card =
      ∑ i, if p i ≤ t ∧ t < q i then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hc]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

lemma boundary (p w q : Fin N → ℕ) (pw : univ.image w = univ.image p)
    (ip : Function.Injective p) (iw : StrictMono w) (mq : Monotone q) (t : ℕ) :
    (univ.filter (fun i => w i ≤ t ∧ t < q i)).card ≤
      (univ.filter (fun i => p i ≤ t ∧ t < q i)).card := by
  let lo (f : Fin N → ℕ) := univ.filter (fun i => f i ≤ t)
  have image (f : Fin N → ℕ) : (lo f).image f = (univ.image f).filter (· ≤ t) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp hi).2⟩
    intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
  have card : (lo w).card=(lo p).card := by
    rw [← card_image_of_injective _ iw.injective,← card_image_of_injective _ ip,image,image,pw]
  have cut (f : Fin N → ℕ) :
      univ.filter (fun i => f i ≤ t ∧ t < q i) = lo f \ lo q := by ext; simp [lo]
  rw [cut,cut]
  by_cases h : lo w ⊆ lo q
  · simp [sdiff_eq_empty_iff_subset.mpr h]
  have sub : lo q ⊆ lo w := by
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    intro j hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    have hji : j ≤ i := le_of_not_gt fun hlt =>
      hn (mem_filter.mpr ⟨mem_univ _,(mq hlt.le).trans b⟩)
    exact mem_filter.mpr ⟨mem_univ _,(iw.monotone hji).trans a⟩
  rw [card_sdiff_of_subset sub,card]
  exact le_card_sdiff _ _

lemma sort_cost (p w q : Fin N → ℕ) (pw : univ.image w = univ.image p)
    (ip : Function.Injective p) (iw : StrictMono w) (mq : Monotone q) :
    (∑ i, (q i-w i)) ≤ ∑ i, (q i-p i) := by
  have step (t : ℕ) :
      (∑ i, (min (q i) t-min (w i) t)) ≤ ∑ i, (min (q i) t-min (p i) t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [layers,layers]
      exact Nat.add_le_add ih (boundary p w q pw ip iw mq t)
  let T := univ.sup q + univ.sup w + univ.sup p
  have a (i : Fin N) : min (q i) T=q i := min_eq_left (by
    have := le_sup (f:=q) (mem_univ i); dsimp [T]; omega)
  have b (i : Fin N) : min (w i) T=w i := min_eq_left (by
    have := le_sup (f:=w) (mem_univ i); dsimp [T]; omega)
  have c (i : Fin N) : min (p i) T=p i := min_eq_left (by
    have := le_sup (f:=p) (mem_univ i); dsimp [T]; omega)
  simpa only [a,b,c] using step T

lemma ordered (p : Fin N → ℕ) (hp : Function.Injective p) :
    ∃ w : Fin N → ℕ, StrictMono w ∧ univ.image w=univ.image p ∧ (∑ i, w i)=∑ i, p i := by
  let s := univ.image p
  have hc : s.card=N := by simp [s,card_image_of_injective _ hp]
  let w := s.orderEmbOfFin hc
  have e : univ.image w=univ.image p := image_orderEmbOfFin_univ s hc
  refine ⟨w,w.strictMono,e,?_⟩
  rw [← sum_image (f:=fun i : ℕ => i) (s:=univ) w.injective.injOn,
    ← sum_image (f:=fun i : ℕ => i) (s:=univ) hp.injOn,e]

lemma gaps (p : Fin N → ℕ) (hp : StrictMono p) (i j : Fin N) (h : i ≤ j) :
    p i+j.val ≤ p j+i.val := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp h)
  clear h
  induction d generalizing j with
  | zero =>
    have e : i=j := Fin.ext (by omega)
    subst j
    omega
  | succ d ih =>
    let k : Fin N := ⟨i.val+d,by omega⟩
    have e := ih k rfl
    have lt := hp (show k<j from Fin.lt_def.mpr (by dsimp [k];omega))
    have he : k.val=i.val+d := rfl
    omega

lemma offset (p : Fin N → ℕ) (hp : StrictMono p) (pos : ∀ i, 0<p i) (i : Fin N) :
    i.val+1 ≤ p i := by
  let z : Fin N := ⟨0,by have := i.isLt; omega⟩
  have hz : z.val=0 := rfl
  have := gaps p hp z i (Fin.le_def.mpr (by omega))
  have := pos z
  omega

lemma monotone_split (b : Fin N → ℕ) (hb : Monotone b) (n : ℕ) :
    ∃ a ≤ n, ∀ i : Fin N,
      (a-b i)+(n-a-2*(i.val+1)) = n-(b i+2*(i.val+1)) := by
  let q (i : Fin N) := n-2*(i.val+1)
  let g (i : Fin N) := min (b i) (q i)
  let a := univ.sup g
  have ha : a ≤ n := by
    apply Finset.sup_le
    intro i _
    exact (min_le_right _ _).trans (Nat.sub_le _ _)
  refine ⟨a,ha,fun i => ?_⟩
  have low : min (b i) (q i) ≤ a := le_sup (f:=g) (mem_univ i)
  have high : a ≤ max (b i) (q i) := by
    apply Finset.sup_le
    intro j _
    rcases le_total j i with h|h
    · exact (min_le_left _ _).trans ((hb h).trans (le_max_left _ _))
    have he := Fin.le_def.mp h
    exact (min_le_right _ _).trans ((show q j ≤ q i by dsimp [q];omega).trans (le_max_right _ _))
  dsimp [q] at low high
  omega

lemma balance (q w : Fin N → ℕ) (h : (∑ i, w i) ≤ ∑ i, q i) :
    (∑ i, (w i-q i)) ≤ ∑ i, (q i-w i) := by
  have e : (∑ i, ((w i-q i)+q i)) = ∑ i, ((q i-w i)+w i) := by
    apply sum_congr rfl
    intro i _
    omega
  rw [sum_add_distrib,sum_add_distrib] at e
  omega

lemma advance_controls (x p r w : Fin N → ℕ) (hx : StrictMono x)
    (hp : Function.Injective p) (hr : Function.Injective r)
    (hw : StrictMono w) (im : univ.image w=univ.image r)
    (sw : (∑ i, w i)=∑ i, r i)
    (pos : ∀ i, 0<p i) (e : ∀ i, x i = r i + p i) :
    let q := fun i : Fin N => x i-(i.val+1)
    (∑ i, (q i-w i)) ≤ (∑ i, (p i-(i.val+1))) ∧
    (∑ i, (w i-q i)) ≤ (∑ i, (p i-(i.val+1))) := by
  intro q
  have hx' (i : Fin N) : i.val+1 ≤ x i :=
    offset x hx (fun i => by have := e i;have := pos i;omega) i
  have hq : Monotone q := by
    intro i j h
    have := gaps x hx i j h
    dsimp [q]
    omega
  have cost := sort_cost r w q im hr hw hq
  have eq (i : Fin N) : q i-r i=p i-(i.val+1) := by
    have := e i
    dsimp [q]
    omega
  simp_rw [eq] at cost
  refine ⟨cost,le_trans (balance q w ?_) cost⟩
  obtain ⟨u,hu,himg,hs⟩ := ordered p hp
  have hpos (i : Fin N) : 0 < u i := by
    have hi : u i ∈ univ.image p := himg ▸ mem_image_of_mem u (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact hj ▸ pos j
  have bound := sum_le_sum (s:=univ) (fun i _ => offset u hu hpos i)
  rw [hs] at bound
  have same : (∑ i, (q i+(i.val+1))) = ∑ i, (r i+p i) := by
    apply sum_congr rfl
    intro i _
    have := e i
    have := hx' i
    dsimp [q]
    omega
  simp only [sum_add_distrib] at same bound
  omega

theorem positive_price (x p r y : Fin N → ℕ) (hx : StrictMono x)
    (hp : Function.Injective p) (hr : Function.Injective r)
    (pos : ∀ i, 0<p i) (e : ∀ i, x i=r i+p i) (e' : ∀ i, r i=y i+p i)
    (n : ℕ) : ∃ a ≤ n,
    (∑ i, (a-y i)) + (∑ i : Fin N, (n-a-2*(i.val+1))) ≤
      (∑ i, (n-x i)) + 4*(∑ i, (p i-(i.val+1))) := by
  obtain ⟨w,hw,im,sw⟩ := ordered r hr
  let b (i : Fin N) := w i-(i.val+1)
  have hb : Monotone b := by
    intro i j h
    have := gaps w hw i j h
    dsimp [b]
    omega
  have hw' (i : Fin N) : i.val+1 ≤ w i := by
    apply offset w hw _ i
    intro j
    have hj : w j ∈ univ.image r := im ▸ mem_image_of_mem w (mem_univ j)
    obtain ⟨k,_,he⟩ := mem_image.mp hj
    have := pos k
    have := e' k
    omega
  obtain ⟨a,ha,bend⟩ := monotone_split b hb n
  refine ⟨a,ha,?_⟩
  let q (i : Fin N) := x i-(i.val+1)
  have hc (i : Fin N) (_ : i ∈ univ) :
      (a-y i)+(n-a-2*(i.val+1)) ≤
        (n-x i)+(q i-w i)+(w i-q i)+2*(p i-(i.val+1)) := by
    have := bend i
    have := e i
    have := e' i
    have := hw' i
    dsimp [q,b] at *
    omega
  have h := sum_le_sum hc
  simp only [sum_add_distrib,← mul_sum] at h
  obtain ⟨h₁,h₂⟩ := advance_controls x p r w hx hp hr hw im sw pos e
  dsimp only [q] at h
  dsimp only at h₁ h₂
  omega

end Sorting

lemma sum_excess (f : ℕ → ℕ) (hf : Function.Injective f) (S : Finset ℕ) (n : ℕ) :
    2*(∑ i ∈ S, (f i-n))+2*n*S.card ≤ 2*(∑ i ∈ S, f i)+n*n+n := by
  have h := weight_cap_Y (S.image f) n
  rw [sum_image hf.injOn] at h
  have e : (∑ i ∈ S, ((f i-n)+n)) = ∑ i ∈ S, (f i+(n-f i)) := by
    apply sum_congr rfl
    intro i _
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,sum_add_distrib] at e
  rw [mul_assoc]
  omega

lemma spare (r g : ℕ → ℕ) (ri : Function.Injective r) (gi : Function.Injective g)
    (rel : ∀ i, i+g i=2*r i) (n B : ℕ) (h : n ≤ (((range (2*n)).filter (fun i => r i < n))).card+B) :
    (∑ i ∈ ((range (2*n)).filter (fun i => r i < n)), ((i-n)+(g i-n))) ≤ 2*B*n := by
  let S := ((range (2*n)).filter (fun i => r i < n))
  have sub : S.image r ⊆ range n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (mem_filter.mp hi).2
  have low := sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  rw [sum_image ri.injOn] at low
  have a := sum_excess id Function.injective_id S n
  have b := sum_excess g gi S n
  have e : (∑ i ∈ S, i)+(∑ i ∈ S, g i) = 2*(∑ i ∈ S, r i) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun i _ => rel i)
  simp only [id] at a
  rw [sum_add_distrib]
  change n ≤ S.card+B at h
  change _ ≤ 2*B*n
  dsimp only [S] at a b e low h
  linarith only [a,b,e,low,twice_tri_Q n,Nat.mul_le_mul_left n h]

lemma deadline (r g : ℕ → ℕ) (ri : Function.Injective r) (gi : Function.Injective g)
    (rel : ∀ i, i+g i=2*r i) (ci : Function.Injective (fun i : ℕ => (i:ℤ)-r i))
    (T B : ℕ) (h : ∀ n ≤ T, n ≤ (((range (2*n)).filter (fun i => r i < n))).card+B) : T < 1024*(B+1) := by
  by_contra! hn
  let L := 64*(B+1)
  have hL : 0 < L := by omega
  let c (i : ℕ) := (i:ℤ)-r i
  let inside (i : ℕ) : Prop := -(2*(L:ℤ)) < c i ∧ c i < 2*(L:ℤ)
  let S := ((range (2*(16*L))).filter (fun i => r i < (16*L)))
  let good := S.filter inside
  let bad := S.filter (fun i => ¬ inside i)
  let block (k : ℕ) := S.filter (fun i => ¬ inside i ∧ k*L ≤ r i ∧ r i < (k+1)*L)
  have hblock (k : ℕ) (hk : k ∈ range 16) : (block k).card ≤ 32*B := by
    let n := (k+1)*L
    have hk' : k+1≤16 := mem_range.mp hk
    have hn' : n≤T := (Nat.mul_le_mul_right L hk').trans (by dsimp [L]; omega)
    have sub : block k ⊆ ((range (2*n)).filter (fun i => r i < n)) := by
      intro i hi
      have him : r i<n := (mem_filter.mp hi).2.2.2
      have := rel i
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),him⟩
    have large (i : ℕ) (hi : i ∈ block k) : L ≤ (i-n)+(g i-n) := by
      obtain ⟨hp,hl,_⟩ := (mem_filter.mp hi).2
      have h' : n=k*L+L := by simp [n,add_mul]
      dsimp only [inside,c] at hp
      have := rel i
      omega
    have bound : (block k).card*L ≤ 2*B*n := by
      calc
        _ = ∑ _ ∈ block k, L := by simp
        _ ≤ ∑ i ∈ block k, ((i-n)+(g i-n)) := sum_le_sum large
        _ ≤ _ := (sum_le_sum_of_subset sub).trans (spare r g ri gi rel n B (h n hn'))
    have b : (block k).card ≤ 2*B*(k+1) :=
      Nat.le_of_mul_le_mul_right (by simpa [n,mul_assoc] using bound) hL
    exact b.trans ((Nat.mul_le_mul_left (2*B) hk').trans (by omega))
  have sub : bad ⊆ (range 16).biUnion block := by
    intro i hi
    obtain ⟨hs,hb⟩ := mem_filter.mp hi
    have him : r i<16*L := (mem_filter.mp hs).2
    refine mem_biUnion.mpr ⟨r i/L,mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr him),
      mem_filter.mpr ⟨hs,hb,Nat.div_mul_le_self _ _,?_⟩⟩
    have h₁ := Nat.mod_add_div (r i) L
    have h₂ := Nat.mod_lt (r i) hL
    rw [mul_comm L (r i/L)] at h₁
    rw [add_mul,one_mul]
    omega
  have hbad : bad.card ≤ 512*B :=
    (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum hblock).trans (by simp;omega)))
  have gs : good.image c ⊆ Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hi).2
    dsimp only [inside] at this
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hgood : good.card ≤ 4*L := by
    have he := card_le_card gs
    rw [card_image_of_injective _ (show Function.Injective c from ci),Int.card_Icc] at he
    omega
  have sep : good.card + bad.card = S.card := S.card_filter_add_card_filter_not inside
  have count : 16*L ≤ S.card+B := h _ (by dsimp [L];omega)
  dsimp only [L] at *
  omega

theorem row_deadline {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (x : ℕ) :
    r x < 1024*(3*(2*r x-x)+v+1) := by
  let g (i : ℕ) := 2*r i-i
  let y := g x
  let atY (m : ℕ) := a (m*m+(2*m-y))
  have rel (i : ℕ) : i+g i=2*r i := by have := (hr i).1;dsimp [g];omega
  have gi : Function.Injective g := by
    intro i j e
    have := rel i
    have := rel j
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have ci : Function.Injective (fun i : ℕ => (i:ℤ)-r i) := by
    intro i j e
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
  have ey : y ≤ 2*r x := by dsimp [y,g];omega
  have hit : atY (r x)=v := by
    dsimp [atY,y,g]
    rw [show 2*r x-(2*r x-x)=x by have := (hr x).1;omega]
    exact (hr x).2
  choose p hp using opposite_rows r hr
  let low := (range (r x)).filter (fun t => y ≤ t ∧ atY t<v)
  have lc : low.card ≤ v := by
    have inj : Set.InjOn atY ↑low := by
      intro i hi j hj h
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      exact right_unique (by omega : y ≤ 2*i) (by omega : y ≤ 2*j) h
    have hs : low.image atY ⊆ range v := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp ht).2.2
    have := card_le_card hs
    rwa [card_image_of_injOn inj,card_range] at this
  let one (u : ℕ) := r (p u)+(y-u)
  let two (u : ℕ) := r (p u)+(y-u)/2
  let E := (range y ∪ low) ∪ ((range y).image one ∪ (range y).image two)
  have ec : E.card ≤ 3*y+v := by
    have b := (card_union_le (range y) low)
    have bound := (card_union_le ((range y).image one) ((range y).image two)).trans
      (Nat.add_le_add card_image_le card_image_le)
    have q := (show E.card ≤ _ from card_union_le _ _).trans (Nat.add_le_add b bound)
    rw [card_range] at q
    omega
  have actual (m : ℕ) (hm : m < r x) (hn : m ∉ E) :
      ∃ i, r i=m := by
    have hmy : y ≤ m := le_of_not_gt (fun e =>
      hn (mem_union_left _ (mem_union_left _ (mem_range.mpr e))))
    have hv : v ≤ atY m := le_of_not_gt (fun e =>
      hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hm,hmy,e⟩))))
    have he : v < atY m := lt_of_le_of_ne hv (by
      intro e
      exact hm.ne (right_unique (by omega : y ≤ 2*m) ey (e.symm.trans hit.symm)))
    obtain ⟨t,u,hu,ht,hv',attack⟩ := right_previous (by omega : y ≤ 2*m) he
    have hti : r (2*t-u)=t :=
      actual_left_injective (hr _).1 (by omega : 2*t-u ≤ 2*t) ((hr _).2.trans hv'.symm)
    by_cases e : t=m
    · exact ⟨_,hti.trans e⟩
    have lt : t < m := by omega
    have ne : u ≠ y := by
      rintro rfl
      exact (lt.trans hm).ne (right_unique hu ey (hv'.trans hit.symm))
    have hpu : p u=2*t-u := by
      apply gi
      have hp' : g (p u)=u := hp u
      rw [hp']
      dsimp [g]
      rw [hti]
      omega
    have hul : u < y := by omega
    exfalso
    apply hn
    apply mem_union_right
    rcases attack with h|h|h|h
    · contradiction
    · contradiction
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_range.mpr hul,by dsimp [one];rw [hpu,hti];omega⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨u,mem_range.mpr hul,by dsimp [two];rw [hpu,hti];omega⟩)
  apply deadline r g (row_inj_Y r hr) gi rel ci (r x) (3*y+v)
  intro n hn
  have sub : range n ⊆ (((range (2*n)).filter (fun i => r i < n))).image r ∪ E := by
    intro m hm
    rcases em (m∈E) with h|h
    · exact mem_union_right _ h
    have := mem_range.mp hm
    obtain ⟨i,he⟩ := actual m (by omega) h
    have := (hr i).1
    exact mem_union_left _ (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ec))
  rwa [card_range] at b

theorem short_prefix {v n : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (i : ℕ) (hi : 2*r i-i < n) :
    i < 2048*(3*n+v+1) := by
  have := row_deadline r hr i
  have := (hr i).1
  omega

variable {r : ℕ → ℕ} {v : ℕ}

lemma earlier_count (r : ℕ → ℕ) (N : ℕ) (j : Fin (((range N).filter (fun i => r i < i))).card) :
    (((range ((((range N).filter (fun i => r i < i))).orderEmbOfFin rfl j)).filter (fun i => r i < i))).card = j.val := by
  let x := (((range N).filter (fun i => r i < i))).orderEmbOfFin (k:=(((range N).filter (fun i => r i < i))).card) rfl
  have e : (Iio j).image x = ((range (x j)).filter (fun i => r i < i)) := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      have hm : x t ∈ ((range N).filter (fun i => r i < i)) := orderEmbOfFin_mem _ _ _
      exact mem_filter.mpr ⟨mem_range.mpr (x.strictMono (mem_Iio.mp ht)),(mem_filter.mp hm).2⟩
    intro hi
    obtain ⟨hl,hr⟩ := mem_filter.mp hi
    have hn : x j ∈ ((range N).filter (fun i => r i < i)) := orderEmbOfFin_mem _ _ _
    have hin : i ∈ ((range N).filter (fun i => r i < i)) := mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp hl).trans (mem_range.mp (mem_filter.mp hn).1)),hr⟩
    have him : i ∈ univ.image x := by
      rw [show univ.image x=((range N).filter (fun i => r i < i)) from image_orderEmbOfFin_univ _ _]
      exact hin
    obtain ⟨t,_,rfl⟩ := mem_image.mp him
    exact mem_image.mpr ⟨t,mem_Iio.mpr (x.strictMono.lt_iff_lt.mp (mem_range.mp hl)),rfl⟩
  change (((range (x j)).filter (fun i => r i < i))).card = j.val
  rw [← e,card_image_of_injective _ x.injective,Fin.card_Iio]



theorem finite_price (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (N n : ℕ) :
    ∃ b ≤ n,
      (∑ i ∈ ((range N).filter (fun i => r i < i)), (b-(2*r i-i)))+
      (∑ j ∈ range (((range N).filter (fun i => r i < i))).card, (n-b-2*(j+1))) ≤
        (∑ i ∈ ((range N).filter (fun i => r i < i)), (n-i))+4*((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ) := by
  let x := (((range N).filter (fun i => r i < i))).orderEmbOfFin (k:=(((range N).filter (fun i => r i < i))).card) rfl
  let p (i : Fin (((range N).filter (fun i => r i < i))).card) := x i-r (x i)
  let y (i : Fin (((range N).filter (fun i => r i < i))).card) := 2*r (x i)-x i
  have right (i) : r (x i)<x i := (mem_filter.mp (show x i ∈ ((range N).filter (fun i => r i < i)) from orderEmbOfFin_mem _ _ _)).2
  have ip : Function.Injective p := by
    intro i j h
    have := right i
    have := right j
    apply x.injective
    exact projection_inj_Y r hr _ _ (Or.inl (by dsimp [p] at h;omega))
  obtain ⟨b,hb,cost⟩ := positive_price x p (fun i => r (x i)) y x.strictMono ip
    ((row_inj_Y r hr).comp x.injective) (fun i => Nat.sub_pos_of_lt (right i))
    (by intro i;have := right i;dsimp [p];omega)
    (by intro i;have := (hr (x i)).1;have := right i;dsimp [p,y];omega) n
  have sums (f : ℕ → ℕ) : (∑ i ∈ ((range N).filter (fun i => r i < i)), f i) = ∑ j, f (x j) := by
    have eq : univ.image x=((range N).filter (fun i => r i < i)) := image_orderEmbOfFin_univ _ _
    rw [← sum_image x.injective.injOn,eq]
  refine ⟨b,hb,?_⟩
  rw [sums,sums,sums,← Fin.sum_univ_eq_sum_range (fun j => n-b-2*(j+1))]
  have e (j : Fin (((range N).filter (fun i => r i < i))).card) : (((range (x j)).filter (fun i => r i < i))).card=j.val := earlier_count r N j
  simp only [e]
  exact cost

lemma opposite_inj (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) :
    Function.Injective (fun i => 2*r i-i) := by
  intro i j h
  have := (hr i).1
  have := (hr j).1
  exact projection_inj_Y r hr i j (Or.inr (by dsimp at h;omega))

lemma enough_right (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (n N : ℕ)
    (hN : 2048*(6*n+v+1) ≤ N) : n ≤ (((range N).filter (fun i => r i < i))).card := by
  let g (i : ℕ) := 2*r i-i
  let S := (((range N).filter (fun i => i ≤ r i))).filter (fun i => g i < 2*n)
  have sub : range (2*n) ⊆ S.image g ∪ (((range N).filter (fun i => r i < i))).image g := by
    intro y hy
    obtain ⟨i,e⟩ := opposite_rows r hr y
    change g i=y at e
    subst y
    have hi : i<N := by
      have h := short_prefix r hr i (mem_range.mp hy)
      omega
    rcases le_or_gt i (r i) with l|p
    · exact mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,l⟩,mem_range.mp hy⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,p⟩,rfl⟩)
  have sc : S.card ≤ n := by
    have inj : Set.InjOn (fun i => r i-i) ↑S := by
      intro i hi j hj e
      have := (mem_filter.mp (mem_filter.mp hi).1).2
      have := (mem_filter.mp (mem_filter.mp hj).1).2
      exact projection_inj_Y r hr _ _ (Or.inl (by dsimp at e;omega))
    have st : S.image (fun i => r i-i) ⊆ range n := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have := (mem_filter.mp hi).2
      dsimp [g] at this
      exact mem_range.mpr (by omega)
    have := card_le_card st
    rwa [card_image_of_injOn inj,card_range] at this
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at c
  omega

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

lemma partition_mass (r f : ℕ → ℕ) (hf : Function.Bijective f)
    (half : ∀ i, i ≤ r i → i ≤ f i)
    (n N : ℕ) (hn : n ≤ N) (all : ∀ i, f i < n → i < N) :
    2*(∑ i ∈ ((range N).filter (fun i => r i < i)), (n-f i)) + 2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-f i)) = n*n+n := by
  have s : range n ⊆ (range N).image f := by
    intro x h
    obtain ⟨i,rfl⟩ := hf.2 x
    exact mem_image.mpr ⟨i,mem_range.mpr (all i (mem_range.mp h)),rfl⟩
  have e : (∑ i ∈ range n, (n-i)) = ∑ i ∈ range N, (n-f i) := by
    rw [← sum_image (f:=fun j => n-j) hf.1.injOn]
    exact sum_subset s (by intro i _ hi; simp at hi; omega)
  have h : (∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-f i)) = ∑ i ∈ ((range N).filter (fun i => i ≤ r i)), (n-f i) := by
    apply sum_subset (filter_subset_filter _ (range_mono hn))
    intro i hi him
    have hh := (mem_filter.mp hi).2
    have h₁ := half i hh
    have h₂ : n ≤ i := le_of_not_gt fun ht => him (mem_filter.mpr ⟨mem_range.mpr ht,hh⟩)
    omega
  have eq : range N \ ((range N).filter (fun i => i ≤ r i))=((range N).filter (fun i => r i < i)) := by ext; simp;omega
  rw [h,← mul_add,← eq,sum_sdiff (show ((range N).filter (fun i => i ≤ r i)) ⊆ range N from filter_subset _ _),← e]
  exact weight_full_Y n

lemma half_mass (n a N : ℕ) (ha : a≤n) (hn : n≤N) :
    (n-a)*(n-a) ≤ 4*(∑ j ∈ range N, (n-a-2*(j+1))) + 2*(n-a) := by
  let m := n-a
  let d := m/2
  have sub : range d ⊆ range N := range_mono (by dsimp [d,m]; omega)
  have lo : (∑ _ ∈ range d, m) ≤
      ∑ j ∈ range d, ((n-a-2*(j+1))+2*(j+1)) := by
    apply sum_le_sum
    intro j _
    dsimp [m]
    omega
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,card_range,smul_eq_mul,mul_one] at lo
  have up := sum_le_sum_of_subset (f:=fun j => n-a-2*(j+1)) sub
  change m*m ≤ _ + 2*m
  rcases (show m=2*d ∨ m=2*d+1 by dsimp [d];omega) with h|h <;>
    rw [h] at lo ⊢ <;> linarith only [up,lo,twice_tri_Q d]

lemma other_bound {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (b d : ℕ) : ((2*(∑ i ∈ ((range (b+2*d)).filter (fun i => i ≤ r i)), ((b+2*d)-(2*r i-i)))) : ℕ) ≤ ((2*(∑ i ∈ ((range b).filter (fun i => i ≤ r i)), (b-i))) : ℕ) + 2*(d*d+d) := by
  let S := ((range (b+2*d)).filter (fun i => i ≤ r i))
  let f (i : ℕ) := r i-i
  have hi : Set.InjOn f ↑S := by
    intro i he j hj eq
    have := (mem_filter.mp he).2
    have := (mem_filter.mp hj).2
    exact projection_inj_Y r hr i j (Or.inl (by dsimp [f] at eq;omega))
  have h := weight_cap_Y (S.image f) d
  rw [sum_image hi] at h
  have eq : (∑ i ∈ ((range b).filter (fun i => i ≤ r i)), (b-i)) = ∑ i ∈ S, (b-i) := by
    apply sum_subset (filter_subset_filter _ (range_mono (by omega)))
    intro i h₁ h₂
    have : b ≤ i := le_of_not_gt fun e =>
      h₂ (mem_filter.mpr ⟨mem_range.mpr e,(mem_filter.mp h₁).2⟩)
    omega
  have cost : (∑ i ∈ S, (b+2*d-(2*r i-i))) ≤ ∑ i ∈ S, ((b-i)+2*(d-f i)) := by
    apply sum_le_sum
    intro i he
    have := (mem_filter.mp he).2
    dsimp [f]
    omega
  rw [sum_add_distrib,← mul_sum,← eq] at cost
  dsimp only [S] at cost h eq
  omega

lemma comparison {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n N : ℕ) (hN : 2048*(6*n+v+1) ≤ N) :
    ∃ a ≤ n, 2*((2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-i))) : ℕ) + 2*(a*a+a)+(n-a)*(n-a) ≤
      2*(n*n+n)+2*((2*(∑ i ∈ ((range a).filter (fun i => i ≤ r i)), (a-(2*r i-i)))) : ℕ)+2*(n-a)+16*((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ) := by
  obtain ⟨a,ha,h⟩ := finite_price hr N n
  have hn : n≤N := by omega
  have h1 := partition_mass r id Function.bijective_id (fun _ _ => le_rfl) n N hn
    (fun i hi => hi.trans_le hn)
  have h2 := partition_mass r (fun i => 2*r i-i) ⟨opposite_inj hr,opposite_rows r hr⟩
    (fun i hi => by omega) a N (by omega) (by
      intro i hi
      have := short_prefix r hr i hi
      omega)
  have h3 := half_mass n a _ ha (enough_right hr n N hN)
  refine ⟨a,ha,?_⟩
  simp only [id] at h1
  linarith only [h,h1,h2,h3]

lemma price_step {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n N : ℕ) (hN : 2048*(6*n+v+1) ≤ N) :
    ∃ b : ℕ, 2*b ≤ n+4 ∧
    (((2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-i))) : ℕ):ℝ)-Real.sqrt 2/2*n^2 ≤
      (((2*(∑ i ∈ ((range b).filter (fun i => i ≤ r i)), (b-i))) : ℕ):ℝ)-Real.sqrt 2/2*b^2+8*((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ)+3*n+16 := by
  obtain ⟨a,ha,h⟩ := comparison r hr n N hN
  obtain ⟨b,d,eq,lo,hi,_,hbd⟩ := rounding_Y a
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  have est := Nat.cast_le (α:=ℝ) |>.mpr (other_bound r hr b d)
  rw [← eq] at est
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub ha,Nat.cast_ofNat] at h'
  push_cast at h' est
  have e := (sqrt_split b d lo hi).2
  have he : (a:ℝ)=b+2*(d:ℝ) := by exact_mod_cast eq
  rw [← he] at e
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ s := Real.sqrt_nonneg _
  have convex : (2-s)*(n:ℝ)^2 ≤ s*a^2+((n:ℝ)-a)^2 := by
    have u := mul_nonneg (show 0 ≤ s+1 by positivity) (sq_nonneg ((a:ℝ)-(s-1)*n))
    linear_combination u - (2*(a:ℝ)*n-(s-1)*(n:ℝ)^2)*hs
  have h₁ : (a:ℝ) ≤ n := by exact_mod_cast ha
  have h₂ : 2*(d:ℝ) ≤ n := by exact_mod_cast (by omega : 2*d ≤ n)
  refine ⟨b,by omega,?_⟩
  dsimp [s] at convex
  push_cast
  linarith only [h',est,e,convex,h₁,h₂,Nat.cast_nonneg (α:=ℝ) a]

theorem input_bound {v : ℕ} {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (price : ∃ B : ℕ, ∀ N : ℕ, ((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ) ≤ B*N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (((2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-i))) : ℕ):ℝ) ≤ Real.sqrt 2/2*n^2+D*n := by
  obtain ⟨B,hB⟩ := price
  let E : ℝ := 2048*(7+(v:ℝ))*B
  have e₀ : 0 ≤ E := by dsimp [E]; positivity
  let D := 4*(8*E+20)
  have hd : 80 ≤ D := by dsimp [D]; linarith
  refine ⟨D,by linarith,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · have h₀ : ((2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-i))) : ℕ) ≤ n*n+n := weight_cap_Y (((range n).filter (fun i => i ≤ r i))) n
      have hp : (((2*(∑ i ∈ ((range n).filter (fun i => i ≤ r i)), (n-i))) : ℕ):ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast h₀
      have h₁ : (n:ℝ) < 8 := by exact_mod_cast hn
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,show 0 ≤ Real.sqrt 2/2*(n:ℝ)^2 by positivity]
    let N := 2048*(6*n+v+1)
    obtain ⟨b,hb,h⟩ := price_step r hr n N le_rfl
    have h₁ : (((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ):ℝ) ≤ E*n := by
      have h₂ : N ≤ 2048*(7+v)*n := by
        dsimp [N]
        nlinarith
      have ht := (hB N).trans (Nat.mul_le_mul_left B h₂)
      have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
      push_cast at ht'
      dsimp [E]
      push_cast
      linarith
    have h₂ : 4*(b:ℝ) ≤ 3*n := by exact_mod_cast (by omega : 4*b ≤ 3*n)
    have h₃ : (8:ℝ)≤n := by exact_mod_cast (by omega : 8 ≤ n)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0≤D by linarith)
    have sub := ih b (by omega)
    dsimp [D] at sub h₄ ⊢
    linarith only [h,h₁,h₃,h₄,sub]

lemma shifted_weight {r : ℕ → ℕ} {v : ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C : ℕ) (U : ℕ → Prop) (hU : ∀ i, U i ↔ i+J < r i+C) :
    ∃ H : ℕ, ∀ t : ℕ, 2*(∑ i ∈ (range t).filter U, (t-i)) ≤ ((2*(∑ i ∈ ((range t).filter (fun i => i ≤ r i)), (t-i))) : ℕ)+2*H*t := by
  obtain ⟨B,hb⟩ := narrow_band_Y r hr 0 0 C
  refine ⟨2*B+1,fun t => ?_⟩
  let S := (range t).filter U
  have sub : S ⊆ ((range t).filter (fun i => i ≤ r i)) ∪ range (2*B+1) := by
    intro i hi
    obtain ⟨hit,hu⟩ := mem_filter.mp hi
    by_cases h : i ≤ r i
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,h⟩)
    have := (hU i).mp hu
    have := hb i (by omega) (by omega)
    have := (hr i).1
    exact mem_union_right _ (mem_range.mpr (by omega))
  have h := sum_le_sum_of_subset (f:=fun i => t-i) sub
  have e : (∑ i ∈ ((range t).filter (fun i => i ≤ r i)) ∪ range (2*B+1), (t-i)) +
      (∑ i ∈ ((range t).filter (fun i => i ≤ r i)) ∩ range (2*B+1), (t-i)) =
      (∑ i ∈ ((range t).filter (fun i => i ≤ r i)), (t-i))+(∑ i ∈ range (2*B+1), (t-i)) := sum_union_inter
  have b : (∑ i ∈ range (2*B+1), (t-i)) ≤ ∑ _i ∈ range (2*B+1), t :=
    sum_le_sum (fun i _ => Nat.sub_le _ _)
  rw [sum_const,card_range,smul_eq_mul] at b
  dsimp only [S] at h
  rw [mul_assoc 2 (2*B+1)]
  omega

lemma input_lower {r : ℕ → ℕ} {v : ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (price : ∃ B : ℕ, ∀ N : ℕ, ((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ) ≤ B*N)
    (J C : ℕ) (U : ℕ → Prop) (hU : ∀ i, U i ↔ i+J < r i+C)
    (x : ℕ → ℕ) (hx : StrictMono x) (hu : ∀ i, U (x i)) :
    ∃ A : ℝ, ∀ n : ℕ, -(A*(n:ℝ)) ≤
      2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2 := by
  obtain ⟨D,hd,h⟩ := input_bound hr price
  obtain ⟨B,hB⟩ := shifted_weight hr J C U hU
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5<s := sqrt_bounds_Q.1
  have h₂ : s<3/2 := sqrt_bounds_Q.2
  refine ⟨2*(D+2*B)+1,fun n => ?_⟩
  by_cases hz : n=0
  · simp [hz]
  let t := ⌊s*n⌋₊
  have hp : (t:ℝ) ≤ s*n := Nat.floor_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have hm : s*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he : (t:ℝ) ≤ 2*n := by nlinarith
  have err : s*n^2 ≤ 2*(n:ℝ)*t - s/2*(t:ℝ)^2+1 := by
    have low : (s*(n:ℝ)-t)^2 ≤ 1 := by nlinarith
    have sq : s/2*(s*n-t)^2 ≤ 1 := by nlinarith [sq_nonneg (s*n-t)]
    linear_combination sq + ((n:ℝ)*t-s/2*n^2)*hs
  have b := projection_cut U (fun _ => 0) x
    hx.injective hu n 0 t
  simp only [zero_mul,add_zero] at b
  have bound : 2*n*t ≤ 2*(∑ i ∈ range n, x i)+((2*(∑ i ∈ ((range t).filter (fun i => i ≤ r i)), (t-i))) : ℕ)+2*B*t := by
    have := hB t
    rw [mul_assoc 2 n]
    omega
  have cast := Nat.cast_le (α:=ℝ) |>.mpr bound
  push_cast at cast
  have hh := h t
  push_cast at hh
  dsimp [s] at err
  linarith only [err,cast,hh,hn,mul_le_mul_of_nonneg_left he
    (show 0≤D+2*B by positivity)]

lemma move_square (a b c d C B : ℕ)
    (ha : a ≤ c+C) (hc : c ≤ a+C) (hb : b ≤ d+C) (hd : d ≤ b+C)
    (h : 256*((a-b+(b-a)))^2 ≤ b+B) :
    128*((c-d+(d-c)))^2 ≤ d+(C+B+1024*C^2) := by
  have step : (c-d+(d-c)) ≤ (a-b+(b-a))+2*C := by
    omega
  have high := Nat.pow_le_pow_left step 2
  have cross := sq_nonneg (((a-b:ℕ):ℤ)+((b-a:ℕ):ℤ)-2*C)
  have h' : ((c-d+(d-c)))^2 ≤ 2*((a-b+(b-a)))^2+8*C^2 := by
    have aux : ((a-b+(b-a))+2*C)^2 ≤ 2*((a-b+(b-a)))^2+8*C^2 := by
      zify
      nlinarith only [cross]
    exact high.trans aux
  linarith only [h,h',hb]

lemma prefix_radius (d : ℕ → ℕ) (B : ℕ)
    (h : ∀ i, 128*((d i-i+(i-d i)))^2 ≤ i+B) (n : ℕ) :
    ∃ K : ℕ, 128*K^2 ≤ 2*n+2*B ∧
      ∀ i, i < n ∨ d i < n → i ≤ d i+K ∧ d i ≤ i+K := by
  let K := Nat.sqrt ((2*n+2*B)/128)
  have hk : K^2 ≤ (2*n+2*B)/128 := Nat.le_sqrt'.mp (le_refl _)
  refine ⟨K,by omega,fun i hi => ?_⟩
  have hh := h i
  have hi' : i ≤ 2*n+B := by
    have he : i ≤ d i+(d i-i+(i-d i)) := by omega
    rcases hi with hm|hm
    · omega
    nlinarith [Nat.le_self_pow (by decide : 2≠0) ((d i-i+(i-d i)))]
  have hd : (d i-i+(i-d i)) ≤ K := Nat.le_sqrt'.mpr (by omega)
  omega

lemma prefix_small (d : ℕ → ℕ) (onto : Function.Surjective d) (inj : Function.Injective d)
    (n K : ℕ) (h : ∀ i, i < n ∨ d i < n → i ≤ d i+K ∧ d i ≤ i+K) :
    (∑ i ∈ range n, d i) ≤ (∑ i ∈ range n, i) + K*(2*K) := by
  let S := (range n).image d
  have card : S.card=n := by simp [S,card_image_of_injective _ inj]
  let a := n-K
  have inside : range a ⊆ S := by
    intro y hy
    obtain ⟨i,rfl⟩ := onto y
    have := mem_range.mp hy
    have := h i (Or.inr (by dsimp [a] at *; omega))
    exact mem_image.mpr ⟨i,mem_range.mpr (by dsimp [a] at *; omega),rfl⟩
  have sub : range a ⊆ range n := range_mono (Nat.sub_le _ _)
  have top : (∑ i ∈ S \ range a, i) ≤ ∑ _i ∈ S \ range a, (a+2*K) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_sdiff.mp hi).1
    have := mem_range.mp hj
    have := h j (Or.inl (mem_range.mp hj))
    dsimp [a]
    omega
  have low : (∑ _i ∈ range n \ range a, a) ≤ ∑ i ∈ range n \ range a, i := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun e => (mem_sdiff.mp hi).2 (mem_range.mpr e)
  rw [sum_const,card_sdiff_of_subset inside,card,card_range,smul_eq_mul,mul_add] at top
  rw [sum_const,card_sdiff_of_subset sub,card_range,card_range,smul_eq_mul] at low
  have hK := Nat.mul_le_mul_right (2*K) (show n-a≤K by dsimp [a]; omega)
  rw [← sum_image (f:=fun i : ℕ => i) (s:=range n) inj.injOn]
  change (∑ i ∈ S, i) ≤ _
  rw [← sum_sdiff inside,← sum_sdiff sub]
  omega

lemma variable_sparse (x d : ℕ → ℕ) (K B : ℕ)
    (lower : ∃ A : ℝ, ∀ n : ℕ, -(A*(n:ℝ)) ≤ 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2)
    (hp : Function.Bijective d) (hd : ∀ i, 128*((d i-i+(i-d i)))^2 ≤ i+K)
    (split : ∀ p q : ℕ,
      (∑ i ∈ range (p+q+1), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, (d i+1))+2*(∑ i ∈ range q, (d i+1))+B) : False := by
  let s := Real.sqrt 2
  let G (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-s*n^2
  let A : ℝ := K
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5<s := sqrt_bounds_Q.1
  have h₂ : s<3/2 := sqrt_bounds_Q.2
  have cost (n : ℕ) : 2*(∑ i ∈ range n, ((d i:ℝ)+1)) ≤ (n:ℝ)^2+n+(n:ℝ)/16+2*A := by
    obtain ⟨R,hR,hr⟩ := prefix_radius d K hd n
    have h := Nat.cast_le (α:=ℝ) |>.mpr (prefix_small d hp.2 hp.1 n R hr)
    have hR' : 128*(R:ℝ)^2 ≤ 2*n+2*(K:ℝ) := by exact_mod_cast hR
    have t := congrArg (Nat.cast : ℕ → ℝ) (twice_tri_Q n)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast at h t
    dsimp [A]
    linarith
  apply growing_loss G (10+2*B+6*A) (by dsimp [A]; positivity) (by simp [G])
  · exact lower
  intro n
  obtain ⟨p,q,hp',h⟩ := rounded_quadratic_Q s hs h₁ h₂ n
  refine ⟨p,q,hp',?_⟩
  have e := Nat.cast_le (α:=ℝ) |>.mpr (split p q)
  rw [hp'] at e
  have e' : (p:ℝ)+q=n := by exact_mod_cast hp'
  dsimp [G]
  push_cast at e ⊢
  linarith only [cost p,cost q,e,h,e',h₁,Nat.cast_nonneg (α:=ℝ) p,
    mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma shift_square (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : ∃ B : ℕ, ∀ i, i ≤ r i → 256*(((r i-i)-(((range i).filter (fun i => i ≤ r i))).card+((((range i).filter (fun i => i ≤ r i))).card-(r i-i))))^2 ≤ (((range i).filter (fun i => i ≤ r i))).card+B) (J C : ℕ) :
    ∃ D : ℕ, ∀ i, i+J < r i+C →
      let n := ((range i).filter fun t => t+J < r t+C).card
      let d := r i+C-(i+J)-1
      128*((d-n+(n-d)))^2 ≤ n+D := by
  obtain ⟨K,hk⟩ := h
  obtain ⟨B,hb⟩ := narrow_band_Y r hr 0 0 C
  obtain ⟨A,ha⟩ := narrow_band_Y r hr J 0 (J+1)
  let H := 2*(A+B)+J+C+1
  let U (i : ℕ) := i+J < r i+C
  have high (i : ℕ) (hi : U i) (hn : ¬ i ≤ r i) : i < H := by
    have := hb i (by dsimp [U] at hi; omega) (by omega)
    have := (hr i).1
    dsimp [H]
    omega
  have low (i : ℕ) (hi : i ≤ r i) (hn : ¬ U i) : i < H := by
    have := ha i (by omega) (by dsimp [U] at hn; omega)
    have := (hr i).1
    dsimp [H]
    omega
  refine ⟨H+K+1024*H^2,fun i hi => ?_⟩
  let n := ((range i).filter U).card
  let d := r i+C-(i+J)-1
  have hn : n ≤ (((range i).filter (fun i => i ≤ r i))).card+H := head_diff U (fun i => i ≤ r i) H i high
  have hl : (((range i).filter (fun i => i ≤ r i))).card ≤ n+H := head_diff (fun i => i ≤ r i) U H i low
  have hn' : n ≤ i := by simpa [n] using (card_le_card (show (range i).filter U ⊆ range i from filter_subset _ _))
  change 128*((d-n+(n-d)))^2 ≤ n+_
  by_cases he : i ≤ r i
  · exact move_square (r i-i) (((range i).filter (fun i => i ≤ r i))).card d n H K
      (by dsimp [d,H];omega) (by dsimp [d,H];omega) hl hn (hk i he)
  have hx := high i hi he
  have hd : (d-n+(n-d)) ≤ H := by dsimp [d,H] at *; omega
  nlinarith [Nat.pow_le_pow_left hd 2]

theorem mean_cover
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (left : ∃ B : ℕ, ∀ i, i ≤ r i → 256*(((r i-i)-(((range i).filter (fun i => i ≤ r i))).card+((((range i).filter (fun i => i ≤ r i))).card-(r i-i))))^2 ≤ (((range i).filter (fun i => i ≤ r i))).card+B) (right : ∃ B : ℕ, ∀ N : ℕ, ((∑ i ∈ ((range N).filter (fun i => r i < i)), (i-r i-((((range i).filter (fun i => r i < i))).card+1))) : ℕ) ≤ B*N)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  by_contra hc
  obtain ⟨e,hm,before⟩ := least_absent v c hc
  let J := (-e).toNat
  let C := e.toNat
  let U (i : ℕ) := i+J < r i+C
  let f (i : ℕ) := r i+C-(i+J)
  have miss (i : ℕ) : r i+C≠i+J := by
    intro he
    apply hm
    apply occurs_at_Y r hr _ i
    dsimp [J,C] at he
    omega
  have all (d : ℕ) : ∃ i, U i ∧ f i=d+1 := by
    obtain ⟨i,hi⟩ := ray_label hr (e-((d:ℤ)+1)) (before _ (by omega))
    exact ⟨i,by dsimp [U,J,C];omega,by dsimp [f,J,C];omega⟩
  choose g hg using all
  have gi : Function.Injective g := by
    intro i j he
    have h₁ := (hg i).2
    rw [he,(hg j).2] at h₁
    omega
  have inf : (Set.ofPred U).Infinite :=
    (Set.infinite_range_of_injective gi).mono (by
      rintro _ ⟨i,rfl⟩
      exact (hg i).1)
  let x := Nat.nth U
  have hx : StrictMono x := Nat.nth_strictMono inf
  have ux (i : ℕ) : U (x i) := Nat.nth_mem_of_infinite inf i
  have list (a : ℕ) : U a ↔ ∃ i, x i=a := by
    change a ∈ Set.ofPred U ↔ a ∈ Set.range (Nat.nth U)
    rw [Nat.range_nth_of_infinite inf]
  let d (i : ℕ) := f (x i)-1
  have he (i : ℕ) : f (x i)=d i+1 := by
    have hi := ux i
    dsimp [U] at hi
    dsimp [d,f]
    omega
  have di : Function.Bijective d := by
    constructor
    · intro i j hij
      have h₁ : f (x i)=f (x j) := by rw [he,he,hij]
      have h₂ := ux i
      have h₃ := ux j
      dsimp [U,f] at h₁ h₂ h₃
      exact hx.injective (projection_inj_Y r hr _ _ (Or.inl (by omega)))
    intro t
    obtain ⟨a,ha,hf⟩ := (show ∃ a, U a ∧ f a=t+1 from ⟨g t,hg t⟩)
    obtain ⟨i,rfl⟩ := (list a).mp ha
    exact ⟨i,by rw [he] at hf; omega⟩
  obtain ⟨D,bound⟩ := shift_square hr left J C
  have hb (i : ℕ) : 128*((d i-i+(i-d i)))^2 ≤ i+D := by
    have b := bound (x i) (ux i)
    have hi : ((range (x i)).filter (fun t => t+J < r t+C)).card=i := by
      have e := Nat.count_nth_of_infinite inf i
      rw [Nat.count_eq_card_filter_range] at e
      have eq : (range (x i)).filter U = (range (x i)).filter (fun t => t+J < r t+C) := by
        ext t
        simp [U]
      rw [← eq]
      exact e
    dsimp only at b
    rw [hi] at b
    exact b
  obtain ⟨B,hB⟩ := prefix_margin hr J C miss U (fun _ => Iff.rfl) f (fun _ => rfl)
  apply variable_sparse x d D B (input_lower hr right J C U (fun _ => Iff.rfl) x hx ux) di hb
  intro p q
  have h' := sparse_prefix U f x hx list 0 B hB p q
  simpa only [he,zero_add] using h'


/-- Linear total advance on the strictly positive side. -/
def H1 : Prop := ∀ v : ℕ, 2 ≤ v → ∀ r : ℕ → ℕ,
  (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) → ∃ B : ℕ, ∀ N : ℕ,
  (∑ i ∈ (range N).filter (fun i => r i < i),
    (i-r i-(((range i).filter (fun t => r t < t)).card+1))) ≤ B*N

/-- A square-root envelope on the nonpositive side, including zero. -/
def H2 : Prop := ∀ v : ℕ, 2 ≤ v → ∀ r : ℕ → ℕ,
  (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) → ∃ B : ℕ, ∀ i, i ≤ r i →
    let j := ((range i).filter (fun t => t ≤ r t)).card
    let d := r i-i
    256*(d-j+(j-d))^2 ≤ j+B

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H2 := by
  intro h₁ h₂ v hv _ c _ _
  choose r hr using fun i => actual_left_rays i v
  exact mean_cover hr (h₂ v hv r hr) (h₁ v hv r hr) c

end OMA.R_oeis_a286297_R1_H2_R1_H2_R2
