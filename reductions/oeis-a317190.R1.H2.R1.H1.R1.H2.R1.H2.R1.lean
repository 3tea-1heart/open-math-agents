import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a317190.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step oeis-a317190.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A converse estimate for the two offset directions

The array is A274528 and its diagonal is A317190.
See https://oeis.org/A317190 and https://oeis.org/A269526,
including the row and column permutation theorems.

For each label choose its position f n in column n. Suppose its
larger coordinate is rarely much SMALLER than s times the absolute
offset, in the sense of a subquadratic sum of positive deficits.
The hypotheses ask for this separately in columns and rows.
Neither asks for even a single prescribed nonzero offset to occur.

Conversely, we bound the number of offsets d in [1,t] whose larger
coordinate is too LARGE or which have no occurrence. Charge each
column n below N = 4t the weight N-n. The distinct signed offsets
cover these weights up to the positive deficits, using the two
triangular profiles (N-sd)₊ and (N-(s-1)d)₊. Their areas add up to
exactly N²/2. Each missing or late positive offset costs extra weight,
even when no queen was selected there. Transpose and take the union.

The two one-sided mean estimates are still conjectural.
-/

open Finset Filter Classical OMA.S_oeis_a317190

private lemma integer_mass (X : Finset ℕ) (hx : ∀ i ∈ X, 0 < i) :
    (X.card : ℝ)^2 ≤ 2 * ∑ i ∈ X, (i : ℝ) := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert a X ha ih =>
    have hnot : a ∉ X := fun h => (ha a h).false
    have hsub : insert a X ⊆ Icc 1 a := by
      intro i hi
      refine mem_Icc.mpr ⟨hx i hi, ?_⟩
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact (ha i h).le
    have c := card_le_card hsub
    rw [card_insert_of_notMem hnot, Nat.card_Icc] at c
    have b : (X.card:ℝ)+1 ≤ a := by exact_mod_cast (show X.card+1 ≤ a by omega)
    have old := ih fun i hi => hx i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem hnot, sum_insert hnot]
    push_cast
    nlinarith

private lemma triangle (X : Finset ℕ) (T b : ℝ) (ht : 0 ≤ T) (hb : 0 < b) :
    (∑ i ∈ X, max 0 (T-b*i)) ≤ T^2/(2*b)+T := by
  let A : Finset ℕ := (X.erase 0).filter fun i : ℕ => b*(i:ℝ) ≤ T
  have hsub : A ⊆ X.erase 0 := filter_subset _ _
  have reduced : (∑ i ∈ X.erase 0, max 0 (T-b*i)) = ∑ i ∈ A, (T-b*i) := by
    calc
      _ = ∑ i ∈ A, max 0 (T-b*i) := by
        symm
        apply sum_subset hsub
        intro i hi hn
        have : ¬ b*i ≤ T := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
        exact max_eq_left (by linarith)
      _ = _ := sum_congr rfl fun i hi => max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2)
  have mass := integer_mass A fun i hi => Nat.pos_of_ne_zero (mem_erase.mp (hsub hi)).1
  have upper : (∑ i ∈ A, (T-b*i)) ≤ T^2/(2*b) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
    nlinarith only [sq_nonneg (T-b*A.card), mul_le_mul_of_nonneg_left mass (sq_nonneg b)]
  by_cases hz : 0 ∈ X
  · rw [← add_sum_erase X _ hz, reduced]
    simp only [Nat.cast_zero, mul_zero, sub_zero, max_eq_right ht]
    linarith
  · rw [erase_eq_of_notMem hz] at reduced
    linarith

private lemma total_weight (N : ℕ) :
    (N:ℝ)^2/2 ≤ ∑ i ∈ range N, ((N:ℝ)-i) := by
  have e : 2 * (∑ i ∈ range N, (i:ℝ)) + N = (N:ℝ)^2 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      nlinarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

private lemma sweep (a : ℕ → ℕ → ℕ) (v : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, a (f n) n = v)
    (hd : ∀ i j, f i + j = f j + i → i = j)
    (t N : ℕ) (s u h : ℝ) (hs : 1 < s)
    (hrec : 1/(2*s)+1/(2*(s-1)) = 1/2)
    (hu : h ≤ u) (hT : s*t+h ≤ N) :
    let E := fun n : ℕ => max 0
      ((if f n ≤ n then s*((n-f n : ℕ):ℝ) else (s-1)*((f n-n : ℕ):ℝ)) - n)
    let B := (Icc 1 t).filter (fun d => ¬∃ k : ℕ, a k (k+d) = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u)
    (B.card : ℝ)*h ≤ (∑ n ∈ range N, E n) + 2*N := by
  intro E B
  let U := (range N).filter (fun n => f n ≤ n)
  let L := (range N).filter (fun n => ¬ f n ≤ n)
  let D := fun n => n-f n
  let F := fun n => f n-n
  let A := U.image D ∪ B
  let W := fun i : ℕ => max 0 ((N:ℝ)-s*i) - if i ∈ B then h else 0
  let Y := fun i : ℕ => max 0 ((N:ℝ)-(s-1)*i)
  let Z := fun n : ℕ => (N:ℝ)-n-E n
  have injU : Set.InjOn D U := by
    intro i hi j hj eq
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold D at eq
    apply hd
    omega
  have injL : Set.InjOn F L := by
    intro i hi j hj eq
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold F at eq
    apply hd
    omega
  have nW (i : ℕ) : 0 ≤ W i := by
    unfold W
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
      have hle : (i:ℝ) ≤ t := by exact_mod_cast hi'
      exact sub_nonneg.mpr (le_trans (by nlinarith : h ≤ (N:ℝ)-s*i) (le_max_right _ _))
    · rw [if_neg hi, sub_zero]
      exact le_max_left _ _
  have top : (∑ n ∈ U, Z n) ≤ ∑ i ∈ A, W i := by
    calc
      _ ≤ ∑ n ∈ U, W (D n) := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_filter.mp hn).2
        have hE : s*D n-n ≤ E n := by
          unfold E
          rw [if_pos hn']
          exact le_max_right _ _
        have hE0 : 0 ≤ E n := le_max_left _ _
        have hmax : (N:ℝ)-s*D n ≤ max 0 ((N:ℝ)-s*D n) := le_max_right _ _
        unfold W Z
        by_cases hb : D n ∈ B
        · rw [if_pos hb]
          have late : s*D n+u < (n:ℝ) := by
            by_contra! he
            have hn2 : f n+D n = n := Nat.add_sub_of_le hn'
            exact (mem_filter.mp hb).2 ⟨f n, by rw [hn2]; exact hf n, by rw [hn2]; exact he⟩
          linarith only [late,hu,hmax,hE0]
        · rw [if_neg hb]
          linarith only [hmax,hE]
      _ = ∑ i ∈ U.image D, W i := (sum_image injU).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun i _ _ => nW i)
  have bot : (∑ n ∈ L, Z n) ≤ ∑ i ∈ L.image F, Y i := by
    rw [sum_image injL]
    apply sum_le_sum
    intro n hn
    have hn' := (mem_filter.mp hn).2
    have he : (s-1)*F n-n ≤ E n := by
      unfold E
      rw [if_neg hn']
      exact le_max_right _ _
    have hy : (N:ℝ)-(s-1)*F n ≤ Y (F n) := le_max_right _ _
    unfold Z
    linarith only [hy,he]
  have upper := triangle A N s (by positivity) (by linarith)
  have lower := triangle (L.image F) N (s-1) (by positivity) (by linarith)
  have decomp : (∑ i ∈ A, W i) =
      (∑ i ∈ A, max 0 ((N:ℝ)-s*i)) - (B.card:ℝ)*h := by
    have hb : A.filter (fun i => i ∈ B) = B := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h' => mem_union_right _ h')
    unfold W
    rw [sum_sub_distrib, ← sum_filter, hb, sum_const, nsmul_eq_mul]
  rw [decomp] at top
  have comb : (∑ n ∈ U, Z n)+(∑ n ∈ L, Z n) =
      (∑ n ∈ range N, ((N:ℝ)-n)) - (∑ n ∈ range N, E n) := by
    rw [← sum_sub_distrib]
    exact sum_filter_add_sum_filter_not (range N) (fun n => f n ≤ n) Z
  have area : (N:ℝ)^2/(2*s)+(N:ℝ)^2/(2*(s-1)) = (N:ℝ)^2/2 := by
    rw [div_eq_mul_one_div ((N:ℝ)^2) (2*s), div_eq_mul_one_div ((N:ℝ)^2) (2*(s-1)),
      ← mul_add, hrec]
    ring
  unfold Y at bot
  linarith only [top,bot,upper,lower,comb,total_weight N,area]

/-- Positive deficits for the occurrence in each column. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ f : ℕ → ℕ, (∀ n, a (f n) n = v) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        let s := (3+Real.sqrt 5)/2
        (∑ n ∈ range N, max 0 ((if f n ≤ n then s*((n-f n : ℕ):ℝ)
          else (s-1)*((f n-n : ℕ):ℝ)) - n)) ≤ ε*N^2

/-- Positive deficits for the occurrence in each row. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ f : ℕ → ℕ, (∀ n, a n (f n) = v) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        let s := (3+Real.sqrt 5)/2
        (∑ n ∈ range N, max 0 ((if f n ≤ n then s*((n-f n : ℕ):ℝ)
          else (s-1)*((f n-n : ℕ):ℝ)) - n)) ≤ ε*N^2

theorem main : H1 → H2 → OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hc hr a _ ha v δ hδ
  obtain ⟨f,hf,af⟩ := hc a ha v
  obtain ⟨g,hg,ag⟩ := hr a ha v
  let s := (3+Real.sqrt 5)/2
  have hs : 1 < s := by unfold s; linarith [Real.sqrt_nonneg 5]
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs3 : s ≤ 3 := by unfold s; nlinarith
  have hrec : 1/(2*s)+1/(2*(s-1)) = 1/2 := by
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s-1 := by linarith
    field_simp
    unfold s
    nlinarith only [hsq]
  let e := min δ 1
  have he : 0 < e := lt_min hδ one_pos
  have he₁ : e ≤ 1 := min_le_right _ _
  have heδ : e ≤ δ := min_le_left _ _
  let ε := e^2/64
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((af ε hε).and (ag ε hε))
  obtain ⟨M,hM⟩ := exists_nat_gt (32/e^2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with t ht mt
  have tc : 32/e^2 < (t:ℝ) := hM.trans_le (by exact_mod_cast mt)
  have tp : 0 < (t:ℝ) := lt_trans (by positivity : 0 < 32/e^2) tc
  have hu : e*t ≤ δ*t := mul_le_mul_of_nonneg_right heδ tp.le
  have ht4 : s*t+e*t ≤ ((4*t:ℕ):ℝ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hs3 tp.le,
      mul_le_mul_of_nonneg_right he₁ tp.le]
  have df : ∀ i j, f i + j = f j + i → i = j := fun i j heq =>
    (OMA.R_oeis_a317190_R1.diag_inj ha heq ((hf i).trans (hf j).symm)).2
  have dg : ∀ i j, g i + j = g j + i → i = j := fun i j heq =>
    (OMA.R_oeis_a317190_R1.diag_inj ha (show i+g j=j+g i by omega)
      ((hg i).trans (hg j).symm)).1
  let P := fun d : ℕ => ∃ k : ℕ, a k (k+d) = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+δ*t
  let Q := fun d : ℕ => ∃ k : ℕ, a (k+d) k = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+δ*t
  let U := (Icc 1 t).filter fun d => ¬ P d
  let L := (Icc 1 t).filter fun d => ¬ Q d
  let B := (Icc 1 t).filter fun d => ¬ (P d ∧ Q d)
  have bounds := hN (4*t) (by omega)
  have top : (U.card:ℝ)*(e*t) ≤ ε*((4*t:ℕ):ℝ)^2+2*((4*t:ℕ):ℝ) :=
    (sweep a v f hf df t (4*t) s (δ*t) (e*t) hs hrec hu ht4).trans
      (add_le_add_left bounds.1 _)
  have bot : (L.card:ℝ)*(e*t) ≤ ε*((4*t:ℕ):ℝ)^2+2*((4*t:ℕ):ℝ) :=
    (sweep (fun r c => a c r) v g hg dg t (4*t) s (δ*t) (e*t) hs hrec hu ht4).trans
      (add_le_add_left bounds.2 _)
  have sub : B ⊆ U ∪ L := by
    intro d hd
    obtain ⟨hdt,hm⟩ := mem_filter.mp hd
    by_cases hp : P d
    · exact mem_union_right _ (mem_filter.mpr ⟨hdt,fun hq => hm ⟨hp,hq⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hdt,hp⟩)
  have bound : (B.card:ℝ) ≤ U.card+(L.card:ℝ) :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le U L)
  change (B.card:ℝ) ≤ δ*t
  apply le_trans _ hu
  apply le_of_mul_le_mul_right _ (by positivity : 0 < e*t)
  have large := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity : 0 < e^2)).mp tc).le tp.le
  have both := mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ e*t)
  unfold ε at top bot
  push_cast at top bot
  nlinarith only [large,both,top,bot]

end OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1_H2_R1
