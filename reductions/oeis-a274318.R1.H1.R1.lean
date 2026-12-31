import OMAReductions.R_oeis_a274318_R1

-- Reduction oeis-a274318.R1.H1.R1 of step oeis-a274318.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a274318_R1_H1_R1

/-!
## Repeated attacks on the main diagonal

For each of 1, 3, 5, 7 and 9 we certify an explicit diagonal entry by
checking the triangle r+c ≤ 20 and proving agreement with every greedy T.

For larger odd v the two remaining questions concern only off-diagonal
occurrences. At index n count one overlap when v has appeared earlier
in both row n and column n. Count a second when v has appeared earlier
on the antidiagonal through (n,n) and in at least one of the two axes.
A triple attack therefore contributes two.

If v is absent from the diagonal, each n with T n n > v must have an
attack by the least-available-value rule. There are at most v exceptions.
Weight the attacks by 1/n. A copy at (r,c) can attack at max(r,c) and,
only for r > c with even difference, at (r+c)/2. The pointwise inequality
in price pays for those two attacks with reciprocals of the column, row,
positive and negative differences and half the even positive difference.
All nonzero indices in each of these five sums are distinct. This bounds
the total weight of overlaps by (269/4000) H(N) + 1 + v.

By summation by parts, each ordinary count ≥ N/29 for all sufficiently
large N contributes weight ≥ H(N)/29 up to an additive constant.
Since 2/29 > 269/4000, the two open estimates imply a diagonal hit.
-/

open Finset Filter OMA.S_oeis_a274318
open scoped Classical

lemma short_side (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    1/b ≤ 13/20*(1/a) + 1/8*(1/b) + 167/10000*(1/(b-a)) := by
  have h := sub_pos.mpr hb
  have h' := ha.trans hb
  field_simp
  nlinarith only [sq_nonneg (334*a - 2083*(b-a)), sq_nonneg (b-a)]

lemma other_side (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    1/b ≤ 13/20*(1/b) + 1/8*(1/a) + 567/10000*(1/(b-a)) := by
  have h := sub_pos.mpr hb
  have h' := ha.trans hb
  field_simp
  nlinarith only [sq_nonneg (1134*a - 1683*(b-a)), sq_nonneg (b-a)]

lemma with_midpoint (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    1/b + 2/(a+b) ≤ 13/20*(1/a) + 1/8*(1/b) + 4544/10000*(1/(b-a)) := by
  have h := sub_pos.mpr hb
  have h' := ha.trans hb
  field_simp
  nlinarith only [mul_nonneg ha.le (sq_nonneg (40*a - 39*(b-a))),
    mul_nonneg h.le (sq_nonneg (1370720*a - 1334528*(b-a))),
    mul_nonneg h.le (sq_nonneg (b-a))]

/-- A reciprocal budget for a single occurrence. Inverses at zero contribute zero. -/
lemma price (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    let R := if c < r then r else 0
    let C := if r < c then c else 0
    let M := if c < r ∧ (r+c)%2=0 then (r+c)/2 else 0
    let U := r-c
    let L := c-r
    let E := if (r-c)%2=0 then (r-c)/2 else 0
    (1:ℝ)/R + 1/C + 1/M ≤ 13/20*(1/(c:ℝ)) + 1/8*(1/(r:ℝ)) +
      167/10000*(1/(U:ℝ)) + 567/10000*(1/(L:ℝ)) + 4377/20000*(1/(E:ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rcases lt_trichotomy c r with h | h | h
  · have hcr : (c : ℝ) < r := by exact_mod_cast h
    have h0 : c-r = 0 := by omega
    by_cases e : (r-c)%2=0
    · have e' : (r+c)%2=0 := by omega
      have s1 : (↑((r+c)/2 : ℕ) : ℝ) = ((c:ℝ)+r)/2 := by
        rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]; exact_mod_cast (by omega : (r+c)/2*2 = c+r)
      have s2 : (↑((r-c)/2 : ℕ) : ℝ) = ((r:ℝ)-c)/2 := by
        rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), ← Nat.cast_sub h.le]
        exact_mod_cast (by omega : (r-c)/2*2 = r-c)
      simp only [h,not_lt.mpr h.le,e,e',h0,and_self,if_pos, if_false, s1,s2,
        Nat.cast_zero,div_zero, Nat.cast_sub h.le, div_div_eq_mul_div, one_mul, mul_zero, add_zero]
      have hmid := with_midpoint c r hc' hcr
      simp only [div_eq_mul_inv] at hmid ⊢
      linarith only [hmid]
    · have e' : (r+c)%2≠0 := by omega
      simp only [h,not_lt.mpr h.le,e,e',h0,and_false,if_true,if_false,
        Nat.cast_zero,div_zero, Nat.cast_sub h.le,mul_zero,add_zero]
      exact short_side c r hc' hcr
  · subst r
    simp only [lt_self_iff_false,false_and,if_false,tsub_self, Nat.cast_zero,
      div_zero,add_zero, Nat.zero_mod, if_true, Nat.zero_div]
    positivity
  · have hrc : (r : ℝ) < c := by exact_mod_cast h
    have h0 : r-c = 0 := by omega
    simp only [h,not_lt.mpr h.le,h0,false_and,if_true,if_false, Nat.cast_zero,div_zero,
      Nat.cast_sub h.le,mul_zero,add_zero,zero_add,Nat.zero_mod,Nat.zero_div]
    exact other_side r c hr' hrc


lemma cost_identity (n : ℕ) :
    ∑ i ∈ Icc 1 n, (1:ℝ)/i = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp

/-- Bound a sum using an index that is injective away from its zero fiber. -/
lemma inject_cost {α : Type} (S : Finset α) (f : α → ℕ) (m : ℕ)
    (hf : ∀ x ∈ S, f x ≤ m)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → f x ≠ 0 → x = y) :
    ∑ x ∈ S, (1:ℝ)/f x ≤ (harmonic m : ℝ) := by
  let F := S.filter fun x => f x ≠ 0
  have hi : Set.InjOn f F := by
    intro x hx y hy h
    exact hinj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h (mem_filter.mp hx).2
  have he : ∑ x ∈ S, (1:ℝ)/f x = ∑ x ∈ F, (1:ℝ)/f x := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro x hx h
    have hf0 : f x = 0 := by by_contra ne; exact h (mem_filter.mpr ⟨hx,ne⟩)
    simp [hf0]
  rw [he, ← sum_image (f := fun i : ℕ => (1:ℝ)/i) hi, ← cost_identity]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_filter.mp hx).2, hf x (mem_filter.mp hx).1⟩

lemma cover_cost {α : Type} (S : Finset α) (f : α → ℕ) (A : Finset ℕ)
    (h : ∀ i ∈ A, ∃ p ∈ S, f p = i) :
    ∑ i ∈ A, (1:ℝ)/i ≤ ∑ p ∈ S, (1:ℝ)/f p := by
  by_cases ha : A.Nonempty
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨p,_,_⟩ := h i hi
    let _ : Nonempty α := ⟨p⟩
    choose! g hg eq using h
    have hinj : Set.InjOn g A := by
      intro x hx y hy he
      exact (eq x hx).symm.trans ((congrArg f he).trans (eq y hy))
    have sub : A.image g ⊆ S := by
      intro x hx
      obtain ⟨a,h,rfl⟩ := mem_image.mp hx
      exact hg a h
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun i hi => by rw [eq i hi])
  · rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
    exact sum_nonneg fun _ _ => by positivity

lemma same_value (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) {r c s d : ℕ}
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (h : T r c = T s d) (hl : SameLine r c s d) : (r,c) = (s,d) := by
  have h1 : ¬Precedes r c s d := fun hp =>
    (OMA.R_oeis_a274318_R1.mem T hT s d hs hd).2 _ _ hr hc hp hl h
  have h2 : ¬Precedes s d r c := fun hp =>
    (OMA.R_oeis_a274318_R1.mem T hT r c hr hc).2 _ _ hs hd hp
      (by unfold SameLine at *; omega) h.symm
  unfold Precedes at h1 h2
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- All relevant copies for indices through N lie in the square of side 2N. -/
lemma charge_sum (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v N : ℕ)
    (S : Finset (ℕ × ℕ))
    (spec : ∀ p ∈ S, (1 ≤ p.1 ∧ p.1 ≤ 2*N) ∧ (1 ≤ p.2 ∧ p.2 ≤ 2*N) ∧ T p.1 p.2 = v) :
    let R := fun p : ℕ × ℕ => if p.2 < p.1 then p.1 else 0
    let C := fun p : ℕ × ℕ => if p.1 < p.2 then p.2 else 0
    let M := fun p : ℕ × ℕ => if p.2 < p.1 ∧ (p.1+p.2)%2=0 then (p.1+p.2)/2 else 0
    (∑ p ∈ S, (1:ℝ)/R p) + (∑ p ∈ S, (1:ℝ)/C p) + (∑ p ∈ S, (1:ℝ)/M p) ≤
      269/4000 * (harmonic N : ℝ) + (harmonic N : ℝ) + 1 := by
  intro R C M
  let U := fun p : ℕ × ℕ => p.1 - p.2
  let L := fun p : ℕ × ℕ => p.2 - p.1
  let E := fun p : ℕ × ℕ => if (p.1-p.2)%2 = 0 then (p.1-p.2)/2 else 0
  have unique (x : ℕ × ℕ) (hx : x ∈ S) (y : ℕ × ℕ) (hy : y ∈ S)
      (h : SameLine x.1 x.2 y.1 y.2) : x = y :=
    same_value T hT (spec x hx).1.1 (spec x hx).2.1.1 (spec y hy).1.1
      (spec y hy).2.1.1 ((spec x hx).2.2.trans (spec y hy).2.2.symm) h
  have row := inject_cost S Prod.fst (2*N) (fun x h => (spec x h).1.2)
    (fun x hx y hy he _ => unique x hx y hy (.inl he))
  have col := inject_cost S Prod.snd (2*N) (fun x h => (spec x h).2.1.2)
    (fun x hx y hy he _ => unique x hx y hy (.inr (.inl he)))
  have pos := inject_cost S U (2*N)
    (fun x hx => (Nat.sub_le _ _).trans (spec x hx).1.2)
    (fun x hx y hy he hn => unique x hx y hy (by unfold SameLine; dsimp [U] at he hn; omega))
  have neg := inject_cost S L (2*N)
    (fun x hx => (Nat.sub_le _ _).trans (spec x hx).2.1.2)
    (fun x hx y hy he hn => unique x hx y hy (by unfold SameLine; dsimp [L] at he hn; omega))
  have ev : ∑ p ∈ S, (1:ℝ)/E p ≤ (harmonic N : ℝ) := by
    apply inject_cost
    · intro x hx
      have := (spec x hx).1.2
      dsimp [E]; split <;> omega
    · intro x hx y hy he hn
      apply unique x hx y hy
      unfold SameLine
      dsimp [E] at he hn
      split_ifs at * <;> omega
  have total : (∑ p ∈ S, ((1:ℝ)/R p + 1/C p + 1/M p)) ≤
      ∑ p ∈ S, (13/20*(1/(p.2:ℝ)) + 1/8*(1/(p.1:ℝ)) +
      167/10000*(1/(U p:ℝ)) + 567/10000*(1/(L p:ℝ)) + 4377/20000*(1/(E p:ℝ))) :=
    sum_le_sum fun p hp => price _ _ (spec p hp).1.1 (spec p hp).2.1.1
  simp only [sum_add_distrib, ← mul_sum] at total
  have hbound : (harmonic (2*N) : ℝ) ≤ (harmonic N : ℝ) + 1 := by
    rw [← cost_identity, ← cost_identity, two_mul]
    have hu : Icc 1 (N+N) = Icc 1 N ∪ Icc (N+1) (N+N) := by
      ext i; simp; omega
    rw [hu,sum_union (by rw [disjoint_left]; simp; omega)]
    refine add_le_add le_rfl ?_
    have hu' := sum_le_card_nsmul (Icc (N+1) (N+N)) (fun i : ℕ => (1:ℝ)/i)
      (1/(N+1:ℕ)) (fun i hi => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Icc.mp hi).1))
    refine hu'.trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc, show N+N+1-(N+1)=N by omega]
    push_cast
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  linarith only [total, pos, neg, row, col, ev, hbound]

set_option maxHeartbeats 800000 in
/-- A missed value leaves little room for repeated attacks. -/
lemma obstruction (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v : ℕ) (hv : 1 ≤ v)
    (miss : ∀ n, 1 ≤ n → T n n ≠ v) (N : ℕ) :
  let R := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T n c = v
  let C := fun n : ℕ => ∃ r : ℕ, 1 ≤ r ∧ r < n ∧ T r n = v
  let M := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T (2*n-c) c = v
  (∑ n ∈ Icc 1 N with R n ∧ C n, (1:ℝ)/n) +
    (∑ n ∈ Icc 1 N with (R n ∨ C n) ∧ M n, (1:ℝ)/n) ≤
      269/4000 * (harmonic N : ℝ) + 1 + v := by
  intro R C M
  let A := (Icc 1 N).filter R
  let B := (Icc 1 N).filter C
  let D := (Icc 1 N).filter M
  let X := (Icc 1 N).filter fun n => T n n < v
  have cover : Icc 1 N ⊆ ((A ∪ B) ∪ D) ∪ X := by
    intro n hn
    obtain ⟨h,hl⟩ := mem_Icc.mp hn
    by_cases he : T n n < v
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,he⟩)
    refine mem_union_left _ ?_
    by_contra hout
    have key : T n n ≤ v := by
      rw [hT n n h h]
      apply Nat.sInf_le
      refine ⟨hv, ?_⟩
      intro r c hr hc hpre line heq
      unfold Precedes at hpre
      rcases line with h1 | h2 | h3 | h4
      · apply hout
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨hn, c, hc, by omega, by simpa [h1] using heq⟩))
      · apply hout
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hn, r, hr, by omega, by simpa [h2] using heq⟩))
      · apply hout
        exact mem_union_right _ (mem_filter.mpr
          ⟨hn,c,hc,by omega,by rwa [show 2*n-c=r by omega]⟩)
      · rw [show r=c by omega] at heq
        exact miss c hc heq
    exact miss n h (le_antisymm key (by omega))
  have hx : ∑ n ∈ X, (1:ℝ)/n ≤ v := by
    have cc : X.card ≤ (range v).card := by
      apply card_le_card_of_injOn (fun n => T n n)
      · exact fun n h => mem_range.mpr (mem_filter.mp h).2
      · intro n hn m hm he
        have h1 := (mem_Icc.mp (mem_filter.mp hn).1).1
        have h2 := (mem_Icc.mp (mem_filter.mp hm).1).1
        exact congrArg Prod.fst (same_value T hT h1 h1 h2 h2 he
          (by unfold SameLine; omega))
    rw [card_range] at cc
    have b := sum_le_card_nsmul X (fun n : ℕ => (1:ℝ)/n) 1 (by
      intro n hn
      have hh := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) (by exact_mod_cast hh) |>.trans (by norm_num))
    simpa using b.trans (show X.card • (1:ℝ) ≤ v by simpa using (Nat.cast_le.mpr cc : (X.card:ℝ) ≤ v))
  let S := ((Icc 1 (2*N)) ×ˢ (Icc 1 (2*N))).filter fun p => T p.1 p.2 = v
  have spec : ∀ p ∈ S, (1 ≤ p.1 ∧ p.1 ≤ 2*N) ∧ (1 ≤ p.2 ∧ p.2 ≤ 2*N) ∧ T p.1 p.2 = v := by
    intro p hp
    simpa only [S, mem_filter, mem_product, mem_Icc, and_assoc] using hp
  have a := cover_cost S (fun p => if p.2 < p.1 then p.1 else 0) A (by
    intro n hn
    obtain ⟨h,c,hc,hcn,ht⟩ := mem_filter.mp hn
    have h' := mem_Icc.mp h
    exact ⟨(n,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr (by dsimp; omega), mem_Icc.mpr (by dsimp; omega)⟩,ht⟩,by simp [hcn]⟩)
  have b := cover_cost S (fun p => if p.1 < p.2 then p.2 else 0) B (by
    intro n hn
    obtain ⟨h,r,hr,hrn,ht⟩ := mem_filter.mp hn
    have h' := mem_Icc.mp h
    exact ⟨(r,n),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr (by dsimp; omega), mem_Icc.mpr (by dsimp; omega)⟩,ht⟩,by simp [hrn]⟩)
  have d := cover_cost S (fun p => if p.2 < p.1 ∧ (p.1+p.2)%2=0 then (p.1+p.2)/2 else 0) D (by
    intro n hn
    obtain ⟨h,c,hc,hcn,ht⟩ := mem_filter.mp hn
    have h' := mem_Icc.mp h
    exact ⟨(2*n-c,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr (by dsimp; omega), mem_Icc.mpr (by dsimp; omega)⟩,ht⟩,by dsimp; split <;> omega⟩)
  have hcost : (∑ n ∈ A, (1:ℝ)/n) + (∑ n ∈ B, (1:ℝ)/n) + (∑ n ∈ D, (1:ℝ)/n) ≤
      269/4000 * (harmonic N : ℝ) + (harmonic N : ℝ) + 1 :=
    (add_le_add (add_le_add a b) d).trans (charge_sum T hT v N S spec)
  have hc : (harmonic N : ℝ) ≤ ∑ i ∈ ((A ∪ B) ∪ D) ∪ X, (1:ℝ)/i :=
    (cost_identity N).symm.le.trans (sum_le_sum_of_subset_of_nonneg cover (by intros; positivity))
  have h0 : 0 ≤ ∑ n ∈ ((A ∪ B) ∪ D) ∩ X, (1:ℝ)/n := sum_nonneg fun _ _ => by positivity
  have eq1 : ((Icc 1 N).filter fun n => R n ∧ C n) = A ∩ B := by
    ext n; simp [A,B]; tauto
  have eq2 : ((Icc 1 N).filter fun n => (R n ∨ C n) ∧ M n) = (A ∪ B) ∩ D := by
    ext n
    simp only [A,B,D,mem_inter,mem_union,mem_filter]
    constructor
    · rintro ⟨h,h' | h',hm⟩
      · exact ⟨Or.inl ⟨h,h'⟩,h,hm⟩
      · exact ⟨Or.inr ⟨h,h'⟩,h,hm⟩
    · rintro ⟨⟨_,hr⟩ | ⟨_,hc⟩,h,hm⟩
      · exact ⟨h,Or.inl hr,hm⟩
      · exact ⟨h,Or.inr hc,hm⟩
  rw [eq1,eq2]
  let f := fun i : ℕ => (1:ℝ)/i
  linarith only [hc,h0,hx,hcost,sum_union_inter (s₁:=A) (s₂:=B) (f:=f),
    sum_union_inter (s₁:=A ∪ B) (s₂:=D) (f:=f), sum_union_inter (s₁:=(A ∪ B) ∪ D) (s₂:=X) (f:=f)]

/-- Summation by parts with a lower bound on the ordinary prefix counts. -/
lemma density_weight (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ᶠ n : ℕ in atTop, n ≤ 29 * ((Icc 1 n).filter P).card) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      (harmonic N : ℝ) ≤ 29 * (∑ i ∈ Icc 1 N with P i, (1:ℝ)/i) + K := by
  let u := fun i : ℕ => 29 * (if P i then (1:ℝ) else 0) - 1
  let S := fun n : ℕ => ∑ i ∈ Icc 1 n, u i
  let V := fun n : ℕ => ∑ i ∈ Icc 1 n, u i / i
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  have hs (n : ℕ) (hn : m ≤ n) : 0 ≤ S n := by
    dsimp only [S,u]
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact sub_nonneg.mpr (by exact_mod_cast hm n hn)
  let K := S m / ((m:ℝ)+1) - V m
  have hb (n : ℕ) (hn : m ≤ n) : S n / ((n:ℝ)+1) ≤ V n + K := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [K]; linarith
    | succ n hn ih =>
      have hh := div_le_div_of_nonneg_left (hs (n+1) (by omega))
        (show (0:ℝ) < n+1 by positivity) (show (n:ℝ)+1 ≤ ↑(n+1:ℕ)+1 by push_cast; linarith)
      refine hh.trans ?_
      have s : S (n+1) = S n + u (n+1) := sum_Icc_succ_top (by omega) _
      have v : V (n+1) = V n + u (n+1) / (↑(n+1:ℕ):ℝ) := sum_Icc_succ_top (by omega) _
      rw [s,v,add_div,Nat.cast_add,Nat.cast_one]
      linarith
  refine ⟨K,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have hv : V n = 29 * (∑ i ∈ Icc 1 n with P i, (1:ℝ)/i) - (harmonic n : ℝ) := by
    rw [← cost_identity,sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hp : P i <;> simp [u,hp] <;> ring
  have he := (div_nonneg (hs n hn) (by positivity)).trans (hb n hn)
  rw [hv] at he
  linarith

lemma large_harmonic : Tendsto (fun N : ℕ => (harmonic N : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono log_add_one_le_harmonic
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
/-- A finite certificate for the greedy choices on the first nineteen antidiagonals. -/
lemma triangle : ∃ B : ℕ → ℕ → ℕ,
    (∀ i j : Fin 20, 1 ≤ i.val → 1 ≤ j.val → i.val + j.val ≤ 20 →
      let r := i.val
      let c := j.val
      let L := ((List.range (c-1)).map fun t => B r (t+1)) ++
        ((List.range (r-1)).map fun t => B (t+1) c) ++
        ((List.range (c-1)).map fun t => B (r+t+1) (c-(t+1))) ++
        ((List.range (min r c - 1)).map fun t => B (r-(t+1)) (c-(t+1)))
      1 ≤ B r c ∧ B r c ∉ L ∧ ∀ k : Fin (B r c), k.val = 0 ∨ k.val ∈ L) ∧
    B 1 1 = 1 ∧ B 8 8 = 3 ∧ B 4 4 = 5 ∧ B 9 9 = 7 ∧ B 10 10 = 9 := by
  let rows : List (List ℕ) :=
    [[0],
     [0,1,3,2,6,4,5,10,11,13,8,14,18,7,20,19,9,12,24,26],
     [0,2,4,5,1,8,3,6,12,14,16,7,15,17,9,22,21,11,25],
     [0,3,1,6,2,9,7,5,4,15,17,12,19,18,21,8,10,23],
     [0,4,2,3,5,1,8,9,7,16,6,18,17,11,10,23,22],
     [0,5,7,1,4,2,6,3,15,9,10,13,8,20,14,12],
     [0,6,8,9,7,5,10,4,16,2,1,3,11,22,15],
     [0,7,5,4,3,6,14,8,9,11,18,2,21,1],
     [0,8,6,7,9,11,4,13,3,12,15,1,10],
     [0,9,11,8,10,3,1,14,6,7,13,4],
     [0,10,12,13,11,16,2,17,5,20,9],
     [0,11,9,14,12,10,15,1,8,21],
     [0,12,10,11,8,7,9,2,13],
     [0,13,15,12,14,19,17,18],
     [0,14,16,10,13,12,11],
     [0,15,13,18,16,14],
     [0,16,14,15,17],
     [0,17,19,16],
     [0,18,20],
     [0,19]]
  refine ⟨fun r c => (rows.getD r []).getD c 0, ?_⟩
  unfold rows
  decide +kernel
/-- The four lists contain exactly the values of the attacking predecessors. -/
lemma lines (B : ℕ → ℕ → ℕ) (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) (k : ℕ) :
    let L := ((List.range (c-1)).map fun t => B r (t+1)) ++
      ((List.range (r-1)).map fun t => B (t+1) c) ++
      ((List.range (c-1)).map fun t => B (r+t+1) (c-(t+1))) ++
      ((List.range (min r c - 1)).map fun t => B (r-(t+1)) (c-(t+1)))
    k ∈ L ↔ ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ Precedes i j r c ∧ SameLine i j r c ∧ B i j = k := by
  simp only [List.mem_append,List.mem_map,List.mem_range,Precedes,SameLine]
  constructor
  · rintro (((⟨t,ht,e⟩ | ⟨t,ht,e⟩) | ⟨t,ht,e⟩) | ⟨t,ht,e⟩)
    · exact ⟨r,t+1,hr,by omega,by omega,by omega,e⟩
    · exact ⟨t+1,c,by omega,hc,by omega,by omega,e⟩
    · exact ⟨r+t+1,c-(t+1),by omega,by omega,by omega,by omega,e⟩
    · exact ⟨r-(t+1),c-(t+1),by omega,by omega,by omega,by omega,e⟩
  · rintro ⟨i,j,hi,hj,hp,hl,e⟩
    rcases hl with h | h | h | h
    · left; left; left
      exact ⟨j-1, by omega, by rwa [show j-1+1=j by omega, ← h]⟩
    · left; left; right
      exact ⟨i-1, by omega, by rwa [show i-1+1=i by omega, ← h]⟩
    · left; right
      exact ⟨i-r-1, by omega, by rwa [show r+(i-r-1)+1=i by omega, show c-(i-r-1+1)=j by omega]⟩
    · right
      exact ⟨r-i-1, by omega, by rwa [show r-(r-i-1+1)=i by omega, show c-(r-i-1+1)=j by omega]⟩

/-- Uniqueness of the certified triangle and the resulting diagonal witnesses. -/
lemma small_odd (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T)
    (v : ℕ) (hv : Odd v) (hs : v < 11) : ∃ n, 1 ≤ n ∧ T n n = v := by
  obtain ⟨B,hB,h1,h3,h5,h7,h9⟩ := triangle
  have eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a+b ≤ 20) : T a b = B a b := by
    generalize he : (a+b)*21+b = d
    induction d using Nat.strong_induction_on generalizing a b with
    | h d ih =>
      have step (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : Precedes i j a b) :
          T i j = B i j := by
        unfold Precedes at hp
        exact ih ((i+j)*21+j) (by omega) i j hi hj (by omega) rfl
      obtain ⟨hp,hne,hw⟩ := hB ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb hsum
      apply le_antisymm
      · rw [hT a b ha hb]
        apply Nat.sInf_le
        refine ⟨hp,?_⟩
        intro i j hi hj hpre hl ht
        exact hne ((lines B a b ha hb _).mpr
          ⟨i,j,hi,hj,hpre,hl,(step i j hi hj hpre).symm.trans ht⟩)
      · by_contra! lt
        have hm := OMA.R_oeis_a274318_R1.mem T hT a b ha hb
        have hx := (hw ⟨T a b,lt⟩).resolve_left (Nat.ne_of_gt hm.1)
        obtain ⟨i,j,hi,hj,hpre,hl,eh⟩ := (lines B a b ha hb (T a b)).mp hx
        exact hm.2 i j hi hj hpre hl ((step i j hi hj hpre).trans eh)
  obtain ⟨j,hj⟩ := hv
  have cases : v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,by decide,(eq 1 1 (by decide) (by decide) (by decide)).trans h1⟩
  · exact ⟨8,by decide,(eq 8 8 (by decide) (by decide) (by decide)).trans h3⟩
  · exact ⟨4,by decide,(eq 4 4 (by decide) (by decide) (by decide)).trans h5⟩
  · exact ⟨9,by decide,(eq 9 9 (by decide) (by decide) (by decide)).trans h7⟩
  · exact ⟨10,by decide,(eq 10 10 (by decide) (by decide) (by decide)).trans h9⟩
/-- Sites with earlier copies in both the row and the column. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, Odd v → 11 ≤ v →
  let R := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T n c = v
  let C := fun n : ℕ => ∃ r : ℕ, 1 ≤ r ∧ r < n ∧ T r n = v
  ∀ᶠ N : ℕ in atTop, N ≤ 29 * ((Icc 1 N).filter fun n => R n ∧ C n).card

/-- Sites with an earlier copy on the antidiagonal and one on either axis. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, Odd v → 11 ≤ v →
  let R := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T n c = v
  let C := fun n : ℕ => ∃ r : ℕ, 1 ≤ r ∧ r < n ∧ T r n = v
  let M := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T (2*n-c) c = v

  ∀ᶠ N : ℕ in atTop, N ≤ 29 * ((Icc 1 N).filter fun n => (R n ∨ C n) ∧ M n).card

theorem main : H1 → H2 → OMA.R_oeis_a274318_R1.H1 := by
  intro h1 h2 T hT v hv
  by_cases h : v < 11
  · exact small_odd T hT v hv h
  let R := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T n c = v
  let C := fun n : ℕ => ∃ r : ℕ, 1 ≤ r ∧ r < n ∧ T r n = v
  let M := fun n : ℕ => ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ T (2*n-c) c = v

  obtain ⟨K,hK⟩ := density_weight (fun n => R n ∧ C n) (h1 T hT v hv (by omega))
  obtain ⟨L,hL⟩ := density_weight (fun n => (R n ∨ C n) ∧ M n) (h2 T hT v hv (by omega))
  by_contra miss
  push Not at miss
  have bound := large_harmonic.eventually
    (eventually_gt_atTop (4000/199 * (K + L + 29 * (1 + v))))
  obtain ⟨N,hN,k,l⟩ := (bound.and (hK.and hL)).exists
  have u := obstruction T hT v (by omega) miss N
  change (∑ n ∈ Icc 1 N with R n ∧ C n, (1:ℝ)/n) +
    (∑ n ∈ Icc 1 N with (R n ∨ C n) ∧ M n, (1:ℝ)/n) ≤
      269/4000 * (harmonic N : ℝ) + 1 + v at u
  change 4000/199 * (K + L + 29 * (1 + v)) < (harmonic N : ℝ) at hN
  linarith only [hN,k,l,u]
end OMA.R_oeis_a274318_R1_H1_R1
