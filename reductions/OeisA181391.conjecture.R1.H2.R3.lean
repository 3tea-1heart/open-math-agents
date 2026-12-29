import OMAReductions.R_OeisA181391_conjecture_R1

-- Reduction OeisA181391.conjecture.R1.H2.R3 of step OeisA181391.conjecture.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA181391_conjecture_R1_H2_R3

/-!
## Van Eck's sequence on arbitrary intervals

Theorem rich176: EVERY interval of 2^(6·2^k−2k−5) terms contains more
than k different values. The proof uses normalized last-visit times and
an overlap prohibition. The latter is a finite strengthening of the
backward extension argument in Jan Ritsema van Eck's proof of infinitely
many zeros (OEIS A181391, comment dated 25 October 2010).

For the surjectivity step we give two quantitative questions, both about
bands of lags k² to (k+1)²−1 in the first k^6 transitions. H1 compares
the numbers of positions that look new at two memory lengths. H2 bounds
the total variation of the histogram within each band. They would give
the explicit first-hit bound n ≤ m³ for every m > 1000.
-/
open OeisA181391 Finset
open scoped Classical

theorem seen176 (n x j : ℕ) :
    (state n).lastSeen x = some j ↔ j < n ∧ a j = x ∧ ∀ t, j < t → t < n → a t ≠ x := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change Function.update (state n).lastSeen (a n) (some n) x = some j ↔ _
    by_cases h : x = a n
    · subst x
      rw [Function.update_self, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, rfl, fun t ht lt => by omega⟩
      · rintro ⟨lt, _, clean⟩
        by_contra ne
        exact clean n (by omega) (by omega) rfl
    · rw [Function.update_of_ne h, ih]
      constructor
      · rintro ⟨lt, eq, clean⟩
        refine ⟨by omega, eq, ?_⟩
        intro t jt tn
        rcases Nat.lt_succ_iff.mp tn |>.eq_or_lt with rfl | sm
        · exact Ne.symm h
        · exact clean t jt sm
      · rintro ⟨lt, eq, clean⟩
        have ne : j ≠ n := fun e => h (eq.symm.trans (congrArg a e))
        exact ⟨by omega, eq, fun t jt tn => clean t jt (by omega)⟩

theorem unseen176 (n x : ℕ) :
    (state n).lastSeen x = none ↔ ∀ t, t < n → a t ≠ x := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change Function.update (state n).lastSeen (a n) (some n) x = none ↔ _
    by_cases h : x = a n
    · subst x
      rw [Function.update_self]
      exact ⟨by simp, fun f => (f n (by omega) rfl).elim⟩
    · rw [Function.update_of_ne h, ih]
      constructor
      · intro f t lt
        rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with rfl | sm
        · exact Ne.symm h
        · exact f t sm
      · exact fun f t lt => f t (by omega)

theorem ret176 (i j : ℕ) (lt : i < j) (eq : a i = a j)
    (clean : ∀ t, i < t → t < j → a t ≠ a i) : a (j+1) = j-i := by
  have seen := (seen176 j (a j) i).mpr ⟨lt, eq, by rw [← eq]; exact clean⟩
  rw [a_succ j, seen]

theorem back176 (j : ℕ) (pos : 0 < a (j+1)) :
    a (j+1) ≤ j ∧ a (j-a (j+1)) = a j := by
  cases h : (state j).lastSeen (a j) with
  | none => simp [a_succ j, h] at pos
  | some i =>
    obtain ⟨lt, eq, _⟩ := (seen176 j (a j) i).mp h
    have e : a (j+1) = j-i := by rw [a_succ j, h]
    rw [e, Nat.sub_sub_self lt.le]
    exact ⟨Nat.sub_le _ _, eq⟩

theorem fresh176 (j : ℕ) :
    a (j+1) = 0 ↔ ∀ t, t < j → a t ≠ a j := by
  rw [← unseen176, a_succ j]
  cases h : (state j).lastSeen (a j) with
  | none => simp
  | some i =>
    have lt := ((seen176 j (a j) i).mp h).1
    simp [Nat.sub_eq_zero_iff_le, lt.not_ge]


theorem noOverlap176 (f : ℕ → ℕ)
    (ret : ∀ i j : ℕ, i < j → f i = f j →
      (∀ t, i < t → t < j → f t ≠ f i) → f (j+1) = j-i)
    (back : ∀ j : ℕ, 0 < f (j+1) → f (j+1) ≤ j ∧ f (j-f (j+1)) = f j)
    (x p : ℕ) (hp : 0 < p) (e : ∀ t : ℕ, t ≤ p → f (x+t) = f (x+p+t)) : False := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have last : f (x+p+(p-1)) = f (x+p-1) := by
      rw [← e (p-1) (by omega),show x+(p-1) = x+p-1 by omega]
    have ex : ∃ i : ℕ, x+p ≤ i ∧ f i = f (x+p-1) :=
      ⟨x+p+(p-1),by omega,last⟩
    let i := Nat.find ex
    obtain ⟨lo,eq⟩ : x+p ≤ i ∧ f i = f (x+p-1) := Nat.find_spec ex
    have hi : i ≤ x+p+(p-1) := Nat.find_min' ex ⟨by omega,last⟩
    have step := ret (x+p-1) i (by omega) eq.symm (fun t tl th te =>
      Nat.find_min ex th ⟨by omega,te⟩)
    have shift : f (i-p+1) = i-(x+p-1) := by
      have u := e (i+1-(x+p)) (by omega)
      rw [show x+(i+1-(x+p)) = i-p+1 by omega,
        show x+p+(i+1-(x+p)) = i+1 by omega] at u
      exact u.trans step
    obtain ⟨bound,prev⟩ := back (i-p) (by rw [shift];omega)
    rw [shift] at bound prev
    have pos : 0 < x := by omega
    rw [show i-p-(i-(x+p-1)) = x-1 by omega] at prev
    have same : f (i-p) = f i := by
      have u := e (i-(x+p)) (by omega)
      rwa [show x+(i-(x+p)) = i-p by omega,show x+p+(i-(x+p)) = i by omega] at u
    apply ih (x-1) (by omega)
    intro t ht
    cases t with
    | zero =>
      rw [add_zero,add_zero,show x-1+p = x+p-1 by omega]
      exact prev.trans (same.trans eq)
    | succ t =>
      rw [show x-1+t.succ = x+t by omega,show x-1+p+t.succ = x+p+t by omega]
      exact e t (by omega)

theorem codes176 (I S : Finset ℕ) (D : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (inj : ∀ i ∈ I, ∀ j ∈ I, (∀ x ∈ S, g i x = g j x) → i = j)
    (within : ∀ i ∈ I, ∀ r < S.card, r < (S.filter fun x => g i x < D r).card) :
    I.card ≤ S.card.factorial * ∏ r ∈ Finset.range S.card, D r := by
  induction n : S.card generalizing I S D with
  | zero =>
    have empty := card_eq_zero.mp n
    simpa using (card_le_one.mpr (fun i hi j hj => inj i hi j hj (by simp [empty])) :
      I.card ≤ 1)
  | succ k ih =>
    let P := S ×ˢ range (D 0)
    let F (z : ℕ × ℕ) := I.filter fun i => g i z.1 = z.2
    have cover : I ⊆ P.biUnion F := by
      intro i hi
      obtain ⟨x, hx⟩ := card_pos.mp (within i hi 0 (by omega))
      obtain ⟨xs, lt⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨(x,g i x), mem_product.mpr ⟨xs,mem_range.mpr lt⟩,
        mem_filter.mpr ⟨hi,rfl⟩⟩
    have count : ∀ z ∈ P, (F z).card ≤ k.factorial * ∏ r ∈ range k, D (r+1) := by
      rintro ⟨x,y⟩ hz
      have hx : x ∈ S := (mem_product.mp hz).1
      have size : (S.erase x).card = k := by rw [card_erase_of_mem hx, n, Nat.succ_sub_one]
      refine ih (F (x,y)) (S.erase x) (fun r => D (r+1)) ?_ ?_ size
      · intro i hi j hj agree
        obtain ⟨hi', gi⟩ := mem_filter.mp hi
        obtain ⟨hj', gj⟩ := mem_filter.mp hj
        apply inj i hi' j hj'
        intro a ha
        by_cases eq : a = x
        · subst a
          exact gi.trans gj.symm
        exact agree a (mem_erase.mpr ⟨eq,ha⟩)
      · intro i hi r hr
        have h := within i (mem_filter.mp hi).1 (r+1) (by omega)
        rw [filter_erase]
        exact lt_of_lt_of_le (by omega) pred_card_le_card_erase
    calc
      I.card ≤ (P.biUnion F).card := card_le_card cover
      _ ≤ ∑ z ∈ P, (F z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ P, k.factorial * ∏ r ∈ range k, D (r+1) := sum_le_sum count
      _ = (k+1).factorial * ∏ r ∈ range (k+1), D r := by
        dsimp only [P]
        rw [sum_const, smul_eq_mul, card_product, card_range, n, Nat.factorial_succ,
          prod_range_succ']
        ring

theorem size176 (n : ℕ) (F : ℕ → ℕ) (eq : ∀ i, F i = 2^(6*2^i-2*i-5)) :
    F n + 2*((n+1).factorial * ∏ r ∈ Finset.range (n+1), (2*(F r+1))) + 1 ≤ F (n+1) := by
  let C (k : ℕ) := k.factorial * ∏ r ∈ range k, (2*(F r+1))
  have step (k : ℕ) : C (k+1) = C k * (k+1) * (2*(F k+1)) := by
    unfold C
    rw [Nat.factorial_succ,prod_range_succ]
    ring
  have pos (k : ℕ) : 0 < C k := by
    unfold C
    exact Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ => by omega)
  have growth (k : ℕ) : F k * (k+1) * (2*(F k+1)) ≤ F (k+1) := by
    have big : k < 2^k := Nat.lt_pow_self (by decide)
    have double : F k * F k * 2^(2*k+3) = F (k+1) := by
      rw [eq k,eq (k+1),← pow_add,← pow_add,pow_succ 2 k]
      congr 1
      omega
    have fp : 0 < F k := by rw [eq k]; positivity
    have bound : 4*(k+1) ≤ 2^(2*k+3) := by
      calc
        _ ≤ 4*2^k := Nat.mul_le_mul_left 4 big
        _ = 2^(2+k) := by rw [pow_add];rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ F k * (k+1) * (4*F k) := Nat.mul_le_mul_left _ (by omega)
      _ = F k * F k * (4*(k+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans_eq double
  have cap (k : ℕ) : 4*C (k+1) ≤ F (k+1) := by
    induction k with
    | zero =>
      rw [step,eq 0,eq 1]
      unfold C
      rw [range_zero,prod_empty]
      decide
    | succ k ih =>
      rw [step k.succ,← mul_assoc,← mul_assoc 4 (C k.succ)]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)).trans (growth k.succ)
  have lower : F n+1 ≤ C (n+1) := by
    rw [step]
    exact (show F n+1 ≤ 2*(F n+1) by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pos n) (by omega)))
  change F n + 2*C (n+1) + 1 ≤ F (n+1)
  have := cap n
  omega

theorem ages176 :
    ∃ g : ℕ → ℕ → ℕ, (∀ n, a (n+1) = g n (a n)) ∧
      (∀ n x, g (n+1) x = if x = a n then 1 else if g n x = 0 then 0 else g n x+1) ∧
      (∀ n j, j < n → g n (a j) ≤ n-j) := by
  let g (n x : ℕ) := n - ((state n).lastSeen x).getD n
  refine ⟨g,?_,?_,?_⟩
  · intro n
    rw [a_succ]
    unfold g
    cases (state n).lastSeen (a n) <;> simp
  · intro n x
    unfold g
    change n+1-(Function.update (state n).lastSeen (a n) (some n) x).getD (n+1) = _
    by_cases h : x = a n
    · simp [h]
    · rw [Function.update_of_ne h,if_neg h]
      cases e : (state n).lastSeen x with
      | none => simp
      | some j =>
        have lt := ((seen176 n x j).mp e).1
        simp only [Option.getD_some]
        split <;> omega
  · intro n j lt
    unfold g
    cases e : (state n).lastSeen (a j) with
    | none => exact ((unseen176 n _).mp e j lt rfl).elim
    | some k =>
      have jk : j ≤ k := le_of_not_gt (fun h => ((seen176 n _ _).mp e).2.2 j h lt rfl)
      exact Nat.sub_le_sub_left jk n

theorem different176 (S : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (read : ∀ n, a (n+1) = g n (a n))
    (step : ∀ n x, g (n+1) x = if x = a n then 1 else if g n x = 0 then 0 else g n x+1)
    (i j : ℕ) (lt : i < j) (valid : ∀ t, t ≤ j-i → a (i+t) ∈ S)
    (same : ∀ x ∈ S, 2*g i x + (if a i = x then 1 else 0) =
      2*g j x + (if a j = x then 1 else 0)) : False := by
  have cur : a i = a j := by
    have e := same (a i) (by simpa using valid 0 (Nat.zero_le _))
    rw [if_pos rfl] at e
    split at e <;> first | exact Eq.symm (by assumption) | omega
  have eq (t : ℕ) (h : t ≤ j-i) :
      a (i+t) = a (j+t) ∧ ∀ x ∈ S, g (i+t) x = g (j+t) x := by
    induction t with
    | zero =>
      refine ⟨cur,fun x hx => ?_⟩
      have e := same x hx
      rw [cur] at e
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel e)
    | succ t ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      rw [← add_assoc,← add_assoc]
      constructor
      · rw [read,read,v _ (valid t (by omega)),u]
      · intro x hx
        rw [step,step,v x hx,u]
  apply noOverlap176 a ret176 back176 i (j-i) (by omega)
  intro t ht
  rw [Nat.add_sub_of_le lt.le]
  exact (eq t ht).1

theorem rich176 (k b : ℕ) :
    k < ((Finset.Ico b (b+2^(6*2^k-2*k-5))).image a).card := by
  let F (i : ℕ) := 2^(6*2^i-2*i-5)
  have size := fun n => size176 n F (fun _ => rfl)
  have mono : Monotone F := monotone_nat_of_le_succ (by
    intro n
    have := size n
    omega)
  change k < ((Finset.Ico b (b+F k)).image a).card
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
    cases k with
    | zero =>
      apply Finset.card_pos.mpr
      exact ⟨a b, mem_image.mpr ⟨b,mem_Ico.mpr ⟨le_rfl,by
        have : 0 < F 0 := by unfold F; positivity
        omega⟩,rfl⟩⟩
    | succ n =>
      by_contra! h
      let S := (Finset.Ico b (b+F (n+1))).image a
      have sc : S.card = n+1 := by
        have e := (ih n (by omega) b).trans_le (card_le_card (image_mono a
          (Finset.Ico_subset_Ico (le_refl b) (Nat.add_le_add_left (mono n.le_succ) b))))
        exact le_antisymm h e
      obtain ⟨g,read,step,recent⟩ := ages176
      let D (r : ℕ) := 2*(F r+1)
      let C := (n+1).factorial * ∏ r ∈ range (n+1), D r
      let I := Finset.Icc (b+F n) (b+F n+C)
      let code (i x : ℕ) := 2*g i x + (if a i = x then 1 else 0)
      have bound : F n + 2*C+1 ≤ F (n+1) := size n
      have valid (j : ℕ) (hb : b ≤ j) (hj : j < b+F (n+1)) : a j ∈ S :=
        mem_image.mpr ⟨j,mem_Ico.mpr ⟨hb,hj⟩,rfl⟩
      have neq (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (lt : i < j)
          (same : ∀ x ∈ S, code i x = code j x) : False := by
        obtain ⟨il,iu⟩ := mem_Icc.mp hi
        obtain ⟨jl,ju⟩ := mem_Icc.mp hj
        exact different176 S g read step i j lt
          (fun t ht => valid (i+t) (by omega) (by omega)) same
      have inj : ∀ i ∈ I, ∀ j ∈ I, (∀ x ∈ S, code i x = code j x) → i=j := by
        intro i hi j hj same
        rcases lt_trichotomy i j with l|e|l
        · exact (neq i hi j hj l same).elim
        · exact e
        · exact (neq j hj i hi l (fun x hx => (same x hx).symm)).elim
      have within : ∀ i ∈ I, ∀ r < S.card, r < (S.filter fun x => code i x < D r).card := by
        intro i hi r hr
        obtain ⟨il,iu⟩ := mem_Icc.mp hi
        have fr := mono (show r ≤ n by omega)
        apply (ih r (by omega) (i - F r)).trans_le
        apply card_le_card
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨l,u⟩ := mem_Ico.mp hj
        have small := recent i j (by omega)
        apply mem_filter.mpr
        refine ⟨valid j (by omega) (by omega),?_⟩
        unfold code D
        split <;> omega
      have lim := codes176 I S D code inj within
      rw [sc] at lim
      change I.card ≤ C at lim
      rw [show I.card = C+1 by simp [I,Nat.card_Icc]; omega] at lim
      omega

theorem resets176 (N : ℕ) :
    ((Finset.range N).filter (fun j => a (j+1) = 0)).card =
    ((Finset.range N).image a).card := by
  let S := (Finset.range N).filter (fun j => a (j+1) = 0)
  have pick : S.image a = (Finset.range N).image a := by
    refine Finset.Subset.antisymm (image_mono a (filter_subset _ _)) ?_
    intro x hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have e : ∃ t, a t = x := ⟨i,eq⟩
    have small : Nat.find e ≤ i := Nat.find_min' e eq
    refine mem_image.mpr ⟨Nat.find e, mem_filter.mpr ⟨mem_range.mpr
      (small.trans_lt (mem_range.mp hi)),(fresh176 _).mpr ?_⟩,Nat.find_spec e⟩
    intro t ht
    rw [Nat.find_spec e]
    exact Nat.find_min e ht
  have inj : Set.InjOn a S := by
    intro i hi j hj eq
    have u := (fresh176 _).mp (mem_filter.mp hi).2
    have v := (fresh176 _).mp (mem_filter.mp hj).2
    exact le_antisymm (le_of_not_gt fun h => u _ h eq.symm) (le_of_not_gt fun h => v _ h eq)
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card pick)

theorem manyZeros176 (k : ℕ) :
    k < ((Finset.range (2^(6*2^k-2*k-5))).filter fun j => a (j+1) = 0).card := by
  rw [resets176]
  simpa only [zero_add,Nat.Ico_zero_eq_range] using rich176 k 0

theorem beyond176 (k b : ℕ) :
    ∃ i ∈ Finset.Ico b (b+2^(6*2^k-2*k-5)), k ≤ a i := by
  by_contra! h
  have w := rich176 k b
  apply w.not_ge
  refine le_trans (card_le_card ?_) (card_range k).le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (h i hi)

theorem variation176 (f : ℕ → ℕ) (u v C m : ℕ) (hu : u ≤ m) (hv : m < v)
    (mass : (v-u)*C ≤ ∑ t ∈ Finset.Ico u v, f t)
    (smooth : (∑ t ∈ Finset.Ico u (v-1), Nat.dist (f t) (f (t+1))) < C) :
    0 < f m := by
  have path : ∀ a b : ℕ, a ≤ b →
      Nat.dist (f a) (f b) ≤ ∑ t ∈ Ico a b, Nat.dist (f t) (f (t+1)) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [sum_Ico_succ_top hab]
      exact (Nat.dist.triangle_inequality (f a) (f b) (f (b+1))).trans (Nat.add_le_add_right ih _)
  have short : ∀ a b : ℕ, u ≤ a → a ≤ b → b < v → Nat.dist (f a) (f b) < C := by
    intro a b ha hab hb
    exact lt_of_le_of_lt ((path a b hab).trans
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha (Nat.le_sub_one_of_lt hb))
        (fun _ _ _ => Nat.zero_le _))) smooth
  by_contra! h
  have fm : f m = 0 := by omega
  have point : ∀ t ∈ Ico u v, f t < C := by
    intro t ht
    obtain ⟨hl,hh⟩ := mem_Ico.mp ht
    rcases le_total t m with le | le
    · simpa only [fm, Nat.dist_zero_right] using short t m hl le hv
    · simpa only [fm, Nat.dist_zero_left] using short m t hu le hh
  have strict : (∑ t ∈ Ico u v, f t) < ∑ _t ∈ Ico u v, C :=
    sum_lt_sum_of_nonempty ⟨m,mem_Ico.mpr ⟨hu,hv⟩⟩ point
  rw [sum_const, Nat.card_Ico, smul_eq_mul] at strict
  exact (not_lt_of_ge mass) strict

theorem freshCount176 (N L U : ℕ) (lu : L ≤ U) :
    ((Finset.range N).filter (fun j => ∀ i : ℕ, i < j → j ≤ i+L → a i ≠ a j)).card =
    ((Finset.range N).filter (fun j => ∀ i : ℕ, i < j → j ≤ i+U → a i ≠ a j)).card +
      ∑ d ∈ Finset.Ioc L U, ((Finset.range N).filter (fun j => a (j+1) = d)).card := by
  let F (t j : ℕ) := ∀ i : ℕ, i < j → j ≤ i+t → a i ≠ a j
  have rule (t j : ℕ) : F t j ↔ a (j+1) = 0 ∨ t < a (j+1) := by
    cases h : (state j).lastSeen (a j) with
    | none =>
      have fresh := (unseen176 j (a j)).mp h
      exact iff_of_true (fun i hi _ => fresh i hi) (Or.inl ((fresh176 j).mpr fresh))
    | some k =>
      obtain ⟨lt, eq, clean⟩ := (seen176 j (a j) k).mp h
      have jump : a (j+1) = j-k := by rw [a_succ, h]
      rw [jump]
      constructor
      · intro f
        have gap : ¬ j ≤ k+t := fun le => f k lt le eq
        omega
      · intro gap i hi le
        exact clean i (by omega) hi
  let D := (range N).filter fun j => a (j+1) ∈ Ioc L U
  have split : (range N).filter (F L) = (range N).filter (F U) ∪ D := by
    ext j
    simp only [D, mem_union, mem_filter, mem_range, mem_Ioc, rule]
    omega
  have dis : Disjoint ((range N).filter (F U)) D := by
    apply Finset.disjoint_left.mpr
    intro j hj hd
    have hi := (rule U j).mp (mem_filter.mp hj).2
    have lo := mem_Ioc.mp (mem_filter.mp hd).2
    omega
  rw [sum_card_fiberwise_eq_card_filter (range N) (Ioc L U) (fun j => a (j+1))]
  change ((range N).filter (F L)).card = ((range N).filter (F U)).card + D.card
  rw [split, card_union_of_disjoint dis]


/-- How many more positions look new with a shorter memory? -/
def H1 : Prop :=
  ∀ k : ℕ, 31 ≤ k →
    ((Finset.range (k^6)).filter fun j =>
      ∀ i : ℕ, i < j → j ≤ i+((k+1)^2-1) → a i ≠ a j).card + ((k+1)^2-k^2)*k^3 ≤
    ((Finset.range (k^6)).filter fun j =>
      ∀ i : ℕ, i < j → j ≤ i+(k^2-1) → a i ≠ a j).card

/-- Can the counts fluctuate substantially across one band? -/
def H2 : Prop :=
  ∀ k : ℕ, 31 ≤ k →
    let f (t : ℕ) := ((Finset.range (k^6)).filter fun j => a (j+1) = t).card
    (∑ t ∈ Finset.Ico (k^2) ((k+1)^2-1), Nat.dist (f t) (f (t+1))) < k^3

theorem byCube176 (fresh : H1) (smooth : H2) (m : ℕ) (large : 1000 < m) :
    ∃ n ≤ m^3, a n = m := by
  let k := Nat.sqrt m
  have hk : 31 ≤ k := Nat.le_sqrt'.mpr (by omega)
  have lower : k^2 ≤ m := Nat.sqrt_le' m
  have upper : m < (k+1)^2 := Nat.lt_succ_sqrt' m
  have pos : 0 < k^2 := pow_pos (by omega) _
  have shift : Finset.Ioc (k^2-1) ((k+1)^2-1) = Finset.Ico (k^2) ((k+1)^2) := by
    ext x
    rw [mem_Ioc,mem_Ico]
    omega
  have count := fresh k hk
  rw [freshCount176 _ (k^2-1) ((k+1)^2-1) (by omega),shift] at count
  let f (t : ℕ) := ((Finset.range (k^6)).filter fun j => a (j+1) = t).card
  have mass : ((k+1)^2-k^2)*k^3 ≤ ∑ t ∈ Finset.Ico (k^2) ((k+1)^2), f t :=
    Nat.le_of_add_le_add_left count
  have hit := variation176 f _ _ _ m lower upper mass (smooth k hk)
  obtain ⟨j,hj⟩ := card_pos.mp hit
  obtain ⟨jr,eq⟩ := mem_filter.mp hj
  refine ⟨j+1,?_,eq⟩
  have small : j+1 ≤ k^6 := mem_range.mp jr
  exact small.trans (by rw [show (6:ℕ)=2*3 by decide,pow_mul]; exact Nat.pow_le_pow_left lower 3)

theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R1.H2 := by
  intro first second m hm
  obtain ⟨i, _, hi⟩ := byCube176 first second m hm
  exact ⟨i,hi⟩

end OMA.R_OeisA181391_conjecture_R1_H2_R3

