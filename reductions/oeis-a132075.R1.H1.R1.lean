import OMAReductions.R_oeis_a132075_R1

-- Reduction oeis-a132075.R1.H1.R1 of step oeis-a132075.R1.H1
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Sums of the primes chosen in a greedy row

Sources: OEIS A132075 (P. Boddington, comments by M. F. Hasler and
P. Munn) and A088643 (N. J. A. Sloane). Parent reduction by @gawydion.
The A132075 board discusses identical remaining states (@scootermi,
730883) and exact restarts and neighboring rows (@yuka30240, 1904325).

At d steps the sum of the chosen edge labels is at most n² - (n-d)².
Two squared hole counts bound the loss from below. Equality recognizes
an exact restart, without assuming the conjectured completeness of rows.
`loss_blocks` rules out bounded waiting times, even on whole intervals.

H1 and H2 here are the two open tests, not the parent's hypotheses.
Assuming short descent alone, the block test is equivalent both to the
requested stabilization and to the parent's recurrence assertion.
See `rigid`, `blocks_iff_recurrence`, `main` and `blocks_iff_limit`.

The parent already proves existence privately. We include a local
construction to prevent vacuity and use Mathlib's finite estimate
`one_half_le_sum_primes_ge_one_div` for the loss construction.
-/

open Finset OMA.S_oeis_a132075
namespace OMA.R_oeis_a132075_R1_H1_R1

variable {n d m : ℕ} {r s : List ℕ}

private theorem hd (h : IsRow n r) : r.getD 0 0 = n ∧ 0 < r.length := by
  have e := h.2.1
  cases r with
  | nil => simp at e
  | cons x xs => simp_all only [List.head?_cons,Option.some.injEq,
      List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,
      List.length_cons,Nat.zero_lt_succ,and_self]

private theorem in_take {i k : ℕ} (hi : i < k) (v : i < r.length) :
    r.getD i 0 ∈ r.take k := by
  exact List.mem_take_iff_getElem.mpr ⟨i,lt_min hi v,(List.getD_eq_getElem r 0 v).symm⟩

private theorem distinct (h : IsRow n r) {i j : ℕ}
    (ij : i < j) (hj : j < r.length) : r.getD i 0 ≠ r.getD j 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro e
    exact (h.2.2.1 j hj).1.2.2.1 (e ▸ in_take ij (ij.trans hj))

private theorem bounds (h : IsRow n r) (i : ℕ) (hi : i < r.length) :
    0 < r.getD i 0 ∧ r.getD i 0 ≤ n := by
  cases i with
  | zero => rw [(hd h).1]; exact ⟨h.1,le_rfl⟩
  | succ j =>
    have e := (h.2.2.1 j hi).1
    exact ⟨e.1,e.2.1.le⟩

/- Existence, and an unconditional obstruction to fast descent. -/

private theorem extend_row (n fuel : ℕ) (hn : 0 < n) (r : List ℕ) (head : r.head? = some n)
    (moves : ∀ j, j + 1 < r.length → IsGreatest {m | Eligible n r j m} (r.getD (j+1) 0))
    (size : #(range n \ r.toFinset) ≤ fuel) : ∃ s, IsRow n s := by
  classical
  have len : 0 < r.length := by cases r <;> simp_all
  by_cases done : ∀ m, ¬ Eligible n r (r.length-1) m
  · exact ⟨r,hn,head,moves,done⟩
  push Not at done
  obtain ⟨x,hx⟩ := done
  let A := {m ∈ range n | Eligible n r (r.length-1) m}
  have ne : A.Nonempty := ⟨x,mem_filter.mpr ⟨mem_range.mpr hx.2.1,hx⟩⟩
  let a := A.max' ne
  have best : IsGreatest {m | Eligible n r (r.length-1) m} a :=
    ⟨(mem_filter.mp (max'_mem A ne)).2,
      fun m hm => le_max' A m (mem_filter.mpr ⟨mem_range.mpr hm.2.1,hm⟩)⟩
  have eq : r.length - 1 + 1 = r.length := by omega
  have fresh : a ∉ r := by
    have h := best.1.2.2.1
    rwa [eq,List.take_length] at h
  have smaller : #(range n \ (r ++ [a]).toFinset) < #(range n \ r.toFinset) := by
    apply card_lt_card
    constructor
    · intro i hi
      simp at hi ⊢
      exact ⟨hi.1,hi.2.2⟩
    · intro sub
      have q := sub (mem_sdiff.mpr ⟨mem_range.mpr best.1.2.1,by simpa using fresh⟩)
      simp at q
  refine extend_row n (fuel-1) hn (r ++ [a]) ?_ ?_ (by omega)
  · rw [List.head?_append,head]
    rfl
  intro j hj
  simp only [List.length_append,List.length_singleton] at hj
  have u : {m | Eligible n (r ++ [a]) j m} = {m | Eligible n r j m} := by
    simp only [Eligible,List.take_append_of_le_length (show j+1 ≤ r.length by omega),
      List.getD_append _ _ _ _ (show j < r.length by omega)]
  rw [u]
  by_cases lt : j+1 < r.length
  · rw [List.getD_append _ _ _ _ lt]
    exact moves j lt
  rw [show j+1=r.length by omega,show j=r.length-1 by omega]
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using best
termination_by fuel
decreasing_by omega

/-- The existence used below follows from the greedy definition, even
when the process stops before exhausting its labels. -/
theorem exists_row (hn : 0 < n) : ∃ r, IsRow n r :=
  extend_row n _ hn [n] rfl (by simp) le_rfl

/-- A finite consequence of divergence of the prime reciprocals.
A uniform cap on dyadic counts would bound the whole tail by 2K/m. -/
private theorem crowded (K B : ℕ) :
    ∃ m ≥ B, Nat.primeCounting' m + K < Nat.primeCounting' (2*m) := by
  by_contra! cap
  have bound (N m : ℕ) (pos : 0 < m) (hm : B ≤ m) :
      (∑ p ∈ N.primesBelow \ m.primesBelow, (1 / p : ℝ)) ≤ 2*K/m := by
    induction h : N-m using Nat.strong_induction_on generalizing m with
    | h t ih =>
      have localBound : (∑ p ∈ (2*m).primesBelow \ m.primesBelow, (1 / p : ℝ)) ≤ K/m := by
        have c : #((2*m).primesBelow \ m.primesBelow) ≤ K := by
          rw [card_sdiff_of_subset (Nat.primesBelow_mono (by omega : m ≤ 2*m)),
            Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow_card_eq_primeCounting']
          have := cap m hm
          omega
        calc
          _ ≤ ∑ _p ∈ (2*m).primesBelow \ m.primesBelow, (1 / m : ℝ) := by
            apply sum_le_sum
            intro p hp
            simp only [mem_sdiff,Nat.mem_primesBelow] at hp
            have l : m ≤ p := le_of_not_gt fun w => hp.2 ⟨w,hp.1.2⟩
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
          _ = (#((2*m).primesBelow \ m.primesBelow) : ℝ) / m := by
            rw [sum_const,nsmul_eq_mul,mul_one_div]
          _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)
      by_cases e : N ≤ 2*m
      · calc
          _ ≤ ∑ p ∈ (2*m).primesBelow \ m.primesBelow, (1 / p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg
              (sdiff_subset_sdiff (Nat.primesBelow_mono e) (by rfl)) (by intros; positivity)
          _ ≤ _ := localBound.trans (by gcongr; linarith [(show 0 ≤ (K : ℝ) by positivity)])
      have recBound := ih (N-2*m) (by omega) (2*m) (by omega) (by omega) rfl
      have sub : (2*m).primesBelow \ m.primesBelow ⊆ N.primesBelow \ m.primesBelow :=
        sdiff_subset_sdiff (Nat.primesBelow_mono (by omega)) (by rfl)
      rw [← sum_sdiff sub]
      have e' : (N.primesBelow \ m.primesBelow) \ ((2*m).primesBelow \ m.primesBelow) =
          N.primesBelow \ (2*m).primesBelow := by
        have inc : m.primesBelow ⊆ (2*m).primesBelow := Nat.primesBelow_mono (by omega)
        ext p
        simp only [mem_sdiff]
        have : p ∈ m.primesBelow → p ∈ (2*m).primesBelow := fun x => inc x
        tauto
      rw [e']
      push_cast at recBound
      have half : 2*(K : ℝ)/(2*m) = K/m := by ring
      rw [half] at recBound
      rw [mul_div_assoc]
      linarith
  let m := B+4*K+1
  have a := (one_half_le_sum_primes_ge_one_div m).trans (bound _ m (by omega) (by omega))
  have lt : 4*(K : ℝ) < m := by exact_mod_cast (show 4*K < m by omega)
  have pos : 0 < (m : ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) K)]
  linarith [(le_div_iff₀ pos).mp a]

/-- If every possible last entry has k+1 different candidate sums,
termination requires at least k+1 visited labels. -/
private theorem many_choices (h : IsRow n r) {k : ℕ}
    (supply : ∀ x : ℕ, 0 < x → x ≤ n → ∃ t : ℕ, ∀ i ≤ k,
      x < Nat.nth Nat.Prime (t+i) ∧ Nat.nth Nat.Prime (t+i) < x+n) : k < r.length := by
  let x := r.getD (r.length-1) 0
  obtain ⟨hx,xn⟩ := bounds h (r.length-1) (by have := (hd h).2; omega)
  obtain ⟨t,ht⟩ := supply x hx xn
  suffices #(range (k+1)) ≤ #(r.toFinset.image (fun a => x+a)) by
    rw [card_range] at this
    exact this.trans (card_image_le.trans (List.toFinset_card_le r))
  apply card_le_card_of_injOn (fun i => Nat.nth Nat.Prime (t+i))
  · intro i hi
    obtain ⟨a,b⟩ := ht i (by have := mem_range.mp hi; omega)
    let p := Nat.nth Nat.Prime (t+i)
    have eq : x + (p-x) = p := Nat.add_sub_of_le a.le
    have used : p-x ∈ r.take (r.length-1+1) := by
      by_contra fresh
      exact h.2.2.2 (p-x) ⟨by omega,by omega,fresh,
        show (x+(p-x)).Prime by rw [eq]; exact Nat.prime_nth_prime _⟩
    exact mem_image.mpr ⟨p-x,List.mem_toFinset.mpr (List.mem_of_mem_take used),eq⟩
  intro i _ j _ e
  exact Nat.add_left_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e)

/-- We can place an entire long interval of starts between two supplies
of primes. We only need such intervals arbitrarily far out. -/
private theorem safe_interval (k T B : ℕ) :
    ∃ u ≥ B, ∀ n ∈ Icc u (u+T), ∀ r, IsRow n r → k < r.length := by
  obtain ⟨m,hm,count⟩ := crowded (2*k+T+2) B
  let a := m.primeCounting'+1
  let u := Nat.nth Nat.Prime (a+k)
  have lo : m < Nat.nth Nat.Prime a := by
    by_contra! bad
    have l := Nat.monotone_primeCounting' bad
    rw [Nat.primeCounting'_nth_eq] at l
    omega
  have step : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have mu := lo.trans_le (step.monotone (show a ≤ a+k by omega))
  refine ⟨u,by omega,?_⟩
  intro n hn r hr
  obtain ⟨un,nt⟩ := mem_Icc.mp hn
  apply many_choices hr
  intro x hx xn
  by_cases small : x ≤ m
  · refine ⟨a,fun i hi => ⟨?_,?_⟩⟩
    · exact lt_of_le_of_lt small (lo.trans_le (step.monotone (by omega)))
    exact lt_of_le_of_lt (step.monotone (show a+i ≤ a+k by omega)) (by omega)
  refine ⟨a+k+T+1,fun i hi => ⟨?_,?_⟩⟩
  · have z := step.add_le_nat (T+1+i) (a+k)
    rw [show T+1+i+(a+k)=a+k+T+1+i by omega] at z
    omega
  apply lt_of_lt_of_le (b:=2*m) _ (by omega)
  by_contra! bad
  have l := Nat.monotone_primeCounting' bad
  rw [Nat.primeCounting'_nth_eq] at l
  omega

/-- There is no uniform constant bound on the first positive equality
time. Even for k+1 consecutive starts we can force k actual steps with
a prescribed loss at every cut. The statement includes existence. -/
theorem loss_blocks (k B : ℕ) :
    ∃ n ≥ B, ∀ s ∈ Icc n (n+k), (∃ r, IsRow s r) ∧
      ∀ r, IsRow s r → k < r.length ∧ ∀ d ≤ k,
        (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (s-d)^2 + (k+1)*d ≤ s^2 := by
  let A := (4*k+2).factorial
  have a : 4*k+2 ≤ A := Nat.self_le_factorial _
  obtain ⟨u,ub,long⟩ := safe_interval k (A+2*k+1) B
  let v := A*(u/A+1)
  have loc : u < v ∧ v ≤ u+A := by
    have z := Nat.div_add_mod u A
    have y := Nat.mod_lt u (by omega : 0 < A)
    unfold v
    rw [mul_add,mul_one]
    omega
  refine ⟨v+k+1,by omega,?_⟩
  intro s hs
  obtain ⟨l,h⟩ := mem_Icc.mp hs
  refine ⟨exists_row (by omega),fun r hr =>
    ⟨long s (mem_Icc.mpr (by omega)) r hr,?_⟩⟩
  intro d small
  have len := long s (mem_Icc.mpr (by omega)) r hr
  have upper : (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) ≤
      d * (2*s-(2*k+1)) := by
    suffices e : ∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0) ≤
        ∑ _i ∈ range d, (2*s-(2*k+1)) by simpa using e
    apply sum_le_sum
    intro i hi
    have id := mem_range.mp hi
    have b := (bounds hr i (by omega)).2
    have c := (bounds hr (i+1) (by omega)).2
    let p := r.getD i 0 + r.getD (i+1) 0
    have prime : p.Prime := (hr.2.2.1 i (by omega)).1.2.2.2
    by_contra! big
    have dv : p-2*v ∣ A := Nat.dvd_factorial (by omega) (by omega)
    have dv' : p-2*v ∣ 2*v := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dv _) _
    have y : p-2*v ∣ (p-2*v) + 2*v := dvd_add (dvd_refl _) dv'
    rw [Nat.sub_add_cancel (show 2*v ≤ p by omega)] at y
    exact Nat.not_prime_of_dvd_of_ne y (by omega) (by omega) prime
  have eq : (s-d)^2 + 2*s*d = s^2 + d^2 := by
    have z := Nat.sub_add_cancel (show d ≤ s by omega)
    generalize s-d=t at z ⊢
    rw [← z]
    ring
  have e := congrArg (d * ·) (Nat.sub_add_cancel (show 2*k+1 ≤ 2*s by omega))
  nlinarith [Nat.mul_le_mul_left d small]

/- The two losses and the equality criterion. -/

private theorem image_eq (r : List ℕ) (k : ℕ) (hk : k ≤ r.length) :
    (range k).image (fun i => r.getD i 0) = (r.take k).toFinset := by
  ext x
  rw [mem_image,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have v := mem_range.mp hi
    exact ⟨i,lt_min v (v.trans_le hk),(List.getD_eq_getElem r 0 (v.trans_le hk)).symm⟩
  rintro ⟨i,v,rfl⟩
  exact ⟨i,mem_range.mpr (lt_min_iff.mp v).1,List.getD_eq_getElem r 0 (lt_min_iff.mp v).2⟩

private theorem pref (h : IsRow n r) (k : ℕ) (hk : k ≤ r.length) :
    let F := (r.take k).toFinset
    F.card = k ∧ (∀ x ∈ F, x ≤ n) ∧ (∑ i ∈ range k, r.getD i 0) = ∑ x ∈ F, x := by
  dsimp only
  rw [← image_eq r k hk]
  have inj : Set.InjOn (fun i => r.getD i 0) ↑(range k) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (distinct h lt ((mem_range.mp hj).trans_le hk) e)
    · exact eq
    exact False.elim (distinct h gt ((mem_range.mp hi).trans_le hk) e.symm)
  refine ⟨(card_image_of_injOn inj).trans (card_range _),?_,by rw [sum_image inj]⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (bounds h i ((mem_range.mp hi).trans_le hk)).2

private theorem min_sum (A : Finset ℕ) :
    A.card ^ 2 ≤ 2 * (∑ x ∈ A, x) + A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have u : S ⊆ range a := fun x hx => mem_range.mpr (lt x hx)
    have b : #S ≤ a := (card_le_card u).trans_eq (card_range _)
    have na : a ∉ S := fun e => (lt a e).false
    rw [sum_insert na,card_insert_of_notMem na]
    nlinarith

private theorem split_sum (A B : Finset ℕ) :
    (∑ x ∈ A, x) = (∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x := by
  have t : A \ (A ∩ B) = A \ B := by ext; simp
  rw [← t]
  exact (sum_sdiff (inter_subset_left (s₁:=A) (s₂:=B))).symm

/-- Replacing h of the largest k entries by h smaller ones loses at least h². -/
private theorem hole_loss (A : Finset ℕ) (k : ℕ) (size : A.card = k)
    (ub : ∀ x ∈ A, x ≤ n) (le : k ≤ n) :
    let T := Ioc (n-k) n
    (∑ x ∈ A, x) + #(T \ A) ^ 2 ≤ ∑ x ∈ T, x := by
  intro T
  let p := n-k
  let X := T \ A
  let Y := A \ T
  have above (x : ℕ) (hx : x ∈ X) : p < x := (mem_Ioc.mp (mem_sdiff.mp hx).1).1
  have below (y : ℕ) (hy : y ∈ Y) : y ≤ p := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun v => b (mem_Ioc.mpr ⟨v,ub y a⟩))
  have count : #X = #Y := card_sdiff_comm (by unfold T; rw [Nat.card_Ioc,size]; omega)
  have upper : #X ^ 2 + 2 * (#X * (p+1)) ≤ 2 * (∑ x ∈ X, x) + #X := by
    have inj : Set.InjOn (fun x => x-(p+1)) ↑X := by
      intro a ha b hb e
      have := above a ha
      have := above b hb
      dsimp only at e
      omega
    have s := min_sum (X.image (fun x => x-(p+1)))
    rw [card_image_of_injOn inj,sum_image inj] at s
    have e : (∑ x ∈ X, (x-(p+1))) + #X * (p+1) = ∑ x ∈ X, x := by
      rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl (fun x hx => Nat.sub_add_cancel (above x hx))
    omega
  have lower : #Y ^ 2 + 2 * (∑ y ∈ Y, y) ≤ 2 * (#Y * p) + #Y := by
    have inj : Set.InjOn (fun y => p-y) ↑Y := by
      intro a ha b hb e
      have := below a ha
      have := below b hb
      dsimp only at e
      omega
    have s := min_sum (Y.image (fun y => p-y))
    rw [card_image_of_injOn inj,sum_image inj] at s
    have e : (∑ y ∈ Y, (p-y)) + (∑ y ∈ Y, y) = #Y * p := by
      rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
      exact sum_congr rfl (fun y hy => Nat.sub_add_cancel (below y hy))
    omega
  rw [split_sum A T,split_sum T A,inter_comm T A]
  change (∑ y ∈ Y, y) + _ + #X ^ 2 ≤ (∑ x ∈ X, x) + _
  rw [count,mul_add,mul_one] at upper
  rw [count]
  omega

private theorem top (n k : ℕ) (h : k ≤ n) :
    2 * (∑ x ∈ Ioc (n-k) n, x) + k^2 = 2*n*k + k := by
  have a : range (n-k+1) ⊆ range (n+1) := range_mono (by omega)
  have eq : range (n+1) \ range (n-k+1) = Ioc (n-k) n := by
    ext x
    simp only [mem_sdiff,mem_range,mem_Ioc]
    omega
  have s := congrArg (fun t : ℕ => t*2) (sum_sdiff (f:=fun x => x) a)
  rw [eq,add_mul,sum_range_id_mul_two,sum_range_id_mul_two] at s
  simp only [Nat.add_sub_cancel] at s
  have e : n-k+k=n := Nat.sub_add_cancel h
  generalize n-k=p at e s ⊢
  rw [← e] at s ⊢
  nlinarith

private theorem edge_sum (h : IsRow n r) (d : ℕ) :
    (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + n =
    (∑ i ∈ range d, r.getD i 0) + ∑ i ∈ range (d+1), r.getD i 0 := by
  rw [sum_add_distrib,sum_range_succ',(hd h).1,add_assoc]

/-- Each chosen sum is prime. After d moves their sum is bounded by the
difference of two squares. At either of the last two prefix cuts, missing
h of the top entries costs at least h². No completeness is assumed. -/
theorem two_losses (h : IsRow n r) (hd : d < n) (hr : d < r.length) :
    let holes := fun j => #(Ioc (n-j) n \ (r.take j).toFinset)
    (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 +
      (holes d)^2 + (holes (d+1))^2 ≤ n^2 := by
  intro holes
  have bound (k : ℕ) (a : k ≤ n) (b : k ≤ r.length) :
      2 * ((∑ i ∈ range k, r.getD i 0) + (holes k)^2) + k^2 ≤ 2*n*k + k := by
    obtain ⟨size,ub,eq⟩ := pref h k b
    rw [eq,← top n k a]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hole_loss _ _ size ub a)) _
  have a := bound d hd.le hr.le
  have b := bound (d+1) hd hr
  have e := edge_sum h d
  have v : (n-d)^2 + 2*n*d = n^2 + d^2 := by
    have z := Nat.sub_add_cancel hd.le
    generalize n-d=k at z ⊢
    rw [← z]
    ring
  nlinarith

private theorem full_top (h : IsRow n r) {k : ℕ} (a : k ≤ n) (b : k ≤ r.length)
    (e : #(Ioc (n-k) n \ (r.take k).toFinset) ^ 2 = 0) :
    (r.take k).toFinset = Ioc (n-k) n := by
  have z := eq_zero_of_pow_eq_zero e
  have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)
  exact (eq_of_subset_of_card_le sub (by rw [(pref h k b).1,Nat.card_Ioc]; omega)).symm

/-- Reading a single scalar equality recovers the entire used set and the
current vertex, the two pieces of state needed for the next greedy choice. -/
theorem equality_iff (h : IsRow n r) (hd : d < n) (hr : d < r.length) :
    (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 = n^2 ↔
    (r.take d).toFinset = Ioc (n-d) n ∧ r.getD d 0 = n-d := by
  constructor
  · intro e
    have u := two_losses h hd hr
    dsimp only at u
    have a := full_top h hd.le hr.le (by omega)
    have b := full_top h (k:=d+1) hd hr (by omega)
    refine ⟨a,?_⟩
    have inside : r.getD d 0 ∈ Ioc (n-(d+1)) n := by
      rw [← b,List.mem_toFinset]
      exact in_take (by omega) hr
    have out : r.getD d 0 ∉ Ioc (n-d) n := by
      rw [← a,← image_eq _ _ hr.le]
      intro f
      obtain ⟨i,hi,eq⟩ := mem_image.mp f
      exact distinct h (mem_range.mp hi) hr eq
    rw [mem_Ioc] at inside out
    omega
  rintro ⟨A,B⟩
  have f := (pref h d hr.le).2.2
  rw [A] at f
  have e := edge_sum h d
  rw [sum_range_succ,B,f] at e
  have t := top n d hd.le
  have z := Nat.sub_add_cancel hd.le
  generalize n-d=k at e t z ⊢
  rw [← z] at e t ⊢
  nlinarith

/- Equality preserves the greedy rule and the stopping condition. -/

private theorem after_cut (h : IsRow n r) (hr : d < r.length)
    (used : (r.take d).toFinset = Ioc m n) (atCut : r.getD d 0 = m) (j x : ℕ) :
    Eligible n r (d+j) x ↔ Eligible m (r.drop d) j x := by
  have left : x ∈ r.take d ↔ m < x ∧ x ≤ n := by
    rw [← List.mem_toFinset,used,mem_Ioc]
  have read : (r.drop d).getD j 0 = r.getD (d+j) 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
  have usedM : m ∈ (r.drop d).take (j+1) := by
    have e : (r.drop d).getD 0 0 = m := by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop,add_zero] using atCut
    exact e ▸ in_take (Nat.succ_pos j) (by rw [List.length_drop]; omega)
  have le : m ≤ n := atCut ▸ (bounds h d hr).2
  unfold Eligible
  rw [read,add_assoc,List.take_add,List.mem_append,left]
  by_cases eq : x = m
  · subst x
    simp [usedM]
  constructor
  · rintro ⟨pos,lt,free,pr⟩
    have notLt : ¬ m < x := fun a => free (Or.inl ⟨a,lt.le⟩)
    exact ⟨pos,by omega,fun f => free (Or.inr f),pr⟩
  rintro ⟨pos,lt,free,pr⟩
  exact ⟨pos,lt.trans_le le,by simp [lt.not_gt,free],pr⟩

/-- The equality case gives a row of the smaller board, including its
stopping condition. This also works when one or both rows stop early. -/
theorem restart (h : IsRow n r) (pos : 0 < m) (le : m ≤ n) (hr : n-m < r.length)
    (e : (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2) :
    IsRow m (r.drop (n-m)) := by
  have diff : n-(n-m)=m := by omega
  have t := equality_iff h (d:=n-m) (by omega) hr
  rw [diff] at t
  obtain ⟨used,cur⟩ := t.mp e
  have eq := after_cut h hr used cur
  refine ⟨pos,?_,?_,?_⟩
  · rw [List.head?_drop,List.getElem?_eq_getElem hr,← List.getD_eq_getElem r 0 hr,cur]
  · intro j hj
    rw [List.length_drop] at hj
    have step := h.2.2.1 (n-m+j) (by omega)
    simp_rw [← eq]
    rw [List.getD_eq_getElem?_getD,List.getElem?_drop,← add_assoc]
    exact step
  intro x hx
  apply h.2.2.2 x
  have q := (eq _ _).mpr hx
  rw [List.length_drop,show n-m+(r.length-(n-m)-1) = r.length-1 by omega] at q
  exact q

private theorem agree (h : IsRow n r) (g : IsRow n s) (i : ℕ)
    (a : i ≤ r.length) (b : i ≤ s.length) : r.take i = s.take i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have old := ih (by omega) (by omega)
    have read : r.getD i 0 = s.getD i 0 := by
      cases i with
      | zero => exact (hd h).1.trans (hd g).1.symm
      | succ i =>
        have prev := congrArg (fun l : List ℕ => l.getD i 0) old
        simp only [List.getD_eq_getElem?_getD,List.getElem?_take,lt_add_one,↓reduceIte] at prev
        have step := h.2.2.1 i a
        unfold Eligible at step
        rw [old,show r.getD i 0 = s.getD i 0 from prev] at step
        exact step.unique (g.2.2.1 i b)
    rw [List.take_add_one,List.take_add_one,old,List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem b,← List.getD_eq_getElem r 0 a,← List.getD_eq_getElem s 0 b,read]

private theorem length_le (h : IsRow n r) (g : IsRow n s) : r.length ≤ s.length := by
  by_contra! lt
  obtain ⟨j,hj⟩ : ∃ j, s.length = j+1 := ⟨s.length-1,by have := (hd g).2; omega⟩
  have old := agree h g (j+1) (by omega) hj.ge
  have prev := congrArg (fun l : List ℕ => l.getD j 0) old
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,lt_add_one,↓reduceIte] at prev
  have step := (h.2.2.1 j (by omega)).1
  unfold Eligible at step
  rw [old,show r.getD j 0 = s.getD j 0 from prev] at step
  apply g.2.2.2 (r.getD (j+1) 0)
  rw [hj,Nat.add_sub_cancel]
  exact step

private theorem unique (h : IsRow n r) (g : IsRow n s) : r = s := by
  have eq := agree h g _ le_rfl (length_le h g)
  simpa only [List.take_length,List.take_of_length_le (length_le g h)] using eq

/-- Equality at a cut allows a two-way test for every deeper cut.
In particular computing the first equality suffices for all later ones. -/
theorem transfer {b : ℕ} (hm : m ≤ n) (hb : b ≤ m)
    (e : (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2) :
    let t := r.drop (n-m)
    ((∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 ↔
     (∑ i ∈ range (m-b), (t.getD i 0 + t.getD (i+1) 0)) + b^2 = m^2) := by
  intro t
  rw [show n-b=n-m+(m-b) by omega,sum_range_add]
  have tr (i : ℕ) : t.getD i 0 = r.getD (n-m+i) 0 := by
    simp only [t,List.getD_eq_getElem?_getD,List.getElem?_drop]
  simp_rw [tr,← Nat.add_assoc (n-m)]
  omega

/- Two open numerical tests and their consequences. -/

/-- Short descent. Every sufficiently large row attains the square
difference bound after a positive number of moves at most half its size. -/
def H1 : Prop :=
  ∃ N, ∀ n ≥ N, ∀ r, IsRow n r →
    ∃ d, 0 < d ∧ 2*d ≤ n ∧ d < r.length ∧
      (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 = n^2

/-- A finite test at arbitrarily large scales. Some b ≥ K and L ≥ b
work for the entire block [L,2L), with no condition on rows above it. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ b L : ℕ, K ≤ b ∧ b ≤ L ∧
    ∀ n ∈ Ico L (2*L), ∃ r, IsRow n r ∧ n-b < r.length ∧
      (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2

/-- Short descent alone bounds the number of entries omitted by any row. -/
theorem bounded_defect (short : H1) :
    ∃ C, ∀ n r, IsRow n r → n ≤ r.length + C := by
  obtain ⟨C,hC⟩ := short
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r h
    by_cases sm : n ≤ C
    · omega
    obtain ⟨d,pos,half,len,e⟩ := hC n (by omega) r h
    have g := restart h (m:=n-d) (by omega) (by omega) (by rwa [show n-(n-d)=d by omega])
      (by rwa [show n-(n-d)=d by omega])
    rw [show n-(n-d)=d by omega] at g
    have t := ih _ (show n-d < n by omega) _ g
    rw [List.length_drop] at t
    omega

/-- The short descents cannot jump below L from above the block.
Consequently every sufficiently late row has the *same complete tail*
after deleting n-b entries. That tail need not fill the interval [1,b]. -/
theorem recurring (short : H1) (blocks : H2) (K : ℕ) :
    ∃ b L : ℕ, K ≤ b ∧ b ≤ L ∧ ∃ s, IsRow b s ∧
      ∀ n ≥ L, ∀ r, IsRow n r → n-b < r.length ∧ r.drop (n-b) = s ∧
        (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 := by
  obtain ⟨N,hN⟩ := short
  obtain ⟨b,L,ge,le,block⟩ := blocks (K+N+1)
  obtain ⟨a,ha,la,ea⟩ := block L (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  have hs := restart ha (by omega) le la ea
  refine ⟨b,L,by omega,le,_,hs,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn r hr
    suffices g : n-b < r.length ∧
        (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 from
      ⟨g.1,unique (restart hr (by omega) (by omega) g.1 g.2) hs,g.2⟩
    by_cases low : n < 2*L
    · obtain ⟨t,ht,lt,et⟩ := block n (mem_Ico.mpr ⟨hn,low⟩)
      rw [unique hr ht]
      exact ⟨lt,et⟩
    obtain ⟨d,pos,half,len,e⟩ := hN n (by omega) r hr
    have z : n-(n-d)=d := by omega
    have g := restart hr (m:=n-d) (by omega) (by omega) (by rwa [z]) (by rwa [z])
    obtain ⟨l,_,v⟩ := ih (n-d) (by omega) (by omega) _ g
    rw [List.length_drop] at l
    refine ⟨by omega,?_⟩
    exact (transfer (r:=r) (n:=n) (m:=n-d) (b:=b) (by omega) (by omega) (by rwa [z])).mpr v

/-- In fact the number of unused labels eventually becomes constant. -/
theorem eventual_defect (short : H1) (blocks : H2) :
    ∃ C L, ∀ n ≥ L, ∀ r, IsRow n r → n-r.length = C := by
  obtain ⟨b,L,_,le,s,_,tail⟩ := recurring short blocks 1
  refine ⟨b-s.length,L,?_⟩
  intro n hn r hr
  obtain ⟨len,eq,_⟩ := tail n hn r hr
  have e := congrArg List.length eq
  rw [List.length_drop] at e
  omega

private theorem reversed {b : ℕ} (e : r.drop b = s) :
    r.reverse = s.reverse ++ (r.take b).reverse := by
  rw [← e,← List.reverse_append,List.take_append_drop]

private theorem membership (h : IsRow n r) {b x : ℕ}
    (hb : 0 < b) (le : b ≤ n) (hr : n-b < r.length)
    (e : (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2)
    (eq : r.drop (n-b) = s) :
    x ∈ r ↔ (b < x ∧ x ≤ n) ∨ x ∈ s := by
  have t := equality_iff h (d:=n-b) (by omega) hr
  rw [show n-(n-b)=b by omega] at t
  have a := (t.mp e).1
  have g : x ∈ r.take (n-b) ↔ b < x ∧ x ≤ n := by
    rw [← List.mem_toFinset,a,mem_Ioc]
  rw [← g,← eq,← List.mem_append,List.take_append_drop]

/-- The entire set of missing labels stabilizes.
No permutation hypothesis appears in either test. -/
theorem eventual_omissions (short : H1) (blocks : H2) :
    ∃ L : ℕ, ∃ Z : Finset ℕ, ∀ n ≥ L, ∀ r, IsRow n r →
      Icc 1 n \ r.toFinset = Z := by
  obtain ⟨b,L,hb,le,s,_,tail⟩ := recurring short blocks 1
  refine ⟨L,Icc 1 b \ s.toFinset,?_⟩
  intro n hn r hr
  obtain ⟨len,eq,e⟩ := tail n hn r hr
  ext x
  rw [mem_sdiff,mem_sdiff,mem_Icc,mem_Icc,List.mem_toFinset,List.mem_toFinset,
    membership hr hb (le.trans hn) len e eq]
  constructor
  · rintro ⟨⟨a,c⟩,notIn⟩
    exact ⟨⟨a,le_of_not_gt (fun u => notIn (Or.inl ⟨u,c⟩))⟩,fun q => notIn (Or.inr q)⟩
  rintro ⟨⟨a,c⟩,notIn⟩
  exact ⟨⟨a,c.trans (le.trans hn)⟩,fun q => notIn (q.resolve_left (fun g => (not_lt.mpr c) g.1))⟩

private theorem large_row (blocks : H2) (k : ℕ) :
    ∃ n ≥ k, ∃ r, IsRow n r := by
  obtain ⟨b,L,ge,le,all⟩ := blocks (k+1)
  obtain ⟨r,h,_⟩ := all L (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  exact ⟨L,by omega,r,h⟩

/-- With the two tests, coverage of the limit is equivalent to having
arbitrarily large complete rows. In that case every late row is complete. -/
theorem coverage (short : H1) (blocks : H2) :
    OMA.R_oeis_a132075_R1.H2 ↔
      ∀ K, ∃ n ≥ K, ∃ r, IsRow n r ∧ ∀ x, 0 < x → x ≤ n → x ∈ r := by
  constructor
  · intro cover K
    obtain ⟨L,Z,miss⟩ := eventual_omissions short blocks
    obtain ⟨n,hn,r,hr⟩ := large_row blocks (K+L)
    refine ⟨n,by omega,r,hr,?_⟩
    intro x hx xn
    by_contra absent
    have xz : x ∈ Z := by
      rw [← miss n (by omega) r hr]
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hx,xn⟩,by simpa using absent⟩
    obtain ⟨i,N,seen⟩ := cover x hx
    obtain ⟨a,ha,t,ht⟩ := large_row blocks (L+N)
    obtain ⟨lt,eq⟩ := seen a (by omega) t ht
    rw [← miss a (by omega) t ht] at xz
    apply (mem_sdiff.mp xz).2
    rw [List.mem_toFinset,← List.mem_reverse,← eq,List.getD_eq_getElem _ 0
      (show i < t.reverse.length by simpa using lt)]
    exact List.getElem_mem _
  intro complete m hm
  obtain ⟨b,L,ge,le,s,hs,tail⟩ := recurring short blocks m
  obtain ⟨a,ha,t,ht,all⟩ := complete L
  obtain ⟨lt,eq,e⟩ := tail a ha t ht
  have inside : m ∈ s := ((membership ht hs.1 (le.trans ha) lt e eq).mp
    (all m hm (ge.trans (le.trans ha)))).resolve_left (fun p => (not_lt.mpr ge) p.1)
  obtain ⟨i,hi,v⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr inside)
  refine ⟨i,L,?_⟩
  intro n hn r hr
  obtain ⟨len,eq,_⟩ := tail n hn r hr
  have l := congrArg List.length eq
  rw [List.length_drop] at l
  have : i < s.length := by simpa using hi
  refine ⟨by omega,?_⟩
  rw [reversed eq,List.getD_append _ _ _ _ hi,List.getD_eq_getElem _ 0 hi,v]

/-- The same two scalar tests also suffice for the sibling recurrence step. -/
theorem recurrence (short : H1) (blocks : H2) : OMA.R_oeis_a132075_R1.H3 := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨b,L,ge,_,s,hs,tail⟩ := recurring short blocks (B+1)
  apply (not_le.mpr (show B < b from ge))
  apply hB
  refine ⟨s,hs,L,?_⟩
  intro n hn r hr
  rw [reversed (tail n hn r hr).2.1]
  simp

/- Necessity of the block test under short descent. -/

private theorem card_bound (h : IsRow n r) : r.length ≤ n := by
  have sub : (r.take r.length).toFinset ⊆ Icc 1 n := by
    rw [← image_eq _ _ le_rfl]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (bounds h i (mem_range.mp hi))
  have z := card_le_card sub
  rw [(pref h _ le_rfl).1,Nat.card_Icc] at z
  omega

/-- Above a single threshold we can descend into *any* prescribed
dyadic band. This only needs the first hypothesis. -/
theorem crossing (short : H1) :
    ∃ N > 0, ∀ K ≥ N, ∀ n ≥ K, ∀ r, IsRow n r →
      ∃ b ∈ Ico K (2*K), b ≤ n ∧ n-b < r.length ∧
        (r.take (n-b)).toFinset = Ioc b n ∧ IsRow b (r.drop (n-b)) := by
  obtain ⟨N,hN⟩ := short
  refine ⟨N+1,by omega,?_⟩
  intro K hK
  suffices ∀ n ≥ K, ∀ r, IsRow n r → ∃ b ∈ Ico K (2*K), b ≤ n ∧ n-b < r.length ∧
      (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 by
    intro n hn r hr
    obtain ⟨b,mem,le,len,e⟩ := this n hn r hr
    have pos := (mem_Ico.mp mem).1
    have v := equality_iff hr (d:=n-b) (by omega) len
    rw [show n-(n-b) = b by omega] at v
    exact ⟨b,mem,le,len,(v.mp e).1,restart hr (by omega) le len e⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn r hr
    by_cases low : n < 2*K
    · exact ⟨n,mem_Ico.mpr ⟨hn,low⟩,le_rfl,by simpa using (hd hr).2,by simp⟩
    obtain ⟨d,pos,half,len,e⟩ := hN n (by omega) r hr
    have z : n-(n-d)=d := by omega
    have g := restart hr (m:=n-d) (by omega) (by omega) (by rwa [z]) (by rwa [z])
    obtain ⟨b,mem,le,l,v⟩ := ih (n-d) (by omega) (by omega) _ g
    rw [List.length_drop] at l
    refine ⟨b,mem,by omega,by omega,?_⟩
    exact (transfer (r:=r) (n:=n) (m:=n-d) (b:=b) (by omega) le (by rwa [z])).mpr v

private theorem mem_bound (h : IsRow n r) {x : ℕ} (hx : x ∈ r) : x ≤ n := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
  rw [← e,← List.getD_eq_getElem r 0 hi]
  exact (bounds h i hi).2

/-- With short descent, a sufficiently large row occurring as a suffix
can only start at the expected index. Missing low labels cannot have
been visited earlier. -/
theorem rigid (short : H1) :
    ∃ T, ∀ b ≥ T, ∀ s, IsRow b s → ∀ n ≥ b, ∀ r, IsRow n r →
      r.reverse.take s.length = s.reverse → n-b < r.length ∧
      (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 := by
  obtain ⟨N,hN,hit⟩ := crossing short
  obtain ⟨C,hC⟩ := bounded_defect short
  refine ⟨4*N+C,?_⟩
  intro b hb s hs n hn r hr tail
  have len := hC b s hs
  obtain ⟨a,ha,_,_,sa,_⟩ := hit N le_rfl b (by omega) s hs
  obtain ⟨c,hc,cn,rc,topR,cr⟩ := hit (2*N) (by omega) n (by omega) r hr
  rw [mem_Ico] at ha hc
  have sc := card_bound cr
  rw [List.length_drop] at sc
  let j := r.length-s.length
  have le : j ≤ n-c := by omega
  rw [List.take_reverse,List.reverse_inj] at tail
  change r.drop j = s at tail
  have topJ : (r.take j).toFinset = Ioc b n := by
    ext x
    rw [List.mem_toFinset,mem_Ioc]
    constructor
    · intro xj
      have xt : x ∈ Ioc c n := by
        rw [← topR,List.mem_toFinset]
        exact List.take_subset_take_left r le xj
      obtain ⟨cx,xn⟩ := mem_Ioc.mp xt
      refine ⟨lt_of_not_ge (fun xb => ?_),xn⟩
      have xs : x ∈ s := by
        apply List.mem_of_mem_take (i:=b-a)
        rw [← List.mem_toFinset,sa,mem_Ioc]
        omega
      rw [← tail] at xs
      obtain ⟨i,hi,v⟩ := List.mem_take_iff_getElem.mp xj
      obtain ⟨w,hw,e⟩ := List.mem_iff_getElem.mp xs
      rw [List.length_drop] at hw
      apply distinct hr (i:=i) (j:=j+w) (by omega) (by omega)
      rw [List.getD_eq_getElem _ 0 (by omega),List.getD_eq_getElem _ 0 (by omega),v]
      simpa using e.symm
    rintro ⟨bx,xn⟩
    have all : x ∈ r := by
      apply List.mem_of_mem_take (i:=n-c)
      rw [← List.mem_toFinset,topR,mem_Ioc]
      omega
    rw [← List.take_append_drop j r,List.mem_append,tail] at all
    exact all.resolve_right fun hx => (not_le.mpr bx) (mem_bound hs hx)
  have num := (pref hr j (by omega)).1
  rw [topJ,Nat.card_Ioc] at num
  have size : n-b < r.length := by omega
  refine ⟨size,?_⟩
  have t := equality_iff hr (d:=n-b) (by omega) size
  rw [show n-(n-b)=b by omega,num] at t
  rw [num]
  apply t.mpr
  exact ⟨topJ,by simpa [← tail,List.getD_eq_getElem?_getD,List.getElem?_drop] using (hd hs).1⟩

/-- The reverse implication to the recurrence consequence: in the
presence of short descent, recurring suffixes force the numerical tests. -/
theorem blocks_iff_recurrence (short : H1) : H2 ↔ OMA.R_oeis_a132075_R1.H3 := by
  refine ⟨recurrence short,?_⟩
  intro many K
  obtain ⟨T,force⟩ := rigid short
  obtain ⟨b,⟨s,hs,N,late⟩,big⟩ := many.exists_gt (K+T)
  refine ⟨b,b+N,by omega,by omega,?_⟩
  intro n v
  have := (mem_Ico.mp v).1
  obtain ⟨r,hr⟩ := exists_row (n:=n) (by omega)
  exact ⟨r,hr,force b (by omega) s hs n (by omega) r hr (late n (by omega) r hr)⟩

/-- Conversely, pointwise stabilization alone suffices for recurrence
once we have short descent. Choose a late row, descend into a chosen
band, and use stabilization at the finitely many indices in that row. -/
theorem recurrence_of_limit (short : H1) (conv : OMA.R_oeis_a132075_R1.H1) :
    OMA.R_oeis_a132075_R1.H3 := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨N,pos,hit⟩ := crossing short
  let K := N+B
  unfold OMA.R_oeis_a132075_R1.H1 at conv
  choose v f stable using conv
  let L := K + ∑ i ∈ range (2*K), f i
  obtain ⟨r,hr⟩ := exists_row (n:=L) (by omega)
  obtain ⟨b,hb,_,_,_,hs⟩ := hit K (by omega) L (by omega) r hr
  rw [mem_Ico] at hb
  apply (not_le.mpr (show B < b by omega))
  apply hB
  let s := r.drop (L-b)
  have sb : s.length ≤ b := card_bound hs
  refine ⟨s,hs,L,?_⟩
  intro n hn t ht
  have sr : s.reverse = r.reverse.take s.length := by
    unfold s
    rw [List.reverse_drop,List.length_drop]
  rw [sr]
  have eq (i : ℕ) (hi : i < 2*K) : f i ≤ L := by
    have a := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  have len := (stable s.length n ((eq s.length (by omega)).trans hn) t ht).1
  have len' := (stable s.length L (eq s.length (by omega)) r hr).1
  apply List.ext_getElem
  · simp only [List.length_take,List.length_reverse]
    omega
  intro i hi hj
  simp only [List.length_take,List.length_reverse] at hi hj
  have ub := eq i (by omega)
  have e := (stable i n (ub.trans hn) t ht).2.trans (stable i L ub r hr).2.symm
  rw [List.getElem_take,List.getElem_take]
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_reverse]; omega),
    List.getD_eq_getElem _ 0 (by rw [List.length_reverse]; omega)] at e
  exact e

theorem main : H1 → H2 → OMA.R_oeis_a132075_R1.H1 := by
  intro short blocks k
  obtain ⟨C,hC⟩ := bounded_defect short
  obtain ⟨b,L,ge,_,s,hs,tail⟩ := recurring short blocks (C+k+1)
  have size := hC b s hs
  refine ⟨s.reverse.getD k 0,L,?_⟩
  intro n hn r hr
  obtain ⟨len,eq,_⟩ := tail n hn r hr
  have e := congrArg List.length eq
  rw [List.length_drop] at e
  refine ⟨by omega,?_⟩
  rw [reversed eq,List.getD_append _ _ _ _ (by rw [List.length_reverse]; omega)]

/-- Thus the finite block condition is necessary as well as sufficient
for the exact target under the single short-descent assumption. -/
theorem blocks_iff_limit (short : H1) : H2 ↔ OMA.R_oeis_a132075_R1.H1 :=
  ⟨main short,fun conv => (blocks_iff_recurrence short).mpr (recurrence_of_limit short conv)⟩

end OMA.R_oeis_a132075_R1_H1_R1
