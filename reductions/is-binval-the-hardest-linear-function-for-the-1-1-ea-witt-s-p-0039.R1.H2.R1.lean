import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1

-- Reduction is-binval-the-hardest-linear-function-for-the-1-1-ea-witt-s-p-0039.R1.H2.R1 of step is-binval-the-hardest-linear-function-for-the-1-1-ea-witt-s-p-0039.R1.H2
-- Credit: @czm111111

namespace OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1

open Finset OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

variable {n : ℕ}

/-!
Consider the probability of reaching the optimum in two steps. The first
step maps the uniform distribution to a mixture of paired comparisons.
The weight of a vertex in the second step is the probability of mutating
directly to all ones, plus a correction at the optimum. The latter is
the same for every choice of positive weights.

Represent independent errors of probability 1/n by one class of a uniform
n-colouring. For each fixed first mask and colouring, at most one class
can have a strict majority of the weight on that mask. In the absence
of a strict majority at most two can have half the weight. BinVal attains
the strict majority bound on every nonempty mask.
-/

private theorem mut_total (p : ℝ) (x : Fin n → Bool) :
    ∑ y, mutProb p x y = 1 := by
  unfold mutProb
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => if x i = b then 1-p else p)]
  refine prod_eq_one fun i _ => ?_
  cases x i <;> simp

private theorem mut_symm (p : ℝ) (x y : Fin n → Bool) :
    mutProb p x y = mutProb p y x := by
  unfold mutProb
  exact prod_congr rfl fun i _ => by cases x i <;> cases y i <;> rfl

private theorem mut_nn {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y : Fin n → Bool) :
    0 ≤ mutProb p x y := by
  apply prod_nonneg
  intro i _
  split
  · exact sub_nonneg.mpr hq
  · exact hp

private theorem law_apply (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ)
    (v : (Fin n → Bool) → ℝ) :
    ∑ z, law f p (t+1) z * v z =
    ∑ x, law f p t x * ∑ y, mutProb p x y * (if f x ≤ f y then v y else v x) := by
  simp only [law, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f x ≤ f y <;> simp [h]

private theorem law_total (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) :
    ∑ z, law f p t z = 1 := by
  induction t with
  | zero => simp [law, show (2:ℝ)^n ≠ 0 by positivity]
  | succ t ih =>
    simpa [mut_total,ih] using law_apply f p t (fun _ => 1)

private theorem tail_eq (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) :
    tail f p t = 1 - law f p t (fun _ => true) := by
  rw [eq_sub_iff_add_eq,add_comm,← law_total f p t]
  simpa [tail,Finset.sum_filter] using sum_filter_add_sum_filter_not univ (fun z : Fin n → Bool => z = fun _ => true)
    (law f p t)

private theorem best {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : Fin n → Bool)
    (hx : x ≠ fun _ => true) : linear w x < linear w (fun _ => true) := by
  have u : ∃ i, x i ≠ true := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := u
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
  · cases x j <;> simp [(hw j).le]
  · simp [hi,hw]

private theorem at_best {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (p : ℝ) (t : ℕ) :
    let a : Fin n → Bool := fun _ => true
    law (linear w) p (t+1) a =
      (∑ x, law (linear w) p t x * mutProb p x a) +
        law (linear w) p t a * (1-mutProb p a a) := by
  intro a
  let V := fun z => if z = a then (1:ℝ) else 0
  have h : law (linear w) p (t+1) a = ∑ z, law (linear w) p (t+1) z * V z := by simp [V]
  rw [h,law_apply]
  have step (x : Fin n → Bool) :
      (∑ y, mutProb p x y * (if linear w x ≤ linear w y then V y else V x)) =
      mutProb p x a + V x * (1-mutProb p a a) := by
    by_cases hx : x = a
    · subst x
      have all (y : Fin n → Bool) : (if linear w a ≤ linear w y then V y else V a) = 1 := by
        by_cases hy : y = a
        · simp [hy,V]
        · rw [if_neg (not_le.mpr (best hw y hy))]; simp [V]
      simp_rw [all]
      simp [mut_total,V]
    · have all (y : Fin n → Bool) : (if linear w x ≤ linear w y then V y else V x) = V y := by
        by_cases hy : y = a
        · rw [hy,if_pos (best hw x hx).le]
        · simp [V,hx,hy]
      simp_rw [all]
      simp [V,hx]
  simp_rw [step,mul_add]
  rw [sum_add_distrib]
  simp [V]

/-- Errors of rate 1/n form a single colour class of a uniform colouring.
The identity holds against an arbitrary test function. -/
private theorem one_colour (j : Fin n) (h : (Fin n → Bool) → ℝ) :
    (∑ x, mutProb (1/n) x (fun _ => true) * h x) =
    ∑ c : Fin n → Fin n, (1/(n:ℝ))^n * h (fun i => decide (c i ≠ j)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := j.isLt; omega)
  let u := (1/(n:ℝ))
  have nu : (n:ℝ) * u = 1 := by unfold u; field_simp
  let g := fun (b : Bool) (r : Fin n) => if b = decide (r ≠ j) then u else 0
  have at_bit (b : Bool) : ∑ r, g b r = if b = true then 1-u else u := by
    cases b
    · simp [g]
    · have eq (r : Fin n) : g true r = u - (if r = j then u else 0) := by
        by_cases a : r = j <;> simp [g,a]
      simp [eq,sum_sub_distrib,nu]
  have at_word (x : Fin n → Bool) :
      mutProb (1/n) x (fun _ => true) = ∑ c : Fin n → Fin n, ∏ i, g (x i) (c i) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin n) (fun i r => g (x i) r)]
    exact prod_congr rfl fun i _ => (at_bit (x i)).symm
  have test (x : Fin n → Bool) (c : Fin n → Fin n) :
      (∏ i, g (x i) (c i)) =
        if x = (fun i => decide (c i ≠ j)) then (1/(n:ℝ))^n else 0 := by
    split
    · rename_i e
      subst x
      simp [g,u]
    · rename_i e
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [at_word,sum_mul,test]
  rw [sum_comm]
  simp

/-- A change in the test function can be checked after summing over
classes for each fixed colouring. -/
private theorem colour_average (hn : 0 < n) (f g : (Fin n → Bool) → ℝ)
    (h : ∀ c : Fin n → Fin n, (∑ j, f (fun i => decide (c i ≠ j))) ≤
      ∑ j, g (fun i => decide (c i ≠ j))) :
    ∑ x, mutProb (1/n) x (fun _ => true) * f x ≤
    ∑ x, mutProb (1/n) x (fun _ => true) * g x := by
  have lawc (v : (Fin n → Bool) → ℝ) :
      (n:ℝ) * ∑ x, mutProb (1/n) x (fun _ => true) * v x =
      ∑ c : Fin n → Fin n, (1/(n:ℝ))^n * ∑ j, v (fun i => decide (c i ≠ j)) := by
    conv_rhs => simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n → Fin n)))]
    simp_rw [← one_colour]
    simp
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [lawc,lawc]
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (by positivity)

/-- For nonnegative votes with positive total, the sum over colour
classes of the tie-adjusted number of wins is at least 2n-2. -/
private theorem majority (a : Fin n → ℝ) (hn : ∀ j, 0 ≤ a j)
    (T : ℝ) (hT : 0 < T) (ht : ∑ j, a j = T) (r : Fin n → ℝ)
    (small : ∀ j, 2*a j < T → r j = 2)
    (tie : ∀ j, 2*a j = T → r j = 1)
    (large : ∀ j, T < 2*a j → r j = 0) :
    2*(n:ℝ) - 2 ≤ ∑ j, r j := by
  by_cases h : ∃ j, T < 2*a j
  · obtain ⟨j,hj⟩ := h
    have eq (k) : r k = 2 - (if k = j then 2 else 0) := by
      by_cases hk : k = j
      · simp [hk, large _ hj]
      have s : a j + a k ≤ T := by
        rw [← ht]
        have u := sum_le_sum_of_subset_of_nonneg (subset_univ ({j,k} : Finset (Fin n)))
          (f := a) (fun i _ _ => hn i)
        simpa [Ne.symm hk] using u
      rw [if_neg hk,sub_zero, small k (by linarith)]
    simp_rw [eq]
    simp [sum_sub_distrib,mul_comm]
  · push Not at h
    have pt (j) : 2*T - 2*a j ≤ T*r j := by
      rcases (h j).eq_or_lt with e|e
      · rw [tie _ e]; linarith
      · rw [small _ e]; linarith [hn j]
    have all := sum_le_sum fun j (_ : j ∈ univ) => pt j
    rw [sum_sub_distrib,← mul_sum,← mul_sum,ht] at all
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
    rw [← mul_sum] at all
    apply le_of_mul_le_mul_left _ hT
    linarith

private theorem leading (s : Finset (Fin n)) (k : Fin n)
    (high : ∀ i ∈ s, i ≤ k) :
    ∑ i ∈ s.erase k, (2:ℝ)^i.val < (2:ℝ)^k.val := by
  have sub : (s.erase k).image Fin.val ⊆ range k.val := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have e := mem_erase.mp hi
    exact mem_range.mpr (show i < k from lt_of_le_of_ne (high i e.2) e.1)
  have lt : ∑ i ∈ range k.val, (2:ℝ)^i < (2:ℝ)^k.val := by
    linarith only [geom_sum_mul (2:ℝ) k.val]
  have le := sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => (2:ℝ)^i) (fun _ _ _ => by positivity)
  rw [sum_image Fin.val_injective.injOn] at le
  exact le.trans_lt lt

/-- On a fixed mutation mask, compare each colour against its complement. -/
private theorem compare_votes (s : Finset (Fin n)) (hs : s.Nonempty)
    (c : Fin n → Fin n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (vote : (Fin n → ℝ) → Fin n → ℝ)
    (defn : ∀ v j, vote v j =
      let x := ∑ i ∈ s with c i = j, v i
      let t := ∑ i ∈ s, v i
      (if 2*x ≤ t then 1 else 0) + (if 2*x < t then 1 else 0)) :
    ∑ j, vote (fun i => (2:ℝ)^i.val) j ≤ ∑ j, vote w j := by
  let k := s.max' hs
  let u := fun i : Fin n => (2:ℝ)^i.val
  have lead : ∑ i ∈ s.erase k, u i < u k :=
    leading s k (fun i h => le_max' _ i h)
  have lost : vote u (c k) = 0 := by
    have hk : k ∈ s := max'_mem _ _
    have hv : u k ≤ ∑ i ∈ s with c i = c k, u i :=
      single_le_sum (f := u) (fun i _ => by unfold u; positivity) (mem_filter.mpr ⟨hk,rfl⟩)
    have sumk := add_sum_erase s u hk
    have h : ∑ i ∈ s, u i < 2 * ∑ i ∈ s with c i = c k, u i := by linarith
    simp [defn,h.not_ge,h.not_gt]
  have cap (j) : vote u j ≤ 2 - (if j = c k then 2 else 0) := by
    by_cases e : j = c k
    · simp [e,lost]
    · rw [defn,if_neg e]
      dsimp only
      split_ifs <;> norm_num
  have sumcap := sum_le_sum fun j (_ : j ∈ univ) => cap j
  refine sumcap.trans ?_
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_comm (n:ℝ)]
  apply majority (fun j => ∑ i ∈ s with c i = j, w i)
    (fun _ => sum_nonneg fun i _ => (hw i).le) (∑ i ∈ s, w i)
    (sum_pos (fun i _ => hw i) hs) (sum_fiberwise s c w)
  · intro j h
    rw [defn]
    norm_num [h.le,h]
  · intro j h
    rw [defn]
    simp [h]
  · intro j h
    rw [defn]
    simp [h.not_ge,h.not_gt]

/-- Rewrite a transition in terms of the two ends of each undirected
edge. Equal fitness exchanges the two states. -/
theorem incoming (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) (x : Fin n → Bool) :
    law f p (t+1) x =
    ∑ y, mutProb p x y *
      ((if f y ≤ f x then law f p t y else 0) +
        (if f y < f x then law f p t x else 0)) := by
  let m := law f p t
  have part (y z : Fin n → Bool) :
      m y * (mutProb p y z *
        (if f y ≤ f z then (if z = x then 1 else 0) else (if y = x then 1 else 0))) =
      (if z = x then mutProb p y x * (if f y ≤ f x then m y else 0) else 0) +
      (if y = x then mutProb p x z * (if f z < f x then m x else 0) else 0) := by
    by_cases hy : y = x <;> by_cases hz : z = x
    · simp [hy,hz,mul_comm]
    · subst y
      by_cases h : f x ≤ f z
      · simp [hz,h,not_lt.mpr h]
      · simp [hz,h,lt_of_not_ge h,mul_comm]
    · subst z
      by_cases h : f y ≤ f x <;> simp [hy,h,mul_comm]
    · simp [hy,hz]
  rw [law]
  change ∑ y, m y * _ = _
  simp_rw [mul_sum,part,sum_add_distrib]
  rw [sum_comm (f := fun y z => if y = x then mutProb p x z *
    (if f z < f x then m x else 0) else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [mut_symm p y x,mul_add]

/-- The transition from uniform is a mixture over mutation masks.
The bracket is the number of inputs sent to the given vertex. -/
private theorem uniform_masks (w : Fin n → ℝ) (p : ℝ) (x : Fin n → Bool) :
    law (linear w) p 1 x =
      let z := fun (m : Fin n → Bool) i => if m i then !(x i) else x i
      (1/2^n) * ∑ m : Fin n → Bool, (∏ i, if m i then p else 1-p) *
        ((if linear w (z m) ≤ linear w x then 1 else 0) +
         (if linear w (z m) < linear w x then 1 else 0)) := by
  let z := fun (m : Fin n → Bool) (i : Fin n) => if m i then !(x i) else x i
  let E : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := z
      invFun := fun y i => if x i then !(y i) else y i
      left_inv := by
        intro m
        funext i
        dsimp only [z]
        cases x i <;> cases m i <;> rfl
      right_inv := by
        intro y
        funext i
        dsimp only [z]
        exact (by decide : ∀ a b : Bool, (if (if a then !b else b) then !a else a) = b)
          (x i) (y i) }
  rw [incoming _ _ 0,← Equiv.sum_comp E]
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have wt : mutProb p x (E m) = ∏ i, if m i then p else 1-p := by
    refine prod_congr rfl fun i _ => ?_
    change (if x i = z m i then 1-p else p) = _
    unfold z
    cases x i <;> cases m i <;> rfl
  rw [wt]
  change _ * ((if linear w (z m) ≤ linear w x then 1/2^n else 0) +
          (if linear w (z m) < linear w x then 1/2^n else 0)) = _
  split_ifs <;> ring

/-- For any first mask the density of the second, successful
mutation compares the two preimage counts in the required direction. -/
theorem mask_comparison (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (m : Fin n → Bool) :
    let z := fun (x : Fin n → Bool) i => if m i then !(x i) else x i
    let b := fun i : Fin n => (2:ℝ)^i.val
    let count := fun (v : Fin n → ℝ) (x : Fin n → Bool) =>
      (if linear v (z x) ≤ linear v x then (1:ℝ) else 0) +
      (if linear v (z x) < linear v x then 1 else 0)
    (∑ x, mutProb (1/n) x (fun _ => true) * count b x) ≤
    ∑ x, mutProb (1/n) x (fun _ => true) * count w x := by
  intro z b count
  apply colour_average hn
  intro c
  let s := univ.filter (fun i => m i = true)
  let word := fun j i => decide (c i ≠ j)
  by_cases h : s.Nonempty
  · refine compare_votes s h c w hw (fun v j => count v (word j)) ?_
    intro v j
    let X := ∑ i ∈ s with c i = j, v i
    let T := ∑ i ∈ s, v i
    have gain : linear v (z (word j)) - linear v (word j) = 2*X - T := by
      unfold linear X T s
      rw [sum_filter,sum_filter,sum_filter,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold z word
      cases m i <;> by_cases e : c i = j <;> simp [e]
      ring
    have le : linear v (z (word j)) ≤ linear v (word j) ↔ 2*X ≤ T := by
      constructor <;> intro h' <;> linarith
    have lt : linear v (z (word j)) < linear v (word j) ↔ 2*X < T := by
      constructor <;> intro h' <;> linarith
    change count v (word j) = (if 2*X ≤ T then 1 else 0) + (if 2*X < T then 1 else 0)
    simp only [count,le,lt]
  · have same (x) : z x = x := by
      funext i
      have no : m i ≠ true := fun e => h ⟨i,mem_filter.mpr ⟨mem_univ i,e⟩⟩
      simp [z,no]
    simp [count,same]

theorem two_rounds (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    tail (linear w) (1/n) 2 ≤ tail (binVal (n := n)) (1/n) 2 := by
  let b := fun i : Fin n => (2:ℝ)^i.val
  have hb (i) : 0 < b i := by unfold b; positivity
  let a : Fin n → Bool := fun _ => true
  let p := 1/(n:ℝ)
  have eq : law (linear w) p 1 a = law (linear b) p 1 a := by
    rw [at_best hw p 0,at_best hb p 0]
    rfl
  rw [tail_eq,tail_eq]
  apply sub_le_sub_left
  change law (linear b) p 2 a ≤ law (linear w) p 2 a
  rw [at_best hb p 1,at_best hw p 1]
  rw [eq]
  refine add_le_add ?_ le_rfl
  simp_rw [uniform_masks]
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [sum_mul]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin n → Bool))) (f :=
    fun (x m : Fin n → Bool) => ((∏ i, if m i then p else 1-p) *
      ((if linear w (fun i => if m i then !(x i) else x i) ≤ linear w x then 1 else 0) +
       (if linear w (fun i => if m i then !(x i) else x i) < linear w x then 1 else 0))) *
       mutProb p x a)]
  refine sum_le_sum fun m _ => ?_
  simp only [mul_assoc,← mul_sum]
  have wp : 0 ≤ ∏ i, if m i then p else 1-p := by
    refine prod_nonneg fun i _ => ?_
    split
    · unfold p; positivity
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ n by exact_mod_cast hn)
        |>.trans (by norm_num))
  apply mul_le_mul_of_nonneg_left _ wp
  simpa only [mul_comm] using mask_comparison hn w hw m

/-!
Invariants of the competing distribution. The reflection argument includes
the exchange comparison in @bobjones523's notes on the original problem.
For a bit flip, all states on the positive side gain the same amount of
fitness. For the transposition of two bits, it is the difference of the
two weights. The equal-weight case gives exact symmetry.
-/

private theorem law_nn (f : (Fin n → Bool) → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (t : ℕ) (x : Fin n → Bool) :
    0 ≤ law f p t x := by
  induction t generalizing x with
  | zero => rw [law]; positivity
  | succ t ih =>
    rw [incoming]
    refine sum_nonneg fun y _ => mul_nonneg (mut_nn hp hq x y) (add_nonneg ?_ ?_)
    · split <;> first | apply ih | exact le_rfl
    · split <;> first | apply ih | exact le_rfl

private theorem edge_order (a c : ℝ)
    (k l : ℝ) (hl : 0 ≤ l) (hk : l ≤ k) (r s u v : ℝ) (hs : s ≤ r) (hv : v ≤ u) :
    k * ((if c ≤ a then v else 0) + (if c < a then s else 0)) +
      l * ((if c ≤ a then u else 0) + (if c < a then s else 0)) ≤
    k * ((if c ≤ a then u else 0) + (if c < a then r else 0)) +
      l * ((if c ≤ a then v else 0) + (if c < a then r else 0))
    := by
  have hk0 := hl.trans hk
  have v1 := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hv)
  have v2 := mul_nonneg (add_nonneg hk0 hl) (sub_nonneg.mpr hs)
  have v3 := mul_nonneg hl (sub_nonneg.mpr hs)
  have v4 := mul_nonneg hk0 (sub_nonneg.mpr hs)
  split_ifs <;> linarith

theorem reflect_mass (f : (Fin n → Bool) → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (e : Equiv.Perm (Fin n → Bool))
    (side : (Fin n → Bool) → Prop)
    (inv : ∀ x, e (e x) = x)
    (all : ∀ y, e y = y ∨ side y ∨ side (e y))
    (iso : ∀ x y, mutProb p (e x) (e y) = mutProb p x y)
    (near : ∀ x y, side x → side y → mutProb p x (e y) ≤ mutProb p x y)
    (d : ℝ) (hd : 0 ≤ d) (gain : ∀ x, side x → f (e x) = f x - d)
    (t : ℕ) (x : Fin n → Bool) (hx : side x) :
    law f p t (e x) ≤ law f p t x := by
  induction t generalizing x with
  | zero => simp only [law,le_refl]
  | succ t ih =>
    let m := law f p t
    let B := fun (a b y z : ℝ) =>
      (if b ≤ a then z else 0) + (if b < a then y else 0)
    let K := fun x y => mutProb p x y * B (f x) (f y) (m x) (m y)
    have better (a b c d y z : ℝ) (ha : b ≤ a) (hc : d ≤ c)
        (hy : 0 ≤ y) (hz : 0 ≤ z) :
        B b c y z ≤ B a d y z := by
      unfold B
      split_ifs <;> linarith
    have mx : m (e x) ≤ m x := ih x hx
    have mx' : f (e x) ≤ f x := by rw [gain x hx]; linarith
    have cross (z) : mutProb p (e x) z = mutProb p x (e z) := by
      simpa only [inv] using iso x (e z)
    have pair (y) (hy : side y) :
        K (e x) y + K (e x) (e y) ≤ K x y + K x (e y) := by
      have ny := law_nn f hp hq t
      have my : m (e y) ≤ m y := ih y hy
      let k := mutProb p x y
      let l := mutProb p x (e y)
      have hl : 0 ≤ l := mut_nn hp hq _ _
      have a : K (e x) y ≤ l * B (f x) (f y) (m (e x)) (m y) := by
        unfold K
        rw [cross]
        exact mul_le_mul_of_nonneg_left
          (better _ _ _ _ _ _ mx' le_rfl (ny _) (ny _)) hl
      have b : l * B (f (e x)) (f (e y)) (m x) (m (e y)) ≤ K x (e y) :=
        mul_le_mul_of_nonneg_left (better _ _ _ _ _ _ mx' le_rfl (ny _) (ny _)) hl
      have h : B (f (e x)) (f (e y)) (m (e x)) (m (e y)) =
          B (f x) (f y) (m (e x)) (m (e y)) := by
        simp only [B,gain x hx,gain y hy,sub_le_sub_iff_right,sub_lt_sub_iff_right]
      have h' : B (f (e x)) (f (e y)) (m x) (m (e y)) =
          B (f x) (f y) (m x) (m (e y)) := by
        simp only [B,gain x hx,gain y hy,sub_le_sub_iff_right,sub_lt_sub_iff_right]
      rw [h'] at b
      rw [add_comm (K (e x) y)]
      refine le_trans (add_le_add le_rfl a) (le_trans ?_ (add_le_add le_rfl b))
      unfold K
      rw [iso,h]
      exact edge_order (f x) (f y) k l hl
        (near x y hx hy) _ _ _ _ mx my
    have sum_pair (y) : K (e x) y + K (e x) (e y) ≤ K x y + K x (e y) := by
      rcases all y with hy|hy|hy
      · rw [hy]
        have s : K (e x) y ≤ K x y := by
          unfold K
          rw [cross,hy]
          refine mul_le_mul_of_nonneg_left ?_ (mut_nn hp hq _ _)
          refine (better _ _ _ _ _ _ mx' le_rfl (law_nn f hp hq _ _) (law_nn f hp hq _ _)).trans ?_
          unfold B
          split_ifs <;> linarith
        exact add_le_add s s
      · exact pair y hy
      · simpa only [inv,add_comm] using pair (e y) hy
    have h := sum_le_sum fun y (_ : y ∈ univ) => sum_pair y
    simp only [sum_add_distrib,Equiv.sum_comp] at h
    rw [incoming,incoming]
    change (∑ y, K (e x) y) ≤ ∑ y, K x y
    linarith

/-- A change of a single bit from zero to one cannot decrease the
probability of the state. -/
theorem one_bit {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (t : ℕ) (k : Fin n)
    (x : Fin n → Bool) (hx : x k = true) :
    law (linear w) p t (fun i => if i = k then false else x i) ≤
    law (linear w) p t x := by
  let flip := fun (y : Fin n → Bool) i => if i = k then !(y i) else y i
  have inv (y) : flip (flip y) = y := by
    funext i
    by_cases h : i = k <;> simp [flip,h]
  let e : Equiv.Perm (Fin n → Bool) := ⟨flip,flip,inv,inv⟩
  have xe : (fun i => if i = k then false else x i) = e x := by
    funext i
    change _ = flip x i
    by_cases h : i = k <;> simp [flip,h,hx]
  rw [xe]
  refine reflect_mass (linear w) hp (by linarith) e (fun y => y k = true)
    inv ?_ ?_ ?_ (w k) (hw k).le ?_ t x hx
  · intro y
    right
    change y k = true ∨ flip y k = true
    cases hk : y k <;> simp [flip,hk]
  · intro y z
    refine prod_congr rfl fun i _ => ?_
    change (if flip y i = flip z i then 1-p else p) = _
    by_cases h : i = k <;> simp [flip,h]
  · intro y z hy hz
    change mutProb p y (flip z) ≤ mutProb p y z
    unfold mutProb
    apply prod_le_prod
    · intro i _
      split <;> linarith
    · intro i _
      by_cases h : i = k
      · simp [flip,h,hy,hz]; linarith
      · simp [flip,h]
  · intro y hy
    change linear w (flip y) = linear w y - w k
    have diff : linear w y - linear w (flip y) = w k := by
      unfold linear
      rw [← sum_sub_distrib, sum_eq_single k]
      · simp [flip,hy]
      · intro i _ h; simp [flip,h]
      · simp
    linarith

/-- A rising exchange also cannot decrease the probability. In particular
a swap of two equally weighted bits preserves the law. -/
theorem two_bits {w : Fin n → ℝ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2)
    (t : ℕ) (i j : Fin n) (hij : w j ≤ w i)
    (x : Fin n → Bool) (hi : x i = true) (hj : x j = false) :
    law (linear w) p t (x ∘ Equiv.swap i j) ≤ law (linear w) p t x := by
  have ne : i ≠ j := fun e => by simp [e,hj] at hi
  let σ := Equiv.swap i j
  let flip := fun y : Fin n → Bool => y ∘ σ
  have inv (y) : flip (flip y) = y := by
    funext k
    simp [flip,σ]
  let e : Equiv.Perm (Fin n → Bool) := ⟨flip,flip,inv,inv⟩
  refine reflect_mass (linear w) hp (by linarith) e (fun y => y i = true ∧ y j = false)
    inv ?_ ?_ ?_ (w i - w j) (sub_nonneg.mpr hij) ?_ t x ⟨hi,hj⟩
  · intro y
    by_cases same : y i = y j
    · left
      change y ∘ Equiv.swap i j = y
      funext k
      by_cases a : k = i
      · simp [a,same]
      by_cases b : k = j
      · simp [b,same]
      simp [Equiv.swap_apply_of_ne_of_ne a b]
    · right
      change (y i = true ∧ y j = false) ∨ (flip y i = true ∧ flip y j = false)
      cases a : y i <;> cases b : y j <;> simp [flip,σ,a,b] at same ⊢
  · intro y z
    exact Equiv.prod_comp σ (fun k => if y k = z k then 1-p else p)
  · rintro y z ⟨yi,yj⟩ ⟨zi,zj⟩
    change mutProb p y (flip z) ≤ mutProb p y z
    unfold mutProb
    apply prod_le_prod
    · intro k _
      split <;> linarith
    · intro k _
      by_cases a : k = i
      · simp [flip,σ,a,yi,zi,zj]; linarith
      by_cases b : k = j
      · simp [flip,σ,b,yj,zi,zj]; linarith
      simp [flip,σ,Equiv.swap_apply_of_ne_of_ne a b]
  · rintro y ⟨yi,yj⟩
    change linear w (flip y) = linear w y - (w i-w j)
    have point (k) :
        (if y k then w k else 0) - (if flip y k then w k else 0) =
        (if k = i then w i else 0) - (if k = j then w j else 0) := by
      by_cases a : k = i
      · simp [a,flip,σ,yi,yj,ne]
      by_cases b : k = j
      · simp [b,flip,σ,yi,yj,ne.symm]
      simp [a,b,flip,σ,Equiv.swap_apply_of_ne_of_ne a b]
    have diff : linear w y - linear w (flip y) = w i-w j := by
      unfold linear
      rw [← sum_sub_distrib]
      simp_rw [point]
      simp [sum_sub_distrib]
    linarith

/-- A linear comparison on all positive level sets also holds with
the original nonnegative density. -/
private theorem layers {α : Type} [Fintype α] (g : α → ℝ) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (cut : ∀ a : ℝ, 0 < a → 0 ≤ ∑ x ∈ univ.filter (fun x => a ≤ w x), g x) :
    0 ≤ ∑ x, w x * g x := by
  classical
  suffices aux : ∀ s : Finset α, s = univ.filter (fun x => 0 < w x) →
      0 ≤ ∑ x, w x * g x from aux _ rfl
  intro s
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    intro hs
    have mem (x) : x ∈ s ↔ 0 < w x := by simp [hs]
    by_cases e : s.Nonempty
    · obtain ⟨z,hz,low⟩ := exists_min_image s w e
      have pos := (mem z).mp hz
      have lev : univ.filter (fun x => w z ≤ w x) = s := by
        ext x
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun h => (mem x).mpr (pos.trans_le h),low x⟩
      have hcut := cut _ pos
      rw [lev] at hcut
      let v := fun x => max (w x - w z) 0
      have sub : univ.filter (fun x => 0 < v x) ⊂ s := by
        refine ⟨fun x hx => (mem x).mpr ?_,fun h => ?_⟩
        · have t := (mem_filter.mp hx).2
          simp [v] at t
          exact pos.trans t
        · simpa [v] using (mem_filter.mp (h hz)).2
      have nextcut (a : ℝ) (ha : 0 < a) :
          0 ≤ ∑ x ∈ univ.filter (fun x => a ≤ v x), g x := by
        have eq : univ.filter (fun x => a ≤ v x) =
            univ.filter (fun x => a+w z ≤ w x) := by
          ext x
          simp [v,not_le.mpr ha,le_sub_iff_add_le]
        rw [eq]
        exact cut _ (add_pos ha pos)
      have rest := ih _ sub v (fun _ => le_max_right ..) nextcut rfl
      have dist (x) :
          w x * g x = v x * g x + w z * (if x ∈ s then g x else 0) := by
        by_cases h : x ∈ s
        · simp only [v,h,if_true,max_eq_left (sub_nonneg.mpr (low x h))]
          ring
        · have z0 := le_antisymm (not_lt.mp (mt (mem x).mpr h)) (hw x)
          simp [h,z0,v,max_eq_right (neg_nonpos.mpr pos.le)]
      simp_rw [dist]
      rw [sum_add_distrib,← mul_sum,← sum_filter]
      simpa using add_nonneg rest (mul_nonneg pos.le hcut)
    · have zero (x) : w x = 0 := le_antisymm
        (le_of_not_gt fun h => e ⟨x,(mem x).mpr h⟩) (hw x)
      simp [zero]

private theorem sorted_tail (w : Fin n → ℝ) (p : ℝ) (t : ℕ) (σ : Equiv.Perm (Fin n)) :
    tail (linear (w ∘ σ)) p t = tail (linear w) p t := by
  let e : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  have fit (x) : linear (w ∘ σ) (e x) = linear w x :=
    Equiv.sum_comp σ (fun i => if x i then w i else 0)
  have weight (x y) : mutProb p (e x) (e y) = mutProb p x y :=
    Equiv.prod_comp σ (fun i => if x i = y i then 1-p else p)
  have same (j) (x) : law (linear (w ∘ σ)) p j (e x) = law (linear w) p j x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [incoming,incoming,← Equiv.sum_comp e]
      exact sum_congr rfl fun y _ => by rw [weight,fit,fit,ih,ih]
  rw [tail_eq,tail_eq]
  exact congrArg (fun u => 1-u) (same t (fun _ => true))

/-- The payoff at distance one from the end depends only on the state,
even when the fitness comparison has ties. -/
private theorem one_left {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (x : Fin n → Bool) :
    let a : Fin n → Bool := fun _ => true
    let V := fun z => if z = a then (1:ℝ) else 0
    ∑ y, mutProb p x y * (if linear w x ≤ linear w y then V y else V x) =
      if x = a then 1 else mutProb p x a := by
  intro a V
  by_cases h : x = a
  · subst x
    have all (y) : (if linear w a ≤ linear w y then V y else V a) = 1 := by
      by_cases hy : y = a
      · simp [hy,V]
      · rw [if_neg (not_le.mpr (best hw y hy))]
        simp [V]
    simp_rw [all]
    simp [mut_total]
  · have all (y) : (if linear w x ≤ linear w y then V y else V x) = V y := by
      by_cases hy : y = a
      · rw [hy,if_pos (best hw x h).le]
      · simp [V,h,hy]
    simp_rw [all]
    simp [V,h]

private theorem full_cut (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let p := 1/(n:ℝ)
    let a : Fin n → Bool := fun _ => true
    let V := fun z => if z = a then 1 else mutProb p z a
    let score := fun (f : (Fin n → Bool) → ℝ) =>
      ∑ x, ∑ y, mutProb p x y * (if f x ≤ f y then V y else V x)
    score binVal ≤ score (linear w) := by
  intro p a V score
  have calcScore (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
      law (linear b) p 2 a = (1/2^n) * score (linear b) := by
    let U := fun z => if z = a then (1:ℝ) else 0
    have goal : law (linear b) p 2 a = ∑ z, law (linear b) p 2 z * U z := by simp [U]
    rw [goal,law_apply _ _ 1]
    have step (x) :
        (∑ y, mutProb p x y * (if linear b x ≤ linear b y then U y else U x)) = V x :=
      one_left hb p x
    simp_rw [step]
    rw [law_apply _ _ 0]
    simp only [score,law,mul_sum]
  have base := two_rounds hn w hw
  rw [tail_eq,tail_eq,sub_le_sub_iff_left] at base
  change law (linear (fun i : Fin n => (2:ℝ)^i.val)) p 2 a ≤ law (linear w) p 2 a at base
  rw [calcScore _ (fun i => by positivity),calcScore _ hw] at base
  exact le_of_mul_le_mul_left base (by positivity)

/-!
Neither remaining question involves the evolving law of the competing
process or a comparison between two hitting times. Choose a family A
closed under adding a one or moving it to a bit of at least equal
weight. Compare a single selection step, starting uniformly on A.

H1 has an explicit terminal reward. The full cube was already treated
by the colouring argument. H2 is the same test with at least two more
BinVal steps. Only this fixed, weight-independent continuation recurs.
-/

/-- The penultimate comparison on a proper family. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → Monotone w →
  ∀ A : Finset (Fin n → Bool), A ≠ univ →
    (∀ (x : Fin n → Bool) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A) →
    (∀ (x : Fin n → Bool) (i j : Fin n), w j ≤ w i → x i = true → x j = false →
      (x ∘ Equiv.swap i j) ∈ A → x ∈ A) →
    let p := 1/(n:ℝ)
    let a : Fin n → Bool := fun _ => true
    let V := fun z => if z = a then 1 else mutProb p z a
    let score := fun (f : (Fin n → Bool) → ℝ) =>
      ∑ x ∈ A, ∑ y, mutProb p x y * (if f x ≤ f y then V y else V x)
    score binVal ≤ score (linear w)

/-- The comparison earlier in the run, with a BinVal continuation. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → Monotone w →
  ∀ A : Finset (Fin n → Bool),
    (∀ (x : Fin n → Bool) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A) →
    (∀ (x : Fin n → Bool) (i j : Fin n), w j ≤ w i → x i = true → x j = false →
      (x ∘ Equiv.swap i j) ∈ A → x ∈ A) →
    let p := 1/(n:ℝ)
    ∀ V : ℕ → (Fin n → Bool) → ℝ,
      (∀ x, V 0 x = if x = (fun _ => true) then 1 else 0) →
      (∀ r x, V (r+1) x =
        ∑ y, mutProb p x y * (if binVal x ≤ binVal y then V r y else V r x)) →
      ∀ r : ℕ, 2 ≤ r →
        let score := fun (f : (Fin n → Bool) → ℝ) =>
          ∑ x ∈ A, ∑ y, mutProb p x y * (if f x ≤ f y then V r y else V r x)
        score binVal ≤ score (linear w)

theorem main : H1 → H2 → OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1.H2 := by
  intro last early n u t hn hu
  classical
  rw [← sorted_tail u (1/n) t (Tuple.sort u)]
  let w := u ∘ Tuple.sort u
  have hw (i) : 0 < w i := hu _
  have hs : Monotone w := Tuple.monotone_sort u
  let p := 1/(n:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : p ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  let f := linear w
  let b := @binVal n
  let a : Fin n → Bool := fun _ => true
  let E := fun (g v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) =>
    ∑ y, mutProb p x y * (if g x ≤ g y then v y else v x)
  let V : ℕ → (Fin n → Bool) → ℝ :=
    Nat.rec (motive := fun _ => (Fin n → Bool) → ℝ)
      (fun x => if x = a then 1 else 0) (fun _ => E b)
  have init (x) : V 0 x = if x = a then 1 else 0 := rfl
  have recV (r x) : V (r+1) x = E b (V r) x := rfl
  let R := fun x => if x = a then 1 else mutProb p x a
  have ef (x) : E f (V 0) x = R x := one_left hw p x
  have eb (x) : E b (V 0) x = R x :=
    one_left (w := fun i : Fin n => (2:ℝ)^i.val) (fun _ => by positivity) p x
  have compare (i r : ℕ) :
      (∑ x, law f p i x * V (r+1) x) ≤ ∑ x, law f p (i+1) x * V r x := by
    rw [law_apply]
    change (∑ x, law f p i x * E b (V r) x) ≤ ∑ x, law f p i x * E f (V r) x
    rw [← sub_nonneg,← sum_sub_distrib]
    simp_rw [← mul_sub]
    apply layers _ _ (law_nn f hp (by linarith) i)
    intro c _
    let A := univ.filter (fun x => c ≤ law f p i x)
    have mem (x) : x ∈ A ↔ c ≤ law f p i x := by simp [A]
    have bit (x : Fin n → Bool) (k : Fin n) (hx : x k = true)
        (hy : (fun j => if j = k then false else x j) ∈ A) : x ∈ A :=
      (mem _).mpr (((mem _).mp hy).trans (one_bit hw hp hq i k x hx))
    have swap (x : Fin n → Bool) (k j : Fin n) (hjk : w j ≤ w k)
        (hk : x k = true) (hj : x j = false) (hy : (x ∘ Equiv.swap k j) ∈ A) : x ∈ A :=
      (mem _).mpr (((mem _).mp hy).trans (two_bits hp hq i k j hjk x hk hj))
    rw [sum_sub_distrib,sub_nonneg]
    change (∑ x ∈ A, E b (V r) x) ≤ ∑ x ∈ A, E f (V r) x
    match r with
    | 0 => simp_rw [ef,eb]; exact le_rfl
    | 1 =>
      have h : V 1 = R := funext eb
      rw [h]
      by_cases full : A = univ
      · rw [full]
        exact full_cut (by omega) w hw
      · exact last n hn w hw hs A full bit swap
    | r+2 => exact early n hn w hw hs A bit swap V init recV (r+2) (by omega)
  have before (i r : ℕ) :
      (∑ x, law f p i x * V r x) ≤ law f p (i+r) a := by
    induction r generalizing i with
    | zero => simp [init]
    | succ r ih =>
      exact (compare i r).trans (by simpa only [Nat.succ_add,Nat.add_succ] using ih (i+1))
  have after (i r : ℕ) :
      (∑ x, law b p i x * V r x) = law b p (i+r) a := by
    induction r generalizing i with
    | zero => simp [init]
    | succ r ih =>
      have step : (∑ x, law b p i x * V (r+1) x) = ∑ x, law b p (i+1) x * V r x :=
        (law_apply b p i (V r)).symm
      exact step.trans (by simpa only [Nat.succ_add,Nat.add_succ] using ih (i+1))
  rw [tail_eq,tail_eq,sub_le_sub_iff_left]
  change law b p t a ≤ law f p t a
  have start : (∑ x, law b p 0 x * V t x) = ∑ x, law f p 0 x * V t x := rfl
  simpa only [Nat.zero_add] using ((after 0 t).symm.trans start).trans_le (before 0 t)

end OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1
