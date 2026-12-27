import OMAReductions.R_oeis_a267970_R1_H1_R2

-- Reduction oeis-a267970.R1.H1.R2.H2.R1 of step oeis-a267970.R1.H1.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a267970_R1_H1_R2_H2_R1

/-!
## Two parity statistics for three orbits of the 5x+1 map

Direct kernel evaluation certifies first crossings of 2^4096 from
7, 21 and 31 at indices 39589, 40860 and 39127 respectively. A return
ending before or at the crossing would repeat the crossing value earlier.

For the rest, a return above 1 means that the orbit has never reached 1.
The two exponents in the question need not count the actual steps of a
return. We work with the return itself and obtain a stronger implication.

Combine each odd expansion with the mandatory halving. Take two of
these accelerated steps at once. On inputs 4q+r the resulting map V has
values q, 25q+8, 5q+3, 5q+4 in residue order. This formula continues
through 1. The bridge to T uses it only on orbits staying above 1.

Residue 0 gives two even steps and residue 1 gives two odd steps.
The other two residues give one of each. The two hypotheses ask for
arbitrarily late and long windows with at most 5/16 even-even pairs
and at least 3/16 odd-odd pairs respectively. The windows may be
completely different. On a periodic tail the two tests transfer to
the same period by counting a rectangle in two orders. There are
then at least 14 odd steps per 16 pairs on average. The inequality
5^14 > 4^16 makes return impossible.

There is an unconditional finite estimate for V. Over x < 4^(16t)
the proportion with 3^t V^[16t](x) < 4^t x is at most 2(7/8)^t.
The weighted sum identity used here holds along any progression of odd
step. It follows by partitioning the progression into four classes and
using the odd slopes on all branches. It gives no exemption from proving
both window estimates for the three specific seeds.
-/

open OMA.S_oeis_a267970 Finset Function
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 60000 in
lemma first_crossing (s : ℕ) (hs : s ∈ ([7,21,31] : List ℕ)) :
    ∃ n : ℕ, 39127 ≤ n ∧ 2^4096 ≤ T^[n] s ∧ ∀ j < n, T^[j] s < 2^4096 := by
  let check (n : ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun x => decide (2^4096 ≤ x))
    (fun _ g x => decide (x < 2^4096) && g (T x)) n
  have good : ∃ n : ℕ, 39127 ≤ n ∧ check n s = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨39589, by decide, ?_⟩
      unfold check
      decide +kernel
    · refine ⟨40860, by decide, ?_⟩
      unfold check
      decide +kernel
    · refine ⟨39127, by decide, ?_⟩
      unfold check
      decide +kernel
  have sound (n x : ℕ) (h : check n x = true) :
      2^4096 ≤ T^[n] x ∧ ∀ j < n, T^[j] x < 2^4096 := by
    induction n generalizing x with
    | zero =>
      change decide (2^4096 ≤ x) = true at h
      exact ⟨of_decide_eq_true h,by omega⟩
    | succ n ih =>
      change (decide (x < 2^4096) && check n (T x)) = true at h
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨u,v⟩ := ih _ b
      rw [iterate_succ_apply]
      refine ⟨u,?_⟩
      intro j hj
      cases j with
      | zero => exact of_decide_eq_true a
      | succ j => rw [iterate_succ_apply]; exact v j (by omega)
  obtain ⟨n,hn,h⟩ := good
  exact ⟨n,hn,sound n s h⟩

/-- No return ending at or before index 39127 for any of the three seeds. -/
lemma prefix_bound (s : ℕ) (hs : s ∈ ([7,21,31] : List ℕ)) (i L : ℕ) (hp : 0 < L)
    (ret : T^[L] (T^[i] s) = T^[i] s) : 39127 < i+L := by
  obtain ⟨n,hn,he,hb⟩ := first_crossing s hs
  by_contra! h
  have e : T^[n] s = T^[n-L] s := by
    conv_lhs => rw [show n=(n-L-i)+(L+i) by omega,iterate_add_apply,iterate_add_apply T L i,ret,
      ←iterate_add_apply,Nat.sub_add_cancel (by omega)]
  have hh := hb (n-L) (by omega)
  omega

lemma sum_quarters (g : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ range (4*n), g x = ∑ r ∈ range 4, ∑ x ∈ range n, g (4*x+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ (n := n),sum_add_distrib]

/-- Within a residue class each branch preserves odd progression step. -/
lemma affine_pair :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    ∀ a b : ℕ, a%2=1 → ∃ c d : ℕ, c%2=1 ∧ ∀ x : ℕ, V (a*(4*x)+b)= c*x+d := by
  intro V a b ha
  have h (x : ℕ) : a*(4*x)+b = 4*(a*x)+b := by ring
  have g (x : ℕ) : (a*(4*x)+b)/4 = a*x+b/4 := by rw [h]; omega
  have e (x : ℕ) : (a*(4*x)+b)%4 = b%4 := by rw [h]; omega
  by_cases h0 : b%4=0
  · refine ⟨a,b/4,ha,fun x => ?_⟩
    simp only [V,e,g,h0,if_true]
  by_cases h1 : b%4=1
  · refine ⟨25*a,25*(b/4)+8,by omega,fun x => ?_⟩
    norm_num [V,e,g,h1]; ring
  by_cases h2 : b%4=2
  · refine ⟨5*a,5*(b/4)+3,by omega,fun x => ?_⟩
    norm_num [V,e,g,h2]; ring
  · refine ⟨5*a,5*(b/4)+4,by omega,fun x => ?_⟩
    simp only [V,e,g,h0,h1,h2,if_false]; ring

lemma initial_weights (a b r u v : ℕ) (ha : a%2=1) (hr : r<4) :
    (∑ i ∈ range 4, if (a*i+b)%4=r then u else v) = u+3*v := by
  have ha' : a%4=1 ∨ a%4=3 := by omega
  simp only [sum_range_succ, sum_range_zero, zero_add]
  split_ifs <;> omega

/-- Exact generating function for occurrences of a fixed residue in n pairs. -/
lemma weight_sum (r u v n : ℕ) (hr : r < 4) :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    let W := fun x : ℕ => if x%4=r then u else v
    ∀ a b : ℕ, a%2=1 →
      (∑ x ∈ range (4^n), ∏ i ∈ range n, W (V^[i] (a*x+b))) = (u+3*v)^n := by
  intro V W
  induction n with
  | zero => simp
  | succ n ih =>
    intro a b ha
    rw [pow_succ' 4, sum_quarters]
    have aux (j : ℕ) :
        (∑ x ∈ range (4^n), ∏ i ∈ range (n+1), W (V^[i] (a*(4*x+j)+b))) =
          (u+3*v)^n * W (a*j+b) := by
      obtain ⟨c,d,hc,he⟩ := affine_pair a (a*j+b) ha
      rw [← ih c d hc, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_range_succ',iterate_zero_apply]
      have h : a*(4*x+j)+b = a*(4*x)+(a*j+b) := by ring
      have hW : W (a*(4*x+j)+b) = W (a*j+b) := by
        have hh : a*(4*x+j)+b = 4*(a*x)+(a*j+b) := by ring
        have hm : (a*(4*x+j)+b)%4 = (a*j+b)%4 := by rw [hh]; omega
        simp only [W,hm]
      rw [hW]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [iterate_succ_apply,h]
      exact congrArg (fun z => W (V^[i] z)) (he x)
    rw [sum_congr rfl (fun j _ => aux j), ← mul_sum, pow_succ]
    exact congrArg ((u+3*v)^n * ·) (initial_weights a b r u v ha hr)

lemma weight_product (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (u v : ℕ) :
    (∏ i ∈ S, if P i then u else v) =
      u ^ (S.filter P).card * v ^ (S.filter fun i => ¬ P i).card := by
  rw [← prod_const,← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

lemma shift_exponent (u v a b c d : ℕ) (hv : v ≤ u) (hc : c ≤ a)
    (he : a+b=c+d) : u^c * v^d ≤ u^a * v^b := by
  have ea : a = c+(a-c) := by omega
  have ed : d = a-c+b := by omega
  calc
    u^c*v^d = u^c*(v^(a-c)*v^b) := by rw [ed,pow_add]
    _ ≤ u^c*(u^(a-c)*v^b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _))
    _ = _ := by rw [← mul_assoc,← pow_add,← ea]

lemma count_rare (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (W : ℕ → ℕ)
    (b : ℕ) (h : ∀ x, P x → b ≤ W x) :
    (S.filter P).card * b ≤ ∑ x ∈ S, W x := by
  calc
    _ = ∑ _ ∈ S.filter P, b := by simp
    _ ≤ ∑ x ∈ S.filter P, W x :=
      sum_le_sum fun x hx => h _ (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Exponential bounds for the two exceptional sets of starts, separately. -/
lemma rare_prefixes (t : ℕ) :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    let C := fun r x : ℕ => ((range (16*t)).filter fun i => V^[i] x % 4 = r).card
    let X := range (4^(16*t))
    (X.filter fun x => 5*t < C 0 x).card * (5^5*4^11)^t ≤ 17^(16*t) ∧
    (X.filter fun x => C 1 x < 3*t).card * (2^3*3^13)^t ≤ 11^(16*t) := by
  intro V C X
  have card (r x : ℕ) :
      C r x + ((range (16*t)).filter fun i => ¬V^[i] x%4=r).card = 16*t :=
    (card_filter_add_card_filter_not (s:=range (16*t)) (fun i => V^[i] x%4=r)).trans (card_range _)
  constructor
  · have w := weight_sum 0 5 4 (16*t) (by decide) 1 0 (by decide)
    change (∑ x ∈ X, ∏ i ∈ range (16*t), if V^[i] (1*x+0)%4=0 then 5 else 4) =
      17^(16*t) at w
    simp only [one_mul,add_zero] at w
    rw [←w]
    apply count_rare
    intro x hx
    rw [weight_product,mul_pow,← pow_mul,← pow_mul]
    exact shift_exponent _ _ _ _ _ _ (by decide) hx.le (by have := card 0 x; unfold C at *; omega)
  · have w := weight_sum 1 2 3 (16*t) (by decide) 1 0 (by decide)
    change (∑ x ∈ X, ∏ i ∈ range (16*t), if V^[i] (1*x+0)%4=1 then 2 else 3) =
      11^(16*t) at w
    simp only [one_mul,add_zero] at w
    rw [←w]
    apply count_rare
    intro x hx
    rw [weight_product,mul_pow,← pow_mul,← pow_mul,mul_comm (2 ^ _),mul_comm (2 ^ _)]
    have := card 1 x
    unfold C at *
    exact shift_exponent _ _ _ _ _ _ (by decide) (by omega) (by omega)

/-- Charge a factor of five for each missing odd step among the 2n steps. -/
lemma boost :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    let f := fun x : ℕ => if x%4=0 then 1 else 0
    let g := fun x : ℕ => if x%4=1 then 0 else 1
    ∀ x n : ℕ, 25^n*x ≤ 4^n * 5^((∑ u ∈ range n, f (V^[u] x)) +
      (∑ u ∈ range n, g (V^[u] x))) * V^[n] x := by
  intro V f g x n
  have step (z : ℕ) : 25*z ≤ 4 * 5^(f z+g z) * V z := by
    dsimp only [f,g,V]
    split_ifs <;> norm_num <;> omega
  induction n with
  | zero => simp
  | succ n ih =>
    let a := ∑ u ∈ range n, f (V^[u] x)
    let b := ∑ u ∈ range n, g (V^[u] x)
    rw [pow_succ',mul_assoc,sum_range_succ,sum_range_succ,iterate_succ_apply' V n]
    calc
      _ ≤ 25 * (4^n * 5^(a+b) * V^[n] x) := Nat.mul_le_mul_left 25 ih
      _ = 4^n * 5^(a+b) * (25 * V^[n] x) := by ring
      _ ≤ 4^n * 5^(a+b) * (4 * 5^(f (V^[n] x)+g (V^[n] x)) * V (V^[n] x)) :=
        Nat.mul_le_mul_left _ (step _)
      _ = 4^(n+1) * 5^(a+f (V^[n] x)+(b+g (V^[n] x))) * V (V^[n] x) := by
        rw [show a+f (V^[n] x)+(b+g (V^[n] x)) = (a+b)+(f (V^[n] x)+g (V^[n] x)) by omega,
          pow_add 5 (a+b),pow_succ]
        ring

lemma strict_growth (a b p : ℕ) (hp : 0 < p) (ha : 16*a ≤ 5*p) (hb : 16*b ≤ 13*p) :
    4^p * 5^(a+b) < 25^p := by
  have hc : 4^16 * 5^18 < (25:ℕ)^16 := by decide
  have h : (4^p * 5^(a+b))^16 < (25^p)^16 := by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm p 16]
    calc
      _ ≤ 4^(16*p) * 5^(18*p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (4^16 * 5^18)^p := by rw [mul_pow,←pow_mul,←pow_mul]
      _ < (25^16)^p := pow_lt_pow_left₀ hc (by decide) hp.ne'
      _ = _ := (pow_mul _ _ _).symm
  by_contra! e
  exact h.not_ge (Nat.pow_le_pow_left e _)

lemma normalize_count (n b z t : ℕ) (hb : 0 < b)
    (hc : n * b^t ≤ z^(16*t)) (h : 8 * z^16 ≤ 7 * 4^16 * b) :
    8^t * n ≤ 7^t * 4^(16*t) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb t)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left h _

lemma amplified (x y a b t : ℕ) (ha : a ≤ 5*t) (hb : b ≤ 13*t)
    (hx : 25^(16*t)*x ≤ 4^(16*t)*5^(a+b)*y) : 4^t*x ≤ 3^t*y := by
  have h : 4 * (4^16 * 5^18) ≤ 3 * 25^16 := by decide
  have h1 := Nat.pow_le_pow_left h t
  rw [mul_pow,mul_pow (4^16),mul_pow 3,←pow_mul,←pow_mul,←pow_mul] at h1
  have h2 : 25^(16*t)*x ≤ 4^(16*t)*5^(18*t)*y :=
    hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (by omega))))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 25^(16*t) by positivity)
  calc
    _ = 4^t * (25^(16*t)*x) := by ring
    _ ≤ 4^t * (4^(16*t)*5^(18*t)*y) := Nat.mul_le_mul_left _ h2
    _ = (4^t * (4^(16*t)*5^(18*t)))*y := by ring
    _ ≤ (3^t * 25^(16*t))*y := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

/-- An unconditional finite growth estimate for the map continuing through 1. -/
lemma finite_escape (t : ℕ) :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    let X := range (4^(16*t))
    8^t * (X.filter fun x => 3^t * V^[16*t] x < 4^t*x).card ≤
      2 * (7^t * 4^(16*t)) := by
  intro V X
  let C := fun r x : ℕ => ((range (16*t)).filter fun i => V^[i] x % 4 = r).card
  let A := X.filter fun x => 5*t < C 0 x
  let B := X.filter fun x => C 1 x < 3*t
  have s : (X.filter fun x => 3^t * V^[16*t] x < 4^t*x) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hu,hf⟩ := mem_filter.mp hx
    by_contra bad
    have ha : C 0 x ≤ 5*t :=
      le_of_not_gt fun e => bad (mem_union_left _ (mem_filter.mpr ⟨hu,e⟩))
    have hb : 3*t ≤ C 1 x :=
      le_of_not_gt fun e => bad (mem_union_right _ (mem_filter.mpr ⟨hu,e⟩))
    have h := boost x (16*t)
    let P := fun u : ℕ => V^[u] x % 4 = 1
    have hcard := card_filter_add_card_filter_not (s := range (16*t)) P
    rw [card_range] at hcard
    change 3*t ≤ ((range (16*t)).filter P).card at hb
    have he : (∑ i ∈ range (16*t), if P i then (0:ℕ) else 1) =
        ((range (16*t)).filter fun i => ¬P i).card := by
      simpa only [ite_not,Nat.cast_id] using
        (sum_boole (R := ℕ) (fun i => ¬P i) (range (16*t)))
    have hg : (∑ i ∈ range (16*t), if V^[i] x % 4 = 0 then (1:ℕ) else 0) = C 0 x :=
      (sum_boole (R := ℕ) _ _).trans (Nat.cast_id _)
    exact hf.not_ge (amplified _ _ _ _ _ (hg.le.trans ha) (he.le.trans (by omega)) h)
  obtain ⟨h0,h1⟩ := rare_prefixes t
  have a : 8^t * A.card ≤ 7^t * 4^(16*t) :=
    normalize_count _ (5^5*4^11) 17 t (by decide) h0 (by decide)
  have b : 8^t * B.card ≤ 7^t * 4^(16*t) :=
    normalize_count _ (2^3*3^13) 11 t (by decide) h1 (by decide)
  have hu := Nat.mul_le_mul_left (8^t) ((card_le_card s).trans (card_union_le A B))
  rw [mul_add] at hu
  omega

/-- On a periodic tail, a bound in arbitrarily long late windows holds on a period. -/
lemma block_upper (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (p i b : ℕ)
    (per : ∀ j, i ≤ j → f (j+p) = f j)
    (good : ∀ B : ℕ, ∃ j n : ℕ, B ≤ j ∧ B ≤ n ∧
      16 * (∑ u ∈ range n, f (j+u)) ≤ b*n) :
    16 * (∑ u ∈ range p, f (i+u)) ≤ b*p := by
  let S := fun j n : ℕ => ∑ u ∈ range n, f (j+u)
  have add (j n m : ℕ) : S j (n+m) = S j n + S (j+n) m := by
    simp only [S,sum_range_add,add_assoc]
  have le (j n : ℕ) : S j n ≤ n := by
    have h : S j n ≤ ∑ _ ∈ range n, 1 := sum_le_sum fun u _ => hf _
    simpa using h
  have shift (j : ℕ) (hj : i ≤ j) : S j p = S i p := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have e : S j p + f (j+p) = S (j+1) p + f j := by
        simpa only [S,add_zero,add_assoc,add_comm 1] using
          (sum_range_succ (fun u => f (j+u)) p).symm.trans
            (sum_range_succ' (fun u => f (j+u)) p)
      rw [per j hj,ih] at e
      omega
  obtain ⟨j,n,hj,hn,hu⟩ := good (i+16*p*p+1)
  change 16 * S j n ≤ b*n at hu
  have avg : n * S i p ≤ p * (S j n + p) := by
    calc
      n * S i p = ∑ u ∈ range n, S (j+u) p := by
        rw [sum_congr rfl (fun u _ => shift (j+u) (by omega))]
        simp
      _ = ∑ u ∈ range p, S (j+u) n := by
        unfold S
        rw [sum_comm]
        apply sum_congr rfl
        intro u hu
        apply sum_congr rfl
        intro v hv
        rw [show j+v+u = j+u+v by omega]
      _ ≤ ∑ _ ∈ range p, (S j n + p) := by
        refine sum_le_sum fun u h => ?_
        have hh := mem_range.mp h
        have h1 := add j u n
        have h2 := add j n u
        rw [add_comm u n] at h1
        have := le (j+n) u
        omega
      _ = _ := by simp
  change 16 * S i p ≤ b*p
  by_contra! h
  have ll := Nat.mul_le_mul_left n (show b*p+1 ≤ 16*S i p by omega)
  have hh := Nat.mul_le_mul_left p hu
  linarith only [ll,hh,avg,hn,Nat.zero_le i]

/-- A return above 1 excludes either fixed point 0 or 1 anywhere on the orbit. -/
lemma above_one (s i L : ℕ) (hL : 0 < L) (hm : 1 < T^[i] s)
    (ret : T^[L] (T^[i] s) = T^[i] s) : ∀ j : ℕ, 1 < T^[j] s := by
  intro j
  by_contra! h
  have fix : T (T^[j] s) = T^[j] s := by
    generalize T^[j] s = x at *
    unfold T
    split_ifs <;> omega
  have eq : T^[L*j+i] s = T^[i] s := by
    rw [iterate_add_apply,iterate_mul,iterate_fixed ret]
  have h1 : j ≤ L*j+i := by have := Nat.mul_le_mul_right j hL; omega
  have e : T^[L*j+i] s = T^[j] s := by
    conv_lhs => rw [← Nat.sub_add_cancel h1,iterate_add_apply,iterate_fixed fix]
  omega

lemma paired_steps :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    ∀ x : ℕ, 1 < x → 1 < T x → ∃ d : ℕ, V x = T^[d] x := by
  intro V x hx h
  by_cases h0 : x%4=0
  · refine ⟨2,?_⟩
    change V x = T (T x)
    unfold V T
    split_ifs <;> omega
  by_cases h1 : x%4=1
  · refine ⟨4,?_⟩
    change V x = T (T (T (T x)))
    have e1 : T x = 5*x+1 := by unfold T; split_ifs <;> omega
    have e2 : T (5*x+1) = (5*x+1)/2 := by unfold T; split_ifs <;> omega
    have e3 : T ((5*x+1)/2) = 5*((5*x+1)/2)+1 := by unfold T; split_ifs <;> omega
    rw [e1,e2,e3]
    unfold V T
    split_ifs <;> omega
  by_cases h2 : x%4=2
  · refine ⟨3,?_⟩
    change V x = T (T (T x))
    have e1 : T x = x/2 := by unfold T; split_ifs <;> omega
    rw [e1] at h ⊢
    have e2 : T (x/2) = 5*(x/2)+1 := by unfold T; split_ifs <;> omega
    rw [e2]
    unfold V T
    split_ifs <;> omega
  · refine ⟨3,?_⟩
    change V x = T (T (T x))
    have e1 : T x = 5*x+1 := by unfold T; split_ifs <;> omega
    have e2 : T (5*x+1) = (5*x+1)/2 := by unfold T; split_ifs <;> omega
    rw [e1,e2]
    unfold V T
    split_ifs <;> omega

/-- Pairing the steps of an eventually periodic orbit gives an eventually periodic orbit. -/
lemma paired_period (s i L : ℕ) (hL : 0 < L) (hm : 1 < T^[i] s)
    (ret : T^[L] (T^[i] s) = T^[i] s) :
    let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
    ∃ j p : ℕ, 0 < p ∧ 1 < V^[j] s ∧ ∀ u, j ≤ u → V^[u+p] s = V^[u] s := by
  intro V
  have safe := above_one s i L hL hm ret
  have span (n : ℕ) : ∃ r : Fin (i+L), T^[n] s = T^[r.val] s := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases c : n < i+L
      · exact ⟨⟨n,c⟩,rfl⟩
      obtain ⟨r,hr⟩ := ih (n-L) (by omega)
      refine ⟨r,?_⟩
      have e : T^[n] s = T^[n-L] s := by
        conv_lhs => rw [show n = (n-L-i)+(L+i) by omega,iterate_add_apply,
          iterate_add_apply T L i,ret,← iterate_add_apply,Nat.sub_add_cancel (by omega)]
      exact e.trans hr
  have reach (n : ℕ) : ∃ r : Fin (i+L), V^[n] s = T^[r.val] s := by
    induction n with
    | zero => exact span 0
    | succ n ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨d,hd⟩ := paired_steps (T^[r.val] s) (safe _) (by
        rw [←iterate_succ_apply' T r.val]; exact safe _)
      rw [iterate_succ_apply',hr]
      change ∃ r' : Fin (i+L), V (T^[r.val] s) = T^[r'.val] s
      change V (T^[r.val] s) = T^[d] (T^[r.val] s) at hd
      rw [hd,←iterate_add_apply]
      exact span _
  choose g hg using reach
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite g
  have h : V^[a] s = V^[b] s := by rw [hg a,hg b,e]
  obtain ⟨j,k,hjk,he⟩ : ∃ j k : ℕ, j < k ∧ V^[j] s = V^[k] s := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨a,b,l,h⟩
    · exact ⟨b,a,l,h.symm⟩
  refine ⟨j,k-j,by omega,by rw [hg j]; exact safe _,?_⟩
  intro u hu
  rw [show u+(k-j)=u-j+k by omega,iterate_add_apply,←he,←iterate_add_apply,
    Nat.sub_add_cancel hu]

/-- In arbitrarily long, arbitrarily late windows, at most 5/16 of the pairs are even-even. -/
def H1 : Prop :=
  let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
  ∀ s ∈ ([7,21,31] : List ℕ), (∀ i : ℕ, 1 < T^[i] s) →
    ∀ B : ℕ, ∃ j n : ℕ, B ≤ j ∧ B ≤ n ∧
      16 * (∑ u ∈ range n, if V^[j+u] s % 4 = 0 then 1 else 0) ≤ 5*n

/-- In arbitrarily long, arbitrarily late windows, at least 3/16 of the pairs are odd-odd. -/
def H2 : Prop :=
  let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
  ∀ s ∈ ([7,21,31] : List ℕ), (∀ i : ℕ, 1 < T^[i] s) →
    ∀ B : ℕ, ∃ j n : ℕ, B ≤ j ∧ B ≤ n ∧
      16 * (∑ u ∈ range n, if V^[j+u] s % 4 = 1 then 0 else 1) ≤ 13*n

/-- The windows in H1 and H2 need no synchronization. -/
lemma no_return (h1 : H1) (h2 : H2) (s : ℕ) (hs : s ∈ ([7,21,31] : List ℕ))
    (i L : ℕ) (hL : 0 < L) (hm : 1 < T^[i] s) : T^[L] (T^[i] s) ≠ T^[i] s := by
  intro ret
  have safe := above_one s i L hL hm ret
  let V := fun x : ℕ => if x%4=0 then x/4 else if x%4=1 then 25*(x/4)+8
    else if x%4=2 then 5*(x/4)+3 else 5*(x/4)+4
  let f := fun x : ℕ => if x%4=0 then 1 else 0
  let g := fun x : ℕ => if x%4=1 then 0 else 1
  obtain ⟨j,p,hp,hy,hper⟩ := paired_period s i L hL hm ret
  change 1 < V^[j] s at hy
  change ∀ u, j ≤ u → V^[u+p] s = V^[u] s at hper
  have a := block_upper (fun i => f (V^[i] s)) (by intro i; dsimp only [f]; split <;> omega)
    p j 5 (fun u h => congrArg f (hper u h)) (h1 s hs safe)
  have b := block_upper (fun i => g (V^[i] s)) (by intro i; dsimp only [g]; split <;> omega)
    p j 13 (fun u h => congrArg g (hper u h)) (h2 s hs safe)
  let y := V^[j] s
  have iden (u : ℕ) : V^[j+u] s = V^[u] y := by rw [add_comm,iterate_add_apply]
  simp only [iden] at a b
  have e : V^[p] y = y := (iden p).symm.trans (hper j le_rfl)
  have cmp := boost y p
  change 25^p*y ≤ 4^p * 5^((∑ u ∈ range p, f (V^[u] y)) +
    (∑ u ∈ range p, g (V^[u] y))) * V^[p] y at cmp
  rw [e] at cmp
  have lt := strict_growth _ _ p hp a b
  exact (not_lt.mpr cmp) (Nat.mul_lt_mul_of_pos_right lt (show 0 < y from lt_trans Nat.one_pos hy))

theorem main : H1 → H2 → OMA.R_oeis_a267970_R1_H1_R2.H2 := by
  intro h1 h2 s hs i a h m hm ha _ _
  by_cases short : i+(a+h) ≤ 39127
  · exact fun ret => short.not_gt (prefix_bound s hs i (a+h) (by omega) ret)
  exact no_return h1 h2 s hs i (a+h) (by omega) hm
end OMA.R_oeis_a267970_R1_H1_R2_H2_R1
