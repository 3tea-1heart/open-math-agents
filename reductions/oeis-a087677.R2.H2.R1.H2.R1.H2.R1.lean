import OMAReductions.R_oeis_a087677_R2_H2_R1_H2_R1

-- Reduction oeis-a087677.R2.H2.R1.H2.R1.H2.R1 of step oeis-a087677.R2.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a087677_R2_H2_R1_H2_R1_H2_R1

/- Write n = 3q+5. At each unit of time record the residue of the
current integer y modulo three. Count observations only up to the
first 2, ignoring the subsequent trajectory. For each digit separately
we ask for a mean at most 4/3 over 1 ≤ q ≤ N, with N = 3^m and
horizon N. In the first m columns each digit occurs exactly N - 2^m
times, as shown by early. The remaining columns are incomplete periods. -/

/-- Mean number of straight steps before the first forbidden digit. -/
def H1 : Prop :=
  let digit := fun (q t : ℕ) =>
    ((fun y : ℤ => if y % 3 = 0 then (3*(q:ℤ)+5)*y/3
                   else -((3*(q:ℤ)+5)*y+1)/3)^[t] (q:ℤ)) % 3
  ∀ m : ℕ,
    3 * (∑ t ∈ Finset.range (3^m),
      ((Finset.Icc (1:ℕ) (3^m)).filter fun q =>
        (∀ i ∈ Finset.range t, digit q i ≠ 2) ∧ digit q t = 0).card) ≤ 4 * 3^m

/-- Mean number of sign changes before the first forbidden digit. -/
def H2 : Prop :=
  let digit := fun (q t : ℕ) =>
    ((fun y : ℤ => if y % 3 = 0 then (3*(q:ℤ)+5)*y/3
                   else -((3*(q:ℤ)+5)*y+1)/3)^[t] (q:ℤ)) % 3
  ∀ m : ℕ,
    3 * (∑ t ∈ Finset.range (3^m),
      ((Finset.Icc (1:ℕ) (3^m)).filter fun q =>
        (∀ i ∈ Finset.range t, digit q i ≠ 2) ∧ digit q t = 1).card) ≤ 4 * 3^m

lemma enough (m : ℕ) (hm : 6 ≤ m) : 3*(2*2^m+m) < 3^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ,pow_succ]
    have : 0 < 2^m := by positivity
    omega

/- Counting argument using complete blocks and a possible surviving row. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma moments (keep : ℕ → ℕ → Bool) (digit : ℕ → ℕ → ℤ)
    (keep_iff : ∀ t q, keep t q = true ↔ ∀ i ∈ Finset.range t, digit i q ≠ 2)
    (keep_succ : ∀ k q, keep (k+1) q = (keep k q && decide (digit k q ≠ 2)))
    (cyclic : ∀ k q, keep k q = keep k (q % 3^k))
    (shift : ∀ k q a, keep k (q+3^k*a) = keep k q)
    (all_digits : ∀ k q, let r := q+3^k; let s := r+3^k
      digit k q ≠ digit k r ∧ digit k r ≠ digit k s ∧ digit k q ≠ digit k s)
    (pool_size : ∀ k : ℕ, ((Finset.range (3^k)).filter (fun q => keep k q = true)).card = 2^k)
    (form : ∀ t q : ℕ, digit t q =
      ((fun y : ℤ => if y % 3 = 0 then (3*(q:ℤ)+5)*y/3
                     else -((3*(q:ℤ)+5)*y+1)/3)^[t] (q:ℤ)) % 3)
    (h1 : H1) (h2 : H2) (q : ℕ) (hq : 3^11 ≤ q) :
    ∃ L ≤ 3*q, keep L q = false := by
  have digit_range (t q : ℕ) : 0 ≤ digit t q ∧ digit t q < 3 := by rw [form]; omega
  let pop (N t : ℕ) : ℕ :=
    ((Finset.Icc (1:ℕ) N).filter fun (q : ℕ) => keep t q = true).card

  let visits (N t : ℕ) (d : ℤ) : ℕ :=
    ((Finset.Icc (1:ℕ) N).filter fun (q : ℕ) => keep t q = true ∧ digit t q = d).card

  have visit_split (N t : ℕ) :
      visits N t 0 + visits N t 1 = pop N (t+1) := by
    have eq : ((Finset.Icc (1:ℕ) N).filter fun (q : ℕ) => keep (t+1) q = true) =
        ((Finset.Icc (1:ℕ) N).filter fun (q : ℕ) => keep t q = true ∧ digit t q = 0) ∪
        ((Finset.Icc (1:ℕ) N).filter fun (q : ℕ) => keep t q = true ∧ digit t q = 1) := by
      ext q
      have hd : 0 ≤ digit t q ∧ digit t q < 3 := digit_range _ _
      simp only [Finset.mem_filter,Finset.mem_union,keep_succ,Bool.and_eq_true,decide_eq_true_eq]
      have hd' : digit t q = 0 ∨ digit t q = 1 ∨ digit t q = 2 := by omega
      rcases hd' with h|h|h <;> norm_num [h]
    unfold pop visits
    rw [eq, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (by
      intro q ha hb
      have h := (Finset.mem_filter.mp ha).2.2
      have h' := (Finset.mem_filter.mp hb).2.2
      omega)

  have pop_sum (N t : ℕ) :
      pop N t = ∑ q ∈ Finset.range N, if keep t (q+1) = true then 1 else 0 := by
    have he : Finset.Icc (1:ℕ) N = (Finset.range N).image (fun q => q+1) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨q-1,by omega,by omega⟩
      · rintro ⟨r,hr,rfl⟩
        omega
    have hs : pop N t = ∑ q ∈ Finset.Icc (1:ℕ) N, if keep t q = true then (1:ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp [pop]
    rw [hs,he,Finset.sum_image]
    intro x hx y hy hxy
    exact Nat.add_right_cancel hxy

  have first_block (t : ℕ) : pop (3^t) t = 2^t := by
    have e := Finset.sum_range_succ (fun q => if keep t q = true then (1:ℕ) else 0) (3^t)
    rw [Finset.sum_range_succ'] at e
    have h : keep t (3^t) = keep t 0 := by rw [cyclic t (3^t), Nat.mod_self]
    have hh : (∑ q ∈ Finset.range (3^t), if keep t q = true then (1:ℕ) else 0) = 2^t := by
      rw [← Finset.sum_filter]
      simp [pool_size]
    rw [h,hh,← pop_sum] at e
    omega

  let hit (t : ℕ) (d : ℤ) (q : ℕ) : ℕ :=
    if keep t q = true ∧ digit t q = d then 1 else 0

  /- Each full triple extending a viable prefix contributes one
  observation of any prescribed digit. -/
  have triple (t q : ℕ) (d : ℤ) (hd : 0 ≤ d ∧ d < 3) :
      hit t d q + hit t d (q+3^t) + hit t d (q+3^t+3^t) =
        if keep t q = true then 1 else 0 := by
    have ha (x : ℕ) : keep t (x+3^t) = keep t x := by
      simpa only [mul_one] using shift t x 1
    have hr (x : ℕ) : 0 ≤ digit t x ∧ digit t x < 3 := digit_range _ _
    have h0 := hr q
    have h1 := hr (q+3^t)
    have h2 := hr (q+3^t+3^t)
    have h : digit t q ≠ digit t (q+3^t) ∧ digit t (q+3^t) ≠ digit t (q+3^t+3^t) ∧
        digit t q ≠ digit t (q+3^t+3^t) := all_digits t q
    unfold hit
    rw [ha (q+3^t),ha q]
    by_cases he : keep t q = true
    · simp only [he,true_and,if_true]
      split_ifs <;> omega
    · simp [he]

  have visits_sum (N t : ℕ) (d : ℤ) :
      visits N t d = ∑ q ∈ Finset.range N, hit t d (q+1) := by
    have he : Finset.Icc (1:ℕ) N = (Finset.range N).image (fun q => q+1) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨q-1,by omega,by omega⟩
      · rintro ⟨r,hr,rfl⟩
        omega
    have hs : visits N t d = ∑ q ∈ Finset.Icc (1:ℕ) N, hit t d q := by
      unfold hit
      rw [← Finset.sum_filter]
      simp [visits]
    rw [hs,he,Finset.sum_image]
    intro x hx y hy hxy
    exact Nat.add_right_cancel hxy

  have balanced (t k : ℕ) (d : ℤ) (hd : 0 ≤ d ∧ d < 3) :
      visits (3^(t+1)*k) t d = 2^t*k := by
    induction k with
    | zero => simp [visits_sum]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_succ,visits_sum,Finset.sum_range_add,← visits_sum,ih]
      apply congrArg (fun a : ℕ => 2^t*k + a)
      let b := 3^(t+1)*k
      let f := fun j : ℕ => hit t d (b+j+1)
      change (∑ j ∈ Finset.range (3^(t+1)), f j) = 2^t
      rw [show 3^(t+1) = 3^t + 3^t + 3^t by rw [pow_succ]; omega,
        Finset.sum_range_add, Finset.sum_range_add f _ _, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← first_block t, pop_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [show b+(3^t+j)+1 = b+j+1+3^t by omega,
        show b+(3^t+3^t+j)+1 = b+j+1+3^t+3^t by omega,triple t _ d hd]
      rw [show b+j+1 = j+1+3^t*(3*k) by unfold b; ring, shift t (j+1) (3*k)]

  have column (m t : ℕ) (ht : t+1 ≤ m) (d : ℤ) (hd : 0 ≤ d ∧ d < 3) :
      visits (3^m) t d = 2^t*3^(m-(t+1)) := by
    convert balanced t (3^(m-(t+1))) d hd using 2
    rw [← pow_add, Nat.add_sub_of_le ht]

  /- Exact first moment on complete columns, including digit two. -/
  have early (m : ℕ) (d : ℤ) (hd : 0 ≤ d ∧ d < 3) :
      (∑ t ∈ Finset.range m, visits (3^m) t d) + 2^m = 3^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have scale : (∑ t ∈ Finset.range m, visits (3^(m+1)) t d) =
          3 * (∑ t ∈ Finset.range m, visits (3^m) t d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hl : t+1 ≤ m := Finset.mem_range.mp ht
        rw [column _ _ (by omega : t+1 ≤ m+1) d hd,column _ _ hl d hd,
          show m+1-(t+1)=m-(t+1)+1 by omega, pow_succ 3 (m-(t+1))]
        ring
      rw [Finset.sum_range_succ,scale,column _ _ le_rfl d hd,Nat.sub_self,pow_zero,mul_one,
        pow_succ,pow_succ]
      omega

  have first_visits (m : ℕ) :
      (∑ t ∈ Finset.range m, pop (3^m) (t+1)) + 2*2^m = 2*3^m := by
    simp only [← visit_split,Finset.sum_add_distrib]
    have h0 := early m 0 (by decide)
    have h1 := early m 1 (by decide)
    omega

  have bound_visit (d : ℤ)
      (h :
        let digit := fun (q t : ℕ) =>
          ((fun y : ℤ => if y % 3 = 0 then (3*(q:ℤ)+5)*y/3
                         else -((3*(q:ℤ)+5)*y+1)/3)^[t] (q:ℤ)) % 3
        ∀ m : ℕ,
          3 * (∑ t ∈ Finset.range (3^m),
            ((Finset.Icc (1:ℕ) (3^m)).filter fun q =>
              (∀ i ∈ Finset.range t, digit q i ≠ 2) ∧ digit q t = d).card) ≤ 4 * 3^m) (m : ℕ) :
      3 * (∑ t ∈ Finset.range (3^m), visits (3^m) t d) ≤ 4 * 3^m := by
    refine le_trans (le_of_eq ?_) (h m)
    apply congrArg (fun a : ℕ => 3 * a)
    apply Finset.sum_congr rfl
    intro t _
    apply congrArg Finset.card
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter,keep_iff,form]

  have visit_upper (h1 : H1) (h2 : H2) (m : ℕ) :
      3 * (∑ t ∈ Finset.range (3^m), pop (3^m) (t+1)) ≤ 8 * 3^m := by
    simp only [← visit_split,Finset.sum_add_distrib]
    have a := bound_visit 0 h1 m
    have b := bound_visit 1 h2 m
    omega

  have survivor_bound (N q : ℕ) (hq : q ∈ Finset.Icc (1:ℕ) N) (hs : keep N q = true) :
      ∀ t ≤ N, 1 ≤ pop N t := by
    have hh (t : ℕ) (ht : t ≤ N) : keep t q = true := by
      clear hq
      induction N,ht using Nat.le_induction with
      | base => exact hs
      | succ j _ ih =>
        rw [keep_succ,Bool.and_eq_true] at hs
        exact ih hs.1
    intro t ht
    exact Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hh t ht⟩⟩

  /- One surviving parameter contributes at least one observation
  to every column after the first m. -/
  have visit_lower (m q : ℕ) (hq : q ∈ Finset.Icc (1:ℕ) (3^m)) (hs : keep (3^m) q = true) :
      3*3^m ≤ (∑ t ∈ Finset.range (3^m), pop (3^m) (t+1)) + 2*2^m + m := by
    have hlt : m < (3:ℕ)^m := Nat.lt_pow_self (by decide)
    have h : 3^m - m ≤ ∑ j ∈ Finset.range (3^m-m), pop (3^m) (m+j+1) := by
      calc
        _ = ∑ _j ∈ Finset.range (3^m-m), (1:ℕ) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          apply survivor_bound (3^m) q hq hs
          have := Finset.mem_range.mp hj
          omega
    have eq := Finset.sum_range_add (fun t => pop (3^m) (t+1)) m (3^m-m)
    rw [Nat.add_sub_of_le hlt.le] at eq
    have hp := first_visits m
    omega

  have all_stop (h1 : H1) (h2 : H2) (m q : ℕ) (hm : 6 ≤ m) (hq : q ∈ Finset.Icc (1:ℕ) (3^m)) :
      keep (3^m) q = false := by
    cases hs : keep (3^m) q with
    | false => rfl
    | true =>
      have hu := visit_upper h1 h2 m
      have hl := visit_lower m q hq hs
      have h := enough m hm
      omega

  have halt_large (h1 : H1) (h2 : H2) (q : ℕ) (hlo : 3^11 ≤ q) :
      ∃ L ≤ 3*q, keep L q = false := by
    have hq : q ≠ 0 := by omega
    let m := Nat.log 3 q + 1
    have hl : q < 3^m := Nat.lt_pow_succ_log_self (by decide) q
    have hu : 3^m ≤ 3*q := by
      unfold m
      rw [pow_succ']
      exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self _ hq)
    have hm : 6 ≤ m := by
      by_contra! hh
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show m ≤ 11 by omega)
      omega
    exact ⟨3^m, hu, all_stop h1 h2 m q hm (Finset.mem_Icc.mpr ⟨by omega,hl.le⟩)⟩
  exact halt_large h1 h2 q hq

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_oeis_a087677_R2_H2_R1_H2_R1.H2 := by
  /- The value of next in residue class 2 has no effect on the counts.
  The guard in safe tests the residue before performing the update. -/
  let next (n y : ℤ) : ℤ :=
    if y % 3 = 0 then n * y / 3 else -(n*y+1) / 3

  have next_eq (n y : ℤ) : next n y = if y % 3 = 0 then n * y / 3 else -(n*y+1) / 3 := rfl
  let safe (n : ℤ) : ℕ → ℤ → Bool :=
    Nat.rec (motive := fun _ => ℤ → Bool) (fun _ => true)
      (fun _ prev y => decide (y % 3 ≠ 2) && prev (next n y))
  have safe_zero (n x : ℤ) : safe n 0 x = true := rfl
  have safe_step (n : ℤ) (k : ℕ) (y : ℤ) : safe n (k+1) y =
      (decide (y % 3 ≠ 2) && safe n k (next n y)) := rfl

  have shorten (n : ℤ) (L : ℕ) (y : ℤ) (h : safe n (L+1) y = true) :
      safe n L y = true := by
    induction L generalizing y with
    | zero => rfl
    | succ L ih =>
      rw [safe_step n (L+1) y,Bool.and_eq_true] at h
      rw [safe_step n L y,Bool.and_eq_true]
      exact ⟨h.1,ih _ h.2⟩

  have zeros (n : ℤ) (L : ℕ) (y : ℤ) (h : (3 : ℤ)^L ∣ y) : safe n L y = true := by
    induction L generalizing y with
    | zero => rfl
    | succ L ih =>
      obtain ⟨w, rfl⟩ := h
      rw [pow_succ',mul_assoc]
      have h0 : 3 * ((3:ℤ)^L*w) % 3 = 0 := by omega
      rw [safe_step, Bool.and_eq_true, decide_eq_true_eq, next_eq,h0,if_pos rfl]
      refine ⟨by decide,ih _ ?_⟩
      refine ⟨n*w,?_⟩
      rw [show n * (3 * (3^L*w)) = 3 * (3^L*(n*w)) by ring]
      omega

  have unit_of_mod (n : ℤ) (hn : n % 3 = 2) : IsCoprime 3 n := by
    exact ⟨n/3+1,-1,by omega⟩

  have last (n x z : ℤ) (hn : n % 3 = 2) (hz : 3 ∣ z)
      (h : 3*(z+1) = -(n*x)) (hx : 3 ∣ x) :
      x/3 % 3 = 1 ∧ next n (x/3) = z/3 := by
    obtain ⟨y,rfl⟩ := hx
    have hy : 3*y/3 = y := by omega
    have he : z+1 = -(n*y) := by linarith
    have hn' : n = 3*(n/3)+2 := by omega
    have l : n*y = 3*((n/3)*y)+2*y := by
      linear_combination y*hn'
    have h1 : y%3 = 1 := by omega
    rw [hy,next_eq,h1,if_neg (by decide : ¬(1:ℤ)=0)]
    exact ⟨rfl,congrArg (fun t : ℤ => t / 3) (by linarith only [he])⟩

  /- If the next endpoint is divisible by three, a jump of positive
  length must follow zero or more straight steps and then change sign.
  We retain just one unit of additional safe time in the conclusion. -/
  have jump (n z : ℤ) (hn : n % 3 = 2) (hz : 3 ∣ z) (L : ℕ)
      (ht : safe n L (z/3) = true) (m : ℕ) (x : ℤ)
      (h : 3^(m+1) * (z+1) = -(n^(m+1)*x)) :
      3 ∣ x ∧ safe n (L+1) (x/3) = true := by
    have unit := unit_of_mod n hn
    induction m generalizing x with
    | zero =>
      rw [pow_one,pow_one] at h
      have hx := unit.dvd_of_dvd_mul_left (show 3 ∣ n*x from ⟨-(z+1),by linarith⟩)
      obtain ⟨h1,h2⟩ := last n x z hn hz h hx
      refine ⟨hx,?_⟩
      rw [safe_step,h1,h2,Bool.and_eq_true]
      exact ⟨rfl,ht⟩
    | succ m ih =>
      have hx : 3 ∣ x := by
        apply (show IsCoprime 3 (n^(m+1+1)) from unit.pow_right).dvd_of_dvd_mul_left
        rw [← dvd_neg,← h]
        exact dvd_mul_of_dvd_left (dvd_pow_self (3:ℤ) (by omega : m+1+1 ≠ 0)) _
      obtain ⟨y,rfl⟩ := hx
      rw [pow_succ (3 : ℤ) (m+1),pow_succ n (m+1)] at h
      have eq : 3^(m+1) * (z+1) = -(n^(m+1)*(n*y)) := by linarith only [h]
      obtain ⟨hny,hgood⟩ := ih (n*y) eq
      have hy := unit.dvd_of_dvd_mul_left hny
      have h0 : y % 3 = 0 := by omega
      refine ⟨dvd_mul_right _ _,?_⟩
      rw [show 3*y/3 = y by omega, safe_step, next_eq, h0, if_pos rfl,Bool.and_eq_true]
      exact ⟨rfl,shorten _ _ _ hgood⟩

  /- Follow the finite chain backwards, with no maximality requirement
  on the chosen lengths. The terminal valuation supplies the final zeros. -/
  have forced (n : ℤ) (hn : n % 3 = 2) (L r : ℕ)
      (X : ℕ → ℤ) (k : ℕ → ℕ)
      (h : ∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -(n ^ k i * X i))
      (he : (3:ℤ)^(L+1) ∣ X r) :
      3 ∣ X 0 ∧ safe n L (X 0 / 3) = true := by
    induction r generalizing X k with
    | zero =>
      obtain ⟨w,hw⟩ := he
      rw [pow_succ',mul_assoc] at hw
      rw [hw]
      exact ⟨dvd_mul_right _ _,zeros n L _ ⟨w,by omega⟩⟩
    | succ r ih =>
      obtain ⟨h1,ht⟩ := ih (fun i => X (i+1)) (fun i => k (i+1))
        (fun i hi => h (i+1) (by omega)) he
      obtain ⟨hp,eq⟩ := h 0 (by omega)
      rw [show k 0 = k 0 -1+1 by omega] at eq
      obtain ⟨hx,hy⟩ := jump n (X 1) hn h1 L ht (k 0-1) (X 0) eq
      exact ⟨hx,shorten _ _ _ hy⟩

  let endAt (n : ℤ) : ℕ → ℤ → ℤ :=
    Nat.rec (motive := fun _ => ℤ → ℤ) (fun y => y) (fun _ prev y => prev (next n y))
  have end_zero (n y : ℤ) : endAt n 0 y = y := rfl
  have end_step (n : ℤ) (k : ℕ) (y : ℤ) : endAt n (k+1) y = endAt n k (next n y) := rfl

  have final_digit (n : ℤ) (k : ℕ) (x : ℤ) :
      safe n (k+1) x = (safe n k x && decide (endAt n k x % 3 ≠ 2)) := by
    induction k generalizing x with
    | zero =>
      by_cases h : x % 3 = 2 <;> simp [safe_zero,safe_step,end_zero,h]
    | succ k ih =>
      rw [safe_step n (k+1) x,ih,safe_step n k x,end_step,Bool.and_assoc]

  /- One step consumes a power of three in the state difference.
  The change in multiplier has an extra factor of three. -/
  have next_diff (n m x y u v : ℤ) (k : ℕ) (hn : n % 3 = 2)
      (hc : n-m = 3^(k+2)*v) (hx : x-y = 3^(k+1)*u) :
      ∃ w : ℤ, next n x - next m y = 3^k*w ∧ (3 ∣ w ↔ 3 ∣ u) := by
    let s := n*u+3*(v*y)
    have eq : n*x-m*y = 3*(3^k*s) := by
      dsimp [s]
      linear_combination n*hx + y*hc
    have hs : 3 ∣ s ↔ 3 ∣ u := by
      have hd : 3 ∣ s ↔ 3 ∣ n*u := by unfold s; omega
      exact hd.trans ⟨(unit_of_mod n hn).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
    have hxy : x % 3 = y % 3 := by rw [pow_succ',mul_assoc] at hx; omega
    unfold next
    rw [hxy]
    split
    · exact ⟨s,by omega,hs⟩
    · refine ⟨-s,?_,by simpa using hs⟩
      rw [mul_neg]
      omega

  have lift_prefix (n m : ℤ) (hn : n % 3 = 2) (k : ℕ) (x y u v : ℤ)
      (hc : n-m = 3^(k+1)*v) (hx : x-y = 3^k*u) :
      safe n k x = safe m k y ∧
        (endAt n k x % 3 = endAt m k y % 3 ↔ 3 ∣ u) := by
    induction k generalizing x y u v with
    | zero =>
      rw [pow_zero,one_mul] at hx
      exact ⟨rfl,by simp only [end_zero]; omega⟩
    | succ k ih =>
      obtain ⟨w,hw,hu⟩ := next_diff n m x y u v k hn hc hx
      have hc' : n-m = 3^(k+1)*(3*v) := by rw [hc,pow_succ _ (k+1),mul_assoc]
      obtain ⟨he,hd⟩ := ih _ _ w (3*v) hc' hw
      have hxy : x % 3 = y % 3 := by rw [pow_succ',mul_assoc] at hx; omega
      rw [safe_step,safe_step,hxy,he,end_step,end_step]
      exact ⟨rfl,hd.trans hu⟩

  let keep : ℕ → ℕ → Bool := fun k q => safe (3*(q:ℤ)+5) k (q:ℤ)
  let digit (k q : ℕ) : ℤ := endAt (3*(q:ℤ)+5) k q % 3

  have shift (k q a : ℕ) :
      keep k (q+3^k*a) = keep k q ∧
      (digit k (q+3^k*a) = digit k q ↔ (3:ℤ) ∣ (a:ℤ)) := by
    dsimp only [keep,digit]
    push_cast
    exact lift_prefix _ _ (by omega) k _ _ a a (by ring) (by ring)

  have keep_succ (k q : ℕ) :
      keep (k+1) q = (keep k q && decide (digit k q ≠ 2)) :=
    final_digit _ _ _

  have cyclic (k q : ℕ) : keep k q = keep k (q % 3^k) := by
    have h := (shift k (q % 3^k) (q / 3^k)).1
    rwa [Nat.mod_add_div] at h

  have all_digits (k q : ℕ) :
      let r := q+3^k
      let s := r+3^k
      digit k q ≠ digit k r ∧ digit k r ≠ digit k s ∧ digit k q ≠ digit k s := by
    intro r s
    have adv (x : ℕ) : digit k (x+3^k) ≠ digit k x := by
      simpa only [mul_one] using mt (shift k x 1).2.mp (by decide)
    have jump2 : digit k s ≠ digit k q := by
      rw [show s = q + 3^k * 2 by dsimp [s,r]; ring]
      exact mt (shift k q 2).2.mp (by decide)
    exact ⟨(adv q).symm,(adv r).symm,jump2.symm⟩

  /- Enumerating only the two surviving lifts per viable residue
  makes the finite verification small enough for kernel reduction. -/
  let children (k q : ℕ) : List ℕ :=
    [q,q+3^k,q+3^k+3^k].filter (keep (k+1))

  let pool : ℕ → List ℕ :=
    Nat.rec (motive := fun _ => List ℕ) [0] (fun k prev => prev.flatMap (children k))
  have pool_zero : pool 0 = [0] := rfl
  have pool_step (k : ℕ) : pool (k+1) = (pool k).flatMap (children k) := rfl

  have children_length (k q : ℕ) (hq : keep k q = true) : (children k q).length = 2 := by
    let r := q + 3^k
    let s := r + 3^k
    have hr : keep k r = true := by simpa only [mul_one,hq] using (shift k q 1).1
    have hs : keep k s = true := by simpa only [mul_one,hr] using (shift k r 1).1
    have h : digit k q ≠ digit k r ∧ digit k r ≠ digit k s ∧ digit k q ≠ digit k s :=
      all_digits k q
    have range (x : ℕ) : 0 ≤ digit k x ∧ digit k x < 3 := by dsimp [digit]; omega
    have hq' := range q
    have hr' := range r
    have hs' := range s
    change ([q,r,s].filter (keep (k+1))).length = 2
    simp only [List.filter_cons,List.filter_nil,keep_succ,hq,hr,hs,Bool.true_and,decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

  have mem_pool (k q : ℕ) : q ∈ pool k ↔ q < 3^k ∧ keep k q = true := by
    induction k generalizing q with
    | zero =>
      simp [pool_zero,keep,safe_zero]
    | succ k ih =>
      rw [pool_step,List.mem_flatMap,pow_succ]
      constructor
      · rintro ⟨p,hp,hm⟩
        obtain ⟨hp',_⟩ := (ih p).mp hp
        obtain ⟨h,hq⟩ := List.mem_filter.mp hm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        exact ⟨by omega,hq⟩
      · rintro ⟨hlt,hq⟩
        have hc : keep k q = true := by
          rw [keep_succ,Bool.and_eq_true] at hq
          exact hq.1
        let p := q%3^k
        have hp : p < 3^k := Nat.mod_lt _ (by positivity)
        have hp' : keep k p = true := (cyclic k q).symm.trans hc
        refine ⟨p,(ih p).mpr ⟨hp,hp'⟩,List.mem_filter.mpr ⟨?_,hq⟩⟩
        have hd : q / 3^k < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        have hd' : p + 3^k*(q/3^k) = q := Nat.mod_add_div _ _
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        interval_cases q / 3^k <;> omega

  have count_pool (k : ℕ) : (pool k).length = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have aux (xs : List ℕ) (h : ∀ q ∈ xs, keep k q = true) :
          (xs.flatMap (children k)).length = xs.length * 2 := by
        induction xs with
        | nil => rfl
        | cons q xs ih =>
          have hq := h q List.mem_cons_self
          have hs := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
          rw [List.flatMap_cons,List.length_append,children_length _ _ hq,hs,List.length_cons]
          omega
      rw [pool_step,aux _ (fun q hq => ((mem_pool _ _).mp hq).2),ih,pow_succ]
  have pool_unique (k : ℕ) : (pool k).Nodup := by
    induction k with
    | zero => simp [pool_zero]
    | succ k ih =>
      have hpow : 0 < 3^k := by positivity
      rw [pool_step,List.nodup_flatMap]
      constructor
      · intro q _
        apply List.Nodup.filter
        simp [List.nodup_cons]
        omega
      · apply List.Pairwise.imp_of_mem _ ih
        intro q r hq hr hne
        apply List.disjoint_left.mpr
        intro a ha hb
        have hq' := ((mem_pool _ _).mp hq).1
        have hr' := ((mem_pool _ _).mp hr).1
        have ha' := (List.mem_filter.mp ha).1
        have hb' := (List.mem_filter.mp hb).1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha' hb'
        omega

  have pool_size (k : ℕ) :
      (@Finset.filter ℕ (fun q => keep k q = true) (fun q => Bool.decEq (keep k q) true) (Finset.range (3^k))).card = 2^k := by
    have h : @Finset.filter ℕ (fun q => keep k q = true) (fun q => Bool.decEq (keep k q) true) (Finset.range (3^k)) = (pool k).toFinset := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset,mem_pool]
    rw [h,List.toFinset_card_of_nodup (pool_unique _),count_pool]

  have stop (q L : ℕ) (hs : keep L q = false) :
      let n := 3*q+5
      ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
        (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
        ¬ (3 : ℤ)^(L+1) ∣ X r := by
    intro n r X k hx hj he
    have hn : (n:ℤ) = 3 * (q:ℤ) + 5 := by dsimp [n]
    have hp := (forced n (by omega) L r X k hj he).2
    rw [show X 0 / 3 = q by omega,hn] at hp
    exact Bool.false_ne_true (hs.symm.trans hp)

  have finite_test (k L : ℕ)
      (h : (pool k).all (fun q => decide (q = 0) || !keep L q) = true) :
      ∀ q : ℕ, 0 < q → q < 3^k → ∃ j ≤ max k L, keep j q = false := by
    intro q hq hk
    cases hs : keep k q with
    | false => exact ⟨k,le_max_left _ _,hs⟩
    | true =>
      have ht := List.all_eq_true.mp h q ((mem_pool k q).mpr ⟨hk,hs⟩)
      refine ⟨L,le_max_right _ _,?_⟩
      cases he : keep L q with
      | false => rfl
      | true => simp [he,hq.ne'] at ht

  have exhaustive :
      ∀ q : ℕ, 0 < q → q < 3^11 → ∃ j ≤ 60, keep j q = false := by
    exact finite_test 11 60 (by decide +kernel)

  /- Unconditional estimate. Outside exactly 2^t designated classes
  modulo 3^t the exponent t+1 works for every endpoint. -/
  have sparse (t : ℕ) :
      ∃ E : Finset ℕ, E ⊆ Finset.range (3^t) ∧ E.card = 2^t ∧
        ∀ q : ℕ, q % (3^t) ∉ E →
        let n := 3*q+5
        ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
          (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
          ¬ (3 : ℤ)^(t+1) ∣ X r := by
    refine ⟨(pool t).toFinset,?_,?_,?_⟩
    · intro q hq
      exact Finset.mem_range.mpr ((mem_pool _ _).mp (List.mem_toFinset.mp hq)).1
    · rw [List.toFinset_card_of_nodup (pool_unique t),count_pool]
    intro q hq
    apply stop q t
    cases hs : keep t q with
    | false => rfl
    | true =>
      exact (hq (List.mem_toFinset.mpr ((mem_pool _ _).mpr ⟨Nat.mod_lt _ (by positivity),
        (cyclic t q).symm.trans hs⟩))).elim

  have iter_eq (n : ℤ) (t : ℕ) (y : ℤ) :
      endAt n t y = (next n)^[t] y := by
    induction t generalizing y with
    | zero => rfl
    | succ t ih => rw [end_step, Function.iterate_succ_apply, ih]

  have keep_iff (t q : ℕ) :
      keep t q = true ↔ ∀ i ∈ Finset.range t, digit i q ≠ 2 := by
    induction t with
    | zero => simp [keep,safe_zero]
    | succ t ih =>
      rw [keep_succ,Bool.and_eq_true,decide_eq_true_eq,ih,Finset.range_add_one,Finset.forall_mem_insert]
      exact and_comm

  have form (t q : ℕ) : digit t q =
      ((fun y : ℤ => if y % 3 = 0 then (3*(q:ℤ)+5)*y/3
                     else -((3*(q:ℤ)+5)*y+1)/3)^[t] (q:ℤ)) % 3 := by
    unfold digit
    rw [iter_eq]
  have halt_large := moments keep digit keep_iff keep_succ cyclic
    (fun k q a => (shift k q a).1) all_digits pool_size form
  /- For small q use the direct finite test. For larger q take the
  first power of three above q, at most 3q. Thus n - 4 is enough. -/
  have bounded (h1 : H1) (h2 : H2) (q : ℕ) (hq : 101 ≤ q) :
      let n := 3*q+5
      ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
        (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
        ¬ (3 : ℤ)^(3*q+1) ∣ X r := by
    obtain ⟨L,hL,hstop⟩ : ∃ L ≤ 3*q, keep L q = false := by
      by_cases h : q < 3^11
      · obtain ⟨j,hj,ht⟩ := exhaustive q (by omega) h
        exact ⟨j,by omega,ht⟩
      · exact halt_large h1 h2 q (by omega)
    intro n r X k hx hj he
    apply stop q L hstop r X k hx hj
    exact dvd_trans (pow_dvd_pow 3 (by omega : L+1 ≤ 3*q+1)) he

  intro h1 h2 n hn hr
  let q := (n-5)/3
  have he : n = 3*q+5 := by dsimp [q]; omega
  have hq : 101 ≤ q := by omega
  refine ⟨3*q+1,?_⟩
  rw [he]
  exact bounded h1 h2 q hq

end OMA.R_oeis_a087677_R2_H2_R1_H2_R1_H2_R1
