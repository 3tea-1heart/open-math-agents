import OMAReductions.R_oeis_a391205_R3_H2_R2

-- Reduction oeis-a391205.R3.H2.R2.H3.R1 of step oeis-a391205.R3.H2.R2.H3
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a391205_R3_H2_R2_H3_R1

-- Source: https://oeis.org/A391205
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/reductions/oeis-a391205.R3.H2.R2.lean
-- Credit: @alienouur for the exceptional-base theorem and @ellisjr for the digit lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/reductions/oeis-a391205.R3.lean

/-!
For every positive integer other than a power of ten, a seven occurs by
exponent 33. Up to 10^40, allowing arbitrary trailing zeros, 24 suffices.
The statements universal33, finite24 and shape have no open hypotheses.

Write B = 10^j and m = 1+B*t. In powers of m, inspect the decimal
blocks at B, B^2 and B^3. Even if only the first 24 powers miss seven,
eight simultaneous carry vectors suffice for the first 34 multipliers.
The first four columns of the second block force 34*(t%B) < B.
For 33 misses they also force t = 2 and t/B = 104 modulo 10000.

From that point the tables in machine track the second-block carries.
Store component k of each row as a base-1000 digit. A linear digit
different from zero must start a pair 2,0 (least significant first).
Its square contributes a term delayed by a power of ten, kept separately
from the finite state. There can be at most one such additional pair.
The first three columns of the cubic block then exclude all final states.
The cubic step is essential for this approach, as quadraticBarrier shows.

For 24 misses, byStream checks all possible extensions of the initial
suffix when 7 ≤ j ≤ 10. For all j, the second block has just 64 possible
four-digit endings. Independently, coverTop checks 6716 intervals of
leading digits. Powers varying within a common decimal prefix force a
seven, or the interval excludes every permitted second-block ending.
This forces at least 18 further powers of ten above B^2. The remaining
cases concern first exponents in [25,33], split by the first two digits
of the linear block. The bound 15 in A391205 remains open.
-/

-- Digit extraction adapted from @ellisjr, oeis-a391205.R1.
private theorem mem7 : ∀ (i m : ℕ), m / 10 ^ i % 10 = 7 → 7 ∈ Nat.digits 10 m := by
  intro i
  induction i with
  | zero =>
    intro m h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hm]
    simp at h
    rw [h]
    simp
  | succ i ih =>
    intro m h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hm]
    refine List.mem_cons_of_mem _ (ih _ ?_)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h


-- Representatives of simultaneous carries for multiplication by 1,...,34.
-- Only the first 24 multipliers are constrained when adding a new digit.
set_option maxHeartbeats 3000000 in
private theorem tbl :
    ∀ s ∈ ([0,166,202,402,502,602,666,802] : List ℕ), ∀ d : Fin 10,
    (∀ k : Fin 24, ((k.val+1)*s/1000 + (k.val+1)*d.val)%10 ≠ 7) →
    ∃ w ∈ ([0,166,202,402,502,602,666,802] : List ℕ),
      ∀ k : Fin 34, ((k.val+1)*s/1000 + (k.val+1)*d.val)/10 = (k.val+1)*w/1000 := by
  decide +kernel

private theorem state (t n : ℕ)
    (ok : ∀ k : ℕ, k < 24 → ∀ i : ℕ, i < n → (k+1)*t/10^i%10 ≠ 7) :
    ∃ s ∈ ([0,166,202,402,502,602,666,802] : List ℕ),
      ∀ k : ℕ, k < 34 → (k+1)*(t%10^n)/10^n = (k+1)*s/1000 := by
  induction n with
  | zero => exact ⟨0, by simp, by simp [Nat.mod_one]⟩
  | succ n ih =>
    obtain ⟨s,hs,c⟩ := ih fun k hk i hi => ok k hk i (by omega)
    let d : Fin 10 := ⟨t/10^n%10, Nat.mod_lt _ (by decide)⟩
    have aux (k : ℕ) (hk : k < 34) :
        (k+1)*(t%10^(n+1))/10^n = (k+1)*s/1000 + (k+1)*d.val := by
      rw [pow_succ, Nat.mod_mul, mul_add, mul_left_comm (k+1) (10^n),
        Nat.add_mul_div_left _ _ (by positivity), c k hk]
    have gd (k : Fin 24) : ((k.val+1)*s/1000 + (k.val+1)*d.val)%10 ≠ 7 := by
      rw [← aux k.val (by omega), pow_succ, ← Nat.mod_mul_right_div_self,
        Nat.mul_mod_mod, Nat.mod_mul_right_div_self]
      exact ok _ k.isLt n (by omega)
    obtain ⟨w,hw,p⟩ := tbl s hs d gd
    refine ⟨w,hw,fun k hk => ?_⟩
    conv => lhs; arg 2; rw [pow_succ]
    rw [← Nat.div_div_eq_div_mul, aux k hk]
    exact p ⟨k,hk⟩

private theorem expansion (B t k : ℕ) :
    ∃ z : ℕ, (1+B*t)^k = 1+B*(k*t+B*(k.choose 2*t^2+B*z)) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + k.choose 2*t^3 + B*t*z, ?_⟩
    rw [pow_succ, hz, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

private theorem lowDigit {m u i p : ℕ} (miss : 7 ∉ Nat.digits 10 m)
    (h : m/10^p ≡ u [MOD 10^i*10]) : u/10^i%10 ≠ 7 := by
  intro h7
  apply miss
  apply mem7 (p+i)
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,
    show _ = _ from h, Nat.mod_mul_right_div_self, h7]

private theorem blocks (j t k i : ℕ) (hj : i < j)
    (miss : 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    k*t/10^i%10 ≠ 7 ∧
    (k*(t%10^j)/10^j + k*(t/10^j) + k*(k-1)/2*t^2)/10^i%10 ≠ 7 := by
  have hp : 1 < 10^j := lt_of_lt_of_le (by decide : 1 < 10^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h0 : 0 < 10^j := by positivity
  have dv : 10^i*10 ∣ 10^j := by rw [← pow_succ]; exact pow_dvd_pow _ hj
  obtain ⟨z,hz⟩ := expansion (10^j) t k
  have eq : (1+10^j*t)^k/10^j = k*t+10^j*(k.choose 2*t^2+10^j*z) := by
    rw [hz,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt hp, zero_add]
  constructor
  · apply lowDigit (p:=j) miss
    rw [eq]
    exact Nat.ModEq.add_left _ ((dv.trans (dvd_mul_right _ _)).modEq_zero_nat)
  · apply lowDigit (p:=j+j) miss
    rw [pow_add, ← Nat.div_div_eq_div_mul, eq, Nat.add_mul_div_left _ _ h0]
    have kt : k*t/10^j = k*(t%10^j)/10^j + k*(t/10^j) := by
      conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div t (10^j)]
      rw [mul_add, mul_left_comm k (10^j), Nat.add_mul_div_left _ _ h0]
    rw [kt, ← add_assoc, Nat.choose_two_right]
    exact Nat.ModEq.add_left _ ((dv.trans (dvd_mul_right _ _)).modEq_zero_nat)

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 1200 in
set_option maxRecDepth 4096 in
private theorem filter24 :
    ∀ a ∈ ([2,166,202,402,502,602,666,802] : List ℕ), ∀ z : Fin 10,
    let a4 := a + 1000*z.val
    (∀ k : Fin 24, (k.val+1)*a4/10%10 ≠ 7 ∧ (k.val+1)*a4/100%10 ≠ 7 ∧ (k.val+1)*a4/1000%10 ≠ 7) →
    ∀ s ∈ ([0,166,202,402,502,602,666,802] : List ℕ),
    let f := fun (x l : ℕ) => l*s/1000 + l*x + l*(l-1)/2*a4^2
    ∀ b : Fin 10, let u := b.val
    (∀ k : Fin 24, f u (k.val+1)/1%10 ≠ 7) →
    ∀ c : Fin 10, let v := u + 10*c.val
    (∀ k : Fin 24, f v (k.val+1)/10%10 ≠ 7) →
    ∀ d : Fin 10, let w := v + 100*d.val
    (∀ k : Fin 24, f w (k.val+1)/100%10 ≠ 7) →
    ∀ e : Fin 10, let x := w + 1000*e.val
    (∀ k : Fin 24, f x (k.val+1)/1000%10 ≠ 7) →
    s = 0 ∧ 104 ≤ x ∧
      x ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 1200 in
set_option maxRecDepth 4096 in
private theorem filter33 :
    ∀ a ∈ ([2,166,202,402,502,602,666,802] : List ℕ), ∀ z : Fin 10,
    let a4 := a + 1000*z.val
    (∀ k : Fin 33, (k.val+1)*a4/10%10 ≠ 7 ∧ (k.val+1)*a4/100%10 ≠ 7 ∧ (k.val+1)*a4/1000%10 ≠ 7) →
    let s : ℕ := 0
    let f := fun (x l : ℕ) => l*s/1000 + l*x + l*(l-1)/2*a4^2
    ∀ b : Fin 10, let u := b.val
    (∀ k : Fin 33, f u (k.val+1)/1%10 ≠ 7) →
    ∀ c : Fin 10, let v := u + 10*c.val
    (∀ k : Fin 33, f v (k.val+1)/10%10 ≠ 7) →
    ∀ d : Fin 10, let w := v + 100*d.val
    (∀ k : Fin 33, f w (k.val+1)/100%10 ≠ 7) →
    ∀ e : Fin 10, let x := w + 1000*e.val
    (∀ k : Fin 33, f x (k.val+1)/1000%10 ≠ 7) →
    (a4 = 2 ∨ a4 = 5002) ∧ x = 104 := by
  decide +kernel

private theorem digitTransfer {u v i : ℕ} (h : u ≡ v [MOD 10^i*10])
    (m : v/10^i%10 ≠ 7) : u/10^i%10 ≠ 7 := by
  rwa [← Nat.mod_mul_right_div_self, show _ = _ from h,
    Nat.mod_mul_right_div_self]

private theorem windows {K j t s : ℕ} (hj : 7 ≤ j) (hK : K ≤ 34)
    (c : ∀ k : ℕ, k < 34 → (k+1)*(t%10^j)/10^j = (k+1)*s/1000)
    (miss : ∀ k ≤ K, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    (∀ k : Fin K, (k.val+1)*(t%10000)/10%10 ≠ 7 ∧
      (k.val+1)*(t%10000)/100%10 ≠ 7 ∧ (k.val+1)*(t%10000)/1000%10 ≠ 7) ∧
    (∀ i : ℕ, i < 4 → ∀ k : Fin K,
      ((k.val+1)*s/1000 + (k.val+1)*(t/10^j%(10^i*10)) +
      (k.val+1)*((k.val+1)-1)/2*(t%10000)^2)/10^i%10 ≠ 7) := by
  have both (i : ℕ) (hi : i < 4) (k : Fin K) :=
    blocks j t (k.val+1) i (by omega) (miss _ k.isLt)
  have hv (i : ℕ) (hi : i < 4) : t%10000 ≡ t [MOD 10^i*10] :=
    (Nat.mod_modEq t 10000).of_dvd (by rw [← pow_succ]; exact pow_dvd_pow 10 hi)
  have hl (i : ℕ) (hi : i < 4) (k : Fin K) :=
    digitTransfer ((hv i hi).mul_left (k.val+1)) (both i hi k).1
  refine ⟨fun k => ⟨hl 1 (by decide) k,hl 2 (by decide) k,hl 3 (by decide) k⟩,?_⟩
  intro i hi k
  have h := (both i hi k).2
  rw [c _ (by omega)] at h
  exact digitTransfer (((Nat.mod_modEq _ _).mul_left _ |>.add_left _).add
    (((hv i hi).pow 2).mul_left _)) h

private theorem use24 (j t s : ℕ) (hj : 7 ≤ j)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (hs : s ∈ ([0,166,202,402,502,602,666,802] : List ℕ))
    (c : ∀ k : ℕ, k < 34 → (k+1)*(t%10^j)/10^j = (k+1)*s/1000)
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    s = 0 ∧ 104 ≤ t/10^j%10000 ∧
      t/10^j%10000 ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ) := by
  obtain ⟨l,q⟩ := windows hj (by decide) c miss
  let y := t/10^j
  let d (x : ℕ) : Fin 10 := ⟨x%10,Nat.mod_lt _ (by decide)⟩
  have eu : t%1000+1000*(d (t/1000)).val = t%10000 := (@Nat.mod_mul 1000 10 t).symm
  have e1 : (d y).val + 10*(d (y/10)).val = y%100 := (@Nat.mod_mul 10 10 y).symm
  have e2 : y%100 + 100*(d (y/100)).val = y%1000 := (@Nat.mod_mul 100 10 y).symm
  have e3 : y%1000 + 1000*(d (y/1000)).val = y%10000 := (@Nat.mod_mul 1000 10 y).symm
  have h := filter24 _ ha (d (t/1000))
  dsimp only at h
  rw [eu] at h
  specialize h l s hs (d y) (q 0 (by decide)) (d (y/10))
  rw [e1] at h
  specialize h (q 1 (by decide)) (d (y/100))
  rw [e2] at h
  specialize h (q 2 (by decide)) (d (y/1000))
  rw [e3] at h
  exact h (q 3 (by decide))

private theorem use33 (j t s : ℕ) (hj : 7 ≤ j)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (hs : s = 0)
    (c : ∀ k : ℕ, k < 34 → (k+1)*(t%10^j)/10^j = (k+1)*s/1000)
    (miss : ∀ k ≤ 33, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    (t%10000 = 2 ∨ t%10000 = 5002) ∧ t/10^j%10000 = 104 := by
  subst s
  obtain ⟨l,q⟩ := windows hj (by decide) c miss
  let y := t/10^j
  let d (x : ℕ) : Fin 10 := ⟨x%10,Nat.mod_lt _ (by decide)⟩
  have eu : t%1000+1000*(d (t/1000)).val = t%10000 := (@Nat.mod_mul 1000 10 t).symm
  have e1 : (d y).val + 10*(d (y/10)).val = y%100 := (@Nat.mod_mul 10 10 y).symm
  have e2 : y%100 + 100*(d (y/100)).val = y%1000 := (@Nat.mod_mul 100 10 y).symm
  have e3 : y%1000 + 1000*(d (y/1000)).val = y%10000 := (@Nat.mod_mul 1000 10 y).symm
  have h := filter33 _ ha (d (t/1000))
  dsimp only at h
  rw [eu] at h
  specialize h l (d y) (q 0 (by decide)) (d (y/10))
  rw [e1] at h
  specialize h (q 1 (by decide)) (d (y/100))
  rw [e2] at h
  specialize h (q 2 (by decide)) (d (y/1000))
  rw [e3] at h
  exact h (q 3 (by decide))

private theorem twoLift :
    ∀ r : Fin 100, r.val%10 ≠ 0 →
    (∀ k : Fin 33, (k.val+1)*r.val%10 ≠ 7 ∧ (k.val+1)*r.val/10%10 ≠ 7) →
    r.val = 2 := by
  decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem zeroPre :
    ∀ s ∈ ([0,
      6006006006005005005005005004004004004004003003003003003002002002002002001001001001001000000000000,
      13012012012011011010010010009009008008008007007006006006005005004004004003003002002002001001000000,
      16016015015014014013013012012011011010010009009008008007007006006005005004004003003002002001001000,
      19019018018017016016015015014013013012012011010010009009008007007006006005004004003003002001001000,
      26025024024023022021020020019018017016016015014013012012011010009008008007006005004004003002001000] : List ℕ),
    let D : ℕ := 0
    ∀ a : Fin 10, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*D
    (∀ k : Fin 33, f k.val % 10 ≠ 7) →
    ∃ u ∈ ([0,
      6006006006005005005005005004004004004004003003003003003002002002002002001001001001001000000000000,
      13012012012011011010010010009009008008008007007006006006005005004004004003003002002002001001000000,
      16016015015014014013013012012011011010010009009008008007007006006005005004004003003002002001001000,
      19019018018017016016015015014013013012012011010010009009008007007006006005004004003003002001001000,
      26025024024023022021020020019018017016016015014013012012011010009008008007006005004004003002001000] : List ℕ), ∀ k : Fin 33, f k.val / 10 = u/1000^k.val%1000 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem twoPre :
    ∀ s ∈ ([0,
      6006006006005005005005005004004004004004003003003003003002002002002002001001001001001000000000000,
      13012012012011011010010010009009008008008007007006006006005005004004004003003002002002001001000000,
      16016015015014014013013012012011011010010009009008008007007006006005005004004003003002002001001000,
      19019018018017016016015015014013013012012011010010009009008007007006006005004004003003002001001000,
      26025024024023022021020020019018017016016015014013012012011010009008008007006005004004003002001000] : List ℕ),
    let D : ℕ := 0
    ∀ a : Fin 100, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*(D+8)
    (∀ k : Fin 33, f k.val % 10 ≠ 7 ∧ f k.val / 10 % 10 ≠ 7) →
    ∃ u ∈ ([42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000] : List ℕ), ∀ k : Fin 33, f k.val / 100 = u/1000^k.val%1000 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem threePre :
    ∀ s ∈ ([0,
      6006006006005005005005005004004004004004003003003003003002002002002002001001001001001000000000000,
      13012012012011011010010010009009008008008007007006006006005005004004004003003002002002001001000000,
      16016015015014014013013012012011011010010009009008008007007006006005005004004003003002002001001000,
      19019018018017016016015015014013013012012011010010009009008007007006006005004004003003002001001000,
      26025024024023022021020020019018017016016015014013012012011010009008008007006005004004003002001000] : List ℕ),
    let D : ℕ := 0
    let f := fun (x k : ℕ) => s/1000^k%1000 + (k+1)*x + (k+1)*k/2*(D+416) + (k+1)*k*(k-1)/6*8
    ∀ a : Fin 10, (∀ k : Fin 33, f a.val k.val%10 ≠ 7) →
    ∀ b : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val) k.val/10%10 ≠ 7) →
    ∀ c : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val+100*c.val) k.val/100%10 ≠ 7) →
    False := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem zeroPost :
    ∀ s ∈ ([42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000] : List ℕ),
    ∀ D ∈ ([0,4] : List ℕ),
    ∀ a : Fin 10, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*D
    (∀ k : Fin 33, f k.val % 10 ≠ 7) →
    ∃ u ∈ ([42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000] : List ℕ), ∀ k : Fin 33, f k.val / 10 = u/1000^k.val%1000 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem twoPost :
    ∀ s ∈ ([42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000] : List ℕ),
    ∀ D ∈ ([0,4,40] : List ℕ),
    ∀ a : Fin 100, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*(D+8)
    (∀ k : Fin 33, f k.val % 10 ≠ 7 ∧ f k.val / 10 % 10 ≠ 7) →
    False := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1200 in
private theorem threePost :
    ∀ s ∈ ([42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000] : List ℕ),
    ∀ D ∈ ([0,4,40,400] : List ℕ),
    let f := fun (x k : ℕ) => s/1000^k%1000 + (k+1)*x + (k+1)*k/2*(D+416) + (k+1)*k*(k-1)/6*8
    ∀ a : Fin 10, (∀ k : Fin 33, f a.val k.val%10 ≠ 7) →
    ∀ b : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val) k.val/10%10 ≠ 7) →
    ∀ c : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val+100*c.val) k.val/100%10 ≠ 7) →
    False := by
  decide +kernel

private theorem machine :
    ∃ P G : List ℕ, 0 ∈ P ∧
    (∀ s ∈ P,
    let D : ℕ := 0
    ∀ a : Fin 10, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*D
    (∀ k : Fin 33, f k.val % 10 ≠ 7) →
    ∃ u ∈ P, ∀ k : Fin 33, f k.val / 10 = u/1000^k.val%1000) ∧
    (∀ s ∈ P,
    let D : ℕ := 0
    ∀ a : Fin 100, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*(D+8)
    (∀ k : Fin 33, f k.val % 10 ≠ 7 ∧ f k.val / 10 % 10 ≠ 7) →
    ∃ u ∈ G, ∀ k : Fin 33, f k.val / 100 = u/1000^k.val%1000) ∧
    (∀ s ∈ P,
    let D : ℕ := 0
    let f := fun (x k : ℕ) => s/1000^k%1000 + (k+1)*x + (k+1)*k/2*(D+416) + (k+1)*k*(k-1)/6*8
    ∀ a : Fin 10, (∀ k : Fin 33, f a.val k.val%10 ≠ 7) →
    ∀ b : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val) k.val/10%10 ≠ 7) →
    ∀ c : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val+100*c.val) k.val/100%10 ≠ 7) →
    False) ∧
    (∀ s ∈ G,
    ∀ D ∈ ([0,4] : List ℕ),
    ∀ a : Fin 10, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*D
    (∀ k : Fin 33, f k.val % 10 ≠ 7) →
    ∃ u ∈ G, ∀ k : Fin 33, f k.val / 10 = u/1000^k.val%1000) ∧
    (∀ s ∈ G,
    ∀ D ∈ ([0,4,40] : List ℕ),
    ∀ a : Fin 100, let f := fun (k : ℕ) => s/1000^k%1000 + (k+1)*a.val + (k+1)*k/2*(D+8)
    (∀ k : Fin 33, f k.val % 10 ≠ 7 ∧ f k.val / 10 % 10 ≠ 7) →
    False) ∧
    (∀ s ∈ G,
    ∀ D ∈ ([0,4,40,400] : List ℕ),
    let f := fun (x k : ℕ) => s/1000^k%1000 + (k+1)*x + (k+1)*k/2*(D+416) + (k+1)*k*(k-1)/6*8
    ∀ a : Fin 10, (∀ k : Fin 33, f a.val k.val%10 ≠ 7) →
    ∀ b : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val) k.val/10%10 ≠ 7) →
    ∀ c : Fin 10, (∀ k : Fin 33, f (a.val+10*b.val+100*c.val) k.val/100%10 ≠ 7) →
    False) := by
  exact ⟨[0,
      6006006006005005005005005004004004004004003003003003003002002002002002001001001001001000000000000,
      13012012012011011010010010009009008008008007007006006006005005004004004003003002002002001001000000,
      16016015015014014013013012012011011010010009009008008007007006006005005004004003003002002001001000,
      19019018018017016016015015014013013012012011010010009009008007007006006005004004003003002001001000,
      26025024024023022021020020019018017016016015014013012012011010009008008007006005004004003002001000],
    [42039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000000,
      48046043040038035033031029026024022021019017015014012011010008007006005004003003002001001000000000,
      55052049046044041038036034031029027025023021019017016014012011010008007006005004003002002001000000,
      62058055052049047044041039036034031029027025023021019017015014012011009008007005004003002002001000,
      68065062058055052049046044041038036033031028026024022020018016014013011010008007006004003002001000,
      44042039037034032030028026024022020018016015013012010009008007006005004003002002001001000000000000,
      51048045043040038035033031028026024022020019017015014012011009008007006005004003002002001001000000,
      58055052049046043041038036033031029026024022020019017015014012011009008007006005004003002001001000,
      64061058055052049046043041038035033031028026024022020018016015013011010009007006005004003002001000,
      71067064061058054051048046043040037035032030028025023021019017015014012010009007006005004002001000,
      10010009009009008008007007007006006005005005004004004003003003002002002002001001001001000000000000,
      13012012011011010010009009008008008007007006006005005005004004003003003002002002001001001000000000,
      10010010009009009008008008007007007006006006005005005004004004003003003002002002001001001000000000,
      27026025024024023022021020019019018017016015014014013012011010009009008007006005004004003002001000,
      222209196184172160149138127117108099090081073066059052046040034029024020016013010007005003001000000,
      244230216203190178166155144133123113103094086078070062055049043037031027022018014011008005003002000], by simp, zeroPre, twoPre, threePre, zeroPost, twoPost, threePost⟩

private theorem slice {X Y i n b : ℕ} (hb : b < n)
    (eq : X ≡ Y [MOD 10^(i+n)])
    (h : X/10^(i+b)%10 ≠ 7) :
    Y/10^i/10^b%10 ≠ 7 := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact digitTransfer (eq.symm.of_dvd (by
    rw [← pow_succ]; exact pow_dvd_pow _ (by omega))) h

-- Pass a group of n digits in the quadratic block, updating the carry.
private theorem nextQ (t y l C i n : ℕ)
    (H : ∀ b : ℕ, b < n → (l*y + C*t^2)/10^(i+b)%10 ≠ 7) :
    let Q := fun r : ℕ => (l*(y%10^r) + C*(t%10^r)^2)/10^r
    let d := t/10^i%10^n
    let e := y/10^i%10^n
    let R := Q i + l*e + C*(2*(t%10^i)*d + 10^i*d^2)
    Q (i+n) = R/10^n ∧ (∀ b : ℕ, b < n → R/10^b%10 ≠ 7) := by
  let d := t/10^i%10^n
  let e := y/10^i%10^n
  let R := (l*(y%10^i) + C*(t%10^i)^2)/10^i + l*e + C*(2*(t%10^i)*d + 10^i*d^2)
  have u : l*(y%10^(i+n)) + C*(t%10^(i+n))^2 =
      l*(y%10^i) + C*(t%10^i)^2 + 10^i*(l*e + C*(2*(t%10^i)*d + 10^i*d^2)) := by
    rw [pow_add, Nat.mod_mul, @Nat.mod_mul (10^i) (10^n) t]
    unfold e d
    ring
  have v : (l*(y%10^(i+n)) + C*(t%10^(i+n))^2)/10^i = R := by
    rw [u, Nat.add_mul_div_left _ _ (by positivity)]
    exact (add_assoc _ _ _).symm
  refine ⟨?_,fun b hb => ?_⟩
  · change (l*(y%10^(i+n)) + C*(t%10^(i+n))^2)/10^(i+n) = R/10^n
    conv => lhs; arg 2; rw [pow_add]
    rw [← Nat.div_div_eq_div_mul,v]
  · have h := slice (i:=i) hb
      (((Nat.mod_modEq y _).mul_left l).add (((Nat.mod_modEq t _).pow 2).mul_left C)).symm
      (H b hb)
    rw [v] at h
    exact h

private theorem pairDigits {t j i : ℕ} (hij : i < j)
    (bound : 34*(t%10^j) < 10^j)
    (small : 34*(t%10^i) < 10^i)
    (lin : ∀ k : Fin 33, ∀ b : ℕ, b < j → (k.val+1)*t/10^b%10 ≠ 7)
    (hn : t/10^i%10 ≠ 0) : i+2 ≤ j ∧ t/10^i%100 = 2 := by
  have hj : i+2 ≤ j := by
    by_contra! hw
    rw [show j = i+1 by omega, pow_succ, Nat.mod_mul] at bound
    have hu := Nat.mul_le_mul_left (10^i) (show 1 ≤ t/10^i%10 by omega)
    omega
  refine ⟨hj,twoLift ⟨t/10^i%100,Nat.mod_lt _ (by decide)⟩ ?_ ?_⟩
  · exact fun h => hn (by change t/10^i%100%10 = 0 at h; omega)
  intro k
  have hv : (k.val+1)*(t%10^(i+2))/10^i = (k.val+1)*(t/10^i%100) := by
    have hh := Nat.mul_le_mul_right (t%10^i) (show k.val+1 ≤ 34 by omega)
    rw [pow_add,Nat.mod_mul,mul_add,mul_left_comm (k.val+1) (10^i),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by exact lt_of_le_of_lt hh small),
      zero_add]
    rfl
  have ok (b : ℕ) (hb : b < 2) : (k.val+1)*(t/10^i%100)/10^b%10 ≠ 7 := by
    have h := slice (i:=i) hb ((Nat.mod_modEq t _).mul_left (k.val+1)).symm
      (lin k _ (by omega))
    rwa [hv] at h
  exact ⟨by simpa using ok 0 (by decide), ok 1 (by decide)⟩

private theorem expansion3 (B t k : ℕ) :
    ∃ z : ℕ, (1+B*t)^k =
      1+B*(k*t+B*(k.choose 2*t^2+B*(k.choose 3*t^3+B*z))) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + k.choose 3*t^4 + B*t*z, ?_⟩
    rw [pow_succ,hz,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    ring

private theorem choose3 (k : ℕ) :
    (k+1).choose 3 = (k+1)*k*(k-1)/6 := by
  have he : (k+1).choose 3 * 6 = (k+1)*k*(k-1) := by
    rw [show 6 = (3:ℕ)*2 by decide, ← mul_assoc, Nat.choose_succ_right_eq,
      mul_right_comm _ _ 2, Nat.choose_succ_right_eq, Nat.choose_one_right,
      Nat.add_sub_cancel, show k+1-2 = k-1 by omega]
  rw [← he, Nat.mul_div_cancel _ (by decide)]

private theorem thirdCarry (B t k : ℕ) (hB : 1 < B) (hk : k*(t%B) < B) :
    let a := t%B
    let y := t/B
    let b := y%B
    let z := y/B
    let Q := (k*b + k.choose 2*a^2)/B
    ∃ w : ℕ, (1+B*t)^k/B/B/B =
      Q+k*z+k.choose 2*(2*a*y+B*y^2)+k.choose 3*t^3+B*w := by
  have hp : 0 < B := by omega
  obtain ⟨w,hw⟩ := expansion3 B t k
  refine ⟨w,?_⟩
  have first : k*t = k*(t%B) + B*(k*(t/B)) := by
    rw [mul_left_comm B k, ← mul_add, Nat.mod_add_div]
  have second : k*(t/B)+k.choose 2*t^2 =
      (k*(t/B%B) + k.choose 2*(t%B)^2) +
      B*(k*(t/B/B) + k.choose 2*(2*(t%B)*(t/B)+B*(t/B)^2)) := by
    conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div (t/B) B]
    conv => lhs; arg 2; arg 2; arg 1; rw [← Nat.mod_add_div t B]
    ring
  rw [hw, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hB, zero_add,
    first, add_assoc, ← mul_add, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hk,
    zero_add, ← add_assoc, second, add_assoc, ← mul_add, Nat.add_mul_div_left _ _ hp]
  simp only [add_assoc]

private theorem cubicDigits {j t s D : ℕ} (hj : 7 ≤ j) (h : 34*(t%10^j) < 10^j)
    (ha : t%10000 = 2) (hb : t/10^j%10000 = 104)
    (miss : ∀ k ≤ 33, 7 ∉ Nat.digits 10 ((1+10^j*t)^k))
    (carry : ∀ k : Fin 33, ((k.val+1)*(t/10^j%10^j) + (k.val+1)*k.val/2*(t%10^j)^2)/10^j =
      s/1000^k.val%1000+(k.val+1)*k.val/2*D) :
    ∀ i : ℕ, i < 3 → ∀ k : Fin 33,
      (s/1000^k.val%1000+(k.val+1)*(t/10^j/10^j%(10^i*10))+
        (k.val+1)*k.val/2*(D%1000+416)+(k.val+1)*k.val*(k.val-1)/6*8)/10^i%10 ≠ 7 := by
  intro i hi k
  have hB : 1 < 10^j := lt_of_lt_of_le (by decide : 1 < 10^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have dv : 10^i*10 ∣ 1000 := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  have dvB : 10^i*10 ∣ 10^j := dv.trans (pow_dvd_pow 10 (show 3 ≤ j by omega))
  have hv : t ≡ 2 [MOD 10^i*10] := Nat.ModEq.of_dvd
    (dv.trans (by decide : 1000 ∣ 10000)) (show t ≡ 2 [MOD 10000] from ha)
  have hy : t/10^j ≡ 104 [MOD 10^i*10] := Nat.ModEq.of_dvd
    (dv.trans (by decide : 1000 ∣ 10000)) (show t/10^j ≡ 104 [MOD 10000] from hb)
  have hv' := ((Nat.mod_modEq t _).of_dvd dvB).trans hv
  have hg : 2*(t%10^j)*(t/10^j)+10^j*(t/10^j)^2 ≡ 416 [MOD 10^i*10] :=
    ((hv'.mul_left 2).mul hy).add ((dvB.trans (dvd_mul_right _ _)).modEq_zero_nat)
  obtain ⟨w,hw⟩ := thirdCarry (10^j) t (k.val+1) hB
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)
  rw [Nat.choose_two_right,Nat.add_sub_cancel,choose3,carry k] at hw
  apply lowDigit (p:=j+j+j) (miss _ k.isLt)
  rw [pow_add,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hw]
  have hz := (Nat.mod_modEq (t/10^j/10^j) (10^i*10)).symm
  have hv3 : t^3 ≡ 8 [MOD 10^i*10] := hv.pow 3
  have hD := ((Nat.mod_modEq D _).of_dvd dv).symm
  rw [add_right_comm (s/1000^k.val%1000) (_*D) _, add_assoc _ (_*D) _, ← mul_add]
  exact (((hz.mul_left _ |>.add_left _).add ((hD.add hg).mul_left _)).add
    (hv3.mul_left _)).add ((dvB.trans (dvd_mul_right _ _)).modEq_zero_nat)

private theorem delays (D : ℕ) (hd : D = 0 ∨ ∃ r : ℕ, D = 4*10^r) :
    (D/10 = 0 ∨ ∃ r : ℕ, D/10 = 4*10^r) ∧
    D%10 ∈ ([0,4] : List ℕ) ∧ D%100 ∈ ([0,4,40] : List ℕ) ∧
    D%1000 ∈ ([0,4,40,400] : List ℕ) := by
  rcases hd with rfl | ⟨r,rfl⟩
  · exact ⟨Or.inl rfl,by decide⟩
  cases r with
  | zero => exact ⟨Or.inl rfl,by decide⟩
  | succ r =>
    refine ⟨Or.inr ⟨r,by rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]⟩,?_⟩
    cases r with
    | zero => decide
    | succ r =>
      cases r with
      | zero => decide
      | succ r =>
        have h : 4*10^(r+3)%1000 = 0 := Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_right (pow_dvd_pow 10 (show 3 ≤ r+3 by omega)) _)
        simp only [List.mem_cons, List.not_mem_nil]
        exact ⟨Or.inl (by omega),Or.inl (by omega),Or.inl h⟩

private theorem zeroMove {t y i l C W D : ℕ}
    (h : (l*y + C*t^2)/10^i%10 ≠ 7) (hd : t/10^i%10 = 0)
    (q : (l*(y%10^i) + C*(t%10^i)^2)/10^i = W + C*D) :
    let f := W + l*(y/10^i%10) + C*(D%10)
    f%10 ≠ 7 ∧
    (l*(y%10^(i+1)) + C*(t%10^(i+1))^2)/10^(i+1) = f/10 + C*(D/10) := by
  have p := nextQ t y l C i 1 fun b hb => by
    have : b = 0 := by omega
    subst b; exact h
  dsimp only at p
  have z := p.2 0 (by decide)
  have u := p.1
  have e : W + C*D + l*(y/10^i%10) =
      W + l*(y/10^i%10) + C*(D%10) + 10*(C*(D/10)) := by
    conv => lhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div D 10]
    ring
  simp only [pow_one,q,hd,mul_zero,show (0:ℕ)^2 = 0 by decide,
    add_zero,pow_zero,Nat.div_one,e,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < (10:ℕ))] at z u
  exact ⟨z,u⟩

private theorem pairMove {t y i l C W D : ℕ} (hi : 4 ≤ i)
    (ha : t%10000 = 2)
    (h : ∀ b : ℕ, b < 2 → (l*y+C*t^2)/10^(i+b)%10 ≠ 7)
    (hd : t/10^i%100 = 2)
    (q : (l*(y%10^i)+C*(t%10^i)^2)/10^i = W+C*D) :
    let f := W + l*(y/10^i%100) + C*(D%100+8)
    (f%10 ≠ 7 ∧ f/10%10 ≠ 7) ∧
    (t%10^i = 2 → D = 0 →
      (l*(y%10^(i+2)) + C*(t%10^(i+2))^2)/10^(i+2) =
        f/100 + C*(4*10^(i-2))) := by
  obtain ⟨p,z⟩ := nextQ t y l C i 2 h
  have hp : 10^2 = (100:ℕ) := by decide
  dsimp only at p z
  rw [q,hp,hd] at p z
  have hv : t%10^i ≡ 2 [MOD 100] := by
    have ht : t ≡ 2 [MOD 10000] := ha
    exact ((Nat.mod_modEq t _).of_dvd (pow_dvd_pow 10 (show 2 ≤ i by omega))).trans
      (ht.of_dvd (by decide))
  have he : 2*(t%10^i)*2+10^i*2^2 ≡ 8 [MOD 100] :=
    ((hv.mul_left 2).mul_right 2).add
      (((pow_dvd_pow 10 (show 2 ≤ i by omega)).trans (dvd_mul_right _ _)).modEq_zero_nat)
  have hm : W + l*(y/10^i%100)+C*(D%100+8) ≡
      W+C*D+l*(y/10^i%100)+C*(2*(t%10^i)*2+10^i*2^2) [MOD 100] := by
    rw [add_right_comm W (C*D) _,add_assoc _ (C*D) _,← mul_add]
    exact (((Nat.mod_modEq D _).add he.symm).mul_left C).add_left _
  refine ⟨⟨?_,?_⟩,fun ht hd0 => ?_⟩
  · simpa using digitTransfer (i:=0) (hm.of_dvd (by decide)) (z 0 (by decide))
  · exact digitTransfer (i:=1) hm (z 1 (by decide))
  · subst D
    rw [p,ht]
    have hi' : 10^i = (100:ℕ)*10^(i-2) := by
      conv => lhs; rw [show i = 2+(i-2) by omega,pow_add]
      rfl
    simp only [Nat.zero_mod,zero_add,mul_zero,add_zero]
    have e : W + l*(y/10^i%100) + C*(2*2*2 + 10^i*2^2) =
        W + l*(y/10^i%100)+C*8 + 100*(C*(4*10^(i-2))) := by
      rw [hi']; ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)]

-- Any nonzero digit in the first block must be followed by a zero.
-- Reading such a pair creates the delayed square term 4*10^(i-2).
-- A second pair is impossible. Zero digits divide the delay by ten.
set_option maxHeartbeats 1800000 in
private theorem scan {t j : ℕ} (hj : 7 ≤ j) (ha : t%10000 = 2)
    (hb : t/10^j%10000 = 104)
    (bound : 34*(t%10^j) < 10^j)
    (lin : ∀ k : Fin 33, ∀ b : ℕ, b < j → (k.val+1)*t/10^b%10 ≠ 7)
    (quad : ∀ k : Fin 33, ∀ b : ℕ, b < j →
      ((k.val+1)*(t/10^j)+(k.val+1)*k.val/2*t^2)/10^b%10 ≠ 7)
    (miss : ∀ k ≤ 33, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) : False := by
  obtain ⟨P,G,hP,p0,p2,p3,g0,g2,g3⟩ := machine
  let y := t/10^j
  let valid := fun (i s D : ℕ) =>
    (s ∈ P ∧ D = 0 ∧ t%10^i = 2) ∨ (s ∈ G ∧ (D = 0 ∨ ∃ r : ℕ, D = 4*10^r))
  let carry := fun (i s D : ℕ) =>
    ∀ k : Fin 33, ((k.val+1)*(y%10^i)+(k.val+1)*k.val/2*(t%10^i)^2)/10^i =
      s/1000^k.val%1000+(k.val+1)*k.val/2*D
  have finish (s D : ℕ) (hs : valid j s D) (qc : carry j s D) : False := by
    have q := cubicDigits hj bound ha hb miss (s:=s) (D:=D) qc
    have q0 := q 0 (by decide)
    simp only [pow_zero,one_mul,Nat.div_one] at q0
    let z := y/10^j
    let d (x : ℕ) : Fin 10 := ⟨x%10,Nat.mod_lt _ (by decide)⟩
    have e1 : (d z).val+10*(d (z/10)).val = z%100 := (@Nat.mod_mul 10 10 z).symm
    have e2 : z%100+100*(d (z/100)).val = z%1000 := (@Nat.mod_mul 100 10 z).symm
    rcases hs with ⟨hs,rfl,_⟩ | ⟨hs,hd⟩
    · have u := p3 s hs (d z) q0 (d (z/10))
      dsimp only at u
      rw [e1] at u
      specialize u (q 1 (by decide)) (d (z/100))
      rw [e2] at u
      exact u (q 2 (by decide))
    · have u := g3 s hs _ (delays D hd).2.2.2 (d z) q0 (d (z/10))
      dsimp only at u
      rw [e1] at u
      specialize u (q 1 (by decide)) (d (z/100))
      rw [e2] at u
      exact u (q 2 (by decide))
  have walk (n : ℕ) : ∀ i s D : ℕ, 4 ≤ i → i+n = j → 34*(t%10^i) < 10^i →
      valid i s D → carry i s D → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i s D hi hlen small hs qc
      by_cases last : i = j
      · subst i; exact finish s D hs qc
      have hij : i < j := by omega
      by_cases hd : t/10^i%10 = 0
      · let a : Fin 10 := ⟨y/10^i%10,Nat.mod_lt _ (by decide)⟩
        have step (k : Fin 33) :=
          zeroMove (t:=t) (y:=y) (i:=i) (l:=k.val+1) (C:=(k.val+1)*k.val/2)
            (W:=s/1000^k.val%1000) (D:=D) (quad k i hij) hd (qc k)
        have eq : t%10^(i+1) = t%10^i := by rw [Nat.mod_pow_succ,hd,mul_zero,add_zero]
        have small' : 34*(t%10^(i+1)) < 10^(i+1) := by rw [eq,pow_succ]; omega
        rcases hs with ⟨hs,rfl,ht⟩ | ⟨hs,hD⟩
        · obtain ⟨u,hu,hq⟩ := p0 s hs a fun k => (step k).1
          refine ih (n-1) (by omega) (i+1) u 0 (by omega) (by omega) small'
            (Or.inl ⟨hu,rfl,eq.trans ht⟩) (fun k => ?_)
          exact (step k).2.trans (congrArg (· + (k.val+1)*k.val/2*0) (hq k))
        · obtain ⟨u,hu,hq⟩ := g0 s hs _ (delays D hD).2.1 a fun k => (step k).1
          refine ih (n-1) (by omega) (i+1) u (D/10) (by omega) (by omega) small'
            (Or.inr ⟨hu,(delays D hD).1⟩) (fun k => ?_)
          exact (step k).2.trans (congrArg (· + (k.val+1)*k.val/2*(D/10)) (hq k))
      · obtain ⟨hij',hr⟩ := pairDigits hij bound small lin hd
        let a : Fin 100 := ⟨y/10^i%100,Nat.mod_lt _ (by decide)⟩
        have step (k : Fin 33) :=
          pairMove (t:=t) (y:=y) (i:=i) (l:=k.val+1) (C:=(k.val+1)*k.val/2)
            (W:=s/1000^k.val%1000) (D:=D) hi ha (fun b hb => quad k (i+b) (by omega)) hr (qc k)
        rcases hs with ⟨hs,rfl,ht⟩ | ⟨hs,hD⟩
        · obtain ⟨u,hu,hq⟩ := p2 s hs a fun k => (step k).1
          have small' : 34*(t%10^(i+2)) < 10^(i+2) := by
            rw [pow_add,Nat.mod_mul,show 10^2 = (100:ℕ) by decide,hr]
            omega
          refine ih (n-2) (by omega) (i+2) u (4*10^(i-2)) (by omega) (by omega) small'
            (Or.inr ⟨hu,Or.inr ⟨_,rfl⟩⟩) (fun k => ?_)
          exact ((step k).2 ht rfl).trans (congrArg (· + (k.val+1)*k.val/2*(4*10^(i-2))) (hq k))
        · exact g2 s hs _ (delays D hD).2.2.1 a fun k => (step k).1
  refine walk (j-4) 4 0 0 (by decide) (by omega) ?_ (Or.inl ⟨hP,rfl,ha⟩) ?_
  · change 34*(t%10000) < 10000
    rw [ha]; decide
  · intro k
    have init : ∀ k : Fin 33, ((k.val+1)*104+(k.val+1)*k.val/2*2^2)/10000 = 0 := by
      decide +kernel
    change ((k.val+1)*(t/10^j%10000)+(k.val+1)*k.val/2*(t%10000)^2)/10000 =
      0/1000^k.val%1000+(k.val+1)*k.val/2*0
    rw [ha,hb,init k,Nat.zero_div,Nat.zero_mod,mul_zero,add_zero]

/-- A simultaneous miss through exponent 24 forces the next block to have
at least three digits, and forces even the 34th linear carry to vanish. -/
theorem restrictions (j t : ℕ) (hj : 7 ≤ j)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    34*(t%10^j) < 10^j ∧ 104 ≤ t/10^j%10000 ∧
      t/10^j%10000 ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ) := by
  obtain ⟨s,hs,c⟩ := state t j fun k hk i hi =>
    (blocks j t (k+1) i hi (miss _ hk)).1
  obtain ⟨h0,h⟩ := use24 j t s hj ha hs c miss
  subst s
  have h34 : 34*(t%10^j)/10^j = 0 := c 33 (by decide)
  refine ⟨?_,h⟩
  have hv := (Nat.div_lt_iff_lt_mul (show 0 < 10^j by positivity)).mp
    (show 34*(t%10^j)/10^j < 1 by omega)
  simpa using hv


private theorem impossible33 (j t : ℕ) (hj : 7 ≤ j)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 33, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) : False := by
  have lin (k : Fin 33) (i : ℕ) (hi : i < j) := (blocks j t (k.val+1) i hi (miss _ k.isLt)).1
  have st := state t j fun k hk i hi => lin ⟨k,by omega⟩ i hi
  obtain ⟨s,hs,c⟩ := st
  have m24 (k : ℕ) (hk : k ≤ 24) := miss k (by omega)
  have h0 := (use24 j t s hj ha hs c m24).1
  obtain ⟨alt,hb⟩ := use33 j t s hj ha h0 c miss
  have hv := (restrictions j t hj ha m24).1
  have h2 : t%10000 = 2 := by
    rcases alt with h | h
    · exact h
    have kill : ∀ d : Fin 10, ∃ k : Fin 33,
        (k.val+1)*(5002+10000*d.val)/10000%10 = 7 := by decide +kernel
    obtain ⟨k,hk⟩ := kill ⟨t/10000%10,Nat.mod_lt _ (by decide)⟩
    have hd : t%(10000*10) = 5002+10000*(t/10000%10) := by rw [Nat.mod_mul,h]
    have e := digitTransfer (i:=4) ((Nat.mod_modEq t (10000*10)).mul_left (k.val+1))
      (lin k 4 (by omega))
    rw [hd] at e
    exact (e hk).elim
  apply scan hj h2 hb hv lin _ miss
  intro k i hi
  have u := (blocks j t (k.val+1) i hi (miss _ k.isLt)).2
  rw [c k.val (by omega), h0, mul_zero, Nat.zero_div, zero_add, Nat.add_sub_cancel] at u
  exact u

/-- For every positive base other than a power of ten, some power through
exponent 33 contains a seven. There is no bound on the size of the base. -/
theorem universal33 (n : ℕ) (hn : 1 ≤ n) (h : ¬ ∃ i : ℕ, n = 10^i) :
    ∃ k : ℕ, k ≤ 33 ∧ 7 ∈ Nat.digits 10 (n^k) := by
  obtain ⟨l,m,hm,rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 10 (by decide)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero _)
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact h ⟨l,mul_one _⟩
  have hmn : m%10 ≠ 0 := fun e => hm (Nat.dvd_of_mod_eq_zero e)
  by_contra! miss
  have hm33 (k : ℕ) (hk : k ≤ 33) : 7 ∉ Nat.digits 10 (m^k) := by
    intro hit
    apply miss k hk
    rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (pow_pos (by omega) _)]
    exact List.mem_append_right _ hit
  obtain ⟨j,t,hj,_,eq,ha,_⟩ := OMA.R_oeis_a391205_R3_H2_R2.exceptional
    m (by omega) hmn fun k hk => hm33 k (by omega)
  subst m
  exact impossible33 j t hj ha hm33

-- Sharp obstruction for any argument that inspects only the first three
-- blocks. The full powers can contain sevens above these blocks.
private theorem joinClean {j lo hi : ℕ} (h : (Nat.digits 10 lo).length ≤ j)
    (u : 7 ∉ Nat.digits 10 lo) (v : 7 ∉ Nat.digits 10 hi) :
    7 ∉ Nat.digits 10 (lo+10^j*hi) := by
  rcases Nat.eq_zero_or_pos hi with rfl | hp
  · simpa using u
  have eq := Nat.digits_append_zeroes_append_digits (b:=10) (n:=lo)
    (k:=j-(Nat.digits 10 lo).length) (by decide) hp
  rw [Nat.add_sub_of_le h] at eq
  rw [← eq]
  simp [List.mem_append,List.mem_replicate,u,v]

theorem quadraticBarrier {j : ℕ} (hj : 7 ≤ j) (k : ℕ) (hk : k ≤ 33) :
    7 ∉ Nat.digits 10 (((1+10^j*(2+10^j*104))^k) % (10^j)^3) := by
  let B := 10^j
  have hB : 10000 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show 4 ≤ j by omega)
  have tbl : ∀ i : Fin 34,
      let q := i.val*104+i.val*(i.val-1)/2*4
      q < 10000 ∧ (Nat.digits 10 (i.val*2)).length ≤ 7 ∧
        7 ∉ Nat.digits 10 (i.val*2) ∧ 7 ∉ Nat.digits 10 q := by decide +kernel
  obtain ⟨hu,hv,hw,hz⟩ := tbl ⟨k,by omega⟩
  let q := k*104+k*(k-1)/2*4
  have bound : 1+B*(k*2+B*q) < B^3 := by
    have le : q+1 ≤ B := le_trans hu hB
    have lt : k*2+B*q < B*B := calc
      k*2+B*q < B*(q+1) := by rw [mul_add B q 1,mul_one];omega
      _ ≤ _ := Nat.mul_le_mul_left _ le
    have a := Nat.mul_le_mul_left B lt
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at a
    rw [show B^3 = B*(B*B) by ring]
    omega
  obtain ⟨z,e⟩ := expansion B (2+B*104) k
  have eq : (1+B*(2+B*104))^k = 1+B*(k*2+B*q) +
      B^3*(z+k.choose 2*(416+B*104^2)) := by
    rw [e,Nat.choose_two_right]
    unfold q
    ring
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  exact joinClean (le_trans (by decide : (Nat.digits 10 1).length ≤ 7) hj)
    (by decide) (joinClean (hv.trans hj) hw hz)

-- The bit stream supplies a three-bit hint per edge of each decimal tree.
-- A zero calls the verifier at the next digit. Any other hint selects
-- a residue class of exponents modulo seven, with explicit witness checks.
private theorem reachDigit (op : ℕ → ℕ → ℕ) (stop : ∀ d, op d 0 = 0)
    (d : ℕ) (l : List ℕ) (hd : d ∈ l) (z : ℕ)
    (ok : l.foldr op z ≠ 0) : ∃ w, op d w ≠ 0 := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    rw [List.foldr_cons] at ok
    rcases List.mem_cons.mp hd with eq | h
    · subst x; exact ⟨_,ok⟩
    · apply ih h
      intro hz
      rw [hz,stop] at ok
      contradiction

set_option maxHeartbeats 2000000 in
private theorem byStream {m i r : ℕ} (hm : m%10^i = r)
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (m^k)) (fuel bits : ℕ)
    (checked :
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
        (fun _ _ _ => 0)
        (fun _ descend q x z =>
          ([9,8,7,6,5,4,3,2,1,0] : List ℕ).foldr (fun d u =>
            let w := u % 8
            let v := x + q*d
            if u = 0 then 0 else if w = 0 then descend (q*10) v (u/8)
            else if v^w/q%10 == 7 || v^(w+7)/q%10 == 7 ||
              v^(w+14)/q%10 == 7 || (decide (w ≤ 3) && v^(w+21)/q%10 == 7)
            then u/8 else 0) z)
        fuel (10^i) r bits ≠ 0) : False := by
  induction fuel generalizing i r bits with
  | zero => exact checked rfl
  | succ n ih =>
    let d := m/10^i%10
    have hd : d ∈ ([9,8,7,6,5,4,3,2,1,0] : List ℕ) := by
      have h : d < 10 := Nat.mod_lt _ (by decide)
      simp only [List.mem_cons,List.not_mem_nil]
      omega
    have hx : m%10^(i+1) = r+10^i*d := by rw [Nat.mod_pow_succ,hm]
    obtain ⟨u,h⟩ := reachDigit _ (fun _ => rfl) d _ hd bits checked
    dsimp only at h
    split at h
    · exact h rfl
    split at h
    · apply ih hx (u/8)
      rw [pow_succ]; exact h
    split at h
    · rename_i hit
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
      have someK : ∃ k : ℕ, k ≤ 24 ∧ (r+10^i*d)^k/10^i%10 = 7 := by
        rcases hit with ((a|b)|c)|⟨e,f⟩
        · exact ⟨_,show u%8 ≤ 24 by omega,a⟩
        · exact ⟨_,show u%8+7 ≤ 24 by omega,b⟩
        · exact ⟨_,show u%8+14 ≤ 24 by omega,c⟩
        · exact ⟨_,show u%8+21 ≤ 24 by omega,f⟩
      obtain ⟨k,hk,h7⟩ := someK
      apply miss k hk
      apply mem7 i
      have eq : m ≡ r+10^i*d [MOD 10^i*10] := by
        rw [← pow_succ]
        exact (Nat.mod_modEq m _).symm.trans (by rw [hx])
      rw [← Nat.mod_mul_right_div_self, show _ = _ from eq.pow k, Nat.mod_mul_right_div_self]
      exact h7
    · exact h rfl

private theorem hitLeaf {m i r : ℕ} (hm : m%10^i = r)
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (m^k)) (k : ℕ) (hk : k ≤ 24)
    (h : r^k/10^(i-1)%10 = 7) (hi : 1 ≤ i) : False := by
  apply miss k hk
  apply mem7 (i-1)
  have e : m ≡ r [MOD 10^(i-1)*10] := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
    exact (Nat.mod_modEq m _).symm.trans (by rw [hm])
  rw [← Nat.mod_mul_right_div_self, show _ = _ from e.pow k, Nat.mod_mul_right_div_self,h]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_0 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 20000001) : False := by
  refine byStream h miss 24 0x5c463a9c40e472391cca3aa445c9927be533378e616882e4df332a4fecd2a66cefa1c8106237d57d0ea2f9cdb5888c98d97103bc90e513c83cf9d2f5e00544c948a910ca047bac9a64bc2c907515757604c95e13784f9cca78c576886a9745cca9c044cf463fdf2f3916148a01463ca4c163378e60518ca5384523db4db17a7e82f9cdb588654cd331b6e3052989523282910ca04636b420947b29b62445595da0b2f1f163f0004172728a89b93bc425595d813e7450e7118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf669533677d0e408311beabe875157935df703ea2a99395a7ca2274f61cec79635a76b00b015ccf29971b02559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d99184444ca7c995e32eaf10f6e2fc0899a4ca8a48ba9528bbd11de1a13dbc8aef45017caba47405bb16a68500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703322a99395a7c942f784bf1a2897d16d8b2abbc30a8e10678da25d54d23807087e015ccf29971b02759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f8003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d455e4d77dc0fa8d4634b422559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d9918447c930dfca87b45625ad0b112464b898f65ff2bf4d903735fe561e028a7cb4db6c1c99296c7accce21c932ba7d50755556245988521a3e195d4cb8856f01474e7c2cc33b9e167c5c807fc5b7c95eb38c70e6e2cc1ca1e65255b5b2fb6db170714a02e0d4e2486490d39ae75787d08205059730713ce2a585b70d601d8c9a79011caf91651ad720986ab2c6729324185be28bdd107eca161f675f333563a2d7c1e65f174c4f80a888444225a5cf463fe7651ed666a9324083f491316810f6e2fc0899a4ca8ae8f55934c9784da1a1fb7667c52ece42ced07fe35af3dc57a6a7ae41eaa237c45e0cfae458028f69907e91a62b016ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f80000ee231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508c77935d9485a108f709b657485920ea2aeaec0992bc26f09f391571365af027ab91b32308305c9ca2265d31abbde4d77dc2a44b4b9e0d463cb422947e69f42c47595d81b877b49becac49b00773518d2d089e670545747ab49becac26d0d0fdbc3da93b0fb7cd4cf2b928d657a8444988ad117833594ad9d05ca48945a2a4a6faaba108bb5021ab32eba205fc01a8155fea80b760a2d74651915f26c9de19b083235e4610eb4638ab3b4536138391eca288759775758ec9f61f284f9cad26ab2b13b38f5f71b800500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703323518d2d089d670228b5d1946c8b7936c608c77935d9485a108c6d684128f6536c488ab2bb4165e3e2c7e0001dc463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9df439020c46faafa1d455e4d77dc0fa8c2628f22544fa81095670228b5d1946c8b7936c508c77935d9485a108c709b657485a108f709b657485920ea2aeaec0992bc26f09f391c8ab89b2d7813d5c8d99184182e4c930f29a105c9ca2265d31abbb48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727dc8efe15c32a6c51b9a2175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2aec51b9a217543f08dc000500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703322d198ad5c2db87b02759c08a2d74651b22de4db18231de4d76521684231c24d95de1684231b5a104a3d94db1222acaed05978f8b1f8003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d4613d47912a26d408231da4df6561684231c26d95d21684231c26d95d21684231c26d95d2168423dc26d95d216483a8ababb0264af09bc27ce472391c8e50f852bdc2dff1c0b849adc14b53d0b933296935b830dc8f105c9be665496cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a460020b937ccca92e73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800105c9ca2265d31abbb88c753881c8e47287c295f192a199406398c2998f979797064c6ce8822e32946f209d354d7219f3954d1baaba8f450848170935b8296a7a1726652d26b7061b91e20b9394544dc9de212acaec09f3a28739cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52b9f17d9044c2b6e818fedce2a4644c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b0114496918001dc463a9c40e47287c295f0a3195a10639992bc32f1205c24d6e0a5a9e85c9ca2a26e4ef1095657604f9d1439b2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b01144969180000500a31e5260b19bc73028c6529c2291eda6d8bd3f4168cf8d85ab0159c2f38db0c231d25d37c21684231c24d95de1684231c24d95de1684231c24d95de1684231b5a104a3d94db1222acaed05978f8b1f80000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_1 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 1660000001) : False := by
  refine byStream h miss 18 0x17ccca92e231d4e2072391c4b58de85c9ea4b54f48137ba7882e4e515137277884ab2bb027ce8a1cdf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f84f509ea57d0f520b42443f1a6cb6b81a2ca5e66861163e13d427a95f43d482d0910d3cc87a70574d0e124daccaaab4335e31efa404f44b74dd59a56363e0e515c63294e5731575197d7582ba7e970ad604478821a1eb6ed0ba3e0e6aa3d9eafa67ed2b5197d7703e9aab00ae62bdc410f562d2fa504bd4d814f81d05c85d421632d46da17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5bc29d99332f6a310531ae543da23e90131c26a89d43e8816b27102d1ca1e50e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae001dc463a9c40e4712d637a172728a89b93bc425595d813e7450e5496a9e903f938b3b050bcdb782c7e5a1e316b6e908563dfa52a6ab9f41e8a83fdbcd7142bee5429275107628ad931192999679b8f2723185efa157c8902e26cf6db6c3a4b6aab84118e7978f49860cd778c2ad4e5692aa02a43263c772beed10ae8e9a6ab28437302ecf98ef04655355afa0e49dc2e7293a4db2fac3542994c5a9a4e539d18da66e32bae104e3e328c3910b0e0ae38002d0910fc69b2dae068b29799a18458f7e94a9aae7d07a2a0ff6f35c50a549cb18bba4baa98449cb6537a36246be2db8941807a12f158d26329c9d30d5d8ebb3f45c2a27b45783028f60e1cacfcf82ad546ca93802a43263c772beed10ae8e9a6ab28437302ecf98ef04655355afa0e49dc2e7293b0a85f50d2cb45b681f657688142fa8db056a626f4c26898ae9a83542994c5a9a544caa3838002d0910d3cc87a70574d0e124dbe9a5e86832b25467a82ba8337c261f14af86a68b9897f101ca71149d67d76541aa14c4534bd0e2f1f1d3555651851cb6ca8df50149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b267c78e45ac89215d3d3493af67215d5420e98b6910fe05d0269f3b5e0e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00edf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f6d130a5b846eaabe729d68283fd50f6a1c575f24c96df6c064a88e5028644b380231b4a710ca8eb93b0464d95da0b88298febb9c4e7a2d94db1a77580b42443f1a6cb6b81a2ca5e66861163db44c296e11baaaf9ca75a0a0ff543da9d18fac50e8c749b155605a20a18d1f2008c6d29c432a3ae4ec1193657682e20a63faee7139e8b6536c69dd602d0910d3cc87a70574d0e124da59beca6832b463e8cc2ba8334b37d9551cb68c7d398149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b4262c5c417409a7ced783a09863c28fcd31195a127990f4e034d96d7035f4356862013eb8000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_2 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 2020000001) : False := by
  refine byStream h miss 10 0x5f3a287388c753881c8e47328ea91172649ef94ccde3985a20b9394544dc9de212acaec09f3a28739ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54d4e3f131c5c85da28a45168547ccbd80135df708725323764610d020c46faafa1d4523ea3a1909d199b8d0c2e4a4356a3e646c02559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e0001dc463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54d5729285304d77dc21c94c8dd91843408311beabe875148fa8b6cced38c151bca09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e87278003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54d5729285304d77dc21c94c8dd91843408311beabe875148fa8bece4e3cc151bca09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e872780000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_3 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 4020000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_4 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 5020000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_5 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 6020000001) : False := by
  refine byStream h miss 40 0x1c8e472391cca3aa445c9927be533378e616882e4df332a4fecd2a66ce6dbcc47cb4dc6c19e57d039b7cb4dc6c1abce744d681443cc8106237d57d0ea2f9cdb588851ec948a910488759f755784612cc2f94db8d845b85cf17a62521b8a87237c3db9ba0d5b435233ce9f91e044a29de2caab04a877f0af4b92e78e70e6e26c7e73d0b45128427c8b12be33999535e30c3e20d9914f383cc45a9f93b95334a05f165eac8662eca38e87226efe5c1c08a66652547d765630499b94a681bb2b5d151d830a1907a91615396a5e4ee54cd2817c597ab2198bb28e3a1da958ac6179429671214e4fe94936b97828d85236540f3999f4d28ece89b6ca7db6c4072f1f41a24378b8b26c25c21343d691a00a3339a61364cdaa985231b42e1c6f4bc1c08a66652565d51d630499b94a681bb2b5d151d830a150ab260fcc95d969878c30f95637a66b053aa220739c58a24c4d2837264a8b136661aacb900728ee422d427833d9394c50fe645cc9fc1614d741ef18c951f68740c52a6d1bf1ef1861f106cc8a79c1e622d4f69529d0d9e35c28320f522c2a72d4b59529d0d9e35c282a1564c1f992bb2d30f1861f172a6ccb79aec6500e738b14e3ccb79aec24cb89e701ad79e0474e9a78c45f880a0e51dc845a84f066bf322d12b9317193f8561e96a33c4e702a8cb51f683bcb54e31b2670a98d793068014b5d53d991a35f5196a3ed0bcba6a685317c53d8b82a685e5af8a679cdf29b693051231dc1c6364ce1531af260d00404c11f72bb36d84fa6ba6e8332bf05ff0a46e2a5d941d5278a6bb2a81f49e0ab2eeaeb1387acc4999160668a6df4c2d794ae6980f0c9946cf88a99956d28100c8f78571140b49629ad1b0ccac9b1148a65d55d63a4de249d611824532eaaeb1526f86b782aac5f6512a1562fe95e118814a6cad683266a86e8d5c3b34a3ee8c4c284136736de609ef14e80518f293058cde3983e5428a8116ca7d34c5e9fa0d9ced4bb92f49974c525a140b4b536357c1a2164e04ef746a86e8d5c3b34a3ee8c4c015337cb4dc6c14adc5f996c0b95a502910ca02d947a688959f745782cf273c76e00105c9be6654973953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c4a62d3dfa05f50b6db6c291728f2d969a0712f62be0d610a3696796cb4d8a6da2a440814a6cad683266b47aaa143bf8b5b56852ca85b6db60e844c284136736de609ef14e80518f293058cde3983e5428a8116ca7d34c5e9fa0d9ced4bb92f79d0b96013bdd1ad1eaa850efe2d6d5a14b2a16db6d83a1130054cdf2d371b052bf14a67902e56940a443280b651e9a22567dd15e0b3c9cf1db800082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_6 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 6660000001) : False := by
  refine byStream h miss 29 0x1c8e472391c4b58de85c9ea4b54f48137ba7882e4df332a4aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf09df47838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210ac7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba421f963f2d0f18b45190bf09df47838374862d6dd210dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b815d3434b1f96878c5a28c85f84efa3c1c1ba4096b3e904574ac28a961454aca593e4b3cee0b8e6b0189e87fe8a872b035ec2ee8eb03b40c6562e6c3a0984c26308b1f96878c5a28c85f84efa3c1c1ba43169c24f321e9c069b2dae077f1ba4316b6e9086e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca5973169a30626a153970e9199fc65747985163d36d8b635eef60c16afc617ac3d22ba53b17bee9a6eb681c8d10dcca6f8e94666b4c2894db1dd403dbd497b2286a6bb29a1212ce2365e6dbc1a1272ca30fc65785297b130cf7e27a9beb4e807d504816ebc2b266fda5e22780ed031958b9b0e8261702ba6870926ca6ab29aaca6ab69cb22a6dd189f4f850555066fc552a3fd51322a6d1418bacc86972fa2aaac677bd6200ac96d98d878b34d2e5f4391704e454d128322a6d141e152fea08cb2b98a4677bd6200be8a98a98a98e98fb15728b80d63f2d0f18b45190bb0aa5c46b653aeaa218b4550c9d62e10c7e29838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374812d63d214dd097e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741702ba6877b16d37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1dfc5f531563f2d0f18b45190b74eb2ca4431f8a60e0dd218b4e127990f4e034d96d703bf8dd204b59f4822ba561454b0a2a585152b29327596541e2fa2677cc05e933c15da9b2bba868bf9686b3ec8738bec21f1fb90bea1e45b94b78524776bea0d2c9491b2aa6097a18af35f8a91237d4fd07b8e95354e044bc8c5c6229aefa683bc49f139de74f0d1a66e35dce151d2e6abc08a80c1ba8e1ab4af1fbe4cb69b7c7810801f5d7607c26cb7db6c3e99d5578eb6ca85e0671d3556cb69b6c5d45a5cad96d38d8b20c1c43d316afa0170818faee16dc4d8a71e59a6fb515146a04637fc22f60a338af3e103213b4770e826130984c31e147e6988cad09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a55949f3d12573e2d9c0726b640a86c501dca8f0f59274fc8a8188bd31d874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741702ba686be58fcb43c62d14642da3f4acc372845649d0f2360e0dd218b4e1481572a8a29585152b293e7a27d28e89705436280ee54787ac93a7e4540c45e98ec3a0984c2e027d70041726f999525be527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d6dd210ac7e5a1e3168a3217e1316ee0706e90c5adba421f963f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0d2c7e5a1e096b3e904574ac28a9594b33d7cccecac4a59d25a3d447a14c7e98c7ae22171e72b4656a6baef6028c43db275d65e1967fc8887a735402681ec98a9d07413098c22c7e5a1e3168a3217e1316ee0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6870926ca6ab29aaa87556d419a7153e2f155f39b7321b7c59e763367761094e8f9c8208d171b7e0c5c18b8ca469580b5978d7b1c8236d425393ab207cf8f8d171b7e0c5c19989171588fb773b1e590fd1e0863a1382fa2a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b58f48537425f86e849e643d380d365b5c0efd0d5a1880ae9a1dec5b4dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc5f531563f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d7b0eaeabc531f4d1dda798a8e56188bb4c7548ce44bd09ea4cf8478c4fbb3c46f5b47b69b60159947046faaba21b6cae8885589175c8d6ce6dbc867fbc7a8ec405a11eb1d5e3b00c2681ec98a9d074130984c31e147e6988cad09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba686be58fcb43c62d3852055caa28a5594b33d76e9a69be83eba67baba296e32d1562889533285414392097e2b90f8cb52ac8465287241a48509a07b262a741d04c2e027d700082e4df332a4b88c753881c8e25ac6f42e4e515137277884ab2bb027ce8a1ca92d53d207f2716760a179b6f058fcb43c62d14642e23f487e0e0dd218b5b74842b1f96878c5adba421f963da26e51518ce8b8a14f4888e541354c2d0910d3cc87a70574d0d227a4a22115d2aca4b99bf589a99b0540c47678ec3a098c22c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1c249b29aad74ce62581d53568669c5667c54cf757416ca4db68695d863fd23f2b9e0532babb32946d384d72327a25155a04ea8a2d65c326298c08fcc378b4f46844516b2e2128c66eb8d66a45e449e2f10ca6fa9fa11efa48bc8d48e2bbc41cf5950387c1e8d708e8936d1df2da805acd32e36cc1d09b96e1f732a848978b4622b46398265ce299c40ba8ed0c6a78a43c1d8044eda432e30f1a7698aead03978cd84d52561c2ba4675743de7141380a200b91bc5379260a8c9d0b3858d324b39647ed94a274676f535df15088e82f948899d62c125948fcae781e49570f0a005d046cf6db6c658949930742c64d709c553daa2a0562e42741d172c29d9111cf652d9aa208b1fb94dfaa8853f1f36c66a89d42aa42e13e593232742ce18f8f1cbe52000a86c2db8ee154f5850dca4ac0be8a98e98fb15728b80d63f2d0f18b45190b88fd21f838374812d63d214dd097e1a7990f4e0ae9a1dec5b4dd093cc87a701a6cb6b81dfc5f531563f2d0f04b59f4822ba561454aca4b99bf589a99b0540c47678ec3a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8a13b3c760415722ca44c47678ec3a0b809f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d6dd210ac7e5a1e316b6e9087e58fb8fcf12cd975f0265537d77d1965094d447968ad8f79cd00c8880d9dab070b424434f321e9c15d343489e928884574ab29667af932a2ca129a84a5cf4c644405ad21d4d2e4947e56662c347df2b4ea13d4450b817222f265b49f61428448e3d4846609511ca0417a1340f64c54e83a098c22c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1c249b29aaa87556d419a7150b365d7c1cbca1ed43f02be2acdce5a3c838e14be8f950fca870afa1c9432758a4bd521c66e67d3441a86c72fa080e414ba234995f53bcb79fbf258c8f58972b85046b04b74d52b2a2d1614a089f92991dda3383395244a03bb28f68efa174266fa69bb15b66b0e554daa2ba1185ff8832fbe3194c7e2a3c9c0a64a1aecba842487a72186bb2ea104111eb2e98ab0c11d1e3306f28a8663e4cd436397d046139660592e001062cd38c77602de513e9aefaa868be6a4b541314d7706cc50c6a564a45e3e6855a4ba2766946583c13a181b2207c7cbc52f8ab373968f20e3852fa3e543f2a1c2be872f0b59426ab6a16714ba234995517e9b8d662f6c42fbea138592e00106e5cd5781382fa2a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd204b58f48537425f869e643d382ba6877b16d37424f321e9c069b2dae077f17d4c558fcb43c12d67d208ae9585152b29667afb629239a6f71334816b4c5f8b9e17a1340f64c54e83a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8bb2614640415722ca44f64c54e83a0b809f5c0004 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree7_7 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^10 = 8020000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem height7 (t : ℕ)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^7*t)^k)) : False := by
  have h : (1+10^7*t)%10^10 = 1+10^7*(t%1000) := by
    have u : 1+10^7*t ≡ 1+10^7*(t%1000) [MOD 10^10] :=
      ((Nat.mod_modEq t 1000).symm.mul_left' (10^7)).add_left 1
    exact Eq.trans u (Nat.mod_eq_of_lt (by omega))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at h; exact tree7_0 miss h
  · rw [h1] at h; exact tree7_1 miss h
  · rw [h2] at h; exact tree7_2 miss h
  · rw [h3] at h; exact tree7_3 miss h
  · rw [h4] at h; exact tree7_4 miss h
  · rw [h5] at h; exact tree7_5 miss h
  · rw [h6] at h; exact tree7_6 miss h
  · rw [h7] at h; exact tree7_7 miss h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_0 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 200000001) : False := by
  refine byStream h miss 37 0x17118ea710391c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408f75934c9785920ea2aeaec0992bc26f09f3994f18aed10d52e8b995380899e8c7fbe5e722c2914028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c6d684128f6536c488ab2bb4165e3e2c7e00082e4df332a4b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408f75934c9785920ea2aeaec0992bc26f09f3994f18aed10d52e8b995380899e8c7fbe5e722c2914028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c6d684128f6536c488ab2bb4165e3e2c7e000105c9ca2a26e4ef1095657604f9d1439c463a9c40e472399475488b9324f7ca666f1cc2d105c9ca2a26e4ef1095657604f9d1439ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d4553272b4f96e53d22c099ae3a6aec05cc02b99e532e3604ab381145ae8ca3645bc9b62847bbc9aeca42c907515757604c95e13784f9571365af02bab91b3230888994f932bc65d5e21edc5f8113349951491752a5177a23bc3427b7915de8a02f95748e80b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee0664553272b4f92a64593c099a33acbac05cc02b99e532e3604eb381145ae8ca3645bc9b6304636b420947b29b62445595da0b2f1f163f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c224dccbb73e9869728d0cb8a2a9ad3ae8cb1996989a53b6aa347d94bda8fd7b9c9aeaac73634940879cb6da6c4e4d755e0ad19e9365f6e3626e74d54610e5306e731d4f3a96479a521bc38f87a8dbb1f3eae05ab65b7dbc00e468e6252a6f51ca1964e98ef02e0774ce64ec9db95a03943cb88d3c3f0159d6b09894a9bd472864ae044ce89bdc3121065ed16112d2e4d2bf37e021edc5f81133499515d1ea9329b2309b4343f6e8cea68c3fb9f76e7d30d2e51a197145d35575a19e313d5a1c8d1cc4a24c7f59042929d714d4e5e833a1c74cc85c0ee99cc9f19dd5096943977f20cf48ca83354a8abeb58298a33344318a08bee7662c7e651856699861ccd6ca6dbec6417b2865690ef8e661d99934520116319de10f2a6b4dba0488f51a28230a5510568b18d6f286f8789537282c12c1e2ab2d3a6a01027c78ba549f29caefe48007a317a6eaada1074d54d28773b3163f328c2b34cc50e3fa642f650cad21d11c73ac887130e2e079b35d29d02766537555d10d95db41f1622c3dd90d0556ba33b26128fb4ae5451525534ac185aba815f426f8f541166c2e62b42fb375d751a79c175758cdf28c4a13c9a1d28c294810a4fa45b4db61608a1d997128fc591546518aae28665e7535d2019d270f32ff294f6317d9d0546519ea4ceca4c599f46340209408a82b438a44b4b93ccbf4a53d8c5f6741519467a933b2931667d18d00825021d1c0df0f12a6e50582583c5565a74d40207f8f74217f16742566b94d36d86625295678ca524a5f8db81f34c329055692dca59186231835135ad58681315d583fb961cac3ab8ad15948cf59f5534852515d378990d4156ee52c8c3118c1a89ad6ac34098acac1d7d4d0ae228ec59c8f619ea1c627a72919eb3eaa690b4a0bfbf110022a0af0e2d1549d4c30f98a15343e6cb8b37024c989eb033b16723d88616fc4d8ea4021d1c0df1d3e5a4db40380c40a9fa271b8cb6f6f96936d005accacbf58160c2b38960d795969d35019702720440aceb584c4a24c7f59042929d714d4e5e832570226744dee1848867f48d2f471a3db5962b3d561c12b3e4e30a651263fac821494eb8a6a72f41bc5239227b8b18d75c827c78947cab784dc4bab782c650801e8c5e9baab6842f71631aeb907f8f74217f1674256e8f9d6ed92595a70caed1a6aae9fbbab0a215c1cabe5c6db80b6d1a6aba8aac179575748fb0027203432e08e600efc02dd8b534280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b6304636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b62847bbc9aeca42c907515757604c95e13784f9571365af02bab91b3230887978feb027be5a6cb42550f852bdc2b12d68589e185365b69be0e4e14793ef3932e279c0c4488d1f0caf665c42b780a3a73e16619dc6897295654b035fd4e51a30d5a111a0a73d1de27b85de30ada109e081a4a4725c42cb99710e457d0d9a390131b461abd31d65a3337e308f299ecd29c44249ce3930d14d42fc7ada23935bac7a79f40446c6afa10984211a372a07c94d131ae602e22ca272f117a2f300388d25072cb50a2a6a478403fe2dba54a6cbad6393e33b4ef61ce4cb89e703112c324869cd73abc3e84102e126b7055d6560b2395f544f3d169233a46585537a2a2ee978b6f29c4f66369a69263ef4416a0c7d10e05063fccab38d8f110f7932f16de5388b494f31fe4415a31e28ed293a73a9a8ca4b8e1e2ca4f9d99caf394c0bee09da4a2ec443653eda63862114d36931f7a20b51528c17142668eec0c83a0c29ccd3431e8bb276e568117cf2fa34f096e06e6bfcac130fd0d12b73bcf9308946b24d35524c65e982d4665547f69aa2039dbf10caf665c42b783e10dc020ea87c295ee15896b42c4f0c34a2f953410ab8a85c511829d1dfb885ad3965584d30d615c9b3126620289daf4a7de504172a6e56a614073b7e2195eccb8856f01474e7c4517ca9a0455c722b368c4978844c53a3bf710b5a72ca849ae9bc2b936736d340513b5e94fbca081254dcad4c240ef0bd41eb170a2e34425b7432a5c28b8d1115909891ad081f4208170935b82aeb6b09b28b699149ca4242b4e37c38f2a1fd4127c82b8a8f5491c933a0c5bfcc2b431e8baa724ce8117cf3093a9e73f48ec25b81b9af72b0ec293808ced596154de8a8bba5625ad0b13d289856f0381418ff32ace363c443de4cac4b5a1622d0a2d169b29af130cf35de7a3a35cc18d496e872e347411d960a42d709eff4bebd35d7531bb1041523552cabaf3ebb2b46eaafa52bdb2d36da0559b9672a6bbefa1320fb1ad467114e2e98a2aa181c22d7679eef3e3b2c14892f09c8893123297e5f7955dd5a37557d295ed969b6d02acdcb39d34a339cfb1cb2a96aaba1b745e147c89861049917d8cd30a34509907d8d6a3388a7174c51550c061805c49a2df4da064b936537e260bebedc147394df0dcc62253cc7e91e0320e830a7334d0c7a2ea9c933a045f3cc24ea79cfd23b096e06e6bfcac130fd0d12b73bcf9308946aa522d431429ae5b09e8d15e2c880d63093e744d69940e2024cf87af196a2a7c28d8d51957cc97b881c0d40f3da30369880e76fc432bd99710ade0f843701c088844b4b9e8c7fac66f1cc2d021edc5f81133499515d1eab26992f09b4343f6ecc28f652f059da0ffc6b5d63378e61580b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc00000ee231d4e2072391c8e651d5222e4c93df2999bc730b441726f999527f669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a45488650231d64d325e168423dc26d95d216483a8ababb0264af09bc27ce47328ea9117272889974c6aefe43b231668c669395b1c0a155196f2598cede1ecb8ba28b51905c48f80882bb2909d8319ce523d59f65370a8972fbd96db2d804c9cf28fa8a853dd28295eb875f0dc014d205a74df74d45ed054af09c595d145a8c82e247c0431992569b2057cd783b8027899f7283dd0e0c349ca98e0ee27c347a0ea123e8194d5736836998db71838e3c990e5609ce701ab24623944f5097ad72caf2b34d3df1c027de576118cd272b638142aa32de6730cf9f15d9484ec18ce7291ea49aefb8546136ca6b14dee026167a2ec433296ea238f4f607a4d96d76d88d04877004f133ee507ba1c186939531c1dc4f8ac9aebac23d1d59555570ee34107505312a46504e9aadb90883c52909523287850fcbce458645b4af58ba899515c7d3d35d94d040eb98f4d282e484a919413a6aaaf409c5d44ca8ae3e9e9aeca68c0014028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c75934c9785a108c6d684128f6536c488ab2bb4165e3e2c7e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4553323e759c0ae6e16dc4f812ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb8544fe8d5c154cc8f9d6702b9a152339925ce04afe85bcaaecb03f71365afa3be73500e8b22ae45411c00ee553323e759c0ae6e16dc4f813cce0a8a48ba8a2d7451853f105ccfd98c51de1a13dbc8b46628e22e49187170b4604fcc163be67610168a27153427124ee8a631d5dc8cf916c1f5d77f3128515099599b8ec845cebe2dfd140e02cb29339aaeb05630ada104a7094599b83161a287a84caccdc7789e8a64d4b1a0b2180bfd414e668d949cfdb7c31264953778ed22c8095a017c5bfa281c07acf7299ca92efbdf055332b1e19a64d531a1326250a0b929e90ab2b44954ec981910635558304e6d0f499254dde3b48b20256807bf4a18b95114cb53a8818d151826225a7096e2ea15d69e007c4295ec6a88caf4d55d3446d12553326017208e04ec40956537bf57253d215656892a9d9303220c6b93a22de3e9aebae8cb5e57aa1f3c5d84989c40b4143dc21f050e3a9933019f2c026a1a383e605c910b47e28ee1a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d14614fc40d0d385b713e0144c8b7e43ac9aebac7b49aefb8734944aeb9614642dcea8a356f4755b451ebee4e50b638c7b7d7b4bb6aa8738e2a168c1bd2ddc9d057d09c493ba298c7575c2fe8b107d75d94bf197009a868e0ec81fce9729ae087cd0f600000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee0664553323e759c0ae6e16dc4f813ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e57919a49d49a79acf5aea858f025138a23b6e786bf32a897e3251262c7039cd0d793bc3dc10033dc3e38bd0207dd2af5bde5d35542c2eeaa907e3616ac0b3a537aaa09a79acf5aea858f025138a23f8543118eb32eba20aca4a74e45ecce9f67016a1450d9ce2701281e47cd33c195da90e4a768445d2d133d35df4d08688bc2128ccd03376e61289e1afccaa25f8c94498b1c0e73435e4ef0f70400ff2728531dc3e38bd0005bb0516ba328c8af9364ef0cd84191af230875a31c4f1de6bb09c1c8f651443acbbabac764fb0f9427ce5095657508f9caa2eca6714976d5508678ec20e637000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e455c4d96bc09eae46cc8c20c1726498794d082e4e51132e98d5dda46d47ea0a4574b441726ab29169d5d948459d3f4e0f7935df70a912d2e783518f2d08a51f9a7d0b11d657606e1ded26fb2b126c01dcd4634b422799c1515d1ead26fb2b09b4343f6f0f6a4ec3ee52d16b70557faa02dd828b5d1946457c9b277866c20c8d791843ad18e2aced14d84e0e47b28a21d65dd5d63b27d87ca13e72b49aacac4ece3d7dc6e000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4613147912a27d4084ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e4722ae26cb5e04f572366461060b9324c3ca6841726f999526f26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727d7ce797c432a3c52db24175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2abc52db2417543f08dc0020b939444cba635777118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc003b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc0000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06645a3315ab85b70f604eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8c27a8f22544da810463b49becac2d0846384db2ba42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e472391c8e50f852bdc2dff1c0b849adc14b53d0b933296935b830dc8f105c9be665496cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a460020b937ccca92e73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800105c9be665497118ea710391ca1f0a57b85bfe38170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46000082e4e51132e98d5ddc463a9c40e472391ca1f0a57c64a8665018e630a663e5e5e5c1931b3a208b8ca51bc8274d535c867ce553a6aa6e43d1421205c24d6e0a5a9e85c9994b49adc186e47882e4df332a4b65a6d3e252d16b707437d963189f715d8ef145ee883e1529fca9f550325433280c7f187331f2f2f2e19098280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9ca2a26e4ef1095657604f9d1439c463a9c40e47287c295f1130adba0639b73b993d65dd1d23380a9191205c24d6e0a5a9e85c9ca2a26e4ef1095657604f9d1439b2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94ae7c5f641130adba063fb738a919130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52b9f17d9044c2b6e818fedce2a4644c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b01144969180003b88c753881c8e47287c295f0a3195a10639992bc32f1205c24d6e0a5a9e85c9994b49adc186e47882e4e515137277884ab2bb027ce8a1ce73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600077118ea710391ca1f0a57c28c6568418e664af0cbc48170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800ee73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600000280518f293058cde3981463294e1148f6d36c5e9fa0b467c6c2d580ace179c6d86118e92e9be10b42118e126caef0b42118e126caef0b42118e126caef0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_1 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 16600000001) : False := by
  refine byStream h miss 29 0x5f332a4b88c753881c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e316b6e908563fd28fb915da8b8442d0910fc69b2dae068b29799a18458ff4a3ee4576a2e110b424434f321e9c15d34384936e329aab0cddceb92d473326aa3e351c0c228b5d11732bb71317d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca599271eae0576a9d9cf706902794678a8e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae0082e4e515137277884ab2bb027ce8a1ce231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1f09ea13d4afa1ea41684887e34d96d7034594bccd0c22c7c27a84f52be87a905a1221a7990f4e0ae9a1c249b5995556866bc63df4809e896e9baa47368ea2ea10b196a36d0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652c99cd36d8ece463454b0baabbc28943ea73203506c30f67d65b85bf1360fa6ab452f54153b27b40a1fd38b81ca6e1585e6294c4338098ea2654571f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7c27a84f52be87a905a1221f8d365b5c0d1652f334308b1f09ea13d4afa1ea416848869e643d382ba6870926d665555a19af18f7d2027a25ba6eaca657f938cb51b6802e731c072891cda3a8b90ba842c65a8db42fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b264d5d131298ae5385e73ac0a4499695ebaa83cae5c5413fca5845dfa932baef1102546245035df80bd2f1990572faa9f0143da94a06c4cbe9b4c578aedd30f4e945fc982526cb6df6c3e838b9101975710ce0a63a899515c7d2026384d513a87d102d64e205a3943ca1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c00077118ea710391c8e25ac6f42e4f525aa7a409bdd3c4172728a89b93bc425595d813e7450e6f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7bf4a54d573e83d1507fb79ae484a91941521931e389eb265d37d75d117a8cad99115e4690c5a2cf45246749ebcda5ab4029aacbbeaa42dc4486dd008eb5fc8159d8b03d23346e18bf2f769c0cf4e9b2a5a84919d27a936fbe14bccd0ac029aacbbeaa42dc44843b898175e9b534d2ad2d50cdf40252e72a207d057474d355f421b981767cc778232a9aad7d0724ee17194a379053258b5f464001684887e34d96d7034594bccd0c22c7bf4a54d573e83d1507fb79ae484a91941521931e389eb265d35d75d1154522ca9cbb2eab1d1e5580cf25984ed1fcc2f871ae2562ca80ab9fb029c9c514a1e5824e6302a22a965505fc5765f66329e859cdb20eae7cc49d584e2f1d23790652ec2b5d4013e280af2070d24f8d6e6b9d1cfcc4e25139b2f7054ec7991623c5276c87925529918ceb5a4ee6fce560c4fef43f4a81d18deefa818d520a7efb0195d5105d0a15810617c5047b8b22207d057474d355f421b981767cc778232a9aad7d0724ee17194a379053258b5f4640016848869e643d382ba6870926df4d2f43419592a33d415d419a498d7d18e538c951b282988a697a1c5e3e3a69aafa30a396d951bea029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d64cf8f1c4f5a42fccbb08a44a44f4d624928cd10aabb8142ab31a6aaef41985968a8d067cf0e65fc57454cfb83d3546670398dfb90ce1d80337589aabbc4f87091d557584ceaafa435c3e82ba3a69aafa1074c5b4887f02e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d7000ee231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1edf2a345508dd555ce71e291f1d355a4a474ea682ebac165087dd970a74a369291d3a9a0baeb21f942f0155058141fede5478ee54dda416ddd34d565084ea0865655d5222b3ae8f9797970bc1710531fd77389cb65169a234eeb01684887e34d96d7034594bccd0c22c7b7ca8d154237555739c78a47c74d56e2aab9c165087dd970a74a36e2aab9ee717d660554160507fb7951e3b95376905b774d35594213a821959575488aceba3e5e5e5c2f05c414c7f5dce272d945a688d3bac05a1221a7990f4e0ae9a1c249b4b37d94d06568c7d198575066966fb2aa396d18fa73029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d684c58b882e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7b689852dc237555f394eb4141fea87b50e2baf9264b6fb60325447281432259c0118ef32eae1094e118da538865475c9d82326caed05c414c7f5dce273d16ca6d8d3bac05a1221f8d365b5c0d1652f334308b1eda2614b708dd557ce53ad0507faa1ed4e8c7d6287463a4d8aab02d1050c68f900463bccbab842538463694e21951d727608c9b2bb41710531fd77389cf45b29b634eeb016848869e643d382ba6870926d2cdf6534195a31f46615d419a59becaa8e5b463e9cc0a4e0b997335e0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652ccb5a13162e20ba04d3e76bc1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c0000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_2 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 20200000001) : False := by
  refine byStream h miss 18 0x17ce8a1ce231d4e2072391c8e651d5222e4c93df2999bc730b441726f999527f66953544fe8e5c135df708725323764610d020c46faafa1d4523ea2a984f67258be552b347b6db6194846d546e31686214a96b2ebbdb039a72d5881ae8c34d9650918729381142e16acae8e666d2c228a1aeca58646a0d86f311a6219c0623f4415cda2dc7db02559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a6a71f898e2e42ed145228b42a3e65ec009aefb84392991bb230868106237d57d0ea291f51d0c84e8ccdc686172521ab51f3236012ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9a9c7e2638b90bb45148a2d0a8f997b0026bbee10e4a646ec8c21a04188df55f43a8a47d4743213a33371a185c9486ad47cc8d804ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f516d99da7182a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a6ab949429826bbee10e4a646ec8c21a04188df55f43a8a47d45f67271e60a8de504ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a6ab949429826bbee10e4a646ec8c21a04188df55f43a8a47d45f67271e60a8de504ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_3 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 40200000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_4 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 50200000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_5 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 60200000001) : False := by
  refine byStream h miss 18 0x1c8e472391c8e651d5222e4c93df2999bc730b441726f999527f6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e78bd311852f1562de72b3662310294d95ad064cd50dd1ab8766947dd189850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725e9329a54f5462c9c09dee8d50dd1ab8766947dd189802a66f969b8d8295b8bf32d8172b4a052219405b28f4d112b3ee8af059e4e78edc0020b937ccca92e72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e78bd31298b537e8169286b866b1fc2cbd8950ab17f4af08c40a53656b41933543746ae1d9a51f7462614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97a4cba62d4dfa05a4a1b2cbd8d10b270277ba3543746ae1d9a51f7462600a99be5a6e360a56e2fccb605cad28148865016ca3d3444acfba2bc167939e3b7000105c9be665497118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894651b252b33b93b3265752a7c55480a8bbb05e1162e0902fb663edc6148e1e915568a89d365b7db61010294d95ad064cd68f5542877995f48a8a596cc7db8c1d089850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725ef3a172c0277ba35a3d550a1de657d22a2965b31f6e307422600a99be5a6e360a57e294cf205cad28148865016ca3d3444acfba2bc167939e3b7000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894c5a7bf40bea16db6d852227ac8c4cceb764625998fd307f4a529da41a1d792b32be5e9c9c1a3fc4650a50539d5dcf5ab4800795a13372e70c84a2221453355b7d1522040a53656b419335a3d550a1dfc5adab4296542db6db07422614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97bce85cb009dee8d68f5542877f16b6ad0a5950b6db6c1d089802a66f969b8d8295f8a533c8172b4a052219405b28f4d112b3ee8af059e4e78edc000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_6 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 66600000001) : False := by
  refine byStream h miss 30 0x72391c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba4316b6e908563f2d0f18b45190bf09df47838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210fcb1f96878c5a28c85f84efa3c1c1ba43169c24f321e9c069b2dae077f1ba4316b6e9086e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca593254e79463990ec82e39ac0627a1fd52fd2fa31f0ae9035e32ecaeb03b40c6562e6c3a0985c0ae9a1a58fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd204b59f4822ba561454b0a2a585152b2964f92cf3b82e39ac0627a1ffa2a1cac0d7b0bba3ac0ed031958b9b0e826130984c61163f2d0f18b45190bf09df47838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b2e62d3460c4d42a72d168aca093e47e3156a3133bf32d36fb0240b75e159236b3156a3194a844f01da0632b17361d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0ae9a1df963f2d0f18b45190bf09df47838374862d3852055caa28a561454aca5973169a30626a153968b4565049f2311de27a099df996f26d81205baf0ac91be154989845dd4e9a1f02728ca5422780ed031958b9b0e826130b815d34384936535594d56535594d56d396454dba313e9f0a0aaa0cdf8aa547faa26454da283175990d2e5f455558cef7ac401592db31b0f1669a5cbe8722e09c8a9a2506454da283c2a5fd41196573148cef7ac4017d1531531531531d31f62ae51701ac7e5a1e3168a32176154b88decd79b9c64eb170863f14c1c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba43169c27427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1dfc6e9025ac7a429ba12fc37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652a8c86a25e46d32d275f7561cac4c1c09a28c6d7074c9ee3153e2a831f5fe2b124ac715825b5465ecd6106563c94ddcc2081909da3b874130b815d343bd8b69ba13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab295f0aa7c4c18d5d18c8f71537155eca8063ebb25154e929d01df840c84ed1dc3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b815d343bf8bea62ac7e5a1e3168a3216e9d65948863f14c1c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4096b3e904574ac28a961454b0a2a585152b29327596541e2d3391a6a668894e4bc5a78fd19f8629a2f95210f18448522fa51407c2f81017a4cf0576a6caeea1a2fe5a168df5434774de55d7a40cf1911fc4a48be945063d305c2d12db658cf1fa33f0c5345f2a421e3488385c2063ebb85b713629c796a9ad34742f1fa6655f0aa9d355a8f35445fc5150deb4b0fd194c310b225fd030b2e6e4117e2616cc1463634718d62317c17096e36c3561d4b9923018cc5292afbf130b660ac0209bad6e1b19f9d38b6b1153c2cba800c65584f7897317e04889aaa304647f235667a160388ba828ce2bcf840c84ed1dc3a0984c261309863c28fcd31195a13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab293e7a25c2695a534ceca6db6c5b4105436280ee54787ac93a7e4540c45e98ec3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b815d343bf2c7e5a1e3168a3216d1fa5661b9422b24e8791b0706e90c5a70a40ab954514ac28a95949f3d12e134ace9b7950dc8ec73da641b39b6f319c46ca9f83a0a0ae3c7e8913d2678311b2a7e0c1955fca8a082a1b140772a3c3d649d3f22a0622f4c761d04c261703c37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a298bd31d81055c8b2913117a63b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a2956527cf45c2f16d32d894fa5eaaca0f2f439c73107eb8b973f0111a70536576d05e689fd6defa5eaada098d4300e703e2bc1dca8f0f59274fc8a8188bd31d874130b815d3435f2c7e5a1e3168a3216d1fa5661b9422b24e8791b0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a70a40ab954514ac28a961454aca4f9e89909fa964150d8a03b951e1eb24e9f91503117a63b0e826130985c04fae0082e4df332a4b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5adba42158fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b74843f2c7e5a1e3168a3217e1316ee0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba686963f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d7cccd8a99ab0b461ea3213aaa0c43daa5f56260f29a30c5310622ec5112a6650b478c1ad99db718274e722ca3214dc0cfba16f4338f3ae6555ca043f36544da8257822a45d414c7e9939ecc28a8429a12f44704e81d594d53370974a8ab50685914df627421c681ac5a78a276cf9c105d809a07b262a741d04c261318458fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b748437427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f331547b96dc0c2932fa4db09110f751efd34faa7314af204537045a7d4d0bbe4a8009a07b262a741d04c2e0574d0e124d94d56535594d5543aab6a0cd38a9f154a8fe544c8a9b45062e0c5c65234ac05acec537ca411b6a129c9d5903e7c7cc8a9b45062e0cccc8a9a150431d09c17d1531531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e9025ac7a429ba12fc37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0ef62da6e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8bea62ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e9025acfa4115d2b0a2a585152c28a9594b33d764eb2ca8531f5b630b7117b2ab02414dbf38f4e28c47d68579a0c2681ec98a9d074130984c2618f0a3f34c465684e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebb54d695b41f6d25cbed1142b289e06b2699aa1d36636dc60ee62d4c2c99de26786c65a789a7b2b599605529d9541cce73cf581ac39d152ca37d09e832303c66d94c3aa59a6ca10397aea10b8a69c460441885ce4e2d16dbed82b111b80eeb9be9a655398a5790211461654a4948be80accaea8c2a137857194a43d0a1340f64c54e83a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d3435f2c7e5a1e3168a3217e1316ee0706e90c5a70a40ab954514ac28a9594b33d76a9ad2b683eda4b97da0f3fb70968b6d76c128bd5198664152a6a031f85e71bc3c2f39a60a5a6fa53a01ee410b8d1df23a5354cfa023701dd735a2a18f4530f11529aa67d00a22ec5f51117627585426f0ae329487a142681ec98a9d074130985c04fae00105c9be665497118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5a28c85c47e90fc1c1ba43169c24f321e9c069b2dae077f1ba4316b6e908563f2d0f18b45190b88fd21f838374862d6dd210fcb1f96878c5adba421ba127990f4e034d96d703bf435686202ba686963f2d0f04b59f4822ba561454aca4b99bfacfbeab09c93f90150311d9e3b0e8261318458fcb43c62d14642e23f487e0e0dd218b5b748437427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0574d0e124d94d565355aa979567085677ac0ea9ab4334e2972d94fb68848c2b18d70d4054c8b3f9a4665bce362a822ccaf555417d56a0654c8b3b984f50bc8113283167af9784e49fc80e85909599eb02b150e65bce360a83f2a6459dcc22e504ac9e8b3cca6bba1a0fc553e7a6ab6c42a6ccedb8c40ef1a912bf09c93f9006c31e9290b1dd146086bccb79b6c434f45c84f50a38217817d1531531d31f62ae51701ac7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e9025ac7a429ba12fc37424f321e9c069b2dae077e86ad0c40574d0ef62da6e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe2fa98ab1f96878c5a28c85c47e90fc1c1ba4096b3e904574ac28a961454aca4b99bfacfbeab39d8f590150311d9e3b0e8261309863c28fcd31195a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741703c37424f321e9c069b2dae077e86ad0c40574d0d7cb1f96878c5a70a40ab954514ab292e66feb3efaaaa745613932d20f8150311d9e3b0e82617013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba42158fcb43c62d14642fc262ddc0e0dd218b5b74843f2c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1a58fcb43c12d67d208ae9585152b29667af9d33baa607a991721d295e3aa89ee632f3b2db68b05f3f4f3150b2cb65b6c2de9ba9a98bc299fa56aeaa10b81c5bf882bcf0adf22a98fd318e8928c2505110b9c53d084c45406e84d03d93153a0e8261318458fcb43c62d14642fc262ddc0e0dd218b5b748437427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0e124d94d56535550eaada8334e2a565b31f66214d770c5428bdd194d53388418b83171928aec950c7bb3e76e40a70a3978405551b4d7702f96cc7d988187262aaec099cd16a18d174d9656ca6d44c41188b741645bcb422640f87150a2f7465354ce21062e0d4f9322d239aff3a54519cba998cb81948d9a964e95216a4b90e4bf4b8cb527c835dc392ccb594485e6c2a22d414dd58662591d1ada0290e8484af21601574890c4cb9960fcc8aaaa100dc09c17d1531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e9025ac7a429ba12fc37424f321e9c069b2dae077e86ad0c40574d0ef62da6e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba4096b3e904574ac28a961454aca599ebe54d95d30d6e26c9d3a257cca07660508cb99b41ea6a5545575a60ce9e2b3d3f1a30b2b106e84d03d93153a0e8261309863c28fcd31195a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0d7cb1f96878c5a70a40ab954514ab29667afbe33a3da5350a239e66a8556bb47785328afb90544d8eab2ebaeb11047cce184b508fb137347733eed400c49de5d75d4221f188bbcbaeba8481838c84f712224349755578ee29c5846a3471d355f5a00c5f744af9941304ad517aa929aa6690c194344cd15c67a8cf8528e2a10333d0ef23c4758207a9a98ce53ef0a45c54208e64add941e591ddf459ea1e1e62515c65b8db617a1ba1340f64c54e83a0985c04fae00020b937ccca92e231d4e2072391c4b58de85c9ea4b54f48137ba7882e4e515137277884ab2bb027ce8a1cdf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5a28c85c47e90fc1c1ba4316b6e908563f2d0f18b5b74843f2c7b44dca2a319d1717316f221ca826a985a1221a7990f4e0ae9a1a44f4944422ba559497337eb1353360a8188ecf1d8741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d343849365355ae99cc4b03aa6ad0cd38a4cbcb155938c472887e4c8ca85ce5981707e8168d535a54d00afa354795d2a5b550e9bd994d56dc8233e49979b2f0686f16c2da7b775429a0172487b53643c261f14af8766fd184a8f03127a21012972a567d35554d6a53404d611e42e82367b6db632c4a4c983a16326b84e3d18fa1502b17213a0e8b8a98b5910e7d397ef210458f3e18ecd203175cae7b443452cbe356db20908827cb27ea57d9a4214e9bd994d56dc8233e49979b2f0686f16c2da7b77542da1c2d99ac2b034f2400543598fd730aa7ac286e525605f454c74c7d8ab945c06b1f96878c5a28c85c47e90fc1c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a56525ccdfac4d4cd82a0623b3c761d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c54509d9e3b020ab916522623b3c761d05c04fae001dc463a9c40e4712d637a172728a89b93bc425595d813e7450e5496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5adba42158fcb43c62d6dd210fcb1f71f9e2d18a4f10e16848869e643d382ba686913d251108ae95652ccf5f53a1cb46905ab882681ec98a9d0741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d34384936535550eaada8334e2a3c63df4809e99790c5bf0a766689672dcb99670455168f8e638568bb13b827583aac75326afc1d3ee146c5082319f671035a3ebbaca6a9eba02efe0944997936f008cbc9a69643ea6262c5c40331c6779ca29134a0508cdf0aa45f51bc9a6964388d407411cbc10131ae543da20e881de1ba816b26abee1318fd5384635343196e1f906a63c14a27509283e527a25e4253a1cb469052b882705f454c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a5652ccf5f53a1cb46905ab882681ec98a9d0741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151764c28c8082ae459489ec98a9d07417013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5adba42158fcb43c62d6dd210fcb1f71f9e259becaa84cf8a9c422a134d37434344949da88ec951f29b2d308ead2541ca098c972700d79b757505df3bfab7081b3b560e16848869e643d382ba686913d251108ae95652ccf5f267c54e211baf36eaea0bbe77f56e102d684c58b882f42681ec98a9d0741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d34384936535550eaada8334e2a166fb2aa397ba31f466054c7f5dce20c59a718eec05bca45b69a3169621de2a7e6f029aee0d98a1ed43b8463e8cc0d9103e3e5e294c7f5dce20dcb9aaf02705f454c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a5652ccf5f3e5429a411bad2eebef0bce768e6353d243f49de086a8aaeb4c133dc7d7b2a6eb29aa58623342696ebae859ee52cca43f0d0719f754522e96ebae8b948c0a195e42ff697263a74405569a9ba50374354e658f52494caea028a49302768573f263a74402a4fb9db498e9d1002c65786aa18e0a68040b5a13162e20bd09a07b262a741d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c545d930a32020ab9165227b262a741d05c04fae00004 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree8_7 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^11 = 80200000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem height8 (t : ℕ)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^8*t)^k)) : False := by
  have h : (1+10^8*t)%10^11 = 1+10^8*(t%1000) := by
    have u : 1+10^8*t ≡ 1+10^8*(t%1000) [MOD 10^11] :=
      ((Nat.mod_modEq t 1000).symm.mul_left' (10^8)).add_left 1
    exact Eq.trans u (Nat.mod_eq_of_lt (by omega))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at h; exact tree8_0 miss h
  · rw [h1] at h; exact tree8_1 miss h
  · rw [h2] at h; exact tree8_2 miss h
  · rw [h3] at h; exact tree8_3 miss h
  · rw [h4] at h; exact tree8_4 miss h
  · rw [h5] at h; exact tree8_5 miss h
  · rw [h6] at h; exact tree8_6 miss h
  · rw [h7] at h; exact tree8_7 miss h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_8 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 2000000001) : False := by
  refine byStream h miss 25 0x17118ea710391c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108f709b657485920ea2aeaec0992bc26f09f391cca3aa445c9ca2265d31abbf90ec8c5a626347440952284d7172095163dad1b08cdd951a4533a26f31d5c7a9af63b87d70aa8ebd3b4188d9139044ca31946404d45589de17c68978a3c35386a00c9d78835604cce7291e4919d36cb6bb6c4c0da9ca4247557d609971ea6bd828f89cd4770049ee84783283283a848fa065355cda0da6636dc60e24c68e881ab4c4c68e8812a4509ae2e412a2c7b5a36119bb2a348c65f8d623a38de5df872518cad302a38d18dad1032caec09f39c6b310133f3331515aa9d8064ebc41ab026673948f384db55e2a2edaac04c38de5df81254653e738d6620454eca68e6d3cc0ee0093dd08f06506507505312a46504e9aadb90883c52909523287850fcbce458645b4af58b84d52284d7172095163dad1b08cdd951a45239b5331d2c4b9b1de96a568b6d764740ffb62794716a6a37e8c697d4461303d464b9d26534de8e68b6d34c3535475e8b839da35b815a35d55d15315462050f8528f33f6fbb1508bb5003275e20d5813339ca47aa3c9d39ce0e5ae8e2d6d819d085a70d75d744ccddbeac742d4fd2d4ad16daec8e819fbd38745475ead8099f16aed0b47a2b365e6e7c1099db8e46fa81775f287033723b35361d1aeab6739cbb307256d411dcb388a3fac44312e6c78c4a6d96d37d8f571dc0127ba11e0ca0ea1f474d355f4103ae63d34a0b9212a46504e9aaabd0271709aa4509ae2e412a2c7b5a36119bb2a348b87271e43a78e334c5b99f6391ca2d95e1a5666aa01856331aa63792a525702ac0193af106ac0999ce523d6d3167e207c3266a30a5350a8e451fca698aea04c78e33350a30db5db42d53043a549ba23b8024f7423c1941d43e8e9a6abe8c0014028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c75934c9785a108c6d684128f6536c488ab2bb4165e3e2c7e00082e4df332a4b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108f709b657485920ea2aeaec0992bc26f09f391cca3aa445c9ca2265d31abbf90ec8c59a2f969629ad1b14cac9bf53dbb3c05fef16fe4d0bea2e9aaf02aac4f194b5dd07c1664beca344372d2c535a362995937ea7b76780bfde2dfc9a17d45d355e055589e3c8f5ac87426585fa1abfa2f7a8e02200b325f651fa36d26aaab06dd6525c57e45ef51c03c2a591257c622db49b08508347a0ea123e8194d5736836998db71838e2c988b9d1b6935555832eb292e25f22f7a8e01e15937f2d778b7f2685e855604b224af8c45b693610c8f59588042739c06aca95ed3e9aab052ba368bcd27803f24cad4f7e15b48b0b3c061d3c61298c336746e847c295b4117cb4b14d68d8a6564dfa9edd9e02ff78b7f2685f5174d5781556278ca5aee83e0b325f651a21b969629ad1b14cac9bf53dbb3c05fef16fe4d0bea2e9aaf02aac4f1e47ad643a132c2fd0d5fd17bd47011005992fb28fd1b6935555836eb292e2bf22f7a8e01e152c892be3116da4d84284292eeaeb08c86ea5bd7b80fb9aa812f53df856d22c2cf01874518c8f785717a0e25be8a07358a6b46c532165cfcb5de2dfc9a17a06a83c791eb590e84cb0bf4357f45ef51c0440359841d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62ea2654571f4f4d76534103ae63d34a0b9212a46504e9aaabd027175132a2b8fa7a6bb29a3000500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231d64d325e1684231b5a104a3d94db1222acaed05978f8b1f80004172728a89b93bc425595d813e7450e7118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f5154cc8f9d6702b9b85b713e04ab381145ae8ca3645bc9b628463bc9aeca42d0847b84db2ba42c907515757604c95e13784f9c8ab89b2d7813d5c8d99184182e4e51132e98d5def26bbee1513fa3570553323e759c0ae68548ce64973812bfa16f2abb2c0fdc4d96b9114e290acfa583e097f73b1396ac8bbb50151039cf3200e8b22ae45411c00ee553323e759c0ae6e16dc4f813cce0a8a48ba8a2d7461ed447830f6644c51de1a13dbc8c25228a22e4a1ed4cb838e67ccc40722bec726ce4215d1dcba6a6ef43d353b8c6572fa9970e45887efa45286ed1656312e6c5f98b92d39ce3133d201d691362351872f08a8ca9384406c561363b70958291b15462abc82a30e5e115195270880ec6c36e76e0f301d8301c988e2a1cd714b0faaf868b6966c1fb99377208d13e32aca930a621ae7646e21810c252eba21a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d187b511e0d0d385b713e0144c8b7e43ac9aebac7b49aefb8734944aeb9614642dcea8a356f4755ee53f8e5d9c84298c7b7d748e764e7e91f3ae30aa53aeaa32e7465f8db62732c7af0a624ad0b25665bc18a314d9936530a6abab42ed0d52427234d5750ab5f07c2439124d416350000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb8199154cc8f9d6702b9b85b713e04eb381145ae8ca3645bc9b630463bc9aeca42d084636b420947b29b62445595da0b2f1f163f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef79d5d94893600ee6a31a5a113cce0a8ae8f57935d9484da1a1fb3a7172721fb5195a3a427768e1da48d64fecace258129448af97392ee22ec5f50c35c17d574d74dd43e3341a9e85e6cc546535c60535577d2d5c922db4df1423275e2085f65a5cbae8194643fa3bf656712c094b668393711a5035082b4fd19623bc6a3a63f122be5ce4bb30ac635c30d70662b12d770853b887709ae1d4c2998d300f462a6956ea2a0e9aa9a50af87101cde8efd959c4b0252d9a0e4dc2855522409f99370fcf65b6cb41566557384f71ee812fe4ce8b4d59d5d75812103d681d6567d31374d54d286885d55823a3230e59909311ca3300af6f6805bb0516ba328c8af9364ef0cd84191af230875a31c5a9da28f09c1c8f651443acbbabac764fb0f9427ce56a32ca6e075765221674ebbc37000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e5791f263467651ed666a9324083f491314881f74abd6fd92dd2a60652d5d5a0d1651ad720986ab2c6729324185be28bdd107eca161f675f33376396dda08d759d75d505ad263a5ce0799544bf19289316381ce686bc9de1ee080a888444a8e1427b8a48dd5564e661d850f54b97596b5750f5ba4a77a840051ed320fd234c6a6c45f88ba8a9d9b00e5b29b6fb09da7b94de3d411baaad1ccc3b0a19473297821a11b0f67193e20a86231d665d74415887503578e7b9ac63b6516d320986fe543e43929da11174b44cf4d77d3421a22f084a33340c7f146333c44f88bb0098282cb98389e7152c2db86b00ec64d3c80b0005bb0516ba328c8af9364ef0cd84191af230875a31c4f1de6bb09c1c8f651443acbbabac764fb0f9427ce5095657508f9cab3299ea0a1ce45a8398dc00280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b630463bc9aeca42d084636b420947b29b62445595da0b2f1f163f000003b88c753881c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108c709b657485a108f709b657485920ea2aeaec0992bc26f09f391c8e651d5222e4c93df2f979c8b0b4417272889974c6aeee72a7f540732bea911595758b8acca67a8244e68be5e725c331fc876462cd15ce55e4593f17ae4f058a669be9a3a0f2f9932b3aca5aa6e42db82267e623b44d514b56da855d4a37703e78629dfd8f8287e6537b36d0beb79caf8d041a3d075091f40ca6ab9b41b4cc6db8c1c7184c51ee84e7380d58d2d1bd208ae72af22c9f8bd72782c5334df4d1d0797cc996175d57044cecf5af886ee07cf0c53bfb1f050fcca6f66da17d6f395f1a08565dd4d6114cb69e6c73b2f33083a8298952328274d56dc8441e29484a91943c287e5e722c322da57ac5d44ca8ae3e9e9aeca682075cc7a69417242548ca09d35557a04e2ea2654571f4f4d76534600014028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c75934c9785a108c7093657785a108c6d684128f6536c488ab2bb4165e3e2c7e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4553323e759c0ae6e16dc4f812ace04516ba328d916f26d8a118ef26bb290b42118e136cae90b4211ee136cae90b241d455d5d81325784de13e72391571365af027ab91b32308305c99261e53420b939444cba63577691b51fa82915d2d105c9aaca45a75765211674fd383de4d77dc2a27f46ae0aa6647ceb3815cd0a919cc92e70257f42de5576581fb89b2d7f1d917b2d304a6f8a3c94c00745915722a08e00772a9991f3ace057370b6e27c09e670545245d4516ba2ca3cc30364a6f143929de4b4cea6aa6ba38878a3bc3427b79144c459885c933d7727c56f92606c727a6e203db2d379a0652cd93d08b59085731167a0d44f80b760a2d74651915f2799c768c883235e4610eabc9aefb81ed144ae8b28f30c06869c2db89f00a2645bf21d64d75d63da4d77dc39a4a2575cb0a3216e75451ab7a3aacbe5a6f340ca59b27a117f218f6faed929bc50a76a913a37f41b80000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb8199154cc8f9d6702b9b85b713e04eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e455c4d96bc09eae46cc8c20c1726498794d082e4e51132e98d5dda46d47ea0a4574b441726ab29169d5d948459d3f4e0f7935df70a912d2e783518f2d08a51f9a7d0b11d657606e1de12acaea126c01dcd4634b422799c1515d1ea136caef09b4343f69caf232f9a91e57251acaf508893115a22f084ab33411f59cb5b50e9943447595d80bf80350309e89103ee957addf2d379a0f9a99e5746baaea0946b2bd42224c45688bc212accd047d672d6d43a650d11d657602fe00d40ea5faa4a352f6b3535535d1c69ce68d355744f9107328b7d108f29b51125e88eb2bb017f00dd29d7551a9aa9ae8ace8a4e6788eb2bb0425595da1ce2c03a2744de811451c4a6000b760a2d74651915f26c9de19b083235e4610eb46389e3bcd76138391eca288759775758ec9f61f284f9ca12acaea11f395a4d56562b3b52f6b21114dd94792980731b8000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e4722ae26cb5e04f572366461060b9324c3ca6841726f999526f26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bda4df65624d803b9a8c696844f3382a2ba3d5a4df6561368687ede1ed49d87dca5a2d6e0aaff5405bb0516ba328c8af9364ef0cd84191af230875a31c559da29b09c1c8f651443acbbabac764fb0f9427ce5693559589d9c7afb8dc0020b939444cba635777118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bda4df65624d803b9a8c696844f3382a2ba3d5a4df6561368687ede1ed49d87dca5a2d6e0aaff5405bb0516ba328c8af9364ef0cd84191af230875a31c559da29b09c1c8f651443acbbabac764fb0f9427ce5693559589d9c7afb8dc003b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bda4df65624d803b9a8c696844f3382a2ba3d5a4df6561368687ede1ed49d87dca5a2d6e0aaff5405bb0516ba328c8af9364ef0cd84191af230875a31c559da29b09c1c8f651443acbbabac764fb0f9427ce5693559589d9c7afb8dc0000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118e126caef0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b3be87204188df55f43a8abc9aefb81f5184c51e44a89f50212ace04516ba328d916f26d8a118ef26bb290b42118e136cae90b42118e136cae90b42118e136cae90b4211ee136cae90b241d455d5d81325784de13e72391c8e455c4d96bc09eae46cc8c20c1726498794d082e4df332a4de4d77dc29a4c37d95308be903098a3c919d230842be5a7bc30f2a1fd411f88742d655f6561fc7627cc5461298a27b58f001dcc2628f246748c2109e6705457e72e4faf9cf2f8865478a5b6482ea02bd0fc30f2a1fd41278834343a1baca58d0ffca87c5068a31b1ec2dd828b5d1946457c9ec727a6e20c8d791843b1b29b69f04c37d9530a3e902b988b3d0759775358ea92bf269e543fa82635087227b4cf0136516d3229daa4d145ee8832565578a5b6482ea87e11b80041726f999525a46d47ea0a4574b441726ab29169d5d948459d3f4e0f7935df70a6930df654c22fa40c2628f246748c210af969ef0c3ca87f5047e21d0b5957d9587f1d89f315184a6289ed63c00773098a3c919d230842799c1515f9cb93ebe73cbe21951e296d920ba80af43f0c3ca87f5049e20d0d0e86eb296343ff2a1f141a28c6c7b0b760a2d74651915f27b1c9e9b883235e4610ec6ca6da7c130df654c28fa40ae622cf41d65dd4d63aa4afc9a7950fea098d421c89ed33c04d945b4c8a76a934517ba20c95955e296d920baa1f846e00020b939444cba635777118ea710391c8ab89b2d7813d5c8d99184182e4c930f29a105c9ca2a26e4ef1095657604f9d1439a46d47ea0a4574b441726ab29169d5d948459d3f4e0f7935df70a6930df654c22fa40c2628f246748c210af969ef0c3ca87f5047e21d0b5957d9587f1d89f315184a6289ed63c00773098a3c919d230842799c1515f9cb93ed47cd33c1950a2994950ba80af43f0c3ca87f5049e20d0d0e86eb296343ff2a1f141a28c6c7b0b760a2d74651915f27b1c9e9b883235e4610ec6ca6da7c130df654c28fa40ae622cf41d65dd4d63aa4afc9a7950fea098d421c89ed33c04d945b4c8a76a934517ba20c95954a2994950baa1f846e0003b88c753881c8ab89b2d7813d5c8d99184182e4e515137277884ab2bb027ce8a1d7935df70a6930df654c22fa40c2628f246748c210af969ef0c3ca87f5047e21d0b5957d9587f1d89f315184a6289ed63c00773098a3c919d230842799c1515f9cb93ed47cd33c1950a2994950ba80af43f0c3ca87f5049e20d0d0e86eb296343ff2a1f141a28c6c7b0b760a2d74651915f27b1c9e9b883235e4610ec6ca6da7c130df654c28fa40ae622cf41d65dd4d63aa4afc9a7950fea098d421c89ed33c04d945b4c8a76a934517ba20c95954a2994950baa1f846e001da46d47ea0a4574b441726ab29169d5d948459d3f4e0f7935df70a6930df654c22fa40c2628f246748c210af969ef0c3ca87f5047e21d0b5957d9587f1d89f315184a6289ed63c00773098a3c919d230842799c1515f9cb93ed47cd33c1950a2994950ba80af43f0c3ca87f5049e20d0d0e86eb296343ff2a1f141a28c6c7b0b760a2d74651915f27b1c9e9b883235e4610ec6ca6da7c130df654c28fa40ae622cf41d65dd4d63aa4afc9a7950fea098d421c89ed33c04d945b4c8a76a934517ba20c95954a2994950baa1f846e00000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06645a3315ab85b70f604eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8c27a8f22544da810463b49becac2d0846384db2ba42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e472391c8e47287c295ee16ff8e05c24d6e0a5a9e85c9994b49adc186e47882e4df332a4b65a6d3e252d16b707437d963189f715d8ef145ee883e152968bdfc78280f2a1fd40f9cf2f8865478a5b6482ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9be66549739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a5a2f7f1e0a03ca87f503e73cbe21951e296d920ba82666af3241585b70d6074cc8bf9616dc35808a24b48c00082e4df332a4b88c753881c8e50f852bdc2dff1c0b849adc14b53d0b9394544dc9de212acaec09f3a287365a6d3e252d16b707437d963189f715d8ef145ee883e152968bdfc78280f2a1fd40f9cf2f8865478a5b6482ea0999abcc905616dc3581d3322fe585b70d6022892d23001dce6a8fd40ec52caf42f256b2a1613559584942d26b7071596e3b65a6d3e252d16b707437d963189f715d8ef145ee883e152968bdfc78280f2a1fd40f9cf2f8865478a5b6482ea0999abcc905616dc3581d3322fe585b70d6022892d23000041726f999525c463a9c40e4723943e14af70b7fc702e126b7052d4f42e4cca5a4d6e0c3723c4172728a89b93bc425595d813e7450e739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a5a2f7f1e0a03ca87f503e73cbe21951e296d920ba82666af3241585b70d6074cc8bf9616dc35808a24b48c000ee231d4e20723943e14af70b7fc702e126b7052d4f42e4e515137277884ab2bb027ce8a1cd969b4f894b45adc1d0df658c627dc5763bc517ba20f854a5a2f7f1e0a03ca87f503e73cbe21951e296d920ba82666af3241585b70d6074cc8bf9616dc35808a24b48c007739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a5a2f7f1e0a03ca87f503e73cbe21951e296d920ba82666af3241585b70d6074cc8bf9616dc35808a24b48c000020b939444cba635777118ea710391c8e4723943e14af8c950cca031cc614cc7cbcbcb832636744117194a37904e9aa6b90cf9caa74d54dc87a284240b849adc14b53d0b933296935b830dc8f105c9be665496cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53f953eaa064a8665018fe30e663e5e5e5c32130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a460020b937ccca92e73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94fe54faa8192a1994063f8c3998f9797970c84c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800105c9ca2a26e4ef1095657604f9d1439c463a9c40e4723943e14af889856dd031cdb9dcc9eb2ee8e919c0548c8902e126b7052d4f42e4cca5a4d6e0c3723c4172728a89b93bc425595d813e7450e739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a573e2fb2089856dd031fdb9c548c898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d230003b88c753881c8e50f852be22615b740c736e773278cbb2bac67015232240b849adc14b53d0b9394544dc9de212acaec09f3a287365a6d3e252d16b707437d963189f715d8ef145ee883e15295cf8bec822615b740c7f6e715232260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c007739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a573e2fb2089856dd031fdb9c548c898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300000ee231d4e2072391c8e50f852be14632b420c733257865e240b849adc14b53d0b933296935b830dc8f105c9be665496cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b01144969180082e4e515137277884ab2bb027ce8a1ce231d4e20723943e14af8518cad0831ccc95e1978902e126b7052d4f42e4e515137277884ab2bb027ce8a1cd969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d23001dce6a8fd40ec52caf42f256b2a1613559584942d26b7071596e3b65a6d3e252d16b707437d963189f715d8ef145ee883e1529c8c7929c14632b420c7f3277866e260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c0001dc463a9c40e4723943e14af8518cad0831ccc95e1978902e126b7052d4f42e4cca5a4d6e0c3723c4172728a89b93bc425595d813e7450e739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d230003b88c753881c8e50f852be14632b420c733257865e240b849adc14b53d0b9394544dc9de212acaec09f3a287365a6d3e252d16b707437d963189f715d8ef145ee883e1529c8c7929c14632b420c7f3277866e260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c007739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d23000000280518f293058cde3981463294e1148f6d36c5e9fa0b467c6c2d580ace179c6d86118e92e9be10b42118e126caef0b42118e126caef0b42118e126caef0b42118e126caef0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_9 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 2002000000001) : False := by
  refine byStream h miss 33 0x17ce8a1ce231d4e2072391c8e651d5222e4c93df2999bc730b441726f999527f669533677d0e408311beabe875157935df703ea2fb3938f30546f282559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d991844c8ae51eca5e085310f6e2fc0899a4ca8a6ca28e65290e3b571605b39beb30a7c71b19f6080f4622935120da087a8c7d28835d9c54c8ab4ddca2c93e2311d3ada008d955d43ff18fef1f3745f601616c3afadb08b3d1ce2390c8c3050945a1e742ee2cde65d5b2116ca6db6c5e8031ca95055c8b8312de2df05d48d755743ca8e672a395619bb301a044d89fa0667234d54d07244cd4b986216ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8bece4e3cc151bca09d670228b5d1946c8b7936c608c6d684128f6536c488ab2bb4165e3e2c7e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4553272b4f9447e367cd410a31be466b1956f9848cc928c2a6385a94decd544dd05d48300ae6794cb8d812ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c2222653e4caf19757887b717e044cd26545245d4a945de88ef0d09ede4577a280be55d23a02dd8b534280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb8199154c9cad3e5118cf53144428c6f919ac655be6123324a30a990949b2a046b6a2ec99f184f85be9481c6aa067a5c20c017520c02b99e532e3604eb381145ae8ca3645bc9b6304636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f5154c9cad3e4b9f17d90266bcaaecb017300ae6794cb8d812ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c2222653e4caf19757887b717e044cd26545245d4a945de88ef0d09ede4577a280be55d23a02dd8b534280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb8199154c9cad3e4b9f17d90266bcaaecb017300ae6794cb8d813ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b62847bbc9aeca42c907515757604c95e13784f9571365af02bab91b3230893732e8f1fa4c708536796cb4d08883dce4d45b30dea50fa2a1c533ae33bcb1090de1ed49f0501599e70669ad1a1a8a065ffd98b933a2b43ce5093222f8641f59c93f904c1d7a8e926baa9019fd5d284f1c15d4d355ac4e0a9e245f4cb60d7362594cbc9839e8ce322d81cf25d0242a855025889bba4fbdcb840f2121065ed16112d2e4d2bf37e021edc5f81133499515d1ea9329b2309b4343f6e8cea68c3fb9f7478fd2638429b3cb65a684441ee726a311ae2a98e8ccd625f9cae25e7caf580237d55b0d45032ff84eb0acc153c44d8ce52626c38c262ec36a0dc2848aa04b1137749f7b97081e412219fd234bd1b277e54803bf00b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b62847bbc9aeca42c907515757604c95e13784f9571365af02bab91b323089d96db8d824be4c3597759582e04fe4513116933a26f7082cbaa8f7548567dac162b3d56101c9be768ee226e282395f2b0daefb8158993d7075515f9c9937f3290df3a490aaea585d0742aacabecb07f4eca3e7492155d4b03d5392674072879e6d33168c53288385142fb190713963de1d87e02b3a961b129537a8e50c95c0c89651c7000a3d75eb11c35d65dd4d622a8f75658acf558704aed13e3a994a9bd47286b1f1648d975e5b2b4ab9dcd9ba3f1ee16dc4d82d35df311ff5081d8b4163dc2db89b05a6bc41336d94e30ace714729799a137759f5575168af267cb6da6c7172b0aa9c48540a9a72adc5536a23b7715abeb0091663c5b79be0f7122b27d1e5c2e780015d45a27cf8f1723503ecb2f00255309c114760503565c0a5aa25d5dba1b1bc1e9397baa032e088512fa33159eab05c9aa9bd49283cb2009c088844b4b9e8c7fcb0daaf78159cc8f597551eea90acfb582c567aac203937ced1dc44dc50b0b4087b717e044cd26545747aac9a64bc26d0d0fdbb316272dfa167683ff1ad7961b55ef02b3991eb2eaa3dd52159f6b058acf55840726f9da3b889b86161580b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c22664f8b1e09e51eca6d89115657682c8e57d5184f51e48ce9196154de8a8bba5e2dbca713d98aa694aea0c7d10e05063fccab38d8f110f7932f16de5388b494f31fe4415a31534a5751528c17142668eec0c83a0c29ccd3431e8bb276e568117cf2fa34f096e06e6bfcac130fd0d12b73bcf9308946b255352b751994b99da9522b290e02039dbf10caf665c42b783e10dc0208f76937d9585920ea2aeaec0992bc26f09f3943e14af70ac4b5a1627861aa9ecafd65024cf853ee62b3f2e09080e76fc432bd99710ade028e9cf8923ab329aa6aa18ce852cda326ee527233a5590edf700b0d0afa24c4f4aa8da93b62271fd904bb7dc0568cecc5519742f673209ca0a3215fe0aa114a6397c84b70c5808854c724c87f845467ad19d98aa32e85ece64139414642bfc2235e5fa1508aca4e4674ab21dbee01d323a6513807b7cb4de6c73dce73856c2946ca98ca20584129ba099f0a7dcc567e5c12101de17a83d62b12d68584b6e8654ac4b5a1622b0a3595d4c889ef91f2ac53407186e60f58d4f147629f2d379b1c9739ce15b0a51b2a632884c121a3e633342be89311d2aa36a4ed889c7f6412edf7015a33b315465c89d933c272828c857f82a845298e5f212dc3160221530b50a17cb4de6c739ce73856c2946ca98ab21083d5f320fa1040fa1040b849adc14b3bd08993296935b832feae2a3d524724ce8316ff30ad0c7a2ea9c933a045f3cc24ee6bdcac3b096e06e6bdcac3b0a4e0233b4e585537a2a2ee95896b42c4f4a2615bc0e05063fccab38d8f110f7932b12d68588b428d657532227be4e8a8944c1c61b983d6353c9ba742513a2e61bac468d0685919b39f8b317740f8aa2bb5a408a6cb6e3ec6677f56e3a6695ea84a93bc284b18d63200a529c755141eb7e5953c223e4e84a2745cc37588d1a0d0b2375ba08f9d250044dbce469a879d84869c95598ad5502a220f57cc83e8410548dacba6abaa6e99897213c688e31bc45dd03e2acd5b1a822a32dcedb151c6e788fe94ae24b36d78be99fce478e6f1351b35118fa2a041aa13c575a280294a71d54507a5f9654f088f93312e4278dd6e823e7494009dbc5984129ba09c9098b1a9e4dd3312e4278d11c63788bba07c559ab635045465b9db62a38dcf11fd295c4966dbc94f19d89a8d9a88c7d15020d509e2bad14014a538eaa283d6fcb2a78447c99897213c6eb7411f3a4a0089abcec32756723cbe7b50b4654814cff8a646e59d994f37d84c82d364c6ca451ecaab83b44f71c5c7bba7e270a7e9029ee5316529c755105950f162102944017126ca6df4c192e263d97c8fed47312a458b891d0340e5cf2e177596067ced12bb26344c35599a158c5065adf15635e83103375ba0899d294a53b65a6db40ab3388a7174c51551020b21a147c4f9f1566ad8d4115196e76d8a8e373c47f4a571259b6be6a64b426a366a231f45408354278aeb45004d8c7c25fe5943e71a25b4cb00803735fe561e0320e830a7334d0c7a2ea9c933a045f3cc24ee6bdcac3b096e06e6bfcac130fd0d12b73bcf9308946aa7b2bf5940933e14fb98acfcb8242039dbf10caf665c42b783e10dc0514088844b4b9e8c7fac66f1cc2d021edc5f81133499515d1eab26992f09b4343f6ecc28f652f059da0ffc6b5d63378e61580b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_10 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 4002000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_11 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 5002000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_12 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 6002000000001) : False := by
  refine byStream h miss 11 0x1c8e472391c8e651d5222e4c93df2999bc730b441726f999527f669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a4548865023dd64d325e16483a8ababb0264af09bc27ce653c62bb44354ba2e654e02267a31fef979c8b0a4500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231b5a104a3d94db1222acaed05978f8b1f80020b937ccca92e72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a4548865023dd64d325e16483a8ababb0264af09bc27ce653c62bb44354ba2e654e02267a31fef979c8b0a4500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231b5a104a3d94db1222acaed05978f8b1f800041726f999525c463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408f75934c9785920ea2aeaec0992bc26f09f3994f18aed10d52e8b995380899e8c7fbe5e722c2914028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c6d684128f6536c488ab2bb4165e3e2c7e000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a4548865023dd64d325e16483a8ababb0264af09bc27ce653c62bb44354ba2e654e02267a31fef979c8b0a4500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231b5a104a3d94db1222acaed05978f8b1f8000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_13 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 8002000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem tree9_0 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 2000000001) : False := by
  let d := x/10^12%10
  have hx : x%10^13 = 2000000001+10^12*d := by
    rw [show 13 = 12+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact tree9_8 miss hx
  · rw [h1] at hx; exact hitLeaf hx miss 7 (by decide) (by decide) (by decide)
  · rw [h2] at hx; exact tree9_9 miss hx
  · rw [h3] at hx; exact hitLeaf hx miss 9 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact tree9_10 miss hx
  · rw [h5] at hx; exact tree9_11 miss hx
  · rw [h6] at hx; exact tree9_12 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact tree9_13 miss hx
  · rw [h9] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_1 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 166000000001) : False := by
  refine byStream h miss 27 0x17ccca92e231d4e2072391c8e4712d637a1727a92d53d204dee9e20b937ccca92a92d53d207f2716760a179b6f058fcb43c62d6dd210ac7fa51f722bb5170885a1221f8d365b5c0d1652f334308b1fe947dc8aed45c2216848869e643d382ba6870926dc65355619bb9d725a8e664d547c6a38184516ba22e6576e262fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b324e3d5c0aed53b39ee0d204f28cf151d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c0105c9be665496f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7fa51f722bb5170885a1221f8d365b5c0d1652f334308b1fe947dc8aed45c2216848869e643d382ba6870926dc65355619bb9d725a8e664d547c6a38184516ba22e6576e262fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b324e3d5c0aed53b39ee0d204f28cf151d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c0020b9394544dc9de212acaec09f3a287388c753881c8e4712d637a1727a92d53d204dee9e20b9394544dc9de212acaec09f3a28737ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563e13d427a95f43d482d0910fc69b2dae068b29799a18458f84f509ea57d0f520b424434f321e9c15d34384936b32aaad0cd78c7be9013d12dd37548e6d1d45d421632d46da17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca59339a6db1d9c8ca8f67264f5214e3ab537d4cd00c8869ce2e2dcc0195215a46b04a146f6ac36f91904bed98da2bb6d3054c0e9c62e42538d24333001a8364e518ac29e8960c8e5370ac2f314a6219c04c75132a2b8fa205ac9c40b47287943a09863c28fcd31195a127990f4e034d96d7035f4356862013eb80077118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f84f509ea57d0f520b42443f1a6cb6b81a2ca5e66861163e13d427a95f43d482d0910d3cc87a70574d0e124daccaaab4335e31efa404f44b74dd5c46987e20e50a38bf1d04a28d75530a3fb5c5191af2d7031327e2914bf89826a67c2b38e9aae455cfaa2ea160d06b2f86b0a7225417f01721750858cb51b685f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab2968cf47369e62439d499dd1c59b89827632a63872d2ee16b1808d355d44d0ed93d0235b47d6b5c16b46d8cdab90733b4758b5c3390414c7b9499453292e2223e90131c26a89d43e8816b27102d1ca1e50e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00edf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f84f509ea57d0f520b42443f1a6cb6b81a2ca5e66861163e13d427a95f43d482d0910d3cc87a70574d0e124daccaaab4335e31efa404f44b74dd59c89d2f6472a4ca1ef45f05017398e039448e6d1d45c85d421632d46da17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5b23694ee6a8ee173937950f68b3aa8646995bb5182a09cb8de7010a0fca6196a9d55f50899ed630f8e2b4b95b2e369c174142e3fc547a187e91d34db550f06381795262a0366651c9a22b32e8a919c14c75132a2b8fa404c709aa2750fa205ac9c40b47287943a09863c28fcd31195a127990f4e034d96d7035f4356862013eb80001dc463a9c40e472391c4b58de85c9ea4b54f48137ba7882e4df332a4aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1edd2e5c8a2d94df101fec28c9d4c5597a81305339b7331e146085e7d18ab3104717a62acbd419838ca8fbf14fe89051c11913f611dcf88d6ec7c6f51f3e29fd120b382746c4a22abb961600532798d94db298e6194d37d4c35183ef84accf580473a8a78a34ad2af8132bc8c99370180ed51154d4adee464cab25ab2a0e0581565c906d94db29825564ae02a8f916703e346352bea8c1cc4ba31566208e2f4c5597a832061551f7e29fd120a38332348c05a1221f8d365b5c0d1652f334308b1edd2e5c8a2d94df101fec28c9d4c5597a81305339b7331e146085e7d18ab3104717a62acbd419838ca8fbf14fe89051c11913f611dcf88d6ec7c6f51f3e29fd120b382746c4a22abb961600532798d94db298e6194d37d4c35183ef84accf580473a8a78a50aca278132bd0c5a445b9bca220603b54455352b7ba18b488b73794441605597241b6536ca6095592b80aa3e459c0f8d18d4afaa307312e8c55988238bd31565ea0c8185547df8a7f44828e0cc8d23016848869e643d382ba6870926df4b9753019542f369e15d419be972ea516ca6f88396a179b4f029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d690b7ceadcd479bb0ba04d3e76bc1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c0105c9ca2a26e4ef1095657604f9d1439c463a9c40e4712d637a172728a89b93bc425595d813e7450e5496a9e903f938b3b050bcdb782c7e5a1e316b6e908563dfa52a6ab9f41e8a83fdbcd7123d9dfe9d0b9148b5d3e850a90c98f1c899915c2ba7a6baa9a10dcc0bb3e63bc11954d56be8392770b28b8525c2996c6239c2000b42443f1a6cb6b81a2ca5e66861163dfa52a6ab9f41e8a83fdbcd7123d9dfe9d0b9148b5d3e850a90c98f1c899915c2ba7a6baa9a10dcc0bb3e63bc11954d56be8392770b28b8525c2996c6239c2000b424434f321e9c15d34384936fa697a1a0cac9519ea0aea0cd38e67939f3e606cf0884e70729945c28a414c4534bd0e2f1f3d35d5651851cb6ca8df50149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b267c78e44cc8ae15d3d35d54d083a62da443f817409a7ced783a09863c28fcd31195a127990f4e034d96d7035f4356862013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563dfa52a6ab9f41e8a83fdbcd7242548ca0a90c98f1c4f5933d254e08ac4d30d7650d2ea1bd4d6b46baa9a094612912235593f335e100614332ee4e5445289c3dafbe09847c98f8f45029588ee44a3094a111a2514cbb4b66ab82809f9c39187706bc20a4f8d1453259e8ef28b4b66ab82811b4af4b54385371ae1effd2d5b4b669c6c7b582e1e602400565dd5d61168e58cca68c344caba29154a3dc29b8d706f7816532ed2d9aae0a0264c5b806344d395a7a70083e82ba3a69aafa10dcc0bb3e63bc11954d56be8392770b8ca51bc82992c5afa32000b42443f1a6cb6b81a2ca5e66861163dfa52a6ab9f41e8a83fdbcd7242548ca0a90c98f1c4f5933d254e08ac7d34d30d0d2ec953c2afb9307281850ccbb92992a4e015977575845a3b62b39160fc25765b6d3621a982e770a5ba541ed945b6b82fc5670a7990d3404a5ee444d199294e0083e82ba3a69aafa10dcc0bb3e63bc11954d56be8392770b8ca51bc82992c5afa32000b424434f321e9c15d34384936fa697a1a0cac9519ea0aea0cd24c6be8c729c64a8d9414c4534bd0e2f1f1d34d57d1851cb6ca8df50149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b267c78e27ad7946566ded5b4f8eb479d2fa2c01a2117a97f23a02ac3af6ad1d334fcab1971914f9aa0a4bbabac23a97f552b2e3bec039d49d535504e64107d057474d355f420e98b6910fe05d0269f3b5e0e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae0003b88c753881c8e4712d637a1727a92d53d204dee9e20b9394544dc9de212acaec09f3a28737ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563dbe5468aa11baaab9ce3c523e3a6a67c4b9252e72c28aafa10fbb2e14e9aaabd02c0a0ff6f2a3c71c51263e0f5932e9bebae88b9475656eca83cba82b3b1605a34d37dec1e57a572a96eca61c8cef0a3241ce51692808649ec96d99d8d612b335022156caa839ec515ba60d66db8b9b95dd2ddf5d051be15a3cb3316dba00adb9277548c296eca61c8cef0a32e34e7158b4f016580c2548c4cc1297395103e82dbba69aafa109d410cacabaa445675d1f2f2f2e1782e20a63faee71396ca2d34469dd602d0910fc69b2dae068b29799a18458f6f951a2a846eaaae738f148f8e9a99f12ee9465c9847b8b2228aafa10fbb2e14e9aaabd02c0a0ff6f2a3c71c51263e0f5932e9aebae88aa2714b18bba4baa98449cbc5b7a76246bd39373951a2a048600cc63c5635537597304d4e728b454170af09b463a63525dd5581444e58c5dd8c387618174a32e4c23dc591103e82dbba69aafa109d410cacabaa445675d1f2f2f2e1782e20a63faee71396ca2d34469dd602d0910d3cc87a70574d0e124da59beca6832b463e8cc2ba8334b37d9551cb68c7d398149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b4262c5c417409a7ced783a09863c28fcd31195a127990f4e034d96d7035f4356862013eb80077118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f6d130a5b846eaabe729d68283fdf0ea64ed4d0fde17807d185ef189a4e539d18da6497a178fecc6db887cd1d5ad702d15a2dd531a58bb742a48df14bc7ce4d953c0a2887ccc7299342c46d95382abd9b129781a2ec1f5d760ce1513ca0ec59400f0e0ae0725cf0afeb4c274a369291d3a9a0baeb21f942f01550472a66e16dce983b95376904915d7291b4a94b54149320f4766a643e2dc29d8d50f4987e4ba53a5aa332be2cac8c183066bbc6156a72b4315014883c5650afb948da54a5aa0a59107a3b35321f16e14ec6a87a4c3f25d29d2d51995f1656460c18335de30ab5395a4aa81e1c1408c6d29c432a3ae4ec1193657682e20a63faee7139e8b6536c69dd602d0910fc69b2dae068b29799a18458f6d130a5b846eaabe729d68283fdf09e4c25385a60a3344c47a1a1aa4ee8f9e13fc6ba111a69b97603f09af1641c1155a9f738beb402695132a8e01c973c2bfad309d28db8aaae7b9c5f5981550472a66e16dce983b95376904914a93ba3e784ff1ae84469a6e5d80fc26bc59070e6e7e7c156aa36549c014883c5650a549dd1f3c27f8d742234d372ec07e135e2c83872b3f3e0ab551b2a4e01e1c1408c6d29c432a3ae4ec1193657682e20a63faee7139e8b6536c69dd602d0910d3cc87a70574d0e124da59beca6832b463e8cc2ba8334b37d9551cb68c7d398149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b4262c5c417409a7ced783a09863c28fcd31195a127990f4e034d96d7035f4356862013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563db44c296e11baaaf9ca75a0a0ff543da8715d7c9325b7db0192a23940a1912ce008c7799757084a708c7093657784a708c6d29c432a3ae4ec1193657682e20a63faee7139e8b6536c69dd602d0910fc69b2dae068b29799a18458f6d130a5b846eaabe729d68283fd50f6a7463eb143a31d26c55581688286347c80231de65d5c2129c231c24d95de129c231b4a710ca8eb93b0464d95da0b88298febb9c4e7a2d94db1a77580b424434f321e9c15d34384936966fb29a0cad18fa330aea0cd2cdf655472da31f4e6052705ccb99af05f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab29665ad098b17105d0269f3b5e0e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_2 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 202000000001) : False := by
  refine byStream h miss 24 0x5f3a287388c753881c8e472391cca3aa445c9927be533378e616882e4df332a4fecd2a6a89fd1cb826bbee10e4a646ec8c21a04188df55f43a8a47d4553098e94ebaa839c961a5cbe83bc6f467a5093e62c6c680f3274a57801b0b255355e3380c47e882b9b45b8fb604ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c00105c9be6654973953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9aa27f472e09aefb84392991bb230868106237d57d0ea291f5154c27b396b8bc6739a3f525f3918f26d8d606a6d0bfa194df4b341d1f2245c1536465ca364cb6a88029809fd817ad2318fb2d230b2e169c082677b8ab6c4c4c786cb6de6c4412ca23e43d191a0d6b798f534ae564e1aec5a95b5298a0460305dd17c27a6aba161190c3614bc0d683506c37988d310ce0311fa20ae6d16e3ed812ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000082e4e515137277884ab2bb027ce8a1ce231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff66953538fc4c71721768a29145a151f32f6004d77dc21c94c8dd91843408311beabe875148fa8e864274666e3430b9290d5a8f991b009567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e8727800077118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf66953538fc4c71721768a29145a151f32f6004d77dc21c94c8dd91843408311beabe875148fa8e864274666e3430b9290d5a8f991b009567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e87278003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54d4e3f131c5c85da28a45168547ccbd80135df708725323764610d020c46faafa1d4523ea3a1909d199b8d0c2e4a4356a3e646c02559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e0000077118ea710391c8e47328ea91172649ef94ccde3985a20b937ccca93fb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f51699cdb9982a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f0004172728a89b93bc425595d813e7450e7118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf6695355ca4a14c135df708725323764610d020c46faafa1d4523ea2db33b4e30546f282559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695355ca4a14c135df708725323764610d020c46faafa1d4523ea2db33b4e30546f282559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e00003b88c753881c8e47328ea91172649ef94ccde3985a20b9394544dc9de212acaec09f3a28739ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54d5729285304d77dc21c94c8dd91843408311beabe875148fa8bece4e3cc151bca09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e8727800077118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf6695355ca4a14c135df708725323764610d020c46faafa1d4523ea2fb3938f30546f282559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695355ca4a14c135df708725323764610d020c46faafa1d4523ea2fb3938f30546f282559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e000000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_3 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 402000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_4 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 502000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_5 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 602000000001) : False := by
  refine byStream h miss 27 0x72391c8e472391cca3aa445c9927be533378e616882e4df332a4fecd2a66ce6dbcc47cb4dc6c19e57d039b7cb4dc6c1abce744d681443cc8106237d57d0ea2f9cdb588851ec948a910488759f755784612cc2f94db8d845b85cf17a6230a5e2ac5bce566cc4620529b2b5a0c99aa1ba3570ecd28fba3130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bd26534a9ea8c593813bdd1aa1ba3570ecd28fba3130054cdf2d371b052b717e65b02e56940a443280b651e9a22567dd15e0b3c9cf1db80041726f999525ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66ce6dbcc47cb4dc6c19e57d039b7cb4dc6c1abce744d681443cc8106237d57d0ea2f9cdb588851ec948a910488759f755784612cc2f94db8d845b85cf17a6230a5e2ac5bce566cc4620529b2b5a0c99aa1ba3570ecd28fba3130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bd26534a9ea8c593813bdd1aa1ba3570ecd28fba3130054cdf2d371b052b717e65b02e56940a443280b651e9a22567dd15e0b3c9cf1db800082e4df332a4b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c5e9894651b252b32b62ce52904b9e188964a65425a9c9c5c79480458459e10adb94fb65b69b624c7595de2c291cd63b8b6ba4092b02e0902d238cf898c53123a32ec45332abe3102727157372eb62ce52904b9e188964a65425a9c9c5c79480458459e10adb94fb65b69b624c7595de2c291cd63b8b6ba4092b02e0e512a1562fe95e118814a6cad683266a86e8d5c3b34a3ee8c4c284136736de609ef14e80518f293058cde3983e5428a8116ca7d34c5e9fa0d9ced4bb92f49974651b252b3261961d5d77088b42e0902d238cf898c53255cdcb986587575dc222d0b8394688593813bdd1aa1ba3570ecd28fba3130054cdf2d371b052b717e65b02e56940a443280b651e9a22567dd15e0b3c9cf1db800773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c5e9894c5a9bf40b49434f326f9c165ec4a8558bfa5784620529b2b5a0c99aa1ba3570ecd28fba3130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bd265d316a6fd02d250d965ec688593813bdd1aa1ba3570ecd28fba3130054cdf2d371b052b717e65b02e56940a443280b651e9a22567dd15e0b3c9cf1db8000105c9be665497118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c4a328d92959984f50b485c1205f6cc7db8c291c3d22aad1513a6cb6fb6c2020529b2b5a0c99ad1eaa850ef32be91514b2d98fb7183a1130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bde742e5804ef746b47aaa143bccafa45452cb663edc60e844c015337cb4dc6c14afc5299e40b95a502910ca02d947a688959f745782cf273c76e0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c4a62d3dfa05f50b6db6c291328b476a8fc244412d65d210a3e9bc98f95122de2b12fe58f694c4f78c54429736aaec11f4862ace63574c3c701663869aed455f6dc2ea083faa8e1cc59e88125285555db4d55b29b6d2165009ea53c78591132a150ee5f6548b53d32b10a0ce64329dc061bfccd0522666e5cc188916d36f8cba67555c2a6a53c7a82f4c3a0f4d32d52b526158ce98a6bb5157d370ba84c4dfa1313de31510a5cdaabb047d218ab398d5d30f1c0599a94f5ea0908664e7c4371070cac7b59b6179ae1d053254d58e694c4f78c54429736aaec11f4862ace63574c3c701663869aed455f6dc2ea083faa8e1cc59e88125285555db4d55b29b6d2165009ea53c785913708f8c9ea13aa71d07339c5361705dd093f420bec8bddcb8702db58a91020529b2b5a0c99ad1eaa850efe2d6d5a14b2a16db6d83a1130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bde742e5804ef746b47aaa143bf8b5b56852ca85b6db60e844c015337cb4dc6c14afc5299e40b95a502910ca02d947a688959f745782cf273c76e001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66ce6dbcc47cb4dc6c19e57d039b7cb4dc6c1abce744d681443cc8106237d57d0ea2f9cdb588851ec948a910488759f755784612cc2f94db8d845b85cf1298b4f7e817d42db6db0a444f7d12c9d4d75d3fc3151651e9483eabe296aeb103f990fa64b9ca3478def4a475ceb8c76abb1eb3e639e268ca7985af484e501a402d0e663ee4c2728c17727d52984fe8bdc28f9ee789a329e616bd213940c906480c22ce254a593fa3f70a3e7b9e268ca7985af484e501a43108c7496dd5585aa1ceed1e72f08fa30f9fda2999d6ec8c4bf8e40e5d91a260251110a299aadbe8a91020529b2b5a0c99ad1eaa850efe2d6d5a14b2a16db6d83a1130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bde742e5804ef746b47aaa143bf8b5b56852ca85b6db60e844c015337cb4dc6c14afc5299e40b95a502910ca02d947a688959f745782cf273c76e0000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_17 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 1666000000001) : False := by
  refine byStream h miss 26 0x5f332a4b88c753881c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e3168a3216e158f9b0706e90c5adba42158fcb43c62d6dd210fcb1eb1e7e7d14da711cd2af026952baa029950efe18c187128c9d1f0426384918b5b766aa694121162cbddb7805512e25f808efd5700216848869e643d382ba686913d251108ae956526d953a6a031526952baa029950efe18c18716499cc5e5453eb2a497acbc03d47621a21348c62d6c51a9ab6848458b2f76de01507c65b8df63b49865534d56a2edaaf14591a35351ec5edd6c0541439e65f6db62346a6a323134a95d5014ca877f0c60c38b24ce62f112d3eda04ab4a9c1ea3b10d109a46316b628d4d5b42422c597bb6f00aa25c4bf011dfa2e00ff0662f1f1e1d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d56a39d65534d96a2edaaf14532d412be14eebf00cd78b35954d355a8bb6abc516468d4d47b17b75b0150cc9cf32fb6db04e26952baa029950efe18c187158aab79445972f365e01544b897e023bf45c00915b654e9a80d655d62e2950e7997db6d88d1a9a8c8c4d2a57540532a1dfc31830e2b1556f288b2e5e6cbc02a89712fc0477e8b804e8f7997db6d857f1c5f454c74c7d8ab945c06b1f96878c5a28c85b8563e6c1c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a56526d953a6a031539192ab282999894f3382e715e3e1507c65b8df63b49865534d56a2edaaf14591a35351ec5edd6c0541439e65f6db62346a6a3231c8c9559414ccc4a799c1738af1f09634ae59011dfa2e00ff0662f1f1e1d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c5453178f9b020ab916522662f1f1e1d05c04fae0082e4e515137277884ab2bb027ce8a1ce231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b45190b88fd21f838374862d6dd210ac7e5a1e316b6e9087e58f689b9454633a2e5e6becb6594db225f4ba5fc8b3f1d17138c6e4c270354a299b944578b2a0044c78e64adc923dc8a2995971c28e0e541354c2d0910d3cc87a70574d0d227a4a22115d2aca4b99bf589a99b0540c47678ec3a098c22c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1c249b29aad74ce62581d53568669c5287e69f2acaad0b178f5f074d55c6832cf66ccaa82aa402e448d7892f42714ceb4f5aaa82e0159f65a67cb59f496f6c4c3992be3302997d43fb8ef183329a512a1450a96621ecc5d72a179106206ef51d6f29c79215d214c01b0e4f9dc16514c965b2fb63a4f700ac674d53562bacab0b5743e36719866af0ec6286c8d65d7656169b23cb28a051efb21a1cfc138144b42a18d7005d046cf6db6c658949930742c64d70c4653bcae1e5335a2018b274d55c741797853e7a815c08a8158b909d0745cbcd7d964a6cb6c4b59f496f6661c7227e59705831f30aee10539116e2519526aa8422e3677192e7e0ec6286c8d65d7656169b33ce3913f2cb82c147bec86873f04e06a9453372f8c5568800898f1cc95b9247b914532b2e3851c1ce474caf6208b1f79afb2c94d96d896b3e92deccc38e272cd1bd2d78fa1674e7040b0618693a5ef41115f145e488b8c6f78427d82e344e8b9c3829cc69aeda60296a5a1171b3b8c973f0763143646b2ebb2b0b4d99e71c4e59a37a5af1f42ce9ce08160a3df643439f8270354a299b97c62ab440044cebb813e7429e9a9aad8d0c5e3d1a53372e30f402a1acb8ef70553d61437292b02fa2a63a63ec55ca2e0358fcb43c62d14642e23f487e0e0dd204b58f48537425f869e643d382ba6877b16d37424f321e9c069b2dae077f17d4c558fcb43c12d67d208ae9585152b292e66fd626a66c150311d9e3b0e826130c7851f9a6232b427424f321e9c069b2dae077e86ad0c407869e643d382ba686be48e2a284ecf1d81055c8b291311d9e3b0e82e027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d14642e23f487e0e0dd218b5b74842b1f96878c5adba421f963da26e51518ce8b8b98b7910e541354c2d0910d3cc87a70574d0d227a4a22115d2aca4b99bf589a99b0540c47678ec3a098c22c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1c249b29aad74ce62581d53568669c5265ea72d1b43cae9aaab8c6529ce652ee2a10d0f5b7685d1f073551ecf56f33554de7bb2b36baac1e08694eeaa0ae22b6c5425a98a1374f188ef3531eb27c54fb26008135840df073297715087be9a9ac9025ea6c0a765a6f2431dcc788c0e82e41d34d5718ca539cca5dc5421a1eb6ed0ba3e0e6aa3d9eade66aa9bcf76566d75583c10d29dd5415c456d89262c6c426ea624cddd87a77540409ac206f83994bb8a843df4d4d64812f536053b2d379218ee63c4607414a26629c14d76a3d9eade66aa9bcf76566d75583c10d29dd5415c456d89262c6c426ea624cddbe5db8b95537db531f415520409ac206f83994bb8a843df4d4d64812f536053e14d1402e4871b19aacaa83e3e8c6d68c031a67c4be83e9c3a634cf897acc45d76dc143b32977150823dc591107d20254e4a9d9423c85d046cf6db6c658949930742c64d709c7a31f42a0562e42741d1715316b221cfa72fde4208b1e5d31ffa4062f098a375064e50dc84413e593f2296cd210a74d4cf891c455718ca539cca5dc5421a1eb6ed0ba3e0e6aa3d9eade66bf968f5286f83994bb8a843df4d4d64812f536053b2d379218ee63c4607416535da8f67ab799afe5a3d4a1be0e652ee2a10f7d35359204bd4d814f853450e9252fc800a86b31fae6154f5850dca4ac0be8a98e98fb15728b80d63f2d0f18b45190b88fd21f838374812d63d214dd097e1a7990f4e0ae9a1dec5b4dd093cc87a701a6cb6b81dfc5f531563f2d0f04b59f4822ba561454aca4b99bf589a99b0540c47678ec3a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8a13b3c760415722ca44c47678ec3a0b809f5c00077118ea710391c8e25ac6f42e4f525aa7a409bdd3c4172728a89b93bc425595d813e7450e6f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d14642fc262ddc0e0dd218b5b74842b1f96878c5adba421f963ee3f3c5a3149e21c2d0910d3cc87a70574d0d227a4a22115d2aca599ebea743968d20b57104d03d93153a0e826308b1f96878c5adba421ba127990f4e034d96d703bf435686202ba6870926ca6aaa1d55b50669c5478c7be9013d32f218b7e14ecdd9893d108298d72a1ed11f48098e135458a6b36c22bb39189ad18c6258a4675cc810de5d8567d755a2b3e9a690d70ea07440ef0dd40b59355f7098c7ea9c231a9898d1d102944ea12507ca4f44bc84a743968d20a57104e0be8a98e98fb15728b80d63f2d0f18b45190bf098b77038374812d63d214dd097e1a7990f4e0ae9a1dec5b4dd093cc87a701a6cb6b81dfc5f531563f2d0f04b59f4822ba561454aca599ebea743968d20b57104d03d93153a0e826130c7851f9a6232b427424f321e9c069b2dae077e86ad0c407869e643d382ba686be48e2a2ec9851901055c8b2913d93153a0e82e027d7000ee231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d6dd210ac7e5a1e316b6e9087e58fb8fcf134d2f4345c52a6ab9f41eea62dcc9310e7f970e4a08556a768b6d36c09950e16dce982d2857e5c39283959f9f055aa8d9527008e946dc5537368b6d37c0aa8b316a697800d9dab070b424434f321e9c15d343489e928884574ab29667afbc27970966294ce996d27d87d24715b3e0111e8686a695132a8e01ce24bd4935d348351312a8ab2f58381071149d85c2517aaea1b54aa8c322eb4536fa60f4c22f446e1d17124a1b54aa8a2294cf5f491c56cf81793cf87432229bb1715158a3195a51dac0facfc597a523493607df1da7a30f7f435d96a2ae5ed0c1175778c1678ca6fbc2687621765293d55101af286d52ba0815d3506a853118a54d573e83d1505ac99f1e3b95f768857474d3559420e98b6910fe05e84d03d93153a0e826308b1f96878c5adba421ba127990f4e034d96d703bf435686202ba6870926ca6aaa1d55b50669c54f4d2f47472f325466a80aecf98ef0418b34e31dd80b79ef9cdb7982a14d314d7706cca4a95d31545485b2936da1a47f0bcdb19aa2750aeb15a7493ea2c070adcb45439781311a1d406c881f1f2f14bb3e63bc106e5cd5781382fa2a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd204b58f48537425f869e643d382ba6877b16d37424f321e9c069b2dae077f17d4c558fcb43c12d67d208ae9585152b29667af9b38c3bf65b6d162955d8a81cb24c2769eec3745269a6092194594a3214c46295355cfa0f45416b267c78e45ac89215d3d3613a127615d5420e98b6910fe05e84d03d93153a0e826130c7851f9a6232b427424f321e9c069b2dae077e86ad0c407869e643d382ba686be48e2a2ec9851901055c8b2913d93153a0e82e027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d14642fc262ddc0e0dd218b5b74842b1f96878c5adba421f963ee3f3c4b37d9550d130a5b8454269a698686a664a8f94d9698475692a0e50108f77994d70859b3a727466cbd38021aa2aeaed0bbe729d68103676ac1c2d0910d3cc87a70574d0d227a4a22115d2aca599ebe689852dc2375455d5da177ce53ad0205ad098b17105e84d03d93153a0e826308b1f96878c5adba421ba127990f4e034d96d703bf435686202ba6870926ca6aaa1d55b50669c542cdf655472f7463e8cc0a98febb9c418b34e31dd80b7948b6d345792d43be7c48fe0535dc1b3143da8c94953e6adb29b513105dd07b1a9e950251d3a0e128930b3c2ee9b2cae08b008c6529c231f46606c881f1f2f14a63faee7106e5cd5781382fa2a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd204b58f48537425f869e643d382ba6877b16d37424f321e9c069b2dae077f17d4c558fcb43c12d67d208ae9585152b29667af9a2614b708dd515757685df394eb40816b4262c5c417a1340f64c54e83a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8bb2614640415722ca44f64c54e83a0b809f5c0000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_42 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 16666000000001) : False := by
  refine byStream h miss 25 0x5f332a4b88c753881c8e4712d637a1727a92d53d204dee9e20b9394544dc9de212acaec09f3a28737ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba42158fcb43c62d14642e23f487e0e0dd218b5b74843f2c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1a58fcb43c12d67d208ae9585152b292e66feb3efaaa2774d6e0540c47678ec3a0984c61163f2d0f18b45190b88fd21f838374862d6dd210dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b815d34384936535594d56f46c25c64e999c2baed315d5a072f19b09aa4ac385748ceae851cfa22701440649978a6f14c154de5b2d36da1633544ea15d21a649672c8fdb2944e8cede86eaeaa111d05f291133ac5824b2f1496f103c92ae1e1400c2159deb03aa6ad0cd38a68b59438aa6f2d969b6d0b19aa2750ae90d324b39647ed94a274676f4375755088e82f948899d62c125978a4b7881e49570f0a004054dcb30c28e8d11791997337e0aa09d1b097193a6670aebb4c575681cbc66c26a92b0e15d233aba1473e889c051011a750654d99597ca0664f8b25265a5ba3bbd0d75d742c8740b5c880b38c28e8d10f913283167af9744ee9adc0e85909599eb02b150e65ccdf80a83f2a6459c61474688bc8b9412b27f2ccb9112be89dd35b806c31e9290d1c72e5086bccb59bec4459bbe5583e277e291ed5105e05f454c54c74c7d8ab945c06b1f96878c5a28c85c47e90fc1c1ba43169c24f321e9c069b2dae077f1ba4096b1e90a6e84bf0dd093cc87a701a6cb6b81dfa1ab431015d343bd8b69ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8bea62ac7e5a1e3168a321711fa43f0706e9025acfa4115d2b0a2a585152b292e66feb3efaaa2774d6e0540c47678ec3a0984c2618f0a3f34c465684e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d3435f2c7e5a1e3169c2902ae551452aca4b99bfacfbeaa89dd35b8150311d9e3b0e82617013eb80077118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4316b6e908563f2d0f18b45190bf098b77038374862d6dd210fcb1f96878c5adba421ba127990f4e034d96d703bf435686202ba686963f2d0f04b59f4822ba561454aca599ebaa66f5626a66c0a1b0b6e3b8553d6184d03d93153a0e8261318458fcb43c62d14642fc262ddc0e0dd218b5b748437427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0e124d94d56535550eaada8334e2a344dca2a3191e58e499307431711d5a2a1b0b6e3b8553d63816b24fd0ac0ac5c7b682d6a90d1a497ebe6d54b555ccb59f68208e896b4cfbf8c314f9aab05d48b85c95a1a66cf9580d24bf5f36aa5aaae65acfb4104744b5a67dfc618a7cd5582ea45c3989606549460f87192e58ea99b07425334b543616dc770aa7ac309c17d1531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e9025ac7a429ba12fc37424f321e9c069b2dae077e86ad0c40574d0ef62da6e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba4096b3e904574ac28a961454aca599ebaa66f5626a66c0a16cbb2fb8553d6184d03d93153a0e8261309863c28fcd31195a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0d7cb1f96878c5a70a40ab954514ab29667aea99bd589a99b0286b2e76ec154f5861340f64c54e83a0985c04fae00edf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4316b6e908563f2d0f18b45190bf098b77038374862d6dd210fcb1f96878c5adba421ba127990f4e034d96d703bf435686202ba686963f2d0f04b59f4822ba561454aca599ebe6cc5cc6bd9ca4be44606d881ea64ca8b284a6a12973d31911016b487534b9251f95998b0d1f7cad3cc542cb2d96db0b7a6ea6a62f0a67e95abaa842e05c88bc9969b6d050a11238f5211982544728105e86e84d03d93153a0e8261318458fcb43c62d14642fc262ddc0e0dd218b5b748437427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0e124d94d56535550eaada8334e2a5e513e9aefaa868be6a4b541314d770c542cd975f072f287b50fc0af8ab373968f20e3852fa3e543f2a1c2be87290c53d8c52e88d2651a6754df4a9146648e966c263274c22a16655661bd448aaad729ca52d00339e23fc8ba25556b60081415d745518592e001062e0c5c64a2bd4cfa6bbeaa32c9929178f9a15692e89fc1ba1015cc6bd384effc6537a391733bb04d6acaaeb5821543976720722e677609df5027650e5d9c8152bd4fcba2a5cd969f4d06c3c4a58c6830e0ece10b942bb9cb4790728810155e513e9aefaa868be6a4b541316d7702c9671860aabb026734513e9aefaa868be6a4b541929178f9a15692e89fc1ba08796194db0b94398a523a846f6313d2204a54f9ab6ca6d44c41e74185985b97725289903e1c542cd975f072f287b50fc0af8ab373968f20e3852fa3e543f2a1c2be87290c53d8c52e88d2651a6754d76df45518592e001062e0d4f9326565932522f1f342ad25d13f8374202e68cca6f4722e677609ad5955d6b042a872ece40f4efa813b2872ece40a95ea7e5094d77e87a1af459061c1d9c2172884f50be86edec627a44094a9f356d94da89883ce820bc0dc09c17d1531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e9025ac7a429ba12fc37424f321e9c069b2dae077e86ad0c40574d0ef62da6e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba4096b3e904574ac28a961454aca599ebe6cc64ad533eabee1d606d881ea6d8a48e69bdc4cd205ad317e2e785e86e84d03d93153a0e8261309863c28fcd31195a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0d7cb1f96878c5a70a40ab954514ab29667af9b31235c5e4c622ec4ef0667c808cdd2b81b6207a99235c5e4c622ec4ef0667c808b8ca539f99af1f382d771d0823164ffc4ad9f20251d355b0d1416b227c6cb7de6c1dd85e86e84d03d93153a0e82617013eb8000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_86 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 166666000000001) : False := by
  refine byStream h miss 32 0x17ccca92e231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210ac7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba421f963f2d0f18b45190b88fd21f838374862d6dd210dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b815d3434b1f96878c5a28c85c47e90fc1c1ba4096b3e904574ac28a961454aca4b99bfacfbeab59b8a3f144365371a61148b7cd3d171a09110e77c47189e6391e8150311d9e3b0e82613098c22c7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba421ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab292e66feb3efaad64a3dc50da7bf52e0445b89b61170d65535d63990b7125c7339297e7b2b1791bde4e04e9e5d7e931c2a312864af11c2925fc5e03be6f00ec61f94219697187a0540c47678ec3a0985c0ae9a1c249b29aaca6ab29aadb4bf298cf927a813567b1d6e5e86c710acef581d53568669c546737de60a9f1a4a2d16fa19321bc4a84e70ac859503922d454ddcbc5b3f26cbcd3f84f828c951b2f34fe08d85dcca8cdcd32e99ff0961675c3d7818d35d34d09078b5192a365ee9bc11b0bb99519b9a65d33fe12c2ceb87af037486e9d162947e8145a2df40e666c93671f9172cbe08fa2b1516739463a88813254e5dc542d92d3a7d955c219d45c828b2d96db8d8f799557482d14d951b6e02fb84ef09c1abc45c3cb946caac60345b33766616d570a55aaaa02825f0a44c5af83e8bc2ec98f33de6555d20b4536546db80bee13bc2706af1130f5851b2ab1814309866e6ca6daec24f0a52e3965764ae59447211701f1bdf82382e75f935e2d9f9365e69fc27c1464a8d97ba6f046c2ee65466e7343ded8c9f1cc2281c52339b0a75a442bc928ce5696177d570cf04d2581ddedf19e2ee83d688ab16b41706a19b2c0ca422519151f6a8f03d365c4f381c481e6a339cb3c90b547862d364b4f1836e865284f663a3994f304af3d612c2ceb87af03448339718ddf3a4409c67c933355f351588664f4e0550474ef0e2d7cd20770ca991789e735d16cb6d46c05f2e4d78b67e4d979a7f09f05192a365ee9bc11b0bad154d6bdd41e9e2dbdda0987af034483396e8ac545994752a6e2055170150b5e818c7f38d96de6f80816d32265062cf5f2f5978c533a6dae9a7168ef50aeba17a0a0d169b7d04633e49ea04d59ec75b97a1b1e81d0b212b33d60562a16f12a139c2b216540e48b51fe823999b24d9c7e45cb2f823e8ce6b3179221166e0c5246e50fc143d9489e9c3c2e8f4329ac3dbba91834a23cd7798eb2abaeb17450a8a2500e4045148b2c9d11d829f98efd10f514d5ca96d3ba828e25308810fb9845c07c6f7e08e0b9d7e4d78b67e49979f6d89f05192a267e6db6119cab2eb00d120ce5c6377ce9102719f24ccd57cd458cd38b47388292d85464b89979f6d84672acbac02bea1cd79692aa85c52b42ab80e008664f4e01507e54c8bc4f39ae8b65b6a3602f9726bc5b3f24cbcfb6c4f828c95133f36db08ce55975806890672dd190fce1e57319467cbd2a7a940223cbd91067f0b5e468226537dbc9c59fa522baad1cc4d3983d4745394abceaeab4633bd2712d5195e389535d68c87e8453a96a9b50d2c3a66ac05a8fa41a58590003be22c3a18a2ca44d684a62dd341a5d16ca9ef503e8aa02a8b80a85af40c63f9c6cb6f37c040945a2df41a645ca09593f1a7e4c895facbc6299d36d74d38b477a8575d0bd05068b4dbe82319f24f5026acf63adcbd0db265a6eab17369e04e838c02f84e4f1e003618f49486ce6dadc435e876d13821666364c2f02fa2a62a62a63a63ec55ca2e0358fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b58f48537425f86e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0ae9a1dec5b4dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877f17d4c558fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd204b59f4822ba561454b0a2a585152b292e66feb3efaaf44f8bfb81ba7750150311d9e3b0e826130984c31e147e6988cad09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a559497337f59f7d5752fcb4a86e50d600a8188ecf1d874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741702ba686be58fcb43c62d14642e23f487e0e0dd218b4e1481572a8a29585152b292e66feb3efaaea5f96950dca1ac0150311d9e3b0e826130b809f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba421f963f2d0f18b45190bf098b77038374862d6dd210dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d3434b1f96878c5a28c85f84c5bb81c1ba4096b3e904574ac28a961454aca599ebef4e4eac81ea6667656252ce93d1522ea0a63f4c63d7110b8f395a32b535d77b014621ed93aeb2f0cb3fe4443d39aa01ba1340f64c54e83a0984c26308b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4316b6e9086e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebef4e4eac81ea666754cf757415d466289d41ce21edf3313be3730ce51ae779d3e3a18a30c6fe5c201ba1340f64c54e83a0985c0ae9a1c249b29aaca6ab29aaa87556d419a7152b251b6a18a9f178aaf9cdb990dbe2cf3b19b3bb084a747ce410468b8dbf062e0c5c18b8c94578cadf458202ab11d694af33d9cc37a8c47c595029e20bc6bd8e41345c6df82c67a933397f3511045cebfc6ef9d820a818494fc48555d8133a33d4b4ad6730dea31b9f9385750ea1f2de2db0e15b489061f07208e393c4345f8ce7373b1f991320a2e0fee7c82e8c2d171b7e0f9b13207c38a9f178aaf9cdb990dbe2cf3b19b3bb084a747ce410468b8dbf062e0c5c1a9f2666245c5623eddcec79643f478218d430a7a701b81382fa2a62a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b58f48537425f86e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1dec5b4dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877f17d4c558fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b59f4822ba561454b0a2a585152b29667afac3aaaaf0ceb923a15dc0b507a961d5d578a63e9a3bb4f3151cac3117698eab0d56574442ac48bae46b6736de433fde3d476202d08f58eaf1d8061ba1340f64c54e83a0984c26130c7851f9a6232b427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f2c725796edbcd6757756275b98b53104492cdcfd58245f401eeadf8491b8cbea8695112a0272e5e4035e4acfae6a812678c8a387bc2db6da00f51ba69a6fa0fae99eeae8a5b8cdc65754214392097e2b90f8cb52ac8465287241a4850dd09a07b262a741d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1af963f2d0f18b45190bf098b77038374862d3852055caa28a561454aca599ebe58e4af2ddaf3376cec05f367f6c08a89750631d8a713ae895f328294d533a803dd5bf0922d138c7e29c58ade1af3e653c7ce09a63f0c9c9851932214d8c99a94274051c3451c3de16db6d007a8dd34d37d07d74cf757452dc65a2ac5112a6650a82872412fc5721f196a55908ca50e483490a1ba1340f64c54e83a0984c2e027d7000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_87 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 666666000000001) : False := by
  refine byStream h miss 25 0x1c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652cb98b4d1831350a889f1f902dd150e651b2aa1a9232dc6df181c918501da0632b17361d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0ae9a1dfc6e90c5adba42158fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d6dd210fcb1f96878c5a28c85f84efa3c1c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e9086e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca593254e79463990ec82e39ac0627a1fd52fd2fa31f0ae9035e32ecaeb03b40c6562e6c3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b815d343bf2c7e5a1e3168a3217e13be8f0706e90c5a70a40ab954514ac28a9594b264a9cf28c7321d905c73580c4f43faa5fa5f463e15d206bc65d95d6076818cac5cd874130985c0ae9a1a58fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b59f4822ba561454b0a2a585152c28a9594b27c9679dc171cd60313d0ffd150e5606bd85dd1d6076818cac5cd874130984c261318458fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d6dd210dd09d09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b2e62d3460c4d42a72d168aca093e46631f662133bde3d450bca3d85880902dd785648d6ce6dbc8652a113c076818cac5cd874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741702ba6877e58fcb43c62d14642fc277d1e0e0dd218b4e1481572a8a29585152b2965cc5a68c189a854e5a2d1594127c8cc63ecc42677bc7a9998b7d10b101205baf0ac91ad9cdb790ca5422780ed031958b9b0e826130b81e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2965cc5a68c189a854e533da6cb49b68231b86345fbd32db6df1312d97934f099f94d525e81f9bdb1f5edb042063c8cb51bec4f8b5354805e254caab88155f3a9a73b6537437314f8912a28507111882f41196e37d88b81bc127d497ad284816ebc2b2273529f4d54b681c75788822780ed031958b9b0e8261702ba6877e58fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e1481572a8a29585152c28a9594b2e62d3460c4d42a72d168aca093e4623a4db7133bdd2935d60240b75e159235a39bef3194a844f01da0632b17361d04c26130b815d34384936535594d56535594d565355b4e591536e8c4fa7c282aa8337e2a951fea89915368a0c5d66434b97d1555633bdeb100564b6cc6c3c59a6972fa1c8b82722a68941915368a0f0a97f5046595cc5233bdeb1005f454c54c54c54c54c74c7d8ab945c06b1f96878c5a28c85d8552e237b35e6e7193ac5c218fc530706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652b0aadc46dc9d62e071a8b57831f5ca27958d081909da3b874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741702ba6877f1ba4096b1e90a6e84bf0dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594aa321a89791b4cb516da75872b13070268a31b5c1d327b8c54f8aa0c7d7f8ac492b1c56096d5197b35841958f2537730820642768ee1d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0ae9a1df963f2d0f18b45190ba8a92970431f8a60e0dd218b4e1481572a8a29585152b2954643512f236996a2db4eb0e56260e04d14636b83a64f718a9f15418faff158925638ac12daa32f66b0832b1e4a6ee61040c84ed1dc3a0984c2e0574d0ef62da6e84e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca57c2a9f130635746323dc54dc557b2a018faec94553a4a74077e103213b4770e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0574d0efcb1f96878c5a28c85df0aa7c4c18d5d18863f14c1c1ba43169c2902ae551452b0a2a5652be154f89831aba3191ee2a6e2abd9500c7d764a2a9d253a03bf081909da3b874130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594af8553e260c6ae8c647b8a9b8aaf654031f5d928aa7494e80efc20642768ee1d04c2e0574d0efe2fa98ab1f96878c5a28c85ba759652218fc530706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba4096b3e904574ac28a961454b0a2a585152c28a9594993acb2a0f169974df753444a1a4e88bb1444a99942a14a7d9abb929aa66d02015bbca080bd26782bb53657750d17f2d0ca6f719ea445ec8dc2f421a3ae56762c233ca9fe5070b840c7d770b6e26c538f2d535a28a2cc505d4146715e7c20642768ee1d04c26130984c2618f0a3f34c465684e84e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545317a63b020ab916522622f4c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4f9e89709a5694d533a8105436280ee54787ac93a7e4540c45e98ec3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b815d343bf2c7e5a1e3168a3216d1fa5661b9422b24e8791b0706e90c5a70a40ab954514ac28a95949f3d12e134ad29aa675020a86c501dca8f0f59274fc8a8188bd31d874130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a55949f3d13213f52c82a1b140772a3c3d649d3f22a0622f4c761d04c2e0574d0efcb1f96878c5a28c85b47e95986e508ac93a1e46c1c1ba43169c24f321e9c069b2dae077f1ba43169c2902ae551452b0a2a585152b293e7a25c2695bd28bd1504150d8a03b951e1eb24e9f91503117a63b0e826130985c0f0dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a55949f3d170f65750ae332a555505e6892f18d17ef4cb6db7c4c4b6566dac267a14f1adc2db6db019a57cc8818caf40e6f8e703e2bc1dca8f0f59274fc8a8188bd31d874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741702ba6877e58fcb43c62d14642da3f4acc372845649d0f2360e0dd218b4e1481572a8a29585152b293e7a2e1ecaea15c6654aaaa0bcd12722f1366ca87a1781cdf1ce07c5783b951e1eb24e9f91503117a63b0e826130b815d3435f2c7e5a1e3168a3216d1fa5661b9422b24e8791b0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a70a40ab954514ac28a961454b0a2a56527cf44c84fd4b20a86c501dca8f0f59274fc8a8188bd31d874130984c2617013eb8020b937ccca92df293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba43169c27427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1dfc6e90c5adba42158fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b5b74843f2c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5adba421ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667af999b15335672abe9b2db69b141b73950621edc2679cd089591d703572e24660eb25f70f0bb01340f64c54e83a0985c0ae9a1a58fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b59f4822ba561454b0a2a585152b29667af999b15334f9ca19942f03645998b3710ac5d4da1887b34966c5c1c633d2c0de4e9e9baeb182a40dbc4c2f980b4af50afe2dca58be841c2ec04d03d93153a0e826130984c61163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d6dd210dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d7ccc55155d69830a8cb4dbe863f3c7f09110f75155d29845a7d4f0dd2278009a07b262a741d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1df963f2d0f18b45190bf098b77038374862d3852055caa28a561454aca599ebe662a8aaeb4c185465a6df431f9e3f848887ba8aae94c22d3ea786e913c004d03d93153a0e826130b815d34384936535594d56535594d5543aab6a0cd38a9f154a8fe544c8a9b45062e0c5c65234ac05acec537ca411b6a129c9d5903e7c7cc8a9b45062e0cccc8a9a150431d09c17d1531531531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba4096b1e90a6e84bf0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d7a8c86a25e4532f13cdd4abca53b86d355d3b04c249c7a9c4e120d366caeb816453da2e014a99558d0a99f9974d75af43cb9c4e38ae0a2a151401991bc6d355d7b0bef9039051dd4f7aa70bce378703294972f2c0d8bfb4581bf20b1d2c9a03b7293e5a0b0aacbc4c1c14c7d3a75dd6a11eea65e4dcc1ae3e2b13ca8736825b265e279ba95794a784d7ac44241a6cd95d702c8a7b45c029532ab1a1533f585571a60dfa57c332348f7097613e8866f163e92efbe50b4783c17e41c828eea7bd51e5e2dbc38194a4b979606c5fda2c09b9058e964d01dd615537841958f25377308309a07b262a741d04c2e0574d0ef62da6e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebdf0aa7c4c18d5d20a63e9f3f445e33d47468b2d4642da0c5609a3d0a6cd0f81a94325154e929d01dc861340f64c54e83a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d343bf8bea62ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e9025acfa4115d2b0a2a585152c28a961454aca599ebb2759654298facf158cc917c5375b5307b50829b7e71e9c79669bed45451a8118dff08bd828ce2bcd061340f64c54e83a0984c261309863c28fcd31195a13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667aed535a56d07db4abe94c12d1da28b03935b205436280ee799df8b84de15c65290f4284d03d93153a0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0efcb1f96878c5a28c85f84c5bb81c1ba43169c2902ae551452b0a2a5652ccf5daa6b4ada0fb6957d2982573e2d9c0726b640a86c501dcf33bf1709bc2b8ca521e8509a07b262a741d04c261703c37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5daa6b4ada0fb49d5557870d84d713a0f8af077fcb73d349eefdb227e5cb4dc6832c151a3655740f9c4f2f999309e53190e71cc42f4925b2db3bb0b979043878ed36d843fa66c5b1cbdef066cb6a829a0afdc48295d01009bc2b8ca521e8509a07b262a741d04c2e0574d0d7cb1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c2902ae551452b0a2a585152b29667aed535a56d07db4abe94c1f4a3a25c150d8a03b9e677e2e137857194a43d0a1340f64c54e83a0984c2617013eb8004 ?_
  decide +kernel

private theorem tree9_43 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 66666000000001) : False := by
  let d := x/10^14%10
  have hx : x%10^15 = 66666000000001+10^14*d := by
    rw [show 15 = 14+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree9_86 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree9_87 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree9_18 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 6666000000001) : False := by
  let d := x/10^13%10
  have hx : x%10^14 = 6666000000001+10^13*d := by
    rw [show 14 = 13+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree9_42 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree9_43 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree9_6 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 666000000001) : False := by
  let d := x/10^12%10
  have hx : x%10^13 = 666000000001+10^12*d := by
    rw [show 13 = 12+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree9_17 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree9_18 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree9_7 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^12 = 802000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem height9 (t : ℕ)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^9*t)^k)) : False := by
  have h : (1+10^9*t)%10^12 = 1+10^9*(t%1000) := by
    have u : 1+10^9*t ≡ 1+10^9*(t%1000) [MOD 10^12] :=
      ((Nat.mod_modEq t 1000).symm.mul_left' (10^9)).add_left 1
    exact Eq.trans u (Nat.mod_eq_of_lt (by omega))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at h; exact tree9_0 miss h
  · rw [h1] at h; exact tree9_1 miss h
  · rw [h2] at h; exact tree9_2 miss h
  · rw [h3] at h; exact tree9_3 miss h
  · rw [h4] at h; exact tree9_4 miss h
  · rw [h5] at h; exact tree9_5 miss h
  · rw [h6] at h; exact tree9_6 miss h
  · rw [h7] at h; exact tree9_7 miss h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_88 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 20000000001) : False := by
  refine byStream h miss 21 0x17118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e472391571365af027ab91b32308305c99261e53420b937ccca937935df70a912d2e783518f2d08a51f9a7d0b11d657606e1ded26fb2b126c01dcd4634b422799c1515d1ead26fb2b09b4343f6f0f6a4ec3ee52d16b70557faa02dd828b5d1946457c9b277866c20c8d791843ad18e2aced14d84e0e47b28a21d65dd5d63b27d87ca13e72b49aacac4ece3d7dc6e00105c9be66549691b51fa82915d2d105c9aaca45a75765211674fd383de4d77dc2a44b4b9e0d463cb422947e69f42c47595d81b877b49becac49b00773518d2d089e670545747ab49becac26d0d0fdbc3da93b0fb94b45adc155fea80b760a2d74651915f26c9de19b083235e4610eb4638ab3b4536138391eca288759775758ec9f61f284f9cad26ab2b13b38f5f71b800082e4e51132e98d5ddc463a9c40e4722ae26cb5e04f572366461060b9324c3ca684172728a89b93bc425595d813e7450e691b51fa82915d2d105c9aaca45a75765211674fd383de4d77dc2a44b4b9e0d463cb422947e69f42c47595d81b877b49becac49b00773518d2d089e670545747ab49becac26d0d0fdbc3da93b0fb94b45adc155fea80b760a2d74651915f26c9de19b083235e4610eb4638ab3b4536138391eca288759775758ec9f61f284f9cad26ab2b13b38f5f71b8000ee231d4e20722ae26cb5e04f572366461060b9394544dc9de212acaec09f3a2875e4d77dc2a44b4b9e0d463cb422947e69f42c47595d81b877b49becac49b00773518d2d089e670545747ab49becac26d0d0fdbc3da93b0fb94b45adc155fea80b760a2d74651915f26c9de19b083235e4610eb4638ab3b4536138391eca288759775758ec9f61f284f9cad26ab2b13b38f5f71b8007691b51fa82915d2d105c9aaca45a75765211674fd383de4d77dc2a44b4b9e0d463cb422947e69f42c47595d81b877b49becac49b00773518d2d089e670545747ab49becac26d0d0fdbc3da93b0fb94b45adc155fea80b760a2d74651915f26c9de19b083235e4610eb4638ab3b4536138391eca288759775758ec9f61f284f9cad26ab2b13b38f5f71b80000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4613147912a27d4084ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e472391c8ab89b2d7813d5c8d99184182e4c930f29a105c9be66549bc9aefb8534986fb2a6117d206131479233a4610857cb4f7861e543fa823f10e85acabecac3f8ec4f98a8c253144f6b1e003b984c51e48ce9184213cce0a8afce5c9f5f39e5f10ca8f14b6c905d4057a1f861e543fa824f1068687437594b1a1ff950f8a0d146363d85bb0516ba328c8af93d8e4f4dc4191af23087636536d3e0986fb2a6147d205731167a0eb2eea6b1d5257e4d3ca87f504c6a10e44f699e026ca2da6453b549a28bdd1064acaaf14b6c905d50fc23700082e4df332a4b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727d7ce797c432a3c52db24175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2abc52db2417543f08dc00041726f999525c463a9c40e455c4d96bc09eae46cc8c20c172728a89b93bc425595d813e7450ebc9aefb8534986fb2a6117d206131479233a4610857cb4f7861e543fa823f10e85acabecac3f8ec4f98a8c253144f6b1e003b984c51e48ce9184213cce0a8afce5c9f5f39e5f10ca8f14b6c905d4057a1f861e543fa824f1068687437594b1a1ff950f8a0d146363d85bb0516ba328c8af93d8e4f4dc4191af23087636536d3e0986fb2a6147d205731167a0eb2eea6b1d5257e4d3ca87f504c6a10e44f699e026ca2da6453b549a28bdd1064acaaf14b6c905d50fc237000ed236a3f50522ba5a20b9355948b4eaeca422ce9fa707bc9aefb8534986fb2a6117d206131479233a4610857cb4f7861e543fa823f10e85acabecac3f8ec4f98a8c253144f6b1e003b984c51e48ce9184213cce0a8afce5c9f5f39e5f10ca8f14b6c905d4057a1f861e543fa824f1068687437594b1a1ff950f8a0d146363d85bb0516ba328c8af93d8e4f4dc4191af23087636536d3e0986fb2a6147d205731167a0eb2eea6b1d5257e4d3ca87f504c6a10e44f699e026ca2da6453b549a28bdd1064acaaf14b6c905d50fc237000020b939444cba635777118ea710391c8e455c4d96bc09eae46cc8c20c1726498794d082e4df332a4de4d77dc29a4c37d95308be903098a3c919d230842be5a7bc30f2a1fd411f88742d655f6561fc7627cc5461298a27b58f001dcc2628f246748c2109e6705457e72e4fb51f34cf065428a652542ea02bd0fc30f2a1fd41278834343a1baca58d0ffca87c5068a31b1ec2dd828b5d1946457c9ec727a6e20c8d791843b1b29b69f04c37d9530a3e902b988b3d0759775358ea92bf269e543fa82635087227b4cf0136516d3229daa4d145ee8832565528a652542ea87e11b8004172728a89b93bc425595d813e7450e7118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc003b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc0000ee231d4e2072391571365af027ab91b32308305c99261e53420b9394544dc9de212acaec09f3a287348da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc00077118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc003b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee14d261beca9845f48184c51e48ce9184215f2d3de187950fea08fc43a16b2afb2b0fe3b13e62a3094c513dac7800ee6131479233a461084f3382a2bf39727da8f9a67832a1453292a175015e87e187950fea093c41a1a1d0dd652c687fe543e2834518d8f616ec145ae8ca322be4f6393d3710646bc8c21d8d94db4f8261beca9851f4815cc459e83acbba9ac75495f934f2a1fd4131a843913da67809b28b69914ed5268a2f744192b2a9453292a17543f08dc00000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb8199168cc56ae16dc3d813ace04516ba328d916f26d8c118ef26bb290b42118e126caef0b42118e126caef0b42118e126caef0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea309ea3c895136a04118ed26fb2b0b42118e136cae90b42118e136cae90b42118e136cae90b42118e136cae90b42118e136cae90b42118e136cae90b4211ee136cae90b241d455d5d81325784de13e72391c8e472391c8e50f852bdc2dff1c0b849adc14b53d0b933296935b830dc8f105c9be665496cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a460020b937ccca92e73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800105c9be665497118ea710391ca1f0a57b85bfe38170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46000082e4df332a4b88c753881c8e47287c295ee16ff8e05c24d6e0a5a9e85c9994b49adc186e47882e4e515137277884ab2bb027ce8a1ce73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b0114496918001dc463a9c40e47287c295ee16ff8e05c24d6e0a5a9e85c9ca2a26e4ef1095657604f9d1439b2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800ee73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94b45efe3c1407950fea07ce797c432a3c52db2417504ccd5e6482b0b6e1ac0e99917f2c2db86b0114496918000041726f999525c463a9c40e472391ca1f0a57b85bfe38170935b8296a7a1726652d26b7061b91e20b937ccca92d969b4f894b45adc1d0df658c627dc5763bc517ba20f854a5a2f7f1e0a03ca87f503e73cbe21951e296d920ba82666af3241585b70d6074cc8bf9616dc35808a24b48c004172728a89b93bc425595d813e7450e7118ea710391ca1f0a57b85bfe38170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a460000ee231d4e2072391ca1f0a57b85bfe38170935b8296a7a1726652d26b7061b91e20b9394544dc9de212acaec09f3a28739cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600077118ea710391ca1f0a57b85bfe38170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d17bf8f0501e543fa81f39e5f10ca8f14b6c905d41333579920ac2db86b03a6645fcb0b6e1ac045125a460000020b939444cba635777118ea710391c8e472391ca1f0a57c64a8665018e630a663e5e5e5c1931b3a208b8ca51bc8274d535c867ce553a6aa6e43d1421205c24d6e0a5a9e85c9994b49adc186e47882e4df332a4b65a6d3e252d16b707437d963189f715d8ef145ee883e1529fca9f550325433280c7f187331f2f2f2e19098280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9be66549739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7f2a7d540c950cca031fc61ccc7cbcbcb864260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c00082e4df332a4b88c753881c8e50f852be325433280c73185331f2f2f2e0c98d9d1045c6528de413a6a9ae433e72aa235d5751e8a10902e126b7052d4f42e4e515137277884ab2bb027ce8a1cd969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7f2a7d540c950cca031fc61ccc7cbcbcb864260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c007739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7f2a7d540c950cca031fc61ccc7cbcbcb864260a03ca87f50547cd33c1950a2994950ba82666af3241585b70d6074cc8bf9616dc35808a24b48c000105c9ca2a26e4ef1095657604f9d1439c463a9c40e472391ca1f0a57c44c2b6e818e6dcee64f59774748ce02a46448170935b8296a7a1726652d26b7061b91e20b937ccca92d969b4f894b45adc1d0df658c627dc5763bc517ba20f854a573e2fb2089856dd031fdb9c548c898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9ca2a26e4ef1095657604f9d1439c463a9c40e47287c295f1130adba0639b73b993d64d76563380a9191205c24d6e0a5a9e85c9ca2a26e4ef1095657604f9d1439b2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94ae7c5f641130adba063fb738a919130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52b9f17d9044c2b6e818fedce2a4644c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b01144969180003b88c753881c8e47287c295f1130adba0639b73b993c65d95d63380a9191205c24d6e0a5a9e85c9994b49adc186e47882e4e515137277884ab2bb027ce8a1ce73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94ae7c5f641130adba063fb738a919130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600077118ea710391ca1f0a57c44c2b6e818e6dcee64f19765758ce02a46448170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52b9f17d9044c2b6e818fedce2a4644c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800ee73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94ae7c5f641130adba063fb738a919130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a46000003b88c753881c8e472391ca1f0a57c28c6568418e664af0cbc48170935b8296a7a1726652d26b7061b91e20b937ccca92d969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9be66549739aa3f503b14b2bd0bc95aca8584d56561250b49adc1c565b8ed969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300020b9394544dc9de212acaec09f3a287388c753881c8e47287c295f0a3195a10639992bc32f1205c24d6e0a5a9e85c9994b49adc186e47882e4e515137277884ab2bb027ce8a1ce73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600077118ea710391ca1f0a57c28c6568418e664af0cbc48170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800ee73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600001dc463a9c40e472391ca1f0a57c28c6568418e664af0cbc48170935b8296a7a1726652d26b7061b91e20b937ccca92d969b4f894b45adc1d0df658c627dc5763bc517ba20f854a7231e4a70518cad0831fcc9de19b898280f2a1fd4151f34cf065428a652542ea0999abcc905616dc3581d3322fe585b70d6022892d2300105c9ca2a26e4ef1095657604f9d1439c463a9c40e47287c295f0a3195a10639992bc32f1205c24d6e0a5a9e85c9ca2a26e4ef1095657604f9d1439b2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a46003b9cd51fa81d8a595e85e4ad6542c26ab2b09285a4d6e0e2b2dc76cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b01144969180003b88c753881c8e47287c295f0a3195a10639992bc32f1205c24d6e0a5a9e85c9994b49adc186e47882e4e515137277884ab2bb027ce8a1ce73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a4600077118ea710391ca1f0a57c28c6568418e664af0cbc48170935b8296a7a172728a89b93bc425595d813e7450e6cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a53918f253828c6568418fe64ef0cdc4c1407950fea0a8f9a67832a1453292a17504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800ee73547ea07629657a1792b5950b09aacac24a16935b838acb71db2d369f12968b5b83a1becb18c4fb8aec778a2f7441f0a94e463c94e0a3195a1063f993bc337130501e543fa82a3e699e0ca8514ca4a85d41333579920ac2db86b03a6645fcb0b6e1ac045125a460000000a01463ca4c163378e60518ca5384523db4db17a7e82d19f1b0b5602b385e71b618463a4ba6f842d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f0000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_89 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 20000020000000001) : False := by
  refine byStream h miss 26 0x5f3a287388c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b3be87204188df55f43a8abc9aefb81f5154cc8f9d6702b9b85b713e04ab381145ae8ca3645bc9b628463bc9aeca42d0846384db2ba42d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e4722ae26cb5e04f572366461060b9324c3ca6841726f999526f26bbee1513fa3570553323e759c0ae68548ce64973812bfa16f2abb2c0fdc4d96bf8ec4f98a8c253144f6b1e003a2c8ab915047003b954cc8f9d6702b9b85b713e04f3382a2922ea28b5d1651e6181b28b6991c94f93523729df2d4f72184dea10f14778684f6f228988b310b9267aee4c8aed3dc0d8e4f4dc407b6536d360986fb2f6116b210ae622cf41a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d1651e6180d0d385b713e0144c8b7e43ac9aebac7b49aefb8734944aeb9614642dcea8a356f475596ca6da7c130df65ec22fe431edf5db28b69914ed5255957d97025290cc7a9a1f1b365251a6aba8f19d00550526c89f94782119c66d08253e526a288ab91740eca12198f5343e366ca4a34d5751e33a00aa0a4d6027a45a40b06454da6359ce3ab270fc237000020b939444cba635777118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee1513fa3570553323e759c0ae68548ce64973812bfa16f2abb2c0fdc4d96bf8ec4f98a8c253144f6b1e003a2c8ab915047003b954cc8f9d6702b9b85b713e04f3382a2922ea28b5d1651e6181b28b6991c94f93523729f239e5f4184dea10f14778684f6f228988b310b9267aee4c8aed3dc0d8e4f4dc407b6536d360986fb2f6116b210ae622cf41a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d1651e6180d0d385b713e0144c8b7e43ac9aebac7b49aefb8734944aeb9614642dcea8a356f475596ca6da7c130df65ec22fe431edf5db28b69914ed5255968f464e8577dc094b229955958acbc384ecd34bd4d160fb1db35b0051cba2cdc567e1c27669a5ea68302c6548ba6ea97a3359f194639b1b320e0b06454ee749ab83ab270fc23700003b48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee1513fa3570553323e759c0ae68548ce64973812bfa16f2abb2c0fdc4d96bf8ec4f98a8c253144f6b1e003a2c8ab915047003b954cc8f9d6702b9b85b713e04f3382a2922ea28b5d1651e6181b28b6991c94f93523729f239e5f4184dea10f14778684f6f228988b310b9267aee4c8aed3dc0d8e4f4dc407b6536d360986fb2f6116b210ae622cf41a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d1651e6180d0d385b713e0144c8b7e43ac9aebac7b49aefb8734944aeb9614642dcea8a356f475596ca6da7c130df65ec22fe431edf5db28b69914ed5255954e8ae48577dc094b229957957d8e0fb1d168e0051cba3ca28c705a4d77dc19a4a2575cee743138038c8e0b06454ee749ab83ab270fc237000000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee0664553323e759c0ae6e16dc4f813ace04516ba328d916f26d8c118ef26bb290b42118e126caef0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a118ef26bb290b42118e136cae90b42118e136cae90b4211ee136cae90b241d455d5d81325784de13e72391c8ab89b2d7813d5c8d99184182e4c930f29a105c9be66549bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e5791994b49adc184f44881f74abd6ed969b4f894b45adc1d0df658c627dc5763ac4a5be31ffa404f48b48760a85e469c123729df2d4f72182a57564e25e7a733a743968e535d3750829eba6ea91ceb2eeae908ea2fa1041525d7636074cc8bf94975d8d808a24b48c0005bb0516ba328c8af9364ef0cd84191af230875a31c4f1de6bb09c1c8f651443acbbabac764fb0f9427ce5095657508f9cad26ab2b159d89f714d88a6289ed53c0398dc0020b939444cba635777118ea710391571365af027ab91b32308305c9ca2a26e4ef1095657604f9d143af26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bc25595d424d803b9a8c696844f3382a2ba3d426d95de1368687ed395e46652d26b70613d12207dd2af5bb65a6d3e252d16b707437d963189f715d8eb129628e5d1e5146382d26bbee0cd2512bae6239c9f701c6471d82a1791a7048dca7c8e797d060a95d5938979e9cd9144cc8f9d6702c5f452b0bdcd9fe70188a9107eca442d087bacbbaba44451cce9a8e03cada4d77dc19c4a2575cc47393ee028c881054975d8d81d3322fe525d7636022892d2300016ec145ae8ca322be4d93bc33610646bc8c21d68c713c779aec270723d94510eb2eeaeb1d93ec3e509f39425595d423e72b49aacac567627dc5362298a27b54f00e637000ed236a3f50522ba5a20b9355948b4eaeca422ce9fa707bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e5791994b49adc184f44881f74abd6ed969b4f894b45adc1d0df658c627dc5763ac4a58a3974d1c61e6064e46dc9983c3e51c760a85e469c123729f239e5f4182a57564e25e7a73646a31c24d95de11443cab2778666caf54f0f367fdc05295f4115a2ff02899942816cbdcd9fe70188a9105fcac3af12be3102d188a91070972788d755342b8cd09afa2d16cb8db6c1e7127e63ac9811135d758ce402a27caf782d45d6fd607c8945a2a7a6bbe9a10f939c278d5f48819176a044f88ba8a9d9b0400081054975d8d81d3322fe525d7636022892d2300016ec145ae8ca322be4d93bc33610646bc8c21d68c713c779aec270723d94510eb2eeaeb1d93ec3e509f39425595d423e72b49aacac567627dc5362298a27b54f00e6370000280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b630463bc9aeca42d08463849b2bbc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f0000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_90 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 40000020000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_91 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 50000020000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_92 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 60000020000000001) : False := by
  refine byStream h miss 21 0x1c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108c709b657485a108c709b657485a108f709b657485920ea2aeaec0992bc26f09f391c8e47328ea91172649ef97cbce4585a20b937ccca93e43b231668ae72afc33a31f5d1974f289847e2050fc986eb29617d5233a463a4d97a3a9256f92627d458b979b4f02bbe71879857451c2c609f5179855329a6db065d4c80008347a0ea123e8194d5736836998db71838e3098a3dd09ce701ab1a5a37a4115ce55f867463eba32e9e51308fc40a1f930dd652c2faa46748c749b2f47524adf24c4fa8b172f369e0577ce30f2ce4b94d73b8e996d78d02858c13ea2f30aa6534db60cba9900010acbba9ac22d945b4c8e765e66107505312a46504e9aadb90883c52909523287850fcbce458645b4af58ba899515c7d3d35d94d040eb98f4d282e484a919413a6aaaf409c5d44ca8ae3e9e9aeca68c00105c9ca2265d31abbb88c753881c8e651d5222e4e515137277884ab2bb027ce8a1de43b231668ae72afc33a31f5a9d2b5a09847e2050fc986eb29617d5233a463a4d97d38b31f6e60dacc5a9946fc88251afc3709b19f631846358e2a6a42f187ac3b5eae08008347a0ea123e8194d5736836998db71838e3098a3dd09ce701ab1a5a37a4115ce55f867463eb53a56b41308fc40a1f930dd652c2faa46748c749b2fa71663edcc1b598b5328df9104a35f86e13633ec6308c6b1c54d485e30f5876bd5c10010acbba9ac22d945b4c8e765e66107505312a46504e9aadb90883c52909523287850fcbce458645b4af58ba899515c7d3d35d94d040eb98f4d282e484a919413a6aaaf409c5d44ca8ae3e9e9aeca68c001dce54fea80e657d5222b2aeb1715994cf50489cd17cbce4b8663f90ec8c59a2b9cabf0ce8c7d6a74ad682611f88143f261baca585f548ce918e9365f4e50bcd97836b316d25aa7a40ee4e2cec2586b3abb6e14f8f77046ff41ef0a3ee4c20020d1e83a848fa065355cda0da6636dc60e38c2628f742739c06ac6968de904573957e19d18fad4e95ad04c23f10287e4c37594b0bea919d231d26cbe9ca179b2f06d662da4b54f481dc9c59d84b0d85d755c29f1eee08dfe83de147dc9840042b2eea6b08b6516d3239d9799841d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62ea2654571f4f4d76534103ae63d34a0b9212a46504e9aaabd027175132a2b8fa7a6bb29a3000014028c794982c66f1cc0a3194a708a47b69b62f4fd05f39b6b10ca99a6636dc60a5312a465052219408c75934c9785a108c7093657785a108c7093657785a108c6d684128f6536c488ab2bb4165e3e2c7e00082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_93 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 80000020000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem tree10_44 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 20000000001) : False := by
  let d := x/10^16%10
  have hx : x%10^17 = 20000000001+10^16*d := by
    rw [show 17 = 16+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact tree10_88 miss hx
  · rw [h1] at hx; exact hitLeaf hx miss 7 (by decide) (by decide) (by decide)
  · rw [h2] at hx; exact tree10_89 miss hx
  · rw [h3] at hx; exact hitLeaf hx miss 9 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact tree10_90 miss hx
  · rw [h5] at hx; exact tree10_91 miss hx
  · rw [h6] at hx; exact tree10_92 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact tree10_93 miss hx
  · rw [h9] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_45 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 2000020000000001) : False := by
  refine byStream h miss 34 0x17ce8a1ce231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe875157935df703ea2a9991f3ace057370b6e27c095670228b5d1946c8b7936c508c77935d9485a108c709b657485a108f709b657485920ea2aeaec0992bc26f09f391c8ab89b2d7813d5c8d99184182e4c930f29a105c9ca2265d31abbb48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee1513fa3570553323e759c0ae68548ce64973812bfa16f2abb2c0fdc4d96b70ef5176df1093600e8b22ae45411c00ee553323e759c0ae6e16dc4f813cce0a8a48ba8a2d74d1c61e6064af0c4994b7a5bb93a0b2664d123b662463856532e39bd98db31890dc09399fb0a726ce8dbd01516cac2b58570cf70dc806e6e3cb2a3e3e736ce6198bd856512e21fcc6f18c2f1343aa1585bd1de2c003fc9ca14c770f8e2f4014778684f6f23918ca288b9368fd96d81ce44678ece3c6193be33610128969726947b3dc3e38bd004391eca2886a27c05bb0516ba328c8af93cce3b4644191af2308755e4d77dc0f68a2574d1c61e603434e16dc4f8051322df90eb26baeb1ed26bbee1cd2512bae585190b73aa28d5bd1d56d1912df9394298e112d2e78c7b7d77ce5517752ac2e98f6520e6c65f8db62437024e67ec136736de60ad31311aa24d82f17d284d511a2138bef0096b0f55af8343987e313c1604b6a743568a2e14dc1877e2463a63d94839b197e36d890dc09399fb0a726ce8dbd01516c9f309ea10cf70dc806e6e3cb2a3e3e736ce6198bb66128f74c75a941514c648f6e07c7c7a798c91edc05088672fc75284d511a2138bef00bc4d0ea85616f4778b0014c423e74d4aedd8918e98f6520e6c65f8db62437024e67ec29c9b3a36f40545b27cc27a8433dc37201b9b8f2ca8f8f9cdb398662ed984a3dd31d6a5054531923db81f1f1e9e63247b70142219cbf1d4a135446884e2fbc02f1343aa1585bd1de2c003da8dc000014028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8aa6647ceb3815cdc2db89f02759c08a2d74651b22de4db18231de4d76521684231c24d95de1684231b5a104a3d94db1222acaed05978f8b1f800077118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508c77935d9485a108c709b657485a108f709b657485920ea2aeaec0992bc26f09f391c8ab89b2d7813d5c8d99184182e4c930f29a105c9ca2265d31abbb48da8fd4148ae96882e4d56522d3abb2908b3a7e9c1ef26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bde75765224d803b9a8c696844f3382a2ba3d5e4d76521368687ece9c5c9c87ed68d397bc168c656ae16dc3d81722d34ba17b80af6f6805bb0516ba328c8af9364ef0cd84191af230875a31c5a9da28f09c1c8f651443acbbabac764fb0f9427ce56e26cade075765221674ebbc3700014028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231de4d76521684231c24d95de1684231b5a104a3d94db1222acaed05978f8b1f8003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d455e4d77dc0fa8d4634b422559c08a2d74651b22de4db14231de4d76521684231c26d95d2168423dc26d95d216483a8ababb0264af09bc27ce4722ae26cb5e04f572366461060b9324c3ca68417272889974c6aeed236a3f50522ba5a20b9355948b4eaeca422ce9fa707bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e5791ba6154fbcba6aa8585dd5520fc6c2d581674a6f554134f351d72760b1e04a271447f0a86231c47595d8158f9ccd65285e53ec2f64c45cdcf81a4509eb2ebada01677a1133600940f23e699e0caed6463c94e0a3195a1066edcc2513c35f99544bf1be729ee40801fe4e50a63b87c717a0081f74abd6eda3cd4bd0722ee462151772f48a8bb299c2dce89bce1f345e81ef2e9aaa1617755483f1b0b56059d29bd5504d3cd475c9d82c781289c511fc2a188c711d65760563e733595b16a6590bc9791c8f6514444993ec3e50b87d248c7159c63323ee4fae4f58bd498cb71a4c6d0bfb6b4c9abb016a1d543a8cd3c4bdced872fcaa93d57f906546dd094e62829584e6625853c8f66eb2da3253e13a47c6b782000a5bf482dc47b9dc987e918c8c3968c39a129b29600407770fee2943ab8111765758ce4027a8badbac059de844cd802503c8f9a67832bb5918f253828c6568419bb730944f0d7e65512fc6f9ca7b902007f9394298ee1f1c5e80005bb0516ba328c8af9364ef0cd84191af230875a31c4f1de6bb09c1c8f651443acbbabac764fb0f9427ce5095657508f9ca12acaeb0da3cd4bd07794976d5508678ec22e20e63700014028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231de4d76521684231c24d95de1684231b5a104a3d94db1222acaed05978f8b1f80000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_46 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 4000020000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_47 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 5000020000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_48 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 6000020000000001) : False := by
  refine byStream h miss 28 0x1c8e472391cca3aa445c9927be533378e616882e4df332a4fecd2a66cefa1c8106237d57d0ea2f9cdb5888c98d97103bc90e513c83cf9d2f5e00544c948a910ca0463ac9a64bc2d0846384db2ba42d0847b84db2ba42c907515757604c95e13784f9c8e47328ea91172649ef97cbce4585a20b939444cba6357773953faa03995f5488acabac5c566533d41227345f2f392e198fe43b2316874c7e7a740b9da701739ce025468c669395b1c0a155196d2e7a6c09d8319ce523c99c49c6778748ea9db026744de6099f195648ac93e4bdccb86099f12f78a377039f809e267dca0f743830d272a6383b89f0d1e83283a848fa065355cda0da6636dc60e24c68e881ab43a63f3d3a05ced380f26439582739c04a89188e513d425eb5cb2bc4a9f124583ab6d9d7d568669c542f225651a1da39b4f702aae8347009f795d8463349cad8e050aa8cb6973d3604ec18ce7291e4ce24e33bc3be5df558232fc6b304cf8c84fc8d5936e1caa3ce70ad79965f481d00516467912b28d0f46ee073f013c4cfb941ee87061a4e54c707713e2b26baeb08f475655555c3b8d041941d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62e135448c47289ea12f5ae595e254f8922c1d5ba8eb9768337625b65a6df63686386baeba3ad18351f75c4f7bf4634bea23158155741a3804fbcaec2319a4e56c702855465b4b9e9b02760c673948f26712719de1ea36e5da091cda998265c53b95265f546323dc35d75d19627bdfa31a5f51184c0ddc0e7e027899f7283dd0e0c349ca98e0ee27c564d75d611e8eacaaaab8771a083a87d1d34d57d040eb98f4d282e484a919413a6aaaf409c5c26a89188e513d425eb5cb2bc4a9f124583ab769c9d55066bc6f38c37d75517fcc1b0e873cf6c3e85ca4e9e3c0c451d0c3b145ceae83906a2d740a6b226537bab51b18c4bc2884cfb829a51c5a9a8aaa63125159a4f8851e96211d217e2c53465e12e634ab238a4bbabac2ba22f44de1ce51fc803bd8c627bc6463b1b922aae8347009f795d8463349cad8e050aa8cb6973d3604ec18ce7291e4ce24e33bc3da527662dccdb15070e4e3c8131e30e3f94d3172b86ee073f013c4cfb941ee87061a4e54c707713e2b26baeb08f475655555c3b8d041d43e8e9a6abe8c000280518f293058cde3981463294e1148f6d36c5e9fa0be736d62195334cc6db8c14a62548ca0a44328118eb26992f0b42118e126caef0b42118dad08251eca6d89115657682cbc7c58fc00105c9be6654973953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8be736d622326365c40ef243944f20f3e74bd78015132522a44328118eb26992f0b42118e136cae90b4211ee136cae90b241d455d5d81325784de13e72391cca3aa445c9927be5f2f391616882e4e51132e98d5ddce54fea80e657d5222b2aeb1715994cf50489cd17cbce4b8663f90ec8c59a251eda8b868fd53e8347a0ea123e8194d5736836998db71838e3d18cad089ce701ab344c8b9e1128f6d45c347ea9f42b2eeaeb08b6777e1da44d09b841d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62ea2654571f4f4d76534103ae63d34a0b9212a46504e9aaabd027175132a2b8fa7a6bb29a30000a01463ca4c163378e60518ca5384523db4db17a7e82f9cdb588654cd331b6e3052989523282910ca0463ac9a64bc2d08463849b2bbc2d084636b420947b29b62445595da0b2f1f163f000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_49 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 8000020000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem tree10_19 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 20000000001) : False := by
  let d := x/10^15%10
  have hx : x%10^16 = 20000000001+10^15*d := by
    rw [show 16 = 15+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact tree10_44 miss hx
  · rw [h1] at hx; exact hitLeaf hx miss 7 (by decide) (by decide) (by decide)
  · rw [h2] at hx; exact tree10_45 miss hx
  · rw [h3] at hx; exact hitLeaf hx miss 9 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact tree10_46 miss hx
  · rw [h5] at hx; exact tree10_47 miss hx
  · rw [h6] at hx; exact tree10_48 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact tree10_49 miss hx
  · rw [h9] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_20 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 200020000000001) : False := by
  refine byStream h miss 36 0x17ce8a1ce231d4e2072391c8e651d5222e4c93df2999bc730b441726f999527f669533677d0e408311beabe875157935df703ea2e339c6f30546f282559c08a2d74651b22de4db14231de4d7652168423dc26d95d216483a8ababb0264af09bc27ce455c4d96bc09eae46cc8c20c17272889974c6aef7935df70b794ac2982f9ce15888ce71bcc1519391932e8c8d1502e163fd35d54d083ca0b594bb6cb9d370149227175e9e8b9188b4542b68c96fb2c0517cc5091cea3ec559775f1869732aa6b0774cea02a8c8c97ca5785d41a22fba5f352e155ceaa9ac196bf105c0910690b5995c57872365ce9b80cf1238d47d8ab2eebe30d2e6554d60ee99d404f445f74be6a5c2ab9d5535832d7e20b80fa0739e6401dcb8ce71bcc151bca09e6705453653c722664570ae88d755d4343b6cb9d37014ba473a8fb1565dd7c61a5ccaa9ac1dd33a80aa32325f295e1750688bee97cd4b85573aaa6b065afc41702441ae8b6953b184e708033329aa6650391454f51f122e0ce0c5e489c5d7a7a2e4622d150ada325becb0145f3147970c42dd828b5d1946457c99873326620c8d791843ab952678ac7cf4d76a32255c16518280c252eba21d65dd5d23987b30a2a7a8f89170670365ce9b80bc9138baf4f45c8c45a2a15b464b7d96028be628f2e0b8491cec7cbca4b86a0014028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8b8ce71bcc151bca09d670228b5d1946c8b7936c608c77935d9485a108c6d684128f6536c488ab2bb4165e3e2c7e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2af26bbee07d4553323e759c0ae6e16dc4f812ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb8544fe8d5c154cc8f9d6702b9a152339925ce04afe85bcaaecb03f71365afa3b438b931079c77cc853500e8b22ae45411c00ee553323e759c0ae6e16dc4f813cce0a8a48ba8a2d747732e531061c5443f31f48b6d37c48c51de1a13dbc8e2662d422e4b732e5310626747e6e3352a3e146c03e3b7d361013b9bb2d302896ba10e2672d4e1a89f016ec145ae8ca322be4f338ed1910646bc8c21d57935df703da2895d1dccb94c418715103434e16dc4f8051322df90eb26baeb1ed26bbee1cd2512bae585190b73aa28d5bd1d565957b590c7b7d7dcdd929823a9e71df3227d40000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee0664553323e759c0ae6e16dc4f813ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d4553323e759c0ae6e16dc4f812ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb8544fe8d5c154cc8f9d6702b9a152339925ce04afe85bcaaecb03f71365ae766151220e73cc803a2c8ab915047003b954cc8f9d6702b9b85b713e04f3382a2922ea28b5d187b511e0c3d991314778684f6f230948a288b9287b532e0e399f33101c8ae51cca5a0853a7a8893942709d8e53ca2a116ca5db4c5c55d5a83b27a39b44b31f3a227c45b27df6542010233fe8acd358149d58f672241ed5d5b2efaea00f41124ac88d630cbeb9997cb02b110f2c928a05d81b6729996f35d87ab2a27119fa2b34d60527563d9c8907b5756cbbeba803d044c2b381eb38b006043094bae886a27c05bb0516ba328c8af93cce3b4644191af2308755e4d77dc0f68a257461ed44783434e16dc4f8051322df90eb26baeb1ed26bbee1cd2512bae585190b73aa28d5bd1d57b94ca3d94bc10a631edf5d239d8899b9730d40000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee0664553323e759c0ae6e16dc4f813ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0847b84db2ba42c907515757604c95e13784f9c8ab89b2d7813d5c8d99184182e4e51132e98d5def26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bde75765224d803b9a8c696844f3382a2ba3d5e4d76521368687ece9c5c9c87ed465c8c69198acf55811ca51f48235d55a2da59b04ed8e3b3c429b1145f673147e208cd71575958ce600af6f6805bb0516ba328c8af9364ef0cd84191af230875a31c5a9da28f09c1c8f651443acbbabac764fb0f9427ce56a32ca6e075765221674ebbc37000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a99b3be87204188df55f43a8abc9aefb81f51a8c696844ab381145ae8ca3645bc9b628463bc9aeca42d0847b84db2ba42c907515757604c95e13784f9c8ab89b2d7813d5c8d99184182e4e51132e98d5def26bbee15225a5cf06a31e5a114a3f34fa1623acaec0dc3bc25595d424d803b9a8c696844f3382a2ba3d426d95de1368687ed395e46595d234bd1cb0b5615d1dfa2b34d604a5b341c9b888ef117013f326e1f96c96dbec2bcf85d3d2d1a11c3a98b55d855c58cc498595cb4d8339f0a8cb51b6878d3d8cf95c89d11be2a9857e1c1f29a99a90fc928de59bcc8119a235456b09460b4246579aee100a14c988df2863760c262e54417727a618d420eacaf9a943df587df5f329be1859c69ecdcce38a5c03ec47ba6a6eba22d0f9e27866123cd4e19b44f0e4030b765741715e59bcc81191a3185912d2bd8e21abc9501680843f97aa289bcc56c4729bb42a0d105cc0d2cae5a6c19cf85465a8db43c69ec67cae44e88df154c2bf0e0f94d4cd487e4946f2cde6408cd11aa2b584a305a1232bcd7708050a64c46f9431bb0528fd41afe9c4c58e884fd660435b29b6db16975b2536ca14dc3945c29e8220834e07eca47ad03abaccc5b67a6a141ce7b8eec0ea62d5761794db72d4458cc498595cb4d8339f0accb8da5078d644fca364d90945b31bee20ff549eab3c0e6a021fa9cd59b02798c94514cc6bb882be053031f59b27e45a48ba8e57b7842779930392cdd4d341ae32299501162f1efe5a06aab0380285326237ca18dd83098b95105dc9e98635083ab2be6a50f7d61f7d7cca6f8e1f9cee01680843f97aa289b99bf497036baaf0d105cc0d2cae5a6c19cf85665c6d283c6b227e51b26c84a2d98df7107faa4f559e0735010fd4e6acd813cc64a28a6635dc415f029818facd93f22d245ca7e653c07259ba9a6835c64532a022c5e3dfcb40d556070050a64c46f9431bb0528fd41afe9c4c58e884fd660435b29b6db16975b2536ca14dc3945c29e8220865af36672c0195eb9f8baab04d434a06b704ad493213a347033b467f6ce10e6006f2207dd2af5bee65db930dd652c687bd3463fe4c3b368e0a448d64fe8acd3581294489657241ed27db2ebaaf03341a9e85e6cc2a2246748c218508fe96ba31033930df65ec28f2412e62a73415875d6563cb0b59a7c15b9f213a3470dd463d9e00533a3f371d76ca2da64189351032930df65ec28f240ae62bf243565dd6561cb0b5615d1dfa2b34d604a5b341c9b888ef117013f326e1f96c96dbec2bca463a8f91587d71d61c0a421fb291eb40eaeb3d1fea3ea59909445f7899f430189b5788bcc4af91421e5c4c8c10657ae7e2eaac1350d281adc12b524c84e8d1c0ced19fdb3843980345b69be0a32930df65ec28f2467fcde8efd159a6b0252d9a0e4dc7891eeb31d5d60ab32eae10f84c230841155a151f0a360a8f957b00016ec145ae8ca322be4d93bc33610646bc8c21d68c713c779aec270723d94510eb2eeaeb1d93ec3e509f39425595d423e72a8caee8c746687172622245b69be1460e637000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a118ef26bb290b4211ee136cae90b241d455d5d81325784de13e722ae26cb5e04f572366461060b939444cba63577bc9aefb854896973c1a8c79684528fcd3e8588eb2bb0370ef0956575093600ee6a31a5a113cce0a8ae8f509b657784da1a1fb4e5791f2634563378e614881f74abd6ffb34a99a87c295f222e96899e9aefa6843445e1094a66818e628c667889f117601205c24d6e0e4a6c8106237d57d0ea279e8b4919d232c3117e22ea2a766c0396ca6dbec2769ee5378f5046eaab47330ec28651cca5e086e0107543e14af91174b44cf4d77d3421a22f084a53340c73146333c44f88bb00902e126b7055d6d6136516d3229394848569c6f871e543fa824f9057151ea972eb2d6aea1eb7494ef5080119dab2c3117e22ea2a766c0396ca6dbec2769ee5378f5046eaab47330ec28651cca5e086e0380518f293058cde398424a8f94117cb4db685e9fa0c2628f240be5a6cb42550f852be445d2d133d35df4d08688bc21294cd031cc518ccf113e22ec0240b849adc15759582cf671fd6200016ec145ae8ca322be4d93bc33610646bc8c21d68c713c779aec270723d94510eb2eeaeb1d93ec3e509f39425595d423e72acca67a82873916a0e637000a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06646a31a5a113ace04516ba328d916f26d8c118ef26bb290b42118dad08251eca6d89115657682cbc7c58fc00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_21 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 400020000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_22 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 500020000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_23 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 600020000000001) : False := by
  refine byStream h miss 34 0x1c8e472391c8e651d5222e4c93df2999bc730b441726f999527f669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a45488650231d64d325e168423dc26d95d216483a8ababb0264af09bc27ce47328ea9117272889974c6aefe43b23168f945687825494d333f47c5299e40b8e158d653339ca4792656e666d1c1336596d10addaf878b836a729091d55f58265c7a9af60a3e27351dc0127899f4306e87791eb631009d66564d6914ce89bcc7571ea6bd8ee1f5c2d52e596407730f45af87866454eb98118ec3c95bac88ba7ac2d0ef27c8483c529f65748626828f0d4e1a8029236abab0575714aea98f0faa6d44e25275765217f45558beca264262eedd50bc0ca0ea123e8194d5736836998db71838931a3a206ad1f28ad0f04a929a667e8f8a533c8171c2b1aca6673948f384db55e2a2edaac04c38de5df8368b79b6c150ab20454eca9ce66db2aa0970f5a0be7c5d8d4749d0b7a7942b0a6a35c2651b894de283451319d1f5a044c4cf485399a7404e6615ec6a8c50c9c489899e90a7384950b931ee6f509d179b6f0dc145916334cfcb529ee5e7159e4b843e285f4680c4ba70608d34d7250f744c8896103dcb4ebafac0c8d64d51ea868eb3a9aeb0c15d66a80719df2284cd765f4427a46349481b30303b8024f133e860dd0ef23d6c62013accac9ad23197e3588e8e37977e1db45bcdb60a87d37a317e9a08c7919856ac2ab79408959268238aec939e3f204516404cfcccc5456aa760157176d5502ba38a85df86466ee6c271293abb290bfa2aac5f65132131776ea84a42eb897397f142ca92b34d3df1c20817db31b6df0a488f712a895f14cb29c7c214081941d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62e135494d333f47c5299e40b8e158d653339ca47aa2619cc6ce6dcc83e2d5d18b9755568b4faecbf13145e205b872e02928745475ead8098996fb6d8c4b9b1e3129b472e55555a12bac26bbee08e8512ba3605df03d5c770049e267d0c1ba1de47ad8c40275995935a45239b5331d2c4b9b1a8d752274a6381403d464b9d4638bc22050c651d1b39f71a1488bb5002aa3a19f4cf8bd1b415d2c4b7b1a8d752274a6381402e29dd7c138949d5d9485fd15562fb2899098bbb754252175c4b9cbf8a1654959a69ef8e1040bed98db6f852447b89544af8a6594e3e10a040ea1f474d355f4103ae63d34a0b9212a46504e9aaabd0271709aa4a6999fa3e294cf205c70ac6b2999ce523d6b32aaa2c6d58be0168c7d28c294d42a39146b2b2e2ba8131e38ccf23d126ab2a1b3ec10e9526e88ee0093c4cfa183743bc8f5b18804eb32b26b48b87271e43a78e33447c89d2391ca2d95e3a6a24d56542a275863a2aa01856311a8935594889d42ac015514b57502ba78e29154faaab036b726444ac4b78d9cc27b8840b7a0a2574762967171016f8e3447c89d2110e99b6f309c4a4eaeca42fe8aab17d944c84c5ddbaa1290bae25ce5fc50b2a4acd34f7c708205f6cc6db7c29223dc4aa257c532ca71f085020750fa3a69aafa3000500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231d64d325e1684231b5a104a3d94db1222acaed05978f8b1f80020b937ccca92e72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe87517ce6dac4464c6cb881de487289e41e7ce97af002a264a45488650231d64d325e168423dc26d95d216483a8ababb0264af09bc27ce47328ea9117272889974c6aefe43b23169898d1d102549c968a6534e3619b5937a65e4db60bffd68bd97e59f73e4dfd1a08eba35e52be56852cf2c2b329a6714aa9f4433799719512a22ec16d609ccee7a76158cc9ed8455d81f2db4db15098835354d8bde932e26fc07b5f724eedb3e793c06fc66ed5332aa31702ec4a7133acaab970bcdb7845da6195c580b1c831525475d83be5b69b61a102a859756243ecbab00171278edb2f87801ed5d0fc9e985c0d6e3a85e85560b532d26db07d44fa8e94356065265e4db60c2aba5ecff2cfb9f26fe8d0475d1af295f2b4296796161774378a554fa219bca45e4d5c2cbab121f65d5800b893c76d97c3c00f6ae87e4f4c2e07a539899528ddc2df85b0278c253742ba0b40951c2b1ed68d8a6695bc3367e0ca0ca0ea123e8194d5736836998db71838931a3a206ad3131a3a204a9392d14ca69c6c336b26f4cbc9b6c17ffac9bea65b5f341e06b71d42f42ab05a996936d83ea27d474a1ab032932f26db06154e2a9d3b04df532daf9a0f03d22cf473e86ec94d98d813c6129ba15d07a37146f0812a284e711e2158f6b46c5334ade18d31535d0cc46d8bd8306506507505312a46504e9aadb90883c52909523287850fcbce458645b4af58b84d52725a2994d38d866d64de997936d82fff4955b57035b8ea17a15582d4cb49b6c1f513ea3a50d58194997936d830aa4b65bedb62dc72b9b41ab81e94656e7a6377cb89b7009e3094dd0ae83d1b8a37840951427388f10ac7b5a36299a56f0c698a9ae866236c5ec183283a87d1d34d57d040eb98f4d282e484a919413a6aaaf409c5c26a9392d14ca69c6c336b26f4cbc9b6c17ffacab997337e0bee06b71d42f42ab05a996936d83ea27d474a1ab032932f26db0615515732e66fc17dc0f4a22cb5496d9598646e598cb6f813c6129ba15d07a37146f0812a284e711e2158f6b46c5334ade18d31535d0cc46d8bd830650750fa3a69aafa3000500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231d64d325e1684231b5a104a3d94db1222acaed05978f8b1f800041726f999525c463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108f709b657485920ea2aeaec0992bc26f09f391cca3aa445c9ca2265d31abbf90ec8c59a2f9cdb588852f1aa1f39b6b10cafcc5c347a0ea123e8194d5736836998db71838e2c950b489a8daee7824cf10fee2ec14bb6637dc62443282739c06ad79529aae6906d226a36bb9e0933c43fb8bb06aed98df7185102b12da36a3d55be14045f39b6b110a5e3543e736d62195f98b8acbbaba423d9cff99041d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62ea2654571f4f4d76534103ae63d34a0b9212a46504e9aaabd027175132a2b8fa7a6bb29a3000500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231d64d325e1684231b5a104a3d94db1222acaed05978f8b1f8003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d45f39b6b111931b2e2077921ca279079f3a5ebc00a89929152219408c75934c9785a108f709b657485920ea2aeaec0992bc26f09f391cca3aa445c9ca2265d31abbf90ec8c59a2f969436b30df5e11f66e24de3d0a13dc47886cb2f6344372d486d661bebc23ecdc49bc7a1427b88f10d965ec774a56e4c20d1e83a848fa065355cda0da6636dc60e38b2622e3c8beca68b6d36c18baa6bb2ea01f65d707d951c5d535d97500ca6ae5484ff2e68fd196a766852e0c429bfd5454a53806ee098a97670124ae8f4c22575699573114a26613cb2f8a326bc2df715085af8882fda42d0e25cec5b5b6e1a7d92bb650502a6d2dabae1533d0052bd9a6fab93798b22b64ba38ae5645785bee2a10f191c57104ca828c9842739c06aca94a949a85f4a57cbd2e54d755d47a6bbe9a004983fa7144738bac0295b4117cb4a1b5986faf08fb37126f1e8509ee23c436597b1a21b96a436b30df5e11f66e24de3d0a13dc47886cb2f63ba52b72610a4bbabac23f1689311e9ac6d2dabae0933d01994292d53fa372aca8e7ea9aecba805a4a57cbd2654d755d47a6bbe9a004ac081ce43637d9b89378e8359841d414c4a919413a6ab6e4220f14a42548ca1e143f2f39161916d2bd62ea2654571f4f4d76534103ae63d34a0b9212a46504e9aaabd027175132a2b8fa7a6bb29a3000500a31e5260b19bc73028c6529c2291eda6d8bd3f417ce6dac432a66998db718294c4a91941488650231d64d325e1684231b5a104a3d94db1222acaed05978f8b1f8000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_24 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 800020000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem tree10_8 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 20000000001) : False := by
  let d := x/10^14%10
  have hx : x%10^15 = 20000000001+10^14*d := by
    rw [show 15 = 14+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact tree10_19 miss hx
  · rw [h1] at hx; exact hitLeaf hx miss 7 (by decide) (by decide) (by decide)
  · rw [h2] at hx; exact tree10_20 miss hx
  · rw [h3] at hx; exact hitLeaf hx miss 9 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact tree10_21 miss hx
  · rw [h5] at hx; exact tree10_22 miss hx
  · rw [h6] at hx; exact tree10_23 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact tree10_24 miss hx
  · rw [h9] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_9 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 20020000000001) : False := by
  refine byStream h miss 37 0x17ce8a1ce231d4e2072391c8e47328ea91172649ef94ccde3985a20b937ccca93fb34a99b3be87204188df55f43a8abc9aefb81f517d9c9c7982a379412ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c22645728f652f0429887b717e044cd2654536514732944ce69b6c72e6f9c07a351d0a5cc5543e29950e208c3d287e51280be806d043d463e9441aece2a5463a96315ce20d0d0226c4fd033391a6aa68392266a5cc310b762d4d0a01463ca4c163378e60518ca5384523db4db17a7e82af26bbee06645f67271e60a8de504eb381145ae8ca3645bc9b6304636b420947b29b62445595da0b2f1f163f00041726f999525ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2af26bbee07d45f67271e60a8de504ab381145ae8ca3645bc9b62847bbc9aeca42c907515757604c95e13784f9571365af02bab91b323089915ca3d94bc10a621edc5f81133499514d9451cca527c6bea1a0c6728de414faa2cd30f101e8c4526a241b410f518fa5106bb38a9914e9aaa87452535377e2e7d0e143c2c4128af2f6e66034089b13f40cce469aa9a0e4899a9730c42dd8b534280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb819917d9c9c7982a379413ace04516ba328d916f26d8c118dad08251eca6d89115657682cbc7c58fc00020b9394544dc9de212acaec09f3a287388c753881c8e47328ea91172649ef94ccde3985a20b9394544dc9de212acaec09f3a28739ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d455e4d77dc0fa8aa64e569f288dc7e7a72214637c8cd632adf309199251854c4899946633a732fa6aaee41e947ace54c4818fbd203544538962cacd114985f2db615e74af6a2bb31a9eb50198ae2137c8596d81c0ba906015ccf29971b02559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d99184444ca7c995e32eaf10f6e2fc0899a4ca8a48ba9528bbd11de1a13dbc8aef45017caba47405bb16a68500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703322a99395a7ca2371f9e9c88518df23358cab7cc2466494615312266561f5c560702ea41805733ca65c6c09d670228b5d1946c8b7936c608c6d684128f6536c488ab2bb4165e3e2c7e0001dc463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9df439020c46faafa1d455e4d77dc0fa8aa64e569f268f574e81335c5cd7580b9805733ca65c6c095670228b5d1946c8b7936c508f77935d9485920ea2aeaec0992bc26f09f2ae26cb5e057572366461111329f26578cbabc43db8bf02266932a2922ea54a2ef44778684f6f22bbd1405f2ae91d016ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8aa64e569f268f574e81335c5cd7580b9805733ca65c6c09d670228b5d1946c8b7936c608c6d684128f6536c488ab2bb4165e3e2c7e000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe875157935df703ea2a99395a7c973e2fb204cd7955d9602e6015ccf29971b02559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d99184444ca7c995e32eaf10f6e2fc0899a4ca8a48ba9528bbd11de1a13dbc8aef45017caba47405bb16a68500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703322a99395a7c973e2fb204cd7955d9602e6015ccf29971b02759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f800001dc463a9c40e472391cca3aa445c9927be533378e616882e4df332a4fecd2a66cefa1c8106237d57d0ea2af26bbee07d46a31a5a112ace04516ba328d916f26d8a11eef26bb290b241d455d5d81325784de13e55c4d96bc0aeae46cc8c22287f53465b39beb30a9b2e4519ea2ac5e6264ccf141720627c543e28b33d67ccff153e2a02a409a04c6518ca2a97bc2b02228c22bb99108ae945c238b5520c5d97a36272cf6e11b1af608098f7293f893f2244447d103d6ef215044b4b9a4c34a6c97e1314cea11d3552ced5a3812ad3553fa2e251c09a2b351608e254cf2c3ebcaaed5395d1cb8e5754d9652c1ca8055877849f2a33b64b6fb63e4c1639a6ea6a613a4a50e480f5261298973e3040962b9d111394d128b3d553131f29bfd204b89181ce50e802d291208aee64422ba51708eed568314af47c75d96a0c5c5c83a69a6fa18021edc5f81133499515d1eaf26bb2909b4343f674e2e4e43f6aa63dca4fe24fc891111f480a72fae9a6dbe8057b7b402dd8b534280518f293058cde3981463294e1148f6d36c5e9fa0abc9aefb81991a8c696844eb381145ae8ca3645bc9b6304636b420947b29b62445595da0b2f1f163f0004172728a89b93bc425595d813e7450e7118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508f77935d9485920ea2aeaec0992bc26f09f2ae26cb5e057572366461126e65d7976557046287a4f661eed565d75d20c2fa29ac4d4dd64c989933346331a56752e33591f374f018c70c3e32537e240e1c05153396e5770caaa5d291a5675280b881c6439a81569c2a925286f52aa69aeca286b1d16ee8cb88d70331c12d1f92c5cbe680fe943396e5770aa7ac384212102420cbda2c225a5c9a57e6fc043db8bf02266932a2ba3d526536461368687edd19d4d187f73eebcbb2ab823143d27b30f76ab2ebae90617d14d626a6ee47cd59755d782cc35989d710e4b27c8674038028a9acbbecb86552e695e56094ff28663825a3f258b97cd01fd286b2efb2e154f587084242024433fa4697a3bcbae18a4d10aee18b2a764077e016ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f8003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9df439020c46faafa1d455e4d77dc0fa8d4634b422559c08a2d74651b22de4db1423dde4d765216483a8ababb0264af09bc27cab89b2d7815d5c8d9918449b997448b86230d5656c444fe8bb795d951b6a02a27140d59703e2f1b102e1c35686ab2b626a8298b511e86ccc59b885dce31a3418abf1007b979c5c9c879090832f68b0896972695f9bf010f6e2fc0899a4ca8ae8f54994d9184da1a1fb746753461fdcfba245c31186ab2b62227f45db4bbe9b81f178d88170e1ab435595b135414c5a88f436662cdc42ee718d1a0c55f8803dcbce2e4e43c824433fa4697a364efca90077e016ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f80000ee231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508f77935d9485920ea2aeaec0992bc26f09f2ae26cb5e05757236646113b2db71b0497c98632ecaeb05c09fc8d46348a2165d93bc3337d93b72b4053a62629bdb9282f14de6988d78caa6f45da3d5eb463ad420b951d0705954de8bb478768015cf2c9e8a1996f35d88a81411caf9586d77dc0ac4c9eb83aa8ae8fb4abab58527cb5d8136854d1d65f60ee1de935154de9b742a6f45fa1a8a065fee9a695abaa8a56a193cd2b544dc8c27685438ba6aaee422643c3b1551d147a26e4613b42a1c5d35577211321e1d88a82bc07195e20a9d12a23317a3ecaa6b4dba17ba173fbe090b96284d2a1ed69782e536478ae632d47da071c66614683d417d718fb2af4429f1070f0f0550258896bb0478e9732de6bb07554aad12b2393155054e4a871503f6019bec9db95a029d31314dedc94178a6f34c468b2f95498acc5e8fb2a9ad36e85ee85cfef8242e58a13672d94da6982f15a6898ad918fb2af4429f1070f0f0798465537a2ed1eaf5a31d6a105ca8e8382caa6f45da3c3b400a47964f450ccb79aec4540051ebaf588e1aeb2eeaeb1193ac3e51381110896973d18ff961b55ef02b3991eb2ec9de19a8a1616810f6e2fc0899a4ca8ae8f55934c9784da1a1fb7662c4e5bf42ced07fe35af2c36abde0567323d65d93bc3350c2c2b016ec5a9a14028c794982c66f1cc0a3194a708a47b69b62f4fd055e4d77dc0cc8d4634b422759c08a2d74651b22de4db18231b5a104a3d94db1222acaed05978f8b1f800077118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508f77935d9485920ea2aeaec0992bc26f09f2ae26cb5e0575723664611313f439304f4c969f2c4bcaaecbc16472bea8a47d461314796ea9c933a025f54a067eb16d66d89183a290acca583dc212ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c0444225a5cf463fd63378e616810f6e2fc0899a4ca8ae8f55934c9784da1a1fb766147b29782ced07fe35aeb19bc730ac05bb16a68500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703323518d2d089d670228b5d1946c8b7936c608c6d684128f6536c488ab2bb4165e3e2c7e000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff669533677d0e408311beabe875157935df703ea3518d2d0895670228b5d1946c8b7936c508f77935d9485920ea2aeaec0992bc26f09f2ae26cb5e05757236646113327c58f04f28f6536c488ab2bb416472bea8c27a8f246748cb0aa6f4545dd2f16de5389ecc5534a575063e88702831fe6559c6c78887bc9978b6f29c45a4a798ff220ad18a9a52ba8a9460b8a13347760641d0614e669a18f45d93b72b408be797d1a784b703735fe560987e86895b9de7c9844a3592a9a95ba8cca5cced4b4951cea0101cedf88657b32e215bc1f086e010463b49becac2d0847b84db2ba42c907515757604c95e13784f9c8e50f852bdc2b12d68589e186aa7b2bf5940933e14fb98ea54d536232fc09080e76fc432bd99710ade028e9cf8923ab2b9bd3d38a6cb936129ba099f0a7dcc752a6a9b1197e048407785ea0f58ac4b5a1612dba1952b12d68588ac28d657532227be2a719e660ff8e66c32eaa4135531f1e852e53a8da99951962b085b4a13b792edf700fa30a5e66862cbc710377cc791b4c6ac46be93471cab31d3a2a5c57265475a820188e2604436485d3ceb590c2a1761857258687953227250f0d780d9ec3aa92f0ac0fa1040fa1040b849adc14b53d0b939444cba635776cb4da7c4a5a2d6e0e86fb2c6313ee2bb1de28bdd107c2a52d15896b42c4e9192e263d9754e499d022f9e6127735ee561d84b703735fe561e030d54f657eb281267c29f7113a768c68d32e645fe445bea5801612101cedf88657b32e215bc051d39f124756752d5362094dd04cf853ee2274ed18d1a65cc8bfc88b7d4b002c24203bc2f507ac5625ad0b096dd0ca95896b42c456146b2ba99113df0c4538b2a0bd13e59be2223079867c4c5b3a41528e5368bb2ea434913995f1e968d030a7a10bce9068cf7137d76008b694f80c72c91ce2d30e6e4d2c09f933c368b24b9b622df1445bea5802434e628d441f42081f42081407950fea088e7a74432a2c565b7617504ccd5e6482b0b6e1ac0e99917f2c2db86b011449691800a0444225a5cf463fd63378e616810f6e2fc0899a4ca8ae8f55934c9784da1a1fb766147b29782ced07fe35aeb19bc730ac05bb16a68500a31e5260b19bc73028c6529c2291eda6d8bd3f4157935df703323518d2d089d670228b5d1946c8b7936c608c6d684128f6536c488ab2bb4165e3e2c7e000000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_10 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 40020000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_11 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 50020000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_12 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 60020000000001) : False := by
  refine byStream h miss 12 0x1c8e472391c8e47328ea91172649ef94ccde3985a20b937ccca93fb34a99b3be87204188df55f43a8be736d622326365c40ef243944f20f3e74bd78015132522a4432811eeb26992f0b241d455d5d81325784de13e7329e315da21aa5d1732a701133d18ff7cbce45852280518f293058cde3981463294e1148f6d36c5e9fa0be736d62195334cc6db8c14a62548ca0a44328118dad08251eca6d89115657682cbc7c58fc00105c9be6654973953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8be736d622326365c40ef243944f20f3e74bd78015132522a4432811eeb26992f0b241d455d5d81325784de13e7329e315da21aa5d1732a701133d18ff7cbce45852280518f293058cde3981463294e1148f6d36c5e9fa0be736d62195334cc6db8c14a62548ca0a44328118dad08251eca6d89115657682cbc7c58fc00020b937ccca92e231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2f9cdb5888c98d97103bc90e513c83cf9d2f5e00544c948a910ca047bac9a64bc2c907515757604c95e13784f9cca78c576886a9745cca9c044cf463fdf2f3916148a01463ca4c163378e60518ca5384523db4db17a7e82f9cdb588654cd331b6e3052989523282910ca04636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8be736d622326365c40ef243944f20f3e74bd78015132522a4432811eeb26992f0b241d455d5d81325784de13e7329e315da21aa5d1732a701133d18ff7cbce45852280518f293058cde3981463294e1148f6d36c5e9fa0be736d62195334cc6db8c14a62548ca0a44328118dad08251eca6d89115657682cbc7c58fc000041726f999525c463a9c40e472399475488b9324f7ca666f1cc2d105c9ca2a26e4ef1095657604f9d1439ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a66cefa1c8106237d57d0ea2f9cdb5888c98d97103bc90e513c83cf9d2f5e00544c948a910ca047bac9a64bc2c907515757604c95e13784f9cca78c576886a9745cca9c044cf463fdf2f3916148a01463ca4c163378e60518ca5384523db4db17a7e82f9cdb588654cd331b6e3052989523282910ca04636b420947b29b62445595da0b2f1f163f0000ee231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a66cefa1c8106237d57d0ea2f9cdb5888c98d97103bc90e513c83cf9d2f5e00544c948a910ca047bac9a64bc2c907515757604c95e13784f9cca78c576886a9745cca9c044cf463fdf2f3916148a01463ca4c163378e60518ca5384523db4db17a7e82f9cdb588654cd331b6e3052989523282910ca04636b420947b29b62445595da0b2f1f163f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a99b3be87204188df55f43a8be736d622326365c40ef243944f20f3e74bd78015132522a4432811eeb26992f0b241d455d5d81325784de13e7329e315da21aa5d1732a701133d18ff7cbce45852280518f293058cde3981463294e1148f6d36c5e9fa0be736d62195334cc6db8c14a62548ca0a44328118dad08251eca6d89115657682cbc7c58fc0000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_13 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 80020000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem tree10_0 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 20000000001) : False := by
  let d := x/10^13%10
  have hx : x%10^14 = 20000000001+10^13*d := by
    rw [show 14 = 13+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact tree10_8 miss hx
  · rw [h1] at hx; exact hitLeaf hx miss 7 (by decide) (by decide) (by decide)
  · rw [h2] at hx; exact tree10_9 miss hx
  · rw [h3] at hx; exact hitLeaf hx miss 9 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact tree10_10 miss hx
  · rw [h5] at hx; exact tree10_11 miss hx
  · rw [h6] at hx; exact tree10_12 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact tree10_13 miss hx
  · rw [h9] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_1 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 1660000000001) : False := by
  refine byStream h miss 37 0x17ccca92e231d4e2072391c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e316b6e908563fd28fb915da8b8442d0910fc69b2dae068b29799a18458ff4a3ee4576a2e110b424434f321e9c15d34384936e329aab0cddceb92d473326aa3e351c0c228b5d11732bb71317d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca599271eae0576a9d9cf706902794678a8e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae0082e4df332a4b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563fd28fb915da8b8442d0910fc69b2dae068b29799a18458ff4a3ee4576a2e110b424434f321e9c15d34384936e329aab0cddceb92d473326aa3e351c0c228b5d11732bb71317d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca599271eae0576a9d9cf706902794678a8e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00105c9be665497118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5adba42158ff4a3ee4576a2e110b42443f1a6cb6b81a2ca5e66861163fd28fb915da8b8442d0910d3cc87a70574d0e124db8ca6aac33773ae4b51ccc9aa8f8d470308a2d7445ccaedc4c5f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab296649c7ab815daa7673dc1a409e519e2a3a09863c28fcd31195a127990f4e034d96d7035f4356862013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e316b6e908563fd28fb915da8b8442d0910fc69b2dae068b29799a18458ff4a3ee4576a2e110b424434f321e9c15d34384936e329aab0cddceb92d473326aa3e351c0c228b5d11732bb71317d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca599271eae0576a9d9cf706902794678a8e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00020b9394544dc9de212acaec09f3a287388c753881c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e316b6e908563e13d427a95f43d482d0910fc69b2dae068b29799a18458f84f509ea57d0f520b424434f321e9c15d34384936b32aaad0cd78c7be9013d12dd375569f7b55032727ac62a63e897d1949b2eac460e2996d71cc531d0aba55823bd5da3e153c0cd96df013ba4fd2d2af250cae12dce971e306453c60104293b61c944216730849ee52d245b4b9711949b2eac4626e2cc5399dd0b7dff00ee9e66450048ccf20ce9629131531f44be8ca4d9756230714cb6b8e6298e855d2ac11deaed1f0a9e066cb6f809dd27e969579587c999f155a067293e74d37d3a72f41750096b53c29d83229e30082149db0e4a2109398435d33c46f15dd8b5f4e85129aaab98c96653cca7655417e23e13d42a202788b515e824058c278b6f36c2911b8c5778c76acc5576a4101750858cb51b685f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab296d0df9ab3155da9010b50c2aa8c27a6354cfa10131ae645cc63e8816b27102d1ca1e50e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae0082e4e515137277884ab2bb027ce8a1ce231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1f09ea13d4afa1ea41684887e34d96d7034594bccd0c22c7c27a84f52be87a905a1221a7990f4e0ae9a1c249b5995556866bc63df4809e896e9baa47368ea2ea10b196a36d0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652c99cd36d8ece4664528a243506cf0f9d667a65752ce343e2361b89ed1c64af15a69ca53b482808c53e0cc55ddaa29bad5a88ebc4d5b9a2c0b5950713b0535dd7500a1ca6e1585e6294c4338098ea2654571f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7c27a84f52be87a905a1221f8d365b5c0d1652f334308b1f09ea13d4afa1ea416848869e643d382ba6870926d665555a19af18f7d2027a25ba6ea91cda3a8ba842c65a8db42fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b26734db63b39195138a47b2efb941664e834985a783d2a2e65ac14f6aa4cb69aec41e9ccad980cae8c8d135176dd483d95932da6fb10408a37f65684acf9a32a785d703506c9ca31546448b8191ca6e1585e6294c4338098ea2654571f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70001dc463a9c40e4723896b1bd0b93d496a9e9026f74f105c9ca2a26e4ef1095657604f9d1439be527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1f09ea13d4afa1ea41684887e34d96d7034594bccd0c22c7c27a84f52be87a905a1221a7990f4e0ae9a1c249b5995556866bc63df4809e896e9bab88d30fc41ca14717e3a09451aeaa51eb97d0a3235e5ae06264dc4e2b1e9f0d329ae61499aaeb5032a6cb6dbe405c64a9ad3ba8c359318612702f13dee50fb22b371611f062b5131ac7a85a4f247455d8383ac2ea891d11fa0b43f31e6235440129739610440bf80b90ba842c65a8db42fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b467a39b4f31f9ca2e5799ae122a367275d41357172e4600d8469aaea276729b6811aef2d6baa0b5a376755368399ee316ba219c820a63dca4ca2994971111f48098e13544ea1f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d7000ee231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1f09ea13d4afa1ea41684887e34d96d7034594bccd0c22c7c27a84f52be87a905a1221a7990f4e0ae9a1c249b5995556866bc63df4809e896e9bab2ab2afaee07b509eb16904982e731c072891cda3a8b90ba842c65a8db42fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b224e5d56113da35306c4c9e9b2c564d765a338298ea2654571f48098e13544ea1f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7c27a84f52be87a905a1221f8d365b5c0d1652f334308b1f09ea13d4afa1ea416848869e643d382ba6870926d665555a19af18f7d2027a25ba6eace27b98b239526e4c78c98280b9cc701ca247368ea2e42ea10b196a36d0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652d91c8db55b4770b7ca9114822d94fb698a4abae50768b5949c34ced1cc6a7a487e93bc10d4302f2a4c5406ccca393445665d152338298ea2654571f48098e13544ea1f440b59388168e50f2874130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70000077118ea710391c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e316b6e908563dba5cb9145b29be203fd85193a789baabc260a6736e663c28c10bcca29945a3f34cb05794ded528f656f851bae1508e2f3c4dd55e33071951f5e3893b72b9f15ca063f4618cd665d54c143d206c64c81736e31eaa31257c73a3a896acb01d01851359975f305b99cdf3e7c3d4d44b4a16cc89d2a6c54df282cb016d6b562fbda302a9c040e473599f358e0c4e7a1446a1a08d35578ee6a39dccf9ac706273d0a23346f2abbab0cb2678cc10a50baa6c8289ea65aeca029d933e4a533c6620280f1145469aaea3c21ff18c9a0a3823227ec23b9f11add8f8dea3e3c71276e573e2b940c7e8ccf78c64d059c13a36254c35d75505d955c2c00a64f3213713ee3ab10be81f7bc5e7d3a579572893a6ec8caa882e3008e7514f1cfe2f95e769082a661aebaa826caaf0de2c9ea901547c8b381f1a31a95f5460e624514ca2d1f9a6582bca6f6a947b2b7c28dd70a847179e26eaaf19030aa8faf1c49db95cf8ae5031fa30c66b32eaa60a1e903632640b9b718f551892be39d1d44b56580e80c289accbaf982dcc855b36c5239334c35d940c1ea722bc557081c8e6b7373f2a189ef1cc8d43411a6aaf1dcd473bb9b9f950c4f78e646d4af544c52a2bb14cb29a7c479581701e228a8d355d47843fe31934147066469180b42443f1a6cb6b81a2ca5e66861163dba5cb9145b29be203fd85193a789baabc260a6736e663c28c10bcca29945a3f34cb05794ded564e58f8851bae1508e2f3c4dd55e33071951f5e3893b72b9f15ca063f46666165454d6bd5404cc6cb4d96c467684fc2c9c1865354cfa129aa4750f087fc6326828e08c89fb08ee7c46b763e37a8f8f1c49db95cf8ae5031fa333de3193416704e8d89530d75d541765570b002993cc84dc4fb8eac42fa07def179f4e95e55cbe4b9ce232aa20b8c0239d453c73f8be579da420a9986baeaa09b2abc378b27aa40551f22ce07c68c6a57d5183989145328b47e69960af29bdaac9cb1f10a375c2a11c5e789baabc640c2aa3ebc71276e573e2b940c7e8cccc2ca8a9ad7aa80998d969b2d88ced09f8593830ca6a99f4253548ea1e10ff8c64d051c1991a4602d0910d3cc87a70574d0e124dbe972ea6032a85e6d3c2ba8337d2e5d4a2d94df1072d42f369e052705ccb99af05f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab29665ad216f9d5b9a8f37617409a7ced783a09863c28fcd31195a127990f4e034d96d7035f4356862013eb8020b937ccca92df293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5adba42158f6e972e4516ca6f880ff61464ea62acbd4098299cdb998f0a3042f3e8c55988238bd31565ea0cc1c6547df8a7f44828e08c89fb08ee7c46b763e37a8f9f14fe89059c13a36251155dcb0b002993cc6cb4d968730ca69ae94d18fa710aaaa2a61a8c1f7c25667ac0239d453c5429f84cc56999e7435a4381092a946b6a86f14ce6b8e41daa22a9b969528d2d51ef40ab2e4834cb4d96812ab25701547c8b381f1a31a95f5460e625d18ab3104717a62acbd419030aa8fbf14fe89051c1991a4602d0910fc69b2dae068b29799a18458f6e972e4516ca6f880ff61464ea62acbd4098299cdb998f0a3042f3e8c55988238bd31565ea0cc1c6547df8a7f44828e08c89fb08ee7c46b763e37a8f9f14fe89059c13a36251155dcb0b002993cc6cb4d968730ca69ae94d9e9b8d0aaaa2a61a8c1f7c25667ac0239d453c5429f84dc5cb9180424aa51adaa1bc5339ae39076a88aa6e5a54a34b547bd02acb920d32d365a04aac95c0551f22ce07c68c6a57d51839897462acc411c5e98ab2f50640c2aa3efc53fa24147066469180b424434f321e9c15d34384936fa5cba980caa179b4f0aea0cdf4b97528b6537c41cb50bcda78149c1732e66bc17d1d31f62ae51701ac7e5a1e096b1e90a6e84b34d96d703bd8b69a7990f4e0bea62a27a4a22115d2aca5996b485be756e6a3cdd85d0269f3b5e0e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae00105c9ca2a26e4ef1095657604f9d1439c463a9c40e4723896b1bd0b93d496a9e9026f74f105c9ca2a26e4ef1095657604f9d1439be527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1efd295355cfa0f4541fede6b891eceff4e85c8a45ae9f42854864c78e44cc8ae15d3d35d54d086e605d9f31de08caa6ab5f41c93b85945c292e14cb6311ce10005a1221f8d365b5c0d1652f334308b1efd295355cfa0f4541fede6b891eceff4e85c8a45ae9f42854864c78e44cc8ae15d3d35d54d086e605d9f31de08caa6ab5f41c93b85945c292e14cb6311ce10005a1221a7990f4e0ae9a1c249b7d34bd0d06564a8cf505750669c73389ef1d103678442738394ca2e14520a6229a5e87178f9e9aeab28c28e5b6546fa80a4e0b997335e0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652ccb5933e3c722664570ae9e9aeaa6841d316d221fc0ba04d3e76bc1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c003b88c753881c8e25ac6f42e4e515137277884ab2bb027ce8a1ca92d53d207f2716760a179b6f058fcb43c62d6dd210ac7bf4a54d573e83d1507fb79ae484a91941521931e389eb7c5b5a6c09469aaf710662e1f415d1d34d57d086e605d9f31de08caa6ab5f41c93b85c6528de414c962d7d190005a1221f8d365b5c0d1652f334308b1efd295355cfa0f4541fede6b9212a465054864c78e27adf16d69b0251a6abdc4198b87d057474d355f421b981767cc778232a9aad7d0724ee17194a379053258b5f4640016848869e643d382ba6870926df4d2f43419592a33d415d419a498d7d18e538c951b282988a697a1c5e3e3a69aafa30a396d951bea029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d64cf8f1c4f5be2dad3604a34d57b8833170fa0ae8e9a6abe841d316d221fc0ba04d3e76bc1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1efd295355cfa0f4541fede6b9212a465054864c78e27acd1322e7844a3db5170d1faa7d0acbbabac22d9ddfc73996826e107d057474d355f421b981767cc778232a9aad7d0724ee17194a379053258b5f464001684887e34d96d7034594bccd0c22c7bf4a54d573e83d1507fb79ae484a91941521931e389eb344c8b9e1128f6d45c347ea9f42b2eeaeb08b6777f1ce65a09b841f415d1d34d57d086e605d9f31de08caa6ab5f41c93b85c6528de414c962d7d190005a1221a7990f4e0ae9a1c249b7d34bd0d06564a8cf5057506692635f46394e32546ca0a6229a5e87178f8e9a6abe8c28e5b6546fa80a4e0b997335e0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652ccb5933e3c713d66899173c2251eda8b868fd53e8565dd5d6116ceeda334ca6137083e82ba3a69aafa1074c5b4887f02e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d700003b88c753881c8e4723896b1bd0b93d496a9e9026f74f105c9be665495496a9e903f938b3b050bcdb782c7e5a1e316b6e908563de25ce95211baaba1de4fb8a0ff7433f6af10cbb98b29902aeaab1719757182e20a63faee71396cb6fa4c69dd602d0910fc69b2dae068b29799a18458f78973a54846eaae87793ee283fdd0cfdabc432ee62ca640abaaac5c65d5c60b88298febb9c4e5b2dbe931a77580b424434f321e9c15d34384936966fb29a0cad18fa330aea0cd2cdf655472da31f4e6052705ccb99af05f474c7d8ab945c06b1f9687825ac7a429ba12cd365b5c0ef62da69e643d382fa98a89e928884574ab29665ad098b17105d0269f3b5e0e82618f0a3f34c4656849e643d380d365b5c0d7d0d5a18804fae0082e4e515137277884ab2bb027ce8a1ce231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1edf2a345508dd555ce71e291f3d35dbe1ed4de0315ad148fa888859421f765c2ba35d54d058141fede5478e464c96315ce20b85b7f4d75534213a821959575488aceba3e5e5e5c2f05c414c7f5dce272d945a688d3bac05a1221f8d365b5c0d1652f334308b1edf2a345508dd555ce71e291f3d35dbe1ed4de0315ad148fa888859421f765c2ba35d54d058141fede5478e464c96315ce20b85b7f4d75534213a821959575488aceba3e5e5e5c2f05c414c7f5dce272d945a688d3bac05a1221a7990f4e0ae9a1c249b4b37d94d06568c7d198575066966fb2aa396d18fa73029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d684c58b882e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70076f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d6dd210ac7b7ca8d154237555739c78a47c74dc899915c557d087dd970a74d555e8160507fb7951e38e2e739c07ac99e92a704563e9a6986869764a9e157dc983940c28665dc94c952700acbbabac22d1db159c8b07d23346e18972e22e41e9b294b150acadec55a3a2845cbd780cfd29c6317cb98673136053593a32b417dec42d734b5ea70e6e76c610aef54445443b89817223a94b16569f0b9aa0c59b1a68094bdc889a332529c0107d05b774d355f4213a821959575488aceba3e5e5e5c2f05c414c7f5dce272d945a688d3bac05a1221f8d365b5c0d1652f334308b1edf2a345508dd555ce71e291f1d372266457155f421f765c29d35557a058141fede5478e38b9ce701eb267a4a9c1158986fb2ba1a5fa31cc4ac59501563ac954d28826daea1605a50c28665dc88c68f900acbbabac22d1d915b2cb0751eeac889a231ade70107d05b774d355f4213a821959575488aceba3e5e5e5c2f05c414c7f5dce272d945a688d3bac05a1221a7990f4e0ae9a1c249b4b37d94d06568c7d198575066966fb2aa396d18fa73029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d684c58b882e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d70001dc463a9c40e4723896b1bd0b93d496a9e9026f74f105c9ca2a26e4ef1095657604f9d1439be527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1eda2614b708dd557ce53ad0507fb898d33e25c9297396107d1535d94d0392e484a919413a6aaaf408e54cd331b6e3071c51263e0d5932e9bebae88b947647d2a543cba82b3b1605c46f8ae60e7d125a910e997965b03d3c8e79cfc4f84cc1297395103a8298952328291078ad212a4650f0e0a0463694e21951d727608c9b2bb41710531fd77389cf45b29b634eeb01684887e34d96d7034594bccd0c22c7b689852dc237555f394eb4141fee2634cf89774a32e4c23dc591107d1535d94d0392e484a919413a6aaaf408e54cd331b6e3071c51263e0d5932e9aebae88aa2715d1f3b84e529e2280fc757a2c5a596438e98d497755605113bd3d7709ca53c45e96aeb100e1d8605d28cb9308f7164440ea0a62548ca0a441e2b484a91943c3828118da538865475c9d82326caed05c414c7f5dce273d16ca6d8d3bac05a1221a7990f4e0ae9a1c249b4b37d94d06568c7d198575066966fb2aa396d18fa73029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d684c58b882e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d7000ee231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1eda2614b708dd557ce53ad0507fbe1d4c9da9a1fbc2f00fa30bde31349ca73a31b4c92f42f1ed96db9d8fae2d67aa0723b9d364e04a18b19d46729a2353ca17ec5e8a864399df8dd2aa872acbb51b6d4e0aa60fae6624cc99053d59aa7c4ae664f464986ca6a7eca093d969b6d03a949f1513c7300f8a7c169b31bee11e1625e0842f5c0f385cce96906a8c5aad0ab237c72f1eca2886c9b11b654e0aaf66c4a5e068972ca8ab354f895ccc9e9d19bb3301f14f82d36637dc23c2c4bc10c1f946f0a81929ca599029330a1e4c584f07b32ae9a60807870570392e7857f5a613a51b4948e9d4d05d7590fca1780aa823953370b6e74c1dca9bb48248aeb948da54a5aa0a49907a3b35321f16e14ec6a87a4c3f25d29d2d51995f1656460c18335de30ab5395a18a80a441e2b2857dca46d2a52d5052c883d1d9a990f8b70a763543d261f92e94e96a8ccaf8b2b23060c19aef1855a9cad25540f0e0a0463ac9ba4bc2538463694e21951d727608c9b2bb41710531fd77389cf45b29b634eeb01684887e34d96d7034594bccd0c22c7b689852dc237555f394eb4141fef84f26129c2d30519a2623d0d0d527747cf09fe35d088d34dcbb01f84d78b20e08aad4fb9c5f5a0134a89954700e4b9e15fd6984e946dc55573dce2facc0aa823953370b6e74c1dca9bb48248a549dd1f3c27f8d742234d372ec07e135e2c8387373f3e0ab551b2a4e00a441e2b2852a4ee8f9e13fc6ba111a69b97603f09af1641c3959f9f055aa8d952700f0e0a0463ac9ba4bc2538463694e21951d727608c9b2bb41710531fd77389cf45b29b634eeb016848869e643d382ba6870926d2cdf6534195a31f46615d419a59becaa8e5b463e9cc0a4e0b997335e0be8e98fb15728b80d63f2d0f04b58f485374259a6cb6b81dec5b4d3cc87a705f531513d251108ae95652ccb5a13162e20ba04d3e76bc1d04c31e147e6988cad093cc87a701a6cb6b81afa1ab431009f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b5b74842b1eda2614b708dd557ce53ad0507faa1ed438aebe4992dbed80c9511ca050c896700463bccbab842538463849b2bbc2538463849b2bbc2538463694e21951d727608c9b2bb41710531fd77389cf45b29b634eeb01684887e34d96d7034594bccd0c22c7b689852dc237555f394eb4141fea87b53a31f58a1d18e9362aac0b441431a3e40118ef32eae1094e118e126caef094e118e126caef094e118da538865475c9d82326caed05c414c7f5dce273d16ca6d8d3bac05a1221a7990f4e0ae9a1c249b4b37d94d06568c7d198575066966fb2aa396d18fa73029382e65ccd782fa3a63ec55ca2e0358fcb43c12d63d214dd09669b2dae077b16d34f321e9c17d4c544f4944422ba5594b32d684c58b882e8134f9daf074130c7851f9a6232b424f321e9c069b2dae06be86ad0c4027d7000000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_2 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 2020000000001) : False := by
  refine byStream h miss 24 0x5f3a287388c753881c8e472391c8e651d5222e4c93df2999bc730b441726f999527f66953544fe8e5c135df708725323764610d020c46faafa1d4523ea2a984c68d354741ce625c47e2d2cb310d2e5f412dc28b3ca38c08681e48d899b8036164aa6abc670188fd1057368b71f6c09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e872780020b937ccca92e72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff66953544fe8e5c135df708725323764610d020c46faafa1d4523ea2a984c74a75d541ce4f4b975f01de378ba6c7ae24f85271e43273880930a5d898bbf2accb7134c55232b4e50e204c4a1883f63462f3440fd242e4edc19f148a6258c5f18817176a00c19ea36bbee151d5a6cb6df6c5e144626b5c89c55d818f5b10418279f0c44d68de1783788aa4caacb83ba144d4bba06b0aae1bc301e64e94af0036164aa6abc670188fd1057368b71f6c09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e8727800041726f999525c463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54d513fa39704d77dc21c94c8dd91843408311beabe875148fa8aa613d9cb2259c6cf08f897f268649a317ee20a158fbc934f65589ce5e8d3c288c86d979bef0f4284d48adb458476b09aa6a4eb61012a3d9dee9e9aaeb982194b98ac90a4ef5c1da3f70710461ea13522b6d1611dac17d01a8361bcc46988670188fd1057368b71f6c09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e87278003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54d513fa39704d77dc21c94c8dd91843408311beabe875148fa8aa613d9cb4c5299d40bba2f8494d333b4232384aaa141ad06a0d86f311a6219c0623f4415cda2dc7db02559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e000020b9394544dc9de212acaec09f3a287388c753881c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54d4e3f131c5c85da28a45168547ccbd80135df708725323764610d020c46faafa1d4523ea3a1909d199b8d0c2e4a4356a3e646c02559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e00082e4e515137277884ab2bb027ce8a1ce231d4e2072399475488b9394544dc9de212acaec09f3a2877ecd2a6a71f898e2e42ed145228b42a3e65ec009aefb84392991bb230868106237d57d0ea291f51d0c84e8ccdc686172521ab51f3236012ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9a9c7e2638b90bb45148a2d0a8f997b0026bbee10e4a646ec8c21a04188df55f43a8a47d4743213a33371a185c9486ad47cc8d804ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c000077118ea710391c8e651d5222e4c93df2999bc730b44172728a89b93bc425595d813e7450e73953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9a9c7e2638b90bb45148a2d0a8f997b0026bbee10e4a646ec8c21a04188df55f43a8a47d4743213a33371a185c9486ad47cc8d804ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a9a9c7e2638b90bb45148a2d0a8f997b0026bbee10e4a646ec8c21a04188df55f43a8a47d4743213a33371a185c9486ad47cc8d804ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c001dce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a6a71f898e2e42ed145228b42a3e65ec009aefb84392991bb230868106237d57d0ea291f51d0c84e8ccdc686172521ab51f3236012ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f00000077118ea710391c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54d5729285304d77dc21c94c8dd91843408311beabe875148fa8b4ce6dccc151bca09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e872780020b937ccca92e72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695355ca4a14c135df708725323764610d020c46faafa1d4523ea2d339b7330546f282559c08fc8b7936c50ef2abaec0b724a91908d3b9f3cce09ea78028c794982c66f1cc153e2a7235e4610822996d3ed8bd3f4157935df70312bb22de4db1814c969f2c4bcaaecbc164e3a1c9e000105c9ca2a26e4ef1095657604f9d1439c463a9c40e472399475488b9324f7ca666f1cc2d105c9ca2a26e4ef1095657604f9d1439ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a6ab949429826bbee10e4a646ec8c21a04188df55f43a8a47d45b66769c60a8de504ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f516d99da7182a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f516d99da7182a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000003b88c753881c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54d5729285304d77dc21c94c8dd91843408311beabe875148fa8bece4e3cc151bca09567023f22de4db143bcaaebb02dc92a464234ee7cf33827a9e00a31e5260b19bc73054f8a9c8d79184208a65b4fb62f4fd055e4d77dc0c4aec8b7936c605325a7cb12f2abb2f05938e872780020b9394544dc9de212acaec09f3a287388c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f517d9c9c7982a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f517d9c9c7982a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f00001dc463a9c40e472399475488b9324f7ca666f1cc2d105c9ca2a26e4ef1095657604f9d1439ce54fea80e657d5222b2aeb1715994cf50489cd14ccde398663fecd2a6ab949429826bbee10e4a646ec8c21a04188df55f43a8a47d45f67271e60a8de504ab3811f916f26d8a1de5575d816e49523211a773e799c13d4f00518f293058cde3982a7c54e46bc8c2104532da7db17a7e82af26bbee06257645bc9b6302992d3e5897955d9782c9c74393c0003b88c753881c8e651d5222e4e515137277884ab2bb027ce8a1dfb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f517d9c9c7982a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f000773953faa03995f5488acabac5c566533d4122734533378e6198ffb34a9aae5250a609aefb84392991bb230868106237d57d0ea291f517d9c9c7982a379412ace047e45bc9b62877955d7605b92548c8469dcf9e6704f53c01463ca4c163378e60a9f15391af23084114cb69f6c5e9fa0abc9aefb81895d916f26d8c0a64b4f9625e55765e0b271d0e4f0000000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_3 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 4020000000001) : False := by
  refine byStream h miss 1 0x612acaec ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_4 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 5020000000001) : False := by
  refine byStream h miss 1 0x6a26e4ef ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_5 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 6020000000001) : False := by
  refine byStream h miss 24 0x1c8e472391c8e472399475488b9324f7ca666f1cc2d105c9be66549fd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e2f4c4614bc558b79cacd988c40a53656b41933543746ae1d9a51f7462614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97a4ca6953d518b270277ba3543746ae1d9a51f7462600a99be5a6e360a56e2fccb605cad28148865016ca3d3444acfba2bc167939e3b700082e4df332a4b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e2f4c4614bc558b79cacd988c40a53656b41933543746ae1d9a51f7462614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97a4ca6953d518b270277ba3543746ae1d9a51f7462600a99be5a6e360a56e2fccb605cad28148865016ca3d3444acfba2bc167939e3b7000105c9be665497118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e78bd311852f1562de72b3662310294d95ad064cd50dd1ab8766947dd189850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725e9329a54f5462c9c09dee8d50dd1ab8766947dd189802a66f969b8d8295b8bf32d8172b4a052219405b28f4d112b3ee8af059e4e78edc003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e2f4c4614bc558b79cacd988c40a53656b41933543746ae1d9a51f7462614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97a4ca6953d518b270277ba3543746ae1d9a51f7462600a99be5a6e360a56e2fccb605cad28148865016ca3d3444acfba2bc167939e3b7000020b937ccca92e231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e78bd3128ca364a566612bc2bb8c910df59b6cb953e2aa40566caedb6c7730a195b98b0170481691c67c4c629891c519ca38ae71504613938ab9b9784af0aee324437d66db2e54f8aa90159b2bb6db1dcc28656e62c05c1ca2542ac5fd2bc2310294d95ad064cd50dd1ab8766947dd189850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725e932e8ca364a5666128f24a24a4fd83c2c437a8742f6b0a114fa0170481691c67c4c62992ae6e5e128f24a24a4fd83c2c437a8742f6b0a114fa0170728d10b270277ba3543746ae1d9a51f7462600a99be5a6e360a56e2fccb605cad28148865016ca3d3444acfba2bc167939e3b70001dc463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e2f4c4a62d4dfa05a4a1ba186bbf0b2f62542ac5fd2bc2310294d95ad064cd50dd1ab8766947dd189850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725e932e98b537e8169286cb2f63442c9c09dee8d50dd1ab8766947dd189802a66f969b8d8295b8bf32d8172b4a052219405b28f4d112b3ee8af059e4e78edc003b9ca9fd501ccafaa445655d62e2b3299ea09139a2999bc730cc7fd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e2f4c4a62d4dfa05a4a1a79937ce0b2f62542ac5fd2bc2310294d95ad064cd50dd1ab8766947dd189850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725e932e98b537e8169286cb2f63442c9c09dee8d50dd1ab8766947dd189802a66f969b8d8295b8bf32d8172b4a052219405b28f4d112b3ee8af059e4e78edc0000105c9be665497118ea710391c8e47328ea91172649ef94ccde3985a20b937ccca93fb34a99b39b6f311f2d371b06795f40e6df2d371b06af39d135a0510f3204188df55f43a8be736d622147b2522a441221d67dd55e1184b30be536e36116e173c4a22bc4ef05f6cf6d46c291426278c020529b2b5a0c99ad1eaa850ee23344e614b2d9eda8d83a1130a104d9cdb79827bc53a01463ca4c163378e60f950a2a045b29f4d317a7e83673b52ee4bde742e5804ef746b47aaa143b88cd139852cb67b6a360e844c015337cb4dc6c14afc5299e40b95a502910ca02d947a688959f745782cf273c76e00105c9ca2a26e4ef1095657604f9d1439c463a9c40e47328ea91172728a89b93bc425595d813e7450efd9a54cd9cdb7988f969b8d833cafa0736f969b8d83579ce89ad0288799020c46faafa1d45f39b6b110a3d92915220910eb3eeaaf08c25985f29b71b08b70b9e251946c94accea5176222e0902fb663edc6148e1e915568a89d365b7db61010294d95ad064cd68f5542877995f48a8a596cc7db8c1d089850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725ef3a172c0277ba35a3d550a1de657d22a2965b31f6e307422600a99be5a6e360a57e294cf205cad28148865016ca3d3444acfba2bc167939e3b7000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894651b252b3309ea1690b8240bed98fb71852387a4555a2a274d96df6d84040a53656b419335a3d550a1de657d22a2965b31f6e307422614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97bce85cb009dee8d68f5542877995f48a8a596cc7db8c1d089802a66f969b8d8295f8a533c8172b4a052219405b28f4d112b3ee8af059e4e78edc0000ee231d4e2072391cca3aa445c9927be533378e616882e4e515137277884ab2bb027ce8a1ce72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894c5a7bf40bea16db6d8522651f8ac7458488825acba42147d37931f2a665f47c3128a20763169ced2a7838842d44598ab2759fe1f0833405b6b1522040a53656b419335a3d550a1dfc5adab4296542db6db07422614209b39b6f304f78a74028c794982c66f1cc1f2a145408b653e9a62f4fd06ce76a5dc97bce85cb009dee8d68f5542877f16b6ad0a5950b6db6c1d089802a66f969b8d8295f8a533c8172b4a052219405b28f4d112b3ee8af059e4e78edc00077118ea710391cca3aa445c9ca2a26e4ef1095657604f9d143bf6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894c5a7bf40bea16db6d852227947a2aa32255975df10703e128888514cd56df4548810294d95ad064cd68f5542877f16b6ad0a5950b6db6c1d089850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725ef3a172c0277ba35a3d550a1dfc5adab4296542db6db07422600a99be5a6e360a57e294cf205cad28148865016ca3d3444acfba2bc167939e3b7000ee72a7f540732bea911595758b8acca67a8244e68a666f1cc331ff6695336736de623e5a6e360cf2be81cdbe5a6e360d5e73a26b40a21e6408311beabe87517ce6dac4428f64a454882443acfbaabc23096617ca6dc6c22dc2e7894c5a7bf40bea16db6d852227ba4b557e8237557439c4f9d25874f5581ee4faa5309fd17b851f3dcf134653cc2d7a42728192089037141fcc68f6d66c18a3fd086548f69690ddbab87052d4d42e3a996c728bacac1710531fd77389cb65a6cf434eeb0128888514cd56df4548810294d95ad064cd68f5542877f16b6ad0a5950b6db6c1d089850826ce6dbcc13de29d00a31e5260b19bc7307ca8515022d94fa698bd3f41b39da97725ef3a172c0277ba35a3d550a1dfc5adab4296542db6db07422600a99be5a6e360a57e294cf205cad28148865016ca3d3444acfba2bc167939e3b700000082e4e5 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_17 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 16660000000001) : False := by
  refine byStream h miss 32 0x5f332a4b88c753881c8e472391c4b58de85c9ea4b54f48137ba7882e4df332a4aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190b70ac7cd838374862d6dd210ac7e5a1e316b6e9087e58f58f3f3e8a6d388e695786dd1f3a4583157df04c6896d32c628ed7907146e8905e12b3296011dfaae0042d0910d3cc87a70574d0d227a4a22115d2aca4db2a74d4062bb747ce9160c55f7c132a5e12b329600f4cb6dc6c76930caa69aad47cf8a7f4482d60a2c8d1a9a8fa3725ae02a0a1cf32fb6db11a3535191b6e8f9d22c18abef826344b699631476bc838a374482f095994b008efd17007f833178f8f0e826308b1f96878c5adba421ba127990f4e034d96d703bf435686202ba6870926ca6ab51ceb2a9a6cb51f3e29fd120b5828a65a8257c29dd7e019af166b2a9a6ab51f3e29fd120b5828b2346a6a3e8dc96b80a8664e7997db6d8276dd1f3a4583157df04c6896d32c628ed7907146e8905e12b3296011dfa2e0048adb2a74d406b2aeb1714a873ccbedb6c468d4d4646dba3e748b062afbe098d12da658c51daf20e28dd120bc256652c023bf45c02747bccbedb6c2bf8e2fa2a63a63ec55ca2e0358fcb43c62d14642dc2b1f360e0dd204b58f48537425f869e643d382ba6877b16d37424f321e9c069b2dae077f17d4c558fcb43c12d67d208ae9585152b2936ca9d35018aec79a9a4503157df04ca9784acca5803d32db71b1da4c32a9a6ab51f3e29fd120b5828b2346a6a3e8dc96b80a82873ccbedb6c468d4d4646d8f35348a062afbe098d969a6d0c51daf20e28dd120bc256652c023bf45c01fe0cc5e3e3c3a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8a62f1f360415722ca44cc5e3e3c3a0b809f5c0105c9be665496f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d14642dc2b1f360e0dd218b5b74842b1f96878c5adba421f963d63cfcfa29b4e239a55e04c3557520533f19963182d1f9a6582bca6f6a947b2b7c28dd709d2bcab9449d37646554417011dfaae0042d0910d3cc87a70574d0d227a4a22115d2aca4db2a74d4062a4c3557520533f19963182d1f9a6582bca6f6a947b2b7c28dd70a83e32dc6fb1da4c32a9a6ab5176d578a2c8d1a9a8f62f6eb602a0a1cf32fb6db11a35351918986aaea40a67e332c6305a3f34cb05794ded528f656f851bae13a579572893a6ec8caa882e023bf45c01fe0cc5e3e3c3a098c22c7e5a1e316b6e9086e849e643d380d365b5c0efd0d5a1880ae9a1c249b29aad473acaa69b2d45db55e28a65a8257c29dd7e019af166b2a9a6ab5176d578a2c8d1a9a8f62f6eb602a19939e65f6db609c4c3557520533f19963182d1f9a6582bca6f6aee56ed6c28dd709d2bcab9649e71446554417011dfa2e0048adb2a74d406b2aeb1714a873ccbedb6c468d4d4646261aaba90299f8ccb18c168fcd32c15e537b5772b76b6146eb84e95e55cb24f38a232aa20b808efd17009d1ef32fb6db0afe38be8a98e98fb15728b80d63f2d0f18b45190b70ac7cd838374812d63d214dd097e1a7990f4e0ae9a1dec5b4dd093cc87a701a6cb6b81dfc5f531563f2d0f04b59f4822ba561454aca4db2a74d4062a4c3557520533f19963182f969a6d02ba669bd95336a0be8dd70a83e32dc6fb1da4c32a9a6ab5176d578a2c8d1a9a8f62f6eb602a0a1cf32fb6db11a35351918986aaea40a67e332c6305f2d34da0574cd37b2a66d417d1bae13a579732af854c7281f5c2e023bf45c01fe0cc5e3e3c3a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8a62f1f360415722ca44cc5e3e3c3a0b809f5c0020b9394544dc9de212acaec09f3a287388c753881c8e4712d637a1727a92d53d204dee9e20b9394544dc9de212acaec09f3a28737ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a321711fa43f0706e90c5adba42158fcb43c62d6dd210fcb1ed13728a8c6745cbcd65930ae657c3312a8b5552fb29ffd20bd344c81cd639841abdd25286a52ca3e28236f30ce5b98478148a67c5f9ed3bc8cc96d95d882f402263c73256c491ee5d15516aed102bad0f69df857c22b7a6bbaea10e147072a09aa616848869e643d382ba686913d251108ae956525ccdfac4d4cd82a0623b3c761d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d56ba67312c0ea9ab4334e2943f34f956556858bc7af82a6c4eb8196532615ccaf83a267b49a82115520172246bc497a138a4778802b3ecb2c985732be19892a6e2a29940d59e179c6f0e0e6b1cc70a25b188e71002e82367b6db632c4a4c983a16326b862329de570a4cdeb72a68f285c3cf88915cca828a6cc5db8814c710d96234534726778c14abe94c179367f6e2c22811b7d36575c129526ee08f02914cf89e351fdca6eb53a016c9e9b2c41e200c593a6caab80bc8c3939320ae04540ac5c84e83a2e5e6b2c985732be19892a6e2a29940d59e179c6f0e0e6b1cc20d5e9337ab4d55caa191936556851b2db6b910d2ffae700d877bf94fea6ab49acd948bb95f769041220e21db2f657b8ae0e5ed68708534726778c14abe94c179367f6e2c22811b7fa5498b823c0a4533e27cd47f729bad4e819b27a6cb105e8044c78e64ad8923dcba295272b270574f9537ee0af8456f4d775d421c28e0e723a657b10458fbcd65930ae657c331254dc5453281ab3c2f38de1c1cd639841abd266f5b95346d1f343562d2de51317d63085dca7d47ab754234b43b45db002a49d7a78380977d35d755063e3886cb11a29a3933bc60a55f4a60bc9b3fb71611408dbfd2a4c5c11e052299f13e6a3fb94dd6a740cd93d365882f4022675dc09f3a14f454d8b57062f1eba295272b270574abe1157d35dd750861e805435971dee0aa7ac286e525605f454c74c7d8ab945c06b1f96878c5a28c85c47e90fc1c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a56525ccdfac4d4cd82a0623b3c761d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c54509d9e3b020ab916522623b3c761d05c04fae001dc463a9c40e4712d637a172728a89b93bc425595d813e7450e5496a9e903f938b3b050bcdb782c7e5a1e3168a321711fa43f0706e90c5adba42158fcb43c62d6dd210fcb1ed13728a8c6745c5cc5bc8872a09aa616848869e643d382ba686913d251108ae956525ccdfac4d4cd82a0623b3c761d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d56ba67312c0ea9ab4334e2932f2259c6cf08f897f268659a317ee21c795235d575129ae9ae805c93951fce07d9c8c48e654beaa1a5a1c4c67a9b42a33bd7492ad350c834b9767c625893f14d0f19ccde89251e546ca6da6c64b8e6240b44e18f68784c719e4350e4a4a566ca6f94c54b024947951b29b69b192e39890cefd83c864916da6d8329462a9847b69a3b9c5f9b88546ca6da6c4cb88fa26770ce3a33571c1c7c12d8ecf7d839c040ca294eeaa04b9767c625893f14d0f19ccde89251e546ca6da6c64b8e6240b44e18f68784c719e4350e4a4a566ca6f94c54b024947951b29b69b192e39890cefd83c864916da6d8329462a9847b69a3b9c5f9b88546ca6da6c4cb88fa26770ce3a33571c1c7c12d8ecf7d839c040ca115232d46da09aecfe4facca6e8f945a698e628557a2a1927b3970a3401f99d31f9069287651e5ccaaa759f154e001624a2cc017352115315be21130013a23194b94e32d46da1aa826b30cc741e22c1a8363bcc5298867012aa3a15d711e42e82367b6db632c4a4c983a16326b84e3d18fa1502b17213a0e8b8a98b5910e7d397ef210458f2fb391891cca97d5434b43898cf53667ddd9e6e9e13abbaf00a29930c5d288458189c528c49fb27c6a09d11b8c973f0663a0f1160d41b35e6294c43380c5ea33d457091cef314a6a08e42209f2c9f914f24a88576722de629aedae8fd94996976d853280968f319e997d000150d663f5cc2a9eb0a1b9495817d1531d31f62ae51701ac7e5a1e3168a321711fa43f0706e9025ac7a429ba12fc34f321e9c15d343bd8b69ba127990f4e034d96d703bf8bea62ac7e5a1e096b3e904574ac28a959497337eb1353360a8188ecf1d8741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151427678ec082ae45948988ecf1d87417013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a321711fa43f0706e90c5adba42158fcb43c62d6dd210fcb1ed13728a8c6745c5cc5bc8872a09aa616848869e643d382ba686913d251108ae956525ccdfac4d4cd82a0623b3c761d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d56ba67312c0ea9ab4334e2932f53968da1e574d55239d65dd5d211d45c83a69a91ceb2eeae908ea2fa6bb59f15d60a68a0172438f85e7018f22614571f4e1d31d44ca8ae3e9012a7254eca11e42e82367b6db632c4a4c983a16326b84e3d18fa1502b17213a0e8b8a98b5910e7d397ef210458f2e98ffd2031784c51ba8327286e42209f2c9f914b6690853a6e44cc8ae2a473acbbaba423a8be9aed67c575829a28749297e400543598fd730aa7ac286e525605f454c74c7d8ab945c06b1f96878c5a28c85c47e90fc1c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a56525ccdfac4d4cd82a0623b3c761d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c54509d9e3b020ab916522623b3c761d05c04fae000077118ea710391c8e4712d637a1727a92d53d204dee9e20b937ccca92a92d53d207f2716760a179b6f058fcb43c62d14642fc262ddc0e0dd218b5b74842b1f96878c5adba421f963ee3f3c5f2ab9151c2d0910d3cc87a70574d0d227a4a22115d2aca599ebec49c7ab815daa7673ec3a28a651871a8f55398459b2f37d60150c9f1e3893b12983a1dfcb18c8a0bf08ab947404d03d93153a0e826308b1f96878c5adba421ba127990f4e034d96d703bf435686202ba6870926ca6aaa1d55b50669c54dceb92d443328aa3e351c0c228bdd118b38e53c740b773ae4b51ccc9a4c177d34b36514d62632ceaa07cdceb92d443326aa3e351c0c228bdd11b95daa7673dc2228a65187138c674fc63c9d15375aed0534655cec8ea6bae4a37f0ff226e151b4902b6d4cf116e36d884d65d7656143d692210a6839c254dd62ace571c8518309e0acc518fb591f32fe0402d3881b2543948328c45993f32de0150c9f1e3893b12983a1dfcb18c8a0bf08ab917404e0be8a98e98fb15728b80d63f2d0f18b45190bf098b77038374812d63d214dd097e1a7990f4e0ae9a1dec5b4dd093cc87a701a6cb6b81dfc5f531563f2d0f04b59f4822ba561454aca599ebec49c7ab815daa7673ec3a28a652e715e3e150c9f1e3a129ea63b2ca0f20cc5779ce32282fc22ae51d01340f64c54e83a0984c31e147e6988cad09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1af9238a8bb2614640415722ca44f64c54e83a0b809f5c0105c9ca2a26e4ef1095657604f9d1439c463a9c40e4712d637a172728a89b93bc425595d813e7450e5496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5adba42158fcb43c62d6dd210fcb1f71f9e2d18a4f10e16848869e643d382ba686913d251108ae95652ccf5f53a1cb46905ab882681ec98a9d0741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d34384936535550eaada8334e2a3c63df4809e99790c5b7ca6ca4c427385e60d8dd35571a04b67cb113a44616bcc6e90c2d92db658cfe583c386704f9d75548834478649b2abc670131d44ca8ae0e881de1ba816b26abee1318fd53846350c74d55c681ce76744bd365d5404fb1185af31ba4ececce652c69435316bb9d335a06860f0e1921f291eda6d8aafb4681e20b9ce7014a27509283e527a25e4253a1cb469052b882705f454c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a5652ccf5f53a1cb46905ab882681ec98a9d0741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151764c28c8082ae459489ec98a9d07417013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5adba42158fcb43c62d6dd210fcb1f71f9e2d18a4f10e16848869e643d382ba686913d251108ae95652ccf5f53a1cb46905ab882681ec98a9d0741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d34384936535550eaada8334e2a3c63df4809e99790c5be8c8d28c330c67e9a23bcc8f9b3f017c7c2336c52e0a71fa31334ab0d18c4d33e2ed965b8f83023a74fc0a21d76418d794d72534420b94df33544a6a85a4212d94db6d850b88470531a67c4bbe5b2d365b0a484b891e32a6b56aa1083e90531c26a89d43e90131c26a90fe8c4cd2ac3463134cf8bb6596e3e0c08e9d3f028875d90635e535c94d11529ab9700ac4c7c12a267d35d75d11248ce92c7678ec1c58e6b4c81a67cf007ab193c989950b861aaca502cc1108919cfb2e7007d02f96cb4d96c29212e2478ca9ad5aa84206507503a207786ea05ac9aafb84c63f54e118d4c4c68e8814a27509283e527a25e4253a1cb469052b882705f454c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a5652ccf5f53a1cb46905ab882681ec98a9d0741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151764c28c8082ae459489ec98a9d07417013eb8000ee231d4e2072391c4b58de85c9ea4b54f48137ba7882e4e515137277884ab2bb027ce8a1cdf293d2a0722d657a1496b5950b8b9e9b02d496a9e903a27371d525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba4316b6e908563f2d0f18b5b74843f2c7dc7e789a697a1a2e295355cfa0f75498e9d104cc6db8c16a42548ca11d35577a16e2d7d19001b3b560e16848869e643d382ba686913d251108ae95652ccf5f12635f4639c8979e2d26da08aec9365348a5e28980cd778c5863e7e9ddc0a71f54554af754c5f58a49a6fac35c174a34d5460e32546ca0a62314a9aae7d07a2a0b5933e3c713d678b49b6822bb24d94d22978a260335de31618f9fa777029c7d51552bdd5317d629269beb0d70fa0ae8e9a6abe841d316d221fc0bd09a07b262a741d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d5543aab6a0cd38a9e9a5e8e8e5e64a8cd5015d9f31de0831669c63bb016f3df39b6f305429a629aee0d994952ba6298953b283e7287e42343a80d9103e3e5e29767cc77820dcb9aaf02705f454c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba4096b1e90a6e84bf0d3cc87a70574d0ef62da6e849e643d380d365b5c0efe2fa98ab1f9687825acfa4115d2b0a2a5652ccf5f12635f4639c897b52feaf1fa225e339f0f25d31d5651a9cf46798a723f44beb7a109e4e76649c6182158a3994ae85fd51695d504f80185e6683946454a5a997a10ef0c517b1279d0dda099deb23368e306a4f1da65b0af8138d022ca51530a96304128d355b460e32546ca0a62314a9aae7d07a2a0b5933e3c713d6d4bfabc7e88978ce7c271689b0c66d975e0b80f7185e6683946454a5a997a10ef0c517b1279d0dda099deb23368e306a4f1da65b0af8138d022ca51530a963043e82ba3a69aafa1074c5b4887f02f42681ec98a9d0741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151764c28c8082ae459489ec98a9d07417013eb80077118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba4316b6e908563f2d0f18b5b74843f2c7dc7e78966fb2aa1f2a345508be736d62214f18aecd0ec948a9106e16dce98372857e5c39283959f9f055aa8d952700f2e0ba2e254e03567dd55e175ce71e291f1d355b8aaae7059421f765c29d28db8aaae6d16da6f8155058081b3b560e16848869e643d382ba686913d251108ae95652ccf5f3e5468aa11bab3eeaaf0bae738f148f8e9aadc5557382ca10fbb2e14e946dc555737ca6db4c0aa82c040b5a13162e20bd09a07b262a741d04c61163f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0e124d94d5543aab6a0cd38a859becaa8e5ee8c7d1981531fd7738831669c63bb016f2916dab0d76470b6e66c12da39f65394a94f67978cdb3d8187ba89a93df836a87b451cf1fb848b27b6536d2e3190a70a569375f581912f5e6d26ebeb038649655c6230c46178c251f72cd8c230b84d9517cad26ebeb00c8539d18f1526a8a37555d03ad1f252c4c593881b9c74d375b0db316a66d89ab145c1ea62d4a3e95f935feab0c441185d3f468fed22c48828c89404ad26ebeb02709d5295abaa804f652ae281bea1862f1c409f093e00586a902d676b26e132975111c0395e6d35d2192aaba91651421d13de2f97942a22d969b6d0d23f82ad3a49f116049707c0a6bb83663e5433a8118fa33036440f8f978a531fd77388372e6abc09c17d1531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e9025ac7a429ba12fc34f321e9c15d343bd8b69ba127990f4e034d96d703bf8bea62ac7e5a1e096b3e904574ac28a9594b33d7cf951a2a846eacfbaabc2eb9ce3c523e7a6c27424ec2baa843eecb85746caaaa0b0102d684c58b882f42681ec98a9d0741309863c28fcd31195a13a127990f4e034d96d703bf435686203c34f321e9c15d3435f247151764c28c8082ae459489ec98a9d07417013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5adba42158fcb43c62d6dd210fcb1f71f9e259becaa8689852dc22a134d34c3435332547ca6cb4c23ab495072808463bcca6b842d0847b84db2ba42cf9d1139a64cecb8c239b2a4bcc86b30cc297ad0941e5cc164aecb4c2365553e526a2a8cb529c0334711a635d83841f22e94fa2b8ed55c4455691a123db45413c25b8db00fa6e722a1125276a60e2baf9264b6fb603256472a142a2594119b3f4e0010d515757685df394eb4081b3b560e16848869e643d382ba686913d251108ae95652ccf5f344c296e11baa2aeaed0bbe729d68102d684c58b882f42681ec98a9d0741318458fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d34384936535550eaada8334e2a166fb2aa397ba31f466054c7f5dce20c59a718eec05bca45b69a2bc96a1df3e247f029aee0d98a1ed464a4a9f356d94da89882ee83d8d4f4a8128e9d0709449859e1774d965704580463bccbab842538463294e118fa33036440f8f978a531fd77388372e6abc09c17d1531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e9025ac7a429ba12fc34f321e9c15d343bd8b69ba127990f4e034d96d703bf8bea62ac7e5a1e096b3e904574ac28a9594b33d7cd130a5b846ea8ababb42ef9ca75a040b5a13162e20bd09a07b262a741d04c2618f0a3f34c465684e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0d7c91c545d930a32020ab9165227b262a741d05c04fae00000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_42 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 166660000000001) : False := by
  refine byStream h miss 26 0x17ccca92e231d4e2072391c8e25ac6f42e4f525aa7a409bdd3c41726f999525525aa7a40fe4e2cec142f36de0b1f96878c5a28c85b8563e6c1c1ba43169c24f321e9c069b2dae077f1ba4316b6e908563f2d0f18b45190b70ac7cd838374862d6dd210fcb1f96878c5adba421ba127990f4e034d96d703bf435686202ba686963f2d0f04b59f4822ba561454aca4fe2e6673f2e43678b6b76c406250dc9cfe1aec4e33d4dcd4643d66920a20612b45d0e814a69e0a0a7d15c631ad23e77463a92c0dfb3a822d44060a16d47d87f833178f8f0e8261318458fcb43c62d14642dc2b1f360e0dd218b5b748437427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a298bc7cd81055c8b29133178f8f0e82e0574d0e124d94d565355a8e6a1f53f704aac5353660335e2ca87d4e5c3226c46f60915fc5ccce7e5c867e1ed4511be4d543d291a010853df268c5c9a61ac1994c4b3b97bf09ed4b7ad9854146155a53649896772f7e13cd215d1c03e1eec519be4d543d291a0253649896772f7e13cd216c3d689a140a6bb69a1dfd93b9eb4103c5b5bb620379acaaed4f9c8d5a016b7e1ed4511be4d543d291a010453df268a5565c029dfd4150a542da8fb1123595732de6db13241a5bf86bb1466f93550f4a4680a0a7d15c631ad23e74c6b8d1b0f5e268037ecea08b5100c717d1531531d31f62ae51701ac7e5a1e3168a3216e158f9b0706e90c5a7093cc87a701a6cb6b81dfc6e9025ac7a429ba12fc37424f321e9c069b2dae077e86ad0c40574d0ef62da6e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe2fa98ab1f96878c5a28c85b8563e6c1c1ba4096b3e904574ac28a961454aca4fe2e6673f2e43678b6b76c406250dc9cea9a998d791b293ed301154d56c3969ba0ea04b2e1cac50d5e668681de2fa0a7d15c631ad23e752d231a70efe286af334341236527da606b315266f88f978edb1e859d1c51c62e3008b51018285b51f61fe0cc5e3e3c3a0984c2618f0a3f34c465684e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5453178f9b020ab916522662f1f1e1d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d3435f2c7e5a1e3169c2902ae551452aca4fe2e6673f2e43678b6b76c406250dc9cff1ab3d50a54aea80a7d15c631ad23e77262ef32d67db11036994dd18ba22664f92d439a1f026536571b13b2536cb1f9e7a6b12933fa1900b308b51018285b51f61fe0cc5e3e3c3a0985c04fae0082e4e515137277884ab2bb027ce8a1ce231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d6dd210ac7e5a1e3168a321711fa43f0706e90c5adba421f963f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0d2c7e5a1e096b3e904574ac28a959497337f59f7d55f3b43a635c68d455afac01bf675039368add43c1062cc95b927227d3314ee4b0fd870885768fa4d97996d355cd217560971b29bedb0598f223f2878e9066571529cefdb8b92c146145d1be4d562b27d602536498a772585b8ab5f485129a61be8000a8188ecf1d87413098c22c7e5a1e3168a321711fa43f0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741702ba6870926ca6ab29aad8cac8a5842b3bd60754d5a19a714bc261454ab8762ecc71e94414a77d5414d2eb82a1a7e9594232dc6db1541232aa2970ca9bc261454ab8762ecc71e94414a77d541334e5797157d6d846465672ac1b29b251851a6caef80c6b58422be42a2838931e1d5e7cb4d3686419f8f8887206e065099418b3d7cbbe76873c5279220dfb3a81c9b456ea1e0831664adc93ab3f5f110e110aed1ecada25828bfa61a6ba0f7232d46fa1ba0a98e9b2834c74d94000742c84accf58158a8632dc6db0541f953784c28a9570ec5d98e3d288294efaa82669caf2e2afadb08c8cace558365364a30a94c5759418d6b08457c8545071263c3abcf969a6d0c833f1f110e40dc0ca17282564fa7e473c5279220dfb3a81c9b456ea1e089594257dc3b98b600d863d2520e29ad9410d7996f36d88fd31df650718f435d94d0578d191959cab06cf6c94615298aeb2831ad6108af90a8a0e28c25205a05c8bc0be8a98a98e98fb15728b80d63f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374812d63d214dd097e1ba127990f4e034d96d703bf435686202ba6877b16d37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877f17d4c558fcb43c62d14642e23f487e0e0dd204b59f4822ba561454b0a2a56525ccdfd67df557ced0ea5e8754e643598c9358c434affa5c0393d296aaa503d76aa0418b325625add18ca71b4c489d65cd558399379d860ee215fca5aaa940e8754e6a14652000a8188ecf1d874130984c31e147e6988cad09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b81e1ba127990f4e034d96d703bf435686202ba686be58fcb43c62d3852055caa28a559497337f59f7d55f3b439427291e06b26f9a91716633498a98d0f1f2b4c698b194973db6058e61523a683375b623a44f61405983933cd64dd7520fa8b0418b325624ec7a6215d385b73360ecbc785a62ecc4299a634c58fa4b92db02c730a9111462c884f0e7da4a669b045a887e4cddcab514df88f3b228a8534cf70aee5542d91861873c0266952b2062a2c91714a60501d3b9e0ece001cb18d0b0a66998d31630ac730a91d548a6fc479d9145429a67b85772aa16c8c30c39e01334a95903151648b8a530280e9dcf0767000c5bb683409f37316fa20bf000a8188ecf1d874130b809f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d6dd210ac7e5a1e3168a321711fa43f0706e90c5adba421f963f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0d2c7e5a1e096b3e904574ac28a959497337f59f7d5513ba6b702a0623b3c761d04c26308b1f96878c5a28c85c47e90fc1c1ba4316b6e9086e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0ae9a1c249b29aaca6ab7a3612fd68a5b548574d36d3dbbaa16d0324cf84c3e295f0ecdfa30951e0624f44203d1af21842b3bd60754d5a19a714d16b2871e8d6e9bd994d56dc8233e49979b2f0686f16c2dba84202a6e59921ed4997312fe20098b1710bc8ccb99bf05504e8d84bf5a296d5215d34db4f6eea85b408d3a832a62cf6ccda1581a710ccca1e8167487b5265cc4bf880262c5c41f2265062cf5f2e89dd35b81d0b212b33d60562a1ccb99bf01507e54c8b3a43da932e625fc4013162e217917282564fe599722257d13ba6b700d863d2521a38e5ca10d7996b37d888b3db336856069c433eacd14b7a88e81f13a71e8f7d082f02fa2a62a63a63ec55ca2e0358fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd204b58f48537425f86e849e643d380d365b5c0efd0d5a1880ae9a1dec5b4dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc5f531563f2d0f18b45190b88fd21f838374812d67d208ae9585152c28a959497337f59f7d5513ba6b702a0623b3c761d04c26130c7851f9a6232b427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1af963f2d0f18b4e1481572a8a2956525ccdfd67df5544ee9adc0a8188ecf1d874130b809f5c00077118ea710391c8e25ac6f42e4f525aa7a409bdd3c4172728a89b93bc425595d813e7450e6f949e9503916b2bd0a4b5aca85c5cf4d816a4b54f481d139b8ea92d53d207f2716760a179b6f058fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b74842b1f96878c5a28c85f84c5bb81c1ba4316b6e9087e58fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d3434b1f9687825acfa4115d2b0a2a5652ccf5d5337ab135336050d663f5cc2a9eb0c2681ec98a9d07413098c22c7e5a1e3168a3217e1316ee0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6870926ca6ab29aaa87556d419a7151a26e51518c8f2c724c983a18b88ead150d663f5cc2a9eb1c0b5927e8560562e3db416b54868d44bdcafb3485f70b92b43ecbbe674a96d54206a25ee57d9a42fb87312c0ca928c1f0e325cb1d53360e84a6696a86b31fae6154f5861382fa2a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b58f48537425f86e849e643d380d365b5c0efd0d5a1880ae9a1dec5b4dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc5f531563f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d754cdeac4d4cd8143598fd730aa7ac309a07b262a741d04c26130c7851f9a6232b427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1af963f2d0f18b4e1481572a8a295652ccf5d5337ab135336050d663f5cc2a9eb0c2681ec98a9d074130b809f5c003b88c753881c8e25ac6f42e4e515137277884ab2bb027ce8a1ca92d53d207f2716760a179b6f058fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b74842b1f96878c5a28c85f84c5bb81c1ba4316b6e9087e58fcb43c62d6dd210dd093cc87a701a6cb6b81dfa1ab431015d3434b1f9687825acfa4115d2b0a2a5652ccf5f4c63f54e118d4d09e6127c67111e8686a63c14a27508e9aaba57e5c39283959f9f0952a8d952700b90a0f5353a1cb46905ab883742681ec98a9d07413098c22c7e5a1e3168a3217e1316ee0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6870926ca6ab29aaa87556d419a7152b2ecbee18a8c9e99790c5c18b8c94577e14eccd128b3225c23978202635ca87b441d102ccbd9080aab26abee04f853b3344a2cc89708e5e08098d72a1ed11f480c6569c555d8133be31ffa410f65a6db414c5a95c43e74dd5d2a22d96db4b8d2370fbe9aadb905cc8ffdcd74dd5594125d28c23cac15a545d3757650e9a6abe8abea1ac0cccd95584cb0a744273355d0d199eb58708c944b2b280731d32d5650fc5041e1259a8ba6eaeca0b5112d36da047f858c7906f4612a4e927d458175082d4f5ab884c81f0e2a327a65e431706a7c929d0e5a348295c41b81382fa2a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b58f48537425f86e849e643d380d365b5c0efd0d5a1880ae9a1dec5b4dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc5f531563f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d7d318fd53846351a2ccd8f05289d423a6ab92655535c21aeca6834d6d128989a30131985e31b60a945c94a6a999428ec1f354656b488bf16c8048eed288ba97c87098471f4a5e9502988b90a0f5353a1cb46905ab883742681ec98a9d074130984c31e147e6988cad09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba686be58fcb43c62d3852055caa28a5594b33d7d318fd53846350b3e278c05289d423a6aa61c8cb90b90a0f5353a1cb46905ab883742681ec98a9d074130b809f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d6dd210ac7e5a1e3168a3217e1316ee0706e90c5adba421f963f2d0f18b5b748437424f321e9c069b2dae077e86ad0c40574d0d2c7e5a1e096b3e904574ac28a9594b33d7cd98a9ed53b8463e8dc0db103d4c99f1538846ebcdbaba82ef9dfd5b840b5a13162e20bd0dd09a07b262a741d04c26308b1f96878c5a28c85f84c5bb81c1ba4316b6e9086e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1c249b29aaca6aaa1d55b50669c54bca45b69a3169621de2a7e6f029aee18a859becaa8e5ee8c7d1981531fd77388317062e32515ea67c54e21150ca6b86ea1a44c5cceca28c5021cd47ba877c9474e83a76f66c06bcdbaba82ef9dfd5b840a4634afc277ee2997d369857b8d95ab662af741f404080aaf2916da68c5a588778a9f9bc0b6bb8164b38c30555d81339a3914cb69f4c349a3169621de2a7e6f03c50f6a4dc43143aaaea1799757304e3e565cfa02cc2dcbb92944c81f0e2a166fb2aa397ba31f466054c7f5dce20c5c1a9f264cf8a9c42375e6dd5d4177cefeadc205cd09ab16e9d3d3b041781b81382fa2a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd204b58f48537425f86e849e643d380d365b5c0efd0d5a1880ae9a1dec5b4dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc5f531563f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d7cd98f950d290463e8dc0db103d4cf950a69046eb4bbafbc2f39da398d4f490fd277821aa2abad304cf71f5eca9bae84c6d181150f8af48b6b6e6fdd563f2ddff446faaba072a3472b6d4225070c230e664c8c8318d231afb9b37560e4315b42ca6a85e418e0a68040b5a13162e20bd0dd09a07b262a741d04c26130c7851f9a6232b427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1af963f2d0f18b4e1481572a8a295652ccf5f36664542abe118fa37036c40f53645c2abe11bab3eebeb0bae758fe4102d684c58b882f43742681ec98a9d074130b809f5c0000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_86 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 1666660000000001) : False := by
  refine byStream h miss 32 0x5f332a4b88c753881c8e4712d637a1727a92d53d204dee9e20b9394544dc9de212acaec09f3a28737ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5adba42158fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd218b5b74843f2c7e5a1e3168a321711fa43f0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741702ba686963f2d0f18b45190b88fd21f838374812d67d208ae9585152c28a959497337f59f7d57b2e9ae765b6d3629e9d468be8f0ade1c93f8c25d37d4cd1e37f22ce48e46baafa008f4c86400a8188ecf1d874130984c61163f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d6dd210dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a559497337f59f7d57b2e9ae5e65d5330db914a78983ebbac1e2c8f39324201946794f7d9c8b99370605b517c0fa6c2ebb2ee776624f94594e195c2a72bba8faaa665555c2b1a131e3e425368ef11e61398319d65f587e63e95aaaa8c7e79594eb2ab003cb4bc146e7106ae01ea94cf69e6c651d40cefb90190af1000f4952d5f62021e985207e694d88af1e4c47ca98b34a6f1ed18eab28e8c3b1d37c984a11a260ff430fd003eea36549c1917326e0c0fa52f4222fa3c2b78724d33678615b926198cdca98bd4a78ff030f028cd1310f2916cc6d28c7545a55d7d817a317d4591f32bce96ab0381829185231741f33170cb0dbe26c14a3eb6a7b691c0fc61e4b21638ae715c3f195a18b00359b95317a94f1fe061e0522d98da518ea82a7319e714c88ca70610cfea880e46400a8188ecf1d874130b815d34384936535594d565355bf974d935343a6b86535dd0d0562a9f3d355b621536676dc6206b8be8fc9c522e741085677ac0ea9ab4334e29339b73305498a3994d96db4f8d12649d76c40459f262a4cd5131ea673823665ace34110a16ca7db44649cc7a99be3054cea998153329b2db69f1a24c93aed8808b3e198f5339c10d282a823e73a6b86535dd0d0562a9f3d355b621536676dc6206b8be8fce41953428e65365b6d3e34499275db101167c98a933544c7a99ce088d113283167af97ecba6b86535dd0d0562a9f3d355b621536676dc6206b8be8f0ade1c9398dc69cd5e14cdf19003a16425667ac0ac542a16ca7db44649cc7a99be3054cea99815134a02a0fca9953faa7e051cca6cb6da7c689324ebb62022cf9315266a898f5339c10b32d671a088b9412b26628bd9112bf5974d70ca6bba1a0ac553e7a6ab6c42a6ccedb8c40d717d0b177c98a933542a21e4958c7b28422e143c392731b8d39abc299be32001b0c7a4a436736de421af429699413b32152417817d1531531531d31f62ae51701ac7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e9025ac7a429ba12fc37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0574d0ef62da6e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8bea62ac7e5a1e3168a321711fa43f0706e90c5a7093cc87a701a6cb6b81dfc6e9025acfa4115d2b0a2a585152c28a959497337f59f7d57b2a9b2bb214d1b2aba08aa620f0aca1dd468b2dbec14d1b2abe085199a2b8b0d4e288b44945c8982a2a4f9abb077045f21117e2fa00a43f346724a2b9c63391e0e59adc12f1fe65c856743c4c15158e029a2db4db13236557d02378059002a0623b3c761d04c261309863c28fcd31195a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab292e66feb3efaaf64d33d5651e15943b235be4b2a7c00150311d9e3b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0574d0d7cb1f96878c5a28c85c47e90fc1c1ba43169c2902ae551452b0a2a56525ccdfd67df55ec9a67aaca3c2b287646b7c9654f8002a0623b3c761d04c2617013eb80077118ea710391c4b58de85c9ca2a26e4ef1095657604f9d1439525aa7a40fe4e2cec142f36de0b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e908563f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d6dd210fcb1f96878c5a28c85f84c5bb81c1ba4316b6e9086e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1a58fcb43c62d14642fc262ddc0e0dd204b59f4822ba561454b0a2a5652ccf5d5337b59f7d5613927f202c31e92d0c2681ec98a9d074130984c61163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d6dd210dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d754cded67df5584e49fc80b0c7a4b4309a07b262a741d04c2e0574d0e124d94d56535594d5543aab6a0cd38a9d96db698c6478b3972bc2724fe407431711d5a3614f4948e05a61459eb02b151eea0b5aa4765b6d36242b3ccb79b6c75819525183e1c64bab3afaac2724fe407425334b6c31e92d0c2705f454c54c54c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4096b1e90a6e84bf0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d343bd8b69ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4096b3e904574ac28a961454b0a2a5652ccf5d5337b59f7d5673b566ab5199a3f8a8965f3b280b5a7297e4b331d26eb85e3282047c3ac80b0c7a4b4309a07b262a741d04c261309863c28fcd31195a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667aea99bdacfbeaaa9d1584e4cb483e05863d25a184d03d93153a0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0d7cb1f96878c5a28c85f84c5bb81c1ba43169c2902ae551452b0a2a5652ccf5d5337b59f7d5553a2b09c996907c0b0c7a4b4309a07b262a741d04c2617013eb803b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5adba42158fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b74843f2c7e5a1e3168a3217e1316ee0706e90c5adba421ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba686963f2d0f18b45190bf098b77038374812d67d208ae9585152c28a9594b33d7c99cd1721d295e3aa89eea8f45beaca6a99d420cb49808b741645bcb422e40f533a67754c0f5322e43a52bc75513dcc65e765b6d160be7e9e62a1fd98d35187a92f645c3df9172eab2b0c0b9053370974a8ab50685914df6274217038b7f10579e15be45531fa631d125184a0a221738a7a10988a80dd0dd09a07b262a741d04c261318458fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b748437427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f267345d874a8f3e23b98b53102a178a6f44c751d621fbcaf0a545b968c3d6843d9384f51965c35482100a8092cdcfd58245f40236197d5213972f201a64e6d1c1484a6cb6df6c4f9cc72e9e4040e08b741645bcb422e40f533a67754c0f5322ec3a5ac96acb827065e645b8aca03743742681ec98a9d074130b815d34384936535594d56535550eaada8334e2a2a8da6bb81555768c54acb663ecc429aee18a8517ba329aa67108317062e0c5c64a2bf65a3d431a2e9b2cad94da898823116e826bbccf9b7ee95aaaa805431eecf9db9029c28e4a6a919438410152a8da6bb817cb663ecc40c393155c8b7946c580a24f463e2aaec099c5164f50c78ba6cb2b6536a26208c43ba0d16a18d174d9656ca6d44c41188b741cfb845154a2f7465354ce2107ce89903e1c54acb663ecc429aee18a8517ba329aa67108317062e0d4f933a67954c0f9322d239aff3a54519cba998cb81948d9a964e95216a4b90e4dc4ab2143132e6583f322aaa8403703702705f454c54c54c74c7d8ab945c06b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4096b1e90a6e84bf0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d343bd8b69ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4096b3e904574ac28a961454b0a2a5652ccf5f2677a6eaeea214972d26db0f2416a7ad4c42e40f532a6cae986b71364e9d12be6503b3028465ccda0f5352aa2abad30674f159e9f8d18595883743742681ec98a9d074130984c2618f0a3f34c465684e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebe4ced0cf11ea265629b27368e173f80aa30b726b4a217207a9be33a3da5350a23bf32b53504ac91f9d5f0650d13345719ea33094a7ae63974f2010333d0ef23c4758207a9a98ce53e84a33d64208e64add941e591dd9479657e1e62515c65b8db617a1ba1ba1340f64c54e83a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d3435f2c7e5a1e3168a3217e1316ee0706e90c5a70a40ab954514ac28a9594b33d7c99da19e23d44cac5345e69bc2e7f0154616e4d69442e40f537c6747b4a6a14473ccd50f70a2e34435721a3969be94e8062fba257cca098256a8bd5494d5334860ca1a2668ae33d467c29471508199e87791e23ac103d4d4c6729f78522e2a10473256eca0f2c8eefa2cf50f0f3128ae32dc6db0bd0dd0dd09a07b262a741d04c2617013eb8000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_171 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 16666660000000001) : False := by
  refine byStream h miss 24 0x17ccca92e231d4e20723896b1bd0b9394544dc9de212acaec09f3a2872a4b54f481fc9c59d8285e6dbc163f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd218b5b74842b1f96878c5a28c85c47e90fc1c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e9087e58fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd218b5b748437427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a2956525ccdfd67df55acf25b46369b62b388d0ab9f7022b9c52998f40a8188ecf1d874130b815d3434b1f96878c5a28c85c47e90fc1c1ba43169c24f321e9c069b2dae077f1ba4096b3e904574ac28a961454b0a2a56525ccdfd67df55acf25b654eda82b388d0ab9f7022b9c52998f40a8188ecf1d874130984c26308b1f96878c5a28c85c47e90fc1c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e9086e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4b99bfacfbeab59849c57ec4e4ca6ca9e82325f65b6158113d9ebe7502ab8e15e1bb425c8ba05adcdc0b53e389a51c5ac29ddb2de4db0c219d311e6528c7530bb610d126171e8150311d9e3b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0574d0efcb1f96878c5a28c85c47e90fc1c1ba43169c2902ae551452b0a2a56525ccdfd67df55acc24e2bf6272653654f41192fb2db0ac089ecf5f3a8155c70af0f6552d959a898c90ce99cf52bdc21a24c2e3d02a0623b3c761d04c261702ba6870926ca6ab29aaca6ab29aadb4bf2948e597d0710acef581d53568669c546737de60a9f1a723e6d1c19321dc4d765e0ec8f9a545594ac1c191f368e0e8c854702709cd17b845e3d3dd625e38e6b11f1ee01d25794e73e62bc66c3aa92b0a1d106970cd309ea30af65b69b6038b0e0550474ef3e2a1cdc0770ca9915092fa2416d32265062cf5f2f595492f96cacdb581191f36a8aae958381148e597d07a0742c84accf58158a85dc4d765e0ec8f9a545594ac1c0ba32151c09c27124e66994f5185b045ee117d24f80541f95322a125f448391f368e069917282564fc69f932257eb2a925f2d959b6b02323e635155d2b0702291cb2fa0ad17d26d800d863d2521b39b6b710d7a1db44e085998d930bc0be8a98a98a98a98e98fb15728b80d63f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd204b58f48537425f86e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4b99bfacfbeabde28fcd906e9dd40540c47678ec3a0985c0ae9a1dec5b4dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a13b3c760415722ca44c47678ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a559497337f59f7d579c7b39360dd3ba80a8188ecf1d874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151427678ec082ae45948988ecf1d8741702ba6877f17d4c558fcb43c62d14642e23f487e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b59f4822ba561454b0a2a585152c28a959497337f59f7d57bc5b79b60dd3ba80a8188ecf1d874130984c26130c7851f9a6232b427427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a284ecf1d81055c8b291311d9e3b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a2956525ccdfd67df55d4bf2d2a1afc37002a0623b3c761d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0ae9a1df963f2d0f18b45190b88fd21f838374862d3852055caa28a561454aca4b99bfacfbeaba97e5a5435f86e00540c47678ec3a0984c2e0786e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c54509d9e3b020ab916522623b3c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4b99bfacfbeaba97e5a5435f86e00540c47678ec3a0985c0ae9a1af963f2d0f18b45190b88fd21f838374862d3849e643d380d365b5c0efe374862d3852055caa28a561454b0a2a56525ccdfd67df55d4bf2d2a1afc37002a0623b3c761d04c26130b809f5c01dbe527a540e45acaf4292d6b2a17173d3605a92d53d20744e6e3aa4b54f481fc9c59d8285e6dbc163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd218b5b74842b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e9087e58fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b5b748437427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f7a7275640f5333362a66ab2ae262df742aa8310f7a155cf4d30b37a44556d0a0e8aa695a76117193a72f41938277a1a7352c2529da03c04ab094a6c8a64e9cbd067d584a53b4020ce9c1ad726a2cde911de8c1961294cd088bc1f649b91e17603742681ec98a9d074130b815d3434b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba4096b3e904574ac28a961454b0a2a5652ccf5f7a7275640f5333362a66ac2d187a8c84eaa8310f6a97d58983ca68c314c4188bb1444a99942d1e306b6676dc609d39c8b74fd2f50daa554608a91750531fa64e4a2fc5090a6c64cef613a07565354cdc25c59436a95d04537d89d0871a06b169e289db3e70417603742681ec98a9d074130984c26308b1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba4316b6e9086e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebef4e4eac81ea6662a8f72db8185265f49b612221eea3dfa69f524654b987425f31b6e30e18f83aa2e9bee0cf96228c4f30b21bc39788a312cc6c878c22fac6448f21450770ce18229b822d3ea685df254006e84d03d93153a0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0efcb1f96878c5a28c85f84c5bb81c1ba43169c2902ae551452b0a2a5652ccf5f7a7275640f53331547b96dc0c2932fa4db09110f751efd34faa7314af204537045a7d4d0bbe4a800dd09a07b262a741d04c261702ba6870926ca6ab29aaca6ab29aaa87556d419a7152b251b6a18a9f154a8fe544c8a9b45062e0c5c18b8c94578cadf458202aa51e562f2d29d65cf8a8199729a71600ec537ca416454cd282fe5448b896f07ea0a818494fc48555d8133992db31b0b18967d0a7451e8316a9a56aa86a2e0fee7c82e8c3915368a0f9b13207c38a9f154a8fe544c8a9b45062e0c5c1a9f26666454d0a8218fb2a9a56aa8ea29795e373801b81382fa2a62a62a62a63a63ec55ca2e0358fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efe374812d63d214dd097e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667afaa3a3bac0ceb8b30a9c90b507a95190d64c6cba6ea792b4319f269ed3dc46ecbbc2a7c9cdc3870146538f9e0151dc8f79dec582ac5a7a9428a69859bd222ea687c38298fafcaaea5423dde8a3dfe4431d37594d10aa6f5a76096f15a48cf936a6bb2aa3a0b0274bcbadca81da03d32128ba1892b7290d0f59686ecd4b094a7680e837c35c7c5133b3a20cadd147bd0b79a6c2219c8f5a04186e84d03d93153a0e8261702ba6877b16d37427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f5665574c19d74e692ebaef1e77a05a83d4a712fe8a831aba414c7d3e7e50f8abf0352864a2a9f157e03b90c3742681ec98a9d074130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6877f17d4c558fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b59f4822ba561454b0a2a585152c28a9594b33d7d69d55750675dc9739ecf5b2681816a0f5193acb2a14c7d6d8c2dc45ecaac090536fce3d38a311f5a15e6830dd09a07b262a741d04c26130984c31e147e6988cad09d09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d7cb1c95e673a54d41ea4f07a33d78ba00f51aa6b4ada0fb692e5f688d151298f4f2b8280d25cb5583af0b6db6c150c68e9dbd027fb85667b65b6f763193e291852cfc4116e9aabbd048f63c48045728965124290871344e88ecc00c42e72716cf6db6815888dc0775cdf4d32a48ca9730e67b65b6f7637b1045f28c6519cb4636b4612eb20428a0ee19c304228c2ca8a93d525815995d5185426f0ae329487a143742681ec98a9d074130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6877e58fcb43c62d14642fc262ddc0e0dd218b4e1481572a8a29585152b29667af96392bcce74a9a83d49e0f467af17401ea354d695b41f6d25cbed1142b289e06b2699aa1d36636dc60ee62d4c2c99de2748623654fc19811062173938b45b6fb60ac446e03bae6fa69954e6295e4084518595292522fa02b32baa30a84de15c65290f4286e84d03d93153a0e826130b81e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667af96392bcc87b72f63d49e0f467af17401ea354d695b41f6932aa61f4c4a8b8386c737e627e4c203bea4ad992915aa89848f881d7772188e9d6d01f3984b2f93cf66b9844c96cb6ceec2e7a404721e18a2b4137857194a43d0a1ba1340f64c54e83a0985c0ae9a1af963f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d3852055caa28a561454b0a2a5652ccf5f2c725799ce953507a93c1e8cf5e2e803d46a9ad2b683eda4b97da0f3fb70965644152a6a031f85e71bc3c2f39a60a5a6fa53a01ee410b8d1df23a5354cfa023701dd735a2a18f4530f11529aa67d00a22ec5f51117627585426f0ae329487a143742681ec98a9d074130984c2e027d7000 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_327 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^18 = 166666660000000001) : False := by
  refine byStream h miss 36 0x5f332a4b7ca4f4a81c8b595e8525ad6542e2e7a6c0b525aa7a40e89cdc75496a9e903f938b3b050bcdb782c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f331265d55560c2943da8ba189e71cc24443da25d55561169f50b391d32002681ec98a9d074130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6877f1ba4316b6e908563f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd218b5b74843f2c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5adba421ba13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667af999b153355da56a9aa11911522ab84aba4fb516da75872c00a3b455e05accb2d9edb1502acf115e146b3cd832a1506dce541887b7099e7342256475c0d5cb891983ac97dc3c2ec04d03d93153a0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0efcb1f96878c5a28c85f84c5bb81c1ba43169c2902ae551452b0a2a5652ccf5f33362a66ab54f25685a4392dff9109aa82c5e4f2c0b59f64a6d962a0559e22bce899732aa679a6e6d4a119c99132f36de0d60cc2ae2afbed05b451593321fdf3c888f6fd3553720e9c6778cb8eb9fbc0093f45896312d3f015e2f9c527ca6a852a2a6f976c2fa3223cc3118a16d42d84834dd35d69d14d953e8e9175072e14741053112fa2e9b2aaa051930af2350207a5cfdb6ec4450ebe50350baa1887981c6778cb8eb9fbc00d65443196e32d84dde87ea31498adf50c4f4644798623142da85b09069ba6bad3a29b2a7d1d22ea0e5c28e820a6225f45d3655540a32615e46a040f4b9fb6dd888a1d7ca06a1754310f3038cef1971d73f7801aca886e6efc0b8888e013932265e6dbc1ac19855c55f7da0b6babc5c5f4c9cdb386509521cb863ce215d74f0c216d535d9c99132f36de0d60cc2ae2afbed05b451593321fdf3c888f6fd3553720e9c6778cb8eb9fbc0093f45896312d3f015e2f9c42bb89b37232e1c53442592549c99132f36de0d60cc2ae2afbed05b451593321fdf3c888f6fd3553720e9c6778cb8eb9fbc0093f45896312d3f015e2f9c127ca6a852a0a6f976c2fa3223cc3118a16d42d84834dd29d75314d953d09cfc34c54ee4e7e14c250e8e6d825e95aeaa80ff54610531132e2edaef1caaa73d277a076a6abda409cfc2985faf4ad755407110529f32de69f090ebe50350baa1887981c6778cb8eb9fbc00d65443196e32d84dde87ea31498adf50c4f4644798623142da85b09069ba53aea629b2a7a139f8698a9cb134c6f84f1937d1849d35dc9501fea8c20a62265c5db5de39554853f12c0e58968dd3ab418df0bf4e9aee4a80e220a53e65bcd3e121d7ca06a1754310f3038cef1971d73f7801aca886e6efc0b8888e019200baa9bc64ba4594f4201d5395054c1950a836e72a0c43db84cf39a112b23ae06ae5c48cc1d64bee1e17602681ec98a9d074130985c0ae9a1a58fcb43c62d14642fc262ddc0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd204b59f4822ba561454b0a2a585152c28a9594b33d7cccd8a99a7ca26b48d82ea6d0c43d9a4b362e0e319e9606f27454d6bd9415206d326268f32b64b6d961910c05a57f85a37d50d12c6932e27dc0385d809a07b262a741d04c26130984c61163f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd218b5b748437427427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5f331545575a60c29d3f4bce18fcf1fc24443dd45574a61169f53c37489e002681ec98a9d074130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741702ba6877e58fcb43c62d14642fc262ddc0e0dd218b4e1481572a8a29585152b29667af998aa2abad30614e9fa5e70c7e78fe12221eea2aba5308b4fa9e1ba44f001340f64c54e83a0984c2e0786e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebe662a8aaeb4c185547e2a464c997e1fccf79a6c71af8f0c7e78fe12221eea2aba5308b4fa9e1ba44f001340f64c54e83a0985c0ae9a1df963f2d0f18b45190bf098b77038374862d3849e643d380d365b5c0efe374862d3852055caa28a561454b0a2a5652ccf5f331545575a60c29d3f4bce18fcf1fc24443dd45574a61169f53c37489e002681ec98a9d074130984c2e0574d0e124d94d56535594d56535594d5543aab6a0cd38a9f154a8fe544c8a9b45062e0c5c65234ac05acec537ca411b6a129c9d5903e7c7cc8a9b45062e0cccc8a9a150431d09c17d1531531531531531d31f62ae51701ac7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5ec2ac2578d1a1c46dc9d62e14c7d2e5344be4b47f2b484f9316388c6f10e89e5634309a07b262a741d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1dfc6e9025ac7a429ba12fc37427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5ea321a89791b4cb49d7dd5872b13070531f4e9d775a847ba997937306b8f8ac492b1c56096d5197b35841958f25377308309a07b262a741d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1df963f2d0f18b45190bf098b77038374862d3852055caa28a561454aca599ebd4643512f23699693afbab0e56260e0a63e9d3aeeb508f7532f26e60d71f158925638ac12daa32f66b0832b1e4a6ee61061340f64c54e83a0984c2e0574d0ef62da6e84e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca599ebdf0aa7c4c18d5d20a63e9f3f347e88ec29b343e06a50c94553a4a740772184d03d93153a0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0574d0efcb1f96878c5a28c85f84c5bb81c1ba43169c2902ae551452b0a2a5652ccf5ef8553e260c6ae90531f4f9f9a3f447614d9a1f0352864a2a9d253a03b90c2681ec98a9d074130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d7be154f89831aba414c7d3e7e28cc7478536687c0d4a1928aa7494e80ee4309a07b262a741d04c2e0574d0efe2fa98ab1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba43169c27427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1dfc6e9025acfa4115d2b0a2a585152c28a961454b0a2a5652ccf5d93acb2a14c7d678aa6b5eaa0f6a10536fce3d38f2d535a68e85e3f4e895f328194d533a8608c8fe46accf42c0711750519c579a0c2681ec98a9d074130984c261309863c28fcd31195a13a13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151764c28c8082ae459489ec98a9d0741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab29667aed535a56d07db4abe94c1709a5694d31a2dbedb16d04150d8a03b9e677e2e137857194a43d0a1340f64c54e83a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b815d343bf2c7e5a1e3168a3217e1316ee0706e90c5a70a40ab954514ac28a9594b33d76a9ad2b683eda55f4a60b84d2b4a699d94db6d8b6820a86c501dcf33bf1709bc2b8ca521e8509a07b262a741d04c261703c37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2ec9851901055c8b2913d93153a0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652ccf5daa6b4ada0fb6957d2983213f52c82a1b140773ccefc5c26f0ae329487a142681ec98a9d074130b815d343bf2c7e5a1e3168a3217e1316ee0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a70a40ab954514ac28a961454aca599ebb54d695b41f6d2afa5305c26959d36f2a1b91b8c7d98836736de43394d533a8741415c78fd3a257cca065354cea1832abf9514105436280ee799df8b84de15c65290f4284d03d93153a0e826130985c0f0dd09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8bb2614640415722ca44f64c54e83a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b33d76a9ad2b683ed275555e1c2f16d32d844ec93c8231a55c14d95db4179a27f5b7f4c85b90ce13a5ebe9a2b500e703e2bc1dff2dcf4ee7ac7485293ff4b4e97afa68ae401009bc2b8ca521e8509a07b262a741d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545d930a32020ab9165227b262a741d05c0ae9a1df963f2d0f18b45190bf098b77038374862d3852055caa28a561454aca599ebb54d695b41f693aaaaf0e178b6996c4a7d2f55650797a18e445167e3a2d2e0b894e9157c420fd314e67582234e0a6caeda0bcd13fadbdf4bd55b4131a8601ce07c5783bfe5b9e9dcf58e90a527f7d2f556d04f2f431c88a2cfc745a5c17129d22af8841fa629cceb04469c8020137857194a43d0a1340f64c54e83a0984c2e0574d0d7cb1f96878c5a28c85f84c5bb81c1ba43169c24f321e9c069b2dae077f1ba43169c27424f321e9c069b2dae077e86ad0c407869e643d382ba6877f1ba43169c2902ae551452b0a2a585152c28a9594b33d76a9ad2b683eda55f4a60c84fd4b20a86c501dcf33bf1709bc2b8ca521e8509a07b262a741d04c26130985c04fae00 ?_
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_328 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^18 = 666666660000000001) : False := by
  refine byStream h miss 24 0x1c8e4712d637a1727a92d53d204dee9e20b937ccca92a92d53d207f2716760a179b6f058fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d384e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca5973169a30626a15113e3f205ba2a154d8a570352365b71b63039230a03b40c6562e6c3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b815d343bf8dd218b4e13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2965cc5a68c189a85444f8fc816e8a87328d9550d49196e36f8c0e48c280ed031958b9b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0574d0efcb1f96878c5a28c85f84efa3c1c1ba43169c2902ae551452b0a2a5652cb98b4d1831350a889f1f902dd150e651b2aa1a9232dc6df181c918501da0632b17361d04c261703c37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652cb98b4d1831350a889f1f902dd150ca6b91561a91b3db71b181c918501da0632b17361d04c2e0574d0efe374862d6dd210ac7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652c992a7689397949c633b34134d979b6f0a843f38fd29db54184a0c30e9c764171cd60313d0fea97d12be6733168ba015d206bc65d95d6076818cac5cd874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741702ba6877f1ba4316b6e9087e58fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d6dd210dd09d09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594b264a9cf28c7321d905c73580c4f43faa5fa5f463e15d206bc65d95d6076818cac5cd874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741702ba6877e58fcb43c62d14642fc277d1e0e0dd218b4e1481572a8a29585152b2964c9539e518e643b20b8e6b0189e87f54bf4be8c7c2ba40d78cbb2bac0ed031958b9b0e826130b81e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2964c9539e518e643b20b8e6b0189e87f54bf4be8c7c2ba40d78cbb2bac0ed031958b9b0e8261702ba6877e58fcb43c62d14642fc277d1e0e0dd218b4e127990f4e034d96d703bf8dd218b4e1481572a8a29585152c28a9594b264a9cf28c7321d905c73580c4f43faa5fa5f463e15d206bc65d95d6076818cac5cd874130984c2e0574d0d2c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba4096b3e904574ac28a961454b0a2a585152c28a9594b27c9679dc171cd60313d0ffd150e5606bd85dd1d6076818cac5cd874130984c2613098c22c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a709d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a3271d260415722ca44c6562e6c3a0b81e1ba127990f4e034d96d703bf435686202ba6877f1ba43169c27427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652cb98b4d1831350a70f54dd7b7418d1872d388d1eba734397db308df55f400b74519a2339261c5c0d39a1cbed9846faafa02d301da0632b17361d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0ae9a1dfc6e90c5adba421ba13a13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151464e3a4c082ae4594898cac5cd8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2965cc5a68c189a854e5a2d1594127c8cc63ecc42677bc7a9619acef0b101205baf0ac91ad9cdb790ca5422780ed031958b9b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0574d0efcb1f96878c5a28c85f84efa3c1c1ba43169c2902ae551452b0a2a5652cb98b4d1831350a9cb45a2b2824f9198c7d9884cef78f52c3359de1620240b75e159235b39b6f2194a844f01da0632b17361d04c261703c37427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652cb98b4d1831350a9cb45a2b2824f9188e936dc4cef74a4d7580902dd785648d68e6fbcc652a113c076818cac5cd874130b815d343bf2c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a70a40ab954514ac28a961454aca5973169a30626a153968b4565049f23318fb31099def1ea6e62ce4a2c404816ebc2b246b6736de43295089e03b40c6562e6c3a0984c261703c37427427427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a28c9c74981055c8b29131958b9b0e82e0786e849e643d380d365b5c0efd0d5a1880ae9a1df963f2d0f18b4e1481572a8a295652cb98b4d1831350a9ca67b461d11ecfccade158795ec63cb42018118fa2f34de0bc94d2d2d45a6bad3a0aebb3f32b78561e57b18f2d0819d037824fa92f5a50902dd785644e6a5329b2eae038eaf11044f01da0632b17361d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c5451938e93020ab916522632b17361d05c0ae9a1df963f2d0f18b45190bf09df47838374862d3852055caa28a561454aca5973169a30626a15394cf68c3a23e9a9cf998f371860c08c7d179a6f05e145faa6a1236d5750575e95d94e150eea5dc151ce213b92db2a210bc11e5a28833241cf18ce81bc127d497ad284816ebc2b227352994d975701c75788822780ed031958b9b0e826130b815d343bf2c7e5a1e3168a3217e13be8f0706e90c5a7093cc87a701a6cb6b81dfc6e90c5a709d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1dfc6e90c5a70a40ab954514ac28a961454b0a2a5652cb98b4d1831350a9cb45a2b2824f9188e936dc4cef74a4d7580902dd785648d68e6fbcc652a113c076818cac5cd874130984c261702ba6870926ca6ab29aaca6ab29aaca6ab29aada72c8a9b74627d3e14155419bf154a8ff544c8a9b45062eb321a5cbe8aaab19def58802b25b66361e2cd34b97d0e45c13915344a0c8a9b4507854bfa8232cae62919def58802fa2a62a62a62a62a62a63a63ec55ca2e0358fcb43c62d14642ec2a9711bd9af3738c9d62e10c7e29838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d384e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf8dd218b4e13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2958556e236e4eb17038d45abc18fae513cac6840c84ed1dc3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b815d343bf8dd218b4e13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2958556e236e4eb17038d45abc18fae513cac6840c84ed1dc3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b815d343bf2c7e5a1e3168a32176154b88decd79b9c64eb170863f14c1c1ba43169c2902ae551452b0a2a5652b0aadc46dc9d62e071a8b57831f5ca27958d081909da3b874130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594ac2ab711b72758b81c6a2d5e0c7d7289e563420642768ee1d04c2e0574d0efe374812d63d214dd097e1ba13a13a13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab2954643512f236996a2db4eb0e56260e04d14636b83a64f718a9f15418faff158925638ac12daa32f66b0832b1e4a6ee61040c84ed1dc3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b815d343bf2c7e5a1e3168a3217515252e0863f14c1c1ba43169c2902ae551452b0a2a5652a8c86a25e46d32d45b69d61cac4c1c09a28c6d7074c9ee3153e2a831f5fe2b124ac715825b5465ecd6106563c94ddcc2081909da3b874130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594aa321a89791b4ca9975574872b13070268a31b5c1d327b8c54f8aa0c7d7f8ac492b1c56096d5197b35841958f2537730820642768ee1d04c2e0574d0efcb1f96878c5a28c85d45494b8218fc530706e90c5a7093cc87a701a6cb6b81dfc6e90c5a70a40ab954514ac28a961454aca55190d44bc8da65a8b6d3ac39589838134518dae0e993dc62a7c55063ebfc5624958e2b04b6a8cbd9ac20cac7929bb984103213b4770e826130985c0ae9a1dec5b4dd09d09d09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a5594af8553e260c6ae8c647b8a9b8aaf654031f5d928aa7494e80efc20642768ee1d04c2e0786e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0ae9a1df963f2d0f18b45190bbe154f89831aba310c7e29838374862d3852055caa28a561454aca57c2a9f130635746323dc54dc557b2a018faec94553a4a74077e103213b4770e826130b81e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab295f0aa7c4c18d5d18c8f71537155eca8063ebb25154e929d01df840c84ed1dc3a0985c0ae9a1df963f2d0f18b45190bbe154f89831aba310c7e29838374862d3849e643d380d365b5c0efe374862d3852055caa28a561454b0a2a5652be154f89831aba3191ee2a6e2abd9500c7d764a2a9d253a03bf081909da3b874130984c2e0786e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca57c2a9f130635746323dc54dc557b2a018faec94553a4a74077e103213b4770e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a2909da3581055c8b2913213b4770e82e0574d0efcb1f96878c5a28c85df0aa7c4c18d5d18863f14c1c1ba43169c2902ae551452b0a2a5652be154f89831aba3191ee2a6e2abd9500c7d764a2a9d253a03bf081909da3b874130985c0ae9a1dfc5f531563f2d0f18b45190b74eb2ca4431f8a60e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf247151484ed1ac082ae459489909da3b8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d384e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545213b46b020ab916522642768ee1d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4c9d6595078a66a36557c35c24e104722e19cd3a59e49318a315af6f19b6d38c15ce9baeb6870afdb464acab6f445655d6a834e160818faed969b8d0a7266a36557c35c24e104722e092d634847c9dd82bcf840c84ed1dc3a0985c0f0dd09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a42768d60415722ca44c84ed1dc3a0b815d343bf8dd204b59f4822ba561454b0a2a585152c28a961454b0a2a565264eb2ca83c5a65d37dd4d1128692cd375b7b14af99c9e5b8056ef28202f499e0aed4d95dd4345fcb4329bde44d37da8a8a350231bfe117b0f3b895764f9499769beb459d52213a10e38868eb959d8b08cf2a7f941c2e1031f5dc2db89b14e3cb54d68a28b3141750519c579f081909da3b874130984c26130984c31e147e6988cad09d09d09d09d09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a55949f3d12e134ad29aa675020a86c501dca8f0f59274fc8a8188bd31d874130b81e1ba13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741702ba6877e58fcb43c62d14642da3f4acc372845649d0f2360e0dd218b4e1481572a8a29585152b293e7a25c2695a5354cea04150d8a03b951e1eb24e9f91503117a63b0e826130b81e1ba13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741703c37424f321e9c069b2dae077e86ad0c40574d0efcb1f96878c5a70a40ab954514ab293e7a25c2695bd28bd1504150d8a03b951e1eb24e9f91503117a63b0e8261702ba6877e58fcb43c62d14642da3f4acc372845649d0f2360e0dd218b4e127990f4e034d96d703bf8dd218b4e1481572a8a29585152c28a95949f3d12e134ad29aa675020a86c501dca8f0f59274fc8a8188bd31d874130984c2e0786e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545317a63b020ab916522622f4c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4f9e89909fa964150d8a03b951e1eb24e9f91503117a63b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a298bd31d81055c8b2913117a63b0e82e0574d0efcb1f96878c5a28c85b47e95986e508ac93a1e46c1c1ba43169c2902ae551452b0a2a56527cf44c84fd4b20a86c501dca8f0f59274fc8a8188bd31d874130985c0ae9a1df963f2d0f18b45190b68fd2b30dca11592743c8d838374862d3849e643d380d365b5c0efe374862d384e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efe374862d3852055caa28a561454b0a2a585152b293e7a25c2695bd28bd1504150d8a03b951e1eb24e9f91503117a63b0e826130984c2e0786e84e84e84e84e849e643d380d365b5c0efd0d5a1880f0d3cc87a70574d0efc91c545317a63b020ab916522622f4c761d05c0f0dd093cc87a701a6cb6b81dfa1ab431015d343bf2c7e5a1e3169c2902ae551452aca4f9e8b87b2ba85719952aaa82f344968f6d3681cdf1ce07c5783b951e1eb24e9f91503117a63b0e8261703c37427424f321e9c069b2dae077e86ad0c407869e643d382ba6877e48e2a298bd31d81055c8b2913117a63b0e82e0574d0efcb1f96878c5a28c85b47e95986e508ac93a1e46c1c1ba43169c2902ae551452b0a2a56527cf45c3d95d42b8cca95554179a24b47b69b40e6f8e703e2bc1dca8f0f59274fc8a8188bd31d874130985c0f0dd09d09d093cc87a701a6cb6b81dfa1ab43101e1a7990f4e0ae9a1df9238a8a62f4c760415722ca44c45e98ec3a0b81e1ba127990f4e034d96d703bf435686202ba6877e58fcb43c62d3852055caa28a55949f3d1709e69f1587a725418d4d95a4c179a45b4df609f9de4a7f140b839c0f8af0772a3c3d649d3f22a0622f4c761d04c2e0574d0efcb1f96878c5a28c85b47e95986e508ac93a1e46c1c1ba43169c24f321e9c069b2dae077f1ba43169c2902ae551452b0a2a585152b293e7a2e1ecaea15c6654aaaa0bcd12522da7db0737c7381f15e0ee54787ac93a7e4540c45e98ec3a0984c261702ba686be58fcb43c62d14642da3f4acc372845649d0f2360e0dd218b4e127990f4e034d96d703bf8dd218b4e13a127990f4e034d96d703bf435686203c34f321e9c15d343bf8dd218b4e13a13a127990f4e034d96d703bf435686203c34f321e9c15d343bf2471514c5e98ec082ae45948988bd31d8741703c37424f321e9c069b2dae077e86ad0c40574d0efe374862d3852055caa28a561454b0a2a585152c28a95949f3d13213f52c82a1b140772a3c3d649d3f22a0622f4c761d04c26130984c2e027d7004 ?_
  decide +kernel

private theorem tree10_172 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^17 = 66666660000000001) : False := by
  let d := x/10^17%10
  have hx : x%10^18 = 66666660000000001+10^17*d := by
    rw [show 18 = 17+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree10_327 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree10_328 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree10_87 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^16 = 6666660000000001) : False := by
  let d := x/10^16%10
  have hx : x%10^17 = 6666660000000001+10^16*d := by
    rw [show 17 = 16+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree10_171 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree10_172 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree10_43 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^15 = 666660000000001) : False := by
  let d := x/10^15%10
  have hx : x%10^16 = 666660000000001+10^15*d := by
    rw [show 16 = 15+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree10_86 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree10_87 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree10_18 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^14 = 66660000000001) : False := by
  let d := x/10^14%10
  have hx : x%10^15 = 66660000000001+10^14*d := by
    rw [show 15 = 14+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree10_42 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree10_43 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

private theorem tree10_6 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 6660000000001) : False := by
  let d := x/10^13%10
  have hx : x%10^14 = 6660000000001+10^13*d := by
    rw [show 14 = 13+1 by decide,Nat.mod_pow_succ,h]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by unfold d; omega
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hx; exact hitLeaf hx miss 11 (by decide) (by decide) (by decide)
  · rw [h1] at hx; exact tree10_17 miss hx
  · rw [h2] at hx; exact hitLeaf hx miss 3 (by decide) (by decide) (by decide)
  · rw [h3] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h4] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)
  · rw [h5] at hx; exact hitLeaf hx miss 12 (by decide) (by decide) (by decide)
  · rw [h6] at hx; exact tree10_18 miss hx
  · rw [h7] at hx; exact hitLeaf hx miss 1 (by decide) (by decide) (by decide)
  · rw [h8] at hx; exact hitLeaf hx miss 2 (by decide) (by decide) (by decide)
  · rw [h9] at hx; exact hitLeaf hx miss 6 (by decide) (by decide) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem tree10_7 {x : ℕ} (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (x^k))
    (h : x%10^13 = 8020000000001) : False := by
  refine byStream h miss 1 0x6231d4e2 ?_
  decide +kernel

private theorem height10 (t : ℕ)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^10*t)^k)) : False := by
  have h : (1+10^10*t)%10^13 = 1+10^10*(t%1000) := by
    have u : 1+10^10*t ≡ 1+10^10*(t%1000) [MOD 10^13] :=
      ((Nat.mod_modEq t 1000).symm.mul_left' (10^10)).add_left 1
    exact Eq.trans u (Nat.mod_eq_of_lt (by omega))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at h; exact tree10_0 miss h
  · rw [h1] at h; exact tree10_1 miss h
  · rw [h2] at h; exact tree10_2 miss h
  · rw [h3] at h; exact tree10_3 miss h
  · rw [h4] at h; exact tree10_4 miss h
  · rw [h5] at h; exact tree10_5 miss h
  · rw [h6] at h; exact tree10_6 miss h
  · rw [h7] at h; exact tree10_7 miss h

-- Two copies of a 10000-bit indicator handle intervals that straddle a
-- multiple of 10000. A zero slice excludes all possible second blocks.
private theorem emptyWindow {M a b v : ℕ}
    (ha : a ≤ v) (hb : v ≤ b)
    (hit : M/2^(v%10000)%2 = 1 ∧ M/2^(10000+v%10000)%2 = 1)
    (win : b-a < 10000 ∧ M/2^(a%10000)%2^(b-a+1) = 0) : False := by
  let s := a%10000
  let d := v-a
  have hl : M/2^s%2^(d+1) = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show d+1 ≤ b-a+1 by unfold d; omega)),
      show M/2^s%2^(b-a+1) = 0 from win.2,Nat.zero_mod]
  have he : M/2^(s+d)%2 = 0 := by
    rw [pow_add,← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,← pow_succ,
      hl,Nat.zero_div]
  have hsd : s+d = v%10000 ∨ s+d = 10000+v%10000 := by
    have h1 : (s+d)%10000 = v%10000 := by
      unfold s d
      rw [Nat.mod_add_mod, Nat.add_sub_of_le ha]
    have h2 : s+d < 20000 := by unfold s d;omega
    omega
  rcases hsd with h | h
  · rw [h,hit.1] at he; contradiction
  · rw [h,hit.2] at he; contradiction

private theorem forceLeading {m p a b k r : ℕ}
    (ha : a ≤ m/10^p) (hb : m/10^p < b)
    (miss : ∀ l ≤ 24, 7 ∉ Nat.digits 10 (m^l))
    (ok : k ≤ 24 ∧ a^k/10^r%10 = 7 ∧ b^k ≤ (a^k/10^r+1)*10^r)
    (hk : k ≠ 0) : False := by
  have hp : 0 < 10^p := by positivity
  have h1 := Nat.pow_le_pow_left ((Nat.le_div_iff_mul_le hp).mp ha) k
  have h2 := Nat.pow_lt_pow_left ((Nat.div_lt_iff_lt_mul hp).mp hb) hk
  rw [mul_pow, ← pow_mul] at h1 h2
  apply miss k ok.1
  apply mem7 (p*k+r)
  have he : m^k/10^(p*k+r) = a^k/10^r := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by positivity), pow_add,mul_comm (10^(p*k)), ← mul_assoc]
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ ok.2.2)
    · rw [pow_add,← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).mpr h1)
  rw [he,ok.2.1]

-- Each row advances by a six-significant-digit integer step. Nonzero
-- exponents certify a common 7 throughout the interval. For exponent zero
-- we check the indicator at all possible alignments of the second block.
private theorem tiles {m p M s : ℕ} (a b : ℕ)
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (m^k))
    (hs : s < 16)
    (hit : let v := m/10^p/10^(12+s)
           M/2^(v%10000)%2 = 1 ∧ M/2^(10000+v%10000)%2 = 1)
    (rows : List ℕ)
    (cert : rows.foldr (fun w (rest : ℕ → Bool) x =>
      let y := x + w/10000000*10^(w/100000%100)
      let k := w/1000%100
      let r := w%1000
      (if k = 0 then
        decide (∀ i : Fin 16,
          let l := x/10^(12+i.val)
          let h := (y-1)/10^(12+i.val)
          h-l < 10000 ∧ M/2^(l%10000)%2^(h-l+1) = 0)
       else decide (k ≤ 24 ∧ x^k/10^r%10 = 7 ∧ y^k ≤ (x^k/10^r+1)*10^r)) &&
        rest y) (fun x => decide (b ≤ x)) a = true)
    (lo : a ≤ m/10^p) : b ≤ m/10^p := by
  induction rows generalizing a with
  | nil => exact le_trans (of_decide_eq_true cert) lo
  | cons w rows ih =>
    rw [List.foldr_cons] at cert
    obtain ⟨test,next⟩ := Bool.and_eq_true_iff.mp cert
    let y := a+w/10000000*10^(w/100000%100)
    apply ih y next
    by_contra! upper
    split at test
    · have h := of_decide_eq_true test ⟨s,hs⟩
      exact emptyWindow (Nat.div_le_div_right (c:=10^(12+s)) lo)
        (Nat.div_le_div_right (show m/10^p ≤ y-1 by omega)) hit h
    · exact forceLeading lo upper miss (of_decide_eq_true test) (by assumption)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem coverTop {m p s : ℕ}
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (m^k))
    (hs : s < 16)
    (hit : let M : ℕ := 0x5001000100001000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000001000000000100000000000000000000000000000000000100010000000000040000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000100000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410010000000000000000100140000000000000000000000000000001000000000000000000000000000000000000000000000000010000100000000000000000000000000050010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000010000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000100000000000004000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000001000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000500100010000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000000000000000100000000010000000000000000000000000000000000010001000000000004000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000010000000000000001000000000000000000000000000000000000000000000000000000000000000000001000000000000041001000000000000000010014000000000000000000000000000000100000000000000000000000000000000000000000000000001000010000000000000000000000000005001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100100000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000010000000000000010000000000000400000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000100010000000000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000
           let v := m/10^p/10^(12+s)
           M/2^(v%10000)%2 = 1 ∧ M/2^(10000+v%10000)%2 = 1)
    (lo : 10^29 ≤ m/10^p) : 1000000000000000000000000000000 ≤ m/10^p := by
  let M : ℕ := 0x5001000100001000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000001000000000100000000000000000000000000000000000100010000000000040000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000100000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410010000000000000000100140000000000000000000000000000001000000000000000000000000000000000000000000000000010000100000000000000000000000000050010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000010000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000100000000000004000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000001000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000500100010000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000000000000000100000000010000000000000000000000000000000000010001000000000004000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000010000000000000001000000000000000000000000000000000000000000000000000000000000000000001000000000000041001000000000000000010014000000000000000000000000000000100000000000000000000000000000000000000000000000001000010000000000000000000000000005001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100100000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000010000000000000010000000000000400000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000100010000000000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000
  have h0 := tiles (M:=M) 100000000000000000000000000000 100000000000283333323597000000 miss hs hit
    [1040000900000,1028570807188,4297140900000,7138490813363,2646150900000,1200000908218,4000040800000,1028570907189,8211430900000,
     3599990804102,5000010800000,3695650823653,6688960813363,9615380808218,3540000900000,6266670803073,4573330900000,3542610923654,
     4857390900000,4804440918509,5555560916451,3333330915422,3809530914393,4395600913364,5128210912335,1383331000000,8388920909248,
     1111111008219,1040010900000,1324571007190,5714300915422,1333331006161,5128240913364,1538460902044,2120000900000,1788001005132,
     5640000900000,1933370824682,2066670800000,4444440618506,5555550616448,4523810721594,1440471000000,1950001004103,1040060900000,
     1028590807188,3857140900000,3695650923654,6688960913364,9615390908219,3571430921596,4761900912335,4166670916451,2916661003074,
     1383341000000,2833330924683,4666720800000,1620001006161,3333331024684,3030301022626,3636371002045,4444441018510,5555561016452,
     3333331015423,3809521014394,4395611013365,5128201012336,6060611011307,7272731001016,8888881009249,1111111108220,1040200900000,
     1418171107191,5714301015423,1333331106162,5128231013365,1538471002045,1040000900000,1989601105133,4705881017481,6274530915422,
     3809520921596,2857150903073,4000000800000,4444530718507,5555550716449,4523810821595,4687610900000,1933420824682,2066670800000,
     4444530618506,5555550616448,4523800721594,1440471000000,1950001004103,5000001016452,5000001001016,2000001104104,1040060900000,
     1028590807188,4297140900000,7138490813363,2646150900000,1200000908218,4000040800000,1028570907189,8211430900000,3600000804102,
     5000000800000,3695650823653,6688960813363,9615390808218,3540000900000,6266660803073,4573330900000,3542610923654,4857390900000,
     4804440918509,4251201023655,6688971013365,9615381008220,3571431021597,4761901012336,4166671016452,2916661103075,4761971014394,
     8571431001016,3333331024684]
    (by unfold M; decide +kernel) lo
  have h128 := tiles (M:=M) 100000000000283333323597000000 100000000002714285639994000000 miss hs hit
    [8467640800000,1658201106162,3333331124685,3030301122627,3636371102046,4444441118511,5555551116453,3333341115424,3809521114395,
     4395611113366,5128201112337,6060611111308,7272731101017,8888881109250,1111111208221,1042000900000,1427531207192,5714291115424,
     1333331206163,5128241113366,1538461102046,1041000900000,1998951205134,4705981117482,6274531015423,3809521021597,2857141003074,
     1040100900000,1028560807188,2857140900000,4444460818508,5555550816450,4523800921596,8658010911306,1515151006161,1960800917480,
     9150330909248,5555560912335,3333330915422,3809520921596,2857150903073,4000030800000,4444210718507,5555580716449,4523800821595,
     4687620900000,1933320824682,2066700800000,4442210618506,5555830616448,4523740721594,1440471000000,1950001004103,6923081013365,
     2307691104104,5000001116453,5000001101017,2000001204105,1040260900000,1028600807188,4297140900000,7138480813363,2646150900000,
     1200000908218,4000060800000,1028570907189,8211430900000,3600000804102,5000000800000,3695610823653,6688980813363,9615400808218,
     3540000900000,6266670803073,4573330900000,3542600923654,4857400900000,4804440918509,5555560916451,3333330915422,3809520914393,
     4395610913364,5128200912335,1383331000000,8388930909248,1111111008219,1040010900000,1324571007190,5714300915422,1333331006161,
     5128240913364,1538460902044,2120000900000,1788001005132,5640000900000,1933330824682,2066710800000,4441670618506,5555960616448,
     4523700721594,1440471000000,1950001004103,1040060900000,1028610807188,3857140900000,3695650923654,6688960913364,9615390908219,
     3571420921596,4761910912335,4166670916451,2916661003074,1383341000000,2833330924683,4666750800000,1619991006161,3333341024684,
     3030301022626,3636361002045,4444451018510,4251201123656,6688971113366,9615381108221,3571431121598,4761901112337,4166671116453,
     2916661203076,4761971114395]
    (by unfold M; decide +kernel) h0
  have h256 := tiles (M:=M) 100000000002714285639994000000 100000000020016563999626000000 miss hs hit
    [8571431101017,3333331124685,8476000800000,1665811206163,3333341224686,3030301222628,3636361202047,4444451218512,5555551216454,
     3333341215425,3809521214396,4395611213367,5128201212338,6060611211309,7272731201018,8888881209251,1111111308222,1060000900000,
     1428461307193,5714351215425,1333331306164,5128241213367,1538461202047,1050000900000,1999891305135,4705941217483,6274531115424,
     3809521121598,2857141103075,1041000900000,1027740807188,4297220900000,7136860813363,2646320900000,1199900908218,5881140817479,
     8404740807189,8211510900000,3599600804102,5000420800000,3692620823653,6690340813363,9616070808218,3540090900000,6266460803073,
     4573360900000,3542300923654,4857700900000,4804210918509,5555580916451,4523801021597,8658021011307,1515151106162,1960791017481,
     9150341009249,5555551012336,5555551018510,2777771024684,1666691003074,1040110900000,1027740807188,2857220900000,4442150818508,
     5555830816450,4523740921596,8658140911306,1515151006161,1960720917480,9150440909248,5555510912335,5555470918509,2777700924683,
     1666960903073,4000290800000,4420840718507,5558330716449,4523110821595,4687890900000,1930210824682,2069860800000,4208690618506,
     5583330616448,4516860721594,1440501000000,1949991004103,6923071013365,2307691104104,6923071113366,2307691204105,5000001216454,
     5000001201018,2000001304106,1043430900000,1027460807188,4297260900000,7136090813363,2646390900000,1199860908218,5880600817479,
     8405360807189,8211540900000,3599480804102,5000600800000,3691250823653,6690970813363,9616380808218,3540140900000,6266270803073,
     4573370900000,3542170923654,4857830900000,4804100918509,5555600916451,3333350915422,3809550914393,4395620913364,5128230912335,
     1383351000000,8388780909248,1111111008219,5882200917480,8403560907190,5714130915422,1333351006161,5128080913364,1538680902044,
     1999991005132,5640120900000]
    (by unfold M; decide +kernel) h128
  have h384 := tiles (M:=M) 100000000020016563999626000000 100000000164705879649938000000 miss hs hit
    [1928760824682,2071270800000,4104610618506,5595630616448,4513790721594,1440511000000,1950001004103,1040060900000,1027390807188,
     3857260900000,3695210923654,6689160913364,9615490908219,8333250912335,4166590916451,2916691003074,1383341000000,2832870924683,
     4671330800000,1619991006161,3333291024684,3030311022626,3636401002045,4444421018510,5555551016452,3333341015423,3809531014394,
     4395601013365,5128211012336,6060611011307,7272751001016,8888871009249,1111111108220,5882351017481,8403381007191,5714271015423,
     1333331106162,5128241013365,1538481002045,1040100900000,1989591105133,4705941017481,6274640915422,3809410921596,2857500903073,
     4000500800000,4409930718507,5559620716449,4522790821595,4688020900000,1928710824682,2071350800000,4098850618506,5596230616448,
     4513640721594,1440511000000,1950001004103,9999981010278,2000001104104,1040260900000,1027430807188,4297260900000,7136060813363,
     2646390900000,1199860908218,5880580817479,8405400807189,8211550900000,3599400804102,5000610800000,3691160823653,6691010813363,
     9616400808218,3540140900000,6266290803073,4573370900000,3542160923654,4857840900000,4804100918509,4251191023655,6688991013365,
     9615391008220,8333331012336,4166651016452,2916671103075,4761881014394,8571461001016,3333281024684,8472040800000,1658191106162,
     3333331124685,3030311122627,3636361102046,4444451118511,4251201223657,6688971213367,9615381208222,3571431221599,4761901212338,
     4166671216454,2916661303077,4761971214396,8571431201018,3333331224686,8560000800000,1666581306164,3333331324687,3030301322629,
     3636371302048,4444441318513,5555561316455,3333331315426,3809521314397,4395611313368,5128201312339,6060611311310,7272731301019,
     8888891309252,1111111408223,1165000808223,5882351317484,8403361307194,5714281315426,1333331406165,5128241313368,1538471302048,
     1999991405136,4705981317484]
    (by unfold M; decide +kernel) h256
  have h512 := tiles (M:=M) 100000000164705879649938000000 100000000169999997746028000000 miss hs hit
    [6274511215425,3809521221599,2857171203076,1043500900000,9459090707188,4305400900000,6973220813363,2662680900000,1190360908218,
     5758370817479,8541150807189,8219690900000,3558720804102,5041330800000,3392530823653,6826750813363,9684270808218,3549640900000,
     6239160803073,4576080900000,3512300923654,4887700900000,4781030918509,5558310916451,3334710915422,3810900914393,4396980913364,
     5129580912335,1384841000000,8377960909248,1111241008219,5870040917480,8417140907190,5703260915422,1334571006161,5118600913364,
     1553620902044,1999581005132,5645570900000,1616470824682,2383620800000,2767730721594,1443231000000,1949581004103,1044220900000,
     9459170707188,3865410900000,3665330923654,6702740913364,9622280908219,8327820912335,4161150916451,2918451003074,1383611000000,
     2801710924683,4983710800000,1619311006161,3330851024684,3030581022626,3639121002045,4442241018510,5555831016452,4523741121598,
     8658141111308,1515151206163,1960721117482,9150441109250,5555511112337,5555471118511,2777701124685,1666951103075,1043700900000,
     9453110707188,4305460900000,6972020813363,2662800900000,1190290908218,5757480817479,8542140807189,8219750900000,3558420804102,
     5041630800000,3390330823653,6827750813363,9684770808218,3549710900000,6238960803073,4576100900000,3512080923654,4887920900000,
     4780860918509,5558330916451,4523111021597,8659401011307,1515221106162,1111071109249,5555141012336,5554721018510,2776951024684,
     1669581003074,1042810900000,9453400707188,2865470900000,4208400818508,5583330816450,4516860921596,8671900911306,1515841006161,
     1110701009248,5551390912335,5547220918509,2769450924683,1695830903073,4027820800000,4836670717478,6552290715420,5126110900000,
     1613890824682,2386120800000,2746030721594,1443251000000,1949581004103,9999171010278,2000081104104,9999921110279,2000001204105,
     9999991210280,2000001304106]
    (by unfold M; decide +kernel) h384
  have h640 := tiles (M:=M) 100000000169999997746028000000 100000000200499996899908000000 miss hs hit
    [4999991316455,5000011301019,2000001404107,1062530900000,9086680707188,4309140900000,6898480813363,2670150900000,1186000908218,
     5702390817479,8603370807189,8223420900000,3540080804102,5060000800000,3255650823653,6888960813363,9715390808218,3554000900000,
     6226670803073,4577330900000,3498610923654,4901390900000,4770440918509,5559560916451,3335330915422,3811520914393,4397610913364,
     5130200912335,1385531000000,8372930909248,1111311008219,5864360917480,8423360907190,5698290915422,1335131006161,5114230913364,
     1560470902044,1999401005132,5648000900000,1473290824682,2526740800000,5499590716449,1440501000000,1949401004103,1046000900000,
     9085970707188,3869140900000,3651640923654,6708970913364,9625390908219,8325330912335,4158660916451,2919261003074,1383741000000,
     2787330924683,5126850800000,1618991006161,3329741024684,3030701022626,3640361002045,4441251018510,5555951016452,3333541015423,
     3809721014394,4395811013365,5128401012336,6060811011307,7274731001016,8887281009249,1111131108220,5880561017481,8405371007191,
     5712681015423,1333511106162,5126841013365,1540661002045,1999941105133,4703481017481,6278580915422,3797510921596,2893200903073,
     4040100800000,3853530717478,4737790821595,4727680900000,1472620824682,2527440800000,5495000716449,1440501000000,1949401004103,
     9998801010278,2000121104104,1046050900000,9083310707188,4309160900000,6898040813363,2670200900000,1185970908218,5702030817479,
     8603770807189,8223450900000,3539900804102,5060120800000,3254770823653,6889360813363,9715590808218,3554020900000,6226670803073,
     4577340900000,3498520923654,4901480900000,4770370918509,4250201023655,6690971013365,9616391008220,8332531012336,4165861016452,
     2916921103075,4759771014394,8574041001016,3328721024684,8928310800000,1658091106162,3332981124685,3030341122627,3636761102046,
     4444131118511,5555591116453]
    (by unfold M; decide +kernel) h512
  have h768 := tiles (M:=M) 100000000200499996899908000000 100000000283333319999948000000 miss hs hit
    [3333361115424,3809541114395,4395631113366,5128221112337,6060631111308,7272931101017,8888721109250,1111111208221,5882201117482,
     8403571107192,5714121115424,1333351206163,5128081113366,1538681102046,1999991205134,4705681117482,6274981015423,3808311021597,
     2860801003074,1044100900000,9065800707188,2869340900000,4098800818508,5596220816450,4513640921596,8678340911306,1516161006161,
     1110501009248,5549550912335,5543350918509,2765580924683,1709370903073,4040700800000,3805380717478,4736580821595,4728280900000,
     1465720824682,2534370800000,5449800716449,1440551000000,1949391004103,9998771010278,2000121104104,9999881110279,2000011204105,
     1048400900000,9061800707188,4309380900000,6893670813363,2670630900000,1185720908218,5698780817479,8607390807189,8223670900000,
     3538790804102,5061210800000,3246800823653,6892980813363,9717400808218,3554280900000,6225880803073,4577410900000,3497720923654,
     4902280900000,4769760918509,5559630916451,3335380915422,3811560914393,4397650913364,5130240912335,1385571000000,8372640909248,
     1111311008219,5864050917480,8423760907190,5697960915422,1335171006161,5113920913364,1560910902044,1999381005132,5648240900000,
     1464050824682,2535990800000,5439200716449,1440561000000,1949381004103,1046200900000,9062160707188,3869380900000,3650760923654,
     6709370913364,9625590908219,8325170912335,4158500916451,2919321003074,1383741000000,2786410924683,5136060800000,1618971006161,
     3329661024684,3030721022626,3640441002045,4441181018510,4251101123656,6689171113366,9615481108221,8333261112337,4166581116453,
     2916691203076,4761711114395,8571701101017,3332861124685,8943000800000,1665801206163,3333301224686,3030311222628,3636401202047,
     4444411218512,4251201323658,6688971313368,9615381308223,3571431321600,4761911312339,4166661316455,2916661403078,4761971314397,
     8571441301019,3333321324687]
    (by unfold M; decide +kernel) h640
  have h896 := tiles (M:=M) 100000000283333319999948000000 100000001660199958590408000000 miss hs hit
    [4101440724687,1762500703071,9213610800000,1666651406165,3333341424688,3030301422630,3636361402049,4444451418514,5555551416456,
     3333331415427,3809531414398,4395601413369,5128211412340,6060601411311,7272731401020,8888891409253,1111111508224,1470000908224,
     5882341417485,8403371407195,5714281415427,1333331506166,5128241413369,1538471402049,1999991505137,4705961417485,6274571315426,
     3809441321600,2857391303077,7444010703077,7556000701013,3643920824682,8756080800000,3421790820566,4057820900000,4549270811305,
     8650520810276,2040020900000,3832990816450,1418590907189,6381130800000,1404430906160,6995570900000,5084550817479,3515450800000,
     1035530908218,2822190812334,3684730823653,3853770900000,4124380924683,3305870922625,3911920920567,4720010918509,5831110916451,
     3471110915422,3947310914393,4533380913364,5265990912335,6198380911306,9150540900000,7286640909248,1124881008219,4642410917480,
     9781180907190,6180970900000,1300441006161,4737740920567,2480080902044,1958661005132,3052540917480,3138640900000,4193840922625,
     1066611000000,1908671004103,5336800700000,4325010716449,1167490800000,3643170824682,8756830800000,3421170820566,4282300923654,
     3104370918509,4962420913364,1030431008219,7782200912335,3615530916451,3095781003074,1410891000000,1778340819537,1352660907189,
     1769560900000,1551101006161,3085321024684,3057861022626,3911941002045,4223981018510,5583111016452,3347111015423,3823311014394,
     4409381013365,5141981012336,6074391011307,7410521001016,8778651009249,1112481108220,5758421017481,8541161007191,5604051015423,
     1345731106162,5031791013365,1690051002045,1995861105133,4540571017481,6550130915422,3759740924683,2850090805131,2756150803072,
     3156150800000,7197330810276,2964650903073,7157240811305,6255380814392,4574350900000,4193310922625,1066661000000,4387881022626,
     7562121001016,1995861104104]
    (by unfold M; decide +kernel) h768
  have h1024 := tiles (M:=M) 100000001660199958590408000000 100000001666600013914398000000 miss hs hit
    [5409590700000,4280190716449,1171980800000,3636290824682,8763710800000,3415480820566,4058450900000,4545960811305,8650860810276,
     2040320900000,3827990816450,1418890907189,6383110800000,1404260906160,6995740900000,5079240817479,3520760800000,1035300908218,
     2820840812334,3681080823653,3854500900000,4123620924683,3305930922625,3911990920567,4720070918509,4182291023655,6826781013365,
     9684291008220,8278211012336,4111541016452,2934581103075,4610321014394,8750601001016,3016341024684,1076690900000,1412940820566,
     1858710900000,1660701106162,3308531124685,3033051122627,3663941102046,4422381118511,5558321116453,4523111221599,8659391211309,
     1515221306164,1111071309251,5555141212338,5554721218512,2776951224686,1669581203076,7800410701013,3414430824682,8985570800000,
     3232210820566,4076770900000,4449570811305,8660500810276,2049000900000,3683320816450,1427570907189,6441000800000,1399440906160,
     7000560900000,4924900817479,3675100800000,1028550908218,2782230812334,3574980823653,3875720900000,4101440924683,3307850922625,
     3913920920567,4722000918509,5833110916451,3472120915422,3948300914393,4534380913364,5266980912335,6199390911306,9160510900000,
     7278660909248,1124981008219,4633420917480,9791160907190,6186960900000,1299941006161,4723780920567,2498040902044,1958361005132,
     3040580917480,3154600900000,4172880922625,1068711000000,1908361004103,5642900700000,2828290716449,1317170800000,3413660824682,
     8986340800000,3231570820566,4279300923654,3109370918509,4967410913364,1030921008219,7778290912335,3611540916451,3097081003074,
     1411091000000,1598430819537,1364630907189,1775560900000,1550601006161,3083531024684,3058061022626,3913931002045,4222381018510,
     5583321016452,4516861121598,8671891111308,1515841206163,1110701209250,5551391112337,5547221118511,2769451124685,1695831103075,
     7780010701013,3391440824682]
    (by unfold M; decide +kernel) h896
  have h1152 := tiles (M:=M) 100000001666600013914398000000 100000002000001040001293354964 miss hs hit
    [9008560800000,3213210820566,4078670900000,4439570811305,8661500810276,2049900900000,3668320816450,1428470907189,6447000800000,
     1398940906160,7001060900000,4908910817479,3691090800000,1027850908218,2778230812334,3563980823653,3877920900000,4099140924683,
     3308060922625,3914110920567,4722200918509,5833320916451,4454361021597,8796891011307,1522091106162,1106951109249,5513891012336,
     5472221018510,2694451024684,1958331003074,7777900701013,3389140824682,9010860800000,3211310820566,2638860900000,2746060921596,
     3670620916451,6376260911306,1584591006161,1069451009248,5138890912335,4722220918509,1944450924683,3055540805131,2777770803072,
     3177780800000,7100010810276,2972220903073,7070720811305,6222950814392,4588410900000,4170600922625,1068941000000,4385601022626,
     1319531107191,5096111119540,1204671207192,5111111219541,1203171307193,5112611319542,1203021407194,4155821422630,7272761401020,
     1999991504108,9900000904108,4095250821595,3904760820566,8400010800000,4658810817479,3934110900000,7600070810276,2600000900000,
     3999990815421,1028570907189,1714330800000,7852460119531,4872510218502,5121050217473,5421170216444,5786670215415,6236190214386,
     6795600213357,7501540212328,8407270211299,9592730210270,1759970224676,9422250209241,8497800201008,4879980208212,3573320215415,
     1295240307183,4442670219531,5893130213357,1092510306154,5559230217473,3455310121588,2288480014384,1073550008209,495600020557,
     2005720004093,4995060018500,4729850011297,7276040001006,1999680002035,4253300023645,1374540106152,1200030105123,1333040006151,
     331270012325,1001050009238,474420014383,385430017470,836430011296,522660018499,611870016441,505150001005,5549640018500,
     4915420017471,3534620002035,374180021586,125180004092,43090011295,16590005120,4270012323,3690024671,32690003062,
     571570017470,378700018499]
    (by unfold M; decide +kernel) h1024
  have h1280 := tiles (M:=M) 100000002000001040001293354964 100000002000001040179999996711 miss hs hit
    [600160013354,392330011296,955590008209,495580020557,2005740004093,4731500019529,4926270120559,4365700221589,1723430305125,
     8800030210270,1333140115414,2267120104094,5710220014384,6290940001006,7997280008210,3665960124675,2433410204095,3692030113356,
     6830760214386,2280000304096,2239960220560,4333900223647,9626160208212,4476290222618,3936710116443,5347000117472,6501970215415,
     6933970103066,5199910218502,4865500211299,2993450303067,3342600323648,3837960321590,4524690319532,5457560317474,3189180316445,
     3578670315416,4052190314387,4635600313358,5365540312329,6295270311300,9472750301009,7150200309242,1133770408213,3746410317474,
     1076330407184,3847680315416,1542130406155,3522910313358,4002490302038,1935990405126,2284440311300,8303200206154,4391010209241,
     5106090219531,2872180223647,4295620322619,3800740316445,8400060301009,1936790404097,4135660323648,3708810318503,5500190313358,
     1077540408213,7410650312329,4693300320561,3065600403068,2268590314387,9515450310271,1968050301009,4048560213357,1164250307183,
     4022780320561,1334140406155,2894120424678,3083370422620,4108380402039,4075360418504,5605420416446,3357870415417,3833790414388,
     4419600413359,5151940412330,6084070411301,7492750401010,8715000409243,1113370508214,5668820417475,8639380407185,5527600415417,
     1354210506156,4967700413359,1784890402039,1993590505127,4425940417475,4154680312329,4091360318503,1341190307183,2556070222618,
     1898740305125,8798400210270,2533480221589,3296210303067,3634510214386,4665740120559,3825330224676,7733500012326,5246670118501,
     4487890119530,3715910114385,4946190019529,3415800016442,1010970009238,550530013354,1804840005122,1250480107181,7928800012326,
     1959960104094,1839660205124,1514630306154,4390150209241,5103090219531,2870970223647,4295650322619,6452100313358,1017540407184,
     6217340416446,5340050401010]
    (by unfold M; decide +kernel) h1152
  have h1408 := tiles (M:=M) 100000002000001040179999996711 100000002000001040283052578127 miss hs hit
    [1993670504098,2242710220560,4665660219531,4872910218502,5121450217473,5421580216444,5787060215415,6236590214386,6796010213357,
     7501940212328,8407670211299,9593130210270,1754360224676,9428260209241,8500990201008,4877190208212,3570510215415,1295560307183,
     4437870219531,5895540213357,1092790306154,5554820217473,3439360121588,2568470014384,732860010267,580690008209,429710018499,
     2231610004093,4435060018500,5009850011297,7676040001006,1959680002035,3413300023645,1442540106152,1204030105123,1293040006151,
     91270012325,15360024672,1105690009238,539850017470,349420020557,727010011296,242660018499,565580015412,126290016441,
     393300021586,711850001005,4869640018500,4955420017471,4134620002035,571260017470,338700018499,37550021585,762610013354,
     472330011296,1075590008209,477030019528,2184290004093,4314600123646,4467390221589,1724070305125,8798020210270,1313160115414,
     2311120104094,5310220014384,6810940001006,7717280008210,3601960124675,2441410204095,3656030113356,6830360214386,2280400304096,
     2233560220560,4332700223647,9632160208212,4470690222618,3960710116443,5343000117472,6502770215415,6981970103066,5193910218502,
     4868300211299,2993770303067,3341800323648,3838040321590,4524770319532,5457640317474,3835340423649,6941000413359,9731410408214,
     8241040412330,4070120416446,2946480503069,4512570414388,8862700401010,2787340424678,1059690306154,4389410209241,2189310220560,
     8511360011297,687060014383,40210011295,38960021585,90460010266,263340003063,389980002034,106710006150,53320008208,
     431990023644,9954650010268,3539320024674,4598310013355,295310020557,4221090023645,7232600012326,2069420017471,532720011296,
     1124590008209,297360019528,2429300004093,6576070014384,4753720102036,1983000105123,1427430207182,4352690112327,5706960217473,
     5661530122618,426760013354]
    (by unfold M; decide +kernel) h1280
  have h1536 := tiles (M:=M) 100000002000001040283052578127 100000002000166040062313899291 miss hs hit
    [1992040005122,1245800107181,7811800012326,1978680104094,1839430205124,4839140320561,1633420506156,3289400524679,3035610522621,
     3683580502040,4407520518505,5560540516447,3335790515418,3811950514389,4398000513360,5130580512331,6062950511302,7294750501011,
     8871480509244,1111330608215,5861050517476,8426990507186,5695600515418,1335420606157,4053840623651,4832210618506,2778280616448,
     5769950613361,5594880611303,3638360602041,9998690608216,7307570713362,7169250800000,1093330906160,7306670900000,4438230618506,
     5614110504099,1665860606157,6662910615419,1466720800000,3999920820566,9000050808218,5400030800000,2315010719537,4568500800000,
     4133270815421,3506670900000,4342590923654,3712630921596,4410030919538,5353560917480,3141170916451,3533340915422,4009520914393,
     4595610913364,5328200912335,6260610911306,9772740900000,6788870909248,1131111008219,4082350917480,1040331007190,6554380900000,
     1269331006161,3866650920567,3600050902044,1939991005132,2436430911306,4003670900000,2887200922625,1197281000000,1889991004103,
     4095460821595,3904800820566,4095630923654,3415480918509,5273530913364,1061541008219,7533310912335,3366650916451,3176671003074,
     1423331000000,1157180907189,4542780920567,1280001006161,2973321024684,3070311022626,4036381002045,4124431018510,5595551016452,
     3353341015423,3829521014394,4415601013365,5148211012336,6080601011307,7472751001016,8728871009249,1113111108220,5702351017481,
     8603381007191,5554261015423,1351331106162,4988241013365,1758491002045,1993991105133,4465941017481,3941350912335,4355360918509,
     1577570924683,1467300905131,9998390810276,3997340818508,3000490903073,6567850814392,1432890800000,1896330316446,6658000415417,
     7133930414388,1205150307183,7599220413359,1045050405126,7407030412330,4797460419533,4586750411301,4001880418504,6594180410272,
     3255910403068,8956050409243]
    (by unfold M; decide +kernel) h1408
  have h1664 := tiles (M:=M) 100000002000166040062313899291 100000002000201040152844252500 miss hs hit
    [4549970421591,9883950408214,3252180401010,5378400414388,8977670407185,4707230418504,3868220422620,1379440506156,3298600403068,
     5133360416446,5257070411301,1629960505127,3387380410272,6705030414388,2294170304096,9636230301009,4101920421591,3115610424678,
     2481880504098,1171140508214,5068140415417,3358500418504,2405700311300,4415500320561,8913140308213,1644810406155,7931410411301,
     3556010524679,3695640522621,4301590520563,5109560518505,6220570516447,3665800515418,4141970514389,4728010513360,5460600512331,
     6392960511302,7605060510273,9221200509244,1144330608215,2890940517476,1172710607186,3055510515418,1632430606157,3492820623651,
     4997220618506,2844270616448,5868970613361,5660880611303,3935370602041,9800680608216,7291070713362,5117320900000,4443610919538,
     1041631000000,4257201022626,7692801001016,1993991104104,4098150821595,3905160820566,8407600800000,4652420817479,3934750900000,
     7596470810276,2600360900000,1428330907189,1716710800000,4932790414388,3945460321591,2593770322619,2433250404097,5332640413359,
     2865150320562,2735630318503,5530810213357,3675710212328,7090770214386,1055040308212,8323580412330,1695150424678,8389130411301,
     3473750402039,7822370410272,6400480307184,2155370316445,3220500302038,7752990312329,1095900509243,1222890404097,5745490415417,
     8165690408214,8152630401010,1015560507185,5940960215415,9387340103066,1229780308212,3901290221589,3404570214386,8480140211299,
     9613180210270,3238710219531,4291180113356,3472830123646,3799130120559,4111140124675,4862710112327,1902040104094,1819580205124,
     2503940224676,6321790009239,9994450201008,8398560117473,9929630310271,1424280406155,1121720408213,4199720321590,5570470417475,
     1288780506156,1431320416446,8757390411301,4166790419533,1633320505127,4186340421591,1015410424678,2841660403068,1447830317474,
     4527920320561,2889640319532]
    (by unfold M; decide +kernel) h1536
  have h1792 := tiles (M:=M) 100000002000201040152844252500 100000002001666044766649823900 miss hs hit
    [5761590314387,5740900417475,8663170409243,2011170504098,8911170408214,1425930418504,1641090405126,4086830524679,3835650522621,
     4441600520563,5249580518505,3016900517476,3343680516447,3735810515418,4211970514389,4798020513360,5530600512331,6462970511302,
     7675070510273,9291200509244,1151340608215,2260790517476,1242710607186,2495530515418,4454830522621,1249950606157,3373810623651,
     5032220618506,2858280616448,5889970613361,5674880611303,3998380602041,9758680608216,7287570713362,7174050800000,1093130906160,
     7306870900000,3758200618506,1121440604099,1585850606157,6302900615419,1472320800000,3992320820566,9004850808218,5402830800000,
     2243000719537,4575700800000,4127670815421,3507230900000,4341710923654,3712710921596,4410110919538,5353640917480,3869741023655,
     6889001013365,9715411008220,8253311012336,4086651016452,2942671103075,4541871014394,8831501001016,2873201024684,2508030900000,
     4958920920567,1628001106162,3297321124685,3034311122627,3676381102046,4412431118511,5559551116453,3335331115424,3811531114395,
     4397601113366,5130211112337,6062601111308,7292751101017,8872871109250,1111311208221,5864341117482,8423391107192,5698261115424,
     1335131206163,5114241113366,1560491102046,1999391205134,4681941117482,6314571015423,3689331021597,3217741003074,2035640821595,
     3908080820566,8463110800000,4477160921596,3977850916451,6683480911306,1615311006161,1051011009248,4954640912335,4353560918509,
     1575770924683,1473000905131,9983400810276,3973340818508,3004990903073,6534850814392,1471910800000,4432850200000,6662340515418,
     4830390219531,7138510514389,3511220424678,7378270513360,1130890505127,7331080512331,4733270519534,4661070511302,3936010518505,
     6670420510273,2545830517476,9676740509244,3835010623651,2323120621593,4174780618506,3716920622622,6497010613361,6261160611303,
     3074560619535,1156190708216]
    (by unfold M; decide +kernel) h1664
  have h1920 := tiles (M:=M) 100000002001666044766649823900 100000002013845909921905909900 miss hs hit
    [7141000713362,5120920900000,4438200919538,1042181000000,4256571022626,1328751107191,4125791122627,7314801101017,1999391204105,
     4118220821595,3908770820566,8476040800000,4594780817479,3940520900000,7563990810276,2603600900000,1426170907189,1738330800000,
     5092720514389,5398570421592,2360110504098,5500030513360,4301620420563,2811230421591,6183440307184,6079020311300,8298670512331,
     1945720524679,8119240511302,3310670502040,7966380510273,4185470623651,2457240621593,4375970618506,3578680616448,6970560613361,
     6395270611303,2538070619535,1229950708216,7107480713362,7217280800000,1091330906160,7308670900000,5228220419533,1157580507185,
     5252660619535,3709990621593,7600680613361,1432680800000,3923880820566,9048080808218,5428040800000,1594690719537,4640530800000,
     4077240815421,3512270900000,4333790923654,3713430921596,4410830919538,5354360917480,3141570916451,3533740915422,4009920914393,
     4596010913364,5328600912335,6261010911306,9776740900000,6785680909248,1131151008219,4078740917480,1040731007190,6556780900000,
     1269131006161,3861050920567,3607250902044,1939871005132,2434030911306,4007670900000,2878800922625,1198121000000,1889871004103,
     4027460821595,3908800820566,4094430923654,3417480918509,5275530913364,1061741008219,7531720912335,3365040916451,3177191003074,
     1423411000000,1154780907189,4537580920567,1280561006161,2972601024684,3070391022626,4037181002045,4123791018510,4241181123656,
     6709001113366,9625411108221,8325311112337,4158651116453,2919271203076,4739871114395,8597501101017,3287201124685,2520520900000,
     4949220920567,1662801206163,3329721224686,3030711222628,3640371202047,4441241218512,5555951216454,3333531215425,3809731214396,
     4395801213367,5128411212338,6060801211309,7274751201018,8887271209251,1111131308222,5880541217483,8405391207193,5712661215425,
     1333511306164,5126841213367]
    (by unfold M; decide +kernel) h1792
  have h2048 := tiles (M:=M) 100000002013845909921905909900 100000002020039979590245909900 miss hs hit
    [1540691202047,1999931305135,4703541217483,6278571115424,3797321121598,2893751103075,1496280821595,3938100820566,9033420800000,
     4125420817479,3987450900000,7300030810276,2630000900000,1408570907189,1914350800000,4525180719536,6686360711304,7278850800000,
     1076660906160,7323340900000,4966500820566,9400110808218,5633390800000,4536170822624,3930370815421,3553340900000,4269250923654,
     3719300921596,4416690919538,5360230917480,4736591021597,8861341011307,1525311106162,1105011109249,5494641012336,5433551018510,
     2655771024684,2093691003074,1493420821595,3938220820566,9035720800000,4416880921596,3992920916451,6698550911306,1616821006161,
     1050111009248,4945530912335,4335470918509,1557700924683,1530260905131,9832670810276,3732230818508,3050200903073,6203300814392,
     1863700800000,4501550719536,6696840711304,5128010900000,4383960919538,1047601000000,4250241022626,1329201107191,5088381119540,
     1205441207192,4152791222628,7277001201018,1999931304106,4387700821595,3944960820566,9163800800000,4015620817479,3998430900000,
     7238270810276,2636180900000,1404450907189,1955510800000,7483480713362,4878130720565,7163840800000,1073230906160,7326770900000,
     4836120820566,9482450808218,5681430800000,4392060822624,3978410815421,3562950900000,4254150923654,3720670921596,4418070919538,
     5361600917480,3145190916451,3537360915422,4013540914393,4599630913364,5332220912335,6264630911306,9812940900000,6756710909248,
     1131511008219,4046190917480,1044351007190,6578500900000,1267321006161,3810370920567,3672410902044,1938791005132,2412250911306,
     4043870900000,2802780922625,1205721000000,1888791004103,3411660821595,3945000820566,4083570923654,3435580918509,5293630913364,
     1063551008219,7517230912335,3350570916451,3181891003074,1424141000000,1133060907189,4490520920567,1285631006161,2966091024684,
     3071101022626,4044421002045]
    (by unfold M; decide +kernel) h1920
  have h2176 := tiles (M:=M) 100000002020039979590245909900 100000016571401063907675909900 miss hs hit
    [4118001018510,5596361016452,3353741015423,3829921014394,4416011013365,5148601012336,6081011011307,7476761001016,8725661009249,
     1113151108220,5698731017481,8607401007191,5551051015423,1351691106162,4985451013365,1762911002045,1993871105133,4461101017481,
     3961510912335,4331230918509,1553460924683,1543680905131,9797360810276,3675720818508,3060800903073,6125560814392,1955530800000,
     7443470713362,4854800720565,5117010900000,4371250919538,1048871000000,4248761022626,7701241001016,1993871104104,3413730821595,
     3945360820566,9171480800000,4009150817479,3999080900000,7234610810276,2636540900000,1404210907189,1957940800000,7435020713362,
     4849840720565,7171520800000,1073030906160,7326970900000,4828440820566,9487300808218,5684260800000,4383580822624,3981230815421,
     3563510900000,4253270923654,3720750921596,4418150919538,5361680917480,3867331023655,6893021013365,9717421008220,8251701012336,
     4085041016452,2943191103075,4537481014394,8836721001016,2863961024684,2600450900000,4882540920567,1628571106162,3296591124685,
     3034391122627,3677181102046,4411791118511,4250181223657,6691001213367,9616411208222,8332511212338,4165851216454,2916931303077,
     4759671214396,8574101201018,3328601224686,2645460900000,4851570920567,1666281306164,3332961324687,3030351322629,3636781302048,
     4444111318513,4251191423659,6688981413369,9615401408224,8333321412340,4166651416456,2916671503079,4761871414398,8571481401020,
     3333241424688,1972320903073,5166760815421,4859440900000,6399080914393,1666661506166,3333321524689,3030301522631,3636381502050,
     4444431518515,5555551516457,3333331515428,3809521514399,4395611513370,5128201512341,6060601511312,7272761501021,8888851509254,
     1111111608225,5882311517486,8403411507196,5714231515428,1333331606167,5128221513370,1538571502050,1999991605138,4705771517486,
     6274841415427,3808691421601]
    (by unfold M; decide +kernel) h2048
  have h2304 := tiles (M:=M) 100000016571401063907675909900 100000016660051400999275909900 miss hs hit
    [2859611403078,8360920901015,3643881024684,2827071023655,2958821022626,3109401021597,3282561020568,3483051019539,3716981018510,
     3992171017481,4318981016452,4711131015423,5187321014394,5773401013365,6506001012336,7438401011307,8650531010278,1026661109249,
     1248901108220,1477461016452,1418601107191,4641021014394,1578441106162,3339750919538,8065801012336,1964471105133,2755701003074,
     8056550900000,9549541010278,7103790924684,8962420810276,4837390919538,1605401005132,9511311001016,1586651104104,5617561017481,
     6041000914393,1073411007190,1219351108220,2822061012336,3684341023655,2049531003074,3919481019539,6213101015423,2986741103075,
     3773171124685,3305861122627,3911931120569,4720001118511,5831121116453,3471111115424,3947301114395,4533391113366,5265981112337,
     6198391111308,8650651101017,7786531109250,1124881208221,4642261117482,9781331107192,4611881115424,1457351206163,4737441120569,
     2480451102046,1958651205134,3052281117482,8410191009249,1421341012336,3780721002045,2243861004103,2921921022626,5091151019539,
     5450011016452,4400411122627,8926411110279,2082681204105,4108540815421,1813260905131,3125260900000,4280120916451,1171981000000,
     3636261024684,2827401023655,2959151022626,3109731021597,3282891020568,4282191123656,3104521118511,4962571113366,1030441208221,
     7782101112337,3615391116453,3095831203076,3245831114395,9122721110279,1403751124685,5137011019539,1353161107191,4637901014394,
     4887301120569,1192951206163,3085231224686,3057861222628,3912041202047,4223881218512,5583111216454,4516901321600,8671791311310,
     1515841406165,1110691409252,5551441312339,5547221318513,2769451324687,1695801303077,7803680901015,3414391024684,2837051023655,
     2968801022626,3119371021597,3292531020568,3493041019539,3726951018510,4002161017481,4328951016452,4721101015423,5197301014394,
     5783381013365,6515981012336]
    (by unfold M; decide +kernel) h2176
  have h2432 := tiles (M:=M) 100000016660051400999275909900 100000020000104001285707219900 miss hs hit
    [7448381011307,8660511010278,1027661109249,1249891108220,1397691016452,1427581107191,4571181014394,1586421106162,2042800919538,
     8135641012336,1971461105133,2775611003074,8256100900000,9459741010278,5706830924684,2357770800000,3893730716449,2721060900000,
     3236770919538,1745091005132,9551231001016,1583651104104,5487911017481,6395930900000,1137691007190,1218361108220,2782071012336,
     3574581023655,2249091003074,3759831019539,6253021015423,2998711103075,3752221124685,3307861122627,3913921120569,4722001118511,
     5833111116453,4454401221599,8796781211309,1522091306164,1106941309251,5513951212338,5472221218512,2694451224686,1958301203076,
     7779200901015,3391401024684,2838041023655,2969801022626,3120371021597,3293541020568,3494031019539,3727961018510,4662711121598,
     3670581116453,6376201111308,1584591206163,1069441209250,5138951112337,4722221118511,1944451124685,3055271005133,2777741003074,
     8277500900000,9450141010278,2972211103075,7070781011307,6222961014394,1587291106162,6944491009249,1388901012336,3888841002045,
     2222231004103,2727311022626,5123591019539,5482441016452,4393921122627,8939391110279,2083331204105,9916651210280,2008331304106,
     9991651310281,2000831404107,9999151410282,2000081504108,9999901510283,2000001604109,8722221004109,4095191021597,3904751020568,
     4105261019539,4339171018510,4614371017481,4941171016452,5333321015423,5809521014394,6395601013365,7128201012336,8060601011307,
     9272721010278,1088881109249,7111331001016,5999871008220,5999841015423,1028581107191,1047711006161,6666060909248,1742940600000,
     5457610518505,5121040517476,5421180516447,5786660515418,6236190514389,6795610513360,7501540512331,8407270511302,9592730510273,
     1759650524679,9422580509244,8497940501011,4879840508215,3573130515418,1295250607186,4442410519534,5893300513360,1092530606157,
     5558860517476,3453910421591]
    (by unfold M; decide +kernel) h2304
  have h2560 := tiles (M:=M) 100000020000104001285707219900 100000020000104499848088989570 miss hs hit
    [2312540314387,1092580308212,4560320220560,2057180304096,4950590318503,4753070311300,7305800301009,1996890302038,4185160323648,
     1380190406155,1200330405126,1330050306154,3126620212328,1010530309241,4584050214386,3753250217473,8562620211299,4993730218502,
     6187370216444,5514150201008,5496490318503,4918850317474,3581530302038,3131760221589,1804460204095,2176930111298,1119990107181,
     4513450119530,5526190217473,3752430218502,6170230213357,3987760211299,9649600208212,4558490220560,2057420304096,4683330319532,
     4925900420562,4365650521592,1723480605128,8799860510273,1331300415417,2271170404097,5673580314387,6337900301009,7972800308213,
     3659600424678,2434190504098,3688650413359,6830700514389,2280040604099,2239230520563,4333730523650,9626850508215,4475600522621,
     3939760416446,5346490417475,6502050515418,6939710403069,5199170518505,4865840511302,2993490603070,3342470623651,3837960621593,
     4524690619535,5457560617477,3189180616448,3578670615419,4052190614390,4635610613361,5365530612332,6295280611303,9472870601012,
     7150080609245,1133770708216,3746240617477,1076350707187,3847480615419,1542150706158,3522710613361,4002770602041,1935980705129,
     2284260611303,8304700506157,4390110509244,5103050519534,2870930523650,4295630622622,3800930616448,8400530601012,1936780704100,
     4134930623651,3708990618506,5500370613361,1077550708216,7410560612332,4692930620564,3065680703071,2267980614390,9515630610274,
     1968510601012,4042400513360,1164560607186,4022090620564,1334210706158,2894010724681,3083370722623,4108510702042,4075230718507,
     5605430716449,3357860715420,3833790714391,4419610713362,5151940712333,6084070711304,7492880701013,8714880709246,1113370808217,
     5668630717478,8639560707188,5527420715420,1354230806159,4016650823653,4843860818508,2782760816450,5776510813363,5599130811305,
     3656350802043,9986900808218]
    (by unfold M; decide +kernel) h2432
  have h2688 := tiles (M:=M) 100000020000104499848088989570 100000020016604022709661989570 miss hs hit
    [7306500913364,2238240911306,1455910905131,3996380920567,2501020916451,5118321019539,1196521106162,4666531012336,4705721017481,
     1929441105133,9999871010278,2695171023655,2691360900000,4641210914393,2377170924683,3334860920567,1817410922625,1818791005132,
     5999671014394,2000031104104,1665871024684,6975370911306,3676890800000,4374020818508,6141140704101,1658620806159,6629120815421,
     4672010902044,4999221020568,9000511008220,4279850921596,5203081019539,1419241000000,3585381022626,3697301015423,8891780909248,
     8323121011307,2812151103075,4115821123656,3712621121598,4410031119540,5353561117482,3141171116453,3533341115424,4009521114395,
     4595611113366,5328201112337,6260611111308,9272871101017,7288751109250,1131111208221,4082171117482,1040351207192,4253091123656,
     1499451206163,3866371120569,3600491102046,1939991205134,2436171111308,6971331006162,5110121009249,2278541022626,5247150916451,
     3048940918509,4497010902044,7243220911306,4954271019539,1320751004103,5996021016452,4027051122627,9673121110279,2120021204105,
     4088451021597,3905161020568,4095511123656,3415651118511,5273701113366,1061551208221,7533221112337,3366471116453,3176721203076,
     2561381114395,9371631110279,1800501101017,6762531013365,9805561007191,4542101120569,1280071206163,2973221224686,3070301222628,
     4036511202047,4124301218512,5595561216454,3353331215425,3829521214396,4415611213367,5148201212338,6080611211309,7472871201018,
     8728751209251,1113111308222,5702171217483,8603561207193,5554091215425,1351351306164,4988041213367,1758771202047,1993991305135,
     4465481217483,3942861112337,4353561118511,1575791124685,1472961105133,9983431010278,3973451018510,3004971103075,6534901014394,
     7885050906161,6566950909248,6585270701013,2265210719536,1773470800000,1393430616449,6659230715420,7135160714391,1292600607186,
     7591720713362,1055040705129]
    (by unfold M; decide +kernel) h2560
  have h2816 := tiles (M:=M) 100000020016604022709661989570 100000020023719928745654989570 miss hs hit
    [7398270712333,4788670719536,4596770711304,3993080718507,6604220710275,3264680703071,8948520709246,3845900823653,2321840821595,
     4172690818508,3719630822624,6490340813363,6259400811305,3080930819537,1155270908218,7141440913364,2304260911306,1654000905131,
     6134240916451,1786571005132,1532991106162,5101211009249,2239521022626,5427250916451,2988910918509,4977240902044,6973090911306,
     4930261019539,1365771004103,5960001016452,4025251122627,9676721110279,4486851222628,7693451201018,1993981304106,4035441021597,
     3908751020568,4109261019539,4343171018510,4618381017481,4945171016452,5337321015423,5813521014394,6399601013365,7132211012336,
     8064601011307,9276721010278,1089281109249,7143341001016,5971861008220,5971831015423,1031781107191,1051731006161,6545980909248,
     1219080800000,2661670717478,1733830800000,4825360714391,3817260621594,2575420622622,2466160704100,5316190713362,5509240618506,
     6446540513360,3858630512331,6724830514389,1164730608215,8316260712333,1673120724681,8412960711304,3490210702042,7807730710275,
     4156390823653,2461970821595,4382880818508,3583170816450,6977110813363,6399530811305,2520420819537,1232340908218,7106410913364,
     2318270911306,1696040905131,6057170916451,5106321019539,1201721106162,4642531012336,4685721017481,1934241105133,9979881010278,
     2643141023655,3571870900000,4120940914393,1976960924683,3494950920567,1737370922625,1886831005132,5963641014394,2004031104104,
     1585861024684,7495590911306,7678940800000,6021240616448,8602340607187,5206850819537,3702010821595,7631970813363,4290870902044,
     4927191020568,9048531008220,3759560921596,5211081019539,4372400902044,1054041000000,3501341022626,3725311015423,9131920909248,
     8315111011307,2815361103075,4107801123656,3713431121598,4410831119540,5354361117482,3869501223657,6889371213367,9715581208222,
     8253141212338,4086471216454]
    (by unfold M; decide +kernel) h2688
  have h2944 := tiles (M:=M) 100000020023719928745654989570 100000020200195961227954989570 miss hs hit
    [2942721303077,4541371214396,8832141201018,2872031224686,7863051009249,8945560908219,3466400911306,2570080900000,4655380921596,
     4862791020568,1412671006161,5780781017481,3340621022626,4946571120569,1628071306164,3297211324687,3034311322629,3676501302048,
     4412311318513,5559551316455,3335341315426,3811521314397,4397611313368,5130201312339,6062611311310,7292871301019,8872751309252,
     1111311408223,5864171317484,8423561307194,5698091315426,1335151406165,5114041313368,1560761302048,1999391405136,4681491317484,
     6315161215425,3687521221599,3223131203076,1495341021597,3938091020568,4138591019539,4372511018510,4469341121598,3992851116453,
     6698491111308,1616811206163,1050111209250,4945571112337,4335481118511,1557701124685,1530221105133,9832801010278,3732351018510,
     3050181103075,6203351014394,1029601006161,5662880909248,2316840900000,4863150919538,6696200911306,2442810920567,3838560916451,
     2493430921596,1868741005132,1529981106162,5010761009249,1847731022626,3396750920567,4018890919538,2279290917480,1300620900000,
     4200560806160,3975600924683,8290420911306,4689161019539,1817831004103,5598351016452,4007171122627,9712881110279,4483231222628,
     1329201307193,4125321322629,7315451301019,1999381404107,3499741021597,3944961020568,4145451019539,4379371018510,4654571017481,
     4981371016452,5373531015423,5849711014394,6435801013365,7168401012336,8100801011307,9312931010278,1092901109249,7432921001016,
     5718471008220,5718441015423,1060741107191,1087911006161,5460070909248,2857750900000,3646100919538,7237110911306,5943300916451,
     4997721019539,1248781106162,4425331012336,4504721017481,1977681105133,9798871010278,2241401004103,3255970918509,7006290914393,
     4313420922625,1131410900000,4122900824682,4077170800000,7544090913364,1552651005132,5637861014394,2040231104104,8618730924684,
     9772250908219,2429110911306]
    (by unfold M; decide +kernel) h2816
  have h3072 := tiles (M:=M) 100000020200195961227954989570 100000165711539542259054989570 miss hs hit
    [3767830921596,4897361020568,9482921008220,5188861019539,1370970907189,3557520900000,4391161022626,3978711015423,5459180918509,
     8827181011307,2844311103075,4035421123656,3720661121598,4418071119540,5361601117482,3145191116453,3537361115424,4013541114395,
     4599621113366,5332231112337,6264631111308,9313071101017,7256591109250,1131511208221,4046011117482,1044371207192,4188761123656,
     1506291206163,3810031120569,3672861102046,1938781205134,2412081111308,7172421006162,4989511009249,1755901022626,3537970920567,
     4121350916451,2388770917480,2017930824682,6291370800000,3488210821595,4022010924683,5629160900000,4990611019539,1923791004103,
     5513581016452,4002931122627,9721361110279,2122431204105,3405231021597,3945361020568,4083451123656,3435751118511,5293811113366,
     1063561208221,7517141112337,3350381116453,3181951203076,2517121114395,9387711110279,1836691101017,6280041013365,1004681107191,
     4489831120569,1285701206163,2965981224686,3071111222628,4044541202047,4117871218512,4240981323658,6709371313368,9625581308223,
     8325141312339,4158461316455,2919321403078,4739381314397,8598141301019,3286021324687,8639511009249,9459520908219,4010230921596,
     4914191020568,4313190922625,6168960900000,1084021006161,4300071123656,1664361406165,3329611424688,3030701422630,3640511402049,
     4441101418514,4251081523660,6689161513370,9615491508225,8333211512341,4166541516457,2916701603080,4761521514399,8571911501021,
     3332411524689,1779021103075,5166841015423,3919301123656,4454351117482,1666621606167,3333231624690,3030291622632,3636501602051,
     4444281618516,5555541616458,3333321615429,3809511614400,4395591613371,5128191612342,6060591611313,7272991601022,8888571609255,
     1111101708226,5881881617487,8403871607197,5713671615429,1333391706168,5127501613371,1539511602051,1999951705139,4704311617487,
     6277121515428,3801201521602]
    (by unfold M; decide +kernel) h2944
  have h3200 := tiles (M:=M) 100000165711539542259054989570 100000200010400507255154989570 miss hs hit
    [2881841503079,7645771101017,3643481224686,2827011223657,2958761222628,3109341221599,3282511220570,3483011219541,3716931218512,
     3992131217483,4318931216454,4711101215425,5187291214396,5773371213367,6505981212338,7438381211309,8650511210280,1026661309251,
     1248891308222,1476321216454,1418721307193,4639771214396,1578571306164,3313061119540,8067121212338,1964611305135,2756131203076,
     7561241101017,9597241210280,7065481124686,9344151010278,4813011119540,1609121205134,9512341201018,1586561304106,5613481217483,
     6050491114395,1075601207192,1219311308222,2820641212338,3680391223657,2056471203076,3913811219541,6214421215425,2987161303077,
     3772181324687,3305861322629,3911911320571,4720011318513,5831111316455,4454731421601,8795791411311,1522041506166,1106951509253,
     5513901412340,5472231418514,2694451424688,1958031403078,7761501101017,3413991224686,2836991223657,2968741222628,3119321221599,
     3292481220570,3492991219541,3726901218512,4662851321600,3670061316455,6375701311310,1584541406165,1069441409252,5138991312339,
     4722261318513,1944491324687,3052271205135,2777401203076,7774201101017,9501431210280,2972101303077,7071471211309,6223071214396,
     1587221306164,6944561209251,1388991212338,3888431202047,2222301204105,2727641222628,5123421219541,5482301216454,4393781322629,
     8939351310281,2083331404107,9916491410282,2008331504108,9991481510283,2000831604109,9998981610284,2000081704110,4704691221599,
     3904661220570,4105171219541,4339091218512,4614301217483,4941101216454,5333261215425,5809461214396,6395541213367,7128151212338,
     8060561211309,9272691210280,1088881309251,7112421201018,5998741208222,5998441215425,1028721307193,1047891206163,6659921109250,
     8589090800000,4718380820566,4665220819537,4872480818508,5121020817479,5421150816450,5786660815421,6236180814392,6795600813363,
     7501550812334,8407280811305]
    (by unfold M; decide +kernel) h3072
  have h3328 := tiles (M:=M) 100000200010400507255154989570 100000200021662336653672169570 miss hs hit
    [9592750810276,1756510824682,9425750809247,8499470801014,4878340808218,3571370815421,1295440907189,4438860819537,5894950813363,
     1092720906160,5555270817479,3439820721594,2553560614390,7142160510273,5686870508215,4715890518505,2160540604099,4505900618506,
     4985280611303,7603470601012,1968830602041,3503800623651,1436710706158,1203280705129,1300430606157,1265750512331,1105360609244,
     5725260517476,3540010520563,7006040511302,2664510518505,5581420515418,1292310516447,4008980521592,6132600501011,4964900618506,
     4953270617477,4050550602041,3301480419533,4253490523650,5374850518505,1066860509243,6789280513360,4632900511302,1058690608215,
     5189090519534,2113820604099,4321570723652,4467210821595,1724010905131,8797950810276,1312240715420,2311710704100,5306360614390,
     6807540601012,7728030608216,3596010724681,2441960804101,3655190713362,6830150814392,2280410904102,2232160820566,4332110823653,
     9633710808218,4468700822624,3970000716449,5341390717478,6502870815421,6996980703072,5191740818508,4869330811305,2993870903073,
     3341200923654,3837960921596,4524690919538,5457560917480,3189180916451,3578670915422,4052200914393,4635610913364,5365550912335,
     6295290911306,9474210901015,7148770909248,1133781008219,3744370917480,1076531007190,3845700915422,1542331006161,3644811023655,
     4960261018510,2827651016452,5842041013365,5641621011307,3836211002045,9868981008220,7295861113366,2242491111308,1468231105133,
     3963771120569,2510161116453,5117471219541,1196801306164,4665031212338,4704281217483,1929741305135,9998271210280,2690801223657,
     1951371118511,5411431114395,2343091124685,3348641120569,1810431122627,1824361205134,5996621214396,2000351304106,1658231224686,
     7026011111308,4001821002045,3779531018510,1141081004103,1586201006161,6291231015423,4720181102046,4992261220570,9005121208222,
     4226211121598,5203761219541]
    (by unfold M; decide +kernel) h3200
  have h3456 := tiles (M:=M) 100000200021662336653672169570 100000201999729081864752169570 miss hs hit
    [3761991102046,3274391115424,4299491222628,3700281215425,8917531109250,8322111211309,2812491303077,4114651323658,3712611321600,
     4410021319542,5353551317484,3141171316455,3533341315426,4009521314397,4595611313368,5328201312339,6260621311310,9274151301019,
     7287491309252,1131111408223,4080451317484,1040531407194,4249571323658,1499811406165,3862771320571,3604941302048,1939901405136,
     2434401311310,6985921206164,5101241209251,2239891222628,5425751116453,2989351118511,4970371102046,6977501111308,4930331219541,
     1365331204105,5960201216454,4025101322629,9676641310281,2120201404107,4027021221599,3908661220570,4094251323658,3417411318513,
     5275481313368,1061731408223,7531441312339,3364711316455,3177261403078,2556021314397,9373421310281,1805021301019,6701721213367,
     9835921207193,4535311320571,1280791406165,2972111424688,3070311422630,4037801402049,4123021418514,5595561416456,3353341415427,
     3829531414398,4415611413369,5148221412340,6080621411311,7474181401020,8727461409253,1113111508224,5700401417485,8605381407195,
     5552291415427,1351531506166,4986281413369,1761511402049,1993891505137,4461981417485,3957611312339,4335531318513,1557771324687,
     1529821305135,9833591210280,3733511218512,3049921303077,6204501214396,1028821206163,5665761109250,6683941001016,2041571019539,
     4623871002045,4070961013365,6806730907190,6794900911306,3998800917480,8193390909248,5188131119540,6689701111308,2449681120569,
     3835631116453,2496771121598,1867421205134,1529981306164,5010841209251,1848121222628,3396221120569,4018551119540,2278731117482,
     1721240900000,8989810810276,7010220801014,9896380710275,3761540823653,6448820800000,2648940817479,4837540814392,1664341106162,
     3981061124685,8287101111308,4689241219541,1817381204105,5598561216454,4007011322629,9712811310281,4483031422630,7700001401020,
     1993871504108,3421321221599]
    (by unfold M; decide +kernel) h3328
  have h3584 := tiles (M:=M) 100000201999729081864752169570 100001660172973592274752169570 miss hs hit
    [3944861220570,4145361219541,4379291218512,4654491217483,4981301216454,5373461215425,5849661214396,6435741213367,7168351212338,
     8100761211309,9312891210280,1092901309251,7434021201018,5717331208222,5717031215425,1060881307193,1088101206163,5453881109250,
     4240481023655,8094851001016,5248171119540,7254821111308,5932111116453,4996861219541,1249061306164,4423841212338,4503271217483,
     1977981305135,9797281210280,2243231204105,3210861118511,7019501114395,4286011122627,1078191105133,3499421014394,4385591016452,
     7659221113366,1555201205134,5634811214396,2040551304106,8541951124686,9834511108221,2417801111308,3728481121598,4897601220570,
     9487561208222,5184141219541,1421521107191,8826871006162,6340301115424,4018061222628,3981711215425,5445651118511,8830111211309,
     2844661303077,4034231323658,3720661321600,4418051319542,5361591317484,3867131423659,6892981413369,9717411408224,8251341412340,
     4084671416456,2943271503079,4535931414398,8838531401020,2860221424688,8633611209251,9458931108221,4014811121598,4913991220570,
     4313311122627,3539901123656,1346471206163,5215591217483,3083521222628,4956671320571,1628781506166,3296091524689,3034311522631,
     3677821502050,4411001518515,4249961623661,6690981613371,9616391608226,8332111612342,4165431616458,2917011703081,4757921614400,
     8576211601022,3324111624690,1762521303077,5168351215425,3919131323658,4454201317484,1666291706168,3332291724691,3030191722633,
     3637671702052,4442851718517,5555351716459,3333221715430,3809391714401,4395461713372,5128031712343,6060411711314,7275371701023,
     8885731709256,1111071808227,5876951717488,8408421707198,5708121715430,1333891806169,5121221713372,1548981702052,1999581805140,
     4689361717488,6300261615429,3726291621603,3104141603080,7555901301019,3639451424688,2826401423659,2958191422630,3108801421601,
     3281991420572,3482531419543]
    (by unfold M; decide +kernel) h3456
  have h3712 := tiles (M:=M) 100001660172973592274752169570 100002003408108221495969169570 miss hs hit
    [3716481418514,4664281521602,3664871516457,6370621511312,1584051606167,1069471609254,5139111512341,4722581518515,1944871524689,
     3022691405137,2774021403078,7741501301019,9514311410282,2971021503079,7078111411311,6224211414398,1586521506166,6945311409253,
     1389881412340,3884351402049,2223001404107,2730881422630,5121791419543,5480931416456,4392361522631,8938951510283,2083351604109,
     9914841610284,2008361704110,9989761710285,2000851804111,4170661421601,3903751420572,4104301419543,4338281418514,4613541417485,
     4940401416456,5332611415427,5808871414398,6395011413369,7127681412340,8060151411311,9272361410282,1088851509253,7123621401020,
     5987391408224,5984421415427,1030121507195,1049721406165,6598811309252,4458211122627,4344391121598,4490941120569,4664861119540,
     4872171118511,5120771117482,5420961116453,5786531115424,6236121114395,6795601113366,7501601112337,8407411111308,9592951110279,
     1725031124685,9457491109250,8514741101017,4191721223657,2181561221599,3942531218512,4017461222628,5756281213367,6066511211309,
     3781891219541,1054271308222,7189441313368,2285011311310,1591381305135,6239321316455,5108921419543,1199641506166,4649721412340,
     4689841417485,1932741505137,9982261410282,2647151423659,2121761318513,5542811314397,2002331324687,3486461320571,1740621322629,
     1879981405136,5966271414398,2003561504108,1581631424688,7532591311310,5085831218512,2206331202047,1159991113366,7699121001016,
     9229631009249,5254321219541,3624661221599,5175221014394,4371150818508,1875470803072,5763670815421,2382990804101,6141650712333,
     1075570706158,9779710607187,7917600505128,6219050716449,5517250918509,5254951119540,7286391213367,4296371302048,4922601420572,
     9051221408224,3690301321600,5210571419543,4461801302048,4541981422630,3730151415427,9174751309252,8312061411311,2815881503079,
     4103001523660,3712471521602]
    (by unfold M; decide +kernel) h3584
  have h3840 := tiles (M:=M) 100002003408108221495969169570 100020091717979204495969169570 miss hs hit
    [4409901519544,5353471517486,3141151516457,3533321515428,4009521514399,4595631513370,5328241512341,6260671511312,9287011501021,
     7274821509254,1131121608225,4063081517486,1042291607196,4214751523660,1503321606167,3827681520573,3649571502050,1939001605138,
     2416591511312,7132261406166,5012021409253,1852021422630,3391371320571,4015081319542,2273161317484,1471301123656,1657231306164,
     4035571324687,8253961311310,4690031419543,1812921404107,5600571416456,4005471522631,9712041510283,2122021604109,3408261421601,
     3943911420572,4081601523660,3435071518515,5293281513370,1063541608225,7513591512341,3346921516457,3182691603080,2502141514399,
     9391481510283,1850511501021,6089281413369,1014141507195,4466971520573,1287981606167,2961041624690,3070321622632,4050841602051,
     4110061618516,4238831723662,6709031713372,9625491708227,8321111712343,4154321716459,2920181803082,4721191714401,8619301701023,
     3241061724691,1758871503079,5183221415427,3917391523660,4452681517486,1662991806169,3322811824692,3029201822634,3649441802053,
     4428471818518,5553591816460,3332171815431,3808221814402,4394101813373,5126491812344,6058601811315,7299161801024,8857301809257,
     1110771908228,5827771817489,8453781807199,5652771815431,1338951906170,5057821813373,1643561802053,1995861905141,4540451817489,
     6530501715430,3756011724691,2738861617487,2730191603080,7415801501021,9642631610284,2960251703081,7144531611313,6235511614400,
     1579561706168,6952611609255,1398811612342,3843591602051,2229991604109,2763181622632,5105531619545,5467211616458,4378211722633,
     8934891710285,2083541804111,9897691810286,2008561904112,4056641621603,3894611620574,4095691619545,4330181618516,4605961617487,
     4933361616458,5326111615429,5802931614400,6389661613371,7122931612342,8056051611313,9268941610284,1088591709255,7235351601022,
     5873841608226,5844141615429]
    (by unfold M; decide +kernel) h3712
  have h3968 := tiles (M:=M) 100020091717979204495969169570 101189262070440844495969169570 miss hs hit
    [1044071707197,1068451606167,5987321509254,5555581318514,4775341402049,2983571416456,4857421420572,4661071419543,3527221413369,
     2344711318513,4336351319542,4074781423659,5572361411311,4908731519544,5978451511312,3201471520573,3515031516457,5023471619545,
     1228051706168,4496241612342,4545431617487,1962771705139,9821601610284,2210381623661,3825061518515,6857231514399,4501641522631,
     8488691408224,4158781423659,4425971416456,7528461513370,1513221605138,5662021614400,2035671704110,8149531524690,1021711608225,
     2385601511312,3441361521602,4883041620574,9513071608226,5110621619545,6064751404108,3151941415427,1204841507195,9234111406166,
     5849141515428,3948391622632,4028991615429,5169091518515,8869651611313,2849851703081,3986021723662,3710851721604,4408571719546,
     5352481717488,3846651823663,6888721813373,9716241808228,8211411812344,4043561816460,2951761903083,4355281814402,9049141801024,
     2414211824692,2032031707198,2270491615429,1598681706168,4366001720575,1653861906170,3228701924693,3019291922635,3766491902054,
     4285411918519,5536051916461,3321781915432,3796451914403,4380711913374,5111061912345,6040691911316,7535851901025,8574421909258,
     1107732008229,5344051917490,8900031907200,5107741915432,1388752006171,4433301913374,2577791902054,1958832005142,3083731917490,
     7985801809257,4930011802053,2299071804111,3077411822634,4947871819547,5333251816460,4238571922635,8888331910287,2084432004113,
     3651571821605,3804141820576,3901301923664,3364031918519,5236541913374,1059762008229,7143641912345,4301521920577,3126572003084,
     2879901921606,7694811910287,3466681901025,7302581913374,3388312024694,2924982022636,4876772002055,5453512017491,6065382015433,
     3684332014404,4252842013375,4963922012346,5869602011317,9790102001026,5878932009259,1078652108230,1171512017491,1271402107201,
     2290092022636,6085182014404]
    (by unfold M; decide +kernel) h3840
  have h4096 := tiles (M:=M) 101189262070440844495969169570 145604172503440844495969169570 miss hs hit
    [1016832106172,1679562019549,1670822005142,6439412012346,1622842105143,2393452003084,4938521901025,2058811904112,5122701912345,
     8173622010288,3931481918519,3677672019549,2330282104114,7020901811315,3972821917490,3221992020578,1175112007200,9918142008230,
     1048862022636,2354851924693,5170681911316,2241992004113,3952682015433,3146132018520,6765042011317,2097942124695,2284212122637,
     2747772120579,1594172119550,1774202118521,1986542117492,4050112102056,3648102114405,3373532113376,3949572112347,4686902111318,
     5651902110289,1897072117492,5051952109260,5105022001026,1028242120579,7211592108231,3760172101027,7595742107202,2911992124696,
     4115802123667,8300032106173,6645912120580,6088442119551,9088202105144,5369672117493,8672852116464,9909722115435,9593832104115,
     1837202114406,2205622016463,1992792021608,1497422023666,3350592002055,3271542119551,9154892113377,6539542101027,9207122112348,
     1194402109260,1781142110289,9006912023667,1190882011317,1452342004113,1185552019550,4720801924695,2292692203086,1470402210290,
     8914872021610,2165342103085,6808042020580,7197422005143,1772312109260,7583412120581,1496362209261,4123172005143,4935212011318,
     1126932004113,3991281913375,2246022023667,1519212007201,3070181906171,1062601916462,2013942003084,1389611914404,6665821919550,
     7764701905142,2398972015434,2678482022638,6354131924696,7856361910288,6993351919550,6832271905142,4146672013376,3269692122639,
     9407962118523,2120222208232,3676412111319,5524782105144,3560002202057,4259462107203,9715822013377,8188572122640,1246372214407,
     7285002121611,5190962101027,3421532116465,3079202206174,7441452119553,1102342103085,1287892118523,2306112020581,1507441916463,
     1213311924696,7723931813375,1635532012347,1883222016464,9900741908230,4372262005143,1555842212349,8958222118524,4499952124699,
     1725882115436,1004192012347]
    (by unfold M; decide +kernel) h3968
  have h4224 := tiles (M:=M) 145604172503440844495969169570 158492709387920844495969169570 miss hs hit
    [2370302021610,3470251904113,1565611815433,1186141807199,3722721617490,3399481702052,1112171923667,1391751903083,3505641819550,
     1026211807199,5438151909259,1648621916463,1569171815433,2257791806170,5447831709257,1413341817491,2051801702052,1723541711315,
     5671921616461,2605461605139,1951821602051,7460431604110,4392861705140,3331141802053,6028981824696,7271571813375,1429892017493,
     9794702023669,1756592121611,6824952024698,9135591821609,6996161813375,3175401920580,8016772013377,2013782106173,1766782019552,
     4200102105144,7578992001026,7342042013377,1305772122640,9960022101027,3571652205145,2882552116466,1369022005143,2066972014406,
     2676782002055,3024791908230,5074251904113,1030881924697,8518821702053,1247721815433,4233461704111,1327301703081,1209451711315,
     4607331713374,2473101702052,9433481716462,1443532003084,9335431916464,1082722107202,1776742019552,1639572006172,4436761911318,
     3589661909259,4898081813375,1553331915434,1810081824696,9388371801024,6408681922639,8861631816463,6272851808229,4028481818521,
     1445821810287,1205591820579,7759481707199,2029851806170,7068401712345,1109931907200,5828541908230,1061822121611,6841812004114,
     1948652110290,9193952121612,1579152210291,1157152215437,5818132120583,2824472109261,9867002101027,1688752123670,1071272115436,
     1316582106173,6743622003085,1236782023669,5360491801024,5401691807200,3352911821609,2408861802053,8296911711316,6196031707199,
     3410091717491,5425201622637,1285141803082,3337711612344,1338481710286,7822421611315,1024991824696,1693671814404,2258221809258,
     3683071704111,1269981718520,3657411717491,7073371711316,5610511715433,5774381804112,1879511818521,8752551711316,4654671707199,
     4768901716462,1343721714403,9587981715433,2333251704111,3050691813375,3056341805141,8390111722638,2635021707199,3058601802053,
     1614471806170,2768361817492]
    (by unfold M; decide +kernel) h4096
  have h4352 := tiles (M:=M) 158492709387920844495969169570 158504099775312390056969169570 miss hs hit
    [2338081808229,1977461818521,1725451814404,3227141821609,4857671812346,1166301623665,4210771608227,1661841606168,9863211624695,
     1561631623665,2649351517489,5603571424693,6048171404108,4626651508226,9014241415430,8511761511314,2551321509255,2611861505138,
     2816371613373,4640351621607,2462761722637,6083151716462,7860001613374,2291041604110,1579401513372,3562611403079,1820341418517,
     8712951407196,4517421416459,1008851408225,4381241320575,8119241311312,4332871307195,8720301301019,4624231421605,8841681319546,
     2941481320575,1547571305136,1699081423663,4605631404108,5913881516460,1720961512343,9338951501021,2775461517489,2260201509255,
     2603911522635,4128311521606,3084921602051,2807701622636,7963831615432,8234971611315,8731791601022,5625871616461,1041421815433,
     5955051816463,6711381820580,1132541823667,6333471724696,8836771509256,1496951623665,5388961503080,1962081509255,3923031404108,
     2703011522635,5249281520577,1017381715432,8764421501021,1188231603080,2441341305136,5815681215428,2354211121602,4125401001016,
     8066240911308,1602641006162,2252501013367,3813070912337,1309921003074,5816521004104,2906940915425,1437990900000,2357250922629,
     2842750900000,8076370924688,1259571023659,3093351005133,3704161217486,1114281209252,8041771207194,3535271317487,8838151407196,
     5580281404108,1516861405137,6467041314400,3666741320575,1444451323662,9492941201018,2455121208223,2731151121602,1613571223661,
     3087211302048,8478601301019,2937721402049,1109071519547,8518221411313,5063261512343,5841331511314,3075641505138,1670041623665,
     2501601617490,1395641614402,1268021506167,3037631613373,3510761621607,1391361514401,2954451505138,4946541608227,2568081722637,
     2603351721608,1505081623665,2391351602051,1141551719549,1284941803082,3547891817492,6021661804112,9788971801024,9832991803083,
     3939371812346,4722541921610]
    (by unfold M; decide +kernel) h4224
  have h4480 := tiles (M:=M) 158504099775312390056969169570 200013508633191935756969169570 miss hs hit
    [4619191916464,8818851911318,3890631912347,2342121908230,8007881807200,1648572006172,3310521907201,1966791905142,6140951920581,
     1016232024698,1205921922639,9689391915435,8404691919552,3887321808229,3442771917493,1419681923668,8112041801024,4248131812346,
     2843221817492,9086561701023,1426861806170,2241781813375,3434801720579,1018751824696,2983831602051,6174781616461,1458951710286,
     5970401716462,2801871922639,1512001914405,2577581909259,2316931921610,1643382014406,6278321810289,5273121804112,2385171821609,
     6997151713375,6957701720579,4295031808229,1319591903083,4617671908230,3045191912347,8190121907201,2018481918522,1237141906171,
     8145941823668,2943481905142,4245821921610,1312812023669,2635872009260,2068232018523,9440732001026,4308342012348,2778141903084,
     1158591910288,9799541801024,3798971808229,7064061724696,1562531814404,1155481806170,6231851904113,6328241920581,1083142006172,
     5762492004114,5467072024699,1244582002055,1180972119553,3378012121612,1029042219554,2243262209262,5454222204116,5072592103086,
     9789622117496,1892092116466,8140422012349,3661652014407,6296732022641,9964302201028,1157942219555,8984892115438,1562432211321,
     3393372207204,9877792101027,1260572121613,1059542118525,1784852214409,1012232221614,3564232108233,8614482203087,1302162015437,
     8291461717493,1795401810288,2424991718522,7954631720581,1170981805141,1662671619550,8765131508227,4035441618521,1051671621609,
     1809541610286,7825151517491,3834951421607,8408981420578,3440591406167,1671201404108,2077761303078,1812821416460,1270911407196,
     7461701313372,1359391419548,6144241314401,2525601224693,9039871220576,2341481208224,8523501119546,2716781204106,1021371202047,
     8665951123663,2006861117487,4013851212341,8206221223664,1397011221605,1630441219546,1101181207194,3357081124692,1673581119545,
     4171331218517,1906631215429]
    (by unfold M; decide +kernel) h4352
  have h4608 := tiles (M:=M) 200013508633191935756969169570 215299744105520939456969169570 miss hs hit
    [1001301202047,1529701222634,9990261105135,2695261204106,1230061305136,3037171318518,1195871405137,4187031303078,2082481304107,
     2086051315430,4976691219547,1144151305136,1708111313371,2044121302048,3661151309254,2410511324694,4983711120575,8469381214400,
     9241561301019,4937371424695,7062631401020,2437641502050,3875941521608,3880301420578,2357291402049,1240371404108,9709781508227,
     3351821524696,1625671616462,2064861522637,5452711417490,1839451406167,8262481401020,1238851505138,1543001510285,8776841303079,
     6104331308225,8335981414402,8449721423666,8259031503080,5222671511315,1997291522637,3675301415431,1845481510285,4131781509256,
     5208531514403,2899281310284,9465511201018,2391041203077,1559161213370,2489971402049,5196031317489,3792131212341,3984951215429,
     6256021208224,3855081312342,1640961416460,2889001305137,1934331419548,9610931408226,6752561411314,3998551518520,1002301623667,
     1971251607198,8541161617492,3520921624697,8738011623668,1854631816464,1893661910289,3542301811318,1878621907201,2146641902054,
     3315861815435,8577991820582,1568321816464,1149721905142,2500381904113,2776791918524,1867011922641,7777721823670,4281251909260,
     1556102016466,9625871822641,2035931811318,9072121708229,7772081717493,1854661816464,2296631812347,2633381818523,2071201804112,
     3201101815435,1820871910289,1965802019554,5721671901025,8581981911319,1131812005143,9474802008232,3924612124702,7612222114409,
     1160102216468,2820452109262,6568412010291,1122942122643,2611602004114,4649601914407,8919901905143,4731681808230,2194371818523,
     1497481913377,4567832206175,2589332209263,1306762212351,1314882218527,6605052124703,5478612103086,5125962013379,8722742021614,
     8453351910290,2450122009261,3004942014408,9999692024702,6504232007203,3552392106174,2411302109262,1206672112350,1207342118526,
     6039352024702,3755472003085]
    (by unfold M; decide +kernel) h4480
  have h4736 := tiles (M:=M) 215299744105520939456969169570 215443469003197534957989169570 miss hs hit
    [1863792023672,4219981922642,1325231917495,1312931915436,3172161906172,6710661924701,5260111916466,3121152006173,2395542009261,
     1197882012349,1197942018525,5989971924701,3607001903084,2461091914407,2100441917495,2620281906172,2393981909260,1197011912348,
     1197011918524,5985131824700,3592351803083,6903581704112,2671491719552,3734711711317,7202591721611,4121321713376,3221541722640,
     8046801724699,6694811705141,2921801806171,2393831809259,1196921812347,1540661802053,6138111703082,6162511705141,3075151708229,
     2713371717493,6291891623669,3464071603081,6624331605140,2901961608228,2560561617492,1495971602051,4680541505139,2202581517491,
     3897601419549,1689211412343,7181531315431,8406961310284,5955941303078,3668771319548,3512681306166,1384351304107,1009471309254,
     1196901312342,7181531215430,8207371221606,6155521203077,3822731222635,3358721206165,2776511122634,2116171209253,1196911212341,
     7181461115429,8207371121605,6155531103076,6433931005134,2851921114399,1917811117487,1768321106164,5664091023663,1827411109252,
     1196911112340,7181501015428,8207371021604,6155531003075,5990721001016,1190721006163,7732830900000,1620541009251,1196911012339,
     1497681004104,8970200907192,1685881002045,5597000800000,5591490816455,8684220724689,1414000900000,6891380821602,1310870900000,
     1095840810279,1290410900000,5720840815426,1187920900000,1684660912338,7354280813367,4952660819543,5646680824690,2540590817484,
     9059220800000,1832280909250,2567720900000,2351310904103,1008690900000,7749750815426,2872580906162,9020280810279,3050410900000,
     1175770914397,2064230900000,2762310822631,5837760800000,4891490816455,4381620922632,1439680909250,5136480919544,1019050921602,
     1025920912338,4121110811308,6769340903074,1792920908221,1723920923661,6298100800000,3034800906162,7181440924691,2255070904103,
     8004150921603,9554120910280]
    (by unfold M; decide +kernel) h4608
  have h4864 := tiles (M:=M) 215443469003197534957989169570 215465734913540696177989169570 miss hs hit
    [1373841023662,1580491020574,2138321017486,3054731014398,1840361009251,2880601011310,1666681002045,4103461022633,4389671019545,
     6035801016457,9360500910280,2396111017486,6909571005134,1995911014398,6987211003075,3711201010281,3470251006163,7181451024692,
     1441321022633,1411961107193,8377251018516,4974081016457,2044441102046,1448651123663,2034871120575,5576261024692,2195431117487,
     1942901223664,4121761211312,2962511208224,6517521205136,1770471209253,5389320900000,8291280921603,1025921012339,3416041011310,
     7869091021604,1025921112340,3250721111311,3930731103076,1051411207194,2229071302048,4666111201018,1980011211312,6646181120576,
     6690681203077,2267121217488,2310361204106,2603971206165,7181451224694,1672321323665,1328061320577,1796801317489,2566851314401,
     3966951311313,6904781204107,8441351121605,1025921212341,9144501205136,5150231308225,3271201306166,8617471205136,5086451208224,
     2623221219547,4056581222635,1552351312342,8410831305137,2361341309254,1114221304107,5597821316460,4500541522638,2249341604110,
     8247611601022,4048491622639,5641991616463,4773991613375,7638381610287,1418551707199,2072801502050,5690771608228,4268371603081,
     3048101622639,2224941704111,2344051605140,1065911718522,6631851613375,1251861715434,9538251507198,5111871519550,9287701518521,
     1859001419549,8348471405138,2003361623668,3669001611316,6195111603081,1436241712346,2058161616463,2668001522638,1777361520579,
     8250891415432,2877031506168,4978431513374,4408671622639,1341211604110,8832171624698,4437111722640,3251881719552,1876701823670,
     2739491814406,5250691808230,7351001805142,3227461816465,5268511813377,2090821902054,3176581807201,5266711803083,5191251608229,
     4538811822641,2587421806171,7158781824700,1953471904113,4394821818524,1973921820582,7302721813377,9867171815436,1443691923671,
     3263441922642,6072751916466]
    (by unfold M; decide +kernel) h4736
  have h4992 := tiles (M:=M) 215465734913540696177989169570 223985914989161096177989169570 miss hs hit
    [5138621913378,9126461901025,1492131920583,1287372007202,8586321905143,1772852023672,3834122022643,4334832016467,2668192117497,
     4799412108233,5452242105145,2194662202057,2482532014408,1295791920583,3827062019555,9237861912349,2140812004114,9100541909261,
     7134791821612,1420371808230,4901171724699,1041771615433,7102701505139,1704701511315,1718291509256,5507241513374,2330931519550,
     1138191522638,6495101521609,4952981518521,6012271613375,2209811621610,6844781603081,4569481618522,2462991523668,8555051405138,
     6489041503080,2861461606169,3038221619551,2621551616463,7265041507198,1846621617492,5595141505139,2146911504109,1202031623668,
     5110161418520,6319221401020,6906951503080,8174991605140,1634921720581,1206511707199,2486131706170,3564871602052,2968391722640,
     2246081704111,2847221622639,1502151617492,9997751501021,9302351523668,2577371714405,1786921717493,2553991719552,4153501713376,
     1135731716464,2070531709258,3155071711317,5370531721611,4729501816465,2825431822641,1212891820582,7256141921613,1877191913378,
     2306421822641,1310221708229,2261291802053,5477551703082,1182191709258,3175141706170,1744691711317,2009121809259,1063301820582,
     1354951817494,3229401724699,5041271603081,5918781713376,9113221723670,1076271706170,4489841708229,7119901701023,1603631705141,
     1120831709258,2825321719552,2546271617493,3052911722640,2631821716464,7905691610287,4906501624698,2965351501021,3888401516462,
     1576601504109,6933271410285,5596981415432,4845961413373,3002311522638,6221981510286,1601921620580,1179101612345,6619201603081,
     7181031618522,7925861710288,1887571814406,8380751810289,9476851801024,1828621909260,4915081805142,3498731803083,9999451601022,
     9198971615434,4544071716464,2718041822641,1396761811318,5946951713376,1122042015437,6086462113380,7725342123674,7846092120586,
     1065972217498,1531732214410]
    (by unfold M; decide +kernel) h4864
  have h5120 := tiles (M:=M) 223985914989161096177989169570 251197999999195496177989169570 miss hs hit
    [2387982211322,1309922116468,9513591917496,1403701906172,2861921816465,4817341815436,1598462109262,5267192007203,7090982001026,
     3814302208234,2307282119557,3611922023673,2017522008232,8857841924702,4894461920584,2094221913378,1233511914407,2544621821612,
     3800131703082,5926241707200,1688791824700,4913311710288,5300501815436,1366892009261,1360021921613,5471791812348,1290232014408,
     6967852005144,7987782009262,2545131920584,1627251902054,1381652019555,5049551915437,2187862021614,4246462015438,2231921906172,
     1084621902054,4500581810289,1801671904113,9888911922643,1704872006173,1489152016467,5265412010291,2048012116468,1686662104115,
     1572562124703,2139822118527,1823422216469,1089672224704,5282122205146,1602232218528,2544552122645,1487662115439,8279162009262,
     1739852102056,3158492210293,1833952215440,9221102120587,1943952102056,3355312012350,4149902007203,1533402003085,1802321910290,
     8815771818525,1919361915437,1634311906172,3666771912349,3998051921614,9965392001026,1408452106174,1162082115439,8796601911320,
     1426322006173,3519812112351,4607002109263,4620342114410,2191562119557,3558862103086,1617022108233,8016472004115,1408882024703,
     1377381906172,7974031801024,2315651821613,1502271808230,1541671806171,4872361711318,1889511802053,2636641701023,2541551512345,
     7917131511316,1334391604110,4343321614405,5365811515434,6834331623670,9581631613376,2042501710288,1230781507198,5168791423668,
     3104951419550,5282491703082,1559811822642,1205771817495,2210591812348,5368571807201,5116791715436,1618711719553,4205751721612,
     1615831806171,1602661808230,1947931824701,9492741710289,1115731802053,2973211819554,4129161716465,6549141718524,1984501902054,
     5957791809260,6034371816466,5381261823672,1153611815436,7784531704112,5349771807201,1951621824701,8119481818525,3215461811319,
     6773521713377,9853181801024]
    (by unfold M; decide +kernel) h4992
  have h5248 := tiles (M:=M) 251197999999195496177989169570 304683066391595496177989169570 miss hs hit
    [6868811820584,1443551904113,6268281809260,1277621915437,4747501821613,1372321922643,6149671923673,5941561918526,1051232013379,
     2335001905143,4531631823672,4485421807201,2013201917496,1840452008232,3487361816466,2098101819554,1466601915437,1661961906172,
     1244931917496,9647941715436,6330231709259,6246511718524,5078091716465,3026181812348,2330931810289,1933151824701,6967631809260,
     2438151924702,2512481821613,1072201913378,4608671921614,8172131808231,7529031720583,8263801818525,3064191803083,8336931801024,
     8440201815437,1625271906172,9530711901025,1043272006173,7425651904114,1755312022644,3725652003085,3652831902055,3125301921614,
     5529281811319,8382821820584,2357561924702,1470201908231,2420922010291,3222632012350,2457642024703,1081062006173,1198382013379,
     4040632021615,5944611911320,4795851907202,6030191708230,2487781703082,9671111701023,1224301920584,1009551908231,2252301816466,
     2722091814407,1956491810289,8665861717495,1475811802053,3768861805142,1510251922643,1086522020585,5155982007203,4216032014409,
     1408872008232,7987861915438,1675172022644,1084541924702,1072981902054,9580601901025,1949552024703,8199331913379,9230512001026,
     2590512023674,4874642009262,8612021910291,1614992122645,5376762123675,1331122222646,2293342212352,3645742207205,2221502203087,
     1953432214411,1406502221617,1740862302058,1658362213382,1386342124706,7680251922645,3525252021616,3344492003085,2752382105145,
     7731602012351,2344972015439,3460552003085,6078052006174,2432122115440,1637602002055,3081381908232,6680411810290,2249111915438,
     1841641917497,6672161912350,9452751924704,9017121901025,1057641923674,1010851924703,7119771822644,2317651917497,1911621903084,
     8518061916468,4055152003085,3415492121617,1293642102056,2532982215441,2428332106175,1943712113381,2459742119558,6351612024705,
     9783082204117,5613322206176]
    (by unfold M; decide +kernel) h5120
  have h5376 := tiles (M:=M) 304683066391595496177989169570 322370978596365496177989169570 miss hs hit
    [2846052208235,2872632212353,1929982218530,9694912124707,3718292115441,5361152119559,4254662104116,5301532106175,2654102108234,
     2656352112352,1772142118529,8864452024706,3893411917498,1920101910291,6982251904114,1477102016469,3915221919557,7636752004115,
     5273542006174,2637102008233,2637322012351,1758332018528,8792141924705,3849161919557,6715871904114,5270771906173,2635411908232,
     2635441912350,1756981918527,8784911824704,3607481821615,6935851804113,5270491806172,2635251808231,2635261812349,7610341801024,
     1899851710289,5748321622643,3615121623672,6585911615436,1567421702052,3162181708230,2843401703082,1109261716466,1317421724702,
     2399871603081,5030831706171,2331331723673,4237611721614,5129741719555,3058291710289,6324831704112,4980161715437,2925161708230,
     7571091713378,1957481705141,7190681601022,7277371611318,1240771722643,9586701618525,8709341711319,1237031824703,9582391722644,
     1150331802053,1404951818526,1756761816467,1011091719555,2157581814408,3245131711319,4314631823674,4780791819556,3234071817497,
     4096481815438,5356951813379,7304961811320,1055161909261,5210181804113,1137101907202,1279091802053,4211131819556,3589971705142,
     1587911716466,4203661721614,1106421712348,8665851711319,1325811822644,9622301718526,5220821817497,1493191905143,1048701922645,
     1154051902054,1400401918527,1756211916468,1604901903084,6530881814409,4654061819556,2545261912350,3784111923675,5233561919557,
     3540401917498,4321562023676,8385542011322,1929512105145,2359902103086,4092272004115,5007052017499,2533412008233,2259002012351,
     4293822015440,3761681906173,9969722101027,1570482010292,2848141813379,2463952112352,3711042019558,1978912023676,9686402024706,
     3475472123677,2425752121618,2938902119559,3634152117500,4609202115441,6037442113382,7176152001026,7533612111323,4692352009263,
     4511512015440,7255792104116]
    (by unfold M; decide +kernel) h5248
  have h5504 := tiles (M:=M) 322370978596365496177989169570 382414810349487396177989169570 miss hs hit
    [3779752109264,8949442008234,7064832011322,3412602119559,7435622003086,7434402124707,7223302122648,8689222120589,8017201918528,
     6522102011322,9919352118530,1338012205146,1187312223678,1267832221619,1541272219560,1913862217501,2440062215442,3217762213383,
     7303752114412,3707152211324,7836552107205,1701002118530,2580232120589,8850572012352,3200222006174,8707491917499,1842732022647,
     5152892209265,2961622120590,1151602008233,4029621811321,3759371719556,1421301706171,1785931603081,6219311517495,1125931515435,
     1099991624702,2407661611318,9220721510288,1112711724703,3783251604111,2099451720585,1197901824704,1561941813379,8502381722645,
     3146191712349,8157671610289,2396251703082,1418821702052,2573711718526,1916401711319,2176041820586,1601351922646,4673341824705,
     4611261804113,5709761814409,1719811920587,1664371811320,9242901617496,1350011702052,2957081611318,4370711614407,6029481501021,
     1505811608229,1237511710289,1870611713378,4680981809261,1087301902054,5239211805143,1717661913380,1436941906173,1228791915439,
     3390101807202,2544331903084,2808151918528,3066332006174,3107172009263,4042032004115,3032422106175,1046521910291,1628151913380,
     6385241812350,3650081814409,1222331915439,7622301805143,3746381923676,8220111822646,9897711802054,3734971812350,2396631806172,
     2875981818527,1190291910291,3877661916469,3479711712349,1800241620584,1020071622643,1768541508228,3315061416464,1731751406168,
     2601051503080,2044441520583,7382981407198,3821271523672,1130401522642,1519531715437,1085491824704,1169271813379,5155191721615,
     1270001905143,6542391907203,4472441912351,2699192003085,4563112014411,9684532010293,2520082118530,8896772002056,2942272007204,
     1462792115441,3000192123678,4498582107205,2175842218531,6110412207206,2360042203087,3441012214413,1954322221620,1572162211324,
     9608392201028,2414822217502]
    (by unfold M; decide +kernel) h5376
  have h5632 := tiles (M:=M) 382414810349487396177989169570 398225088696314396177989169570 miss hs hit
    [1221022209265,2290212222650,3396002210295,2906622215443,1461442220591,1340372206176,5062142113383,8893292111324,1066122202057,
     5078662101027,8930742006175,1275972021619,1759891907203,1393421912351,9723161814410,4076981824706,3159481804113,1415731809261,
     9427051801024,2701251813380,6872341808232,7293341702053,2634201815439,1178881803083,3186731608230,2343521607200,8698621501021,
     1451281523673,3503141521614,2601531615437,4932791624704,1606571706171,3741931710290,2650481715438,1323461720586,6903861708231,
     4074441713379,1808641718527,1637781709260,5876981716468,7772881701023,1306311817498,2004751903084,3599571721616,1591621704112,
     2053041707201,4770431713379,6574891719557,7429841609260,7850771611319,2316851715438,1489031806172,3137531709261,2663311707201,
     4362871724705,3718101721616,3467391618527,3904531604111,4548311616467,3712551624704,5662331505140,1722271709260,4663391621615,
     1897881720586,3629381713379,4385931705142,6177901824706,5884081811321,9854511714409,8576361706172,8146411819558,1842271818528,
     4247871821617,5807001719557,1725071709260,1519571720586,1523351806172,7932601703083,1404951809261,1582771823676,4125861619556,
     3731251624704,1072871702052,1135701822646,6916001808232,1229401902054,1234931906173,1257891917499,1360761820587,3475121807202,
     4520411805143,1754441909262,3608481614408,1440461706171,6167331601022,3243251718527,1016991702052,1205381615437,6165781616467,
     1198371717497,2475651723675,2720041721616,1643041710290,5704491716468,1691771812350,5803521816469,1930301912351,2247791915440,
     1877301923677,3595191802054,8290401819558,1114902022648,1042392017500,1911132012352,7854931901025,2968941904114,3559302007204,
     3996541906174,1168101917499,2384801816469,4430701721616,1365011706171,9409401602052,3465301704112,4796341813380,5176941824706,
     2069001716468,3601361621615]
    (by unfold M; decide +kernel) h5504
  have h5760 := tiles (M:=M) 398225088696314396177989169570 399041499829278646282989169570 miss hs hit
    [1356021603081,1840161620585,3579961513377,2328571521614,1674601609259,1996251414406,2090101301019,1132521306167,1011751317493,
     9514841103077,4243181124699,2760821104106,1544291206166,1341561215433,7649061102047,1928751320582,6878471107196,1192801217492,
     8655121001017,6697971008224,2581831123669,8944311211315,1957311312345,1281381303078,6100461209256,7979491222641,2998191318523,
     2081711403079,2193701423672,7596461408228,2725241823676,3629031804113,1380501820587,1459011812350,6708501719557,7811291711320,
     3195001708231,5412911724705,1286911817498,7616291808232,1634011909262,1834131912351,4385881921618,6186531919559,3677451913381,
     7461541908233,1349652020589,1850692003085,1502902023678,1935852015441,3404042018530,1807291907203,1183321917499,8874071802054,
     6690171708231,1854281705142,9041141701023,1167801806172,3304111614408,1826851515436,1989021612348,6338121511318,3985991407199,
     1649801506169,1364341415435,1718181310286,3756691213374,4597621108225,2528801124699,3161971107195,4371061121610,1268701120580,
     1339261012342,5595700916460,2931441018520,1612161106165,2549611118521,1557151115432,1685221012342,3925420900000,3379270907193,
     7930300922638,5016830908223,2699791123669,4060421014402,3513530908223,1946001003075,7476901008224,2312171018520,1682191109254,
     3369281218522,1114801322641,4174861224700,4377271221611,8764211211315,1551151203077,4611521321612,1097201514406,5945741516466,
     3480371604111,4927611619556,2292221613378,1562911618526,1553681620585,6845251505140,3195081607200,3727541610289,1440361606170,
     1303061617496,2070401703082,1572411707201,2989011704112,9856911801024,1117782022648,1131502012352,1166842102056,5405372024708,
     2460742007204,1181102012352,8052182019560,7394272005145,5788662001026,6871952014412,1103502017500,4444752013382,7231602011323,
     3609702021619,8884831920589]
    (by unfold M; decide +kernel) h5632
  have h5888 := tiles (M:=M) 399041499829278646282989169570 464158883361280499999989169570 miss hs hit
    [8871341906174,4773101919559,1079872122649,2418072123679,1011952222650,2975052218532,6704732208236,1463042221621,4022272111324,
     2711382124709,1865382303088,1562222214414,1140572202057,1424492119561,6788772001026,1263942116472,1682572103086,7323372010294,
     6547812015442,1029372206176,2620412217503,9330452206177,5578552209266,2815322212355,2832822218533,1423012224711,1180332203087,
     3676011916471,7012201801024,1078491923678,4057541817500,5454571806173,9436201802054,5990921723677,2813601908233,1014002002055,
     6616212016472,2118402121621,7525362023680,5694202010294,2189792124710,1221052107205,7833652106176,5194992109265,2599692112354,
     2601142118532,1301122124710,8091002003086,3205162005145,1083302021620,1295062014412,5928511906174,1445762024709,2982821919560,
     7559292006175,5161052009264,2580742012353,2580892018531,1290492024709,7771111903085,3594801905144,4912841916471,6965091906174,
     5157701909263,2578871912352,2578881918530,1289451924708,7739481803084,1110181807202,1275991703082,2497711804113,3643181805143,
     4354581722647,7657911806173,6638481801024,2644771815440,1768241821618,2212201804113,9464651707202,5824361713380,2779811722647,
     1931251704112,8931641607201,8547481601022,2668861503081,2254071604111,5817631513378,1057741522645,5881651423674,1660991412347,
     2264031408228,1603961424703,7736011303079,9056121320584,6415851306168,3097531205137,4847561309257,2578661312346,1547201315435,
     1768221321613,1326171303078,9223201223672,6248831206167,1499451208226,3657871209256,2578661212345,1547201215434,1768221221612,
     1326171203077,5729461113374,4727721116463,5014851106166,6930731010284,4464251109255,2578661112344,1547191115433,1768231121611,
     1326171103076,1758831008224,4033031019551,3429821022640,6250281006165,6453311002046,2829871015432,8299541001016,1040070900000,
     2607550915431,1352450900000]
    (by unfold M; decide +kernel) h5760
  have h6016 := tiles (M:=M) 464158883361280499999989169570 464159112520760415575939169570 miss hs hit
    [2664930819549,1475450903074,3094390912342,9716830820579,4319840800000,1435320824697,8256460900000,7374540805134,2892630812341,
     1241070907193,3398610922639,7336110800000,5496990802044,4650300900000,1804280924698,1547190915431,6188790906164,1931370916461,
     1088370900000,3135410823668,1206460900000,3196240912342,1123760900000,1454900918520,6344240913372,7282030923669,9188300800000,
     8816850714400,3118310800000,1092760917490,1336721000000,4766530919550,9747190917491,7654430903075,3886720905134,1334191014402,
     1371531024699,4286040919550,1781671021610,2677480923669,3277770922639,2351521018521,3103021022640,3747211019551,5152411016462,
     7530441013373,1096201009254,9282670920580,1134661003075,8889581010284,5080761023670,8593781020581,1162681117492,2598681019551,
     1401121114403,7988471001016,1768121111314,1073571104106,2215011019551,6504991006165,2546631108225,1210841121611,2652411015432,
     7363070910283,5163171019551,2091851118522,1115161107195,3010701115433,1599101105136,4200811122641,4824481119552,6506291007195,
     9040881123671,4002941222642,5891581213375,1234421307197,2005941304108,5026461202048,2132911222642,1734471215434,6188781206167,
     5333261201018,4729171223672,2251041216464,8541501220583,1247841221612,7334041213375,9589641301019,4368521319554,4329501316465,
     6327721313376,1064061324702,9060301310287,2543671318524,1200251308227,6557331202048,2069541218523,1419571407198,2721941322643,
     9241741323673,8104621302049,3091111320584,2384661404109,1074911620586,1066131702052,5316791503081,1427961607200,1666421624705,
     1406101519556,2069671621616,3467951522645,5108901516467,2089361618527,1110301611319,9265221623676,1094281717498,8988871614409,
     1389171711320,2431061708231,7499951601022,4236811619557,4174651705142,1209701724706,8611081514408,2124161721617,5467651616468,
     2400261718528,2286751704112]
    (by unfold M; decide +kernel) h5888
  have h6144 := tiles (M:=M) 464159112520760415575939169570 501882060838086766575939169570 miss hs hit
    [1839091715439,1313481711320,9587011702053,6786371723677,6366291720588,8613221717499,3856121822648,6644961813381,1392281907203,
     2262461904114,1875261911322,2682901908233,2112491822648,4166191608231,3018621616468,3772411505140,4327101406169,2832301422644,
     1437631503080,4014431522645,1041851412347,4355981419555,1009521517496,1814561518526,2708511422644,1383631507199,9132681308228,
     2303751310287,3684801319554,2564771418525,3748551419555,2539941508229,2415941515437,9572971510289,2222231523675,1329031303078,
     2627241201018,3663871222642,4120391305138,1038501402049,4131691405139,1057421602051,3212981505140,3126391516467,3637501519556,
     1107721617497,7074211613379,1092961607200,1979151621616,1906291608230,1067421820588,3886841805143,2593791812351,8765531701023,
     1460601903084,8739401901025,9902861810292,2638971915441,8624341923679,1177832017501,9675261914412,1495302011323,2616912008234,
     1867791918530,4586491916471,5479621807203,2295221904114,2921641912352,9516421801024,1462602003085,2978032005145,8460142023680,
     8407302017502,4983582119562,7397402110295,2350282204117,7557142009265,4522711913382,2681082015442,4319821918531,5393051923679,
     3608941804114,2496041703083,1037901724706,7286671601022,5852911606171,1052811707201,8872021621617,5359851610290,2736301815440,
     4305311819559,7852261801024,2041451808232,4492102019561,2134962118532,1486542016472,3192052012353,4760492006175,3424432122651,
     5948912123681,8031612120592,9718492201028,4008602213385,6118822210296,1276592223682,2969242109265,3004842117503,1055512122651,
     1954762012353,3861592024710,8798382018532,9443792207207,1307772113384,4797442006175,4345351901025,1929541913382,1281471819559,
     1892431605141,7716261402050,3447091417496,3495231314406,1314461320584,3168381424704,7756731401020,6130691518527,3482911521616,
     7529681407199,1430001324703]
    (by unfold M; decide +kernel) h6016
  have h6272 := tiles (M:=M) 501882060838086766575939169570 626775397307673716575939169570 miss hs hit
    [2239551317495,1627461512348,1824101604111,5783371618528,1365411716469,2739341709261,1252281720588,4779771614409,1015451715439,
     8848871501021,4047131422645,1163241423674,1509661508229,6008471411318,1669351623676,1775021620587,2878501713380,8773891807203,
     9253741823679,1336731904114,8737441819560,1484011908233,1808361916471,1699311714410,1347931708231,3338651619558,8596611722648,
     6827311818530,4304241811322,1379931804113,4288841814411,7104511807203,4274431822649,2390111809262,1006071915441,2305551909263,
     2468161924709,3291311917501,1525621908233,1834751904114,4015271914412,1284362008234,3826641918531,7835941811322,1607281916471,
     2472281905144,4469192021621,2461202005145,4610401919561,1667392023680,3250462017502,2841982010294,1219692009264,4793282014413,
     3867391904115,1597912112354,8263762003086,1913912104116,1728842124711,1215572203087,2200432224712,3588592214415,2715512221623,
     5716932108236,2117612213385,1666732304118,1348992215445,1132752124712,1901802018532,5886492007205,7645952003086,8382351921621,
     5862551902055,5812801820590,4785381911323,2236911814412,3131771819560,9356261803084,2486101910293,6261201812352,9647091901025,
     2400892010294,2834102015443,4045402011324,2729402110295,7240912024711,1177381919561,7863561812352,8717481902055,5919422007205,
     1402552113384,5974552020592,4093002119563,1865802118533,1434642105146,9477722108236,3314542219564,7683022208237,5108342212356,
     2572032216475,1006852303088,1207942205147,1299312112355,1386182110295,1348152124712,1511682115444,6727062122653,9432472101027,
     1887432116474,4722842117504,3199342221624,8139632201028,4803552209267,1769722222654,6676192114415,7591142101027,1541762305148,
     1796532208237,3443622219565,7783652202058,5199142215446,2316222220595,1600552113385,7481812004116,6284652005146,1240532118534,
     8514482023683,2311722207207]
    (by unfold M; decide +kernel) h6144
  have h6400 := tiles (M:=M) 626775397307673716575939169570 632622020918679686575939169570 miss hs hit
    [1619372120594,1344552106176,9282102101027,5144982112356,7175012117505,4519282110296,7858492104117,4026362102057,7494052017504,
     2755711903085,3114561909264,1472281914413,1104221924711,6019471823681,4054471803084,1633631814412,1732051808233,8574601801024,
     4232961821621,3371301816472,6436131811323,5437251723680,1661931906174,1381001819561,5768551516469,1030251419557,1747441309258,
     2991741408229,5358751312348,4069801415438,1207481405139,1314081306168,4737531421617,5736671411319,3865911515439,1392851718530,
     6460721601022,6454561604112,1296621812352,2486371718531,2556601715441,8903091608232,8056721605142,1998251604112,8842941513380,
     9687101523678,6426811501021,1900931607201,6155661610291,4204111709262,1043181823680,1984131703083,6409341722650,7914971702053,
     5864571810293,2643331814412,8046261712352,4479251821621,2373731808233,7116621817502,1907321807203,5871291613381,1285471718530,
     8356591803084,8051481804114,9786031812353,4768931805144,5605261801024,4939971811323,2067951810293,1390271918532,9908931901025,
     2573191920592,5506351814413,2900851908234,6453171811323,3108341821621,4002161915443,4051251822651,6995891817502,1279261912353,
     1546422024712,1354992019563,2322902014414,3166571912354,9488741905145,3638642009265,1944162007205,3432671903085,7110631911324,
     2446112008235,1616241922652,2637741914413,1427501907204,4020711915443,1510072024712,9242732004116,2627722015444,7524291917503,
     1177112012354,1672862014414,1129782007205,5529692016474,7359222003086,3732012002056,8822432011325,9738902023683,1645662015444,
     9179392001026,9590252018534,6775872005146,1620372106176,1315592113385,4639442003086,5368012022653,1339642124713,3680402015444,
     6474511904115,8780971918533,5904021922652,3380471823681,1425931906174,7898721911324,5554362016474,5846311903085,5511331810293,
     9686511823681,1893861807203]
    (by unfold M; decide +kernel) h6272
  have h6528 := tiles (M:=M) 632622020918679686575939169570 999999999899999986575939169570 miss hs hit
    [1731591713381,1711041719560,2208231708232,6730651722650,6111931910294,5078491904115,4043792021623,6325732023683,1585562119564,
     1416552224714,3817692221625,6591172211327,1169872306178,9789762117506,6013272101027,4752602104117,4023292123684,3658262020594,
     3209211910294,5984121902055,9531091824712,1650041908234,4508391911324,8139702112356,3805282223685,5190572212357,4158022218536,
     7101682201028,1107342207207,1166682119565,8669852005146,1555751923682,2512011924712,6177421904115,1389761918533,6242181820592,
     6617081903085,1369772022653,1940402123684,8836212105147,4654992219566,1002962307208,2985482220596,9990892301029,2945292222657,
     7252172212358,4463092123687,5283152102057,2928932108237,1326862018535,4687602007206,1384942117506,1038782115446,4791412124716,
     3944912106177,5507722113387,3287442104117,4244882224717,5656262213388,3096662209268,6188962116477,7791252214418,1363422220597,
     6864832116477,5744872302059,3389062303089,1742392304119,1775082306179,1201872309269,8676422214419,5720852222659,3380022203088,
     1673662204118,1676492206178,1119232209268,6893842113388,4901122119568,2213102124718,1743142103087,1667362104117,1667642106177,
     1111922109267,6843172013387,4862542019567,2194972024717,1674222003086,1666732004116,1666772006176,1111192009266,6838201913386,
     4858721919566,2193181924716,1667421903085,1666681904115,1666671906175,1111121909265,6837731813385,4858341819565,2193001824715,
     1666751803084,1666661804114,1000001805144,1142861807204,8571521701023,6666651715444,4242431722654,2424251703083,1666671704113,
     1000001705143,1142851707203,8571521601022,6666661615443,4242431622653,2424241603082,1666671604112,1000001605142,1142851607202,
     8571501501021,5714281514412,4285721502051,1666661524712,1666671503081,1666671504111,1000001505141,1142861507201,8571431401020,
     5714281414411,4285721402050]
    (by unfold M; decide +kernel) h6400
  have h6656 := tiles (M:=M) 999999999899999986575939169570 1000000000000000000000000000000 miss hs hit
    [1666661424711,1666671403080,1666671404110,1000001405140,1142851407200,8571511301019,5714281314410,4285721302049,1666671324710,
     1666661303079,1666671304109,1000001305139,1142861307199,8571431201018,5714281214409,4285721202048,1666671224709,1666661203078,
     1666671204108,1000001205138,1142861207198,8571441101017,5714281114408,4285721102047,1666661124708,1666671103077,1666671104107,
     1000001105137,1142851107197,8571521001016,5714281014407,4285721002046,1666671024707,1666661003076,1666671004106,1000001005136,
     1142861007196,8571440901015,5714280914406,4285720902045,1666660924706,1666670903075,1666670904105,1000000905135,1142850907195,
     8571500801014,5714290814405,5485710800000,2133330803074,1666670804104,1000000805134,1142860807194,8571460701013,5714280714404,
     6285720700000,1333330703073,1666670704103,1000000705133,4000000700000,8304300000000]
    (by unfold M; decide +kernel) h6528
  exact h6656

private theorem bigTop {m d : ℕ} (hm : 0 < m)
    (hy : 104 ≤ m/10^d)
    (allowed : m/10^d%10000 ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 (m^k)) : 10^18 ≤ m/10^d := by
  by_contra! lt
  have nz : m/10^d ≠ 0 := by omega
  let r := Nat.log 10 (m/10^d)
  have hr : 2 ≤ r := (Nat.le_log_iff_pow_le (by decide) nz).mpr (by omega)
  have hr' : r < 18 := (Nat.log_lt_iff_lt_pow (by decide) nz).mpr lt
  let p := d+r+1
  let s := 17-r
  let u := 10^30*m
  have hv : u/10^p/10^(12+s) = m/10^d := by
    rw [Nat.div_div_eq_div_mul,← pow_add,show p+(12+s) = 30+d by unfold p s; omega,
      pow_add,Nat.mul_div_mul_left _ _ (by positivity)]
  have mu (k : ℕ) (hk : k ≤ 24) : 7 ∉ Nat.digits 10 (u^k) := by
    unfold u
    rw [mul_pow,← pow_mul,Nat.digits_base_pow_mul (by decide) (pow_pos hm k)]
    simp [List.mem_append,List.mem_replicate,miss k hk]
  have l : 10^r ≤ m/10^d := Nat.pow_log_le_self 10 nz
  have h : m/10^d < 10^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lo : 10^29 ≤ u/10^p := by
    rw [Nat.le_div_iff_mul_le (by positivity),← pow_add,
      show 29+p = 30+(r+d) by unfold p; omega,pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).mp l)
  have hi : u/10^p < 10^30 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),show p = r+1+d by unfold p; omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul (by positivity)).mp h) (by positivity)
  apply (Nat.not_le_of_lt hi)
  apply coverTop mu (s:=s) (by unfold s;omega) _ lo
  have packed : ∀ v ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ),
      let M : ℕ := 0x5001000100001000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000001000000000100000000000000000000000000000000000100010000000000040000000000000000000000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000100000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410010000000000000000100140000000000000000000000000000001000000000000000000000000000000000000000000000000010000100000000000000000000000000050010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000010000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000100000000000004000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000001000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000500100010000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000000000000000100000000010000000000000000000000000000000000010001000000000004000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000010000000000000001000000000000000000000000000000000000000000000000000000000000000000001000000000000041001000000000000000010014000000000000000000000000000000100000000000000000000000000000000000000000000000001000010000000000000000000000000005001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100100000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000010000000000000010000000000000400000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000100010000000000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000
      M/2^v%2 = 1 ∧ M/2^(10000+v)%2 = 1 := by decide +kernel
  dsimp only
  rw [hv]
  exact packed _ allowed

private theorem blockValue (j t : ℕ) (hj : 7 ≤ j) :
    (1+10^j*t)/10^(j+j) = t/10^j := by
  have h : 1 < 10^j := lt_of_lt_of_le (by decide : 1 < 10^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

/-- All exceptions to 24 have both long low blocks and a long high part. -/
theorem shape (j t : ℕ) (hj : 7 ≤ j)
    (ha : t%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ))
    (miss : ∀ k ≤ 24, 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    11 ≤ j ∧ 10^18 ≤ t/10^j ∧ 10^40 < 1+10^j*t := by
  have hj' : 11 ≤ j := by
    by_contra! hu
    have cases : j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact height7 t ha miss
    · exact height8 t ha miss
    · exact height9 t ha miss
    · exact height10 t ha miss
  obtain ⟨_,h1,h2⟩ := restrictions j t hj ha miss
  have hy : 10^18 ≤ t/10^j := by
    rw [← blockValue j t hj] at h2 ⊢
    apply bigTop (by positivity) _ h2 miss
    rw [blockValue j t hj]
    exact h1.trans (Nat.mod_le _ _)
  refine ⟨hj',hy,?_⟩
  have ht := (Nat.le_div_iff_mul_le (by positivity)).mp hy
  have hm : 10^40 ≤ 10^j*t := by
    calc
      10^40 ≤ 10^(j+(18+j)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 10^j*(10^18*10^j) := by rw [pow_add,pow_add]
      _ ≤ 10^j*t := Nat.mul_le_mul_left _ ht
  omega

/-- In particular 24 suffices up to 10^40 after removing trailing zeros. -/
theorem finite24 (i n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^40)
    (h : ¬ ∃ j : ℕ, n = 10^j) :
    ∃ k : ℕ, k ≤ 24 ∧ 7 ∈ Nat.digits 10 ((10^i*n)^k) := by
  obtain ⟨d,m,hm,rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 10 (by decide)
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have h1 : m ≠ 1 := by rintro rfl; exact h ⟨d,mul_one _⟩
  have hnz : m%10 ≠ 0 := fun he => hm (Nat.dvd_of_mod_eq_zero he)
  have le := (Nat.le_mul_of_pos_left m (show 0 < 10^d by positivity)).trans hu
  by_contra! miss
  have nm (k : ℕ) (hk : k ≤ 24) : 7 ∉ Nat.digits 10 (m^k) := by
    intro hit
    apply miss k hk
    rw [← mul_assoc,← pow_add,mul_pow,← pow_mul,
      Nat.digits_base_pow_mul (by decide) (pow_pos (by omega) _)]
    exact List.mem_append_right _ hit
  obtain ⟨j,t,hj,_,eq,ha,_⟩ :=
    OMA.R_oeis_a391205_R3_H2_R2.exceptional m (by omega) hnz nm
  subst m
  exact (Nat.not_lt_of_ge le) (shape j t hj ha nm).2.2

-- Express the two remaining classes using the original least exponent.
-- The linear and quadratic digit tests are retained for the next step.
def H1 : Prop := ∀ j a y : ℕ, 11 ≤ j → a%100 = 2 → 34*a < 10^j → 10^18 ≤ y →
    y%10000 ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ) →
    (∀ k : Fin 24, ∀ i : ℕ, i < j →
      (k.val+1)*a/10^i%10 ≠ 7 ∧
      ((k.val+1)*y+(k.val+1)*k.val/2*a^2)/10^i%10 ≠ 7) →
    let v := OMA.S_oeis_a391205.a (1+10^j*(a+10^j*y))
    ¬ (25 ≤ v ∧ v ≤ 33)

def H2 : Prop := ∀ j a y : ℕ, 11 ≤ j → a%100 = 66 → 34*a < 10^j → 10^18 ≤ y →
    y%10000 ∈ ([104,544,550,604,880,964,980,1124,1964,1980,2050,2104,2164,2212,2604,3124,3324,3418,3964,3980,4212,4380,4532,4544,4550,4964,4980,4992,4994,5104,5124,5324,5450,5452,5464,5532,5544,5550,5604,5880,5944,5964,5980,6564,6604,8050,8104,8380,8418,8604,8818,8918,8964,8980,9124,9164,9324,9464,9912,9944,9964,9980,9992,9994] : List ℕ) →
    (∀ k : Fin 24, ∀ i : ℕ, i < j →
      (k.val+1)*a/10^i%10 ≠ 7 ∧
      ((k.val+1)*y+(k.val+1)*k.val/2*a^2)/10^i%10 ≠ 7) →
    let v := OMA.S_oeis_a391205.a (1+10^j*(a+10^j*y))
    ¬ (25 ≤ v ∧ v ≤ 33)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R3_H2_R2.H3 := by
  intro h₁ h₂ j t hj _ _ ha hl
  by_contra! miss
  obtain ⟨hj',hy,_⟩ := shape j t hj ha miss
  obtain ⟨small,_,suffix⟩ := restrictions j t hj ha miss
  let B := 10^j
  let a := t%B
  let y := t/B
  let m := 1+B*(a+B*y)
  have eq : m = 1+10^j*t := by unfold m a y B; rw [Nat.mod_add_div]
  have hs : a%1000 ∈ ([2,166,202,402,502,602,666,802] : List ℕ) := by
    unfold a B
    rw [Nat.mod_mod_of_dvd _ (show 1000 ∣ 10^j from pow_dvd_pow 10 (show 3 ≤ j by omega))]
    exact ha
  have ds : a%100 = 2 ∨ a%100 = 66 := by
    have test : ∀ v ∈ ([2,166,202,402,502,602,666,802] : List ℕ),
        v%100 = 2 ∨ v%100 = 66 := by decide +kernel
    rw [← Nat.mod_mod_of_dvd a (by decide : 100 ∣ 1000)]
    exact test _ hs
  have localDigits (k : Fin 24) (i : ℕ) (hi : i < j) :
      (k.val+1)*a/10^i%10 ≠ 7 ∧
      ((k.val+1)*y+(k.val+1)*k.val/2*a^2)/10^i%10 ≠ 7 := by
    have dv : 10^i*10 ∣ 10^j := by rw [← pow_succ]; exact pow_dvd_pow _ hi
    have e := (Nat.mod_modEq t _).of_dvd dv
    refine ⟨digitTransfer (e.mul_left _) (hl _ k.isLt i hi),?_⟩
    have u := (blocks j t (k.val+1) i hi (miss _ k.isLt)).2
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show k.val+1 ≤ 34 by omega)) small
    rw [Nat.div_eq_of_lt hh,zero_add,Nat.add_sub_cancel] at u
    exact digitTransfer (((e.pow 2).mul_left _).add_left _) u
  have hex := universal33 (1+10^j*t) (by omega) (by
    rintro ⟨r,eqr⟩
    have ht : 0 < t := by
      have h := Nat.div_le_self t (10^j)
      omega
    cases r with
    | zero =>
      rw [pow_zero] at eqr
      have : 0 < 10^j*t := by positivity
      omega
    | succ r =>
      have hv : 10 ∣ 10^j := pow_dvd_pow 10 (show 1 ≤ j by omega)
      obtain ⟨u,hu⟩ := hv
      rw [pow_succ,hu,mul_assoc] at eqr
      omega)
  have band : 25 ≤ OMA.S_oeis_a391205.a m ∧ OMA.S_oeis_a391205.a m ≤ 33 := by
    rw [eq]
    obtain ⟨k,hk,hit⟩ := hex
    unfold OMA.S_oeis_a391205.a
    split_ifs with he
    · have le := Nat.find_min' he hit
      have lo : 25 ≤ Nat.find he := by
        by_contra! lt
        exact miss _ (by omega) (Nat.find_spec he)
      omega
    · exact (he ⟨k,hit⟩).elim
  rcases ds with he | he
  · exact h₁ j a y hj' he small hy suffix localDigits band
  · exact h₂ j a y hj' he small hy suffix localDigits band

end OMA.R_oeis_a391205_R3_H2_R2_H3_R1
