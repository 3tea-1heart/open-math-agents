import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R2_H2_R1

-- Reduction Erdos769.erdos_769.variants.growth_rate.R2.H2.R1.H2.R1 of step Erdos769.erdos_769.variants.growth_rate.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H2_R1_H2_R1

open Filter Erdos769 Finset

/- For a fixed r we seek one count k with k^r ≤ n^n for each relevant prime.
   A regular grid of width p handles p^r ≤ n. For p > n^3, products of
   distinct small primes would give more than n roots of X^n - 1 over
   the field if every small grid failed. The imported regularGrid_admissible
   realizes these grids.

   For p - 1 dividing n, regular grids below p cannot work. Instead, test
   the signed corners of a proposed lattice dissection against products of
   one-dimensional functions. Step functions prove exact half-open coverage.
   Linear functions give the volume identity. Fermat's theorem then turns
   the side divisibility count into the required obstruction modulo p. -/

private lemma edge_sum {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (f : ℕ → ℤ) :
    ∑ t ∈ range (M+1), ((if t = b then (1:ℤ) else 0) - (if t = a then 1 else 0)) * f t = f b - f a := by
  simp [sub_mul, ite_mul, sum_sub_distrib, Nat.lt_succ_of_le ha,
    Nat.lt_succ_of_le hb]

private lemma weighted {n M : ℕ} (a b : Fin n → ℕ)
    (ha : ∀ j, a j ≤ M) (hb : ∀ j, b j ≤ M) (f : Fin n → ℕ → ℤ) :
    ∏ j, (f j (b j) - f j (a j)) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin n => range (M+1)),
        (∏ j, ((if z j = b j then (1:ℤ) else 0) - (if z j = a j then 1 else 0))) * ∏ j, f j (z j) := by
  simp_rw [← prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun _ : Fin n => range (M+1))
    (fun j t => ((if t = b j then (1:ℤ) else 0) - (if t = a j then 1 else 0)) * f j t)]
  exact prod_congr rfl fun j _ => (edge_sum (ha j) (hb j) (f j)).symm

private lemma integrate {n k M : ℕ} {a : Fin k → Fin n → ℕ} {s : Fin k → ℕ}
    (fit : ∀ i j, a i j + s i ≤ M) (balance : ∀ z : Fin n → ℕ, (∀ j, z j ≤ M) →
      ∏ j : Fin n, ((if z j = M then (1:ℤ) else 0) - (if z j = 0 then 1 else 0)) =
        ∑ i, ∏ j, ((if z j = a i j + s i then (1:ℤ) else 0) -
          (if z j = a i j then 1 else 0))) (f : Fin n → ℕ → ℤ) :
    ∏ j, (f j M - f j 0) =
      ∑ i, ∏ j, (f j (a i j + s i) - f j (a i j)) := by
  rw [weighted (fun _ => 0) (fun _ => M) (fun _ => Nat.zero_le M) (fun _ => le_rfl) f]
  trans ∑ i, ∑ z ∈ Fintype.piFinset (fun _ : Fin n => range (M+1)),
        (∏ j, ((if z j = a i j + s i then (1:ℤ) else 0) - (if z j = a i j then 1 else 0))) * ∏ j, f j (z j)
  · rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    have hz' : ∀ j, z j ≤ M := fun j =>
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hz j))
    rw [balance z hz', sum_mul]
  · refine sum_congr rfl fun i _ => ?_
    exact (weighted (a i) (fun j => a i j + s i)
      (fun j => le_trans (Nat.le_add_right _ _) (fit i j)) (fit i) f).symm

private lemma volume {n k M : ℕ} {a : Fin k → Fin n → ℕ} {s : Fin k → ℕ}
    (fit : ∀ i j, a i j + s i ≤ M) (balance : ∀ z : Fin n → ℕ, (∀ j, z j ≤ M) →
      ∏ j : Fin n, ((if z j = M then (1:ℤ) else 0) - (if z j = 0 then 1 else 0)) =
        ∑ i, ∏ j, ((if z j = a i j + s i then (1:ℤ) else 0) -
          (if z j = a i j then 1 else 0))) :
    M ^ n = ∑ i, s i ^ n := by
  have e := integrate fit balance (fun _ t => (t : ℤ))
  simp at e
  exact_mod_cast e

private lemma cut {x l u : ℝ} (hu : l ≤ u) :
    (if x < u then (1 : ℤ) else 0) - (if x < l then 1 else 0) =
      if l ≤ x ∧ x < u then 1 else 0 := by
  split_ifs <;> norm_num
  all_goals grind

private lemma realize {n k M : ℕ} {a : Fin k → Fin n → ℕ} {s : Fin k → ℕ}
    (hM : 0 < M) (hs : ∀ i, 0 < s i)
    (fit : ∀ i j, a i j + s i ≤ M) (balance : ∀ z : Fin n → ℕ, (∀ j, z j ≤ M) →
      ∏ j : Fin n, ((if z j = M then (1:ℤ) else 0) - (if z j = 0 then 1 else 0)) =
        ∑ i, ∏ j, ((if z j = a i j + s i then (1:ℤ) else 0) -
          (if z j = a i j then 1 else 0))) :
    Admissible n k := by
  classical
  have h : (0 : ℝ) < M := by exact_mod_cast hM
  let Q : Fin k → Cube n := fun i =>
    ⟨fun j => a i j / (M : ℝ), s i / (M : ℝ)⟩
  refine ⟨Q, ?_, ?_⟩
  · intro i
    refine ⟨div_pos (by exact_mod_cast hs i) h, fun j => ⟨by dsimp [Q]; positivity, ?_⟩⟩
    dsimp [Q]
    rw [← add_div, div_le_one h]
    exact_mod_cast fit i j
  intro x hx
  let F : Fin n → ℕ → ℤ := fun j t => if x j < t / (M : ℝ) then 1 else 0
  have outer : ∀ j, F j M - F j 0 = 1 := by
    intro j
    simp [F, div_self h.ne', (hx j).2, not_lt.mpr (hx j).1]
  have inner : ∀ i, (∏ j, (F j (a i j + s i) - F j (a i j))) =
      if (Q i).Mem x then 1 else 0 := by
    intro i
    have cell : ∀ j, F j (a i j + s i) - F j (a i j) =
        if (Q i).lower j ≤ x j ∧ x j < (Q i).lower j + (Q i).side then 1 else 0 := by
      intro j
      dsimp [F, Q]
      rw [Nat.cast_add, add_div]
      exact cut (le_add_of_nonneg_right (by positivity))
    simp_rw [cell]
    split
    · rename_i hm
      exact Finset.prod_eq_one (fun j _ => if_pos (hm j))
    · rename_i hm
      unfold Cube.Mem at hm
      obtain ⟨j,hj⟩ := not_forall.mp hm
      exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)
  have hcount := integrate fit balance F
  simp_rw [outer, inner] at hcount
  rw [prod_const_one, sum_boole] at hcount
  have hc : (univ.filter (fun i => (Q i).Mem x)).card = 1 := by
    exact_mod_cast hcount.symm
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hiff : ∀ j, (Q j).Mem x ↔ j = i := by
    intro j
    simpa using (show j ∈ univ.filter (fun t => (Q t).Mem x) ↔ j ∈ ({i} : Finset _) by rw [hi])
  exact ⟨i, (hiff i).mpr rfl, fun j => (hiff j).mp⟩

private lemma prime_sum {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p - 1 ∣ n)
    (u : ℕ) : u^n + (if p ∣ u then 1 else 0) ≡ 1 [MOD p] := by
  by_cases hu : p ∣ u
  · rw [if_pos hu]
    have e : u^n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow hu hn.ne')
    simpa using e.add_right 1
  · rw [if_neg hu, add_zero]
    obtain ⟨d,rfl⟩ := hd
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr hu).symm).pow d

private lemma nontrivial {n k M p : ℕ} {s : Fin k → ℕ}
    (hp : p.Prime) (hn : 0 < n) (hd : p - 1 ∣ n)
    (hv : M^n = ∑ i, s i ^ n)
    (hx : ¬ (∑ i, if p ∣ s i then 1 else 0) ≡ (if p ∣ M then 1 else 0) [MOD p]) :
    ¬ 1 ≡ k [MOD p] := by
  intro h
  have ht : M^n + (∑ i, if p ∣ s i then 1 else 0) ≡ k [MOD p] := by
    rw [hv, ← sum_add_distrib]
    simpa using (Nat.ModEq.sum (s := (univ : Finset (Fin k)))
      (fun i _ => prime_sum hp hn hd (s i)))
  exact hx ((Nat.ModEq.refl (M^n)).add_left_cancel
    (ht.trans ((prime_sum hp hn hd M).trans h).symm))

private lemma log_control {n U r : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hm : 2^n ≤ U) (hu : U^r ≤ n^n) (he : 6 ≤ ε * r) :
    Real.log (((U+1)*(2^n-1)*U+1 : ℕ) : ℝ) / (n * Real.log n) ≤ ε := by
  have h2 : 2 ≤ U := (Nat.le_self_pow (by omega : n ≠ 0) 2).trans hm
  have hX : (U+1)*(2^n-1)*U+1 ≤ U^6 := by
    calc
      _ ≤ (U+1)*U*U + 1 := by gcongr; omega
      _ ≤ (U+1)^3 := by nlinarith
      _ ≤ (U^2)^3 := Nat.pow_le_pow_left (by nlinarith) _
      _ = U^6 := by ring
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hU : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have X := Real.log_le_log (by positivity) (show (((U+1)*(2^n-1)*U+1 : ℕ) : ℝ) ≤
      (U : ℝ)^6 by exact_mod_cast hX)
  have Y := Real.log_le_log (by positivity) (show (U : ℝ)^r ≤ (n : ℝ)^n by exact_mod_cast hu)
  rw [Real.log_pow] at X
  rw [Real.log_pow, Real.log_pow] at Y
  have hp : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) (Real.log_pos hn')
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ hr'
  calc
    _ ≤ (↑(6 : ℕ) * Real.log U) * r := mul_le_mul_of_nonneg_right X hr'.le
    _ = 6 * ((r : ℝ) * Real.log U) := by push_cast; ring
    _ ≤ 6 * (n * Real.log n) := mul_le_mul_of_nonneg_left Y (by norm_num)
    _ ≤ (ε * r) * (n * Real.log n) := mul_le_mul_of_nonneg_right he hp.le
    _ = ε * (n * Real.log n) * r := by ring

/-- Products of a fixed number of distinct small primes suffice. -/
private lemma enough_products {u k : ℕ} (hk : 0 < k)
    (hu : 64 * (k.factorial + k + 1) ≤ u) :
    (u+1)^k ≤ ((u^3).primesLE.powersetCard k).card := by
  rw [card_powersetCard, Nat.primesLE_card_eq_primeCounting]
  have huR : (64 : ℝ) * (k.factorial + (k : ℝ) + 1) ≤ u := by exact_mod_cast hu
  have h64 : (64 : ℝ) ≤ u := by exact_mod_cast (show 64 ≤ u by omega)
  have u0 : (0 : ℝ) < u := by linarith
  have upper : Real.log ((u : ℝ)^3 + 1) ≤ 3*u := by
    calc
      _ ≤ Real.log (((u : ℝ)+1)^3) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (u : ℝ)])
      _ = 3 * Real.log ((u : ℝ)+1) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < u+1 by positivity)]
  have upper' : Real.log ((u : ℝ)^3) ≤ 3*u :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) upper
  have lb := (Chebyshev.psi_ge (u^3)).trans (Chebyshev.psi_le_primeCounting_mul_log (u^3))
  rw [Nat.cast_pow] at lb
  have hc : (u+1) * k.factorial + k ≤ (u^3).primeCounting := by
    by_contra! h
    have h' : ((u^3).primeCounting : ℝ) < (u+1 : ℝ)*k.factorial + k := by exact_mod_cast h
    have hlow : (u : ℝ)^3 / 2 - 3*u ≤ (u^3).primeCounting * (3*u : ℝ) := by
      have ht : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hw : (u : ℝ)^3/2 ≤ (u : ℝ)^3 * Real.log 2 := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      exact le_trans (sub_le_sub hw upper)
        (lb.trans (mul_le_mul_of_nonneg_left upper' (by positivity)))
    have hsmall : 16 * ((u^3).primeCounting : ℝ) < (u : ℝ)^2 := by
      have hscale := mul_le_mul_of_nonneg_left huR u0.le
      have hu1 : 1 ≤ (u : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hu1 (show (0:ℝ) ≤ k.factorial by positivity),
        mul_le_mul_of_nonneg_right hu1 (show (0:ℝ) ≤ k by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hsmall u0,
      mul_le_mul_of_nonneg_right h64 (sq_nonneg (u:ℝ))]
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  calc
    _ ≤ k.factorial ^ k * (u+1)^k :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)
    _ = ((u+1)*k.factorial)^k := by rw [mul_pow, mul_comm]
    _ ≤ ((u^3).primeCounting + 1 - k)^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by simpa only [Nat.descFactorial_eq_factorial_mul_choose] using
      Nat.pow_sub_le_descFactorial (u^3).primeCounting k

private lemma product_bound {n p u k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hlt : (u^3)^k < p)
    (hroot : ∀ q ∈ (u^3).primesLE, 1 ≡ q^n [MOD p]) :
    ((u^3).primesLE.powersetCard k).card ≤ n := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let T := (u^3).primesLE.powersetCard k
  let F : ↥T → ℕ := fun t => ∏ q ∈ t.val, q
  have sub (t : ↥T) : t.val ⊆ (u^3).primesLE := (mem_powersetCard.mp t.property).1
  have size (t : ↥T) : F t < p := by
    calc
      F t ≤ ∏ _q ∈ t.val, u^3 := prod_le_prod' (fun q hq =>
        (Nat.mem_primesLE.mp (sub t hq)).1)
      _ = (u^3)^k := by rw [prod_const, (mem_powersetCard.mp t.property).2]
      _ < _ := hlt
  have root (t : ↥T) : (F t : ZMod p)^n = 1 := by
    dsimp [F]
    rw [Nat.cast_prod, ← prod_pow]
    apply prod_eq_one
    intro q hq
    have e := (ZMod.natCast_eq_natCast_iff 1 (q^n) p).mpr (hroot q (sub t hq))
    simpa using e.symm
  let g : ↥T → rootsOfUnity n (ZMod p) := fun t => rootsOfUnity.mkOfPowEq _ (root t)
  have inj : Function.Injective g := by
    intro t v h
    have eq : (F t : ZMod p) = F v := congrArg (fun y : rootsOfUnity n (ZMod p) =>
      ((y.val : (ZMod p)ˣ) : ZMod p)) h
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (size t), ZMod.val_natCast_of_lt (size v)] at e
    have ht (x : ↥T) : (F x).primeFactors = x.val :=
      Nat.primeFactors_prod (fun q hq => (Nat.mem_primesLE.mp (sub x hq)).2)
    exact Subtype.ext ((ht t).symm.trans ((congrArg Nat.primeFactors e).trans (ht v)))
  have hcard := (Nat.card_le_card_of_injective g inj).trans (card_rootsOfUnity (ZMod p) n)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard

private lemma large_prime {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → n^3 < p →
      ∃ m : ℕ, 0 < m ∧ m^r ≤ n ∧ ¬ 1 ≡ m^n [MOD p] := by
  let k := 3*r
  have hk : 0 < k := by dsimp [k]; omega
  let A := 64 * (k.factorial + k + 1)
  filter_upwards [eventually_ge_atTop (A^k), eventually_ge_atTop 1] with n hn hn1
  let u := Nat.findGreatest (fun x => x^k ≤ n) n
  have lo : A ≤ u := Nat.le_findGreatest (le_trans (Nat.le_self_pow hk.ne' A) hn) hn
  have bound : u^k ≤ n := Nat.findGreatest_spec (P := fun x => x^k ≤ n)
      (le_trans (Nat.le_self_pow hk.ne' A) hn) hn
  have hi : n < (u+1)^k := by
    by_contra! h
    have : u+1 ≤ u := Nat.le_findGreatest (le_trans (Nat.le_self_pow hk.ne' _) h) h
    omega
  intro p hp hgt
  by_contra! h
  have hsmall : (u^3)^r ≤ n := by rw [← pow_mul]; exact bound
  have hlt : (u^3)^k < p := by
    rw [← pow_mul, Nat.mul_comm 3 k, pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left bound 3) hgt
  have hc := product_bound hp hn1 hlt (fun q hq =>
    h q (Nat.mem_primesLE.mp hq).2.pos
      (le_trans (Nat.pow_le_pow_left (Nat.mem_primesLE.mp hq).1 r) hsmall))
  exact (not_le_of_gt hi) ((enough_products hk lo).trans hc)

/-- A small ordinary grid in the remaining polynomial range, except when
    Fermat's theorem forces it to fail for every side below p. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ p : ℕ, p.Prime → p ∣ 2^n - 1 → n < p^r → p ≤ n^3 → ¬ p - 1 ∣ n →
      ∃ m : ℕ, 0 < m ∧ m^r ≤ n ∧ ¬ 1 ≡ m^n [MOD p]

/-- For the exceptional primes p ≤ n+1, an integer signed-corner identity.
    The last test concerns only the sides divisible by p. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ p : ℕ, p.Prime → p - 1 ∣ n → n < p^r →
      ∃ M k : ℕ, 0 < M ∧ 0 < k ∧ k^r ≤ n^n ∧
        ∃ (a : Fin k → Fin n → ℕ) (s : Fin k → ℕ),
          (∀ i, 0 < s i) ∧ (∀ i j, a i j + s i ≤ M) ∧
          (∀ z : Fin n → ℕ, (∀ j, z j ≤ M) →
            ∏ j : Fin n, ((if z j = M then (1:ℤ) else 0) - (if z j = 0 then 1 else 0)) =
              ∑ i, ∏ j, ((if z j = a i j + s i then (1:ℤ) else 0) -
                (if z j = a i j then 1 else 0))) ∧
          ¬ (∑ i, if p ∣ s i then 1 else 0) ≡ (if p ∣ M then 1 else 0) [MOD p]


theorem main : H1 → H2 → OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H2_R1.H2 := by
  intro hgrid hcorner ε hε _
  obtain ⟨r,hr⟩ := exists_nat_gt (6 / ε)
  have hr' : 0 < r := by
    exact_mod_cast (lt_trans (show 0 < 6 / ε by positivity) hr)
  have he : 6 ≤ ε * r := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hr).le
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^r),
    large_prime hr', hgrid r hr', hcorner r hr'] with n hn h2 hbig hreg hspecial
  intro even
  have hn' : 0 < n := by omega
  let U := Nat.findGreatest (fun t => t^r ≤ n^n) (n^n)
  have hu : (2^n)^r ≤ n^n := by
    rw [← pow_mul, Nat.mul_comm n r, pow_mul]
    exact Nat.pow_le_pow_left h2 n
  have base : 2^n ≤ n^n := Nat.pow_le_pow_left hn n
  have lower : 2^n ≤ U := Nat.le_findGreatest base hu
  have upper : U^r ≤ n^n := Nat.findGreatest_spec (P := fun t => t^r ≤ n^n) base hu
  refine ⟨U, (Nat.sub_le _ _).trans lower, ?_, log_control hn hr' lower upper he⟩
  intro p hp hd
  have useCount (k : ℕ) (hk : 0 < k) (hsize : k^r ≤ n^n)
      (ht : Admissible n k) (hbad : ¬ 1 ≡ k [MOD p]) :
      ∃ b ≤ U, Admissible n (1+b) ∧ ¬ p ∣ b := by
    have hku : k ≤ U := Nat.le_findGreatest
      ((Nat.le_self_pow hr'.ne' k).trans hsize) hsize
    refine ⟨k-1, by omega, ?_, mt (Nat.modEq_iff_dvd' hk).mpr hbad⟩
    rwa [show 1+(k-1)=k by omega]
  have useGrid (m : ℕ) (hm : 0 < m) (hlim : m^r ≤ n) (hm' : ¬ 1 ≡ m^n [MOD p]) :
      ∃ b ≤ U, Admissible n (1+b) ∧ ¬ p ∣ b := by
    refine useCount (m^n) (pow_pos hm _) ?_ (regularGrid_admissible n m hm) hm'
    rw [← pow_mul, Nat.mul_comm n r, pow_mul]
    exact Nat.pow_le_pow_left hlim n
  by_cases tiny : p^r ≤ n
  · refine useGrid p hp.pos tiny ?_
    intro h
    have hz : p^n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow (dvd_refl p) hn'.ne')
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h.trans hz))
  by_cases bad : p - 1 ∣ n
  · obtain ⟨M,k,hM,hk,hsize,a,s,hs,hfit,hbal,hx⟩ :=
      hspecial even p hp bad (lt_of_not_ge tiny)
    exact useCount k hk hsize (realize hM hs hfit hbal)
      (nontrivial hp hn' bad (volume hfit hbal) hx)
  obtain ⟨m,hm,hlim,hw⟩ := (le_or_gt p (n^3)).elim
    (fun le => hreg even p hp hd (lt_of_not_ge tiny) le bad) (hbig p hp)
  exact useGrid m hm hlim hw

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H2_R1_H2_R1
