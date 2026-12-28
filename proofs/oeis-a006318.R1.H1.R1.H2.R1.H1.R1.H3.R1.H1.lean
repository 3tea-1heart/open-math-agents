import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @minimumnz
-- Source: https://oeis.org/A006318
-- Finite p = 3 mod 4 branch. Test nonroots with one integer remainder per
-- value, using the nonnegative coefficients of the Schroeder polynomials.

open Finset Polynomial OMA.S_oeis_a006318

namespace SchroderNonroots

-- The summand recurrence and evaluator are from @para1lel (credit @caa1982).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/oeis-a006318.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean#L10-L110 (via LTS Wiki)
private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial) =
      (n + k).factorial := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma term_succ (n k : ℕ) (hk : k < n) :
    (n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2)) := by
  have h1 := term_mul_fac n k (by omega)
  have h2 := term_mul_fac n (k + 1) (by omega)
  have hpos : 0 < (n - k).factorial * k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hfk1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfk2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have hfnk : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
  have hmul : ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial)
        = (n - k) * ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) *
            ((n - (k + 1)).factorial * (k + 1).factorial * (k + 2).factorial)) := by
          rw [hsub, hfk2, hfk1]; ring
      _ = (n - k) * (n + (k + 1)).factorial := by rw [h2]
      _ = (n + k + 1) * (n - k) * (n + k).factorial := by rw [hfnk]; ring
      _ = ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial) := by rw [← h1]; ring
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

private def schroderLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, t, acc =>
    let t' := t * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2))
    schroderLoop n steps (k + 1) t' (acc + t')

private def schroderFast (n : ℕ) : ℕ :=
  schroderLoop n n 0 1 1

private lemma schroderLoop_eq (n : ℕ) :
    ∀ steps k acc, k + steps ≤ n →
      schroderLoop n steps k ((n + k).choose (2 * k) * catalan k) acc =
        acc + ∑ j ∈ Finset.Ico (k + 1) (k + steps + 1), (n + j).choose (2 * j) * catalan j := by
  intro steps
  induction steps with
  | zero =>
    intro k acc _
    simp [schroderLoop]
  | succ steps ih =>
    intro k acc hle
    unfold schroderLoop
    rw [← term_succ n k (by omega)]
    rw [ih (k + 1) _ (by omega)]
    rw [show Finset.Ico (k + 1) (k + (steps + 1) + 1) =
          insert (k + 1) (Finset.Ico (k + 1 + 1) (k + 1 + steps + 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    omega

private lemma schroderFast_eq (n : ℕ) : schroderFast n = schroder n := by
  unfold schroderFast schroder
  have h0 : (n + 0).choose (2 * 0) * catalan 0 = 1 := by simp [catalan_zero]
  have hloop := schroderLoop_eq n n 0 1 (by omega)
  rw [h0] at hloop
  rw [hloop, zero_add, zero_add]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), h0]

-- Degree calculation from @mushfique-dgist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/oeis-a006318.R1.H1.R1.H2.R1.H1.R1.lean#L42-L62 (via LTS Wiki)
private lemma sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma sch_degree (p n : ℕ) [Fact p.Prime] : (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [sch_coeff p n n le_rfl]
    simp [schroder]

/-- Integer value of the descending-coefficient polynomial. -/
private def value (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => value x d * x + schroderFast (d+1)

private lemma eval_value (p d x : ℕ) :
    (schroderPoly p d).eval (x : ZMod p) = (value x d : ZMod p) := by
  induction d with
  | zero => simp [schroderPoly, schroder, value]
  | succ d ih =>
    have hstep : schroderPoly p (d+1) = schroderPoly p d * X + C (schroder (d+1) : ZMod p) := by
      unfold schroderPoly
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, sum_mul]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [show d+1-k = d-k+1 by have := mem_range.mp hk; omega, pow_succ, mul_assoc]
    rw [hstep, eval_add, eval_mul, eval_C, eval_X, ih, value, schroderFast_eq,
      Nat.cast_add, Nat.cast_mul]

private lemma value_mono {x y : ℕ} (h : x ≤ y) (d : ℕ) : value x d ≤ value y d := by
  induction d with
  | zero => simp [value]
  | succ d ih => exact Nat.add_le_add_right (Nat.mul_le_mul ih h) _

private lemma value_congr {x y m : ℕ} (h : x ≡ y [MOD m]) (d : ℕ) :
    value x d ≡ value y d [MOD m] := by
  induction d with
  | zero => exact Nat.ModEq.refl _
  | succ d ih => exact (ih.mul h).add (Nat.ModEq.refl _)

/-- For 0 ≤ x < p take b = P(p) + p. Then x and b agree modulo b-x,
and P(x) ≤ P(p) < b-x, so P(b) modulo b-x recovers P(x) exactly. -/
private lemma remainder (d p x : ℕ) (hx : x < p) :
    let b := value p d + p
    value b d % (b-x) = value x d := by
  intro b
  have hxb : x ≤ b := by unfold b; omega
  have hm : x ≡ b [MOD b-x] := (Nat.modEq_iff_dvd' hxb).2 (dvd_refl _)
  have hlt : value x d < b-x := by
    have := value_mono hx.le d
    unfold b
    omega
  have he : value b d % (b-x) = value x d % (b-x) := (value_congr hm d).symm
  exact he.trans (Nat.mod_eq_of_lt hlt)

private def rootsB (d p : ℕ) (hs : List ℕ) : Bool :=
  let b := value p d + p
  let f := value b d
  (List.range (p/64+1)).all fun i =>
    (List.range 64).all fun j =>
      let x := i*64+j
      x == 0 || p ≤ x || f % (b-x) % p != 0 || hs.contains x

private lemma nonroot {d p x : ℕ} {hs : List ℕ} (h : rootsB d p hs = true)
    (hx : x < p) (hx0 : x ≠ 0) (hxhs : x ∉ hs) :
    (schroderPoly p d).eval (x : ZMod p) ≠ 0 := by
  have h1 := List.all_eq_true.mp h (x / 64) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (x % 64) (List.mem_range.mpr (by omega))
  rw [show x/64*64+x%64=x by omega] at h2
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, List.contains_iff_mem,
    hx0, not_le_of_gt hx, hxhs, or_false, false_or] at h2
  rw [eval_value]
  intro he
  apply h2
  rw [remainder d p x hx]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he)

/-- The complementary quotient has every nonzero nonroot as a root. -/
private lemma no_split {d p : ℕ} [Fact p.Prime] {hs : List ℕ} (hd : hs.length < d)
    (h : rootsB d p hs = true) :
    ¬ schroderPoly p d ∣ (X ^ (p - 1) - 1 : (ZMod p)[X]) := by
  rintro ⟨q,hq⟩
  have hp := (Fact.out : p.Prime).two_le
  have ht : (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree = p - 1 := natDegree_X_pow_sub_C
  rw [hq] at ht
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero, natDegree_zero] at ht
    omega
  have hf : schroderPoly p d ≠ 0 := ne_zero_of_natDegree_gt
    (by rw [sch_degree]; omega : 0 < (schroderPoly p d).natDegree)
  rw [natDegree_mul hf hq0, sch_degree] at ht
  let bad : Finset (ZMod p) := insert 0 (hs.toFinset.image fun x : ℕ => (x : ZMod p))
  have hb : bad.card ≤ hs.length + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hs.toFinset_card_le) _)
  have hl : (univ \ bad).card ≤ q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    have hout := (mem_sdiff.mp (show z ∈ univ \ bad from hz)).2
    have hz0 : z ≠ 0 := fun e => hout (mem_insert.mpr (Or.inl e))
    have hv : z.val ≠ 0 := by
      intro hzv
      apply hz0
      rw [← ZMod.natCast_zmod_val z, hzv, Nat.cast_zero]
    have hm : z.val ∉ hs := fun hu => hout (mem_insert.mpr (Or.inr
      (mem_image.mpr ⟨z.val, List.mem_toFinset.mpr hu, ZMod.natCast_zmod_val z⟩)))
    have hn := nonroot h z.val_lt hv hm
    rw [ZMod.natCast_zmod_val] at hn
    have he := congrArg (Polynomial.eval z) hq
    rw [eval_sub, eval_pow, eval_X, eval_one, ZMod.pow_card_sub_one_eq_one hz0,
      sub_self, eval_mul] at he
    exact (mem_roots hq0).mpr ((mul_eq_zero.mp he.symm).resolve_left hn)
  rw [card_sdiff_of_subset (subset_univ bad), card_univ, ZMod.card] at hl
  omega

/-- A common list of exceptions is enough: 18 values are fewer than
even the smallest degree under consideration. They need not all be roots. -/
private def holes : List ℕ :=
  [83,96,1020,975,808,573,122,197,358,537,2062,472,14840,34041,41369,2457,2284,24083]

private def trial (p : ℕ) : Bool :=
  (List.range 338).all (fun i => i < 2 || p ≤ i || p % i != 0)

private def scan (n : ℕ) : Bool :=
  (List.range (n*(n+1)/512+1)).all fun i =>
    (List.range 128).all fun j =>
      let p := 4*(128*i+j)+3
      p < 2*n+1 || n*(n+1) ≤ p || schroderFast n % p != 0 ||
        !trial p || schroderFast (n-1) % p == 0 || rootsB (n-1) p holes

private lemma trial_of_prime {p : ℕ} (hp : p.Prime) : trial p = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hi : i < 2 ∨ p ≤ i
  · exact Or.inl hi
  right
  intro hmod
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma checked (n p : ℕ) (hn : 37 ≤ n) (hrow : scan n = true) (hp : p.Prime)
    (hlo : 2*n+1 ≤ p) (hhi : p < n*(n+1)) (hr : p%4=3)
    (hz : (schroder n : ZMod p) = 0) (hnz : (schroder (n-1) : ZMod p) ≠ 0) :
    ¬ schroderPoly p (n-1) ∣ (X ^ (p-1) - 1 : (ZMod p)[X]) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 := List.all_eq_true.mp hrow (p/512) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((p/4)%128) (List.mem_range.mpr (by omega))
  have hid : 4 * (128 * (p/512) + (p/4)%128) + 3 = p := by omega
  have hzero : schroderFast n % p = 0 := by
    rw [schroderFast_eq]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hnon : schroderFast (n-1) % p ≠ 0 := by
    rw [schroderFast_eq]
    exact fun he => hnz ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he))
  rw [hid] at h2
  simp only [not_lt_of_ge hlo, not_le_of_gt hhi, decide_false, hzero,
    bne_self_eq_false, trial_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq, hnon, false_or] at h2
  apply no_split (hs := holes) _ h2
  have hh : holes.length = 18 := by decide
  omega

private def indices : List ℕ :=
  [37,41,43,47,53,59,61,67,71,73,
   79,83,89,97,101,103,107,109,113,127,
   131,137,139,149,151,157,163,167,173,179,
   181,191,193,197,199,211,223,227,229,233,
   239,241,251,257,263,269,271,277,281,283,
   293,307,311,313,317,331,337]

private lemma covers :
    (List.range 338).all (fun n => n < 37 || !isPrimeB n || indices.contains n) = true := by
  decide +kernel

private lemma picked {n : ℕ} (hn : 37 ≤ n) (hn' : n ≤ 337) (hp : n.Prime) :
    n ∈ indices := by
  have h := List.all_eq_true.mp covers n (List.mem_range.mpr (by omega))
  simpa only [not_lt_of_ge hn, decide_false, isPrimeB_of_prime hp, Bool.not_true,
    Bool.false_or, List.contains_iff_mem] using h


-- One kernel computation per prime index keeps the memory use of each
-- decision bounded. Aside from the small prime filter the checks apply
-- directly to all candidate p with the required endpoints and residue.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row37 : scan 37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row41 : scan 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row43 : scan 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row47 : scan 47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row53 : scan 53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row59 : scan 59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row61 : scan 61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row67 : scan 67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row71 : scan 71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row73 : scan 73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row79 : scan 79 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row83 : scan 83 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row89 : scan 89 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row97 : scan 97 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row101 : scan 101 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row103 : scan 103 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row107 : scan 107 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row109 : scan 109 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row113 : scan 113 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row127 : scan 127 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row131 : scan 131 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row137 : scan 137 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row139 : scan 139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row149 : scan 149 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row151 : scan 151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row157 : scan 157 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row163 : scan 163 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row167 : scan 167 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row173 : scan 173 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row179 : scan 179 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row181 : scan 181 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row191 : scan 191 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row193 : scan 193 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row197 : scan 197 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row199 : scan 199 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row211 : scan 211 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row223 : scan 223 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row227 : scan 227 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row229 : scan 229 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row233 : scan 233 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row239 : scan 239 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row241 : scan 241 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row251 : scan 251 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row257 : scan 257 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row263 : scan 263 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row269 : scan 269 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row271 : scan 271 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row277 : scan 277 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row281 : scan 281 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row283 : scan 283 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row293 : scan 293 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row307 : scan 307 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row311 : scan 311 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row313 : scan 313 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row317 : scan 317 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row331 : scan 331 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma row337 : scan 337 = true := by decide +kernel


set_option maxHeartbeats 3000000 in
private lemma grid (n : ℕ) (h : n ∈ indices) : scan n = true := by
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact row37
  · exact row41
  · exact row43
  · exact row47
  · exact row53
  · exact row59
  · exact row61
  · exact row67
  · exact row71
  · exact row73
  · exact row79
  · exact row83
  · exact row89
  · exact row97
  · exact row101
  · exact row103
  · exact row107
  · exact row109
  · exact row113
  · exact row127
  · exact row131
  · exact row137
  · exact row139
  · exact row149
  · exact row151
  · exact row157
  · exact row163
  · exact row167
  · exact row173
  · exact row179
  · exact row181
  · exact row191
  · exact row193
  · exact row197
  · exact row199
  · exact row211
  · exact row223
  · exact row227
  · exact row229
  · exact row233
  · exact row239
  · exact row241
  · exact row251
  · exact row257
  · exact row263
  · exact row269
  · exact row271
  · exact row277
  · exact row281
  · exact row283
  · exact row293
  · exact row307
  · exact row311
  · exact row313
  · exact row317
  · exact row331
  · exact row337

end SchroderNonroots

open SchroderNonroots

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hn hn' hprime p
  exact checked n p hn (grid n (picked hn hn' hprime))
