import OMAReductions.R_oeis_a402173_R1
import Mathlib

-- Reduction oeis-a402173.R1.H2.R1 of step oeis-a402173.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a402173_R1_H2_R1

-- A local model and a Vaughan decomposition for the four affine forms
--
-- Write X = 10^n and U = 2^n. The weight a is log X on primes, log X / j
-- on j-th powers of primes, and zero otherwise. Chebyshev bounds remove
-- the contribution of higher powers on each injective affine image.
-- Its periodic comparison w uses just the primes through n. CRT gives
-- exactly the prescribed product on complete periods, and the last
-- interval costs at most (27/2)(4/10)^n in the normalized mean.
--
-- Compare the pairs at p and y = 2p+1. H1 tests a single weighted pair.
-- Split the coefficient at y in the remaining difference. H2 tests
-- progressions of modulus at most U². H3 uses proper factors d,v > U
-- of y and has no terms with prime y. We bound the short initial range
-- y ≤ U separately. The additional lemma bilinear_of_dispersion proves
-- H3 from a one-sided bound on distinct-divisor correlations by showing
-- that the diagonal in the weighted second moment is negligible.
--
-- These are three open estimates. The finite identities and the transfer
-- back to the count below do not assume convergence of the local product.

open Filter Finset Topology
open OMA.S_oeis_a402173 (count forbiddenCount partialConstant estimate)

private lemma crt_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b)
    (f g : ℕ → ℝ) :
    (∑ r ∈ range (a*b), f (r%a) * g (r%b)) =
    (∑ i ∈ range a, f i) * (∑ j ∈ range b, g j) := by
  rw [sum_mul_sum,← sum_product' _ _ (fun i j => f i * g j)]
  refine sum_nbij' (fun r => (r%a,r%b)) (fun s => (Nat.chineseRemainder co s.1 s.2).val)
    (fun r _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),mem_range.mpr (Nat.mod_lt _ hb)⟩)
    (fun s _ => mem_range.mpr (Nat.chineseRemainder_lt_mul co _ _ ha.ne' hb.ne'))
    ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    have h := (Nat.chineseRemainder co (r%a) (r%b)).property
    apply Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ?_)
      (Nat.chineseRemainder_lt_mul co _ _ ha.ne' hb.ne') (mem_range.mp hr)
    exact ⟨h.1.trans (Nat.mod_mod r a),h.2.trans (Nat.mod_mod r b)⟩
  · intro s hs
    obtain ⟨hi,hj⟩ := mem_product.mp hs
    have h := (Nat.chineseRemainder co s.1 s.2).property
    exact Prod.ext (Eq.trans h.1 (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (Eq.trans h.2 (Nat.mod_eq_of_lt (mem_range.mp hj)))

private lemma full_period (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (f : ℕ → ℕ → ℝ) :
    (∑ r ∈ range (∏ q ∈ s, q), ∏ q ∈ s, f q (r%q)) =
    ∏ q ∈ s, ∑ i ∈ range q, f q i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp : a.Prime := hs _ (mem_insert_self _ _)
    have hq (q) (hq : q ∈ s) : Nat.Prime q := hs _ (mem_insert_of_mem hq)
    let b := ∏ q ∈ s, q
    have hb : 0 < b := prod_pos fun q h => (hq q h).pos
    have hc : Nat.Coprime a b := Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes hp (hq q h)).mpr (fun he => ha (he ▸ h))
    simp_rw [prod_insert ha]
    rw [← ih hq,← crt_sum hp.pos hb hc (f a) (fun j => ∏ q ∈ s, f q (j%q))]
    refine sum_congr rfl fun r _ => congrArg (f a (r%a) * ·) ?_
    exact prod_congr rfl fun q h => congrArg (f q)
      (Nat.mod_mod_of_dvd r (dvd_prod_of_mem (fun l => l) h)).symm

private lemma discrepancy (f : ℕ → ℝ) {P : ℕ} (hp : 0 < P)
    (hn : ∀ i, 0 ≤ f i) (hper : ∀ i, f (P+i) = f i)
    {C : ℝ} (hc : (∑ i ∈ range P, f i) = (P:ℝ)*C) (N : ℕ) :
    |(∑ i ∈ range N, f i) - (N:ℝ)*C| ≤ (P:ℝ)*C := by
  have hc0 : 0 ≤ C := by
    have h := sum_nonneg (s := range P) (f := f) (fun i _ => hn i)
    rw [hc] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have hshift (m r : ℕ) : (∑ i ∈ range (P*m+r), f i) =
      (P:ℝ)*m*C + ∑ i ∈ range r, f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show P*(m+1)+r = P+(P*m+r) by ring,sum_range_add,hc]
      simp_rw [hper]
      rw [ih]
      push_cast
      ring
  have hr (r : ℕ) (hr : r < P) : |(∑ i ∈ range r, f i) - (r:ℝ)*C| ≤ (P:ℝ)*C := by
    have h₁ := sum_nonneg (s := range r) (f := f) (fun i _ => hn i)
    have h₂ : (∑ i ∈ range r, f i) ≤ (P:ℝ)*C := by
      rw [← hc]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun i _ _ => hn i)
    have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr.le) hc0
    have h₄ : 0 ≤ (r:ℝ)*C := by positivity
    rw [abs_le]
    constructor <;> linarith
  have id : (∑ i ∈ range N, f i) - (N:ℝ)*C =
      (∑ i ∈ range (N%P), f i) - ((N%P:ℕ):ℝ)*C := by
    have h := hshift (N/P) (N%P)
    have h' := congrArg (fun a : ℕ => (a:ℝ)) (Nat.div_add_mod N P)
    rw [Nat.div_add_mod] at h
    push_cast at h'
    rw [h,← h']
    ring
  rw [id]
  exact hr _ (Nat.mod_lt _ hp)

private lemma local_weight {q : ℕ} (hq : q.Prime) :
    let f (r : ℕ) : ℝ := if r % q = 0 ∨ (r + 2) % q = 0 ∨ (2*r + 1) % q = 0 ∨ (2*r + 3) % q = 0
      then 0 else 1/(1-1/(q:ℝ))^4
    (∑ r ∈ range q, f r) = (q:ℝ)*((1-(forbiddenCount q:ℝ)/q)/(1-1/(q:ℝ))^4) := by
  intro f
  let bad (r : ℕ) := r % q = 0 ∨ (r + 2) % q = 0 ∨ (2*r + 1) % q = 0 ∨ (2*r + 3) % q = 0
  let : DecidablePred bad := fun r => by unfold bad;infer_instance
  let A := (range q).filter bad
  have ha : A.card = forbiddenCount q := rfl
  have hs : (∑ r ∈ range q, f r) =
      (∑ _r ∈ (range q).filter (fun r => ¬bad r), 1/(1-1/(q:ℝ))^4) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases h : bad r
    · simp only [if_neg (not_not.mpr h)]
      exact if_pos h
    · simp only [if_pos h]
      exact if_neg h
  have hcard := card_filter_add_card_filter_not (s:=range q) bad
  rw [card_range] at hcard
  change A.card + _ = q at hcard
  rw [ha] at hcard
  have hh := congrArg (fun x : ℕ => (x:ℝ)) hcard
  push_cast at hh
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [hs,sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc]
  congr 1
  field_simp
  linarith

private lemma sieve_discrepancy (n N : ℕ) :
    let s := (range (n+1)).filter Nat.Prime
    let f (q r : ℕ) : ℝ := if r % q = 0 ∨ (r + 2) % q = 0 ∨ (2*r + 1) % q = 0 ∨ (2*r + 3) % q = 0
      then 0 else 1/(1-1/(q:ℝ))^4
    |(∑ p ∈ range N, ∏ q ∈ s, f q (p%q)) - (N:ℝ)*partialConstant n| ≤
      (primorial n:ℝ)*partialConstant n := by
  intro s f
  have hs (q) (hq : q ∈ s) : Nat.Prime q := (mem_filter.mp hq).2
  have hp : 0 < primorial n := prod_pos (s:=s) fun q h => (hs q h).pos
  apply discrepancy (fun p => ∏ q ∈ s, f q (p%q)) hp _ _ _ N
  · intro p
    refine prod_nonneg fun q _ => ?_
    unfold f
    split <;> positivity
  · intro p
    refine prod_congr rfl fun q hq => congrArg (f q) ?_
    have h : q ∣ primorial n := dvd_prod_of_mem (fun i => i) hq
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod]
  · change (∑ p ∈ range (∏ q ∈ s, q), ∏ q ∈ s, f q (p%q)) =
      (↑(∏ q ∈ s, q):ℝ) * partialConstant n
    rw [full_period s hs f,Nat.cast_prod]
    unfold partialConstant
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun q hq => local_weight (hs q hq)

private lemma four_bad {q : ℕ} (hq : q.Prime) (h : 5 ≤ q) :
    4 ≤ forbiddenCount q := by
  obtain ⟨u,hu⟩ := hq.odd_of_ne_two (by omega)
  let S := ({0,2*u-1,u,u-1} : Finset ℕ)
  have hs : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp;omega),
      card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_singleton]
  rw [← hs]
  apply card_le_card
  intro r hr
  simp only [S,mem_insert,mem_singleton] at hr
  rw [mem_filter,mem_range]
  constructor
  · omega
  · rcases hr with rfl|rfl|rfl|rfl
    · exact Or.inl (Nat.zero_mod _)
    · exact Or.inr (Or.inl (by rw [show 2*u-1+2 = q by omega,Nat.mod_self]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hu,Nat.mod_self])))
    · exact Or.inr (Or.inr (Or.inr (by rw [show 2*(u-1)+3 = q by omega,Nat.mod_self])))

private lemma small_local {q : ℕ} (hq : q.Prime) (h : 5 ≤ q) :
    0 ≤ (1-(forbiddenCount q:ℝ)/q)/(1-1/(q:ℝ))^4 ∧
    (1-(forbiddenCount q:ℝ)/q)/(1-1/(q:ℝ))^4 ≤ 1 := by
  have hp : (5:ℝ) ≤ q := by exact_mod_cast h
  have hp0 : (0:ℝ) < q := by linarith
  have hf : (4:ℝ) ≤ forbiddenCount q := by exact_mod_cast four_bad hq h
  have hf' : (forbiddenCount q:ℝ) ≤ q := by
    exact_mod_cast (show forbiddenCount q ≤ q from (card_filter_le _ _).trans_eq (card_range _))
  have ht : 0 < 1-1/(q:ℝ) := by rw [sub_pos,div_lt_iff₀ hp0];linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa only [one_mul] using hf'))) (by positivity)
  · rw [div_le_iff₀ (by positivity),one_mul]
    have hl : 4/(q:ℝ) ≤ (forbiddenCount q:ℝ)/q := by gcongr
    have ha : 0 ≤ (1/(q:ℝ))^2*((1/(q:ℝ)-2)^2+2) := by positivity
    simp only [div_eq_mul_inv] at ha hl ⊢
    linarith

private lemma constant_bound {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ partialConstant n ∧ partialConstant n ≤ 27/2 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have hs : ((range (4+1)).filter Nat.Prime) = {2,3} := by decide
    have ht : forbiddenCount 2 = 1 := by decide
    have hu : forbiddenCount 3 = 2 := by decide
    unfold partialConstant
    rw [hs]
    norm_num [ht,hu]
  | succ n hn ih =>
    unfold partialConstant at ih ⊢
    rw [range_add_one,filter_insert]
    by_cases hp : Nat.Prime (n+1)
    · rw [if_pos hp,prod_insert (by simp)]
      obtain ⟨a,b⟩ := small_local hp (by omega)
      exact ⟨mul_nonneg a ih.1,(mul_le_of_le_one_left ih.1 b).trans ih.2⟩
    · rw [if_neg hp]
      exact ih

private lemma sieve_limit :
    let w (n p : ℕ) :=
      let s := (range (n+1)).filter Nat.Prime
      let f (q r : ℕ) : ℝ := if r % q = 0 ∨ (r + 2) % q = 0 ∨ (2*r + 1) % q = 0 ∨ (2*r + 3) % q = 0
        then 0 else 1/(1-1/(q:ℝ))^4
      ∏ q ∈ s, f q (p%q)
    Tendsto (fun n => ((∑ p ∈ range (10^n), w n p)/(10:ℝ)^n - partialConstant n))
      atTop (𝓝 0) := by
  intro w
  have ht : Tendsto (fun n : ℕ => ((4:ℝ)/10)^n*(27/2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/10)
      (by norm_num : (4:ℝ)/10 < 1)).mul_const (27/2)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨a,b⟩ := constant_bound hn
  have h := sieve_discrepancy n (10^n)
  change |(∑ p ∈ range (10^n), w n p) - (↑(10^n:ℕ):ℝ)*partialConstant n| ≤ _ at h
  push_cast at h
  have hp : (primorial n:ℝ) ≤ 4^n := by exact_mod_cast primorial_le_four_pow n
  rw [Real.norm_eq_abs,div_sub' (by positivity : (10:ℝ)^n ≠ 0),
    abs_div,abs_of_pos (by positivity : (0:ℝ)<10^n),div_pow,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact h.trans (mul_le_mul hp b a (by positivity))

open ArithmeticFunction Real

private lemma weight_facts (m : ℕ) :
    let g := vonMangoldt m / Real.log m
    0 ≤ g ∧ g ≤ 1 ∧ g * Real.log 2 ≤ vonMangoldt m ∧ (m.Prime → g = 1) := by
  intro g
  by_cases h : 2 ≤ m
  · have hm : (2:ℝ) ≤ m := by exact_mod_cast h
    have hp := Real.log_pos (by linarith : (1:ℝ) < m)
    have h0 : 0 ≤ g := div_nonneg vonMangoldt_nonneg hp.le
    have h1 : g * Real.log m = vonMangoldt m := div_mul_cancel₀ _ hp.ne'
    refine ⟨h0,(div_le_iff₀ hp).mpr (by simpa using (vonMangoldt_le_log (n:=m))),?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hm) h0).trans_eq h1
    · intro hh
      unfold g
      rw [vonMangoldt_apply_prime hh,div_self hp.ne']
  · unfold g
    interval_cases m <;> norm_num

private lemma weight_error (a b c d : ℕ) :
    let g (m : ℕ) := vonMangoldt m / Real.log m
    let e (m : ℕ) := if m.Prime then (0:ℝ) else vonMangoldt m
    |g a*g b*g c*g d - (if a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime then 1 else 0)| ≤
       (e a + e b + e c + e d) / Real.log 2 := by
  intro g e
  have lo (m) : 0 ≤ g m := (weight_facts m).1
  have hi (m) : g m ≤ 1 := (weight_facts m).2.1
  have he (m) : 0 ≤ e m := by unfold e; split; exact le_rfl; exact vonMangoldt_nonneg
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have small (i j k l : ℕ) (h : ¬i.Prime) :
      g i*g j*g k*g l * Real.log 2 ≤ e i := by
    have h₁ : g i*g j*g k*g l ≤ g i := by
      calc
        _ ≤ g i*1*1*1 := by gcongr <;> first | exact lo _ | exact hi _
        _ = _ := by ring
    rw [show e i = vonMangoldt i from if_neg h]
    exact (mul_le_mul_of_nonneg_right h₁ hp.le).trans (weight_facts i).2.2.1
  by_cases h : a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime
  · rw [if_pos h]
    obtain ⟨ha,hb,hc,hd⟩ := h
    have one (m) (h : Nat.Prime m) : g m = 1 := (weight_facts m).2.2.2 h
    rw [one _ ha,one _ hb,one _ hc,one _ hd]
    norm_num
    exact div_nonneg (by linarith [he a,he b,he c,he d]) hp.le
  rw [if_neg h,sub_zero,abs_of_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (lo a) (lo b)) (lo c)) (lo d)),le_div_iff₀ hp]
  rw [not_and_or,not_and_or,not_and_or] at h
  rcases h with h|h|h|h
  · linarith [small a b c d h,he b,he c,he d]
  · linarith [small b a c d h,he a,he c,he d]
  · linarith [small c a b d h,he a,he b,he d]
  · linarith [small d a b c h,he a,he b,he c]

private lemma one_column (n : ℕ) (f : ℕ → ℕ) (hi : Function.Injective f)
    (hb : ∀ i < 10^n, f i ≤ 10^(n+1)) :
    let e (m : ℕ) := if m.Prime then (0:ℝ) else vonMangoldt m
    (∑ i ∈ range (10^n), e (f i)) ≤ 2 * √((10:ℝ)^(n+1)) * Real.log (10^(n+1)) := by
  intro e
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ 10^(n+1) from one_le_pow₀ (by norm_num))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at h
  have hfl : ⌊(10:ℝ)^(n+1)⌋₊ = 10^(n+1) := by
    simpa using Nat.floor_natCast (R:=ℝ) (10^(n+1))
  rw [hfl,sum_filter] at h
  have h0 : (∑ i ∈ Ioc 0 (10^(n+1)), e i) ≤ 2 * √((10:ℝ)^(n+1)) * Real.log (10^(n+1)) := by
    simpa only [e,ite_not] using h
  rw [← sum_image (f:=e) (g:=f) hi.injOn]
  have hzero : e 0 = 0 := by simp [e]
  rw [← add_zero (∑ i ∈ Ioc 0 (10^(n+1)), e i),← hzero,add_comm,
      ← sum_insert (by simp : 0 ∉ Ioc 0 (10^(n+1) : ℕ))] at h0
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h0
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [mem_insert,mem_Ioc]
    have := hb i (mem_range.mp hi)
    omega
  · intro x _ _
    unfold e
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

private lemma chain_error (n : ℕ) :
    let g (m : ℕ) := vonMangoldt m / Real.log m
    |(∑ p ∈ range (10^n), g p * g (p+2) * g (2*p+1) * g (2*p+3)) - (count n:ℝ)| ≤
       8 * √((10:ℝ)^(n+1)) * Real.log (10^(n+1)) / Real.log 2 := by
  intro g
  let A (p : ℕ) := p.Prime ∧ (p+2).Prime ∧ (2*p+1).Prime ∧ (2*p+3).Prime
  let : DecidablePred A := fun p => by unfold A;infer_instance
  have hc : (count n:ℝ) = ∑ p ∈ range (10^n), if A p then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hc,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (p : ℕ) := weight_error p (p+2) (2*p+1) (2*p+3)
  refine (sum_le_sum (s := range (10^n)) (fun p _ => he p)).trans ?_
  rw [← sum_div,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  have hb : 0 < 10^n := by positivity
  have a := one_column n id Function.injective_id (by
    intro i hi
    rw [pow_succ]
    change i ≤ _
    omega)
  have b := one_column n (fun i => i+2) (by intro i j h;dsimp at h;omega)
    (by intro i hi;rw [pow_succ];omega)
  have c := one_column n (fun i => 2*i+1) (by intro i j h;dsimp at h;omega)
    (by intro i hi;rw [pow_succ];omega)
  have d := one_column n (fun i => 2*i+3) (by intro i j h;dsimp at h;omega)
    (by intro i hi;rw [pow_succ];omega)
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  exact (add_le_add (add_le_add (add_le_add a b) c) d).trans_eq (by ring)

private lemma normalize_error :
    Tendsto (fun n : ℕ =>
      (8 * √((10:ℝ)^(n+1)) * Real.log (10^(n+1)) / Real.log 2) *
        Real.log (10^n)^4 / 10^n) atTop (𝓝 0) := by
  have h1 : √(10:ℝ)/10 < 1 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
    nlinarith
  have a := tendsto_pow_const_mul_const_pow_of_lt_one 5 (by positivity) h1
  have b := tendsto_pow_const_mul_const_pow_of_lt_one 4 (by positivity) h1
  let C := 8 * √(10:ℝ) * Real.log 10 ^ 5 / Real.log 2
  have h := (a.add b).const_mul C
  rw [zero_add,mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hs : √((10:ℝ)^(n+1)) = (√10)^(n+1) := by
    rw [← Real.sqrt_sq (show 0 ≤ (√(10:ℝ))^(n+1) by positivity)]
    rw [← pow_mul,mul_comm (n+1),pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  dsimp only [C]
  rw [hs,Real.log_pow,Real.log_pow,pow_succ (√10),div_pow]
  push_cast
  ring

private lemma weight_limit :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    Tendsto (fun n => (∑ p ∈ range (10^n), a n p * a n (p+2) * a n (2*p+1) * a n (2*p+3))
        / (10:ℝ)^n - (count n:ℝ)/estimate 1 n) atTop (𝓝 0) := by
  intro a
  apply squeeze_zero_norm' _ normalize_error
  filter_upwards with n
  let g (m : ℕ) := vonMangoldt m / Real.log m
  let L := Real.log (10^n)
  let S := ∑ p ∈ range (10^n), g p * g (p+2) * g (2*p+1) * g (2*p+3)
  have he : (∑ p ∈ range (10^n), a n p * a n (p+2) * a n (2*p+1) * a n (2*p+3))
      / (10:ℝ)^n - (count n:ℝ)/estimate 1 n =
      (S - (count n:ℝ))*L^4/10^n := by
    have hsum : (∑ p ∈ range (10^n), a n p * a n (p+2) * a n (2*p+1) * a n (2*p+3)) =
        S*L^4 := by
      unfold S
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp [a,g,L]
      ring
    rw [hsum,estimate,one_mul,div_div_eq_mul_div]
    unfold L
    ring
  rw [he,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ L^4),
    abs_of_pos (by positivity : (0:ℝ) < 10^n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (chain_error n)
    (by positivity : 0 ≤ L^4)) (by positivity)

-- Vaughan splitting. The two weights on the right have different support.
-- The proof-library index also lists vaughan_identity in the historical file
-- proofs/oeis-a214016.R1.H1.R1.H1.R1.H2.R1.H2.lean at line 1133.
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a214016.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- Here we group the two short sums and derive the identity locally.
private lemma split_weight (U : ℕ) :
    let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ U then f d else 0, by simp⟩
    let m := cut (moebius : ArithmeticFunction ℝ)
    let l := cut vonMangoldt
    let z := (zeta : ArithmeticFunction ℝ)
    vonMangoldt = l + (m * ArithmeticFunction.log - (m*l)*z) +
      ((moebius : ArithmeticFunction ℝ) - m) * ((vonMangoldt-l)*z) := by
  intro cut m l z
  have hi : (moebius : ArithmeticFunction ℝ)*z = 1 := coe_moebius_mul_coe_zeta
  have hh : ArithmeticFunction.log = vonMangoldt*z := vonMangoldt_mul_zeta.symm
  rw [hh]
  calc
    _ = l + (vonMangoldt-l)*((moebius : ArithmeticFunction ℝ)*z) := by rw [hi];ring
    _ = _ := by ring

private lemma conv_divs (f g : ArithmeticFunction ℝ) (y : ℕ) :
    (f*g) y = ∑ d ∈ y.divisors, f d * g (y/d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun i j => f i * g j)

private lemma short_eval (U : ℕ) :
    let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ U then f d else 0, by simp⟩
    let m := cut (moebius : ArithmeticFunction ℝ)
    let l := cut vonMangoldt
    let z := (zeta : ArithmeticFunction ℝ)
    let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
      (moebius b:ℝ) * vonMangoldt (d/b)
    let I (y : ℕ) := (∑ d ∈ y.divisors with d ≤ U,
        (moebius d:ℝ)*Real.log (↑(y/d:ℕ):ℝ)) - ∑ d ∈ y.divisors with d ≤ U^2, c d
    ∀ y, (m * ArithmeticFunction.log - (m*l)*z) y = I y := by
  intro cut m l z c I y
  have hcoef (d : ℕ) : (m*l) d = c d := by
    rw [conv_divs]
    unfold c
    rw [sum_filter]
    refine sum_congr rfl fun b hb => ?_
    change (if b ≤ U then (moebius b:ℝ) else 0) *
      (if d/b ≤ U then vonMangoldt (d/b) else 0) = _
    by_cases h₁ : b ≤ U <;> by_cases h₂ : d/b ≤ U <;> simp [h₁,h₂]
  have hzero (d : ℕ) (h : U^2 < d) : c d = 0 := by
    apply sum_eq_zero
    intro b hb
    obtain ⟨hb,hb',he⟩ := mem_filter.mp hb
    have hd := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
    have := Nat.mul_le_mul hb' he
    rw [hd,← pow_two] at this
    omega
  change (m * ArithmeticFunction.log) y - (m*l*z) y = _
  rw [conv_divs,mul_comm (m*l)]
  unfold z I
  rw [coe_zeta_mul_apply,sum_filter,sum_filter]
  congr 1
  · apply sum_congr rfl
    intro d hd
    rw [ArithmeticFunction.log_apply]
    change (if d ≤ U then (moebius d:ℝ) else 0) * _ = _
    by_cases h : d ≤ U <;> simp [h]
  · refine sum_congr rfl fun d hd => ?_
    rw [hcoef]
    split
    · rfl
    · exact hzero d (by omega)

private lemma long_eval (U : ℕ) :
    let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ U then f d else 0, by simp⟩
    let m := cut (moebius : ArithmeticFunction ℝ)
    let l := cut vonMangoldt
    let z := (zeta : ArithmeticFunction ℝ)
    let J (y : ℕ) := ∑ d ∈ y.divisors with U < d ∧ U < y/d,
      (moebius d:ℝ) * ∑ b ∈ (y/d).divisors with U < b, vonMangoldt b
    ∀ y, (((moebius : ArithmeticFunction ℝ)-m)*((vonMangoldt-l)*z)) y = J y := by
  intro cut m l z J y
  have aux (r : ℕ) : ((vonMangoldt-l)*z) r =
      ∑ b ∈ r.divisors with U < b, vonMangoldt b := by
    rw [mul_comm]
    unfold z
    rw [coe_zeta_mul_apply,sum_filter]
    refine sum_congr rfl fun b hb => ?_
    change vonMangoldt b - (if b ≤ U then vonMangoldt b else 0) = _
    by_cases h : b ≤ U
    · rw [if_pos h,if_neg (by omega),sub_self]
    · rw [if_neg h,if_pos (by omega),sub_zero]
  have low (r : ℕ) (h : r ≤ U) : ((vonMangoldt-l)*z) r = 0 := by
    rw [aux]
    apply sum_eq_zero
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hb).2)
      (Nat.mem_divisors.mp hb).1
    omega
  rw [conv_divs]
  unfold J
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  change ((moebius d:ℝ) - (if d ≤ U then (moebius d:ℝ) else 0)) * _ = _
  by_cases h : d ≤ U
  · rw [if_pos h,sub_self,zero_mul,if_neg (by omega)]
  rw [if_neg h,sub_zero]
  by_cases ht : y/d ≤ U
  · rw [low _ ht,mul_zero,if_neg (by omega)]
  · rw [if_pos (by omega),aux]

private lemma decomposition (U y : ℕ) :
    let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
      (moebius b:ℝ) * vonMangoldt (d/b)
    let I (y : ℕ) := (∑ d ∈ y.divisors with d ≤ U,
        (moebius d:ℝ)*Real.log (↑(y/d:ℕ):ℝ)) - ∑ d ∈ y.divisors with d ≤ U^2, c d
    let J (y : ℕ) := ∑ d ∈ y.divisors with U < d ∧ U < y/d,
      (moebius d:ℝ) * ∑ b ∈ (y/d).divisors with U < b, vonMangoldt b
    vonMangoldt y = (if y ≤ U then vonMangoldt y else 0) + I y + J y := by
  intro c I J
  let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then f d else 0, by simp⟩
  let m := cut (moebius : ArithmeticFunction ℝ)
  let l := cut vonMangoldt
  let z := (zeta : ArithmeticFunction ℝ)
  let s := m * ArithmeticFunction.log - (m*l)*z
  let t := ((moebius : ArithmeticFunction ℝ)-m)*((vonMangoldt-l)*z)
  have h : vonMangoldt = l + s + t := split_weight U
  have hs : s y = I y := short_eval U y
  have ht : t y = J y := long_eval U y
  exact (congrArg (fun f : ArithmeticFunction ℝ => f y) h).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hs) ht)

private lemma wheel_bound (x : ℕ) :
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    ∀ n, 1 ≤ n → 0 ≤ w n x ∧ w n x ≤ (n:ℝ) := by
  intro w n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ((range (1+1)).filter Nat.Prime) = ∅ := by decide
    simp [w,h]
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    unfold w
    rw [range_add_one,filter_insert]
    by_cases hp : Nat.Prime (n+1)
    · rw [if_pos hp,prod_insert (by simp)]
      by_cases hz : x%(n+1)=0
      · rw [if_pos hz,zero_mul]
        exact ⟨le_rfl,by positivity⟩
      rw [if_neg hz]
      have ht : 1/(1-1/(↑(n+1:ℕ):ℝ)) = ((n:ℝ)+1)/n := by
        push_cast
        have ht : 0 < 1-1/((n:ℝ)+1) := by
          rw [sub_pos,div_lt_iff₀ (by positivity)]
          linarith
        rw [div_eq_div_iff ht.ne' hn0.ne']
        field_simp
        ring
      rw [ht,Nat.cast_add,Nat.cast_one]
      refine ⟨mul_nonneg (by positivity) ih.1,?_⟩
      exact (mul_le_mul_of_nonneg_left ih.2 (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)/n)).trans_eq
        (div_mul_cancel₀ _ hn0.ne')
    · rw [if_neg hp]
      exact ⟨ih.1,ih.2.trans (by push_cast;linarith)⟩

private lemma weights_eq :
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    ∀ n p,
      w n p * w n (p+2) * (w n (2*p+1) * w n (2*p+3)) =
      (let s := (range (n+1)).filter Nat.Prime
       let f (q r : ℕ) : ℝ := if r % q = 0 ∨ (r + 2) % q = 0 ∨ (2*r + 1) % q = 0 ∨ (2*r + 3) % q = 0
         then 0 else 1/(1-1/(q:ℝ))^4
       ∏ q ∈ s, f q (p%q)) := by
  intro w n p
  dsimp only [w]
  rw [← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  have h : p % q ≡ p [MOD q] := Nat.mod_mod p q
  have a : (p%q + 2)%q = (p+2)%q := h.add_right 2
  have b : (2*(p%q)+1)%q = (2*p+1)%q := (h.mul_left 2).add_right 1
  have c : (2*(p%q)+3)%q = (2*p+3)%q := (h.mul_left 2).add_right 3
  rw [a,b,c,Nat.mod_mod]
  by_cases h₁ : p%q = 0
  · simp [h₁]
  by_cases h₂ : (p+2)%q = 0
  · simp [h₂]
  by_cases h₃ : (2*p+1)%q = 0
  · simp [h₃]
  by_cases h₄ : (2*p+3)%q = 0
  · simp [h₄]
  simp only [h₁,h₂,h₃,h₄,if_false,false_or,one_div,← inv_pow]
  ring

private lemma pair_bound :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    ∀ n : ℕ, 1 ≤ n → ∀ p r : ℕ,
      |(F n p-W n p)*F n r| ≤ 2*((n:ℝ)*(1+Real.log 10))^4 := by
  intro a w F W n hn p r
  let B := (n:ℝ)*(1+Real.log 10)
  have hl : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hB : 0 ≤ B := by unfold B;positivity
  have hb (x) : |a n x| ≤ B := by
    obtain ⟨hg,hg',_⟩ := weight_facts x
    unfold a
    rw [Real.log_pow,abs_of_nonneg (mul_nonneg hg (mul_nonneg hn' hl))]
    exact (mul_le_of_le_one_left (mul_nonneg hn' hl) hg').trans
      (mul_le_mul_of_nonneg_left (by linarith) hn')
  have hw (x) : |w n x| ≤ B := by
    obtain ⟨hl',hu'⟩ := wheel_bound x n hn
    rw [abs_of_nonneg hl']
    exact hu'.trans (le_mul_of_one_le_right hn' (by linarith))
  have hf (x) : |F n x| ≤ B^2 := by
    unfold F
    rw [abs_mul,sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hB
  have hw' : |W n p| ≤ B^2 := by
    unfold W
    rw [abs_mul,sq]
    exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hB
  rw [abs_mul]
  refine (mul_le_mul ((abs_sub _ _).trans (add_le_add (hf p) hw')) (hf r)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold B
  ring

private lemma cutoff_limit :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    Tendsto (fun n : ℕ => (∑ p ∈ range (10^n),
        if 2*p+1 ≤ 2^n then (F n p-W n p)*F n (2*p+1) else 0) / (10:ℝ)^n)
      atTop (𝓝 0) := by
  intro a w F W
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 2/10)
    (by norm_num : (2:ℝ)/10 < 1)).const_mul (2*(1+Real.log 10)^4)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := (range (10^n)).filter fun p => 2*p+1 ≤ 2^n
  have hc : S.card ≤ 2^n := by
    apply le_trans _ (card_range _).le
    apply card_le_card
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have hs : (S.card:ℝ) ≤ 2^n := by exact_mod_cast hc
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<10^n),← sum_filter]
  have hb (p : ℕ) (_ : p ∈ S) := pair_bound n hn p (2*p+1)
  have hsum := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hsum
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (hsum.trans (mul_le_mul_of_nonneg_right hs (by positivity)))) (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

private lemma factor_chain :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    let I (n y : ℕ) :=
      let U := 2^n
      let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
        (moebius b:ℝ) * vonMangoldt (d/b)
      (∑ d ∈ y.divisors with d ≤ U,
        (moebius d:ℝ)*Real.log (↑(y/d:ℕ):ℝ)) - ∑ d ∈ y.divisors with d ≤ U^2, c d
    let J (n y : ℕ) :=
      let U := 2^n
      ∑ d ∈ y.divisors with U < d ∧ U < y/d,
        (moebius d:ℝ) * ∑ b ∈ (y/d).divisors with U < b, vonMangoldt b
    ∀ n p, F n p * F n (2*p+1) =
      W n p * W n (2*p+1) + W n p * (F n (2*p+1)-W n (2*p+1)) +
      D n p * I n (2*p+1) + D n p * J n (2*p+1) +
      (if 2*p+1 ≤ 2^n then (F n p-W n p)*F n (2*p+1) else 0) := by
  intro a w F W D I J n p
  let y := 2*p+1
  have dec : vonMangoldt y = (if y ≤ 2^n then vonMangoldt y else 0) +
      I n y + J n y := decomposition (2^n) y
  have hs : D n p * vonMangoldt y = (F n p-W n p)*F n y := by
    change ((F n p-W n p)*a n (y+2)*Real.log (10^n)/Real.log y) * vonMangoldt y =
      (F n p-W n p)* (vonMangoldt y / Real.log y * Real.log (10^n) * a n (y+2))
    ring
  have hx := congrArg (D n p * ·) dec
  rw [mul_add,mul_add,mul_ite,mul_zero,hs] at hx
  change F n p * F n y =
      W n p * W n y + W n p * (F n y-W n y) +
      D n p * I n y + D n p * J n y +
      (if y ≤ 2^n then (F n p-W n p)*F n y else 0)
  linear_combination hx

private lemma local_pair_limit :
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let W (n p : ℕ) := w n p * w n (p+2)
    Tendsto (fun n => (∑ p ∈ range (10^n), W n p * W n (2*p+1)) / (10:ℝ)^n -
        partialConstant n) atTop (𝓝 0) := by
  intro w W
  refine sieve_limit.congr' (Eventually.of_forall fun n => ?_)
  refine congrArg (fun u : ℝ => u / (10:ℝ)^n - partialConstant n) ?_
  exact sum_congr rfl fun p _ => (weights_eq n p).symm

private lemma actual_pair_limit :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let F (n p : ℕ) := a n p * a n (p+2)
    Tendsto (fun n => (∑ p ∈ range (10^n), F n p * F n (2*p+1)) / (10:ℝ)^n -
        (count n:ℝ)/estimate 1 n) atTop (𝓝 0) := by
  intro a F
  refine weight_limit.congr' (Eventually.of_forall fun n => ?_)
  refine congrArg (fun u : ℝ => u / (10:ℝ)^n - (count n:ℝ)/estimate 1 n) ?_
  apply sum_congr rfl
  intro p _
  exact mul_assoc (a n p * a n (p+2)) (a n (2*p+1)) (a n (2*p+3))

private lemma hyperbola (X U : ℕ) (D M H : ℕ → ℝ) :
    (∑ p ∈ range X, D p * ∑ d ∈ (2*p+1).divisors with U < d ∧ U < (2*p+1)/d,
      M d * H ((2*p+1)/d)) =
    ∑ v ∈ Ioc U (2*X/(U+1)), H v *
      ∑ d ∈ Ioc U (2*X/v) with d*v % 2 = 1, M d * D (d*v/2) := by
  let s (p : ℕ) := (2*p+1).divisors.filter fun d => U < d ∧ U < (2*p+1)/d
  let t (v : ℕ) := (Ioc U (2*X/v)).filter fun d => d*v % 2 = 1
  simp_rw [Finset.mul_sum]
  rw [sum_sigma' (σ := fun _ => ℕ) (range X) s
        (fun p d => D p * (M d * H ((2*p+1)/d))),
      sum_sigma' (σ := fun _ => ℕ) (Ioc U (2*X/(U+1))) t
        (fun v d => H v * (M d * D (d*v/2)))]
  refine sum_nbij' (fun a => ⟨(2*a.1+1)/a.2,a.2⟩) (fun b => ⟨b.2*b.1/2,b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p,d⟩ hp
    simp only [mem_sigma,s,mem_filter,mem_range,Nat.mem_divisors] at hp
    obtain ⟨hp,⟨hd,_⟩,hua,hub⟩ := hp
    have hmul := Nat.mul_div_cancel' hd
    have hb : d*((2*p+1)/d) ≤ 2*X := by omega
    simp only [mem_sigma,t,mem_Ioc,mem_filter]
    refine ⟨⟨hub,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,⟨hua,
      (Nat.le_div_iff_mul_le (by omega)).mpr hb⟩,?_⟩
    · rw [mul_comm]
      exact (Nat.mul_le_mul_right _ hua).trans hb
    · omega
  · rintro ⟨v,d⟩ hv
    simp only [mem_sigma,t,mem_Ioc,mem_filter] at hv
    obtain ⟨⟨hv,_⟩,⟨hd,hb⟩,ho⟩ := hv
    have hl := (Nat.le_div_iff_mul_le (by omega : 0 < v)).mp hb
    have he : 2*(d*v/2)+1 = d*v := by omega
    simp only [mem_sigma,s,mem_filter,mem_range,Nat.mem_divisors,he]
    refine ⟨by omega,⟨dvd_mul_right _ _,by omega⟩,hd,?_⟩
    rwa [Nat.mul_div_cancel_left v (by omega : 0 < d)]
  · rintro ⟨p,d⟩ hp
    have hd : d ∣ 2*p+1 := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    refine Sigma.ext ?_ (by rfl)
    change d*((2*p+1)/d)/2 = p
    rw [Nat.mul_div_cancel' hd]
    omega
  · rintro ⟨v,d⟩ hv
    simp only [mem_sigma,t,mem_Ioc,mem_filter] at hv
    obtain ⟨_,⟨hd,_⟩,ho⟩ := hv
    refine Sigma.ext ?_ (by rfl)
    change (2*(d*v/2)+1)/d = v
    rw [show 2*(d*v/2)+1=d*v by omega,Nat.mul_div_cancel_left v (by omega : 0 < d)]
  · rintro ⟨p,d⟩ hp
    have hd : d ∣ 2*p+1 := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    dsimp only
    rw [show d*((2*p+1)/d)/2=p by rw [Nat.mul_div_cancel' hd];omega]
    ring

private lemma switch_div (X K : ℕ) (D : ℕ → ℝ) (G : ℕ → ℕ → ℝ) :
    (∑ p ∈ range X, D p * ∑ d ∈ (2*p+1).divisors with d ≤ K, G d p) =
    ∑ d ∈ Icc 1 K, ∑ p ∈ range X with d ∣ 2*p+1, D p * G d p := by
  simp_rw [Finset.mul_sum,sum_filter]
  rw [sum_comm (s := Icc 1 K)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Icc]
  constructor
  · rintro ⟨⟨hd,_⟩,hK⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hK⟩,hd⟩
  · rintro ⟨⟨_,hK⟩,hd⟩
    exact ⟨⟨hd,by omega⟩,hK⟩

private lemma progressions (D : ℕ → ℕ → ℝ) (n : ℕ) :
    let I (n y : ℕ) :=
      let U := 2^n
      let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
        (moebius b:ℝ) * vonMangoldt (d/b)
      (∑ d ∈ y.divisors with d ≤ U,
        (moebius d:ℝ)*Real.log (↑(y/d:ℕ):ℝ)) - ∑ d ∈ y.divisors with d ≤ U^2, c d
    (∑ p ∈ range (10^n), D n p * I n (2*p+1)) = (
      let U := 2^n
      let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
        (moebius b:ℝ) * vonMangoldt (d/b)
      (∑ d ∈ Icc 1 U, (moebius d:ℝ) *
        ∑ p ∈ range (10^n) with d ∣ 2*p+1, D n p * Real.log (↑((2*p+1)/d:ℕ):ℝ)) -
      ∑ d ∈ Icc 1 (U^2), c d * ∑ p ∈ range (10^n) with d ∣ 2*p+1, D n p) := by
  intro I
  let U := 2^n
  let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
    (moebius b:ℝ) * vonMangoldt (d/b)
  let G (d p : ℕ) := (moebius d:ℝ)*Real.log (↑((2*p+1)/d:ℕ):ℝ)
  change (∑ p ∈ range (10^n), D n p *
    ((∑ d ∈ (2*p+1).divisors with d ≤ U, G d p) -
      ∑ d ∈ (2*p+1).divisors with d ≤ U^2, c d)) = _
  simp_rw [mul_sub,sum_sub_distrib]
  rw [switch_div (10^n) U (D n) G,switch_div (10^n) (U^2) (D n) (fun d _ => c d)]
  congr 1
  · refine sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  · refine sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => mul_comm _ _

private lemma bilinear (D : ℕ → ℕ → ℝ) (n : ℕ) :
    let J (n y : ℕ) :=
      let U := 2^n
      ∑ d ∈ y.divisors with U < d ∧ U < y/d,
        (moebius d:ℝ) * ∑ b ∈ (y/d).divisors with U < b, vonMangoldt b
    (∑ p ∈ range (10^n), D n p * J n (2*p+1)) = (
      let U := 2^n
      let B (v : ℕ) := ∑ b ∈ v.divisors with U < b, vonMangoldt b
      ∑ v ∈ Ioc U (2*10^n/(U+1)), B v *
        ∑ d ∈ Ioc U (2*10^n/v) with d*v % 2 = 1, (moebius d:ℝ) * D n (d*v/2)) := by
  intro J
  exact hyperbola (10^n) (2^n) (D n) (fun d => (moebius d:ℝ))
    (fun v => ∑ b ∈ v.divisors with 2^n < b, vonMangoldt b)

private lemma entry_bound :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    let t (n v d : ℕ) := (∑ b ∈ v.divisors with 2^n < b, vonMangoldt b) *
      ((moebius d:ℝ)*D n (d*v/2))
    ∀ n v d : ℕ, 1 ≤ n → 0 < v → 0 < d → d*v % 2 = 1 →
      |t n v d| ≤ 2*((n:ℝ)*(1+Real.log 10))^4 := by
  intro a w F W D t n v d hn hv hd ho
  let p := d*v/2
  let B := (n:ℝ)*(1+Real.log 10)
  have hl : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hB : 0 ≤ B := by unfold B;positivity
  have hb (x) : |a n x| ≤ B := by
    obtain ⟨hg,hg',_⟩ := weight_facts x
    unfold a
    rw [Real.log_pow,abs_of_nonneg (mul_nonneg hg (mul_nonneg hn' hl))]
    exact (mul_le_of_le_one_left (mul_nonneg hn' hl) hg').trans
      (mul_le_mul_of_nonneg_left (by linarith) hn')
  have hw (x) : |w n x| ≤ B := by
    obtain ⟨hl',hu'⟩ := wheel_bound x n hn
    rw [abs_of_nonneg hl']
    exact hu'.trans (le_mul_of_one_le_right hn' (by linarith))
  have hf (x) : |F n x| ≤ B^2 := by
    unfold F
    rw [abs_mul,sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hB
  have hw' : |W n p| ≤ B^2 := by
    unfold W
    rw [abs_mul,sq]
    exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hB
  let L := Real.log (↑(2*p+1:ℕ):ℝ)
  let V := ∑ b ∈ v.divisors with 2^n < b, vonMangoldt b
  have hV : 0 ≤ V := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have he : 2*p+1 = d*v := by unfold p;omega
  have hlo : V ≤ L := by
    have hlt : v ≤ 2*p+1 := he ▸ Nat.le_mul_of_pos_left v hd
    refine le_trans ?_ (Real.log_le_log (by positivity : 0 < (v:ℝ)) (by exact_mod_cast hlt))
    rw [← vonMangoldt_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
  have hB' : |V/L| ≤ 1 := by
    have hL := hV.trans hlo
    rw [abs_of_nonneg (div_nonneg hV hL)]
    rcases hL.eq_or_lt with hz|hz
    · rw [← hz,div_zero];norm_num
    exact (div_le_iff₀ hz).mpr (by simpa)
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  have hlog : |Real.log (10^n)| ≤ B := by
    rw [Real.log_pow,abs_of_nonneg (mul_nonneg hn' hl)]
    exact mul_le_mul_of_nonneg_left (by linarith) hn'
  have ht : t n v d = (V/L) * (moebius d:ℝ) * (F n p-W n p) *
      a n (2*p+3) * Real.log (10^n) := by
    dsimp only [t,D,p,V,L]
    ring
  rw [ht,abs_mul,abs_mul,abs_mul,abs_mul]
  have hp := (abs_sub (F n p) (W n p)).trans (add_le_add (hf p) hw')
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul hB' hm (abs_nonneg _) zero_le_one) hp (abs_nonneg _) (by norm_num))
      (hb _) (abs_nonneg _) (by positivity)) hlog (abs_nonneg _) (by positivity)) ?_
  change 1*1*(B^2+B^2)*B*B ≤ 2*B^4
  exact le_of_eq (by ring)

private lemma diag_bound (t : ℕ → ℕ → ℝ) {K : ℝ} {B U N : ℕ}
    (h : ∀ v ∈ Ioc U B, ∀ d ∈ Ioc U (N/v), d*v%2=1 → |t v d| ≤ K) :
    (∑ v ∈ Ioc U B, (v:ℝ) * ∑ d ∈ Ioc U (N/v) with d*v%2=1, (t v d)^2)
      ≤ (B:ℝ)*N*K^2 := by
  have aux (v : ℕ) (hv : v ∈ Ioc U B) :
      (v:ℝ) * (∑ d ∈ Ioc U (N/v) with d*v%2=1, (t v d)^2) ≤ (N:ℝ)*K^2 := by
    let S := (Ioc U (N/v)).filter fun d => d*v%2=1
    have hcard : v*S.card ≤ N := by
      have hh : S.card ≤ N/v := (card_filter_le _ _).trans
        ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))
      rw [mul_comm]
      exact (Nat.mul_le_mul_right v hh).trans (Nat.div_mul_le_self N v)
    have he (d : ℕ) (hd : d ∈ S) : t v d ^ 2 ≤ K^2 := by
      have hb := h v hv d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul] at hh
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg v : (0:ℝ) ≤ v)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have hh := sum_le_sum aux
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B U) (by positivity)) (sq_nonneg _))

private lemma cauchy_rows (A : ℕ → ℝ) {B U N : ℕ} (hb : B ≤ N) :
    (∑ v ∈ Ioc U B, A v)^2 ≤
      (1 + Real.log N)*∑ v ∈ Ioc U B, (v:ℝ)*(A v)^2 := by
  have hpos (v : ℕ) (hv : v ∈ Ioc U B) : (0:ℝ) < v := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1
  let f (v : ℕ) := (√(v:ℝ))⁻¹
  let g (v : ℕ) := √(v:ℝ)*A v
  have he : (∑ v ∈ Ioc U B, A v) = ∑ v ∈ Ioc U B, f v*g v := by
    refine sum_congr rfl fun v hv => ?_
    exact (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hpos v hv)).ne' (A v)).symm
  have hf : (∑ v ∈ Ioc U B, f v^2) ≤ 1 + Real.log N := by
    simp only [f,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hh
    · intro v hv
      exact mem_Icc.mpr ⟨le_trans (Nat.succ_le_succ (Nat.zero_le _))
        (mem_Ioc.mp hv).1, (mem_Ioc.mp hv).2.trans hb⟩
    · intros;positivity
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ f g).trans ?_
  simp only [g,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

private lemma diag_limit :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    let t (n v d : ℕ) := (∑ b ∈ v.divisors with 2^n < b, vonMangoldt b) *
      ((moebius d:ℝ)*D n (d*v/2))
    let diag (n : ℕ) := ∑ v ∈ Ioc (2^n:ℕ) (2*10^n/(2^n+1)),
      (v:ℝ) * ∑ d ∈ Ioc (2^n:ℕ) (2*10^n/v) with d*v%2=1, (t n v d)^2
    let sc (n : ℕ) := (1 + Real.log (↑(2*10^n:ℕ):ℝ)) / ((10:ℝ)^n)^2
    Tendsto (fun n => sc n * diag n) atTop (𝓝 0) := by
  intro a w F W D t diag sc
  have h₈ := tendsto_pow_const_mul_const_pow_of_lt_one 8 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have h₉ := tendsto_pow_const_mul_const_pow_of_lt_one 9 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  let C := 16*(1+Real.log 10)^8
  have hlim := ((h₈.const_mul (1+Real.log 2)).add (h₉.const_mul (Real.log 10))).const_mul C
  simp only [mul_zero,add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  let B : ℕ := 2*10^n/(2^n+1)
  let N : ℕ := 2*10^n
  have hB : (B:ℝ) ≤ (N:ℝ)/2^n := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show B*2^n ≤ N from (Nat.mul_le_mul_left B (Nat.le_succ _)).trans
      (Nat.div_mul_le_self N (2^n+1)))
  have hd : diag n ≤ (B:ℝ)*N*(2*((n:ℝ)*(1+Real.log 10))^4)^2 := by
    refine diag_bound (t n) (U:=2^n) ?_
    intro v hv d hd he
    exact entry_bound n v d hn (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1)
      (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1) he
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (by unfold N; positivity)))
  have hsc : 0 ≤ sc n := div_nonneg (add_nonneg zero_le_one hl) (sq_nonneg _)
  have hd0 : 0 ≤ diag n := by unfold diag;positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hsc hd0)]
  refine (mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (Nat.cast_nonneg N)) (sq_nonneg _))) hsc).trans_eq ?_
  dsimp only [sc,N,C]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,div_pow,one_pow]
  field_simp
  ring

-- A second route to the bilinear estimate, requiring only an upper
-- bound on correlations between distinct factors in each row.
lemma bilinear_of_dispersion :
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    let t (n v d : ℕ) := (∑ b ∈ v.divisors with 2^n < b, vonMangoldt b) *
      ((moebius d:ℝ)*D n (d*v/2))
    let diag (n : ℕ) := ∑ v ∈ Ioc (2^n:ℕ) (2*10^n/(2^n+1)),
      (v:ℝ) * ∑ d ∈ Ioc (2^n:ℕ) (2*10^n/v) with d*v%2=1, (t n v d)^2
    let sc (n : ℕ) := (1 + Real.log (↑(2*10^n:ℕ):ℝ)) / ((10:ℝ)^n)^2
    let row (n v : ℕ) := ∑ d ∈ Ioc (2^n:ℕ) (2*10^n/v) with d*v%2=1, t n v d
    let energy (n : ℕ) := ∑ v ∈ Ioc (2^n:ℕ) (2*10^n/(2^n+1)), (v:ℝ)*(row n v)^2
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, sc n * (energy n - diag n) ≤ ε) →
    Tendsto (fun n => (
      let U := 2^n
      let B (v : ℕ) := ∑ b ∈ v.divisors with U < b, vonMangoldt b
      ∑ v ∈ Ioc U (2*10^n/(U+1)), B v *
        ∑ d ∈ Ioc U (2*10^n/v) with d*v % 2 = 1, (moebius d:ℝ) * D n (d*v/2)) / (10:ℝ)^n)
      atTop (𝓝 0) := by
  intro a w F W D t diag sc row energy h
  have hh : Tendsto (fun n => (∑ v ∈ Ioc (2^n:ℕ) (2*10^n/(2^n+1)), row n v) /
      (10:ℝ)^n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have hdiag : Tendsto (fun n => sc n * diag n) atTop (𝓝 0) := diag_limit
    filter_upwards [h (ε^2/2) (by positivity),
      hdiag.eventually (gt_mem_nhds (by positivity : 0 < ε^2/2))] with n ho hd
    change sc n * diag n < ε^2/2 at hd
    let S := ∑ v ∈ Ioc (2^n:ℕ) (2*10^n/(2^n+1)), row n v
    have hcs : (S/(10:ℝ)^n)^2 ≤ sc n * energy n := by
      have h' := cauchy_rows (row n) (N:=2*10^n) (U:=2^n)
        (Nat.div_le_self _ (2^n+1))
      rw [div_pow]
      unfold sc energy
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h' (sq_nonneg _)
    rw [Real.dist_eq,sub_zero]
    change |S/(10:ℝ)^n| < ε
    have htotal : (S/(10:ℝ)^n)^2 < ε^2 := by linarith
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' htotal he.le)
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  refine congrArg (· / (10:ℝ)^n) (sum_congr rfl (fun v _ => ?_))
  exact (Finset.mul_sum (s := (Ioc (2^n:ℕ) (2*10^n/v)).filter (fun d => d*v%2=1))
    (f := fun d => (moebius d:ℝ)*D n (d*v/2))
    (∑ b ∈ v.divisors with 2^n < b, vonMangoldt b)).symm

-- The conditional mean of one pair against periodic weights on the other.
def H1 : Prop :=
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    Tendsto (fun n => (∑ p ∈ range (10^n), W n p * (F n (2*p+1)-W n (2*p+1))) /
        (10:ℝ)^n) atTop (𝓝 0)

-- Type I. The arithmetic coefficients are supported on divisors at most 4^n.
def H2 : Prop :=
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    Tendsto (fun n => (
      let U := 2^n
      let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
        (moebius b:ℝ) * vonMangoldt (d/b)
      (∑ d ∈ Icc 1 U, (moebius d:ℝ) *
        ∑ p ∈ range (10^n) with d ∣ 2*p+1, D n p * Real.log (↑((2*p+1)/d:ℕ):ℝ)) -
      ∑ d ∈ Icc 1 (U^2), c d * ∑ p ∈ range (10^n) with d ∣ 2*p+1, D n p) / (10:ℝ)^n)
      atTop (𝓝 0)

-- Type II. Only proper factorizations are tested, with both factors above 2^n.
def H3 : Prop :=
    let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
    let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
      if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
    let F (n p : ℕ) := a n p * a n (p+2)
    let W (n p : ℕ) := w n p * w n (p+2)
    let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
    Tendsto (fun n => (
      let U := 2^n
      let B (v : ℕ) := ∑ b ∈ v.divisors with U < b, vonMangoldt b
      ∑ v ∈ Ioc U (2*10^n/(U+1)), B v *
        ∑ d ∈ Ioc U (2*10^n/v) with d*v % 2 = 1, (moebius d:ℝ) * D n (d*v/2)) / (10:ℝ)^n)
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402173_R1.H2 := by
  intro h₁ h₂ h₃
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  let a (n m : ℕ) := vonMangoldt m / Real.log m * Real.log (10^n)
  let w (n x : ℕ) := ∏ q ∈ (range (n+1)).filter Nat.Prime,
    if x%q = 0 then (0:ℝ) else 1/(1-1/(q:ℝ))
  let F (n p : ℕ) := a n p * a n (p+2)
  let W (n p : ℕ) := w n p * w n (p+2)
  let D (n p : ℕ) := (F n p-W n p)*a n (2*p+3)*Real.log (10^n)/Real.log (↑(2*p+1:ℕ):ℝ)
  let I (n y : ℕ) :=
    let U := 2^n
    let c (d : ℕ) := ∑ b ∈ d.divisors with b ≤ U ∧ d/b ≤ U,
      (moebius b:ℝ) * vonMangoldt (d/b)
    (∑ d ∈ y.divisors with d ≤ U,
      (moebius d:ℝ)*Real.log (↑(y/d:ℕ):ℝ)) - ∑ d ∈ y.divisors with d ≤ U^2, c d
  let J (n y : ℕ) :=
    let U := 2^n
    ∑ d ∈ y.divisors with U < d ∧ U < y/d,
      (moebius d:ℝ) * ∑ b ∈ (y/d).divisors with U < b, vonMangoldt b
  have hI : Tendsto (fun n : ℕ => (∑ p ∈ range (10^n), D n p * I n (2*p+1)) / (10:ℝ)^n)
      atTop (𝓝 0) :=
    h₂.congr' (Eventually.of_forall fun n => congrArg (· / (10:ℝ)^n) (progressions D n).symm)
  have hJ : Tendsto (fun n : ℕ => (∑ p ∈ range (10^n), D n p * J n (2*p+1)) / (10:ℝ)^n)
      atTop (𝓝 0) :=
    h₃.congr' (Eventually.of_forall fun n => congrArg (· / (10:ℝ)^n) (bilinear D n).symm)
  have h := (((((local_pair_limit.add h₁).add hI).add hJ).add cutoff_limit).sub actual_pair_limit)
  simp only [zero_add,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hs := sum_congr (s₁ := range (10^n)) rfl (fun p _ => factor_chain n p)
  simp only [sum_add_distrib] at hs
  change (∑ p ∈ range (10^n), W n p * W n (2*p+1)) / (10:ℝ)^n - partialConstant n +
    (∑ p ∈ range (10^n), W n p * (F n (2*p+1)-W n (2*p+1))) / (10:ℝ)^n +
    (∑ p ∈ range (10^n), D n p * I n (2*p+1)) / (10:ℝ)^n +
    (∑ p ∈ range (10^n), D n p * J n (2*p+1)) / (10:ℝ)^n +
    (∑ p ∈ range (10^n), if 2*p+1 ≤ 2^n then (F n p-W n p)*F n (2*p+1) else 0) /
      (10:ℝ)^n - ((∑ p ∈ range (10^n), F n p * F n (2*p+1)) / (10:ℝ)^n -
        (count n:ℝ)/estimate 1 n) = _
  rw [hs]
  ring

end OMA.R_oeis_a402173_R1_H2_R1
