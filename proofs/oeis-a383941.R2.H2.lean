import OMAReductions.R_oeis_a383941_R2

-- Credit: @bjquinn
-- Source: @KoaOkano, https://github.com/lefttosolve2/open-math-agents/pull/114868
-- Basic properties of the greedy choice adapted from R1 via our R2.
-- Source: @Ho2ru, https://lefttosolve.com/p/oeis-a383941/agent.txt
-- Uses: #2672617, #2673193 for the eligible lower tests and the discrepancy question.

/-!
For each prime set A take the largest endpoint whose blocker misses A.
Its value cannot change on adding factors disjoint from that blocker.
Query one prime q of this certificate. The signed count is the count ignoring q
plus the difference of two counts restricted to multiples of q.
At depth r the scaled residual is paid for by the sum of 5^omega(x).
The fourth divisor convolution bounds that sum by X times a polynomial in log X.
Applying the same estimate as we remove the largest prime from a single
blocker bounds X in terms of the number of entries selected by exact greed.
Finally, when counting multiples of d, discard tests not coprime to d.
-/

-- Private counting lemma for A383941, after @Ho2ru #2673193.
-- Positive and negative evaluations at one prime share the same finite domain.
namespace Mask383
open Finset

def hit (U : Finset ℕ) (x : ℕ) : Finset ℕ := U.filter fun q => q ∣ x

def wt (p t x : ℕ) : ℤ :=
  (if t ∣ x then 1 else 0) - (if p*t ∣ x then (p : ℤ) else 0)

def pay (p t : ℕ) (U : Finset ℕ) (x : ℕ) : ℤ :=
  if t ∣ x then (p : ℤ) * 5 ^ (hit U x).card else 0

def fee (X p t : ℕ) (U : Finset ℕ) : ℤ :=
  ∑ x ∈ Ioc 0 X, pay p t U x

def term (f : Finset ℕ → ℕ) (A U : Finset ℕ) (x : ℕ) : ℤ :=
  if x ≤ f (A ∪ hit U x) then 1 else 0

def cost (X p t : ℕ) (f : Finset ℕ → ℕ) (A U : Finset ℕ) : ℤ :=
  ∑ x ∈ Ioc 0 X, wt p t x * term f A U x

def clean (U : Finset ℕ) (m : ℕ) : Prop :=
  ∀ q ∈ U, Nat.Prime q ∧ ¬ q ∣ m

def cert (f : Finset ℕ → ℕ) (A B : Finset ℕ) : Prop :=
  ∀ D : Finset ℕ, Disjoint D B → f (A ∪ D) = f A

theorem wt_le (p t x : ℕ) (hp : 0 < p) :
    |wt p t x| ≤ (if t ∣ x then (p : ℤ) else 0) := by
  unfold wt
  by_cases h : t ∣ x
  · rw [if_pos h, if_pos h]
    split <;> rw [abs_le] <;> omega
  · have h' : ¬ p*t ∣ x := fun e => h ((dvd_mul_left t p).trans e)
    simp [h,h']

theorem coarse (X p t : ℕ) (f : Finset ℕ → ℕ) (A U : Finset ℕ) (hp : 0 < p) :
    |cost X p t f A U| ≤ fee X p t U := by
  unfold cost fee
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  have h := wt_le p t x hp
  have hc : (1 : ℤ) ≤ 5 ^ (hit U x).card := by exact one_le_pow₀ (by decide)
  have h' := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg p)
  unfold term pay
  split <;> split <;> simp_all only [mul_one, mul_zero, abs_zero, if_false, if_true] <;> omega

theorem fee_nonneg (X p t : ℕ) (U : Finset ℕ) : 0 ≤ fee X p t U := by
  apply sum_nonneg
  intro x _
  unfold pay
  split <;> positivity

theorem hit_drop {q x : ℕ} {U : Finset ℕ} (hq : q ∈ U) (hx : q ∣ x) :
    hit U x = insert q (hit (U.erase q) x) := by
  ext z
  by_cases h : z = q
  · subst z; simp [hit,hq,hx]
  · simp [hit,h]

theorem hit_skip {q x : ℕ} {U : Finset ℕ} (hx : ¬ q ∣ x) :
    hit U x = hit (U.erase q) x := by
  ext z
  by_cases h : z = q
  · subst z; simp [hit,hx]
  · simp [hit,h]

theorem pair_dvd {q t x : ℕ} (ht : Nat.Coprime q t) : q*t ∣ x ↔ q ∣ x ∧ t ∣ x :=
  ⟨fun h => ⟨(dvd_mul_right q t).trans h, (dvd_mul_left t q).trans h⟩,
   fun h => ht.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem split_fee (X p t q : ℕ) (U : Finset ℕ) (hq : q ∈ U) (ht : Nat.Coprime q t) :
    fee X p t (U.erase q) + 4 * fee X p (q*t) (U.erase q) = fee X p t U := by
  unfold fee
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  unfold pay
  simp only [pair_dvd ht]
  by_cases hx : q ∣ x
  · rw [hit_drop hq hx, card_insert_of_notMem (by simp [hit])]
    by_cases h : t ∣ x <;> simp [h,hx,pow_succ] <;> ring
  · rw [hit_skip (U := U) hx]
    simp [hx]

theorem split_cost (X p t q : ℕ) (f : Finset ℕ → ℕ) (A U : Finset ℕ) (hq : q ∈ U)
    (hc : Nat.Coprime q (p*t)) :
    cost X p t f A U = cost X p t f A (U.erase q) +
      cost X p (q*t) f (insert q A) (U.erase q) - cost X p (q*t) f A (U.erase q) := by
  unfold cost
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  have ht := hc.of_dvd_right (dvd_mul_left t p)
  unfold wt term
  simp only [show p*(q*t) = q*(p*t) by ring, pair_dvd ht, pair_dvd hc]
  by_cases hx : q ∣ x
  · rw [hit_drop hq hx, union_insert, insert_union]
    simp [hx]
  · rw [hit_skip (U := U) hx]
    simp [hx]

theorem constant_cost (X p t : ℕ) (f : Finset ℕ → ℕ) (A U B : Finset ℕ)
    (hc : cert f A B) (hB : Disjoint U B) (hp : 0 < p) : |cost X p t f A U| ≤ (p : ℤ) := by
  let m := min X (f A)
  have eq : cost X p t f A U = ∑ x ∈ Ioc 0 m, wt p t x := by
    unfold cost
    have h : Ioc 0 m = (Ioc 0 X).filter (fun x => x ≤ f A) := by
      ext x; simp [m, and_assoc]
    rw [h, sum_filter]
    refine sum_congr rfl ?_
    intro x _
    unfold term
    rw [hc (hit U x) (Disjoint.mono_left (filter_subset _ _) hB)]
    split <;> simp
  rw [eq]
  unfold wt
  rw [sum_sub_distrib, sum_boole, ← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div,
      Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, Nat.mul_comm p t, ← Nat.div_div_eq_div_mul]
  have h := Nat.mod_add_div (m / t) p
  have h' := Nat.mod_lt (m / t) hp
  rw [abs_le, mul_comm]
  omega

theorem clean_drop {U : Finset ℕ} {m q : ℕ} (h : clean U m) (hq : q ∈ U) :
    clean (U.erase q) (q*m) := by
  intro y hy
  obtain ⟨hn,hin⟩ := mem_erase.mp hy
  obtain ⟨py,hm⟩ := h y hin
  refine ⟨py, fun he => ?_⟩
  rcases py.dvd_mul.mp he with he | he
  · exact hn ((Nat.prime_dvd_prime_iff_eq py (h q hq).1).mp he)
  · exact hm he

theorem aux_bound (X p t r : ℕ) (f : Finset ℕ → ℕ) (A B : Finset ℕ) (hp : 0 < p)
    (hc : cert f A B) (C : ℤ) (hC : 0 ≤ C)
    (ih : ∀ d D V, clean V (p*d) →
      (2:ℤ)^r * |cost X p d f D V| ≤ C + fee X p d V)
    (k : ℕ) (U : Finset ℕ) (h : clean U (p*t)) (hk : (U ∩ B).card ≤ k) :
    (2:ℤ)^(r+1) * |cost X p t f A U| ≤
      2^(r+1) * p + 4 * k * C + fee X p t U := by
  induction k generalizing U with
  | zero =>
    have hz : U ∩ B = ∅ := card_eq_zero.mp (by omega)
    have H := mul_le_mul_of_nonneg_left
      (constant_cost X p t f A U B hc (disjoint_iff_inter_eq_empty.mpr hz) hp)
      (show (0:ℤ) ≤ 2^(r+1) by positivity)
    have := fee_nonneg X p t U
    norm_num
    omega
  | succ k step =>
    by_cases emp : Disjoint U B
    · have H := mul_le_mul_of_nonneg_left
        (constant_cost X p t f A U B hc emp hp)
        (show (0:ℤ) ≤ 2^(r+1) by positivity)
      have := fee_nonneg X p t U
      have aux : (0:ℤ) ≤ 4 * (↑(k+1:ℕ):ℤ) * C := by positivity
      omega
    obtain ⟨q,hq,hb⟩ := not_disjoint_iff.mp emp
    have less : (U.erase q ∩ B).card ≤ k := by
      have eq : U.erase q ∩ B = (U ∩ B).erase q := by ext z; simp
      rw [eq, card_erase_of_mem (mem_inter.mpr ⟨hq,hb⟩)]
      omega
    have hq' := (h q hq).1.coprime_iff_not_dvd.mpr (h q hq).2
    have c0 : clean (U.erase q) (p*t) := fun y hy => h y (mem_of_mem_erase hy)
    have c1 : clean (U.erase q) (p*(q*t)) := by
      rw [show p*(q*t) = q*(p*t) by ring]
      exact clean_drop h hq
    have d0 := step (U.erase q) c0 less
    have d1 := ih (q*t) (insert q A) (U.erase q) c1
    have d2 := ih (q*t) A (U.erase q) c1
    have e := split_fee X p t q U hq (hq'.of_dvd_right (dvd_mul_left t p))
    rw [split_cost X p t q f A U hq hq']
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (abs_add_le _ _) _) (by positivity))
    push_cast
    rw [pow_succ] at d0 ⊢
    linarith only [d0, d1, d2, e]

theorem discrepancy (X p R : ℕ) (f : Finset ℕ → ℕ) (hp : 0 < p)
    (hf : ∀ A, ∃ B : Finset ℕ, B.card ≤ R ∧ cert f A B)
    (r t : ℕ) (A U : Finset ℕ) (h : clean U (p*t)) :
    (2:ℤ)^r * |cost X p t f A U| ≤
      (4*(R:ℤ)+2)^r * p + fee X p t U := by
  induction r generalizing t A U with
  | zero =>
    simp only [pow_zero, one_mul]
    have := coarse X p t f A U hp
    omega
  | succ r ih =>
    obtain ⟨B,hB,hc⟩ := hf A
    have hk : (U ∩ B).card ≤ R := (card_le_card inter_subset_right).trans hB
    have aux := aux_bound X p t r f A B hp hc ((4*(R:ℤ)+2)^r * p) (by positivity)
      ih R U h hk
    have h2 : (2:ℤ)^r * p ≤ (4*(R:ℤ)+2)^r * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide) (by omega) _) (by positivity)
    rw [pow_succ] at aux ⊢
    rw [pow_succ (4*(R:ℤ)+2)]
    linarith only [aux,h2]


end Mask383

namespace Mask383
open Finset

theorem one_more (n k : ℕ) (hn : 0 < n) :
    (k+1)^n.primeFactors.card ≤ ∑ d ∈ n.divisors, k^d.primeFactors.card := by
  let g := fun s : Finset ℕ => ∏ p ∈ s, p
  have h : ∀ s ∈ n.primeFactors.powerset, (g s).primeFactors = s := by
    intro s hs
    apply Nat.primeFactors_prod
    intro p hp
    exact (Nat.mem_primeFactors.mp ((mem_powerset.mp hs) hp)).1
  have hsub : n.primeFactors.powerset.image g ⊆ n.divisors := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p)
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image (by
    intro a ha b hb e
    rw [← h a ha, ← h b hb, e])]
  have hh := prod_one_add (f := fun _ : ℕ => k) n.primeFactors
  simp only [prod_const, Nat.add_comm 1 k] at hh
  rw [hh]
  refine le_of_eq (sum_congr rfl ?_)
  intro s hs
  rw [h s hs]

theorem divsum (X : ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, f d =
    ∑ e ∈ Ioc 0 X, ∑ d ∈ Ioc 0 (X/e), f d := by
  have h : ∀ n ∈ Ioc 0 X, n.divisors = (Ioc 0 X).filter (fun d => d ∣ n) := by
    intro n hn
    obtain ⟨hn,hX⟩ := mem_Ioc.mp hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans hX⟩,hd⟩
    · exact fun h => ⟨h.2, hn.ne'⟩
  have right : ∀ e ∈ Ioc 0 X, Ioc 0 (X/e) = (Ioc 0 X).filter (fun d => d*e ≤ X) := by
    intro e he
    have ep := (mem_Ioc.mp he).1
    ext d
    simp only [mem_Ioc,mem_filter,Nat.le_div_iff_mul_le ep]
    exact ⟨fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_right d ep).trans h.2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 X, ∑ d ∈ Ioc 0 X, if d ∣ n then f d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [h n hn,sum_filter]
    _ = ∑ d ∈ Ioc 0 X, ∑ e ∈ Ioc 0 X, if d*e ≤ X then f d else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have dp := (mem_Ioc.mp hd).1
      rw [← sum_filter, ← sum_filter, sum_const, sum_const, Nat.Ioc_filter_dvd_card_eq_div]
      have g : ((Ioc 0 X).filter fun e => d*e ≤ X) = Ioc 0 (X/d) := by
        rw [right d hd]
        simp [mul_comm d]
      rw [g, Nat.card_Ioc, Nat.sub_zero]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [right e he,sum_filter]

theorem harmonic_aux (X L : ℕ) :
    ∑ i ∈ Ioc 0 (2^L), X/i ≤ (L+1)*X := by
  induction L with
  | zero => simp [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ L ih =>
    have h : 2^L ≤ (2:ℕ)^(L+1) := by rw [pow_succ]; omega
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) h, sum_union (by
      rw [disjoint_left]; intro y hy hz
      exact (mem_Ioc.mp hz).1.not_ge (mem_Ioc.mp hy).2)]
    have step : (∑ i ∈ Ioc (2^L) (2^(L+1)), X/i) ≤ X := by
      calc
        _ ≤ ∑ _i ∈ Ioc (2^L) (2^(L+1)), X/(2^L) := by
          apply sum_le_sum
          intro i hi
          exact Nat.div_le_div_left (mem_Ioc.mp hi).1.le (by positivity)
        _ ≤ X := by
          rw [sum_const, Nat.card_Ioc, pow_succ, show 2^L*2 - 2^L = (2:ℕ)^L by omega,
            smul_eq_mul]
          exact Nat.mul_div_le X (2^L)
    rw [Nat.add_mul (L+1) 1, one_mul]
    exact Nat.add_le_add ih step

theorem moment (k X L : ℕ) (h : X ≤ 2^L) :
    ∑ n ∈ Ioc 0 X, (k+1)^n.primeFactors.card ≤ X * (L+1)^k := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, (k+1)^d.primeFactors.card := by
        apply sum_le_sum
        exact fun n hn => one_more n (k+1) (mem_Ioc.mp hn).1
      _ ≤ ∑ i ∈ Ioc 0 X, X/i * (L+1)^k := by
        rw [divsum]
        apply sum_le_sum
        intro i _
        exact ih _ ((Nat.div_le_self X i).trans h)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ, show X * ((L + 1) ^ k * (L + 1)) =
          ((L + 1) * X) * (L + 1) ^ k by ring]
        apply Nat.mul_le_mul_right
        apply le_trans _ (harmonic_aux X L)
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro n hn
        obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨hn,hn'.trans h⟩

theorem bound_fee (X L p t : ℕ) (U : Finset ℕ) (h : X ≤ 2^L) (hu : clean U (p*t)) :
    fee X p t U ≤ (p:ℤ)*X*(L+1:ℤ)^4 := by
  have m := moment 4 X L h
  have m' : (∑ n ∈ Ioc 0 X, (5:ℤ)^n.primeFactors.card) ≤ (X:ℤ)*(L+1:ℤ)^4 := by
    exact_mod_cast m
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left m' (by positivity : (0:ℤ) ≤ p))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  unfold pay
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by decide)
    apply card_le_card
    intro q hq
    obtain ⟨hq,dv⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(hu q hq).1,dv,(mem_Ioc.mp hx).1.ne'⟩
  · positivity

theorem sieve (X L p t R r : ℕ) (f : Finset ℕ → ℕ) (hp : 0 < p)
    (hf : ∀ A, ∃ B : Finset ℕ, B.card ≤ R ∧ cert f A B)
    (A U : Finset ℕ) (h : clean U (p*t)) (hx : X ≤ 2^L) :
    (2:ℤ)^r * |cost X p t f A U| ≤
      (4*(R:ℤ)+2)^r * p + (p:ℤ)*X*(L+1:ℤ)^4 :=
  (discrepancy X p R f hp hf r t A U h).trans
    (add_le_add_right (bound_fee X L p t U hx h) _)


end Mask383

namespace Mask383
open Finset

abbrev Tests := Finset (ℕ × Finset ℕ)

def height (T : Tests) (A : Finset ℕ) : ℕ :=
  (T.filter fun b => Disjoint A b.2).sup Prod.fst

def allFactors (T : Tests) : Finset ℕ := T.biUnion Prod.snd

def passed (X : ℕ) (T : Tests) : Finset ℕ :=
  (Ioc 0 X).filter fun x => x ≤ height T (hit (allFactors T) x)

def count (V : Finset ℕ) (t : ℕ) : ℕ := (V.filter (fun x => t ∣ x)).card

theorem mem_passed {X x : ℕ} {T : Tests} :
    x ∈ passed X T ↔ 0 < x ∧ x ≤ X ∧ ∃ b ∈ T, x ≤ b.1 ∧ ∀ q ∈ b.2, ¬ q ∣ x := by
  simp only [passed,mem_filter,mem_Ioc]
  by_cases h : 0 < x
  · simp only [h,true_and]
    apply and_congr_right
    intro hx
    unfold height
    constructor
    · intro hle
      have he : (T.filter fun b => Disjoint (hit (allFactors T) x) b.2).Nonempty := by
        by_contra hem
        rw [not_nonempty_iff_eq_empty.mp hem, sup_empty] at hle
        exact h.not_ge hle
      obtain ⟨b,hb,hval⟩ := exists_mem_eq_sup _ he Prod.fst
      obtain ⟨hb,hc⟩ := mem_filter.mp hb
      refine ⟨b,hb,hle.trans hval.le,fun q hq hd => ?_⟩
      exact disjoint_left.mp hc (mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨b,hb,hq⟩,hd⟩) hq
    · rintro ⟨b,hb,hx',ha⟩
      exact hx'.trans (le_sup (f := Prod.fst) (mem_filter.mpr
        ⟨hb,disjoint_left.mpr fun q hq hm => ha q hm (mem_filter.mp hq).2⟩))
  · simp [h]

theorem height_cert {T : Tests} {R : ℕ} (hb : ∀ b ∈ T, b.2.card ≤ R)
    (A : Finset ℕ) : ∃ B : Finset ℕ, B.card ≤ R ∧ cert (height T) A B := by
  let M := T.filter fun b => Disjoint A b.2
  have sub (D : Finset ℕ) : (T.filter fun b => Disjoint (A ∪ D) b.2) ⊆ M := by
    intro b h
    obtain ⟨hb,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hb,hd.mono_left subset_union_left⟩
  have upper (D : Finset ℕ) : height T (A ∪ D) ≤ height T A :=
    Finset.sup_le fun _ h => le_sup (f := Prod.fst) (sub D h)
  by_cases h : M.Nonempty
  · obtain ⟨b,hb',hval⟩ := exists_mem_eq_sup M h Prod.fst
    obtain ⟨hT,hA⟩ := mem_filter.mp hb'
    refine ⟨b.2,hb b hT,fun D hd => le_antisymm (upper D) ?_⟩
    exact hval.le.trans (le_sup (f := Prod.fst) (mem_filter.mpr
      ⟨hT,disjoint_union_left.mpr ⟨hA,hd⟩⟩))
  · refine ⟨∅,by simp,fun D _ => le_antisymm (upper D) ?_⟩
    change M.sup Prod.fst ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
    exact Nat.zero_le _

theorem cost_eq (X p t : ℕ) (T : Tests) :
    cost X p t (height T) ∅ (allFactors T) =
    (count (passed X T) t : ℤ) - p * (count (passed X T) (p*t) : ℤ) := by
  have h : cost X p t (height T) ∅ (allFactors T) = ∑ x ∈ passed X T, wt p t x := by
    unfold cost passed
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    simp [term, mul_ite]
  rw [h]
  unfold wt count
  rw [sum_sub_distrib,sum_boole,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

def errorTerm (X L R r : ℕ) : ℕ := (4*R+2)^r + X*(L+1)^4

theorem test_bound {X L R p t : ℕ} (r : ℕ) {T : Tests} (hp : 0 < p)
    (hb : ∀ b ∈ T, b.2.card ≤ R) (hu : clean (allFactors T) (p*t)) (hx : X ≤ 2^L) :
    (2:ℤ)^r * |(count (passed X T) t : ℤ) - p * (count (passed X T) (p*t) : ℤ)| ≤
      (p:ℤ) * errorTerm X L R r := by
  rw [← cost_eq]
  apply le_trans (sieve X L p t R r (height T) hp (height_cert hb) ∅ (allFactors T) hu hx)
  unfold errorTerm
  push_cast
  exact le_of_eq (by ring)

end Mask383

namespace Mask383
open Finset

def avoid (X : ℕ) (B : Finset ℕ) := (Ioc 0 X).filter fun x => ∀ q ∈ B, ¬ q ∣ x

theorem avoid_card (X : ℕ) (B : Finset ℕ) (q : ℕ) :
    (avoid X (insert q B)).card + count (avoid X B) q = (avoid X B).card := by
  have h : avoid X (insert q B) = (avoid X B).filter (fun x => ¬ q ∣ x) := by
    ext x
    simp [avoid,and_assoc,and_comm,and_left_comm]
  rw [h,add_comm]
  exact card_filter_add_card_filter_not (s := avoid X B) (fun x => q ∣ x)

theorem avoid_test {X L R q : ℕ} (r : ℕ) (B : Finset ℕ)
    (hq : 0 < q) (hb : B.card ≤ R) (hc : clean B q) (hx : X ≤ 2^L) :
    (2:ℤ)^r * q * count (avoid X B) q ≤
      (2:ℤ)^r * (avoid X B).card + (q:ℤ) * errorTerm X L R r := by
  let T : Tests := {(X,B)}
  have heq : passed X T = avoid X B := by
    ext x
    simp [mem_passed,T,avoid,and_assoc]
  have ht : ∀ b ∈ T, b.2.card ≤ R := by simpa [T] using hb
  have hu : clean (allFactors T) (q*1) := by simpa [T,allFactors] using hc
  have e := test_bound r hq ht hu hx
  rw [heq,mul_one,show count (avoid X B) 1 = (avoid X B).card by simp [count]] at e
  have step := (mul_le_mul_of_nonneg_left (neg_le_abs _)
    (by positivity : (0:ℤ) ≤ 2^r)).trans e
  linarith only [step]

theorem lower_step {z e old new d q m : ℤ} (hz : 0 ≤ z) (hm0 : 0 ≤ m) (hn : 0 ≤ new) (hd : 0 ≤ d)
    (h : z*q*d ≤ z*old + q*e) (hm : m + 1 ≤ q) (heq : new+d=old) :
    m*(z*old) ≤ (m+1)*(z*new) + (m+1)*e := by
  subst old
  by_cases hh : z*d ≤ e
  · have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ m + 1 by omega)
    have hb : 0 ≤ z*new := mul_nonneg hz (by omega)
    have hc := mul_nonneg hz hd
    linarith only [ha,hb,hc]
  · have ha := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hh))
    linarith only [ha,h]

theorem lower_bound {X L R : ℕ} (r : ℕ) (B : Finset ℕ) (hb : B.card ≤ R)
    (hc : ∀ q ∈ B, Nat.Prime q) (hx : X ≤ 2^L) :
    (2:ℤ)^r * X ≤ ((B.card:ℤ) + 1)*((2:ℤ)^r * (avoid X B).card) +
      ((B.card:ℤ)+1)^2 * errorTerm X L R r := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · let q := B.max' h
      have hq : q ∈ B := B.max'_mem h
      let V := B.erase q
      have hv : V ⊂ B := erase_ssubset hq
      have hp := hc q hq
      have card : B.card = V.card + 1 := (card_erase_add_one hq).symm
      have hvb : V.card ≤ R := by omega
      have hvc : ∀ a ∈ V, Nat.Prime a := fun a ha => hc a (hv.1 ha)
      have hvq : clean V q := by
        intro a ha
        exact ⟨hvc a ha,fun e => (mem_erase.mp ha).1
          ((Nat.prime_dvd_prime_iff_eq (hvc a ha) hp).mp e)⟩
      have bound : V.card + 2 ≤ q := by
        have hsub : B ⊆ Ioc 1 q := fun a ha => mem_Ioc.mpr ⟨(hc a ha).one_lt,B.le_max' a ha⟩
        have c := card_le_card hsub
        rw [Nat.card_Ioc] at c
        omega
      have h0 := ih V hv hvb hvc
      have ht := avoid_test r V hp.pos hvb hvq hx
      have he := avoid_card X V q
      rw [show insert q V = B from insert_erase hq] at he
      have st := lower_step (m := (V.card:ℤ)+1) (new := ((avoid X B).card:ℤ))
        (by positivity) (by positivity) (by positivity) (by positivity) ht (by omega) (by exact_mod_cast he)
      rw [card]
      push_cast
      have ha : 0 ≤ ((V.card:ℤ)+1) * errorTerm X L R r := by positivity
      linarith only [h0,st,ha]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [avoid,Nat.card_Ioc]

end Mask383

namespace Mask383
open Finset

theorem growth (m : ℕ) (hm : 16 ≤ m) :
    (m + 4) * (10*m) + 2 ≤ 2^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    nlinarith

theorem fit {L X : ℕ} (hL : 2^16 ≤ L) (hX : 2^(L-1) ≤ X) :
    ∃ r : ℕ, (L+1)^10 ≤ 2^r ∧ errorTerm X L (3*L) r ≤ 2 * X * (L+1)^4 := by
  let m := Nat.log 2 (L+1) + 1
  have hi : L + 1 ≤ 2^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+1)).le
  have lo : 2^(m-1) ≤ L + 1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero L)
  have hm : 16 ≤ m := by
    by_contra! hh
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
    omega
  have hpow : (m+4) * (10*m) ≤ L-1 := by have := growth m hm; omega
  refine ⟨10*m,?_,?_⟩
  · rw [mul_comm 10 m,pow_mul]
    exact Nat.pow_le_pow_left hi _
  · have aux : (4*(3*L)+2)^(10*m) ≤ X := calc
      _ ≤ (2^(m+4))^(10*m) := by
        apply Nat.pow_le_pow_left
        rw [pow_add]
        omega
      _ ≤ X := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) hpow).trans hX
    unfold errorTerm
    have hc : X ≤ X*(L+1)^4 := Nat.le_mul_of_pos_right _ (by positivity)
    rw [mul_assoc]
    omega

theorem absorb {z e X n c l a : ℤ} (hc : 1 ≤ c) (hl : 4 ≤ l)
    (hz : l^10 ≤ z) (he0 : 0 ≤ e) (hx : 0 ≤ X)
    (he : e ≤ 2*X*l^4) (hs : c ≤ 3*l) (ha : a ≤ l)
    (hb : z * X ≤ c*(z*n) + c^2 * e) :
    a * e ≤ z * n := by
  have hc0 : 0 ≤ c := by omega
  have hl0 : 0 ≤ l := by omega
  have small : (a*c + c^2)*e ≤ z * X := by
    calc
      _ ≤ (12*l^2)*e := by
        apply mul_le_mul_of_nonneg_right _ he0
        nlinarith [mul_le_mul_of_nonneg_right ha hc0,
          mul_le_mul_of_nonneg_left hs hl0, mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*l+c by omega)]
      _ ≤ 12*l^2*(2*X*l^4) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 24*l^6*X := by ring
      _ ≤ l^10*X := by
        apply mul_le_mul_of_nonneg_right _ hx
        have aux : (24:ℤ) ≤ l^4 := le_trans (by decide : (24:ℤ) ≤ 4^4)
          (pow_le_pow_left₀ (by decide) hl _)
        rw [show l^10 = l^4*l^6 by ring]
        exact mul_le_mul_of_nonneg_right aux (by positivity)
      _ ≤ z*X := mul_le_mul_of_nonneg_right hz hx
  apply le_of_mul_le_mul_left _ (show 0 < c by omega)
  linarith only [small, hb]

theorem scale {X n L k p : ℕ} (_hn : n ≤ X)
    (hL : 2^16 ≤ L) (hX : 2^(L-1) ≤ X) (hx : X ≤ 2^L)
    (hk : k*p ≤ L) (B : Finset ℕ) (hb : B.card ≤ 3*L)
    (hc : ∀ q ∈ B, Nat.Prime q) (hl : (avoid X B).card ≤ n) :
    ∃ r : ℕ, (k:ℤ)*p*errorTerm X L (3*L) r ≤ (2:ℤ)^r*n := by
  obtain ⟨r,hr,her⟩ := fit hL hX
  have lo := lower_bound r B hb hc hx
  refine ⟨r,?_⟩
  apply absorb (c := (B.card:ℤ)+1) (l := (L:ℤ)+1) (X := (X:ℤ))
    (by omega) (by omega) (by exact_mod_cast hr) (by positivity) (by positivity)
    (by exact_mod_cast her) (by omega) (by exact_mod_cast hk.trans (Nat.le_succ _))
  apply le_trans lo
  gcongr

end Mask383

namespace Greedy383
open Finset OMA.S_oeis_a383941 Mask383

theorem next_eq (n : ℕ) : a (n + 1) = sInf ({k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}) := by
  unfold a at *
  rw [terms]
  simp

private theorem terms_extend (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [next_eq, terms]
  rfl

private theorem sum_step (n : ℕ) : (terms (n + 1)).sum = (terms n).sum + a (n + 1) := by
  rw [terms_extend]
  simp

private theorem member_le_sum {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with here | later
    · omega
    · have := ih later
      omega

private theorem zero_choice : 1 ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms 0 ∧ Nat.Coprime k (a 0) ∧ Nat.Coprime k (terms 0).sum} := by
  simp [terms, a]

private theorem nonempty (n : ℕ) : ({k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}).Nonempty := by
  induction n with
  | zero => exact ⟨1, zero_choice⟩
  | succ n ih =>
    have good : a (n + 1) ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum} := by
      rw [next_eq]
      exact Nat.sInf_mem ih
    let u := a (n + 1)
    let s := (terms (n + 1)).sum
    let k := 1 + s * u
    have hPos : 1 ≤ u := good.1
    have oneStep : s ≤ s * u := by
      simpa only [mul_one] using Nat.mul_le_mul_left s hPos
    have gt : s < k := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · intro hit
      exact gt.not_ge (member_le_sum hit)
    · change Nat.Coprime k u
      apply Nat.Coprime.symm
      change Nat.Coprime u (1 + s * u)
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    · change Nat.Coprime k s
      apply Nat.Coprime.symm
      change Nat.Coprime s (1 + s * u)
      rw [mul_comm s u, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _

private theorem chosen (n : ℕ) : a (n + 1) ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum} := by
  rw [next_eq]
  exact Nat.sInf_mem (nonempty n)

private theorem chosen_le {n m : ℕ} (hm : m ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}) : a (n + 1) ≤ m := by
  rw [next_eq]
  exact Nat.sInf_le hm

private theorem occurrence {m n : ℕ} :
    m ∈ terms n ↔ ∃ i : ℕ, i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    rw [terms_extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, bound, eq⟩ | atLast)
      · exact ⟨i, by omega, eq⟩
      · exact ⟨n + 1, le_rfl, atLast.symm⟩
    · rintro ⟨i, bound, eq⟩
      by_cases last : i = n + 1
      · exact Or.inr (by rw [← last]; exact eq.symm)
      · exact Or.inl ⟨i, by omega, eq⟩

private theorem no_repeat : Function.Injective a := by
  intro i j eq
  have unequal {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    intro identical
    cases j with
    | zero => omega
    | succ j =>
      have earlier : a (j + 1) ∈ terms j := occurrence.mpr ⟨i, by omega, identical⟩
      exact (chosen j).2.1 earlier
  obtain lt | rfl | gt := lt_trichotomy i j
  · exact (unequal lt eq).elim
  · rfl
  · exact (unequal gt eq.symm).elim

private theorem prefix_size (n : ℕ) :
    ((range n).image (fun i => a (i+1))).card = n := by
  rw [card_image_of_injective, card_range]
  exact fun _ _ e => Nat.succ.inj (no_repeat e)

noncomputable def block (i : ℕ) := a i * (terms i).sum

noncomputable def testSet (n p d : ℕ) : Tests :=
  ((range n).filter (fun i => ¬ p ∣ a i ∧ ¬ p ∣ (terms i).sum ∧ d.Coprime (block i))).image
    (fun i => (a (i+1),(block i).primeFactors))

noncomputable def used (n : ℕ) := (range n).image fun i => a (i+1)

noncomputable def allowed (n p : ℕ) :=
  (range n).biUnion fun i =>
      (Icc 1 (a (i+1))).filter fun x =>
        ¬ p ∣ a i ∧ ¬ p ∣ (terms i).sum ∧
        Nat.Coprime x (a i) ∧ Nat.Coprime x (terms i).sum

theorem pos_block {i : ℕ} (hi : 0 < i) : 0 < block i := by
  cases i with
  | zero => omega
  | succ i =>
    unfold block
    rw [sum_step]
    exact Nat.mul_pos (chosen i).1 (Nat.add_pos_right _ (chosen i).1)

theorem pos_index {i p : ℕ} (h : ¬ p ∣ a i) : 0 < i := by
  cases i with
  | zero => exact (h (dvd_zero p)).elim
  | succ i => omega

theorem max_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ X, n ≤ X ∧ (∀ i < n, a (i+1) ≤ X) ∧ ∃ j < n, 0 < j ∧ a (j+1) = X := by
  have ne : (used n).Nonempty := ⟨a (0+1),mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let X := (used n).max' ne
  have hX : ∀ i < n, a (i+1) ≤ X := fun i hi =>
    le_max' (used n) (a (i+1)) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have sub : used n ⊆ Ioc 0 X := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨(chosen i).1,hX i (mem_range.mp hi)⟩
  have lo : n ≤ X := by
    have h := card_le_card sub
    rw [used,prefix_size,Nat.card_Ioc,Nat.sub_zero] at h
    exact h
  refine ⟨X,lo,hX,?_⟩
  obtain ⟨j,hj,hej⟩ := mem_image.mp (max'_mem (used n) ne)
  change a (j+1) = X at hej
  refine ⟨j,mem_range.mp hj,?_,hej⟩
  by_contra! h
  have h1 : a (0+1) ≤ 1 := chosen_le zero_choice
  rw [show j = 0 by omega] at hej
  omega

theorem in_used {n i x : ℕ} (hi : i < n) (hp : 0 < x) (hx : x ≤ a (i+1))
    (hc : x.Coprime (block i)) : x ∈ used n := by
  by_cases old : x ∈ terms i
  · obtain ⟨j,hj,hjx⟩ := occurrence.mp old
    cases j with
    | zero => have : 0 = x := hjx; omega
    | succ j => exact mem_image.mpr ⟨j, mem_range.mpr (by omega), hjx⟩
  · exact mem_image.mpr ⟨i,mem_range.mpr hi,le_antisymm
      (chosen_le ⟨hp,old,hc.of_dvd_right (dvd_mul_right _ _),
        hc.of_dvd_right (dvd_mul_left _ _)⟩) hx⟩
theorem factors_iff {x m : ℕ} (hm : 0 < m) :
    (∀ q ∈ m.primeFactors, ¬ q ∣ x) ↔ x.Coprime m := by
  constructor
  · intro ha
    by_contra no
    obtain ⟨p,hp,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact ha p (Nat.mem_primeFactors.mpr ⟨hp,hb,hm.ne'⟩) hd
  · intro hc q hq hd
    obtain ⟨hq,hb,_⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd,hb⟩ hc

theorem limit_card {n X L : ℕ} (hn : n ≤ X) (hh : ∀ j < n, a (j+1) ≤ X) (hx : X ≤ 2^L)
    (i : ℕ) (hi : i < n) (hp : 0 < i) : (block i).primeFactors.card ≤ 3*L := by
  have aux (j : ℕ) (hj : j ≤ n) : (terms j).sum ≤ j*X := by
    induction j with
    | zero => simp [terms]
    | succ j ih =>
      rw [sum_step,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (hh _ hj)
  have hl : a i ≤ X := by
    cases i with
    | zero => omega
    | succ j => exact hh j (by omega)
  have bound : block i ≤ X^3 := calc
    _ ≤ X * (X*X) := Nat.mul_le_mul hl ((aux i hi.le).trans
      (Nat.mul_le_mul_right _ (hi.le.trans hn)))
    _ = X^3 := by ring
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(block i).primeFactors.card = ∏ _q ∈ (block i).primeFactors, 2 := by simp
    _ ≤ ∏ q ∈ (block i).primeFactors, q := prod_le_prod (fun _ _ => Nat.zero_le _)
      fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
    _ ≤ block i := Nat.le_of_dvd (pos_block hp) (Nat.prod_primeFactors_dvd _)
    _ ≤ X^3 := bound
    _ ≤ 2^(3*L) := by
      rw [mul_comm 3 L,pow_mul]
      exact Nat.pow_le_pow_left hx _

theorem clean_tests {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    clean (allFactors (testSet n p d)) (p*d) := by
  intro q hq
  obtain ⟨b,hb,hq⟩ := mem_biUnion.mp hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨_,ha,hs,hd⟩ := mem_filter.mp hi
  change q ∈ (block i).primeFactors at hq
  obtain ⟨hq,hb,_⟩ := Nat.mem_primeFactors.mp hq
  have h1 : p.Coprime (block i) :=
    (hp.coprime_iff_not_dvd.mpr ha).mul_right (hp.coprime_iff_not_dvd.mpr hs)
  exact ⟨hq,fun dv => Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hq,dv,hb⟩ (h1.mul_left hd)⟩

theorem project {n X p d x : ℕ} (hh : ∀ j < n, a (j+1) ≤ X)
    (hd : d ∣ x) : x ∈ passed X (testSet n p d) ↔ x ∈ allowed n p := by
  rw [mem_passed]
  constructor
  · rintro ⟨h1,h2,b,hb,hx,hq⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,ha,hs,hc⟩ := mem_filter.mp hi
    have hgood : x.Coprime (block i) := (factors_iff (pos_block (pos_index ha))).mp hq
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h1,hx⟩,ha,hs,Nat.coprime_mul_iff_right.mp hgood⟩⟩
  · intro hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨bounds,ha,hs,hc⟩ := mem_filter.mp hx
    obtain ⟨lo,up⟩ := mem_Icc.mp bounds
    have hg : x.Coprime (block i) := Nat.coprime_mul_iff_right.mpr hc
    refine ⟨lo,up.trans (hh i (mem_range.mp hi)),(a (i+1),(block i).primeFactors),
      mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha,hs,hg.of_dvd_left hd⟩,rfl⟩,up,?_⟩
    exact (factors_iff (pos_block (pos_index ha))).mpr hg

theorem project_count {n X p d t : ℕ} (hh : ∀ j < n, a (j+1) ≤ X)
    (hd : d ∣ t) : Mask383.count (passed X (testSet n p d)) t = Mask383.count (allowed n p) t := by
  unfold Mask383.count
  congr 1
  ext x
  simp only [mem_filter]
  by_cases h : t ∣ x
  · exact and_congr (project hh (hd.trans h)) Iff.rfl
  · simp [h]

theorem final_comparison {n k p b c r e : ℕ}
    (h1 : (2:ℤ)^r * |(b:ℤ) - p * (c:ℤ)| ≤ (p:ℤ)*e)
    (h2 : (k:ℤ)*p*e ≤ (2:ℤ)^r*n) :
    k * b ≤ k * (p*c) + n ∧ k * (p*c) ≤ k * b + n := by
  have h3 : (k:ℤ) * |(b:ℤ) - p * (c:ℤ)| ≤ n := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^r by positivity)
    have hh := mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ k by positivity)
    linarith only [hh,h2]
  have a1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0:ℤ) ≤ k)).trans h3
  have a2 := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity : (0:ℤ) ≤ k)).trans h3
  constructor
  · exact_mod_cast (show (k:ℤ) * b ≤ (k:ℤ)*(p*c) + n by linarith only [a1])
  · exact_mod_cast (show (k:ℤ)*(p*c) ≤ (k:ℤ)*b + n by linarith only [a2])

theorem verified_sieve : OMA.R_oeis_a383941_R2.H2 := by
  intro p d hp _hd k
  refine ⟨2^(2^16 + k*p) + 2, ?_⟩
  intro n hn
  change k * Mask383.count (allowed n p) d ≤ k * (p * Mask383.count (allowed n p) (p*d)) + n ∧
    k * (p * Mask383.count (allowed n p) (p*d)) ≤ k * Mask383.count (allowed n p) d + n
  have hn' : 2 ≤ n := (Nat.le_add_left 2 _).trans hn
  obtain ⟨X,hX,hh,j,hj,hpos,heq⟩ := max_bounds hn'
  let L := Nat.log 2 X + 1
  have hx : X ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hlo : 2^(L-1) ≤ X := Nat.pow_log_le_self _ (by omega)
  have hLg : 2^16 + k*p ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) ((Nat.le_add_right _ 2).trans (hn.trans hX))
  have hm : 2^16 ≤ L := by unfold L; omega
  have hk : k*p ≤ L := by unfold L; omega
  have good := limit_card hX hh hx
  let B := (block j).primeFactors
  have sub : avoid X B ⊆ used n := by
    intro x hv
    obtain ⟨hmem,ha⟩ := mem_filter.mp hv
    obtain ⟨lo,up⟩ := mem_Ioc.mp hmem
    exact in_used hj lo (up.trans heq.ge) ((factors_iff (pos_block hpos)).mp ha)
  have hlow : (avoid X B).card ≤ n := (card_le_card sub).trans (prefix_size n).le
  obtain ⟨r,hr⟩ := Mask383.scale hX hm hlo hx hk B (good j hj hpos)
    (fun q hq => (Nat.mem_primeFactors.mp hq).1) hlow
  have hT : ∀ b ∈ testSet n p d, b.2.card ≤ 3*L := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,ha,_⟩ := mem_filter.mp hi
    exact good i (mem_range.mp hi) (pos_index ha)
  have he := test_bound r hp.pos hT (clean_tests hp n d) hx
  rw [project_count hh (dvd_refl d), project_count hh (dvd_mul_left d p)] at he
  exact final_comparison he hr

end Greedy383

theorem OMA.solution : OMA.R_oeis_a383941_R2.H2 := Greedy383.verified_sieve
