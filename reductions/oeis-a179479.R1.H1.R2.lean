import OMAReductions.R_oeis_a179479_R1

-- Reduction oeis-a179479.R1.H1.R2 of step oeis-a179479.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a179479_R1_H1_R2

/-!
# Variable spacings and a local sieve for the intervening primes

The earlier reduction uses a fixed triple of shifts. Here d tends to
infinity. We count pairs (n,d) with n, n+2d and n+6d prime, then
discard any pair with an extra prime strictly between the endpoints.

Write Y = 2^(t^6), X = Y^8. In H1 we average over t^2 ≤ d < 2t^2
and X ≤ n < 2X. The lower bound is on the aggregate count. It asks
neither for consecutive primes nor for any fixed d to recur.

H2 is a finite Selberg sieve question for four distinct shifts.
It uses only divisibility modulo i and j with i,j ≤ Y. Each entry
of the quadratic form is the exact average of one product on a
complete period of length i*j. One possible approach is to use
weights supported on squarefree numbers with prime factors above
12t^2, where the four forbidden residues are distinct.

For a prime quadruple, only the weight at 1 contributes. Squaring
and completing periods bounds the count by the local mean times
2X, plus at most 2Y^4. The proof below absorbs this error and gives
at most 4X/t^22 quadruples at any fixed spacing and extra offset.
There are at most 12t^4 choices of these two parameters. Thus at most
48X/t^18 pairs can be spoiled, fewer than the X/t^17 in H1 for t>48.

Finally, the prime counts show that the surviving endpoints are
exactly the neighbors used by the sequence. The two estimates are
open in this reduction.
-/
open Finset
open scoped Classical

theorem period_mul (f : ℕ → ℝ) (k : ℕ) (hf : ∀ n, f (k+n) = f n) (q : ℕ) :
    (∑ n ∈ range (k*q), f n) = q * ∑ n ∈ range k, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, add_comm (k*q), sum_range_add]
    simp_rw [hf]
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

theorem short_sum_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (L : ℕ) :
    |∑ n ∈ range L, f n| ≤ L := by
  calc
    _ ≤ ∑ n ∈ range L, |f n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range L, (1 : ℝ) := sum_le_sum (fun i _ => hf i)
    _ = _ := by simp

theorem incomplete_period (f : ℕ → ℝ) (k L : ℕ) (hk : 0 < k)
    (hf : ∀ n, f (k+n) = f n) (hb : ∀ n, |f n| ≤ 1) :
    (∑ n ∈ range L, f n) ≤ (L : ℝ) * ((∑ n ∈ range k, f n) / k) + 2*k := by
  let q := L/k
  let r := L%k
  let a := (∑ n ∈ range k, f n) / (k : ℝ)
  have hr : r < k := Nat.mod_lt _ hk
  have hL : k*q+r=L := Nat.div_add_mod L k
  have hk' : (0 : ℝ) < k := by positivity
  have hL' : (k : ℝ)*q+r=L := by exact_mod_cast hL
  have ha : -1 ≤ a := by
    apply (le_div_iff₀ hk').mpr
    have h := (abs_le.mp (short_sum_le f hb k)).1
    simpa using h
  have ht := (abs_le.mp (short_sum_le (fun i => f (k*q+i)) (fun i => hb _) r)).2
  have hmain : (∑ n ∈ range L, f n) =
      (q : ℝ) * (k*a) + ∑ i ∈ range r, f (k*q+i) := by
    have he : (k : ℝ)*a = ∑ n ∈ range k, f n := by
      unfold a
      field_simp
    rw [← hL, sum_range_add, period_mul f k hf, he]
  have ha' := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r)
  have hr' : (r : ℝ) < k := by exact_mod_cast hr
  change _ ≤ (L : ℝ) * a + 2*k
  have e : ((k:ℝ)*q+r)*a=L*a := by rw [hL']
  linarith only [ht, hmain, ha', hr', e]

theorem square_budget (L Y : ℕ) (f : ℕ → ℕ → ℝ)
    (hb : ∀ i ∈ Icc 1 Y, ∀ n, |f i n| ≤ 1)
    (hp : ∀ i ∈ Icc 1 Y, ∀ n, f i (i + n) = f i n) :
    let M := fun i j : ℕ => (∑ n ∈ range (i*j), f i n * f j n) / ((i*j : ℕ) : ℝ)
    (∑ n ∈ range L, (∑ i ∈ Icc 1 Y, f i n)^2) ≤
       L * (∑ i ∈ Icc 1 Y, ∑ j ∈ Icc 1 Y, M i j) + 2*(Y : ℝ)^4 := by
  intro M
  let D := Icc 1 Y
  have hperiod : ∀ i ∈ D, ∀ k n, f i (i*k+n) = f i n := by
    intro i hi k n
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, add_comm (i*k), add_assoc, hp i hi, ih]
  have hone : ∀ i ∈ D, ∀ j ∈ D, (∑ n ∈ range L, f i n * f j n) ≤
      L * M i j + 2*(Y : ℝ)^2 := by
    intro i hi j hj
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have hper : ∀ n, f i (i*j+n) * f j (i*j+n) = f i n * f j n := by
      intro n
      rw [hperiod i hi j, mul_comm i j, hperiod j hj i]
    have hpair : ∀ n, |f i n * f j n| ≤ 1 := by
      intro n
      rw [abs_mul]
      exact (mul_le_mul (hb i hi n) (hb j hj n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hle : ((i*j : ℕ) : ℝ) ≤ (Y : ℝ)^2 := by
      exact_mod_cast (show i*j ≤ Y^2 by rw [sq]; exact Nat.mul_le_mul hi₂ hj₂)
    exact (incomplete_period (fun n => f i n * f j n) (i*j) L (Nat.mul_pos hi₁ hj₁)
      hper hpair).trans (add_le_add le_rfl (by gcongr))
  calc
    _ = ∑ i ∈ D, ∑ j ∈ D, ∑ n ∈ range L, f i n * f j n := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ D, ∑ j ∈ D, (L * M i j + 2*(Y : ℝ)^2) :=
      sum_le_sum (fun i hi => sum_le_sum (hone i hi))
    _ = _ := by
      have hc : D.card = Y := by simp [D]
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc]
      unfold D
      ring

theorem factor_free {n d h i Y : ℕ} (hn : Y < n) (hi : i ≤ Y)
    (h₀ : n.Prime) (h₁ : (n+2*d).Prime) (h₂ : (n+6*d).Prime) (h₃ : (n+h).Prime)
    (hd : i ∣ n * (n+2*d) * (n+6*d) * (n+h)) : i = 1 := by
  by_contra h
  obtain ⟨p, hp, hpi⟩ := Nat.exists_prime_and_dvd h
  have hi' : 0 < i := Nat.pos_of_dvd_of_pos hd (by have hn0 := h₀.pos; positivity)
  have hpn := (Nat.le_of_dvd hi' hpi).trans hi
  have hh := hpi.trans hd
  simp only [hp.dvd_mul, Nat.dvd_prime h₀, Nat.dvd_prime h₁, Nat.dvd_prime h₂,
    Nat.dvd_prime h₃] at hh
  have := hp.two_le
  omega

theorem sieve_count {d h L X Y : ℕ} (hx : Y < X) (hy : 0 < Y) (w : ℕ → ℝ)
    (hw : w 1 = 1) (hb : ∀ i ∈ Icc 1 Y, |w i| ≤ 1) :
    let F := fun n : ℕ => n * (n+2*d) * (n+6*d) * (n+h)
    let f := fun i n : ℕ => if i ∣ F n then w i else 0
    let M := fun i j : ℕ => (∑ n ∈ range (i*j), f i n * f j n) / ((i*j : ℕ) : ℝ)
    let Q := (Ico X L).filter fun n => n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime ∧ (n+h).Prime
    (Q.card : ℝ) ≤ L * (∑ i ∈ Icc 1 Y, ∑ j ∈ Icc 1 Y, M i j) + 2*(Y : ℝ)^4 := by
  intro F f M Q
  have hf : ∀ i ∈ Icc 1 Y, ∀ n, |f i n| ≤ 1 := by
    intro i hi n
    unfold f
    split
    · exact hb i hi
    · simp
  have hp : ∀ i ∈ Icc 1 Y, ∀ n, f i (i+n) = f i n := by
    intro i _ n
    have ha : i+n ≡ n [MOD i] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl i)).add_right n
    have hF : F (i+n) ≡ F n [MOD i] :=
      ((ha.mul (ha.add_right _)).mul (ha.add_right _)).mul (ha.add_right _)
    simp only [f, hF.dvd_iff (dvd_refl i)]
  have he : ∀ n ∈ Q, (∑ i ∈ Icc 1 Y, f i n) = 1 := by
    intro n hn
    obtain ⟨hI,h₀,h₁,h₂,h₃⟩ := mem_filter.mp hn
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hy⟩)]
    · simp [f, hw]
    · intro i hi hne
      exact if_neg (fun hd => hne (factor_free (hx.trans_le (mem_Ico.mp hI).1)
        (mem_Icc.mp hi).2 h₀ h₁ h₂ h₃ hd))
  calc
    _ = ∑ _ ∈ Q, (1:ℝ) := by simp
    _ = ∑ n ∈ Q, (∑ i ∈ Icc 1 Y, f i n)^2 := by
      refine sum_congr rfl ?_
      intro n hn
      rw [he n hn, one_pow]
    _ ≤ ∑ n ∈ range L, (∑ i ∈ Icc 1 Y, f i n)^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => sq_nonneg _)
      intro n hn
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
    _ ≤ _ := square_budget L Y f hf hp

theorem scale_bound {t Y X C : ℕ} (ht : 1 < t) (hy : Y = 2^(t^6)) (hx : X = Y^8)
    {m : ℝ} (hm : (t : ℝ)^22 * m ≤ 1)
    (h : (C : ℝ) ≤ ((2*X : ℕ) : ℝ) * m + 2*(Y : ℝ)^4) : t^22 * C ≤ 4*X := by
  have htY : t^6 ≤ Y := by rw [hy]; exact Nat.lt_two_pow_self.le
  have hy₁ : t^22 ≤ Y^4 := calc
    _ ≤ t^24 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (t^6)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left htY _
  have hy₂ : (t : ℝ)^22 ≤ (Y : ℝ)^4 := by exact_mod_cast hy₁
  have hx₁ : (X : ℝ) = (Y : ℝ)^8 := by exact_mod_cast hx
  push_cast at h
  have h₀ := mul_le_mul_of_nonneg_left h (show 0 ≤ (t : ℝ)^22 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ (X : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hy₂ (show 0 ≤ (Y : ℝ)^4 by positivity)
  have hh : (t : ℝ)^22 * C ≤ 4*X := by linarith only [h₀, h₁, h₂, hx₁]
  exact_mod_cast hh

theorem four_bound {t Y X d h : ℕ} (ht : 1 < t) (hy : Y = 2^(t^6)) (hx : X = Y^8)
    (hs : let D := Icc 1 Y
          let F := fun n : ℕ => n * (n+2*d) * (n+6*d) * (n+h)
          ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ i ∈ D, |w i| ≤ 1) ∧
            let f := fun i n : ℕ => if i ∣ F n then w i else 0
            let M := fun i j : ℕ => (∑ n ∈ range (i*j), f i n * f j n) / ((i*j : ℕ) : ℝ)
            (t : ℝ)^22 * (∑ i ∈ D, ∑ j ∈ D, M i j) ≤ 1) :
    let Q := (Ico X (2*X)).filter fun n =>
      n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime ∧ (n+h).Prime
    t^22 * Q.card ≤ 4*X := by
  intro Q
  have hY : 1 < Y := by
    have hl := Nat.lt_two_pow_self (n := t^6)
    have := Nat.le_self_pow (by decide : 6 ≠ 0) t
    omega
  have hX : Y < X := by rw [hx]; simpa only [pow_one] using Nat.pow_lt_pow_right hY (by decide : 1 < 8)
  obtain ⟨w, hw, hb, hm⟩ := hs
  exact scale_bound ht hy hx hm (sieve_count (L := 2*X) (d := d) (h := h)
    hX (by omega) w hw hb)

open OMA.S_oeis_a179479

theorem count_step {p q : ℕ} (hp : p.Prime) (hl : p < q)
    (h : ∀ a : ℕ, p < a → a < q → ¬ a.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq : p < q
    · have hnp := h q hq (by omega)
      rw [Nat.count_succ, if_neg hnp, add_zero]
      exact ih hq (fun a h₁ h₂ => h a h₁ (by omega))
    · have : p = q := by omega
      subst q
      exact Nat.count_succ_eq_succ_count hp

theorem consecutive_gap {p d : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hq : (p+2*d).Prime) (hr : (p+6*d).Prime)
    (h : ∀ i : ℕ, 0 < i → i < 6*d → i ≠ 2*d → ¬ (p+i).Prime) :
    ok 1 (p+2*d) := by
  have h₁ : Nat.count Nat.Prime (p+2*d) = Nat.count Nat.Prime p + 1 := by
    refine count_step hp (by omega) ?_
    intro a ha hb
    have hna := h (a-p) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le ha.le] at hna
  have h₂ : Nat.count Nat.Prime (p+6*d) = Nat.count Nat.Prime (p+2*d) + 1 := by
    refine count_step hq (by omega) ?_
    intro a ha hb
    have hna := h (a-p) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : p ≤ a)] at hna
  have hprev : prevP (p+2*d) = p := by
    unfold prevP
    rw [h₁, Nat.add_sub_cancel, Nat.nth_count hp]
  have hnext : nextP (p+2*d) = p+6*d := by
    unfold nextP
    rw [← h₂, Nat.nth_count hr]
  refine ⟨hq, by have := hp.two_le; omega, ?_⟩
  rw [hprev, hnext]
  push_cast
  have hd' : (0:ℚ) < d := by positivity
  have he : ((p:ℚ)+2*d-p)/((p+6*d)-(p+2*d)) = 1/2 := by
    apply (div_eq_iff (by linarith)).mpr
    ring
  rw [he]
  norm_num

theorem cost_per_spacing {t d X : ℕ} (hd : d < 2*t^2)
    (hQ : ∀ h : ℕ, 0 < h → h < 6*d → h ≠ 2*d →
       t^22 * ((Ico X (2*X)).filter fun n =>
        n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime ∧ (n+h).Prime).card ≤ 4*X)
    (hbad : ∀ n ∈ Ico X (2*X), n.Prime → (n+2*d).Prime → (n+6*d).Prime →
      ∃ h, 0 < h ∧ h < 6*d ∧ h ≠ 2*d ∧ (n+h).Prime) :
    t^22 * ((Ico X (2*X)).filter fun n =>
      n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime).card ≤ 48*t^2*X := by
  let J := (range (6*d)).filter fun h => 0 < h ∧ h ≠ 2*d
  let B := fun h => (Ico X (2*X)).filter fun n =>
    n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime ∧ (n+h).Prime
  let A := (Ico X (2*X)).filter fun n => n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime
  have hsub : A ⊆ J.biUnion B := by
    intro n hn
    obtain ⟨hn₀,hp,hq,hr⟩ := mem_filter.mp hn
    obtain ⟨h,hh,hl,hne,hprime⟩ := hbad n hn₀ hp hq hr
    exact mem_biUnion.mpr ⟨h, mem_filter.mpr ⟨mem_range.mpr hl,hh,hne⟩,
      mem_filter.mpr ⟨hn₀,hp,hq,hr,hprime⟩⟩
  have hJ : J.card ≤ 12*t^2 := by
    have h : J.card ≤ 6*d := (card_filter_le _ _).trans_eq (card_range _)
    omega
  calc
    _ ≤ t^22 * ∑ h ∈ J, (B h).card := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ h ∈ J, t^22 * (B h).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ J, 4*X := by
      refine sum_le_sum ?_
      intro h hh
      obtain ⟨hl,hp,hne⟩ := mem_filter.mp hh
      exact hQ h hp (mem_range.mp hl) hne
    _ = J.card * (4*X) := by rw [sum_const, smul_eq_mul]
    _ ≤ 12*t^2 * (4*X) := Nat.mul_le_mul_right _ hJ
    _ = _ := by ring

/-- A lower estimate for triples averaged over a growing range of spacings.
No condition of consecutiveness is imposed. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    let Y : ℕ := 2^(t^6)
    let X := Y^8
    let D := Ico (t^2) (2*t^2)
    X ≤ t^17 * ∑ d ∈ D, ((Ico X (2*X)).filter fun n =>
      n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime).card

/-- A local quadratic form in four shifts. The means here only use
complete residue systems modulo i*j, with i and j at most Y. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ d ∈ Ico (t^2) (2*t^2),
    ∀ h : ℕ, 0 < h → h < 6*d → h ≠ 2*d →
    let Y : ℕ := 2^(t^6)
    let D := Icc 1 Y
    let F := fun n : ℕ => n * (n+2*d) * (n+6*d) * (n+h)
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ i ∈ D, |w i| ≤ 1) ∧
      let f := fun i n : ℕ => if i ∣ F n then w i else 0
      let M := fun i j : ℕ => (∑ n ∈ range (i*j), f i n * f j n) / ((i*j : ℕ) : ℝ)
      (t : ℝ)^22 * (∑ i ∈ D, ∑ j ∈ D, M i j) ≤ 1


theorem main : H1 → H2 → OMA.R_oeis_a179479_R1.H1 := by
  intro h₁ h₂ N
  obtain ⟨T, hs⟩ := h₂
  obtain ⟨t, ht, hmany⟩ := h₁ (T + N + 49)
  let Y : ℕ := 2^(t^6)
  let X := Y^8
  let D := Ico (t^2) (2*t^2)
  let A := fun d : ℕ => ((Ico X (2*X)).filter fun n =>
    n.Prime ∧ (n+2*d).Prime ∧ (n+6*d).Prime).card
  have hm : X ≤ t^17 * ∑ d ∈ D, A d := hmany
  have hY : t < Y := (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans_lt Nat.lt_two_pow_self
  have hX : t < X := hY.trans_le (Nat.le_self_pow (by decide) _)
  have ht' : 1 < t := by omega
  by_contra hno
  have hbound : ∀ d ∈ D, t^22 * A d ≤ 48*t^2*X := by
    intro d hd
    obtain ⟨hd₀, hd₁⟩ := mem_Ico.mp hd
    have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd₀
    refine cost_per_spacing hd₁ ?_ ?_
    · intro h hh hl hne
      exact four_bound (t := t) (Y := Y) (X := X) (d := d) (h := h) ht' rfl rfl
        (hs t (by omega) d hd h hh hl hne)
    · intro n hn hp hq hr
      by_contra! h
      have hl := (mem_Ico.mp hn).1
      exact hno ⟨n+2*d, by omega, consecutive_gap hd' hp hq hr h⟩
  have hD : D.card = t^2 := by unfold D; rw [Nat.card_Ico]; omega
  have impossible : t^5*X ≤ 48*t^4*X := by
    calc
      _ ≤ t^5*(t^17 * ∑ d ∈ D, A d) := Nat.mul_le_mul_left _ hm
      _ = t^22 * ∑ d ∈ D, A d := by ring
      _ = ∑ d ∈ D, t^22 * A d := mul_sum _ _ _
      _ ≤ ∑ _ ∈ D, 48*t^2*X := sum_le_sum hbound
      _ = _ := by rw [sum_const, smul_eq_mul, hD]; ring
  have hpos : 0 < t^4 * X := Nat.mul_pos (by positivity) (by omega)
  have hstrict := Nat.mul_lt_mul_of_pos_right (by omega : 48 < t) hpos
  apply impossible.not_gt
  calc
    48*t^4*X = 48 * (t^4 * X) := by ring
    _ < t * (t^4 * X) := hstrict
    _ = t^5*X := by ring

end OMA.R_oeis_a179479_R1_H1_R2
