import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1

-- Reduction Erdos839.erdos_839.parts.ii.R1.H2.R2 of step Erdos839.erdos_839.parts.ii.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R2

open Finset
open scoped Classical

/- Theorem finite124 proves H1. This is a harmonic version of the
quotient argument in our reduction for part (i). The local periods in
the two index windows can now differ. Only the residue modulo the
ambient shift must match, so the list has length 24*m*d. Both errors
of translation are controlled by the outgoing errors alone.
H2 remains open for sequences with substantial outgoing errors for
each fixed shift, along the same cutoffs at which the mass is large.
Source: https://www.erdosproblems.com/forum/thread/839, part (ii).
Source for the adapted dilation argument:
https://github.com/lefttosolve2/open-math-agents/pull/389234
-/

-- Integer divisions at different scales and an elementary modulus choice.
lemma bars839 {P D K i j m : ℕ} (kp : 1 < K) (base : P*D.factorial ∣ K-1)
    (less : i < j) {d : ℕ} (dp : 0 < d) (dd : d ≤ D) :
    1 < K^(j-i) ∧ P*d ∣ K^(j-i)-1 ∧
    K^(j-i)*(m/K^j) ≤ m/K^i ∧ m/K^i < K^(j-i)*(m/K^j+1) := by
  have pos : 0 < K := by omega
  have bigger : 1 < K^(j-i) := one_lt_pow₀ kp (by omega)
  have pd : P*d ∣ P*D.factorial := Nat.mul_dvd_mul_left P (Nat.dvd_factorial dp dd)
  have md : 1 ≡ K [MOD P*d] := (Nat.modEq_iff_dvd' kp.le).mpr
    (pd.trans base)
  have v : 1 ≡ K^(j-i) [MOD P*d] := by simpa using md.pow (j-i)
  have eq : m/K^i / K^(j-i) = m/K^j := by
    rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le less.le]
  refine ⟨bigger,(Nat.modEq_iff_dvd' bigger.le).mp v,?_,?_⟩
  · rw [← eq]
    exact Nat.mul_div_le _ _
  · rw [← eq,mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < K^(j-i))).mp (Nat.lt_succ_self _)


private theorem period839 {a : ℕ → ℕ} {u P d H : ℕ}
    (loc : ∀ l ≤ H, a (u+l+P) = a (u+l)+d)
    (q r : ℕ) (within : q*P + r ≤ H) :
    a (u + (q*P+r)) = a (u+r) + q*d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at within
    have le : q*P+r ≤ H := by omega
    rw [Nat.succ_mul, show u + (q*P+P+r) = u+(q*P+r)+P by omega,
      loc _ le, ih le, Nat.succ_mul, add_assoc]

/-- Every full period in a forward sum makes the same contribution modulo d. -/
private theorem periods_sum839 {a : ℕ → ℕ} {u P d H : ℕ}
    (loc : ∀ l ≤ H, a (u+l+P) = a (u+l)+d)
    (q : ℕ) (within : q*P ≤ H) :
    ∃ z : ℕ, (∑ l ∈ range (q*P), a (u+(l+1))) =
      q * (∑ l ∈ range P, a (u+(l+1))) + z*d := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at within
    obtain ⟨z,hz⟩ := ih (by omega)
    have chunk : (∑ l ∈ range P, a (u+(q*P+l+1))) =
        ∑ l ∈ range P, (a (u+(l+1)) + q*d) := by
      refine sum_congr rfl fun l hl => ?_
      have := mem_range.mp hl
      rw [add_assoc (q*P),period839 loc q (l+1) (by omega)]
    refine ⟨z+P*q,?_⟩
    rw [Nat.succ_mul, sum_range_add, hz, chunk, sum_add_distrib, sum_const,
      card_range, smul_eq_mul, Nat.succ_mul]
    ring

theorem conflict124 {a : ℕ → ℕ} (ha : StrictMono a)
    {P Q d b i j H : ℕ} (pp : 0 < P) (qp : 0 < Q) (dp : 0 < d) (bb : 1 < b) (dv : P*d ∣ b-1)
    (free : ∀ v : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a v)
    (wide : b*b*d*Q ≤ H) (lo : ∀ l ≤ H, a (i+l+P) = a (i+l)+d)
    (hi : ∀ l ≤ H, a (j+l+Q) = a (j+l)+d)
    (lb : b*a i ≤ a j) (ub : a j < b*(a i+1)) (res : a i % d = a j % d) : False := by
  let S := ∑ l ∈ range b, a (i+l)
  have bh : b ≤ H := calc
    b ≤ b*b := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ b*b*d := Nat.le_mul_of_pos_right _ dp
    _ ≤ b*b*d*Q := Nat.le_mul_of_pos_right _ qp
    _ ≤ H := wide
  have split : S = (∑ l ∈ range (b-1), a (i+(l+1))) + a i := by
    unfold S
    conv_lhs => rw [show b = (b-1)+1 by omega]
    rw [sum_range_succ',Nat.add_zero]
  have lower : a j ≤ S := by
    have c : (∑ _l ∈ range (b-1), (a i + 1)) ≤
        ∑ l ∈ range (b-1), a (i+(l+1)) :=
      sum_le_sum (fun l _ => ha (show i < i+(l+1) by omega))
    rw [sum_const,card_range,smul_eq_mul] at c
    rw [show b*(a i+1) = (b-1)*(a i+1) + (a i+1) by
      rw [← Nat.succ_mul, show (b-1).succ = b by omega]] at ub
    omega
  have upper : S ≤ a j + b*b*d := by
    have each (l : ℕ) (hl : l ≤ b) : a (i+l) ≤ a i + l*d := by
      induction l with
      | zero => simp
      | succ l ih =>
        have le := ha.monotone (show i+(l+1) ≤ i+l+P by omega)
        rw [lo _ (by omega)] at le
        rw [Nat.succ_mul]
        have := ih (by omega)
        omega
    have c : S ≤ ∑ _l ∈ range b, (a i + b*d) := by
      refine sum_le_sum fun l hl => ?_
      have le := (mem_range.mp hl).le
      exact (each l le).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d le) _)
    rw [sum_const,card_range,smul_eq_mul,Nat.mul_add,← Nat.mul_assoc] at c
    omega
  have cong : S % d = a j % d := by
    obtain ⟨q,hq⟩ := dv
    have len : b-1 = q*d*P := by rw [hq]; ring
    obtain ⟨z,hz⟩ := periods_sum839 lo (q*d) (by omega)
    have t : S = ((q * (∑ l ∈ range P, a (i+(l+1)))) + z)*d + a i := by
      rw [split,len,hz]
      ring
    rw [t,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,res]
  let r := S/d - a j/d
  have rd : r*d = S - a j := by
    have hs := Nat.mod_add_div S d
    have hj := Nat.mod_add_div (a j) d
    unfold r
    rw [Nat.sub_mul,Nat.mul_comm _ d,Nat.mul_comm (a j/d) d]
    omega
  have rb : r ≤ b*b := Nat.le_of_mul_le_mul_right (by rw [rd];omega) dp
  have rh : r*Q ≤ H := (Nat.mul_le_mul_right Q rb).trans
    ((Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right _ dp)).trans wide)
  have hit := period839 hi r 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero,rd,Nat.add_sub_of_le lower] at hit
  exact free (j+r*Q) hit.symm

/-- A periodic range indicator on a sufficiently large window forces
a uniform translation of every entry in the associated index window. -/
theorem window124 {a : ℕ → ℕ} (ha : StrictMono a) {d i H : ℕ} (dp : 0 < d)
    (period : ∀ l ≤ H*d,
      (∃ j, a j = a i+l) ↔ (∃ j, a j = a i+l+d)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ d ∧ ∀ l ≤ H,
      a (i+l+p) = a (i+l)+d := by
  obtain ⟨j,hj⟩ := (period 0 (Nat.zero_le _)).mp ⟨i,rfl⟩
  have ij := ha.lt_iff_lt.mp (show a i < a j by omega)
  let p := j-i
  have pos : 0 < p := by unfold p; omega
  have base : a (i+p) = a i+d := by
    rw [show i+p = j by unfold p; omega]
    exact hj
  have inc (r : ℕ) : a i+r ≤ a (i+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have := ha (show i+r < i+(r+1) by omega)
      omega
  have pd : p ≤ d := by have := inc p; omega
  have liftTerm (r : ℕ) (hr : r ≤ H) :
      a (i+r+p) = a (i+r)+d ∧ a (i+r) ≤ a i+r*d := by
    induction r with
    | zero => simpa using base
    | succ r ih =>
      obtain ⟨step,bound⟩ := ih (by omega)
      have toNext := ha.monotone (show i+r.succ ≤ i+r+p by omega)
      have upper : a (i+r.succ) ≤ a i+r.succ*d := by rw [Nat.succ_mul];omega
      have dist := Nat.mul_le_mul_right d (show r.succ ≤ H by omega)
      have lt := ha (show i+r < i+r.succ by omega)
      have front := ha.monotone (show i ≤ i+r by omega)
      obtain ⟨n,hn⟩ := (period (a (i+r.succ)-a i) (by omega)).mp
        ⟨i+r.succ, by omega⟩
      have prev := ha.lt_iff_lt.mp (show a (i+r+p) < a n by omega)
      have le := ha.monotone (show i+r.succ+p ≤ n by omega)
      have grow := ha (show i+r+p < i+r.succ+p by omega)
      -- An extra term in the translated gap would translate back into the old gap.
      obtain ⟨m,hm⟩ := (period (a (i+r.succ+p)-a i-d) (by omega)).mpr
        ⟨i+r.succ+p,by omega⟩
      have im := ha.lt_iff_lt.mp (show a (i+r) < a m by omega)
      have back := ha.monotone (show i+r.succ ≤ m by omega)
      refine ⟨?_,upper⟩
      change a (i+r.succ+p) = a (i+r.succ)+d
      omega
  exact ⟨p,pos,pd,fun r hr => (liftTerm r hr).1⟩

/-- For ambient period d, the two windows can have different numbers of
terms per period. Only the residue of the quotient modulo d is needed. -/
theorem quot124 {a : ℕ → ℕ} (ha : StrictMono a) {d K H L : ℕ}
    (dp : 0 < d) (kp : 1 < K) (base : d*d.factorial ∣ K-1)
    (wide : K^L*K^L*d*d ≤ H) (G : Finset ℕ)
    (tagged : ∀ x ∈ G, ∃ t p : ℕ, a t = x ∧ 0 < p ∧ p ≤ d ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (t+l)) ≠ a v) ∧
      ∀ l ≤ H, a (t+l+p) = a (t+l) + d)
    (m : ℕ) :
    ((range L).filter fun i => m / K^i ∈ G).card ≤ d := by
  let A := (range L).filter fun i => m / K^i ∈ G
  have tags : ∀ i ∈ A, ∃ t p : ℕ, a t = m / K^i ∧ 0 < p ∧ p ≤ d ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (t+l)) ≠ a v) ∧
      ∀ l ≤ H, a (t+l+p) = a (t+l) + d :=
    fun i hi => tagged _ (mem_filter.mp hi).2
  choose! t p hit pos le clear run using tags
  let tag (i : ℕ) := a (t i) % d
  have diff (i j : ℕ) (ai : i ∈ A) (aj : j ∈ A) (ij : i < j)
      (eq : tag i = tag j) : False := by
    obtain ⟨bb,dv,lb,ub⟩ := bars839 (m := m) kp base ij (pos j aj) (le j aj)
    rw [mul_comm d] at dv
    have jl := mem_range.mp (mem_filter.mp aj).1
    have b : K^(j-i) ≤ K^L := Nat.pow_le_pow_right (by omega) (by omega)
    have fit := (Nat.mul_le_mul (Nat.mul_le_mul_right d (Nat.mul_le_mul b b)) (le i ai)).trans wide
    apply conflict124 ha (pos j aj) (pos i ai) dp bb dv
      (clear j aj (j-i) (by omega) (by omega)) fit (run j aj) (run i ai) _ _ eq.symm
    · rw [hit j aj,hit i ai];exact lb
    · rw [hit j aj,hit i ai];exact ub
  have inj : Set.InjOn tag (A : Set ℕ) := by
    intro i ai j aj eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (diff i j ai aj l eq).elim
    · rfl
    · exact (diff j i aj ai l eq.symm).elim
  have sub : A.image tag ⊆ range d := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ dp)
  have bd := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at bd
  exact bd

-- Each positive quotient x gives K^i integers m below 2*x*K^i.
-- Their total weight with summand 2/m therefore dominates 1/x.
theorem weighted124 {N K L C : ℕ} (kp : 0 < K) (G : Finset ℕ)
    (bd : ∀ x ∈ G, 1 ≤ x ∧ x ≤ N)
    (few : ∀ m : ℕ, ((range L).filter fun i => m / K^i ∈ G).card ≤ C) :
    (L:ℚ) * (∑ x ∈ G, (1:ℚ)/x) ≤ 2*C * (∑ m ∈ range ((N+1)*K^L), (1:ℚ)/m) := by
  let R := range ((N+1)*K^L)
  have row (i : ℕ) (hi : i ∈ range L) :
      (∑ x ∈ G, (1:ℚ)/x) ≤ ∑ m ∈ R.filter (fun m => m / K^i ∈ G), (2:ℚ)/m := by
    have d : 0 < K^i := pow_pos kp _
    let S := G ×ˢ range (K^i)
    let f := fun v : ℕ × ℕ => v.2 + v.1 * K^i
    have quot (v : ℕ × ℕ) (hv : v ∈ S) : f v / K^i = v.1 := by
      have small := mem_range.mp (mem_product.mp hv).2
      unfold f
      rw [Nat.add_mul_div_right _ _ d, Nat.div_eq_of_lt small, zero_add]
    have inj : Set.InjOn f S := by
      intro v hv w hw eq
      have same : v.1 = w.1 := by rw [← quot v hv, ← quot w hw, eq]
      refine Prod.ext same ?_
      unfold f at eq
      rw [same] at eq
      exact Nat.add_right_cancel eq
    have sub : S.image f ⊆ R.filter (fun m => m / K^i ∈ G) := by
      intro m hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      obtain ⟨hit,rem⟩ := mem_product.mp hv
      refine mem_filter.mpr ⟨mem_range.mpr ?_, (quot v hv).symm ▸ hit⟩
      have full := Nat.mul_le_mul (Nat.succ_le_succ (bd _ hit).2)
        (Nat.pow_le_pow_right kp (mem_range.mp hi).le)
      rw [Nat.succ_mul] at full
      have lt := mem_range.mp rem
      exact lt_of_lt_of_le (by unfold f; omega) full
    calc
      _ = ∑ v ∈ S, (1:ℚ)/((v.1:ℚ)*(K^i:ℕ)) := by
        unfold S
        rw [sum_product]
        refine sum_congr rfl fun x hx => ?_
        dsimp only
        rw [sum_const,card_range,nsmul_eq_mul]
        have xp : 0 < x := (bd x hx).1
        field_simp
      _ ≤ ∑ v ∈ S, (2:ℚ)/(f v:ℚ) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hit,rem⟩ := mem_product.mp hv
        have xp : 0 < v.1 := (bd _ hit).1
        have fp : 0 < f v := by unfold f; positivity
        have cap : f v ≤ 2*(v.1*K^i) := by
          have lt := mem_range.mp rem
          have low := Nat.le_mul_of_pos_left (K^i) xp
          unfold f
          omega
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast cap
      _ = ∑ m ∈ S.image f, (2:ℚ)/m := by rw [sum_image inj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  calc
    _ = ∑ _i ∈ range L, (∑ x ∈ G, (1:ℚ)/x) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range L, ∑ m ∈ R.filter (fun m => m / K^i ∈ G), (2:ℚ)/m := sum_le_sum row
    _ = ∑ m ∈ R, (((range L).filter fun i => m / K^i ∈ G).card:ℚ) * (2/m) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ R, (C:ℚ) * (2/m) :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (by exact_mod_cast few m) (by positivity)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      ring

/-- Each complete dyadic interval of positive denominators contributes at most one. -/
theorem harmonic124 (n : ℕ) :
    (∑ m ∈ range n, (1:ℚ)/m) ≤ (Nat.log 2 n : ℚ)+1 := by
  have dyadic (k : ℕ) : (∑ m ∈ range (2^k), (1:ℚ)/m) ≤ (k:ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pos : 0 < ((2^k:ℕ):ℚ) := by positivity
      have block : (∑ m ∈ range (2^k), (1:ℚ) / ((2^k + m : ℕ) : ℚ)) ≤ 1 := by
        calc
          _ ≤ ∑ _ ∈ range (2^k), (1:ℚ) / ((2^k:ℕ):ℚ) := by
            refine sum_le_sum ?_
            intro m _
            exact one_div_le_one_div_of_le pos (by exact_mod_cast Nat.le_add_right (2^k) m)
          _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self pos.ne']
      rw [pow_succ, Nat.mul_two, sum_range_add, Nat.cast_succ]
      exact add_le_add ih block
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have up := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1:ℚ)/m)
    (range_mono lt.le) (fun _ _ _ => by positivity)
  exact up.trans (by simpa only [Nat.cast_succ] using dyadic (Nat.log 2 n).succ)

/-- A fixed dilation can be absorbed into a uniform logarithmic bound. -/
theorem biglog124 (R : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ m ∈ range ((N+1)*R), (1:ℚ)/m) ≤ 3*(Nat.log 2 N : ℚ) := by
  refine ⟨max R 4, ?_⟩
  intro N hN
  obtain ⟨r,n⟩ := max_le_iff.mp hN
  have two : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) n
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have lim : (N+1)*R < 2^(2*Nat.log 2 N+2) := by
    rw [show 2*Nat.log 2 N+2 = (Nat.log 2 N).succ + (Nat.log 2 N).succ by omega, pow_add]
    exact (Nat.mul_le_mul_right R (show N+1 ≤ 2^(Nat.log 2 N).succ from lt)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (r.trans_lt lt) (by positivity))
  have top := Nat.log_lt_of_lt_pow' (by omega : 2*Nat.log 2 N+2 ≠ 0) lim
  apply (harmonic124 _).trans
  exact_mod_cast (show Nat.log 2 ((N+1)*R)+1 ≤ 3*Nat.log 2 N by omega)

/-- A fixed additive shift increases the binary logarithm by at most one eventually. -/
theorem logup124 (m : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (Nat.log 2 (N+m) : ℚ) ≤ 2*(Nat.log 2 N : ℚ) := by
  refine ⟨max m 2, ?_⟩
  intro N hN
  obtain ⟨hm,hn⟩ := max_le_iff.mp hN
  have one : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hn
  have top := Nat.log_mono_right (b := 2) (show N+m ≤ N*2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at top
  exact_mod_cast (show Nat.log 2 (N+m) ≤ 2*Nat.log 2 N by omega)

/-- A defect spoils at most W+1 starts, with distortion at most two
outside the initial interval. -/
theorem bad124 (U B : Finset ℕ) (W : ℕ)
    (miss : ∀ x ∈ U, ∃ l ≤ W, x+l ∈ B) :
    (∑ x ∈ U, (1:ℚ)/x) ≤ (W:ℚ)+1 + 2*((W:ℚ)+1)*(∑ y ∈ B, (1:ℚ)/y) := by
  let V := U.filter fun x => ¬ x ≤ W
  let A (l : ℕ) := V.filter fun x => x+l ∈ B
  have early : (∑ x ∈ U.filter (fun x => x ≤ W), (1:ℚ)/x) ≤ (W:ℚ)+1 := by
    calc
      _ ≤ ∑ _x ∈ U.filter (fun x => x ≤ W), (1:ℚ) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        exact div_le_self (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx)
      _ ≤ ∑ _x ∈ range (W+1), (1:ℚ) := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; norm_num)
        exact fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hx).2)
      _ = _ := by simp
  have row (l : ℕ) (hl : l ∈ range (W+1)) :
      (∑ x ∈ A l, (1:ℚ)/x) ≤ 2*(∑ y ∈ B, (1:ℚ)/y) := by
    have le := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have inj : Set.InjOn (fun x : ℕ => x+l) (A l) := fun _ _ _ _ h => Nat.add_right_cancel h
    have sub : (A l).image (fun x => x+l) ⊆ B := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    calc
      _ ≤ ∑ x ∈ A l, 2*((1:ℚ)/(x+l:ℕ)) := by
        refine sum_le_sum fun x hx => ?_
        have big : ¬ x ≤ W := (mem_filter.mp (mem_filter.mp hx).1).2
        have xp : 0 < x := by omega
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast (show x+l ≤ 2*x by omega)
      _ = 2*(∑ y ∈ (A l).image (fun x => x+l), (1:ℚ)/y) := by rw [sum_image inj, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by positivity)) (by norm_num)
  rw [← sum_filter_add_sum_filter_not U (fun x => x ≤ W)]
  refine add_le_add early ?_
  calc
    _ ≤ ∑ x ∈ V, ∑ l ∈ range (W+1), if x+l ∈ B then (1:ℚ)/x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨l,hl,hit⟩ := miss x (mem_filter.mp hx).1
      rw [← sum_filter]
      exact single_le_sum (f := fun _ => (1:ℚ)/x) (by intros; positivity)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hl),hit⟩)
    _ = ∑ l ∈ range (W+1), ∑ x ∈ A l, (1:ℚ)/x := by
      rw [sum_comm]
      simp only [A,sum_filter]
    _ ≤ ∑ _l ∈ range (W+1), 2*(∑ y ∈ B, (1:ℚ)/y) := sum_le_sum row
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

/-- Weight the complement of A at both endpoints. Monotonicity of the
reciprocal leaves at most the initial d terms after telescoping. -/
theorem one124 (A : ℕ → Prop) (N d : ℕ) :
    (∑ x ∈ (Icc 1 N).filter (fun x => ¬ (A x ↔ A (x+d))), (1:ℚ)/x) ≤
      2 * (∑ x ∈ (Icc 1 N).filter (fun x => A x ∧ ¬ A (x+d)), (1:ℚ)/x) + 2*(d:ℚ) := by
  let w := fun x : ℕ => if A x then (0:ℚ) else 1/x
  have shift : (∑ x ∈ Icc 1 N, (w x - w (x+d))) ≤ (d:ℚ) := by
    have front : (∑ x ∈ Ico 1 (1+d), w x) ≤ (d:ℚ) := by
      calc
        _ ≤ ∑ _ ∈ Ico 1 (1+d), (1:ℚ) := by
          refine sum_le_sum ?_
          intro x hx
          have xp : (1:ℚ) ≤ x := by exact_mod_cast (mem_Ico.mp hx).1
          unfold w
          split
          · norm_num
          exact div_le_one_of_le₀ xp (by positivity)
        _ = _ := by simp [Nat.card_Ico]
    have tail : 0 ≤ ∑ x ∈ Ico (N+1) (N+1+d), w x := by
      apply sum_nonneg
      intro x _
      unfold w
      split <;> positivity
    have eq1 := sum_Ico_consecutive w (show 1 ≤ 1+d by omega) (show 1+d ≤ N+1+d by omega)
    have eq2 := sum_Ico_consecutive w (show 1 ≤ N+1 by omega) (show N+1 ≤ N+1+d by omega)
    have ie : Icc 1 N = Ico 1 (N+1) := by ext x; simp only [mem_Icc,mem_Ico]; omega
    rw [ie, sum_sub_distrib, sum_Ico_add']
    linarith only [eq1,eq2,front,tail]
  rw [sum_filter,sum_filter,mul_sum]
  refine le_trans (b := (∑ x ∈ Icc 1 N, 2 * (if A x ∧ ¬ A (x+d) then (1:ℚ)/x else 0)) +
      ∑ x ∈ Icc 1 N, (w x - w (x+d))) ?_ (add_le_add (le_refl _)
        (shift.trans (show (d:ℚ) ≤ 2*(d:ℚ) by linarith [Nat.cast_nonneg (α := ℚ) d])))
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro x hx
  have xp : (0:ℚ) < x := by exact_mod_cast (mem_Icc.mp hx).1
  have mono : (1:ℚ)/((x+d:ℕ):ℚ) ≤ 1/x :=
    one_div_le_one_div_of_le xp (by exact_mod_cast Nat.le_add_right x d)
  simp only [Nat.cast_add,one_div] at mono
  by_cases h : A x <;> by_cases k : A (x+d) <;> simp [w,h,k] <;> linarith

/-- Allow all endpoints past the cutoff as errors. Inside the cutoff,
a single one-sided test suffices to control both directions. -/
theorem cover124 (A : ℕ → Prop) (N W d : ℕ) (F : Finset ℕ)
    (sub : (Icc 1 N).filter (fun x => A x ∧ ¬ A (x+d)) ⊆ F) :
    ∃ B : Finset ℕ, F ⊆ B ∧
      (∀ y : ℕ, 1 ≤ y → y ≤ N+W → y ∉ B → (A y ↔ A (y+d))) ∧
      (∑ y ∈ B, (1:ℚ)/y) ≤ 3*(∑ y ∈ F, (1:ℚ)/y) + 2*d + W := by
  let D := (Icc 1 N).filter fun x => ¬ (A x ↔ A (x+d))
  let V := Ioc N (N+W)
  let w (x : ℕ) := (1:ℚ)/x
  have add (R S : Finset ℕ) : ∑ x ∈ R ∪ S, w x ≤ (∑ x ∈ R, w x) + ∑ x ∈ S, w x := by
    have low : (0:ℚ) ≤ ∑ x ∈ R ∩ S, w x := sum_nonneg (by intros;unfold w;positivity)
    exact (le_add_of_nonneg_right low).trans_eq sum_union_inter
  have tail : ∑ x ∈ V, w x ≤ W := by
    calc
      _ ≤ ∑ _x ∈ V, (1:ℚ) := by
        refine sum_le_sum fun x hx => div_le_self (by norm_num) ?_
        have pos := (mem_Ioc.mp hx).1
        exact_mod_cast (show 1 ≤ x by omega)
      _ = _ := by simp [V]
  have inner : ∑ x ∈ D, w x ≤ 2*(∑ x ∈ F, w x) + 2*(d:ℚ) := by
    apply (one124 A N d).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (by intros;positivity)) (by norm_num)) le_rfl
  refine ⟨F ∪ D ∪ V,fun _ h => mem_union_left _ (mem_union_left _ h),?_,?_⟩
  · intro y yp le outside
    by_contra error
    apply outside
    rcases le_or_gt y N with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨yp,h⟩,error⟩))
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h,le⟩)
  · change ∑ x ∈ F ∪ D ∪ V, w x ≤ 3*(∑ x ∈ F, w x) + 2*d + W
    linarith only [add (F ∪ D) V, add F D, inner, tail]

-- Credit: @MBimrose, telescoping consecutive gaps.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/Erdos839.erdos_839.parts.i.R1.H2.R3.lean#L55-L65 (via LTS Wiki)
lemma sum_gap_eq_sub {S : ℕ → ℕ} (hSmono : Monotone S) (a L : ℕ) :
    ∑ t ∈ Finset.range L, (S (a + t + 1) - S (a + t)) = S (a + L) - S a := by
  induction L generalizing a with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih a]
      have hstep : a + (L + 1) = (a + L) + 1 := by omega
      rw [hstep]
      have hle : S a ≤ S (a + L) := hSmono (by omega)
      have hle' : S (a + L) ≤ S (a + L + 1) := hSmono (by omega)
      omega

/-- For every positive logarithmic mass threshold and shift d, a fixed list
of powers suffices. At every sufficiently large cutoff attaining the threshold
a positive logarithmic mass of terms either lacks its forward partner at
distance d or starts a represented sum of a listed length. -/
def H1 : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d → ∃ L : ℕ, L = 24*m*d ∧ 0 < L ∧
    ∀ T : ℕ, ∃ K E N₀ : ℕ, 1 < K ∧ T < K ∧ 0 < E ∧
    ∀ a : ℕ → ℕ, StrictMono a → ∀ N ≥ N₀,
      (Nat.log 2 N : ℚ) ≤ m * (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x) →
      (Nat.log 2 N : ℚ) ≤ E * (∑ x ∈ (Icc 1 N).filter (fun x =>
        (∃ j, a j = x) ∧ ((¬ ∃ j, a j = x+d) ∨
          ∃ i r v : ℕ, a i = x ∧ 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v)),
        (1:ℚ)/x)

/-- It remains to produce one represented consecutive sum when the same
cutoffs carry positive logarithmic mass of terms and, for each fixed d,
a positive logarithmic mass of terms with no partner at distance d. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : ℕ → ℕ, (∀ n, 0 < a n) → StrictMono a →
    (∀ n : ℕ, ∃ N ≥ n,
      (Nat.log 2 N : ℚ) ≤ m * (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x)) →
    (∀ d : ℕ, 0 < d → ∃ E N₀ : ℕ, ∀ N ≥ N₀,
      (Nat.log 2 N : ℚ) ≤ m * (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x) →
      (Nat.log 2 N : ℚ) ≤ E * (∑ x ∈ (Icc 1 N).filter (fun x =>
        (∃ j, a j = x) ∧ ¬ ∃ j, a j = x+d), (1:ℚ)/x)) →
    ∃ i b j : ℕ, 1 < b ∧ (∑ l ∈ range b, a (i+l)) = a j

theorem balance124 {z m d w s g u b f : ℚ}
    (mp : 0 < m) (dp : 0 < d) (wp : 0 ≤ w)
    (floorBound : 4*m*(w+1)*(1+2*w+4*d) ≤ z)
    (size : z ≤ m*s) (split : g+u = s)
    (good : 24*m*d*g ≤ 2*d*(3*z))
    (bad : u ≤ w+1+2*(w+1)*b)
    (budget : b ≤ 3*f+2*d+w) :
    z ≤ 12*m*(w+1)*f := by
  have g' : 4*m*g ≤ z := by
    apply (mul_le_mul_iff_right₀ dp).mp
    linarith only [good]
  have u' : 4*m*u ≤ z+24*m*(w+1)*f := by
    linarith only [floorBound, mul_le_mul_of_nonneg_left bad mp.le,
      mul_le_mul_of_nonneg_left budget (show 0 ≤ m*(w+1) by positivity)]
  rw [← split] at size
  linarith only [size,g',u']

/-- We can take L = 24 m d. No growth condition on a is needed. -/
theorem finite124 : H1 := by
  intro m d mp dp
  let L := 24*m*d
  refine ⟨L,rfl,by unfold L; positivity,?_⟩
  intro T
  let K := d*d.factorial*(T+1)+1
  have df := Nat.factorial_pos d
  have tk : T < K :=
    (Nat.lt_succ_self T).trans_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos dp df)).trans
      (Nat.le_succ _))
  have kp : 1 < K := Nat.succ_lt_succ (by positivity)
  have base : d*d.factorial ∣ K-1 := ⟨T+1,rfl⟩
  let H := K^L*K^L*d*d
  let W := H*d
  let R := 4*m*(W+1)*(1+2*W+4*d)
  obtain ⟨N₁,scale⟩ := biglog124 (K^L)
  refine ⟨K,12*m*(W+1),max N₁ (2^R),kp,tk,by positivity,?_⟩
  intro a ha N high dense
  obtain ⟨nn,nr⟩ := max_le_iff.mp high
  let A (x : ℕ) := ∃ j, a j = x
  let S := (Icc 1 N).filter A
  let hit (x : ℕ) := ∃ i r v : ℕ, a i = x ∧ 0 < r ∧ r ≤ L ∧
    (∑ l ∈ range (K^r), a (i+l)) = a v
  let F := (Icc 1 N).filter (fun x => A x ∧ (¬ A (x+d) ∨ hit x))
  have sub : (Icc 1 N).filter (fun x => A x ∧ ¬ A (x+d)) ⊆ F := by
    intro x hx
    obtain ⟨ix,ax,nx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ix,ax,Or.inl nx⟩
  obtain ⟨B,fb,loc,cap⟩ := cover124 A N W d F sub
  let safe (x : ℕ) := ∀ l ≤ W, x+l ∉ B
  let G := S.filter safe
  let U := S.filter fun x => ¬ safe x
  have bad : ∀ x ∈ U, ∃ l ≤ W, x+l ∈ B := by
    intro x hx
    have h := (mem_filter.mp hx).2
    unfold safe at h
    push Not at h
    exact h
  have bd (x : ℕ) (hx : x ∈ G) : 1 ≤ x ∧ x ≤ N :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have few (n : ℕ) : ((range L).filter fun i => n / K^i ∈ G).card ≤ d := by
    refine quot124 ha dp kp base (le_refl H) G ?_ n
    intro x hx
    obtain ⟨xp,xn⟩ := bd x hx
    obtain ⟨sx,ok⟩ := mem_filter.mp hx
    obtain ⟨ix,⟨t,tx⟩⟩ := mem_filter.mp sx
    have per : ∀ l ≤ H*d, (∃ j, a j = a t+l) ↔ (∃ j, a j = a t+l+d) := by
      intro l hl
      rw [tx]
      exact loc _ (by omega) (Nat.add_le_add xn hl) (ok l hl)
    obtain ⟨p,pp,pd,run⟩ := window124 ha dp per
    refine ⟨t,p,tx,pp,pd,?_,run⟩
    intro r rp rl v eq
    exact ok 0 (Nat.zero_le _) (fb (mem_filter.mpr ⟨ix,⟨t,tx⟩,Or.inr ⟨t,r,v,tx,rp,rl,eq⟩⟩))
  have good := (weighted124 (L := L) (by omega : 0 < K) G bd few).trans
    (mul_le_mul_of_nonneg_left (scale N nn) (by positivity))
  have z : R ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) nr
  dsimp only [R] at z
  dsimp only [L] at good
  push_cast at good
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact balance124 (by positivity) (by positivity) (by positivity) (by exact_mod_cast z)
    dense (sum_filter_add_sum_filter_not S safe _) good (bad124 U B W bad) cap

theorem outgoing124 (finite : H1) {a : ℕ → ℕ} (ha : StrictMono a)
    (free : ∀ i b : ℕ, 1 < b → ∀ j : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a j)
    {m : ℕ} (mp : 0 < m) :
    ∀ d : ℕ, 0 < d → ∃ E N₀ : ℕ, ∀ N ≥ N₀,
      (Nat.log 2 N : ℚ) ≤ m * (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x) →
      (Nat.log 2 N : ℚ) ≤ E * (∑ x ∈ (Icc 1 N).filter (fun x =>
        (∃ j, a j = x) ∧ ¬ ∃ j, a j = x+d), (1:ℚ)/x) := by
  intro d dp
  obtain ⟨L,_,_,powers⟩ := finite m d mp dp
  obtain ⟨K,E,N₀,hK,_,_,bound⟩ := powers 1
  refine ⟨E,N₀,?_⟩
  intro N hN mass
  have eq : (Icc 1 N).filter (fun x =>
      (∃ j, a j = x) ∧ ((¬ ∃ j, a j = x+d) ∨
        ∃ i r v : ℕ, a i = x ∧ 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v)) =
      (Icc 1 N).filter (fun x => (∃ j, a j = x) ∧ ¬ ∃ j, a j = x+d) := by
    refine filter_congr fun x _ => ⟨?_,fun h => ⟨h.1,.inl h.2⟩⟩
    rintro ⟨hx,h|⟨i,r,v,_,hr,_,hit⟩⟩
    · exact ⟨hx,h⟩
    have big : 1 < K^r := hK.trans_le (Nat.le_self_pow hr.ne' _)
    exact (free i _ big v hit).elim
  rw [← eq]
  exact bound a ha N hN mass

theorem transfer124 (finite : H1) (residual : H2) (a : ℕ → ℕ)
    (ap : ∀ n, 0 < a n) (ha : StrictMono a)
    (free : ∀ i b : ℕ, 1 < b → ∀ j : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a j)
    (m : ℕ) (mp : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (m : ℚ) *
      (∑ i ∈ (range (N+1)).filter (fun i => a i ≤ N), (1:ℚ)/(a i)) ≤
      (Nat.log 2 N : ℚ) := by
  have count (N : ℕ) :
      (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x) =
      (∑ i ∈ (range (N+1)).filter (fun i => a i ≤ N), (1:ℚ)/(a i)) := by
    have eq : (Icc 1 N).filter (fun x => ∃ j, a j = x) =
        ((range (N+1)).filter (fun i => a i ≤ N)).image a := by
      ext x
      simp only [mem_filter, mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨⟨_,hi⟩,i,rfl⟩
        exact ⟨i,⟨Nat.lt_succ_of_le ((ha.id_le i).trans hi),hi⟩,rfl⟩
      · rintro ⟨i,⟨_,hi⟩,rfl⟩
        exact ⟨⟨ap i,hi⟩,i,rfl⟩
    rw [eq, sum_image ha.injective.injOn]
  by_contra! no
  have mass : ∀ n : ℕ, ∃ N ≥ n,
      (Nat.log 2 N : ℚ) ≤ m * (∑ x ∈ (Icc 1 N).filter (fun x => ∃ j, a j = x), (1:ℚ)/x) := by
    intro n
    obtain ⟨N,hN,big⟩ := no n
    exact ⟨N,hN,by rw [count]; exact big.le⟩
  obtain ⟨i,b,j,hb,hit⟩ := residual m mp a ap ha mass (outgoing124 finite ha free mp)
  exact free i b hb j hit

theorem gaps124 (finite : H1) (residual : H2)
    (S : ℕ → ℕ) (_s0 : S 0 = 0) (rise : ∀ n, S n < S (n+1))
    (inc : ∀ n : ℕ, S (n+1)-S n < S (n+2)-S (n+1))
    (avoid : ∀ i j k : ℕ, j < k → k ≤ i → S (i+1) + S j ≠ S i + S k) :
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, (m : ℚ) *
      (∑ i ∈ (range (N+1)).filter (fun i => S (i+1)-S i ≤ N),
        (1:ℚ)/((S (i+1)-S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ) := by
  let a (n : ℕ) := S (n+1)-S n
  have ha : StrictMono a := strictMono_nat_of_lt_succ inc
  have ap (n : ℕ) : 0 < a n := Nat.sub_pos_iff_lt.mpr (rise n)
  have mono := (strictMono_nat_of_lt_succ rise).monotone
  apply transfer124 finite residual a ap ha
  intro i b bb j eq
  have last : a (i+(b-1)) < a j := by
    rw [← eq,show b = (b-1)+1 by omega,sum_range_succ]
    have lt : 0 < ∑ l ∈ range (b-1), a (i+l) :=
      sum_pos (fun l _ => ap _) ⟨0,mem_range.mpr (by omega)⟩
    exact Nat.lt_add_of_pos_left lt
  have upto := ha.lt_iff_lt.mp last
  apply avoid j i (i+b) (by omega) (by omega)
  unfold a at eq
  rw [sum_gap_eq_sub mono i b] at eq
  have l := mono (Nat.le_add_right i b)
  have h := rise j
  omega

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_ii_R1.H2 := by
  exact gaps124

end OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R2
