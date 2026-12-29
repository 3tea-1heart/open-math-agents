import OMAReductions.R_Erdos839_erdos_839_parts_i_R1_H2_R2
import Mathlib

-- Reduction Erdos839.erdos_839.parts.i.R1.H2.R2.H2.R2 of step Erdos839.erdos_839.parts.i.R1.H2.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2_H2_R2

open Finset
open scoped Classical

/- The first hypothesis is proved below in finite839.
If the terms are at most C*(n+1), sample each integer m at several
scales by taking m / K^j. A repeated pair (period span, residue) at
regular starts forces a consecutive sum to be a term. Counting these
samples bounds the density of regular starts. This excludes every
fixed period even when the exceptions have lower density zero.
The second hypothesis, concerning sequences with all shifts irregular,
remains open. The nonconvexity condition is not needed in this reduction.
Source: https://www.erdosproblems.com/839, part (i).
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

lemma combine839 {P C D G n H B : ℕ} (dp : 0 < D) (de : D=2*(P*C))
    (h : D*n ≤ D*G + P*(C*(n+P+1)) + D*((H+1)*B)) :
    n ≤ 2*G + (P+1) + 2*((H+1)*B) := by
  apply (mul_le_mul_iff_right₀ (by omega : 0 < P*C)).mp
  rw [de] at h
  linarith only [h]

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

theorem conflict839 {a : ℕ → ℕ} (ha : StrictMono a)
    {P d b i j H : ℕ} (pp : 0 < P) (dp : 0 < d) (bb : 1 < b) (dv : P*d ∣ b-1)
    (free : ∀ v : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a v)
    (wide : b*b*d*P ≤ H) (lo : ∀ l ≤ H, a (i+l+P) = a (i+l)+d)
    (hi : ∀ l ≤ H, a (j+l+P) = a (j+l)+d)
    (lb : b*a i ≤ a j) (ub : a j < b*(a i+1)) (res : a i % d = a j % d) : False := by
  let S := ∑ l ∈ range b, a (i+l)
  have bh : b ≤ H := calc
    b ≤ b*b := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ b*b*d := Nat.le_mul_of_pos_right _ dp
    _ ≤ b*b*d*P := Nat.le_mul_of_pos_right _ pp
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
  have rh : r*P ≤ H := (Nat.mul_le_mul_right P rb).trans
    ((Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right _ dp)).trans wide)
  have hit := period839 hi r 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero,rd,Nat.add_sub_of_le lower] at hit
  exact free (j+r*P) hit.symm

/-- A start with short span and no gap mismatch in its window carries
a constant translation across the entire window. -/
theorem good839 {a : ℕ → ℕ} (ha : StrictMono a) {P D H n : ℕ} (K L : ℕ)
    (pp : 0 < P) (dp : 0 < D) :
    let B := (range (n+H)).filter fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v)
    let G := (range n).filter fun i => a (i+P)-a i ≤ D ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (i+l)) ≠ a v) ∧
      ∀ l ≤ H, a (i+l+P) = a (i+l) + (a (i+P)-a i)
    D*n ≤ D*G.card + P*a (n+P) + D*((H+1)*B.card) := by
  intro B G
  let X := (range n).filter fun i => D < a (i+P) - a i
  let T := ((range (H+1)) ×ˢ B).image (fun z => z.2 - z.1)
  have size : T.card ≤ (H+1)*B.card := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
  have cover : range n ⊆ G ∪ X ∪ T := by
    intro i hi
    by_cases it : i ∈ T
    · exact mem_union_right _ it
    refine mem_union_left _ ?_
    rcases lt_or_ge D (a (i+P) - a i) with big|small
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,big⟩)
    have clear : (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (i+l)) ≠ a v) := by
      intro r hr up v hit
      apply it
      have j : i ∈ B := mem_filter.mpr
        ⟨mem_range.mpr (by have := mem_range.mp hi; omega),.inr ⟨r,v,hr,up,hit⟩⟩
      exact mem_image.mpr ⟨(0,i),mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos H),j⟩,rfl⟩
    refine mem_union_left _ (mem_filter.mpr ⟨hi,small,clear,?_⟩)
    intro l hl
    induction l with
    | zero =>
      simp only [Nat.add_zero]
      exact (Nat.add_sub_of_le (ha (show i < i+P by omega)).le).symm
    | succ l ih =>
      have prev := ih (by omega)
      have same : a (i+l+P+1) - a (i+l+P) = a (i+l+1) - a (i+l) := by
        by_contra bad
        apply it
        have j : i+l ∈ B := mem_filter.mpr
          ⟨mem_range.mpr (by have := mem_range.mp hi; omega),.inl bad⟩
        exact mem_image.mpr ⟨(l,i+l),mem_product.mpr ⟨mem_range.mpr (by omega),j⟩,
          Nat.add_sub_cancel i l⟩
      have l1 : a (i+l) < a (i+l+1) := ha (Nat.lt_succ_self _)
      have l2 : a (i+l+P) < a (i+l+P+1) := ha (Nat.lt_succ_self _)
      rw [show i+l.succ+P = i+l+P+1 by omega, show i+l.succ = i+l+1 by omega]
      omega
  have large : D*X.card ≤ P*a (n+P) := by
    have lower : D*X.card ≤ ∑ i ∈ range n, (a (i+P) - a i) := by
      calc
        _ = ∑ _ ∈ X, D := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
        _ ≤ ∑ i ∈ X, (a (i+P) - a i) :=
          sum_le_sum fun i hi => (mem_filter.mp hi).2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have shifted : (∑ i ∈ range n, (a (i+P) - a i)) + (∑ i ∈ range n, a i) =
        ∑ i ∈ range n, a (P+i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      rw [Nat.sub_add_cancel (ha (show i < i+P by omega)).le, Nat.add_comm i P]
    have balance := sum_range_add a P n
    rw [Nat.add_comm P n, sum_range_add a n P] at balance
    have last : (∑ i ∈ range P, a (n+i)) ≤ P*a (n+P) := by
      calc
        _ ≤ ∑ _ ∈ range P, a (n+P) :=
          sum_le_sum fun i hi => ha.monotone (Nat.add_le_add_left (mem_range.mp hi).le n)
        _ = _ := by rw [sum_const,smul_eq_mul,card_range]
    omega
  have count : n ≤ G.card + X.card + (H+1)*B.card := by
    have h := (card_le_card cover).trans (card_union_le _ _)
    rw [card_range] at h
    exact h.trans (Nat.add_le_add (card_union_le _ _) size)
  have total := mul_le_mul_of_nonneg_left count dp.le
  rw [Nat.mul_add,Nat.mul_add] at total
  omega

-- Each admitted quotient x contributes its full block of K^i integers.
-- After reversing the summation, each integer is counted at most C times.
theorem dilate839 {X K L C : ℕ} (kp : 0 < K) (G : ℕ → Finset ℕ)
    (bd : ∀ i < L, ∀ x ∈ G i, x < X / K^i)
    (few : ∀ m < X, ((range L).filter fun i => m / K^i ∈ G i).card ≤ C) :
    (∑ i ∈ range L, (G i).card * K^i) ≤ X*C := by
  have row (i : ℕ) (hi : i ∈ range L) :
      (G i).card * K^i ≤ ((range X).filter fun m => m / K^i ∈ G i).card := by
    have d : 0 < K^i := pow_pos kp _
    let f := fun v : ℕ × ℕ => v.2 + v.1 * K^i
    have quot (v : ℕ × ℕ) (hv : v ∈ G i ×ˢ range (K^i)) : f v / K^i = v.1 := by
      have small := mem_range.mp (mem_product.mp hv).2
      unfold f
      rw [Nat.add_mul_div_right _ _ d, Nat.div_eq_of_lt small, zero_add]
    refine le_trans (b := (G i ×ˢ range (K^i)).card) (by rw [card_product, card_range]) ?_
    apply card_le_card_of_injOn f
    · intro v hv
      obtain ⟨hit,rem⟩ := mem_product.mp hv
      have full := (Nat.le_div_iff_mul_le d).mp (Nat.succ_le_of_lt (bd i (mem_range.mp hi) v.1 hit))
      rw [Nat.succ_mul] at full
      refine mem_filter.mpr ⟨mem_range.mpr ?_, (quot v hv).symm ▸ hit⟩
      have lt := mem_range.mp rem
      unfold f
      omega
    · intro v hv w hw eq
      have same : v.1 = w.1 := by rw [← quot v hv, ← quot w hw, eq]
      refine Prod.ext same ?_
      unfold f at eq
      rw [same] at eq
      exact Nat.add_right_cancel eq
  calc
    _ ≤ ∑ i ∈ range L, ((range X).filter fun m => m / K^i ∈ G i).card := sum_le_sum row
    _ = ∑ m ∈ range X, ((range L).filter fun i => m / K^i ∈ G i).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _m ∈ range X, C := sum_le_sum fun m hm => few m (mem_range.mp hm)
    _ = X*C := by rw [sum_const, card_range, smul_eq_mul]

/-- A fixed integer has few dilated quotients supporting long periodic
windows. Their period spans and residues must all be distinct as pairs. -/
theorem few839 {a : ℕ → ℕ} (ha : StrictMono a)
    {P D K H L : ℕ} (pp : 0 < P) (kp : 1 < K) (base : P*D.factorial ∣ K-1)
    (wide : K^L*K^L*D*P ≤ H) (G : ℕ → Finset ℕ)
    (tagged : ∀ i < L, ∀ x ∈ G i, ∃ t d : ℕ, a t = x ∧ 0 < d ∧ d ≤ D ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (t+l)) ≠ a v) ∧
      ∀ l ≤ H, a (t+l+P) = a (t+l) + d)
    (m : ℕ) :
    ((range L).filter fun i => m / K^i ∈ G i).card ≤ (D+1)*(D+1) := by
  let A := (range L).filter fun i => m / K^i ∈ G i
  have tags : ∀ i ∈ A, ∃ t d : ℕ, a t = m / K^i ∧ 0 < d ∧ d ≤ D ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (t+l)) ≠ a v) ∧
      ∀ l ≤ H, a (t+l+P) = a (t+l) + d := by
    intro i hi
    obtain ⟨il,g⟩ := mem_filter.mp hi
    exact tagged i (mem_range.mp il) _ g
  choose! t d hit pos le clear run using tags
  let tag (i : ℕ) := (d i,a (t i) % d i)
  have diff (i j : ℕ) (ai : i ∈ A) (aj : j ∈ A) (ij : i < j)
      (eq : tag i = tag j) : False := by
    have same : d i = d j := congrArg Prod.fst eq
    have res : a (t j) % d j = a (t i) % d i := congrArg Prod.snd eq.symm
    rw [same] at res
    obtain ⟨bb,dv,lb,ub⟩ := bars839 (m := m) kp base ij (pos j aj) (le j aj)
    have jl := mem_range.mp (mem_filter.mp aj).1
    have b : K^(j-i) ≤ K^L := Nat.pow_le_pow_right (by omega) (by omega)
    have fit := (Nat.mul_le_mul_right P
      (Nat.mul_le_mul (Nat.mul_le_mul b b) (le j aj))).trans wide
    apply conflict839 ha pp (pos j aj) bb dv
      (clear j aj (j-i) (by omega) (by omega)) fit (run j aj) _ _ _ res
    · simpa only [same] using run i ai
    · rw [hit j aj,hit i ai];exact lb
    · rw [hit j aj,hit i ai];exact ub
  have inj : Set.InjOn tag (A : Set ℕ) := by
    intro i ai j aj eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (diff i j ai aj l eq).elim
    · rfl
    · exact (diff j i aj ai l eq.symm).elim
  have sub : A.image tag ⊆ range (D+1) ×ˢ range (D+1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have a1 := le i hi
    have a2 := Nat.mod_lt (a (t i)) (pos i hi)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a1),
      mem_range.mpr (lt_trans a2 (Nat.lt_succ_of_le a1))⟩
  have bd := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at bd
  exact bd

/-- Uniform quantitative lower bound for gap mismatches under a
linear bound on the values. The proof uses no bound on individual gaps. -/
theorem front839 {a : ℕ → ℕ} (ha : StrictMono a)
    {C P : ℕ} (cp : 0 < C) (bound : ∀ n : ℕ, a n ≤ C*(n+1)) (pp : 0 < P) {q : ℕ} (qp : 0 < q) (X : ℕ) :
    let D := 2*(P*C)
    let K := 1+P*D.factorial*q
    let L := 4*C*((D+1)*(D+1))
    let R := K^L
    let H := R*R*D*P
    let B := (range (X+H)).filter fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v)
    X ≤ 2*C*R*(P+2+2*((H+1)*B.card)) + R := by
  intro D K L R H B
  have dp : 0 < D := by unfold D;positivity
  have kp : 1 < K := by
    have := Nat.mul_pos (Nat.mul_pos pp (Nat.factorial_pos D)) qp
    unfold K;omega
  have kpos : 0 < K := by omega
  have lp : 0 < L := by unfold L; positivity
  let n (i : ℕ) := (X / K^i) / C
  let F (i : ℕ) := (range (n i)).filter fun j =>
    a (j+P)-a j ≤ D ∧
    (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (j+l)) ≠ a v) ∧ ∀ l ≤ H, a (j+l+P) = a (j+l) + (a (j+P)-a j)
  let G (i : ℕ) := (F i).image a
  have g : ∀ i < L, ∀ x ∈ G i, ∃ t d : ℕ, a t = x ∧ 0 < d ∧ d ≤ D ∧
      (∀ r : ℕ, 0 < r → r ≤ L → ∀ v : ℕ, (∑ l ∈ range (K^r), a (t+l)) ≠ a v) ∧
      ∀ l ≤ H, a (t+l+P) = a (t+l) + d := by
    intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨j,a (j+P)-a j,rfl,Nat.sub_pos_of_lt (ha (by omega)),(mem_filter.mp hj).2⟩
  have within : ∀ i < L, ∀ x ∈ G i, x < X / K^i + 1 := by
    intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have l : j+1 ≤ n i := mem_range.mp (mem_filter.mp hj).1
    have u := (bound j).trans ((Nat.mul_le_mul_left C l).trans (Nat.mul_div_le _ _))
    exact Nat.lt_succ_of_le u
  let W := X + R
  have widened : ∀ i < L, ∀ x ∈ G i, x < W / K^i := by
    intro i il x hx
    have sm : K^i ≤ R := Nat.pow_le_pow_right kpos il.le
    have w : X+K^i ≤ W := Nat.add_le_add_left sm X
    have v : (X+K^i) / K^i ≤ W / K^i := Nat.div_le_div_right w
    rw [Nat.add_div_right _ (pow_pos kpos i)] at v
    exact (within i il x hx).trans_le v
  have base : P*D.factorial ∣ K-1 := by unfold K;rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _
  have total : (∑ i ∈ range L, (G i).card * K^i) ≤ W*((D+1)*(D+1)) :=
    dilate839 kpos G widened (fun m _ => few839 ha pp kp base (le_refl H) G g m)
  let Z := P+2+2*((H+1)*B.card)
  have lower (i : ℕ) (il : i ∈ range L) :
      X ≤ 2*C*((G i).card*K^i) + C*R*Z := by
    let Bi := (range (n i+H)).filter fun j => a (j+P+1) - a (j+P) ≠ a (j+1) - a j ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (j+l)) = a v)
    have sub : Bi ⊆ B := by
      have nx : n i ≤ X := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      intro j hj
      have t := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp t.1)
        (Nat.add_le_add_right nx H)),t.2⟩
    have b : D*n i ≤ D*(F i).card + P*a (n i+P) + D*((H+1)*Bi.card) :=
      good839 ha K L pp dp
    have u : n i ≤ 2*(F i).card + (P+1) + 2*((H+1)*B.card) :=
      combine839 dp rfl (b.trans (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left P (bound _)) _)
        (Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ (card_le_card sub)))))
    have v : n i+1 ≤ 2*(G i).card+Z := by
      unfold G Z
      rw [card_image_of_injective _ ha.injective]
      omega
    have div : X < (n i+1)*(K^i*C) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < K^i*C)).mp
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.lt_succ_self _
    have sm : K^i ≤ R := Nat.pow_le_pow_right kpos (mem_range.mp il).le
    calc
      X ≤ (2*(G i).card+Z)*(K^i*C) := div.le.trans (Nat.mul_le_mul_right _ v)
      _ = 2*C*((G i).card*K^i) + C*K^i*Z := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C sm)) _
  have s := sum_le_sum lower
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,card_range,smul_eq_mul] at s
  have t := Nat.mul_le_mul_left (2*C) total
  change X ≤ 2*C*R*Z + R
  apply (mul_le_mul_iff_right₀ lp).mp
  unfold W at t
  unfold L at s t ⊢
  linarith only [s,t]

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

/-- A positive fraction of indices must either break the proposed gap
period P or start a block whose sum is a term. One finite geometric
progression of block lengths suffices, with arbitrarily large base.
The number of lengths depends only on the linear bound and P. -/
def H1 : Prop :=
  ∀ C P : ℕ, 0 < C → 0 < P → ∃ L : ℕ, 0 < L ∧
    ∀ T : ℕ, ∃ K E : ℕ, 1 < K ∧ T < K ∧
    ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, a n ≤ C*(n+1)) →
      ∀ n : ℕ, n ≤ E * (1 + ((range n).filter
        (fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v))).card)

/-- Remaining problem. A linearly bounded increasing sequence has
a represented consecutive sum if every positive shift changes a positive
lower proportion of both the gap word and the range indicator. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∀ a : ℕ → ℕ, (∀ n, 0 < a n) → StrictMono a →
    (∀ n : ℕ, a n ≤ C*(n+1)) →
    (∀ P : ℕ, 0 < P → ∃ E : ℕ, ∀ n : ℕ, n ≤ E * (1 + ((range n).filter
      (fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i)).card)) →
    (∀ d : ℕ, 0 < d → ∃ E : ℕ, ∀ n : ℕ, n ≤ E * (1 + ((range n).filter
      (fun x => ¬ ((∃ j, a j = x) ↔ (∃ j, a j = x+d)))).card)) →
    ∃ i b j : ℕ, 1 < b ∧ (∑ l ∈ range b, a (i+l)) = a j

theorem finite839 : H1 := by
  intro C P cp pp
  let D := 2*(P*C)
  let L := 4*C*((D+1)*(D+1))
  have lp : 0 < L := by unfold L; positivity
  refine ⟨L,lp,fun T => ?_⟩
  let q := T+1
  let K := 1+P*D.factorial*q
  let R := K^L
  let H := R*R*D*P
  let U := H+R+2*C*R*(P+2)
  let V := 2*C*R*(2*(H+1))
  have qp : 0 < q := Nat.succ_pos T
  have large := Nat.le_mul_of_pos_left q (Nat.mul_pos pp (Nat.factorial_pos D))
  refine ⟨K,U+V,by unfold K;omega,by unfold K;unfold q at large ⊢;omega,?_⟩
  intro a ha bound n
  let z := ((range n).filter (fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v))).card
  change n ≤ (U+V)*(1+z)
  have bd : n ≤ U+V*z := by
    by_cases small : n ≤ H
    · unfold U;omega
    have est := front839 ha cp bound pp qp (n-H)
    change n-H ≤ 2*C*R*(P+2+2*((H+1)*((range (n-H+H)).filter
      (fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i ∨
          (∃ r v : ℕ, 0 < r ∧ r ≤ L ∧ (∑ l ∈ range (K^r), a (i+l)) = a v))).card)) + R at est
    rw [Nat.sub_add_cancel (by omega : H ≤ n)] at est
    change n-H ≤ 2*C*R*(P+2+2*((H+1)*z)) + R at est
    unfold U V
    linarith only [est, Nat.sub_add_cancel (by omega : H ≤ n)]
  linarith only [bd,Nat.zero_le (U*z),Nat.zero_le V]

/-- For each period P there is a uniform E such that the first n gaps
disagree with their P-shift at least n/E - 1 times. -/
theorem defects839 (h : H1) {a : ℕ → ℕ} (ha : StrictMono a)
    (free : ∀ i b : ℕ, 1 < b → ∀ j : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a j)
    {C P : ℕ} (cp : 0 < C) (bound : ∀ n : ℕ, a n ≤ C*(n+1)) (pp : 0 < P) :
    ∃ E : ℕ, ∀ n : ℕ, n ≤ E * (1 + ((range n).filter
      (fun i => a (i+P+1) - a (i+P) ≠ a (i+1) - a i)).card) := by
  obtain ⟨L,_,hL⟩ := h C P cp pp
  obtain ⟨K,E,kp,_,u⟩ := hL 1
  refine ⟨E,fun n => (u a ha bound n).trans (Nat.mul_le_mul_left E
    (Nat.add_le_add_left (card_le_card ?_) 1))⟩
  intro i hi
  obtain ⟨m,ne|⟨r,v,hr,_,eq⟩⟩ := mem_filter.mp hi
  · exact mem_filter.mpr ⟨m,ne⟩
  · exact (free i (K^r) (one_lt_pow₀ kp hr.ne') v eq).elim

/-- A periodic stretch of the range indicator forces the gaps to repeat
at an index shift independent of the number of terms in one period. -/
theorem ambient839 {a : ℕ → ℕ} (ha : StrictMono a) {d i : ℕ} (dp : 0 < d)
    (period : ∀ l ≤ (d.factorial+3)*d,
      (∃ j, a j = a i+l) ↔ (∃ j, a j = a i+l+d)) :
    a (i+d.factorial+1) - a (i+d.factorial) = a (i+1) - a i := by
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
  have liftTerm (r : ℕ) (hr : r ≤ d.factorial+1) :
      a (i+r+p) = a (i+r)+d ∧ a (i+r) ≤ a i+r*d := by
    induction r with
    | zero => simpa using base
    | succ r ih =>
      obtain ⟨step,bound⟩ := ih (by omega)
      have toNext := ha.monotone (show i+r.succ ≤ i+r+p by omega)
      have upper : a (i+r.succ) ≤ a i+r.succ*d := by rw [Nat.succ_mul];omega
      have dist := Nat.mul_le_mul_right d (show r.succ ≤ d.factorial+3 by omega)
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
  have localShift : ∀ r ≤ d.factorial+1, a (i+r+p) = a (i+r)+d :=
    fun r hr => (liftTerm r hr).1
  obtain ⟨q,hq⟩ := Nat.dvd_factorial pos pd
  have qp : q*p = d.factorial := by rw [hq,Nat.mul_comm]
  have zero := period839 localShift q 0 (by omega)
  have one := period839 localShift q 1 (by omega)
  rw [qp,Nat.add_zero,Nat.add_zero] at zero
  rw [qp,← Nat.add_assoc] at one
  omega

/-- For every positive integer shift, membership in the value set
and its translate disagree on a set of positive lower density. -/
theorem shift839 (h : H1) {a : ℕ → ℕ} (ha : StrictMono a)
    (free : ∀ i b : ℕ, 1 < b → ∀ j : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a j)
    {C d : ℕ} (cp : 0 < C) (bound : ∀ n : ℕ, a n ≤ C*(n+1)) (dp : 0 < d) :
    ∃ E : ℕ, ∀ n : ℕ, n ≤ E * (1 + ((range n).filter
      (fun x => ¬ ((∃ j, a j = x) ↔ (∃ j, a j = x+d)))).card) := by
  let W := (d.factorial+3)*d
  obtain ⟨U,hu⟩ := defects839 h ha free cp bound (Nat.factorial_pos d)
  let V := C*U*(W+1)
  refine ⟨V+C+W+1,fun n => ?_⟩
  let k := (n-(W+1))/C
  let A := (range n).filter (fun x => ¬ ((∃ j, a j = x) ↔ (∃ j, a j = x+d)))
  let B := (range k).filter (fun i =>
    a (i+d.factorial+1)-a (i+d.factorial) ≠ a (i+1)-a i)
  have bd : B.image a ⊆ (A ×ˢ range (W+1)).image (fun z => z.1-z.2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ik,ne⟩ := mem_filter.mp hi
    change i ∈ range k at ik
    have low : (i+1)*C ≤ n-(W+1) := (Nat.le_div_iff_mul_le cp).mp (mem_range.mp ik)
    have pos := Nat.mul_pos (Nat.succ_pos i) cp
    change 0 < (i+1)*C at pos
    have big : W+1 < n := Nat.sub_pos_iff_lt.mp (pos.trans_le low)
    have up := bound i
    rw [mul_comm] at up
    by_contra absent
    apply ne
    apply ambient839 ha dp
    intro l lh
    by_contra defect
    change l ≤ W at lh
    have mem : a i+l ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),defect⟩
    exact absent (mem_image.mpr ⟨(a i+l,l),mem_product.mpr ⟨mem,mem_range.mpr (by omega)⟩,
      Nat.add_sub_cancel _ _⟩)
  have count := (card_le_card bd).trans card_image_le
  rw [card_image_of_injective _ ha.injective,card_product,card_range] at count
  have kb : k ≤ U*(1+B.card) := hu k
  have ub : n-(W+1) < (k+1)*C := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  have g : k ≤ U*((W+1)*(1+A.card)) := by
    refine kb.trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (W+1) A.card]
    omega
  change n ≤ (V+C+W+1)*(1+A.card)
  have m := Nat.mul_le_mul_left C g
  have rest : n ≤ W+1+(k+1)*C := by omega
  unfold V
  linarith only [rest,m,Nat.zero_le A.card,Nat.zero_le (C*A.card),Nat.zero_le (W*A.card)]

/-- This transfer does not require the nonconvexity restriction in
the parent. In particular it works for all positive increasing sequences. -/
theorem transfer839 (finite : H1) (residual : H2)
    (a : ℕ → ℕ) (ap : ∀ n, 0 < a n) (ha : StrictMono a)
    (free : ∀ i b : ℕ, 1 < b → ∀ j : ℕ, (∑ l ∈ range b, a (i+l)) ≠ a j)
    (M N : ℕ) : ∃ n : ℕ, N ≤ n ∧ M*n < a n := by
  by_contra! h
  let C := M + a N + 1
  have cp : 0 < C := Nat.succ_pos _
  have bound (n : ℕ) : a n ≤ C*(n+1) := by
    rcases le_total N n with nl|nl
    · exact (h n nl).trans (Nat.mul_le_mul (by unfold C;omega) (by omega))
    · exact (ha.monotone nl).trans ((show a N ≤ C by unfold C;omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  obtain ⟨i,b,j,bb,eq⟩ := residual C cp a ap ha bound
    (fun _ pp => defects839 finite ha free cp bound pp)
    (fun _ dp => shift839 finite ha free cp bound dp)
  exact free i b bb j eq

theorem gaps839 (finite : H1) (residual : H2)
    (S : ℕ → ℕ) (s0 : S 0 = 0) (s1 : 1 ≤ S 1)
    (inc : ∀ n : ℕ, S (n+1)-S n < S (n+2)-S (n+1))
    (avoid : ∀ i j k : ℕ, j ≤ k → k < i → S (i+1)-S i ≠ S (k+1)-S j) :
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M*n < S (n+1)-S n := by
  let a (n : ℕ) := S (n+1)-S n
  have ha : StrictMono a := strictMono_nat_of_lt_succ inc
  have ap (n : ℕ) : 0 < a n :=
    lt_of_lt_of_le (show 0 < a 0 by unfold a;simp [s0];omega) (ha.monotone (Nat.zero_le n))
  have mono : Monotone S := monotone_nat_of_le_succ (fun i => (Nat.sub_pos_iff_lt.mp (ap i)).le)
  apply transfer839 finite residual a ap ha
  intro i b bb j eq
  have last : a (i+(b-1)) < a j := by
    rw [← eq,show b = (b-1)+1 by omega,sum_range_succ]
    have lt : 0 < ∑ l ∈ range (b-1), a (i+l) :=
      sum_pos (fun l _ => ap _) ⟨0,mem_range.mpr (by omega)⟩
    exact Nat.lt_add_of_pos_left lt
  have upto := ha.lt_iff_lt.mp last
  apply avoid j i (i+(b-1)) (by omega) upto
  rw [show i+(b-1)+1=i+b by omega,← sum_gap_eq_sub mono i b]
  exact eq.symm

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2.H2 := by
  intro h1 h2 S s0 s1 inc avoid _
  exact gaps839 h1 h2 S s0 s1 inc avoid

end OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2_H2_R2
