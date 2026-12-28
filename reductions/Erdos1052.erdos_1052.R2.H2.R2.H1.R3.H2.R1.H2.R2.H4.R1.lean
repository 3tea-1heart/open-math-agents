import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R2.H4.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R2.H4
-- Credit: @Rahpaka
-- Source: https://www.erdosproblems.com/1052
-- Source: S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part,
-- https://www.fq.math.ca/Scanned/27-5/graham.pdf (background on prime chains).
-- Credit: @ubuwaits for the completion setup and the factorization at two
-- in seed_divisibility, reused in extract_core.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R2.lean
-- Credit: @adammcarter and @ubuwaits for the imported prime power product.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.lean
-- Credit: @DPS0340 for the parent valuation formulation of the cross-factor step.

/-
Write X = 2^(2k+1), W = 2^(k+1), L = X+1-W and M = X+1+W.
The upper factor M has its own completion on a subset of the simple
primes, with integer output D dividing 2 X² c. The remaining factors
give D L ≤ 2 X². As D exceeds X, its normalized value D/X lies on the
grid of mesh 1/2^e with e = floor(log₂ c). For k ≥ e+2 there is no point between
2 and 2 X/L on this grid, excluding 2 and including the right endpoint.

Thus only a single seed M and a fixed dyadic ratio in (1,2] need be
studied. Neither hypothesis involves the lower factor, the core, the
valuation laws, or a bound on pairs. Both are still assumptions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2_H4_R1

open Finset

/-- Endpoint case. Can the upper factor be completed to twice the central
power of two for arbitrarily large k? -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (k : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2^(2*k+1) + 1 + 2^(k+1)) * (∏ p ∈ T, (1+p)) =
      (2 * 2^(2*k+1)) * (∏ p ∈ T, p) → k ≤ K

/-- Interior case. Fix one dyadic ratio strictly between one and two. -/
def H2 : Prop :=
  ∀ e z : ℕ, 2^e < z → z < 2 * 2^e →
    ∃ K : ℕ, ∀ (k : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      2^e * ((2^(2*k+1) + 1 + 2^(k+1)) * (∏ p ∈ T, (1+p))) =
        (z * 2^(2*k+1)) * (∏ p ∈ T, p) → k ≤ K

/-- Project any chosen divisor A of the initial coefficient onto a subset
of the prime support. Both new output coefficients are integers. -/
lemma project (S : Finset ℕ) (A B V : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (he : A * B * (∏ p ∈ S, (1+p)) = V * ∏ p ∈ S, p) :
    ∃ T ⊆ S, ∃ D : ℕ, D ∣ V ∧ A ≤ D ∧ D * B ≤ V ∧
      A * (∏ p ∈ T, (1+p)) = D * ∏ p ∈ T, p := by
  let F := S.powerset.filter fun T => (∏ p ∈ T, p) ∣ A * (∏ p ∈ T, (1+p))
  have hf : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image F Finset.card hf
  obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hT
  have sub := Finset.mem_powerset.mp ht
  obtain ⟨D,hD⟩ := hd
  rw [mul_comm _ D] at hD
  have pos (W : Finset ℕ) (hw : W ⊆ S) : 0 < ∏ p ∈ W, p :=
    Finset.prod_pos fun p h => (hp p (hw h)).pos
  have mono (W : Finset ℕ) : (∏ p ∈ W, p) ≤ ∏ p ∈ W, (1+p) :=
    Finset.prod_le_prod' fun p _ => by omega
  have rest : D * B * (∏ p ∈ S \ T, (1+p)) = V * ∏ p ∈ S \ T, p := by
    apply Nat.eq_of_mul_eq_mul_right (pos T sub)
    calc
      _ = B * (∏ p ∈ S \ T, (1+p)) * (D * ∏ p ∈ T, p) := by ac_rfl
      _ = A * B * ((∏ p ∈ S \ T, (1+p)) * ∏ p ∈ T, (1+p)) := by rw [← hD]; ac_rfl
      _ = _ := by rw [Finset.prod_sdiff sub, he, mul_assoc, Finset.prod_sdiff sub]
  have cop : Nat.Coprime D (∏ p ∈ S \ T, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp h
    apply Nat.Coprime.symm
    apply (hp p hs).coprime_iff_not_dvd.mpr
    rintro ⟨x,hx⟩
    have hi : insert p T ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hs sub),?_⟩
      rw [Finset.prod_insert hn, Finset.prod_insert hn]
      refine ⟨x * (1+p),?_⟩
      calc
        _ = (A * (∏ q ∈ T, (1+q))) * (1+p) := by ac_rfl
        _ = _ := by rw [hD,hx]; ac_rfl
    have := hmax _ hi
    rw [Finset.card_insert_of_notMem hn] at this
    omega
  refine ⟨T,sub,D,cop.dvd_of_dvd_mul_right (rest ▸ dvd_mul_of_dvd_left (dvd_mul_right D B) _),
    ?_,?_,hD⟩
  · apply Nat.le_of_mul_le_mul_right _ (pos T sub)
    rw [← hD]
    exact Nat.mul_le_mul_left A (mono T)
  · apply Nat.le_of_mul_le_mul_right _ (pos (S \ T) Finset.sdiff_subset)
    rw [← rest]
    exact Nat.mul_le_mul_left _ (mono _)

/-- A divisor larger than the reference power of two has a controlled
denominator after normalization. Its exponent is at most floor(log₂ c). -/
lemma grid {D c m n e : ℕ} (hc : 0 < c) (he : c < 2^(e+1)) (hd : D ∣ 2^n * c) (hl : 2^m < D) :
    ∃ z : ℕ, 2^e < z ∧ 2^e * D = z * 2^m := by
  obtain ⟨d,r,hp,hr,heq⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp
  have hle : 2^m < 2^(e+1+i) := by
    rw [pow_add, mul_comm]
    exact hl.trans_le (heq ▸ Nat.mul_le_mul_left _ ((Nat.le_of_dvd hc hr).trans he.le))
  have hm : m ≤ e+i := by
    by_contra! h
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e+1+i ≤ m)).not_gt hle
  have hdv : 2^m ∣ 2^e * D := by
    rw [← heq, ← mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hm) r
  obtain ⟨z,hz⟩ := hdv
  rw [mul_comm _ z] at hz
  refine ⟨z,?_,hz⟩
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos e)).not_ge
    (hz ▸ Nat.mul_le_mul_right _ h)

/-- For k beyond the chosen scale, the upper bound for the normalized
coefficient rounds down to exactly two. -/
lemma round_down {c k D L X W z : ℕ} (hk : c+2 ≤ k) (hw : 0 < W)
    (hx : X = 2^k * W) (hl : L + W = X + 1) (hd : D * L ≤ 2 * X * X)
    (hz : 2^c * D = z * X) : z ≤ 2 * 2^c := by
  have xp : 0 < X := hx.symm ▸ Nat.mul_pos (Nat.two_pow_pos k) hw
  have hb : 2 * 2^c + 1 < 2^k := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [pow_add]
    have := Nat.two_pow_pos c
    omega
  have hw' : (2 * 2^c + 1) * W < X := by
    rw [hx]
    exact Nat.mul_lt_mul_of_pos_right hb hw
  have hu : z * L ≤ 2 * 2^c * X := by
    apply Nat.le_of_mul_le_mul_right _ xp
    calc
      z * L * X = z * X * L := by ac_rfl
      _ = 2^c * (D * L) := by rw [← hz, mul_assoc]
      _ ≤ 2^c * (2 * X * X) := Nat.mul_le_mul_left _ hd
      _ = _ := by ac_rfl
  by_contra! h
  have hh := (Nat.mul_le_mul_right L (show 2 * 2^c + 1 ≤ z by omega)).trans hu
  nlinarith only [hw',hh,congrArg (fun v => (2 * 2^c+1)*v) hl,
    Nat.zero_le (2^c)]

/-- At a fixed scale there are only finitely many possible numerators. -/
lemma uniform (h₁ : H1) (h₂ : H2) (e : ℕ) :
    ∃ K : ℕ, ∀ (k z : ℕ) (T : Finset ℕ), 2^e < z → z ≤ 2 * 2^e →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      2^e * ((2^(2*k+1) + 1 + 2^(k+1)) * (∏ p ∈ T, (1+p))) =
        (z * 2^(2*k+1)) * (∏ p ∈ T, p) → k ≤ K := by
  have point (z : ℕ) : ∃ K : ℕ, ∀ (k : ℕ) (T : Finset ℕ), 2^e < z → z ≤ 2 * 2^e →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      2^e * ((2^(2*k+1) + 1 + 2^(k+1)) * (∏ p ∈ T, (1+p))) =
        (z * 2^(2*k+1)) * (∏ p ∈ T, p) → k ≤ K := by
    by_cases hi : 2^e < z ∧ z < 2 * 2^e
    · obtain ⟨K,hK⟩ := h₂ e z hi.1 hi.2
      exact ⟨K,fun k T _ _ => hK k T⟩
    obtain ⟨K,hK⟩ := h₁
    refine ⟨K,fun k T hz hz' hp he => hK k T hp ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e)
    rw [he, show z = 2 * 2^e by omega, mul_comm 2 (2^e)]
    simp only [mul_assoc]
  choose f hf using point
  refine ⟨(Finset.Icc 0 (2 * 2^e)).sup f, fun k z T hz hz' hp he => ?_⟩
  exact (hf z k T hz hz' hp he).trans
    (Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hz'⟩))

lemma extract_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    ∃ w ≥ c, (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (2^a+1) * w := by
  have hb : (2:ℕ)^a*c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
  have h2b : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _,hb⟩
  have hval : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hb
  rw [← Finset.mul_prod_erase _ _ h2b, hval] at hprod
  have hi := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hprod
  refine ⟨∏ p ∈ (2^a*c).primeFactors.erase 2, (1+p^(2^a*c).factorization p),?_,?_⟩
  · refine le_trans hi.ge (Finset.prod_le_prod' (s := (2^a*c).primeFactors.erase 2)
      (f := fun p => p^(2^a*c).factorization p)
      (g := fun p => 1+p^(2^a*c).factorization p) (fun _ _ => Nat.le_add_left _ _))
  · rw [← Finset.mul_prod_erase _ _ h2b,hval,add_comm 1 (2^a)]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2.H4 := by
  intro h₁ h₂ _ _ _ c hc _
  let e := Nat.log 2 c
  have scale : c < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
  obtain ⟨K,hK⟩ := uniform h₁ h₂ e
  refine ⟨2^(2 * (K+e+2)+1) + 1 + 2^(K+e+2+1),?_⟩
  intro a S b u k L M ha _ hsub hs he ham p r _ _ _ _ _ _ _ hcross
  have ha' : a = 4*k+2 := by unfold k; omega
  let X := 2^(2*k+1)
  let W := 2^(k+1)
  have hw : 0 < W := Nat.two_pow_pos _
  have hx : X = 2^k * W := by
    unfold X W
    rw [← pow_add, show k+(k+1) = 2*k+1 by omega]
  obtain ⟨hle,hfac,_⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.aurifeuillean_factorization
    (k := k) (by omega)
  have hl : L + W = X + 1 := Nat.sub_add_cancel (hle.trans (Nat.le_succ _))
  have hf : L * M = 2^a+1 := hfac.trans (by rw [← ha'])
  have hsq : 2^a = X * X := by
    unfold X
    rw [← pow_add, show 2*k+1+(2*k+1) = a by omega]
  have hk : k ≤ K+e+2 := by
    by_cases hsmall : k < e+2
    · omega
    obtain ⟨w,hwc,hu⟩ := extract_core (show 0 < a by omega) hc
    have hu' : u = M * (L * w) := hu.trans (by rw [← hf]; ac_rfl)
    rw [hu'] at he
    obtain ⟨T,ht,D,hd,hm,hb,heq⟩ :=
      project S M (L*w) (2*b) (fun q hq => (hs q hq).1) he
    have hd' : D ∣ 2^(a+1) * c := by
      rw [pow_succ',mul_assoc]
      exact hd
    have hdl : D * L ≤ 2 * X * X := by
      apply Nat.le_of_mul_le_mul_right _ hc.pos
      calc
        D * L * c ≤ D * L * w := Nat.mul_le_mul_left _ hwc
        _ ≤ 2 * b := by rw [mul_assoc]; exact hb
        _ = _ := by unfold b; rw [hsq]; simp only [mul_assoc]
    have hmd : X < D := lt_of_lt_of_le (by change X < X+1+W; omega) hm
    obtain ⟨z,hz,heD⟩ := grid hc.pos scale hd' hmd
    have hz' := round_down (by omega : e+2 ≤ k) hw hx hl hdl heD
    have hp : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := by
      intro q hq
      have hq3 := (Finset.mem_Icc.mp (hsub (ht hq))).1
      exact ⟨(hs q (ht hq)).1,by omega⟩
    have hkk : k ≤ K := by
      apply hK k z T hz hz' hp
      change 2^e * (M * (∏ q ∈ T, (1+q))) = (z * X) * (∏ q ∈ T, q)
      rw [heq,← mul_assoc,heD]
    omega
  have hm0 : 0 < M := hw.trans_le (Nat.le_add_left W (X+1))
  have hmin : min p r ≤ M := by
    rcases hcross with h|h
    · exact (min_le_right p r).trans (Nat.le_of_dvd hm0 h.2)
    · exact (min_le_left p r).trans (Nat.le_of_dvd hm0 h.1)
  exact hmin.trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) 1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2_H4_R1
