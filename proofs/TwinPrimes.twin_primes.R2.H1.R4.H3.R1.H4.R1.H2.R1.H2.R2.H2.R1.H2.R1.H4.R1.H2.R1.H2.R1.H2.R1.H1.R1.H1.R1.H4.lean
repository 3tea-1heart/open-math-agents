import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Uniform suppression of the genuine noncoprime correction in the H3
normalized upper certificate.  The positive roughness exponent is fixed
before the eventual x statement; the estimate does not assume a sign for
the original normalized signed defect. -/
open Filter Real Asymptotics
open scoped Topology
namespace H1StrictNoncoprime

theorem eventually_log_loss_pay {θ u K ε : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hu : 0 < u) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      K*(1+log (⌊x^θ⌋₊:ℝ))^2/(x^u-1) ≤ ε/log x := by
  let κ := ε/(8*(K+1))
  have hk1 : 0 < K+1 := by positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ' : 4*K*κ ≤ ε/2 := by
    calc
      _ ≤ (4*(K+1))*κ := by gcongr; linarith
      _ = _ := by dsimp only [κ]; field_simp [hk1.ne'] <;> ring
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) hu).bound hκ
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hu).eventually_ge_atTop 2,hsmall] with x hx hl hxu hs
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hl₀ : 0 < log x := zero_lt_one.trans_le hl
  have hd : 0 < x^u-1 := by linarith only [hxu]
  have hp : 1 ≤ x^θ := one_le_rpow hx hθ
  have hpf : (1:ℕ) ≤ ⌊x^θ⌋₊ := Nat.le_floor (by exact_mod_cast hp)
  have hpf' : (1:ℝ) ≤ ⌊x^θ⌋₊ := by exact_mod_cast hpf
  have hfl : (⌊x^θ⌋₊:ℝ) ≤ x :=
    (Nat.floor_le (rpow_nonneg hx₀.le θ)).trans ((rpow_le_rpow_of_exponent_le hx hθ₁).trans_eq (rpow_one x))
  have hlog : log (⌊x^θ⌋₊:ℝ) ≤ log x := log_le_log (zero_lt_one.trans_le hpf') hfl
  have hn : (1+log (⌊x^θ⌋₊:ℝ))^2 ≤ 4*(log x)^2 := by
    have h : 1+log (⌊x^θ⌋₊:ℝ) ≤ 2*log x := by linarith only [hlog,hl]
    refine (pow_le_pow_left₀ (by linarith only [log_nonneg hpf']) h 2).trans_eq ?_
    ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg hl₀.le 3),abs_of_nonneg (rpow_nonneg hx₀.le _)] at hs
  have hhalf : x^u/2 ≤ x^u-1 := by linarith only [hxu]
  apply (div_le_div_iff₀ hd hl₀).mpr
  calc
    _ ≤ (4*K)*(log x)^3 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK) hl₀.le).trans_eq (by ring)
    _ ≤ (4*K*κ)*x^u :=
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*K)).trans_eq (by ring)
    _ ≤ (ε/2)*x^u := mul_le_mul_of_nonneg_right hκ' (rpow_nonneg hx₀.le _)
    _ = ε*(x^u/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hε.le

end H1StrictNoncoprime

open Real Finset Filter
open scoped Classical BigOperators Topology
namespace H3AstraGeometry152
noncomputable section
private noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)

private theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩

private def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

private theorem mem_shell_interval {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]

private def switchingPrimes (w z : ℝ) : Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w

private theorem mem_switchingPrimes {r : ℕ} {w z : ℝ} :
    r ∈ switchingPrimes w z ↔ r.Prime ∧ 2 < r ∧ w ≤ (r : ℝ) ∧ (r : ℝ) < z := by
  rw [switchingPrimes, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hp, h₂, hz⟩ := mem_oddSievePrimes.mp h
    exact ⟨hp, h₂, le_of_not_gt (fun hw => hn (mem_oddSievePrimes.mpr ⟨hp, h₂, hw⟩)), hz⟩
  · rintro ⟨hp, h₂, hw, hz⟩
    exact ⟨mem_oddSievePrimes.mpr ⟨hp, h₂, hz⟩, fun h => hw.not_gt (mem_oddSievePrimes.mp h).2.2⟩

private abbrev SwitchedTuple := ℕ × ℕ × ℕ × ℕ × ℕ

private def switchedProduct : SwitchedTuple → ℕ
  | (q, r₁, r₂, r₃, n) => q*(r₁*r₂*r₃*n)

private def switchedShift (a : SwitchedTuple) : ℕ := switchedProduct a-2

private def switchedShellWith (x w z : ℝ) (Q : Finset ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : Finset SwitchedTuple :=
  let R := switchingPrimes w z
  (Q ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter (fun a =>
    let (_, r₁, r₂, r₃, n) := a
    r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ p ∈ n.primeFactors, r₂ ≤ p) ∧ keep (switchedShift a))

private def switchedShellCandidates (x w z : ℝ) (Q : Finset ℕ) : Finset SwitchedTuple :=
  switchedShellWith x w z Q (fun p => p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊)

private def switchedShellTuples (x w z : ℝ) (Q : Finset ℕ) : Finset SwitchedTuple :=
  switchedShellWith x w z Q (fun p => p ∈ shellPrimes x)

private theorem switchedShellTuples_eq_filter (x w z : ℝ) (Q : Finset ℕ) :
    switchedShellTuples x w z Q =
      (switchedShellCandidates x w z Q).filter (fun a => (switchedShift a).Prime) := by
  ext a
  rcases a with ⟨q, r₁, r₂, r₃, n⟩
  simp only [switchedShellTuples, switchedShellCandidates, switchedShellWith, shellPrimes,
    mem_filter]
  tauto

private theorem switchedShift_mem_shellInterval {x w z : ℝ} {Q : Finset ℕ} {a : SwitchedTuple}
    (ha : a ∈ switchedShellCandidates x w z Q) :
    switchedShift a ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ := by
  rcases a with ⟨q, r₁, r₂, r₃, n⟩
  exact (mem_filter.mp ha).2.2.2.2

private theorem switchedShift_add_two {x w z : ℝ} {Q : Finset ℕ} {a : SwitchedTuple}
    (ha : a ∈ switchedShellCandidates x w z Q) : switchedShift a+2 = switchedProduct a := by
  have h := (mem_Ioc.mp (switchedShift_mem_shellInterval ha)).1
  unfold switchedShift at h ⊢
  omega

private theorem prime_coprime_oddSieveProduct {q : ℕ} {z : ℝ} (hq : q.Prime) (hz : z ≤ q) :
    q.Coprime ((oddSievePrimes z).prod id) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hprime, _, hlt⟩ := mem_oddSievePrimes.mp hp
  have hne : q ≠ p := fun h => (not_lt_of_ge hz) (by simpa [h] using hlt)
  exact (Nat.coprime_primes hq hprime).mpr hne

private def sequenceSifted {ι:Type*} (I:Finset ι)(f:ι→ℕ)(P:Finset ℕ):ℝ :=
  ∑i∈I,if (f i).Coprime (P.prod id) then (1:ℝ) else 0
private theorem switchedShellTuples_card_le_sifted {x w z v : ℝ} (hx : 0 ≤ x) (hv : v ≤ x)
    (Q : Finset ℕ) :
    ((switchedShellTuples x w z Q).card : ℝ) ≤
      sequenceSifted (switchedShellCandidates x w z Q) switchedShift (oddSievePrimes v) := by
  let I := switchedShellCandidates x w z Q
  rw [switchedShellTuples_eq_filter]
  have hc : (((I.filter (fun a => (switchedShift a).Prime)).card : ℕ) : ℝ) =
      ∑ a ∈ I, if (switchedShift a).Prime then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  change ((I.filter (fun a => (switchedShift a).Prime)).card : ℝ) ≤ _
  rw [hc, sequenceSifted]
  apply sum_le_sum
  intro a ha
  by_cases hp : (switchedShift a).Prime
  · have hpx := ((mem_shell_interval hx).mp (switchedShift_mem_shellInterval ha)).1
    rw [if_pos hp, if_pos (prime_coprime_oddSieveProduct hp (hv.trans hpx.le))]
  · rw [if_neg hp]
    split <;> norm_num

private theorem primeFactors_card_le_of_cutoff {n : ℕ} {x η : ℝ}
    (hx : 1 < x) (hη : 0 < η) (hn : 0 < n) (hnx : (n : ℝ) ≤ x^2)
    (h : ∀ r ∈ n.primeFactors, x^η ≤ (r : ℝ)) :
    (n.primeFactors.card : ℝ) ≤ 2/η := by
  have hxpos : 0 ≤ x := by linarith
  have hp : (x^η)^n.primeFactors.card ≤ x^2 := calc
    _ = ∏ _ ∈ n.primeFactors, x^η := (prod_const _).symm
    _ ≤ ∏ r ∈ n.primeFactors, (r : ℝ) := prod_le_prod (fun _ _ => rpow_nonneg hxpos _) h
    _ ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := hnx
  have hleft : (x^η)^n.primeFactors.card = x^(η*(n.primeFactors.card : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hxpos]
  rw [hleft, ← rpow_two] at hp
  exact (le_div_iff₀ hη).mpr (by
    linarith [(rpow_le_rpow_left_iff hx).mp hp])

private theorem factors_ge_mul_part2 {a b : ℕ} {w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : ∀ p ∈ a.primeFactors, w ≤ (p : ℝ)) (hB : ∀ p ∈ b.primeFactors, w ≤ (p : ℝ)) :
    ∀ p ∈ (a*b).primeFactors, w ≤ (p : ℝ) := by
  intro p hp
  rw [Nat.primeFactors_mul ha.ne' hb.ne', mem_union] at hp
  exact hp.elim (hA p) (hB p)

private theorem factors_ge_prime_part2 {q : ℕ} (hq : q.Prime) {w : ℝ} (hw : w ≤ (q : ℝ)) :
    ∀ p ∈ q.primeFactors, w ≤ (p : ℝ) := by
  intro p hp
  rw [hq.primeFactors, mem_singleton] at hp
  simpa only [hp] using hw

private theorem candidate_factors {x w z η : ℝ} {Q : Finset ℕ} {a : SwitchedTuple}
    (hx : 3 ≤ x) (hη : 0 < η) (hW : x^η ≤ w)
    (hQ : ∀ q ∈ Q, 0 < q ∧ ∀ r ∈ q.primeFactors, x^η ≤ (r : ℝ)) (ha : a ∈ switchedShellCandidates x w z Q) :
    switchedProduct a ≠ 0 ∧ (∀ p ∈ (switchedProduct a).primeFactors, x^η ≤ (p : ℝ)) ∧
      ((switchedProduct a).primeFactors.card : ℝ) ≤ 2/η := by
  rcases a with ⟨q, r₁, r₂, r₃, n⟩
  obtain ⟨hprod, _, _, hrough, _⟩ := mem_filter.mp ha
  obtain ⟨hq, hprod⟩ := mem_product.mp hprod
  obtain ⟨hr₁, hprod⟩ := mem_product.mp hprod
  obtain ⟨hr₂, hprod⟩ := mem_product.mp hprod
  obtain ⟨hr₃, hn⟩ := mem_product.mp hprod
  obtain ⟨hq, hqw⟩ := hQ q hq
  obtain ⟨h₁, _, h₁w, _⟩ := mem_switchingPrimes.mp hr₁
  obtain ⟨h₂, _, h₂w, _⟩ := mem_switchingPrimes.mp hr₂
  obtain ⟨h₃, _, h₃w, _⟩ := mem_switchingPrimes.mp hr₃
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  have h₁₂ := mul_pos h₁.pos h₂.pos
  have h₁₂₃ := mul_pos h₁₂ h₃.pos
  have hnpos : 0 < switchedProduct (q,r₁,r₂,r₃,n) := mul_pos hq (mul_pos h₁₂₃ hn₀)
  have hfac : ∀ p ∈ (switchedProduct (q,r₁,r₂,r₃,n)).primeFactors, x^η ≤ (p : ℝ) :=
    factors_ge_mul_part2 hq (mul_pos h₁₂₃ hn₀) hqw
      (factors_ge_mul_part2 h₁₂₃ hn₀ (factors_ge_mul_part2 h₁₂ h₃.pos
        (factors_ge_mul_part2 h₁.pos h₂.pos (factors_ge_prime_part2 h₁ (hW.trans h₁w)) (factors_ge_prime_part2 h₂ (hW.trans h₂w)))
        (factors_ge_prime_part2 h₃ (hW.trans h₃w))) (fun p hp => (hW.trans h₂w).trans (by exact_mod_cast hrough p hp)))
  have hx₀ : 0 ≤ x := by linarith
  have hu := ((mem_shell_interval hx₀).mp (switchedShift_mem_shellInterval ha)).2
  have hN : (switchedProduct (q,r₁,r₂,r₃,n) : ℝ) ≤ x^2 := by
    rw [← switchedShift_add_two ha, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hx, hu, mul_le_mul_of_nonneg_right hx hx₀]
  exact ⟨hnpos.ne', hfac, primeFactors_card_le_of_cutoff (by linarith) hη hnpos hN
    hfac⟩

private def ff (box:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ))(f:ℕ→ℝ)(m:ℕ):ℝ :=
  T.foldr (fun p k n=>∑r∈box p,k (n*r)) f m
private def fold (Q:Finset ℕ)(box:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ))(f:ℕ→ℝ):ℝ :=
  ∑q∈Q,ff box T f q
private theorem fold_order (Q:Finset ℕ)(box:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ))
    (good:ℕ→Prop)(f g:ℕ→ℝ)(hq:∀q∈Q,good q)(hB:∀i∈T,∀r∈box i,good r)
    (hm : ∀ m n, good m → good n → good (m*n))(h:∀n,good n→ f n≤g n) :
    fold Q box T f≤fold Q box T g := by
  have step (U:List (ℝ×ℝ))(hb:∀i∈U,∀r∈box i,good r)(m:ℕ)(hx:good m):
      ff box U f m≤ff box U g m := by
    induction U generalizing m with
    | nil => exact h m hx
    | cons p U ih =>
      change (∑r∈box p,ff box U f (m*r))≤∑r∈box p,ff box U g (m*r)
      apply sum_le_sum
      intro r hr
      exact ih (fun i hi=>hb i (List.mem_cons_of_mem _ hi)) (m*r)
        (hm m r hx (hb p (List.mem_cons_self) r hr))
  exact sum_le_sum fun q h => step T hB q (hq q h)

private theorem fold_linear (Q:Finset ℕ)(box:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ))
    (f:ℕ→ℝ)(c:ℝ)(I:Finset (List ℕ))(g:List ℕ→ℕ→ℝ):
    fold Q box T (fun n=>f n*c+∑i∈I,g i n) = fold Q box T f*c+∑i∈I,fold Q box T (g i) := by
  have step (U:List (ℝ×ℝ))(m:ℕ) :
      ff box U (fun n=>f n*c+∑i∈I,g i n) m=ff box U f m*c+∑i∈I,ff box U (g i) m := by
    induction U generalizing m with
    | nil => rfl
    | cons p U ih =>
      change (∑r∈box p,ff box U (fun n=>f n*c+∑i∈I,g i n) (m*r)) =
        (∑r∈box p,ff box U f (m*r))*c+∑i∈I,∑r∈box p,ff box U (g i) (m*r)
      simp only [ih,sum_add_distrib,← Finset.sum_mul]
      rw [Finset.sum_comm (s:=box p) (t:=I)]
  simp only [fold,step,sum_add_distrib,← Finset.sum_mul]
  rw [Finset.sum_comm (s:=Q) (t:=I)]

end
end H3AstraGeometry152
open H3AstraGeometry152
noncomputable section
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  classical
  intro a b ha hab hb hn d J P Q L A B F T hT s S E t hs hsS hS hE ht
  have hL : 0<L T:=(by positivity : (0:ℝ)<1/(8*2^T.length)).trans_le hT.2.1
  have ha0:0<a := (by norm_num : (0:ℝ)<2/7).trans_le ha
  have hS0:0<S := by linarith only [hs,hsS]
  let u:=min a (min ((1:ℝ)/2^170) (L T/S))
  have hu:0<u:=lt_min ha0 (lt_min (by norm_num) (div_pos hL hS0))
  have hua:u≤a:=min_le_left _ _
  have hub:u≤(1:ℝ)/2^170:=(min_le_right _ _).trans (min_le_left _ _)
  have huw:u≤L T/S:=(min_le_right _ _).trans (min_le_right _ _)
  let Θ:ℝ:=6099979/10500000
  have hΘ:0<Θ:=by norm_num [Θ]
  have hΘ₁:Θ≤1:=by norm_num [Θ]
  have h2:0≤2/u:=div_nonneg (by norm_num) hu.le
  have hTail:=H1StrictNoncoprime.eventually_log_loss_pay hΘ.le hΘ₁ hu
    (mul_nonneg hE h2) (div_pos ht hΘ)
  refine ⟨u,hu,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),hTail] with x hx htail
  intro θ R Z D N V c I G hcover
  have hx₁:1<x:=by linarith only [hx]
  have hx₀:0≤x:=(zero_lt_one.trans hx₁).le
  let Y:=x^u
  let z:=x^(L T/s)
  let w:=x^(L T/S)
  let v:=x^(θ/3)
  let box (p:ℝ×ℝ):=B (x^p.2)\B (x^p.1)
  let good (n:ℕ):Prop:=0<n ∧ ∀ p∈n.primeFactors,Y≤(p:ℝ)
  let f (n:ℕ):ℝ:=(V n Z).card
  let pcount (n:ℕ):ℝ:=(V n (P x)).card
  have hQ (i:ℕ) (hi:i∈Q x):good i:=by
    have hm:=mem_filter.mp hi
    have pr:Nat.Prime i:=hm.2
    have hl:x^a<(i:ℝ):=(Nat.floor_lt (rpow_nonneg hx₀ _)).mp (mem_Ioc.mp hm.1).1
    exact ⟨pr.pos,factors_ge_prime_part2 pr ((rpow_le_rpow_of_exponent_le hx₁.le hua).trans hl.le)⟩
  have hbox (p:ℝ×ℝ) (hp:p∈T) (i:ℕ)(hi:i∈box p):good i:=by
    have hr:=mem_switchingPrimes.mp (show i∈switchingPrimes (x^p.1) (x^p.2) from hi)
    have hm:=hT.2.2.1 p hp
    exact ⟨hr.1.pos,factors_ge_prime_part2 hr.1
       ((rpow_le_rpow_of_exponent_le hx₁.le (hub.trans hm.1)).trans hr.2.2.1)⟩
  have hm (n k:ℕ)(h:good n)(h':good k):good (n*k):=
    ⟨Nat.mul_pos h.1 h'.1,factors_ge_mul_part2 h.1 h'.1 h.2 h'.2⟩
  have hw:Y≤w:=rpow_le_rpow_of_exponent_le hx₁.le huw
  have hv:v≤x:=by
    have h : θ/3≤1 := by norm_num [θ]
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx₁.le h)
  have hrow (n:ℕ)(hn:good n):
      pcount n≤f n*(c+t/(θ*log x))+∑i∈I,G i (V n Z) := by
    have hmark (q:ℕ) (hq:q∈({n}:Finset ℕ)):0<q∧∀p∈q.primeFactors,Y≤(p:ℝ):=by
      rw [mem_singleton.mp hq]
      exact hn
    have hmem (j:D)(hj:j∈V n Z):
        2≤N j∧(∀p∈(N j).primeFactors,x^u≤(p:ℝ))∧↑(N j).primeFactors.card≤(2/u:ℝ):=by
      have hV:j∈switchedShellCandidates x w z {n}:=hj
      have hf:=candidate_factors hx hu hw hmark hV
      have ha:=switchedShift_add_two hV
      refine ⟨?_,hf.2⟩
      change 2 ≤ switchedProduct j
      omega
    have hraw:=hcover (V n Z) hmem
    have hprime := switchedShellTuples_card_le_sifted (w := w) (z := z) hx₀ hv {n}
    change pcount n ≤ ∑ j∈V n Z,if (N j-2).Coprime ((B v).prod id) then (1:ℝ) else 0 at hprime
    have hcost : E*((V n Z).card*((2/u)*((1+log ↑⌊x^θ⌋₊)^2/(x^u-1))))≤
        ((V n Z).card:ℝ)*(t/(θ*log x)) := calc
      _ = ((V n Z).card:ℝ)*(E*(2/u)*(1+log ↑⌊x^θ⌋₊)^2/(x^u-1)) :=by ring
      _ ≤ ((V n Z).card:ℝ)*((t/θ)/log x) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
      _ = _ :=by rw [div_div]
    calc
      _ ≤ _ :=hprime.trans hraw
      _ ≤ _ := by dsimp only [f]; rw [mul_add]; linarith only [hcost]
  change fold (Q x) box T pcount≤fold (Q x) box T f*(c+t/(θ*log x))+
    ∑i∈I,fold (Q x) box T (fun n=>G i (V n Z))
  calc
    _ ≤ fold (Q x) box T (fun n=>f n*(c+t/(θ*log x))+∑i∈I,G i (V n Z)) :=
      fold_order (Q x) box T good pcount _ hQ hbox hm hrow
    _ = _ :=fold_linear (Q x) box T f _ I (fun i n=>G i (V n Z))
end
