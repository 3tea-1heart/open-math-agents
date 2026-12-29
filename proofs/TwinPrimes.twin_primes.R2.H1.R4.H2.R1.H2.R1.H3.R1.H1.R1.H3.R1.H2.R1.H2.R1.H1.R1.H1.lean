import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
Apply the finite Fejér completion with explicit arithmetic terms.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Head.Pascadi.WattReturn
end H1Head.Pascadi.WattReturn
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1APascadiRamanujan -/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Head.Pascadi
noncomputable section
def zeroFrequencyPhase (q : ℕ) (m : ℤ) (j : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ZMod.stdAddChar ((m : ZMod q) * (j : ZMod q))
def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ (range q).filter (fun j => j.Coprime q), zeroFrequencyPhase q m j
theorem ramanujan_eq_unit_sum {q : ℕ} [NeZero q] (m : ℤ) (v : (ZMod q)ˣ) :
    ramanujan q m =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (↑((v * u)⁻¹) : ZMod q)) := by
  classical
  let E : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.mulLeft v).trans (Equiv.inv _)
  have hE (u : (ZMod q)ˣ) : E u = (v * u)⁻¹ := rfl
  have hu (u : (ZMod q)ˣ) : ((u : ZMod q).val).Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hmain : (∑ u : (ZMod q)ˣ,
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) = ramanujan q m := by
    unfold ramanujan
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu u⟩
    · intro u _ w _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro j hj
      have ha := (mem_filter.mp hj)
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime j q).mpr ha.2
      exact ⟨u, mem_univ _, by rw [hu, ZMod.val_cast_of_lt (mem_range.mp ha.1)]⟩
    · intro u _
      unfold zeroFrequencyPhase
      rw [dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
  apply hmain.symm.trans
  simpa only [hE] using
    (E.sum_comp (fun u => ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)))).symm
private theorem moebius_coprime_indicator {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) =
      (if j.Coprime q then 1 else 0) := by
  have hg : q.gcd j ≠ 0 := (Nat.gcd_pos_of_pos_left j hq).ne'
  have he : q.divisors.filter (fun d => d ∣ j) = (q.gcd j).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg⟩, fun h => ⟨⟨h.1.1, hq.ne'⟩, h.1.2⟩⟩
  rw [← sum_filter, he]
  calc
    _ = ((μ : ArithmeticFunction ℂ) * ζ) (q.gcd j) := by
      rw [coe_mul_zeta_apply]
      simp only [intCoe_apply]
    _ = _ := by
      rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      by_cases h : j.Coprime q
      · have hg1 : q.gcd j = 1 := Nat.coprime_comm.mp h
        simp only [if_pos hg1, if_pos h]
      · have hg1 : q.gcd j ≠ 1 := fun g => h (Nat.coprime_comm.mp g)
        simp only [if_neg hg1, if_neg h]
private theorem sum_phase_multiples {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) (m : ℤ) :
    (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) =
      (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  obtain ⟨k, rfl⟩ := hdq
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hq
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have : NeZero (d * k) := ⟨hq.ne'⟩
  rw [Nat.mul_div_cancel_left _ hd, ← sum_filter]
  let z : ℂ := ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k)))
  have hpower (j : ℕ) : zeroFrequencyPhase (d*k) m (d*j) = z^j := by
    unfold zeroFrequencyPhase
    rw [dif_neg hq.ne']
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow]
    simp only [Nat.cast_mul, nsmul_eq_mul]
    congr 1
    ring
  have hsum : (∑ j ∈ range k, z^j) =
      ∑ j ∈ (range (d*k)).filter (fun j => d ∣ j), zeroFrequencyPhase (d*k) m j := by
    refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd),
        dvd_mul_right _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro i hi
      obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
      exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp hi).1)),rfl⟩
    · intro j _
      exact (hpower j).symm
  rw [← hsum]
  have hz_1 : z = 1 ↔ k ∣ m.natAbs := by
    change (ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k))) = 1) ↔ _
    rw [← (ZMod.stdAddChar (N := d*k)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ← Int.cast_natCast d, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    have hnat : k ∣ m.natAbs ↔ (k : ℤ) ∣ m := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (k : ℤ)) (b := m))
    rw [hnat]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t, mul_right_cancel₀ hdZ ?_⟩
      calc
        _ = ((d : ℤ) * (k : ℤ)) * t := ht
        _ = _ := by ring
    · rintro ⟨t,ht⟩
      exact ⟨t,by rw [ht]; ring⟩
  by_cases hk : k ∣ m.natAbs
  · simp [hk, hz_1.mpr hk]
  · rw [if_neg hk]
    have hp : z^k = 1 := by
      rw [← hpower, zeroFrequencyPhase, dif_neg hq.ne']
      simp
    have hgeom := geom_sum_mul z k
    rw [hp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (fun h => hk (hz_1.mp h)))
theorem ramanujan_divisor_formula {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramanujan q m =
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  classical
  unfold ramanujan
  rw [sum_filter]
  calc
    _ = ∑ j ∈ range q, (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) *
        zeroFrequencyPhase q m j := by
      apply sum_congr rfl
      intro j _
      rw [moebius_coprime_indicator hq]
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) *
        (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_phase_multiples hq (Nat.dvd_of_mem_divisors hd)]
theorem ramanujan_norm_le_divisor_majorant {q : ℕ} (hq : 0 < q) {m : ℤ} (hm : m ≠ 0) :
    ‖ramanujan q m‖ ≤ ∑ r ∈ m.natAbs.divisors, if r ∣ q then (r : ℝ) else 0 := by
  rw [ramanujan_divisor_formula hq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ q.divisors, if q/d ∣ m.natAbs then ((q/d : ℕ) : ℝ) else 0 := by
      apply sum_le_sum
      intro d _
      by_cases h : q/d ∣ m.natAbs
      · simp only [if_pos h, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        have hmub : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_mul_of_nonneg_right hmub (Nat.cast_nonneg _)).trans_eq (one_mul _)
      · simp [h]
    _ = ∑ d ∈ q.divisors, if d ∣ m.natAbs then (d : ℝ) else 0 :=
      Nat.sum_div_divisors q (fun d => if d ∣ m.natAbs then (d : ℝ) else 0)
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, Int.natAbs_ne_zero.mpr hm⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, hq.ne'⟩, h.1.1⟩⟩
end
end H1Head.Pascadi
end
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
theorem sum_dvd_scaled_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) :
    (∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0) ≤ (U : ℝ)/L := by
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_div, ite_self, sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [← sum_filter]
  let T := Q.filter (d ∣ ·)
  change (∑ c ∈ T, (d : ℝ)/(c : ℝ)) ≤ _
  have hcount : T.card ≤ U/d := by
    have hI : (Icc 1 (U/d)).card = U/d := by simp
    rw [← hI]
    refine card_le_card_of_injOn (fun c => c/d) ?_ ?_
    · intro c hc
      have htc : c ∈ T := hc
      have hmem := mem_filter.mp htc
      have hpos := hL.trans_le (mem_Icc.mp (hQ hmem.1)).1
      have hn : c/d ≠ 0 := by
        intro he
        have hz := Nat.div_mul_cancel hmem.2
        rw [he,zero_mul] at hz
        omega
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
        Nat.div_le_div_right (mem_Icc.mp (hQ hmem.1)).2⟩
    · intro c hc c' hc' he
      have htc : c ∈ T := hc
      have htc' : c' ∈ T := hc'
      change c/d = c'/d at he
      exact (Nat.div_mul_cancel (mem_filter.mp htc).2).symm.trans
        ((congrArg (fun n : ℕ => n*d) he).trans (Nat.div_mul_cancel (mem_filter.mp htc').2))
  have hmass : (T.card : ℝ)*(d : ℝ) ≤ U := by
    exact_mod_cast (Nat.mul_le_mul_right d hcount).trans (Nat.div_mul_le_self U d)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _ ∈ T, (d : ℝ)/L := by
      apply sum_le_sum
      intro c hc
      have hLc := (mem_Icc.mp (hQ (mem_filter.mp hc).1)).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL' (by exact_mod_cast hLc)
    _ = (T.card : ℝ)*(d/L) := by simp
    _ = ((T.card : ℝ)*d)/L := by rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hmass hL'.le
theorem sum_norm_ramanujan_div_le (Q : Finset ℕ) {L U : ℕ} (hL : 0 < L)
    (hQ : Q ⊆ Icc L U) {m : ℤ} (hm : m ≠ 0) :
    (∑ c ∈ Q, ‖ramanujan c m‖/(c : ℝ)) ≤ (U : ℝ)/L * m.natAbs.divisors.card := by
  calc
    _ ≤ ∑ c ∈ Q, ∑ d ∈ m.natAbs.divisors, if d ∣ c then (d : ℝ)/(c : ℝ) else 0 := by
      apply sum_le_sum
      intro c hc
      have hc' := hL.trans_le (mem_Icc.mp (hQ hc)).1
      apply (div_le_div_of_nonneg_right (ramanujan_norm_le_divisor_majorant hc' hm) (Nat.cast_nonneg _)).trans
      rw [div_eq_mul_inv, sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ c <;> simp [h, div_eq_mul_inv]
    _ = ∑ d ∈ m.natAbs.divisors, ∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0 := by
      rw [sum_comm]
    _ ≤ ∑ _ ∈ m.natAbs.divisors, (U : ℝ)/L :=
      sum_le_sum fun _ _ => sum_dvd_scaled_reciprocal_le Q hL hQ
    _ = _ := by simp [mul_comm]
theorem norm_weighted_ramanujan_div_le (Q : Finset ℕ) {L U : ℕ} (hL : 0 < L)
    (hQ : Q ⊆ Icc L U) {m : ℤ} (hm : m ≠ 0) (w : ℕ → ℂ)
    (hw : ∀ c ∈ Q, ‖w c‖ ≤ 1) :
    ‖∑ c ∈ Q, w c*ramanujan c m/(c : ℂ)‖ ≤ (U : ℝ)/L * m.natAbs.divisors.card := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_norm_ramanujan_div_le Q hL hQ hm)
  apply sum_le_sum
  intro c hc
  rw [norm_div, norm_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)).trans_eq (one_mul _))
    (Nat.cast_nonneg _)
abbrev W6Index := (ℕ × ℕ) × (ℤ × ℤ) × ℤ
def w6IndexFrequency (i : W6Index) : ℤ :=
  i.2.1.1 * (i.1.1 : ℤ) - i.2.1.2 * (i.1.2 : ℤ)
def w6OuterSupport (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) : Finset W6Index :=
  ((S ×ˢ S) ×ˢ ((H ×ˢ H) ×ˢ F)).filter fun i =>
    (i.1.1*i.1.2).Coprime a.natAbs ∧ w6IndexFrequency i ≠ 0
def inverseRamanujan (q w : ℕ) (m : ℤ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ,
      ZMod.stdAddChar ((m : ZMod q) * (((w : ZMod q) * (u : ZMod q))⁻¹))
theorem inverseRamanujan_eq {q w : ℕ} (hq : 0 < q) (hw : w.Coprime q) (m : ℤ) :
    inverseRamanujan q w m = ramanujan q m := by
  have : NeZero q := ⟨hq.ne'⟩
  unfold inverseRamanujan
  rw [dif_neg hq.ne', ramanujan_eq_unit_sum m (ZMod.unitOfCoprime w hw)]
  apply sum_congr rfl
  intro u _
  rw [← ZMod.inv_coe_unit, Units.val_mul, ZMod.coe_unitOfCoprime]
private def w6WithKernel (kernel : ℕ → ℕ → ℤ → ℂ) (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (ϕ : ℤ → ℤ → ℂ) (ψf : ℤ → ℂ) (ψc : ℕ → ℂ)
    (B : ℝ) (ψHatZero : ℂ) : ℂ :=
  (B : ℂ)*ψHatZero *
    ∑ i ∈ w6OuterSupport a S H F,
      (w i.1.1 * conj (w i.1.2) * ϕ i.2.1.1 i.2.1.2 * ψf i.2.2) *
      ∑ c ∈ Q,
        (if c.Coprime (i.1.1*i.1.2) then ψc c else 0) *
          kernel c (i.1.1*i.1.2) (a * w6IndexFrequency i) / (c : ℂ)
def w6Sum := w6WithKernel (fun c _ => ramanujan c)
def w6Poisson := w6WithKernel inverseRamanujan
theorem w6Poisson_eq_w6Sum (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ)
    (Q : Finset ℕ) {L U : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    (w : ℕ → ℂ) (ϕ : ℤ → ℤ → ℂ) (ψf : ℤ → ℂ) (ψc : ℕ → ℂ)
    (B : ℝ) (ψHatZero : ℂ) :
    w6Poisson a S H F Q w ϕ ψf ψc B ψHatZero =
      w6Sum a S H F Q w ϕ ψf ψc B ψHatZero := by
  unfold w6Poisson w6Sum w6WithKernel
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro c hc
  by_cases hc' : c.Coprime (i.1.1*i.1.2)
  · rw [inverseRamanujan_eq (hL.trans_le (mem_Icc.mp (hQ hc)).1) hc'.symm]
  · simp only [if_neg hc', zero_mul]
theorem norm_w6Sum_le {a : ℤ} (ha : a ≠ 0)
    (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) {L U : ℕ}
    (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    (w : ℕ → ℂ) (ϕ : ℤ → ℤ → ℂ) (ψf : ℤ → ℂ) (ψc : ℕ → ℂ)
    (B : ℝ) (ψHatZero : ℂ) (K : ℕ)
    (hwCoeff : ∀ s ∈ S, ‖w s‖ ≤ 1) (hϕ : ∀ h ∈ H, ∀ k ∈ H, ‖ϕ h k‖ ≤ 1)
    (hψf : ∀ f ∈ F, ‖ψf f‖ ≤ 1) (hψc : ∀ c ∈ Q, ‖ψc c‖ ≤ 1)
    (hK : ∀ i ∈ w6OuterSupport a S H F, (a * w6IndexFrequency i).natAbs.divisors.card ≤ K) :
    ‖w6Sum a S H F Q w ϕ ψf ψc B ψHatZero‖ ≤
      |B| * ‖ψHatZero‖ * ((S.card : ℝ)^2 * (H.card : ℝ)^2 * F.card * ((U : ℝ)/L*K)) := by
  unfold w6Sum w6WithKernel
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  let T := w6OuterSupport a S H F
  have hratio : 0 ≤ (U : ℝ)/L := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ T, (U : ℝ)/L*K := by
      apply sum_le_sum
      intro i hi
      have hi' : i ∈ w6OuterSupport a S H F := hi
      have hfilt := hi'
      simp only [w6OuterSupport, mem_filter] at hfilt
      have hs := mem_product.mp (mem_product.mp hfilt.1).1
      have hhf := mem_product.mp (mem_product.mp hfilt.1).2
      have hh := mem_product.mp hhf.1
      have houter : ‖w i.1.1 * conj (w i.1.2) * ϕ i.2.1.1 i.2.1.2 * ψf i.2.2‖ ≤ 1 := by
        simp only [norm_mul, Complex.norm_conj]
        calc
          _ ≤ (1 : ℝ)*1*1*1 := by
            gcongr
            · exact hwCoeff _ hs.1
            · exact hwCoeff _ hs.2
            · exact hϕ _ hh.1 _ hh.2
            · exact hψf _ hhf.2
          _ = _ := by norm_num
      have hnonzero : a*w6IndexFrequency i ≠ 0 := mul_ne_zero ha hfilt.2.2
      have hiw (c : ℕ) (hc : c ∈ Q) :
          ‖if c.Coprime (i.1.1*i.1.2) then ψc c else 0‖ ≤ 1 := by
        split_ifs <;> simp [hψc c hc]
      have hk' : ((a * w6IndexFrequency i).natAbs.divisors.card : ℝ) ≤ K := by
        exact_mod_cast hK _ hi'
      rw [norm_mul]
      apply (mul_le_mul houter
        ((norm_weighted_ramanujan_div_le Q hL hQ hnonzero _ hiw).trans
          (mul_le_mul_of_nonneg_left hk' hratio)) (norm_nonneg _) zero_le_one).trans_eq
      simp
    _ = (T.card : ℝ)*((U : ℝ)/L*K) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hratio (Nat.cast_nonneg _))
      have hs : T.card ≤ S.card^2*H.card^2*F.card := by
        apply (card_le_card (filter_subset _ _)).trans_eq
        simp [card_product,pow_two,mul_assoc]
      exact_mod_cast hs
theorem norm_w6Poisson_le {a : ℤ} (ha : a ≠ 0)
    (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) {L U : ℕ}
    (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    (w : ℕ → ℂ) (ϕ : ℤ → ℤ → ℂ) (ψf : ℤ → ℂ) (ψc : ℕ → ℂ)
    (B : ℝ) (ψHatZero : ℂ) (K : ℕ)
    (hwCoeff : ∀ s ∈ S, ‖w s‖ ≤ 1) (hϕ : ∀ h ∈ H, ∀ k ∈ H, ‖ϕ h k‖ ≤ 1)
    (hψf : ∀ f ∈ F, ‖ψf f‖ ≤ 1) (hψc : ∀ c ∈ Q, ‖ψc c‖ ≤ 1)
    (hK : ∀ i ∈ w6OuterSupport a S H F, (a * w6IndexFrequency i).natAbs.divisors.card ≤ K) :
    ‖w6Poisson a S H F Q w ϕ ψf ψc B ψHatZero‖ ≤
      |B| * ‖ψHatZero‖ * ((S.card : ℝ)^2 * (H.card : ℝ)^2 * F.card * ((U : ℝ)/L*K)) := by
  rw [w6Poisson_eq_w6Sum a S H F Q hL hQ]
  exact norm_w6Sum_le ha S H F Q hL hQ w ϕ ψf ψc B ψHatZero K hwCoeff hϕ hψf hψc hK
end
end H1Head.Pascadi
end
/- H1APascadiW7 -/
section
open Finset
open scoped ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Head.Pascadi
noncomputable section
def w7Kloosterman (q w : ℕ) (f k m : ℤ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    completeKloosterman q ((f : ZMod q) * (k : ZMod q) * (w : ZMod q)⁻¹) m
def w7Sum (a : ℤ) (S : Finset ℕ) (H F K : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (ϕ : ℤ → ℤ → ℂ) (ψ : ℤ → ℤ → ℕ → ℂ) (B C : ℝ) : ℂ :=
  ((B/C : ℝ) : ℂ) *
    ∑ p ∈ (w6OuterSupport a S H F) ×ˢ (K.erase 0),
      (w p.1.1.1 * conj (w p.1.1.2) * ϕ p.1.2.1.1 p.1.2.1.2) *
        ∑ c ∈ Q, if c.Coprime (p.1.1.1*p.1.1.2) then
          ψ p.1.2.2 p.2 c *
            w7Kloosterman c (p.1.1.1*p.1.1.2) p.1.2.2 p.2 (a*w6IndexFrequency p.1)
          else 0
end
end H1Head.Pascadi
end
/- H1AddThinWattReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
def det (a : ℤ) (p : W6Index) := a*w6IndexFrequency p
def rowWeight (u : ℕ → ℂ) (φ : ℤ → ℤ → ℂ) (p : W6Index) :=
  u p.1.1*conj (u p.1.2)*φ p.2.1.1 p.2.1.2
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
structure Marks where
  S : Finset ℕ
  H : Finset ℤ
  L : ℕ
  U : ℕ
  lower : ℤ
  width : ℕ
def Marks.rows (m : Marks) (a : ℤ) := w6OuterSupport a m.S m.H {0}
end H1Head.Pascadi.WattReturn
end
end
end
/- H1AddThinSignsReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
theorem exp_difference (x y : ℝ) :
    ‖Complex.exp (x*Complex.I)-Complex.exp (y*Complex.I)‖ ≤ 2*|x-y| := by
  by_cases h : |x-y| ≤ 1
  · have he : Complex.exp (x*Complex.I)-Complex.exp (y*Complex.I) =
        (Complex.exp (((x-y:ℝ):ℂ)*Complex.I)-1)*Complex.exp (y*Complex.I) := by
      rw [Complex.ofReal_sub,sub_mul,sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    have hn : ‖((x-y:ℝ):ℂ)*Complex.I‖ = |x-y| := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact (Complex.norm_exp_sub_one_le (hn.trans_le h)).trans_eq (by rw [hn])
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
  linarith only [not_le.mp h]
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinSmoothReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def wave (x : ℝ) : ℂ := fourierChar x
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def squareWeight (f : ℤ → ℂ) (i j : ℤ) := f i*conj (f j)
theorem square_norm {A : Finset ℤ} {f : ℤ → ℂ} (h : ∀ i ∈ A, ‖f i‖ ≤ 1) :
    ∀ i ∈ A, ∀ j ∈ A, ‖squareWeight f i j‖ ≤ 1 := by
  intro i hi j hj
  rw [squareWeight,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (h _ hi) (norm_nonneg _) (h _ hj)
end H1Head.Pascadi.Additive
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def phase (s : ℕ) (m : ℤ) (x : (ZMod c)ˣ) :=
  ZMod.stdAddChar ((m:ZMod c)*((s:ZMod c)*(x:ZMod c))⁻¹)
def tone (f k : ℤ) (x : (ZMod c)ˣ) :=
  ZMod.stdAddChar ((f:ZMod c)*(k:ZMod c)*(x:ZMod c))
theorem phase_unit {s : ℕ} (h : s.Coprime c) (m : ℤ) (x : (ZMod c)ˣ) :
    phase s m x = ZMod.stdAddChar ((m:ZMod c)*((ZMod.unitOfCoprime s h*x)⁻¹).val) := by
  rw [phase,← ZMod.inv_coe_unit,Units.val_mul,ZMod.coe_unitOfCoprime]
theorem phase_norm (s : ℕ) (m : ℤ) (x : (ZMod c)ˣ) : ‖phase s m x‖ = 1 := by
  rw [phase,ZMod.stdAddChar_apply,Circle.norm_coe]
theorem phase_conj (s : ℕ) (m : ℤ) (x : (ZMod c)ˣ) :
    phase s m x*conj (phase s m x) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
theorem phase_difference {s t : ℕ} (hs : s.Coprime c) (ht : t.Coprime c)
    (a i j : ℤ) (x : (ZMod c)ˣ) :
    phase t (a*i) x*conj (phase s (a*j) x) =
      phase (s*t) (a*(i*s-j*t)) x := by
  have hst := Nat.coprime_mul_iff_left.mpr ⟨hs,ht⟩
  have he : phase t (a*i) x =
      phase (s*t) (a*(i*s-j*t)) x*phase s (a*j) x := by
    rw [phase_unit ht,phase_unit hst,phase_unit hs,← AddChar.map_add_eq_mul]
    apply congrArg ZMod.stdAddChar
    let u := ZMod.unitOfCoprime s hs
    let v := ZMod.unitOfCoprime t ht
    have huv : ZMod.unitOfCoprime (s*t) hst = u*v := by
      apply Units.ext
      simp only [u,v,Units.val_mul,ZMod.coe_unitOfCoprime,Nat.cast_mul]
    rw [huv]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,mul_inv_rev,Units.val_mul]
    rw [← ZMod.coe_unitOfCoprime s hs,← ZMod.coe_unitOfCoprime t ht]
    change _ * (((x⁻¹).val:ZMod c)*(v⁻¹).val) =
      _*(((x⁻¹).val:ZMod c)*((v⁻¹).val*(u⁻¹).val)) + _*((x⁻¹).val*(u⁻¹).val)
    have hu : (u:ZMod c)*(u⁻¹).val = 1 := u.val_inv
    have hv : (v:ZMod c)*(v⁻¹).val = 1 := v.val_inv
    linear_combination -(a:ZMod c)*i*(x⁻¹).val*(v⁻¹).val*hu + (a:ZMod c)*j*(x⁻¹).val*(u⁻¹).val*hv
  rw [he,mul_assoc,phase_conj,mul_one]
theorem unit_change {w : ℕ} (hw : w.Coprime c) (f k m : ℤ) :
    (∑ x : (ZMod c)ˣ, phase w m x*tone f k x) = w7Kloosterman c w f k m := by
  rw [w7Kloosterman,dif_neg (NeZero.ne c),completeKloosterman_eq_sum_units]
  let z := ZMod.unitOfCoprime w hw
  refine sum_equiv (Equiv.mulLeft z) (by simp) ?_
  intro x _
  rw [phase_unit hw,tone,← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  change _ + _ = _*(z*x).val + _
  rw [add_comm,Units.val_mul,← ZMod.coe_unitOfCoprime w hw,ZMod.inv_coe_unit]
  have hz : ((z⁻¹).val:ZMod c)*z.val = 1 := z.inv_val
  change _ + _ = (f:ZMod c)*k*(z⁻¹).val*((z:ZMod c)*x.val) + _
  rw [show Equiv.mulLeft z x = z*x from rfl]
  dsimp only [z] at *
  linear_combination -(f:ZMod c)*k*x.val*hz
theorem tone_zero (f : ℤ) (x : (ZMod c)ˣ) : tone f 0 x = 1 := by simp [tone]
theorem zero_mode (w : ℕ) (m : ℤ) :
    (∑ x : (ZMod c)ˣ, phase w m x) = inverseRamanujan c w m := by
  rw [inverseRamanujan,dif_neg (NeZero.ne c)]
  rfl
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def term (a : ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) (x : (ZMod c)ˣ) (s : ℕ) (i : ℤ) :=
  if s.Coprime a.natAbs ∧ c.Coprime s then conj (w s)*v i*phase s (a*i) x else 0
def amplitude (a : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) (x : (ZMod c)ˣ) :=
  ∑ s ∈ S, ∑ i ∈ H, term a w v x s i
def allRows (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) :=
  ((S ×ˢ S) ×ˢ ((H ×ˢ H) ×ˢ F)).filter (fun y => (y.1.1*y.1.2).Coprime a.natAbs)
def diagonal (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) :=
  (allRows a S H F).filter (fun y => w6IndexFrequency y = 0)
def row (a : ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) (x : (ZMod c)ˣ) (y : W6Index) :=
  if c.Coprime (y.1.1*y.1.2) then
    WattReturn.rowWeight w (squareWeight v) y*phase (y.1.1*y.1.2) (a*w6IndexFrequency y) x
  else 0
theorem pair_terms (a : ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) (x : (ZMod c)ˣ)
    (s t : ℕ) (i j f : ℤ) :
    term a w v x t i*conj (term a w v x s j) =
      if (s*t).Coprime a.natAbs then row a w v x ((s,t),(i,j),f) else 0 := by
  simp only [term,row,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
    w6IndexFrequency,WattReturn.rowWeight,squareWeight]
  by_cases ht : t.Coprime a.natAbs ∧ c.Coprime t
  · by_cases hs : s.Coprime a.natAbs ∧ c.Coprime s
    · rw [if_pos ht,if_pos hs,if_pos (And.intro hs.1 ht.1),if_pos (And.intro hs.2 ht.2),
        ← phase_difference hs.2.symm ht.2.symm]
      simp only [map_mul,starRingEnd_self_apply]
      ring
    · rw [if_neg hs,map_zero,mul_zero]
      split_ifs <;> first | rfl | (exfalso;tauto)
  · rw [if_neg ht,zero_mul]
    split_ifs <;> first | rfl | (exfalso;tauto)
theorem amplitude_square (a : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (x : (ZMod c)ˣ) (f : ℤ) :
    ((‖amplitude a S H w v x‖^2:ℝ):ℂ) = ∑ y ∈ allRows a S H {f}, row a w v x y := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,amplitude,allRows,sum_filter,sum_product]
  simp only [sum_product,sum_singleton,map_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := H)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (s := H)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair_terms a w v x s t i j f
theorem split_rows {M : Type*} [AddCommMonoid M] (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ)
    (g : W6Index → M) :
    (∑ y ∈ allRows a S H F, g y) =
      (∑ y ∈ diagonal a S H F, g y) + ∑ y ∈ w6OuterSupport a S H F, g y := by
  have he : (allRows a S H F).filter (fun y => ¬ w6IndexFrequency y = 0) =
      w6OuterSupport a S H F := by rw [allRows,filter_filter];rfl
  rw [diagonal,← he,sum_filter_add_sum_filter_not]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def kernel (K : Finset ℤ) (l₀ : ℤ → ℂ) (f : ℤ) (x : (ZMod c)ˣ) :=
  ∑ k ∈ K, l₀ k*tone f k x
def tested (a : ℤ) (S : Finset ℕ) (H K : Finset ℤ) (w : ℕ → ℂ) (v l₀ : ℤ → ℂ)
    (c : ℕ) (f : ℤ) :=
  if hc : c = 0 then (0:ℂ) else
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ((‖amplitude a S H w v x‖^2:ℝ):ℂ)*kernel K l₀ f x
def transform (a : ℤ) (K : Finset ℤ) (l₀ : ℤ → ℂ) (c : ℕ) (y : W6Index) :=
  if hc : c = 0 then (0:ℂ) else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime (y.1.1*y.1.2) then
      ∑ x : (ZMod c)ˣ, phase (y.1.1*y.1.2) (a*w6IndexFrequency y) x*kernel K l₀ y.2.2 x
    else 0
def weight (w : ℕ → ℂ) (v u : ℤ → ℂ) (y : W6Index) :=
  WattReturn.rowWeight w (squareWeight v) y*u y.2.2
theorem collect_f (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ)
    (g : W6Index → ℂ) :
    (∑ f ∈ F, ∑ y ∈ allRows a S H {f}, g y) = ∑ y ∈ allRows a S H F, g y := by
  simp only [allRows,sum_filter,sum_product,sum_singleton]
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := F)]
  exact sum_congr rfl fun _ _ => sum_comm
theorem tested_expand (a : ℤ) (S : Finset ℕ) (H F K : Finset ℤ)
    (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (c : ℕ) :
    (∑ f ∈ F, u f*tested a S H K w v l₀ c f) =
    ∑ y ∈ allRows a S H F, weight w v u y*transform a K l₀ c y := by
  by_cases hc : c = 0
  · simp [tested,transform,hc]
  let : NeZero c := ⟨hc⟩
  rw [← collect_f]
  refine sum_congr rfl fun f _ => ?_
  rw [tested,dif_neg hc]
  simp_rw [amplitude_square a S H w v _ f,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have he : y.2.2 = f :=
    mem_singleton.mp (mem_product.mp (mem_product.mp (mem_filter.mp hy).1).2).2
  rw [weight,transform,dif_neg hc,he]
  by_cases h : c.Coprime (y.1.1*y.1.2)
  · simp only [row,if_pos h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp [row,h]
theorem transform_eq (a : ℤ) {K : Finset ℤ} (hk : 0 ∈ K)
    (l₀ : ℤ → ℂ) (c : ℕ) (hc : 0 < c) (y : W6Index) :
    transform a K l₀ c y =
      if c.Coprime (y.1.1*y.1.2) then
        l₀ 0*inverseRamanujan c (y.1.1*y.1.2) (a*w6IndexFrequency y) +
        ∑ k ∈ K.erase 0, l₀ k*w7Kloosterman c (y.1.1*y.1.2) y.2.2 k (a*w6IndexFrequency y)
      else 0 := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [transform,dif_neg hc.ne']
  split
  · rename_i h
    simp only [kernel,mul_sum]
    rw [sum_comm,← add_sum_erase K _ hk]
    apply congrArg₂ (·+·)
    · rw [← zero_mode,mul_sum]
      exact sum_congr rfl fun x _ => by rw [tone_zero,mul_one,mul_comm]
    · refine sum_congr rfl fun k _ => ?_
      rw [← unit_change h.symm,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  · rfl
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def whole (a : ℤ) (S : Finset ℕ) (H F K : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) :=
  ∑ c ∈ Q, g c*∑ f ∈ F, u f*tested a S H K w v l₀ c f
def portion (a : ℤ) (P : Finset W6Index) (K : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) :=
  ∑ y ∈ P, weight w v u y*∑ c ∈ Q, g c*transform a K l₀ c y
theorem whole_parts (a : ℤ) (S : Finset ℕ) (H F K : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) :
    whole a S H F K Q w v u l₀ g =
      portion a (diagonal a S H F) K Q w v u l₀ g +
      portion a (w6OuterSupport a S H F) K Q w v u l₀ g := by
  rw [whole,portion,portion,← split_rows]
  simp_rw [tested_expand,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
def central (a : ℤ) (P : Finset W6Index) (Q : Finset ℕ) (w : ℕ → ℂ)
    (v u : ℤ → ℂ) (g : ℕ → ℂ) :=
  ∑ y ∈ P, weight w v u y*∑ c ∈ Q, (if c.Coprime (y.1.1*y.1.2) then g c else 0) *
    inverseRamanujan c (y.1.1*y.1.2) (a*w6IndexFrequency y)
def side (a : ℤ) (P : Finset W6Index) (K : Finset ℤ) (Q : Finset ℕ) (w : ℕ → ℂ)
    (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) :=
  ∑ p ∈ P ×ˢ (K.erase 0), WattReturn.rowWeight w (squareWeight v) p.1*
    ∑ c ∈ Q, if c.Coprime (p.1.1.1*p.1.1.2) then
      u p.1.2.2*l₀ p.2*g c*w7Kloosterman c (p.1.1.1*p.1.1.2) p.1.2.2 p.2 (a*w6IndexFrequency p.1)
    else 0
theorem portion_eq (a : ℤ) (P : Finset W6Index) {K : Finset ℤ} (hk : 0 ∈ K)
    {Q : Finset ℕ} (hq : ∀ c ∈ Q, 0 < c) (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) :
    portion a P K Q w v u l₀ g =
      l₀ 0*central a P Q w v u g + side a P K Q w v u l₀ g := by
  rw [portion,central,side,mul_sum,sum_product,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_sum]
  rw [sum_comm (s := K.erase 0),← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [transform_eq a hk l₀ _ (hq c hc)]
  by_cases hh : c.Coprime (y.1.1*y.1.2)
  · simp only [if_pos hh,weight,mul_add,mul_sum]
    apply congrArg₂ (·+·)
    · ring
    exact sum_congr rfl fun _ _ => by ring
  · simp [hh]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def adjust (C : ℝ) (g : ℕ → ℂ) (c : ℕ) := (c:ℂ)/C*g c
theorem central_eq (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) {Q : Finset ℕ}
    (hq : ∀ c ∈ Q, 0 < c) (w : ℕ → ℂ) (v u : ℤ → ℂ) (g : ℕ → ℂ)
    (B C : ℝ) (l : ℂ) :
    ((B/C:ℝ):ℂ)*(l*central a (w6OuterSupport a S H F) Q w v u g) =
      w6Poisson a S H F Q w (squareWeight v) u (adjust C g) B l := by
  change _ = (B:ℂ)*l*
    ∑ y ∈ w6OuterSupport a S H F, weight w v u y *
      ∑ c ∈ Q, (if c.Coprime (y.1.1*y.1.2) then adjust C g c else 0)*
        inverseRamanujan c (y.1.1*y.1.2) (a*w6IndexFrequency y)/(c:ℂ)
  simp only [central,Complex.ofReal_div,mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun c hc => ?_
  have hc' : (c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq c hc).ne'
  by_cases h : c.Coprime (y.1.1*y.1.2)
  · simp only [if_pos h,adjust,div_eq_mul_inv]
    have h' : (c:ℂ)*(c:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hc'
    nth_rw 1 [← mul_one ((B:ℂ)*((C:ℂ)⁻¹)),← h']
    ring
  · simp [h]
theorem exact_split (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ)
    {K : Finset ℤ} (hk : 0 ∈ K) {Q : Finset ℕ} (hq : ∀ c ∈ Q, 0 < c)
    (w : ℕ → ℂ) (v u l₀ : ℤ → ℂ) (g : ℕ → ℂ) (B C : ℝ) :
    ((B/C:ℝ):ℂ)*whole a S H F K Q w v u l₀ g =
      ((B/C:ℝ):ℂ)*portion a (diagonal a S H F) K Q w v u l₀ g +
        (w6Poisson a S H F Q w (squareWeight v) u (adjust C g) B (l₀ 0) +
        w7Sum a S H F K Q w (squareWeight v) (fun f k c => u f*l₀ k*g c) B C) := by
  rw [whole_parts,portion_eq a (w6OuterSupport a S H F) hk hq,mul_add,mul_add,
    central_eq a S H F hq]
  rfl
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
abbrev DiagKey := (ℕ × ℤ) × ℕ × ℤ
def diagKey (y : W6Index) : DiagKey := ((y.1.1,y.2.1.1),y.1.2,y.2.2)
def diagKeys (S : Finset ℕ) (H F : Finset ℤ) : Finset DiagKey :=
  (S ×ˢ H).biUnion fun z => {z} ×ˢ ((z.2.natAbs*z.1).divisors ×ˢ F)
def essential (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) :=
  (diagonal a S H F).filter fun y => y.2.1.1 ≠ 0
variable {a : ℤ} {S : Finset ℕ} {H F : Finset ℤ} {y : W6Index}
theorem diagonal_mem (h : y ∈ diagonal a S H F) :
    (y.1.1 ∈ S ∧ y.1.2 ∈ S) ∧ ((y.2.1.1 ∈ H ∧ y.2.1.2 ∈ H) ∧ y.2.2 ∈ F) ∧
    y.2.1.1*y.1.1 = y.2.1.2*y.1.2 := by
  simp only [diagonal,allRows,mem_filter,mem_product,w6IndexFrequency,sub_eq_zero] at h
  exact ⟨h.1.1.1,h.1.1.2,h.2⟩
theorem essential_key (hs : ∀ s ∈ S, 0 < s) (h : y ∈ essential a S H F) :
    diagKey y ∈ diagKeys S H F := by
  obtain ⟨hy,hn⟩ := mem_filter.mp h
  obtain ⟨⟨hs',_⟩,⟨⟨hi,_⟩,hf⟩,he⟩ := diagonal_mem hy
  refine mem_biUnion.mpr ⟨(y.1.1,y.2.1.1),mem_product.mpr ⟨hs',hi⟩,
    mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,?_⟩,hf⟩⟩⟩
  · have e := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at e
    change y.1.2 ∣ y.2.1.1.natAbs*y.1.1
    rw [e]
    exact dvd_mul_left _ _
  · exact mul_ne_zero (Int.natAbs_ne_zero.mpr hn) (hs _ hs').ne'
theorem diagKey_injective (hs : ∀ s ∈ S, 0 < s) :
    Set.InjOn diagKey ↑(essential a S H F) := by
  rintro ⟨⟨s,t⟩,⟨i,j⟩,f⟩ hy ⟨⟨s',t'⟩,⟨i',j'⟩,f'⟩ hz he
  simp only [diagKey,Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  have hy' := diagonal_mem (mem_filter.mp (show _ ∈ essential a S H F from hy)).1
  have hz' := diagonal_mem (mem_filter.mp (show _ ∈ essential a S H F from hz)).1
  have ht : 0 < t := hs _ hy'.1.2
  have hj : j = j' := mul_right_cancel₀ (show (t:ℤ) ≠ 0 by positivity) (hy'.2.2.symm.trans hz'.2.2)
  rw [hj]
theorem essential_bound (a : ℤ) (hs : ∀ s ∈ S, 0 < s) {D : ℝ} (_hD : 0 ≤ D)
    (hd : ∀ s ∈ S, ∀ i ∈ H, ((i.natAbs*s).divisors.card:ℝ) ≤ D) (F : Finset ℤ) :
    ((essential a S H F).card:ℝ) ≤ (S.card:ℝ)*H.card*D*F.card := by
  have hk := card_le_card_of_injOn diagKey (fun _ h => essential_key hs h)
    (diagKey_injective (a := a) (H := H) (F := F) hs)
  refine (Nat.cast_le.mpr (hk.trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (D*F.card) ?_).trans_eq ?_
  · intro z hz
    obtain ⟨hs',hi⟩ := mem_product.mp hz
    simp only [card_product,card_singleton,one_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hd _ hs' _ hi) (Nat.cast_nonneg _)
  · rw [card_product,nsmul_eq_mul,Nat.cast_mul]
    ring
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
section
variable {c : ℕ} {K : Finset ℤ} {l : ℤ → ℂ} {f : ℤ}
def NoAlias (c : ℕ) (f : ℤ) (K : Finset ℤ) :=
  ∀ k ∈ K.erase 0, 0 < (f*k).natAbs ∧ (f*k).natAbs < c
theorem NoAlias.of_bound (hf : f ≠ 0) (h : ∀ k ∈ K, f.natAbs*k.natAbs < c) :
    NoAlias c f K := by
  intro k hk
  rw [Int.natAbs_mul]
  exact ⟨Nat.mul_pos (Int.natAbs_pos.mpr hf) (Int.natAbs_pos.mpr (mem_erase.mp hk).1),
    h k (mem_erase.mp hk).2⟩
theorem NoAlias.nonzero (h : NoAlias c f K) {k : ℤ} (hk : k ∈ K.erase 0) :
    (f:ZMod c)*k ≠ 0 := by
  rw [← Int.cast_mul,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have h' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h'
  exact (h k hk).2.not_ge (Nat.le_of_dvd (h _ hk).1 h')
end
variable {c : ℕ} [NeZero c] {K : Finset ℤ} {l : ℤ → ℂ} {f : ℤ}
def poly (K : Finset ℤ) (l : ℤ → ℂ) (z : ZMod c) :=
  ∑ k ∈ K, l k*ZMod.stdAddChar ((k:ZMod c)*z)
def Positive (K : Finset ℤ) (l : ℤ → ℂ) :=
  ∀ {c : ℕ} [NeZero c] (z : ZMod c), ((‖poly K l z‖:ℝ):ℂ) = poly K l z
theorem kernel_poly (K : Finset ℤ) (l : ℤ → ℂ) (f : ℤ) (x : (ZMod c)ˣ) :
    kernel K l f x = poly K l ((f:ZMod c)*x.val) := by
  unfold kernel poly tone
  exact sum_congr rfl fun k _ => by rw [mul_comm (f:ZMod c),mul_assoc]
theorem NoAlias.total (h : NoAlias c f K) (hk : 0 ∈ K) (l : ℤ → ℂ) :
    (∑ z : ZMod c, poly K l ((f:ZMod c)*z)) = (c:ℂ)*l 0 := by
  unfold poly
  rw [sum_comm,← add_sum_erase K _ hk]
  have hz : ∀ k ∈ K.erase 0, (∑ z : ZMod c, l k*ZMod.stdAddChar ((k:ZMod c)*((f:ZMod c)*z))) = 0 := by
    intro k hk'
    rw [← mul_sum]
    have he := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c (h.nonzero hk'))
    simp only [AddChar.mulShift_apply] at he
    simp_rw [← mul_assoc (k:ZMod c),mul_comm (k:ZMod c) (f:ZMod c)]
    rw [he,mul_zero]
  rw [sum_eq_zero hz,add_zero]
  simp [ZMod.card,mul_comm]
theorem Positive.mass (hp : Positive K l) (h : NoAlias c f K) (hk : 0 ∈ K) :
    (∑ x : (ZMod c)ˣ, ‖kernel K l f x‖) ≤ (c:ℝ)*‖l 0‖ := by
  let g (z : ZMod c) := ‖poly K l ((f:ZMod c)*z)‖
  have ht : (∑ z : ZMod c, g z) = (c:ℝ)*‖l 0‖ := by
    have he : ((∑ z : ZMod c, g z : ℝ):ℂ) = (c:ℂ)*l 0 := by
      rw [Complex.ofReal_sum,← h.total hk l]
      exact sum_congr rfl fun _ _ => hp _
    have hn := congrArg norm he
    rw [Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),norm_mul,Complex.norm_natCast] at hn
    exact hn
  have hm := sum_le_sum_of_subset_of_nonneg (f := g)
    (subset_univ (univ.image (fun x : (ZMod c)ˣ => x.val))) (fun _ _ _ => norm_nonneg _)
  rw [sum_image (Units.val_injective.injOn)] at hm
  simp_rw [kernel_poly]
  exact hm.trans_eq ht
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {a : ℤ} {c : ℕ} {K : Finset ℤ} {l : ℤ → ℂ} {y : W6Index} {S : Finset ℕ}
  {H F : Finset ℤ} {w : ℕ → ℂ} {v u : ℤ → ℂ}
theorem transform_diagonal (hp : Positive K l) (hk : 0 ∈ K) (hc : 0 < c)
    (hy : w6IndexFrequency y = 0) (h : NoAlias c y.2.2 K) (a : ℤ) :
    ‖transform a K l c y‖ ≤ (c:ℝ)*‖l 0‖ := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [transform,dif_neg hc.ne']
  split
  · simp only [hy,mul_zero,phase,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,one_mul]
    exact (norm_sum_le _ _).trans (hp.mass h hk)
  · rw [norm_zero]
    positivity
theorem weight_le (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1)
    (hu : ∀ i ∈ F, ‖u i‖ ≤ 1) (hy : y ∈ diagonal a S H F) : ‖weight w v u y‖ ≤ 1 := by
  obtain ⟨⟨hs,ht⟩,⟨⟨hi,hj⟩,hf⟩,_⟩ := diagonal_mem hy
  simp only [weight,WattReturn.rowWeight,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hw _ hs) (norm_nonneg _) (hw _ ht))
    (norm_nonneg _) (square_norm hv _ hi _ hj)) (norm_nonneg _) (hu _ hf)
def diagPrice (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) (D : ℝ) (l : ℤ → ℂ) (g : ℕ → ℂ) :=
  (S.card:ℝ)*H.card*D*F.card*(∑ c ∈ Q, ‖g c‖*((c:ℝ)*‖l 0‖))
theorem diagonal_bound (a : ℤ) (hs : ∀ s ∈ S, 0 < s) (hp : Positive K l) (hk : 0 ∈ K)
    {Q : Finset ℕ} (hq : ∀ c ∈ Q, 0 < c) (h : ∀ c ∈ Q, ∀ f ∈ F, NoAlias c f K)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ s ∈ S, ∀ i ∈ H, ((i.natAbs*s).divisors.card:ℝ) ≤ D)
    (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1) (hz : v 0 = 0)
    (hu : ∀ i ∈ F, ‖u i‖ ≤ 1) (g : ℕ → ℂ) :
    ‖portion a (diagonal a S H F) K Q w v u l g‖ ≤ diagPrice S H F Q D l g := by
  let b := ∑ c ∈ Q, ‖g c‖*((c:ℝ)*‖l 0‖)
  have hb : 0 ≤ b := by unfold b; positivity
  have he : portion a (diagonal a S H F) K Q w v u l g =
      portion a (essential a S H F) K Q w v u l g := by
    refine Eq.symm (Finset.sum_filter_of_ne ?_)
    intro y _ hn hy
    exact hn (by simp only [weight,WattReturn.rowWeight,squareWeight,hy,hz,zero_mul,mul_zero])
  rw [he,portion]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ b ?_).trans ?_)
  · intro y hy
    have hy' := (mem_filter.mp hy).1
    have hf := (diagonal_mem hy').2.1.2
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (weight_le hw hv hu hy')).trans ?_
    refine (norm_sum_le _ _).trans (sum_le_sum fun c hc => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (transform_diagonal hp hk (hq c hc)
      (mem_filter.mp hy').2 (h _ hc _ hf) a) (norm_nonneg _)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (essential_bound a hs hD hd F) hb
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def zeroPrice (S : Finset ℕ) (H F : Finset ℤ) (L U M : ℕ) (B : ℝ) (l : ℤ → ℂ) :=
  |B| * ‖l 0‖ * ((S.card:ℝ)^2*H.card^2*F.card*((U:ℝ)/L*M))
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
def coeff (R : ℕ) : ℕ → ℤ → ℂ
  | 0 => fun k => if k = 0 then R else 0
  | n+1 => fun k => (R:ℂ)⁻¹^2 * ∑ i ∈ range R, ∑ j ∈ range R,
      coeff R n (k-((i:ℤ)-j))
theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
theorem step_index {n R i j : ℕ} {k : ℤ} (hi : i ∈ range R) (hj : j ∈ range R)
    (hk : k ∈ indices n R) : k+((i:ℤ)-j) ∈ indices (n+1) R := by
  rw [indices,mem_Icc,Nat.succ_mul]
  rw [indices,mem_Icc] at hk
  rw [mem_range] at hi hj
  omega
theorem coeff_support (R n : ℕ) (k : ℤ) (hk : k ∉ indices n R) : coeff R n k = 0 := by
  induction n generalizing k with
  | zero =>
    have h : k ≠ 0 := by simpa [indices] using hk
    simp [coeff,h]
  | succ n ih =>
    rw [coeff]
    refine (congrArg (fun z : ℂ => (R:ℂ)⁻¹^2*z) (sum_eq_zero fun i hi =>
      sum_eq_zero fun j hj => ih _ ?_)).trans (mul_zero _)
    intro h
    exact hk (by simpa only [sub_add_cancel] using step_index hi hj h)
theorem first_coeff (R : ℕ) (hR : 0 < R) (k : ℤ) : ‖coeff R 1 k‖ ≤ 1 := by
  have h : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hsum (i : ℕ) : (∑ j ∈ range R, ‖coeff R 0 (k-((i:ℤ)-j))‖) ≤ R := by
    have he (j : ℕ) : ‖coeff R 0 (k-((i:ℤ)-j))‖ =
        if (j:ℤ) = i-k then (R:ℝ) else 0 := by
      simp only [coeff,show k-((i:ℤ)-j) = 0 ↔ (j:ℤ) = i-k by omega]
      split <;> simp
    simp_rw [he]
    rw [← sum_filter]
    rw [sum_const,nsmul_eq_mul]
    have hc : ((range R).filter (fun j : ℕ => (j:ℤ) = i-k)).card ≤ 1 := by
      refine card_le_one.mpr fun j hj t ht => ?_
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp ht).2
      omega
    exact mul_le_of_le_one_left h.le (by exact_mod_cast hc)
  rw [coeff,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => (norm_sum_le _ _).trans (hsum i))) (by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
theorem coeff_bound (R : ℕ) (hR : 0 < R) (n : ℕ) (k : ℤ) :
    ‖coeff R (n+1) k‖ ≤ 1 := by
  induction n generalizing k with
  | zero => exact first_coeff R hR k
  | succ n ih =>
    have h : (0:ℝ) < R := Nat.cast_pos.mpr hR
    rw [coeff,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ih _)))
      (by positivity)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
    field_simp
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c] {i j n R : ℕ}
def char (z : ZMod c) (k : ℤ) := ZMod.stdAddChar ((k:ZMod c)*z)
def mean (R : ℕ) (z : ZMod c) := (R:ℂ)⁻¹*∑ i ∈ range R, char z i
theorem char_add (z : ZMod c) (k l : ℤ) : char z (k+l) = char z k*char z l := by
  rw [char,Int.cast_add,add_mul,AddChar.map_add_eq_mul]; rfl
theorem char_neg (z : ZMod c) (k : ℤ) : char z (-k) = conj (char z k) := by
  have h : ‖char z k‖ = 1 := by rw [char,ZMod.stdAddChar_apply,Circle.norm_coe]
  have he := char_add z (-k) k
  rw [neg_add_cancel,show char z 0 = 1 by simp [char]] at he
  calc
    _ = char z (-k)*(char z k*conj (char z k)) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_one]
    _ = _ := by rw [← mul_assoc,← he,one_mul]
theorem shift_sum (z : ZMod c) (n : ℕ) (hi : i ∈ range R) (hj : j ∈ range R) :
    (∑ k ∈ indices (n+1) R, coeff R n (k-((i:ℤ)-j))*char z k) =
      poly (indices n R) (coeff R n) z*(char z i*conj (char z j)) := by
  let d : ℤ := (i:ℤ)-j
  let T := (indices n R).image (fun k => k+d)
  have ht : T ⊆ indices (n+1) R := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact step_index hi hj hk
  rw [← sum_subset ht (fun k _ h => show coeff R n (k-d)*char z k = 0 from by
    rw [coeff_support _ _ _ (fun h' => h (mem_image.mpr ⟨k-d,h',sub_add_cancel _ _⟩)),zero_mul])]
  unfold T
  rw [sum_image (show Set.InjOn (fun k : ℤ => k+d) ↑(indices n R) from fun _ _ _ _ h => add_right_cancel h),poly,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [add_sub_cancel_right,char_add,show d = (i:ℤ) + -j from sub_eq_add_neg _ _,char_add,char_neg,mul_assoc]
  rfl
theorem poly_step (z : ZMod c) (R n : ℕ) :
    poly (indices (n+1) R) (coeff R (n+1)) z =
      poly (indices n R) (coeff R n) z*(‖mean R z‖^2:ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold poly
  simp only [coeff,mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm]
  have he (i : ℕ) (hi : i ∈ range R) :
      (∑ k ∈ indices (n+1) R, ∑ j ∈ range R,
        coeff R n (k-((i:ℤ)-j))*char z k) =
      ∑ j ∈ range R, poly (indices n R) (coeff R n) z*(char z i*conj (char z j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j hj => shift_sum z n hi hj
  change (R:ℂ)⁻¹^2*(∑ i ∈ range R, ∑ k ∈ indices (n+1) R, ∑ j ∈ range R,
        coeff R n (k-((i:ℤ)-j))*char z k) = _
  rw [sum_congr rfl he]
  simp only [← mul_sum,← sum_mul,mean,map_mul,map_inv₀,map_natCast,map_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [← mul_assoc]
  rw [← sum_mul]
  unfold poly
  ring
theorem poly_value (z : ZMod c) (R n : ℕ) :
    poly (indices n R) (coeff R n) z = (((R:ℝ)*(‖mean R z‖^2)^n:ℝ):ℂ) := by
  induction n with
  | zero => simp [indices,coeff,poly]
  | succ n ih => rw [poly_step,ih,pow_succ _ n,← mul_assoc,← Complex.ofReal_mul]
theorem positive_coeff (R n : ℕ) : Positive (indices n R) (coeff R n) := by
  intro c inst z
  rw [poly_value,Complex.norm_of_nonneg (by positivity)]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c R : ℕ} [NeZero c]
theorem char_cast (b k : ℤ) :
    char (b:ZMod c) k = wave ((k:ℝ)*b/c) := by
  rw [char,← Int.cast_mul,ZMod.stdAddChar_coe,wave,fourierChar_apply]
  push_cast
  apply congrArg Complex.exp
  ring
theorem near_char {b : ℤ} (h : 8*π*R*|(b:ℝ)| ≤ c) (i : ℕ) (hi : i ∈ range R) :
    ‖char (b:ZMod c) i-1‖ ≤ 1/2 := by
  have hc : (0:ℝ) < c := Nat.cast_pos.mpr (NeZero.pos _)
  have h' : (i:ℝ) ≤ R := Nat.cast_le.mpr (mem_range.mp hi).le
  rw [char_cast,wave,fourierChar_apply]
  have hh := exp_difference (2*π*((i:ℤ)* (b:ℝ)/c)) 0
  rw [Complex.ofReal_zero,zero_mul,Complex.exp_zero,sub_zero] at hh
  refine hh.trans ?_
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π),abs_div,abs_mul,abs_of_pos hc,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hc]
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' pi_pos.le) (abs_nonneg (b:ℝ))]
theorem near_mean (hR : 0 < R) {b : ℤ} (h : 8*π*R*|(b:ℝ)| ≤ c) :
    1/2 ≤ ‖mean R (b:ZMod c)‖ := by
  have hR' : 0 < (R:ℝ) := by positivity
  have he : mean R (b:ZMod c)-1 = (R:ℂ)⁻¹*∑ i ∈ range R, (char (b:ZMod c) i-1) := by
    rw [mean,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,mul_sub,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR.ne' : (R:ℂ) ≠ 0)]
  have ht : ‖mean R (b:ZMod c)-1‖ ≤ 1/2 := by
    rw [he,norm_mul,norm_inv,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_card_nsmul _ _ _ (near_char h))) (by positivity)).trans_eq ?_
    rw [card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hR'.ne']
  have hx := norm_sub_norm_le (1:ℂ) (mean R (b:ZMod c))
  rw [norm_one,norm_sub_rev] at hx
  linarith only [ht,hx]
theorem near_poly (hR : 0 < R) {b : ℤ} (h : 8*π*R*|(b:ℝ)| ≤ c) (n : ℕ) :
    (R:ℝ)*(1/4:ℝ)^n ≤ ‖poly (indices n R) (coeff R n) (b:ZMod c)‖ := by
  rw [poly_value,Complex.norm_of_nonneg (by positivity)]
  have hh : (1:ℝ)/4 ≤ ‖mean R (b:ZMod c)‖^2 :=
    (show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (near_mean hR h) 2)
  gcongr
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c] {T : Finset ℤ} {R : ℕ}
def localWeight (T : Finset ℤ) (f : ℤ) (x : (ZMod c)ˣ) :=
  ((T.filter (fun b : ℤ => (b:ZMod c) = (f:ZMod c)*x.val)).card:ℝ)
def Within (c R : ℕ) (T : Finset ℤ) := ∀ b ∈ T, 8*π*R*|(b:ℝ)| ≤ c
theorem Within.injective (h : Within c R T) (hR : 0 < R) :
    Set.InjOn (fun b : ℤ => (b:ZMod c)) ↑T := by
  intro b hb b' hb' he
  have hc : (0:ℝ) < c := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have ht (t : ℤ) (ht : t ∈ T) : 4*|(t:ℝ)| ≤ c := by
    have hu : (4:ℝ) ≤ 8*π*R := by
      linarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left h₁ pi_pos.le]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (h t ht)
  by_contra hne
  have hz : c ∣ (b-b').natAbs := by
    have he' : ((b-b':ℤ):ZMod c) = 0 := by rw [Int.cast_sub,sub_eq_zero];exact he
    have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he')
    rwa [Int.natAbs_natCast] at hh
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hz
  have hle' : (c:ℝ) ≤ |(b:ℝ)-b'| := by
    rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr hle
  linarith only [hc,hle',abs_sub (b:ℝ) (b':ℝ),ht b hb,ht b' hb']
theorem Within.cover (h : Within c R T) (hR : 0 < R) (n : ℕ) (f : ℤ) (x : (ZMod c)ˣ) :
    ((R:ℝ)*(1/4:ℝ)^n)*localWeight T f x ≤ ‖kernel (indices n R) (coeff R n) f x‖ := by
  let J := T.filter (fun b : ℤ => (b:ZMod c) = (f:ZMod c)*x.val)
  have hcard : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact h.injective hR (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  change _ * (J.card:ℝ) ≤ _
  rcases J.eq_empty_or_nonempty with hJ|⟨b,hb⟩
  · simp only [hJ,card_empty,Nat.cast_zero,mul_zero,norm_nonneg]
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  rw [kernel_poly,← he]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ (R:ℝ)*(1/4:ℝ)^n) (by exact_mod_cast hcard : (J.card:ℝ) ≤ 1)).trans
    (near_poly hR (h _ hb) n)
def lattice (a : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) (f : ℤ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ‖amplitude a S H w v x‖^2*localWeight T f x
def scale (R n : ℕ) := (R:ℝ)*(1/4:ℝ)^n
theorem lattice_bound (a : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (h : Within c R T) (hR : 0 < R) (n : ℕ) (f : ℤ) :
    scale R n*lattice a S H T w v c f ≤
      (tested a S H (indices n R) w v (coeff R n) c f).re := by
  rw [lattice,tested,dif_neg (NeZero.ne c),dif_neg (NeZero.ne c),Complex.re_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have ht : ((‖kernel (indices n R) (coeff R n) f x‖:ℝ):ℂ) =
      kernel (indices n R) (coeff R n) f x := by
    rw [kernel_poly]
    exact positive_coeff R n _
  rw [← ht,← Complex.ofReal_mul,Complex.ofReal_re,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.cover hR n f x) (sq_nonneg _)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def reciprocal (a f b : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) [NeZero c] :=
  ∑ s ∈ S, ∑ i ∈ H, if s.Coprime a.natAbs ∧ c.Coprime s then
    conj (w s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) else 0
def raw (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) ∧ IsUnit (f:ZMod c) then
      ‖reciprocal a f b S H w v c‖^2 else 0
theorem change_residue (a f b : ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (x : (ZMod c)ˣ)
    (hb : IsUnit (b:ZMod c)) (he : (b:ZMod c) = (f:ZMod c)*x.val) :
    reciprocal a f b S H w v c = amplitude a S H w v x := by
  unfold reciprocal amplitude term
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    have hu : IsUnit (s:ZMod c) :=
      by simpa only [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime s h.2.symm).isUnit
    have hi : ((s:ZMod c)*x.val)⁻¹ = (f:ZMod c)*((b:ZMod c)*s)⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      calc
        _ = ((b:ZMod c)*s)*((b:ZMod c)*s)⁻¹ := by rw [he];ring
        _ = _ := ZMod.mul_inv_of_unit _ (hb.mul hu)
    rw [phase,Int.cast_mul,hi]
    simp only [mul_assoc]
  · rfl
theorem raw_le_lattice (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (c : ℕ) :
    raw a f S H T w v c ≤ lattice a S H T w v c f := by
  by_cases hc : c = 0
  · simp [raw,lattice,hc]
  let : NeZero c := ⟨hc⟩
  rw [raw,lattice,dif_neg hc,dif_neg hc]
  have he (x : (ZMod c)ˣ) : localWeight T f x =
      ∑ b ∈ T, if (b:ZMod c) = (f:ZMod c)*x.val then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,localWeight]
  simp_rw [he,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun b _ => ?_
  have hp (x : (ZMod c)ˣ) (_ : x ∈ (univ : Finset (ZMod c)ˣ)) :
      0 ≤ ‖amplitude a S H w v x‖^2*(if (b:ZMod c) = (f:ZMod c)*x.val then (1:ℝ) else 0) := by
    split <;> positivity
  split
  · rename_i h
    obtain ⟨u,hu⟩ := h.2
    obtain ⟨t,ht⟩ := h.1
    let x := u⁻¹*t
    have hx : (b:ZMod c) = (f:ZMod c)*x.val := by
      rw [← hu,← ht,← Units.val_mul]
      simp [x]
    refine le_trans ?_ (single_le_sum hp (mem_univ x))
    rw [if_pos hx,mul_one,change_residue a f b S H w v x h.1 hx]
  · exact sum_nonneg hp
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def squares (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (u : ℤ → ℝ) (g : ℕ → ℝ) :=
  ∑ c ∈ Q, g c*∑ f ∈ F, u f*raw a f S H T w v c
theorem raw_majorant (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) {u : ℤ → ℝ} {g : ℕ → ℝ}
    (hu : ∀ f ∈ F, 0 ≤ u f) (hg : ∀ c ∈ Q, 0 ≤ g c) (hq : ∀ c ∈ Q, 0 < c)
    {R : ℕ} (hR : 0 < R) (hT : ∀ c ∈ Q, Within c R T) (n : ℕ) :
    scale R n*squares a S H T F Q w v u g ≤
      (whole a S H F (indices n R) Q w v (fun f => (u f:ℂ)) (coeff R n) (fun c => (g c:ℂ))).re := by
  unfold squares whole
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun f hf => ?_) (hg _ hc)
  rw [mul_left_comm]
  let : NeZero c := ⟨(hq _ hc).ne'⟩
  have h₀ : 0 ≤ scale R n := by unfold scale; positivity
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (raw_le_lattice a f S H T w v c) h₀).trans (lattice_bound a S H w v (hT _ hc) hR n f)) (hu f hf)
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinFourthReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def elementary (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) (L U M : ℕ) (B : ℝ) :=
  B*((S.card:ℝ)*H.card*M*F.card*Q.card + (S.card:ℝ)^2*H.card^2*F.card*((U:ℝ)/L*M))
theorem central_bound {S : Finset ℕ} {H F : Finset ℤ} {Q : Finset ℕ} {L U M : ℕ}
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) {g : ℕ → ℝ} (hg : ∀ c ∈ Q, 0 ≤ g c)
    (had : ∀ c ∈ Q, (c:ℝ)/C*g c ∈ Set.Icc (0:ℝ) 1)
    {l : ℤ → ℂ} (hl : ‖l 0‖ ≤ 1) :
    |B/C| *diagPrice S H F Q M l (fun c => (g c:ℂ)) + zeroPrice S H F L U M B l ≤
      elementary S H F Q L U M B := by
  have hx (c : ℕ) (h : c ∈ Q) : ‖(g c:ℂ)‖*((c:ℝ)*‖l 0‖) ≤ C := by
    rw [Complex.norm_of_nonneg (hg _ h),← mul_assoc]
    refine (mul_le_of_le_one_right (mul_nonneg (hg _ h) (Nat.cast_nonneg _)) hl).trans ?_
    have hh := (had _ h).2
    rw [div_mul_eq_mul_div,div_le_iff₀ hc,one_mul,mul_comm] at hh
    exact hh
  have hs := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hs
  rw [abs_of_nonneg (div_nonneg hb hc.le),diagPrice,zeroPrice,abs_of_nonneg hb,elementary,mul_add B]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity :
        (0:ℝ) ≤ (S.card:ℝ)*H.card*M*F.card)) (div_nonneg hb hc.le)).trans_eq ?_
    field_simp
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hl) (by positivity)
theorem scale_cancel {C : ℝ} (hc : 0 < C) {R : ℕ} (hr : 0 < R) (n : ℕ)
    (A B : ℝ) (h : C/R/C*(scale R n*A) ≤ B) : A ≤ 4^n*B := by
  have hr' : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have hh : C/R/C*(scale R n*A) = A/4^n := by
    unfold scale
    rw [div_pow,one_pow]
    field_simp
  rw [hh,div_le_iff₀ (by positivity),mul_comm B] at h
  exact h
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn
def ModulusProfile (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x ∉ Set.Icc (1/2:ℝ) 4, g x = 0) ∧
    (∀ x : ℝ, 0 ≤ g x) ∧ (∀ x : ℝ, x*g x ≤ 1)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def before (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) then ‖reciprocal a f b S H w v c‖^2 else 0
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinUniformReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def pad (x : ℝ) := Real.smoothTransition (2*x-1)*Real.smoothTransition ((4-x)/2)/4
theorem pad_profile : ModulusProfile pad := by
  have hs : ∀ x ∉ Set.Icc (1/2:ℝ) 4, pad x = 0 := by
    intro x h
    rcases lt_or_ge x (1/2) with h₁|h₁
    · rw [pad,Real.smoothTransition.zero_of_nonpos (show 2*x-1 ≤ 0 by linarith),zero_mul,zero_div]
    have h₂ : 4 < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
    rw [pad,Real.smoothTransition.zero_of_nonpos (show (4-x)/2 ≤ 0 by linarith),mul_zero,zero_div]
  have hp (x : ℝ) : 0 ≤ pad x := div_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) (by norm_num)
  refine ⟨?_,hs,hp,?_⟩
  · have h₁ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2*x-1)) :=
      Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2*x-1) by fun_prop)
    have h₂ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((4-x)/2)) :=
      Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => (4-x)/2) by fun_prop)
    exact (h₁.mul h₂).div_const _
  · intro x
    by_cases h : x ∈ Set.Icc (1/2:ℝ) 4
    · refine (mul_le_mul_of_nonneg_right h.2 (hp x)).trans ?_
      rw [pad,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    · simp [hs _ h]
end H1Head.Pascadi.W5
end
end
end
/- H1AddDirectFourthReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn
def stretch (f : ℤ) (H : Finset ℤ) := H.image (fun i => f*i)
def pull (f : ℤ) (v : ℤ → ℂ) (j : ℤ) := v (j/f)
def stretchRow (f : ℤ) (y : W6Index) : W6Index :=
  (y.1,(f*y.2.1.1,f*y.2.1.2),y.2.2)
variable {f : ℤ} {H : Finset ℤ} {v : ℤ → ℂ}
theorem pull_apply (hf : f ≠ 0) (v : ℤ → ℂ) (i : ℤ) : pull f v (f*i) = v i := by
  rw [pull,Int.mul_ediv_cancel_left _ hf]
theorem pull_bound (hf : f ≠ 0) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1) :
    ∀ j ∈ stretch f H, ‖pull f v j‖ ≤ 1 := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [pull_apply hf]
  exact hv i hi
theorem pull_zero (f : ℤ) (hz : v 0 = 0) : pull f v 0 = 0 := by simp [pull,hz]
theorem stretch_card (hf : f ≠ 0) (H : Finset ℤ) : (stretch f H).card = H.card :=
  card_image_of_injective _ (mul_right_injective₀ hf)
theorem stretch_inj (hf : f ≠ 0) : Function.Injective (stretchRow f) := by
  rintro ⟨st,⟨i,j⟩,d⟩ ⟨st',⟨i',j'⟩,d'⟩ h
  simpa only [stretchRow,Prod.mk.injEq,mul_right_inj' hf] using h
theorem stretch_freq (f : ℤ) (y : W6Index) :
    w6IndexFrequency (stretchRow f y) = f*w6IndexFrequency y := by
  simp only [stretchRow,w6IndexFrequency]
  ring
theorem stretch_rows (hf : f ≠ 0) (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) :
    w6OuterSupport a S (stretch f H) F = (w6OuterSupport a S H F).image (stretchRow f) := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨hst,⟨⟨hi,hj⟩,hd⟩⟩,hc,hne⟩ := show
        (y.1 ∈ S ×ˢ S ∧ ((y.2.1.1 ∈ stretch f H ∧ y.2.1.2 ∈ stretch f H) ∧ y.2.2 ∈ F)) ∧
        (y.1.1*y.1.2).Coprime a.natAbs ∧ w6IndexFrequency y ≠ 0 from by
      simpa only [w6OuterSupport,mem_filter,mem_product] using hy
    obtain ⟨i,hi',he⟩ := mem_image.mp hi
    obtain ⟨j,hj',he'⟩ := mem_image.mp hj
    let z : W6Index := (y.1,(i,j),y.2.2)
    have hz : stretchRow f z = y := by simp only [stretchRow,z,he,he']
    have hn : w6IndexFrequency z ≠ 0 := by
      intro h
      exact hne (by rw [← hz,stretch_freq,h,mul_zero])
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_product.mpr ⟨hst,mem_product.mpr
      ⟨mem_product.mpr ⟨hi',hj'⟩,hd⟩⟩,hc,hn⟩,hz⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hc,hn⟩ := mem_filter.mp hz
    obtain ⟨hst,hi⟩ := mem_product.mp hm
    obtain ⟨hij,hd⟩ := mem_product.mp hi
    obtain ⟨hi',hj'⟩ := mem_product.mp hij
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hst,mem_product.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hi',mem_image_of_mem _ hj'⟩,hd⟩⟩,hc,by rw [stretch_freq]; exact mul_ne_zero hf hn⟩
theorem before_eq (hf : f ≠ 0) (a : ℤ) (S : Finset ℕ) (H T : Finset ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (c : ℕ) :
    before a f S H T w v c = W5.raw a 1 S (stretch f H) T w (pull f v) c := by
  by_cases hc : c = 0
  · simp [before,W5.raw,hc]
  let : NeZero c := ⟨hc⟩
  rw [before,W5.raw,dif_neg hc,dif_neg hc]
  refine sum_congr rfl fun b _ => ?_
  simp only [Int.cast_one,isUnit_one,and_true]
  by_cases hb : IsUnit (b:ZMod c)
  · rw [if_pos hb,if_pos hb]
    apply congrArg (fun z : ℂ => ‖z‖^2)
    unfold reciprocal stretch
    refine sum_congr rfl fun s hs => ?_
    rw [sum_image (mul_right_injective₀ hf).injOn]
    refine sum_congr rfl fun i hi => ?_
    simp only [pull_apply hf,Int.cast_mul,Int.cast_one,mul_one,
      show (a:ZMod c)*i*f = a*((f:ZMod c)*i) by ring]
  · rw [if_neg hb,if_neg hb]
end H1Head.Pascadi.W5.Direct
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn
open H1Head.Pascadi.Additive
def streak (a : ℤ) (m : WattReturn.Marks) (F K : Finset ℤ) (V : Finset ℕ)
    (w : ℕ → ℂ) (v k : ℤ → ℂ) (g : ℝ → ℂ) (B C : ℝ) :=
  ∑ f ∈ F, w7Sum a m.S (stretch f m.H) {1} K V w (squareWeight (pull f v))
    (fun _ j c => (1:ℂ)*k j*g ((c:ℝ)/C)) B C
end H1Head.Pascadi.W5.Direct
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn
open H1Head.Pascadi.Additive
def mainPart (a : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (g : ℕ → ℝ) :=
  ∑ c ∈ Q, g c*W5.raw a 1 S H T w v c
theorem single_bound {a : ℤ} (ha : a ≠ 0) {S : Finset ℕ} (hs : ∀ s ∈ S, 0 < s)
    {Q : Finset ℕ} {L U : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    {H T : Finset ℤ} {R r : ℕ} (hR : 0 < R) (hT : ∀ c ∈ Q, Within c R T)
    (hal : (r+1)*R < L)
    {M : ℕ} (hd : ∀ s ∈ S, ∀ i ∈ H, (i.natAbs*s).divisors.card ≤ M)
    {w : ℕ → ℂ} {v : ℤ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1)
    (hz : v 0 = 0) {g : ℕ → ℝ} (hg : ∀ c ∈ Q, 0 ≤ g c)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) (had : ∀ c ∈ Q, (c:ℝ)/C*g c ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ i ∈ w6OuterSupport a S H {1}, (a*w6IndexFrequency i).natAbs.divisors.card ≤ M) :
    B/C*(scale R (r+1)*mainPart a S H T Q w v g) ≤
      elementary S H {1} Q L U M B +
        (w7Sum a S H {1} (indices (r+1) R) Q w (squareWeight v)
          (fun _ k c => (1:ℂ)*coeff R (r+1) k*(g c:ℂ)) B C).re := by
  have hq (c : ℕ) (hc : c ∈ Q) := hL.trans_le (mem_Icc.mp (hQ hc)).1
  have hi : 0 ∈ indices (r+1) R := indices_iff.mpr (by simp)
  have hal' (c : ℕ) (hc : c ∈ Q) (f : ℤ) (hf : f ∈ ({1}:Finset ℤ)) :
      NoAlias c f (indices (r+1) R) := by
    rw [mem_singleton] at hf
    subst f
    exact NoAlias.of_bound one_ne_zero fun _ hk => by
      simpa using (indices_iff.mp hk).trans_lt (hal.trans_le (mem_Icc.mp (hQ hc)).1)
  have ha' : ∀ c ∈ Q, ‖adjust C (fun c => (g c:ℂ)) c‖ ≤ 1 := by
    intro c h
    rw [adjust,← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
      Complex.norm_of_nonneg (had c h).1]
    exact (had c h).2
  have hu : ∀ _i ∈ ({1}:Finset ℤ), ‖(1:ℂ)‖ ≤ 1 := by simp
  have h₀ := raw_majorant a S H T {1} Q w v (u := fun _ => 1) (fun _ _ => zero_le_one)
    hg hq hR hT (r+1)
  have h₁ := diagonal_bound a hs (positive_coeff R (r+1)) hi hq hal' (Nat.cast_nonneg M)
    (fun s hs i hi => Nat.cast_le.mpr (hd s hs i hi)) hw hv hz (u := fun _ => 1) hu (fun c => (g c:ℂ))
  have h₂ := norm_w6Poisson_le ha S H {1} Q hL hQ w (squareWeight v) (fun _ => 1)
    (adjust C (fun c => (g c:ℂ))) B (coeff R (r+1) 0) M hw (square_norm hv) hu ha' hM
  have he : squares a S H T {1} Q w v (fun _ => 1) g = mainPart a S H T Q w v g := by
    simp only [squares,mainPart,sum_singleton,one_mul]
  rw [he] at h₀
  simp only [Complex.ofReal_one] at h₀
  refine (mul_le_mul_of_nonneg_left h₀ (div_nonneg hb hc.le)).trans ?_
  rw [← Complex.re_ofReal_mul,exact_split a S H {1} hi hq,Complex.add_re,Complex.add_re,← add_assoc]
  refine add_le_add (le_trans (add_le_add ?_ ((Complex.re_le_norm _).trans h₂))
    (central_bound hb hc hg had (coeff_bound _ hR r 0))) le_rfl
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
end H1Head.Pascadi.W5.Direct
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn
open H1Head.Pascadi.Additive
def sweep (m : WattReturn.Marks) (a : ℤ) (T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (g : ℕ → ℝ) :=
  ∑ f ∈ F, ∑ c ∈ Q, g c*before a f m.S m.H T w v c
structure Basic (m : WattReturn.Marks) (a : ℤ) (F : Finset ℤ) (M : ℕ) : Prop where
  shift : a ≠ 0
  marks : ∀ s ∈ m.S, 0 < s
  signed : ∀ f ∈ F, f ≠ 0
  diagonal : ∀ f ∈ F, ∀ s ∈ m.S, ∀ i ∈ m.H, ((f*i).natAbs*s).divisors.card ≤ M
  det : ∀ f ∈ F, ∀ y ∈ m.rows a, (WattReturn.det (f*a) y).natAbs.divisors.card ≤ M
variable {m : WattReturn.Marks} {a : ℤ} {F : Finset ℤ} {M : ℕ}
theorem Basic.diag (h : Basic m a F M) {f : ℤ} (hf : f ∈ F) (s : ℕ) (hs : s ∈ m.S)
    (j : ℤ) (hj : j ∈ stretch f m.H) : (j.natAbs*s).divisors.card ≤ M := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact h.diagonal f hf s hs i hi
theorem Basic.off (h : Basic m a F M) {f : ℤ} (hf : f ∈ F) (y : W6Index)
    (hy : y ∈ w6OuterSupport a m.S (stretch f m.H) {1}) :
    (a*w6IndexFrequency y).natAbs.divisors.card ≤ M := by
  rw [stretch_rows (h.signed f hf)] at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hz,hc,hn⟩ := mem_filter.mp hz
  obtain ⟨hs,ht⟩ := mem_product.mp hz
  have hz' : (z.1,z.2.1,(0:ℤ)) ∈ m.rows a :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr ⟨(mem_product.mp ht).1,mem_singleton_self _⟩⟩,hc,hn⟩
  rw [stretch_freq,← mul_assoc,mul_comm a]
  exact h.det f hf (z.1,z.2.1,0) hz'
theorem central_sum (m : WattReturn.Marks) (F : Finset ℤ) (Q : Finset ℕ)
    (L U M : ℕ) (B : ℝ) :
    (∑ _f ∈ F, elementary m.S m.H {1} Q L U M B) = elementary m.S m.H F Q L U M B := by
  rw [sum_const,nsmul_eq_mul,elementary,elementary,card_singleton]
  push_cast
  ring
theorem sweep_bound {T : Finset ℤ} {Q : Finset ℕ} {L U : ℕ}
    (h : Basic m a F M) (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    {R r : ℕ} (hR : 0 < R) (hT : ∀ c ∈ Q, Within c R T)
    (hal : (r+1)*R < L)
    {w : ℕ → ℂ} {v : ℤ → ℂ} (hw : ∀ s ∈ m.S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ m.H, ‖v i‖ ≤ 1)
    (hz : v 0 = 0) {g : ℝ → ℝ} (hg : ModulusProfile g) {C : ℝ} (hc : 0 < C) :
    C/R/C*(scale R (r+1)*sweep m a T F Q w v (fun c => g ((c:ℝ)/C))) ≤
      elementary m.S m.H F Q L U M (C/R) +
        ‖streak a m F (indices (r+1) R) Q w v (coeff R (r+1)) (fun x => (g x:ℂ)) (C/R) C‖ := by
  have hg₀ (c : ℕ) (_ : c ∈ Q) : 0 ≤ g ((c:ℝ)/C) := hg.2.2.1 _
  have hg₁ (c : ℕ) (h : c ∈ Q) : (c:ℝ)/C*g ((c:ℝ)/C) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by positivity) (hg₀ c h),hg.2.2.2 _⟩
  refine le_trans ?_ (add_le_add le_rfl (Complex.re_le_norm _))
  rw [sweep,mul_sum,mul_sum,← central_sum,streak,Complex.re_sum,← sum_add_distrib]
  apply sum_le_sum
  intro f hf
  have hs := h.signed f hf
  simp_rw [before_eq hs]
  have h₁ := single_bound h.shift h.marks hL hQ hR hT hal (h.diag hf) hw
    (pull_bound hs hv) (pull_zero f hz) hg₀ (by positivity : 0 ≤ C/R) hc hg₁ (h.off hf)
  unfold elementary at h₁ ⊢
  rw [stretch_card hs] at h₁
  exact h₁
end H1Head.Pascadi.W5.Direct
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open scoped Interval
open H1Head.Pascadi H1Head.Pascadi.W5 H1Head.Pascadi.Additive
open scoped Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem signedCenterIdentity (a : ℤ) (m : WattReturn.Marks)
    (F : Finset ℤ) (Q : Finset ℕ) (r R : ℕ) (C : ℝ) (u : ℕ → ℂ) (v : ℤ → ℂ)
    (hF : ∀ f ∈ F, f ≠ 0) :
  let S := m.S
  let J := m.H
  let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)).erase 0
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=∑ f∈F,((C/R/C:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0
 Direct.streak a m F (indices (r+1) R) Q u v (coeff R (r+1))
    (fun x => (pad x:ℂ)) (C/R) C = U₀ := by
  intro S J g β K d U k U₀
  have hβ : ∀ n, β n = coeff R n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        funext k
        change (R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,β n (k-((i:ℤ)-j)) = _
        simp only [ih,coeff]
  have hCenter : Direct.streak a m F (indices (r+1) R) Q u v (coeff R (r+1))
      (fun x => (pad x:ℂ)) (C/R) C = U₀ := by
    unfold Direct.streak U₀
    refine sum_congr rfl fun f hf => ?_
    have hfn := hF f hf
    simp only [w7Sum,Direct.stretch_rows hfn,sum_product]
    rw [sum_image (Direct.stretch_inj hfn).injOn]
    change ((C/R/C:ℝ):ℂ)*∑ p∈U,∑ b∈K,_ = _
    apply congrArg (fun z : ℂ => ((C/R/C:ℝ):ℂ)*z)
    refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
    simp only [Direct.stretch_freq]
    simp only [Direct.stretchRow,Direct.pull_apply hfn,H1Head.Pascadi.Additive.squareWeight,
      ← hβ (r+1),pad,g,one_mul]
    apply congrArg (fun z : ℂ => (u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*z)
    refine sum_congr rfl fun c _ => ?_
    have hdet : a*(f*w6IndexFrequency p) = f*a*d p := by change a*(f*d p) = _; ring
    simp only [hdet,k,w7Kloosterman]
    split_ifs with hcop hc
    · rfl
    · letI : NeZero c := ⟨hc⟩
      rw [completeKloosterman_eq]
    · rfl
  exact hCenter

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a S Q J T F r R L P M C u v g β K d U V k U₀
  intro ha hS hF hL hQ hR hC hT hal hd hO hu hv hz
  let m : WattReturn.Marks := ⟨S,J,0,0,0,0⟩
  have hbasic : Direct.Basic m a F M := by
    refine ⟨ha,hS,hF,hd,?_⟩
    intro f hf p hp
    have h' := mem_filter.mp hp
    have he : ((p.1.1,p.1.2),(p.2.1.1,p.2.1.2),1) ∈ U := by
      have hs := (mem_product.mp h'.1).1
      have ht := (mem_product.mp (mem_product.mp h'.1).2).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr ⟨ht,mem_singleton_self _⟩⟩,h'.2⟩
    exact hO f hf (p.1,p.2.1,1) he
  have hCenter := signedCenterIdentity a m F Q r R C u v hF
  change Direct.streak a m F (indices (r+1) R) Q u v (coeff R (r+1))
    (fun x => (pad x:ℂ)) (C/R) C = U₀ at hCenter
  have hRaw := Direct.sweep_bound (r := r) hbasic hL hQ hR hT hal hu hv hz pad_profile hC
  have hSweep := scale_cancel hC hR (r+1) _ _ hRaw
  rw [hCenter] at hSweep
  have hPad (x : ℝ) : pad x = g x := rfl
  have hBefore (f : ℤ) (c : ℕ) : W5.before a f m.S m.H T u v c = V f c := rfl
  simpa only [Direct.sweep,hBefore,hPad,elementary,m] using hSweep
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
