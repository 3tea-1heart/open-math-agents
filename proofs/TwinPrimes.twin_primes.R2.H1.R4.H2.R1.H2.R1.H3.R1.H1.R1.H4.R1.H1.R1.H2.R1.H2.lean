import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

namespace SignedCompletion
/-!
Finite completion with the diagonal and zero mode evaluated.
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
def poly {c : ℕ} [NeZero c] (K : Finset ℤ) (l : ℤ → ℂ) (z : ZMod c) :=
  ∑ k ∈ K, l k*ZMod.stdAddChar ((k:ZMod c)*z)
def Positive (K : Finset ℤ) (l : ℤ → ℂ) :=
  ∀ {c : ℕ} [NeZero c] (z : ZMod c), ((‖poly K l z‖:ℝ):ℂ) = poly K l z
def NoAlias (c : ℕ) (f : ℤ) (K : Finset ℤ) :=
  ∀ k ∈ K.erase 0, 0 < (f*k).natAbs ∧ (f*k).natAbs < c
theorem kernel_poly {c : ℕ} [NeZero c] (K : Finset ℤ) (l : ℤ → ℂ) (f : ℤ) (x : (ZMod c)ˣ) :
    kernel K l f x = poly K l ((f:ZMod c)*x.val) := by
  unfold kernel poly tone
  exact sum_congr rfl fun k _ => by rw [mul_comm (f:ZMod c),mul_assoc]
theorem NoAlias.of_bound {c : ℕ} {K : Finset ℤ} {f : ℤ} (hf : f ≠ 0) (h : ∀ k ∈ K, f.natAbs*k.natAbs < c) :
    NoAlias c f K := by
  intro k hk
  rw [Int.natAbs_mul]
  exact ⟨Nat.mul_pos (Int.natAbs_pos.mpr hf) (Int.natAbs_pos.mpr (mem_erase.mp hk).1),
    h k (mem_erase.mp hk).2⟩
theorem NoAlias.nonzero {c : ℕ} {K : Finset ℤ} {f : ℤ} (h : NoAlias c f K) {k : ℤ} (hk : k ∈ K.erase 0) :
    (f:ZMod c)*k ≠ 0 := by
  rw [← Int.cast_mul,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have h' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h'
  exact (h k hk).2.not_ge (Nat.le_of_dvd (h _ hk).1 h')
theorem NoAlias.total {c : ℕ} [NeZero c] {K : Finset ℤ} {f : ℤ} (h : NoAlias c f K) (hk : 0 ∈ K) (l : ℤ → ℂ) :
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
theorem Positive.mass {c : ℕ} [NeZero c] {K : Finset ℤ} {l : ℤ → ℂ} {f : ℤ} (hp : Positive K l) (h : NoAlias c f K) (hk : 0 ∈ K) :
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
theorem split_bound {a : ℤ} (ha : a ≠ 0) {S : Finset ℕ} (hs : ∀ s ∈ S, 0 < s)
    {K : Finset ℤ} {l : ℤ → ℂ} (hp : Positive K l) (hk : 0 ∈ K)
    {Q : Finset ℕ} {L U : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    {H F : Finset ℤ} (h : ∀ c ∈ Q, ∀ f ∈ F, NoAlias c f K)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ s ∈ S, ∀ i ∈ H, ((i.natAbs*s).divisors.card:ℝ) ≤ D)
    {w : ℕ → ℂ} {v u : ℤ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1)
    (hz : v 0 = 0) (hu : ∀ i ∈ F, ‖u i‖ ≤ 1)
    {g : ℕ → ℂ} (B C : ℝ) (hg : ∀ c ∈ Q, ‖adjust C g c‖ ≤ 1)
    {M : ℕ} (hM : ∀ i ∈ w6OuterSupport a S H F, (a*w6IndexFrequency i).natAbs.divisors.card ≤ M) :
    ‖((B/C:ℝ):ℂ)*whole a S H F K Q w v u l g‖ ≤
      |B/C| *diagPrice S H F Q D l g +
        (zeroPrice S H F L U M B l +
        ‖w7Sum a S H F K Q w (squareWeight v) (fun f k c => u f*l k*g c) B C‖) := by
  have hq (c : ℕ) (hc : c ∈ Q) := hL.trans_le (mem_Icc.mp (hQ hc)).1
  have h₁ := diagonal_bound a hs hp hk hq h hD hd hw hv hz hu g
  have h₂ := norm_w6Poisson_le ha S H F Q hL hQ w (squareWeight v) u (adjust C g) B (l 0) M
    hw (square_norm hv) hu hg hM
  rw [exact_split a S H F hk hq]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    ((norm_add_le _ _).trans (add_le_add h₂ le_rfl)))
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
theorem squares_bound {a : ℤ} (ha : a ≠ 0) {S : Finset ℕ} (hs : ∀ s ∈ S, 0 < s)
    {Q : Finset ℕ} {L U : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U)
    {H T F : Finset ℤ} {R : ℕ} (hR : 0 < R) (hT : ∀ c ∈ Q, Within c R T)
    (n : ℕ) (hf : ∀ f ∈ F, f ≠ 0 ∧ f.natAbs*(n*R) < L)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ s ∈ S, ∀ i ∈ H, ((i.natAbs*s).divisors.card:ℝ) ≤ D)
    {w : ℕ → ℂ} {v : ℤ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) (hv : ∀ i ∈ H, ‖v i‖ ≤ 1)
    (hz : v 0 = 0) {u : ℤ → ℝ} (hu : ∀ i ∈ F, u i ∈ Set.Icc (0:ℝ) 1)
    {g : ℕ → ℝ} (hg : ∀ c ∈ Q, 0 ≤ g c)
    {B C : ℝ} (hb : 0 ≤ B/C) (had : ∀ c ∈ Q, (c:ℝ)/C*g c ∈ Set.Icc (0:ℝ) 1)
    {M : ℕ} (hM : ∀ i ∈ w6OuterSupport a S H F, (a*w6IndexFrequency i).natAbs.divisors.card ≤ M) :
    B/C*(scale R n*squares a S H T F Q w v u g) ≤
      |B/C| *diagPrice S H F Q D (coeff R n) (fun c => (g c:ℂ)) +
        (zeroPrice S H F L U M B (coeff R n) +
        ‖w7Sum a S H F (indices n R) Q w (squareWeight v)
          (fun f k c => (u f:ℂ)*coeff R n k*(g c:ℂ)) B C‖) := by
  have hq (c : ℕ) (hc : c ∈ Q) := hL.trans_le (mem_Icc.mp (hQ hc)).1
  have hi : 0 ∈ indices n R := indices_iff.mpr (by simp)
  have hal (c : ℕ) (hc : c ∈ Q) (f : ℤ) (hf' : f ∈ F) : NoAlias c f (indices n R) :=
    NoAlias.of_bound (hf _ hf').1 fun _ hk => (Nat.mul_le_mul_left _ (indices_iff.mp hk)).trans_lt
      ((hf _ hf').2.trans_le (mem_Icc.mp (hQ hc)).1)
  have ha' : ∀ c ∈ Q, ‖adjust C (fun c => (g c:ℂ)) c‖ ≤ 1 := by
    intro c hc
    rw [adjust,← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
      Complex.norm_of_nonneg (had c hc).1]
    exact (had c hc).2
  have hz' := raw_majorant a S H T F Q w v (fun f hf => (hu _ hf).1) hg hq hR hT n
  have hs' := split_bound ha hs (positive_coeff R n) hi hL hQ hal hD hd hw hv hz
    (u := fun f => (u f:ℂ)) (fun i hi => (Complex.norm_of_nonneg (hu i hi).1).trans_le (hu i hi).2)
    B C ha' hM
  refine (mul_le_mul_of_nonneg_left hz' hb).trans (le_trans ?_ hs')
  rw [← Complex.re_ofReal_mul]
  exact Complex.re_le_norm _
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
def low (C : ℝ) := ⌈C/2⌉₊
def top (C : ℝ) := ⌊4*C⌋₊
def mods (C : ℝ) := Icc (low C) (top C)
def band (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun f => W ≤ (f.natAbs:ℝ)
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
def fullBox (m : WattReturn.Marks) (a : ℤ) (T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (C W : ℝ) :=
  squares a m.S m.H T (band W) (mods C) w v (fun _ => 1) (fun c => pad ((c:ℝ)/C))
end H1Head.Pascadi.W5
end
end
end
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

open H1Head.Pascadi H1Head.Pascadi.W5
open H1Head.Pascadi.Additive (squareWeight)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem wideCenterIdentity (a : ℤ) (m : WattReturn.Marks)
    (F₀ : Finset ℤ) (Q₀ : Finset ℕ) (j R₀ : ℕ) (C₀ : ℝ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
  let S := m.S
  let J := m.H
  let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R₀:ℂ) else 0)
  (fun _ v k=>(R₀:ℂ)⁻¹^2*∑ i∈range R₀,∑ j∈range R₀,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((j+1)*R₀:ℕ):ℤ)) (((j+1)*R₀:ℕ):ℤ)).erase 0
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
   β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0
 w7Sum a m.S m.H F₀ (indices (j+1) R₀) Q₀ w (squareWeight v)
    (fun _ k c => (1:ℂ)*coeff R₀ (j+1) k*(pad ((c:ℝ)/C₀):ℂ)) (C₀/R₀) C₀ = U₀ := by
  intro S J g β K a₀ U k U₀
  have hβ : ∀ i, β i = coeff R₀ i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      funext b
      change (R₀:ℂ)⁻¹^2*∑ i'∈range R₀,∑ j'∈range R₀,β i (b-((i':ℤ)-j')) = _
      simp only [ih,coeff]
  unfold w7Sum U₀
  rw [sum_product]
  apply congrArg (fun z : ℂ => ((C₀/R₀/C₀:ℝ):ℂ)*z)
  refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
  simp only [H1Head.Pascadi.Additive.squareWeight,← hβ (j+1),pad,g,one_mul]
  apply congrArg (fun z : ℂ => (w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*z)
  refine sum_congr rfl fun s _ => ?_
  have hdet : w6IndexFrequency p = a₀ p := by
    change p.2.1.1*p.1.1-p.2.1.2*p.1.2 = a₀ p
    rfl
  simp only [hdet,k,w7Kloosterman]
  split_ifs with hcop hc
  · rfl
  · letI : NeZero s := ⟨hc⟩
    rw [completeKloosterman_eq]
  · rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem estimate :
  ∀ (a:ℤ)(S:Finset ℕ)(J T F₀:Finset ℤ)(l m R₀ j M:ℕ)(C₀:ℝ)(w:ℕ→ℂ)(v:ℤ→ℂ),
 let Q₀:=Icc l m
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R₀:ℂ) else 0)
  (fun _ v k=>(R₀:ℂ)⁻¹^2*∑ i∈range R₀,∑ j∈range R₀,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((j+1)*R₀:ℕ):ℤ)) (((j+1)*R₀:ℕ):ℤ)).erase 0
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
   β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0
 let V(c:ℕ)(f:ℤ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ t∈T,if IsUnit (t:ZMod c)∧IsUnit (f:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (w s)*(v i)*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((t:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 
 0<C₀→0<l→0<R₀→a≠0→(∀ s∈S,0<s)→
 (∀ c∈Q₀,∀ t∈T,8*π*R₀*|(t:ℝ)|≤c)→(∀ f∈F₀,f≠0∧f.natAbs*((j+1)*R₀)<l)→
 (∀ s∈S,∀ i∈J,((i.natAbs*s).divisors.card:ℝ)≤M)→
 (∀ s∈S,‖w s‖≤1)→(∀ i∈J,‖v i‖≤1)→v 0=0→
 (∀ p∈U,(a*a₀ p).natAbs.divisors.card≤M)→
 (∑ f∈F₀,∑ c∈Q₀,g ((c:ℝ)/C₀)*V c f) ≤
   (4:ℝ)^(j+1)*((C₀/R₀)*((S.card:ℝ)*J.card*M*F₀.card*Q₀.card+
     (S.card:ℝ)^2*J.card^2*F₀.card*((m:ℝ)/l*M))+‖U₀‖) := by
  intro a S J T F l m R j M C w v Q g β K a₀ U k U₀ V hC hl hR ha hs hT hF hD hw hv hz hM
  let p : WattReturn.Marks := ⟨S,J,0,0,0,0⟩
  have hg (c : ℕ) (_ : c ∈ Q) : 0 ≤ pad ((c:ℝ)/C) := pad_profile.2.2.1 _
  have hpad (c : ℕ) (hc : c ∈ Q) : (c:ℝ)/C*pad ((c:ℝ)/C) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by positivity) (hg c hc),pad_profile.2.2.2 _⟩
  have h₁ := squares_bound ha hs hl (show Q ⊆ Icc l m from Subset.rfl) hR hT
    (j+1) hF (Nat.cast_nonneg M) hD hw hv hz (u := fun _ => 1)
    (fun _ _ => (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
    (g := fun c => pad ((c:ℝ)/C)) hg (B := C/R) (C := C)
    (by positivity) hpad (fun y hy => hM y hy)
  have h₂ := central_bound (S := S) (H := J) (F := F) (Q := Q)
    (L := l) (U := m) (M := M) (B := C/R) (by positivity) hC hg hpad
    (l := coeff R (j+1)) (coeff_bound R hR j 0)
  have he := wideCenterIdentity a p F Q j R C w v
  change w7Sum a S J F (indices (j+1) R) Q w (squareWeight v)
      (fun _ k c => (1:ℂ)*coeff R (j+1) k*(pad ((c:ℝ)/C):ℂ)) (C/R) C = U₀ at he
  simp only [Complex.ofReal_one] at h₁
  rw [he,← add_assoc] at h₁
  have hV (c : ℕ) (f : ℤ) : V c f = raw a f S J T w v c := rfl
  have hSquares : (∑ f∈F,∑ c∈Q,g ((c:ℝ)/C)*V c f) =
      squares a S J T F Q w v (fun _=>1) (fun c=>pad ((c:ℝ)/C)) := by
    rw [sum_comm]
    unfold squares
    refine sum_congr rfl fun c _ => ?_
    simp only [one_mul,mul_sum,pad,g,hV]
  rw [hSquares]
  have pay := scale_cancel hC hR (j+1) _ _ (h₁.trans (add_le_add h₂ le_rfl))
  simpa only [elementary] using pay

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
end SignedCompletion

namespace SignedDivisor
/-!
Eventual divisor uniformity for a fixed polynomial range.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.WattSeedInput.Iteration
namespace H1Spectrum
end H1Spectrum
/- H1ADivisorEnvelope -/
section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)
theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)
end H1Head
end
/- H1LevelScales -/
section
noncomputable section
open H1.ShortC2 H1Spectrum Finset
namespace H1Head.Pascadi.W5.AllBands
open Real H1Head.Pascadi.WattSeedInput.Iteration
def liftScale (x : ℝ) (n : ℕ) := x^(2/(n:ℝ))
theorem lift_epsilon {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x^12)^(1/(6*(n:ℝ))) = liftScale x n := by
  rw [← Real.rpow_natCast_mul hx.le]
  unfold liftScale
  congr 1
  push_cast
  ring
open Filter Real H1Head.Pascadi.WattSeedInput.Iteration
def liftEnvelope (x : ℝ) (n : ℕ) : ℝ := liftScale x n ^ 2
end H1Head.Pascadi.W5.AllBands
end
end
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

open H1Head.Pascadi.W5.AllBands
private theorem shortPeriodEventually {n : ℕ} (hn : 0 < n) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 512 ≤ x ∧ A ≤ liftEnvelope x n ∧
      ∀ m : ℕ, (m:ℝ) ≤ x^12 → (m.divisors.card:ℝ) ≤ liftEnvelope x n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let η : ℝ := 1/(6*(n:ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hd⟩ := H1Head.divisorCard_powerEnvelope η hη
  have hU : Tendsto (fun x : ℝ => liftScale x n) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (512:ℝ),hU.eventually_ge_atTop 1,
    hU.eventually_ge_atTop A,hU.eventually_ge_atTop C] with x hx hu ha hc
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 512).trans_le hx
  have hux : liftScale x n ≤ liftEnvelope x n := le_self_pow₀ hu (by decide)
  refine ⟨hx,ha.trans hux,?_⟩
  intro m hm
  refine (hd m).trans ?_
  rw [liftEnvelope,sq]
  have he : (x^12)^η = liftScale x n := lift_epsilon hx₀ n
  exact mul_le_mul hc ((Real.rpow_le_rpow (Nat.cast_nonneg _) hm hη.le).trans_eq he)
    (by positivity) (zero_le_one.trans hu)

private theorem estimate :
  ∀ n:ℕ,0<n→∀ A:ℝ,∀ᶠ x:ℝ in atTop,
 let E:=(x^(2/(n:ℝ)))^2
 512≤x∧A≤E∧∀ m:ℕ,(m:ℝ)≤x^12→(m.divisors.card:ℝ)≤E := by
  intro n hn A
  exact shortPeriodEventually hn A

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
end SignedDivisor

/-!
The long-period and zero-mode estimates leave only signed nonzero sums.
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
namespace H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.WattSeedInput.Iteration
namespace H1Spectrum
end H1Spectrum
namespace H1Tail
end H1Tail
namespace H1Tail.Flow.PrimeBox.Two.Double
end H1Tail.Flow.PrimeBox.Two.Double
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
private abbrev W6Index := (ℕ × ℕ) × (ℤ × ℤ) × ℤ
private def w6IndexFrequency (i : W6Index) : ℤ :=
  i.2.1.1 * (i.1.1 : ℤ) - i.2.1.2 * (i.1.2 : ℤ)
private def w6OuterSupport (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) : Finset W6Index :=
  ((S ×ˢ S) ×ˢ ((H ×ˢ H) ×ˢ F)).filter fun i =>
    (i.1.1*i.1.2).Coprime a.natAbs ∧ w6IndexFrequency i ≠ 0
end
end H1Head.Pascadi
end
/- H1ADivisorEnvelope -/
section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)
private theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)
end H1Head
end
/- H1AddThinWattReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
private structure Marks where
  S : Finset ℕ
  H : Finset ℤ
  L : ℕ
  U : ℕ
  lower : ℤ
  width : ℕ
end H1Head.Pascadi.WattReturn
end
end
end
/- H1AddThinReferenceReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
variable {r : ℕ} [NeZero r] {s : ℕ} {A B : ℤ} {I J : ℕ}
  {H : Finset ℤ} {w : ℤ × ℤ → ℂ} {F : ℤ → ℤ → ℂ}
private def axis (A : ℤ) (I : ℕ) := Ico A (A+I)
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
private def wave (x : ℝ) : ℂ := fourierChar x
private def linear (t : ℝ) (n : ℤ) := wave (t*n)
private theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Circle.norm_coe _
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
private def squareWeight (f : ℤ → ℂ) (i j : ℤ) := f i*conj (f j)
private def heightSample (ψ : ℝ → ℂ) (H : ℝ) (i : ℤ) := ψ ((i:ℝ)/H)
private def heightTwist (ψ : ℝ → ℂ) (H θ : ℝ) (i : ℤ) := heightSample ψ H i*linear θ i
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
private def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
private def coeff (R : ℕ) : ℕ → ℤ → ℂ
  | 0 => fun k => if k = 0 then R else 0
  | n+1 => fun k => (R:ℂ)⁻¹^2 * ∑ i ∈ range R, ∑ j ∈ range R,
      coeff R n (k-((i:ℤ)-j))
private theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
private theorem first_coeff (R : ℕ) (hR : 0 < R) (k : ℤ) : ‖coeff R 1 k‖ ≤ 1 := by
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
private theorem coeff_bound (R : ℕ) (hR : 0 < R) (n : ℕ) (k : ℤ) :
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
variable {c : ℕ} [NeZero c] {T : Finset ℤ} {R : ℕ}
private def Within (c R : ℕ) (T : Finset ℤ) := ∀ b ∈ T, 8*π*R*|(b:ℝ)| ≤ c
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
private def reciprocal (a f b : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) [NeZero c] :=
  ∑ s ∈ S, ∑ i ∈ H, if s.Coprime a.natAbs ∧ c.Coprime s then
    conj (w s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) else 0
private def raw (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) ∧ IsUnit (f:ZMod c) then
      ‖reciprocal a f b S H w v c‖^2 else 0
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private def squares (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (u : ℤ → ℝ) (g : ℕ → ℝ) :=
  ∑ c ∈ Q, g c*∑ f ∈ F, u f*raw a f S H T w v c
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
open WattReturn WattSeedInput.Iteration
private theorem height_unit {H θ : ℝ} {Ψ : ℝ → ℂ} {i : ℤ} (hi : ‖heightSample Ψ H i‖ ≤ 1) :
    ‖heightTwist Ψ H θ i‖ ≤ 1 := by
  rw [heightTwist,linear,norm_mul,wave_norm,mul_one]
  exact hi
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
private def elementary (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) (L U M : ℕ) (B : ℝ) :=
  B*((S.card:ℝ)*H.card*M*F.card*Q.card + (S.card:ℝ)^2*H.card^2*F.card*((U:ℝ)/L*M))
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn
private def ModulusProfile (g : ℝ → ℝ) : Prop :=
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
private def mask (d : ℕ) (w : ℕ → ℂ) (s : ℕ) := if d.Coprime s then w s else 0
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private theorem mask_unit {S : Finset ℕ} {w : ℕ → ℂ} (h : ∀ s ∈ S, ‖w s‖ ≤ 1) (d : ℕ) :
    ∀ s ∈ S, ‖mask d w s‖ ≤ 1 := by
  intro s hs
  rw [mask]
  split
  · exact h s hs
  · simp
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
private def pad (x : ℝ) := Real.smoothTransition (2*x-1)*Real.smoothTransition ((4-x)/2)/4
private theorem pad_profile : ModulusProfile pad := by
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
private def low (C : ℝ) := ⌈C/2⌉₊
private def top (C : ℝ) := ⌊4*C⌋₊
private def mods (C : ℝ) := Icc (low C) (top C)
private def band (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun f => W ≤ (f.natAbs:ℝ)
private theorem low_pos {C : ℝ} (hc : 0 < C) : 0 < low C := Nat.ceil_pos.mpr (by positivity)
private theorem mem_mods {C : ℝ} (hc : 0 < C) (c : ℕ) :
    c ∈ mods C ↔ (c:ℝ)/C ∈ Set.Icc (1/2:ℝ) 4 := by
  rw [mods,mem_Icc,low,top,Nat.ceil_le,Nat.le_floor_iff (by positivity),Set.mem_Icc,
    le_div_iff₀ hc,div_le_iff₀ hc,one_div,inv_mul_eq_div]
private theorem mem_band {W : ℝ} (hw : 0 < W) (f : ℤ) :
    f ∈ band W ↔ (f.natAbs:ℝ) ∈ Set.Icc W (5/4*W) := by
  rw [band,mem_filter,indices_iff,one_mul,Nat.le_floor_iff (by positivity),Set.mem_Icc,and_comm]
private theorem band_ne {W : ℝ} (hw : 0 < W) {f : ℤ} (hf : f ∈ band W) : f ≠ 0 := by
  have he := hw.trans_le ((mem_band hw f).mp hf).1
  rintro rfl
  norm_num at he
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private def period (r : ℕ) (B : ℝ) := 64*((r:ℝ)+1)*B
private def depth (r : ℕ) (B C : ℝ) := ⌊C/period r B⌋₊
private theorem period_pos (r : ℕ) {B : ℝ} (hb : 0 < B) : 0 < period r B := by
  unfold period
  positivity
private theorem depth_pair (r : ℕ) {B C : ℝ} (hb : 0 < B) (hc : period r B ≤ C) :
    0 < depth r B C ∧ (depth r B C:ℝ)*period r B ≤ C ∧ C/(depth r B C) ≤ 2*period r B := by
  have hp := period_pos r hb
  have h₁ : 1 ≤ C/period r B := (one_le_div hp).mpr hc
  have h₂ : 1 ≤ depth r B C := Nat.le_floor (by simpa using h₁)
  have h₃ : (1:ℝ) ≤ depth r B C := by exact_mod_cast h₂
  have h₄ : C/period r B < (depth r B C:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨h₂,(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),?_⟩
  rw [div_le_iff₀ (zero_lt_one.trans_le h₃),mul_right_comm]
  exact (div_le_iff₀ hp).mp (by linarith only [h₄,h₃])
private theorem short_within {r : ℕ} {B C : ℝ} (hb : 0 < B) (hc : period r B ≤ C)
    {T : Finset ℤ} (ht : ∀ b ∈ T, |(b:ℝ)| ≤ B) (c : ℕ) (h : c ∈ mods C) :
    Within c (depth r B C) T := by
  have hc' := (period_pos r hb).trans_le hc
  have hh := ((mem_mods hc' c).mp h).1
  have h₀ := (depth_pair r hb hc).2.1
  have h₁ : 8*π*B ≤ period r B/2 := by
    unfold period
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hb.le]
  intro b h
  calc
    _ ≤ 8*π*depth r B C*B := mul_le_mul_of_nonneg_left (ht _ h) (by positivity)
    _ = (depth r B C:ℝ)*(8*π*B) := by ring
    _ ≤ (depth r B C:ℝ)*(period r B/2) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ c := by linarith only [h₀,(le_div_iff₀ hc').mp hh]
private theorem short_clear {r : ℕ} {B C W : ℝ} (hb : 0 < B) (hc : period r B ≤ C)
    (hw : 0 < W) (hwb : W ≤ B) (f : ℤ) (hf : f ∈ band W) :
    f.natAbs*((r+1)*depth r B C) < low C := by
  have h₁ := (mem_band hw _).mp hf
  have hc' := (period_pos r hb).trans_le hc
  have h₀ := (depth_pair r hb hc).2.1
  have hl : C/2 ≤ (low C:ℝ) := Nat.le_ceil _
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ 5/4*B*(((r:ℝ)+1)*depth r B C) :=
      mul_le_mul_of_nonneg_right (by linarith only [h₁.2,hwb]) (by positivity)
    _ < C/2 := by unfold period at h₀; linarith only [h₀,hc']
    _ ≤ _ := hl
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private theorem band_card {W : ℝ} (hw : 0 < W) : ((band W).card:ℝ) ≤ 4*W := by
  have hh : (band W).card ≤ ((Icc 1 ⌊5/4*W⌋₊) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun f : ℤ => (f.natAbs,decide (0 < f)))
    · intro f h
      have hf := (mem_band hw f).mp h
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr (band_ne hw h),
        Nat.le_floor hf.2⟩,mem_univ _⟩
    · intro i _ j _ he
      have h₁ : i.natAbs = j.natAbs := congrArg Prod.fst he
      have h₂ : decide (0 < i) = decide (0 < j) := congrArg Prod.snd he
      simp only [decide_eq_decide] at h₂
      omega
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_bool] at hh
  have hu : ((band W).card:ℝ) ≤ (⌊5/4*W⌋₊:ℝ)*2 := by exact_mod_cast hh
  linarith only [hu,Nat.floor_le (show 0 ≤ 5/4*W by positivity),hw]
private theorem mods_card {C : ℝ} (hc : 0 < C) : ((mods C).card:ℝ) ≤ 4*C := by
  have hl := low_pos hc
  have h : (mods C).card ≤ top C := by
    rw [mods,Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
private theorem ratio_bound {C : ℝ} (hc : 0 < C) : (top C:ℝ)/low C ≤ 8 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (low_pos hc))]
  have hu : (top C:ℝ) ≤ 4*C := Nat.floor_le (by positivity)
  have hl : C/2 ≤ (low C:ℝ) := Nat.le_ceil _
  linarith only [hu,hl]
private def mainFee (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) (C W : ℝ) :=
  32*W*((S.card:ℝ)*H.card*M*C + (S.card:ℝ)^2*H.card^2*M)
private theorem mainFee_pos (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {C W : ℝ}
    (hc : 0 < C) (hw : 0 < W) : 0 ≤ mainFee S H M C W := by
  unfold mainFee
  positivity
private theorem elementary_le (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {B C W : ℝ}
    (hb : 0 ≤ B) (hc : 0 < C) (hw : 0 < W) :
    elementary S H (band W) (mods C) (low C) (top C) M B ≤ B*mainFee S H M C W := by
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mainFee,mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (S.card:ℝ)*H.card*M*(4*W)*(4*C) := by gcongr <;> first | exact band_card hw | exact mods_card hc
      _ ≤ _ := by
        ring_nf
        gcongr
        norm_num
  · calc
      _ ≤ (S.card:ℝ)^2*H.card^2*(4*W)*(8*M) := by gcongr <;> first | exact band_card hw | exact ratio_bound hc
      _ = _ := by ring
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private theorem mainFee_div (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {C W : ℝ}
    (hc : 0 < C) (hw : 0 < W) {d : ℕ} (hd : 0 < d) :
    mainFee S H M (C/d) (W/d) ≤ mainFee S H M C W/d := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hu : C/d ≤ C := div_le_self hc.le hd'
  unfold mainFee
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  gcongr
private theorem short_fee (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {B C W : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hw : 0 < W) {r : ℕ} (hl : period r B ≤ C) :
    elementary S H (band W) (mods C) (low C) (top C) M (C/depth r B C) ≤
      2*period r B * mainFee S H M C W :=
  (elementary_le S H M (by positivity) hc hw).trans (mul_le_mul_of_nonneg_right
    (depth_pair r hb hl).2.2 (mainFee_pos S H M hc hw))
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
private structure Physical (Ψ : ℝ → ℂ) (m : WattReturn.Marks) (a : ℤ)
    (H : ℝ) (M : ℕ) : Prop where
  shift : a ≠ 0
  marks : ∀ s ∈ m.S, 0 < s
  scale : 0 < H
  unit : ∀ i ∈ m.H, ‖heightSample Ψ H i‖ ≤ 1
  outside : ∀ i ∉ m.H, heightSample Ψ H i = 0
  diagonal : ∀ s ∈ m.S, ∀ i ∈ m.H, (i.natAbs*s).divisors.card ≤ M
  det : ∀ y ∈ w6OuterSupport a m.S m.H {0}, (a*w6IndexFrequency y).natAbs.divisors.card ≤ M
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
private def fullBox (m : WattReturn.Marks) (a : ℤ) (T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (C W : ℝ) :=
  squares a m.S m.H T (band W) (mods C) w v (fun _ => 1) (fun c => pad ((c:ℝ)/C))
end H1Head.Pascadi.W5
end
end
end
/- H1AddThirdReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
private structure Dyad (J : Finset ℕ) (X : ℝ) : Prop where
  size : 1 ≤ X
  lower : ∀ n ∈ J, X ≤ n
  upper : ∀ n ∈ J, (n:ℝ) ≤ 2*X
  count : (J.card:ℝ) ≤ X
namespace Dyad
variable {J : Finset ℕ} {X : ℝ} {n : ℕ}
private theorem pos (h : Dyad J X) : 0 < X := zero_lt_one.trans_le h.size
private theorem active (h : Dyad J X) (hn : n ∈ J) : 0 < n :=
  Nat.cast_pos.mp (h.pos.trans_le (h.lower n hn))
end Dyad
end H1Head.Pascadi.W5.Third
end
end
/- H1AddScalePriceReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
private structure Shape where
  S : Finset ℕ
  L : ℕ
  A : ℤ
  I : ℕ
  large : 8 ≤ L
  dyad : Dyad S L
  height : 1 ≤ I
  origin : -(I:ℤ) ≤ A
  start : A ≤ 0
namespace Shape
variable (s : Shape)
private def marks : WattReturn.Marks :=
  ⟨s.S,Additive.axis s.A s.I,s.L,2*s.L,s.A,s.I⟩
private theorem lpos : (0:ℝ) < s.L := s.dyad.pos
private theorem ipos : (0:ℝ) < s.I := by exact_mod_cast s.height
private theorem ione : (1:ℝ) ≤ s.I := by exact_mod_cast s.height
private theorem llarge : (8:ℝ) ≤ s.L := by exact_mod_cast s.large
private theorem axis_count : s.marks.H.card = s.I := by
  simp [marks,Additive.axis,Int.card_Ico]
private theorem interval {i : ℤ} (hi : i ∈ s.marks.H) :
    s.A ≤ i ∧ i < s.A+s.I := mem_Ico.mp hi
private theorem magnitude {i : ℤ} (hi : i ∈ s.marks.H) : i.natAbs ≤ s.I := by
  have ha := s.origin
  have hb := s.start
  obtain ⟨hu,hv⟩ := s.interval hi
  omega
private def length := 8*(s.L:ℝ)*s.I
private theorem product_bound {i : ℤ} {t : ℕ} (hi : i ∈ s.marks.H) (ht : t ∈ s.S) :
    (i.natAbs:ℝ)*t ≤ 2*s.L*s.I :=
  (mul_le_mul (Nat.cast_le.mpr (s.magnitude hi)) (s.dyad.upper _ ht)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
private theorem freq_bound {a : ℤ} (ha : a.natAbs = 2) (y : W6Index)
    (hy : y ∈ w6OuterSupport a s.S s.marks.H {0}) :
    ((a*w6IndexFrequency y).natAbs:ℝ) ≤ s.length := by
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  simp only [mem_product] at hy
  rw [Int.natAbs_mul,Nat.cast_mul,ha,Nat.cast_ofNat,w6IndexFrequency]
  have hu := Nat.cast_le (α := ℝ) |>.mpr
    (Int.natAbs_sub_le (y.2.1.1*(y.1.1:ℤ)) (y.2.1.2*(y.1.2:ℤ)))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_add,Nat.cast_mul] at hu
  unfold length
  linarith only [hu,s.product_bound hy.2.1.1 hy.1.1,s.product_bound hy.2.1.2 hy.1.2]
end Shape
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
namespace Shape
variable (s : Shape)
private theorem physical {Ψ : ℝ → ℂ} {H X E : ℝ} {a : ℤ}
    (ha : a.natAbs = 2) (hh : 0 < H)
    (hu : ∀ i ∈ s.marks.H, ‖heightSample Ψ H i‖ ≤ 1)
    (ho : ∀ i ∉ s.marks.H, heightSample Ψ H i = 0)
    (hx : s.length ≤ X) (hdv : ∀ n : ℕ, (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ E) :
    Physical Ψ s.marks a H ⌊E⌋₊ := by
  refine ⟨fun h => by simp [h] at ha,fun _ ht => s.dyad.active ht,hh,hu,ho,?_,?_⟩
  · intro t ht i hi
    apply Nat.le_floor
    apply hdv
    rw [Nat.cast_mul]
    exact ((s.product_bound hi ht).trans (by
      unfold length
      gcongr
      norm_num)).trans hx
  · intro y hy
    exact Nat.le_floor (hdv _ ((s.freq_bound ha y hy).trans hx))
end Shape
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
private structure Window (L I B C W : ℝ) : Prop where
  mark : 8 ≤ L
  height : 1 ≤ I
  base : 16 ≤ B
  low : B*L ≤ 4*C
  high : C ≤ 2*B*L
  start : 1 ≤ W
  span : I*W ≤ L
namespace Window
private theorem lpos {L I B C W : ℝ} (h : Window L I B C W) : 0 < L := by linarith only [h.mark]
private theorem ipos {L I B C W : ℝ} (h : Window L I B C W) : 0 < I := zero_lt_one.trans_le h.height
private theorem bpos {L I B C W : ℝ} (h : Window L I B C W) : 0 < B := by linarith only [h.base]
private theorem wpos {L I B C W : ℝ} (h : Window L I B C W) : 0 < W := zero_lt_one.trans_le h.start
private theorem cpos {L I B C W : ℝ} (h : Window L I B C W) : 0 < C := by linarith only [mul_pos h.bpos h.lpos,h.low]
end Window
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
private structure Balance (L I B W g V : ℝ) : Prop where
  extra : 1 ≤ g
  pos : 0 < V
  saving : V ≤ 1
  diagonal : I*W ≤ V*L
  spectral : I^2*(L*W)*g ≤ (B*V)^2
namespace Balance
private theorem basic {L I B C W g V : ℝ} (a : Balance L I B W g V) (w : Window L I B C W) : I^2*(L*W) ≤ (B*V)^2 :=
  (le_mul_of_one_le_right (mul_nonneg (sq_nonneg I) (mul_pos w.lpos w.wpos).le) a.extra).trans
    a.spectral
private theorem smaller {L I B C W g V : ℝ} (a : Balance L I B W g V) (w : Window L I B C W) : I^2*W ≤ B^2 := by
  have hl : 1 ≤ L := by linarith only [w.mark]
  have hw := w.wpos
  have hb := w.bpos
  calc
    _ ≤ I^2*(L*W) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hl) (sq_nonneg _)
    _ ≤ (B*V)^2 := a.basic w
    _ ≤ _ := pow_le_pow_left₀ (mul_pos hb a.pos).le (mul_le_of_le_one_right hb.le a.saving) 2
end Balance
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
variable {L I B C W g V E : ℝ}
private theorem Balance.height_base (a : Balance L I B W g V) (w : Window L I B C W) : I ≤ B := by
  have hh := (le_mul_of_one_le_right (sq_nonneg I) w.start).trans (a.smaller w)
  nlinarith only [hh,w.ipos,w.bpos]
end H1Head.Pascadi.W5.Third.Scale
end
end
/- H1LevelScales -/
section
noncomputable section
open H1.ShortC2 H1Spectrum Finset
namespace H1Head.Pascadi.W5.AllBands
open Real H1Head.Pascadi.WattSeedInput.Iteration
private def liftScale (x : ℝ) (n : ℕ) := x^(2/(n:ℝ))
private theorem lift_epsilon {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x^12)^(1/(6*(n:ℝ))) = liftScale x n := by
  rw [← Real.rpow_natCast_mul hx.le]
  unfold liftScale
  congr 1
  push_cast
  ring
open Filter Real H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.W5.AllBands
end
end
/- H1AddScaleSavingReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open AllBands
private def saving (E : ℝ) := (E^48)⁻¹
private theorem saving_pos {E : ℝ} (he : 0 < E) : 0 < saving E := by
  unfold saving
  positivity
private theorem saving_le {E : ℝ} (he : 1 ≤ E) : saving E ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ he)
end H1Head.Pascadi.W5.Third.Scale
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff

open H1Head.Pascadi
open H1Head.Pascadi.W5
open H1Head.Pascadi.W5.AllBands
open H1Head.Pascadi.W5.Third
open H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.W5.AllBands
open H1Head.Pascadi.Additive (squareWeight heightSample heightTwist)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

private theorem dyadicShape (L I : ℕ) (A : ℤ) (S : Finset ℕ)
    (hL : 8 ≤ L) (hI : 1 ≤ I) (hA : -(I:ℤ) ≤ A) (hA' : A ≤ 0)
    (hS : S.card ≤ L) (hS' : ∀ s ∈ S, L ≤ s ∧ s ≤ 2*L) :
    ∃ sh : Shape, sh.L = L ∧ sh.I = I ∧ sh.A = A ∧ sh.S = S := by
  have hdy : Dyad S L := ⟨by exact_mod_cast (show 1 ≤ L by omega),
    fun s hs => by exact_mod_cast (hS' s hs).1,
    fun s hs => by exact_mod_cast (hS' s hs).2,
    by exact_mod_cast hS⟩
  exact ⟨⟨S,L,A,I,hL,hdy,hI,hA,hA'⟩,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 5000 in
private theorem shortPeriodWindow {E L Z W B r : ℝ}
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) (hW : W ≤ r)
    (hBound : E^196*Z^2*L*r^2 ≤ B^2) :
    Z^2*(L*W)*1 ≤ (B*(E^48)⁻¹)^2 := by
  have he : 0 < E := zero_lt_one.trans_le hE
  have hw : W ≤ r^2 := hW.trans (le_self_pow₀ hr (by decide))
  have hp : E^96 ≤ E^196 := pow_le_pow_right₀ hE (by decide)
  have hs : 0 < (E^48)^2 := pow_pos (pow_pos he 48) 2
  have hprod : 0 ≤ E^96*Z^2*L := mul_nonneg (mul_nonneg (pow_nonneg he.le 96) (sq_nonneg Z)) hL
  rw [← div_eq_mul_inv, div_pow, le_div_iff₀ hs]
  calc
    _ = E^96*Z^2*L*W := by
      rw [mul_one, ← pow_mul]
      ac_rfl
    _ ≤ E^96*Z^2*L*r^2 := mul_le_mul_of_nonneg_left hw hprod
    _ ≤ E^196*Z^2*L*r^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (sq_nonneg Z)) hL) (sq_nonneg r)
    _ ≤ _ := hBound

private theorem shortPeriodFee (E B L d : ℝ) :
    (E*B)*(E^2*B*L^3*(E^48)⁻¹/d) = E^3*(E^48)⁻¹*B^2*L^3/d := by
  ring

private theorem shortPeriodCost {E B L d j : ℝ} (hE : 2 ≤ E)
    (hL : 0 ≤ L) (hd : 0 < d) (hj : j ≤ E) :
    j*(E^3*(E^48)⁻¹*B^2*L^3/d+E^25*(E^48)⁻¹*B^2*L^3/d) ≤
      E^28*(E^48)⁻¹*B^2*L^3/d := by
  have hE₁ : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 2).trans hE
  have he : 0 < E := zero_lt_one.trans_le hE₁
  let M := (E^48)⁻¹*B^2*L^3/d
  have hM : 0 ≤ M := by unfold M; positivity
  have hp : E^3 ≤ E^25 := pow_le_pow_right₀ hE₁ (by decide)
  have hu : 2*E^26 ≤ E^28 := by
    calc
      _ ≤ E*E^26 := mul_le_mul_of_nonneg_right hE (by positivity)
      _ = E^27 := by ring
      _ ≤ _ := pow_le_pow_right₀ hE₁ (by decide)
  calc
    _ = j*(E^3+E^25)*M := by unfold M; ring
    _ ≤ E*(E^25+E^25)*M := mul_le_mul_of_nonneg_right
      (mul_le_mul hj (add_le_add hp le_rfl) (by positivity) he.le) hM
    _ = (2*E^26)*M := by ring
    _ ≤ E^28*M := mul_le_mul_of_nonneg_right hu hM
    _ = _ := by unfold M; ring

private theorem shortBalanceMain {L I₀ B W C g V E : ℝ}
    (a : Balance L I₀ B W g V) (w : Window L I₀ B C W) (hE : 96 ≤ E) :
    32*W*(L*I₀*E*C+L^2*I₀^2*E) ≤ E^2*B*L^3*V := by
  have he : 0 < E := (by norm_num : (0:ℝ) < 96).trans_le hE
  have hl := w.lpos
  have hi := w.ipos
  have hw := w.wpos
  have hb := w.bpos
  have hv := a.pos
  have h₁ := a.height_base w
  calc
    _ ≤ 32*W*(L*I₀*E*(2*B*L)+L^2*(I₀*B)*E) := by
      rw [sq I₀]
      have := w.high
      gcongr
    _ = 96*E*B*L^2*(I₀*W) := by ring
    _ ≤ 96*E*B*L^2*(V*L) := mul_le_mul_of_nonneg_left a.diagonal (by positivity)
    _ = 96*E*B*L^3*V := by ring
    _ ≤ _ := by
      have hh : 96*E ≤ E^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hE he.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hb.le) (by positivity)) hv.le

private theorem shortWindowLength (sh : Shape) {x : ℝ} (hx : 512 ≤ x)
    (hL : (sh.L:ℝ) ≤ x) (hI : (sh.I:ℝ) ≤ sh.L) : sh.length ≤ x^12 := by
  have hx₁ : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 512).trans hx
  have hx₈ : 8 ≤ x := (by norm_num : (8:ℝ) ≤ 512).trans hx
  unfold Shape.length
  calc
    _ ≤ 8*x*x := mul_le_mul
      (mul_le_mul_of_nonneg_left hL (by norm_num)) (hI.trans hL) sh.ipos.le (by positivity)
    _ = 8*x^2 := by ring
    _ ≤ x*x^2 := mul_le_mul_of_nonneg_right hx₈ (sq_nonneg _)
    _ = x^3 := by ring
    _ ≤ x^12 := pow_le_pow_right₀ hx₁ (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  have hSquare := SignedCompletion.estimate
  have hDivisors := SignedDivisor.estimate
  intro n hn ψ _ hzero hnorm _ j
  let c : ℝ := max (max (128*((j:ℝ)+1)) ((4:ℝ)^(j+1))) 96
  filter_upwards [hDivisors n hn c] with x hx
  intro D E L Z A a S T N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hN hR hq hqN hB hNX hRX hE hLX h₁ h₂
  intro hC hW hT u hu d hd C₀ W₀ R₀ k₀ F₀ Q₀ v w g β K a₀ U k U₀ hShort V hPeriod
  obtain ⟨sh,rfl,rfl,rfl,rfl⟩ := dyadicShape L Z A S hL hZ hA hA' hS hS'
  obtain ⟨hx,hFixed,hDiv⟩ := hx
  have hOverhead : (96:ℝ) ≤ E := (le_max_right _ _).trans hFixed
  have hsize : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 96).trans hOverhead
  have he := zero_lt_one.trans_le hsize
  have hr : 0 < R := by linarith only [hR]
  have hfreq : 1 ≤ r := (one_le_div (zero_lt_one.trans_le hq)).mpr hqN
  have hspan₀ : (sh.I:ℝ)*r ≤ saving E*sh.L := by
    unfold saving
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (show (sh.I:ℝ)*r*E^48=E^48*sh.I*r by ring).le.trans h₁
  have hheight : (sh.I:ℝ) ≤ sh.L := (le_mul_of_one_le_right sh.ipos.le hfreq).trans
    (hspan₀.trans (mul_le_of_le_one_left sh.lpos.le (saving_le hsize)))
  have hW₀ := zero_lt_one.trans_le hW.1
  have hb : 0 < B := (by norm_num : (0:ℝ)<16).trans_le hB
  have hv₀ := saving_pos he
  have hd₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have hspan : (sh.I:ℝ)*W ≤ saving E*sh.L := (mul_le_mul_of_nonneg_left hW.2 sh.ipos.le).trans hspan₀
  have hvs : saving E ≤ 1 := saving_le hsize
  have hsmall : (sh.I:ℝ)^2*((sh.L:ℝ)*W)*1 ≤ (B*saving E)^2 := by
    exact shortPeriodWindow hsize sh.lpos.le hfreq hW.2 h₂
  have bal : Balance sh.L sh.I B W 1 (saving E) := ⟨le_rfl,hv₀,hvs,hspan,hsmall⟩
  have win : Window sh.L sh.I B C W := ⟨sh.llarge,sh.ione,hB,(by dsimp only [B];linarith only [hC.1]),
    (by dsimp only [B];linarith only [hC.2]),hW.1,hspan.trans (mul_le_of_le_one_left sh.lpos.le hvs)⟩
  have hc := win.cpos
  have hCD : 0 < C₀ := div_pos hc hd₀
  have hWD : 0 < W₀ := div_pos hW₀ hd₀
  have hWB : W₀ ≤ B := (div_le_self hW₀.le hd₁).trans (hW.2.trans ((div_le_self hN.le hq).trans
    (by dsimp only [B];nlinarith only [mul_le_mul_of_nonneg_left hR hN.le,hN])))
  have hQdef : Q₀ = mods C₀ := rfl
  have hFdef : F₀ = band W₀ := by simp only [F₀,k₀,band,indices,one_mul]
  have hRdef : R₀ = depth j B C₀ := rfl
  have hV : v = heightTwist ψ H θ := rfl
  have h4 : (4:ℝ)^(j+1) ≤ E := (le_max_right _ _).trans ((le_max_left _ _).trans hFixed)
  have hperiod : 2*period j B ≤ E*B := by
    unfold period
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_left _ _).trans hFixed)) hb.le)
  let m := sh.marks
  have hLength := shortWindowLength sh hx hLX hheight
  have ph := sh.physical ha hH (fun i _ => hnorm ((i:ℝ)/H)) hY hLength hDiv
  have hOff {F : Finset ℤ} (y : W6Index) (hy : y ∈ w6OuterSupport a m.S m.H F) :
      (a*w6IndexFrequency y).natAbs.divisors.card ≤ ⌊E⌋₊ := by
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    obtain ⟨hs,hi⟩ := mem_product.mp hy
    exact ph.det (y.1,y.2.1,0) (mem_filter.mpr ⟨mem_product.mpr ⟨hs,
      mem_product.mpr ⟨(mem_product.mp hi).1,mem_singleton_self _⟩⟩,hh⟩)
  have hw : ∀ s∈m.S,‖w s‖≤1 := mask_unit hu d
  have hnormV (i : ℤ) (hi : i ∈ m.H) : ‖v i‖ ≤ 1 := hV.symm ▸ height_unit (θ := θ) (ph.unit i hi)
  have hzeroV : v 0 = 0 := by rw [hV]; simp [heightTwist,heightSample,hzero]
  have hFeeBase : mainFee m.S m.H ⌊E⌋₊ C W ≤ E^2*B*(sh.L:ℝ)^3*saving E := by
    rw [mainFee,sh.axis_count]
    refine le_trans ?_ (shortBalanceMain bal win hOverhead)
    have hm : (⌊E⌋₊:ℝ) ≤ E := Nat.floor_le he.le
    have hs : (m.S.card:ℝ) ≤ sh.L := sh.dyad.count
    have hi : (0:ℝ) ≤ sh.I := Nat.cast_nonneg _
    have hFirst : (m.S.card:ℝ)*sh.I*⌊E⌋₊*C ≤ (sh.L:ℝ)*sh.I*E*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hs hi) hm
        (Nat.cast_nonneg _) (mul_nonneg sh.lpos.le hi)) hc.le
    have hSecond : (m.S.card:ℝ)^2*(sh.I:ℝ)^2*⌊E⌋₊ ≤ (sh.L:ℝ)^2*(sh.I:ℝ)^2*E :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) (sq_nonneg _))
        hm (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) (mul_nonneg (by norm_num) hW₀.le)
  have hFee : 2*period j B*mainFee m.S m.H ⌊E⌋₊ C₀ W₀ ≤ E^3*(E^48)⁻¹*B^2*(sh.L:ℝ)^3/d := by
    refine (mul_le_mul hperiod ((mainFee_div m.S m.H ⌊E⌋₊ hc hW₀ (Nat.cast_pos.mp hd₀)).trans
      (div_le_div_of_nonneg_right hFeeBase hd₀.le)) (mainFee_pos _ _ _ hCD hWD) (by positivity)).trans_eq ?_
    exact shortPeriodFee E B sh.L d
  have hLarge : (2:ℝ) ≤ E := by
    exact (show (2:ℝ) ≤ 128*((j:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) j]).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hFixed))
  have hFinal : (4:ℝ)^(j+1)*(E^3*(E^48)⁻¹*B^2*(sh.L:ℝ)^3/d+
      E^25*(E^48)⁻¹*B^2*(sh.L:ℝ)^3/d) ≤ E^28*(E^48)⁻¹*B^2*(sh.L:ℝ)^3/d := shortPeriodCost hLarge sh.lpos.le hd₀ h4
  have hcut : period j B ≤ C₀ := hPeriod
  have hnR := (depth_pair j hb hcut).1
  have hWithin : ∀ c ∈ Q₀, ∀ t ∈ T, 8*π*R₀*|(t:ℝ)| ≤ c := by
    rw [hRdef,hQdef]
    exact short_within hb hcut hT
  have hal (f : ℤ) (hf : f ∈ F₀) : f ≠ 0 ∧ f.natAbs*((j+1)*R₀) < low C₀ := by
    rw [hFdef] at hf
    exact ⟨band_ne hWD hf,by rw [hRdef]; exact short_clear hb hcut hWD hWB _ hf⟩
  have hnR' : 0 < R₀ := hRdef.symm ▸ hnR
  have hFin := hSquare a m.S m.H T F₀ (low C₀) (top C₀) R₀ j ⌊E⌋₊ C₀ w v
    hCD (low_pos hCD) hnR' ph.shift ph.marks hWithin hal
    (fun s hs i hi => Nat.cast_le.mpr (ph.diagonal s hs i hi)) hw hnormV hzeroV
    (fun p hp => hOff p hp)
  change (∑ f∈F₀,∑ c∈Q₀,g ((c:ℝ)/C₀)*V c f) ≤ (4:ℝ)^(j+1)*
    (elementary m.S m.H F₀ Q₀ (low C₀) (top C₀) ⌊E⌋₊ (C₀/R₀)+‖U₀‖) at hFin
  have hFee' := (short_fee m.S m.H ⌊E⌋₊ hb hCD hWD hcut).trans hFee
  rw [← hFdef,← hQdef,← hRdef] at hFee'
  have hCost := mul_le_mul_of_nonneg_left (add_le_add hFee' (hShort hcut))
    (show 0 ≤ (4:ℝ)^(j+1) by positivity)
  exact hFin.trans (hCost.trans hFinal)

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
