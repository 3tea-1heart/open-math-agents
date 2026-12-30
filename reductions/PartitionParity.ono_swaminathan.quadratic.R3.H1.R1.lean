import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3
import Mathlib

/-!
把模二迹公式拆分为首项、好素数处的 Hecke 递推和 CM 值的约化。
三个命题用同一个复数集合记录轨道，首项允许整数提升。
去除 2 和 3 的运算改编自 AxiomMath/NewmanParity 的 LevelSixDivisorSelectors。
-/

open UpperHalfPlane
open scoped Nat LaurentSeries

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1

def H1 : Prop :=
  let U : ℍ → ℂ := fun z =>
    (ModularForm.eta z * ModularForm.eta (2 * (z : ℂ)) /
      (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
  let C := fun (d : ℕ) (x : ℂ) =>
    ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
      (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧ x = U z + 4 + 81 / U z
  ∃ S : ℕ → Finset ℂ, ∀ d : ℕ, d % 24 = 23 → (∀ x, x ∈ S d ↔ C d x) ∧
    ∃ k : ℤ, (∑ x ∈ S d, x) = (k : ℂ) ∧
      (k : ZMod 2) = (Nat.partitionNumber ((d+1)/24) : ZMod 2)

def H2 : Prop :=
  let U : ℍ → ℂ := fun z =>
    (ModularForm.eta z * ModularForm.eta (2 * (z : ℂ)) /
      (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
  let C := fun (d : ℕ) (x : ℂ) =>
    ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
      (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧ x = U z + 4 + 81 / U z
  let B := PowerSeries.pentagonalSeries ℂ
  let R := B * ((B.expand 3 (by decide)).invOfUnit 1)
  let W := B.expand 3 (by decide) * B.invOfUnit 1
  let L := R^4 * (R.expand 2 (by decide))^4 + 4 * PowerSeries.X +
    81 * PowerSeries.X^2 * (W^4 * (W.expand 2 (by decide))^4)
  let F := fun (m : ℕ) (x : ℂ) => PowerSeries.coeff m
    ((L - PowerSeries.X * PowerSeries.derivative ℂ L) *
      (L - PowerSeries.C x * PowerSeries.X).invOfUnit 1)
  ∀ S : ℕ → Finset ℂ, (∀ d : ℕ, d % 24 = 23 → (∀ x, x ∈ S d ↔ C d x) ∧
    ∃ k : ℤ, (∑ x ∈ S d, x) = (k : ℂ) ∧
      (k : ZMod 2) = (Nat.partitionNumber ((d+1)/24) : ZMod 2)) →
    ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    ∀ m : ℕ, 0 < m → m.Coprime 6 → ∃ k : ℤ,
      (∑ x ∈ S D, F m x) = (k : ℂ) ∧
      (k : ZMod 2) = ∑ u ∈ m.divisors, if (m/u).Coprime D then
        (Nat.partitionNumber ((D*u^2+1)/24) : ZMod 2) else 0

def H3 : Prop :=
  let U : ℍ → ℂ := fun z =>
    (ModularForm.eta z * ModularForm.eta (2 * (z : ℂ)) /
      (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
  let C := fun (d : ℕ) (x : ℂ) =>
    ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
      (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧ x = U z + 4 + 81 / U z
  let B := PowerSeries.pentagonalSeries ℂ
  let R := B * ((B.expand 3 (by decide)).invOfUnit 1)
  let W := B.expand 3 (by decide) * B.invOfUnit 1
  let L := R^4 * (R.expand 2 (by decide))^4 + 4 * PowerSeries.X +
    81 * PowerSeries.X^2 * (W^4 * (W.expand 2 (by decide))^4)
  let F := fun (m : ℕ) (x : ℂ) => PowerSeries.coeff m
    ((L - PowerSeries.X * PowerSeries.derivative ℂ L) *
      (L - PowerSeries.C x * PowerSeries.X).invOfUnit 1)
  let E : (ZMod 2)⸨X⸩ := PowerSeries.mk fun n =>
    (∑ d ∈ n.divisors, (d : ZMod 2)) +
      (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0)
  let t := E⁻¹ - 1
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    ∀ S : Finset ℂ, (∀ x, x ∈ S ↔ C D x) →
    ∀ f : ℕ → ZMod 2, f 0 = 0 → (∀ n : ℕ, 0 < n → ∃ k : ℤ,
      (∑ x ∈ S, F (ordCompl[3] (ordCompl[2] n)) x) = (k : ℂ) ∧ (k : ZMod 2) = f n) →
    let A : (ZMod 2)⸨X⸩ := PowerSeries.mk f
    ∃ G : Polynomial (ZMod 2), G.Separable ∧ 0 < G.natDegree ∧
    G.eval 0 ≠ 0 ∧ G.eval 1 ≠ 0 ∧
    A = Polynomial.aeval t (Polynomial.X * G.derivative) / Polynomial.aeval t G

private theorem coprime_six_iff {n : ℕ} : n.Coprime 6 ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := n),
    Nat.coprime_comm (n := n), Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]
theorem divisors_filter_coprime_six (n : ℕ) :
    n.divisors.filter (fun m ↦ m.Coprime 6) = ((ordCompl[3] (ordCompl[2] n))).divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h2 := (Nat.ordCompl_pos 2 hn).ne'
  have h6 := (Nat.ordCompl_pos 3 h2).ne'
  have h3d := Nat.ordCompl_dvd (ordCompl[2] n) 3
  have h6d := h3d.trans (Nat.ordCompl_dvd n 2)
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, coprime_six_iff]
  constructor
  · rintro ⟨⟨hm, _⟩, hm2, hm3⟩
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd hm hm2) hm3, h6⟩
  · rintro ⟨hm, _⟩
    refine ⟨⟨hm.trans h6d, hn⟩, ?_, ?_⟩
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_two hn (h.trans (hm.trans h3d))
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_three h2 (h.trans hm)
theorem coprime_six_of_split {d : ℕ} (hd : d ≡ 23 [MOD 24]) : d.Coprime 6 := by
  rw [Nat.coprime_iff_gcd_eq_one,
    (hd.of_dvd (show 6 ∣ 24 by decide)).gcd_eq]
  decide
theorem sixFree_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < (ordCompl[3] (ordCompl[2] n)) := by
  exact Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 hn).ne'
theorem coprime_six_sixFree {n : ℕ} (hn : n ≠ 0) : ((ordCompl[3] (ordCompl[2] n))).Coprime 6 := by
  have hself : (ordCompl[3] (ordCompl[2] n)) ∈ ((ordCompl[3] (ordCompl[2] n))).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl _, (sixFree_pos_of_ne_zero hn).ne'⟩
  rw [← divisors_filter_coprime_six] at hself
  exact (Finset.mem_filter.mp hself).2
theorem sixFree_complement_coprime_iff {n u d : ℕ} (hu : u ∣ (ordCompl[3] (ordCompl[2] n)))
    (hd : d.Coprime 6) : (n / u).Coprime d ↔ ((ordCompl[3] (ordCompl[2] n)) / u).Coprime d := by
  let a := ordProj[2] n
  let b := ordProj[3] (ordCompl[2] n)
  have h₂ : a * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have h₃ : b * (ordCompl[3] (ordCompl[2] n)) = ordCompl[2] n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hnf : n = (ordCompl[3] (ordCompl[2] n)) * (a * b) := by
    conv_lhs => rw [← h₂, ← h₃]
    ac_rfl
  have hca : a.Coprime d := by
    apply Nat.Coprime.pow_left
    exact hd.symm.coprime_dvd_left (by decide : 2 ∣ 6)
  have hcb : b.Coprime d := by
    apply Nat.Coprime.pow_left
    exact hd.symm.coprime_dvd_left (by decide : 3 ∣ 6)
  have hq : n / u = ((ordCompl[3] (ordCompl[2] n)) / u) * (a * b) := by
    conv_lhs => rw [hnf]
    simpa only [Nat.div_one, mul_one] using (Nat.div_mul_div_comm hu (one_dvd (a*b))).symm
  rw [hq, Nat.coprime_mul_iff_left]
  exact and_iff_left (Nat.coprime_mul_iff_left.mpr ⟨hca,hcb⟩)

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R3.H1 := by
  intro first good reduce D hD hsq hd
  obtain ⟨S,hS⟩ := first
  let f (n : ℕ) := ∑ m ∈ n.divisors, if m.Coprime 6 ∧ (n/m).Coprime D then
      (Nat.partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0
  apply reduce D hD hsq hd (S D) (hS D hd).1 f (by simp [f])
  intro n hn
  obtain ⟨k, hk, hk'⟩ := good S hS D hD hsq hd _ (sixFree_pos_of_ne_zero hn.ne') (coprime_six_sixFree hn.ne')
  refine ⟨k,hk,?_⟩
  rw [hk', ← divisors_filter_coprime_six, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hc : u.Coprime 6
  · have hm : u ∈ n.divisors.filter (fun a => a.Coprime 6) := Finset.mem_filter.mpr ⟨hu,hc⟩
    rw [divisors_filter_coprime_six] at hm
    have he := sixFree_complement_coprime_iff (n := n) (Nat.mem_divisors.mp hm).1
      (coprime_six_of_split (d := D) (by simpa [Nat.ModEq] using hd))
    rw [if_pos hc]
    exact if_congr (he.symm.trans (and_iff_right hc).symm) rfl rfl
  · rw [if_neg hc, if_neg (fun h => hc h.1)]

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1
