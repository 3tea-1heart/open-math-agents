import OMAReductions.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1

def H1 : Prop :=
  ∀ (x y z : ℕ) (sx sy sz : Finset ℕ),
    0 < x → 0 < y → 0 < z → x.Coprime y → y.Coprime z →
    sx ⊆ x.primeFactors → sy ⊆ y.primeFactors → sz ⊆ z.primeFactors →
    x ^ 2 + y ^ 2 = z ^ 2 →
    (x ^ 2 / (∏ p ∈ sx, p) * (∏ p ∈ sx, (p - 1))) +
      (y ^ 2 / (∏ p ∈ sy, p) * (∏ p ∈ sy, (p - 1))) = (z ^ 2 / (∏ p ∈ sz, p) * (∏ p ∈ sz, (p - 1))) →
    (∏ p ∈ sx, p) * (∏ p ∈ sy, p) * (∏ p ∈ sz, p) ≤ z ^ 2 →
    sx = ∅ ∧ sy = ∅ ∧ sz = ∅

-- The scale is eliminated. For each primitive triple, only prime subsets with product
-- larger than the squared hypotenuse remain. The other choices are covered by H1.
def H2 : Prop :=
  ∀ (x y z : ℕ) (sx sy sz : Finset ℕ),
    0 < x → 0 < y → 0 < z → x.Coprime y → y.Coprime z →
    sx ⊆ x.primeFactors → sy ⊆ y.primeFactors → sz ⊆ z.primeFactors →
    x ^ 2 + y ^ 2 = z ^ 2 →
    (x ^ 2 / (∏ p ∈ sx, p) * (∏ p ∈ sx, (p - 1))) +
      (y ^ 2 / (∏ p ∈ sy, p) * (∏ p ∈ sy, (p - 1))) = (z ^ 2 / (∏ p ∈ sz, p) * (∏ p ∈ sz, (p - 1))) →
    z ^ 2 < (∏ p ∈ sx, p) * (∏ p ∈ sy, p) * (∏ p ∈ sz, p) → False

theorem rad_pos {s : Finset ℕ} {x : ℕ} (hs : s ⊆ x.primeFactors) : 0 < (∏ p ∈ s, p) :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (hs hp)).pos

theorem rad_dvd {s : Finset ℕ} {x : ℕ} (hs : s ⊆ x.primeFactors) : (∏ p ∈ s, p) ∣ x :=
  (Finset.prod_dvd_prod_of_subset s x.primeFactors id hs).trans (Nat.prod_primeFactors_dvd x)

theorem weight_scale (d x : ℕ) (hd : 0 < d) (hx : 0 < x) :
    Nat.totient ((d * x) ^ 2) =
      Nat.totient (d ^ 2) * (x ^ 2 / (∏ p ∈ (x.primeFactors \ d.primeFactors), p) * (∏ p ∈ (x.primeFactors \ d.primeFactors), (p - 1))) := by
  let s := x.primeFactors \ d.primeFactors
  have hs : s ⊆ x.primeFactors := Finset.sdiff_subset
  have hdRad := rad_pos (Finset.Subset.rfl (s := d.primeFactors))
  have hsRad := rad_pos hs
  have hdS : (∏ p ∈ s, p) ∣ x ^ 2 := (rad_dvd hs).trans (dvd_pow_self _ (by decide))
  have eqd := Nat.totient_mul_prod_primeFactors (d ^ 2)
  rw [Nat.primeFactors_pow d (by decide : 2 ≠ 0)] at eqd
  change Nat.totient (d ^ 2) * (∏ p ∈ d.primeFactors, p) = d ^ 2 * (∏ p ∈ d.primeFactors, (p - 1)) at eqd
  have eqx := Nat.totient_mul_prod_primeFactors ((d * x) ^ 2)
  rw [Nat.primeFactors_pow (d * x) (by decide : 2 ≠ 0),
    Nat.primeFactors_mul hd.ne' hx.ne'] at eqx
  have hsub : d.primeFactors ⊆ d.primeFactors ∪ x.primeFactors := Finset.subset_union_left
  have hr := Finset.prod_sdiff (f := fun p => p) hsub
  have hn := Finset.prod_sdiff (f := fun p : ℕ => p - 1) hsub
  rw [Finset.union_sdiff_left] at hr hn
  rw [← hr, ← hn] at eqx
  change Nat.totient ((d*x)^2) * ((∏ p ∈ s, p) * (∏ p ∈ d.primeFactors, p)) =
    (d*x)^2 * ((∏ p ∈ s, (p - 1)) * (∏ p ∈ d.primeFactors, (p - 1))) at eqx
  change Nat.totient ((d*x)^2) = Nat.totient (d^2) * (x^2 / (∏ p ∈ s, p) * (∏ p ∈ s, (p - 1)))
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hsRad hdRad)
  rw [eqx]
  rw [show Nat.totient (d^2) * (x^2 / (∏ p ∈ s, p) * (∏ p ∈ s, (p - 1))) * ((∏ p ∈ s, p) * (∏ p ∈ d.primeFactors, p)) =
      (Nat.totient (d^2) * (∏ p ∈ d.primeFactors, p)) * ((∏ p ∈ s, p) * (x^2 / (∏ p ∈ s, p))) * (∏ p ∈ s, (p - 1)) by ring,
      eqd, Nat.mul_div_cancel' hdS]
  ring

theorem coprime_hypotenuse {x y z : ℕ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hc : x.Coprime y) :
    y.Coprime z := by
  have hp := hc.pow 2 2
  have hs : (z ^ 2).Coprime (y ^ 2) := by
    rw [← h, Nat.coprime_add_self_left]
    exact hp
  have hy : y ∣ y ^ 2 := dvd_pow_self _ (by decide)
  have hz : z ∣ z ^ 2 := dvd_pow_self _ (by decide)
  exact hs.symm.of_dvd hy hz

theorem main : H1 → H2 →
    OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1.H2 := by
  intro hsmall hlarge a b c ha hb hc hpy _ he
  let d := a.gcd b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left a b
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right a b
  change a = d * x at hx
  change b = d * y at hy
  have hd2 : d ^ 2 ∣ c ^ 2 := by
    rw [← hpy, hx, hy, mul_pow, mul_pow, ← mul_add]
    exact dvd_mul_right _ _
  obtain ⟨z, hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd2
  have hxpos : 0 < x := by
    by_contra hn
    have hzero : x = 0 := by omega
    rw [hzero, mul_zero] at hx
    omega
  have hypos : 0 < y := by
    by_contra hn
    have hzero : y = 0 := by omega
    rw [hzero, mul_zero] at hy
    omega
  have hzpos : 0 < z := by
    by_contra hn
    have hzero : z = 0 := by omega
    rw [hzero, mul_zero] at hz
    omega
  have hg : d = d * x.gcd y := by
    calc
      d = a.gcd b := rfl
      _ = (d*x).gcd (d*y) := congrArg₂ Nat.gcd hx hy
      _ = _ := Nat.gcd_mul_left d x y
  have hxy : x.Coprime y := by
    apply Nat.mul_left_cancel hd
    simpa only [mul_one] using hg.symm
  -- Keep the original gcd fixed when rewriting the three variables.
  clear_value d
  have hpy' : x ^ 2 + y ^ 2 = z ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hd 2)
    rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← hx, ← hy, ← hz]
    exact hpy
  let sx := x.primeFactors \ d.primeFactors
  let sy := y.primeFactors \ d.primeFactors
  let sz := z.primeFactors \ d.primeFactors
  have he' : (x ^ 2 / (∏ p ∈ sx, p) * (∏ p ∈ sx, (p - 1))) + (y ^ 2 / (∏ p ∈ sy, p) * (∏ p ∈ sy, (p - 1))) = (z ^ 2 / (∏ p ∈ sz, p) * (∏ p ∈ sz, (p - 1))) := by
    rw [hx, hy, hz, weight_scale d x hd hxpos, weight_scale d y hd hypos,
      weight_scale d z hd hzpos, ← mul_add] at he
    exact Nat.mul_left_cancel (Nat.totient_pos.mpr (pow_pos hd 2)) he
  have hsize : (∏ p ∈ sx, p) * (∏ p ∈ sy, p) * (∏ p ∈ sz, p) ≤ z ^ 2 := by
    by_contra hn
    exact hlarge x y z sx sy sz hxpos hypos hzpos hxy (coprime_hypotenuse hpy' hxy)
      Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset hpy' he' (Nat.lt_of_not_ge hn)
  obtain ⟨hsx, hsy, hsz⟩ := hsmall x y z sx sy sz hxpos hypos hzpos hxy
    (coprime_hypotenuse hpy' hxy) Finset.sdiff_subset Finset.sdiff_subset
    Finset.sdiff_subset hpy' he' hsize
  have same (n : ℕ) (hn : 0 < n) (hs : n.primeFactors \ d.primeFactors = ∅) :
      (d*n).primeFactors = d.primeFactors := by
    rw [Nat.primeFactors_mul hd.ne' hn.ne']
    exact Finset.union_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hs)
  rw [hx, hy, hz, same x hxpos hsx, same y hypos hsy, same z hzpos hsz]
  exact ⟨rfl, rfl⟩

end OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1
