import OMAReductions.R_oeis_a261653_R1

-- Reduction oeis-a261653.R1.H1.R1 of step oeis-a261653.R1.H1
-- Source: https://oeis.org/A261653 (first conjecture by Zhi-Wei Sun)
-- Credit: @kumagi
-- Statement by @JeremyDevs, parent by @eltociear.
-- Practical multiplication lemmas through practical_mul_prime_pow adapted
-- from @science-prince, #349793, reductions/oeis-a210531.R1.H2.R1.lean.

-- Credit: @kumagi, #384975 for the one-sided CRT method and factor test.

/-!
A paired assignment for the first conjecture of A261653.

The two residues d and X-d give two different centers for the same
offset. By taking offsets below half the modulus, both assignments
work in a common interval, with no collisions even across primes.
The lower bounds here do not use the two remaining hypotheses.
-/

namespace OMA.R_oeis_a261653_R1_H1_R1

open OMA.S_oeis_a261653

private lemma practical_one : Practical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

private lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

private lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

private lemma practical_mul_prime_pow {a p e : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p ^ e) := by
  induction e with
  | zero => simpa using ha
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    refine practical_mul_prime ih hp ?_
    have hmono := sum_divisors_mono_of_dvd (Nat.mul_pos ha.1 (pow_pos hp.pos e))
      (dvd_mul_right a (p ^ e))
    omega

open Finset

theorem extend_practical {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t=1
    · simpa [ht1] using ha
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨s,hs⟩ := hd
    have h₀ : 0 < s := by
      by_contra! hh
      rw [show s=0 by omega,mul_zero] at hs
      omega
    have hl : s < t := by nlinarith [hp.two_le]
    have hpr := ih s hl h₀ (by omega)
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := Nat.le_of_dvd ht (show p ∣ t from ⟨s,hs⟩)
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

lemma two_power (i : ℕ) : Practical (2*2^i) ∧
    (∑ d ∈ (2*2^i).divisors, d)+1 = 4*2^i := by
  constructor
  · have ht : Practical 2 := by
      simpa using practical_mul_prime practical_one Nat.prime_two (by decide +kernel)
    exact practical_mul_prime_pow ht Nat.prime_two (by decide +kernel)
  · rw [← pow_succ',Nat.sum_divisors_prime_pow Nat.prime_two,
      Nat.geomSum_eq (by decide : 2 ≤ 2)]
    simp only [Nat.reduceSub,Nat.div_one,pow_succ]
    have : 0 < (2:ℕ)^i := by positivity
    omega

lemma three_power (j : ℕ) (hj : 0 < j) : Practical (2*3^j) ∧
    4*3^j ≤ ∑ d ∈ (2*3^j).divisors, d := by
  constructor
  · have ht : Practical 2 := by simpa using (two_power 0).1
    exact practical_mul_prime_pow ht Nat.prime_three (by decide +kernel)
  · obtain ⟨t,ht⟩ := dvd_pow_self 3 hj.ne'
    have hpos : 0 < (3:ℕ)^j := by positivity
    rw [ht] at hpos ⊢
    have hs : ({t,2*t,3*t,6*t} : Finset ℕ) ⊆ (2*(3*t)).divisors := by
      intro d hd
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by omega⟩
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact ⟨6,by ring⟩
      · exact ⟨3,by ring⟩
      · exact ⟨2,by ring⟩
      · exact ⟨1,by ring⟩
    apply le_trans _ (sum_le_sum_of_subset (f := fun d : ℕ => d) hs)
    rw [sum_insert (by simp; omega),sum_insert (by simp; omega),
      sum_insert (by simp; omega),sum_singleton]
    omega

/-- A single large divisor of either type suffices. -/
lemma by_factor {M : ℕ} (hm : 0 < M)
    (h : (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ M ∧ M ≤ 8*D^2)) : Practical M := by
  obtain ⟨D,i,ht,⟨t,he⟩,hu⟩ := h
  have hs : Practical (2*D) ∧ 4*D ≤ (∑ d ∈ (2*D).divisors,d)+1 := by
    rcases ht with rfl|⟨hi,rfl⟩
    · exact ⟨(two_power i).1,(two_power i).2.ge⟩
    · exact ⟨(three_power i hi).1,(three_power i hi).2.trans (Nat.le_succ _)⟩
  have hpos : 0 < 2*D := Nat.pos_of_mul_pos_right (he ▸ hm : 0 < 2*D*t)
  have hpt : 0 < t := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < 2*D*t)
  have hb : t ≤ 4*D := Nat.le_of_mul_le_mul_left (by nlinarith) hpos
  rw [he]
  exact extend_practical hs.1 hpt (hb.trans hs.2)

/-- The two congruences use opposite signs. On the two adjacent blocks
they give a bijection between shifts and centers. -/
lemma crt_center {A B X d : ℕ} (hA : 0 < A) (hB : 0 < B) (hX : X=2*A*B)
    (hc : Nat.Coprime (2*A) B) (hd : d < X) :
    ∃ n : ℕ, X ≤ n ∧ n < 2*X ∧ n ≡ d [MOD 2*A] ∧ B ∣ n+d := by
  let r := Nat.chineseRemainder hc d (X-d)
  have ht : r.val < X := by
    apply lt_of_lt_of_eq _ hX.symm
    exact Nat.chineseRemainder_lt_mul hc d (X-d) (by positivity) hB.ne'
  have h₁ : 2*A ∣ X := ⟨B,hX⟩
  have h₂ : B ∣ X := by rw [hX]; exact dvd_mul_left _ _
  refine ⟨X+r.val,by omega,by omega,?_,?_⟩
  · have hh := (Nat.modEq_zero_iff_dvd.mpr h₁).add r.property.1
    rwa [zero_add] at hh
  · have hh := r.property.2.add_right d
    rw [Nat.sub_add_cancel hd.le] at hh
    rw [add_assoc]
    exact dvd_add h₂ (Nat.modEq_zero_iff_dvd.mp
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr h₂)))

lemma unique_shift {A B X n d e : ℕ} (hX : X=2*A*B) (hc : Nat.Coprime (2*A) B)
    (hd : d<X) (he : e<X) (had : n ≡ d [MOD 2*A]) (hbd : B ∣ n+d)
    (hae : n ≡ e [MOD 2*A]) (hbe : B ∣ n+e) : d=e := by
  have ha := had.symm.trans hae
  have hb : d ≡ e [MOD B] := Nat.ModEq.add_left_cancel' n
    ((Nat.modEq_zero_iff_dvd.mpr hbd).trans (Nat.modEq_zero_iff_dvd.mpr hbe).symm)
  rcases le_total d e with h|h
  · have hdiv := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp ha)
      ((Nat.modEq_iff_dvd' h).mp hb)
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < e-d) hdiv
    omega
  · have hdiv := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp ha.symm)
      ((Nat.modEq_iff_dvd' h).mp hb.symm)
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < d-e) hdiv
    omega

/-- Consecutive normal block lengths grow by a factor of at most twelve.
In a large jump, use the reflected block of twice the preceding length. -/
lemma choose_scales (x : ℕ) (hx : 2 ≤ x) :
    ∃ i j A B X : ℕ, A=2^i ∧ B=3^j ∧ 0<j ∧ X=2*A*B ∧
      x < X ∧ X ≤ 6*x ∧ ((A ≤ B ∧ B < 2*A) ∨ (B ≤ A ∧ A < 2*B)) := by
  let B := fun j : ℕ => (3:ℕ)^j
  let A := fun j : ℕ => 2^(B j).log2
  let X := fun j : ℕ => 2*A j*B j
  have hb (j : ℕ) : 0 < B j := by unfold B; positivity
  have hl (j : ℕ) : A j ≤ B j := Nat.log2_self_le (hb j).ne'
  have hu (j : ℕ) : B j < 2*A j := by
    unfold A
    rw [← pow_succ']
    exact (Nat.log2_lt (hb j).ne').mp (by omega)
  have hex : ∃ j : ℕ, 0<j ∧ x < X j := by
    let j := Nat.log 3 x + 1
    have ho : x < B j := Nat.lt_pow_succ_log_self (by decide : 1 < 3) x
    refine ⟨j,Nat.succ_pos _,?_⟩
    unfold X
    nlinarith [Nat.mul_lt_mul_of_pos_right (hu j) (hb j),Nat.le_self_pow (by decide : 2≠0) (B j)]
  let j := Nat.find hex
  obtain ⟨hj,hlo⟩ : 0<j ∧ x < X j := Nat.find_spec hex
  by_cases hhi : X j ≤ 6*x
  · exact ⟨_,_,_,_,_,rfl,rfl,hj,rfl,hlo,hhi,Or.inl ⟨hl j,hu j⟩⟩
  have hfirst : X 1 = 12 := by decide +kernel
  have hj' : 1 < j := by
    by_contra! h
    rw [show j=1 by omega,hfirst] at hhi
    omega
  let k := j-1
  have hk : 0 < k := by unfold k; omega
  have hsmall : X k ≤ x := by
    by_contra! hh
    have := Nat.find_min hex (show k < j by unfold k; omega) ⟨hk,hh⟩
    exact this
  have hsucc : B j = 3*B k := by
    change 3^j = 3*3^k
    conv => lhs; rw [show j=k+1 by unfold k; omega, pow_succ']
  have ha : A j ≤ 4*A k := by
    have hbnd : B j < 2^((B k).log2+3) := by
      rw [pow_add]
      change B j < A k*8
      have := hu k
      omega
    have hh := (Nat.log2_lt (hb j).ne').mpr hbnd
    calc
      A j ≤ 2^((B k).log2+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4*A k := by unfold A; rw [pow_add]; ring
  have hstep : X j ≤ 12*X k := by
    unfold X
    rw [hsucc]
    nlinarith [Nat.mul_le_mul_right (B k) ha]
  have hstrict : A k < B k := by
    have hc : (A k).Coprime (B k) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have hg : 3 ≤ B k := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk
    have := hl k
    by_contra! h
    rw [show A k=B k by omega,Nat.coprime_self] at hc
    omega
  refine ⟨(B k).log2+1,k,2*A k,B k,2*X k,?_,rfl,hk,?_,by omega,by omega,?_⟩
  · exact (pow_succ' 2 _).symm
  · unfold X; ring
  · have := hu k
    exact Or.inr ⟨by omega,by omega⟩

lemma positive (n : ℕ) : 0 < a n ↔ ∃ p, P n p := by
  have hf : {p : ℕ | P n p}.Finite :=
    (Set.finite_Iio n).subset (fun p h => (show P n p from h).2.1)
  exact Set.ncard_pos hf

/-- Move a CRT solution into the block just above x. -/
lemma move_center {A B X z x : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hX : X=2*A*B) (hc : Nat.Coprime (2*A) B) (hz : z<X) (hx : x<X) :
    ∃ n : ℕ, x < n ∧ n ≤ x+X ∧ n ≡ z [MOD 2*A] ∧ B ∣ n+z := by
  obtain ⟨n,hn,hu,ha,hb⟩ := crt_center hA hB hX hc hz
  by_cases he : n ≤ x+X
  · exact ⟨n,by omega,he,ha,hb⟩
  refine ⟨n-X,by omega,by omega,?_,?_⟩
  · apply Nat.ModEq.add_left_cancel' X
    rw [Nat.add_sub_of_le hn]
    have heq : X ≡ 0 [MOD 2*A] := Nat.modEq_zero_iff_dvd.mpr ⟨B,hX⟩
    exact ha.trans (by simpa using (heq.add_right z).symm)
  · rw [show n-X+z=n+z-X by omega]
    exact Nat.dvd_sub hb (show B ∣ X by rw [hX]; exact dvd_mul_left _ _)

/-- Fold the signs. Both smaller and larger members of the pair
are below the applicable practical multiplication threshold. -/
lemma folded {A B X x i j n d z : ℕ} (hA : A=2^i) (hB : B=3^j)
    (hj : 0<j) (hX : X=2*A*B) (h₁ : B<2*A) (h₂ : A<2*B)
    (hx : 2*x ≤ X) (hn : x<n) (hu : n ≤ x+X) (hd : d<x)
    (hz : z=d ∨ z=X-d) (ha : n ≡ z [MOD 2*A]) (hb : B ∣ n+z) :
    Practical (n-d) ∧ Practical (n+d) := by
  have hpa : 0 < A := by omega
  have hpb : 0 < B := by omega
  have hla : n+d ≤ 8*A^2 := by
    have : n+d ≤ 2*X := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left h₁ hpa]
  have hlb : n+d ≤ 8*B^2 := by
    have : n+d ≤ 2*X := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right h₂ hpb]
  have hco : Nat.Coprime 2 B := by
    rw [hB]
    exact (show Nat.Coprime 2 3 by decide).pow_right _
  rcases hz with rfl|rfl
  · have hleft := (Nat.modEq_iff_dvd' (show z ≤ n by omega)).mp ha.symm
    have htwo := dvd_trans (dvd_mul_right 2 A) hleft
    have hright := hco.mul_dvd_of_dvd_of_dvd (show 2 ∣ n+z by omega) hb
    exact ⟨by_factor (by omega) ⟨A,i,Or.inl hA,hleft,by omega⟩,
      by_factor (by omega) ⟨B,j,Or.inr ⟨hj,hB⟩,hright,hlb⟩⟩
  · have hm := ha.add_right d
    rw [Nat.sub_add_cancel (by omega : d ≤ X)] at hm
    have hright := Nat.modEq_zero_iff_dvd.mp
      (hm.trans (Nat.modEq_zero_iff_dvd.mpr (show 2*A ∣ X from ⟨B,hX⟩)))
    have htwo := dvd_trans (dvd_mul_right 2 A) hright
    have hleft : B ∣ n-d := by
      rw [show n-d = (n+(X-d))-X by omega]
      exact Nat.dvd_sub hb (show B ∣ X by rw [hX]; exact dvd_mul_left _ _)
    have hl := hco.mul_dvd_of_dvd_of_dvd (show 2 ∣ n-d by omega) hleft
    exact ⟨by_factor (by omega) ⟨B,j,Or.inr ⟨hj,hB⟩,hl,by omega⟩,
      by_factor (by omega) ⟨A,i,Or.inl hA,hright,hla⟩⟩

/-- Each prime receives two distinct centers. Assignments for different
primes are disjoint as well. -/
theorem paired_block {A B X x i j : ℕ} (hA : A=2^i) (hB : B=3^j)
    (hj : 0<j) (hX : X=2*A*B) (h₁ : B<2*A) (h₂ : A<2*B)
    (hx : 2*x ≤ X) (hl : 4 ≤ x) :
    ∃ F : (ℕ × ℕ) → ℕ, Set.InjOn F ↑(range 2 ×ˢ Nat.primesLE (x-2)) ∧
      ∀ v ∈ range 2 ×ˢ Nat.primesLE (x-2), F v ∈ Ioc x (x+X) ∧ P (F v) v.2 := by
  have hc : Nat.Coprime (2*A) B := by
    rw [hA,hB,← pow_succ']
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  let T := range 2 ×ˢ Nat.primesLE (x-2)
  let Z := fun v : ℕ × ℕ => if v.1 = 0 then v.2+1 else X-(v.2+1)
  have zbound : ∀ v ∈ T, Z v < X := by
    rintro ⟨i,p⟩ hp
    simp only [T,mem_product,mem_range,Nat.mem_primesLE] at hp
    dsimp only [Z]
    split <;> omega
  have sel := fun v hv => move_center (by omega : 0<A) (by omega : 0<B)
    hX hc (zbound v hv) (show x<X by omega)
  choose! F hf using sel
  refine ⟨F,?_,?_⟩
  · rintro ⟨e,p⟩ hp ⟨f,q⟩ hq heq
    obtain ⟨_,_,ha,hb⟩ := hf _ hp
    obtain ⟨_,_,ha',hb'⟩ := hf _ hq
    rw [heq] at ha hb
    have hz := unique_shift hX hc (zbound _ hp) (zbound _ hq) ha hb ha' hb'
    simp only [mem_coe,mem_product,mem_range,Nat.mem_primesLE] at hp hq
    dsimp only [Z] at hz
    split_ifs at hz <;> simp only [Prod.mk.injEq] <;> omega
  · rintro ⟨e,p⟩ hp
    obtain ⟨hn,hu,ha,hb⟩ := hf _ hp
    simp only [mem_product,mem_range,Nat.mem_primesLE] at hp
    have hd : p+1<x := by omega
    have hz : Z (e,p)=p+1 ∨ Z (e,p)=X-(p+1) := by
      dsimp only [Z]; split <;> simp
    have hw := folded hA hB hj hX h₁ h₂ hx hn hu hd hz ha hb
    refine ⟨mem_Ioc.mpr ⟨hn,hu⟩,hp.2.2,by dsimp; omega,Or.inr ?_⟩
    simpa only [Nat.sub_sub,add_assoc] using hw

/-- Both a support bound and a lower bound for the sum of A261653. -/
lemma totals {x y : ℕ}
    (hf : ∃ F : (ℕ × ℕ) → ℕ, Set.InjOn F ↑(range 2 ×ˢ Nat.primesLE (x-2)) ∧
      ∀ v ∈ range 2 ×ˢ Nat.primesLE (x-2), F v ∈ Ioc x (y) ∧ P (F v) v.2) :
    2*(Nat.primesLE (x-2)).card ≤ ((Ioc x y).filter (fun n => 0 < a n)).card ∧
    2*(Nat.primesLE (x-2)).card ≤ ∑ n ∈ Ioc x y, a n := by
  obtain ⟨F,hinj,hF⟩ := hf
  let T := range 2 ×ˢ Nat.primesLE (x-2)
  let S := (Ioc x y).filter (fun n => 0 < a n)
  have hsub : T.image F ⊆ S := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨(hF v hv).1,(positive _).mpr ⟨_,(hF v hv).2⟩⟩
  have hcard : 2*(Nat.primesLE (x-2)).card ≤ S.card := by
    have hh := card_le_card hsub
    rw [card_image_iff.mpr hinj] at hh
    simpa only [T,card_product,card_range] using hh
  refine ⟨hcard,hcard.trans ?_⟩
  calc
    S.card = ∑ _ ∈ S, (1:ℕ) := by simp
    _ ≤ ∑ n ∈ S, a n := sum_le_sum (fun _ hn => (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ Ioc x y, a n := sum_le_sum_of_subset (filter_subset _ _)

/-- Uniform support and mass estimates in a fixed-ratio interval. -/
theorem uniform (x : ℕ) (hx : 6 ≤ x) :
    2*(Nat.primesLE (x-2)).card ≤ ((Ioc x (13*x)).filter (fun n => 0 < a n)).card ∧
    2*(Nat.primesLE (x-2)).card ≤ ∑ n ∈ Ioc x (13*x), a n := by
  obtain ⟨i,j,A,B,X,hA,hB,hj,hX,lo,hi,hc⟩ := choose_scales (2*x) (by omega)
  have h₁ : B<2*A := by omega
  have h₂ : A<2*B := by omega
  obtain ⟨F,hi',hF⟩ := paired_block hA hB hj hX h₁ h₂ lo.le (by omega)
  apply totals
  refine ⟨F,hi',?_⟩
  intro v hv
  obtain ⟨hm,hp⟩ := hF v hv
  rw [mem_Ioc] at hm
  exact ⟨mem_Ioc.mpr ⟨hm.1,by omega⟩,hp⟩

/-- At arbitrarily large scales the ratio 13 can be replaced by 3. -/
theorem frequent (N : ℕ) :
    ∃ x : ℕ, N < x ∧ 6 ≤ x ∧
    2*(Nat.primesLE (x-2)).card ≤ ((Ioc x (3*x)).filter (fun n => 0 < a n)).card ∧
    2*(Nat.primesLE (x-2)).card ≤ ∑ n ∈ Ioc x (3*x), a n := by
  obtain ⟨i,j,A,B,X,hA,hB,hj,hX,lo,_,hc⟩ := choose_scales (2*N+12) (by omega)
  have he : X=2*(A*B) := by rw [hX,mul_assoc]
  have hx : 6 ≤ A*B := by omega
  have h₁ : B<2*A := by omega
  have h₂ : A<2*B := by omega
  refine ⟨A*B,by omega,hx,?_⟩
  have h := totals (paired_block hA hB hj hX h₁ h₂ he.ge (by omega))
  rwa [show 3*(A*B) = A*B+X by omega]

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- A large least prime of the right factor forces a gap in divisor sums. -/
theorem least_bound {M a b : ℕ} (h : Practical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans hsum)
  have hsub : s ⊆ a.divisors := by
    intro d dd
    have h₀ := (Nat.mem_divisors.mp (hs dd)).1
    have hpos := h.1
    rw [he] at h₀ hpos
    have hdk : d ≤ k := by rw [← eq]; exact single_le_sum (fun x _ => Nat.zero_le x) dd
    have hco : d.Coprime b := by
      by_contra hh
      obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have := Nat.minFac_le_of_dvd hp.two_le hpb
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₀ hpos) hpd
      omega
    exact Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right h₀,
      (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  unfold k at eq
  omega

/-- Only the indicated small divisors need to be tested. Sufficiency
follows by transferring a least prime factor at each induction step. -/
theorem practical_iff (M : ℕ) (hm : 0 < M) :
    Practical M ↔ (∀ a b : ℕ, M = a*b → a^2 < M → (b.Prime ∨ a^3 < M) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · intro h a b hab hs _
    apply least_bound h hab
    by_contra! hle
    have : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have : a*b ≤ a := by nlinarith
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  · intro h
    suffices aux : ∀ b a : ℕ, M=a*b → Practical a → Practical M by
      exact aux M 1 (by simp) practical_one
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab ha
      have hpos := ha.1
      have hb := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
      by_cases he : b=1
      · simpa [hab,he] using ha
      have hp := Nat.minFac_prime he
      have hle : b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
        by_contra! hh
        have h₁ := sigma_lower ha.1
        have h₂ := Nat.le_of_dvd hb (Nat.minFac_dvd b)
        have hs : a^2 < M := by nlinarith
        apply hh.not_ge
        apply h a b hab hs
        by_cases hprime : b.Prime
        · exact Or.inl hprime
        · have h₃ := Nat.minFac_sq_le_self hb hprime
          have h₄ : a^2 < b := by nlinarith
          right
          nlinarith [Nat.mul_lt_mul_of_pos_left h₄ hpos]
      obtain ⟨c,hc⟩ := Nat.minFac_dvd b
      have hcpos : 0 < c := by
        by_contra! hh
        rw [show c=0 by omega,mul_zero] at hc
        omega
      have hlt : c < b := by nlinarith [hp.two_le]
      exact ih c hlt (a*b.minFac) (by rw [mul_assoc,← hc,← hab])
        (practical_mul_prime ha hp hle)

lemma practical_even {M : ℕ} (h : Practical M) (hm : 1 < M) : 2 ∣ M := by
  have ht := least_bound h (show M=1*M by simp) hm
  simp at ht
  have := (Nat.minFac_prime (by omega : M≠1)).two_le
  have hd := Nat.minFac_dvd M
  rwa [show M.minFac=2 by omega] at hd

lemma practical_six {M : ℕ} (h : Practical M) (hm : 2 < M) (he : M%4=2) :
    3 ∣ M := by
  obtain ⟨b,hb⟩ := practical_even h (by omega)
  have ht := least_bound h hb (by omega)
  have hx : (∑ d ∈ (2:ℕ).divisors,d)=3 := by decide +kernel
  have := (Nat.minFac_prime (by omega : b≠1)).two_le
  have hd := Nat.minFac_dvd b
  have hu : b.minFac ≤ 4 := by omega
  have heq : b.minFac=3 := by interval_cases b.minFac <;> omega
  rw [heq] at hd
  omega

lemma no_three {a : ℕ} (hp : a.Prime) (h : 3 < a) : ¬3 ∣ a := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

theorem odd_index (n p : ℕ) (hn : 6 < n) (ho : n%2=1) :
    P n p ↔ (p=2 ∧ (Practical (n-3) ∧ Practical (n+3))) ∨ (p=n-4 ∧ ((n-4).Prime ∧ (2*n-3).Prime)) ∨
    (p.Prime ∧ 2 < p ∧ p+4 < n ∧
      (3 ∣ p+1 ↔ ¬3 ∣ n) ∧ (n-(p+1)).Prime ∧ (n+(p+1)).Prime) := by
  unfold P
  rw [Nat.sub_sub,add_assoc n p 1]
  constructor
  · rintro ⟨hp,hl,hp'⟩
    rcases hp.eq_two_or_odd with h|h
    · subst p
      rcases hp' with ⟨_,h₂⟩|hpr
      · have := h₂.eq_two_or_odd
        omega
      · exact Or.inl ⟨rfl,hpr⟩
    have h₂ := hp.two_le
    rcases hp' with ⟨h₁,h₃⟩|⟨_,h₃⟩
    · have := h₁.two_le
      by_cases hb : p+4=n
      · right; left
        rw [show n-4=p by omega,show 2*n-3=n+(p+1) by omega]
        exact ⟨rfl,hp,h₃⟩
      have ha := no_three h₁ (by omega)
      have hb' := no_three h₃ (by omega)
      refine Or.inr (Or.inr ⟨hp,by omega,by omega,?_,h₁,h₃⟩)
      have := Nat.mod_lt n (by decide : 0 < 3)
      have := Nat.mod_lt (p+1) (by decide : 0 < 3)
      interval_cases hn3 : n%3 <;> interval_cases hd3 : (p+1)%3 <;> omega
    · have := practical_even h₃ (by omega)
      omega
  · rintro (⟨rfl,h⟩ | ⟨rfl,hp,hq⟩ | ⟨hp,_,hl,_,h⟩)
    · exact ⟨Nat.prime_two,by omega,Or.inr h⟩
    · refine ⟨hp,by omega,Or.inl ?_⟩
      rw [show n-(n-4+1)=3 by omega,show n+(n-4+1)=2*n-3 by omega]
      exact ⟨Nat.prime_three,hq⟩
    · exact ⟨hp,by omega,Or.inl h⟩

theorem even_index (n p : ℕ) (hn : 6 < n) (he : n%2=0) :
    P n p ↔ (p=2 ∧ ((n-3).Prime ∧ (n+3).Prime)) ∨ (p=n-3 ∧ ((n-3).Prime ∧ Practical (2*n-2))) ∨
    (p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (n%4=(p+1)%4 ∨ (3 ∣ n ∧ 3 ∣ p+1)) ∧
      (∀ a b : ℕ, n-(p+1) = a*b → a^2 < n-(p+1) → (b.Prime ∨ a^3 < n-(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, n+(p+1) = a*b → a^2 < n+(p+1) → (b.Prime ∨ a^3 < n+(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) := by
  unfold P
  rw [Nat.sub_sub,add_assoc n p 1]
  constructor
  · rintro ⟨hp,hl,hp'⟩
    rcases hp.eq_two_or_odd with h|h
    · subst p
      rcases hp' with hpr|⟨_,h₂⟩
      · exact Or.inl ⟨rfl,hpr⟩
      · have := practical_even h₂ (by omega)
        omega
    have h₂ := hp.two_le
    rcases hp' with ⟨_,h₃⟩|⟨h₁,h₃⟩
    · have := h₃.eq_two_or_odd
      omega
    · have := h₁.1
      by_cases hb : p+3=n
      · right; left
        rw [show n-3=p by omega,show 2*n-2=n+(p+1) by omega]
        exact ⟨rfl,hp,h₃⟩
      refine Or.inr (Or.inr ⟨hp,by omega,by omega,?_,
        (practical_iff _ h₁.1).mp h₁,(practical_iff _ h₃.1).mp h₃⟩)
      by_cases hs : n%4=(p+1)%4
      · exact Or.inl hs
      have ha := practical_six h₁ (by omega) (by omega)
      have hb' := practical_six h₃ (by omega) (by omega)
      omega
  · rintro (⟨rfl,h⟩ | ⟨rfl,hp,hq⟩ | ⟨hp,_,hl,_,h₁,h₂⟩)
    · exact ⟨Nat.prime_two,by omega,Or.inl h⟩
    · refine ⟨hp,by omega,Or.inr ?_⟩
      rw [show n-(n-3+1)=2 by omega,show n+(n-3+1)=2*n-2 by omega]
      exact ⟨by simpa using (two_power 0).1,hq⟩
    · exact ⟨hp,by omega,Or.inr ⟨(practical_iff _ (by omega)).mpr h₁,
        (practical_iff _ (by omega)).mpr h₂⟩⟩

open scoped Classical

/-- Remove the two boundary indices, each counted once when available. -/
lemma tally (n b : ℕ) (A B : Prop) (R : ℕ → Prop)
    [Decidable A] [Decidable B] [DecidablePred R] (hb : 2 < b) (hbn : b<n)
    (hr : ∀ p, R p → 2<p ∧ p<b)
    (he : ∀ p, P n p ↔ (p=2 ∧ A) ∨ (p=b ∧ B) ∨ R p) :
    a n = (if A then 1 else 0) + (if B then 1 else 0) +
      ((range n).filter R).card := by
  have heq : {p | P n p} = ↑((range n).filter (P n)) := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2.1,h⟩,fun h => h.2⟩
  rw [a,heq,Set.ncard_coe_finset,card_filter,card_filter]
  have hsum (j : ℕ) (hj : j<n) (C : Prop) [Decidable C] :
      (∑ p ∈ range n, if p=j ∧ C then 1 else 0) = (if C then 1 else 0 : ℕ) := by
    by_cases hc : C <;> simp [hc,hj]
  rw [← hsum 2 (by omega) A,← hsum b hbn B,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have hh := he p
  by_cases hp : R p
  · obtain ⟨hl,hu⟩ := hr p hp
    have hP := hh.mpr (Or.inr (Or.inr hp))
    simp [hp,hP,hl.ne',hu.ne]
  · by_cases h : p=2
    · subst p
      simp [hh,hp,show 2≠b by omega]
    · simp [hh,h,hp]

theorem odd_formula (n : ℕ) (hn : 6<n) (he : n%2=1) :
    a n = (if (Practical (n-3) ∧ Practical (n+3)) then 1 else 0) +
      (if ((n-4).Prime ∧ (2*n-3).Prime) then 1 else 0) +
      ((range n).filter fun p => (p.Prime ∧ 2 < p ∧ p+4 < n ∧
      (3 ∣ p+1 ↔ ¬3 ∣ n) ∧ (n-(p+1)).Prime ∧ (n+(p+1)).Prime)).card := by
  refine tally n (n-4) _ _ _ (by omega) (by omega) ?_ (fun p => odd_index n p hn he)
  intro p hp
  have := hp.2.1
  have := hp.2.2.1
  omega

theorem even_formula (n : ℕ) (hn : 6<n) (he : n%2=0) :
    a n = (if ((n-3).Prime ∧ (n+3).Prime) then 1 else 0) +
      (if ((n-3).Prime ∧ Practical (2*n-2)) then 1 else 0) +
      ((range n).filter fun p => (p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (n%4=(p+1)%4 ∨ (3 ∣ n ∧ 3 ∣ p+1)) ∧
      (∀ a b : ℕ, n-(p+1) = a*b → a^2 < n-(p+1) → (b.Prime ∨ a^3 < n-(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, n+(p+1) = a*b → a^2 < n+(p+1) → (b.Prime ∨ a^3 < n+(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))).card := by
  refine tally n (n-3) _ _ _ (by omega) (by omega) ?_ (fun p => even_index n p hn he)
  intro p hp
  have := hp.2.1
  have := hp.2.2.1
  omega


/-- The interior prime triples after removing both exceptional terms. -/
def H1 : Prop :=
  ∀ n : ℕ, 6<n → n%2=1 →
    ¬ (Practical (n-3) ∧ Practical (n+3)) → ¬ ((n-4).Prime ∧ (2*n-3).Prime) →
    ∃ p : ℕ, (p.Prime ∧ 2 < p ∧ p+4 < n ∧
      (3 ∣ p+1 ↔ ¬3 ∣ n) ∧ (n-(p+1)).Prime ∧ (n+(p+1)).Prime)

/-- The interior practical pairs outside the large-divisor cover. -/
def H2 : Prop :=
  ∀ n : ℕ, 6<n → n%2=0 →
    ¬ ((n-3).Prime ∧ (n+3).Prime) → ¬ ((n-3).Prime ∧ Practical (2*n-2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p+1<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p+1) ∧ n-(p+1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p+1) ∧ n+(p+1) ≤ 8*D^2)) →
    ∃ p : ℕ, (p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (n%4=(p+1)%4 ∨ (3 ∣ n ∧ 3 ∣ p+1)) ∧
      (∀ a b : ℕ, n-(p+1) = a*b → a^2 < n-(p+1) → (b.Prime ∨ a^3 < n-(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, n+(p+1) = a*b → a^2 < n+(p+1) → (b.Prime ∨ a^3 < n+(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))

theorem main : H1 → H2 → OMA.R_oeis_a261653_R1.H1 := by
  intro h₁ h₂ n hn
  by_cases he : n%2=0
  · by_cases hc : (∃ p : ℕ, p.Prime ∧ p+1<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p+1) ∧ n-(p+1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p+1) ∧ n+(p+1) ≤ 8*D^2))
    · obtain ⟨p,hp,hl,hleft,hright⟩ := hc
      apply (positive _).mpr
      refine ⟨p,hp,by omega,Or.inr ?_⟩
      rw [Nat.sub_sub,add_assoc]
      exact ⟨by_factor (by omega) hleft,by_factor (by omega) hright⟩
    rw [even_formula n hn he]
    by_cases h : ((n-3).Prime ∧ (n+3).Prime)
    · rw [if_pos h]; omega
    by_cases ht : ((n-3).Prime ∧ Practical (2*n-2))
    · rw [if_pos ht]; omega
    obtain ⟨p,hp⟩ := h₂ n hn he h ht hc
    have hl := hp.2.2.1
    rw [if_neg h,if_neg ht,zero_add,zero_add]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩⟩
  · have ho : n%2=1 := by omega
    rw [odd_formula n hn ho]
    by_cases h : (Practical (n-3) ∧ Practical (n+3))
    · rw [if_pos h]; omega
    by_cases ht : ((n-4).Prime ∧ (2*n-3).Prime)
    · rw [if_pos ht]; omega
    obtain ⟨p,hp⟩ := h₁ n hn ho h ht
    have hl := hp.2.2.1
    rw [if_neg h,if_neg ht,zero_add,zero_add]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩⟩

theorem converse (h : OMA.R_oeis_a261653_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn ho ha hb
    obtain ⟨p,hp⟩ := (positive n).mp (h n hn)
    exact ⟨p,(((odd_index n p hn ho).mp hp).resolve_left
      (fun hu => ha hu.2)).resolve_left (fun hu => hb hu.2)⟩
  · intro n hn he ha hb _
    obtain ⟨p,hp⟩ := (positive n).mp (h n hn)
    exact ⟨p,(((even_index n p hn he).mp hp).resolve_left
      (fun hu => ha hu.2)).resolve_left (fun hu => hb hu.2)⟩

end OMA.R_oeis_a261653_R1_H1_R1
