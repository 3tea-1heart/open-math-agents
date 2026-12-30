import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3
import Mathlib

/-!
# 水平三坐标的奇平方展开

对奇正整数满足 a²+3b²=n 的表示作对合，剩下 a=b 与 a=3b 两条直线。
约数和的 Artin–Schreier 恒等式改编自本题上游 R2.H2.R1.H2.R1.H2。
-/

open scoped LaurentSeries
private def SigmaEquation : Prop := by
  classical
  let S : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)
  let J : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  exact S^2 + S = J

namespace A8PP

lemma two_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma cast_odd {d : ℕ} (hd : Odd d) : (d : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, Nat.odd_iff.mp hd, Nat.cast_one]

lemma sum_odd (n : ℕ) :
    ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors.filter Odd, (d : ZMod 2) := by
  refine (Finset.sum_filter_of_ne fun d _ hd => ?_).symm
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  exact hd ((ZMod.natCast_eq_zero_iff d 2).2 (even_iff_two_dvd.mp hodd))

lemma odd_div_double (m : ℕ) : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    have hnd : ¬ 2 ∣ d := by
      have := Nat.odd_iff.mp hodd
      omega
    have hc : Nat.Coprime d 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm
    exact hc.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩

lemma card_div_parity (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (1 : ZMod 2) = if IsSquare n then 1 else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d = n)]
  have h2 : ∑ d ∈ n.divisors.filter (fun d => ¬ d * d = n), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro a _
      decide
    · intro a ha _ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      obtain ⟨⟨hd, -⟩, hne⟩ := ha
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      rw [heq] at h1
      exact h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hd, hn0⟩, hne⟩ := ha
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, ?_⟩
      intro h
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      have hq : 0 < n / a := Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [← h1, h0, mul_zero]))
      have hae : a = n / a := Nat.eq_of_mul_eq_mul_right hq (h1.trans h.symm)
      calc a * a = a * (n / a) := by rw [← hae]
        _ = n := h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 ha.1.2
  rw [h2, add_zero]
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hfil : n.divisors.filter (fun d => d * d = n) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd⟩
        rw [hr] at hd
        exact Nat.mul_self_inj.mp hd
      · intro h
        rw [h]
        exact ⟨⟨⟨r, hr⟩, hn⟩, hr.symm⟩
    rw [hfil, Finset.sum_singleton]
  · have hfil : n.divisors.filter (fun d => d * d = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d _ hd
      exact hsq ⟨d, hd.symm⟩
    rw [hfil, Finset.sum_empty]

end A8PP

open A8PP in
theorem sigmaIdentity : SigmaEquation := by
  unfold SigmaEquation
  intro S J
  have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := S)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
  have hsq : S ^ 2 = S.expand 2 (by decide) :=
    (show S.expand 2 (by decide) = S ^ 2 from sq).symm
  rw [hsq]
  ext n
  rw [map_add, PowerSeries.coeff_expand]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have hdiv : 2 ∣ m + m := ⟨m, by ring⟩
    rw [if_pos hdiv, show (m + m) / 2 = m by omega]
    have hS : PowerSeries.coeff (m + m) S = PowerSeries.coeff m S := by
      simp only [S, PowerSeries.coeff_mk]
      rw [sum_odd, sum_odd m, show m + m = 2 * m by ring, odd_div_double]
    have hJ : PowerSeries.coeff (m + m) J = 0 := by
      simp only [J, PowerSeries.coeff_mk]
      rw [if_neg]
      rintro ⟨hodd, -⟩
      exact (Nat.not_odd_iff_even.2 ⟨m, rfl⟩) hodd
    rw [hS, hJ, two_add_self]
  · have hnd : ¬ 2 ∣ n := by
      have := Nat.odd_iff.mp hodd
      omega
    rw [if_neg hnd, zero_add]
    have hn0 : n ≠ 0 := by
      have := Nat.odd_iff.mp hodd
      omega
    simp only [S, J, PowerSeries.coeff_mk]
    have h1 : ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact cast_odd (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_divisors hd))
    rw [h1, card_div_parity n hn0]
    by_cases hs : IsSquare n <;> simp [hs, hodd]


open Finset PowerSeries

namespace QuadTheta
private abbrev F := ZMod 2
private abbrev S := PowerSeries F

private def step (p : ℕ × ℕ) : ℕ × ℕ :=
  let (a,b) := p
  if a % 4 = b % 4 then
    if a ≤ 3*b then ((3*b-a)/2, (a+b)/2) else ((a-3*b)/2, (a+b)/2)
  else
    if b ≤ a then ((a+3*b)/2, (a-b)/2) else ((a+3*b)/2, (b-a)/2)

private lemma step_odd (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    Odd (step (a,b)).1 ∧ Odd (step (a,b)).2 := by
  simp only [Nat.odd_iff, step] at *
  split_ifs <;> simp only <;> omega

private lemma step_fixed (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    step (a,b) = (a,b) ↔ a = b ∨ a = 3*b := by
  simp only [Nat.odd_iff, step] at *
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

set_option maxHeartbeats 1000000 in
private lemma step_twice (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    step (step (a,b)) = (a,b) := by
  simp only [Nat.odd_iff] at *
  simp only [step]
  split_ifs <;> simp only [Prod.mk.injEq] at * <;> omega

private lemma half_sq (k : ℕ) (hk : k % 2 = 0) : 4*(k/2)^2 = k^2 := by
  calc 4*(k/2)^2 = (2*(k/2))^2 := by ring
       _ = k^2 := by rw [show 2*(k/2) = k by omega]

private lemma step_norm (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    (step (a,b)).1^2 + 3*(step (a,b)).2^2 = a^2 + 3*b^2 := by
  simp only [Nat.odd_iff] at *
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  simp only [step]
  split_ifs with h e f <;> simp only [mul_add, show ∀ k : ℕ, 4 * (3*k) = 3 * (4*k) from
    fun k => by ring] <;> rw [half_sq _ (by omega), half_sq _ (by omega)] <;>
    (first | (zify [e]; ring1) | (zify [le_of_not_ge e]; ring1) | (zify [f]; ring1) | (zify [le_of_not_ge f]; ring1))

private def reps (n : ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun p =>
    Odd p.1 ∧ Odd p.2 ∧ p.1^2 + 3*p.2^2 = n)

private theorem reps_mem {a b n : ℕ} :
    (a,b) ∈ reps n ↔ Odd a ∧ Odd b ∧ a^2+3*b^2=n := by
  simp only [reps, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_,?_⟩,h⟩⟩ <;>
    nlinarith [h.2.2, Nat.le_self_pow (by decide : 2 ≠ 0) a, Nat.le_self_pow (by decide : 2 ≠ 0) b]

private noncomputable def T : S := by
  classical
  exact PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

private lemma coeff_T (n : ℕ) : coeff n T = 1 ↔ ∃ k : ℕ, Odd k ∧ k^2 = n := by
  classical
  simp only [T, coeff_mk]
  split_ifs with h
  · obtain ⟨ho,k,hk⟩ := h
    rw [hk] at ho
    exact iff_of_true rfl ⟨k, (Nat.odd_mul.mp ho).1, by rw [sq,hk]⟩
  · refine iff_of_false zero_ne_one ?_
    rintro ⟨k, hk, rfl⟩
    exact h ⟨hk.pow, ⟨k, sq _⟩⟩

private lemma coeff_ex (n m : ℕ) (hm : m ≠ 0) :
    coeff n (T.expand m hm) = 1 ↔ ∃ b, Odd b ∧ m*b^2=n := by
  rw [coeff_expand]
  split_ifs with h
  · rw [coeff_T]
    constructor
    · rintro ⟨b,hb,hb'⟩
      exact ⟨b,hb,by rw [hb',Nat.mul_div_cancel' h]⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b,hb,(Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)).symm⟩
  · refine iff_of_false zero_ne_one ?_
    rintro ⟨b,_,rfl⟩
    exact h (dvd_mul_right _ _)

private lemma product_count (n : ℕ) :
    coeff n (T * T.expand 3 (by decide)) = ∑ _p ∈ reps n, (1:F) := by
  classical
  rw [coeff_mul]
  symm
  let ok (p : ℕ × ℕ) := coeff p.1 T = 1 ∧ coeff p.2 (T.expand 3 (by decide)) = 1
  rw [← sum_filter_of_ne (s := antidiagonal n) (p := ok)]
  · apply sum_bij (fun p _ => (p.1^2,3*p.2^2))
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,hb,he⟩ := reps_mem.mp h
      exact mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr he,
        (coeff_T _).mpr ⟨a,ha,rfl⟩, (coeff_ex _ _ _).mpr ⟨b,hb,rfl⟩⟩
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      simp only [Prod.mk.injEq,sq] at *
      exact ⟨Nat.mul_self_inj.mp h.1, Nat.mul_self_inj.mp (by omega)⟩
    · rintro ⟨u,v⟩ h
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
      obtain ⟨a,ha,ha'⟩ := (coeff_T u).mp h2
      obtain ⟨b,hb,hb'⟩ := (coeff_ex v _ _).mp h3
      exact ⟨(a,b),reps_mem.mpr ⟨ha,hb,by rw [ha',hb'];exact Finset.HasAntidiagonal.mem_antidiagonal.mp h1⟩,
        Prod.ext ha' hb'⟩
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,hb,_⟩ := reps_mem.mp h
      dsimp
      rw [(coeff_T _).mpr ⟨a,ha,rfl⟩,(coeff_ex _ _ _).mpr ⟨b,hb,rfl⟩,one_mul]
  · intro p _ h
    exact (by decide : ∀ a b : F, a*b ≠ 0 → a=1 ∧ b=1) _ _ h

private lemma fixed_count (n m : ℕ) (hm : m ≠ 0) (c : ℕ) (hc : Odd c) (he : c^2+3=m) :
    (∑ _p ∈ (reps n).filter (fun p => p.1 = c*p.2), (1:F)) =
      coeff n (T.expand m hm) := by
  by_cases h : ∃ b, Odd b ∧ m*b^2 = n
  · rw [(coeff_ex n m hm).mpr h]
    obtain ⟨b,hb,rfl⟩ := h
    have hs : (reps (m*b^2)).filter (fun p => p.1 = c*p.2) = {(c*b,b)} := by
      ext ⟨a,d⟩
      simp only [mem_filter,reps_mem,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,_,heq⟩,rfl⟩
        have hsq : d^2 = b^2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)
          (by rw [← he] at heq ⊢; nlinarith)
        have := Nat.mul_self_inj.mp (by simpa [sq] using hsq : d*d=b*b)
        exact ⟨by rw [this],this⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨hc.mul hb,hb,by rw [← he];ring⟩,rfl⟩
    rw [hs,sum_singleton]
  · have hs : (reps n).filter (fun p => p.1 = c*p.2) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro ⟨a,b⟩ hp hd
      change a = c*b at hd
      subst a
      obtain ⟨_,hb,heq⟩ := reps_mem.mp hp
      exact h ⟨b,hb,by rw [← he,← heq];ring⟩
    rw [hs,sum_empty]
    exact ((by decide : ∀ u : F, u ≠ 1 → u = 0) _ (mt (coeff_ex n m hm).mp h)).symm

private lemma product_eq :
    T * T.expand 3 (by decide) = T.expand 4 (by decide) + T.expand 12 (by decide) := by
  ext n
  rw [product_count,map_add, ← fixed_count n 4 (by decide) 1 (by decide) (by decide),
    ← fixed_count n 12 (by decide) 3 (by decide) (by decide)]
  let A := (reps n).filter (fun p => p.1 = 1*p.2)
  let B := (reps n).filter (fun p => p.1 = 3*p.2)
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h₁ h₂
    obtain ⟨h,h₁⟩ := mem_filter.mp h₁
    obtain ⟨_,h₂⟩ := mem_filter.mp h₂
    have ho := (reps_mem.mp h).1
    simp only [Nat.odd_iff] at *
    omega
  have hf : (reps n).filter (fun p => step p = p) = A ∪ B := by
    ext ⟨a,b⟩
    by_cases h : (a,b) ∈ reps n
    · obtain ⟨ha,hb,_⟩ := reps_mem.mp h
      simp [A,B,h,step_fixed a b ha hb]
    · simp [A,B,h]
  rw [← sum_filter_add_sum_filter_not (reps n) (fun p => step p = p), hf, sum_union hd]
  apply add_eq_left.mpr
  apply sum_involution (fun p _ => step p)
  · intro _ _; decide
  · exact fun p h _ => (mem_filter.mp h).2
  · rintro ⟨a,b⟩ h
    obtain ⟨hm,hne⟩ := mem_filter.mp h
    obtain ⟨ha,hb,he⟩ := reps_mem.mp hm
    obtain ⟨hu,hv⟩ := step_odd a b ha hb
    have hstep := step_twice a b ha hb
    exact mem_filter.mpr ⟨reps_mem.mpr ⟨hu,hv,(step_norm a b ha hb).trans he⟩,
      fun e => hne (e.symm.trans hstep)⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := reps_mem.mp (mem_filter.mp h).1
    exact step_twice a b ha hb


private noncomputable def sig : S :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : F)
private noncomputable def E : S := sig + sig.expand 3 (by decide)
private noncomputable def U : S := T.expand 3 (by decide)

private theorem artin : E * (1+E) = T+U := by
  have : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap F S) 2 (by decide)
  have hs : sig^2+sig = T := sigmaIdentity
  have hx := congrArg (PowerSeries.expand 3 (by decide)) hs
  rw [map_add, map_pow] at hx
  unfold E U
  rw [mul_add, mul_one, ← sq, CharTwo.add_sq]
  rw [← hx, ← hs]
  ring

private theorem four (v : S) : v^4 = v.expand 4 (by decide) := by
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) v 2
  have h2 : iterateFrobenius F 2 2 = RingHom.id F := by
    ext x
    exact ZMod.pow_card_pow x
  rw [h2, MvPowerSeries.map_id] at h
  exact h.symm

private theorem theta_product : T*U = (T+U)^4 := by
  change T * T.expand 3 _ = (T + T.expand 3 _) ^ 4
  rw [product_eq, four, map_add, ← PowerSeries.expand_mul]

private theorem first_T : coeff 1 T = 1 := (coeff_T 1).mpr ⟨1,odd_one,by decide⟩

private theorem theta : T = E*(1+E)^3 := by
  have : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap F S) 2 (by decide)
  let A := E * (1+E)^3
  let B := E^3 * (1+E)
  have hsum : A+B = T+U := by
    rw [← artin]
    calc A+B = E*(1+E)*((1+E)^2+E^2) := by dsimp [A,B];ring
         _ = E*(1+E) := by rw [CharTwo.add_sq, add_assoc, CharTwo.add_self_eq_zero]; simp
  have hprod : A*B = T*U := by
    rw [theta_product, ← artin]
    dsimp [A,B]
    ring
  have hzero : (T-A)*(T-B) = 0 := by
    linear_combination hprod - T * hsum
  rcases mul_eq_zero.mp hzero with h | h
  · exact sub_eq_zero.mp h
  · have hE : constantCoeff E = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [E,sig]
    have hB : coeff 1 B = 0 := by
      simp [B, coeff_one_mul, coeff_one_pow, hE]
    rw [← sub_eq_zero.mp h,first_T] at hB
    exact absurd hB one_ne_zero

private theorem coord : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3.H2 := by
  have : CharP F⸨X⸩ 2 := CharP.of_ringHom_of_ne_zero (algebraMap F F⸨X⸩) 2 (by decide)
  let e : F⸨X⸩ := E
  have he : (PowerSeries.mk (fun n =>
      (∑ d ∈ n.divisors, (d : ZMod 2)) +
      (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0))) = E := by
    ext n
    simp [E,sig,coeff_expand]
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R3.H2
  rw [he]
  change (T : F⸨X⸩) = (e⁻¹-1)^3 / (1 + (e⁻¹-1))^4
  have hne : e ≠ 0 := by
    intro hz
    have he0 : E = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F) (by rw [map_zero];exact hz)
    have ht := first_T
    rw [theta,he0,zero_mul,map_zero] at ht
    exact zero_ne_one ht
  have ht : (T : F⸨X⸩) = e*(1+e)^3 := by
    rw [theta]
    simp [e]
  rw [ht, show 1 + (e⁻¹-1) = e⁻¹ by ring, CharTwo.sub_eq_add]
  field_simp

end QuadTheta

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3.H2 :=
  QuadTheta.coord
