import OMAReductions.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249715
-- Credit: @TheBeems
namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a269304 Function

private theorem factor_dvd (a : ℕ) (ha : 1 < a) : max 1 (a.primeFactors.sup id) ∣ a := by
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup a.primeFactors
    (Nat.nonempty_primeFactors.mpr ha) id
  change a.primeFactors.sup id = u at heq
  have hup := Nat.prime_of_mem_primeFactors hu
  simpa only [heq, max_eq_right hup.one_le] using Nat.dvd_of_mem_primeFactors hu

private theorem quadratic (q r l w h u : ℤ)
    (hh : 0 < h) (hu : 0 < u) (hq : 0 < q)
    (hr : r = q+12*h) (hl : 11*l=12*q-131)
    (hw : w = l-12*u) (hn : r*w=(q+1)*l+1) :
    ∃ d : ℤ, 0 < d ∧ d*r + 10 = 144*h*h + 119*h ∧ q < (12*h+5)^2 := by
  let d := 12*h-1-11*u
  have he : (12*h-1)*l = 12*r*u+1 := by rw [hw] at hn; rw [hr] at hn ⊢; linear_combination hn
  have hs : d*q = 131*h+132*h*u-10 := by
    have hs12 : 12*(d*q-(131*h+132*h*u-10))=0 := by
      dsimp [d]
      rw [hr] at he
      linear_combination 11*he - (12*h-1)*hl
    rcases mul_eq_zero.mp hs12 with hzero | hzero
    · norm_num at hzero
    · exact sub_eq_zero.mp hzero
  have hpos : 0 < d := by
    have hh1 : 1 ≤ h := by omega
    have hu1 : 1 ≤ u := by omega
    have hhu : 1 ≤ h*u := by nlinarith
    have hdq : 0 < d*q := by linarith
    exact pos_of_mul_pos_left hdq (le_of_lt hq)
  have hd1 : 1 ≤ d := by omega
  have hd : d*r + 10 = 144*h*h + 119*h := by
    rw [hr]
    dsimp [d] at hs ⊢
    linear_combination hs
  have hrr : 0 < r := by linarith
  have hdr : r ≤ d*r := by nlinarith
  refine ⟨d,hpos,hd,?_⟩
  nlinarith

/-- A nonincreasing next greatest prime factor in the composite gap-twelve progression. -/
def H1 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let r := max 1 ((step (step n)).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    (∃ t : ℕ, 0 < t ∧ p = 132*t+97 ∧ q = 132*t+109 ∧ n/p = 144*t+119 ∧
      ¬ (144*t+107).Prime) →
    r % 12 = 1 → r ≤ q →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- An upward continuation admits a positive divisor of an explicit quadratic; small gaps cannot occur. -/
def H2 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let r := max 1 ((step (step n)).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    (∃ t : ℕ, 0 < t ∧ p = 132*t+97 ∧ q = 132*t+109 ∧ n/p = 144*t+119 ∧
      ¬ (144*t+107).Prime) →
    r % 12 = 1 →
    (∃ h d : ℤ, 0 < h ∧ 0 < d ∧ (r : ℤ) = (q : ℤ) + 12*h ∧
      d*r + 10 = 144*h*h + 119*h ∧ (q : ℤ) < (12*h+5)^2) →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low high n
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let r := max 1 ((step (step n)).primeFactors.sup id)
  change n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    (∃ t : ℕ, 0 < t ∧ p=132*t+97 ∧ q=132*t+109 ∧ n/p=144*t+119 ∧
      ¬ (144*t+107).Prime) → _
  intro hn hp hq hcomp ht
  by_cases hr : r % 12 = 1
  · by_cases hle : r ≤ q
    · exact low n hn hp hq hcomp ht hr hle
    · apply high n hn hp hq hcomp ht hr
      obtain ⟨t, htpos, hpform, hqform, hkform, htcomp⟩ := ht
      let l := 144*t+107
      let w := step (step n) / r
      have hnpos : 1 < n := by omega
      have hpdiv : p ∣ n := factor_dvd n hnpos
      have hnprod : p*(n/p) = n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hpdiv
      have hs : step n = n+n/p+1 := rfl
      have hnext : step n = q*l := by
        calc
          step n = n+n/p+1 := hs
          _ = p*(n/p)+n/p+1 := by rw [hnprod]
          _ = q*l := by rw [hkform,hpform,hqform]; dsimp [l]; ring
      have hqpos : 0 < q := by omega
      have hldiv : step n / q = l := by rw [hnext]; simp [Nat.mul_comm, Nat.ne_of_gt hqpos]
      have hs2 : step (step n) = step n + step n/q+1 := rfl
      have hnext2 : step (step n) = (q+1)*l+1 := by rw [hs2, hldiv, hnext]; ring
      have hn2 : 1 < step (step n) := by rw [hnext2]; dsimp [l]; nlinarith
      have hrdiv : r ∣ step (step n) := factor_dvd _ hn2
      have hprod : r*w = step (step n) := by dsimp [w]; simpa [Nat.mul_comm] using Nat.div_mul_cancel hrdiv
      have heq : r*w = (q+1)*l+1 := hprod.trans hnext2
      have hlt : q < r := by omega
      have ⟨h, hh, hre⟩ : ∃ h : ℕ, 0<h ∧ r=q+12*h := by
        refine ⟨(r-q)/12,?_,?_⟩ <;> omega
      have hlpos : 0 < l := by dsimp [l]; omega
      have hwl : w<l := by
        by_contra! hb
        have hwle : r*l≤r*w := Nat.mul_le_mul_left r hb
        have hhr : (q+12)*l ≤ r*l := Nat.mul_le_mul_right l (by omega)
        nlinarith
      have hlmod : l % 12 = 11 := by dsimp [l]; omega
      have hmod := congrArg (fun a : ℕ => a%12) heq
      have hrwmod : (r*w)%12 = w%12 := by
        rw [Nat.mul_mod, hr]
        simp
      have hq1mod : (q+1)%12=2 := by omega
      have hrightmod : (((q+1)*l+1)%12)=11 := by
        rw [Nat.add_mod, Nat.mul_mod, hq1mod, hlmod]
      have hwmod : w%12=11 := by rw [hrwmod,hrightmod] at hmod; exact hmod
      have ⟨u, hu, hwe⟩ : ∃ u : ℕ, 0<u ∧ l=w+12*u := by
        refine ⟨(l-w)/12,?_,?_⟩ <;> omega
      have hli : 11*(l:ℤ)=12*(q:ℤ)-131 := by simp [l,hqform]; ring
      have hwi : (w:ℤ)=(l:ℤ)-12*(u:ℤ) := by
        have hi : (l:ℤ)=(w:ℤ)+12*(u:ℤ) := by exact_mod_cast hwe
        omega
      obtain ⟨d,hd,he,hbound⟩ := quadratic q r l w h u (by exact_mod_cast hh)
        (by exact_mod_cast hu) (by exact_mod_cast hqpos) (by exact_mod_cast hre)
        hli hwi (by exact_mod_cast heq)
      exact ⟨h,d,by exact_mod_cast hh,hd,by exact_mod_cast hre,he,hbound⟩
  · exact ⟨2, by simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hr⟩
end OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
