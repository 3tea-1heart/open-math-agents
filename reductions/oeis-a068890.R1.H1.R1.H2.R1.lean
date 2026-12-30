import OMAReductions.R_oeis_a068890_R1_H1_R1
import Mathlib

/- Rebasing preserves every digit. PR #171390's residues also exclude
exponent 25 by inspecting the next place. Each remaining prime tower
needs only one missing level above the cutoff. -/
namespace OMA.R_oeis_a068890_R1_H1_R1_H2_R1
open OMA.S_oeis_a068890

private theorem block25 (m : ℕ) (hm : 2 ≤ m) (he : Even m)
    (hr : m^25 % 200 = 16 ∨ m^25 % 200 = 32 ∨ m^25 % 200 = 56 ∨
      m^25 % 200 = 72 ∨ m^25 % 200 = 96)
    (ha : DigitsAlternateParity (m^25)) : False := by
  have test : ∀ i ∈ List.range 125, i^25 % 125 ∈ ([0,1,57,68,124] : List ℕ) := by
    decide +kernel
  have rem := test (m%125) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [← Nat.pow_mod] at rem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rem
  have div16 : 16 ∣ m^25 := by
    have h : 2 ∣ m := even_iff_two_dvd.mp he
    exact dvd_trans (show 2^4 ∣ m^4 from pow_dvd_pow_of_dvd h 4)
      (pow_dvd_pow m (by decide : 4 ≤ 25))
  have size : 1000 ≤ m^25 := le_trans (by decide : 1000 ≤ (2:ℕ)^25)
    (Nat.pow_le_pow_left hm 25)
  generalize m^25 = x at hr ha rem div16 size
  have tail : x % 2000 = 432 := by omega
  have dig : DigitsAlternateParity (x/10) := by
    intro l r a b eq
    apply ha (x%10 :: l) r a b
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < x),eq]
    rfl
  have adj := (OMA.R_oeis_a068890_R1_H1_R1.last_three_digits_alt (x := x/10)
    (by omega) dig).2
  omega

def H1 : Prop :=
  Set.Finite {p : ℕ | Nat.Prime p ∧ p ∈ {n : ℕ | 7 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
    DigitsAlternateParity (m ^ n)}}

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → p ≠ 5 →
    ∃ j : ℕ, 7 ≤ p^j ∧ p^j ∉ {n : ℕ | 7 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
    DigitsAlternateParity (m ^ n)}

theorem main : H1 → H2 → OMA.R_oeis_a068890_R1_H1_R1.H2 := by
  classical
  intro primes towers
  let E : Set ℕ := {n : ℕ | 7 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
    DigitsAlternateParity (m ^ n)}
  change E.Finite
  change Set.Finite {p : ℕ | Nat.Prime p ∧ p ∈ E} at primes
  have down {n d : ℕ} (hn : n ∈ E) (hd : 7 ≤ d) (dvd : d ∣ n) : d ∈ E := by
    obtain ⟨q,rfl⟩ := dvd
    obtain ⟨large,odd,m,hm,he,ht,hr,ha⟩ := hn
    have pos : q ≠ 0 := by intro h; simp [h] at large
    have od : Odd d := by
      by_contra h
      have ev : Even d := Nat.not_odd_iff_even.mp h
      exact (Nat.not_even_iff_odd.mpr odd) (ev.mul_right q)
    have ev : Even (m^q) := even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp he) (dvd_pow_self m pos))
    have nt : ¬ 10 ∣ m^q := by
      intro ten
      have h5 : 5 ∣ m := (by decide : Nat.Prime 5).dvd_of_dvd_pow
        (dvd_trans (by decide : 5 ∣ 10) ten)
      have h2 : 2 ∣ m := even_iff_two_dvd.mp he
      exact ht (by omega)
    refine ⟨hd,od,m^q,hm.trans (Nat.le_self_pow pos m),ev,nt,?_⟩
    rw [← pow_mul, Nat.mul_comm q d]
    exact ⟨hr,ha⟩
  have cut : ∀ p : ℕ, ∃ j : ℕ, ∀ n ∈ E, n.factorization p ≤ j := by
    intro p
    by_cases pp : p.Prime
    · by_cases op : Odd p
      · obtain ⟨j,large,missing⟩ : ∃ j : ℕ, 7 ≤ p^j ∧ p^j ∉ E := by
          by_cases five : p = 5
          · subst p
            refine ⟨2,by decide,?_⟩
            change 25 ∉ E
            rintro ⟨_,_,m,hm,he,_,hr,ha⟩
            exact block25 m hm he hr ha
          exact towers p pp op five
        refine ⟨j,?_⟩
        intro n hn
        have nz : n ≠ 0 := by have h : 7 ≤ n := hn.1; omega
        by_contra! gt
        exact missing (down hn large ((pp.pow_dvd_iff_le_factorization nz).mpr gt.le))
      refine ⟨0,?_⟩
      intro n hn
      have nz : n ≠ 0 := by have h : 7 ≤ n := hn.1; omega
      by_contra! gt
      have dv : p ∣ n := by
        simpa using (pp.pow_dvd_iff_le_factorization nz).mpr (show 1 ≤ n.factorization p by omega)
      obtain ⟨q,eq⟩ := dv
      have ev : Even n := eq.symm ▸ (Nat.not_odd_iff_even.mp op).mul_right q
      exact (Nat.not_even_iff_odd.mpr hn.2.1) ev
    exact ⟨0, fun n _ => by simp [Nat.factorization_eq_zero_of_not_prime n pp]⟩
  choose cutoff hc using cut
  let S := ((Set.finite_Iio (7:ℕ)).union primes).toFinset
  let upper := ∏ p ∈ S, (p+1) ^ cutoff p
  apply (Set.finite_Iic upper).subset
  intro n hn
  have nz : n ≠ 0 := by have h : 7 ≤ n := hn.1; omega
  have sub : n.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    simp only [S,Set.Finite.mem_toFinset,Set.mem_union,Set.mem_Iio,Set.mem_ofPred_eq]
    exact or_iff_not_imp_left.mpr fun h => ⟨pp,down hn (le_of_not_gt h) dv⟩
  change n ≤ upper
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization nz
    _ = ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_subset sub
      intro p _ hp
      have h : n.factorization p = 0 := by
        by_cases pp : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd
            (fun dv => hp (Nat.mem_primeFactors.mpr ⟨pp,dv,nz⟩))
        exact Nat.factorization_eq_zero_of_not_prime n pp
      simp [h]
    _ ≤ upper := by
      unfold upper
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) (hc p n hn))

end OMA.R_oeis_a068890_R1_H1_R1_H2_R1
