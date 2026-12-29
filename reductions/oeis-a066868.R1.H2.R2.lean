import OMAReductions.R_oeis_a066868_R1

-- Reduction oeis-a066868.R1.H2.R2 of step oeis-a066868.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a066868_R1_H2_R2

open Finset ArithmeticFunction OMA.S_oeis_a066868
open scoped Classical

/- Use the distinct values of the translated partial sums, discarding
multiples of 3. H1 asks for mass in the support of the von Mangoldt function
on a subsequence of scales. H2 bounds the signed sum with the nonprincipal
character modulo 3 from above. Both are open estimates. -/

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → ∀ M₀ : ℕ, ∃ M : ℕ, M₀ < M ∧
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    5 * Chebyshev.psi M < ∑ x ∈ A, vonMangoldt x

def H2 : Prop :=
  ∀ n : ℕ, 60 < n → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M →
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    (∑ x ∈ A, if x%3 = 2 then -vonMangoldt x else vonMangoldt x) ≤ Chebyshev.psi M

/- A composite prime power in the class 2 mod 3 has exponent 4j+3 or 4j+5.
In each family charge its log p to the power p^(j+1) up to M. -/
theorem powers195 (M : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, x ≤ M^3 ∧ x%3=2 ∧ ¬x.Prime) :
    ∑ i ∈ S, vonMangoldt i ≤ 2 * Chebyshev.psi M := by
  let T := M.primesLE.sigma fun p => range (p.log M)
  let f (c : ℕ) (z : Σ _ : ℕ, ℕ) := z.1 ^ (4*z.2+c)
  have bd (c : ℕ) (hc : 0 < c) : ∑ x ∈ T.image (f c), vonMangoldt x ≤ Chebyshev.psi M := by
    refine le_trans (sum_image_le_of_nonneg fun _ _ => vonMangoldt_nonneg) ?_
    unfold T
    rw [sum_sigma,Chebyshev.psi_eq_sum_mul_log_prime]
    refine le_of_eq (sum_congr rfl fun p hp => ?_)
    have pr := (Nat.mem_primesLE.mp hp).2
    calc
      _ = ∑ _j ∈ range (p.log M), Real.log p := by
        refine sum_congr rfl fun j _ => ?_
        change vonMangoldt (p ^ (4*j+c)) = _
        rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime pr]
      _ = _ := by simp
  have sub : S.filter IsPrimePow ⊆ T.image (f 3) ∪ T.image (f 5) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨le,mod,comp⟩ := h x hx
    obtain ⟨p,e,pr,pe,rfl⟩ := (isPrimePow_nat_iff x).mp hp
    have ne : e ≠ 1 := by rintro rfl; simp [pr] at comp
    have odd : e%2 ≠ 0 := by
      intro even
      let a := p^(e/2)
      have sq : p^e = a*a := by
        change p^e = p^(e/2)*p^(e/2)
        rw [← pow_add,show e/2+e/2=e by omega]
      rw [sq,Nat.mul_mod] at mod
      rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with ha | ha | ha <;>
        rw [ha] at mod <;> contradiction
    let j := (e-3)/4
    have lo : 3*(j+1) ≤ e := by unfold j; omega
    have small : p^(j+1) ≤ M := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      rw [← pow_mul,Nat.mul_comm (j+1) 3]
      exact (Nat.pow_le_pow_right pr.pos lo).trans le
    have pl : p ≤ M := (by simpa using
      (Nat.pow_le_pow_right pr.pos (show 1 ≤ j+1 by omega) : p^1 ≤ p^(j+1)) :
        p ≤ p^(j+1)).trans small
    have mem : (⟨p,j⟩ : Σ _ : ℕ, ℕ) ∈ T := mem_sigma.mpr
      ⟨Nat.mem_primesLE.mpr ⟨pl,pr⟩,mem_range.mpr (Nat.le_log_of_pow_le pr.one_lt small)⟩
    rcases (show 4*j+3=e ∨ 4*j+5=e by unfold j; omega) with a|a
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem,by simp [f,a]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem,by simp [f,a]⟩)
  have eq : ∑ x ∈ S.filter IsPrimePow, vonMangoldt x = ∑ x ∈ S, vonMangoldt x :=
    sum_subset (filter_subset _ _) fun x hx hnx => vonMangoldt_eq_zero_iff.mpr fun hpp =>
      hnx (mem_filter.mpr ⟨hx,hpp⟩)
  rw [← eq,two_mul]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  have nonneg : 0 ≤ ∑ x ∈ T.image (f 3) ∩ T.image (f 5), vonMangoldt x :=
    sum_nonneg fun _ _ => vonMangoldt_nonneg
  exact (le_add_of_nonneg_right nonneg).trans
    ((sum_union_inter).le.trans (add_le_add (bd 3 (by decide)) (bd 5 (by decide))))

theorem main : H1 → H2 → OMA.R_oeis_a066868_R1.H2 := by
  intro lower twist n hn
  obtain ⟨M₀,bound⟩ := twist n hn
  obtain ⟨M,hM,large⟩ := lower n hn M₀
  let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
    ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
  have small : (∑ x ∈ A, if x%3 = 2 then -vonMangoldt x else vonMangoldt x) ≤
      Chebyshev.psi M := bound M hM
  change 5 * Chebyshev.psi M < ∑ x ∈ A, vonMangoldt x at large
  let B := A.filter fun x => x%3 = 2
  have diff : (∑ x ∈ A, vonMangoldt x) -
      (∑ x ∈ A, if x%3 = 2 then -vonMangoldt x else vonMangoldt x) =
      2 * ∑ x ∈ B, vonMangoldt x := by
    unfold B
    rw [← sum_sub_distrib,sum_filter (s := A) (fun x => x%3 = 2),mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  by_contra h
  have upper := powers195 M B (by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hr,_,k,hk,hx⟩ := mem_filter.mp ha
    exact ⟨(mem_Icc.mp hr).2,hb,fun pr => h ⟨k,hk,hx ▸ pr⟩⟩)
  linarith

end OMA.R_oeis_a066868_R1_H2_R2
