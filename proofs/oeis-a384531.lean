import OMAStatements.S_oeis_a384531
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
open Finset Nat
open OMA.S_oeis_a384531

def G (n j : ℕ) : ℕ := Nat.gcd j n * Nat.gcd (j+1) n
def F (n : ℕ) : ℕ := ∑ j ∈ range n, G n j

theorem G_mod (n j : ℕ) : G n (j % n) = G n j := by
  unfold G
  have h := mod_modEq j n
  rw [h.gcd_eq,(h.add_right 1).gcd_eq]

theorem F_mul (m k : ℕ) (h : Nat.Coprime m k) :
    F (m*k) = F m * F k := by
  unfold F
  rw [sum_mul_sum, ← sum_product']
  have hinj : Set.InjOn (fun j => (j % m, j % k)) (range (m*k) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio, Prod.mk.injEq] at hx hy hxy
    have : x ≡ y [MOD m*k] := (modEq_and_modEq_iff_modEq_mul h).1 ⟨hxy.1, hxy.2⟩
    rwa [Nat.ModEq, mod_eq_of_lt hx, mod_eq_of_lt hy] at this
  have himg : (range (m*k)).image (fun j => (j % m, j % k)) =
      range m ×ˢ range k := by
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_image, mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      simp only [mem_product, mem_range]
      have hm : 0 < m := pos_of_ne_zero (by rintro rfl; simp at hj)
      have hk : 0 < k := pos_of_ne_zero (by rintro rfl; simp at hj)
      exact ⟨mod_lt _ hm, mod_lt _ hk⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
        card_range, card_range]
  rw [← himg, sum_image hinj]
  refine sum_congr rfl fun j _ => ?_
  simp only [G_mod]
  unfold G
  rw [Nat.Coprime.gcd_mul _ h,Nat.Coprime.gcd_mul _ h]
  ring

theorem shift (n : ℕ) (g : ℕ → ℕ) (hg : g n = g 0) :
    ∑ i ∈ range n, g (i+1) = ∑ i ∈ range n, g i := by
  have := sum_range_succ g n
  rw [sum_range_succ'] at this
  omega

theorem pillai (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, Nat.gcd n i = ∑ k ∈ n.divisors, Nat.totient k * (n / k) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => Nat.gcd n i) (t := n.divisors)]
  · rw [← sum_div_divisors n]
    apply sum_congr rfl
    intro d hd
    have hdn : d ∣ n := dvd_of_mem_divisors hd
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
      ← Nat.totient_div_of_dvd (Nat.div_dvd_of_dvd hdn), Nat.div_div_self hdn hn, smul_eq_mul,
      mul_comm]
  · intro i _
    simp [Nat.mem_divisors, Nat.gcd_dvd_left, hn]

theorem pillai_pp (p e : ℕ) (hp : p.Prime) :
    ∑ j ∈ Finset.range (p^e), Nat.gcd j (p^e) = p^e + e * (p^(e-1) * (p-1)) := by
  have hpe : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [Finset.sum_congr rfl (fun j _ => Nat.gcd_comm j (p^e)), pillai _ hpe,
    divisors_prime_pow hp, sum_map, sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.totient_one, Nat.div_one, one_mul]
  rw [add_comm]; congr 1
  rw [Finset.sum_congr rfl (g := fun _ => p^(e-1)*(p-1)), Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  intro i hi
  rw [mem_range] at hi
  rw [Nat.totient_prime_pow_succ hp, Nat.pow_div (by omega) hp.pos]
  calc p ^ i * (p - 1) * p ^ (e - (i + 1)) = p ^ (i + (e - (i+1))) * (p - 1) := by ring
    _ = p ^ (e - 1) * (p - 1) := by congr 2; omega

theorem G_pp (p e j : ℕ) (hp : p.Prime) :
    G (p^e) j + 1 = Nat.gcd j (p^e) + Nat.gcd (j+1) (p^e) := by
  unfold G
  have cop (x) (h : ¬p ∣ x) : Nat.gcd x (p^e) = 1 :=
    Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr h).symm
  by_cases h : p ∣ j
  · rw [cop (j+1) (fun u => hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp u)))]
    simp
  simp [cop _ h,add_comm]

lemma primeSum (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    F (p^k) = ((2*k+1)*p - 2*k) * p^(k-1) := by
  obtain ⟨e,rfl⟩ : ∃ e, k=e+1 := ⟨k-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have h := sum_congr rfl (fun j (_ : j ∈ range (p^(e+1))) => G_pp p (e+1) j hp)
  have hs := shift (p^(e+1)) (fun j => Nat.gcd j (p^(e+1))) (by simp)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,hs,pillai_pp p _ hp,
    Nat.add_sub_cancel] at h
  unfold F
  have hle : 2*(e+1) ≤ (2*(e+1)+1)*p := by nlinarith [hp.two_le]
  have hp1 : 1 ≤ p := hp.one_lt.le
  zify [hle,hp1] at h ⊢
  rw [pow_succ] at h ⊢
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a384531.main := by
  intro n hn
  have hR : ∑ i ∈ range n, (i+1).gcd n * (i+2).gcd n = F n :=
    shift n (G n) (by rw [← G_mod n n, Nat.mod_self])
  have hF1 : F 1 = 1 := by decide
  rw [hR, multiplicative_factorization F F_mul hF1 hn.ne']
  unfold a
  rw [Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  have hpp := prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn.ne' (dvd_of_mem_primeFactors hp)
  rw [primeSum p _ hpp hk]
