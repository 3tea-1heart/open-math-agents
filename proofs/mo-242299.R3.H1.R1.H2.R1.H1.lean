import OMAReductions.R_mo_242299_R3_H1_R1_H2_R1
import Mathlib

/-!
A nonsquarefree index with at least three distinct prime factors is at
least 60. A nonnormal subgroup has at least two elements, so the ambient
group has order at least 120. This does not need solvability.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_mo_242299_R3_H1_R1_H2_R1_H1

private theorem large_index {n : ℕ} (ns : ¬ Squarefree n)
    (many : 2 < n.primeFactors.card) : 60 ≤ n := by
  let S := n.primeFactors
  have hS : S.Nonempty := Finset.card_pos.mp (lt_trans (by decide : 0 < 2) many)
  let p := S.min' hS
  let r := S.max' hS
  have few : ({p,r} : Finset ℕ).card < S.card := by
    have le := Finset.card_insert_le p ({r} : Finset ℕ)
    rw [Finset.card_singleton] at le
    exact lt_of_le_of_lt le many
  obtain ⟨q,hq,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have pq : p < q := lt_of_le_of_ne (Finset.min'_le _ _ hq) (Ne.symm hne.1)
  have qr : q < r := lt_of_le_of_ne (Finset.le_max' _ _ hq) hne.2
  have hp : p ∈ n.primeFactors := Finset.min'_mem S hS
  have hr : r ∈ n.primeFactors := Finset.max'_mem S hS
  obtain ⟨pp,dp,hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨rp,dr,_⟩ := Nat.mem_primeFactors.mp hr
  have cp := (Nat.coprime_primes pp qp).mpr pq.ne
  have cr := ((Nat.coprime_primes pp rp).mpr (pq.trans qr).ne).mul_left
    ((Nat.coprime_primes qp rp).mpr qr.ne)
  have dv := cr.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd dp dq) dr
  have sf : Squarefree (p*q*r) := by
    rw [Nat.squarefree_mul cr, Nat.squarefree_mul cp]
    exact ⟨⟨(Nat.prime_iff.mp pp).squarefree, (Nat.prime_iff.mp qp).squarefree⟩,
      (Nat.prime_iff.mp rp).squarefree⟩
  have h2 := pp.two_le
  have h3 : 3 ≤ q := by omega
  have nr : r ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ rp)
  have h5 : 5 ≤ r := by omega
  obtain ⟨k,hk⟩ := dv
  have nz : k ≠ 0 := by intro h; simp [h,hn] at hk
  have ne : k ≠ 1 := by
    intro h
    rw [h,mul_one] at hk
    exact ns (hk.symm ▸ sf)
  rw [hk]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h5) (by omega : 2 ≤ k)

theorem order_bound {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (bad : ¬ H.Normal) (ns : ¬ Squarefree H.index)
    (many : 2 < H.index.primeFactors.card) : 120 ≤ Nat.card G := by
  have ne : Nat.card H ≠ 1 := by
    intro h
    apply bad
    rw [Subgroup.card_eq_one.mp h]
    infer_instance
  have hp : 0 < Nat.card H := Nat.card_pos
  rw [← H.index_mul_card]
  exact Nat.mul_le_mul (large_index ns many) (by omega : 2 ≤ Nat.card H)

end OMA.P_mo_242299_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_242299_R3_H1_R1_H2_R1.H1 := by
  intro G _ _ H hcard _ h ns many
  have lb := OMA.P_mo_242299_R3_H1_R1_H2_R1_H1.order_bound h.1 ns many
  omega
