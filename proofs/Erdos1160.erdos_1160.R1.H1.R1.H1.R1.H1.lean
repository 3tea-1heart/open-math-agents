import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H1_R1
import Mathlib

/-!
For an odd order below 105, take its largest prime divisor p. The Sylow
count d is odd, congruent to one modulo p, and p*d is at most the order.
For p at least seven this leaves only d = 1. For p = 5 the only alternative
is 11, contradicting maximality. For p = 3 each prime factor of d would be 3.
Pass to the quotient by the resulting normal Sylow subgroup and induct.
-/

-- Credit: @qwe75983 with OpenAI Codex

private lemma odd_factor {n d : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd d := by
  rw [Nat.odd_iff] at *
  by_contra h
  have : 2 ∣ d := by omega
  have := this.trans hd
  omega

private lemma count_one {n p d : ℕ} (small : n < 105) (odd : Odd n)
    (prime : p.Prime) (div : p ∣ n)
    (largest : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p)
    (hd : d ∣ n) (bound : p * d ≤ n) (rem : d ≡ 1 [MOD p]) : d = 1 := by
  have hp := odd_factor odd div
  have hodd := odd_factor odd hd
  rw [Nat.odd_iff] at hp hodd
  have hp2 := prime.two_le
  have hd1 : 1 ≤ d := by omega
  by_cases h3 : p = 3
  · subst p
    by_contra ne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd ne
    have hqn := hqd.trans hd
    have hq3 := largest q hq hqn
    have hq2 := hq.two_le
    have hqo := odd_factor odd hqn
    rw [Nat.odd_iff] at hqo
    have eq : q = 3 := by omega
    subst q
    change d % 3 = 1 % 3 at rem
    omega
  by_cases h5 : p = 5
  · subst p
    change d % 5 = 1 % 5 at rem
    by_contra ne
    have eq : d = 11 := by omega
    subst d
    have := largest 11 (by decide) hd
    omega
  by_contra ne
  have hp7 : 7 ≤ p := by omega
  have hd15 : 15 ≤ d := by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hd1).mp rem.symm
    have h2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    have := Nat.mul_le_mul hp7 h2
    omega
  have := Nat.mul_le_mul hp7 hd15
  omega

private theorem small_solvable (n : ℕ) (small : n < 105) (odd : Odd n)
    (G : Type) [Group G] [Finite G] (hc : Nat.card G = n) : Group.IsSolvable G := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases h1 : n = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (hc.trans h1)).1
      exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
    have hn : n ≠ 0 := by obtain ⟨z, hz⟩ := odd; omega
    have nonempty : n.primeFactors.Nonempty := by
      obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd h1
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩⟩
    let p := n.primeFactors.max' nonempty
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp (n.primeFactors.max'_mem nonempty)
    have hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p :=
      fun q hq hqn => Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩)
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := Classical.choice inferInstance
    let N := P.toSubgroup
    have hP : p ∣ Nat.card N := P.dvd_card_of_dvd_card (hc.symm ▸ hpn)
    have prod : Nat.card N * N.index = n := N.card_mul_index.trans hc
    have hidx : N.index ∣ n := hc ▸ N.index_dvd_card
    have hd : Nat.card (Sylow p G) ∣ N.index := P.card_dvd_index
    have hle : p ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos hP
    have hi : 0 < N.index := by rw [N.index_eq_card]; exact Nat.card_pos
    have hbound := Nat.mul_le_mul hle (Nat.le_of_dvd hi hd)
    have hcount := count_one small odd hp hpn hmax (hd.trans hidx)
      (hbound.trans_eq prod) (card_sylow_modEq_one p G)
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcount).1
    have : N.Normal := P.normal_of_subsingleton
    apply (Group.isSolvable_iff_subgroup_quotient N).mpr
    constructor
    · have : Group.IsNilpotent N := P.isPGroup'.isNilpotent
      infer_instance
    · have hlt : N.index < n := by
        have := Nat.mul_le_mul_right N.index (hp.two_le.trans hle)
        omega
      exact ih N.index hlt (hlt.trans small) (odd_factor odd hidx) (G ⧸ N) N.index_eq_card.symm

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H1_R1.H1 := by
  intro G small odd
  exact small_solvable (Nat.card G) (by omega) odd G rfl
