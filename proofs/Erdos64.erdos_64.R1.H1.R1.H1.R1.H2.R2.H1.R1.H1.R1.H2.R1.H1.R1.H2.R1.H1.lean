import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Source: https://www.erdosproblems.com/64
-- Credit: @PythonProgrammer77
open Subgroup MulAction

-- A proper subgroup has trivial core, so the coset action is faithful.
private theorem faithfulBound {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (h : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have hc : H.normalCore = ⊥ := (H.normalCore_normal.eq_bot_or_eq_top).resolve_right
    (fun e => h (top_unique (e ▸ H.normalCore_le)))
  have hd : H.normalCore.index ∣ H.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (toPermHom G (G ⧸ H)).range
  rwa [hc, index_bot] at hd

-- A subgroup of prescribed prime-power order rules out very small indices.
private theorem excludePower (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (p k i : ℕ) (hp : p.Prime) (hi : 1 < i)
    (he : Nat.card G = p ^ k * i) (hb : ¬ Nat.card G ∣ i.factorial) : False := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := k)
    (by rw [he]; exact dvd_mul_right _ _)
  have h : K.index = i := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, he, hK]
  exact hb (h ▸ faithfulBound K (by intro e; rw [e, index_top] at h; omega))
-- For each remaining composite, a prime divisor with a small cofactor suffices.
private theorem sieve : ∀ n ∈ List.range 101, 2 ≤ n → n % 2 = 1 → ¬ 3 ∣ n →
    n.Prime ∨ ∃ p ∈ [5,7,11,13,17,19], Nat.Prime p ∧ 1 < n/p ∧
      n = p^1 * (n/p) ∧ ¬ n ∣ (n/p).factorial := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A _ _ _ hu ho _ ht
  rcases sieve _ (List.mem_range.mpr (by omega)) Finite.one_lt_card
      (Nat.odd_iff.mp ho) ht with h | ⟨p,_,hp,hi,he,hb⟩
  · exact h
  · exact (excludePower A p 1 _ hp hi he hb).elim
