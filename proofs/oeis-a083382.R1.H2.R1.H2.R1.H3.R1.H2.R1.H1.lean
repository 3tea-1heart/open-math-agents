import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a083382.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083382.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ p q : ℕ, 300 < p → p ≤ 600 → p.Prime → q.Prime →     (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →     ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →       q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

theorem OMA_sieve (D P : ℕ) (he : P = D.factorial) (x : ℕ) (hu : x ≤ D^2) :
    (if x ≤ D then decide x.Prime else Nat.gcd x P == 1) = true ↔ x.Prime := by
  subst P
  split
  · exact decide_eq_true_iff
  · rename_i hx
    rw [beq_iff_eq]
    change x.Coprime D.factorial ↔ x.Prime
    have h : x ≠ 1 := by
      rintro rfl
      have : D = 0 := by omega
      subst D
      norm_num at hu
    rw [Nat.coprime_factorial_iff h]
    constructor
    · intro hm
      by_contra hn
      exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hu))
        (Nat.pow_lt_pow_left hm (by decide : (2 : ℕ) ≠ 0))
    · intro hp
      rw [hp.minFac_eq]
      omega

def OMA_ok (P p : ℕ) : Bool :=
  (List.range 20).any (fun i => Nat.gcd (p + 1 + i) P == 1)

theorem OMA_all : (List.range' 301 300).all (OMA_ok 403291461126605635584000000) = true := by decide +kernel

theorem OMA_P : (403291461126605635584000000 : ℕ) = Nat.factorial 26 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p q h1 h2 _ _ hgap r _ hq
  exfalso
  have hmem : p ∈ List.range' 301 300 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hok := List.all_eq_true.mp OMA_all p hmem
  unfold OMA_ok at hok
  obtain ⟨i, hi, hg⟩ := List.any_eq_true.mp hok
  rw [List.mem_range] at hi
  have h61 : 61 ≤ max 61 (r + 3) := le_max_left _ _
  exact hgap (p + 1 + i) (by omega) (by omega)
    ((OMA_sieve 26 _ OMA_P (p + 1 + i) (by omega)).mp (by rw [if_neg (by omega)]; exact hg))

