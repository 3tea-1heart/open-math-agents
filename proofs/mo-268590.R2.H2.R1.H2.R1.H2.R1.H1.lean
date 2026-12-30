import OMAReductions.R_mo_268590_R2_H2_R1_H2_R1_H2_R1

-- Step mo-268590.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-268590.R2.H2.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ N b : ℕ, 300 < N → N ≤ 600 → 2 ≤ b →     (Nat.digits (b + 3) N).length < (Nat.digits b N).length →     b < 3 * ((Nat.digits b N).length - 1) →     (Nat.digits (b + 2) N).length < (Nat.digits b N).length →     (Nat.digits b N).length ≠ 9 →     ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def OMA_dig : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, b, n => if n = 0 then [] else n % b :: OMA_dig f b (n / b)

theorem OMA_dig_eq (b : ℕ) (hb : 2 ≤ b) : ∀ f n, n < b ^ f → OMA_dig f b n = Nat.digits b n
  | 0, n, h => by
    simp at h
    subst h
    simp [OMA_dig]
  | f + 1, n, h => by
    unfold OMA_dig
    split
    · rename_i h0
      subst h0
      simp
    · rename_i h0
      rw [Nat.digits_def' (by omega) (by omega), OMA_dig_eq b hb f (n / b) ?_]
      rw [pow_succ, mul_comm] at h
      exact Nat.div_lt_of_lt_mul h

def OMA_pal (b N : ℕ) : Bool :=
  decide (2 ≤ (OMA_dig 12 b N).length) && ((OMA_dig 12 b N).reverse == OMA_dig 12 b N)

theorem OMA_all : (List.range' 301 300).all (fun N => (List.range' 2 25).all (fun b =>
    !((List.range 4).all (fun i => OMA_pal (b + i) N)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_268590_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro N b h1 h2 hb _ hlt _ _ hall
  have hb27 : b < 27 := by
    by_contra hge
    have hN : N < b ^ 2 := by nlinarith
    have := (Nat.digits_length_le_iff (by omega) N).mpr hN
    omega
  have hmem := List.all_eq_true.mp OMA_all N (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hb' := List.all_eq_true.mp hmem b (List.mem_range'_1.mpr ⟨hb, by omega⟩)
  have key : (List.range 4).all (fun i => OMA_pal (b + i) N) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    obtain ⟨hl, hr⟩ := hall i hi
    have hN : N < (b + i) ^ 12 :=
      lt_of_lt_of_le (by norm_num; omega : N < 2 ^ 12) (Nat.pow_le_pow_left (by omega) 12)
    unfold OMA_pal
    rw [OMA_dig_eq (b + i) (by omega) 12 N hN]
    simp [hl, hr]
  rw [key] at hb'
  exact absurd hb' (by decide)

