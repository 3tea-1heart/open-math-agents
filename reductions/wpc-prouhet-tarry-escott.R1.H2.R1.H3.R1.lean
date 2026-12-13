import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1

/-!
# Reduction of Prouhet–Tarry–Escott (Odd Degrees `k = 2m + 1 ≥ 13`)

Reduces the symmetric odd-degree PTE problem (`m ≥ 6`) from integer multisets to rational
multisets by unconditionally proving denominator clearing (`clear_denominators`), and splits
the smallest open odd degree `m = 6` (`k = 13`, `H1`) from higher odd degrees `7 ≤ m` (`H2`).
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H3_R1

private def scaleInt (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private lemma cast_scaleInt {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((scaleInt D q : ℤ) : ℚ) = (D : ℚ) * q := by
  unfold scaleInt
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) = q * (q.den : ℚ) :=
    calc (q.num : ℚ)
        = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) := (div_mul_cancel₀ _ hden_ne).symm
      _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]
  have h2 : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Int.cast_mul, Int.cast_natCast, h1, mul_assoc, h2, mul_comm]

private lemma sum_map_pow_cast {D : ℕ} {S : Multiset ℚ} (hS : ∀ q ∈ S, q.den ∣ D) (e : ℕ) :
    (((S.map (scaleInt D)).map (fun x : ℤ => x ^ e)).sum : ℚ) =
      (D : ℚ) ^ e * (S.map (fun q : ℚ => q ^ e)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons q S ih =>
    have hq : q.den ∣ D := hS q (Multiset.mem_cons_self q S)
    have hS' : ∀ r ∈ S, r.den ∣ D := fun r hr => hS r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, Int.cast_pow]
    rw [ih hS', cast_scaleInt hq, mul_pow, mul_add]

private lemma clear_denominators {m : ℕ} {A₀ B₀ : Multiset ℚ}
    (hcardA : A₀.card = m + 1) (hcardB : B₀.card = m + 1)
    (hposA : ∀ a ∈ A₀, (0 : ℚ) < a) (hposB : ∀ b ∈ B₀, (0 : ℚ) < b)
    (hdisj : Disjoint A₀ B₀)
    (heven : ∀ j ∈ Finset.range m,
      (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum) :
    ∃ A₁ B₁ : Multiset ℤ,
      A₁.card = m + 1 ∧ B₁.card = m + 1 ∧
      (∀ a ∈ A₁, 0 < a) ∧ (∀ b ∈ B₁, 0 < b) ∧ Disjoint A₁ B₁ ∧
      ∀ j ∈ Finset.range m,
        (A₁.map (fun a => a ^ (2 * j + 2))).sum = (B₁.map (fun b => b ^ (2 * j + 2))).sum := by
  let D : ℕ := ((A₀ + B₀).map (fun q : ℚ => q.den)).prod
  have hD_pos : 0 < D := by
    apply Multiset.prod_pos
    intro d hd
    rw [Multiset.mem_map] at hd
    obtain ⟨q, _, rfl⟩ := hd
    exact q.den_pos
  have hD_posQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
  have hD_neQ : (D : ℚ) ≠ 0 := ne_of_gt hD_posQ
  have hdvdA : ∀ a ∈ A₀, a.den ∣ D := fun a ha =>
    Multiset.dvd_prod (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl ha)))
  have hdvdB : ∀ b ∈ B₀, b.den ∣ D := fun b hb =>
    Multiset.dvd_prod (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr hb)))
  refine ⟨A₀.map (scaleInt D), B₀.map (scaleInt D), by simp [hcardA], by simp [hcardB], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hq : (0 : ℚ) < ((scaleInt D a : ℤ) : ℚ) := by
      rw [cast_scaleInt (hdvdA a ha)]
      exact mul_pos hD_posQ (hposA a ha)
    exact Int.cast_pos.mp hq
  · intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    have hq : (0 : ℚ) < ((scaleInt D b : ℤ) : ℚ) := by
      rw [cast_scaleInt (hdvdB b hb)]
      exact mul_pos hD_posQ (hposB b hb)
    exact Int.cast_pos.mp hq
  · rw [Multiset.disjoint_left]
    intro z hzA hzB
    rw [Multiset.mem_map] at hzA hzB
    obtain ⟨a, ha, rfl⟩ := hzA
    obtain ⟨b, hb, hba⟩ := hzB
    have hEqQ : (D : ℚ) * b = (D : ℚ) * a := by
      rw [← cast_scaleInt (hdvdB b hb), ← cast_scaleInt (hdvdA a ha), hba]
    have hab : b = a := mul_left_cancel₀ hD_neQ hEqQ
    exact Multiset.disjoint_left.mp hdisj ha (hab ▸ hb)
  · intro j hj
    apply Int.cast_injective (α := ℚ)
    rw [sum_map_pow_cast hdvdA (2 * j + 2), sum_map_pow_cast hdvdB (2 * j + 2), heven j hj]

/-- Smallest open odd degree `m = 6` (`k = 13`) over positive rational multisets. -/
def H1 : Prop :=
  ∃ A₀ B₀ : Multiset ℚ,
    A₀.card = 7 ∧ B₀.card = 7 ∧
    (∀ a ∈ A₀, (0 : ℚ) < a) ∧ (∀ b ∈ B₀, (0 : ℚ) < b) ∧ Disjoint A₀ B₀ ∧
    ∀ j ∈ Finset.range 6,
      (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum

/-- Higher odd degrees `7 ≤ m` (`k = 2m + 1 ≥ 15`) over positive rational multisets. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∃ A₀ B₀ : Multiset ℚ,
    A₀.card = m + 1 ∧ B₀.card = m + 1 ∧
    (∀ a ∈ A₀, (0 : ℚ) < a) ∧ (∀ b ∈ B₀, (0 : ℚ) < b) ∧ Disjoint A₀ B₀ ∧
    ∀ j ∈ Finset.range m,
      (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1.H3 := by
  intro h6 h7 m hm
  by_cases hm6 : m = 6
  · subst hm6
    obtain ⟨A₀, B₀, hcA, hcB, hpA, hpB, hd, hs⟩ := h6
    exact clear_denominators hcA hcB hpA hpB hd hs
  · obtain ⟨A₀, B₀, hcA, hcB, hpA, hpB, hd, hs⟩ := h7 m (by omega)
    exact clear_denominators hcA hcB hpA hpB hd hs

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H3_R1
