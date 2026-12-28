import OMAReductions.R_oeis_a374264_R1_H1_R2

-- Credit: @ordinarybob

/-!
# Proof of `oeis-a374264.R1.H1.R2.H1`

For any `n ∈ [13, 100]` and `j : ℕ`, set `K := max (n ^ j) 2`, `d := K.factorial`, and
`c := d + 1`. Construct the binary integer `p` whose `1`-bits sit at positions
`0, d, 2*d, ..., (c*c - 1)*d`. Then for every base `b`,
`baseVal p b = ∑ t ∈ Finset.range (c * c), (b ^ d) ^ t`.

- In base `n + 1`, putting `x := (n + 1) ^ d ≥ 2`, the geometric sum factors nontrivially as
  `(∑ u ∈ range c, x ^ u) * (∑ v ∈ range c, (x ^ c) ^ v)`, so `baseVal p (n + 1)` is composite.
- For every `b ∈ [2, n]` and every prime `q ≤ n ^ j ≤ K`, both `q ∣ d` and `q - 1 ∣ d`.
  If `q ∣ b`, then `(b ^ d) ^ t ≡ 0 [MOD q]` for `t ≥ 1`, so `baseVal p b ≡ 1 [MOD q]`.
  If `q ∤ b`, then `b ^ d ≡ 1 [MOD q]` by Fermat's little theorem, so
  `baseVal p b ≡ c * c = (d + 1) * (d + 1) ≡ 1 [MOD q]`.
  In either case `q ∤ baseVal p b`.
-/

namespace OeisA374264R1H1R2H1

open OMA.S_oeis_a374264 Finset

private def block (d : ℕ) : List ℕ :=
  1 :: List.replicate (d - 1) 0

private lemma block_length (d : ℕ) (hd : 1 ≤ d) : (block d).length = d := by
  simp only [block, List.length_cons, List.length_replicate]
  omega

private lemma ofDigits_block (b d : ℕ) : Nat.ofDigits b (block d) = 1 := by
  simp [block, Nat.ofDigits_cons]

private lemma mem_block_lt_two (d : ℕ) : ∀ x ∈ block d, x < 2 := by
  intro x hx
  simp only [block, List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | ⟨_, rfl⟩ <;> omega

private def repList : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | m + 1, d => block d ++ repList m d

private lemma repList_ne_nil (m d : ℕ) : repList m d ≠ [] := by
  cases m with
  | zero => simp [repList]
  | succ m => simp [repList, block]

private lemma repList_mem_lt_two (m d : ℕ) : ∀ x ∈ repList m d, x < 2 := by
  induction m with
  | zero => simp [repList]
  | succ m ih =>
    intro x hx
    rw [repList, List.mem_append] at hx
    rcases hx with h | h
    · exact mem_block_lt_two d x h
    · exact ih x h

private lemma repList_getLast (m d : ℕ) :
    (repList m d).getLast (repList_ne_nil m d) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [repList]
    rw [List.getLast_append_of_ne_nil _ (repList_ne_nil m d)]
    exact ih

private lemma ofDigits_append (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']
    ring

private lemma ofDigits_repList (b m d : ℕ) (hd : 1 ≤ d) :
    Nat.ofDigits b (repList m d) = ∑ t ∈ Finset.range (m + 1), (b ^ d) ^ t := by
  induction m with
  | zero => simp [repList, Nat.ofDigits_cons]
  | succ m ih =>
    rw [repList, ofDigits_append, ofDigits_block, block_length d hd, ih]
    rw [Finset.sum_range_succ' (fun t => (b ^ d) ^ t) (m + 1), pow_zero, add_comm 1]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => (pow_succ' (b ^ d) t).symm

private lemma baseVal_repList (m d : ℕ) (hd : 1 ≤ d) (b : ℕ) :
    baseVal (Nat.ofDigits 2 (repList m d)) b = ∑ t ∈ Finset.range (m + 1), (b ^ d) ^ t := by
  unfold baseVal
  rw [Nat.digits_ofDigits 2 (by decide) (repList m d)
    (repList_mem_lt_two m d) (fun _ => by rw [repList_getLast m d]; omega)]
  exact ofDigits_repList b m d hd

private lemma geom_sum_mul (x c k : ℕ) :
    ∑ t ∈ Finset.range (c * k), x ^ t =
      (∑ u ∈ Finset.range c, x ^ u) * (∑ v ∈ Finset.range k, (x ^ c) ^ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_add, pow_mul, mul_comm]

private lemma one_lt_geom_sum {x c : ℕ} (hx : 2 ≤ x) (hc : 2 ≤ c) :
    1 < ∑ u ∈ Finset.range c, x ^ u := by
  have hsub : ∑ u ∈ Finset.range 2, x ^ u ≤ ∑ u ∈ Finset.range c, x ^ u :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hc)
  have h2 : ∑ u ∈ Finset.range 2, x ^ u = 1 + x := by
    simp [Finset.sum_range_succ]
  omega

private lemma not_prime_geom_sum_sq (x c : ℕ) (hx : 2 ≤ x) (hc : 2 ≤ c) :
    ¬ (∑ t ∈ Finset.range (c * c), x ^ t).Prime := by
  rw [geom_sum_mul]
  have hA : 1 < ∑ u ∈ Finset.range c, x ^ u := one_lt_geom_sum hx hc
  have hxc : 2 ≤ x ^ c := le_trans hx (Nat.le_self_pow (by omega) x)
  have hB : 1 < ∑ v ∈ Finset.range c, (x ^ c) ^ v := one_lt_geom_sum hxc hc
  exact Nat.not_prime_mul (ne_of_gt hA) (ne_of_gt hB)

private lemma not_dvd_geom_sum (b d c q : ℕ) (hq : q.Prime) (hd : 1 ≤ d)
    (hdiv_d : q ∣ d) (hdiv_phi : q - 1 ∣ d) (hc : c = d + 1) :
    ¬ q ∣ ∑ t ∈ Finset.range (c * c), (b ^ d) ^ t := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  by_cases hb : (b : ZMod q) = 0
  · have hbd : (b : ZMod q) ^ d = 0 := by rw [hb, zero_pow (by omega)]
    have hcc : 1 ≤ c * c := by nlinarith
    rw [show c * c = (c * c - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, hbd]
    simp only [zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, zero_add]
    exact one_ne_zero
  · obtain ⟨k, hk⟩ := hdiv_phi
    have hbd : (b : ZMod q) ^ d = 1 := by
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow]
    simp only [hbd, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hdiv_d
    rw [hc]
    push_cast
    rw [hd0, zero_add, mul_one]
    exact one_ne_zero

private theorem main_proof : OMA.R_oeis_a374264_R1_H1_R2.H1 := by
  intro n hn _ j
  let K := max (n ^ j) 2
  let d := K.factorial
  have hd : 1 ≤ d := Nat.factorial_pos K
  let c := d + 1
  have hc : 2 ≤ c := by omega
  have hcc : 1 ≤ c * c := by nlinarith
  let p := Nat.ofDigits 2 (repList (c * c - 1) d)
  have hp_eq (b : ℕ) : baseVal p b = ∑ t ∈ Finset.range (c * c), (b ^ d) ^ t := by
    have h := baseVal_repList (c * c - 1) d hd b
    rwa [show c * c - 1 + 1 = c * c by omega] at h
  refine ⟨p, ?_, ?_, ?_⟩
  · have hp2 : p = ∑ t ∈ Finset.range (c * c), (2 ^ d) ^ t := by
      have h := hp_eq 2
      unfold baseVal at h
      rwa [Nat.ofDigits_digits] at h
    rw [hp2]
    have h2d : 2 ≤ 2 ^ d := le_trans le_rfl (Nat.le_self_pow (by omega) 2)
    have hlt : 1 < ∑ t ∈ Finset.range (c * c), (2 ^ d) ^ t :=
      one_lt_geom_sum h2d (by nlinarith)
    omega
  · rw [hp_eq]
    have hnd : 2 ≤ (n + 1) ^ d := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 1))
    exact not_prime_geom_sum_sq ((n + 1) ^ d) c hnd hc
  · intro b _ _ q hq hqj hqdvd
    exfalso
    rw [hp_eq] at hqdvd
    have hqK : q ≤ K := le_trans hqj (le_max_left _ _)
    have hdiv_d : q ∣ d := Nat.dvd_factorial hq.pos hqK
    have hdiv_phi : q - 1 ∣ d :=
      Nat.dvd_factorial (by have := hq.two_le; omega) (by omega)
    exact not_dvd_geom_sum b d c q hq hd hdiv_d hdiv_phi rfl hqdvd

end OeisA374264R1H1R2H1

theorem OMA.solution : OMA.R_oeis_a374264_R1_H1_R2.H1 :=
  OeisA374264R1H1R2H1.main_proof
