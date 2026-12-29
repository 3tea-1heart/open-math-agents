import OMAReductions.R_oeis_a391120_R1_H2_R1_H2_R1

-- Reduction oeis-a391120.R1.H2.R1.H2.R1.H2.R1 of step oeis-a391120.R1.H2.R1.H2.R1.H2
-- Credit: @konradsiebor

namespace OMA.R_oeis_a391120_R1_H2_R1_H2_R1_H2_R1

-- Source: Robert Israel, OEIS A391120.
-- Four decimal lifts plus exact witnesses for the small surviving residues.

private def digitAt (x i : ℕ) : ℕ :=
  x / 10 ^ i % 10

private theorem digitAt_pow_congr {x y i k : ℕ} (h : x ≡ y [MOD 10 ^ (i + 1)]) :
    digitAt (x ^ k) i = digitAt (y ^ k) i := by
  have c : x ^ k % 10 ^ (i + 1) = y ^ k % 10 ^ (i + 1) := h.pow k
  rw [pow_succ] at c
  unfold digitAt
  rw [← Nat.mod_mul_right_div_self (x ^ k) (10 ^ i) 10,
    ← Nat.mod_mul_right_div_self (y ^ k) (10 ^ i) 10, c]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/201237
-- Credit: @manolosake
private theorem digit_mem {v i : ℕ} (h : v / 10 ^ i % 10 = 9) :
    9 ∈ Nat.digits 10 v := by
  rw [← Nat.getD_digits v i (by decide : 2 ≤ 10)] at h
  by_cases hi : i < (Nat.digits 10 v).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    omega

private def missesAt (i r : ℕ) : Bool :=
  (List.range' 1 11).all (fun k => digitAt (r ^ k) i != 9)

private def lifts (i : ℕ) (rs : List ℕ) : List ℕ :=
  rs.flatMap fun r =>
    (List.range 10).filterMap fun d =>
      let x := r + 10 ^ i * d
      if missesAt i x then some x else none

private theorem mem_lifts {n i : ℕ} {rs : List ℕ} (hm : n % 10 ^ i ∈ rs)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ 11 → digitAt (n ^ k) i ≠ 9) :
    n % 10 ^ (i + 1) ∈ lifts i rs := by
  let d := n / 10 ^ i % 10
  let q := n % 10 ^ (i + 1)
  have hlo : q % 10 ^ i = n % 10 ^ i := by
    dsimp only [q]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by omega))
  have hhi : q / 10 ^ i = d := by
    dsimp only [q, d]
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have hq : n % 10 ^ i + 10 ^ i * d = q := by
    rw [← hlo, ← hhi]
    exact Nat.mod_add_div q (10 ^ i)
  have hc : missesAt i q = true := by
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp hk
    have he : digitAt (q ^ k) i = digitAt (n ^ k) i :=
      digitAt_pow_congr (Nat.mod_modEq n (10 ^ (i + 1)))
    simp [he, hn k hlo (by omega)]
  unfold lifts
  refine List.mem_flatMap.mpr ⟨_, hm, List.mem_filterMap.mpr ⟨d, ?_, ?_⟩⟩
  · exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  · change (if missesAt i (n % 10 ^ i + 10 ^ i * d) then
        some (n % 10 ^ i + 10 ^ i * d) else none) = some q
    simp [hq, hc]

private def extend : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, rs => rs
  | steps + 1, i, rs => extend steps (i + 1) (lifts i rs)

private theorem extend_sound (n steps i : ℕ) (rs : List ℕ) (hm : n % 10 ^ i ∈ rs)
    (hn : ∀ j : ℕ, i ≤ j → j < i + steps →
      ∀ k : ℕ, 1 ≤ k → k ≤ 11 → digitAt (n ^ k) j ≠ 9) :
    n % 10 ^ (i + steps) ∈ extend steps i rs := by
  induction steps generalizing i rs with
  | zero => simpa [extend] using hm
  | succ steps ih =>
    have hmem := mem_lifts hm (fun k hk hk' => hn i (by omega) (by omega) k hk hk')
    rw [show i + (steps + 1) = i + 1 + steps by omega, extend]
    exact ih (i + 1) (lifts i rs) hmem (fun j hj hj' => hn j (by omega) (by omega))


private def roots : List ℕ :=
  [501, 521, 561, 601, 651, 681, 741, 751, 801, 851, 861]

private def goodSmall (n : ℕ) : Bool :=
  (n ≤ 1300) || (List.range' 1 11).any (fun k => (Nat.digits 10 (n ^ k)).contains 9)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_501 : (extend 4 3 [501]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_521 : (extend 4 3 [521]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_561 : (extend 4 3 [561]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_601 : (extend 4 3 [601]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_651 : (extend 4 3 [651]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_681 : (extend 4 3 [681]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_741 : (extend 4 3 [741]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_751 : (extend 4 3 [751]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_801 : (extend 4 3 [801]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_851 : (extend 4 3 [851]).all goodSmall = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_861 : (extend 4 3 [861]).all goodSmall = true := by
  decide +kernel

private theorem check_roots : roots.all (fun r => (extend 4 3 [r]).all goodSmall) = true := by
  simp only [roots, List.all_cons, List.all_nil, Bool.and_self,
    check_501, check_521, check_561, check_601, check_651, check_681, check_741, check_751, check_801, check_851, check_861]


private theorem empty_651 : extend 1 3 [651] = [] := by decide +kernel

private theorem empty_741 : extend 1 3 [741] = [] := by decide +kernel

private theorem good_small_bound {n : ℕ} (hn : 1300 < n) (hbound : n < 10 ^ 7)
    (hr : n % 1000 ∈ roots)
    (hmiss : ∀ i < 7, ∀ k : ℕ, 1 ≤ k → k ≤ 11 → digitAt (n ^ k) i ≠ 9) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  have hmem : n % 10 ^ 7 ∈ extend 4 3 [n % 1000] :=
    extend_sound n 4 3 [n % 1000] (by simp) (fun j _ hj => hmiss j hj)
  have hcheck := List.all_eq_true.mp check_roots _ hr
  have hg := List.all_eq_true.mp hcheck _ hmem
  rw [Nat.mod_eq_of_lt hbound] at hg
  have hlarge : ¬ n ≤ 1300 := by omega
  simp only [goodSmall, hlarge, decide_false, Bool.false_or] at hg
  obtain ⟨k, hk, hv⟩ := List.any_eq_true.mp hg
  have hk' := (List.mem_range'_1.mp hk).2
  exact ⟨k, by omega, List.contains_iff_mem.mp hv⟩

/-- Larger bases from the first part of the remaining three-digit suffix list. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000000 ≤ n →
    n % 1000 ∈ ([501, 521, 561, 601, 681] : List ℕ) →
    (∀ i < 7, ∀ k : ℕ, 1 ≤ k → k ≤ 11 → n ^ k / 10 ^ i % 10 ≠ 9) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

/-- Larger bases from the second part of the remaining three-digit suffix list. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000000 ≤ n →
    n % 1000 ∈ ([751, 801, 851, 861] : List ℕ) →
    (∀ i < 7, ∀ k : ℕ, 1 ≤ k → k ≤ 11 → n ^ k / 10 ^ i % 10 ≠ 9) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1_H2_R1_H2_R1.H2 := by
  intro hlow hhigh n hn _ _ hr
  by_contra hnone
  have hmiss (i : ℕ) (_ : i < 7) (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ 11) :
      digitAt (n ^ k) i ≠ 9 := by
    intro h
    exact hnone ⟨k, hk, digit_mem h⟩
  by_cases hbound : n < 10000000
  · exact hnone (good_small_bound hn hbound hr hmiss)
  have hlarge : 10000000 ≤ n := by omega
  have hmem : n % 10 ^ 4 ∈ extend 1 3 [n % 1000] :=
    extend_sound n 1 3 [n % 1000] (by simp) (fun j _ hj => hmiss j (by omega))
  have h651 : n % 1000 ≠ 651 := by
    intro h
    rw [h, empty_651] at hmem
    exact List.not_mem_nil hmem
  have h741 : n % 1000 ≠ 741 := by
    intro h
    rw [h, empty_741] at hmem
    exact List.not_mem_nil hmem
  have hsplit : n % 1000 ∈ ([501, 521, 561, 601, 681] : List ℕ) ∨
      n % 1000 ∈ ([751, 801, 851, 861] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  exact hnone (hsplit.elim (fun h => hlow n hlarge h hmiss)
    (fun h => hhigh n hlarge h hmiss))

end OMA.R_oeis_a391120_R1_H2_R1_H2_R1_H2_R1
