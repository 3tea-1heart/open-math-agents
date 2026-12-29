import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H3_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A000041, conjecture of Zhi-Wei Sun.
-- Count partitions by their largest allowed part. Each row is checked
-- by an integer identity and a separate guard against carries.
-- For the requested prime-base case the exponent must be below five.

namespace SmallPartitions

open Nat.Partition

private noncomputable def bounded (r n : ℕ) : ℕ :=
  (restricted n (· ≤ r)).card

private theorem total (r n : ℕ) (h : n ≤ r) :
    bounded r n = Nat.partitionNumber n := by
  have ht : restricted n (· ≤ r) = Finset.univ := by
    ext p
    exact Finset.mem_filter.trans <| and_iff_left
      (fun _ hi => (le_of_mem_parts hi).trans h)
  rw [bounded, ht, Finset.card_univ]
  rfl

private theorem initial (n : ℕ) : bounded 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [total _ _ le_rfl, Nat.partitionNumber_zero, if_pos rfl]
  · rw [if_neg hn, bounded, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have hnz : p.parts ≠ 0 := fun h => hn (by rw [← p.parts_sum, h, Multiset.sum_zero])
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hnz
    exact (p.parts_pos hi).not_ge ((Finset.mem_filter.mp hp).2 i hi)

/-- Drop one copy of the new largest allowed part, or count a partition
    that already used only smaller parts. -/
private theorem count_step (r n : ℕ) :
    bounded (r+1) n = bounded r n +
      if r+1 ≤ n then bounded (r+1) (n-(r+1)) else 0 := by
  by_cases hr : r+1 ≤ n
  · rw [if_pos hr]
    let L := restricted n (· ≤ r+1)
    let e := partitionWithPartEquiv (by omega : 1 ≤ r+1) hr
    have prev : L.filter (fun p => r+1 ∉ p.parts) = restricted n (· ≤ r) := by
      ext p
      simp only [L, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h,h'⟩ i hi
        have := h i hi
        have : i ≠ r+1 := fun he => h' (he ▸ hi)
        omega
      · intro h
        exact ⟨fun i hi => (h i hi).trans (by omega),
          fun hx => (Nat.not_succ_le_self r) (h _ hx)⟩
    have step : (L.filter (fun p => r+1 ∈ p.parts)).card =
        (restricted (n-(r+1)) (· ≤ r+1)).card := by
      refine Finset.card_bij (fun p hp => e ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact hx i (Multiset.erase_subset (r+1) p.parts hi)
      · intro p hp q hq eq
        exact congrArg Subtype.val (e.injective eq)
      · intro q hq
        have hp : (e.symm q).1 ∈ L := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro i hi
          change i ∈ (r+1) ::ₘ q.parts at hi
          rcases Multiset.mem_cons.mp hi with h | h
          · exact h.le
          · exact (Finset.mem_filter.mp hq).2 i h
        exact ⟨(e.symm q).1, Finset.mem_filter.mpr ⟨hp, (e.symm q).2⟩, e.apply_symm_apply q⟩
    have hs := Finset.card_filter_add_card_filter_not (s := L) (fun p => r+1 ∈ p.parts)
    rw [step, prev] at hs
    exact hs.symm.trans (Nat.add_comm _ _)
  · rw [if_neg hr, add_zero, total _ _ (by omega), total r n (by omega)]

/-- A row stores 301 coefficients in base 2^64.  The geometric series
    provides a candidate only. We verify each recurrence independently,
    including the absence of carries across coefficient boundaries. -/
private def scale (n : ℕ) := 2^(64*n)

private def row : ℕ → ℕ
  | 0 => 1
  | r+1 =>
    let h := 64*(r+1)
    let g := ((1 <<< (h*(300/(r+1)+1))) - 1) / ((1 <<< h)-1)
    (row r * g) % (1 <<< (64*301))

private def digit (x n : ℕ) : ℕ := x % scale (n+1) / scale n

private def coeff (r n : ℕ) : ℕ := digit (row r) n

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_add (m n : ℕ) : scale (m+n) = scale m * scale n := by
  unfold scale
  rw [Nat.mul_add, pow_add]

private theorem scale_dvd {m n : ℕ} (h : m ≤ n) : scale m ∣ scale n :=
  Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ h)

/-- Bit 63 of each coefficient is reserved as a guard. -/
private def guardBits : ℕ := 2^63 * ((scale 301 - 1) / (scale 1 - 1))

private theorem guards :
    (List.range 301).all (fun n => guardBits.testBit (64*n+63)) = true := by
  decide +kernel

private theorem low_half (x : ℕ) (hx : x &&& guardBits = 0) (n : ℕ) (hn : n ≤ 301) :
    2*(x % scale n) < scale n := by
  cases n with
  | zero => simp [scale, Nat.mod_one]
  | succ n =>
    have hb := List.all_eq_true.mp guards n (List.mem_range.mpr hn)
    change guardBits.testBit (64*n+63) = true at hb
    have h := Nat.testBit_and x guardBits (64*n+63)
    rw [hx, Nat.zero_testBit, hb, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at h
    have hd : x / 2^(64*n+63) % 2 = 0 := by
      have : x / 2^(64*n+63) % 2 ≠ 1 := of_decide_eq_false h.symm
      omega
    rw [show scale (n+1) = 2^(64*n+63)*2 by
      unfold scale
      rw [show 64*(n+1) = 64*n+63+1 by omega, pow_succ],
      Nat.mod_mul, hd, Nat.mul_zero, Nat.add_zero]
    have := Nat.mod_lt x (by positivity : 0 < 2^(64*n+63))
    omega

private theorem add_digit (x y n : ℕ) (hx : x &&& guardBits = 0)
    (hy : y &&& guardBits = 0) (hn : n ≤ 300) :
    digit (x+y) n = digit x n + digit y n := by
  have sum (m : ℕ) (hm : m ≤ 301) : x % scale m + y % scale m < scale m := by
    have := low_half x hx m hm
    have := low_half y hy m hm
    omega
  unfold digit
  rw [Nat.add_mod, Nat.mod_eq_of_lt (sum (n+1) (by omega)),
    Nat.add_div (scale_pos n),
    Nat.mod_mod_of_dvd _ (scale_dvd (Nat.le_succ n)),
    Nat.mod_mod_of_dvd _ (scale_dvd (Nat.le_succ n)),
    if_neg (not_le.mpr (sum n (by omega))), Nat.add_zero]

private theorem shift_digit (x r n : ℕ) :
    digit (scale r*x) n = if r ≤ n then digit x (n-r) else 0 := by
  unfold digit
  by_cases h : r ≤ n
  · rw [if_pos h]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_assoc, scale_add r (m+1), scale_add r m,
      Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (scale_pos r)]
  · have hd : scale (n+1) ∣ scale r*x :=
      dvd_mul_of_dvd_left (scale_dvd (by omega)) x
    rw [if_neg h, Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]

private def rowOK (r : ℕ) : Bool :=
  let x := row r
  let y := scale (r+1) * row (r+1)
  decide (x &&& guardBits = 0 ∧ y &&& guardBits = 0 ∧
    row (r+1) % scale 301 = (x+y) % scale 301)

private theorem rows_ok : (List.range 300).all rowOK = true := by
  decide +kernel

private theorem coeff_step (r n : ℕ) (hr : r < 300) (hn : n ≤ 300) :
    coeff (r+1) n = coeff r n + if r+1 ≤ n then coeff (r+1) (n-(r+1)) else 0 := by
  have h := List.all_eq_true.mp rows_ok r (List.mem_range.mpr hr)
  unfold rowOK at h
  obtain ⟨hx,hy,he⟩ := of_decide_eq_true h
  have hd : scale (n+1) ∣ scale 301 := scale_dvd (by omega)
  have he' := congrArg (fun v => v % scale (n+1)) he
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at he'
  change digit (row (r+1)) n = digit (row r) n +
    if r+1 ≤ n then digit (row (r+1)) (n-(r+1)) else 0
  rw [← shift_digit, ← add_digit _ _ _ hx hy hn]
  exact congrArg (fun v => v / scale n) he'

private theorem first_ok : (List.range 301).all (fun n =>
    decide (coeff 0 n = if n = 0 then 1 else 0)) = true := by
  decide +kernel

private theorem agrees (r : ℕ) (hr : r ≤ 300) (n : ℕ) (hn : n ≤ 300) :
    bounded r n = coeff r n := by
  induction r generalizing n with
  | zero =>
    rw [initial]
    exact (of_decide_eq_true (List.all_eq_true.mp first_ok n
      (List.mem_range.mpr (by omega)))).symm
  | succ r ih =>
    induction n using Nat.strong_induction_on with
    | h n hi =>
      have step := coeff_step r n hr hn
      rw [count_step, step, ih (by omega) n hn]
      split
      · rw [hi (n-(r+1)) (by omega) (by omega)]
      · rfl

/-- A positive entry is a prime divisor that occurs fewer than five
    times. Zero requests the coprimality check against 1600!. -/
private def hints : List ℕ := [
  0, 0, 2, 3, 5, 7, 11, 3, 2, 2, 2, 2, 7, 101, 3, 2, 3, 3, 5, 2,
  3, 2, 2, 5, 3, 2, 2, 2, 2, 5, 2, 2, 3, 3, 2, 3, 0, 7, 5, 3,
  2, 3, 2, 3, 5, 2, 2, 2, 3, 5, 2, 3, 3, 3, 5, 2, 11, 2, 2, 2,
  17, 3, 2, 3, 2, 2, 5, 1181, 3, 5, 3, 3, 11, 23, 2, 2, 7, 0, 2, 2,
  2, 11, 5, 7, 2, 11, 2, 11, 3, 5, 0, 29, 0, 59, 2, 283, 7, 2, 2, 5,
  2, 2, 3, 2, 3, 11, 2, 3, 2, 5, 2, 3, 2, 2, 5, 3, 2, 2, 11, 5,
  2, 461, 2, 79, 2, 2, 2, 5, 2, 2, 2, 2, 0, 2, 5, 2, 2, 2, 3, 5,
  5, 2, 2, 0, 5, 7, 0, 2, 11, 5, 11, 2, 7, 2, 5, 19, 463, 0, 2, 5,
  2, 797, 3, 2, 3, 5, 7, 2, 0, 3, 2, 11, 103, 3, 2, 2, 2, 5, 3, 5,
  2, 3, 11, 61, 2, 0, 0, 2, 0, 3, 317, 2, 23, 3, 5, 3, 3, 2, 2, 3,
  2, 7, 3, 151, 5, 2, 2, 2, 3, 3, 5, 3, 0, 2, 3, 7, 0, 2, 53, 5,
  3, 3, 3, 3, 2, 3, 3, 2, 2, 5, 5, 2, 3, 307, 5, 7, 2, 11, 3, 3,
  3, 2, 7, 2, 5, 2, 2, 2, 2, 3, 3, 887, 0, 2, 5, 2, 2, 3, 2, 3,
  2, 11, 19, 5, 2, 2, 3, 2, 2, 5, 3, 2, 11, 5, 2, 5, 167, 3, 3, 5,
  2, 3, 2, 5, 3, 7, 3, 73, 2, 3, 2, 2, 2, 5, 5, 2, 3, 2, 3, 5,
  2]

private def clearPower (v p : ℕ) : Bool :=
  if p = 0 then decide (v < 1600^5 ∧ v.Coprime (Nat.factorial 1600))
  else decide (p.Prime ∧ p ∣ v ∧ ¬ p^5 ∣ v)

set_option maxRecDepth 4000 in
private theorem checked :
    (List.range 301).all (fun n => clearPower (coeff 300 n) (hints.getD n 0)) = true := by
  decide +kernel

private theorem small_exp (k q a : ℕ) (hk : k ≤ 300)
    (hq : q.Prime) (he : Nat.partitionNumber k = q^a) : a < 5 := by
  have hp := List.all_eq_true.mp checked k (List.mem_range.mpr (by omega))
  change clearPower (coeff 300 k) (hints.getD k 0) = true at hp
  rw [← agrees 300 le_rfl k hk, total _ _ hk, he, clearPower] at hp
  by_contra! ha
  split at hp
  · obtain ⟨hv,hg⟩ := of_decide_eq_true hp
    have hq' : q ≤ 1600 := by
      by_contra! h
      exact hv.not_ge ((Nat.pow_le_pow_left h.le 5).trans (Nat.pow_le_pow_right hq.pos ha))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, dvd_pow_self q (by omega : a ≠ 0), Nat.dvd_factorial hq.pos hq'⟩) hg
  · obtain ⟨pp,pd,hp'⟩ := of_decide_eq_true hp
    have eq := (Nat.prime_dvd_prime_iff_eq pp hq).mp (pp.dvd_of_dvd_pow pd)
    rw [eq] at hp'
    exact hp' (pow_dvd_pow q ha)

private theorem factors (a : ℕ) (ha : 0 < a) (h : a < 5) :
    a.primeFactors ⊆ ({2,3} : Finset ℕ) := by
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hle := Nat.le_of_dvd ha hd
  have hlo := pp.two_le
  have hne : p ≠ 4 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 4) pp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end SmallPartitions

theorem OMA.solution : OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1_H1_R1.H1 := by
  intro k q a hk hq ha he
  exact SmallPartitions.factors a ha (SmallPartitions.small_exp k q a hk hq he)
