import OMAStatements.S_oeis_a308107
import Mathlib

/-!
# A308107: Barker's recurrence

Write S(r), N(r) for the sum of the smallest sides and the number of the scalene triangles
x < y < z < x + y with perimeter r. Adding 1 to every side maps the triples of perimeter r with
x < y < z <= x + y onto the scalene triangles of perimeter r + 3 with smallest side at least 2,
and there is no scalene triangle with smallest side 1. The degenerate triples x < y, z = x + y
exist only for even r, with x = 1, ..., c, c = floor((r - 1)/4), so advancing r by four increases DN by one for even r and
leaves it unchanged otherwise. DS increases by the new count DN(r + 4). After two such
differences of S(r + 3) - S(r) = N(r) + DS(r) + DN(r), one more third-step difference
leaves only an alternating sign. Adding adjacent instances gives the recurrence.
-/

theorem icc_range' (k X : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc k X, f i = ∑ j ∈ Finset.range (X + 1 - k), f (k + j) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]

/-- Weighted sum over the partitions `j + i + (r - i - j)` of `r` with fixed smallest part `j`. -/
noncomputable def I3 (w : ℕ → ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ∑ u ∈ Finset.range ((r - j) / 2 + 1 - j), w j (j + u) (r - (j + u) - j)

/-- Weighted sum over the partitions of `r` into 3 parts, all at least `k`. -/
noncomputable def H3 (w : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (r / 3 + 1 - k), I3 w r (k + s)

theorem I3_shift (w : ℕ → ℕ → ℕ → ℕ) (r j : ℕ) :
    I3 w (r + 3) (j + 1) = I3 (fun x y z => w (x + 1) (y + 1) (z + 1)) r j := by
  unfold I3
  rw [show (r + 3 - (j + 1)) / 2 + 1 - (j + 1) = (r - j) / 2 + 1 - j by omega]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [show r + 3 - (j + 1 + u) - (j + 1) = r - (j + u) - j + 1 by omega,
    show j + 1 + u = j + u + 1 by omega]

theorem H3_shift (w : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) :
    H3 w (r + 3) (k + 1) = H3 (fun x y z => w (x + 1) (y + 1) (z + 1)) r k := by
  unfold H3
  rw [show (r + 3) / 3 + 1 - (k + 1) = r / 3 + 1 - k by omega]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show k + 1 + s = k + s + 1 by omega]
  exact I3_shift w r (k + s)

theorem H3_peel (w : ℕ → ℕ → ℕ → ℕ) (r : ℕ) :
    H3 w (r + 3) 1 = H3 (fun x y z => w (x + 1) (y + 1) (z + 1)) r 1 + I3 w (r + 3) 1 := by
  unfold H3
  rw [show (r + 3) / 3 + 1 - 1 = r / 3 + 1 - 1 + 1 by omega, Finset.sum_range_succ',
    Nat.add_zero]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show 1 + (s + 1) = 1 + s + 1 by omega]
  exact I3_shift w r (1 + s)

theorem H3_congr (w w' : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) (h : ∀ x y z, w x y z = w' x y z) :
    H3 w r k = H3 w' r k := by
  rw [show w = w' from funext fun x => funext fun y => funext fun z => h x y z]

theorem H3_add (f g : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) :
    H3 (fun x y z => f x y z + g x y z) r k = H3 f r k + H3 g r k := by
  unfold H3 I3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]

noncomputable def ws (x y z : ℕ) : ℕ := if x < y ∧ y < z ∧ z < y + x then x else 0

noncomputable def wn (x y z : ℕ) : ℕ := if x < y ∧ y < z ∧ z < y + x then 1 else 0

noncomputable def ds (x y z : ℕ) : ℕ := if 0 < x ∧ x < y ∧ z = y + x then x else 0

noncomputable def dn (x y z : ℕ) : ℕ := if 0 < x ∧ x < y ∧ z = y + x then 1 else 0

noncomputable def S (r : ℕ) : ℕ := H3 ws r 1

noncomputable def N (r : ℕ) : ℕ := H3 wn r 1

noncomputable def DS (r : ℕ) : ℕ := H3 ds r 1

noncomputable def DN (r : ℕ) : ℕ := H3 dn r 1

theorem slice_zero (w : ℕ → ℕ → ℕ → ℕ) (r : ℕ)
    (h : ∀ y z, ¬ (1 < y ∧ y < z ∧ z < y + 1) → w 1 y z = 0) : I3 w (r + 3) 1 = 0 := by
  unfold I3
  exact Finset.sum_eq_zero fun u _ => h _ _ (by omega)

theorem relA (r : ℕ) : S (r + 3) = S r + N r + DS r + DN r := by
  unfold S N DS DN
  rw [H3_peel, H3_congr _ (fun x y z => ws x y z + wn x y z + (ds x y z + dn x y z)) r 1
    (fun x y z => by unfold ws wn ds dn; split_ifs <;> omega), H3_add, H3_add, H3_add,
    slice_zero ws r (fun y z h => by unfold ws; rw [if_neg (by omega)])]
  ring

theorem relB (r : ℕ) : N (r + 3) = N r + DN r := by
  unfold N DN
  rw [H3_peel, H3_congr _ (fun x y z => wn x y z + dn x y z) r 1
    (fun x y z => by unfold wn dn; split_ifs <;> omega), H3_add,
    slice_zero wn r (fun y z h => by unfold wn; rw [if_neg (by omega)])]
  ring

theorem I3_dn (r j : ℕ) (hj : 1 ≤ j) :
    I3 dn r j = if r % 2 = 0 ∧ 4 * j < r then 1 else 0 := by
  unfold I3 dn
  split_ifs with h
  · rw [Finset.sum_eq_single (r / 2 - 2 * j)]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      omega
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_range] at hu
    rw [if_neg (by omega)]

theorem I3_ds (r j : ℕ) (hj : 1 ≤ j) :
    I3 ds r j = if r % 2 = 0 ∧ 4 * j < r then j else 0 := by
  unfold I3 ds
  split_ifs with h
  · rw [Finset.sum_eq_single (r / 2 - 2 * j)]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      omega
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_range] at hu
    rw [if_neg (by omega)]

theorem cntN (r K : ℕ) :
    ∑ s ∈ Finset.range K, (if r % 2 = 0 ∧ 4 * (1 + s) < r then 1 else 0) =
      if r % 2 = 0 then min K ((r - 1) / 4) else 0 := by
  induction K with
  | zero => split_ifs <;> simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

theorem cntS (r K : ℕ) :
    ∑ s ∈ Finset.range K, (if r % 2 = 0 ∧ 4 * (1 + s) < r then 1 + s else 0) =
      if r % 2 = 0 then ∑ s ∈ Finset.range (min K ((r - 1) / 4)), (1 + s) else 0 := by
  induction K with
  | zero => split_ifs <;> simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h0 : r % 2 = 0
    · by_cases h1 : 4 * (1 + K) < r
      · rw [if_pos h0, if_pos ⟨h0, h1⟩, if_pos h0, show min (K + 1) ((r - 1) / 4) = K + 1 by omega,
          show min K ((r - 1) / 4) = K by omega, Finset.sum_range_succ]
      · rw [if_pos h0, if_neg (fun h => h1 h.2), if_pos h0,
          show min (K + 1) ((r - 1) / 4) = min K ((r - 1) / 4) by omega, Nat.add_zero]
    · rw [if_neg h0, if_neg (fun h => h0 h.1), if_neg h0]

theorem DN_eq (r : ℕ) : DN r = if r % 2 = 0 then (r - 1) / 4 else 0 := by
  unfold DN H3
  rw [Finset.sum_congr rfl fun s _ => I3_dn r (1 + s) (by omega), cntN]
  split_ifs <;> omega

theorem DS_eq (r : ℕ) :
    DS r = if r % 2 = 0 then ∑ s ∈ Finset.range ((r - 1) / 4), (1 + s) else 0 := by
  unfold DS H3
  rw [Finset.sum_congr rfl fun s _ => I3_ds r (1 + s) (by omega), cntS,
    show min (r / 3 + 1 - 1) ((r - 1) / 4) = (r - 1) / 4 by omega]

theorem degenerate_step (r : ℕ) (hr : 1 ≤ r) :
    DN (r + 4) = DN r + (if r % 2 = 0 then 1 else 0) ∧
    DS (r + 4) = DS r + DN (r + 4) := by
  simp only [DN_eq, DS_eq, show (r + 4) % 2 = r % 2 by omega,
    show (r + 4 - 1) / 4 = (r - 1) / 4 + 1 by omega, Finset.sum_range_succ]
  split <;> constructor <;> omega

theorem mixed_difference (r : ℕ) (hr : 1 ≤ r) :
    S (r + 11) + S (r + 3) + 2 * S (r + 4) + 2 * N (r + 4) =
      S (r + 8) + S r + 2 * S (r + 7) + N (r + 8) + N r +
      (if r % 2 = 0 then 1 else 0) := by
  rw [relA (r + 8), relA (r + 4), relA r]
  have h := degenerate_step r hr
  have h' := degenerate_step (r + 4) (by omega)
  norm_num [Nat.add_assoc, show (r + 4) % 2 = r % 2 by omega] at h'
  omega

theorem double_difference (r : ℕ) (hr : 1 ≤ r) :
    (S (r + 14) : ℤ) - 2 * S (r + 11) - 2 * S (r + 10) + S (r + 8) + 4 * S (r + 7)
      + S (r + 6) - 2 * S (r + 4) - 2 * S (r + 3) + S r =
    if r % 2 = 0 then -1 else 1 := by
  have h := mixed_difference r hr
  have h' := mixed_difference (r + 3) (by omega)
  rw [relB (r + 8), relB (r + 4), relB r] at h'
  have d := degenerate_step r hr
  have d' := degenerate_step (r + 4) (by omega)
  norm_num [Nat.add_assoc] at h' d'
  split_ifs at * <;> omega

theorem a_eq (n : ℕ) : OMA.S_oeis_a308107.a n = S n := by
  unfold OMA.S_oeis_a308107.a S H3
  rw [icc_range']
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold I3 ws
  rw [icc_range']


set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308107.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  have hm : 1 ≤ m := by omega
  have h := double_difference m hm
  have h' := double_difference (m + 1) (by omega)
  norm_num [a_eq, Nat.add_assoc, Nat.add_sub_assoc] at h' ⊢
  split_ifs at * <;> omega
