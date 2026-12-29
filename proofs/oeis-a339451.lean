import OMAStatements.S_oeis_a339451
import Mathlib.Tactic.Positivity

namespace Walk
open OMA.S_oeis_a339451 Finset
noncomputable section

def start : ℕ → ℕ
  | 0 => 0
  | r + 1 => start r + level (r + 1) + 1

lemma start_strict : StrictMono start := strictMono_nat_of_lt_succ fun r => by rw [start]; omega
lemma next_exists (n : ℕ) : ∃ r, n < start (r + 1) := by
  exact ⟨n,start_strict.id_le (n+1)⟩

def row (n : ℕ) := Nat.find (next_exists n)
def button (n : ℕ) := n - start (row n)
def vertex (n : ℕ) := row n + 1 - 2 ^ button n

lemma in_row (n : ℕ) : start (row n) ≤ n ∧ n < start (row n + 1) := by
  refine ⟨?_, Nat.find_spec (next_exists n)⟩
  cases h : row n with
  | zero => simp [start]
  | succ r => exact Nat.le_of_not_gt (Nat.find_min (next_exists n) (show r < row n by omega))

lemma row_at {n r : ℕ} (lo : start r ≤ n) (hi : n < start (r + 1)) : row n = r := by
  exact le_antisymm (Nat.find_min' (next_exists n) hi)
    (Nat.le_of_lt_succ (start_strict.lt_iff_lt.mp (lo.trans_lt (in_row n).2)))

lemma button_le (n : ℕ) : button n ≤ level (row n + 1) := by
  obtain ⟨_, b⟩ := in_row n; rw [start] at b; unfold button; omega

lemma event_dvd (n : ℕ) : 2 ^ button n ∣ row n + 1 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (button_le n)

lemma quotient (n : ℕ) : ∃ q, row n + 1 = (q + 1) * 2 ^ button n ∧ vertex n = q * 2 ^ button n := by
  obtain ⟨d, hd⟩ := event_dvd n
  rcases d with _ | q
  · simp at hd
  · have e : row n + 1 = (q + 1) * 2 ^ button n := by rw [hd, mul_comm]
    exact ⟨q, e, by rw [vertex, e, add_mul, one_mul]; omega⟩

lemma more_iff {n q : ℕ} (h : row n + 1 = (q + 1) * 2 ^ button n) :
    button n < level (row n + 1) ↔ Odd q := by
  rw [level, ← Nat.succ_le_iff, ← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _), pow_succ]
  change 2 ^ button n * 2 ∣ row n + 1 ↔ Odd q
  rw [h, mul_comm (2 ^ button n) 2, Nat.mul_dvd_mul_iff_right (by positivity), Nat.odd_iff]
  omega

lemma next_step (n : ℕ) :
    (button n < level (row n + 1) → row (n + 1) = row n ∧ button (n + 1) = button n + 1) ∧
    (¬ button n < level (row n + 1) → row (n + 1) = row n + 1 ∧ button (n + 1) = 0) := by
  have h := in_row n; have lim := button_le n
  refine ⟨fun more => ?_, fun last => ?_⟩
  · have e : row (n + 1) = row n := row_at (by omega) (by rw [start]; unfold button at more; omega)
    exact ⟨e, by simp only [button, e]; omega⟩
  · have e : n + 1 = start (row n + 1) := by rw [start]; unfold button at last lim; omega
    have r : row (n + 1) = row n + 1 := row_at e.ge (by rw [e]; exact start_strict (Nat.lt_succ_self _))
    exact ⟨r, by rw [button, r, e, Nat.sub_self]⟩

lemma at_zero : row 0 = 0 ∧ button 0 = 0 ∧ vertex 0 = 0 := by
  have a : row 0 = 0 := row_at (by decide) (by simp [start])
  simp [a, button, vertex]

lemma toggle (n : ℕ) : vertex (n + 1) = vertex n ^^^ 2 ^ button n := by
  obtain ⟨q, hj, hx⟩ := quotient n
  rw [hx, show (q * 2 ^ button n) ^^^ (2 ^ button n) = (q ^^^ 1) * 2 ^ button n by
    simpa only [Nat.shiftLeft_eq, one_mul] using (@Nat.shiftLeft_xor_distrib (button n) q 1).symm]
  by_cases more : button n < level (row n + 1)
  · obtain ⟨r, b⟩ := (next_step n).1 more
    rw [vertex, r, b, pow_succ, hj, Nat.xor_one_of_odd ((more_iff hj).mp more), mul_comm (2 ^ button n) 2, ← Nat.sub_mul]
    congr 1
  · obtain ⟨r, b⟩ := (next_step n).2 more
    rw [vertex, r, b, pow_zero, Nat.add_sub_cancel, hj,
      Nat.xor_one_of_even (Nat.not_odd_iff_even.mp ((more_iff hj).not.mp more))]

-- Each move uses one power of two, moving down inside a row or up
-- when the next row begins.
lemma total (n : ℕ) : vertex n + 2^button n = row n + 1 :=
  Nat.sub_add_cancel (Nat.le_of_dvd (Nat.succ_pos _) (event_dvd n))

lemma jump (n : ℕ) : ((vertex (n+1):ℤ) - vertex n).natAbs = 2^button n := by
  have a := total n
  have b := total (n+1)
  by_cases h : button n < level (row n+1)
  · obtain ⟨e,g⟩ := (next_step n).1 h
    rw [e,g,pow_succ] at b
    rw [show (vertex (n+1):ℤ)-vertex n = -↑(2^button n:ℕ) by omega, Int.natAbs_neg]
    rfl
  · obtain ⟨e,g⟩ := (next_step n).2 h
    rw [e,g,pow_zero] at b
    rw [show (vertex (n+1):ℤ)-vertex n = ↑(2^button n:ℕ) by omega]
    rfl

lemma button_prior (n b : ℕ) : Used vertex button n b ↔ b < button n := by
  have erow : ∀ {u m}, row u < row m → u < m := fun {u m} h => by
    have a := in_row u; have b := in_row m; have := start_strict.monotone (show row u + 1 ≤ row m by omega); omega
  constructor
  · rintro ⟨u, hu, hv, hb⟩
    have a := total u; rw [hv, hb] at a; have c := total n
    by_contra! h
    by_cases eq : b = button n
    · have r : row u = row n := by rw [eq] at a; omega
      have su := in_row u; have sn := in_row n; unfold button at hb eq; rw [r] at hb su; omega
    · have : 2 ^ button n < 2 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)
      have := erow (u := n) (m := u) (by omega); omega
  · intro lt
    let j := vertex n + 2 ^ b
    have hdvd : 2 ^ b ∣ j := dvd_add ((pow_dvd_pow 2 lt.le).trans (by rw [vertex]; exact Nat.dvd_sub (event_dvd n) (dvd_refl _))) (dvd_refl _)
    have hj : 0 < j := by positivity
    have lim : b ≤ level j := (Nat.prime_two.pow_dvd_iff_le_factorization hj.ne').mp hdvd
    let u := start (j - 1) + b
    have hr : row u = j - 1 := row_at (by omega) (by rw [start, Nat.sub_add_cancel hj]; omega)
    have hb : button u = b := by simp [button, hr, u]
    have hv : vertex u = vertex n := by rw [vertex, hr, Nat.sub_add_cancel hj, hb]; dsimp [j]; omega
    have a := total n; have : 2 ^ b < 2 ^ button n := Nat.pow_lt_pow_right (by decide) lt
    exact ⟨u, erow (by omega), hv, hb⟩

def digit (n i : ℕ) := if i + 1 = button n then 2 else ((vertex n).testBit i).toNat

lemma digit_two (n i : ℕ) : digit n i = 2 ↔ i + 1 = button n := by
  unfold digit; split_ifs with h
  · simp [h]
  · cases (vertex n).testBit i <;> simp [h]

lemma low_bit {n i : ℕ} (lt : i < button n) : (vertex n).testBit i = false := by
  obtain ⟨q, _, e⟩ := quotient n; rw [e, Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr lt]

lemma digit_next (n i : ℕ) : digit (n + 1) i = updateDigit (digit n) (button n) i := by
  have bit : (vertex n).testBit (button n) = decide (button n < level (row n + 1)) := by
    obtain ⟨q, h, e⟩ := quotient n
    rw [e, Nat.testBit_mul_two_pow]; simp [more_iff h, Nat.testBit_eq_decide_div_mod_eq, Nat.odd_iff]
  by_cases e : i=button n
  · subst i
    by_cases h : button n < level (row n+1)
    · simp [updateDigit,digit,((next_step n).1 h).2,bit,h]
    simp [updateDigit,digit,((next_step n).2 h).2,bit,h,toggle,Nat.testBit_xor]
  have b : i+1 ≠ button (n+1) := by
    by_cases h : button n < level (row n+1)
    · rw [((next_step n).1 h).2]; omega
    rw [((next_step n).2 h).2]; omega
  by_cases h : i+1=button n
  · have lo := low_bit (by omega : i < button n)
    simp only [digit,if_neg b,updateDigit,if_neg e,if_pos h,toggle,Nat.testBit_xor]
    simp [lo,e,Ne.symm e]
  simp [updateDigit,digit,b,e,h,toggle,Nat.testBit_xor,Ne.symm e]

end
end Walk
open Walk OMA.S_oeis_a339451 Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a339451.main := by
  have hgreedy : Greedy vertex button :=
    ⟨at_zero.2.2, fun n => ⟨toggle n, fun h => Nat.lt_irrefl _ ((button_prior ..).mp h), fun k h => (button_prior n k).mpr h⟩⟩
  refine ⟨⟨vertex, button, hgreedy⟩, fun a b g => ?_⟩
  have ab : ∀ n, a n = vertex n ∧ b n = button n := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have v : a n = vertex n := by
        cases n with
        | zero => exact g.1.trans at_zero.2.2.symm
        | succ t => obtain ⟨a', b'⟩ := ih t (by omega); rw [(g.2 t).1, a', b', ← toggle]
      have seen (k : ℕ) : Used a b n k ↔ k < button n := by
        rw [← button_prior]
        unfold Used
        exact exists_congr fun u => and_congr_right fun hu => by rw [(ih u hu).1,(ih u hu).2,v]
      refine ⟨v, le_antisymm ?_ ?_⟩
      · by_contra! h; exact Nat.lt_irrefl _ ((seen _).mp ((g.2 n).2.2 _ h))
      · by_contra! h; exact (g.2 n).2.1 ((seen _).mpr h)
  have eq1 : a = vertex := funext fun n => (ab n).1
  have eq2 : b = button := funext fun n => (ab n).2
  subst a; subst b
  have hmerge : ∀ n, merge n = (row n + 1, 2 ^ button n) := fun n => by
    induction n with
    | zero => simp [merge, at_zero.1, at_zero.2.1]
    | succ n ih =>
      rw [merge, ih]
      by_cases h : button n < level (row n + 1)
      · obtain ⟨r, b⟩ := (next_step n).1 h
        have hne : 2 ^ button n ≠ 2 ^ level (row n + 1) := (Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne
        simp [hne, r, b, pow_succ, mul_comm]
      · obtain ⟨r, b⟩ := (next_step n).2 h
        have e : button n = level (row n + 1) := by have := button_le n; omega
        simp [e, r, b]
  have hrep : ∀ n N, n ≤ N → ∑ i ∈ range N, digit n i * (2 ^ (i + 1) - 1) = n := fun n N hn => by
    induction n with
    | zero => simp [digit, at_zero.2.1, at_zero.2.2]
    | succ n ih =>
      let k := button n
      have hk : k < N := by dsimp [k, button]; omega
      have hpt : ∀ i, digit (n + 1) i * (2 ^ (i + 1) - 1) + (if i + 1 = k then 2 * (2 ^ (i + 1) - 1) else 0) =
          digit n i * (2 ^ (i + 1) - 1) + (if i = k then 2 ^ (i + 1) - 1 else 0) := fun i => by
        rw [digit_next]
        by_cases e : i = k
        · subst i; simp [updateDigit, k, add_mul]
        · by_cases h : i + 1 = k
          · simp [updateDigit, show button n = k from rfl, e, h, (digit_two n i).mpr h]
          · simp [updateDigit, show button n = k from rfl, e, h]
      have h := sum_congr (s₁ := range N) rfl fun i _ => hpt i
      simp only [sum_add_distrib] at h
      rw [ih (by omega), Finset.sum_ite_eq', if_pos (mem_range.mpr hk)] at h
      by_cases z : k = 0
      · simp [z] at h; exact h
      · simp_rw [show ∀ i : ℕ, i + 1 = k ↔ i = k - 1 by intro i; omega] at h
        rw [Finset.sum_ite_eq', if_pos (mem_range.mpr (by omega))] at h
        have hw : 2 ^ (k + 1) - 1 = 2 * (2 ^ (k - 1 + 1) - 1) + 1 := by
          have : 0 < 2 ^ k := by positivity
          rw [show k - 1 + 1 = k by omega, pow_succ]; omega
        omega
  refine ⟨fun n => ⟨by rw [hmerge, Nat.log2_two_pow], by rw [jump, hmerge]⟩, digit,
    ⟨fun i => by simp [digit, at_zero.2.1, at_zero.2.2],
     fun n i => by unfold digit; split_ifs <;> cases (vertex n).testBit i <;> decide,
     fun n i j h2 hj => by
       have := (digit_two n i).mp h2
       simp [digit, show j + 1 ≠ button n by omega, low_bit (by omega : j < button n)],
     fun n i j hi hj => by have := (digit_two n i).mp hi; have := (digit_two n j).mp hj; omega,
     hrep⟩,
    fun n => ⟨by rw [digit_next]; simp [updateDigit],
      fun i hi => by rw [digit_next]; simp [updateDigit, show i ≠ button n by omega, show i + 1 ≠ button n by omega],
      digit_two n, digit_next n⟩⟩

