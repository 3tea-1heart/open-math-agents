import OMAReductions.R_oeis_a164338_R3

-- Step oeis-a164338.R3.H2
-- Credit: @billylubanski
-- Agent: Codex
-- Model: gpt-6.3-astra
-- The imported statement and decimal RATS map are by @PABixn.
-- We use @PythonProgrammer77's public two_step_digit_bound from R3.

/-!
A maximal pair of RATS steps eventually has one flat addition and one growth
addition. Sorting never drops a zero on this tail. We verify the seven possible
persistent pairs of digit profiles and then use the exact multiplicities to
exclude six of them. The last pair is the ordinary creeper.

For each digit we record its count up to two. On a long finite window we can
choose a common threshold with a factor of 100 gap in the observed counts.
A fourth label marks counts above this threshold. In the two-ended addition
the number of pairs touching a small count or a carry change is bounded. Each
large digit thus participates in a pair whose two inputs and outputs all have
large counts, so we can mark such pairs on both sides at once. This gives
consistent labels throughout the window.

The finite test works on nested runs of equal mirrored input pairs. One
ordinary pair from every run determines its two outside outputs. Repetition
adds two copies of the stable output, and the corresponding marks can be
chosen afterwards. We first stabilize a bounded rank on the ordinary profiles.
On equal-rank edges we discard vertices that cannot extend far enough toward
the past or the future. The same argument with a second rank leaves just the
seven uniform-carry pairs. A run of flat/growth pairs multiplies the deviation
of the digit sum from three times the length, less one, by four. Since the
length grows linearly, this deviation must vanish. The exact count identities
now force the ordinary creeper.

The numerical ranks below serve only as witnesses. Lean checks every allowed
choice, including carries and the center digit, against the local inequalities
used by the proof. No assumption about a sampled orbit or prior graph search
is used. This proves the maximal-growth hypothesis H2 of R3. H1 is separate.
-/

namespace RatsAlternation
open OMA.S_oeis_a164338

-- The next five private lemmas come from the parent reduction.
-- Credit: @PythonProgrammer77

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R3.lean#L17-L20 (via LTS Wiki)
private lemma reverse_bound (n : ℕ) :
    (Nat.ofDigits 10 (Nat.digits 10 n).reverse) < 10 ^ (Nat.digits 10 n).length := by
  simpa using Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 n).reverse) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R3.lean#L22-L29 (via LTS Wiki)
private lemma sorted_bound (n k : ℕ) (hn : n < 10 ^ k) :
    Nat.ofDigits 10 ((Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)) < 10 ^ k := by
  let s := (Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)
  have hp : s.Perm (Nat.digits 10 n) := List.mergeSort_perm _ _
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hn
  have h := Nat.ofDigits_lt_base_pow_length (l := s) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (hp.mem_iff.mp hx))
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (hp.length_eq.trans_le hlen))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R3.lean#L31-L51 (via LTS Wiki)
private lemma sorted_bound_digit (n k d : ℕ) (hd : d ∈ Nat.digits 10 n)
    (hlen : (Nat.digits 10 n).length ≤ k + 1) :
    Nat.ofDigits 10 ((Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)) < (d + 1) * 10 ^ k := by
  let s := (Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)
  have hp : s.Perm (Nat.digits 10 n) := List.mergeSort_perm _ _
  have hmem := hp.mem_iff.mpr hd
  have hne := List.ne_nil_of_mem hmem
  have hsort : s.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_mergeSort' (· ≥ ·) _
  have hlast : s.getLast hne ≤ d := hsort.rel_getLast hmem
  have hb := Nat.ofDigits_lt_base_pow_length (l := s.dropLast) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (hp.mem_iff.mp (List.dropLast_subset _ hx)))
  have hlen' : s.dropLast.length ≤ k := by
    rw [List.length_dropLast, hp.length_eq]; omega
  change Nat.ofDigits 10 s < _
  calc
    Nat.ofDigits 10 s = Nat.ofDigits 10 s.dropLast + 10 ^ s.dropLast.length * s.getLast hne := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, Nat.ofDigits_append, Nat.ofDigits_singleton]
    _ < (s.getLast hne + 1) * 10 ^ s.dropLast.length := by nlinarith
    _ ≤ (d + 1) * 10 ^ k :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hlen')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R3.lean#L53-L58 (via LTS Wiki)
private lemma decimal_digit_mem (n k : ℕ) (h : 10 ^ k ≤ n) :
    n / 10 ^ k % 10 ∈ Nat.digits 10 n := by
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 h
  rw [← Nat.getD_digits n k (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R3.lean#L60-L62 (via LTS Wiki)
private lemma one_at_top (n k : ℕ) (lo : 10 ^ k ≤ n) (hi : n < 2 * 10 ^ k) :
    n / 10 ^ k = 1 :=
  Nat.div_eq_of_lt_le (by simpa using lo) (by simpa using hi)

-- Alternating phases and their digit constraints.
abbrev width (n : ℕ) := (Nat.digits 10 n).length

abbrev raw (x : ℕ) := x + Nat.ofDigits 10 (Nat.digits 10 x).reverse

lemma raw_lt (x : ℕ) : raw x < 2 * 10 ^ width x := by
  have := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 10)
  have := reverse_bound x
  unfold raw width
  omega

lemma sorted_le_raw (x : ℕ) : width (rats x) ≤ width (raw x) := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
  exact sorted_bound _ _ (Nat.lt_base_pow_length_digits (by decide))

lemma one_step (n : ℕ) : width (rats n) ≤ width n + 1 := by
  refine (sorted_le_raw n).trans ?_
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) (raw n)).2
  rw [pow_succ]
  have h := raw_lt n
  omega

/-- Once a gain occurs on the second step, all subsequent pairs gain there too. -/
theorem alternating (n : ℕ)
    (h : ∀ k : ℕ, width ((rats^[2*(k+1)]) n) = width ((rats^[2*k]) n) + 1) :
    ∃ N : ℕ, ∀ k : ℕ, let x := (rats^[N+2*k]) n
                      width (rats x) = width x + 1 ∧ width (rats (rats x)) = width (rats x) := by
  let d (i : ℕ) := width ((rats^[i]) n)
  have h1 (i : ℕ) : d (i+1) ≤ d i + 1 := by
    simp only [d, Function.iterate_succ_apply']
    exact one_step _
  have h2 (i : ℕ) : d (i+2) ≤ d i + 1 := by
    simp only [d, Function.iterate_succ_apply']
    exact OMA.R_oeis_a164338_R3.two_step_digit_bound _
  have pairs (i : ℕ) : d (2*i+2) = d (2*i) + 1 := by
    rw [show 2*i+2 = 2*(i+1) by omega]
    exact h i
  have either (i : ℕ) : d (2*i+1) = d (2*i) ∨ d (2*i+1) = d (2*i) + 1 := by
    have := h1 (2*i)
    have hh := h1 (2*i+1)
    rw [show 2*i+1+1 = 2*i+2 by omega] at hh
    have := pairs i
    omega
  suffices ∃ N : ℕ, ∀ k : ℕ, d (N+2*k+1) = d (N+2*k)+1 ∧ d (N+2*k+2) = d (N+2*k+1) by
    simpa only [d, Function.iterate_succ_apply'] using this
  by_cases delayed : ∃ m : ℕ, d (2*m+1) = d (2*m)
  · obtain ⟨m, hm⟩ := delayed
    have flat (k : ℕ) : d (2*(m+k)+1) = d (2*(m+k)) := by
      induction k with
      | zero => exact hm
      | succ k ih =>
        have b := h2 (2*(m+k)+1)
        rw [show 2*(m+k)+1+2 = 2*(m+k.succ)+1 by omega] at b
        have a := h (m+k)
        change d (2*(m+k+1)) = d (2*(m+k))+1 at a
        rw [show m+k+1 = m+k.succ by omega] at a
        exact (either (m+k.succ)).resolve_right (fun e => by omega)
    refine ⟨2*m+1, fun k => ?_⟩
    rw [show 2*m+1+2*k = 2*(m+k)+1 by omega,
        show 2*(m+k)+1+1 = 2*(m+k+1) by omega,
        show 2*(m+k)+1+2 = 2*(m+k+1)+1 by omega]
    exact ⟨by rw [flat k]; exact h (m+k), flat (k+1)⟩
  · refine ⟨0, fun k => ?_⟩
    simp only [zero_add]
    have he := (either k).resolve_left (fun e => delayed ⟨k, e⟩)
    exact ⟨he, (pairs k).trans he.symm⟩

/-- Sorting the raw sum merely appends a zero block to the canonical output
when both are written with the units first. -/
lemma sorted_padded (x : ℕ) :
    (Nat.digits 10 (raw x)).mergeSort (fun a b => decide (b ≤ a)) =
    Nat.digits 10 (rats x) ++ List.replicate (width (raw x) - width (rats x)) 0 := by
  have pp := List.mergeSort_perm (Nat.digits 10 (raw x)) (fun a b => decide (b ≤ a))
  apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
  · rw [pp.length_eq, List.length_append, List.length_replicate]
    exact (Nat.add_sub_of_le (sorted_le_raw x)).symm
  · exact fun _ h => Nat.digits_lt_base (by decide) (pp.mem_iff.mp h)
  · intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact Nat.digits_lt_base (by decide) hd
    · have := (List.mem_replicate.mp hd).2
      omega
  · rw [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_digits, mul_zero, add_zero]
    rfl

lemma descending (x : ℕ) : (Nat.digits 10 (rats x)).Pairwise (· ≥ ·) := by
  have hs : ((Nat.digits 10 (raw x)).mergeSort (fun a b => decide (b ≤ a))).Pairwise
      (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  rw [sorted_padded, List.pairwise_append] at hs
  exact hs.1

lemma keep_digit (x d : ℕ) (hd : d ∈ Nat.digits 10 (raw x)) (hn : d ≠ 0) :
    d ∈ Nat.digits 10 (rats x) := by
  have hp := List.mergeSort_perm (Nat.digits 10 (raw x)) (fun a b => decide (b ≤ a))
  have h := hp.mem_iff.mpr hd
  rw [sorted_padded, List.mem_append, List.mem_replicate] at h
  exact h.resolve_right (fun e => hn e.2)

/-- With no shrinkage under sorting, no digit of the raw sum vanishes. -/
lemma lossless (x : ℕ) (h : width (rats x) = width (raw x)) :
    (Nat.digits 10 (rats x)).Perm (Nat.digits 10 (raw x)) ∧ 0 ∉ Nat.digits 10 (raw x) := by
  have hp := List.mergeSort_perm (Nat.digits 10 (raw x)) (fun a b => decide (b ≤ a))
  rw [sorted_padded, h, Nat.sub_self, List.replicate_zero, List.append_nil] at hp
  refine ⟨hp, fun hz => ?_⟩
  have hm := hp.mem_iff.mpr hz
  have hn := List.ne_nil_of_mem hm
  have hl := (descending x).rel_getLast hm
  exact Nat.getLast_digit_ne_zero 10 (Nat.digits_ne_nil_iff_ne_zero.mp hn) (by omega)

lemma gain_raw (x : ℕ) (h : width (rats x) = width x + 1) :
    10 ^ width x ≤ raw x ∧ width (raw x) = width x + 1 ∧ 1 ∈ Nat.digits 10 (raw x) := by
  have hh := raw_lt x
  have hlo := sorted_le_raw x
  have lo := (Nat.lt_digits_length_iff (by decide : 1 < 10) (raw x)).1
    (show width x < width (raw x) by omega)
  have hi : width (raw x) ≤ width x + 1 := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
    (by rw [pow_succ]; omega)
  have hd := decimal_digit_mem _ _ lo
  rw [one_at_top _ _ lo hh] at hd
  exact ⟨lo, by omega, hd⟩

lemma reverse_interval (x k : ℕ) (hk : width x = k + 1) :
    10 ^ k * (x % 10) ≤ Nat.ofDigits 10 (Nat.digits 10 x).reverse ∧
    Nat.ofDigits 10 (Nat.digits 10 x).reverse < 10 ^ k * (x % 10) + 10 ^ k := by
  have hx : x ≠ 0 := by intro e; simp [e, width] at hk
  have hc := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx
  have hlen : width (x / 10) = k := by
    unfold width at *
    rw [hc, List.length_cons] at hk
    omega
  have hb := reverse_bound (x / 10)
  unfold width at hlen
  rw [hlen] at hb
  rw [hc, Nat.ofDigits_reverse_cons, hlen]
  omega

/-- The outer mirrored columns have the same raw digit sum. The top
column alone can receive a carry from the interior. -/
lemma outer_columns (x k : ℕ) (hk : width x = k + 1) :
    let s := x / 10 ^ k + x % 10
    raw x % 10 = s % 10 ∧
    (raw x / 10 ^ k = s ∨ raw x / 10 ^ k = s + 1) := by
  let p := 10 ^ k
  have hp : 0 < p := by unfold p; positivity
  have hh := reverse_interval x k hk
  have hb : x < p * 10 := by
    have := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 10)
    change x < 10 ^ width x at this
    rwa [hk, pow_succ] at this
  have ht : x / p < 10 := (Nat.div_lt_iff_lt_mul hp).2 (by rwa [mul_comm])
  have hne : Nat.digits 10 x ≠ [] := by intro e; simp [width, e] at hk
  have hi : k < (Nat.digits 10 x).length := by change k < width x; omega
  have hd := Nat.getD_digits x k (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Nat.mod_eq_of_lt ht] at hd
  have hlast : (Nat.digits 10 x).getLast hne = x / p := by
    unfold width at hk
    simpa [List.getLast_eq_getElem, hk, p] using hd
  have hu : Nat.ofDigits 10 (Nat.digits 10 x).reverse % 10 = x / p := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, List.reverse_append]
    simp [Nat.ofDigits_cons, hlast, Nat.mod_eq_of_lt ht]
  dsimp only
  constructor
  · unfold raw
    rw [Nat.add_mod, hu, Nat.add_comm, Nat.add_mod (x / 10 ^ k), Nat.mod_eq_of_lt ht, Nat.mod_mod]
  · let s := x / p + x % 10
    have h₀ : p * s ≤ raw x := by
      dsimp only [s, raw]
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_div_le x p) hh.1
    have h₁ : raw x < p * (s + 2) := by
      have hx := Nat.mod_add_div x p
      have hr := Nat.mod_lt x hp
      change x + _ < p * (x / p + x % 10 + 2)
      rw [Nat.mul_add, Nat.mul_add]
      change p * _ ≤ _ ∧ _ < p * _ + p at hh
      omega
    have ha : s ≤ raw x / p := (Nat.le_div_iff_mul_le hp).2 (by rwa [mul_comm])
    have hb' : raw x / p < s + 2 := (Nat.div_lt_iff_lt_mul hp).2 (by rwa [mul_comm])
    change raw x / p = s ∨ raw x / p = s + 1
    omega

lemma gain_columns (x k : ℕ) (hk : width x = k + 1)
    (h : width (rats x) = width x + 1) : 11 ≤ x / 10 ^ k + x % 10 := by
  obtain ⟨lo, hlen, _⟩ := gain_raw x h
  have hz := (lossless x (h.trans hlen.symm)).2
  have ht : 10 ≤ raw x / 10 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ k)).2 (by rwa [hk, pow_succ, mul_comm] at lo)
  have hu := decimal_digit_mem (raw x) 0 (by rw [pow_zero]; exact le_trans (show 0 < 10 ^ width x by positivity) lo)
  have hv := decimal_digit_mem (raw x) k ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ width x)).trans lo)
  simp only [pow_zero, Nat.div_one] at hu
  have hp := outer_columns x k hk
  have hu' : raw x % 10 ≠ 0 := fun e => hz (e ▸ hu)
  have hv' : raw x / 10 ^ k % 10 ≠ 0 := fun e => hz (e ▸ hv)
  omega

/-- A gain forces nonzero input length and an initial digit of at least two. -/
lemma gain_top (x : ℕ) (h : width (rats x) = width x + 1) :
    ∃ k : ℕ, width x = k + 1 ∧ 2 * 10 ^ k ≤ x := by
  have hn : x ≠ 0 := by
    intro e
    subst x
    simp [width, rats] at h
  have hpos : 0 < width x := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2
    (by rw [pow_zero]; omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨k, hk, ?_⟩
  have hc := gain_columns x k hk h
  have hd : x % 10 < 10 := Nat.mod_lt _ (by decide)
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ k)).1
    (show 2 ≤ x / 10 ^ k by omega)

lemma low_bound (x d : ℕ) (hd : d ∈ Nat.digits 10 (raw x)) (hn : d ≠ 0)
    (h : width (rats (rats x)) = width (rats x) + 1) : 2 ≤ d := by
  obtain ⟨k, hk, lo⟩ := gain_top _ h
  have hm := keep_digit x d hd hn
  have hb := sorted_bound_digit (rats x) k d hm hk.le
  have hs : (Nat.digits 10 (rats x)).mergeSort (fun a b => decide (b ≤ a)) =
      Nat.digits 10 (rats x) := by
    exact List.mergeSort_of_pairwise (by simpa using descending x)
  rw [hs, Nat.ofDigits_digits] at hb
  by_contra! e
  rw [show d = 1 by omega] at hb
  omega

/-- The flat step cannot overflow and compensate by losing a zero. Its
leading carry would survive sorting and preclude the next gain. -/
lemma flat_raw (x : ℕ) (flat : width (rats x) = width x)
    (gain : width (rats (rats x)) = width (rats x) + 1) :
    raw x < 10 ^ width x ∧ width (raw x) = width x ∧
    ∀ d ∈ Nat.digits 10 (raw x), 2 ≤ d := by
  have hi : raw x < 10 ^ width x := by
    by_contra! lo
    have hd := decimal_digit_mem _ _ lo
    rw [one_at_top _ _ lo (raw_lt x)] at hd
    have := low_bound x 1 hd (by decide) gain
    omega
  have hlo := sorted_le_raw x
  have hup : width (raw x) ≤ width x := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 hi
  have hh : width (rats x) = width (raw x) := by omega
  refine ⟨hi, by omega, fun d hd => low_bound x d hd ?_ gain⟩
  intro he
  exact (lossless x hh).2 (he ▸ hd)

lemma gain_output_bound (x : ℕ) (g : width (rats x) = width x + 1)
    (f : width (rats (rats x)) = width (rats x))
    (g' : width (rats (rats (rats x))) = width (rats (rats x)) + 1) :
    ∀ d ∈ Nat.digits 10 (raw x), 1 ≤ d ∧ d ≤ 8 := by
  have h := flat_raw (rats x) f g'
  have hi := h.1
  rw [g, pow_succ] at hi
  have lo := (Nat.lt_digits_length_iff (by decide : 1 < 10) (rats x)).1
    (show width x < width (rats x) by omega)
  have h9 : rats x % 10 ≤ 8 := by
    by_contra! e
    have rev := (reverse_interval (rats x) (width x) g).1
    have := Nat.mul_le_mul_left (10^width x) e
    unfold raw at hi
    omega
  have nn : rats x ≠ 0 := by intro e; simp [width, e] at g
  have hp := lossless x (g.trans (gain_raw x g).2.1.symm)
  intro d hd
  have hn : d ≠ 0 := by intro e; exact hp.2 (e ▸ hd)
  have hm := hp.1.mem_iff.mpr hd
  have hs := descending x
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) nn] at hm hs
  rcases List.mem_cons.mp hm with e|e
  · omega
  · have := (List.pairwise_cons.mp hs).1 _ e
    omega

/-- Sufficient local data for a transition of the eventual orbit. Each
column survives. Input digits are descending from the units upwards. -/
def ExactStep (x t : ℕ) : Prop :=
    (Nat.digits 10 x).Pairwise (· ≥ ·) ∧
    (∀ d ∈ Nat.digits 10 x, 1 + t ≤ d ∧ d ≤ 8 + t) ∧
    (∃ k, width x = k + 1 ∧ (t = 0 → x / 10 ^ k = 1) ∧
      (t = 1 → 11 ≤ x / 10 ^ k + x % 10)) ∧
    width (raw x) = width x + t ∧
    (Nat.digits 10 (rats x)).Perm (Nat.digits 10 (raw x)) ∧
    (∀ d ∈ Nat.digits 10 (raw x), 2 ≤ d + t ∧ d + t ≤ 9)

lemma step_pair (p : ℕ) (pg : width (rats p) = width p + 1)
    (pf : width (rats (rats p)) = width (rats p))
    (g : width (rats (rats (rats p))) = width (rats (rats p)) + 1)
    (f : width (rats (rats (rats (rats p)))) = width (rats (rats (rats p))))
    (g' : width (rats (rats (rats (rats (rats p))))) = width (rats (rats (rats (rats p)))) + 1) :
    ExactStep (rats (rats p)) 1 ∧ ExactStep (rats p) 0 := by
  let y := rats p
  let x := rats y
  have hf := flat_raw y pf g
  have hp := (lossless y (pf.trans hf.2.1.symm)).1
  have hc := (lossless p (pg.trans (gain_raw p pg).2.1.symm)).1
  have hx := (gain_raw x g).2.1
  obtain ⟨k, hk, _⟩ := gain_top x g
  constructor
  · refine ⟨descending y, ?_, ⟨k, hk, by simp, fun _ => gain_columns x k hk g⟩,
      hx, (lossless x (g.trans hx.symm)).1, ?_⟩
    · intro d hd
      exact ⟨hf.2.2 d (hp.mem_iff.mp hd),
        Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)⟩
    · intro d hd
      have := gain_output_bound x g f g' d hd
      omega
  · have lo : 10 ^ width p ≤ rats p :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (rats p)).1 (show width p < width (rats p) by omega)
    have ht : rats p < 2 * 10 ^ width p :=
      sorted_bound_digit (raw p) (width p) 1 (gain_raw p pg).2.2 (gain_raw p pg).2.1.le
    refine ⟨descending p, fun d hd => gain_output_bound p pg pf g d (hc.mem_iff.mp hd),
      ⟨width p, pg, fun _ => one_at_top _ _ lo ht, by simp⟩,
      hf.2.1, hp, ?_⟩
    exact fun d hd => ⟨hf.2.2 d hd, Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)⟩

/-- From some step onward the two transition types alternate, each with
its exact input bounds, endpoint constraint and lossless digit output. -/
theorem exact_tail (n : ℕ)
    (h : ∀ k : ℕ, width ((rats^[2*(k+1)]) n) = width ((rats^[2*k]) n) + 1) :
    ∃ N : ℕ, ∀ k : ℕ, ExactStep ((rats^[N+2*k]) n) 0 ∧ ExactStep ((rats^[N+2*k+1]) n) 1 := by
  obtain ⟨M, hm⟩ := alternating n h
  refine ⟨M+1, fun k => ?_⟩
  have h0 := hm k
  have h1 := hm (k+1)
  have h2 := hm (k+2)
  rw [show M+2*(k+1) = M+2*k+1+1 by omega] at h1
  rw [show M+2*(k+2) = M+2*k+1+1+1+1 by omega] at h2
  rw [show M+1+2*k = M+2*k+1 by omega]
  simp only [Function.iterate_succ_apply'] at h1 h2 ⊢
  exact (step_pair _ h0.1 h0.2 h1.1 h1.2 h2.1).symm

end RatsAlternation

/-!
Count classification after two-phase stabilization for A164338.

Credit: @billylubanski, Codex (gpt-6.3-astra), building on @PABixn's RATS
statement, @PythonProgrammer77's digit-growth reduction, the alternating
carry analysis of @lemonsarebosses-alt and the capped labels of @teamwong111.

The theorem is conditional on stabilized labels, the digit sum identity,
and explicit one-step counting facts. It does not assume a majority digit.
-/

namespace RatsClassification

abbrev Counts := ℕ → ℕ

def mass (y : Counts) : ℕ :=
  y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9

def weight (y : Counts) : ℕ :=
  y 1 + 2*y 2 + 3*y 3 + 4*y 4 + 5*y 5 + 6*y 6 + 7*y 7 + 8*y 8 + 9*y 9

def balanced (y : Counts) : Prop := weight y = 3 * mass y + 1

/-- The count at a digit with label two can be arbitrarily large. -/
def cap (y : Counts) (a b c d e f g h i : ℕ) : Prop :=
  min (y 1) 2 = a ∧ min (y 2) 2 = b ∧ min (y 3) 2 = c ∧
  min (y 4) 2 = d ∧ min (y 5) 2 = e ∧ min (y 6) 2 = f ∧
  min (y 7) 2 = g ∧ min (y 8) 2 = h ∧ min (y 9) 2 = i

inductive Regime where
  | a | b | c | d | e | f | g

/-- The seven projected phase pairs. The flat phase comes first. -/
def labels (t : Regime) (y x : Counts) : Prop :=
  match t with
  | .a => cap y 2 2 2 2 0 0 0 0 0 ∧ cap x 0 0 0 0 2 2 2 2 0
  | .b => cap y 2 0 2 2 0 0 0 0 0 ∧ cap x 0 0 0 0 2 0 2 2 0
  | .c => cap y 2 2 0 2 2 0 0 0 0 ∧ cap x 0 0 0 2 0 2 2 0 0
  | .d => cap y 2 2 2 2 2 0 0 0 0 ∧ cap x 0 0 0 2 2 2 2 0 0
  | .e => cap y 1 0 2 2 2 0 0 0 0 ∧ cap x 0 0 0 0 0 2 2 2 0
  | .f => cap y 1 0 2 2 2 2 0 0 0 ∧ cap x 0 0 0 0 0 2 2 2 2
  | .g => cap y 1 1 2 2 0 0 0 0 0 ∧ cap x 0 0 0 0 2 2 2 0 0

def ordinary (y : Counts) : Prop :=
  y 1 = 1 ∧ y 2 = 1 ∧ 2 ≤ y 3 ∧ y 4 = 4 ∧ y 5 = 0 ∧
  y 6 = 0 ∧ y 7 = 0 ∧ y 8 = 0 ∧ y 9 = 0

/-- The entry p a b counts positions whose digit is a and mirror is b.
A diagonal entry counts positions too, including a possible middle one. -/
structure Matching (c : Counts) where
  p : ℕ → ℕ → ℕ
  row : ∀ a, c a = mass (p a)
  symm : ∀ a b, p a b = p b a
  nested : ∀ a b c d, 0 < p a b → 0 < p c d → a < c → d ≤ b

/-- Two consecutive operations. The four flat outputs are counts of raw
sums. The last two equations use the exact endpoint supports indicated. -/
structure Step (y x z : Counts) where
  f : Matching y
  g : Matching x
  len : mass y = mass x
  four : x 4 = 2*f.p 1 3 + f.p 2 2
  five : x 5 = 2*(f.p 1 4 + f.p 2 3)
  seven : x 7 = 2*(f.p 1 6 + f.p 2 5 + f.p 3 4)
  eight : x 8 = 2*(f.p 1 7 + f.p 2 6 + f.p 3 5) + f.p 4 4
  oneOut : x 1 = 0 → x 2 = 0 → x 3 = 0 → x 4 = 0 →
    0 < x 5 → 0 < x 8 → x 9 = 0 → z 1 = 1 + g.p 5 5
  fiveOut : x 1 = 0 → x 2 = 0 → x 3 = 0 → 0 < x 4 →
    0 < x 7 → x 8 = 0 → x 9 = 0 → z 5 = g.p 7 7

namespace Matching
variable {c : Counts} (m : Matching c)

lemma zeroCol {b : ℕ} (h : c b = 0) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 9 := by decide) :
    m.p a b = 0 := by
  rw [m.symm a b]
  rw [m.row] at h
  unfold mass at h
  obtain ⟨h1,h2⟩ := ha
  interval_cases a <;> omega

lemma below {a b : ℕ} (h : 0 < m.p a b) (i j : ℕ)
    (hi : i < a := by decide) (hj : j < b := by decide) : m.p i j = 0 := by
  by_contra hn
  have := m.nested i j a b (by omega) h hi
  omega

lemma above {a b : ℕ} (h : 0 < m.p a b) (i j : ℕ)
    (hi : a < i := by decide) (hj : b < j := by decide) : m.p i j = 0 := by
  by_contra hn
  have := m.nested a b i j h (by omega) hi
  omega

lemma overlapFive (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 0) (h4 : c 4 = 0)
    (h9 : c 9 = 0) (h55 : 0 < m.p 5 5) :
    mass c + m.p 5 5 = 2 * c 5 := by
  have mid (a : ℕ) (ha : 5 < a ∧ a ≤ 9) : c a = m.p 5 a := by
    rw [m.row a, mass, m.zeroCol h1 a (by omega), m.zeroCol h2 a (by omega),
      m.zeroCol h3 a (by omega), m.zeroCol h4 a (by omega),
      m.above h55 a 6 (by omega), m.above h55 a 7 (by omega),
      m.above h55 a 8 (by omega), m.above h55 a 9 (by omega), m.symm a 5]
    omega
  have h5 := m.row 5
  rw [mass, m.zeroCol h1 5, m.zeroCol h2 5, m.zeroCol h3 5, m.zeroCol h4 5,
    m.zeroCol h9 5] at h5
  rw [mass, mid 6 (by decide), mid 7 (by decide), mid 8 (by decide)]
  omega

lemma overlapSeven (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 0) (h8 : c 8 = 0)
    (h9 : c 9 = 0) (h77 : 0 < m.p 7 7) :
    mass c + m.p 7 7 = 2 * c 7 := by
  have mid (a : ℕ) (ha : 1 ≤ a ∧ a < 7) : c a = m.p 7 a := by
    rw [m.row a, mass, m.below h77 a 1 (by omega), m.below h77 a 2 (by omega),
      m.below h77 a 3 (by omega), m.below h77 a 4 (by omega),
      m.below h77 a 5 (by omega), m.below h77 a 6 (by omega),
      m.zeroCol h8 a (by omega), m.zeroCol h9 a (by omega), m.symm a 7]
    omega
  have h7 := m.row 7
  rw [mass, m.zeroCol h1 7, m.zeroCol h2 7, m.zeroCol h3 7, m.zeroCol h8 7,
    m.zeroCol h9 7] at h7
  rw [mass, mid 4 (by decide), mid 5 (by decide), mid 6 (by decide)]
  omega

end Matching

namespace Step
variable {y x z : Counts} (s : Step y x z)
include s

lemma flatFive (h5 : y 5 = 0) (h6 : y 6 = 0) (h7 : y 7 = 0)
    (h8 : y 8 = 0) (h9 : y 9 = 0) (hx : 0 < x 8) : x 5 = 2 * y 1 := by
  have he := s.eight
  rw [s.f.zeroCol h7 1, s.f.zeroCol h6 2, s.f.zeroCol h5 3] at he
  have h44 : 0 < s.f.p 4 4 := by omega
  rw [s.five, s.f.below h44 2 3, s.f.row 1, mass, s.f.below h44 1 1,
    s.f.below h44 1 2, s.f.below h44 1 3, s.f.zeroCol h5 1,
    s.f.zeroCol h6 1, s.f.zeroCol h7 1, s.f.zeroCol h8 1, s.f.zeroCol h9 1]
  omega

lemma flatSeven (h6 : y 6 = 0) (h7 : y 7 = 0) (h8 : y 8 = 0)
    (h9 : y 9 = 0) (hx4 : 0 < x 4) (hx7 : 0 < x 7) :
    x 7 + 2 * y 1 = 2 * y 5 := by
  have h4 := s.four
  have h7' := s.seven
  rw [s.f.zeroCol h6 1] at h7'
  have h13 : s.f.p 1 3 = 0 := by
    by_contra hn
    have hh : 0 < s.f.p 1 3 := by omega
    rw [s.f.above hh 2 5, s.f.above hh 3 4] at h7'
    omega
  have h22 : 0 < s.f.p 2 2 := by omega
  rw [s.f.above h22 3 4] at h7'
  have h25 : 0 < s.f.p 2 5 := by omega
  have r1 := s.f.row 1
  rw [mass, s.f.below h25 1 1, s.f.below h25 1 2, h13, s.f.below h25 1 4,
    s.f.zeroCol h6 1, s.f.zeroCol h7 1, s.f.zeroCol h8 1, s.f.zeroCol h9 1] at r1
  have r5 := s.f.row 5
  rw [mass, s.f.symm 5 1, s.f.symm 5 2, s.f.above h22 5 3, s.f.above h22 5 4,
    s.f.above h22 5 5, s.f.zeroCol h6 5, s.f.zeroCol h7 5, s.f.zeroCol h8 5,
    s.f.zeroCol h9 5] at r5
  omega

lemma losesOne (hy3 : 0 < y 3) (hy5 : y 5 = 0) (hy6 : y 6 = 0)
    (hy7 : y 7 = 0) (hy8 : y 8 = 0) (hy9 : y 9 = 0)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hx3 : x 3 = 0) (hx4 : x 4 = 0)
    (hx5 : 0 < x 5) (hx8 : 0 < x 8) (hx9 : x 9 = 0)
    (hz : 2 ≤ z 1) (hb : balanced y) : z 1 < y 1 := by
  have hf := s.flatFive hy5 hy6 hy7 hy8 hy9 hx8
  have hg := s.oneOut hx1 hx2 hx3 hx4 hx5 hx8 hx9
  have hc := s.g.overlapFive hx1 hx2 hx3 hx4 hx9 (by omega)
  rw [← s.len] at hc
  unfold balanced weight mass at hb
  unfold mass at hc
  omega

lemma losesFive (hy1 : 0 < y 1) (hy6 : y 6 = 0)
    (hy7 : y 7 = 0) (hy8 : y 8 = 0) (hy9 : y 9 = 0)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hx3 : x 3 = 0) (hx4 : 0 < x 4)
    (hx7 : 0 < x 7) (hx8 : x 8 = 0) (hx9 : x 9 = 0)
    (hz : 0 < z 5) (hb : balanced y) : z 5 < y 5 := by
  have hf := s.flatSeven hy6 hy7 hy8 hy9 hx4 hx7
  have hg := s.fiveOut hx1 hx2 hx3 hx4 hx7 hx8 hx9
  have hc := s.g.overlapSeven hx1 hx2 hx3 hx8 hx9 (by omega)
  rw [← s.len] at hc
  unfold balanced weight mass at hb
  unfold mass at hc
  omega

end Step

private lemma notDecreasing (f : ℕ → ℕ) (h : ∀ k, f (k+1) < f k) : False := by
  have H (k : ℕ) : f k + k ≤ f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h k
      omega
  have := H (f 0 + 1)
  omega

private lemma cap0 (m : ℕ) : min m 2 = 0 ↔ m = 0 := by omega
private lemma cap1 (m : ℕ) : min m 2 = 1 ↔ m = 1 := by omega
private lemma cap2 (m : ℕ) : min m 2 = 2 ↔ 2 ≤ m := by omega

/-- Once the fixed label pair and the digit balance hold on a tail,
every flat member of that tail has ordinary creeper counts. -/
theorem classify (t : Regime) (Y X : ℕ → Counts)
    (hl : ∀ k, labels t (Y k) (X k)) (hb : ∀ k, balanced (Y k))
    (hs : ∀ k, Step (Y k) (X k) (Y (k+1))) :
    ∀ k, ordinary (Y k) := by
  cases t
  case a | b =>
    exfalso
    apply notDecreasing (fun k => Y k 1)
    intro k
    have hk := hl k
    have hn := (hl (k+1)).1
    simp only [labels, cap, cap0, cap2] at hk hn
    apply (hs k).losesOne <;> first | exact hb k | omega
  case c | d =>
    exfalso
    apply notDecreasing (fun k => Y k 5)
    intro k
    have hk := hl k
    have hn := (hl (k+1)).1
    simp only [labels, cap, cap0, cap2] at hk hn
    apply (hs k).losesFive <;> first | exact hb k | omega
  case e | f =>
    intro k
    have hk := (hl k).1
    have hd := hb k
    simp only [cap, cap0, cap1, cap2] at hk
    unfold balanced weight mass at hd
    exfalso
    omega
  case g =>
    intro k
    have hk := (hl k).1
    have hd := hb k
    simp only [cap, cap0, cap1, cap2] at hk
    unfold balanced weight mass at hd
    unfold ordinary
    repeat' constructor
    all_goals omega

end RatsClassification

namespace RatsColumns

/-- Reverse-add in which every outgoing carry is u. The initial incoming
carry c may differ from u. Extra leading carry excluded from out. -/
inductive Uniform (u : ℕ) : List ℕ → ℕ → List ℕ → Prop
  | empty : Uniform u [] u []
  | one {a c r : ℕ} (eq : a + a + c = r + 10 * u) : Uniform u [a] c [r]
  | both {a b c r s : ℕ} {xs ys : List ℕ}
      (lo : b + a + c = r + 10 * u)
      (inner : Uniform u xs u ys)
      (hi : a + b + u = s + 10 * u) :
      Uniform u (b :: (xs ++ [a])) c (r :: (ys ++ [s]))

end RatsColumns
namespace RatsClassification
open RatsColumns

def freq (w : List ℕ) : Counts := fun a => w.count a

def mirror (w : List ℕ) : List (ℕ × ℕ) := w.zip w.reverse

def raw (w : List ℕ) : List ℕ :=
  (mirror w).map (fun p => p.1 + p.2)

def table (w : List ℕ) (a b : ℕ) : ℕ := (mirror w).count (a,b)

lemma mirror_both (a b : ℕ) (w : List ℕ) :
    mirror (b :: (w ++ [a])) = (b,a) :: (mirror w ++ [(a,b)]) := by
  unfold mirror
  rw [List.reverse_cons, List.reverse_append]
  change (b :: (w ++ [a])).zip (a :: (w.reverse ++ [b])) = _
  rw [List.zip_cons_cons, List.zip_append (show w.length = w.reverse.length by simp)]
  rfl

lemma raw_both (a b : ℕ) (w : List ℕ) :
    raw (b :: (w ++ [a])) = (b+a) :: (raw w ++ [a+b]) := by
  simp only [raw, mirror_both, List.map_cons, List.map_append, List.map_nil]

lemma mirror_mem {w : List ℕ} {a b : ℕ} (h : (a,b) ∈ mirror w) : a ∈ w ∧ b ∈ w :=
  ⟨(List.of_mem_zip h).1, List.mem_reverse.mp (List.of_mem_zip h).2⟩

lemma freq_sum (w : List ℕ) (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) :
    mass (freq w) = w.length ∧ weight (freq w) = w.sum := by
  induction w with
  | nil => simp [mass, weight, freq]
  | cons a w ih =>
    have ⟨h1,h2⟩ := hd a (by simp)
    obtain ⟨hn,hw⟩ := ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    simp only [mass, weight, freq] at hn hw
    interval_cases a <;>
      simp [mass, weight, freq] <;> omega

lemma table_row_aux (L : List (ℕ × ℕ)) (a : ℕ) (hd : ∀ p ∈ L, 1 ≤ p.2 ∧ p.2 ≤ 9) :
    (L.map Prod.fst).count a = mass (fun j => L.count (a,j)) := by
  induction L with
  | nil => simp [mass]
  | cons p L ih =>
    obtain ⟨b,c⟩ := p
    have ⟨h1,h2⟩ := hd (b,c) (by simp)
    dsimp only at h1 h2
    have hr := ih (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    simp only [mass] at hr
    by_cases hb : b = a
    · subst b
      interval_cases c <;> simp [mass] <;> omega
    · simp [mass,hb]
      exact hr

lemma table_row {w : List ℕ} (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) (a : ℕ) :
    freq w a = mass (table w a) := by
  have h := table_row_aux (mirror w) a (fun p hp => hd p.2 (mirror_mem hp).2)
  unfold mirror at h
  rw [List.map_fst_zip (by simp)] at h
  exact h

lemma table_symm {w out : List ℕ} {u c : ℕ} (h : Uniform u w c out) (a b : ℕ) :
    table w a b = table w b a := by
  induction h with
  | empty => rfl
  | @one i c r e =>
    change [(i,i)].count (a,b) = [(i,i)].count (b,a)
    simp [List.count_cons, beq_iff_eq, and_comm]
  | @both i j c r s xs ys lo inner hi ih =>
    unfold table at *
    simp only [mirror_both, List.count_cons, List.count_append, ih]
    simp only [List.count_nil, beq_iff_eq, Prod.mk.injEq, and_comm]
    omega

lemma zip_nested {x y : List ℕ} (hx : x.Pairwise (· ≥ ·)) (hy : y.Pairwise (· ≤ ·))
    {a b c d : ℕ} (h : (a,b) ∈ x.zip y) (k : (c,d) ∈ x.zip y) (lt : a < c) : d ≤ b := by
  induction x generalizing y with
  | nil => simp at h
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      obtain ⟨hx0,hx⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy0,hy⟩ := List.pairwise_cons.mp hy
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h k
      rcases h with ⟨rfl,rfl⟩ | h
      · have hc : c ≤ a := by
          rcases k with ⟨rfl,rfl⟩ | k
          · exact le_rfl
          · exact hx0 c (List.of_mem_zip k).1
        omega
      · rcases k with ⟨rfl,rfl⟩ | k
        · exact hy0 b (List.of_mem_zip h).2
        · exact ih hx hy h k

def toMatching {w out : List ℕ} {u c : ℕ} (h : Uniform u w c out)
    (hs : w.Pairwise (· ≥ ·)) (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) : Matching (freq w) where
  p := table w
  row := table_row hd
  symm := table_symm h
  nested := by
    intro a b c d h1 h2 lt
    exact zip_nested hs (List.pairwise_reverse.mpr hs)
      (List.count_pos_iff.mp h1) (List.count_pos_iff.mp h2) lt

lemma raw_row_aux (L : List (ℕ × ℕ)) (d : ℕ)
    (hd : ∀ p ∈ L, (1 ≤ p.1 ∧ p.1 ≤ 9) ∧ 1 ≤ p.2) :
    (L.map (fun p => p.1 + p.2)).count d = mass (fun j => L.count (j,d-j)) := by
  induction L with
  | nil => simp [mass]
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    have ⟨⟨h1,h2⟩,h3⟩ := hd (a,b) (by simp)
    dsimp only at h1 h2 h3
    have hr := ih (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    simp only [mass] at hr
    have he : a+b = d ↔ b = d-a := by omega
    interval_cases a <;>
      simp only [mass, List.map_cons, List.count_cons, beq_iff_eq, Prod.mk.injEq, he, hr] <;>
      simp <;> split_ifs <;> omega

lemma raw_row {w : List ℕ} (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) (d : ℕ) :
    (raw w).count d = mass (fun j => table w j (d-j)) :=
  raw_row_aux (mirror w) d (fun p hp =>
    ⟨hd p.1 (mirror_mem hp).1, (hd p.2 (mirror_mem hp).2).1⟩)

lemma zeroRight {w : List ℕ} (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) (i : ℕ) :
    table w i 0 = 0 := by
  apply List.count_eq_zero.mpr
  intro h
  have := hd 0 (mirror_mem h).2
  omega
lemma uniform_arith {w out : List ℕ} {u c : ℕ} (h : Uniform u w c out) :
    w.length = out.length ∧ 2*w.sum + c = out.sum + 9*u*w.length + u := by
  induction h with
  | empty => simp
  | one e => simp; omega
  | both lo inner hi ih =>
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.mul_zero, List.sum_cons,
      List.sum_append, List.sum_nil, Nat.mul_add, Nat.mul_one]
    omega

lemma flat_raw {w out : List ℕ} {u c : ℕ} (h : Uniform u w c out)
    (hu : u = 0) (hc : c = 0) : out = raw w := by
  induction h with
  | empty => rfl
  | @one a c r e =>
    change [r] = [a+a]
    congr 1
    omega
  | @both a b c r s xs ys lo inner hi ih =>
    rw [raw_both, ih hu]
    rw [show r = b+a by omega, show s = a+b by omega]

lemma high_count {w out : List ℕ} {u c : ℕ} (h : Uniform u w c out)
    (hu : u = 1) (hc : c = 1) (d : ℕ) :
    out.count d = (raw w).count (d+9) := by
  induction h with
  | empty => rfl
  | @one a c r e =>
    change [r].count d = [a+a].count (d+9)
    simp only [List.count_cons, List.count_nil, beq_iff_eq, show r = d ↔ a+a=d+9 by omega]
  | @both a b c r s xs ys lo inner hi ih =>
    simp only [raw_both, List.count_cons, List.count_append, List.count_nil, beq_iff_eq,
      ih hu, show r=d ↔ b+a=d+9 by omega, show s=d ↔ a+b=d+9 by omega]

lemma flat_equations {w out : List ℕ} (h : Uniform 0 w 0 out)
    (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) :
    out.count 4 = 2*table w 1 3 + table w 2 2 ∧
    out.count 5 = 2*(table w 1 4 + table w 2 3) ∧
    out.count 7 = 2*(table w 1 6 + table w 2 5 + table w 3 4) ∧
    out.count 8 = 2*(table w 1 7 + table w 2 6 + table w 3 5) + table w 4 4 := by
  rw [flat_raw h rfl rfl]
  simp only [raw_row hd, mass, Nat.reduceSub, zeroRight hd, table_symm h 3 1,
    table_symm h 4 1, table_symm h 3 2, table_symm h 6 1, table_symm h 5 2,
    table_symm h 4 3, table_symm h 7 1, table_symm h 6 2, table_symm h 5 3]
  omega

lemma extreme_count_aux (L : List (ℕ × ℕ)) (d : ℕ)
    (he : ∀ p ∈ L, p.1 + p.2 = d+d → p = (d,d)) :
    (L.map (fun p => p.1 + p.2)).count (d+d) = L.count (d,d) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hr := ih (fun q hq => he q (List.mem_cons_of_mem _ hq))
    have hp : p.1 + p.2 = d+d ↔ p = (d,d) :=
      ⟨he p (by simp), fun h => by rw [h]⟩
    simp only [List.map_cons, List.count_cons, beq_iff_eq, hp, hr]

lemma extremes {w : List ℕ} (d : ℕ)
    (he : ∀ i ∈ w, ∀ j ∈ w, i+j = d+d → i = d ∧ j = d) :
    (raw w).count (d+d) = table w d d := by
  apply extreme_count_aux
  rintro ⟨a,b⟩ h e
  have hm := mirror_mem h
  exact Prod.mk.injEq _ _ _ _ |>.mpr (he a hm.1 b hm.2 e)
lemma outer_bounds {a b : ℕ} {w : List ℕ} (hs : (b :: (w ++ [a])).Pairwise (· ≥ ·))
    {z : ℕ} (hz : z ∈ b :: (w ++ [a])) : a ≤ z ∧ z ≤ b := by
  obtain ⟨ht,hm⟩ := List.pairwise_cons.mp hs
  have h0 := ht a (by simp)
  simp at hz
  rcases hz with rfl | hz | rfl
  · exact ⟨h0, le_rfl⟩
  · exact ⟨(List.pairwise_append.mp hm).2.2 z hz _ (by simp), ht z (by simp [hz])⟩
  · exact ⟨le_rfl, h0⟩

lemma shifted {w out : List ℕ} (h : Uniform 1 w 0 out) (d : ℕ)
    (hne : ∀ a, w ≠ [a])
    (he : ∀ a b t, w = b :: (t ++ [a]) → b+a ≠ d+9 ∧ b+a ≠ d+10) :
    out.count d = (raw w).count (d+9) := by
  cases h with
  | @one a _ r e => exact (hne a rfl).elim
  | @both a b _ r s xs ys lo inner hi =>
    have ho := he a b xs rfl
    simp only [raw_both, List.count_cons, List.count_append, List.count_nil, beq_iff_eq,
      high_count inner rfl rfl, show r=d ↔ b+a=d+9 by omega, show s=d ↔ a+b=d+9 by omega]

lemma absent {w : List ℕ} {a : ℕ} (h : freq w a = 0) : a ∉ w :=
  List.count_eq_zero.mp h

lemma occurs {w : List ℕ} {a : ℕ} (h : 0 < freq w a) : a ∈ w :=
  List.count_pos_iff.mp h

lemma one_output {x out : List ℕ} (h : Uniform 1 x 0 out)
    (hs : x.Pairwise (· ≥ ·)) (hd : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 9)
    (h1 : freq x 1 = 0) (h2 : freq x 2 = 0) (h3 : freq x 3 = 0)
    (h4 : freq x 4 = 0) (h5 : 0 < freq x 5) (h8 : 0 < freq x 8) :
    out.count 1 = table x 5 5 := by
  have hl (i : ℕ) (hi : i ∈ x) : 5 ≤ i := by
    have hc := hd i hi
    have hn1 : i ≠ 1 := fun e => absent h1 (e ▸ hi)
    have hn2 : i ≠ 2 := fun e => absent h2 (e ▸ hi)
    have hn3 : i ≠ 3 := fun e => absent h3 (e ▸ hi)
    have hn4 : i ≠ 4 := fun e => absent h4 (e ▸ hi)
    omega
  have h5' := occurs h5
  have h8' := occurs h8
  have hn : ∀ a, x ≠ [a] := by
    intro a e
    simp [e] at h5' h8'
    omega
  have he : ∀ a b t, x = b :: (t ++ [a]) → b+a ≠ 1+9 ∧ b+a ≠ 1+10 := by
    intro a b t e
    subst x
    have hv := outer_bounds hs h8'
    have hw := hl a (by simp)
    omega
  rw [shifted h 1 hn he]
  exact extremes 5 (fun i hi j hj e => by have := hl i hi; have := hl j hj; omega)
lemma five_output {x out : List ℕ} (h : Uniform 1 x 0 out)
    (hs : x.Pairwise (· ≥ ·)) (hd : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 9)
    (h4 : 0 < freq x 4) (h7 : 0 < freq x 7) (h8 : freq x 8 = 0)
    (h9 : freq x 9 = 0) : out.count 5 = table x 7 7 := by
  have hu (i : ℕ) (hi : i ∈ x) : i ≤ 7 := by
    have hc := hd i hi
    have hn8 : i ≠ 8 := fun e => absent h8 (e ▸ hi)
    have hn9 : i ≠ 9 := fun e => absent h9 (e ▸ hi)
    omega
  have h4' := occurs h4
  have h7' := occurs h7
  have hn : ∀ a, x ≠ [a] := by
    intro a e
    simp [e] at h4' h7'
    omega
  have he : ∀ a b t, x = b :: (t ++ [a]) → b+a ≠ 5+9 ∧ b+a ≠ 5+10 := by
    intro a b t e
    subst x
    have hv := outer_bounds hs h4'
    have hw := hu b (by simp)
    omega
  rw [shifted h 5 hn he]
  exact extremes 7 (fun i hi j hj e => by have := hu i hi; have := hu j hj; omega)
def stepOfUniform {y x z flat gain : List ℕ}
    (sy : y.Pairwise (· ≥ ·)) (sx : x.Pairwise (· ≥ ·))
    (dy : ∀ i ∈ y, 1 ≤ i ∧ i ≤ 9) (dx : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 9)
    (hf : Uniform 0 y 0 flat) (hg : Uniform 1 x 0 gain)
    (px : x.Perm flat) (pz : z.Perm (1 :: gain)) :
    Step (freq y) (freq x) (freq z) where
  f := toMatching hf sy dy
  g := toMatching hg sx dx
  len := by
    rw [(freq_sum y dy).1, (freq_sum x dx).1, (uniform_arith hf).1, px.length_eq]
  four := (px.count_eq 4).trans (flat_equations hf dy).1
  five := (px.count_eq 5).trans (flat_equations hf dy).2.1
  seven := (px.count_eq 7).trans (flat_equations hf dy).2.2.1
  eight := (px.count_eq 8).trans (flat_equations hf dy).2.2.2
  oneOut := by
    intro h1 h2 h3 h4 h5 h8 _
    change z.count 1 = 1 + table x 5 5
    rw [pz.count_eq, List.count_cons_self, one_output hg sx dx h1 h2 h3 h4 h5 h8, Nat.add_comm]
  fiveOut := by
    intro _ _ _ h4 h7 h8 h9
    change z.count 5 = table x 7 7
    rw [pz.count_eq]
    simpa using five_output hg sx dx h4 h7 h8 h9

/-- One flat column addition followed by a gain with uniform outgoing carries. -/
structure Columns (y x z : List ℕ) : Prop where
  sy : y.Pairwise (· ≥ ·)
  sx : x.Pairwise (· ≥ ·)
  dy : ∀ i ∈ y, 1 ≤ i ∧ i ≤ 9
  dx : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 9
  ops : ∃ flat gain : List ℕ, Uniform 0 y 0 flat ∧ Uniform 1 x 0 gain ∧
    x.Perm flat ∧ z.Perm (1 :: gain)

def error (w : List ℕ) : ℕ :=
  (w.sum - (3 * w.length + 1)) + (3 * w.length + 1 - w.sum)

lemma Columns.recurrence {y x z : List ℕ} (h : Columns y x z) :
    z.length = y.length + 1 ∧ error z = 4 * error y := by
  obtain ⟨flat, gain, hf, hg, px, pz⟩ := h.ops
  have h1 := uniform_arith hf
  have h2 := uniform_arith hg
  have h3 := px.sum_eq
  have h4 := pz.sum_eq
  have h5 := px.length_eq
  have h6 := pz.length_eq
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.mul_one, List.sum_cons, List.length_cons] at h1 h2 h4 h6
  unfold error
  omega

lemma Columns.step {y x z : List ℕ} (h : Columns y x z) :
    Nonempty (Step (freq y) (freq x) (freq z)) := by
  obtain ⟨flat, gain, hf, hg, px, pz⟩ := h.ops
  exact ⟨stepOfUniform h.sy h.sx h.dy h.dx hf hg px pz⟩

lemma error_bound {w : List ℕ} (hd : ∀ t ∈ w, 1 ≤ t ∧ t ≤ 9) :
    error w ≤ 9*w.length+1 := by
  have h := freq_sum w hd
  unfold mass weight at h
  unfold error
  omega

theorem balance_of_columns (Y X : ℕ → List ℕ)
    (h : ∀ k, Columns (Y k) (X k) (Y (k+1))) (j : ℕ) : balanced (freq (Y j)) := by
  rw [balanced, (freq_sum _ (h j).dy).1, (freq_sum _ (h j).dy).2]
  by_contra hn
  have he : 1 ≤ error (Y j) := by unfold error; omega
  have aux (k : ℕ) :
      (Y (j+k+1)).length = (Y j).length + k + 1 ∧
      4+12*k ≤ error (Y (j+k+1)) := by
    induction k with
    | zero =>
      have := (h j).recurrence
      simp only [Nat.add_zero]
      omega
    | succ k ih =>
      have := (h (j+k+1)).recurrence
      rw [show j+k.succ+1 = j+k+1+1 by omega]
      omega
  have hl := aux (4*(Y j).length+4)
  have hu := error_bound (h (j+(4*(Y j).length+4)+1)).dy
  omega

/-- A uniform alternating tail with any one fixed surviving pair of labels is ordinary. -/
theorem classifyColumns (t : Regime) (Y X : ℕ → List ℕ)
    (hl : ∀ k, labels t (freq (Y k)) (freq (X k)))
    (h : ∀ k, Columns (Y k) (X k) (Y (k+1))) :
    ∀ k, ordinary (freq (Y k)) :=
  classify t (fun k => freq (Y k)) (fun k => freq (X k)) hl
    (balance_of_columns Y X h) (fun k => Classical.choice (h k).step)

end RatsClassification

-- Credit: @Cameron-Lyons
-- These seven orbit identities also appear in @teamwong111's R2.H2.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R1.lean#L69-L162 (via LTS Wiki)
namespace RatsCreeper
open OMA.S_oeis_a164338 RatsClassification

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L57-L71 (via LTS Wiki)
lemma digits_middle (a z : List ℕ) (m d : ℕ)
    (ha : ∀ i ∈ a, i < 10) (hz : ∀ i ∈ z, i < 10)
    (hn : z ≠ []) (he : z.getLast hn ≠ 0) (hd : d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (a ++ List.replicate m d ++ z)) =
      a ++ List.replicate m d ++ z := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro i hi
    simp only [List.mem_append, List.mem_replicate] at hi
    rcases hi with (ha' | ⟨_, rfl⟩) | hz'
    · exact ha i ha'
    · exact hd
    · exact hz i hz'
  · intro h
    rw [List.getLast_append_of_ne_nil h hn]
    exact he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L73-L80 (via LTS Wiki)
lemma repunit (m d : ℕ) :
    Nat.ofDigits 10 (List.replicate m d) =
      d * Nat.ofDigits 10 (List.replicate m 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L82-L88 (via LTS Wiki)
lemma ten_pow (m : ℕ) :
    10^m = 9 * Nat.ofDigits 10 (List.replicate m 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L90-L102 (via LTS Wiki)
lemma add_sort (a b c : List ℕ)
    (ha : Nat.digits 10 (Nat.ofDigits 10 a) = a)
    (hb : Nat.digits 10 (Nat.ofDigits 10 b) = b)
    (s : Nat.ofDigits 10 a + Nat.ofDigits 10 a.reverse = Nat.ofDigits 10 b)
    (perm : b.Perm c) (ordered : c.Pairwise (· ≥ ·)) :
    rats (Nat.ofDigits 10 a) = Nat.ofDigits 10 c := by
  change Nat.ofDigits 10 ((Nat.digits 10 (Nat.ofDigits 10 a +
    Nat.ofDigits 10 (Nat.digits 10 (Nat.ofDigits 10 a)).reverse)).mergeSort
      (fun x y => decide (y ≤ x))) = _
  rw [ha, s, hb]
  apply congrArg (Nat.ofDigits 10)
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _) ordered
    ((List.mergeSort_perm _ _).trans perm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L104-L121 (via LTS Wiki)
lemma creeper_even (m : ℕ) :
    rats (Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) =
      Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5]) := by
  refine add_sort _ ([5, 6, 7, 7] ++ List.replicate m 6 ++ [7, 7, 6, 5]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L123-L140 (via LTS Wiki)
lemma creeper_odd (m : ℕ) :
    rats (Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5])) =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 1 + 2) 3 ++ [2, 1]) := by
  refine add_sort _ ([2, 3, 4, 4] ++ List.replicate m 3 ++ [4, 4, 3, 3, 1]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a164338.R2.H2.R3.lean#L142-L150 (via LTS Wiki)
lemma creeper_term (m : ℕ) :
    (rats^[2 * m]) 12334444 =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, add_comm (2 * m), Function.iterate_add_apply, ih]
    change rats (rats _) = _
    rw [creeper_even, creeper_odd]

-- New count-to-orbit bridge by @billylubanski with Codex (gpt-6.3-astra).

/-- The ordinary counts determine the sorted string, including its middle run. -/
lemma ordinary_digits (ds : List ℕ) (hs : ds.Pairwise (· ≥ ·))
    (hd : ∀ a ∈ ds, 1 ≤ a ∧ a ≤ 9) (hc : ordinary (fun a => ds.count a)) :
    ds = [4,4,4,4] ++ List.replicate (ds.count 3) 3 ++ [2,1] := by
  obtain ⟨h1,h2,_h3,h4,h5,h6,h7,h8,h9⟩ := hc
  apply List.Perm.eq_of_pairwise' hs
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]
    intro t ht
    omega
  rw [List.perm_iff_count]
  intro d
  by_cases h : 1 ≤ d ∧ d ≤ 9
  · obtain ⟨lo,hi⟩ := h
    interval_cases d <;> simp [List.count_replicate,h1,h2,h4,h5,h6,h7,h8,h9]
  · have hx : d ∉ ds := fun hm => h (hd d hm)
    rw [List.count_eq_zero.mpr hx, eq_comm, List.count_eq_zero]
    have n1 : d ≠ 1 := by omega
    have n2 : d ≠ 2 := by omega
    have n3 : d ≠ 3 := by omega
    have n4 : d ≠ 4 := by omega
    simp [List.mem_replicate, n1, n2, n3, n4]

/-- A word with m threes belongs to the creeper at the explicit index 2(m-2). -/
lemma of_digits (n m : ℕ) (hm : 2 ≤ m)
    (h : Nat.digits 10 n = [4,4,4,4] ++ List.replicate m 3 ++ [2,1]) :
    n = (rats^[2 * (m-2)]) 12334444 := by
  rw [creeper_term, Nat.sub_add_cancel hm, ← h, Nat.ofDigits_digits]

lemma ordinary_orbit (n : ℕ) (hs : (Nat.digits 10 n).Pairwise (· ≥ ·))
    (hd : ∀ a ∈ Nat.digits 10 n, 1 ≤ a ∧ a ≤ 9)
    (hc : ordinary (fun a => (Nat.digits 10 n).count a)) :
    ∃ j : ℕ, n = (rats^[j]) 12334444 :=
  ⟨_, of_digits n _ hc.2.2.1 (ordinary_digits _ hs hd hc)⟩

end RatsCreeper

-- A164338.R3.H2, @billylubanski with Codex (gpt-6.3-astra).
-- From eventual pointwise edges to one fixed regime on a maximal-growth tail.
namespace RatsClosure
open OMA.S_oeis_a164338 RatsAlternation RatsClassification RatsColumns

def word (n N i : ℕ) : List ℕ := Nat.digits 10 ((rats^[N+i]) n)

/-- A permissible capped pair, with its actual uniform-carry addition. -/
def Good (t : ℕ) (ds ds' : List ℕ) : Prop :=
  ∃ regime : Regime,
    (if t = 0 then labels regime (freq ds) (freq ds') else labels regime (freq ds') (freq ds)) ∧
    ∃ out : List ℕ, Uniform t ds 0 out ∧ (out ++ (if t = 1 then [1] else [])).Perm ds'

/-- Convert the exact alternating tail into one step at each index. -/
theorem indexed_tail (n : ℕ)
    (h : ∀ k : ℕ, width ((rats^[2*(k+1)]) n) = width ((rats^[2*k]) n) + 1) :
    ∃ N : ℕ, ∀ i : ℕ, ExactStep ((rats^[N+i]) n) (i%2) := by
  obtain ⟨N, he⟩ := exact_tail n h
  refine ⟨N, fun i => ?_⟩
  by_cases even : i%2 = 0
  · rw [even, show N+i = N+2*(i/2) by omega]
    exact (he (i/2)).1
  · rw [show i%2 = 1 by omega, show N+i = N+2*(i/2)+1 by omega]
    exact (he (i/2)).2

private def flatTag (c : Counts) : Regime :=
  if min (c 1) 2 = 1 then
    if min (c 2) 2 = 1 then .g else if min (c 6) 2 = 0 then .e else .f
  else if min (c 2) 2 = 0 then .b
  else if min (c 5) 2 = 0 then .a
  else if min (c 3) 2 = 0 then .c else .d

private def gainTag (c : Counts) : Regime :=
  if min (c 4) 2 = 2 then
    if min (c 5) 2 = 0 then .c else .d
  else if min (c 5) 2 = 0 then
    if min (c 9) 2 = 0 then .e else .f
  else if min (c 6) 2 = 0 then .b
  else if min (c 8) 2 = 0 then .g else .a

/-- Either endpoint of a surviving edge determines the regime. -/
private lemma decode {regime : Regime} {y x : Counts} (h : labels regime y x) :
    flatTag y = regime ∧ gainTag x = regime := by
  cases regime <;>
    obtain ⟨⟨y1,y2,y3,_,y5,y6,_⟩,⟨_,_,_,x4,x5,x6,_,x8,x9⟩⟩ := h <;>
    simp [flatTag, gainTag, *]

/-- The gain word is shared inside a pair of edges. The following flat
word is shared with the next pair. This propagates one regime forever. -/
theorem fixed_regime (Y X : ℕ → List ℕ)
    (hg : ∀ k, Good 0 (Y k) (X k) ∧ Good 1 (X k) (Y (k+1))) :
    ∃ regime : Regime, ∀ k, labels regime (freq (Y k)) (freq (X k)) := by
  have link (k : ℕ) :
      labels (flatTag (freq (Y k))) (freq (Y k)) (freq (X k)) ∧
      flatTag (freq (Y k)) = flatTag (freq (Y (k+1))) := by
    obtain ⟨⟨ta,ha,_⟩,⟨tb,hb,_⟩⟩ := hg k
    simp only [if_true, if_false, Nat.one_ne_zero] at ha hb
    obtain ⟨hy,hx⟩ := decode ha
    obtain ⟨hz,hx'⟩ := decode hb
    rw [hy, hz]
    exact ⟨ha, hx.symm.trans hx'⟩
  have eq (k : ℕ) : flatTag (freq (Y 0)) = flatTag (freq (Y k)) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (link k).2
  exact ⟨flatTag (freq (Y 0)), fun k => by rw [eq k]; exact (link k).1⟩

private lemma good_columns {y x : ℕ} {z : List ℕ}
    (hy : ExactStep y 0) (hx : ExactStep x 1)
    (hf : Good 0 (Nat.digits 10 y) (Nat.digits 10 x)) (hg : Good 1 (Nat.digits 10 x) z) :
    Columns (Nat.digits 10 y) (Nat.digits 10 x) z := by
  obtain ⟨_,_,flat,hflat,pf⟩ := hf
  obtain ⟨_,_,gain,hgain,pg⟩ := hg
  refine ⟨hy.1, hx.1, ?_, ?_, ⟨flat,gain,hflat,hgain,?_,?_⟩⟩
  · intro d hd
    have := hy.2.1 d hd
    omega
  · intro d hd
    have := hx.2.1 d hd
    omega
  · simpa using pf.symm
  · have h : z.Perm (gain ++ [1]) := by simpa using pg.symm
    apply h.trans
    rw [List.perm_iff_count]
    intro d
    simp [List.count_append, List.count_cons]

/-- One eventual edge condition suffices, with no prior stabilization
assumption. Beginning at an even index leaves a full alternating tail. -/
theorem orbit_of_eventually_good (n N : ℕ)
    (he : ∀ i : ℕ, ExactStep ((rats^[N+i]) n) (i%2))
    (hg : ∃ K : ℕ, ∀ i ≥ K, Good (i%2) (word n N i) (word n N (i+1))) :
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444 := by
  obtain ⟨K, hK⟩ := hg
  let I := fun k : ℕ => 2*(K+k)
  let Y := fun k => word n N (I k)
  let X := fun k => word n N (I k+1)
  have pair (k : ℕ) : Good 0 (Y k) (X k) ∧ Good 1 (X k) (Y (k+1)) := by
    have h0 := hK (I k) (by unfold I; omega)
    have h1 := hK (I k+1) (by unfold I; omega)
    rw [show I k % 2 = 0 by unfold I; omega] at h0
    rw [show (I k+1) % 2 = 1 by unfold I; omega,
        show I k+1+1 = I (k+1) by unfold I; omega] at h1
    exact ⟨h0,h1⟩
  have cols (k : ℕ) : Columns (Y k) (X k) (Y (k+1)) := by
    have h0 := he (I k)
    have h1 := he (I k+1)
    rw [show I k % 2 = 0 by unfold I; omega] at h0
    rw [show (I k+1) % 2 = 1 by unfold I; omega] at h1
    exact good_columns h0 h1 (pair k).1 (pair k).2
  obtain ⟨regime,hl⟩ := fixed_regime Y X pair
  exact ⟨N + I 0, RatsCreeper.ordinary_orbit _ (cols 0).sy (cols 0).dy
    (classifyColumns regime Y X hl cols 0)⟩

/-- The exact maximal-growth conclusion under the remaining eventuality. -/
theorem orbit_of_tail_condition
    (hgood : ∀ n N : ℕ, (∀ i : ℕ, ExactStep ((rats^[N+i]) n) (i%2)) →
      ∃ K : ℕ, ∀ i ≥ K, Good (i%2) (word n N i) (word n N (i+1))) :
    ∀ n : ℕ, (∀ k : ℕ, (Nat.digits 10 ((rats^[2*(k+1)]) n)).length =
      (Nat.digits 10 ((rats^[2*k]) n)).length + 1) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444 := by
  intro n h
  obtain ⟨N, he⟩ := indexed_tail n h
  exact orbit_of_eventually_good n N he (hgood n N he)

end RatsClosure

namespace RatsColumns

/-- Carry-in and carry-out for the two ends of a reverse-add, before sorting.
The output excludes any extra leading carry. -/
inductive Add : List ℕ → ℕ → ℕ → List ℕ → Prop
  | empty {c : ℕ} : Add [] c c []
  | one {a c d r : ℕ} (eq : a + a + c = r + 10 * d) : Add [a] c d [r]
  | both {a b c d i j r s : ℕ} {xs ys : List ℕ}
      (lo : b + a + c = r + 10 * i)
      (inner : Add xs i j ys)
      (hi : a + b + j = s + 10 * d) :
      Add (b :: (xs ++ [a])) c d (r :: (ys ++ [s]))

end RatsColumns

namespace RatsColumns
open RatsAlternation OMA.S_oeis_a164338

/-- Compute the two boundary columns around an arbitrary interior.
Bounds on the output are independent of the input values. -/
lemma add_exists (xs : List ℕ) (c : ℕ) :
    ∃ d ys, Add xs c d ys ∧ ∀ r ∈ ys, r < 10 := by
  induction xs using List.bidirectionalRec generalizing c with
  | nil => exact ⟨c, [], .empty, by simp⟩
  | singleton a =>
    exact ⟨_, _, .one (Nat.mod_add_div (a+a+c) 10).symm, by simp [Nat.mod_lt]⟩
  | cons_append b xs a ih =>
    obtain ⟨j, ys, inner, hb⟩ := ih ((b+a+c)/10)
    refine ⟨_, _, .both (Nat.mod_add_div (b+a+c) 10).symm inner
      (Nat.mod_add_div (a+b+j) 10).symm, ?_⟩
    intro r hr
    simp at hr
    rcases hr with rfl | hr | rfl
    · exact Nat.mod_lt _ (by decide)
    · exact hb r hr
    · exact Nat.mod_lt _ (by decide)

/-- Every column derivation represents the exact numerical sum,
with the final carry separated from the lower digits. -/
lemma Add.spec {xs ys : List ℕ} {c d : ℕ} (h : Add xs c d ys) :
    xs.length = ys.length ∧
    Nat.ofDigits 10 xs + Nat.ofDigits 10 xs.reverse + c =
      Nat.ofDigits 10 ys + 10 ^ xs.length * d := by
  induction h with
  | empty => simp
  | one eq => simpa using eq
  | @both a b c d i j r s xs ys lo inner hi ih =>
    rcases ih with ⟨hlen, he⟩
    constructor
    · simp [hlen]
    · have hr : (b :: (xs ++ [a])).reverse = a :: (xs.reverse ++ [b]) := by simp
      rw [hr]
      simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
        List.length_cons, List.length_append, List.length_nil, List.length_reverse, ← hlen,
        pow_succ]
      have hh := congrArg (fun u : ℕ => 10 ^ xs.length * u) hi
      linarith

lemma exact_add (n t : ℕ) (ht : t ≤ 1) (h : ExactStep n t) :
    ∃ out, Add (Nat.digits 10 n) 0 t out ∧
      (out ++ (if t = 1 then [1] else [])).Perm (Nat.digits 10 (rats n)) ∧
      ∀ d ∈ out, 2 ≤ d + t ∧ d + t ≤ 9 := by
  obtain ⟨c, out, had, hb⟩ := add_exists (Nat.digits 10 n) 0
  obtain ⟨hlen, he⟩ := had.spec
  rw [Nat.ofDigits_digits, Nat.add_zero] at he
  change raw n = Nat.ofDigits 10 out + 10 ^ width n * c at he
  have hwd := h.2.2.2.1
  have hsmall := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hb
  rw [← hlen] at hsmall
  have hd : raw n / 10 ^ width n = c := by
    rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsmall, zero_add]
  have hc : c = t := by
    rw [← hd]
    rcases Nat.eq_zero_or_pos t with e|e
    · rw [e] at hwd ⊢
      exact Nat.div_eq_of_lt ((Nat.digits_length_le_iff (by decide : 1 < 10) _).1 hwd.le)
    · rw [show t = 1 by omega] at hwd ⊢
      exact one_at_top _ _ ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).1
        (show width n < width (raw n) by omega)) (raw_lt n)
  rw [hc] at had he
  let tail : List ℕ := if t = 1 then [1] else []
  have htail : tail.length = t ∧ (∀ d ∈ tail, d < 10) ∧ Nat.ofDigits 10 tail = t := by
    unfold tail
    interval_cases t <;> simp
  have hp : Nat.digits 10 (raw n) = out ++ tail := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
    · rw [List.length_append, ← hlen, htail.1]
      exact hwd
    · exact fun _ hmem => Nat.digits_lt_base (by decide) hmem
    · intro d hmem
      exact (List.mem_append.mp hmem).elim (hb d) (htail.2.1 d)
    · rw [Nat.ofDigits_digits, Nat.ofDigits_append, ← hlen, htail.2.2]
      exact he
  refine ⟨out, had, ?_, ?_⟩
  · have hperm := h.2.2.2.2.1.symm
    rw [hp] at hperm
    exact hperm
  · intro d hd'
    apply h.2.2.2.2.2
    rw [hp]
    exact List.mem_append_left _ hd'

end RatsColumns

namespace RatsColumns
open RatsAlternation OMA.S_oeis_a164338

lemma Add.carry_le_one {xs ys : List ℕ} {c d : ℕ} (h : Add xs c d ys)
    (hc : c ≤ 1) (hb : ∀ a ∈ xs, a ≤ 9) : d ≤ 1 := by
  induction h with
  | empty => exact hc
  | @one a c d r eq =>
    have := hb a (by simp)
    omega
  | @both a b c d i j r s xs ys lo inner hi ih =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hi' : i ≤ 1 := by omega
    have hj := ih hi' (fun z hz => hb z (by simp [hz]))
    omega

/-- At mirrored columns the outgoing carries coincide whenever neither
output digit is zero. In particular their sum threshold is independent of
the incoming carry. -/
lemma mirror_carry {a b c d i j r s : ℕ} {xs ys : List ℕ}
    (lo : b + a + c = r + 10 * i)
    (inner : Add xs i j ys)
    (hi : a + b + j = s + 10 * d)
    (hc : c ≤ 1) (hb : ∀ z ∈ b :: (xs ++ [a]), z ≤ 9)
    (hr : 1 ≤ r ∧ r ≤ 9) (hs : 1 ≤ s ∧ s ≤ 9) :
    i = d ∧ r + j = s + c ∧ (i = 1 ↔ 10 ≤ a + b) := by
  have ha := hb a (by simp)
  have hb' := hb b (by simp)
  have hi' : i ≤ 1 := by omega
  have hj := inner.carry_le_one hi' (fun z hz => hb z (by simp [hz]))
  omega

/-- Read the starting pair directly from the sorted digit list. -/
lemma exact_ends (n t : ℕ) (h : ExactStep n t) :
    ∃ a b, (Nat.digits 10 n).head? = some b ∧ (Nat.digits 10 n).getLast? = some a ∧
      (t = 0 → a = 1) ∧ (t = 1 → 11 ≤ a + b) := by
  obtain ⟨k, hk, hf, hg⟩ := h.2.2.1
  have hn : n ≠ 0 := by intro e; simp [e, width] at hk
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have ht : n / 10 ^ k < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ k), mul_comm, ← pow_succ, ← hk]
    exact Nat.lt_base_pow_length_digits (by decide)
  have hi : k < (Nat.digits 10 n).length := by change k < width n; omega
  have hd := Nat.getD_digits n k (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Nat.mod_eq_of_lt ht] at hd
  refine ⟨n / 10 ^ k, n % 10, ?_, ?_, hf, hg⟩
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    rfl
  · rw [List.getLast?_eq_some_getLast hne]
    unfold width at hk
    simpa [List.getLast_eq_getElem, hk] using hd

/-- The digit sum of a mirrored pair cannot be 10 during a flat
step, or 9 during a gain. -/
lemma forbidden_sum {a b c i r t : ℕ}
    (h : b + a + c = r + 10 * i)
    (hc : c ≤ 1) (hr : 2 ≤ r + t ∧ r + t ≤ 9) : a + b + t ≠ 10 := by
  omega

/-- Every mirrored pair satisfies the exclusion, including the possible
unpaired centre digit considered twice. -/
lemma Add.forbidden {xs ys : List ℕ} {c d t : ℕ} (h : Add xs c d ys)
    (hc : c ≤ 1) (hb : ∀ z ∈ xs, z ≤ 9)
    (hout : ∀ r ∈ ys, 2 ≤ r + t ∧ r + t ≤ 9) :
    ∀ s ∈ xs.zipWith (· + ·) xs.reverse, s + t ≠ 10 := by
  induction h with
  | empty => simp
  | @one a c d r eq =>
    have hp := forbidden_sum eq hc (hout r (by simp))
    simpa using hp
  | @both a b c d i j r s xs ys lo inner hi ih =>
    have hp := forbidden_sum lo hc (hout r (by simp))
    have hb' := hb b (by simp)
    have ha := hb a (by simp)
    have hi' : i ≤ 1 := by omega
    have ht := ih hi' (fun z hz => hb z (by simp [hz])) (fun z hz => hout z (by simp [hz]))
    have hr : (b :: (xs ++ [a])).reverse = a :: (xs.reverse ++ [b]) := by simp
    rw [hr, List.zipWith_cons_cons, List.zipWith_append (by simp)]
    intro z hz
    simp at hz
    rcases hz with rfl | hz | rfl
    · omega
    · exact ht _ hz
    · exact hp

lemma exact_forbidden (n t : ℕ) (ht : t ≤ 1) (h : ExactStep n t) :
    ∀ s ∈ (Nat.digits 10 n).zipWith (· + ·) (Nat.digits 10 n).reverse, s + t ≠ 10 := by
  obtain ⟨out, had, _, hout⟩ := exact_add n t ht h
  exact had.forbidden (by decide) (fun _ hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)) hout

/-- Before sorting and before appending the possible overflow, the
distance between mirrored output digits is at most one. -/
lemma Add.mirrored {xs ys : List ℕ} {c d : ℕ} (h : Add xs c d ys)
    (hc : c ≤ 1) (hb : ∀ z ∈ xs, z ≤ 9) (hout : ∀ z ∈ ys, 1 ≤ z ∧ z ≤ 9) :
    ∀ p ∈ ys.zip ys.reverse, p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 := by
  induction h with
  | empty => simp
  | one eq => simp
  | @both a b c d i j r s xs ys lo inner hi ih =>
    have hbal := mirror_carry lo inner hi hc hb (hout r (by simp)) (hout s (by simp))
    have hb' := hb b (by simp)
    have ha := hb a (by simp)
    have hi' : i ≤ 1 := by omega
    have hbb : ∀ z ∈ xs, z ≤ 9 := fun z hz => hb z (by simp [hz])
    have hj := inner.carry_le_one hi' hbb
    have ht := ih hi' hbb (fun z hz => hout z (by simp [hz]))
    have hr : (r :: (ys ++ [s])).reverse = s :: (ys.reverse ++ [r]) := by simp
    rw [hr, List.zip_cons_cons, List.zip_append (by simp)]
    intro p hp
    simp only [List.mem_cons, List.mem_append, List.zip_cons_cons, List.zip_nil_left,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · dsimp only
      omega
    · exact ht _ hp
    · dsimp only
      omega

lemma exact_mirrored (n t : ℕ) (ht : t ≤ 1) (h : ExactStep n t) :
    ∃ out, Add (Nat.digits 10 n) 0 t out ∧
      (out ++ (if t = 1 then [1] else [])).Perm (Nat.digits 10 (rats n)) ∧
      (∀ d ∈ out, 2 ≤ d + t ∧ d + t ≤ 9) ∧
      ∀ p ∈ out.zip out.reverse, p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 := by
  obtain ⟨out, had, hp, hout⟩ := exact_add n t ht h
  refine ⟨out, had, hp, hout, had.mirrored (by decide) ?_ ?_⟩
  · exact fun _ hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)
  · intro z hz
    have := hout z hz
    omega

end RatsColumns

namespace RatsColumns

def inc (a : ℕ) (paint : Bool) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if k = a then if paint = true ∨ f k = 3 then 3 else min 2 (f k + 1) else f k

def profile (T : ℕ) (ds : List ℕ) : ℕ → ℕ :=
  fun a => if T < ds.count a then 3 else min 2 (ds.count a)

def cap2 (ds : List ℕ) : ℕ → ℕ := fun a => min 2 (ds.count a)

inductive Decor : List ℕ → ℕ → ℕ → List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | empty {c : ℕ} : Decor [] c c [] (fun _ => 0) (fun _ => 0)
  | one {a c d r : ℕ} (eq : a + a + c = r + 10 * d) :
      Decor [a] c d [r] (inc a false (fun _ => 0)) (inc r false (fun _ => 0))
  | both {a b c d i j r s : ℕ} {xs ys : List ℕ} {u v : ℕ → ℕ}
      (lo : b + a + c = r + 10 * i)
      (inner : Decor xs i j ys u v)
      (hi : a + b + j = s + 10 * d)
      (paint : Bool) (ok : paint = true → c = i ∧ i = j ∧ j = d) :
      Decor (b :: (xs ++ [a])) c d (r :: (ys ++ [s]))
        (inc b paint (inc a paint u)) (inc r paint (inc s paint v))

private lemma cap_cons (a : ℕ) (xs : List ℕ) :
    cap2 (a :: xs) = inc a false (cap2 xs) := by
  funext k
  by_cases he : k = a
  · subst k
    simp [cap2, inc]
    split <;> omega
  · simp [cap2, inc, he, List.count_cons_of_ne (Ne.symm he)]

private lemma cap_end (a : ℕ) (xs : List ℕ) :
    cap2 (xs ++ [a]) = inc a false (cap2 xs) := by
  rw [← cap_cons]
  funext k
  simp only [cap2, List.count_append, List.count_cons, List.count_nil, zero_add]

theorem Add.decor {ds out : List ℕ} {c d : ℕ} (h : Add ds c d out) :
    Decor ds c d out (cap2 ds) (cap2 out) := by
  induction h with
  | empty =>
    have hn : cap2 [] = fun _ => 0 := by funext k; simp [cap2]
    rw [hn]
    exact .empty
  | one eq =>
    have hn : cap2 [] = fun _ => 0 := by funext k; simp [cap2]
    rw [cap_cons, cap_cons, hn]
    exact .one eq
  | both lo inner hi ih =>
    rw [cap_cons, cap_cons, cap_end, cap_end]
    exact .both lo ih hi false (by simp)

/-- A marked value has an external large-count certificate. An unmarked
value records the ordinary cap and has at most k occurrences. -/
private def Accounts (A : ℕ → Bool) (xs : List ℕ) (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ a, (f a = 3 ∧ A a = true) ∨ (f a = cap2 xs a ∧ xs.count a ≤ k)

private lemma acc_empty (A : ℕ → Bool) : Accounts A [] (fun _ => 0) 0 := by
  intro a
  right
  simp [cap2]

private def unpaid (paint : Bool) := if paint then 0 else 1

private lemma Accounts.cons {A : ℕ → Bool} {xs : List ℕ} {f : ℕ → ℕ} {k : ℕ}
    (h : Accounts A xs f k) (a : ℕ) (paint : Bool) (ok : paint = true → A a = true) :
    Accounts A (a :: xs) (inc a paint f) (k + unpaid paint) := by
  intro z
  by_cases he : z = a
  · subst z
    cases paint with
    | true => exact Or.inl ⟨by simp [inc], ok rfl⟩
    | false =>
      rcases h a with e|e
      · exact Or.inl ⟨by simp [inc, e.1], e.2⟩
      · right
        rw [cap_cons]
        simp [inc, e.1, unpaid]
        omega
  · simp only [inc, if_neg he, cap2, List.count_cons_of_ne (Ne.symm he)]
    rcases h z with e|e
    · exact Or.inl e
    · exact Or.inr ⟨e.1, e.2.trans (Nat.le_add_right _ _)⟩

private lemma Accounts.snoc {A : ℕ → Bool} {xs : List ℕ} {f : ℕ → ℕ} {k : ℕ}
    (h : Accounts A xs f k) (a : ℕ) (paint : Bool) (ok : paint = true → A a = true) :
    Accounts A (xs ++ [a]) (inc a paint f) (k + unpaid paint) := by
  have h' := h.cons a paint ok
  simpa only [Accounts, cap2, List.count_cons, List.count_append, List.count_nil, zero_add] using h'

private lemma Accounts.pair {A : ℕ → Bool} {xs : List ℕ} {f : ℕ → ℕ} {k : ℕ}
    (h : Accounts A xs f k) (a b : ℕ) (paint : Bool)
    (ha : paint = true → A a = true) (hb : paint = true → A b = true) :
    Accounts A (b :: (xs ++ [a])) (inc b paint (inc a paint f)) (k + 2 * unpaid paint) := by
  rw [show k + 2 * unpaid paint = k + unpaid paint + unpaid paint by omega]
  exact (h.snoc a paint ha).cons b paint hb

private def small (A : ℕ → Bool) (xs : List ℕ) : ℕ :=
  ∑ a ∈ Finset.range 10, if A a then 0 else xs.count a

private lemma small_cons (A : ℕ → Bool) (xs : List ℕ) (b : ℕ) (hb : b ≤ 9) :
    small A (b :: xs) = small A xs + unpaid (A b) := by
  unfold small
  have he : ∀ a : ℕ, (if A a then 0 else (b :: xs).count a) =
      (if A a then 0 else xs.count a) + (if b = a then unpaid (A b) else 0) := by
    intro a
    by_cases ha : b = a
    · subst a
      cases A b <;> simp [unpaid]
    · simp [List.count_cons_of_ne ha, ha]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, show b < 10 by omega]

private lemma small_pair (A : ℕ → Bool) (xs : List ℕ) (a b : ℕ) (ha : a ≤ 9) (hb : b ≤ 9) :
    small A (b :: (xs ++ [a])) = small A xs + unpaid (A a) + unpaid (A b) := by
  rw [small_cons A _ b hb, ← small_cons A xs a ha]
  simp only [small, List.count_append, List.count_cons, List.count_nil, zero_add]

private def stars (T : ℕ) (zs : List ℕ) : ℕ → Bool := fun a => decide (T < zs.count a)

private lemma small_limit (T : ℕ) (zs : List ℕ) : small (stars T zs) zs ≤ 10 * T := by
  unfold small
  calc
    _ ≤ ∑ _a ∈ Finset.range 10, T := by
      apply Finset.sum_le_sum
      intro a _
      simp only [stars, decide_eq_true_eq]
      split <;> omega
    _ = 10 * T := by simp

private lemma Accounts.finish {T : ℕ} {xs : List ℕ} {f : ℕ → ℕ} {k : ℕ}
    (h : Accounts (stars T xs) xs f k) (hk : k ≤ 100 * T)
    (gap : ∀ a, xs.count a ≤ T ∨ 100 * T < xs.count a) : f = profile T xs := by
  funext a
  unfold profile
  rcases h a with ⟨e, ha⟩|⟨e, ha⟩
  · simpa [stars] using (show f a = if T < xs.count a then 3 else min 2 (xs.count a) by
      rw [if_pos (of_decide_eq_true ha), e])
  · have := gap a
    rw [if_neg (by omega)]
    exact e

private def δ (a b : ℕ) := if a = b then 0 else 1

private lemma δ_le (a b : ℕ) : δ a b ≤ 1 := by unfold δ; split <;> omega

private lemma δ_zero {a b : ℕ} (h : δ a b = 0) : a = b := by
  simpa [δ] using h

private lemma unpaid_zero {b : Bool} (h : unpaid b = 0) : b = true := by
  cases b <;> simp_all [unpaid]

private def threshold (a b : ℕ) := if 10 ≤ a + b then 1 else 0

/-- A different carry threshold at an inner pair costs at least one unit
of the remaining span of digit values. -/
private lemma span_credit {l a b u d : ℕ} (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    (hd : threshold a b = d) :
    b - a + δ d (threshold l u) ≤ u - l := by
  by_cases h : l = a ∧ b = u
  · obtain ⟨rfl, rfl⟩ := h
    rw [hd]
    simp [δ]
  have := δ_le d (threshold l u)
  omega

private lemma payment {a b r s : Bool} {c d j : ℕ} {paint : Bool}
    (hp : (c = d ∧ d = j ∧ a = true ∧ b = true ∧ r = true ∧ s = true) → paint = true) :
    unpaid paint ≤ unpaid a + unpaid b + unpaid r + unpaid s + δ c d + δ d j := by
  by_contra! e
  have hl : unpaid paint ≤ 1 := by unfold unpaid; split <;> omega
  have he := hp ⟨δ_zero (by omega), δ_zero (by omega), unpaid_zero (by omega),
    unpaid_zero (by omega), unpaid_zero (by omega), unpaid_zero (by omega)⟩
  simp [he, unpaid] at e

private lemma apply_payment {l u a b c d j k r s : ℕ} {xs ys : List ℕ}
    {A B : ℕ → Bool} {paint : Bool}
    (ha : a ≤ 9) (hb : b ≤ 9) (hr : r ≤ 9) (hs : s ≤ 9)
    (hd : threshold a b = d)
    (hspan : b - a + δ d (threshold l u) ≤ u - l)
    (hp : unpaid paint ≤ unpaid (A a) + unpaid (A b) + unpaid (B r) + unpaid (B s) + δ c d + δ d j)
    (ih : k + 4 * δ j (threshold a b) ≤
      2 * (small A xs + small B ys) + 4 * (b - a) + 5 + 2 * δ d j) :
    k + 2 * unpaid paint + 4 * δ d (threshold l u) ≤
      2 * (small A (b :: (xs ++ [a])) + small B (r :: (ys ++ [s]))) +
      4 * (u - l) + 5 + 2 * δ c d := by
  rw [small_pair _ _ _ _ ha hb, small_pair _ _ _ _ hs hr]
  rw [hd, show δ j d = δ d j by simp [δ, eq_comm]] at ih
  omega

/-- The slack depends on the span of the available digit interval.
A switch between adjacent carries is charged once on each side of the
switch. All other unpainted pairs contain a digit certified small. -/
private lemma Add.account {ds out : List ℕ} {c d : ℕ} (h : Add ds c d out)
    (A B : ℕ → Bool) (l u : ℕ) (hu : u ≤ 9) (hc : c ≤ 1)
    (hs : ds.Pairwise (· ≥ ·)) (hb : ∀ z ∈ ds, l ≤ z ∧ z ≤ u)
    (ho : ∀ z ∈ out, 1 ≤ z ∧ z ≤ 9) :
    ∃ f g k, Decor ds c d out f g ∧ Accounts A ds f k ∧ Accounts B out g k ∧
      k + 4 * δ d (threshold l u) ≤
        2 * (small A ds + small B out) + 4 * (u - l) + 5 + 2 * δ c d := by
  induction h generalizing l u with
  | @empty c =>
    refine ⟨_, _, 0, .empty, acc_empty _, acc_empty _, ?_⟩
    have := δ_le c (threshold l u)
    omega
  | @one a c d r eq =>
    refine ⟨_, _, 1, .one eq, (acc_empty A).cons a false (by simp),
      (acc_empty B).cons r false (by simp), ?_⟩
    have := δ_le d (threshold l u)
    omega
  | @both a b c d i j r s xs ys lo inner hi ih =>
    have hab : a ≤ b := (List.pairwise_cons.mp hs).1 a (by simp)
    have hla := (hb a (by simp)).1
    have hbu := (hb b (by simp)).2
    have hb9 : ∀ z ∈ b :: (xs ++ [a]), z ≤ 9 := fun z hz => ((hb z hz).2).trans hu
    have hr := ho r (by simp)
    have hs' := ho s (by simp)
    obtain ⟨hid, _, hd⟩ := mirror_carry lo inner hi hc hb9 hr hs'
    subst i
    have hh := List.pairwise_append.mp (List.pairwise_cons.mp hs).2
    have hb' (z : ℕ) (hz : z ∈ xs) : a ≤ z ∧ z ≤ b :=
      ⟨hh.2.2 z hz a (by simp), (List.pairwise_cons.mp hs).1 z (by simp [hz])⟩
    have hd1 : d ≤ 1 := by omega
    have hd' : threshold a b = d := by unfold threshold; split <;> omega
    obtain ⟨f, g, k, hD, hA, hB, hk⟩ :=
      ih a b (hbu.trans hu) hd1 hh.1 hb' (fun z hz => ho z (by simp [hz]))

    let paint := decide (c = d ∧ d = j ∧ A a = true ∧ A b = true ∧ B r = true ∧ B s = true)
    have good (e : paint = true) :
        c = d ∧ d = j ∧ A a = true ∧ A b = true ∧ B r = true ∧ B s = true :=
      of_decide_eq_true e
    have back : (c = d ∧ d = j ∧ A a = true ∧ A b = true ∧ B r = true ∧ B s = true) →
        paint = true := fun e => decide_eq_true e
    have ok (e : paint = true) : c = d ∧ d = j ∧ j = d :=
      ⟨(good e).1, (good e).2.1, (good e).2.1.symm⟩
    refine ⟨_, _, k + 2 * unpaid paint, .both lo hD hi paint ok,
      hA.pair a b paint (fun e => (good e).2.2.1) (fun e => (good e).2.2.2.1),
      hB.pair s r paint (fun e => (good e).2.2.2.2.2) (fun e => (good e).2.2.2.2.1), ?_⟩
    exact apply_payment (hab.trans (hbu.trans hu)) (hbu.trans hu) hr.2 hs'.2 hd'
      (span_credit hla hab hbu hd') (payment back) hk

private lemma small_append (A : ℕ → Bool) (xs ys : List ℕ) :
    small A xs ≤ small A (xs ++ ys) := by
  apply Finset.sum_le_sum
  intro a _
  rw [List.count_append]
  split <;> omega

theorem Add.starred {ds out : List ℕ} {t T : ℕ} (h : Add ds 0 t out)
    (ht : t ≤ 1) (hT : 2 ≤ T) (hs : ds.Pairwise (· ≥ ·))
    (hin : ∀ a ∈ ds, 1 ≤ a ∧ a ≤ 9)
    (hout : ∀ a ∈ out, 2 ≤ a + t ∧ a + t ≤ 9)
    (hgap : ∀ a, ds.count a ≤ T ∨ 100 * T < ds.count a)
    (hgap' : ∀ a, (out ++ (if t = 1 then [1] else [])).count a ≤ T ∨
      100 * T < (out ++ (if t = 1 then [1] else [])).count a) :
    ∃ p, Decor ds 0 t out (profile T ds) p ∧
      (if t = 1 then inc 1 false p else p) = profile T (out ++ (if t = 1 then [1] else [])) := by
  let tail : List ℕ := if t = 1 then [1] else []
  have ho (z : ℕ) (hz : z ∈ out) : 1 ≤ z ∧ z ≤ 9 := by
    have := hout z hz
    omega
  obtain ⟨f, g, k, hD, hA, hB, hk⟩ :=
    h.account (stars T ds) (stars T (out ++ tail)) 1 9 (by decide) (by decide) hs hin ho
  have hsmall := small_limit T ds
  have hsmall' := (small_append (stars T (out ++ tail)) out tail).trans (small_limit T (out ++ tail))
  have hδ := δ_le 0 t
  have hk' : k + 1 ≤ 100 * T := by omega
  rw [hA.finish (by omega) hgap] at hD
  refine ⟨g, hD, ?_⟩
  by_cases he : t = 1
  · rw [if_pos he]
    have hb' := hB.snoc 1 false (by simp)
    have hf : tail = [1] := if_pos he
    rw [hf] at hb'
    rw [if_pos he] at hgap' ⊢
    exact hb'.finish hk' hgap'
  · have hf : tail = [] := if_neg he
    rw [hf, List.append_nil] at hB
    simp only [if_neg he, List.append_nil] at hgap' ⊢
    exact hB.finish (by omega) hgap'

end RatsColumns

namespace RatsColumns

inductive Mode where
  | single | repeated | marked

def putIn (m : Mode) (a b : ℕ) (u : ℕ → ℕ) : ℕ → ℕ :=
  match m with
  | .single => inc b false (inc a false u)
  | .repeated => inc b false (inc a false (inc b false (inc a false u)))
  | .marked => inc b true (inc a true u)

def putOut (m : Mode) (r s z : ℕ) (v : ℕ → ℕ) : ℕ → ℕ :=
  inc r false (inc s false (match m with
  | .single => v
  | .repeated => inc z false (inc z false v)
  | .marked => inc z true v))

def inside (a b l h : ℕ) (u : ℕ → ℕ) : Prop :=
  a ≤ l ∧ h ≤ b ∧ (a < l ∨ h < b ∨ (a=b ∧ u=inc a false (fun _ => 0)))

inductive Runs (t : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool → Prop
  | empty {c : ℕ} (hc : c ≤ 1) : Runs t 10 0 c c (fun _ => 0) (fun _ => 0) true
  | one {a c d r : ℕ} (ha : 1 ≤ a ∧ a ≤ 9) (hc : c ≤ 1)
      (eq : a+a+c = r+10*d) (hr : 2 ≤ r+t ∧ r+t ≤ 9) :
      Runs t a a c d (inc a false (fun _ => 0)) (inc r false (fun _ => 0)) (d == t)
  | both {a b c d j r s z l h : ℕ} {u v : ℕ → ℕ} {reg : Bool} (m : Mode)
      (hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9) (hc : c ≤ 1)
      (lo : b+a+c = r+10*d) (hi : a+b+j = s+10*d)
      (hr : 2 ≤ r+t ∧ r+t ≤ 9) (hs : 2 ≤ s+t ∧ s+t ≤ 9)
      (hz : z = a+b+d-10*d) (hzok : m ≠ .single → 2 ≤ z+t ∧ z+t ≤ 9)
      (inner : Runs t l h d j u v reg) (strict : inside a b l h u) :
      Runs t a b c d (putIn m a b u) (putOut m r s z v) ((d == t) && reg)

end RatsColumns
namespace RatsColumns

def Mode.more (paint : Bool) (m : Mode) : Mode :=
  match paint,m with
  | true,_ | _,.marked => .marked
  | _,_ => .repeated

private lemma incSwap (a b : ℕ) (p q : Bool) (u : ℕ → ℕ) :
    inc a p (inc b q u) = inc b q (inc a p u) := by
  funext k
  by_cases ha : k = a
  · subst a
    by_cases hb : k = b
    · subst b
      cases p <;> cases q <;> simp [inc]
    · simp [inc,hb]
  · simp [inc,ha]

private lemma incMany (a : ℕ) (u : ℕ → ℕ) :
    inc a false (inc a false (inc a false u)) = inc a false (inc a false u) := by
  funext k
  by_cases ha : k = a
  · subst k
    by_cases h : u a = 3
    · simp [inc,h]
    · have h1 : min 2 (u a + 1) ≠ 3 := by omega
      have h2 : min 2 (min 2 (u a + 1) + 1) = 2 := by omega
      simp only [inc, ↓reduceIte, Bool.false_eq_true, false_or, h, h1, h2]; decide
  · simp [inc,ha]

private lemma incMarked (a : ℕ) (p : Bool) (u : ℕ → ℕ) :
    inc a true (inc a p u) = inc a true u := by
  funext k
  by_cases he : k = a <;> simp [inc,he]

private lemma markedInc (a : ℕ) (p : Bool) (u : ℕ → ℕ) :
    inc a p (inc a true u) = inc a true u := by
  rw [incSwap, incMarked]

private lemma moreInput (p : Bool) (m : Mode) (a b : ℕ) (u : ℕ → ℕ) :
    inc b p (inc a p (putIn m a b u)) = putIn (Mode.more p m) a b u := by
  cases p <;> cases m <;>
    simp only [Mode.more, putIn, incSwap, incMany, markedInc]

private lemma moreOutput (p : Bool) (m : Mode) (r s z : ℕ) (v : ℕ → ℕ)
    (hp : p = true → r = z) :
    inc r p (inc z p (putOut m z s z v)) = putOut (Mode.more p m) r s z v := by
  cases p
  · cases m <;> simp only [Mode.more, putOut, incSwap, incMany, markedInc]
  · have := hp rfl
    subst r
    cases m <;> simp only [Mode.more, putOut, incSwap, incMany, markedInc]

private lemma startMarked (z : ℕ) (v : ℕ → ℕ) :
    inc z true (inc z true v) = putOut .marked z z z v := by
  simp only [putOut, markedInc]

private lemma incPairLarge (a : ℕ) (u : ℕ → ℕ) :
    2 ≤ inc a false (inc a false u) a := by
  by_cases h : u a = 3
  · simp [inc,h]
  · have h1 : min 2 (u a + 1) ≠ 3 := by omega
    simp only [inc, ↓reduceIte, Bool.false_eq_true, false_or, h, h1]
    omega

private lemma doubleLarge (a : ℕ) (m : Mode) (u : ℕ → ℕ) : 2 ≤ putIn m a a u a := by
  cases m with
  | single => exact incPairLarge a u
  | repeated => exact incPairLarge a _
  | marked => simp [putIn,inc]

theorem Runs.center {t a c d : ℕ} {u v : ℕ → ℕ} {reg : Bool}
    (h : Runs t a a c d u v reg) (hu : u = inc a false (fun _ => 0)) :
    ∃ r, a+a+c = r+10*d ∧ 2 ≤ r+t ∧ r+t ≤ 9 ∧
      v = inc r false (fun _ => 0) ∧ reg = (d == t) := by
  cases h with
  | one ha hc eq hr => exact ⟨_, eq, hr.1, hr.2, rfl, rfl⟩
  | both m hab hc lo hi hr hs hz hzok inner strict =>
    have hn := congrFun hu a
    have hl : 2 ≤ inc a false (fun _ => 0) a := by rw [← hn]; exact doubleLarge _ _ _

    simp [inc] at hl

private theorem Decor.strip {ds out : List ℕ} {c d : ℕ} {u v : ℕ → ℕ}
    (h : Decor ds c d out u v) : Add ds c d out := by
  induction h with
  | empty => exact .empty
  | one eq => exact .one eq
  | both lo _ hi _ _ ih => exact .both lo ih hi

private theorem Runs.wrap {t a b c d j r s l h : ℕ}
    {u v : ℕ → ℕ} {reg p : Bool}
    (hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9) (hc : c ≤ 1)
    (lo : b+a+c = r+10*d) (hi : a+b+j = s+10*d)
    (hr : 2 ≤ r+t ∧ r+t ≤ 9) (hs : 2 ≤ s+t ∧ s+t ≤ 9)
    (ok : p = true → c = d ∧ d = j)
    (inner : Runs t l h d j u v reg) (strict : inside a b l h u) :
    Runs t a b c d (inc b p (inc a p u)) (inc r p (inc s p v)) ((d == t) && reg) := by
  cases p
  · exact .both .single hab hc lo hi hr hs rfl (by simp) inner strict
  · have hcj := ok rfl
    have he : r = s := by omega
    subst s
    rw [startMarked]
    exact .both .marked hab hc lo hi hr hs (by omega) (fun _ => hr) inner strict

private theorem Runs.attach {t a b c d j r s l h : ℕ}
    {u v : ℕ → ℕ} {reg p : Bool}
    (hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9) (hc : c ≤ 1)
    (lo : b+a+c = r+10*d) (hi : a+b+j = s+10*d)
    (hr : 2 ≤ r+t ∧ r+t ≤ 9) (hs : 2 ≤ s+t ∧ s+t ≤ 9)
    (ok : p = true → c = d ∧ d = j)
    (inner : Runs t l h d j u v reg) (hbound : a ≤ l ∧ h ≤ b) :
    Runs t a b c d (inc b p (inc a p u)) (inc r p (inc s p v)) ((d == t) && reg) := by
  by_cases he : l=a ∧ h=b
  · obtain ⟨rfl,rfl⟩ := he
    cases inner with
    | empty => omega
    | one ha hc' eq hr' =>
      exact Runs.wrap hab hc lo hi hr hs ok (.one ha hc' eq hr')
        ⟨le_rfl, le_rfl, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    | @both a b _ _ j' r' s' z l' h' u' v' reg' m hab' hd lo' hi' hr' hs' hz hzok rest strict =>
      have hdj : d = j := by omega
      subst j
      have hlow : r' = z := by omega
      have hhigh : s = z := by omega
      have hpaint : p = true → r = z := by
        intro hp
        have := ok hp
        omega
      subst r'
      subst s
      rw [moreInput, moreOutput p m r s' z v' hpaint]
      simp only [← Bool.and_assoc, Bool.and_self]
      exact .both (Mode.more p m) hab hc lo hi' hr hs' hz (fun _ => hr') rest strict
  · exact Runs.wrap hab hc lo hi hr hs ok inner ⟨hbound.1, hbound.2, by omega⟩

private lemma Runs.outgoing {t l h c d : ℕ} {u v : ℕ → ℕ} {reg : Bool}
    (r : Runs t l h c d u v reg) (hr : reg = true) (hc : c = t) : d = t := by
  cases r with
  | empty => exact hc
  | one => simpa using hr
  | both => simp at hr; exact hr.1

private lemma inner_bounds {a b : ℕ} {xs : List ℕ}
    (hs : (b :: (xs ++ [a])).Pairwise (· ≥ ·))
    (hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9) :
    a ≤ xs.getLast?.getD 10 ∧ xs.head?.getD 0 ≤ b := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hs
  constructor
  · cases he : xs.getLast? with
    | none =>
      simp
      omega
    | some l =>
      obtain ⟨ws,hw⟩ := List.getLast?_eq_some_iff.mp he
      have hl : l ∈ xs := by simp [hw]
      exact (List.pairwise_append.mp h2).2.2 l hl a (by simp)
  · cases xs with
    | nil => simp
    | cons i xs => exact h1 i (by simp)

theorem Decor.runs {ds out : List ℕ} {c d t : ℕ} {u v : ℕ → ℕ}
    (h : Decor ds c d out u v) (ht : t ≤ 1) (hc : c ≤ 1)
    (hs : ds.Pairwise (· ≥ ·)) (hin : ∀ a ∈ ds, 1 ≤ a ∧ a ≤ 9)
    (hout : ∀ a ∈ out, 2 ≤ a+t ∧ a+t ≤ 9) :
    ∃ reg, Runs t (ds.getLast?.getD 10) (ds.head?.getD 0) c d u v reg ∧
      (reg = true → d = t → Uniform t ds c out) := by
  induction h with
  | empty =>
    refine ⟨true,.empty hc, ?_⟩
    intro _ he
    subst t
    exact .empty
  | @one a c d r eq =>
    refine ⟨d == t, .one (hin a (by simp)) hc eq (hout r (by simp)), ?_⟩
    intro _ he
    subst t
    exact .one eq
  | @both a b c d i j r s xs ys u v lo inner hi paint ok ih =>
    have hr := hout r (by simp)
    have hss := hout s (by simp)
    have ha := hin a (by simp)
    have hb := hin b (by simp)
    have he := (mirror_carry lo inner.strip hi hc (fun z hz => (hin z hz).2)
      (by omega) (by omega)).1
    subst i
    have hd : d ≤ 1 := by omega
    have hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9 :=
      ⟨ha.1, (List.pairwise_cons.mp hs).1 a (by simp), hb.2⟩
    have hh := (List.pairwise_append.mp (List.pairwise_cons.mp hs).2).1
    obtain ⟨reg,run,uni⟩ := ih hd hh (fun z hz => hin z (by simp [hz]))
      (fun z hz => hout z (by simp [hz]))
    refine ⟨(d == t) && reg, ?_, ?_⟩
    · have hlast : (b :: (xs ++ [a])).getLast?.getD 10 = a := by
        rw [List.getLast?_cons, List.getLast?_concat]; rfl
      rw [hlast]
      exact Runs.attach hab hc lo hi hr hss (fun hp => ⟨(ok hp).1,(ok hp).2.1⟩)
        run (inner_bounds hs hab)
    · intro hreg he
      have good := (Bool.and_eq_true_iff.mp hreg).2
      have hj := run.outgoing good he
      subst j
      subst d
      exact .both lo (uni good rfl) hi

end RatsColumns

-- Packed digit-count arithmetic for A164338.R3.H2 by @billylubanski with Codex.
namespace RatsPack
open RatsColumns

def small (f : ℕ → ℕ) : Prop := ∀ i, f i ≤ 3

/-- Little-endian quaternary digits for the labels 1 through 9. -/
def pack (f : ℕ → ℕ) : ℕ :=
  f 1 + 4*(f 2 + 4*(f 3 + 4*(f 4 + 4*(f 5 + 4*(f 6 +
  4*(f 7 + 4*(f 8 + 4*(f 9 + 4*0))))))))

def bump (x a k : ℕ) : ℕ :=
  let s := 2 * (a-1)
  let d := (x >>> s) &&& 3
  let e := if d = 3 ∨ k = 3 then 3 else min 2 (d+k)
  x + ((e-d) <<< s)

def stars (x : ℕ) : ℕ := x &&& (x >>> 1) &&& 87381
def forget (x : ℕ) : ℕ := x - stars x

variable {f : ℕ → ℕ} {a : ℕ} {p : Bool}

theorem pack_zero : pack (fun _ => 0) = 0 := rfl

theorem small_inc (hf : small f) : small (inc a p f) := by
  intro i
  unfold inc
  have := hf i
  split_ifs <;> omega

-- The same incSwap calculation is used in the compression of runs.
theorem inc_comm (a b : ℕ) (p q : Bool) (f : ℕ → ℕ) :
    inc a p (inc b q f) = inc b q (inc a p f) := by
  funext k
  by_cases ha : k = a
  · subst a
    by_cases hb : k = b
    · subst b
      cases p <;> cases q <;> simp [inc]
    · simp [inc,hb]
  · simp [inc,ha]

theorem get_packed (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) :
    ((pack f >>> (2*(a-1))) &&& 3) = f a := by
  obtain ⟨lo,hi⟩ := ha
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  have h6 := hf 6
  have h7 := hf 7
  have h8 := hf 8
  have h9 := hf 9
  have mask (x : ℕ) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
  rw [mask, Nat.shiftRight_eq_div_pow]
  interval_cases a <;> simp [pack] <;> omega

private theorem pack_add (f g : ℕ → ℕ) :
    pack (fun i => f i + g i) = pack f + pack g := by
  simp only [pack]
  omega

private theorem pack_at (k : ℕ) (ha : 1 ≤ a ∧ a ≤ 9) :
    pack (fun i => if i = a then k else 0) = k <<< (2*(a-1)) := by
  obtain ⟨lo,hi⟩ := ha
  rw [Nat.shiftLeft_eq]
  interval_cases a <;> simp [pack] <;> omega

private theorem pack_bump (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) (k : ℕ)
    (g : ℕ → ℕ) (at_a : g a = if f a = 3 ∨ k = 3 then 3 else min 2 (f a+k))
    (off : ∀ i, i ≠ a → g i = f i) :
    pack g = bump (pack f) a k := by
  have inc_le : f a ≤ g a := by
    have := hf a
    rw [at_a]
    split <;> omega
  have eq : g = fun i => f i + (if i = a then g a - f a else 0) := by
    funext i
    by_cases h : i = a
    · subst i
      simp [Nat.add_sub_of_le inc_le]
    · simp [off _ h,h]
  unfold bump
  dsimp only
  rw [get_packed hf ha, ← at_a]
  exact (congrArg pack eq).trans ((pack_add f _).trans (congrArg (pack f + ·) (pack_at _ ha)))

theorem pack_inc (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) :
    pack (inc a p f) = bump (pack f) a (if p then 3 else 1) := by
  apply pack_bump hf ha
  · cases p <;> simp [inc]
  · intro i hi
    simp [inc,hi]

theorem pack_double (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) :
    pack (inc a false (inc a false f)) = bump (pack f) a 2 := by
  apply pack_bump hf ha
  · by_cases h : f a = 3
    · simp [inc,h]
    · have h1 : min 2 (f a+1) ≠ 3 := by omega
      simp [inc,h,h1]
  · intro i hi
    simp [inc,hi]

private theorem star_cons (d x y : ℕ) (hd : d ≤ 3) :
    ((d+4*x) &&& ((d+4*x) >>> 1) &&& (1+4*y)) =
    (if d = 3 then 1 else 0) + 4*(x &&& (x >>> 1) &&& y) := by
  let z := d+4*x
  have low : (z &&& (z >>> 1) &&& (1+4*y)) % (2^2) = if d = 3 then 1 else 0 := by
    rw [Nat.and_mod_two_pow, show (1+4*y) % (2^2) = 1 by omega, Nat.and_one_is_mod,
        Nat.mod_mod_of_dvd _ (show 2 ∣ 2^2 by decide)]
    have h : (z &&& (z >>> 1)) % 2 = 1 ↔ d = 3 := by
      rw [Nat.and_mod_two_eq_one, Nat.shiftRight_eq_div_pow]
      unfold z
      omega
    split <;> omega
  have high : (z &&& (z >>> 1) &&& (1+4*y)) / (2^2) = (x &&& (x >>> 1) &&& y) := by
    rw [Nat.and_div_two_pow, Nat.and_div_two_pow,
        show (1+4*y) / (2^2) = y by omega,
        show z / (2^2) = x by unfold z; omega,
        show (z >>> 1) / (2^2) = x >>> 1 by
          simp only [Nat.shiftRight_eq_div_pow, z]
          omega]
  have full := Nat.mod_add_div (z &&& (z >>> 1) &&& (1+4*y)) (2^2)
  rw [low,high] at full
  exact full.symm

theorem stars_pack (hf : small f) :
    stars (pack f) = pack (fun i => if f i = 3 then 1 else 0) := by
  change (pack f &&& (pack f >>> 1) &&& pack (fun _ => 1)) = _
  have step (i x y : ℕ) := star_cons (f i) x y (hf i)
  simp only [pack, step]
  rfl

theorem forget_pack (hf : small f) :
    forget (pack f) = pack (fun d => min 2 (f d)) := by
  rw [forget, stars_pack hf]
  have heq : pack f = pack (fun d => min 2 (f d)) +
      pack (fun i => if f i = 3 then 1 else 0) := by
    rw [← pack_add]
    apply congrArg pack
    funext d
    have := hf d
    split <;> omega
  rw [heq, Nat.add_sub_cancel]

theorem stars_ne_zero (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) (hs : f a = 3) :
    stars (pack f) ≠ 0 := by
  rw [stars_pack hf]
  intro h
  have sm : small (fun i => if f i = 3 then 1 else 0) := by
    intro i
    dsimp only
    split <;> decide
  have hd := get_packed sm ha
  rw [h] at hd
  simp [hs] at hd

theorem bump_double (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) :
    bump (bump (pack f) a 1) a 1 = bump (pack f) a 2 := by
  have d := pack_double hf ha
  rw [pack_inc (small_inc hf) ha, pack_inc hf ha] at d
  exact d

theorem bump_comm {b : ℕ} (p q : Bool) (hf : small f)
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) :
    bump (bump (pack f) b (if q then 3 else 1)) a (if p then 3 else 1) =
    bump (bump (pack f) a (if p then 3 else 1)) b (if q then 3 else 1) := by
  have h := congrArg pack (inc_comm a b p q f)
  rw [pack_inc (small_inc hf) ha, pack_inc hf hb,
      pack_inc (small_inc hf) hb, pack_inc hf ha] at h
  exact h

end RatsPack

namespace RatsCert
open RatsPack RatsColumns

def cycle (y x : ℕ) : Prop :=
  (y = 170 ∧ x = 43520) ∨
  (y = 162 ∧ x = 41472) ∨
  (y = 650 ∧ x = 10368) ∨
  (y = 682 ∧ x = 10880) ∨
  (y = 673 ∧ x = 43008) ∨
  (y = 2721 ∧ x = 174080) ∨
  (y = 165 ∧ x = 10752)

def P (s t : ℕ → ℕ) (a b : ℕ) : Prop :=
  s a ≤ 20 ∧ t b ≤ 20 ∧ (0 < s b → 0 < s a ∧ s a < s b) ∧
    (0 < t a → 0 < t b ∧ t b < t a)

def Pass (r0 r1 s1 t1 s2 t2 : ℕ → ℕ) (t a b : ℕ) (reg : Bool) : Prop :=
  let u := forget a
  let v := forget b
  r0 u ≤ r0 v ∧ (RatsPack.stars a ≠ 0 → r0 u = r0 v →
    P s1 t1 a b ∧ (s1 a = 0 → t1 b = 0 →
      r1 u ≤ r1 v ∧ (r1 u = r1 v →
        P s2 t2 a b ∧ (s2 a = 0 → t2 b = 0 →
          reg = true ∧ if t = 0 then cycle u v else cycle v u))))

def Certified (r0 r1 s1 t1 s2 t2 : ℕ → ℕ) : Prop :=
  ∀ (t a b : ℕ) (u v : ℕ → ℕ) (reg : Bool), t ≤ 1 → 1+t ≤ a → a ≤ b → b ≤ 8+t →
    (t = 0 → a = 1) → (t = 1 → 11 ≤ a+b) → Runs t a b 0 t u v reg →
    Pass r0 r1 s1 t1 s2 t2 t (pack u) (pack (if t = 1 then inc 1 false v else v)) reg

end RatsCert

namespace RatsCert
open RatsPack RatsColumns RatsClassification

private lemma lookup_cap (xs : List ℕ) (n : ℕ) (h : pack (cap2 xs) = n) :
    cap (freq xs)
      ((n >>> 0) &&& 3)
      ((n >>> 2) &&& 3)
      ((n >>> 4) &&& 3)
      ((n >>> 6) &&& 3)
      ((n >>> 8) &&& 3)
      ((n >>> 10) &&& 3)
      ((n >>> 12) &&& 3)
      ((n >>> 14) &&& 3)
      ((n >>> 16) &&& 3) := by
  have hb : small (cap2 xs) := fun a => le_trans (min_le_left _ _) (by decide)
  have hr (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 9) :
      min (freq xs a) 2 = ((n >>> (2*(a-1))) &&& 3) := by
    rw [← h, get_packed hb ha]
    exact min_comm _ _
  exact ⟨hr 1 (by decide),
    hr 2 (by decide),
    hr 3 (by decide),
    hr 4 (by decide),
    hr 5 (by decide),
    hr 6 (by decide),
    hr 7 (by decide),
    hr 8 (by decide),
    hr 9 (by decide)⟩

theorem labels_of_cycle (xs ys : List ℕ)
    (h : cycle (pack (cap2 xs)) (pack (cap2 ys))) :
    ∃ regime, labels regime (freq xs) (freq ys) := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨.a, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.b, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.c, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.d, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.e, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.f, lookup_cap xs _ hx, lookup_cap ys _ hy⟩
  · exact ⟨.g, lookup_cap xs _ hx, lookup_cap ys _ hy⟩

end RatsCert

namespace RatsPack
open RatsColumns

def amount : Mode → ℕ
  | .single => 1
  | .repeated => 2
  | .marked => 3

def packedIn (m : Mode) (a b x : ℕ) : ℕ :=
  bump (bump x a (amount m)) b (amount m)

def packedOut (m : Mode) (r s z x : ℕ) : ℕ :=
  let v := match m with
    | .single => x
    | .repeated => bump x z 2
    | .marked => bump x z 3
  bump (bump v s 1) r 1

theorem RunsSmall {t a b c d : ℕ} {u v : ℕ → ℕ} {reg : Bool}
    (h : Runs t a b c d u v reg) : small u ∧ small v := by
  have h0 : small (fun _ => 0) := fun _ => Nat.zero_le 3
  induction h with
  | empty => exact ⟨h0, h0⟩
  | one => exact ⟨small_inc h0, small_inc h0⟩
  | both m _ _ _ _ _ _ _ _ _ _ ih =>
    cases m <;> simp only [putIn, putOut] <;> constructor <;>
      repeat' first | exact ih.1 | exact ih.2 | apply small_inc

theorem pack_putIn (m : Mode) (a b : ℕ) (u : ℕ → ℕ)
    (hu : small u) (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) :
    pack (putIn m a b u) = packedIn m a b (pack u) := by
  cases m with
  | single =>
    simp only [putIn, packedIn, amount]
    rw [pack_inc (small_inc hu) hb, pack_inc hu ha]
    rfl
  | repeated =>
    simp only [putIn, packedIn, amount]
    rw [inc_comm a b false false (inc a false u), pack_double (small_inc (small_inc hu)) hb,
      pack_double hu ha]
  | marked =>
    simp only [putIn, packedIn, amount]
    rw [pack_inc (small_inc hu) hb, pack_inc hu ha]
    rfl

theorem pack_putOut (m : Mode) (r s z : ℕ) (v : ℕ → ℕ)
    (hv : small v) (hr : 1 ≤ r ∧ r ≤ 9) (hs : 1 ≤ s ∧ s ≤ 9)
    (hz : m ≠ .single → 1 ≤ z ∧ z ≤ 9) :
    pack (putOut m r s z v) = packedOut m r s z (pack v) := by
  cases m with
  | single =>
    simp only [putOut, packedOut]
    rw [pack_inc (small_inc hv) hr, pack_inc hv hs]
    rfl
  | repeated =>
    simp only [putOut, packedOut]
    have hw : small (inc z false (inc z false v)) := small_inc (small_inc hv)
    rw [pack_inc (small_inc hw) hr, pack_inc hw hs, pack_double hv (hz (by intro e; cases e))]
    rfl
  | marked =>
    simp only [putOut, packedOut]
    have hw : small (inc z true v) := small_inc hv
    rw [pack_inc (small_inc hw) hr, pack_inc hw hs, pack_inc hv (hz (by intro e; cases e))]
    rfl

end RatsPack

namespace RatsTrim

def Gap (w : ℕ → ℕ → ℕ) (T i : ℕ) : Prop :=
  (∀ d, w i d ≤ T ∨ 100 * T < w i d) ∧ (∃ d, 100 * T < w i d)

def Peel (s t : ℕ → ℕ) (i : ℕ) : Prop :=
  s i ≤ 20 ∧ t (i+1) ≤ 20 ∧
  (0 < s (i+1) → 0 < s i ∧ s i < s (i+1)) ∧
  (0 < t i → 0 < t (i+1) ∧ t (i+1) < t i)

lemma count_sum (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) :
    (∑ d ∈ Finset.Icc 1 9, ds.count d) = ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr (h d (by simp))
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons, ht]
    rw [Finset.sum_ite_eq, if_pos hd]

private def level (j : ℕ) := 100 ^ (j+1)

private lemma level_next {j k : ℕ} (h : j < k) : 100 * level j ≤ level k := by
  unfold level
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- A window has 82 times and 9 possible nonzero counts at each time.
-- Each count can obstruct at most one of 739 disjoint geometric intervals.
private lemma omit_level (f : Fin 82 × Fin 9 → ℕ) :
    ∃ k : Fin 739, ∀ p, f p ≤ level k ∨ 100 * level k < f p := by
  classical
  by_contra! h
  choose g hlo hhi using h
  have hinj : Function.Injective g := by
    intro x y he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · have hh := (hhi x).trans (level_next (show x.val < y.val from hxy))
      rw [he] at hh
      exact (hlo y).not_ge hh
    · have hh := (hhi y).trans (level_next (show y.val < x.val from hyx))
      rw [← he] at hh
      exact (hlo x).not_ge hh
  have hsize := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsize
  omega

private lemma level_mono {j k : ℕ} (h : j ≤ k) : level j ≤ level k :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)

lemma large_windows (w : ℕ → ℕ → ℕ)
    (hsupp : ∀ i d, w i d ≠ 0 → 1 ≤ d ∧ d ≤ 9)
    (hgrow : ∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < ∑ d ∈ Finset.Icc 1 9, w i d) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ T : ℕ, 2 ≤ T ∧ ∀ i, n ≤ i → i ≤ n+81 → Gap w T i := by
  obtain ⟨N,hN⟩ := hgrow (9 * (100 * level 738))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨k,hk⟩ := omit_level (fun p => w (n+p.1.val) (p.2.val+1))
  have low : 100^1 ≤ level k := Nat.pow_le_pow_right (by decide) (by omega)
  have high : level k ≤ level 738 := level_mono (show k.val ≤ 738 by omega)
  refine ⟨level k, (show 2 ≤ 100 ^ 1 by decide).trans low, ?_⟩
  intro i hi hi'
  constructor
  · intro d
    by_cases hd : w i d = 0
    · exact .inl (by rw [hd]; exact Nat.zero_le _)
    have hd' := hsupp i d hd
    have hp := hk (⟨i-n, by omega⟩,⟨d-1,by omega⟩)
    change w (n+(i-n)) (d-1+1) ≤ level k ∨ 100 * level k < w (n+(i-n)) (d-1+1) at hp
    rw [Nat.add_sub_of_le hi, show d-1+1=d by omega] at hp
    exact hp
  · by_contra! bad
    have bound := Finset.sum_le_card_nsmul (Finset.Icc 1 9) (w i) (100 * level k)
      (fun d _ => bad d)
    rw [Nat.card_Icc, smul_eq_mul] at bound
    exact (hN i (hn.trans hi)).not_ge (bound.trans
      (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left 100 high)))

private lemma flat (r : ℕ → ℕ) (B n : ℕ) (hb : ∀ i, r i ≤ B)
    (hm : ∀ i ≥ n, r i ≤ r (i+1)) :
    ∃ N ≥ n, ∀ i ≥ N, r i = r (i+1) := by
  classical
  have hex : ∃ d : ℕ, ∃ i ≥ n, B - r i = d := ⟨B - r n, n, le_rfl, rfl⟩
  obtain ⟨N,hN,he⟩ := Nat.find_spec hex
  refine ⟨N,hN,?_⟩
  intro i hi
  have hle : r N ≤ r i := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (hm i (hN.trans hi))
  have hmax : Nat.find hex ≤ B - r (i+1) := Nat.find_min' hex ⟨i+1,by omega,rfl⟩
  have := hm i (hN.trans hi)
  have := hb (i+1)
  omega

lemma peel_inside (s t : ℕ → ℕ) (n m : ℕ)
    (h : ∀ i, n ≤ i → i < m → Peel s t i) :
    ∀ i, n+20 ≤ i → i+20 < m → s i = 0 ∧ t (i+1) = 0 := by
  have left (k i : ℕ) (hli : n+k ≤ i) (hir : i < m) (hp : 0 < s i) : k < s i := by
    induction k generalizing i with
    | zero => exact hp
    | succ k ih =>
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨hpos,hlt⟩ := (h i (by omega) (by omega)).2.2.1 hp
        have := ih i (by omega) (by omega) hpos
        omega
  have right (k i : ℕ) (hli : n ≤ i) (hir : i+k ≤ m) (hp : 0 < t i) : k < t i := by
    induction k generalizing i with
    | zero => exact hp
    | succ k ih =>
      obtain ⟨hpos,hlt⟩ := (h i hli (by omega)).2.2.2 hp
      have := ih (i+1) (by omega) (by omega) hpos
      omega
  intro i hi hj
  obtain ⟨hs,ht,_⟩ := h i (by omega) (by omega)
  constructor
  · by_contra! hn
    have := left 20 i hi (by omega) (by omega)
    omega
  · by_contra! hn
    have := right 20 (i+1) (by omega) (by omega) (by omega)
    omega

theorem stabilize (w : ℕ → ℕ → ℕ) (r0 r1 : ℕ → ℕ)
    (s1 t1 s2 t2 : ℕ → ℕ → ℕ) (good : ℕ → Prop)
    (hsupp : ∀ i d, w i d ≠ 0 → 1 ≤ d ∧ d ≤ 9)
    (hgrow : ∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < ∑ d ∈ Finset.Icc 1 9, w i d)
    (B : ℕ) (hb : ∀ i, r0 i ≤ B ∧ r1 i ≤ B)
    (h0 : ∀ i, r0 i ≤ r0 (i+1))
    (hstep : ∀ T i, 2 ≤ T → Gap w T i → Gap w T (i+1) → r0 i = r0 (i+1) →
      Peel (s1 T) (t1 T) i ∧
      (s1 T i = 0 → t1 T (i+1) = 0 →
        r1 i ≤ r1 (i+1) ∧ (r1 i = r1 (i+1) →
          Peel (s2 T) (t2 T) i ∧ (s2 T i = 0 → t2 T (i+1) = 0 → good i)))) :
    ∃ N : ℕ, ∀ i ≥ N, good i := by
  obtain ⟨W,hW⟩ := large_windows w hsupp hgrow
  obtain ⟨N0,hNW,hflat⟩ := flat r0 B W (fun i => (hb i).1) (fun i _ => h0 i)
  have stage (n : ℕ) (hn : N0 ≤ n) :
      ∃ T, ∀ i, n+20 ≤ i → i < n+61 →
        r1 i ≤ r1 (i+1) ∧ (r1 i = r1 (i+1) →
          Peel (s2 T) (t2 T) i ∧ (s2 T i = 0 → t2 T (i+1) = 0 → good i)) := by
    obtain ⟨T,hT,hvalid⟩ := hW n (hNW.trans hn)
    have step (i : ℕ) (lo : n ≤ i) (hi : i < n+81) :=
      hstep T i hT (hvalid i lo hi.le) (hvalid (i+1) (by omega) hi)
        (hflat i (hn.trans lo))
    have zero := peel_inside (s1 T) (t1 T) n (n+81)
      (fun i hi hj => (step i hi hj).1)
    refine ⟨T,?_⟩
    intro i hi hj
    obtain ⟨hs,ht⟩ := zero i hi (by omega)
    exact (step i (by omega) (by omega)).2 hs ht
  have mono1 : ∀ i ≥ N0+20, r1 i ≤ r1 (i+1) := by
    intro i hi
    obtain ⟨_,hs⟩ := stage (i-20) (by omega)
    exact (hs i (by omega) (by omega)).1
  obtain ⟨N1,hN1,hflat1⟩ := flat r1 B (N0+20) (fun i => (hb i).2) mono1
  refine ⟨N1+40,?_⟩
  intro i hi
  let n := i-40
  have hn : N1 ≤ n := by unfold n; omega
  obtain ⟨T,hT⟩ := stage n (by omega)
  have equal (j : ℕ) (hj : n+20 ≤ j) (hj' : j < n+61) :=
    (hT j hj hj').2 (hflat1 j (by omega))
  have zero := peel_inside (s2 T) (t2 T) (n+20) (n+61)
    (fun j hj hk => (equal j hj hk).1)
  have he : i = n+40 := by unfold n; omega
  obtain ⟨hs,ht⟩ := zero i (by omega) (by omega)
  exact (equal i (by omega) (by omega)).2 hs ht

end RatsTrim

namespace RatsBridge

open OMA.S_oeis_a164338 RatsAlternation RatsClosure RatsColumns RatsPack RatsCert
open RatsClassification (labels freq)

private def plain (ds : List ℕ) := pack (cap2 ds)
private def marked (T : ℕ) (ds : List ℕ) := pack (profile T ds)

private lemma profile_small (T : ℕ) (ds : List ℕ) : RatsPack.small (profile T ds) := by
  intro d
  unfold profile
  split <;> omega

private lemma bounds {x t : ℕ} (ht : t ≤ 1) (h : ExactStep x t) :
    ∀ d ∈ Nat.digits 10 x, 1 ≤ d ∧ d ≤ 9 := by
  intro d hd
  have := h.2.1 d hd
  omega

private lemma chron (n N i : ℕ) :
    word n N (i+1) = Nat.digits 10 (rats ((rats^[N+i]) n)) := by
  unfold word
  rw [← Nat.add_assoc, Function.iterate_succ_apply']

private lemma growth (n N : ℕ) (he : ∀ i : ℕ, ExactStep ((rats^[N+i]) n) (i%2)) :
    ∀ B : ℕ, ∃ M : ℕ, ∀ i ≥ M, B < ∑ d ∈ Finset.Icc 1 9, (word n N i).count d := by
  have next (i : ℕ) : (word n N (i+1)).length = (word n N i).length + i%2 := by
    rw [chron]
    exact ((he i).2.2.2.2.1.length_eq).trans (he i).2.2.2.1
  have low (i : ℕ) : i ≤ 2*(word n N i).length + i%2 := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [next]
      omega
  intro B
  refine ⟨2*B+2,?_⟩
  intro i hi
  rw [RatsTrim.count_sum (word n N i) (bounds (by omega : i%2 ≤ 1) (he i))]
  have := low i
  omega

private def Safe (r0 r1 s1 t1 s2 t2 : ℕ → ℕ) (t T : ℕ) (xs ys : List ℕ) : Prop :=
  let u := plain xs
  let v := plain ys
  let a := marked T xs
  let b := marked T ys
  r0 u ≤ r0 v ∧ ((∃ d, 100*T < xs.count d) → r0 u = r0 v →
    P s1 t1 a b ∧ (s1 a = 0 → t1 b = 0 →
      r1 u ≤ r1 v ∧ (r1 u = r1 v →
        P s2 t2 a b ∧ (s2 a = 0 → t2 b = 0 → Good t xs ys))))

private theorem safe_edge
    (r0 r1 s1 t1 s2 t2 : ℕ → ℕ) (H : Certified r0 r1 s1 t1 s2 t2)
    (x t T : ℕ) (ht : t ≤ 1) (hT : 2 ≤ T) (he : ExactStep x t)
    (hg : ∀ d, (Nat.digits 10 x).count d ≤ T ∨ 100*T < (Nat.digits 10 x).count d)
    (hg' : ∀ d, (Nat.digits 10 (rats x)).count d ≤ T ∨
      100*T < (Nat.digits 10 (rats x)).count d) :
    Safe r0 r1 s1 t1 s2 t2 t T (Nat.digits 10 x) (Nat.digits 10 (rats x)) := by
  obtain ⟨out,hadd,hperm,hout⟩ := exact_add x t ht he
  have hcount := List.perm_iff_count.mp hperm
  have hin := bounds ht he
  obtain ⟨v,hdecor,hev⟩ := hadd.starred ht hT he.1 hin hout
    hg (fun d => by rw [hcount d]; exact hg' d)
  have hv : (if t = 1 then inc 1 false v else v) = profile T (Nat.digits 10 (rats x)) := by
    rw [hev]
    funext d
    simp only [profile,hcount d]
  obtain ⟨reg,hruns,huniform⟩ := hdecor.runs ht (by decide) he.1 hin hout
  obtain ⟨a,b,hb,ha,hzero,hone⟩ := exact_ends x t he
  rw [ha,hb] at hruns
  have hmemb : b ∈ Nat.digits 10 x := by
    cases hx : Nat.digits 10 x with
    | nil => rw [hx] at hb; cases hb
    | cons d ds => rw [hx] at hb; simp at hb; simp [hb]
  have hne : Nat.digits 10 x ≠ [] := by intro h; rw [h] at ha; cases ha
  rw [List.getLast?_eq_some_getLast hne] at ha
  have hmema : a ∈ Nat.digits 10 x := by
    rw [← Option.some.inj ha]
    apply List.getLast_mem
  have hab : a ≤ b := by
    rw [← Option.some.inj ha]
    exact he.1.rel_getLast hmemb
  have hp := H t a b _ _ reg ht (he.2.1 _ hmema).1 hab (he.2.1 _ hmemb).2
    hzero hone hruns
  rw [hv] at hp
  have forget_one (ds : List ℕ) : forget (pack (profile T ds)) = plain ds := by
    rw [RatsPack.forget_pack (profile_small T ds)]
    unfold plain
    apply congrArg pack
    funext d
    unfold profile cap2
    split <;> omega
  unfold Pass at hp
  rw [forget_one,forget_one] at hp
  refine ⟨hp.1,?_⟩
  rintro ⟨d,hd⟩ hr
  have hmem : d ∈ Nat.digits 10 x := List.count_pos_iff.mp (by omega)
  have hstar := RatsPack.stars_ne_zero (profile_small T _) (hin d hmem)
    (show profile T (Nat.digits 10 x) d = 3 by rw [profile, if_pos (by omega)])
  obtain ⟨p1,next⟩ := hp.2 hstar hr
  refine ⟨p1,?_⟩
  intro hsa htb
  obtain ⟨hr1,next'⟩ := next hsa htb
  refine ⟨hr1,?_⟩
  intro hr1'
  obtain ⟨p2,last⟩ := next' hr1'
  refine ⟨p2,?_⟩
  intro hsa' htb'
  obtain ⟨hreg,hcyc⟩ := last hsa' htb'
  by_cases ht0 : t = 0
  · rw [if_pos ht0] at hcyc
    obtain ⟨tag,hg⟩ := RatsCert.labels_of_cycle (Nat.digits 10 x) (Nat.digits 10 (rats x)) hcyc
    exact ⟨tag,by rw [if_pos ht0]; exact hg,out,huniform hreg rfl,hperm⟩
  · rw [if_neg ht0] at hcyc
    obtain ⟨tag,hg⟩ := RatsCert.labels_of_cycle (Nat.digits 10 (rats x)) (Nat.digits 10 x) hcyc
    exact ⟨tag,by rw [if_neg ht0]; exact hg,out,huniform hreg rfl,hperm⟩

theorem orbit_of_certificate
    (r0 r1 s1 t1 s2 t2 : ℕ → ℕ)
    (hb : ∀ x, r0 x ≤ 256 ∧ r1 x ≤ 256)
    (H : Certified r0 r1 s1 t1 s2 t2) :
    ∀ n : ℕ, (∀ k : ℕ, (Nat.digits 10 ((rats^[2*(k+1)]) n)).length =
      (Nat.digits 10 ((rats^[2*k]) n)).length + 1) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444 := by
  apply orbit_of_tail_condition
  intro n N he
  let ds := word n N
  let w := fun i d => (ds i).count d
  have edge (T i : ℕ) (hT : 2 ≤ T)
      (h : ∀ d, w i d ≤ T ∨ 100*T < w i d)
      (h' : ∀ d, w (i+1) d ≤ T ∨ 100*T < w (i+1) d) :
      Safe r0 r1 s1 t1 s2 t2 (i%2) T (ds i) (ds (i+1)) := by
    unfold w ds at h'
    unfold ds
    rw [chron] at h' ⊢
    exact safe_edge _ _ _ _ _ _ H _ _ T (by omega) hT (he i) h h'
  refine RatsTrim.stabilize w (fun i => r0 (plain (ds i))) (fun i => r1 (plain (ds i)))
    (fun T i => s1 (marked T (ds i))) (fun T i => t1 (marked T (ds i)))
    (fun T i => s2 (marked T (ds i))) (fun T i => t2 (marked T (ds i)))
    (fun i => Good (i%2) (ds i) (ds (i+1))) ?_ (growth n N he) 256
    (fun i => hb _) ?_ ?_
  · intro i d hd
    exact bounds (by omega : i%2 ≤ 1) (he i) d (List.count_pos_iff.mp (Nat.pos_of_ne_zero hd))
  · intro i
    let T := (ds i).length + (ds (i+1)).length + 2
    have low (j : ℕ) (hle : (ds j).length ≤ T) : ∀ d, w j d ≤ T ∨ 100*T < w j d :=
      fun d => .inl (List.count_le_length.trans hle)
    exact (edge T i (by unfold T; omega)
      (low i (by unfold T; omega)) (low (i+1) (by unfold T; omega))).1
  · intro T i hT h h' hr
    exact (edge T i hT h.1 h'.1).2 h.2 hr

end RatsBridge

namespace RatsScan
open RatsPack RatsColumns

def bit (a : ℕ) := 1 <<< (2*(a-1))
def mask (a b z : ℕ) : ℕ × ℕ := (bit a ||| bit b, bit z)
def fill (x m : ℕ) : ℕ := (x ||| (m <<< 1)) - (x &&& m)
def more (t a b z : ℕ) (ms : List (ℕ × ℕ)) :=
  if 2 ≤ z+t ∧ z+t ≤ 9 then mask a b z :: ms else ms

/-- An expansion first chooses which runs repeat, and can then mark any chosen run. -/
inductive Paint : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (x y : ℕ) : Paint [] x y x y
  | no {ms x y u v} (m : ℕ × ℕ) (h : Paint ms x y u v) : Paint (m::ms) x y u v
  | yes {ms x y u v} (m : ℕ × ℕ) (h : Paint ms (x ||| m.1) (y ||| m.2) u v) :
      Paint (m::ms) x y u v

inductive Expand : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ → Prop
  | nil {x y ms u v} (h : Paint ms x y u v) (hx : forget u = x) (hy : forget v = y) : Expand [] x y ms u v
  | no {ks x y ms u v} (m : ℕ × ℕ) (h : Expand ks x y ms u v) :
      Expand (m::ks) x y ms u v
  | yes {ks x y ms u v} (m : ℕ × ℕ)
      (h : Expand ks (fill x m.1) (fill y m.2) (m::ms) u v) :
      Expand (m::ks) x y ms u v

end RatsScan

namespace RatsScan
open RatsPack RatsColumns

inductive Shape (t : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → List (ℕ × ℕ) → Bool → Prop
  | empty {c : ℕ} (hc : c ≤ 1) : Shape t 10 0 c c (fun _ => 0) (fun _ => 0) [] true
  | one {a c d r : ℕ} (ha : 1 ≤ a ∧ a ≤ 9) (hc : c ≤ 1)
      (eq : a+a+c = r+10*d) (hr : 2 ≤ r+t ∧ r+t ≤ 9) :
      Shape t a a c d (inc a false (fun _ => 0)) (inc r false (fun _ => 0)) [] (d == t)
  | both {a b c d j r s z l h : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)} {reg : Bool}
      (hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 9) (hc : c ≤ 1)
      (lo : b+a+c = r+10*d) (hi : a+b+j = s+10*d)
      (hr : 2 ≤ r+t ∧ r+t ≤ 9) (hs : 2 ≤ s+t ∧ s+t ≤ 9)
      (hz : z = a+b+d-10*d)
      (inner : Shape t l h d j u v ms reg) (strict : inside a b l h u) :
      Shape t a b c d (putIn .single a b u) (putOut .single r s z v)
        (more t a b z ms) ((d == t) && reg)

end RatsScan

-- A164338.R3.H2, @billylubanski with Codex (gpt-6.3-astra).
-- The two-bit masks select a set, so the two positions may coincide.
namespace RatsScan
open RatsPack

variable {f g : ℕ → ℕ} {a b : ℕ}

private lemma or_cons (u v x y : ℕ) (hu : u ≤ 3) (hv : v ≤ 3) :
    ((u+4*x) ||| (v+4*y)) = (u ||| v) + 4 * (x ||| y) := by
  have h := Nat.mod_add_div ((u+4*x) ||| (v+4*y)) (2^2)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow,
      show (u+4*x) % 2^2 = u by omega, show (v+4*y) % 2^2 = v by omega,
      show (u+4*x) / 2^2 = x by omega, show (v+4*y) / 2^2 = y by omega] at h
  exact h.symm

private lemma and_cons (u v x y : ℕ) (hu : u ≤ 3) (hv : v ≤ 3) :
    ((u+4*x) &&& (v+4*y)) = (u &&& v) + 4 * (x &&& y) := by
  have h := Nat.mod_add_div ((u+4*x) &&& (v+4*y)) (2^2)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
      show (u+4*x) % 2^2 = u by omega, show (v+4*y) % 2^2 = v by omega,
      show (u+4*x) / 2^2 = x by omega, show (v+4*y) / 2^2 = y by omega] at h
  exact h.symm

theorem pack_or (hf : small f) (hg : small g) :
    (pack f ||| pack g) = pack (fun d => f d ||| g d) := by
  have step (d x y : ℕ) := or_cons (f d) (g d) x y (hf d) (hg d)
  simp only [pack, step]
  rfl

theorem pack_and (hf : small f) (hg : small g) :
    (pack f &&& pack g) = pack (fun d => f d &&& g d) := by
  have step (d x y : ℕ) := and_cons (f d) (g d) x y (hf d) (hg d)
  simp only [pack, step]
  rfl

private theorem one_bit (ha : 1 ≤ a ∧ a ≤ 9) :
    bit a = pack (fun i => if i = a then 1 else 0) := by
  obtain ⟨lo,hi⟩ := ha
  interval_cases a <;> rfl

private theorem two_bits (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) :
    (bit a ||| bit b) = pack (fun i => if i = a ∨ i = b then 1 else 0) := by
  have h (k : ℕ) : small (fun i => if i = k then 1 else 0) := by
    intro i
    dsimp only
    split <;> decide
  rw [one_bit ha, one_bit hb, pack_or (h a) (h b)]
  apply congrArg pack
  funext d
  split_ifs <;> first | rfl | omega

private theorem fill_digit (u v : ℕ) (hu : u ≤ 3) (hv : v ≤ 1) :
    (u ||| 2*v) = (if v = 1 then 2 else u) + (u &&& v) := by
  interval_cases u <;> interval_cases v <;> decide

private theorem fill_pack (hf : small f) (hg : ∀ i, g i ≤ 1) :
    fill (pack f) (pack g) = pack (fun i => if g i = 1 then 2 else f i) := by
  have shift : pack g <<< 1 = pack (fun i => 2*g i) := by
    rw [Nat.shiftLeft_eq]
    simp only [pack]
    omega
  have sm : small g := fun i => (hg i).trans (by decide)
  have sm' : small (fun i => 2*g i) := by
    intro i
    have := hg i
    dsimp only
    omega
  rw [fill, shift, pack_or hf sm', pack_and hf sm]
  apply Nat.sub_eq_of_eq_add
  have add (u v : ℕ → ℕ) : pack (fun i => u i + v i) = pack u + pack v := by
    simp only [pack]
    omega
  rw [← add]
  apply congrArg pack
  funext i
  exact fill_digit _ _ (hf i) (hg i)

private theorem paint_pack (hf : small f) (hg : ∀ i, g i ≤ 1)
    (hs : ∀ i, g i = 1 → 2 ≤ f i) :
    (pack f ||| pack g) = pack (fun i => if g i = 1 then 3 else f i) := by
  rw [pack_or hf (fun i => (hg i).trans (by decide))]
  apply congrArg pack
  funext i
  by_cases h : g i = 1
  · have h' := hs i h
    have h'' := hf i
    rw [if_pos h, h]
    rcases (show f i = 2 ∨ f i = 3 by omega) with h2 | h3
    · rw [h2]; rfl
    · rw [h3]; rfl
  · have := hg i
    rw [if_neg h, show g i = 0 by omega, Nat.or_zero]

theorem fill_one (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) :
    fill (pack f) (bit a) = pack (fun d => if d = a then 2 else f d) := by
  rw [one_bit ha, fill_pack hf (by intro i; split <;> decide)]
  simp

theorem fill_two (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) :
    fill (pack f) (bit a ||| bit b) = pack (fun d => if d = a ∨ d = b then 2 else f d) := by
  rw [two_bits ha hb, fill_pack hf (by intro i; split <;> decide)]
  apply congrArg pack
  funext d
  by_cases h : d = a ∨ d = b <;> simp [h]

theorem paint_one (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) (hfa : 2 ≤ f a) :
    (pack f ||| bit a) = pack (fun d => if d = a then 3 else f d) := by
  have hs : ∀ i : ℕ, (if i = a then 1 else 0) = 1 → 2 ≤ f i := by
    intro i hi
    simp at hi
    exact hi.symm ▸ hfa
  rw [one_bit ha, paint_pack hf (by intro i; split <;> decide) hs]
  simp

theorem paint_two (hf : small f) (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9)
    (hfa : 2 ≤ f a) (hfb : 2 ≤ f b) :
    (pack f ||| (bit a ||| bit b)) = pack (fun d => if d = a ∨ d = b then 3 else f d) := by
  have hs : ∀ i : ℕ, (if i = a ∨ i = b then 1 else 0) = 1 → 2 ≤ f i := by
    intro i hi
    by_cases h : i = a ∨ i = b
    · rcases h with rfl | rfl <;> assumption
    · simp [h] at hi
  rw [two_bits ha hb, paint_pack hf (by intro i; split <;> decide) hs]
  apply congrArg pack
  funext d
  by_cases h : d = a ∨ d = b <;> simp [h]

end RatsScan

namespace RatsScan
open RatsPack RatsColumns

private lemma incTiny {f : ℕ → ℕ} {a : ℕ}
    (h : ∀ i, f i ≤ 2) : ∀ i, inc a false f i ≤ 2 := by
  intro i
  have := h i
  unfold inc
  simp only [Bool.false_eq_true, false_or]
  split_ifs <;> omega

theorem Shape.tiny {t a b c d : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)} {reg : Bool}
    (h : Shape t a b c d u v ms reg) : (∀ i, u i ≤ 2) ∧ (∀ i, v i ≤ 2) := by
  have h0 : ∀ i : ℕ, (fun _ : ℕ => 0) i ≤ 2 := fun _ => Nat.zero_le 2
  induction h with
  | empty => exact ⟨h0,h0⟩
  | one => exact ⟨incTiny h0,incTiny h0⟩
  | both _ _ _ _ _ _ _ _ _ ih => exact ⟨incTiny (incTiny ih.1), incTiny (incTiny ih.2)⟩

private def pre : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], f => f
  | a::l, f => pre l (inc a false f)

private theorem preSmall (l : List ℕ) {f : ℕ → ℕ} (h : small f) : small (pre l f) := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih => exact ih (small_inc h)

private theorem preTiny (l : List ℕ) {f : ℕ → ℕ} (h : ∀ i, f i ≤ 2) :
    ∀ i, pre l f i ≤ 2 := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih => exact ih (incTiny h)
private lemma preInc (l : List ℕ) (a : ℕ) (p : Bool) (f : ℕ → ℕ) :
    pre l (inc a p f) = inc a p (pre l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    simp only [pre]
    rw [inc_comm i a, ih]

private lemma repInput (l : List ℕ) (a b : ℕ) (f : ℕ → ℕ) :
    pre l (putIn .repeated a b f) =
      inc b false (inc b false (inc a false (inc a false (pre l (putIn .single a b f))))) := by
  simp only [putIn, preInc, inc_comm, incMany]

private lemma repOutput (l : List ℕ) (r s z : ℕ) (f : ℕ → ℕ) :
    pre l (putOut .repeated r s z f) =
      inc z false (inc z false (pre l (putOut .single r s z f))) := by
  simp only [putOut, preInc, inc_comm]

private lemma markInput (l : List ℕ) (a b : ℕ) (f : ℕ → ℕ) :
    pre l (putIn .marked a b f) =
      inc b true (inc a true (pre l (putIn .repeated a b f))) := by
  simp only [putIn, preInc, inc_comm, markedInc]

private lemma markOutput (l : List ℕ) (r s z : ℕ) (f : ℕ → ℕ) :
    pre l (putOut .marked r s z f) =
      inc z true (pre l (putOut .repeated r s z f)) := by
  simp only [putOut, preInc, inc_comm, markedInc]

private lemma asSmall {f : ℕ → ℕ} (h : ∀ i, f i ≤ 2) : small f :=
  fun i => le_trans (h i) (by decide)

private lemma incTwice {f : ℕ → ℕ} (h : ∀ i, f i ≤ 2) (a k : ℕ) :
    inc a false (inc a false f) k = if k=a then 2 else f k := by
  by_cases he : k=a
  · subst k
    rw [if_pos rfl]
    exact le_antisymm (incTiny (incTiny h) _) (incPairLarge a f)
  · simp [inc,he]

private lemma inputFill (l : List ℕ) (a b : ℕ) (f : ℕ → ℕ)
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) (hf : ∀ i, f i ≤ 2) :
    fill (pack (pre l (putIn .single a b f))) (bit a ||| bit b) =
      pack (pre l (putIn .repeated a b f)) := by
  have hs : ∀ i, pre l (putIn .single a b f) i ≤ 2 :=
    preTiny l (incTiny (incTiny hf))
  rw [fill_two (asSmall hs) ha hb, repInput]
  apply congrArg pack
  funext d
  rw [incTwice (incTiny (incTiny hs)), incTwice hs]
  split_ifs <;> simp_all

private lemma outputFill (l : List ℕ) (r s z : ℕ) (f : ℕ → ℕ)
    (hz : 1 ≤ z ∧ z ≤ 9) (hf : ∀ i, f i ≤ 2) :
    fill (pack (pre l (putOut .single r s z f))) (bit z) =
      pack (pre l (putOut .repeated r s z f)) := by
  have hs : ∀ i, pre l (putOut .single r s z f) i ≤ 2 :=
    preTiny l (incTiny (incTiny hf))
  rw [fill_one (asSmall hs) hz, repOutput]
  exact congrArg pack (funext fun d => (incTwice hs z d).symm)

private lemma incKeep {f : ℕ → ℕ} {a i : ℕ} {p : Bool} (h : 2 ≤ f i) :
    2 ≤ inc a p f i := by
  unfold inc
  split_ifs <;> omega

private lemma forgetMark {f : ℕ → ℕ} {a : ℕ} (hf : small f) (ha : 2 ≤ f a) :
    forget (pack (inc a true f)) = forget (pack f) := by
  rw [forget_pack (small_inc hf), forget_pack hf]
  apply congrArg pack
  funext i
  by_cases h : i=a
  · subst i
    rw [min_eq_left ha]
    simp [inc]
  · simp [inc,h]

private lemma inputPaint (l : List ℕ) (a b : ℕ) (f : ℕ → ℕ)
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) (hf : small f) :
    (pack (pre l (putIn .repeated a b f)) ||| (bit a ||| bit b)) =
        pack (pre l (putIn .marked a b f)) ∧
    forget (pack (pre l (putIn .marked a b f))) =
        forget (pack (pre l (putIn .repeated a b f))) := by
  have hs : small (pre l (putIn .repeated a b f)) :=
    preSmall _ (small_inc (small_inc (small_inc (small_inc hf))))
  have la : 2 ≤ pre l (putIn .repeated a b f) a := by
    rw [repInput]
    exact incKeep (incKeep (incPairLarge a _))
  have lb : 2 ≤ pre l (putIn .repeated a b f) b := by
    rw [repInput]
    exact incPairLarge b _
  rw [markInput, paint_two hs ha hb la lb, forgetMark (small_inc hs) (incKeep lb),
    forgetMark hs la]
  refine ⟨congrArg pack ?_, rfl⟩
  funext i
  by_cases h : i = b
  · simp [inc,h]
  · simp [inc,h]

private lemma outputPaint (l : List ℕ) (r s z : ℕ) (f : ℕ → ℕ)
    (hz : 1 ≤ z ∧ z ≤ 9) (hf : small f) :
    (pack (pre l (putOut .repeated r s z f)) ||| bit z) =
        pack (pre l (putOut .marked r s z f)) ∧
    forget (pack (pre l (putOut .marked r s z f))) =
        forget (pack (pre l (putOut .repeated r s z f))) := by
  have hs : small (pre l (putOut .repeated r s z f)) :=
    preSmall _ (small_inc (small_inc (small_inc (small_inc hf))))
  have lz : 2 ≤ pre l (putOut .repeated r s z f) z := by
    rw [repOutput]
    exact incPairLarge z _
  rw [markOutput, paint_one hs hz lz, forgetMark hs lz]
  refine ⟨congrArg pack ?_, rfl⟩
  funext i
  simp [inc]

/-- Ordinary outer columns have already been added to the base shape.
The mask list ks contains choices made outside the current run, to be
painted only after all inner repetitions have been selected. -/
private def Delayed (ms : List (ℕ × ℕ)) (u v U V : ℕ → ℕ) : Prop :=
  ∀ (l k : List ℕ) (ks : List (ℕ × ℕ)) (x y : ℕ),
    Paint ks (pack (pre l U)) (pack (pre k V)) x y →
    forget x = forget (pack (pre l U)) → forget y = forget (pack (pre k V)) →
    Expand ms (pack (pre l u)) (pack (pre k v)) ks x y

private theorem forgetTiny {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 2) : forget (pack f) = pack f := by
  rw [forget_pack (asSmall hf)]
  exact congrArg pack (funext fun i => min_eq_right (hf i))

private theorem delayedStart {u v : ℕ → ℕ} (hu : ∀ i, u i ≤ 2) (hv : ∀ i, v i ≤ 2) :
    Delayed [] u v u v := by
  intro l k ks x y h hx hy
  exact .nil h (hx.trans (forgetTiny (preTiny l hu))) (hy.trans (forgetTiny (preTiny k hv)))

private theorem delayedSingle {u v U V : ℕ → ℕ} {ms : List (ℕ × ℕ)}
    (h : Delayed ms u v U V) (t a b r s z : ℕ) :
    Delayed (more t a b z ms) (putIn .single a b u) (putOut .single r s z v)
      (putIn .single a b U) (putOut .single r s z V) := by
  intro l k ks x y p hx hy
  have h0 := h (a::b::l) (s::r::k) ks x y p hx hy
  unfold more
  split
  · exact .no _ h0
  · exact h0

private theorem delayedMany {u v U V : ℕ → ℕ} {ms : List (ℕ × ℕ)}
    (h : Delayed ms u v U V) (t a b r s z : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) (hz : 1 ≤ z ∧ z ≤ 9)
    (hz' : 2 ≤ z+t ∧ z+t ≤ 9) (hu : ∀ i, u i ≤ 2) (hv : ∀ i, v i ≤ 2) :
    Delayed (more t a b z ms) (putIn .single a b u) (putOut .single r s z v)
      (putIn .repeated a b U) (putOut .repeated r s z V) := by
  intro l k ks x y p hx hy
  rw [more, if_pos hz']
  apply Expand.yes
  simp only [mask, inputFill l a b u ha hb hu, outputFill k r s z v hz hv]
  exact h (a::b::a::b::l) (z::z::s::r::k) _ x y (.no _ p) hx hy

private theorem delayedMarked {u v U V : ℕ → ℕ} {ms : List (ℕ × ℕ)}
    (h : Delayed ms u v U V) (t a b r s z : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9) (hz : 1 ≤ z ∧ z ≤ 9)
    (hz' : 2 ≤ z+t ∧ z+t ≤ 9) (hu : ∀ i, u i ≤ 2) (hv : ∀ i, v i ≤ 2)
    (hU : small U) (hV : small V) :
    Delayed (more t a b z ms) (putIn .single a b u) (putOut .single r s z v)
      (putIn .marked a b U) (putOut .marked r s z V) := by
  intro l k ks x y p hx hy
  rw [more, if_pos hz']
  apply Expand.yes
  simp only [mask, inputFill l a b u ha hb hu, outputFill k r s z v hz hv]
  obtain ⟨pin,fin⟩ := inputPaint l a b U ha hb hU
  obtain ⟨pout,fout⟩ := outputPaint k r s z V hz hV
  rw [← pin, ← pout] at p
  exact h (a::b::a::b::l) (z::z::s::r::k) _ x y (.yes _ p) (hx.trans fin) (hy.trans fout)

private theorem Runs_to_shape {t a b c d : ℕ} {U V : ℕ → ℕ} {reg : Bool}
    (ht : t ≤ 1) (h : Runs t a b c d U V reg) :
    ∃ u v ms, Shape t a b c d u v ms reg ∧ Delayed ms u v U V ∧
      (a = b → U = inc a false (fun _ => 0) → u = U) := by
  have h0 : ∀ i : ℕ, (fun _ : ℕ => 0) i ≤ 2 := fun _ => Nat.zero_le 2
  induction h with
  | empty hc =>
    exact ⟨_,_,_,.empty hc,delayedStart h0 h0,fun _ _ => rfl⟩
  | one ha hc eq hr =>
    exact ⟨_,_,_,.one ha hc eq hr,delayedStart (incTiny h0) (incTiny h0),fun _ _ => rfl⟩
  | @both a b c d j r s z l g U V reg m hab hc lo hi hr hs hz hzok inner strict ih =>
    obtain ⟨u,v,ms,shape,delay,center⟩ := ih
    have hinside : inside a b l g u := by
      obtain ⟨al,gb,rest⟩ := strict
      refine ⟨al,gb,?_⟩
      by_cases he : a < l ∨ g < b
      · exact he.imp_right Or.inl
      · have hla : l = a := by omega
        have hgb : g = b := by omega
        subst l
        subst g
        rcases rest with hlt | hlt | ⟨e,one⟩
        · omega
        · omega
        · exact Or.inr (Or.inr ⟨e,(center e one).trans one⟩)
    refine ⟨_,_,_,.both hab hc lo hi hr hs hz shape hinside,?_,?_⟩
    · have ha : 1 ≤ a ∧ a ≤ 9 := by omega
      have hb : 1 ≤ b ∧ b ≤ 9 := by omega
      cases m with
      | single => exact delayedSingle delay _ _ _ _ _ _
      | repeated =>
        have hz' := hzok (by intro h; cases h)
        exact delayedMany delay _ _ _ _ _ _ ha hb (by omega) hz' shape.tiny.1 shape.tiny.2
      | marked =>
        have hz' := hzok (by intro h; cases h)
        exact delayedMarked delay _ _ _ _ _ _ ha hb (by omega) hz' shape.tiny.1 shape.tiny.2
          (RunsSmall inner).1 (RunsSmall inner).2
    · intro he hu
      subst b
      have hl := doubleLarge a m U
      rw [hu] at hl
      simp [inc] at hl

theorem Runs_expand {t a b c d : ℕ} {U V : ℕ → ℕ} {reg : Bool}
    (ht : t ≤ 1) (h : Runs t a b c d U V reg) :
    ∃ u v ms, Shape t a b c d u v ms reg ∧
      Expand ms (pack u) (pack (if t=1 then inc 1 false v else v)) []
        (pack U) (pack (if t=1 then inc 1 false V else V)) := by
  obtain ⟨u,v,ms,shape,delay,_⟩ := Runs_to_shape ht h
  refine ⟨u,v,ms,shape,?_⟩
  by_cases he : t=1
  · rw [if_pos he, if_pos he]
    exact delay [] [1] [] _ _ (.nil _ _) rfl rfl
  · rw [if_neg he, if_neg he]
    exact delay [] [] [] _ _ (.nil _ _) rfl rfl

end RatsScan

namespace RatsScan

def paintAll (f : ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], x, y => f x y
  | m :: ms, x, y =>
      let xx := x ||| m.1
      let yy := y ||| m.2
      paintAll f ms x y &&
        ((xx == x && yy == y) || paintAll f ms xx yy)

def grow (f : ℕ → ℕ → List (ℕ × ℕ) → Bool) :
    List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], x, y, ks => f x y ks
  | m :: ms, x, y, ks =>
      let xx := fill x m.1
      let yy := fill y m.2
      ((xx == x && yy == y) || grow f ms x y ks) &&
        grow f ms xx yy (m::ks)

end RatsScan

namespace RatsScan
open RatsPack

/-- Dropping a redundant paint branch loses no observable result. -/
theorem paint_sound {f : ℕ → ℕ → Bool} {ms : List (ℕ × ℕ)} {x y u v : ℕ}
    (h : Paint ms x y u v) (ok : paintAll f ms x y = true) : f u v = true := by
  induction h with
  | nil => exact ok
  | no m h ih =>
    rw [paintAll, Bool.and_eq_true] at ok
    exact ih ok.1
  | yes m h ih =>
    simp only [paintAll, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    apply ih
    rcases ok.2 with ⟨hx, hy⟩ | e
    · rw [hx, hy]
      exact ok.1
    · exact e

/-- Additional optional masks may always be skipped. -/
private theorem Paint.weaken {ms ls : List (ℕ × ℕ)} {x y u v : ℕ}
    (h : Paint ms x y u v) (sub : ms.Sublist ls) : Paint ls x y u v := by
  induction sub generalizing x y with
  | slnil => exact h
  | cons m sub ih => exact .no m (ih h)
  | cons_cons m sub ih =>
    cases h with
    | no _ p => exact .no m (ih p)
    | yes _ p => exact .yes m (ih p)

/-- The search may keep more masks than the derivation. When a fill
changes neither packed value, use its mandatory branch and retain the
extra mask as an optional paint choice. -/
private theorem grow_sublist {F : ℕ → ℕ → List (ℕ × ℕ) → Bool}
    {ms ks ls : List (ℕ × ℕ)} {x y u v : ℕ}
    (h : Expand ms x y ks u v) (sub : ks.Sublist ls) (ok : grow F ms x y ls = true) :
    ∃ a b ps, F a b ps = true ∧ Paint ps a b u v ∧ forget u = a ∧ forget v = b := by
  induction h generalizing ls with
  | nil p hx hy => exact ⟨_, _, ls, ok, p.weaken sub, hx, hy⟩
  | no m e ih =>
    simp only [grow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok.1 with ⟨hx, hy⟩ | branch
    · have hkeep := ok.2
      rw [hx, hy] at hkeep
      exact ih (.cons m sub) hkeep
    · exact ih sub branch
  | yes m e ih =>
    rw [grow, Bool.and_eq_true] at ok
    exact ih (.cons_cons m sub) ok.2

theorem grow_sound {F : ℕ → ℕ → List (ℕ × ℕ) → Bool}
    {ms ks : List (ℕ × ℕ)} {x y u v : ℕ}
    (h : Expand ms x y ks u v) (ok : grow F ms x y ks = true) :
    ∃ a b ls, F a b ls = true ∧ Paint ls a b u v ∧ forget u = a ∧ forget v = b :=
  grow_sublist h (List.Sublist.refl _) ok

end RatsScan

namespace RatsScan

def loops (y x : ℕ) : Bool :=
  (y == 170 && x == 43520) ||
  (y == 162 && x == 41472) ||
  (y == 650 && x == 10368) ||
  (y == 682 && x == 10880) ||
  (y == 673 && x == 43008) ||
  (y == 2721 && x == 174080) ||
  (y == 165 && x == 10752)

def levels (a b : ℕ) : Bool :=
  let s := a % 16
  let t := b / 16
  let v := b % 16
  let u := a / 16
  (v == 0 || (s != 0 && Nat.ble (s+1) v)) &&
    (u == 0 || (t != 0 && Nat.ble (t+1) u))

def stageB (rt st stb : ℕ → ℕ) (t : ℕ) (reg : Bool) (x y a b : ℕ) : Bool :=
  RatsPack.stars a == 0 || (
    let c := st a
    let d := st b
    levels c d &&
      (c % 16 != 0 || d / 16 != 0 ||
      (let m := rt x / 32
       let n := rt y / 32
       Nat.ble (m+1) n || (m == n &&
       (let e := stb a
        let f := stb b
        levels e f && (e % 16 != 0 || f / 16 != 0 ||
          (reg && (if t == 0 then loops x y else loops y x))))))))

def stageA (rt st stb : ℕ → ℕ) (t : ℕ) (reg : Bool)
    (x y : ℕ) (ms : List (ℕ × ℕ)) : Bool :=
  let a := rt x % 32
  let b := rt y % 32
  Nat.ble (a+1) b ||
    (a == b && paintAll (stageB rt st stb t reg x y) ms x y)

end RatsScan

namespace RatsScan
open RatsCert RatsPack

private theorem loops_sound {x y : ℕ} (ok : loops x y = true) : cycle x y := by
  simpa only [loops, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc, cycle] using ok

private theorem levels_sound {s : ℕ → ℕ} {a b : ℕ} (hs : ∀ i, s i ≤ 255)
    (ok : levels (s a) (s b) = true) :
    P (fun i => s i % 16) (fun i => s i / 16) a b := by
  simp only [levels, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    Nat.ble_eq] at ok
  have hb := hs b
  simp only [P]
  omega

theorem stages_sound {rt st stb : ℕ → ℕ} (_hrt : ∀ i, rt i ≤ 255)
    (hst : ∀ i, st i ≤ 255) (hstb : ∀ i, stb i ≤ 255)
    {t x y a b : ℕ} {reg : Bool} {ms : List (ℕ × ℕ)}
    (ok : stageA rt st stb t reg x y ms = true) (hp : Paint ms x y a b)
    (hx : forget a = x) (hy : forget b = y) :
    Pass (fun i => rt i % 32) (fun i => rt i / 32)
      (fun i => st i % 16) (fun i => st i / 16)
      (fun i => stb i % 16) (fun i => stb i / 16) t a b reg := by
  simp only [Pass, hx, hy]
  simp only [stageA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at ok
  rcases ok with hi | ⟨he,ok⟩
  · exact ⟨by omega, fun _ h => by omega⟩
  refine ⟨he.le,?_⟩
  intro hstar _
  have hb := paint_sound hp ok
  simp only [stageB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Nat.ble_eq] at hb
  obtain ⟨h1,after1⟩ := hb.resolve_left hstar
  refine ⟨levels_sound hst h1,?_⟩
  intro hs1 ht1
  rcases after1 with (h|h)|hi|⟨eq,h2,after2⟩
  · exact (h hs1).elim
  · exact (h ht1).elim
  · exact ⟨by omega,fun h => by omega⟩
  refine ⟨eq.le,fun _ => ⟨levels_sound hstb h2,?_⟩⟩
  intro hs2 ht2
  rcases after2 with (h|h)|⟨hreg,hloop⟩
  · exact (h hs2).elim
  · exact (h ht2).elim
  refine ⟨hreg,?_⟩
  by_cases ht : t = 0
  · rw [if_pos ht]
    exact loops_sound (by simpa [ht] using hloop)
  · rw [if_neg ht]
    exact loops_sound (by simpa [ht] using hloop)

end RatsScan

namespace RatsScan
open RatsPack
abbrev Test := ℕ → ℕ → List (ℕ × ℕ) → Bool → Bool

def through (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && through f n

def okDigit (t w d : ℕ) : Bool :=
  Nat.ble (2 + 10*d) (w+t) && Nat.ble (w+t) (9 + 10*d)

def single (t a c d : ℕ) (p : Test) : Bool :=
  !okDigit t (a+a+c) d ||
    p (bump 0 a 1) (bump 0 (a+a+c-10*d) 1) [] (d == t)

def outer (t a b c d j : ℕ) (p : Test) : Test :=
  fun x y ms g =>
    let r := b+a+c-10*d
    let s := a+b+j-10*d
    let z := a+b+d-10*d
    p (bump (bump x a 1) b 1) (bump (bump y s 1) r 1) (more t a b z ms) ((d == t) && g)

def both (t a b c d j : ℕ) (p : Test) (next : ℕ → ℕ → ℕ → ℕ → Test → Bool) : Bool :=
  !okDigit t (a+b+j) d ||
    (let q := outer t a b c d j p
     (d != j || q 0 0 [] true) &&
       (if a == b then single t a d j q else
          through (fun i =>
            let l := a+i
            through (fun k =>
              let h := l+k
              (l == a && h == b) || next l h d j q) (b-l)) (b-a)))

def scan (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Test → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, a, b, c, d, p =>
      !okDigit t (b+a+c) d ||
        ((a != b || single t a c d p) &&
          both t a b c d 0 p (scan t fuel) && both t a b c d 1 p (scan t fuel))

def top (rt st stb : ℕ → ℕ) (t : ℕ) : Test :=
  fun x y ms g => grow (stageA rt st stb t g) ms x (if t == 1 then bump y 1 1 else y) []

def run (rt st stb : ℕ → ℕ) (t a b : ℕ) : Bool :=
  scan t 8 a b 0 t (top rt st stb t)

end RatsScan

-- A164338.R3.H2. Coverage of the finite run scanner by @billylubanski with Codex.
namespace RatsScan
open RatsPack RatsColumns

private lemma through_sound {f : ℕ → Bool} {n i : ℕ}
    (hi : i ≤ n) (ok : through f n = true) : f i = true := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact ok
  | succ n ih =>
    rw [through, Bool.and_eq_true] at ok
    by_cases h : i = n+1
    · rw [h]
      exact ok.1
    · exact ih (by omega) ok.2

private lemma digit_ok {t w d r : ℕ} (e : w = r+10*d) (hr : 2 ≤ r+t ∧ r+t ≤ 9) :
    okDigit t w d = true := by
  rw [okDigit, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  omega

private lemma single_sound {t a c d r : ℕ} {p : Test} (ht : t ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ 9) (e : a+a+c = r+10*d) (hr : 2 ≤ r+t ∧ r+t ≤ 9)
    (ok : single t a c d p = true) :
    p (pack (inc a false (fun _ => 0))) (pack (inc r false (fun _ => 0))) [] (d == t) = true := by
  have sm : small (fun _ => 0) := fun _ => Nat.zero_le 3
  rw [single, digit_ok e hr, Bool.not_true, Bool.false_or,
      show a+a+c-10*d = r by omega] at ok
  rw [pack_inc sm ha, pack_inc sm (by omega : 1 ≤ r ∧ r ≤ 9), pack_zero]
  exact ok

private lemma shape_carry {t l h c d : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)} {reg : Bool}
    (sh : Shape t l h c d u v ms reg) : d ≤ 1 := by
  cases sh <;> omega

private lemma shape_cases {t l h c d : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)} {reg : Bool}
    (sh : Shape t l h c d u v ms reg) :
    (c = d ∧ u = (fun _ => 0) ∧ v = (fun _ => 0) ∧ ms = [] ∧ reg = true) ∨
    (1 ≤ l ∧ l ≤ h ∧ h ≤ 9) := by
  cases sh with
  | empty => exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | one ha => exact .inr ⟨ha.1,le_rfl,ha.2⟩
  | both hab => exact .inr hab

private lemma not_double (a : ℕ) (u : ℕ → ℕ) :
    putIn .single a a u ≠ inc a false (fun _ => 0) := by
  intro h
  have hi := congrFun h a
  simp [putIn,inc] at hi
  split_ifs at hi <;> omega

-- The equality case of inside is the singleton center of the run.
private lemma shape_center {t a c d : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)} {reg : Bool}
    (sh : Shape t a a c d u v ms reg) (hu : u = inc a false (fun _ => 0)) :
    ∃ r, a+a+c = r+10*d ∧ (2 ≤ r+t ∧ r+t ≤ 9) ∧
      v = inc r false (fun _ => 0) ∧ ms = [] ∧ reg = (d == t) := by
  cases sh with
  | one ha hc eq hr => exact ⟨_,eq,hr,rfl,rfl,rfl⟩
  | both => exact False.elim (not_double _ _ hu)

/-- Each legal interior is empty, a tied singleton, or a strictly narrower
nonempty range. The last case is visited by both descending loops. -/
private lemma visit_inner {t a b c d j l h fuel : ℕ} {u v : ℕ → ℕ}
    {ms : List (ℕ × ℕ)} {reg : Bool} {p : Test}
    (ht : t ≤ 1) (sh : Shape t l h d j u v ms reg)
    (strict : inside a b l h u) (high : okDigit t (a+b+j) d = true)
    (ok : both t a b c d j p (scan t fuel) = true)
    (ih : a < l ∨ h < b → l ≤ h →
      scan t fuel l h d j (outer t a b c d j p) = true →
      outer t a b c d j p (pack u) (pack v) ms reg = true) :
    outer t a b c d j p (pack u) (pack v) ms reg = true := by
  rw [both, high, Bool.not_true, Bool.false_or] at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  rcases shape_cases sh with ⟨e,hu,hv,hm,hg⟩ | ⟨ll,lh,hh⟩
  · have hz := ok.1
    subst j
    simp at hz
    rw [hu,hv,hm,hg,pack_zero]
    exact hz
  · obtain ⟨al,hb,proper⟩ := strict
    have run := ok.2
    by_cases ab : a = b
    · have el : l = a := by omega
      have eh : h = a := by omega
      subst b
      subst l
      subst h
      have hu : u = inc a false (fun _ => 0) := by
        rcases proper with hl | hl | hw
        · omega
        · omega
        · exact hw.2
      obtain ⟨r, e, hr, hv, hm, hg⟩ := shape_center sh hu
      rw [hu,hv,hm,hg]
      rw [if_pos (by simp)] at run
      exact single_sound ht ⟨ll,hh⟩ e hr run
    · rw [if_neg (by simpa using ab)] at run
      have row := through_sound (i:=l-a) (by omega) run
      rw [show a+(l-a) = l by omega] at row
      have entry := through_sound (i:=h-l) (by omega) row
      rw [show l+(h-l) = h by omega, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, beq_iff_eq] at entry
      have dec : a < l ∨ h < b := by omega
      apply ih dec lh
      rcases entry with clash | accept
      · omega
      · exact accept

/-- Acceptance of the finite checks implies acceptance on every legal
nonempty shape. The fuel bound is the number of available endpoint digits. -/
theorem scan_sound {t a b c d fuel : ℕ} {u v : ℕ → ℕ} {ms : List (ℕ × ℕ)}
    {reg : Bool} {p : Test} (ht : t ≤ 1) (sh : Shape t a b c d u v ms reg)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 9) (hf : b-a < fuel)
    (ok : scan t fuel a b c d p = true) :
    p (pack u) (pack v) ms reg = true := by
  induction sh generalizing fuel p with
  | empty => omega
  | @one a c d r hA hc e hr =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [scan, digit_ok e hr, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.and_eq_true] at ok
      have one := ok.1.1
      simp at one
      exact single_sound ht hA e hr one
  | @both a b c d j r s z l h u v ms reg hA hc lo hi hr hs hz inner strict ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [scan, digit_ok lo hr, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.and_eq_true] at ok
      have pick : both t a b c d j p (scan t fuel) = true := by
        have hj := shape_carry inner
        rcases (show j = 0 ∨ j = 1 by omega) with h0 | h1
        · rw [h0]
          exact ok.1.2
        · rw [h1]
          exact ok.2
      have actual := visit_inner ht inner strict (digit_ok hi hs) pick
        (by
          intro dec lh accept
          obtain ⟨al,hb',_⟩ := strict
          exact ih (by omega) lh (by omega) (by omega) accept)
      have su : small u := fun i => le_trans (inner.tiny.1 i) (by decide)
      have sv : small v := fun i => le_trans (inner.tiny.2 i) (by decide)
      rw [pack_putIn .single a b u su (by omega) (by omega),
          pack_putOut .single r s z v sv (by omega) (by omega) (by simp)]
      simp only [outer] at actual
      rw [show b+a+c-10*d = r by omega, show a+b+j-10*d = s by omega, ← hz] at actual
      exact actual

end RatsScan

namespace RatsScan
open RatsColumns RatsPack RatsCert

def Covers (rt st stb : ℕ → ℕ) : Prop :=
  ∀ t a b : ℕ, t ≤ 1 → 1+t ≤ a → a ≤ b → b ≤ 8+t →
    (t = 0 → a = 1) → (t = 1 → 11 ≤ a+b) → run rt st stb t a b = true

theorem certify {rt st stb : ℕ → ℕ}
    (hr : ∀ x, rt x ≤ 255) (hs : ∀ x, st x ≤ 255) (htb : ∀ x, stb x ≤ 255)
    (checks : Covers rt st stb) :
    Certified (fun i => rt i % 32) (fun i => rt i / 32)
      (fun i => st i % 16) (fun i => st i / 16)
      (fun i => stb i % 16) (fun i => stb i / 16) := by
  intro t a b u v reg ht ha hab hb hlo hhi h
  obtain ⟨x,y,ms,sh,exp⟩ := Runs_expand ht h
  have ok := checks t a b ht ha hab hb hlo hhi
  unfold run at ok
  have leaf := scan_sound ht sh (by omega) hab (by omega) (by omega) ok
  have hy : (if t == 1 then bump (pack y) 1 1 else pack y) =
      pack (if t = 1 then inc 1 false y else y) := by
    have sy : small y := fun i => le_trans (sh.tiny.2 i) (by decide)
    by_cases et : t = 1
    · subst t
      simp [pack_inc (a := 1) (p := false) sy (by decide)]
    · simp [et]
  unfold top at leaf
  rw [hy] at leaf
  obtain ⟨i,j,ls,pass,hp,hx,hy'⟩ := grow_sound exp leaf
  exact stages_sound hr hs htb pass hp hx hy'

end RatsScan

namespace RatsScan

/-- Check the root and all immediate subintervals of span less than cut. -/
def shallow (t fuel cut a b c d : ℕ) (p : Test) : Bool :=
  let next := fun l h i j q => Nat.ble cut (h-l) || scan t fuel l h i j q
  !okDigit t (b+a+c) d ||
    ((a != b || single t a c d p) &&
      both t a b c d 0 p next && both t a b c d 1 p next)

private lemma checked_through (f : ℕ → Bool) (n : ℕ) :
    through f n = true ↔ ∀ i, i ≤ n → f i = true := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,hl⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with he|ht
      · exact he.symm ▸ hn
      · exact hl i (by omega)
    · intro h
      exact ⟨h _ le_rfl,fun i hi => h i (by omega)⟩

/-- Wider immediate subintervals are checked in separate finite computations. -/
theorem scan_split {t fuel cut a b c d : ℕ} {p : Test}
    (base : shallow t fuel cut a b c d p = true)
    (deep : ∀ l h j : ℕ, a ≤ l → l ≤ h → h ≤ b → (a < l ∨ h < b) →
      cut ≤ h-l → j ≤ 1 → 2+10*j ≤ h+l+d+t → h+l+d+t ≤ 9+10*j →
      2+10*d ≤ a+b+j+t → a+b+j+t ≤ 9+10*d →
      scan t fuel l h d j (outer t a b c d j p) = true)
    (hf : 0 < fuel) (hab : a ≤ b) : scan t (fuel+1) a b c d p = true := by
  have lift (j : ℕ) (hj : j ≤ 1)
      (small : both t a b c d j p
        (fun l h i j q => Nat.ble cut (h-l) || scan t fuel l h i j q) = true) :
      both t a b c d j p (scan t fuel) = true := by
    by_cases hd : okDigit t (a+b+j) d = true
    · by_cases he : a = b
      · simpa [both,he] using small
      simp only [both, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        beq_iff_eq, he, if_false, checked_through, Bool.or_eq_true, Nat.ble_eq] at small ⊢
      refine ⟨small.1,?_⟩
      intro i hi k hk
      rcases small.2 i hi k hk with same | wide | done
      · exact Or.inl same
      · by_cases same : a+i = a ∧ a+i+k = b
        · exact Or.inl same
        apply Or.inr
        by_cases hd' : okDigit t (a+i+k+(a+i)+d) j = true
        · simp only [okDigit,Bool.and_eq_true,Nat.ble_eq] at hd hd'
          exact deep _ _ _ (by omega) (by omega) (by omega) (by omega) wide hj
            hd'.1 hd'.2 hd.1 hd.2
        · cases fuel with
          | zero => omega
          | succ n => simp [scan,hd']
      · exact Or.inr done
    · simp [both,hd]
  rw [scan, Bool.or_eq_true]
  simp only [shallow,Bool.or_eq_true,Bool.and_eq_true] at base
  rcases base with h | ⟨⟨h,h0⟩,h1⟩
  · exact Or.inl h
  · right
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨⟨h,lift 0 (by decide) h0⟩,lift 1 (by decide) h1⟩

end RatsScan

namespace RatsScan

/- Each byte of rt holds the two ordinary ranks in widths five and three.
For st and stb the low and high nibbles are the backward and forward
bounds respectively. A zero means that the corresponding bound need not
be imposed. Tables use 16-bit offsets for blocks of packed profiles. -/

def rtI : ℕ := 0x286b1ed4012c000009f72ba42b9c00002c0d04560016000000000000000000002e2d1abc2f24000015a828310f140000042c0e3317b2000000000000000000002a391068016900000fac1e011426000019b201c62e7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000267b18dd049500001b982eef23f900001306295010fa00000000000000000000152717bc0e67000022d8211d025f000003a6278320a20000000000000000000009f42d4f0d36000023ec14670d5000000a0e2a1e1cd40000000000000000000000000000000000000000000000000000000000000000000000000000000000002886067513af00002340230c1a94000019381cb60f0f0000000000000000000012212e6217b70000076a1dfc223300001f020ea2025e0000000000000000000013642f510063000008da148a0a1500001bc4019d0eb7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d508100f3100001c6629ff2c8a00001c2b17bf1d2300000000000000000000004c2fa6088f000017410e630a3a000024500630122f000000000000000000002f1322e12be1000014ba2bf61089000002582baa258600000000000000000000000000000000000000000000000000000000000000000000000000000000000022e12b962e3800001ef71abf1315000012d404132bcf000000000000000000000dab0393169c00000be41f6d165900000000184d0050000000000000000000000af71fe52d4f000015b61e3a25f40000068406d11b830000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1009e00e160000152b28042b0500001c762b99273a000000000000000000002b120ee417030000280c0529182e000017a506dc19ec000000000000000000001a8609810e9d0000071a059a2c50000014bc1e450ed900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac5169e23a700001fdf07d10791000021b72b30187a000000000000000000000a601be705830000090917bc14b7000017861d0a10b50000000000000000000006cf2f7728cd0000193f1ab3268b000013ec285c02270000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9511b90cb800002df51d98026f00001826011f09c5000000000000000000001fd624331447000022cd01ca24c90000181d11a72525000000000000000000000aa72ee30ae6000023fc1e12074b000005be1d1d144b000000000000000000000000000000000000000000000000000000000000000000000000000000000000012604d720e400001f5b004c0ad6000001f00d4f194d00000000000000000000290016d90d0a0000051c2f880aad00000b2b09e603e0000000000000000000000c2a117726da00002b5805b3069c0000274d24310b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048b235c20690000158229241da300002b9104c118340000000000000000000004cd0de2111d000010a02c1a1f1300002beb19641b3800000000000000000000078a1e340fe50000205d08c112290000035e20b2058500000000000000000000000000000000000000000000000000000000000000000000000000000000000010b9012515d6000009fe167b1471000022d913ed2b2e000000000000000000000283234f2e1c00000a620b740bf000000ac208922bee000000000000000000000ca817ed0713000001c7185d0dca00001d7e29bc19e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000491074e24e60000251718c62d6c000018df10981310000000000000000000002f2827ac01b4000019d4238000bc000003ba213818a1000000000000000000002b93067a0ded00000f7e0daa1e090000127f03b9098b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fb243b1eef000029a91031230a000029c81efb0a6900000000000000000000238608be1069000005482a0a24f000001c4616d1242b00000000000000000000074b24cc025b000010eb04eb2bf3000027ab212b11e400000000000000000000000000000000000000000000000000000000000000000000000000000000000028102dc9051000001ace0d9b13e3000005cf255e144a000000000000000000001f63217610a4000010751dd307b100000ff100b71b65000000000000000000000df209002783000009a21df71cfd00000d9011392cd20000000000000000000000000000000000000000000000000000000000000000000000000000000000001dcb2eb3262d00002864080e110600000d5715052763000000000000000000001b8c2a11267600000bfb191d1adf0000074115330acf0000000000000000000018ff1435177f00002bf81b24239800000ab40c64193e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf20878235d000016a406920dca0000072400d00dc80000000000000000000008c2252e0d070000179b29431a2f000006c5217503e9000000000000000000000f701cfd02d00000067e14ec1cfb000011ab1ac107230000000000000000000000000000000000000000000000000000000000000000000000000000000000000980249605580000228506ac0268000022bc12f51925000000000000000000000104106d2376000015190c490286000001ac2b8e0f4b0000000000000000000002322ed32b38000004e20d3b24d60000058e2a7006d800000000000000000000000000000000000000000000000000000000000000000000000000000000000008ef283f2de80000208f0e7601aa0000066c03dd09ee00000000000000000000294605e82d5c000012022b1322bf000006a302a90a9e000000000000000000000c151e1405500000184521ab18dc000004b902d71755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c831a73161800001307037c095a000015c3175e2d1600000000000000000000177e06ea249c00001cfc266804a700002e3b074a12c6000000000000000000001f3024021d6b000004752530235b0000205a1efd03180000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0f099728a500002c890d431535000009291e4a19e90000000000000000000008851e5624d5000023701c1d0256000016010d6e1b30000000000000000000000dea054602bd000017132bc42914000008ba1abc19a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000155623e621570000249926092ace00002eb81cf3126000000000000000000000099a044b277a00001e79027c01a1000002f126450850000000000000000000000c8f015a001b00001e8100c524da000028d217431371000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f707c50c630000236e2b5d130a00002d77263e13a200000000000000000000018a0a7f049a00001001120e164d0000115225c2259600000000000000000000249b1e1912c90000029124c6254f0000259b00962ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7022342e810000140517370cc00000180900f72f7b00000000000000000000211b10e80bc70000147b22a716df00002b58295d11d5000000000000000000001cc72b0103f1000027b717a424dd00002bc322e1035600000000000000000000000000000000000000000000000000000000000000000000000000000000000014b9130524130000093703f408a800000a8b109e16c5000000000000000000002a86246a1e5d000024811b70028b00000d7c06721297000000000000000000001b53285409d1000007f4143912ee000008f00840110300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5d2a3a103600001ffa08572cb9000027fd20900b18000000000000000000002a672afe263900001c4a2099244900002c67256a1a1d000000000000000000000fa90f472ee40000060214972887000021a82d3d1902000000000000000000000000000000000000000000000000000000000000000000000000000000000000272a00a90e44000025c6114a2d8700001beb14f30515000000000000000000000e52098c2ccf000008942b382e8c00001bc1293b2f280000000000000000000020e10c27298d000023af1089056c000007762d6a2df90000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea90bf526a00000187216fb26fb0000063105e00224000000000000000000001a601c4f095400001fc716fc29ec00002c7505c110fc00000000000000000000118c21e60b9b00001dc8226e133c00001af82da62faf
def rtD : ℕ := 0xf0c10000e0e100000001000000000000f010000010d000000000000000000000f0001000f0101000000000000000000000000000b0500000000000000000000000003000b0000000000000000000000000000000b01000000000000010000000000070000000000030000000000000000000000000000000200000000000000000000000000000b0b00000000000000000000000000000b0000000000000000000000000000000b01000000000000010b000000000b00000000000000000000000000000000000000000008060600060a0600000006000000000000010000000800000000000000000000060001000300010000002b0006000900060609000000080000000000000000000001000000060000000000000200010002000100000009000000000000000000000000000000000000000b0000000b0000000b00000000000000000000000b0000010001000000000000020100000b0000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000b0000000000000000000b0b00000b0b000000000000000000000b010000000b000000000000000000000b0100000b000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0d0000000000000c0c1000000000000d0d0000000000000201000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000c0000000000000200000000000200010000000000000000000000000000000000000000000000000000010c00000000000000000000000000000d000000000000000000000000000b000c0b0b0c0c0000000b0000000000000000000001000000000000000000000b000200030002000100eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000b0b0000000001000000000000000101000100000000000000000000030000000b000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000b0000000b000000000000000000000000000000000c00000000000001000000010000000b0c0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000100000000000000000000000000010000000000000000000000000000000100000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000b0000000b0000000b00000b0b00000000010000000000000000000b00000c0001010000010000000b00000b0100000000010001010c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000b0000000b00010c0b000000000000000000000000000d0000000000000000000100000001000c2b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000001000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008060000060a0000000000000000000000010000000800000000000000000000060000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000b000c000b0c0c0300000b03000000030000000000030000000c000000000000020001000200010100000b01000600070006060000000000000000000000000000000100000000000000000500030b0505030b0000000b0000000000000000000100000000000000000b0002000b0102000b010000000b00000000000000000004000000000000000001000000010000000b000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0c000b0b0c00000c0c000000000000010000000c0000000c000000000000040001000200010000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000b0000000b0000000b0000000000000000000000000000000000000000000000010b0b00010b0b000b000b00000000000000010000000c0000000c0b00000000000b00000003000000010c00000000000b0b00000b0b0000000b00000000000000010000000b0000000c0000000000000b0000030b000003010c0003000000000000000000000000000000000000000000000001000000010000000b0000000000000000000000000000000b0b0c000b0b0c00000b0c000000000003010000030c0000000c0000000000000b000c000b000c00010c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000b2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000b0b00000000000000000000000000000b0000000000040000000002000000000b010001000004000100000000000000000000000000040000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000010b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000b0000000000000000000000000000000000000000000000000c00000000000000000000000000000500000000000000000000000000000c0000000000000000000000000700000c0b000000000000000000000c0000000000000000000000000000000c0b00000000000000000000000000000000000000000000030000000300000003000000000000000000000100000000000000000000000101000001010000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101000000000000014b0000000000000001000000000000000b0000000000000201000000000000010b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000b0b000000000000084b0c00000000000b0b0000000000000b0b0000000000000b0b0000000000000b0b0e000000000000070000000700000007000000000b0b0c000b0b0c00000c0c000000000000010001000b0001000c000700000000040001000200010000000b00000000000000000000000000000000000000000000000000000000000000000000000000000600070006060700000006000000000000000000000100000000000000000000030001000300010000004b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b0b00030b0b0003000b00000000000000010000000b0000000c000000000001060000010300000b000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c00000000000000000000000000000d000000000000000000000000000000002b00000000000000000000000b000c000b0c0c0000000b00000000000000000000030000000c000000000000020001000200010000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000b0b000000000000000000000000000000010000000c00000000000002000000020000000001000000000000000000000000000000000000010000000000000000000000000000000100000000000001000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000c000b0c0c0000000b00000000000000000000030000000c000000000000020001000200010000000b0000000000000000000000000000000000000b00000000000000000000000000000d000000000000000000000001000000000b00000000000000000b000000000000000000000000000000000000000000000000000000000000000b0b0b0c000b0b0c00000b0c000000000003010000030b0000000b0000000000000b000c0003000c00000c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000020000000000000000000600000000000200000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000040000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000002b0b00004bcb000001ab00000000000001080000010b0000000b0000000000002b0100000b000000010b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400050004040500000004000000000000000000000100000000000000000000030002000300020000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000700000000000000000000000000000600000000000000000000000200000000070000000000000000000002000000000000000000000000000000020005000000000100000000000000010000000000000000000000000000000000000500000000000000000b000c000b0c0c0000000b00000000000000000000010000000c000000000000020001000200010000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b00000b0b0000000b00000000000000010000000c0000000c0000000000000400000002000000010b0000000b0000000b000000000000000000000001000000020000000000000001010000010000000b01000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000d00010100000000000000000000000001006b6b10004bcb10000bcb1000000000002b0b00000b0b00000b0b0000000000002b0001000b0001000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000200000b00000000000000000000000000000c0000010000000000000000000000000c0b00010000000000000b0000000000000001011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000010c0b0000000000000000000600000006060000000000000000000000000000000100000000000000000000040000000300000001000000000000000000000000000000000b0000000b0000000b000000000b0c00000b0c020000000000000000000b000001000102010000000b000000000b0100000b000200010f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000004000000040000000000000c0000000b00050000000500000005000c01000002010000000b000000000000000000000b0001000000010000000500000000000000000000000b0b0c000b0b0c00000c0c000000000000010000000c0000000c0000000c00000b0001000b00010000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000004000b0b04000b0b0000000b00000000000000010000000b0000000b01000000010005000b0002000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000b0000000000000000000000000000010000000000000000000000000000000100000000000000000000000001000000000000000b00000000000000000000000000000c00000000000000000000000b000000000b0000000000000000000d000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000b0000000000010000000000000001000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000003000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000c000b0c0c0000000b000000000000000000000100000000000000000000030002000300020000006b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000c000b0c0c0000000b00000000000000000000010000000c000000000000020001000200010000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000c000b0c0c0000000b00000000000000000000010000000c000000000000020001000200010000000b000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000c00000000000002000000000000000100000000000000000000000000000000000000000200000002000000000000000000000001000000020000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000002000d000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000700000007000000070000000000000000000000000000000000000000000000010000000100000007000000000000000000000000000000000000000005000000050000000500000b0b00000000000000000000000000000b0000000002000000020000000b00000b0100000000000001002b0000000000000b000c000b0c0c0000000b000000000b0000000b0001000b0000000000000000030002010b00020200000b000000000100000001000c0c0b000c0c00000000000000000000010100000101000000000000000000000c0000000c00000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000b0000000001002b010c0c00000000000000000000000000000000000000000000000000000000000000000000010000000200000000000000000000000100000002000000000600070006060700000006000000000000000000000100000000000000000000030001000300010000002b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000b00000000000000000b0500000000000b00000000000000000b0000000000000b00000000000000000b010000000000000100000000000000000000000000000000000000000000000000000000000000000b0b0e004bcb0e000beb0e00000000000b0b0000030b00000b0b0000000000030b0b0d000b000d000b0b1000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0003000000000000000000000000000000000000000000000000000000000000000b000000000000000b0b0c000b0b0c0000000c000000000000010000000c000000000000000000000b0002000b000200000bcb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0c000b0b0c00000c0c000000000000010000000c0000000c0000000000000600010003000100000c0b00000000000001000000000000000000000000000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000010600000000000000000000000000000c0000000000000000000000000000000c0b0000000000000000000000000000000500000005000b0005000000000000000000000000000000000000000000000002000000020000000b00000000000000000000000000020000000b0000000000000000000000020000000b000000000000000000000000000b000b000b000c000b00000000000000020000000b0000000000000000000200020000000b0000000e0000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b00000b0b0000000000000000000000010100000c000000000100000000000b00000003000000010c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000b0000010b0c000000000000000000000000000100030000000c000000000000020000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000001000000000000000000000b0000000b0c000000000000000000000000000000010000000c0000000000000200000002000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000c000b0c0c0000000b00000000000000000000030000000c000000000000020001000200010000000b000000000000000000000b0000000000000000000000000000000d0000000000000b0000000000000001018b000000000000000000000000000000000b0000000b0000000b00010000000000000000000000000000000c000000000001000000010000000b000c00000000000000000000000000000000000b0c00000000000000000000000000000c0000000000000000000000000000000d0d00000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000b0b0c000b4b0c0000000c00000000000701000b030b000b0000000b000000000b0001000b00010000000e000000000000000001000000010000000c00000b0b0c000b0b0c00000c0c000000000000010000000c0000000c0000000000000b00010003000100000c0b00000000000000000000000000000000000000000000000000000b0b0c000b0b0c0000000c000000000000010000000c000100000000000000000b0002000b000200010bcb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000b00000000000000000000000c0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000010000000b0000000000000c00000000010000000b000000000b000c00010000000002000b0100000000000000000000000002000000000000000000000001000000000000000000000000000000010000000000000b00000c00000000010d0e0600000006060000000000000000000000000000000100000006000000000000020000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000200000000000b0000000b0c000000000000000000000000000000030000000c00000000000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000d000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000b0b00000b0b0000000b00000000000000010000000b0000000b0000000000000400000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000700000007000000000000000000000000000000000000000000000001000000010000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000200000000000000000000000000000001000000000b000000000000000000000000000000000000000000000000000b0b0d000b0b0d00000b0d000000000002010000020b0000000b000000000000050001000200010000000d0000000008000000080800000000000000000000000000000001000000080000000000000200000002000000000100050d00000000000000000000000000000b000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b0000000000000000000000000000020b0000000000000000000000000000000b000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000c000000000000000b0b00000b0b000000000000000000000b010000000c000000000000000000000b0100000b000000010100000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000040000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000c00000000000002000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0500010000010000000000000000000b0000000000010000000000000000000b01000000000100010100000000000000000000000000000000000000000b0c0c000b0c0c0000000b00000000000b0000000001020000000000000000000b0102000b000200010f0b00000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000004000000040400000000000000000000000000000001000000000000000000000300000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000e00000000000000040b0b0d040b0b0d0400000d000000000002010000020b000000000000000000010b0002010b00020b00000c000000000000000000000005000000050000000500000000000000000000000000000000000000000000000100000001000000050000000000000000000b000000000000000000000000000000000000000000000000000000000000000c00000000000000000b00000000000000000000000000000002000000000000000000000e000000000c000000000000000000000003000000030000000300000000000000000000000000000500000000000000000200000002000c000b000000000000000000000000000c0b00000000000b0000000b000b000b000b0000000b000000000000000000000000000000000002000000020001000b00010000000b00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000000000c0000000000000b00000000000000010c000000000000000000020000000000000001000000000000000000000000030000000300000003000000000000000000000001000000000000000000000002000000020000000b0000000000000000000000000000000000000000000000000000000000040005000404050b0000040b0000000b00000000000100000000000000000000030001000300010200000b020000000b00000000000000000000000000000000000000000000

def rt (x : ℕ) : ℕ :=
  let u := (rtI >>> (16 * (x / 64))) &&& 65535
  (rtD >>> (8 * (u + x % 64))) &&& 255

def stI : ℕ := 0xe7322181dee25ea20c21ab913c31a8200000000000000002ac83355192411ec250f063d25831385062d05361bb3031000000000000000002ba835f801132eaf30f5252100000b6508511b7600000e4200000000000000000000000000000b0822a636ed2e7b0e43310e2ada2bbd2f29000000000000000003c41aa30860200305b1318d004f35af308206c501a507220000000000000000165a22a0108b09232400391839b03a2a1d73065338d309ea00000000000000002ab8020c212d0c5a233d052900000d262e82022100000c01000000000000000000000000000004930cd2102a2f591a5535a8015000471fa800000000000000000cdd29aa0dca2fa700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5e122701732d0b18a531791dad009600000000000000000000000000002b07310e2d1a12df058707be21890b5f178a00000000000000000000000000000d9936071e3800001a5223b10d5400000421000000000000000000000000000000001b9210c10f2a227535e239f42d0305650000000000000000096034563679269027e9374804b91f9636e905c0026b2ff20000000000000000365a39283961320c2d2a06391c11262d39a111f114fa0b49000000000000000018a512642b5b22190e000331000019823a050582000014cf0000000000000000000000000000199717c83b110d17006514db199f222e006700000000000000002153251027ad1b8033552aea239f1e6c38b026fa09e3207d0000000000000000121b310a072e0ad3383e0218365804ea18c7325e06d70e1d00000000000000002b1d354f0be6182b062b02a700001a0008431b5c000031d0000000000000000000000000000025f920a80c833722321d0f53088407fd394200000000000000002f642ff401522efc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007981a50252427303099333d1c30264e00000000000000000000000000000ac335b0214b1c592f440a3b37b60dfd23b6000000000000000000000000000022dd14b02c5b00002566194a0b3b000037620000000000000000000000000000000038b41eb9171e0fea0dac19e62aa81c60000000000000000027c3076e34a8343800000000000037e70000000000000d2b0000000000000000000000000000100600000000000035d60000000000000121000000000000000000000000000023c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095000000000000001da00000000000010ed0000000000000000000000000000356c0000000000000ff300000000000010a8000000000000000000000000000014a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b300000000000000000000000000000000000000000000000000000000000030730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159622953595120d2914317125120e48289600000000000000000000000000000dfb2fb72835052a24f934790bab2142093b0000000000000000000000000000279c00000000000000000000000000000000000000000000000000000000000012fb0000000000000000000000000000000000000000000000000000000000001625320a36a4393b05b2054d3afb31063309000000000000000000000000000026571d24102622e4132117ad20d12c3832e800000000000000000000000000000bb4000000000000000000000000000000000000000000000000000000000000216c0000000000000000000000000000000000000000000000000000000000001e5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d2023b709e20ae31c3f370533cf31f50000000000000000000000000000313117d03924201f0497358538642ff62df5000000000000000000000000000038972f160701000037ce2ee2378c000005110000000000000000000000000000000037f7018b0ba0355624fe0e7e21cb3665000000000000000011a018fe000004211bf235da14e03b1d0e841ad826152103000000000000000017b824ff205b102205d819600dda39140625068200b132eb0000000000000000306326ef1c66135023cd3447000003a32c56330100003a33000000000000000000000000000022573af3106a190615c61d341ea1314d197e000000000000000021882dd224c52bc736f51eec24a303c2339a214717eb21ca000000000000000027e107b6371432aa00003465112f39eb24a236370a292c96000000000000000037ff1d361e3b349e110f183000002c53259132bb0000209200000000000000000000000000001ea230fe0cc003ca09e61b3d1d3629ba02dd00000000000000001eef307031ab232b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3d29181bb73ab603c90e73265c2aca00000000000000000000000000002e4e38991ead2efb057018761419047409bf00000000000000000000000000001a65113b06fc000004fa28a5268e00001ef40000000000000000000000000000000037e332c200cb006135e22a7f01e2278d0000000000000000208c0ab02be52505159733d3300f111b07e0029f33631713000000000000000007b704f905e2222c1fea34fe15d7270b07a711be1c2f19250000000000000000292b1cb01b820f071ddf1e320000263d17d937d500002eda0000000000000000000000000000064708c80e62325c22b7112b0fa51fbd1dc4000000000000000004140efc0d4730e5175f040d1f01340e01d70a5216613399000000000000000003af059f06c709742e5d1c9f390d327b1e153a940f6c083c0000000000000000041e18a029722ec90b1a37a6000037301e370000000000000000000000000000000000000000000039860558094937d918c82e8100000000000000000000000028741b082b591670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d52d772daa375134fb035a264a107200000000000000000000000000000623381d203e1e630c0607272f420000000000000000000000000000000000000000348c29f400000e300f3a0000000000000000000000000000000000000000000037b41f5039e72c5c01e62fe10000000000000000000000001f7f14202bfe2cfc00000000000017e6000000000000113500000000000000000000000000000ebe0000000000003731000000000000344e00000000000000000000000000001c5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d510000000000002d170000000000000e7500000000000000000000000000001408000000000000202900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258a11ce38c81c1026b20003241435a0281a00000000000000000000000000000cac072c1af0035007fc009226630e58157a000000000000000000000000000030470000000000000000000000000000000000000000000000000000000000002ff50000000000000000000000000000000000000000000000000000000000002e9f312802df055b2ea500712d8e2cf327860000000000000000000000000000238403781815170e2be6049f169000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002652274d228327c10b040edd23cb1aee000000000000000000000000000005fa046d34572f89344d07b90a5c00000000000000000000000000000000000000002e1130ed000005f5261100000000000000000000000000000000000000000000243f361b1c3c0c1c04740e2f0000000000000000000000002a2e256800002b7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001602000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006de128239d027dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002899167b11143a1938db34ea19c51f95000000000000000013ec0aaf33f222e12cad04cd1bc42a86011f0fe50b9e18c60000000000000000004c381c2ea424dd39130b8d00000b0531880d8500000dbc00000000000000000000000000002328016913900b6f27be2f6b01ae2be1246200000000000000000e9d182e1a710c27277a0beb181c0ee439c82c1a22e32c4300000000000000000e16193e1c9411d5259b14b7332b1e3a15df120e12f0165900000000000000002ffb158206bc2e8c2e411dde000027fd0008010e00000d83000000000000000000000000000010d40258235c3a340ffd32112bf629a0325d0000000000000000262a1c4613942d6a2cf802660000000002541de5000000000000000000000000000000000000000032771a8700000000049a0071000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f7317cf000000003a27058e00000000000000000000000006a30c15000036a7049a0a3a3677144b018a13a205741dca0000000000000000300329d3000008b525b8004c13640dcf0713230a375800a300000000000000000fe12236000031b6099a0d9200000abf2ce2137d00000e080000000000000000000000000000000029a91eef18ee1915365d0aa723892d19000000000000000012423b1c070f298d1a0b2b582f5b163801ca175e392303a60000000000000000312b044b36d332c906ea351d0d9e260928f60997163c3708000000000000000034333abb39ea35941d3a0ffa00002b282447302700001d45000000000000000000000000000024e91a1d0c4a0b891604288724130b8f132e00000000000000002e3b1c1d29fd1c8300c530e116401b300d431cf30d3b35d500000000000000001abc3a4b2e7317a426c212bb33a4257702bd2e1928bc32ee000000000000000019e9232a248d3a07171b12e4000019bd32df000000000000000000000000000000000000000004d4347c1bdd220a0c6b24361d5000000d450000000000000000254f3291365903f422bf151900000000245f0f2b00000000000000000000000000000000000000002ea2252e00000000372529d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022641dbe00000000191d012d00000000000000000000000039a513f6000009d12b85263e30573478130a236e0d9000dd00000000000000000706060a00002995304f09f70948217a09241963000034d6000000000000000038761e32000024d23175382e0000377e0df0000000000000000000000000000000000000000000001e5d31b20dc02e6019c424a100000efe0000000000000000330a13b710be080e29282367385e36620262179424172cd10000000000000000000000000000226e2ef808d308031387012f34c2162122700000000000000000000000000000114a00000000000000000000000000000000000000000000000000000000000014f30000000000002d630000000000000561000000000000000000000000000036e11a6f082c2a3722b0148d1bcc247938a700000000000000000000000000001dc811cc31e009da1b3e152b0fb211e909f6000000000000000000000000000027b70000000000000000000000000000000000000000000000000000000000002b010000000000000745000000000000000000000000000000000000000000001cc7000000000000000000000000000000000000000000000000000000000000147b0000000000000000000000000000000000000000000000000000000000000dc800000000000000000000000000000000000000000000000000000000000002d70000000000000000000000000000000000000000000000000000000000001cfd0000000000000000000000000000000000000000000000000000000000000dfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036171d6b3ad8325a20e12b3824c71036185413e000002ccf18722157380d19a316c52a3a04de11031bc1089403490b18274d23cf0000338129ec2c75289f03180caa0d0b000028e20888269e00003549000000000000372b000000000000396c28d21a600eee0cf92da6397e07950eb70000000000000000205a0f4726a8108907f428540bc533ee0d7c248127f8392015273189000025c62d16077610a30840056c16182e592ee423af2dde000037eb3681085700000140293b0d0f000010e835042aa9000004e7165b0000000000000000000000000000000000000000163c0e52051522f40a150c8f0dea00001da200000000000000001f301e190000211b1556375c02c2001b12ee143906b5126000000000000000001297067200000b9b08f005e02bb7272a15c300a913c500f700000000000000002df9180900002016000000000000000000000000000000000000000000000000000000000000101a1b702ab8000006c534b6173700002b9b000000000000000019023341000020903a7227fd2273035630b5316d29fb38b8133c1fc7359b3553095414972ada2f282faf26a00a5e21a80631028b1853109e30270bc500000a8b16fb2a5f000031e90b280cc91f39371c31362654173a1d2f000000000000000000000000000000000fa91ea9118c21e602243ad138702bc30b5d2234182900001af8379200000000
def stD : ℕ := 0x1130200011302000113020000000206011302000113020001130200000002260000020002000200020002000200000002000000020000000200000002000628020000000200000002000617202b0017000b00130000001707000017202b0017040103130001131706011317272b0017040153000051131b0051131b202b001b240000000000001b0000001200000012000000120000001200000012000000002600000000080000000003050300030503000103090000000000030503000315130001131900000010000000000000000001030019010300100103050000031514010300003113000031130000000000040000000001130000011300000113000001000112011301120113011201130006010401123142011231020112310200000004001421220a162100020021000200060002020000020200000202000022020400220221231202210000020000000224000001130200011300200113000000000004011300180113000001130000062600042a000001030000010300020103000200000002010300020133000201330002060000020000120200001203050312031513120113171200060012035553123315131231131700060000000000000000000000000000000100000031130000311300160000000001000028000001530000311300000000000000000026003800000000000200000602030503020305030201030702040000020305030233151302311517020416000200001202040000020000000200000000030522003315000631150004060050000000000000011306000113060401130000002600040113000001131201011302000000020400000203070512030705020103090200000d0203070502331715023115190206001d0200000202160002020000020000000204050702003517020031170200000002000001030a003113061525270015050b00001200000000004215252702150006021014000200000032152527121500001200000012170000001727270017020000000200001702000000020103000201130002001400020000000200000113120001131200011312000000120401131200011312000113120000061224020000000200000002000000022a000002234543022305030221030702001626022325230213000002000000020000000200000002000000020000000600000000232500061300000052001200020012000200120202001208320012001200120012261200122212000010101006100000001b0000001000000010101000100000001b000016101a00001b101b001b0000001b0000261b00000015100000150003050300030503000103070000000712030503000315130201131702002a1702000000020000000200000002000000020305000203150001031a000103000001030000160000000103003a013300000133000006010200020112020001120200000002040152020251130226511302100102022401120200000602010501020115130200000002060000020155510251151302200000040004000001530000511000000000000600040000035700065310000600000115000001150200011902000000020001150206511902005119020000000200011302005110010300000103000001030317000053100103511901330004013333000400000000000000011300140113020001130200000002040113021601130200011302000000020400000200010600000002000103620001136200000062001600420000002200080022060006220305032203151312011317120000002203050322031513220113172200000016000002000000020000000200000002000305020003152200020022260200220002000102020001020200010202000002021401020200311202003112020016000004000000000000000002010000020100000201080002010000020106000201020002010202020112020201120202000002040152020051130200511302000000022400000206060042170000420600004200015300045113000000000000000004200003070500030705520103090200440b0203070502331715323115191200001b120000001200000a00000019000000000005070000351701033117011306000113000000160004010319200113000001130000000000040000120000120200001202000012020000121201131202011322020113220206002204011300000113000001130000000000040000001200140000000000060000260000000000030503000305030001030706000007000305030003353300013337020004376200000062015300625113374200140022211300222113002200000103000001030200010302000000021401030212012302000123020000200214000002120000020012020200120202121202020012040200120200002222001a2222042a2214000400010304000113080001130400000644040103140001131c0001131426180000040000000024261c0012000002120000001200000012001c0012000000320000063200000032030503000305030001030704000000000305030003151300011517040000123600000200000002000000020000001200030502000315020001150206000010100000000000000000000000000000000000000000000000021214060212000402120000021200000212240002020103020201130202011313000000000001530000311300003113130026000000000000000000060600000000000200020000000200000002311300020002100223353302230503022103090200000902232523021300000200000002000600020000000200040000000000060000000021130000000400010300000103000001030000060000260103000001330000013300003142062a310202003102020000000214212202002100020021002200000022000000221c040102000001120022011202000000020401020200011202000112020000160204140002000000020000140200000002000103020001130200314302003103020031030000000008162123000021120000211201130012011300120113001200000012011300220113002201130022520305030203151302011317022200003203050312031513120113171222002600000000000000000000000000000000000305000003150000011300161006500000000000000000000001130000011300000113020001000204011302000113020001130200010002040100020001000200233735002307050021030b0600000000132925001300000a000000000000040000000000000000000000000000000000152b00061500000103010301030113010300220000001401030000011364000113002200000024001600000000240002010300020103000201030302000000020103100231132a02311315020305030203050302010309020000000203050302331513023113190200001006000000000400000000001900000010000305000633150014000000040000000000000103000001131200011312000000120401031200011312000113220000262204020022000201030002013300020000000200000002000000020a000002000006020024000200000002140103020401030004010300040000001401030624011306240113042400000024000006000000002400000002030503000305032601030924000000200305032a0315130001131900000010020000000200000002000019020000100203050002031502020000020200000200000002000000020002000200620002006200020064020000420200062202000022020000240201030002010300020103000206000014010300000123000001230010000018140000000000000000030503060305030001030b0000000d26030503000335331601333b0000003d20000000000000000200003b000113300001130022011352020100020401130224011302220113320001121204011212000112120001120006001200000000000000000000000000000000000600000000142816020600000203050302030503020103090200000002030503020325230201232902000020220000002200000012000029000000200003050022032500040000000000000000000000220113001001130000011302000000020401130200011302000113020000004204002442000000420000000000120000041200000012000000120000001200000800000003070546030705000103090006000600030705003317150031151900000000000000000a00000000000019000000005205070002052700020127000200001642000000120305031203050312010307000002000003050312031513000115170001031200011312120000121006001200000012000305000003150000011500000100101001420103010001030126010321000004210001032100012301120123011200240112000000001264011212004112120041121200600012240000000000003416140000002800000001131200511312000400121200001210000012000000120000021212000012000601030000011300060113000000000006010300000113000001132a00001600060010314300003103000031030c000000001421230000210000042100000000080000030503000305030001030b0000000700030503000335330001333b23454337230503002103070012000002232523021321130200211304000000020000002200000022160000240000000023250000130000000305030003151300011317000000000003050326031513000113171200000012000000120000001200000012000000023113120231131202000012360115120801151200011932000000326601153200511900005119000400000026011300005110000000000000000000000317360053100000511900000000002e00000002000000020000000200000002000000020305030203050302010309022200000203050302031513020113190222140113003401130020011300240006001401132113011321130113000000061800321000000000000000010300080113000001131318000000000103000071130000711313040000000000000113000001130000011304000103000401130000011371130113020030006204000062000000620000004200000022000000220000002200030503000315130601131b0000000000035553003315130031131b000000160000000000000000000000000000000000311301123113011200000112000000200004011200000112000001120000000000040000000000002a02000113000201130600011300000000000401130000011300000113000000000004001400000113000001130024011300000000006401130000411300004113000600000024040000000000000000000000000000002400041529290415090b04000900042a0000041529295415000024000000242400020000280200000002242113020021130200172b0200170002542123026001030103011301030016010300000000311401033100011321000113211306004214000000000000000000000000000103000001130000011300000100140401031600011300000113000021000004030503000315130001131700000000000305030073151300711317001600020600000200000002000000020000000200030542007315423145414231050300000000000000000021252100210000000800020000000200212302462100020000000200000002002327020023000200000c020002002200020022000200220002030503020305030201030702170607020305030203151302011317020016170200000000000000000000170000080006211301122113011200000112020000066204011262000112620001124200181a220400002200000022233533002305030021030b000000090013252300130000000000000000000018000000000003050300031513000113170000000052030503220315132201131722000000520000002200000022000000160000000003050001031500011300000000000000000000000000000000000018060b030503000315130001131b000000261b030503000315130001131b314300003103000031030000002200002123001821311300213113002622000000000000000000000113020001130200011302000000020401130200011322000113220001151204011500120119000000000006011516000115001201190000000000260000160800000000000012001a00000000000000000000000119000000000018000000000000000000000000000000000000030503000305030001030b0000000000030503120335330201333b0200000002000000120000020200000202000002022113020021130200000002000000021000000201030103011301130000011306000000000401030000011300000113000000060004000400000305030003151300011317000000000003050300031513000113170600000000000000000014000000000000000059003113000031130000000113000001130800011300000000000401130103011301130113011300000004000401030000011312000113120000001204000214000000122000001200000612000400180305030003050300010307000800000003050300031513000113170000000018000002000000020000000200000002000305020003150200000002000000021000000000000000000000000000000000000000000000000305030003050304010309000000000003050300031513020113190200001002000004020000000200001902300010020305000203150002000000020002000a0002000000023145410431050302220000420006004221252144210600002202000000000000212300002100000000220000000000002327004c23360000000000000001130000011300000113000000000004011300000113000001130000006000040000000000000000000000001801030012011304120113131200000012010306120113003201131332000000320000000305030003050300010307000000000003050300031513000113170036000000000012000000020000000200000002000305120203150202000a0202000002020000020200000202000002020000020200002200000022000000220000000600000000000000000001030000010300060103000000000014010326000123000001230000000000140000030503000305030001030900000000000305030403151304011319080016100400000004000000240000192800041014030500000315002800000028000000001224000002000000020000280200000012120000221200002212000022120000001201030022010300220103002200000014010300000113000001132423011300240106000601130a00011300240113000a0100000600010200020112000001122a060000000401020002011200000112000600000a0400000100000001000000010000000100000001060000011200000100000001000000000103000001030000010303001000011301030113311501133115150600040113000001130000011300000001130400011300000113000000311504011300500113000001130000240000040000060001020001010200000102000000000014010232010112520001122206000022240000420000020000010300000103000001030006000000160103000001330020013300000000001c00010300000103000a010300000000000001030000011300000113000000001c020002020200020202000202020402020204020202082202020422020244220202240002022800024224060242020002420001120028011200000112040016060004011200280112000001121200000646240000000401530004511300000000000001130000011300240000000031430210310302003103020000020214212302002100020021000200000202000305031403050300010307000000000003050300331513003113170000060600000001030000010300000103000022000305010333150113010301133113220000000000002200000022000103120001031200010322000000121401031220013312000133000000000016000000010312000113020001130204000002040153121651130200511302001a000224000002000000020000000200010302000113020000000000000000000000042800000000010300000113000001131300000006000153000031130000311313020000000203050302030503020103070200000002030503020335330201333700000000010002000400000000006000000000000103050000033500041a000000000200100001030000010300000103000000000614010301133113011331130113000000040004011328000113000c0113000000000004000000000001030000011300000a00000000314304003103640031036800000a6414212344002100240021002800000024000113000001130000011328000200006401130113411301134113280000002024000000000000000000011200000112000001120000000400040112000001122600011200000004000400000103000001030000010318000000011301030113011300000113040602000000021002000200020002000200020202000202020002020200020202000002020103020001130200060002000000001000000105010001151306000b0103000601030105010301151300041b01030000012301030123011000000000340000000153030751130310000008001510172015000900000000120032000215101702150000020000001260220102000001020000010200000102000001021510210215002102000021020000000000000000001600000000000000000509090005090900010900006006000005090900051919000119102a0000000200000002000000020000170200000002070900020719000201190002000003070500030705000103090000000d0003070500031715000115190016061d0000000202000002020000020200000204050702020517220201172202001212040000000000000000000000000012000000030503000315130201131902001606020305030273151302711319022a00000200000002000000020000180200000002311300003113000000010000334945003309050631090900000000065339250613000000140000020000000200000002000000020000000200160002553900021500000200000305030003151300011317000000000003050352031513020113170200060002000002320000021200000212000002120305020003150200000002000200020002000000020000000200000002000014023339350233090502310509020006000253392504130001020000010200000102513301040000010600000100000001005539010015000305030003151316011319000008020003050300031513000113190006000212000000120000001200001912000000123113002231130022000000220000060800000000233935002309050021030b00000000002329250013000226000002000000020021230200000002000000220022002212252b220215000402000000020000221200000002000000020000000200002203050360030503000103090000000b0003050300331513003113190006001b00000000000000000000001900000010000000011201000112010001120100000001040112010001120126011201000022010400220113002401130012011316220000002201130028011300000113000006000000000000000000120000001200000012000002121c000012000000220000002200002222030503000305030001030900000022000305030003353300013339000000222a000000000000000102003901120000002113000021130000000000000000121c000113000201130202011302020032020401130202011302020113020200000204000002000000000000000000003600000000000000000000000218000002000800020600000207000b0207000b02030000020707000207000b0207101b02031010020717102207070b2207171b22000019000b1b100a0b000b000b101b00011000060b1b10000100000001002026010000000103020001030200010302000100021401030200012302000123020000000214000000011200000112000001120000000662040112000001122612011210061a002204002345430023050312210309120000001223252312130000120000001200160012021200140000020000000000000000002113000001130000011301000113000000000016011300000113010001130000000105010001050300000001030022010301050103311513000006010300220113010301133110211302042113000000000307000003302123000000000000000000000026000000000000000000000000000000000000211302000600020305030203151302011317020000000203050302031513020113173143000031030000310300000000001421230000210305002103150006020002006200020062000200620002004200020022000200220002002200020000280200000002000000020000280200000002000023314504003105160006000103000001035135010321000000041401030400311351313113210000000004000000000000413700002100314541003105030000000000000000005135210a2100000000001200000002005133020021000200000012120000221243372212230022120000001200000022000004220105002201150000011900000000040601552600511500005119000000000026015300265110000000000000020006000357000053100000511900002201131c000113000001130200000002660113020041130200411302000000022600000200001a020000010300060113200001130000002200060153000851132a00511300010004002626000028000000000000000106260200000002280000020000000200000002280103022801030200010302060400001401030000011300000113000003050324031513000113170004000600030503000315130001131700040100000000002a00010300003113000021000003050200031502000000020006000200000002000200020002060200021602000203050302030503220103072200220722030503000325230001232722000817000000000000000000000027220026006021130000211302000012020000000200010202000102020001020200000002140102021201120000011200000000002400000103000001130000001200000012001006120000001400000012000000200b0000120000000200000002002020020b202012002020020b000b020b202b02092029020b2b2002050000020520000201200002010300020103020001030204000a02140103020001130200011302000200021402000206020000000200000002000000220000002201130022011300000113160001060000011300000113000001130000010000000100001601060003050300031513000113170000002600030503020315130201131702000600020001030200011302000000020000280231130000311300000000200000000008000000010300000113000601130800060000040103010301130113011301130000000400040103000001130000011300000000000400000103000001035200010302080000021401030200013332000133120000061216000012000001030006010300000103000000000414010300000133000001331600001a0416000307050003171502011319020000000203070502731715027115192200061a2200000022002a0000000000000000000005070000051700000117000000003000314300163103020031030260000002142123020021000200210002000000020006000200160113000001130000011300000000000401130000011300000113000012060004020103000201030002010300120000002201034222013300220133000305030603050302010309022200090203050302032523020123291226063d1200000012000000000000290008003b002113000021130000000000060112020001120218011202000012020401120200011242080112420000144224000000000200000002120000021200000212000002120000021200000216462002000000000000000000000000000000000000020305030203151302011319020600000203050302031513020113190200000103000001130000011313000000000b0103311301133113011313000006000000000000000001130000011351000113010000000106011301000113310001130000120000261204000012233533122305031221030b22040009222325232213000000020028000010000000000000000000000000000006020000211300240000000000000113020201130200011302000000020001130200011302000113020000000200000002060002020002020201020202010202020102020200004214010242043112420031120006000000040000000000000000000000060000000001030000013344000000000000000000010300000113010312000113120001131200000012040103121801132200011322000000220400000000000000233533002305030021030700000007002325230013000026060000000000000000000000000000120000000200002302211300020000001200000002030503020305030201030b0000000700030503000335330001333b000a003714000000000000000600123b00241230000012000000120305031203151322011317220000002203050300031513000113170000000000000000000000000000000000000000260305000003150000120000001200000012000000120000001200011300000113000a011300000000140401131400011310000113140000001404000001120200011202120112020000000264011202004112020241120200000602240001020000011200140112000400000004010200000112062401120024140610040305030003050300010307002123000003050300031513260113172600000000001800120000000153000051130000000305681203150000000113000001131000011300000000000401130000011300020113000003050304030503000103070200000700030503000335330001333700000037000000000600000000000000060000001203050002033500020400000206000012000113020001130214011302000000006401130000411300144113000000000024000000000000001400000600030503000305030001030700060007000305032603151300011317242600170000000000000000000000000026000001030500010315000103030000260103010301030113010301131300000001030000011300000113000000000103000001330000010501000115130001000000000000000155510051151300210000020000000201530202511000020000000200000002035702025310000216000c000113000001130000011300000000000401130000011306000113000600000004030503000305031601030900000007000305030033151300311319000105170601050000000002000000190001051000311500000010000000000103010101133110000000000000000000000107000001370000000000000000002200000305030003050300010307000022070003050300331513003113170012001700420000022200006224000062120a0062030500423315002200000022000000220000003143000031030000310301130000011321230113210001032104011316000113130001130000010300047113000c711313000000000000000000000000000051430001510300005103060000000046512300015101130051011300000113000000212304011301130113011301130113006606040104011301000113010001130126000001040000010000000100000001000006000000000000000000000001031a00011308000000020000000200000602000000020000240203050322030503220103092200000b0003050300031513060113190000121b00000000000000000000001960001210000000010300000103000001030000000000140103000001130000011300200305031403050300010307000464076a0305030003151300011317000024172a0000001600000000000000000000002a0305680103150001030000010316002a0000140103000001132a000113000600000024000000000305030003050300010309000000070003050300031513000113192a00001700400000002000000000000000000000002113000021130203050302030503020103070200000002030503223315132231131722000001130000011300000113000000000006011303050113331501130000001602060000020000000200000002000000020000000200011302000113020001130208000002640113020041130000411300000000002402000000020106000201000002010000020106002201000022011200220112260401121200000002040112020001120200011212002123020421000216000002000000120000002200011322000113220002010300020123000200000002000400020505073205050732000000320026000005050700051517000000000000001000050507000515170000000038071710000707070007171700000000000717100000000105010001151300000000000000000001555100511513000000000000000000015312005110020000000200000002000357120053100200000002000000022000001200000402030503020315130201131700000404000305030603151306011317234745002307050021030b00060000002329250613030500020315000001130000000050000000000000020000000200252b020015000200004602000000020000000200011302005113233735002307050021030b0000000d001329250013030905000319150801191900000100000359550033191500311919152b0100151200020000000200000002000000020005590200351902003119020000060228000000000000000000000000000000000000000305030a03151300011317060000000203050302731513027113170221393102210902020000000200000002212921020305000273150000311300002123300000000000000000002200000625290004150113000001130022011300000000000401130022011300000113000000000a2400000022000000000000040000000000000200000000000000000a0007000926070009120300000207070002070009020720291203202022072720220707092207272921230029210b2b20000900090009202900012000000929200000000026000000000000000012000000000000000000000000020000000200000002030503020315130201131942000000420355534233151300311319000103000001030000010300000000190001030000311300463113000000000000000000280000001200000002000000021200120200000212000002221200042208001222000022011200220112002401121200000012040112120001121200011212002000020400000200000002260000000000311300003113000008000000000000004113000031130000000a0113000001130000011300000000000601130000011331130113311302000c0602000200022002000200020002020200020202000202120002021200000212080002020000020200000202030503120305030201030702000600020305031603252300012317000400060000000000000032000000420000001206211312002113420051240000011300180113000001130000310400040113061601130000011300000000000400000000002a000000000000234543002305030021030700160000002325230613000000000000000000000200183145000031050002220016000a022113212500002100001422000000001200022121000221000002000000020006000221270042210000420a04004200000000000000000000002a000400280305030003050300010307000000004a030503000315130001131700000600000000100000000000000400060000000003050000031524001a01030000010310000103000400120014010300000113001401130024000000140000000000000004000000000000120000000000234543002305030021030b160000000023252306130031130000311300000000000000020000311306003113000000002113000000020006000200000002000002020004020231130202311302020000020202000200020002000200020002000000020000000200000002000000020000060000000001020000011206000000030503000305030001030700000006020305030203353302013337020000000200000c020400000200000002000000002113001221130000010000000100001a010000120101030001011306210113002100000004010300000113000001130000000020040000000115000001150000011900001000000601150113011501130119011308000056011301130110411300004113000000000317000003100000011900000113006c01130000011300000000260401130000011300000113000000000004000000002a00233533162305030021030b0000000d0013252300130000000006000000021600000200000002000000020309050203090522010309220400002203090500331015003115190024000000010200003112100000000000000000140509000005200000012706002600050007000500070001000000002800040500070805202701012020010000200100000001000000010000272100082021050000210520000601200000001620000000000000030503000315130001131700000016000355530033151312311317121200001201020012012200120000002200000022035500223315000031130000001210200000000000000000010000000100006001000824010000000100000001000000010000000100000000011302000113020001130206011304040113420001132264011322004113240441130000233735242307050c21030b0800000d001329250013000000000018060000000000000028000000000000000000000000152b1200150012000000120b1200120012001200120000001200001b1200000002011302020113020201130200000002040113020001134200011342000000420462000000002113060021130000000000220000000021130000211300000046060000000103000001030000010300000016001401032113011321130113000001000024011000012100314521003105000031090021230100215135000021000000212a0000000000005133000021001601030006011306040043370000230000002100010300000113000001130000000000040153000051130018511300000000002400000000000012000000120000001200000012000000120000000200040002260000020305030403050302010309020000070203050304031513000113190000001700000000000000000000001900000010000103000801030000010300000100001401030068013300000133262601000016010000000000000014000000000000000000000003050300030503000103071600000700030503000325230001231700000017000000000000000000000000120000000203050002032500020000001200000002000000020000000200002200000103000001130000000000000022000305030003151300011317060000000003555352331513023113170200000002000000320000001200000012000000120355000033150000000000000021432000210302002103030000000400212316000000220307050003070512010309120000001203070512331715123115190000000000000000000000000000000000000002000507614505476105014761094200300000366125010351000113510003050300030503000103070000000000030503000315131201131702000051020001030200011312000000020000000203050002031516040002000000021210120212000202120002021200020212001202120602021200020214000202000212000002020000020200000202000002000000020006000200001402060603050300030503000103090200000602030503023315130431131942000600122800001200000014000000000000000021130000211300000000000000000000000000000000001c00000000001200000002120000021201000212010012120100021201130212011302120113001401100004011300060113000001130000120000040000002606000400000103161201130006011300000000000401030000011306200113182000000004000001000021132002211320020200000200120002211300022113000264000602000200020000011300000113240001130016000021130113211301130000011300060006010300003113020016000200000002000000020305030203050322010309220000072203050300331513003113190000001700000002000000020000000200000002262113020021132200020022000200120002030503020305030201030b0200000002030503020335330201333b0200163002000000020000000200203b020000300003050006033512060000000000000000000000060002120000000006000c000000030503000305030001030702000207020305030203151302011317020002170200000002000c00020000260200000002030502020315020200000202000602020000020012000206120002001200020012000113120001130200011302000006020001130000411300004113000406000000000003050300030503000103070006000000030503000325231201231712000010120000021208000212001202220000022203050222032502060002020800020210000200000002180000022000002200003422002600220003050300030503040103070000000000030503000315130001131700000016120000000200000002000004020000011221130102211301020000010200000118000001160000010001130100011300000113000000000004011308060113000001130000000000040000060119100000002123000021000000120001131200011312000113120006001204011312000113120001131400000000040600000000000000004200000022000012120000121200001242140012220006121206001214100012000000120000010300000113000001130000000000040103000001131600011300000014000400000000000000000000000000010000120100001201000012011200120202061212020012120400121212001412020000120200003204314532003105320031090000000000165135180021160000211000000000000651330000210036000000000000000200433702022302020221020202000202020002020200020202120202021202010212020112120001121200000022040102220001122200011200060600000400060006000000000000000000000000001200000012260000120000001200000012060000120000001200000012001203070512030705120103091200000d1203070502031715020115190200141d000000000000000000000000000000000005070000051700000117000a0000030705000317150401131b0100002001035955013319150131191b010000002100000021000002210000000000000000055b0000351b0000311b0000120010201231450012310516120000001200000032212500322100003200000103000001032121010321000000001401030000013321270133210000340016001200000002000000020001030200011312233533022305030221030b020016000013252300130000000000000000000000000000020001130000011306000113011325000113011301130113011301130113000401130000011300000113000001130004000000000000010300000113060000000000000007000900070009000300000a0707000207000902073039020330300207373002070709020737390200003b020b3b302209000922093039120130000009393000001212000012000000120006001200001212000012120016121201031214011312000113220000002204010322000113000001130000011300040113001a011300180000000401130002011326000113000000000024000000060113020001130200011302000000020401130200011302000113022800000204000113000601130000011300000000000401130000011300000113000002060604020000000200020002214300022103002221030322061200122123003143000831030000310300000000011321230113210001132100000016040113000001130000011300010000000401030000011300002335332123050300210307000600000023252300131200060000000056000000000000160000000024120000560000002325010313000103001201035600000000140103000001130000011300002335331423050302210307000000070023252300132200220000120000080200000002160022020000001200000002002325020013000226011300120113001201130012001000120113001241130022411308220000042200000000000113000001130000011300000100000401130000011300000113240001000004000000001600060000000800000000000003050300030503000103070600000600030503160315130001131712000002020000020200000202000002120000020203050202031502020000020000000000000000000000000000000000000000000000040000000004000006

def st (x : ℕ) : ℕ :=
  let u := (stI >>> (16 * (x / 64))) &&& 65535
  (stD >>> (8 * (u + x % 64))) &&& 255

def stbI : ℕ := 0x3d9000000000000016300000000000000000000000000000000000000000000006000000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021100000000000002200000000000000000000000000000000000000000000002b800000000000002060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c603900000031d017301840000036e00000000000000000000000000000000006a033400000108032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d501f500000000035f00000000000000000000000000000231016b00000044
def stbD : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000010000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000100000000012000000000000000000000000000000000000000000000000001000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000002000000000000000000000030000000000000000000000000000000000000000000000000000000010000000100000000002000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000001000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000010100000000000001004000030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def stb (x : ℕ) : ℕ :=
  let u := (stbI >>> (16 * (x / 1024))) &&& 65535
  (stbD >>> (8 * (u + x % 1024))) &&& 255

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r011 : scan 0 8 1 1 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r012 : scan 0 8 1 2 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r013 : scan 0 8 1 3 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r014 : scan 0 8 1 4 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r015 : scan 0 8 1 5 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r016s : shallow 0 7 4 1 6 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r016_0 : scan 0 7 1 5 0 0 (outer 0 1 6 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r016_1 : scan 0 7 2 6 0 0 (outer 0 1 6 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r016 : scan 0 8 1 6 0 0 (top rt st stb 0) = true := by
  refine scan_split r016s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r016_0
  · exact r016_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017s : shallow 0 7 4 1 7 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_0 : scan 0 7 1 5 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1s : shallow 0 6 4 1 6 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_0s : shallow 0 5 3 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_0_0 : scan 0 5 1 4 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_0_1 : scan 0 5 2 5 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r017_1_0 : scan 0 6 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r017_1_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=4 ∧ j=0) ∨ (l=2 ∧ h=5 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r017_1_0_0
  · exact r017_1_0_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_1s : shallow 0 5 3 2 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_1_0 : scan 0 5 2 5 0 0 (outer 0 2 6 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_1_1_1 : scan 0 5 3 6 0 0 (outer 0 2 6 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r017_1_1 : scan 0 6 2 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r017_1_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=5 ∧ j=0) ∨ (l=3 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r017_1_1_0
  · exact r017_1_1_1

set_option maxHeartbeats 2000000 in
theorem r017_1 : scan 0 7 1 6 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by
  refine scan_split r017_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r017_1_0
  · exact r017_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_2 : scan 0 7 2 6 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_3s : shallow 0 6 4 2 7 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r017_3_0 : scan 0 6 2 6 0 0 (outer 0 2 7 0 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r017_3 : scan 0 7 2 7 0 0 (outer 0 1 7 0 0 0 (top rt st stb 0)) = true := by
  refine scan_split r017_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩
  · exact r017_3_0

set_option maxHeartbeats 2000000 in
theorem r017 : scan 0 8 1 7 0 0 (top rt st stb 0) = true := by
  refine scan_split r017s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=1 ∧ h=6 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) ∨ (l=2 ∧ h=7 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r017_0
  · exact r017_1
  · exact r017_2
  · exact r017_3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018s : shallow 0 7 4 1 8 0 0 (top rt st stb 0) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_0 : scan 0 7 1 5 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_1s : shallow 0 6 4 1 6 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_1_0s : shallow 0 5 3 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_1_0_0 : scan 0 5 1 4 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_1_0_1 : scan 0 5 2 5 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_1_0 : scan 0 6 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r018_1_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=4 ∧ j=0) ∨ (l=2 ∧ h=5 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_1_0_0
  · exact r018_1_0_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_1_1 : scan 0 6 2 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_1 : scan 0 7 1 6 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by
  refine scan_split r018_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_1_0
  · exact r018_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2s : shallow 0 6 4 1 7 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_0s : shallow 0 5 3 1 5 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_0_0 : scan 0 5 1 4 0 0 (outer 0 1 5 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_0_1 : scan 0 5 2 5 0 0 (outer 0 1 5 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_0 : scan 0 6 1 5 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r018_2_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=4 ∧ j=0) ∨ (l=2 ∧ h=5 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_0_0
  · exact r018_2_0_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1s : shallow 0 5 3 1 6 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_0 : scan 0 5 1 4 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_1s : shallow 0 4 3 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_1_0s : shallow 0 3 2 1 4 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_1_0_0 : scan 0 3 1 3 0 0 (outer 0 1 4 0 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_1_0_1 : scan 0 3 2 4 0 0 (outer 0 1 4 0 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_1_1_0 : scan 0 4 1 4 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by
  refine scan_split r018_2_1_1_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=3 ∧ j=0) ∨ (l=2 ∧ h=4 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_1_1_0_0
  · exact r018_2_1_1_0_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_1_1 : scan 0 4 2 5 0 0 (outer 0 1 5 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_1_1 : scan 0 5 1 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by
  refine scan_split r018_2_1_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=4 ∧ j=0) ∨ (l=2 ∧ h=5 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_1_1_0
  · exact r018_2_1_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_2 : scan 0 5 2 5 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_3s : shallow 0 4 3 2 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_3_0 : scan 0 4 2 5 0 0 (outer 0 2 6 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_3_1 : scan 0 4 3 6 0 0 (outer 0 2 6 0 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_1_3 : scan 0 5 2 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by
  refine scan_split r018_2_1_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=5 ∧ j=0) ∨ (l=3 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_1_3_0
  · exact r018_2_1_3_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_1_4 : scan 0 5 3 6 0 0 (outer 0 1 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_1 : scan 0 6 1 6 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r018_2_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=4 ∧ j=0) ∨ (l=1 ∧ h=5 ∧ j=0) ∨ (l=2 ∧ h=5 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) ∨ (l=3 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_1_0
  · exact r018_2_1_1
  · exact r018_2_1_2
  · exact r018_2_1_3
  · exact r018_2_1_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_2s : shallow 0 5 3 2 6 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_2_0 : scan 0 5 2 5 0 0 (outer 0 2 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_2_1 : scan 0 5 3 6 0 0 (outer 0 2 6 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_2 : scan 0 6 2 6 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r018_2_2s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=5 ∧ j=0) ∨ (l=3 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_2_0
  · exact r018_2_2_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_3s : shallow 0 5 4 2 7 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_3_0s : shallow 0 4 3 2 6 0 0 (outer 0 2 7 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_3_0_0 : scan 0 4 2 5 0 0 (outer 0 2 6 0 0 0 (outer 0 2 7 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_2_3_0_1 : scan 0 4 3 6 0 0 (outer 0 2 6 0 0 0 (outer 0 2 7 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_2_3_0 : scan 0 5 2 6 0 0 (outer 0 2 7 0 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)))) = true := by
  refine scan_split r018_2_3_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=5 ∧ j=0) ∨ (l=3 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_3_0_0
  · exact r018_2_3_0_1

set_option maxHeartbeats 2000000 in
theorem r018_2_3 : scan 0 6 2 7 0 0 (outer 0 1 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by
  refine scan_split r018_2_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩
  · exact r018_2_3_0

set_option maxHeartbeats 2000000 in
theorem r018_2 : scan 0 7 1 7 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by
  refine scan_split r018_2s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=1 ∧ h=6 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) ∨ (l=2 ∧ h=7 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_2_0
  · exact r018_2_1
  · exact r018_2_2
  · exact r018_2_3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_3 : scan 0 7 2 6 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_4s : shallow 0 6 4 2 7 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r018_4_0 : scan 0 6 2 6 0 0 (outer 0 2 7 0 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r018_4 : scan 0 7 2 7 0 0 (outer 0 1 8 0 0 0 (top rt st stb 0)) = true := by
  refine scan_split r018_4s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=6 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩
  · exact r018_4_0

set_option maxHeartbeats 2000000 in
theorem r018 : scan 0 8 1 8 0 0 (top rt st stb 0) = true := by
  refine scan_split r018s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=1 ∧ h=5 ∧ j=0) ∨ (l=1 ∧ h=6 ∧ j=0) ∨ (l=1 ∧ h=7 ∧ j=0) ∨ (l=2 ∧ h=6 ∧ j=0) ∨ (l=2 ∧ h=7 ∧ j=0) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r018_0
  · exact r018_1
  · exact r018_2
  · exact r018_3
  · exact r018_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129s : shallow 1 7 4 2 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0s : shallow 1 6 5 2 8 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0_0s : shallow 1 5 4 3 8 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0_0_0 : scan 1 5 3 7 1 1 (outer 1 3 8 1 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0_0_1s : shallow 1 4 3 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0_0_1_0 : scan 1 4 4 7 1 1 (outer 1 4 8 1 1 1 (outer 1 3 8 1 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_0_0_1_1 : scan 1 4 5 8 1 1 (outer 1 4 8 1 1 1 (outer 1 3 8 1 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_0_0_1 : scan 1 5 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by
  refine scan_split r129_0_0_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=7 ∧ j=1) ∨ (l=5 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_0_0_1_0
  · exact r129_0_0_1_1

set_option maxHeartbeats 2000000 in
theorem r129_0_0 : scan 1 6 3 8 1 1 (outer 1 2 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r129_0_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_0_0_0
  · exact r129_0_0_1

set_option maxHeartbeats 2000000 in
theorem r129_0 : scan 1 7 2 8 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r129_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩
  · exact r129_0_0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_1 : scan 1 7 3 7 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_2s : shallow 1 6 4 3 8 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_2_0 : scan 1 6 3 7 1 1 (outer 1 3 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_2_1 : scan 1 6 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_2 : scan 1 7 3 8 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r129_2s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_2_0
  · exact r129_2_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3s : shallow 1 6 4 3 9 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_0 : scan 1 6 3 7 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_1s : shallow 1 5 4 3 8 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_1_0 : scan 1 5 3 7 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_1_1s : shallow 1 4 3 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_1_1_0 : scan 1 4 4 7 1 1 (outer 1 4 8 1 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_1_1_1 : scan 1 4 5 8 1 1 (outer 1 4 8 1 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_1_1 : scan 1 5 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by
  refine scan_split r129_3_1_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=7 ∧ j=1) ∨ (l=5 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_1_1_0
  · exact r129_3_1_1_1

set_option maxHeartbeats 2000000 in
theorem r129_3_1 : scan 1 6 3 8 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r129_3_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_1_0
  · exact r129_3_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_2s : shallow 1 5 3 4 8 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_2_0 : scan 1 5 4 7 1 1 (outer 1 4 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_2_1 : scan 1 5 5 8 1 1 (outer 1 4 8 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_2 : scan 1 6 4 8 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r129_3_2s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=7 ∧ j=1) ∨ (l=5 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_2_0
  · exact r129_3_2_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3s : shallow 1 5 3 4 9 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_0 : scan 1 5 4 7 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_1s : shallow 1 4 3 4 8 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_1_0 : scan 1 4 4 7 1 1 (outer 1 4 8 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_1_1 : scan 1 4 5 8 1 1 (outer 1 4 8 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_3_1 : scan 1 5 4 8 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by
  refine scan_split r129_3_3_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=7 ∧ j=1) ∨ (l=5 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_3_1_0
  · exact r129_3_3_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_2 : scan 1 5 5 8 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3s : shallow 1 4 3 5 9 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_0s : shallow 1 3 2 5 8 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_0_0 : scan 1 3 5 7 1 1 (outer 1 5 8 1 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_0_1 : scan 1 3 6 8 1 1 (outer 1 5 8 1 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_3_3_0 : scan 1 4 5 8 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by
  refine scan_split r129_3_3_3_0s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=5 ∧ h=7 ∧ j=1) ∨ (l=6 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_3_3_0_0
  · exact r129_3_3_3_0_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_1s : shallow 1 3 2 6 9 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_1_0 : scan 1 3 6 8 1 1 (outer 1 6 9 1 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_3_1_1 : scan 1 3 7 9 1 1 (outer 1 6 9 1 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_3_3_1 : scan 1 4 6 9 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))))) = true := by
  refine scan_split r129_3_3_3_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=6 ∧ h=8 ∧ j=1) ∨ (l=7 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_3_3_1_0
  · exact r129_3_3_3_1_1

set_option maxHeartbeats 2000000 in
theorem r129_3_3_3 : scan 1 5 5 9 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by
  refine scan_split r129_3_3_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=5 ∧ h=8 ∧ j=1) ∨ (l=6 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_3_3_0
  · exact r129_3_3_3_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_3_4 : scan 1 5 6 9 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_3 : scan 1 6 4 9 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r129_3_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) ∨ (l=5 ∧ h=8 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) ∨ (l=6 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_3_0
  · exact r129_3_3_1
  · exact r129_3_3_2
  · exact r129_3_3_3
  · exact r129_3_3_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_4s : shallow 1 5 3 5 9 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_4_0 : scan 1 5 5 8 1 1 (outer 1 5 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_3_4_1 : scan 1 5 6 9 1 1 (outer 1 5 9 1 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_3_4 : scan 1 6 5 9 1 1 (outer 1 3 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r129_3_4s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=5 ∧ h=8 ∧ j=1) ∨ (l=6 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_4_0
  · exact r129_3_4_1

set_option maxHeartbeats 2000000 in
theorem r129_3 : scan 1 7 3 9 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r129_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=3 ∧ h=8 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) ∨ (l=4 ∧ h=9 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_3_0
  · exact r129_3_1
  · exact r129_3_2
  · exact r129_3_3
  · exact r129_3_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_4 : scan 1 7 4 8 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_5s : shallow 1 6 4 4 9 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_5_0 : scan 1 6 4 8 1 1 (outer 1 4 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_5_1 : scan 1 6 5 9 1 1 (outer 1 4 9 1 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129_5 : scan 1 7 4 9 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r129_5s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=8 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_5_0
  · exact r129_5_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r129_6 : scan 1 7 5 9 1 1 (outer 1 2 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r129 : scan 1 8 2 9 0 1 (top rt st stb 1) = true := by
  refine scan_split r129s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=2 ∧ h=8 ∧ j=1) ∨ (l=3 ∧ h=7 ∧ j=1) ∨ (l=3 ∧ h=8 ∧ j=1) ∨ (l=3 ∧ h=9 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) ∨ (l=4 ∧ h=9 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r129_0
  · exact r129_1
  · exact r129_2
  · exact r129_3
  · exact r129_4
  · exact r129_5
  · exact r129_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r138s : shallow 1 7 4 3 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r138_0 : scan 1 7 3 7 1 1 (outer 1 3 8 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r138_1 : scan 1 7 4 8 1 1 (outer 1 3 8 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r138 : scan 1 8 3 8 0 1 (top rt st stb 1) = true := by
  refine scan_split r138s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r138_0
  · exact r138_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139s : shallow 1 7 4 3 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_0 : scan 1 7 3 7 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_1s : shallow 1 6 4 3 8 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_1_0 : scan 1 6 3 7 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_1_1 : scan 1 6 4 8 1 1 (outer 1 3 8 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r139_1 : scan 1 7 3 8 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r139_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r139_1_0
  · exact r139_1_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_2 : scan 1 7 4 8 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_3s : shallow 1 6 4 4 9 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_3_0 : scan 1 6 4 8 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_3_1s : shallow 1 5 3 5 9 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_3_1_0 : scan 1 5 5 8 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_3_1_1 : scan 1 5 6 9 1 1 (outer 1 5 9 1 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r139_3_1 : scan 1 6 5 9 1 1 (outer 1 4 9 1 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1))) = true := by
  refine scan_split r139_3_1s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=5 ∧ h=8 ∧ j=1) ∨ (l=6 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r139_3_1_0
  · exact r139_3_1_1

set_option maxHeartbeats 2000000 in
theorem r139_3 : scan 1 7 4 9 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by
  refine scan_split r139_3s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=8 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r139_3_0
  · exact r139_3_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r139_4 : scan 1 7 5 9 1 1 (outer 1 3 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r139 : scan 1 8 3 9 0 1 (top rt st stb 1) = true := by
  refine scan_split r139s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=3 ∧ h=7 ∧ j=1) ∨ (l=3 ∧ h=8 ∧ j=1) ∨ (l=4 ∧ h=8 ∧ j=1) ∨ (l=4 ∧ h=9 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r139_0
  · exact r139_1
  · exact r139_2
  · exact r139_3
  · exact r139_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r147 : scan 1 8 4 7 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r148 : scan 1 8 4 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r149s : shallow 1 7 4 4 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r149_0 : scan 1 7 4 8 1 1 (outer 1 4 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r149_1 : scan 1 7 5 9 1 1 (outer 1 4 9 0 1 1 (top rt st stb 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem r149 : scan 1 8 4 9 0 1 (top rt st stb 1) = true := by
  refine scan_split r149s ?_ (by decide) (by decide)
  intro l h j al lh hb strict span hj wl wh rl rh
  have pairs : (l=4 ∧ h=8 ∧ j=1) ∨ (l=5 ∧ h=9 ∧ j=1) := by omega
  rcases pairs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact r149_0
  · exact r149_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r156 : scan 1 8 5 6 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r157 : scan 1 8 5 7 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r158 : scan 1 8 5 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r159 : scan 1 8 5 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r166 : scan 1 8 6 6 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r167 : scan 1 8 6 7 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r168 : scan 1 8 6 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r169 : scan 1 8 6 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r177 : scan 1 8 7 7 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r178 : scan 1 8 7 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r179 : scan 1 8 7 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r188 : scan 1 8 8 8 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r189 : scan 1 8 8 9 0 1 (top rt st stb 1) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem r199 : scan 1 8 9 9 0 1 (top rt st stb 1) = true := by decide +kernel

theorem covers : Covers rt st stb := by
  intro t a b ht ha hab hb hf hg
  rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
  · have he := hf rfl
    subst a
    interval_cases b
    · exact r011
    · exact r012
    · exact r013
    · exact r014
    · exact r015
    · exact r016
    · exact r017
    · exact r018
  · have he := hg rfl
    have h2 : 2 ≤ a := by omega
    have h9 : a ≤ 9 := by omega
    interval_cases a
    · have low : 9 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r129
    · have low : 8 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r138
      · exact r139
    · have low : 7 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r147
      · exact r148
      · exact r149
    · have low : 6 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r156
      · exact r157
      · exact r158
      · exact r159
    · have low : 6 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r166
      · exact r167
      · exact r168
      · exact r169
    · have low : 7 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r177
      · exact r178
      · exact r179
    · have low : 8 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r188
      · exact r189
    · have low : 9 ≤ b := by omega
      have high : b ≤ 9 := by omega
      interval_cases b
      · exact r199

theorem rt_bound (x : ℕ) : rt x ≤ 255 := by unfold rt; exact Nat.and_le_right
theorem st_bound (x : ℕ) : st x ≤ 255 := by unfold st; exact Nat.and_le_right
theorem stb_bound (x : ℕ) : stb x ≤ 255 := by unfold stb; exact Nat.and_le_right

theorem conclusion : OMA.R_oeis_a164338_R3.H2 := by
  have h := certify rt_bound st_bound stb_bound covers
  refine RatsBridge.orbit_of_certificate _ _ _ _ _ _ ?_ h
  intro x
  have h1 := rt_bound x
  exact ⟨Nat.le_trans (Nat.mod_le _ _) (h1.trans (by decide)),
    Nat.le_trans (Nat.div_le_self _ _) (h1.trans (by decide))⟩

end RatsScan

theorem OMA.solution : OMA.R_oeis_a164338_R3.H2 := RatsScan.conclusion
