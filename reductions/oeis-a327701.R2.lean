import OMAStatements.S_oeis_a327701

/-!
# A327701 via the number of distinct prime residue words

Source https://oeis.org/A327701 (N. J. A. Sloane's conjecture)
Credit: @bjquinn
Statement by @max-otc. The initial run, special cases and crossing argument
below are adapted from @neurofoo's R1. The rank decoder, confinement,
composite transition and block reader are adapted from @kumagi's R1.H2.R1
and note #2542376. See also @wzwzwz9394's phase and descent note #2523062.
Their lemmas are included here because a parent reduction imports the statement.

We use the full escape window for both parities. H1 asks for bounded positive
integer weights satisfying one finite inequality per phase. H2 concerns only
the number of distinct words at one length per modulus. It specifies no word,
frequency, independence or starting phase. Both are separate proof obligations.
-/

namespace OMA.R_oeis_a327701_R2
open Finset OMA.S_oeis_a327701

private theorem prime_bounds {x p : ℕ} (hp : p.Prime) (hx : x < p) :
    x < nextPrime x ∧ (nextPrime x).Prime ∧ nextPrime x ≤ p := by
  let S := {k : ℕ | k.Prime ∧ x < k}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p, hp, hx⟩
  exact ⟨hm.2, hm.1, Nat.sInf_le (s := S) ⟨hp, hx⟩⟩

private theorem composite_bounds {x c : ℕ} (hc : 1 < c) (hn : ¬c.Prime) (hx : x < c) :
    x < nextCompo x ∧ ¬(nextCompo x).Prime ∧ nextCompo x ≤ c := by
  let S := {k : ℕ | 1 < k ∧ ¬k.Prime ∧ x < k}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨c, hc, hn, hx⟩
  exact ⟨hm.2.2, hm.2.1, Nat.sInf_le (s := S) ⟨hc, hn, hx⟩⟩

private theorem rev_one_digit {n x : ℕ} (hx : 0 < x) (hn : x < n) : rev n x = x := by
  simp [rev, Nat.digits_of_lt n x (by omega) hn]

private theorem rev_two_digits {n t : ℕ} (hn : 1 < n) (ht : t < n) :
    rev n (n + t) = 1 + n * t := by
  have hd : Nat.digits n (n + t) = [t, 1] := by
    simpa only [Nat.mul_one, Nat.add_comm t n, Nat.digits_of_lt n 1 (by decide) hn] using
      Nat.digits_add n hn t 1 ht (Or.inr (by decide))
  simp [rev, hd, Nat.ofDigits_cons]

theorem initial_run (n j : ℕ) (h : j + 1 < n) : b n j = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := ih (by omega)
    by_cases hp : (j + 2).Prime
    · obtain ⟨hlt, _, hle⟩ := prime_bounds hp (show j + 1 < j + 2 by omega)
      have he : nextPrime (j + 1) = j + 2 := by omega
      rw [b, if_pos hp, prev, he]
      exact rev_one_digit (by omega) (by omega)
    · obtain ⟨hlt, _, hle⟩ := composite_bounds (show 1 < j + 2 by omega) hp
          (show j + 1 < j + 2 by omega)
      have he : nextCompo (j + 1) = j + 2 := by omega
      rw [b, if_neg hp, prev, he]
      exact rev_one_digit (by omega) (by omega)

theorem predecessor_mem (n : ℕ) (hn : 2 ≤ n) : n - 1 ∈ Set.range (b n) := by
  refine ⟨n - 2, ?_⟩
  rw [initial_run n (n - 2) (by omega)]
  omega

theorem binary_max : IsGreatest (Set.range (b 2)) 1 := by
  obtain ⟨pgt, _, ple⟩ := prime_bounds Nat.prime_two (by decide : 1 < 2)
  obtain ⟨cgt, cnp, cle⟩ := composite_bounds (by decide : 1 < 4)
    (by decide : ¬Nat.Prime 4) (by decide : 1 < 4)
  have hp : nextPrime 1 = 2 := by omega
  have hc : nextCompo 1 = 4 := by
    by_contra h
    have hh : nextCompo 1 = 2 ∨ nextCompo 1 = 3 := by omega
    rcases hh with e | e <;> rw [e] at cnp <;> exact cnp (by decide)
  have all (j : ℕ) : b 2 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hk : (j + 2).Prime
      · rw [b, if_pos hk, ih, hp]
        decide
      · rw [b, if_neg hk, ih, hc]
        decide
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (all j).le

theorem prime_predecessor_max (q : ℕ) (hp : q.Prime) (ho : Odd q) :
    IsGreatest (Set.range (b (q + 1))) q := by
  obtain ⟨z, hz⟩ := ho
  have qge : 3 ≤ q := by have := hp.two_le; omega
  have base_composite : ¬(q + 1).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have inv (j : ℕ) : b (q + 1) j ≤ q ∧
      (b (q + 1) j = q → 3 ≤ j + 1 ∧ (j + 1) % 2 = 1) := by
    induction j with
    | zero => change 1 ≤ q ∧ (1 = q → _); exact ⟨by omega, by omega⟩
    | succ j ih =>
      obtain ⟨bound, top⟩ := ih
      by_cases two : j + 2 = 2
      · have he := initial_run (q + 1) (j + 1) (by omega)
        change b (q + 1) (j + 1) ≤ q ∧ (b (q + 1) (j + 1) = q → _)
        rw [he]
        exact ⟨by omega, by omega⟩
      by_cases step : (j + 2).Prime
      · have oddk := step.eq_two_or_odd.resolve_left two
        have below : b (q + 1) j < q := by
          by_contra h
          have ht := (top (by omega)).2
          omega
        obtain ⟨ltp, _, lep⟩ := prime_bounds hp below
        rw [b, if_pos step, rev_one_digit (by omega) (by omega)]
        exact ⟨lep, fun _ => ⟨by omega, oddk⟩⟩
      · obtain ⟨ltc, nonprime, lec⟩ :=
          composite_bounds (show 1 < q + 1 by omega) base_composite (show b (q + 1) j < q + 1 by omega)
        rw [b, if_neg step]
        by_cases wrap : nextCompo (b (q + 1) j) = q + 1
        · have base_rev : rev (q + 1) (q + 1) = 1 := by
            simpa using (rev_two_digits (n := q + 1) (t := 0) (by omega) (by omega))
          rw [wrap, base_rev]
          exact ⟨by omega, by omega⟩
        · have ne : nextCompo (b (q + 1) j) ≠ q := by
            intro e
            apply nonprime
            rw [e]
            exact hp
          rw [rev_one_digit (by omega) (by omega)]
          exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · simpa using predecessor_mem (q + 1) (by omega)
  · rintro _ ⟨j, rfl⟩
    exact (inv j).1

theorem prime_base_escape (n : ℕ) (hp : n.Prime) (hn : 2 < n) : ∃ j, n ≤ b n j := by
  by_contra none
  have bound (j : ℕ) : b n j < n := by
    by_contra! h
    exact none ⟨j, h⟩
  have oddn := hp.eq_two_or_odd.resolve_left (by omega)
  have hc : ¬(n + 1).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have rise (j : ℕ) (step : ¬(j + 2).Prime) : b n j < b n (j + 1) := by
    have old := bound j
    obtain ⟨ltc, nonprime, lec⟩ :=
      composite_bounds (show 1 < n + 1 by omega) hc (show b n j < n + 1 by omega)
    have ne : nextCompo (b n j) ≠ n := by
      intro e
      apply nonprime
      rw [e]
      exact hp
    rw [b, if_neg step]
    by_cases above : nextCompo (b n j) = n + 1
    · rw [above, rev_two_digits (by omega) (by omega), Nat.mul_one]
      omega
    · rw [rev_one_digit (by omega) (by omega)]
      exact ltc
  let F := (n + 1).factorial
  have pos : 0 < F := Nat.factorial_pos _
  have grows (i : ℕ) (hi : i ≤ n) : i ≤ b n (F + i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have prev := ih (by omega)
      have hd : i + 2 ∣ F := Nat.dvd_factorial (by omega) (by omega : i + 2 ≤ n + 1)
      have hd' : i + 2 ∣ F + i + 2 := by
        rw [show F + i + 2 = F + (i + 2) by omega]
        exact dvd_add hd (dvd_refl _)
      have step : ¬(F + i + 2).Prime := by
        intro h
        have eq := (h.dvd_iff_eq (by omega : i + 2 ≠ 1)).mp hd'
        omega
      have next := rise (F + i) step
      change i + 1 ≤ b n (F + i + 1)
      omega
  have h₁ := grows n le_rfl
  have h₂ := bound (F + n)
  omega

/-- In a composite base, a prime-index visit to the last one-digit prime or
above it forces a crossing by the next term. -/
theorem window_escape {n j : ℕ} (hn : 2 < n) (nc : ¬n.Prime) (step : (j + 2).Prime)
    (window : ∀ p : ℕ, p.Prime → p < n → p ≤ b n j) : ∃ i, n ≤ b n i := by
  by_cases already : n ≤ b n j
  · exact ⟨j, already⟩
  obtain ⟨w, wp, wgt, wle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - 1) (by omega)
  have wn : w ≠ n := fun e => nc (e ▸ wp)
  obtain ⟨gt, prime, lew⟩ := prime_bounds wp (show b n j < w by omega)
  have ne : nextPrime (b n j) ≠ n := fun e => nc (e ▸ prime)
  have past : n < nextPrime (b n j) := by
    by_contra h
    have hh := window _ prime (by omega)
    omega
  let t := nextPrime (b n j) - n
  have tpos : 1 ≤ t := by dsimp [t]; omega
  have tlt : t < n := by dsimp [t]; omega
  have rep : nextPrime (b n j) = n + t := by dsimp [t]; omega
  have mul : n ≤ n * t := by
    simpa using Nat.mul_le_mul_left n tpos
  refine ⟨j + 1, ?_⟩
  rw [b, if_pos step, rep, rev_two_digits (by omega) tlt]
  omega

/-- Read a block of prime indices in order, dropping the composite
inputs because they preserve phase. -/
lemma read_block {L : ℕ} (T : ℕ → ZMod L)
    (f : Option (ZMod L) → ZMod L → Option (ZMod L))
    (stay : ∀ j : ℕ, ¬(j+2).Prime → T (j+1) = T j)
    (step : ∀ j : ℕ, 3 ≤ j → (j+2).Prime →
      f (some (T j)) (↑(j+2 : ℕ)) = some (T (j+1)))
    (a l : ℕ) (ha : 3 ≤ a) :
    ((((List.range' a l).filter fun j => decide (j+2).Prime).map
      fun j => (↑(j+2 : ℕ) : ZMod L)).foldl f (some (T a))) = some (T (a+l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range'_concat, one_mul, List.filter_append, List.map_append,
      List.foldl_append, ih, ← Nat.add_assoc]
    by_cases hp : (a+l+2).Prime
    · simpa [hp] using step (a+l) (by omega) hp
    · simp [hp, stay (a+l) hp]

lemma rank_pos {x : ℕ} (hx : 0 < x) :
    0 < ((Icc 1 x).filter fun i => ¬ i.Prime).card := by
  apply card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hx⟩, Nat.not_prime_one⟩⟩

lemma rank_mono {x y : ℕ} (h : x ≤ y) :
    ((Icc 1 x).filter fun i => ¬ i.Prime).card ≤
      ((Icc 1 y).filter fun i => ¬ i.Prime).card := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_Icc] at *
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

lemma rank_lt {x y : ℕ} (h : x < y) (hy : ¬ y.Prime) :
    ((Icc 1 x).filter fun i => ¬ i.Prime).card <
      ((Icc 1 y).filter fun i => ¬ i.Prime).card := by
  apply card_lt_card
  constructor
  · intro i hi
    simp only [mem_filter, mem_Icc] at *
    exact ⟨⟨hi.1.1, hi.1.2.trans h.le⟩, hi.2⟩
  · intro hs
    have := hs (show y ∈ (Icc 1 y).filter (fun i => ¬ i.Prime) from
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, hy⟩)
    exact h.not_ge (mem_Icc.mp (mem_filter.mp this).1).2

lemma cast_injective {L x y : ℕ} (hx : 0 < x) (hxl : x ≤ L)
    (hy : 0 < y) (hyl : y ≤ L) (he : (x : ZMod L) = y) : x = y := by
  have hm : ((x-1 : ℕ) : ZMod L) = ↑(y-1 : ℕ) := by
    rw [Nat.cast_sub hx, Nat.cast_sub hy, he]
  have := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm).eq_of_lt_of_lt
    (by omega) (by omega)
  omega


lemma rev_small {n x : ℕ} (hx : 0 < x) (h : x < n) : rev n x = x := by
  simp [rev, Nat.digits_of_lt n x (by omega) h]

lemma rev_base {n : ℕ} (h : 1 < n) : rev n n = 1 := by
  have hd : Nat.digits n n = [0,1] := by
    simpa [Nat.digits_of_lt n 1 (by decide) h] using
      Nat.digits_add n h 0 1 (by omega) (Or.inr (by decide))
  simp [rev, hd, Nat.ofDigits_cons]

lemma composite_step {n x : ℕ} (hn : 2 < n) (hnp : ¬n.Prime)
    (hpred : ¬(n-1).Prime) (hx : 0 < x) (hxn : x < n) :
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let y := rev n (nextCompo x)
    0 < y ∧ y < n ∧ ¬y.Prime ∧
      (↑(R y) : ZMod (R (n-1))) = ↑(R x) + 1 := by
  intro R y
  let c := nextCompo x
  let S := {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ x < k}
  have hs : c ∈ S := Nat.sInf_mem ⟨n, by exact ⟨by omega, hnp, hxn⟩⟩
  obtain ⟨hpos, hc, hgt⟩ : 1 < c ∧ ¬c.Prime ∧ x < c := hs
  have hle : c ≤ n := Nat.sInf_le (s := S) ⟨by omega, hnp, hxn⟩
  have he : (Icc 1 c).filter (fun i => ¬ i.Prime) =
      insert c ((Icc 1 x).filter fun i => ¬ i.Prime) := by
    ext i
    simp only [mem_filter, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨hi, hci⟩, hnp'⟩
      by_cases hh : i ≤ x
      · exact Or.inr ⟨⟨hi, hh⟩, hnp'⟩
      exact Or.inl (le_antisymm hci (Nat.sInf_le (s := S) ⟨by omega, hnp', by omega⟩))
    · rintro (rfl | ⟨⟨hi, hi'⟩, hi''⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hc⟩
      exact ⟨⟨hi, by omega⟩, hi''⟩
  have hr : R c = R x + 1 := by
    unfold R
    rw [he, card_insert_of_notMem (by simp [hgt.not_ge])]
  have ey : y = rev n c := rfl
  rw [ey]
  rcases hle.eq_or_lt with h | h
  · have hxe : x = n-1 := by
      by_contra hh
      have hle' : c ≤ n-1 := Nat.sInf_le (s := S) ⟨by omega, hpred, by omega⟩
      omega
    rw [h, rev_base (by omega), hxe]
    have h1 : R 1 = 1 := by decide
    exact ⟨by decide, by omega, Nat.not_prime_one, by rw [h1, Nat.cast_one,
      ZMod.natCast_self, zero_add]⟩
  rw [rev_small (by omega) h]
  exact ⟨by omega, h, hc, by rw [hr, Nat.cast_add, Nat.cast_one]⟩


lemma prime_step {n x : ℕ} (hw : ∃ p : ℕ, p.Prime ∧ p < n ∧ x < p) :
    let y := rev n (nextPrime x)
    0 < y ∧ y < n ∧ y.Prime ∧ y = nextPrime x := by
  obtain ⟨p, hp, hn, hx⟩ := hw
  let S := {q : ℕ | q.Prime ∧ x < q}
  have h : nextPrime x ∈ S := Nat.sInf_mem ⟨p, hp, hx⟩
  have lt : nextPrime x < n := lt_of_le_of_lt (Nat.sInf_le (s := S) ⟨hp, hx⟩) hn
  have pos : 0 < nextPrime x := h.1.pos
  dsimp only
  rw [rev_small pos lt]
  exact ⟨pos, lt, h.1, rfl⟩

/-- Positive nonprime values below n are uniquely recoverable from
their rank modulo the period. -/
lemma rank_decoder (n : ℕ) :
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let L := R (n-1)
    ∃ g : ZMod L → ℕ, ∀ x : ℕ, 0 < x → x < n → ¬ x.Prime → g ↑(R x) = x := by
  classical
  intro R L
  let P := fun (r : ZMod L) (x : ℕ) => 0 < x ∧ x < n ∧ ¬ x.Prime ∧ (↑(R x) : ZMod L) = r
  let g := fun r => if h : ∃ x, P r x then h.choose else 0
  refine ⟨g, ?_⟩
  intro x hx hxn hxp
  have h : ∃ y, P ↑(R x) y := ⟨x, hx, hxn, hxp, rfl⟩
  have hg : P ↑(R x) (g ↑(R x)) := by
    unfold g
    rw [dif_pos h]
    exact h.choose_spec
  generalize g ↑(R x) = y at hg ⊢
  obtain ⟨hy, hyn, hyp, hr⟩ := hg
  have he : R y = R x := cast_injective (rank_pos hy) (rank_mono (by omega : y ≤ n-1))
    (rank_pos hx) (rank_mono (by omega : x ≤ n-1)) hr
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact ((rank_lt hlt hxp).ne he).elim
  · exact heq
  exact ((rank_lt hgt hyp).ne he.symm).elim

/-- If the window is never reached at prime inputs, all values stay
below the base, and each prime input after 3 sees a nonprime. -/
lemma confined {n : ℕ} (hn : 2 < n) (hnp : ¬n.Prime) (hpred : ¬(n-1).Prime)
    (miss : ∀ j : ℕ, (j+2).Prime → ∃ p : ℕ, p.Prime ∧ p < n ∧ b n j < p) :
    ∀ j : ℕ, 0 < b n j ∧ b n j < n ∧ (3 ≤ j → (j+2).Prime → ¬(b n j).Prime) := by
  intro j
  induction j with
  | zero => change 0 < 1 ∧ 1 < n ∧ _; exact ⟨by omega, by omega, by omega⟩
  | succ j ih =>
    rw [b]
    by_cases hp : (j+2).Prime
    · rw [if_pos hp]
      have a := prime_step (miss j hp)
      refine ⟨a.1, a.2.1, ?_⟩
      intro hj hprime
      have h1 := hp.eq_two_or_odd
      have h2 := hprime.eq_two_or_odd
      omega
    rw [if_neg hp]
    have a := composite_step hn hnp hpred ih.1 ih.2.1
    exact ⟨a.1, a.2.1, fun _ _ => a.2.2.1⟩


/-- Weight of all surviving words. The input to the sum is one word, not an
occurrence, so overlapping intervals of prime indices do not cause multiplicity. -/
lemma weighted_words {A S : Type} [Fintype A] (f : S → A → S)
    (V : S → ℕ) (M C : ℕ)
    (contract : ∀ s, M * (∑ u, V (f s u)) ≤ C * V s)
    (k : ℕ) (s : S) :
    M ^ k * (∑ w : Fin k → A, V ((List.ofFn w).foldl f s)) ≤ C ^ k * V s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => A)), Fintype.sum_prod_type]
    simp only [show ∀ (u : A) (w : Fin k → A),
        Fin.consEquiv (n := k) (fun _ => A) (u,w) = Fin.cons u w from fun _ _ => rfl,
      List.ofFn_cons, List.foldl_cons]
    rw [pow_succ' M, mul_assoc, Finset.mul_sum (s := univ) (a := M ^ k)]
    calc
      _ ≤ M * ∑ u, C ^ k * V (f s u) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun u _ => ih (f s u))
      _ = C ^ k * (M * ∑ u, V (f s u)) := by rw [← mul_sum, mul_left_comm]
      _ ≤ C ^ k * (C * V s) := Nat.mul_le_mul_left _ (contract s)
      _ = _ := by rw [pow_succ, mul_assoc]

/-- A union over all initial phases, with an arbitrary starting phase for each word. -/
lemma support_bound {A T : Type} [Fintype A] [Fintype T]
    (f : Option T → A → Option T) (V : Option T → ℕ) (M : ℕ)
    (absorb : ∀ u, f none u = none) (dead : V none = 0)
    (pos : ∀ t, 1 ≤ V (some t)) (cap : ∀ t, V (some t) ≤ M)
    (drift : ∀ t, (∑ u, V (f (some t) u)) + 1 ≤ Fintype.card A * V (some t))
    {k : ℕ} (W : Finset (Fin k → A))
    (survives : ∀ w ∈ W, ∃ t r, (List.ofFn w).foldl f (some t) = some r) :
    M ^ k * W.card ≤ Fintype.card T * M * (M * Fintype.card A - 1) ^ k := by
  classical
  let C := M * Fintype.card A - 1
  have contract (s : Option T) : M * (∑ u, V (f s u)) ≤ C * V s := by
    cases s with
    | none => simp [absorb, dead]
    | some t =>
      have h := Nat.mul_le_mul_left M (drift t)
      rw [mul_add, mul_one, ← mul_assoc] at h
      dsimp [C]
      rw [Nat.sub_mul, one_mul]
      exact Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left (cap t) _) h)
  let weight := fun (w : Fin k → A) (t : T) => V ((List.ofFn w).foldl f (some t))
  have covered : W.card ≤ ∑ w : Fin k → A, ∑ t, weight w t := by
    calc
      W.card = ∑ _w ∈ W, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ W, ∑ t, weight w t := by
        apply sum_le_sum
        intro w hw
        obtain ⟨t,r,hr⟩ := survives w hw
        have h : 1 ≤ weight w t := by unfold weight; rw [hr]; exact pos r
        exact h.trans (single_le_sum (f := weight w) (fun _ _ => Nat.zero_le _) (mem_univ t))
      _ ≤ _ := sum_le_sum_of_subset (subset_univ W)
  calc
    _ ≤ M ^ k * ∑ w : Fin k → A, ∑ t, weight w t := Nat.mul_le_mul_left _ covered
    _ = ∑ t : T, M ^ k * ∑ w, weight w t := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _t : T, C ^ k * M := by
      apply sum_le_sum
      intro t _
      exact (weighted_words f V M C contract k (some t)).trans (Nat.mul_le_mul_left _ (cap t))
    _ = _ := by simp [C]; ring

/-- Local inequalities for the finite table of nonprime ranks below n.
A crossing has weight zero. All other entries use only the next one-digit prime.
For each base the weight search has a polynomial bound on every coordinate. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ n.Prime → ¬ (n-1).Prime →
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let L := R (n-1)
    ∀ [NeZero L] (g : ZMod L → ℕ),
    (∀ x : ℕ, 0 < x → x < n → ¬ x.Prime → g ↑(R x) = x) →
    ∃ V : ZMod L → ℕ, (∀ t, 1 ≤ V t ∧ V t ≤ (L+1)^4) ∧
      ∀ t : ZMod L,
      (∑ u : (ZMod L)ˣ,
        let p := nextPrime (g ((u : ZMod L) - t))
        if p < n then V ((u : ZMod L) + 1 - ↑(R p)) else 0) + 1 ≤
        Fintype.card (ZMod L)ˣ * V t

/-- A lower bound on support only. For fixed L the required fraction of all
k-letter words tends to zero exponentially as k grows. Intervals may overlap. -/
def H2 : Prop :=
  ∀ L : ℕ, ∀ [NeZero L],
    let M := (L+1)^4
    ∃ k : ℕ, ∃ W : Finset (Fin k → (ZMod L)ˣ),
      L * M * (M * Fintype.card (ZMod L)ˣ - 1) ^ k < M ^ k * W.card ∧
      ∀ w ∈ W, ∃ a l : ℕ, 3 ≤ a ∧
        (((List.range' a l).filter fun j => decide (j+2).Prime).map
          fun j => (↑(j+2 : ℕ) : ZMod L)) =
          (List.ofFn w).map (fun u : (ZMod L)ˣ => (u : ZMod L))

lemma composite_visit (weights : H1) (patterns : H2) (n : ℕ) (hn : 2 < n)
    (hnp : ¬n.Prime) (hpred : ¬(n-1).Prime) :
    ∃ j : ℕ, (j+2).Prime ∧ ∀ p : ℕ, p.Prime → p < n → p ≤ b n j := by
  by_contra hfail
  have miss : ∀ j : ℕ, (j+2).Prime → ∃ p : ℕ, p.Prime ∧ p < n ∧ b n j < p := by
    intro j hj
    by_contra! h
    exact hfail ⟨j, hj, h⟩
  have bound := confined hn hnp hpred miss
  let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
  let L := R (n-1)
  have hL : 0 < L := rank_pos (by omega : 0 < n-1)
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨g, hg⟩ := rank_decoder n
  let T := fun j : ℕ => (↑(j+2 : ℕ) : ZMod L) - ↑(R (b n j))
  let f : Option (ZMod L) → ZMod L → Option (ZMod L) :=
    fun state u => state.bind fun t =>
      if nextPrime (g (u-t)) < n then some (u+1-↑(R (nextPrime (g (u-t))))) else none
  have stay (j : ℕ) (hj : ¬(j+2).Prime) : T (j+1) = T j := by
    have hs : (↑(R (b n (j+1))) : ZMod L) = ↑(R (b n j)) + 1 := by
      rw [b, if_neg hj]
      exact (composite_step hn hnp hpred (bound j).1 (bound j).2.1).2.2.2
    unfold T
    rw [hs, show j+1+2 = j+2+1 by omega, Nat.cast_succ]
    abel
  have step (j : ℕ) (hj : 3 ≤ j) (hp : (j+2).Prime) :
      f (some (T j)) (↑(j+2 : ℕ)) = some (T (j+1)) := by
    have hex : g (↑(j+2 : ℕ) - T j) = b n j := by
      unfold T
      rw [sub_sub_cancel]
      exact hg _ (bound j).1 (bound j).2.1 ((bound j).2.2 hj hp)

    have hy := prime_step (miss j hp)
    have hlt : nextPrime (b n j) < n := hy.2.2.2 ▸ hy.2.1
    have he : b n (j+1) = nextPrime (b n j) := by
      rw [b, if_pos hp]
      exact hy.2.2.2
    simp only [f, Option.bind_some, hex, if_pos hlt]
    unfold T
    rw [he, show j+1+2 = j+2+1 by omega]
    simp only [Nat.cast_add, Nat.cast_one]
  obtain ⟨V, hV, hd⟩ := weights n hn hnp hpred g hg
  obtain ⟨k,W,hbig,realized⟩ := patterns L
  let F : Option (ZMod L) → (ZMod L)ˣ → Option (ZMod L) :=
    fun s u => f s (u : ZMod L)
  let Z : Option (ZMod L) → ℕ := fun s => s.elim 0 V
  have drift (t : ZMod L) :
      (∑ u, Z (F (some t) u)) + 1 ≤ Fintype.card (ZMod L)ˣ * Z (some t) := by
    refine le_trans (le_of_eq ?_) (hd t)
    congr 1
    apply sum_congr rfl
    intro u _
    simp only [Z, F, f, Option.bind_some]
    split <;> rfl
  have survive (w : Fin k → (ZMod L)ˣ) (hw : w ∈ W) :
      ∃ t r, (List.ofFn w).foldl F (some t) = some r := by
    obtain ⟨a,l,ha,he⟩ := realized w hw
    have h := read_block T f stay step a l ha
    rw [he, List.foldl_map (f := fun u : (ZMod L)ˣ => (u : ZMod L))] at h
    exact ⟨T a, T (a+l), h⟩
  have small := support_bound F Z ((L+1)^4) (fun _ => rfl) rfl
    (fun t => (hV t).1) (fun t => (hV t).2) drift W survive
  rw [ZMod.card] at small
  exact hbig.not_ge small

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327701.main := by
  intro weights patterns n hn
  constructor
  · intro maximum
    by_cases two : n = 2
    · exact Or.inl (by omega)
    have gt : 2 < n := by omega
    by_contra h
    have none (w : ∃ i, n ≤ b n i) : False := by
      obtain ⟨i, hi⟩ := w
      have bound := maximum.2 (show b n i ∈ Set.range (b n) from ⟨i, rfl⟩)
      omega
    by_cases hp : n.Prime
    · exact none (prime_base_escape n hp gt)
    have hpred : ¬ (n-1).Prime := by
      intro hq
      rcases hq.eq_two_or_odd with htwo | ho
      · have e : n = 3 := by omega
        exact hp (by rw [e]; decide)
      · exact h (.inr ⟨hq, Nat.odd_iff.mpr ho⟩)
    obtain ⟨j, hj, hw⟩ := composite_visit weights patterns n gt hp hpred
    exact none (window_escape gt hp hj hw)
  · rintro (one | ⟨prime, odd⟩)
    · have e : n = 2 := by omega
      subst n
      exact binary_max
    · have e : n - 1 + 1 = n := by omega
      simpa only [e] using prime_predecessor_max (n - 1) prime odd

end OMA.R_oeis_a327701_R2
