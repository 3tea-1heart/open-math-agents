import OMAReductions.R_oeis_a377027_R1

/-!
# OEIS A377027. Small recurring labels and the visit distribution
-- Source: https://oeis.org/A377027
-- Credit: @lindsaya
Adapted from the local A377027 3D argument with Claude and Codex.
-/
namespace OMA.R_oeis_a377027_R1_H1_R2
open OMA.S_oeis_a377027 Finset

/-- If ones end, none of the next four labels recurs indefinitely. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∃ B, ∀ n, B < n → a n ≠ 1) →
    ∀ m, 2 ≤ m → m ≤ 5 → ∃ B, ∀ n, B < n → a n ≠ m

/-- If ones end, for some fixed threshold K the number of labels seen
at least K times divided by N gets arbitrarily small along a subsequence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∃ B, ∀ n, B < n → a n ≠ 1) →
    ∃ K : ℕ, 2 ≤ K ∧ ∀ c B : ℕ, ∃ N ≥ B,
      c * #{x ∈ (Icc 1 N).image a | K ≤ count a N x} < N



/-!
# A377027: the two-prime potential inequality

Let `(padicValNat 2 x + padicValNat 3 x) = v₂(x) + v₃(x)`. Unconditionally,

  N ≤ D(N) + ∑_{x seen by N} (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) + ∑_{forced resets i ≤ N} (padicValNat 2 (attempted product at i) + padicValNat 3 (attempted product at i)),

where `D(N)` is the number of distinct values among the first `N` terms.
Two ingredients: a telescoping of `g` along the sequence, in which a repeat of
rank `k` gains exactly `(padicValNat 2 k + padicValNat 3 k)`; and the amortised bound `∑_{k ≤ c} (padicValNat 2 k + padicValNat 3 k) ≥ c - 1`.

By Claude; the v₂ version is due to Codex. Helper lemmas in the first section
are copied from the merged reductions oeis-a377027.R2 and oeis-a377027.R1.H1.R1
(complete proofs, no reduction hypothesis).
-/

open OMA.S_oeis_a377027 Finset

namespace A377027TwoPrime


/-! ## Helper lemmas copied from reductions R2 and R1.H1.R1 -/

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

variable {a : ℕ → ℕ} {i j k v N M : ℕ}

theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

theorem first_distinct (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ri : count a i (a i) = 1) (rj : count a j (a j) = 1)
    (e : a i = a j) : i = j :=
  rk_unique hi hj e (ri.trans rj.symm)

theorem rk_bounded (hk : 1 ≤ k) (h : k ≤ count a N v) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = k := by
  obtain ⟨i, ⟨hi, hiv⟩, r⟩ := count_reaches hk ⟨N, h⟩
  have e : a i = v := hiv
  have hi' : 1 ≤ i := hi
  have lt : i ≤ N := by
    by_contra! hn
    have h' := count_mono (a := a) (v := v) (show N ≤ i-1 by omega)
    have q := rk_step a hi'
    rw [e] at q
    omega
  exact ⟨i, mem_Icc.mpr ⟨hi', lt⟩, e, by rw [e, r]⟩

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

theorem makes_repeat (ha : IsA377027 a) (hi : 1 ≤ i) (r : count a i (a i) = 1) :
    2 ≤ count a (i+1) (a (i+1)) := by
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have l := rk_lt (a := a) hp (show a i < i+1 by omega) ((rules ha hi).1 r).symm
  have h := count_pos (a := a) hp
  omega

theorem product_of_new (ha : IsA377027 a) (hi : 1 ≤ i)
    (r : count a (i+1) (a (i+1)) = 1) :
    2 ≤ count a i (a i) ∧ count a i (a i) * a i ≤ i ∧
      a (i+1) = count a i (a i) * a i := by
  have l : 2 ≤ count a i (a i) := by
    have h := count_pos (a := a) hi
    by_contra! hl
    have := makes_repeat ha hi (by omega)
    omega
  have b : count a i (a i) * a i ≤ i := by
    by_contra! hb
    have e := ha.1.trans ((rules ha hi).2.2 l hb).symm
    have s := rk_lt le_rfl (by omega : 1 < i+1) e
    have := count_pos (a := a) (by decide : 1 ≤ 1)
    omega
  exact ⟨l, b, (rules ha hi).2.1 l b⟩

theorem two_visits {a : ℕ → ℕ} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (he : a i = a j) :
    2 ≤ count a j (a j) := by
  have hs : ({i, j} : Finset ℕ) ⊆
      (Finset.Icc 1 j).filter (fun t => a t = a j) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hij.le⟩, he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  simpa [count, hij.ne] using Finset.card_le_card hs

/-! ## New lemmas: spacing of ones -/


/-! ## The potential argument -/


theorem seen_succ (a : ℕ → ℕ) (N : ℕ) : ((Icc 1 (N+1)).image a) = insert (a (N+1)) (((Icc 1 N).image a)) := by

  have hI : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hI, image_insert]

theorem mem_seen_iff (a : ℕ → ℕ) (N v : ℕ) : v ∈ ((Icc 1 N).image a) ↔ 0 < count a N v := by
  unfold count
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact ⟨i, mem_filter.mpr ⟨hi, e⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i, h1, h2⟩



/-! ## The two-prime weight -/


theorem g_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : (padicValNat 2 (x*y) + padicValNat 3 (x*y)) = (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 y + padicValNat 3 y) := by
  rw [padicValNat.mul hx hy, padicValNat.mul hx hy]
  omega

theorem g_one : (padicValNat 2 1 + padicValNat 3 1) = 0 := by simp

theorem e_le (k : ℕ) (hk : k ≠ 0) :
    (if 2 ∣ k then 1 else 0) + (if 4 ∣ k then 1 else 0) +
      (if 3 ∣ k then 1 else 0) ≤ (padicValNat 2 k + padicValNat 3 k) := by
  have a1 : 2 ∣ k → 1 ≤ padicValNat 2 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by rw [pow_one]; exact h)
  have a2 : 4 ∣ k → 2 ≤ padicValNat 2 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by
      rw [show (2:ℕ)^2 = 4 by norm_num]; exact h)
  have a3 : 3 ∣ k → 1 ≤ padicValNat 3 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by rw [pow_one]; exact h)
  split_ifs <;> omega

theorem floors_le (c : ℕ) : c/2 + c/4 + c/3 ≤ ∑ k ∈ Icc 1 c, (padicValNat 2 k + padicValNat 3 k) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ c + 1)]
    have h := e_le (c+1) (by omega)
    simp only [Nat.succ_div]
    omega

/-- Amortised gain: the ranks `1..c` of one label carry weight at least `c - 1`. -/
theorem amort (c : ℕ) : c ≤ 1 + ∑ k ∈ Icc 1 c, (padicValNat 2 k + padicValNat 3 k) := by
  have := floors_le c
  omega

/-! ## Telescoping -/

theorem step (ha : IsA377027 a) (n : ℕ) :
    (padicValNat 2 (count a (n+1) (a (n+1))) + padicValNat 3 (count a (n+1) (a (n+1)))) + ∑ x ∈ ((Icc 1 n).image a), (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 (a (n+1)) + padicValNat 3 (a (n+1))) ≤
      ∑ x ∈ ((Icc 1 (n+1)).image a), (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 (a (n+2)) + padicValNat 3 (a (n+2))) +
        (if (2 ≤ count a (n+1) (a (n+1)) ∧ (n+1) < count a (n+1) (a (n+1)) * a (n+1)) then (padicValNat 2 (count a (n+1) (a (n+1)) * a (n+1)) + padicValNat 3 (count a (n+1) (a (n+1)) * a (n+1))) else 0) := by
  have hc : count a (n+1) (a (n+1)) = count a n (a (n+1)) + 1 := by
    simpa using count_succ a n (a (n+1))
  have hr := rules ha (show 1 ≤ n+1 by omega)
  have hpos := (term_bounds ha (n+1) (by omega)).1
  rw [show a (n+1+1) = a (n+2) from rfl] at hr
  by_cases hm : a (n+1) ∈ ((Icc 1 n).image a)
  · have hk : 2 ≤ count a (n+1) (a (n+1)) := by
      have := (mem_seen_iff a n _).mp hm
      omega
    have hmul := g_mul (x := count a (n+1) (a (n+1))) (y := a (n+1)) (by omega) (by omega)
    rw [seen_succ, insert_eq_of_mem hm]
    by_cases hreset : n+1 < count a (n+1) (a (n+1)) * a (n+1)
    · rw [if_pos ⟨hk, hreset⟩, hr.2.2 hk hreset, g_one]
      omega
    · rw [if_neg (fun h => hreset h.2), hr.2.1 hk (by omega)]
      omega
  · have h1 : count a (n+1) (a (n+1)) = 1 := by
      have : ¬ 0 < count a n (a (n+1)) := fun h => hm ((mem_seen_iff a n _).mpr h)
      omega
    rw [if_neg (fun h => by have := h.1; omega), seen_succ, sum_insert hm, h1, g_one]
    omega

theorem telescope (ha : IsA377027 a) (N : ℕ) :
    ∑ i ∈ Icc 1 N, (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) ≤
      ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
        ∑ i ∈ Icc 1 N, (if (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) then (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      show N + 1 + 1 = N + 2 from rfl]
    have := step ha N
    omega

/-! ## Grouping positions by label -/

theorem rank_image (a : ℕ → ℕ) (N x : ℕ) :
    ((Icc 1 N).filter (fun i => a i = x)).image (fun i => count a i (a i)) =
      Icc 1 (count a N x) := by
  ext k
  simp only [mem_image, mem_filter, mem_Icc]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, e⟩, rfl⟩
    refine ⟨count_pos h1, ?_⟩
    rw [e]
    exact count_mono h2
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, e, r⟩ := rk_bounded h1 h2
    exact ⟨i, ⟨mem_Icc.mp hi, e⟩, r⟩

theorem label_sum (a : ℕ → ℕ) (N x : ℕ) :
    ∑ i ∈ (Icc 1 N).filter (fun i => a i = x), (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) =
      ∑ k ∈ Icc 1 (count a N x), (padicValNat 2 k + padicValNat 3 k) := by
  rw [← rank_image a N x, sum_image]
  intro i hi j hj h
  obtain ⟨hi1, hie⟩ := mem_filter.mp (mem_coe.mp hi)
  obtain ⟨hj1, hje⟩ := mem_filter.mp (mem_coe.mp hj)
  exact rk_unique (mem_Icc.mp hi1).1 (mem_Icc.mp hj1).1 (hie.trans hje.symm) h

theorem amortised (a : ℕ → ℕ) (N : ℕ) :
    N ≤ #(((Icc 1 N).image a)) + ∑ i ∈ Icc 1 N, (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) := by
  have hN : N = ∑ x ∈ ((Icc 1 N).image a), count a N x := by
    have h := card_eq_sum_card_image a (Icc 1 N)
    rw [Nat.card_Icc] at h
    simpa [count] using h
  have hS : ∑ i ∈ Icc 1 N, (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) =
      ∑ x ∈ ((Icc 1 N).image a), ∑ i ∈ (Icc 1 N).filter (fun i => a i = x), (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) :=
    (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem a hi) _).symm
  have hle : ∑ x ∈ ((Icc 1 N).image a), count a N x ≤
      ∑ x ∈ ((Icc 1 N).image a), (1 + ∑ i ∈ (Icc 1 N).filter (fun i => a i = x), (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i)))) := by
    apply sum_le_sum
    intro x _
    rw [label_sum]
    exact amort _
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← hS] at hle
  omega

theorem main (ha : IsA377027 a) (N : ℕ) :
    N ≤ #(((Icc 1 N).image a)) + ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
      ∑ i ∈ Icc 1 N, (if (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) then (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)) else 0) := by
  have h1 := amortised a N
  have h2 := telescope ha N
  omega

end A377027TwoPrime

/-- Two-prime potential inequality, unconditional, with an explicit reset charge. -/
theorem a377027_two_prime_potential (a : ℕ → ℕ) (ha : IsA377027 a) (N : ℕ) :
    N ≤ ((Icc 1 N).image a).card +
        ∑ x ∈ (Icc 1 N).image a, (padicValNat 2 x + padicValNat 3 x) +
        (padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
        ∑ i ∈ Icc 1 N,
          (if 2 ≤ count a i (a i) ∧ i < count a i (a i) * a i then
            padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)
           else 0) :=
  A377027TwoPrime.main ha N

/-- If no forced reset occurs at a position beyond `T`, the reset charge is a
constant depending only on the first `T` terms. -/
theorem a377027_two_prime_potential_cutoff (a : ℕ → ℕ) (ha : IsA377027 a) (T N : ℕ)
    (safe : ∀ i : ℕ, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i ≤ i) :
    N ≤ ((Icc 1 N).image a).card +
        ∑ x ∈ (Icc 1 N).image a, (padicValNat 2 x + padicValNat 3 x) +
        (padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
        ∑ i ∈ Icc 1 T,
          (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)) := by
  have h := a377027_two_prime_potential a ha N
  have hle : ∑ i ∈ Icc 1 N,
      (if 2 ≤ count a i (a i) ∧ i < count a i (a i) * a i then
        padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)
       else 0) ≤
      ∑ i ∈ Icc 1 T,
        (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)) := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Icc.mp h1).1, ?_⟩
    by_contra hT
    have := safe i (by omega) h2
    omega
  omega

/-! # The 83/432 bound

`83 * N ≤ 432 * D(N) + 108 * (endpoint weight + reset charge)`, via Codex's
overlap identity for the truncated weight `(v₂ + v₃) - 3`. -/

namespace A377027Density

theorem dvd_iff (p : ℕ) [Fact p.Prime] {x : ℕ} (hx : x ≠ 0) (n d : ℕ) (hd : p ^ n = d) :
    n ≤ padicValNat p x ↔ d ∣ x := by
  subst hd
  exact (padicValNat_dvd_iff_le hx).symm

/-- Exact overlap identity, as stated by Codex. -/
theorem overlap_eq {x : ℕ} (hx : x ≠ 0) :
    padicValNat 2 x + padicValNat 3 x - 3 =
      (padicValNat 2 x - 3) + (padicValNat 3 x - 3) +
      (if 24 ∣ x then 1 else 0) + (if 36 ∣ x then 1 else 0) + (if 54 ∣ x then 1 else 0) := by
  have h8 := dvd_iff 2 hx 3 8 (by norm_num)
  have h4 := dvd_iff 2 hx 2 4 (by norm_num)
  have h2 := dvd_iff 2 hx 1 2 (by norm_num)
  have h3 := dvd_iff 3 hx 1 3 (by norm_num)
  have h9 := dvd_iff 3 hx 2 9 (by norm_num)
  have h27 := dvd_iff 3 hx 3 27 (by norm_num)
  split_ifs <;> omega

theorem overlap {x : ℕ} (hx : x ≠ 0) :
    padicValNat 2 x + padicValNat 3 x - 3 ≤
      (padicValNat 2 x - 3) + (padicValNat 3 x - 3) +
      (if 24 ∣ x then 1 else 0) + (if 36 ∣ x then 1 else 0) + (if 54 ∣ x then 1 else 0) :=
  le_of_eq (overlap_eq hx)

theorem sum_val_factorial (p : ℕ) [Fact p.Prime] (M : ℕ) :
    ∑ y ∈ Icc 1 M, padicValNat p y = padicValNat p M.factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero M)]
    omega

theorem sum_val_le (p : ℕ) [Fact p.Prime] (M : ℕ) :
    (p - 1) * ∑ y ∈ Icc 1 M, padicValNat p y ≤ M := by
  rw [sum_val_factorial, sub_one_mul_padicValNat_factorial]
  omega

/-- Truncated valuations reindex to multiples of `p ^ m`. -/
theorem trunc_sum (p m : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    ∑ x ∈ Icc 1 N, (padicValNat p x - m) = ∑ y ∈ Icc 1 (N / p^m), padicValNat p y := by
  have hpos : 0 < p ^ m := Nat.pow_pos hp.out.pos
  have hinj : ∀ y ∈ Icc 1 (N / p^m), ∀ y' ∈ Icc 1 (N / p^m),
      p^m * y = p^m * y' → y = y' := fun y _ y' _ h => Nat.eq_of_mul_eq_mul_left hpos h
  have hsub : (Icc 1 (N / p^m)).image (fun y => p^m * y) ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hy
    refine mem_Icc.mpr ⟨Nat.mul_pos hpos (by omega), ?_⟩
    calc p^m * y ≤ p^m * (N / p^m) := Nat.mul_le_mul_left _ h2
      _ ≤ N := Nat.mul_div_le N (p^m)
  rw [← sum_subset hsub, sum_image hinj]
  · apply sum_congr rfl
    intro y hy
    have hy0 : y ≠ 0 := by have := (mem_Icc.mp hy).1; omega
    rw [padicValNat.mul (by omega) hy0, padicValNat.prime_pow]
    omega
  · intro x hx hnot
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    by_contra hne
    have hm : m ≤ padicValNat p x := by omega
    obtain ⟨y, rfl⟩ := (padicValNat_dvd_iff_le (by omega : x ≠ 0)).mpr hm
    apply hnot
    refine mem_image.mpr ⟨y, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos y with rfl | h
      · simp at h1
      · exact h
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact h2)

theorem card_dvd (d N : ℕ) : ∑ x ∈ Icc 1 N, (if d ∣ x then 1 else 0) = N / d := by
  rw [← card_filter]
  have : Icc 1 N = Ioc 0 N := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [this]
  exact Nat.Ioc_filter_dvd_card_eq_div N d

/-- `108 * ∑_{x ≤ N} (w x - 3) ≤ 25 * N`. -/
theorem trunc_weight (N : ℕ) :
    108 * ∑ x ∈ Icc 1 N, (padicValNat 2 x + padicValNat 3 x - 3) ≤ 25 * N := by
  have h : ∑ x ∈ Icc 1 N, (padicValNat 2 x + padicValNat 3 x - 3) ≤
      ∑ x ∈ Icc 1 N, ((padicValNat 2 x - 3) + (padicValNat 3 x - 3) +
      (if 24 ∣ x then 1 else 0) + (if 36 ∣ x then 1 else 0) + (if 54 ∣ x then 1 else 0)) :=
    sum_le_sum fun x hx => overlap (by have := (mem_Icc.mp hx).1; omega)
  simp only [sum_add_distrib, card_dvd] at h
  rw [trunc_sum 2 3, trunc_sum 3 3] at h
  have a2 := sum_val_le 2 (N / 2^3)
  have a3 := sum_val_le 3 (N / 3^3)
  omega

theorem seen_sub {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) : ((Icc 1 N).image a) ⊆ Icc 1 N := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  obtain ⟨h1, h2⟩ := mem_Icc.mp hn
  obtain ⟨hp, hl, _⟩ := A377027TwoPrime.term_bounds ha n h1
  exact mem_Icc.mpr ⟨hp, by omega⟩

theorem seen_weight {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    108 * ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x) ≤
      324 * #(((Icc 1 N).image a)) + 25 * N := by
  have h1 : ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x) ≤
      ∑ x ∈ ((Icc 1 N).image a), (3 + (padicValNat 2 x + padicValNat 3 x - 3)) :=
    sum_le_sum fun x _ => by omega
  have hc : ∑ x ∈ ((Icc 1 N).image a), (3 + (padicValNat 2 x + padicValNat 3 x - 3)) =
      3 * #(((Icc 1 N).image a)) +
        ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x - 3) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul]; omega
  rw [hc] at h1
  have h2 : ∑ x ∈ ((Icc 1 N).image a), (padicValNat 2 x + padicValNat 3 x - 3) ≤
      ∑ x ∈ Icc 1 N, (padicValNat 2 x + padicValNat 3 x - 3) :=
    sum_le_sum_of_subset (seen_sub ha N)
  have h3 := trunc_weight N
  omega

/-- `v₂ x + v₃ x ≤ log₂ x`. -/
theorem weight_le_log {x : ℕ} (hx : x ≠ 0) :
    padicValNat 2 x + padicValNat 3 x ≤ Nat.log 2 x := by
  have hd : 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow _ _ (by norm_num)) pow_padicValNat_dvd pow_padicValNat_dvd
  have h1 : 2 ^ padicValNat 2 x * 2 ^ padicValNat 3 x ≤ x :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _))
      (Nat.le_of_dvd (by omega) hd)
  rw [← pow_add] at h1
  exact Nat.le_log_of_pow_le (by norm_num) h1

end A377027Density

/-- Codex's overlap identity for the truncated two-prime weight. -/
theorem a377027_overlap_identity (x : ℕ) (hx : x ≠ 0) :
    padicValNat 2 x + padicValNat 3 x - 3 =
      (padicValNat 2 x - 3) + (padicValNat 3 x - 3) +
      (if 24 ∣ x then 1 else 0) + (if 36 ∣ x then 1 else 0) + (if 54 ∣ x then 1 else 0) :=
  A377027Density.overlap_eq hx

/-- `108 * ∑_{x=1..N} ((v₂ x + v₃ x) - 3) ≤ 25 * N`. -/
theorem a377027_truncated_weight_sum (N : ℕ) :
    108 * ∑ x ∈ Icc 1 N, (padicValNat 2 x + padicValNat 3 x - 3) ≤ 25 * N :=
  A377027Density.trunc_weight N

/-- Unconditional: `83 N ≤ 432 D(N) + 108 (endpoint weight + reset charge)`. -/
theorem a377027_distinct_83_432 (a : ℕ → ℕ) (ha : IsA377027 a) (N : ℕ) :
    83 * N ≤ 432 * ((Icc 1 N).image a).card +
      108 * ((padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
        ∑ i ∈ Icc 1 N,
          (if 2 ≤ count a i (a i) ∧ i < count a i (a i) * a i then
            padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)
           else 0)) := by
  have h1 := a377027_two_prime_potential a ha N
  have h2 := A377027Density.seen_weight ha N

  omega

/-- Cutoff version: no forced reset beyond `T`. -/
theorem a377027_distinct_83_432_cutoff (a : ℕ → ℕ) (ha : IsA377027 a) (T N : ℕ)
    (safe : ∀ i : ℕ, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i ≤ i) :
    83 * N ≤ 432 * ((Icc 1 N).image a).card +
      108 * ((padicValNat 2 (a (N+1)) + padicValNat 3 (a (N+1))) +
        ∑ i ∈ Icc 1 T,
          (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i))) := by
  have h1 := a377027_two_prime_potential_cutoff a ha T N safe
  have h2 := A377027Density.seen_weight ha N

  omega

/-- Under a last reset: `83 N ≤ 432 D(N) + 108 log₂(N+1) + C` with `C` independent of `N`.
Hence `liminf D(N)/N ≥ 83/432`. -/
theorem a377027_distinct_83_432_log (a : ℕ → ℕ) (ha : IsA377027 a) (T : ℕ)
    (safe : ∀ i : ℕ, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i ≤ i) :
    ∃ C : ℕ, ∀ N : ℕ,
      83 * N ≤ 432 * ((Icc 1 N).image a).card + 108 * Nat.log 2 (N+1) + C := by
  refine ⟨108 * ∑ i ∈ Icc 1 T,
    (padicValNat 2 (count a i (a i) * a i) + padicValNat 3 (count a i (a i) * a i)), ?_⟩
  intro N
  have h1 := a377027_distinct_83_432_cutoff a ha T N safe
  obtain ⟨hp, hl, _⟩ := A377027TwoPrime.term_bounds ha (N+1) (by omega)
  have h2 := A377027Density.weight_le_log (x := a (N+1)) (by omega)
  have h3 : Nat.log 2 (a (N+1)) ≤ Nat.log 2 (N+1) := Nat.log_mono_right hl
  omega




/-!
# A377027: pairwise collision bound

Audit and formalization (by Claude) of an argument proposed by Codex.
Under a product cutoff `T` (every attempted product above `T` succeeds), two
distinct labels `u`, `v` cannot both be frequent: common multiples of both
receive arrivals from `u`, from `v`, and then from `w/2, w/3, …`.
The lemmas `rank` and `send` follow the merged reduction oeis-a377027.R1.H2.R2
(credit @MonMothma1ABY); the helper lemmas are copied from reduction R2.
All are complete proofs; no reduction hypothesis is used.
-/

open OMA.S_oeis_a377027 Finset

namespace A377027Collision

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

variable {a : ℕ → ℕ} {T N u v w k n : ℕ}

lemma rank (hk : 1 ≤ k) (h : k ≤ count a N u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ count a i u = k := by
  induction N with
  | zero => simp [count] at h; omega
  | succ N ih =>
    by_cases hN : k ≤ count a N u
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hN
      exact ⟨i, hi, by omega, h1, h2⟩
    have hs := count_succ a N u
    by_cases e : a (N+1) = u
    · rw [if_pos e] at hs
      exact ⟨N+1, by omega, le_rfl, e, by omega⟩
    · rw [if_neg e] at hs
      omega

/-- A proper divisor `u` of `w` with enough visits sends one arrival to `w`. -/
lemma send (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hw : T < w) (hu : u < w) (hd : u ∣ w) (hr : w ≤ count a n u * u) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = u ∧ a (i+1) = w := by
  obtain ⟨k, rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hu
  rw [mul_comm u k] at hr hw ⊢
  obtain ⟨i, hi, hiN, he, hc⟩ := rank (by omega : 1 ≤ k)
    (Nat.le_of_mul_le_mul_right hr hp)
  have hi' : count a i (a i) = k := by rw [he, hc]
  have hi'' := hs i hi (by omega) (by rwa [hi', he])
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, hi', he] at ht
  rw [hi', he] at hi''
  exact ⟨i, hi, hiN, he, ht hk (by omega)⟩

/-- Distinct sources give distinct arrivals. -/
lemma arrivals (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hw : T < w) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < w ∧ x ∣ w ∧ w ≤ count a n x * x) :
    #S ≤ count a (n+1) w := by
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  obtain ⟨hlt, hd, hr⟩ := hS x (mem_coe.mp hx)
  obtain ⟨i, hi, hiN, he, he'⟩ := send ha hs hw hlt hd hr
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, he'⟩, by simpa⟩

/-- Step 1: a common multiple above the cutoff is visited twice. -/
theorem two_arrivals (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (hL : Nat.lcm u v ∣ w) (h2 : 2 * Nat.lcm u v ≤ w) (hT : T < w)
    (hMu : w ≤ u * count a N u) (hMv : w ≤ v * count a N v) :
    2 ≤ count a (N+1) w := by
  have hLpos : 0 < Nat.lcm u v := Nat.lcm_pos (by omega) (by omega)
  have hLu : u ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_left u v)
  have hLv : v ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_right u v)
  have hc : #({u, v} : Finset ℕ) = 2 := card_pair hne
  rw [← hc]
  apply arrivals ha hs hT
  intro x hx
  rcases mem_insert.mp hx with h | h
  · rw [h]
    exact ⟨by omega, (Nat.dvd_lcm_left u v).trans hL, by rw [Nat.mul_comm]; exact hMu⟩
  · rw [mem_singleton.mp h]
    exact ⟨by omega, (Nat.dvd_lcm_right u v).trans hL, by rw [Nat.mul_comm]; exact hMv⟩

/-- Step 2, induction: multiples of `B * (r+1)!` below both budgets are
visited `r+2` times by position `N+r+1`. -/
lemma multi (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    {B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (hBu : 2 * u ≤ B) (hBv : 2 * v ≤ B) (hTB : T < B) (du : u ∣ B) (dv : v ∣ B)
    (r : ℕ) : ∀ w, 0 < w → B * (r+1).factorial ∣ w →
      w ≤ u * count a N u → w ≤ v * count a N v → r + 2 ≤ count a (N+r+1) w := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro w hw hd hMu hMv
  have hBw : B ∣ w := (dvd_mul_right B _).trans hd
  have hBle : B ≤ w := Nat.le_of_dvd hw hBw
  have key : ∀ t, t < r → (t+2) ∣ w ∧ B ∣ w/(t+2) ∧ 0 < w/(t+2) ∧
      t + 2 ≤ count a (N+t+1) (w/(t+2)) := by
    intro t ht
    have dj : (t+2) * (B * (t+1).factorial) ∣ w := by
      have e : (t+2) * (B * (t+1).factorial) = B * (t+2).factorial := by
        rw [Nat.factorial_succ (t+1)]; ring
      rw [e]
      exact (Nat.mul_dvd_mul_left B (Nat.factorial_dvd_factorial (by omega))).trans hd
    have hj : (t+2) ∣ w := (dvd_mul_right _ _).trans dj
    have hjd : B * (t+1).factorial ∣ w/(t+2) := Nat.dvd_div_of_mul_dvd dj
    have hp : 0 < w/(t+2) := Nat.div_pos (Nat.le_of_dvd hw hj) (by omega)
    have hle : w/(t+2) ≤ w := Nat.div_le_self _ _
    exact ⟨hj, (dvd_mul_right B _).trans hjd, hp,
      ih t ht _ hp hjd (hle.trans hMu) (hle.trans hMv)⟩
  let g : ℕ → ℕ := fun t => w/(t+2)
  have hinj : Set.InjOn g ↑(range r) := by
    intro s hs' t ht' he
    have hs'' := key s (mem_range.mp (mem_coe.mp hs'))
    have ht'' := key t (mem_range.mp (mem_coe.mp ht'))
    have es := Nat.mul_div_cancel' hs''.1
    have et := Nat.mul_div_cancel' ht''.1
    change w/(s+2) = w/(t+2) at he
    rw [he] at es
    have := Nat.eq_of_mul_eq_mul_right ht''.2.2.1 (es.trans et.symm)
    omega
  have hbig : ∀ x ∈ (range r).image g, B ≤ x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have h := key t (mem_range.mp ht)
    exact Nat.le_of_dvd h.2.2.1 h.2.1
  have hcard : #(insert u (insert v ((range r).image g))) = r + 2 := by
    have hu' : u ∉ insert v ((range r).image g) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hne h
      · have := hbig u h; omega
    have hv' : v ∉ (range r).image g := by
      intro h; have := hbig v h; omega
    rw [card_insert_of_notMem hu', card_insert_of_notMem hv',
      card_image_of_injOn hinj, card_range]
  rw [← hcard]
  apply arrivals ha hs (by omega : T < w)
  intro x hx
  rcases mem_insert.mp hx with h | hx
  · rw [h]
    refine ⟨by omega, du.trans hBw, ?_⟩
    calc w ≤ u * count a N u := hMu
      _ = count a N u * u := Nat.mul_comm _ _
      _ ≤ count a (N+r) u * u := Nat.mul_le_mul_right _ (count_mono (by omega))
  rcases mem_insert.mp hx with h | hx
  · rw [h]
    refine ⟨by omega, dv.trans hBw, ?_⟩
    calc w ≤ v * count a N v := hMv
      _ = count a N v * v := Nat.mul_comm _ _
      _ ≤ count a (N+r) v * v := Nat.mul_le_mul_right _ (count_mono (by omega))
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have h := key t (mem_range.mp ht)
    have htr := mem_range.mp ht
    refine ⟨Nat.div_lt_self hw (by omega), Nat.div_dvd_of_dvd h.1, ?_⟩
    calc w = (t+2) * (w/(t+2)) := (Nat.mul_div_cancel' h.1).symm
      _ ≤ count a (N+t+1) (w/(t+2)) * (w/(t+2)) := Nat.mul_le_mul_right _ h.2.2.2
      _ ≤ count a (N+r) (w/(t+2)) * (w/(t+2)) :=
          Nat.mul_le_mul_right _ (count_mono (by omega))

/-- Step 2 with an abstract spacing `B`. -/
theorem core (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    {B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (hBu : 2 * u ≤ B) (hBv : 2 * v ≤ B) (hTB : T < B) (du : u ∣ B) (dv : v ∣ B)
    (hk : 2 ≤ k) :
    k * min (u * count a N u) (v * count a N v) + 1 ≤
      N + k + k * (B * (k-1).factorial) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  rw [show r + 2 - 1 = r + 1 from rfl]
  have hMu := min_le_left (u * count a N u) (v * count a N v)
  have hMv := min_le_right (u * count a N u) (v * count a N v)
  generalize min (u * count a N u) (v * count a N v) = M at hMu hMv ⊢
  have hF := Nat.factorial_pos (r+1)
  obtain ⟨G, hGe⟩ : ∃ G, G = B * (r+1).factorial := ⟨_, rfl⟩
  have hBG : B ≤ G := by rw [hGe]; exact Nat.le_mul_of_pos_right B hF
  have hd0 : ∀ q, B * (r+1).factorial ∣ q * G := fun q => by
    rw [← hGe]; exact dvd_mul_left _ _
  rw [← hGe]
  have hG : 0 < G := by omega
  have hlt : M < M/G*G + G := Nat.lt_div_mul_add hG
  by_cases hp : 0 < M/G*G
  · have hle : M/G*G ≤ M := Nat.div_mul_le_self M G
    have hc := multi ha hs hu hv hne hBu hBv hTB du dv r _ hp (hd0 _)
      (hle.trans hMu) (hle.trans hMv)
    obtain ⟨i, hi, hiN, he, hec⟩ := rank (by omega : 1 ≤ r + 2) hc
    have hGle : G ≤ M/G*G := Nat.le_of_dvd hp (dvd_mul_left G _)
    have hmul : M/G*G ≤ (r+2) * (M/G*G) := Nat.le_mul_of_pos_left _ (by omega)
    have hprod := hs i hi (by rw [he, hec]; omega) (by rw [he, hec]; omega)
    rw [he, hec] at hprod
    have h3 := Nat.mul_le_mul_left (r+2) (show M + 1 ≤ M/G*G + G by omega)
    rw [Nat.mul_add, Nat.mul_add] at h3
    omega
  · have h3 := Nat.mul_le_mul_left (r+2) (show M + 1 ≤ G by omega)
    rw [Nat.mul_add] at h3
    omega

end A377027Collision

/-- Codex's exact statement. -/
theorem a377027_pairwise_collision
    (a : ℕ → ℕ) (ha : IsA377027 a)
    (T N u v k : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hne : u ≠ v) (hk : 2 ≤ k)
    (safe : ∀ i : ℕ, 1 ≤ i → 2 ≤ count a i (a i) →
      T < count a i (a i) * a i → count a i (a i) * a i ≤ i) :
    k * min (u * count a N u) (v * count a N v) ≤
      N + k + k * ((T + 2) * Nat.lcm u v * Nat.factorial (k - 1)) := by
  have hLpos : 0 < Nat.lcm u v := Nat.lcm_pos (by omega) (by omega)
  have hLu : u ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_left u v)
  have hLv : v ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_right u v)
  have h1 : (T + 2) * 1 ≤ (T + 2) * Nat.lcm u v := Nat.mul_le_mul_left _ hLpos
  have h2 : 2 * Nat.lcm u v ≤ (T + 2) * Nat.lcm u v := Nat.mul_le_mul_right _ (by omega)
  have := A377027Collision.core (N := N) ha safe (B := (T + 2) * Nat.lcm u v) hu hv hne
    (by omega) (by omega) (by omega)
    ((Nat.dvd_lcm_left u v).trans (dvd_mul_left _ _))
    ((Nat.dvd_lcm_right u v).trans (dvd_mul_left _ _)) hk
  omega

/-- Step 1 as a standalone statement. -/
theorem a377027_two_arrivals
    (a : ℕ → ℕ) (ha : IsA377027 a)
    (T N u v w : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (safe : ∀ i : ℕ, 1 ≤ i → 2 ≤ count a i (a i) →
      T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (hL : Nat.lcm u v ∣ w) (h2 : 2 * Nat.lcm u v ≤ w) (hT : T < w)
    (hM : w ≤ min (u * count a N u) (v * count a N v)) :
    2 ≤ count a (N + 1) w :=
  A377027Collision.two_arrivals ha safe hu hv hne hL h2 hT
    (hM.trans (min_le_left _ _)) (hM.trans (min_le_right _ _))



open Finset
namespace A377027Smooth

lemma card_multiples (N x : ℕ) : #{n ∈ Icc 1 N | x ∣ n} = N / x := by
  have h : Icc 1 N = Ioc 0 N := by
    ext a
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div N x

open Classical in
theorem bad_count (K m0 N : ℕ) (hm0 : 1 ≤ m0) :
    m0 * #{n ∈ Icc 1 N | ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0)} ≤ K * N := by
  set S := {n ∈ Icc 1 N | ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0)} with hS
  set F := (range K).filter Nat.Prime with hF
  have hsub : S ⊆ F.biUnion (fun p => {n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n}) := by
    intro n hn
    rw [hS, mem_filter] at hn
    obtain ⟨hnI, hneg⟩ := hn
    by_contra hcon
    apply hneg
    intro p hp hpK j hj
    by_contra hgt
    apply hcon
    have hjge : Nat.log p m0 + 1 ≤ j := by
      by_contra hlt
      have hjle : j ≤ Nat.log p m0 := by omega
      have h1 : p ^ j ≤ p ^ Nat.log p m0 := Nat.pow_le_pow_right hp.pos hjle
      have h2 : p ^ Nat.log p m0 ≤ m0 := Nat.pow_log_le_self p (by omega)
      exact hgt (h1.trans h2)
    refine mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · rw [hF, mem_filter, mem_range]
      exact ⟨hpK, hp⟩
    · exact mem_filter.mpr ⟨hnI, (pow_dvd_pow p hjge).trans hj⟩
  have h1 : #S ≤ #F * (N / m0) := by
    calc #S ≤ #(F.biUnion (fun p => {n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n})) :=
          card_le_card hsub
      _ ≤ ∑ p ∈ F, #{n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n} := card_biUnion_le
      _ = ∑ p ∈ F, N / p ^ (Nat.log p m0 + 1) := by simp only [card_multiples]
      _ ≤ ∑ _p ∈ F, N / m0 := by
          apply sum_le_sum
          intro p hp
          rw [hF, mem_filter] at hp
          have hlt : m0 < p ^ (Nat.log p m0 + 1) := Nat.lt_pow_succ_log_self hp.2.one_lt m0
          exact Nat.div_le_div_left hlt.le (by omega)
      _ = #F * (N / m0) := by rw [sum_const, smul_eq_mul]
  have h2 : #F ≤ K := by
    have := card_filter_le (range K) Nat.Prime
    rw [card_range] at this
    exact this
  calc m0 * #S ≤ m0 * (K * (N / m0)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ h2))
    _ = K * (m0 * (N / m0)) := by ring
    _ ≤ K * N := Nat.mul_le_mul_left _ (Nat.mul_div_le N m0)

theorem smooth_dvd_le (K m0 d n : ℕ) (hm0 : 1 ≤ m0) (hn : 1 ≤ n) (hd : d ∣ n)
    (hs : ∀ p, p.Prime → p ∣ d → p < K)
    (hg : ∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0) : d ≤ m0 ^ K := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd
    omega
  have hsub : d.primeFactors ⊆ range K := by
    intro p hp
    exact mem_range.mpr
      (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    rw [← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hd0).symm
  have hcard : #d.primeFactors ≤ K := by
    have := card_le_card hsub
    rwa [card_range] at this
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hprod
    _ ≤ m0 ^ #d.primeFactors := by
        apply Finset.prod_le_pow_card
        intro p hp
        exact hg p (Nat.prime_of_mem_primeFactors hp)
          (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) _
          ((Nat.ordProj_dvd d p).trans hd)
    _ ≤ m0 ^ K := Nat.pow_le_pow_right hm0 hcard

lemma pow_aux (m : ℕ) : 2000 * m + 1 ≤ 2 ^ m + 40000 := by
  rcases Nat.lt_or_ge m 20 with h | h
  · have : 0 ≤ 2 ^ m := Nat.zero_le _
    linarith
  · have key : ∀ k, 20 ≤ k → 2000 * k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        linarith
    linarith [key m h]

theorem log_small (N : ℕ) : 2000 * Nat.log 2 (N + 1) ≤ N + 40000 := by
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)
  have h2 := pow_aux (Nat.log 2 (N + 1))
  simp only [Nat.succ_eq_add_one] at h
  linarith

theorem cover_count (E G : Finset ℕ) (N : ℕ) (hG : G ⊆ Icc 1 N)
    (hcov : ∀ y ∈ G, ∃ x ∈ E, x ∣ y) : #G ≤ ∑ x ∈ E, N / x := by
  have hsub : G ⊆ E.biUnion (fun x => {n ∈ Icc 1 N | x ∣ n}) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hcov y hy
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hG hy, hxy⟩⟩
  calc #G ≤ #(E.biUnion (fun x => {n ∈ Icc 1 N | x ∣ n})) := card_le_card hsub
    _ ≤ ∑ x ∈ E, #{n ∈ Icc 1 N | x ∣ n} := card_biUnion_le
    _ = ∑ x ∈ E, N / x := by simp only [card_multiples]

theorem disjoint_multiples (E : Finset ℕ) (z : ℕ → ℕ) (Q : ℕ)
    (_hz : ∀ x ∈ E, 1 ≤ z x)
    (hdis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ m, 1 ≤ m → m ≤ Q → z x ∣ m → ¬ z y ∣ m) :
    ∑ x ∈ E, Q / z x ≤ Q := by
  have hdisj : ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      Disjoint {n ∈ Icc 1 Q | z x ∣ n} {n ∈ Icc 1 Q | z y ∣ n} := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro m hm hm'
    simp only [mem_filter, mem_Icc] at hm hm'
    exact hdis x hx y hy hxy m hm.1.1 hm.1.2 hm.2 hm'.2
  calc ∑ x ∈ E, Q / z x = ∑ x ∈ E, #{n ∈ Icc 1 Q | z x ∣ n} := by
        simp only [card_multiples]
    _ = #(E.biUnion fun x => {n ∈ Icc 1 Q | z x ∣ n}) :=
        (card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)).symm
    _ ≤ #(Icc 1 Q) := by
        apply card_le_card
        intro m hm
        obtain ⟨x, _, h⟩ := mem_biUnion.mp hm
        exact (mem_filter.mp h).1
    _ = Q := by simp

end A377027Smooth




/-!
# A377027 component 3D: ancestry, safety without ones, uniform lifetime, bounded divisor
Helper lemmas copied from route1/A377027_rough_deadlock.lean.
-/

open OMA.S_oeis_a377027 Finset

namespace A377027Anc

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

variable {a : ℕ → ℕ} {i j k v N M : ℕ}

theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

theorem first_distinct (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ri : count a i (a i) = 1) (rj : count a j (a j) = 1)
    (e : a i = a j) : i = j :=
  rk_unique hi hj e (ri.trans rj.symm)

theorem rk_bounded (hk : 1 ≤ k) (h : k ≤ count a N v) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = k := by
  obtain ⟨i, ⟨hi, hiv⟩, r⟩ := count_reaches hk ⟨N, h⟩
  have e : a i = v := hiv
  have hi' : 1 ≤ i := hi
  have lt : i ≤ N := by
    by_contra! hn
    have h' := count_mono (a := a) (v := v) (show N ≤ i-1 by omega)
    have q := rk_step a hi'
    rw [e] at q
    omega
  exact ⟨i, mem_Icc.mpr ⟨hi', lt⟩, e, by rw [e, r]⟩

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

theorem makes_repeat (ha : IsA377027 a) (hi : 1 ≤ i) (r : count a i (a i) = 1) :
    2 ≤ count a (i+1) (a (i+1)) := by
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have l := rk_lt (a := a) hp (show a i < i+1 by omega) ((rules ha hi).1 r).symm
  have h := count_pos (a := a) hp
  omega

theorem product_of_new (ha : IsA377027 a) (hi : 1 ≤ i)
    (r : count a (i+1) (a (i+1)) = 1) :
    2 ≤ count a i (a i) ∧ count a i (a i) * a i ≤ i ∧
      a (i+1) = count a i (a i) * a i := by
  have l : 2 ≤ count a i (a i) := by
    have h := count_pos (a := a) hi
    by_contra! hl
    have := makes_repeat ha hi (by omega)
    omega
  have b : count a i (a i) * a i ≤ i := by
    by_contra! hb
    have e := ha.1.trans ((rules ha hi).2.2 l hb).symm
    have s := rk_lt le_rfl (by omega : 1 < i+1) e
    have := count_pos (a := a) (by decide : 1 ≤ 1)
    omega
  exact ⟨l, b, (rules ha hi).2.1 l b⟩

theorem two_visits {a : ℕ → ℕ} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (he : a i = a j) :
    2 ≤ count a j (a j) := by
  have hs : ({i, j} : Finset ℕ) ⊆
      (Finset.Icc 1 j).filter (fun t => a t = a j) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hij.le⟩, he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  simpa [count, hij.ne] using Finset.card_le_card hs

theorem count_eq_of_none {x n v : ℕ} (hx : x ≤ n)
    (h : ∀ z, x < z → z ≤ n → a z ≠ v) : count a n v = count a x v := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, e⟩
    refine ⟨⟨h1, ?_⟩, e⟩
    by_contra hz
    exact h z (by omega) h2 e
  · rintro ⟨⟨h1, h2⟩, e⟩
    exact ⟨⟨h1, by omega⟩, e⟩

/-! ## Component 3D lemmas -/

theorem safe_of_no_ones (ha : IsA377027 a) (B1 : ℕ) (h : ∀ n, B1 < n → a n ≠ 1) :
    (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → B1 * B1 < count a i (a i) * a i → count a i (a i) * a i ≤ i) ∧
    (∀ i, B1 < i → 2 ≤ count a i (a i) → count a i (a i) * a i ≤ i) := by
  have key : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → i < count a i (a i) * a i → i + 1 ≤ B1 := by
    intro i hi h2 hlt
    by_contra hc
    exact h (i+1) (by omega) ((rules ha hi).2.2 h2 hlt)
  refine ⟨?_, ?_⟩
  · intro i hi h2 hB
    by_contra hc
    have hk := key i hi h2 (by omega)
    have h1 := count_le a i (a i)
    have h3 := (term_bounds ha i hi).2.1
    have h4 : count a i (a i) * a i ≤ i * i := Nat.mul_le_mul h1 h3
    have h5 : i * i ≤ B1 * B1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro i hi h2
    by_contra hc
    have hk := key i (by omega) h2 (by omega)
    omega

theorem ancestry (ha : IsA377027 a) (K N : ℕ) (_hK : 2 ≤ K) :
    ∀ n, 1 ≤ n → n ≤ N →
      (∀ p, p.Prime → p ∣ a n → p < K) ∨
      ∃ d k x, a n = d * (k * x) ∧ (∀ p, p.Prime → p ∣ d → p < K) ∧ K ≤ k ∧
        k ≤ count a N x ∧ 1 ≤ x ∧ 1 ≤ d := by
  have one_ok : ∀ p : ℕ, p.Prime → p ∣ 1 → p < K := by
    intro p hp hd
    have := hp.two_le
    have := Nat.le_of_dvd one_pos hd
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hnN
  by_cases h1 : n = 1
  · left
    rw [h1, ha.1]
    exact one_ok
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  have hr := rules ha hi
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have hk := count_pos (a := a) hi
  by_cases k1 : count a i (a i) = 1
  · rw [hr.1 k1]
    exact ih (a i) (by omega) hp (by omega)
  by_cases kp : count a i (a i) * a i ≤ i
  · rw [hr.2.1 (by omega) kp]
    have hkN : count a i (a i) ≤ count a N (a i) := count_mono (by omega)
    by_cases hKk : K ≤ count a i (a i)
    · right
      exact ⟨1, count a i (a i), a i, (Nat.one_mul _).symm, one_ok, hKk, hkN, hp, le_rfl⟩
    · have hsmall : ∀ p : ℕ, p.Prime → p ∣ count a i (a i) → p < K := by
        intro p _ hd
        have := Nat.le_of_dvd hk hd
        omega
      rcases ih i (by omega) hi (by omega) with hx | ⟨d, k, x, e, hd, hKk', hkc, hx1, hd1⟩
      · left
        intro p hpp hdv
        rcases (Nat.Prime.dvd_mul hpp).mp hdv with h | h
        · exact hsmall p hpp h
        · exact hx p hpp h
      · right
        refine ⟨count a i (a i) * d, k, x, ?_, ?_, hKk', hkc, hx1, Nat.mul_pos hk hd1⟩
        · rw [Nat.mul_assoc, ← e]
        · intro p hpp hdv
          rcases (Nat.Prime.dvd_mul hpp).mp hdv with h | h
          · exact hsmall p hpp h
          · exact hd p hpp h
  · left
    rw [hr.2.2 (by omega) (by omega)]
    exact one_ok

theorem uniform_lifetime (b : ℕ) (hfin : ∀ m, 1 ≤ m → m ≤ b → ∃ B, ∀ n, B < n → a n ≠ m) :
    ∃ Bm, 1 ≤ Bm ∧ ∀ d, 1 ≤ d → d ≤ b → ∀ N, count a N d ≤ Bm := by
  have key : ∃ B, ∀ d, 1 ≤ d → d ≤ b → ∀ n, B < n → a n ≠ d := by
    induction b with
    | zero => exact ⟨0, fun d h1 h2 => by exfalso; omega⟩
    | succ b ih =>
      obtain ⟨B, hB⟩ := ih (fun m hm hu => hfin m hm (by omega))
      obtain ⟨B', hB'⟩ := hfin (b+1) (by omega) (by omega)
      refine ⟨max B B', fun d h1 h2 n hn => ?_⟩
      have m1 := le_max_left B B'
      have m2 := le_max_right B B'
      by_cases hd : d ≤ b
      · exact hB d h1 hd n (by omega)
      · have hdb : d = b + 1 := by omega
        rw [hdb]
        exact hB' n (by omega)
  obtain ⟨B, hB⟩ := key
  refine ⟨B + 1, by omega, fun d h1 h2 N => ?_⟩
  by_cases hN : B ≤ N
  · rw [count_eq_of_none hN (fun z hz _ => hB d h1 h2 z hz)]
    have := count_le a B d
    omega
  · have := count_le a N d
    omega

theorem bounded_divisor (ha : IsA377027 a) (b Bm : ℕ) (hb : 1 ≤ b)
    (hBm : ∀ d, 1 ≤ d → d ≤ b → ∀ N, count a N d ≤ Bm) :
    ∀ n, 1 ≤ n → b < a n → ∃ s, b < s ∧ s ≤ b * Bm ∧ s ∣ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hbn
  by_cases h1 : n = 1
  · rw [h1, ha.1] at hbn
    omega
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  have hr := rules ha hi
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have hk := count_pos (a := a) hi
  by_cases k1 : count a i (a i) = 1
  · rw [hr.1 k1] at hbn ⊢
    exact ih (a i) (by omega) hp hbn
  by_cases kp : count a i (a i) * a i ≤ i
  · have e := hr.2.1 (by omega) kp
    rw [e] at hbn ⊢
    by_cases hx : b < a i
    · obtain ⟨s, s1, s2, s3⟩ := ih i (by omega) hi hx
      exact ⟨s, s1, s2, Dvd.dvd.mul_left s3 _⟩
    · refine ⟨_, hbn, ?_, dvd_rfl⟩
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (hBm (a i) hp (by omega) i)
  · rw [hr.2.2 (by omega) (by omega)] at hbn
    omega

end A377027Anc







/-!
# A377027, component 3D: every fixed visit count is forced

If every fixed positive integer occurs only finitely often, then for every `K ≥ 2` a positive
proportion of `N` distinct labels have occurred at least `K` times by position `N`.
Paper proof by Codex (A377027-3D-proof.md); audit and formalisation by Claude.
-/

open OMA.S_oeis_a377027 Finset

namespace A377027C3D

theorem div_scale (Q' Q R z : ℕ) (hz : 1 ≤ z) (h : Q' < R * (Q + 1)) :
    Q' / z ≤ R * (Q / z) + R := by
  have h1 : Q < z * (Q / z + 1) := Nat.lt_mul_div_succ Q (by omega)
  have h2 : R * (Q + 1) ≤ R * (z * (Q / z + 1)) := Nat.mul_le_mul_left R (by omega)
  have h3 : R * (z * (Q / z + 1)) = (R * (Q / z) + R) * z := by ring
  have h4 : (R * (Q / z) + R) * z < (R * (Q / z) + R + 1) * z :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h5 : Q' / z < R * (Q / z) + R + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < z)).mpr (by omega)
  omega

theorem main {a : ℕ → ℕ} (ha : IsA377027 a)
    (hfin : ∀ m, 1 ≤ m → m ≤ 5 → ∃ B, ∀ n, B < n → a n ≠ m) (K : ℕ) (hK : 2 ≤ K) :
    ∃ c N0 : ℕ, 0 < c ∧ ∀ N, N0 ≤ N →
      N ≤ c * #{x ∈ (Icc 1 N).image a | K ≤ count a N x} := by
  classical
  obtain ⟨B1, hB1⟩ := hfin 1 le_rfl (by omega)
  obtain ⟨safeC, safeD⟩ := A377027Anc.safe_of_no_ones ha B1 hB1
  obtain ⟨C0, hC0⟩ := a377027_distinct_83_432_log a ha B1 safeD
  obtain ⟨Bm, hBm1, hBm⟩ := A377027Anc.uniform_lifetime 5 hfin
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = 100 * K := ⟨_, rfl⟩
  have hm0pos : 1 ≤ m0 := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = m0 ^ K := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = 200 * M := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = B1 * B1 := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = k * ((T + 2) * (k - 1).factorial) := ⟨_, rfl⟩
  have hF0pos : 0 < F0 := by
    rw [hF0]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  obtain ⟨H, hH⟩ : ∃ H, H = 5 * Bm := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * F0 * (H * H) := ⟨_, rfl⟩
  have hRpos : 0 < R := by
    rw [hR]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  refine ⟨300 * R, 4320000 + 2000 * C0 + 100 * M + 100 * (M * H) + 2 * k + 1, by omega, ?_⟩
  intro N hN
  -- density of distinct labels
  have hD : 19 * N ≤ 100 * #((Icc 1 N).image a) := by
    have h1 := hC0 N
    have h2 := A377027Smooth.log_small N
    omega
  -- labels in the image are in [1, N]
  have himg : ∀ y ∈ (Icc 1 N).image a, ∃ n, 1 ≤ n ∧ n ≤ N ∧ a n = y ∧ 1 ≤ y ∧ y ≤ N := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    have := A377027Anc.term_bounds ha n hn1
    exact ⟨n, hn1, hn2, rfl, by omega, by omega⟩
  -- bad integers
  obtain ⟨BadS, hBadS, hBadmem⟩ : ∃ S : Finset ℕ, m0 * #S ≤ K * N ∧
      ∀ n, n ∈ Icc 1 N → ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0) → n ∈ S :=
    ⟨_, A377027Smooth.bad_count K m0 N hm0pos, fun n hn hg => mem_filter.mpr ⟨hn, hg⟩⟩
  have hbad : 100 * #BadS ≤ N := by
    have h1 : K * (100 * #BadS) ≤ K * N := by
      have : K * (100 * #BadS) = m0 * #BadS := by rw [hm0]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- good seen labels
  obtain ⟨G, hG⟩ : ∃ G, G = ((Icc 1 N).image a).filter (fun y =>
      (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ y → p ^ j ≤ m0) ∧ N < 100 * y) := ⟨_, rfl⟩
  have hGcard : #((Icc 1 N).image a) ≤ #G + #BadS + N / 100 := by
    have hsub : (Icc 1 N).image a ⊆ (G ∪ BadS) ∪ Icc 1 (N / 100) := by
      intro y hy
      obtain ⟨n, hn1, hn2, rfl, hy1, hy2⟩ := himg y hy
      by_cases hg : ∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ a n → p ^ j ≤ m0
      · by_cases hl : N < 100 * a n
        · exact mem_union_left _ (mem_union_left _ (by rw [hG]; exact mem_filter.mpr ⟨hy, hg, hl⟩))
        · exact mem_union_right _ (mem_Icc.mpr ⟨hy1, by omega⟩)
      · exact mem_union_left _ (mem_union_right _ (hBadmem _ (mem_Icc.mpr ⟨hy1, hy2⟩) hg))
    have h1 := card_le_card hsub
    have h2 := card_union_le (G ∪ BadS) (Icc 1 (N / 100))
    have h3 := card_union_le G BadS
    have h4 : #(Icc 1 (N / 100)) = N / 100 := by simp
    omega
  -- the covering set
  obtain ⟨E, hE⟩ : ∃ E, E = ((Icc 1 N).image a).filter (fun x =>
      K ≤ count a N x ∧ N < 100 * (M * (x * count a N x))) := ⟨_, rfl⟩
  have hGsub : G ⊆ Icc 1 N := by
    intro y hy
    rw [hG] at hy
    obtain ⟨n, hn1, hn2, rfl, hy1, hy2⟩ := himg y (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨hy1, hy2⟩
  have hcov : ∀ y ∈ G, ∃ x ∈ E, x ∣ y := by
    intro y hy
    rw [hG] at hy
    obtain ⟨hyi, hg, hl⟩ := mem_filter.mp hy
    obtain ⟨n, hn1, hn2, rfl, hy1, hy2⟩ := himg y hyi
    rcases A377027Anc.ancestry ha K N hK n hn1 hn2 with hs | ⟨d, k', x, e, hd, hKk, hkc, hx1, hd1⟩
    · have := A377027Smooth.smooth_dvd_le K m0 (a n) (a n) hm0pos hy1 dvd_rfl hs hg
      omega
    · have hdd : d ∣ a n := ⟨k' * x, e⟩
      have hdM : d ≤ M := by
        rw [hM]; exact A377027Smooth.smooth_dvd_le K m0 d (a n) hm0pos hy1 hdd hd hg
      refine ⟨x, ?_, ⟨d * k', by rw [e]; ring⟩⟩
      rw [hE]
      refine mem_filter.mpr ⟨?_, by omega, ?_⟩
      · have hpos : 0 < count a N x := by omega
        obtain ⟨i, hi⟩ := card_pos.mp hpos
        obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
        exact mem_image.mpr ⟨i, hi1, hi2⟩
      · have h1 : k' * x ≤ x * count a N x := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left x hkc
        have h2 : d * (k' * x) ≤ M * (x * count a N x) := Nat.mul_le_mul hdM h1
        omega
  have hcover := A377027Smooth.cover_count E G N hGsub hcov
  -- the bounded divisor
  have hs : ∀ x ∈ E, ∃ s, 5 < s ∧ s ≤ H ∧ s ∣ x ∧ 1 ≤ x := by
    intro x hx
    rw [hE] at hx
    obtain ⟨hxi, hxK, hxl⟩ := mem_filter.mp hx
    obtain ⟨n, hn1, hn2, rfl, hx1, hx2⟩ := himg x hxi
    have hb : 5 < a n := by
      by_contra hcon
      have h1 := hBm (a n) hx1 (by omega) N
      have h2 : a n * count a N (a n) ≤ 5 * Bm := Nat.mul_le_mul (by omega) h1
      have h3 : M * (a n * count a N (a n)) ≤ M * H := Nat.mul_le_mul_left M (by omega)
      omega
    obtain ⟨s, hs1, hs2, hs3⟩ := A377027Anc.bounded_divisor ha 5 Bm (by norm_num) hBm n hn1 hb
    exact ⟨s, hs1, by omega, hs3, hx1⟩
  choose! s hs using hs
  have hxz : ∀ x ∈ E, s x * (x / s x) = x := fun x hx => Nat.mul_div_cancel' (hs x hx).2.2.1
  have hz : ∀ x ∈ E, 1 ≤ x / s x := by
    intro x hx
    have h1 := hxz x hx
    have h2 := (hs x hx).2.2.2
    by_contra hcon
    have : x / s x = 0 := Nat.lt_one_iff.mp (not_le.mp hcon)
    rw [this] at h1
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N / 6 / R := ⟨_, rfl⟩
  have hRQ : R * Q ≤ N / 6 := by
    rw [hQ, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  -- pairwise disjointness from the collision bound
  have hdis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ m, 1 ≤ m → m ≤ Q →
      x / s x ∣ m → ¬ y / s y ∣ m := by
    intro x hx y hy hne m hm1 hmQ hdx hdy
    have hx' := hx
    have hy' := hy
    rw [hE] at hx' hy'
    obtain ⟨-, -, hxl⟩ := mem_filter.mp hx'
    obtain ⟨-, -, hyl⟩ := mem_filter.mp hy'
    obtain ⟨hsx1, hsx2, hsx3, hx1⟩ := hs x hx
    obtain ⟨hsy1, hsy2, hsy3, hy1⟩ := hs y hy
    have hcol := a377027_pairwise_collision a ha T N x y k hx1 hy1 hne (by omega)
      (by rw [hT]; exact safeC)
    have hmin : N + 1 ≤ 100 * (M * min (x * count a N x) (y * count a N y)) := by
      rcases le_total (x * count a N x) (y * count a N y) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hkmin : k * min (x * count a N x) (y * count a N y) =
        2 * (100 * (M * min (x * count a N x) (y * count a N y))) := by rw [hk]; ring
    have hrw : k * ((T + 2) * Nat.lcm x y * (k - 1).factorial) = F0 * Nat.lcm x y := by
      rw [hF0]; ring
    rw [hkmin, hrw] at hcol
    have hlow : N < 2 * F0 * Nat.lcm x y := by
      have : 2 * F0 * Nat.lcm x y = 2 * (F0 * Nat.lcm x y) := by ring
      omega
    -- lcm divides s x * s y * m
    have hxd : x ∣ s x * s y * m := by
      obtain ⟨t, ht⟩ := hdx
      refine ⟨s y * t, ?_⟩
      have := hxz x hx
      calc s x * s y * m = s x * s y * (x / s x * t) := by rw [ht]
        _ = (s x * (x / s x)) * (s y * t) := by ring
        _ = x * (s y * t) := by rw [this]
    have hyd : y ∣ s x * s y * m := by
      obtain ⟨t, ht⟩ := hdy
      refine ⟨s x * t, ?_⟩
      have := hxz y hy
      calc s x * s y * m = s x * s y * (y / s y * t) := by rw [ht]
        _ = (s y * (y / s y)) * (s x * t) := by ring
        _ = y * (s x * t) := by rw [this]
    have hpos : 0 < s x * s y * m :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hle : Nat.lcm x y ≤ s x * s y * m := Nat.le_of_dvd hpos (Nat.lcm_dvd hxd hyd)
    have hle2 : s x * s y * m ≤ H * H * Q :=
      Nat.mul_le_mul (Nat.mul_le_mul hsx2 hsy2) hmQ
    have hle3 : 2 * F0 * Nat.lcm x y ≤ 2 * F0 * (H * H * Q) :=
      Nat.mul_le_mul_left _ (hle.trans hle2)
    have hle4 : 2 * F0 * (H * H * Q) = R * Q := by rw [hR]; ring
    have : N / 6 ≤ N := Nat.div_le_self _ _
    omega
  have hdisj := A377027Smooth.disjoint_multiples E (fun x => x / s x) Q hz hdis
  -- compare the two sums
  have hterm : ∀ x ∈ E, N / x ≤ R * (Q / (x / s x)) + R := by
    intro x hx
    obtain ⟨hsx1, hsx2, hsx3, hx1⟩ := hs x hx
    have hzx := hz x hx
    have h1 : 6 * (x / s x) ≤ x := by
      have h := hxz x hx
      have : 6 * (x / s x) ≤ s x * (x / s x) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : N / x ≤ N / (6 * (x / s x)) := Nat.div_le_div_left h1 (by omega)
    have h3 : N / 6 / (x / s x) = N / (6 * (x / s x)) := Nat.div_div_eq_div_mul _ _ _
    have h4 : N / 6 < R * (Q + 1) := by
      rw [hQ]; exact Nat.lt_mul_div_succ _ hRpos
    have h5 := div_scale (N / 6) Q R (x / s x) hzx h4
    omega
  have hsum : ∑ x ∈ E, N / x ≤ R * (∑ x ∈ E, Q / (x / s x)) + #E * R := by
    calc ∑ x ∈ E, N / x ≤ ∑ x ∈ E, (R * (Q / (x / s x)) + R) := sum_le_sum hterm
      _ = R * (∑ x ∈ E, Q / (x / s x)) + #E * R := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  have hsum2 : R * (∑ x ∈ E, Q / (x / s x)) ≤ R * Q := Nat.mul_le_mul_left R hdisj
  have hEle : #E ≤ #{x ∈ (Icc 1 N).image a | K ≤ count a N x} := by
    apply card_le_card
    intro x hx
    rw [hE] at hx
    obtain ⟨h1, h2, -⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h2⟩
  have hfinal : N ≤ 300 * (#E * R) := by
    generalize R * (∑ x ∈ E, Q / (x / s x)) = rs at *
    generalize R * Q = rq at *
    generalize #E * R = re at *
    omega
  calc N ≤ 300 * (#E * R) := hfinal
    _ = 300 * R * #E := by ring
    _ ≤ 300 * R * #{x ∈ (Icc 1 N).image a | K ≤ count a N x} := Nat.mul_le_mul_left _ hEle

end A377027C3D

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H1 := by
  intro h1 h2 a ha
  by_contra hf
  obtain ⟨B,hB⟩ := Set.Finite.bddAbove (Set.not_infinite.mp hf)
  have one : ∃ B, ∀ n, B < n → a n ≠ 1 := by
    refine ⟨B, ?_⟩
    intro n hn he
    exact (not_le.mpr hn) (hB (show n ∈ {i : ℕ | 1 ≤ i ∧ a i = 1} from ⟨by omega, he⟩))
  have fin : ∀ m, 1 ≤ m → m ≤ 5 → ∃ B, ∀ n, B < n → a n ≠ m := by
    intro m hm hu
    by_cases h : m = 1
    · subst m
      exact one
    exact h1 a ha one m (by omega) hu
  obtain ⟨K,hK,rare⟩ := h2 a ha one
  obtain ⟨c,N₀,_,many⟩ := A377027C3D.main ha fin K hK
  obtain ⟨N,hN,small⟩ := rare c N₀
  exact (not_lt.mpr (many N hN)) small

end OMA.R_oeis_a377027_R1_H1_R2
