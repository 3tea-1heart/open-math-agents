import OMAReductions.R_oeis_a261304_R1

-- Reduction oeis-a261304.R1.H2.R2
-- Credit: @kumagi
-- Source: https://oeis.org/A261304
-- See also the candidate in #193217 and the abstract exceptions in desk note #3203843.

/-!
# A single finite prime-residue test for a whole positive block

Use coordinates (C,x) where x is the current value and C = 4x + 4n + 3.
Compute r as the minimum of x and x mod p for primes p dividing C.
This skips precisely the initial unit decrements. The gcd at x-r accounts
for every tied prime, with multiplicity. Freeze if no positive landing
remains, including a jump that would consume the entire remaining value.

Each live iteration costs at least eight units of C. Thus testing one
iterate certifies the whole block in both directions. We remove the small
restarts separately. The remaining sufficient condition quantifies over all s ≥ 527, including
parameters that need not occur in the original sequence. It is open.
We certify the obstruction at 526 and an unbounded two-jump family above
the cutoff.
-/

namespace OMA.R_oeis_a261304_R1_H2_R2

open OMA.S_oeis_a261304 (a)
open OMA.R_oeis_a261304_R1
open Finset

lemma clock {c x : ℕ} (hc : 0 < c) :
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    r ≤ x ∧ (∀ i < r, Nat.gcd (x - i) c = 1) ∧
    (r < x → 1 < Nat.gcd (x - r) c) := by
  intro S r
  have hr : r ≤ x := min'_le S x (mem_insert_self ..)
  refine ⟨hr, ?_, ?_⟩
  · intro i hi
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hpc := hd.trans (Nat.gcd_dvd_right _ _)
    have hpx := hd.trans (Nat.gcd_dvd_left _ _)
    have hm : x % p = i % p := (Nat.modEq_iff_dvd' (hi.le.trans hr)).mpr hpx |>.symm
    have hpr : r ≤ x % p := min'_le S _ (mem_insert_of_mem
      (mem_image.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpc, hc.ne'⟩, rfl⟩))
    rw [hm] at hpr
    exact hi.not_ge (hpr.trans (Nat.mod_le _ _))
  · intro h
    have hm : r ∈ S := min'_mem _ _
    obtain ⟨p, hp, he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne)
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpx : p ∣ x - r := by rw [← he]; exact Nat.dvd_sub_mod _
    exact hprime.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hc)
      (Nat.dvd_gcd hpx hd))

lemma same_gcd (n : ℕ) :
    Nat.gcd (a n) (4 * a n + (4 * n + 3)) = Nat.gcd (a n) (4 * n + 3) := by
  exact Nat.dvd_antisymm (gcd_candidate _ _ _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (gcd_dvd_candidate _ _))

lemma run {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ a n)
    (hu : ∀ i < r, Nat.gcd (a n - i) (4 * a n + (4 * n + 3)) = 1) :
    ∀ i ≤ r, a (n + i) = a n - i ∧
      4 * a (n + i) + (4 * (n + i) + 3) = 4 * a n + (4 * n + 3) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨ha, hc⟩ := ih (by omega)
    have hp : 0 < a (n + i) := by omega
    have he := step (n + i) (by omega) hp
    have hg := hu i hi
    rw [← ha, ← hc, same_gcd] at hg
    rw [hg] at he
    rw [← Nat.add_assoc]
    constructor <;> omega

/-- Exact certification for any positive starting point. The strict horizon
inequality needs no bound on the number of unit steps skipped. -/
def H1 : Prop :=
  let T : ℕ × ℕ → ℕ × ℕ := fun z =>
    let c := z.1
    let x := z.2
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    let g := Nat.gcd (x - r) c
    if g < x - r then (c - 4 * (g - 1), x - r - g) else z
  ∀ k n B : ℕ, 1 ≤ n → 0 < a n → 4 * a n + (4 * n + 3) < B + 8 * k →
    (B ≤ (T^[k] (4 * a n + (4 * n + 3), a n)).1 ↔
      ∀ m, n ≤ m → (∀ i, n ≤ i → i ≤ m → 0 < a i) →
        B ≤ 4 * a m + (4 * m + 3))

theorem H1_holds : H1 := by
  unfold H1
  intro T k
  induction k with
  | zero =>
    intro n B hn hp hk
    change B ≤ 4 * a n + (4 * n + 3) ↔ _
    constructor
    · intro h; omega
    · exact fun h => h n le_rfl (fun i hi hi' => by rwa [show i = n by omega])
  | succ k ih =>
    intro n B hn hp hk
    let c := 4 * a n + (4 * n + 3)
    let S := insert (a n) (c.primeFactors.image fun p => a n % p)
    let r := S.min' (by exact ⟨a n, mem_insert_self ..⟩)
    let g := Nat.gcd (a n - r) c
    obtain ⟨hr, hu, hj⟩ := clock (x := a n) (show 0 < c by unfold c; omega)
    change r ≤ a n at hr
    change ∀ i < r, Nat.gcd (a n - i) c = 1 at hu
    change r < a n → 1 < g at hj
    have hrun := run hn hr hu
    obtain ⟨ha, hc⟩ := hrun r le_rfl
    change 4 * a (n + r) + (4 * (n + r) + 3) = c at hc
    have hg : Nat.gcd (a (n + r)) (4 * (n + r) + 3) = g := by
      rw [← same_gcd, hc, ha]
    have before (m : ℕ) (hm : n ≤ m) (hm' : m ≤ n + r) :
        a m = a n - (m - n) ∧ 4 * a m + (4 * m + 3) = c := by
      have h := hrun (m - n) (by omega)
      rwa [Nat.add_sub_of_le hm] at h
    change c < B + 8 * (k + 1) at hk
    change B ≤ (T^[k+1] (c, a n)).1 ↔ _
    by_cases live : g < a n - r
    · have hpos : 0 < a (n + r) := by omega
      have h3 := jump_ge_three (n + r) (hg.symm ▸ hj (by omega))
      rw [hg] at h3
      have hstep := step (n + r) (by omega) hpos
      have hc' := candidate_step (n + r) (by omega) hpos
      rw [hg, ha] at hstep
      rw [hg, hc] at hc'
      have hT : T (c, a n) = (4 * a (n + r + 1) + (4 * (n + r + 1) + 3), a (n + r + 1)) := by
        rw [hc', hstep]
        exact if_pos live
      have hnext := ih (n + r + 1) B (by omega) (by omega) (by omega)
      rw [Function.iterate_succ_apply, hT, hnext]
      constructor
      · intro h m hm hpos'
        by_cases hlate : n + r + 1 ≤ m
        · exact h m hlate (fun i hi => hpos' i (by omega))
        have hfirst := h (n + r + 1) le_rfl (fun i hi hi' => by
          rw [show i = n + r + 1 by omega]
          omega)
        rw [(before m hm (by omega)).2]
        omega
      · intro h m hm hpos'
        apply h m (by omega)
        intro i hi him
        by_cases hl : n + r + 1 ≤ i
        · exact hpos' i hl him
        rw [(before i hi (by omega)).1]
        omega
    · have hT : T (c, a n) = (c, a n) := if_neg live
      rw [Function.iterate_fixed hT]
      constructor
      · intro h m hm hpos'
        have hm' : m ≤ n + r := by
          by_contra! hl
          have hstep := step (n + r) (by omega) (hpos' _ (by omega) hl.le)
          rw [hg, ha] at hstep
          have := hpos' (n + r + 1) (by omega) hl
          omega
        rw [(before m hm hm').2]
        exact h
      · exact fun h => h n le_rfl (fun i hi hi' => by rwa [show i = n by omega])

/-- On a prime plateau we can certify every term, including the next zero,
without computing every earlier value of the recursive sequence. -/
lemma plateau (n x : ℕ) (hn : 1 ≤ n) (hx : a n = x)
    (hp : (4 * x + (4 * n + 3)).Prime) :
    ∀ m, n ≤ m → m ≤ n + x → a m = n + x - m := by
  have hu : ∀ i < x, Nat.gcd (a n - i) (4 * a n + (4 * n + 3)) = 1 := by
    intro i hi
    rw [hx]
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (x - i) _) with h | h
    · exact h
    · have he := Nat.gcd_le_left (4 * x + (4 * n + 3)) (by omega : 0 < x - i)
      omega
  intro m hl hh
  have h := (run hn hx.ge hu (m - n) (by omega)).1
  rw [Nat.add_sub_of_le hl, hx] at h
  omega

/-- There are exactly four eligible genuine restarts below the cutoff.
The only composite starting candidate here is 299, which drops to 251. -/
theorem small_restarts (s : ℕ) (hs : 1 ≤ s) (hz : a s = 0) (hl : s < 527) :
    (s = 2 ∨ s = 14 ∨ s = 62 ∨ s = 314) ∧
    ∀ m, s < m → 16 * s + 16 ≤ 4 * a m + (4 * m + 3) := by
  have p3 := plateau 3 11 (by decide) (by decide) (by norm_num)
  have p23 := plateau 23 39 (by decide) (by decide) (by norm_num)
  have z62 : a 62 = 0 := p23 62 (by decide) (by decide)
  have p63 := plateau 63 251 (by decide) (restart 62 (by decide) z62) (by norm_num)
  have z314 : a 314 = 0 := p63 314 (by decide) (by decide)
  have p315 := plateau 315 1259 (by decide) (restart 314 (by decide) z314) (by norm_num)
  have mid : ∀ i : Fin 23, 14 < i.val → 60 ≤ a i.val + i.val := by decide +kernel
  have cases : s = 2 ∨ s = 14 ∨ s = 62 ∨ s = 314 := by
    by_cases h : s < 14
    · exact .inl (small_zero s hs h hz)
    by_cases h' : s ≤ 14
    · omega
    by_cases h'' : s < 23
    · have hi : 60 ≤ a s + s := mid ⟨s, h''⟩ (by simpa using Nat.lt_of_not_ge h')
      omega
    by_cases h23 : s ≤ 62
    · have := p23 s (by omega) h23
      omega
    by_cases h63 : s ≤ 314
    · have := p63 s (by omega) h63
      omega
    have := p315 s (by omega) (by omega)
    omega
  refine ⟨cases, ?_⟩
  intro m hm
  by_cases hb : 4 * s + 4 ≤ m
  · omega
  rcases cases with rfl | rfl | rfl | rfl
  · have := p3 m (by omega) (by omega)
    omega
  · by_cases h : m < 23
    · have hi : 60 ≤ a m + m := mid ⟨m, h⟩ hm
      omega
    · have := p23 m (by omega) (by omega)
      omega
  · have := p63 m (by omega) (by omega)
    omega
  · have := p315 m (by omega) (by omega)
    omega

/-- The abstract restart s=526 really does cross the floor 8432. Thus it
matters that 526 is ruled out on the actual orbit by small_restarts. -/
theorem abstract_exception :
  let T : ℕ × ℕ → ℕ × ℕ := fun z =>
    let c := z.1
    let x := z.2
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    let g := Nat.gcd (x - r) c
    if g < x - r then (c - 4 * (g - 1), x - r - g) else z
  T^[16] (10539, 2107) = (8611, 1510) ∧
    T^[17] (10539, 2107) = (8299, 1422) ∧
    ∀ k ≥ 17, (T^[k] (10539, 2107)).1 < 8432 := by
  intro T
  have h16 : T^[16] (10539, 2107) = (8611, 1510) := by decide +kernel
  have h17 : T^[17] (10539, 2107) = (8299, 1422) := by decide +kernel
  refine ⟨h16, h17, ?_⟩
  have anti (z : ℕ × ℕ) : (T z).1 ≤ z.1 := by
    dsimp [T]
    split <;> simp
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [h17]; decide
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    exact (anti _).trans_lt ih

/-- The exact residual test when restricted to genuine restarts. -/
theorem orbit_iff (cert : H1) :
  let T : ℕ × ℕ → ℕ × ℕ := fun z =>
    let c := z.1
    let x := z.2
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    let g := Nat.gcd (x - r) c
    if g < x - r then (c - 4 * (g - 1), x - r - g) else z
  OMA.R_oeis_a261304_R1.H2 ↔
    ∀ s : ℕ, 527 ≤ s → a s = 0 →
      16 * s + 16 ≤ (T^[s / 2 + 1] (20 * s + 19, 4 * s + 3)).1 := by
  intro T
  have test (s : ℕ) (hs : 527 ≤ s) (hz : a s = 0) :
      16 * s + 16 ≤ (T^[s / 2 + 1] (20 * s + 19, 4 * s + 3)).1 ↔
        ∀ m, s + 1 ≤ m → (∀ i, s + 1 ≤ i → i ≤ m → 0 < a i) →
          16 * s + 16 ≤ 4 * a m + (4 * m + 3) := by
    have hr := restart s (by omega) hz
    have hc : 4 * a (s + 1) + (4 * (s + 1) + 3) = 20 * s + 19 := by omega
    have h := cert (s / 2 + 1) (s + 1) (16 * s + 16) (by omega) (by omega) (by omega)
    rw [hc, hr] at h
    exact h
  constructor
  · intro hj s hs hz
    apply (test s hs hz).mpr
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hr := restart s (by omega) hz
      intro _
      omega
    | succ m hm ih =>
      intro hp
      have hb : ∀ i, s < i → i ≤ m → 0 < a i :=
        fun i hi hi' => hp i hi (by omega)
      by_cases h : 1 < Nat.gcd (a m) (4 * m + 3)
      · have := hj s m (by omega) hm hz hb h (hp _ (by omega) le_rfl)
        omega
      · have hc := candidate_step m (by omega) (hb m hm le_rfl)
        have := ih hb
        omega
  · intro ht s n hs hsn hz hp _ hl
    by_cases hh : 527 ≤ s
    · have h := (test s hh hz).mp (ht s hh hz) (n + 1) (by omega) (by
        intro i hi hi'
        by_cases h : i ≤ n
        · exact hp i hi h
        · rwa [show i = n + 1 by omega])
      omega
    · have := (small_restarts s hs hz (by omega)).2 (n + 1) (by omega)
      omega


/-- An infinite family for the abstract test with two genuine jumps.
For s = 126t + 46 the jump sizes are 3 and 7. The new candidate is
2520t + 907, prime for unbounded t by Dirichlet. No assertion is made
that these parameters occur as zeros of the original sequence. -/
theorem two_jump_family :
  let T : ℕ × ℕ → ℕ × ℕ := fun z =>
    let c := z.1
    let x := z.2
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    let g := Nat.gcd (x - r) c
    if g < x - r then (c - 4 * (g - 1), x - r - g) else z
  ∀ N : ℕ, ∃ s > N, Even s ∧
    T (20 * s + 19, 4 * s + 3) = (20 * s + 11, 4 * s - 1) ∧
    (20 * s - 13).Prime ∧
    (∀ k, T^[k + 2] (20 * s + 19, 4 * s + 3) = (20 * s - 13, 4 * s - 9)) ∧
    16 * s + 16 ≤ (T^[s / 2 + 1] (20 * s + 19, 4 * s + 3)).1 := by
  intro T N
  have move (c x g : ℕ) (hc : 0 < c) (hg : 1 < g) (hl : g < x - 1)
      (h0 : Nat.gcd x c = 1) (h1 : Nat.gcd (x - 1) c = g) :
      T (c, x) = (c - 4 * (g - 1), x - 1 - g) := by
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    obtain ⟨hr, hu, hj⟩ := clock (x := x) hc
    change r < x → 1 < Nat.gcd (x - r) c at hj
    change ∀ i < r, Nat.gcd (x - i) c = 1 at hu
    have he : r = 1 := by
      by_cases h : r = 0
      · have := hj (by omega)
        rw [h, Nat.sub_zero, h0] at this
        omega
      by_contra hn
      have := hu 1 (by omega)
      omega
    change (if Nat.gcd (x - r) c < x - r then
      (c - 4 * (Nat.gcd (x - r) c - 1), x - r - Nat.gcd (x - r) c) else (c, x)) = _
    rw [he, h1, if_pos hl]
  have fix (c x : ℕ) (hp : c.Prime) (hx : x < c) : T (c, x) = (c, x) := by
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    have hn : ¬Nat.gcd (x - r) c < x - r := by
      intro h
      have ht := (clock (x := x) hp.pos).2.2
      change r < x → 1 < Nat.gcd (x - r) c at ht
      have hj := ht (by omega)
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (x - r) _) with he | he <;> omega
    exact if_neg hn
  have gcd_mod (x c d r : ℕ) (he : c = x * 5 + d) (hm : x % d = r) :
      Nat.gcd x c = Nat.gcd r d := by
    rw [he, Nat.gcd_mul_left_add_right, Nat.gcd_comm, Nat.gcd_rec d x, hm]
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (20 * N + 1000)
    (by decide : 2520 ≠ 0) (by decide : Nat.Coprime 907 2520)
  change p % 2520 = 907 % 2520 at hmod
  let s := 126 * (p / 2520) + 46
  have hs : N < s := by unfold s; omega
  have h46 : 46 ≤ s := by unfold s; omega
  have hprime : (20 * s - 13).Prime := by rw [show 20 * s - 13 = p by unfold s; omega]; exact hp
  have ha : T (20 * s + 19, 4 * s + 3) = (20 * s + 11, 4 * s - 1) := by
    have h0 := gcd_mod (4 * s + 3) (20 * s + 19) 4 3 (by omega) (by omega)
    have h1 := gcd_mod (4 * s + 3 - 1) (20 * s + 19) 9 6 (by omega) (by unfold s; omega)
    rw [move _ _ 3 (by omega) (by decide) (by omega) h0 h1]
    congr 1
  have hb : T (20 * s + 11, 4 * s - 1) = (20 * s - 13, 4 * s - 9) := by
    have h0 : Nat.gcd (4 * s - 1) (20 * s + 11) = 1 := by
      rw [show 20 * s + 11 = (4 * s - 1) * 5 + 16 by omega, Nat.gcd_mul_left_add_right]
      have hodd : Odd (4 * s - 1) := ⟨2 * s - 1, by omega⟩
      exact (Nat.coprime_two_right.mpr hodd).pow_right 4
    have h1 : Nat.gcd (4 * s - 1 - 1) (20 * s + 11) = 7 := by
      have he : (4 * s - 1 - 1) % 21 = 14 := by unfold s; omega
      exact gcd_mod _ _ 21 14 (by omega) he
    rw [move _ _ 7 (by omega) (by decide) (by omega) h0 h1]
    congr 1
  have hi (k : ℕ) : T^[k + 2] (20 * s + 19, 4 * s + 3) = (20 * s - 13, 4 * s - 9) := by
    rw [Function.iterate_succ_apply, ha, Function.iterate_succ_apply, hb]
    exact Function.iterate_fixed (fix _ _ hprime (by omega)) k
  refine ⟨s, hs, ⟨63 * (p / 2520) + 23, by unfold s; omega⟩, ha, hprime, hi, ?_⟩
  rw [show s / 2 + 1 = (s / 2 - 1) + 2 by omega, hi]
  change 16 * s + 16 ≤ 20 * s - 13
  omega

/-- Remaining arithmetic question. No condition on the recursive sequence. -/
def H2 : Prop :=
  let T : ℕ × ℕ → ℕ × ℕ := fun z =>
    let c := z.1
    let x := z.2
    let S := insert x (c.primeFactors.image fun p => x % p)
    let r := S.min' (by exact ⟨x, mem_insert_self ..⟩)
    let g := Nat.gcd (x - r) c
    if g < x - r then (c - 4 * (g - 1), x - r - g) else z
  ∀ s : ℕ, 527 ≤ s →
    16 * s + 16 ≤ (T^[s / 2 + 1] (20 * s + 19, 4 * s + 3)).1

theorem main : H1 → H2 → OMA.R_oeis_a261304_R1.H2 := by
  intro cert h
  exact (orbit_iff cert).mpr (fun s hs _ => h s hs)

end OMA.R_oeis_a261304_R1_H2_R2
