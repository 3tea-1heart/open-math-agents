import OMAStatements.S_oeis_a337065

/-!
# A337065 via shorter representations of consecutive prime sums

Credit: @Aranduil
Source: https://oeis.org/A337065 (Eric Angelini and Jean-Marc Falcoz).
The greedy convention is from R. J. Mathar. Statement by @alxy1018-ctrl.
The root note by @ckpxgfnksd-max discusses representation counts by length.

Fix a starting index s. Once a length k exceeds the sum of all earlier
primes, another representation of the same sum cannot start earlier.
It would have to end earlier, and the missing last prime alone would
outweigh all the primes before s. A representation starting later must
be shorter by strict monotonicity.

We prove that at most N/16 of the lengths k in [N,2N) can collide
with nearby starts. We split the remaining collisions at m² = k, where
m is the competing length. The two hypotheses bound their frequencies.
They concern arbitrary starts, independently of the greedy
construction. They are sufficient density bounds, not asserted here.

The hypotheses leave at least N/16 collision-free lengths on arbitrarily
large windows of the form [N,2N) for each fixed start.
It then handles any finite list of forbidden sums, proves that every
greedy choice exists, and derives coverage of every prime.
-/

namespace OMA.R_oeis_a337065_R1

open OMA.S_oeis_a337065

/-- On arbitrarily large intervals, fewer than three eighths of the lengths
admit a competing distant block whose length m satisfies m² ≤ k. -/
def H1 : Prop :=
  ∀ s L : ℕ, ∃ N : ℕ, L ≤ N ∧
    8 * Set.ncard {r : Fin N | ∃ t m : ℕ, s < t ∧ N < 8*(t-s)^2 ∧
      t < blockSum s (N+r.val) ∧
      2 ≤ m ∧ m < N+r.val ∧ m^2 ≤ N+r.val ∧
      blockSum t m = blockSum s (N+r.val)} < 3*N

/-- On all sufficiently large intervals, at most half of the lengths
admit a competing distant block with k < m² and m < k. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    2 * Set.ncard {r : Fin N | ∃ t m : ℕ, s < t ∧ N < 8*(t-s)^2 ∧
      t < blockSum s (N+r.val) ∧
      2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      blockSum t m = blockSum s (N+r.val)} ≤ N

theorem prime_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prime_ge (i : ℕ) : i + 1 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact (Nat.prime_nth_prime 0).pos
  | succ i ih => exact Nat.lt_of_le_of_lt ih (prime_strict (Nat.lt_succ_self i))

theorem sum_succ (s k : ℕ) :
    blockSum s (k+1) = blockSum s k + Nat.nth Nat.Prime (s+k) :=
  Finset.sum_range_succ _ _

theorem sum_strict (s : ℕ) : StrictMono (blockSum s) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_succ]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime _).pos

theorem start_strict {k : ℕ} (hk : 0 < k) : StrictMono (fun s => blockSum s k) := by
  intro s t hst
  apply Finset.sum_lt_sum
  · intro i _
    exact (prime_strict (Nat.add_lt_add_right hst i)).le
  · exact ⟨0, Finset.mem_range.mpr hk, prime_strict (Nat.add_lt_add_right hst 0)⟩

theorem sum_split (s k : ℕ) : blockSum 0 (s+k) = blockSum 0 s + blockSum s k := by
  simp only [blockSum, Nat.zero_add]
  exact Finset.sum_range_add _ _ _

/-- Removing the last prime costs more than any earlier start can supply. -/
theorem no_earlier {s k t m : ℕ} (hk : blockSum 0 s < k) (ht : t < s) :
    blockSum t m ≠ blockSum s k := by
  intro he
  have before := sum_strict 0 ht
  have earlier : blockSum 0 (t+m) < blockSum 0 (s+k) := by
    rw [sum_split, sum_split s k, he]
    exact Nat.add_lt_add_right before _
  have lt : t+m < s+k := (sum_strict 0).lt_iff_lt.mp earlier
  let u := s+k-1
  have hu : u+1 = s+k := by unfold u; omega
  have le : blockSum 0 (t+m) ≤ blockSum 0 u := (sum_strict 0).monotone (by omega)
  have last := sum_succ 0 u
  rw [Nat.zero_add, hu] at last
  have hs := sum_split s k
  have ht' := sum_split t m
  have p := prime_ge u
  omega

/-- Every distinct representation comes from a strictly later, shorter block. -/
theorem shorter {s k t m : ℕ} (hk : blockSum 0 s < k) (hm : 2 ≤ m)
    (he : blockSum t m = blockSum s k) (hne : (t,m) ≠ (s,k)) :
    s < t ∧ t < blockSum s k ∧ m < k := by
  have ht : s < t := by
    rcases lt_trichotomy t s with h | h | h
    · exact (no_earlier hk h he).elim
    · subst t
      exact (hne (Prod.ext rfl ((sum_strict s).injective he))).elim
    · exact h
  have hb : blockSum t 1 ≤ blockSum t m := (sum_strict t).monotone (by omega)
  rw [sum_succ t 0, Nat.add_zero] at hb
  have p := prime_ge t
  refine ⟨ht, by omega, ?_⟩
  have hl : blockSum s m < blockSum t m := start_strict (by omega) ht
  rw [he] at hl
  exact (sum_strict s).lt_iff_lt.mp hl

/-- For starts s and s+j, move the common sum to the two prefixes.
Their endpoints differ by d, and the two boundary sums agree. -/
theorem boundary_sums {s k t m : ℕ} (ht : s < t) (hm : m < k)
    (he : blockSum t m = blockSum s k) :
    ∃ d : ℕ, 0 < d ∧ d < t-s ∧ blockSum s (t-s) = blockSum (s+k) d := by
  have before := sum_strict 0 ht
  have later : blockSum 0 (s+k) < blockSum 0 (t+m) := by
    rw [sum_split, sum_split t m, he]
    exact Nat.add_lt_add_right before _
  have lt : s+k < t+m := (sum_strict 0).lt_iff_lt.mp later
  let d := t+m-(s+k)
  have hd : s+k+d = t+m := by unfold d; omega
  have hj : s+(t-s) = t := by omega
  have left := sum_split s (t-s)
  have right := sum_split (s+k) d
  rw [hj] at left
  rw [hd] at right
  have hs := sum_split s k
  have ht' := sum_split t m
  exact ⟨d, by omega, by omega, by omega⟩


/-- Use both orientations of every pair. The strict inequality between
the two endpoints prevents any overlap with the reversed codes. -/
theorem count_orientations {X : Type} {D : ℕ} (f : X → Fin D × Fin D)
    (inj : Function.Injective f) (order : ∀ x, (f x).2 < (f x).1) :
    2 * Nat.card X ≤ D * D := by
  let encode : Bool × X → Fin D × Fin D :=
    fun p => if p.1 then (f p.2).swap else f p.2
  have diff (x y : X) (e : f x = (f y).swap) : False := by
    have h := order x
    rw [e] at h
    exact (lt_asymm (order y) h)
  have both : Function.Injective encode := by
    rintro ⟨b,x⟩ ⟨c,y⟩ e
    cases b <;> cases c <;> simp only [encode, Bool.false_eq_true, if_false, if_true] at e
    · exact congrArg (Prod.mk false) (inj e)
    · exact (diff x y e).elim
    · exact (diff y x e.symm).elim
    · exact congrArg (Prod.mk true) (inj (Prod.swap_injective e))
  have h := Nat.card_le_card_of_injective encode both
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool,
    Fintype.card_fin] using h

/-- At most D²/2 lengths admit a collision with a start at most D steps away.
For fixed start difference j and endpoint difference d, strict increase
of the final sum in k forces at most one k. -/
theorem nearby_bound (s N D : ℕ) :
    2 * Set.ncard {r : Fin N | ∃ t m : ℕ, s < t ∧ t-s ≤ D ∧ m < N+r.val ∧
      blockSum t m = blockSum s (N+r.val)} ≤ D*D := by
  let B := {r : Fin N | ∃ t m : ℕ, s < t ∧ t-s ≤ D ∧ m < N+r.val ∧
      blockSum t m = blockSum s (N+r.val)}
  have ex (r : B) : ∃ p : Fin D × Fin D,
      p.2 < p.1 ∧ blockSum s (p.1.val+1) = blockSum (s+(N+r.val.val)) (p.2.val+1) := by
    obtain ⟨t,m,ht,hD,hm,he⟩ := r.property
    obtain ⟨d, hd, hdt, hs⟩ := boundary_sums ht hm he
    refine ⟨(⟨t-s-1, by omega⟩, ⟨d-1, by omega⟩), ?_, ?_⟩
    · change d-1 < t-s-1
      omega
    change blockSum s (t-s-1+1) = blockSum (s+(N+r.val.val)) (d-1+1)
    rwa [show t-s-1+1 = t-s by omega, show d-1+1 = d by omega]
  choose code pos cert using ex
  have inj : Function.Injective code := by
    intro x y he
    have hx := cert x
    rw [he] at hx
    have h := (start_strict (Nat.succ_pos (code y).2.val)).injective (hx.symm.trans (cert y))
    exact Subtype.ext (Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel h)))
  exact count_orientations code inj pos

/-- The two density hypotheses, together with the unconditional bound
for nearby starts, leave a length with no later competitor. -/
theorem many_avoid_later (small : H1) (large : H2) (s L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ N < 16 * Set.ncard {r : Fin N |
      ∀ t m : ℕ, s < t → t < blockSum s (N+r.val) → 2 ≤ m → m < N+r.val →
        blockSum t m ≠ blockSum s (N+r.val)} := by
  obtain ⟨L₀, big⟩ := large s
  obtain ⟨N, hN, low⟩ := small s (L+L₀)
  let D := Nat.sqrt (N/8)
  let A := {r : Fin N | ∃ t m : ℕ, s < t ∧ t-s ≤ D ∧ m < N+r.val ∧
      blockSum t m = blockSum s (N+r.val)}
  let B := {r : Fin N | ∃ t m : ℕ, s < t ∧ N < 8*(t-s)^2 ∧
      t < blockSum s (N+r.val) ∧
      2 ≤ m ∧ m < N+r.val ∧ m^2 ≤ N+r.val ∧
      blockSum t m = blockSum s (N+r.val)}
  let C := {r : Fin N | ∃ t m : ℕ, s < t ∧ N < 8*(t-s)^2 ∧
      t < blockSum s (N+r.val) ∧
      2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      blockSum t m = blockSum s (N+r.val)}
  have ha : 2 * A.ncard ≤ N/8 := (nearby_bound s N D).trans (Nat.sqrt_le _)
  have hb : 8 * B.ncard < 3*N := low
  have hc : 2 * C.ncard ≤ N := big N (by omega)
  let bad := A ∪ (B ∪ C)
  have bound : 16 * bad.ncard < 15 * N := by
    have ab := Set.ncard_union_le A (B ∪ C)
    have bc := Set.ncard_union_le B C
    unfold bad
    omega
  have total : N ≤ bad.ncard + badᶜ.ncard := by
    simpa only [Set.union_compl_self, Set.ncard_univ, Nat.card_fin] using Set.ncard_union_le bad badᶜ
  refine ⟨N, by omega, lt_of_lt_of_le (b := 16 * badᶜ.ncard) (by omega) ?_⟩
  apply Nat.mul_le_mul_left
  refine Set.ncard_le_ncard ?_
  intro r hr t m ht ht' hm hm' he
  apply hr
  by_cases near : 8*(t-s)^2 ≤ N
  · have hd : t-s ≤ D := Nat.le_sqrt.mpr (by rw [pow_two] at near; omega)
    exact Or.inl ⟨t,m,ht,hd,hm',he⟩
  · have far := Nat.lt_of_not_ge near
    rcases le_or_gt (m^2) (N+r.val) with short | long
    · exact Or.inr (Or.inl ⟨t,m,ht,far,ht',hm,hm',short,he⟩)
    · exact Or.inr (Or.inr ⟨t,m,ht,far,ht',hm,hm',long,he⟩)

theorem avoids_later (small : H1) (large : H2) (s L : ℕ) :
    ∃ k : ℕ, L ≤ k ∧ ∀ t m : ℕ, s < t → t < blockSum s k → 2 ≤ m → m < k →
      blockSum t m ≠ blockSum s k := by
  obtain ⟨N,hN,bound⟩ := many_avoid_later small large s L
  let good := {r : Fin N | ∀ t m : ℕ, s < t → t < blockSum s (N+r.val) →
    2 ≤ m → m < N+r.val → blockSum t m ≠ blockSum s (N+r.val)}
  change N < 16 * good.ncard at bound
  obtain ⟨r,hr⟩ := (Set.ncard_pos (Set.toFinite good)).mp (show 0 < good.ncard by omega)
  exact ⟨N+r.val, by omega, hr⟩

/-- The local statement is stronger than greedy continuation. Every
starting index has arbitrarily long uniquely represented blocks. -/
theorem arbitrarily_long (small : H1) (large : H2) (s L : ℕ) :
    ∃ k : ℕ, L ≤ k ∧ 2 ≤ k ∧ HasUniqueBlockSum (blockSum s k) := by
  obtain ⟨k, hk, avoid⟩ := avoids_later small large s (L + blockSum 0 s + 2)
  refine ⟨k, by omega, by omega, (s,k), ⟨by change 2 ≤ k; omega, rfl⟩, ?_⟩
  rintro ⟨t,m⟩ ⟨hm,he⟩
  change 2 ≤ m at hm
  change blockSum t m = blockSum s k at he
  by_contra hne
  obtain ⟨ht, ht', hm'⟩ := shorter (by omega : blockSum 0 s < k) hm he hne
  exact avoid t m ht ht' hm hm' he

/-- The greedy choice exists even with an arbitrary finite list of
previously used sums. No inductive assumption on that list is needed. -/
theorem next_valid (small : H1) (large : H2) (s : ℕ) (used : List ℕ) :
    2 ≤ nextLength s used ∧ HasUniqueBlockSum (blockSum s (nextLength s used)) ∧
      blockSum s (nextLength s used) ∉ used := by
  obtain ⟨k, hk, hk₂, hu⟩ := arbitrarily_long small large s (used.sum+1)
  have fresh : blockSum s k ∉ used := by
    intro h
    have low : k ≤ blockSum s k := (sum_strict s).le_apply
    exact (Nat.not_lt_of_ge (List.le_sum_of_mem h)) (hk.trans low)
  exact Nat.sInf_mem (s := {j : ℕ | 2 ≤ j ∧ HasUniqueBlockSum (blockSum s j) ∧
    blockSum s j ∉ used}) ⟨k, hk₂, hu, fresh⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337065.main := by
  intro small large
  refine ⟨fun n => next_valid small large (state n).1 (state n).2, ?_⟩
  have grow : StrictMono (fun n => (state n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hk := (next_valid small large (state n).1 (state n).2).1
    change (state n).1 < (state n).1 + nextLength (state n).1 (state n).2
    omega
  intro i
  have ex : ∃ n : ℕ, i < (state n).1 :=
    ⟨i+1, grow.le_apply⟩
  have hi := Nat.find_spec ex
  generalize he : Nat.find ex = m at hi
  cases m with
  | zero => simp [state] at hi
  | succ m =>
    have prev := Nat.find_min ex (show m < Nat.find ex by omega)
    exact ⟨m, Nat.le_of_not_gt prev, hi⟩
end OMA.R_oeis_a337065_R1
