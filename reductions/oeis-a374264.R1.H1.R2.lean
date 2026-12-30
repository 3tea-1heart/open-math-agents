import OMAReductions.R_oeis_a374264_R1

-- Reduction oeis-a374264.R1.H1.R2 of step oeis-a374264.R1.H1
-- Credit: @a458312

/-!
# Certifying the first twelve values and separating admissibility from growth

The previous reduction verified 2 through 10. Its small cases and Lucas
certificate lemma are credited below. For 11 and 12 use the words of Andreas
Höglund and Jim Viebke respectively, as tabulated in OEIS A086884. That table
asks for primality up to a base. The additional condition here is failure at
the very next base. This file checks both properties and proves the values
at the symbolic prime indices, without using any minimality claim.
See https://oeis.org/A086884 and https://primepuzzles.net/puzzles/puzz_536.htm.

For n from 13 to 100 let L_j be the smallest binary integer passing the tests
in H1. H1 only asks for a candidate at each finite cutoff. Even a composite
reading is allowed when all its prime factors exceed the cutoff. The demand
on the reading in base n+1 is exact.

H2 isolates a quantitative obstruction. A genuine witness would bound L_j
uniformly and hence imply divergence. In the opposite direction, if there
is no witness, L_j is at least 4^j. A smaller integer has at most 2j digits,
so any composite reading in bases 2 through n would have a proper prime
divisor at most n^j. The reciprocal series would then be bounded by a
geometric series. H1 is needed to ensure the infima are attained.

For H1 a useful construction is to prescribe readings congruent to
1 + b · K! in base b, both modulo all primes up to K and modulo 1 + b · K!
itself. There are arbitrarily large words satisfying these finite conditions.
-/

namespace OMA.R_oeis_a374264_R1_H1_R2

open OMA.S_oeis_a374264

/-- Admissibility for each finite sieve, including the endpoint obstruction.
A prime is allowed to be its own divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 100 → ∀ j : ℕ,
    {p : ℕ | 2 ≤ p ∧ ¬ (baseVal p (n+1)).Prime ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ n →
          ∀ q : ℕ, q.Prime → q ≤ n^j → q ∣ baseVal p b → q = baseVal p b}.Nonempty

/-- Divergence test for the least binary integer left at each cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 100 → ¬ Summable (fun j : ℕ =>
    1 / ((sInf {p : ℕ | 2 ≤ p ∧ ¬ (baseVal p (n+1)).Prime ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ n →
          ∀ q : ℕ, q.Prime → q ≤ n^j → q ∣ baseVal p b → q = baseVal p b} : ℕ) + (1 : ℝ)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4af1e986f8863b4e26ed0e1a9b99c9dee98bcc4a/reductions/oeis-a374264.R1.H1.R1.lean#L18-L33 (via LTS Wiki)
-- Adapted to keep the exact index in the conclusion.
lemma at_index_of_pattern (n p : ℕ) (hn : 2 ≤ n)
    (good : ∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime)
    (bad : ¬ (baseVal p (n+1)).Prime) :
    A374167 (Nat.count Nat.Prime p + 1) = n := by
  have hp : p.Prime := by
    simpa [baseVal, Nat.ofDigits_digits] using good ⟨2, by omega⟩ (by exact le_rfl)
  simp only [A374167, Nat.add_sub_cancel, Nat.nth_count hp]
  let S : Set ℕ := {b | 2 ≤ b ∧ ¬ (baseVal p b).Prime}
  have mem : n+1 ∈ S := ⟨by omega, bad⟩
  have eq : sInf S = n+1 := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) mem) (le_csInf ⟨_,mem⟩ ?_)
    intro b hb
    by_contra! h
    exact hb.2 (good ⟨b,h⟩ hb.1)
  change sInf S - 1 = n
  omega

-- Credit: @Oceanswave
lemma index_of_pattern (n p : ℕ) (hn : 2 ≤ n)
    (good : ∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime)
    (bad : ¬ (baseVal p (n+1)).Prime) : ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  exact ⟨Nat.count Nat.Prime p + 1, Nat.le_add_left _ _, at_index_of_pattern n p hn good bad⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4af1e986f8863b4e26ed0e1a9b99c9dee98bcc4a/reductions/oeis-a374264.R1.H1.R1.lean#L37-L62 (via LTS Wiki)
-- The Lucas certificate lemma is from GaussianSquares in the A263979 proof.

theorem binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas witness, complete prime-power factorization of p−1 and modular
order checks imply primality. The modular powers use repeated squaring. -/
theorem pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
    (factorization : (f.map (fun x => (x.1 : ℕ) ^ x.2)).prod = p - 1)
    (check : npowBinRec (p - 1) (w : ZMod p) = 1 ∧
      f.all (fun x => decide (npowBinRec ((p-1)/(x.1:ℕ)) (w : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (w:ZMod p)
  · rw [← binary_power]
    exact check.1
  · intro q hq hd
    rw [← factorization] at hd
    obtain ⟨b,hb,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨⟨⟨r,hr⟩,e⟩,hme,rfl⟩ := List.mem_map.mp hb
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [← binary_power]
    exact of_decide_eq_true ((List.all_eq_true.mp check.2) _ hme)

theorem composite (p : ℕ) (h : npowBinRec p (2 : ZMod p) ≠ 2) : ¬ p.Prime := by
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  apply h
  rw [binary_power, ZMod.pow_card]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4af1e986f8863b4e26ed0e1a9b99c9dee98bcc4a/reductions/oeis-a374264.R1.H1.R1.lean#L64-L745
-- The primality certificates and the small cases through ten are from @Oceanswave.
theorem prime2 : Nat.Prime 2 := by norm_num

theorem prime5 : Nat.Prime 5 := by norm_num

theorem prime179 : Nat.Prime 179 := by norm_num

theorem prime3581 : Nat.Prime 3581 :=
  pratt 3581 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime179⟩,1)] (by decide) (by decide)

theorem prime28649 : Nat.Prime 28649 :=
  pratt 28649 3 [(⟨_,prime2⟩,3), (⟨_,prime3581⟩,1)] (by decide) (by decide)

theorem prime3 : Nat.Prime 3 := by norm_num

theorem prime31 : Nat.Prime 31 := by norm_num

theorem prime15377 : Nat.Prime 15377 :=
  pratt 15377 3 [(⟨_,prime2⟩,4), (⟨_,prime31⟩,2)] (by decide) (by decide)

theorem prime123017 : Nat.Prime 123017 :=
  pratt 123017 3 [(⟨_,prime2⟩,3), (⟨_,prime15377⟩,1)] (by decide) (by decide)

theorem prime6642919 : Nat.Prime 6642919 :=
  pratt 6642919 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime123017⟩,1)] (by decide) (by decide)

theorem prime37 : Nat.Prime 37 := by norm_num

theorem prime7 : Nat.Prime 7 := by norm_num

theorem prime144061 : Nat.Prime 144061 :=
  pratt 144061 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,4)] (by decide) (by decide)

theorem prime341136449 : Nat.Prime 341136449 :=
  pratt 341136449 3 [(⟨_,prime2⟩,6), (⟨_,prime37⟩,1), (⟨_,prime144061⟩,1)] (by decide) (by decide)

theorem prime1153 : Nat.Prime 1153 := by norm_num

theorem prime61 : Nat.Prime 61 := by norm_num

theorem prime25621 : Nat.Prime 25621 :=
  pratt 25621 10 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime61⟩,1)] (by decide) (by decide)

theorem prime7385253251 : Nat.Prime 7385253251 :=
  pratt 7385253251 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,3), (⟨_,prime1153⟩,1), (⟨_,prime25621⟩,1)] (by decide) (by decide)

theorem prime29 : Nat.Prime 29 := by norm_num

theorem prime13 : Nat.Prime 13 := by norm_num

theorem prime2089 : Nat.Prime 2089 :=
  pratt 2089 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime29⟩,1)] (by decide) (by decide)

theorem prime2932957 : Nat.Prime 2932957 :=
  pratt 2932957 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,3), (⟨_,prime13⟩,1), (⟨_,prime2089⟩,1)] (by decide) (by decide)

theorem prime91860213241 : Nat.Prime 91860213241 :=
  pratt 91860213241 14 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,3), (⟨_,prime5⟩,1), (⟨_,prime29⟩,1), (⟨_,prime2932957⟩,1)] (by decide) (by decide)

theorem prime4001 : Nat.Prime 4001 :=
  pratt 4001 3 [(⟨_,prime2⟩,5), (⟨_,prime5⟩,3)] (by decide) (by decide)

theorem prime109 : Nat.Prime 109 := by norm_num

theorem prime264871 : Nat.Prime 264871 :=
  pratt 264871 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,5), (⟨_,prime5⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime17 : Nat.Prime 17 := by norm_num

theorem prime107 : Nat.Prime 107 := by norm_num

theorem prime5587969 : Nat.Prime 5587969 :=
  pratt 5587969 11 [(⟨_,prime2⟩,10), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime107⟩,1)] (by decide) (by decide)

theorem prime751 : Nat.Prime 751 := by norm_num

theorem prime61018751 : Nat.Prime 61018751 :=
  pratt 61018751 17 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,5), (⟨_,prime13⟩,1), (⟨_,prime751⟩,1)] (by decide) (by decide)

theorem prime89 : Nat.Prime 89 := by norm_num

theorem prime435308257 : Nat.Prime 435308257 :=
  pratt 435308257 7 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,5), (⟨_,prime17⟩,1), (⟨_,prime37⟩,1), (⟨_,prime89⟩,1)] (by decide) (by decide)

theorem prime2306760751 : Nat.Prime 2306760751 :=
  pratt 2306760751 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,3), (⟨_,prime7⟩,5), (⟨_,prime61⟩,1)] (by decide) (by decide)

theorem prime19 : Nat.Prime 19 := by norm_num

theorem prime293 : Nat.Prime 293 := by norm_num

theorem prime100207 : Nat.Prime 100207 :=
  pratt 100207 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime19⟩,1), (⟨_,prime293⟩,1)] (by decide) (by decide)

theorem prime277 : Nat.Prime 277 := by norm_num

theorem prime11 : Nat.Prime 11 := by norm_num

theorem prime131 : Nat.Prime 131 := by norm_num

theorem prime17293 : Nat.Prime 17293 :=
  pratt 17293 7 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime131⟩,1)] (by decide) (by decide)

theorem prime57481933 : Nat.Prime 57481933 :=
  pratt 57481933 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime277⟩,1), (⟨_,prime17293⟩,1)] (by decide) (by decide)

theorem prime487 : Nat.Prime 487 := by norm_num

theorem prime1013 : Nat.Prime 1013 := by norm_num

theorem prime2027 : Nat.Prime 2027 :=
  pratt 2027 2 [(⟨_,prime2⟩,1), (⟨_,prime1013⟩,1)] (by decide) (by decide)

theorem prime268504529 : Nat.Prime 268504529 :=
  pratt 268504529 3 [(⟨_,prime2⟩,4), (⟨_,prime17⟩,1), (⟨_,prime487⟩,1), (⟨_,prime2027⟩,1)] (by decide) (by decide)

theorem prime5370090581 : Nat.Prime 5370090581 :=
  pratt 5370090581 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime268504529⟩,1)] (by decide) (by decide)

theorem prime283 : Nat.Prime 283 := by norm_num

theorem prime14717 : Nat.Prime 14717 :=
  pratt 14717 2 [(⟨_,prime2⟩,2), (⟨_,prime13⟩,1), (⟨_,prime283⟩,1)] (by decide) (by decide)

theorem prime79 : Nat.Prime 79 := by norm_num

theorem prime138251 : Nat.Prime 138251 :=
  pratt 138251 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,3), (⟨_,prime7⟩,1), (⟨_,prime79⟩,1)] (by decide) (by decide)

theorem prime183117597031 : Nat.Prime 183117597031 :=
  pratt 183117597031 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime14717⟩,1), (⟨_,prime138251⟩,1)] (by decide) (by decide)

theorem prime103 : Nat.Prime 103 := by norm_num

theorem prime4651 : Nat.Prime 4651 :=
  pratt 4651 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime31⟩,1)] (by decide) (by decide)

theorem prime47 : Nat.Prime 47 := by norm_num

theorem prime8179 : Nat.Prime 8179 :=
  pratt 8179 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime29⟩,1), (⟨_,prime47⟩,1)] (by decide) (by decide)

theorem prime32717 : Nat.Prime 32717 :=
  pratt 32717 2 [(⟨_,prime2⟩,2), (⟨_,prime8179⟩,1)] (by decide) (by decide)

theorem prime3291367170211 : Nat.Prime 3291367170211 :=
  pratt 3291367170211 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime103⟩,1), (⟨_,prime4651⟩,1), (⟨_,prime32717⟩,1)] (by decide) (by decide)

theorem prime2254121 : Nat.Prime 2254121 :=
  pratt 2254121 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime47⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime18330511973 : Nat.Prime 18330511973 :=
  pratt 18330511973 2 [(⟨_,prime2⟩,2), (⟨_,prime19⟩,1), (⟨_,prime107⟩,1), (⟨_,prime2254121⟩,1)] (by decide) (by decide)

theorem prime37980820808057 : Nat.Prime 37980820808057 :=
  pratt 37980820808057 3 [(⟨_,prime2⟩,3), (⟨_,prime7⟩,1), (⟨_,prime37⟩,1), (⟨_,prime18330511973⟩,1)] (by decide) (by decide)

theorem prime173 : Nat.Prime 173 := by norm_num

theorem prime1601 : Nat.Prime 1601 := by norm_num

theorem prime3203 : Nat.Prime 3203 :=
  pratt 3203 2 [(⟨_,prime2⟩,1), (⟨_,prime1601⟩,1)] (by decide) (by decide)

theorem prime1197923 : Nat.Prime 1197923 :=
  pratt 1197923 2 [(⟨_,prime2⟩,1), (⟨_,prime11⟩,1), (⟨_,prime17⟩,1), (⟨_,prime3203⟩,1)] (by decide) (by decide)

theorem prime2395847 : Nat.Prime 2395847 :=
  pratt 2395847 5 [(⟨_,prime2⟩,1), (⟨_,prime1197923⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime316660573831753 : Nat.Prime 316660573831753 :=
  pratt 316660573831753 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,6), (⟨_,prime131⟩,1), (⟨_,prime173⟩,1), (⟨_,prime2395847⟩,1)] (by decide) (by decide)

theorem prime12979 : Nat.Prime 12979 :=
  pratt 12979 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,1), (⟨_,prime103⟩,1)] (by decide) (by decide)

theorem prime830657 : Nat.Prime 830657 :=
  pratt 830657 3 [(⟨_,prime2⟩,6), (⟨_,prime12979⟩,1)] (by decide) (by decide)

theorem prime41532851 : Nat.Prime 41532851 :=
  pratt 41532851 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,2), (⟨_,prime830657⟩,1)] (by decide) (by decide)

theorem prime43 : Nat.Prime 43 := by norm_num

theorem prime97 : Nat.Prime 97 := by norm_num

theorem prime1468193 : Nat.Prime 1468193 :=
  pratt 1468193 3 [(⟨_,prime2⟩,5), (⟨_,prime11⟩,1), (⟨_,prime43⟩,1), (⟨_,prime97⟩,1)] (by decide) (by decide)

theorem prime1879 : Nat.Prime 1879 := by norm_num

theorem prime101467 : Nat.Prime 101467 :=
  pratt 101467 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime1879⟩,1)] (by decide) (by decide)

theorem prime893838834787 : Nat.Prime 893838834787 :=
  pratt 893838834787 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime101467⟩,1), (⟨_,prime1468193⟩,1)] (by decide) (by decide)

theorem prime773 : Nat.Prime 773 := by norm_num

theorem prime32043943 : Nat.Prime 32043943 :=
  pratt 32043943 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,2), (⟨_,prime47⟩,1), (⟨_,prime773⟩,1)] (by decide) (by decide)

theorem prime53 : Nat.Prime 53 := by norm_num

theorem prime127 : Nat.Prime 127 := by norm_num

theorem prime13463 : Nat.Prime 13463 :=
  pratt 13463 5 [(⟨_,prime2⟩,1), (⟨_,prime53⟩,1), (⟨_,prime127⟩,1)] (by decide) (by decide)

theorem prime8966359 : Nat.Prime 8966359 :=
  pratt 8966359 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime37⟩,1), (⟨_,prime13463⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1149269986854149 : Nat.Prime 1149269986854149 :=
  pratt 1149269986854149 2 [(⟨_,prime2⟩,2), (⟨_,prime8966359⟩,1), (⟨_,prime32043943⟩,1)] (by decide) (by decide)

theorem prime631 : Nat.Prime 631 := by norm_num

theorem prime233 : Nat.Prime 233 := by norm_num

theorem prime281 : Nat.Prime 281 := by norm_num

theorem prime223 : Nat.Prime 223 := by norm_num

theorem prime2677 : Nat.Prime 2677 :=
  pratt 2677 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime223⟩,1)] (by decide) (by decide)

theorem prime722791 : Nat.Prime 722791 :=
  pratt 722791 11 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime5⟩,1), (⟨_,prime2677⟩,1)] (by decide) (by decide)

theorem prime3655876879 : Nat.Prime 3655876879 :=
  pratt 3655876879 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime281⟩,1), (⟨_,prime722791⟩,1)] (by decide) (by decide)

theorem prime11925470379299 : Nat.Prime 11925470379299 :=
  pratt 11925470379299 6 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime233⟩,1), (⟨_,prime3655876879⟩,1)] (by decide) (by decide)

theorem prime23850940758599 : Nat.Prime 23850940758599 :=
  pratt 23850940758599 11 [(⟨_,prime2⟩,1), (⟨_,prime11925470379299⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime300998872373519381 : Nat.Prime 300998872373519381 :=
  pratt 300998872373519381 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime631⟩,1), (⟨_,prime23850940758599⟩,1)] (by decide) (by decide)

theorem prime239 : Nat.Prime 239 := by norm_num

theorem prime619 : Nat.Prime 619 := by norm_num

theorem prime523 : Nat.Prime 523 := by norm_num

theorem prime52301 : Nat.Prime 52301 :=
  pratt 52301 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,2), (⟨_,prime523⟩,1)] (by decide) (by decide)

theorem prime125288614531 : Nat.Prime 125288614531 :=
  pratt 125288614531 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime619⟩,1), (⟨_,prime52301⟩,1)] (by decide) (by decide)

theorem prime4510390123117 : Nat.Prime 4510390123117 :=
  pratt 4510390123117 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime125288614531⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime21559664788499261 : Nat.Prime 21559664788499261 :=
  pratt 21559664788499261 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime239⟩,1), (⟨_,prime4510390123117⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime28588115509550020087 : Nat.Prime 28588115509550020087 :=
  pratt 28588115509550020087 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime13⟩,1), (⟨_,prime17⟩,1), (⟨_,prime21559664788499261⟩,1)] (by decide) (by decide)

theorem prime67 : Nat.Prime 67 := by norm_num

theorem prime359 : Nat.Prime 359 := by norm_num

theorem prime22259 : Nat.Prime 22259 :=
  pratt 22259 2 [(⟨_,prime2⟩,1), (⟨_,prime31⟩,1), (⟨_,prime359⟩,1)] (by decide) (by decide)

theorem prime176401 : Nat.Prime 176401 :=
  pratt 176401 23 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,2), (⟨_,prime5⟩,2), (⟨_,prime7⟩,2)] (by decide) (by decide)

theorem prime59 : Nat.Prime 59 := by norm_num

theorem prime167 : Nat.Prime 167 := by norm_num

theorem prime59119 : Nat.Prime 59119 :=
  pratt 59119 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime59⟩,1), (⟨_,prime167⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime2785576036250653 : Nat.Prime 2785576036250653 :=
  pratt 2785576036250653 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime22259⟩,1), (⟨_,prime59119⟩,1), (⟨_,prime176401⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1345628215831602944711 : Nat.Prime 1345628215831602944711 :=
  pratt 1345628215831602944711 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime67⟩,1), (⟨_,prime103⟩,1), (⟨_,prime2785576036250653⟩,1)] (by decide) (by decide)

theorem prime227 : Nat.Prime 227 := by norm_num

theorem prime46309 : Nat.Prime 46309 :=
  pratt 46309 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime227⟩,1)] (by decide) (by decide)

theorem prime73 : Nat.Prime 73 := by norm_num

theorem prime50006023 : Nat.Prime 50006023 :=
  pratt 50006023 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime73⟩,1), (⟨_,prime97⟩,1), (⟨_,prime107⟩,1)] (by decide) (by decide)

theorem prime1409 : Nat.Prime 1409 := by norm_num

theorem prime11273 : Nat.Prime 11273 :=
  pratt 11273 3 [(⟨_,prime2⟩,3), (⟨_,prime1409⟩,1)] (by decide) (by decide)

theorem prime157823 : Nat.Prime 157823 :=
  pratt 157823 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime11273⟩,1)] (by decide) (by decide)

theorem prime2043807851 : Nat.Prime 2043807851 :=
  pratt 2043807851 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,2), (⟨_,prime7⟩,1), (⟨_,prime37⟩,1), (⟨_,prime157823⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime37863239565269044072457 : Nat.Prime 37863239565269044072457 :=
  pratt 37863239565269044072457 3 [(⟨_,prime2⟩,3), (⟨_,prime46309⟩,1), (⟨_,prime50006023⟩,1), (⟨_,prime2043807851⟩,1)] (by decide) (by decide)

theorem prime307 : Nat.Prime 307 := by norm_num

theorem prime23 : Nat.Prime 23 := by norm_num

theorem prime30391 : Nat.Prime 30391 :=
  pratt 30391 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime1013⟩,1)] (by decide) (by decide)

theorem prime218085817 : Nat.Prime 218085817 :=
  pratt 218085817 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime13⟩,1), (⟨_,prime23⟩,1), (⟨_,prime30391⟩,1)] (by decide) (by decide)

theorem prime1063 : Nat.Prime 1063 := by norm_num

theorem prime446461 : Nat.Prime 446461 :=
  pratt 446461 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime1063⟩,1)] (by decide) (by decide)

theorem prime16072597 : Nat.Prime 16072597 :=
  pratt 16072597 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime446461⟩,1)] (by decide) (by decide)

theorem prime149153700161 : Nat.Prime 149153700161 :=
  pratt 149153700161 3 [(⟨_,prime2⟩,6), (⟨_,prime5⟩,1), (⟨_,prime29⟩,1), (⟨_,prime16072597⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime719005688162114974333849 : Nat.Prime 719005688162114974333849 :=
  pratt 719005688162114974333849 13 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime307⟩,1), (⟨_,prime218085817⟩,1), (⟨_,prime149153700161⟩,1)] (by decide) (by decide)

theorem prime101 : Nat.Prime 101 := by norm_num

theorem prime331 : Nat.Prime 331 := by norm_num

theorem prime761 : Nat.Prime 761 := by norm_num

theorem prime4567 : Nat.Prime 4567 :=
  pratt 4567 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime761⟩,1)] (by decide) (by decide)

theorem prime447045215857 : Nat.Prime 447045215857 :=
  pratt 447045215857 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime61⟩,1), (⟨_,prime101⟩,1), (⟨_,prime331⟩,1), (⟨_,prime4567⟩,1)] (by decide) (by decide)

theorem prime601 : Nat.Prime 601 := by norm_num

theorem prime3607 : Nat.Prime 3607 :=
  pratt 3607 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime601⟩,1)] (by decide) (by decide)

theorem prime181 : Nat.Prime 181 := by norm_num

theorem prime1759 : Nat.Prime 1759 := by norm_num

theorem prime96787217 : Nat.Prime 96787217 :=
  pratt 96787217 3 [(⟨_,prime2⟩,4), (⟨_,prime19⟩,1), (⟨_,prime181⟩,1), (⟨_,prime1759⟩,1)] (by decide) (by decide)

theorem prime9485147267 : Nat.Prime 9485147267 :=
  pratt 9485147267 2 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,2), (⟨_,prime96787217⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1851193010400469453 : Nat.Prime 1851193010400469453 :=
  pratt 1851193010400469453 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,4), (⟨_,prime167⟩,1), (⟨_,prime3607⟩,1), (⟨_,prime9485147267⟩,1)] (by decide) (by decide)

theorem prime71 : Nat.Prime 71 := by norm_num

theorem prime8237 : Nat.Prime 8237 :=
  pratt 8237 2 [(⟨_,prime2⟩,2), (⟨_,prime29⟩,1), (⟨_,prime71⟩,1)] (by decide) (by decide)

theorem prime1459 : Nat.Prime 1459 := by norm_num

theorem prime1549459 : Nat.Prime 1549459 :=
  pratt 1549459 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime59⟩,1), (⟨_,prime1459⟩,1)] (by decide) (by decide)

theorem prime263 : Nat.Prime 263 := by norm_num

theorem prime574393 : Nat.Prime 574393 :=
  pratt 574393 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime263⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime95627998214513466021121 : Nat.Prime 95627998214513466021121 :=
  pratt 95627998214513466021121 11 [(⟨_,prime2⟩,8), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime79⟩,1), (⟨_,prime8237⟩,1), (⟨_,prime574393⟩,1), (⟨_,prime1549459⟩,1)] (by decide) (by decide)

theorem prime2113 : Nat.Prime 2113 :=
  pratt 2113 5 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1)] (by decide) (by decide)

theorem prime25357 : Nat.Prime 25357 :=
  pratt 25357 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime2113⟩,1)] (by decide) (by decide)

theorem prime456427 : Nat.Prime 456427 :=
  pratt 456427 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime25357⟩,1)] (by decide) (by decide)

theorem prime241 : Nat.Prime 241 := by norm_num

theorem prime2411 : Nat.Prime 2411 :=
  pratt 2411 6 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime241⟩,1)] (by decide) (by decide)

theorem prime1453 : Nat.Prime 1453 := by norm_num

theorem prime3137 : Nat.Prime 3137 :=
  pratt 3137 3 [(⟨_,prime2⟩,6), (⟨_,prime7⟩,2)] (by decide) (by decide)

theorem prime300832027 : Nat.Prime 300832027 :=
  pratt 300832027 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime1453⟩,1), (⟨_,prime3137⟩,1)] (by decide) (by decide)

theorem prime9024960811 : Nat.Prime 9024960811 :=
  pratt 9024960811 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime300832027⟩,1)] (by decide) (by decide)

theorem prime43518361030643 : Nat.Prime 43518361030643 :=
  pratt 43518361030643 2 [(⟨_,prime2⟩,1), (⟨_,prime2411⟩,1), (⟨_,prime9024960811⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime117191434323786426109901 : Nat.Prime 117191434323786426109901 :=
  pratt 117191434323786426109901 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,2), (⟨_,prime59⟩,1), (⟨_,prime456427⟩,1), (⟨_,prime43518361030643⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime439467878714199097912128751 : Nat.Prime 439467878714199097912128751 :=
  pratt 439467878714199097912128751 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,4), (⟨_,prime117191434323786426109901⟩,1)] (by decide) (by decide)

theorem prime313 : Nat.Prime 313 := by norm_num

theorem prime683 : Nat.Prime 683 := by norm_num

theorem prime139 : Nat.Prime 139 := by norm_num

theorem prime93131 : Nat.Prime 93131 :=
  pratt 93131 6 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime67⟩,1), (⟨_,prime139⟩,1)] (by decide) (by decide)

theorem prime163 : Nat.Prime 163 := by norm_num

theorem prime23473 : Nat.Prime 23473 :=
  pratt 23473 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,2), (⟨_,prime163⟩,1)] (by decide) (by decide)

theorem prime93893 : Nat.Prime 93893 :=
  pratt 93893 2 [(⟨_,prime2⟩,2), (⟨_,prime23473⟩,1)] (by decide) (by decide)

theorem prime187787 : Nat.Prime 187787 :=
  pratt 187787 2 [(⟨_,prime2⟩,1), (⟨_,prime93893⟩,1)] (by decide) (by decide)

theorem prime71669065915507 : Nat.Prime 71669065915507 :=
  pratt 71669065915507 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime683⟩,1), (⟨_,prime93131⟩,1), (⟨_,prime187787⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime7596920987043743 : Nat.Prime 7596920987043743 :=
  pratt 7596920987043743 5 [(⟨_,prime2⟩,1), (⟨_,prime53⟩,1), (⟨_,prime71669065915507⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime12763966796381544801451 : Nat.Prime 12763966796381544801451 :=
  pratt 12763966796381544801451 7 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime23⟩,1), (⟨_,prime487⟩,1), (⟨_,prime7596920987043743⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime153167601556578537617413 : Nat.Prime 153167601556578537617413 :=
  pratt 153167601556578537617413 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime12763966796381544801451⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime434924918653560794391998440369 : Nat.Prime 434924918653560794391998440369 :=
  pratt 434924918653560794391998440369 19 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,4), (⟨_,prime7⟩,1), (⟨_,prime313⟩,1), (⟨_,prime153167601556578537617413⟩,1)] (by decide) (by decide)

theorem prime193 : Nat.Prime 193 := by norm_num

theorem prime257 : Nat.Prime 257 := by norm_num

theorem prime297607 : Nat.Prime 297607 :=
  pratt 297607 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime193⟩,1), (⟨_,prime257⟩,1)] (by decide) (by decide)

theorem prime137 : Nat.Prime 137 := by norm_num

theorem prime2399 : Nat.Prime 2399 :=
  pratt 2399 11 [(⟨_,prime2⟩,1), (⟨_,prime11⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime406227469 : Nat.Prime 406227469 :=
  pratt 406227469 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime103⟩,1), (⟨_,prime137⟩,1), (⟨_,prime2399⟩,1)] (by decide) (by decide)

theorem prime1973 : Nat.Prime 1973 := by norm_num

theorem prime41 : Nat.Prime 41 := by norm_num

theorem prime18041 : Nat.Prime 18041 :=
  pratt 18041 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime41⟩,1)] (by decide) (by decide)

theorem prime1922124223 : Nat.Prime 1922124223 :=
  pratt 1922124223 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime1973⟩,1), (⟨_,prime18041⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime8681152960010817484267 : Nat.Prime 8681152960010817484267 :=
  pratt 8681152960010817484267 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime109⟩,1), (⟨_,prime406227469⟩,1), (⟨_,prime1922124223⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime148875746530003785625335312352057 : Nat.Prime 148875746530003785625335312352057 :=
  pratt 148875746530003785625335312352057 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,4), (⟨_,prime297607⟩,1), (⟨_,prime8681152960010817484267⟩,1)] (by decide) (by decide)

theorem prime1077301 : Nat.Prime 1077301 :=
  pratt 1077301 10 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,4), (⟨_,prime5⟩,2), (⟨_,prime7⟩,1), (⟨_,prime19⟩,1)] (by decide) (by decide)

theorem prime6263 : Nat.Prime 6263 :=
  pratt 6263 5 [(⟨_,prime2⟩,1), (⟨_,prime31⟩,1), (⟨_,prime101⟩,1)] (by decide) (by decide)

theorem prime12527 : Nat.Prime 12527 :=
  pratt 12527 5 [(⟨_,prime2⟩,1), (⟨_,prime6263⟩,1)] (by decide) (by decide)

theorem prime547 : Nat.Prime 547 := by norm_num

theorem prime5471 : Nat.Prime 5471 :=
  pratt 5471 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime547⟩,1)] (by decide) (by decide)

theorem prime7714111 : Nat.Prime 7714111 :=
  pratt 7714111 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime47⟩,1), (⟨_,prime5471⟩,1)] (by decide) (by decide)

theorem prime92569333 : Nat.Prime 92569333 :=
  pratt 92569333 5 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7714111⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime132156571229716801 : Nat.Prime 132156571229716801 :=
  pratt 132156571229716801 17 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime13⟩,1), (⟨_,prime137⟩,1), (⟨_,prime167⟩,1), (⟨_,prime92569333⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime589367030934899802341213 : Nat.Prime 589367030934899802341213 :=
  pratt 589367030934899802341213 2 [(⟨_,prime2⟩,2), (⟨_,prime89⟩,1), (⟨_,prime12527⟩,1), (⟨_,prime132156571229716801⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime23405900702264469207686840135749633 : Nat.Prime 23405900702264469207686840135749633 :=
  pratt 23405900702264469207686840135749633 5 [(⟨_,prime2⟩,12), (⟨_,prime3⟩,2), (⟨_,prime1077301⟩,1), (⟨_,prime589367030934899802341213⟩,1)] (by decide) (by decide)

theorem prime673 : Nat.Prime 673 := by norm_num

theorem prime2689 : Nat.Prime 2689 :=
  pratt 2689 19 [(⟨_,prime2⟩,7), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1)] (by decide) (by decide)

theorem prime4092659 : Nat.Prime 4092659 :=
  pratt 4092659 2 [(⟨_,prime2⟩,1), (⟨_,prime761⟩,1), (⟨_,prime2689⟩,1)] (by decide) (by decide)

theorem prime1211918183081 : Nat.Prime 1211918183081 :=
  pratt 1211918183081 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime673⟩,1), (⟨_,prime4092659⟩,1)] (by decide) (by decide)

theorem prime149 : Nat.Prime 149 := by norm_num

theorem prime2087 : Nat.Prime 2087 :=
  pratt 2087 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime149⟩,1)] (by decide) (by decide)

theorem prime2069 : Nat.Prime 2069 :=
  pratt 2069 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,1), (⟨_,prime47⟩,1)] (by decide) (by decide)

theorem prime16553 : Nat.Prime 16553 :=
  pratt 16553 3 [(⟨_,prime2⟩,3), (⟨_,prime2069⟩,1)] (by decide) (by decide)

theorem prime893863 : Nat.Prime 893863 :=
  pratt 893863 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime16553⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime622096837203557 : Nat.Prime 622096837203557 :=
  pratt 622096837203557 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,2), (⟨_,prime13⟩,1), (⟨_,prime53⟩,1), (⟨_,prime2087⟩,1), (⟨_,prime893863⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime18094331247460114665370058809 : Nat.Prime 18094331247460114665370058809 :=
  pratt 18094331247460114665370058809 17 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime1211918183081⟩,1), (⟨_,prime622096837203557⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1628489812271410319883305292811 : Nat.Prime 1628489812271410319883305292811 :=
  pratt 1628489812271410319883305292811 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime18094331247460114665370058809⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime2030059115079417390663329544965264491 : Nat.Prime 2030059115079417390663329544965264491 :=
  pratt 2030059115079417390663329544965264491 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,8), (⟨_,prime5⟩,1), (⟨_,prime19⟩,1), (⟨_,prime1628489812271410319883305292811⟩,1)] (by decide) (by decide)

theorem prime8929 : Nat.Prime 8929 :=
  pratt 8929 11 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,2), (⟨_,prime31⟩,1)] (by decide) (by decide)

theorem prime160723 : Nat.Prime 160723 :=
  pratt 160723 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime8929⟩,1)] (by decide) (by decide)

theorem prime7039 : Nat.Prime 7039 :=
  pratt 7039 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime17⟩,1), (⟨_,prime23⟩,1)] (by decide) (by decide)

theorem prime616644557 : Nat.Prime 616644557 :=
  pratt 616644557 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,2), (⟨_,prime181⟩,1), (⟨_,prime7039⟩,1)] (by decide) (by decide)

theorem prime8633023799 : Nat.Prime 8633023799 :=
  pratt 8633023799 7 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime616644557⟩,1)] (by decide) (by decide)

theorem prime725173999117 : Nat.Prime 725173999117 :=
  pratt 725173999117 11 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime8633023799⟩,1)] (by decide) (by decide)

theorem prime22189 : Nat.Prime 22189 :=
  pratt 22189 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime43⟩,2)] (by decide) (by decide)

theorem prime5280983 : Nat.Prime 5280983 :=
  pratt 5280983 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime17⟩,1), (⟨_,prime22189⟩,1)] (by decide) (by decide)

theorem prime263732291021 : Nat.Prime 263732291021 :=
  pratt 263732291021 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime227⟩,1), (⟨_,prime5280983⟩,1)] (by decide) (by decide)

theorem prime4747181238379 : Nat.Prime 4747181238379 :=
  pratt 4747181238379 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime263732291021⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime110100000010101111110001010011001110001 : Nat.Prime 110100000010101111110001010011001110001 :=
  pratt 110100000010101111110001010011001110001 17 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,3), (⟨_,prime5⟩,4), (⟨_,prime11⟩,1), (⟨_,prime67⟩,1), (⟨_,prime160723⟩,1), (⟨_,prime725173999117⟩,1), (⟨_,prime4747181238379⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem patterns_six_to_ten : ∀ n : ℕ, 6 ≤ n → n ≤ 10 →
    ∃ p : ℕ, (∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime) ∧
      ¬ (baseVal p (n+1)).Prime := by
  intro n lo hi
  interval_cases n
  · refine ⟨28649, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime28649
      · exact prime6642919
      · exact prime341136449
      · exact prime7385253251
      · exact prime91860213241
    · change ¬ Nat.Prime 777418961999
      exact Nat.not_prime_of_dvd_of_lt (m := 113) (by decide) (by decide) (by decide)
  · refine ⟨4001, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime4001
      · exact prime264871
      · exact prime5587969
      · exact prime61018751
      · exact prime435308257
      · exact prime2306760751
    · change ¬ Nat.Prime 9816801281
      exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · refine ⟨100207, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime100207
      · exact prime57481933
      · exact prime5370090581
      · exact prime183117597031
      · exact prime3291367170211
      · exact prime37980820808057
      · exact prime316660573831753
    · change ¬ Nat.Prime 2058915238789411
      exact Nat.not_prime_of_dvd_of_lt (m := 55639) (by decide) (by decide) (by decide)
  · refine ⟨41532851, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime41532851
      · exact prime893838834787
      · exact prime1149269986854149
      · exact prime300998872373519381
      · exact prime28588115509550020087
      · exact prime1345628215831602944711
      · exact prime37863239565269044072457
      · exact prime719005688162114974333849
    · change ¬ Nat.Prime 10011110011011110110110011
      exact Nat.not_prime_of_dvd_of_lt (m := 61) (by decide) (by decide) (by decide)
  · refine ⟨447045215857, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime447045215857
      · exact prime1851193010400469453
      · exact prime95627998214513466021121
      · exact prime439467878714199097912128751
      · exact prime434924918653560794391998440369
      · exact prime148875746530003785625335312352057
      · exact prime23405900702264469207686840135749633
      · exact prime2030059115079417390663329544965264491
      · exact prime110100000010101111110001010011001110001
    · change ¬ Nat.Prime 4083284074169147801154047447679175052869
      exact Nat.not_prime_of_dvd_of_lt (m := 59) (by decide) (by decide) (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4af1e986f8863b4e26ed0e1a9b99c9dee98bcc4a/reductions/oeis-a374264.R1.H1.R1.lean#L747-L788
set_option maxRecDepth 10000 in
theorem through_ten (n : ℕ) (top : n ≤ 10) (bottom : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  by_cases small : n ≤ 5
  · interval_cases n
    · apply index_of_pattern 2 3 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 3; norm_num
      · change ¬ Nat.Prime 4; norm_num
    · apply index_of_pattern 3 2 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 2; norm_num
        · change Nat.Prime 3; norm_num
      · change ¬ Nat.Prime 4; norm_num
    · apply index_of_pattern 4 47 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 47; norm_num
        · change Nat.Prime 283; norm_num
        · change Nat.Prime 1109; norm_num
      · change ¬ Nat.Prime 3281; norm_num
    · apply index_of_pattern 5 151 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 151; norm_num
        · change Nat.Prime 2281; norm_num
        · change Nat.Prime 16661; norm_num
        · change Nat.Prime 78781; norm_num
      · change ¬ Nat.Prime 281275; norm_num
  obtain ⟨p,good,bad⟩ := patterns_six_to_ten n (by omega) top
  exact index_of_pattern n p bottom good bad

-- Further certificates for the words with 49 and 53 binary digits.
theorem p337 : Nat.Prime 337 := by norm_num

theorem p6163 : Nat.Prime 6163 :=
  pratt 6163 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime79⟩, 1)] (by decide) (by decide)

theorem p7987249 : Nat.Prime 7987249 :=
  pratt 7987249 11
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 4), (⟨_, p6163⟩, 1)] (by decide) (by decide)

theorem p271566467 : Nat.Prime 271566467 :=
  pratt 271566467 2
    [(⟨_, prime2⟩, 1), (⟨_, prime17⟩, 1), (⟨_, p7987249⟩, 1)] (by decide) (by decide)

theorem p104824656263 : Nat.Prime 104824656263 :=
  pratt 104824656263 5
    [(⟨_, prime2⟩, 1), (⟨_, prime193⟩, 1), (⟨_, p271566467⟩, 1)] (by decide) (by decide)

theorem p282607273285049 : Nat.Prime 282607273285049 :=
  pratt 282607273285049 3
    [(⟨_, prime2⟩, 3), (⟨_, p337⟩, 1), (⟨_, p104824656263⟩, 1)] (by decide) (by decide)

theorem p823 : Nat.Prime 823 := by norm_num

theorem p3049 : Nat.Prime 3049 :=
  pratt 3049 11
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime127⟩, 1)] (by decide) (by decide)

theorem p2481887 : Nat.Prime 2481887 :=
  pratt 2481887 5
    [(⟨_, prime2⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p3049⟩, 1)] (by decide) (by decide)

theorem p2221 : Nat.Prime 2221 :=
  pratt 2221 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime37⟩, 1)] (by decide) (by decide)

theorem p1087650353 : Nat.Prime 1087650353 :=
  pratt 1087650353 3
    [(⟨_, prime2⟩, 4), (⟨_, prime127⟩, 1), (⟨_, prime241⟩, 1), (⟨_, p2221⟩, 1)] (by decide) (by decide)

theorem p79778625518755688566231 : Nat.Prime 79778625518755688566231 :=
  pratt 79778625518755688566231 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 3), (⟨_, prime5⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime19⟩, 1), (⟨_, p823⟩, 1), (⟨_, p2481887⟩, 1), (⟨_, p1087650353⟩, 1)] (by decide) (by decide)

theorem p11287 : Nat.Prime 11287 :=
  pratt 11287 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 3), (⟨_, prime11⟩, 1), (⟨_, prime19⟩, 1)] (by decide) (by decide)

theorem p113 : Nat.Prime 113 := by norm_num

theorem p2237 : Nat.Prime 2237 :=
  pratt 2237 2
    [(⟨_, prime2⟩, 2), (⟨_, prime13⟩, 1), (⟨_, prime43⟩, 1)] (by decide) (by decide)

theorem p12163 : Nat.Prime 12163 :=
  pratt 12163 5
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime2027⟩, 1)] (by decide) (by decide)

theorem p1291 : Nat.Prime 1291 :=
  pratt 1291 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime43⟩, 1)] (by decide) (by decide)

theorem p15493 : Nat.Prime 15493 :=
  pratt 15493 5
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, p1291⟩, 1)] (by decide) (by decide)

theorem p247889 : Nat.Prime 247889 :=
  pratt 247889 3
    [(⟨_, prime2⟩, 4), (⟨_, p15493⟩, 1)] (by decide) (by decide)

theorem p343718425399 : Nat.Prime 343718425399 :=
  pratt 343718425399 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime19⟩, 1), (⟨_, p12163⟩, 1), (⟨_, p247889⟩, 1)] (by decide) (by decide)

theorem p36560022884165515121297 : Nat.Prime 36560022884165515121297 :=
  pratt 36560022884165515121297 5
    [(⟨_, prime2⟩, 4), (⟨_, prime7⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime17⟩, 2), (⟨_, p113⟩, 1), (⟨_, p2237⟩, 1), (⟨_, p343718425399⟩, 1)] (by decide) (by decide)

theorem p79229371832366624481423213889 : Nat.Prime 79229371832366624481423213889 :=
  pratt 79229371832366624481423213889 7
    [(⟨_, prime2⟩, 6), (⟨_, prime3⟩, 1), (⟨_, p11287⟩, 1), (⟨_, p36560022884165515121297⟩, 1)] (by decide) (by decide)

theorem p853 : Nat.Prime 853 := by norm_num

theorem p3413 : Nat.Prime 3413 :=
  pratt 3413 2
    [(⟨_, prime2⟩, 2), (⟨_, p853⟩, 1)] (by decide) (by decide)

theorem p6827 : Nat.Prime 6827 :=
  pratt 6827 2
    [(⟨_, prime2⟩, 1), (⟨_, p3413⟩, 1)] (by decide) (by decide)

theorem p40627 : Nat.Prime 40627 :=
  pratt 40627 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime37⟩, 1), (⟨_, prime61⟩, 1)] (by decide) (by decide)

theorem p479 : Nat.Prime 479 := by norm_num

theorem p25867 : Nat.Prime 25867 :=
  pratt 25867 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 3), (⟨_, p479⟩, 1)] (by decide) (by decide)

theorem p4656061 : Nat.Prime 4656061 :=
  pratt 4656061 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 1), (⟨_, p25867⟩, 1)] (by decide) (by decide)

theorem p46560611 : Nat.Prime 46560611 :=
  pratt 46560611 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, p4656061⟩, 1)] (by decide) (by decide)

theorem p558727333 : Nat.Prime 558727333 :=
  pratt 558727333 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, p46560611⟩, 1)] (by decide) (by decide)

theorem p1451 : Nat.Prime 1451 :=
  pratt 1451 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 2), (⟨_, prime29⟩, 1)] (by decide) (by decide)

theorem p379 : Nat.Prime 379 := by norm_num

theorem p2477 : Nat.Prime 2477 :=
  pratt 2477 2
    [(⟨_, prime2⟩, 2), (⟨_, prime619⟩, 1)] (by decide) (by decide)

theorem p929395171 : Nat.Prime 929395171 :=
  pratt 929395171 10
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime11⟩, 1), (⟨_, p379⟩, 1), (⟨_, p2477⟩, 1)] (by decide) (by decide)

theorem p91701562732229 : Nat.Prime 91701562732229 :=
  pratt 91701562732229 2
    [(⟨_, prime2⟩, 2), (⟨_, prime17⟩, 1), (⟨_, p1451⟩, 1), (⟨_, p929395171⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p3552722774474136829853851572738251 : Nat.Prime 3552722774474136829853851572738251 :=
  pratt 3552722774474136829853851572738251 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 3), (⟨_, p6827⟩, 1), (⟨_, p40627⟩, 1), (⟨_, p558727333⟩, 1), (⟨_, p91701562732229⟩, 1)] (by decide) (by decide)

theorem p1489 : Nat.Prime 1489 :=
  pratt 1489 14
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 1)] (by decide) (by decide)

theorem p810401 : Nat.Prime 810401 :=
  pratt 810401 3
    [(⟨_, prime2⟩, 5), (⟨_, prime5⟩, 2), (⟨_, prime1013⟩, 1)] (by decide) (by decide)

theorem p491 : Nat.Prime 491 := by norm_num

theorem p1896316633 : Nat.Prime 1896316633 :=
  pratt 1896316633 5
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 2), (⟨_, prime7⟩, 1), (⟨_, prime79⟩, 1), (⟨_, prime97⟩, 1), (⟨_, p491⟩, 1)] (by decide) (by decide)

theorem p74071 : Nat.Prime 74071 :=
  pratt 74071 14
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 1), (⟨_, p823⟩, 1)] (by decide) (by decide)

theorem p740711 : Nat.Prime 740711 :=
  pratt 740711 22
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, p74071⟩, 1)] (by decide) (by decide)

theorem p412136044667 : Nat.Prime 412136044667 :=
  pratt 412136044667 2
    [(⟨_, prime2⟩, 1), (⟨_, prime37⟩, 1), (⟨_, prime73⟩, 1), (⟨_, prime103⟩, 1), (⟨_, p740711⟩, 1)] (by decide) (by decide)

theorem p515816688130169610499261 : Nat.Prime 515816688130169610499261 :=
  pratt 515816688130169610499261 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime11⟩, 1), (⟨_, p1896316633⟩, 1), (⟨_, p412136044667⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p22452271075192681829172827769361612489 : Nat.Prime 22452271075192681829172827769361612489 :=
  pratt 22452271075192681829172827769361612489 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 3), (⟨_, prime167⟩, 1), (⟨_, p1489⟩, 1), (⟨_, p810401⟩, 1), (⟨_, p515816688130169610499261⟩, 1)] (by decide) (by decide)

theorem p1032259 : Nat.Prime 1032259 :=
  pratt 1032259 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime43⟩, 1), (⟨_, prime4001⟩, 1)] (by decide) (by decide)

theorem p18580663 : Nat.Prime 18580663 :=
  pratt 18580663 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, p1032259⟩, 1)] (by decide) (by decide)

theorem p13411 : Nat.Prime 13411 :=
  pratt 13411 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime149⟩, 1)] (by decide) (by decide)

theorem p997 : Nat.Prime 997 := by norm_num

theorem p4021 : Nat.Prime 4021 :=
  pratt 4021 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime67⟩, 1)] (by decide) (by decide)

theorem p153996259 : Nat.Prime 153996259 :=
  pratt 153996259 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime13⟩, 1), (⟨_, p491⟩, 1), (⟨_, p4021⟩, 1)] (by decide) (by decide)

theorem p136748677993 : Nat.Prime 136748677993 :=
  pratt 136748677993 15
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p153996259⟩, 1)] (by decide) (by decide)

theorem p368175936614330013577 : Nat.Prime 368175936614330013577 :=
  pratt 368175936614330013577 5
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime53⟩, 1), (⟨_, prime193⟩, 1), (⟨_, p997⟩, 1), (⟨_, p136748677993⟩, 1)] (by decide) (by decide)

theorem p29625644915608678872486883 : Nat.Prime 29625644915608678872486883 :=
  pratt 29625644915608678872486883 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p13411⟩, 1), (⟨_, p368175936614330013577⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p36703374584162999724319518312214797399919 : Nat.Prime 36703374584162999724319518312214797399919 :=
  pratt 36703374584162999724319518312214797399919 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 3), (⟨_, prime179⟩, 1), (⟨_, prime181⟩, 1), (⟨_, p18580663⟩, 1), (⟨_, p29625644915608678872486883⟩, 1)] (by decide) (by decide)

theorem p3613 : Nat.Prime 3613 :=
  pratt 3613 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime43⟩, 1)] (by decide) (by decide)

theorem p4993 : Nat.Prime 4993 :=
  pratt 4993 5
    [(⟨_, prime2⟩, 7), (⟨_, prime3⟩, 1), (⟨_, prime13⟩, 1)] (by decide) (by decide)

theorem p157 : Nat.Prime 157 := by norm_num

theorem p362371 : Nat.Prime 362371 :=
  pratt 362371 10
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime47⟩, 1), (⟨_, prime257⟩, 1)] (by decide) (by decide)

theorem p1236040958323 : Nat.Prime 1236040958323 :=
  pratt 1236040958323 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime17⟩, 1), (⟨_, prime71⟩, 1), (⟨_, p157⟩, 1), (⟨_, p362371⟩, 1)] (by decide) (by decide)

theorem p3407 : Nat.Prime 3407 :=
  pratt 3407 5
    [(⟨_, prime2⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime131⟩, 1)] (by decide) (by decide)

theorem p1223 : Nat.Prime 1223 :=
  pratt 1223 5
    [(⟨_, prime2⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime47⟩, 1)] (by decide) (by decide)

theorem p1044443 : Nat.Prime 1044443 :=
  pratt 1044443 2
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime61⟩, 1), (⟨_, p1223⟩, 1)] (by decide) (by decide)

theorem p1905737963284632751 : Nat.Prime 1905737963284632751 :=
  pratt 1905737963284632751 14
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 3), (⟨_, prime7⟩, 2), (⟨_, prime13⟩, 1), (⟨_, prime19⟩, 1), (⟨_, prime59⟩, 1), (⟨_, p3407⟩, 1), (⟨_, p1044443⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p22300746527764412640615739824336532064473601 : Nat.Prime 22300746527764412640615739824336532064473601 :=
  pratt 22300746527764412640615739824336532064473601 3
    [(⟨_, prime2⟩, 9), (⟨_, prime5⟩, 2), (⟨_, prime41⟩, 1), (⟨_, p3613⟩, 1), (⟨_, p4993⟩, 1), (⟨_, p1236040958323⟩, 1), (⟨_, p1905737963284632751⟩, 1)] (by decide) (by decide)

theorem p3163 : Nat.Prime 3163 :=
  pratt 3163 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime17⟩, 1), (⟨_, prime31⟩, 1)] (by decide) (by decide)

theorem p6685418017 : Nat.Prime 6685418017 :=
  pratt 6685418017 7
    [(⟨_, prime2⟩, 5), (⟨_, prime3⟩, 2), (⟨_, prime41⟩, 1), (⟨_, prime179⟩, 1), (⟨_, p3163⟩, 1)] (by decide) (by decide)

theorem p1931 : Nat.Prime 1931 :=
  pratt 1931 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime193⟩, 1)] (by decide) (by decide)

theorem p11587 : Nat.Prime 11587 :=
  pratt 11587 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p1931⟩, 1)] (by decide) (by decide)

theorem p229 : Nat.Prime 229 := by norm_num

theorem p169003 : Nat.Prime 169003 :=
  pratt 169003 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime41⟩, 1), (⟨_, p229⟩, 1)] (by decide) (by decide)

theorem p81165038717929 : Nat.Prime 81165038717929 :=
  pratt 81165038717929 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 1), (⟨_, p157⟩, 1), (⟨_, p11587⟩, 1), (⟨_, p169003⟩, 1)] (by decide) (by decide)

theorem p1877 : Nat.Prime 1877 :=
  pratt 1877 2
    [(⟨_, prime2⟩, 2), (⟨_, prime7⟩, 1), (⟨_, prime67⟩, 1)] (by decide) (by decide)

theorem p317 : Nat.Prime 317 := by norm_num

theorem p4872151789 : Nat.Prime 4872151789 :=
  pratt 4872151789 13
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime17⟩, 1), (⟨_, prime47⟩, 1), (⟨_, p229⟩, 1), (⟨_, p317⟩, 1)] (by decide) (by decide)

theorem p31788120484044629 : Nat.Prime 31788120484044629 :=
  pratt 31788120484044629 2
    [(⟨_, prime2⟩, 2), (⟨_, prime11⟩, 1), (⟨_, prime79⟩, 1), (⟨_, p1877⟩, 1), (⟨_, p4872151789⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p6362685588945084624279669878873489108009248579 : Nat.Prime 6362685588945084624279669878873489108009248579 :=
  pratt 6362685588945084624279669878873489108009248579 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 6), (⟨_, prime11⟩, 1), (⟨_, prime23⟩, 1), (⟨_, p6685418017⟩, 1), (⟨_, p81165038717929⟩, 1), (⟨_, p31788120484044629⟩, 1)] (by decide) (by decide)

theorem p6421 : Nat.Prime 6421 :=
  pratt 6421 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime107⟩, 1)] (by decide) (by decide)

theorem p35797 : Nat.Prime 35797 :=
  pratt 35797 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime19⟩, 1), (⟨_, p157⟩, 1)] (by decide) (by decide)

theorem p499 : Nat.Prime 499 := by norm_num

theorem p253493 : Nat.Prime 253493 :=
  pratt 253493 2
    [(⟨_, prime2⟩, 2), (⟨_, prime127⟩, 1), (⟨_, p499⟩, 1)] (by decide) (by decide)

theorem p304698587 : Nat.Prime 304698587 :=
  pratt 304698587 2
    [(⟨_, prime2⟩, 1), (⟨_, prime601⟩, 1), (⟨_, p253493⟩, 1)] (by decide) (by decide)

theorem p8202286079766929 : Nat.Prime 8202286079766929 :=
  pratt 8202286079766929 3
    [(⟨_, prime2⟩, 4), (⟨_, prime47⟩, 1), (⟨_, p35797⟩, 1), (⟨_, p304698587⟩, 1)] (by decide) (by decide)

theorem p353 : Nat.Prime 353 := by norm_num

theorem p2035399 : Nat.Prime 2035399 :=
  pratt 2035399 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 2), (⟨_, p353⟩, 1)] (by decide) (by decide)

theorem p11855507 : Nat.Prime 11855507 :=
  pratt 11855507 2
    [(⟨_, prime2⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime19⟩, 1), (⟨_, prime103⟩, 1), (⟨_, prime233⟩, 1)] (by decide) (by decide)

theorem p290837 : Nat.Prime 290837 :=
  pratt 290837 3
    [(⟨_, prime2⟩, 2), (⟨_, prime7⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime17⟩, 1), (⟨_, prime47⟩, 1)] (by decide) (by decide)

theorem p12796829 : Nat.Prime 12796829 :=
  pratt 12796829 2
    [(⟨_, prime2⟩, 2), (⟨_, prime11⟩, 1), (⟨_, p290837⟩, 1)] (by decide) (by decide)

theorem p4940740421961291822353 : Nat.Prime 4940740421961291822353 :=
  pratt 4940740421961291822353 3
    [(⟨_, prime2⟩, 4), (⟨_, p2035399⟩, 1), (⟨_, p11855507⟩, 1), (⟨_, p12796829⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p1000000010000011110100010001000101001010110111001 : Nat.Prime 1000000010000011110100010001000101001010110111001 :=
  pratt 1000000010000011110100010001000101001010110111001 13
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 3), (⟨_, prime7⟩, 1), (⟨_, prime61⟩, 1), (⟨_, p6421⟩, 1), (⟨_, p8202286079766929⟩, 1), (⟨_, p4940740421961291822353⟩, 1)] (by decide) (by decide)

theorem p8779 : Nat.Prime 8779 :=
  pratt 8779 11
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime19⟩, 1)] (by decide) (by decide)

theorem p193139 : Nat.Prime 193139 :=
  pratt 193139 6
    [(⟨_, prime2⟩, 1), (⟨_, prime11⟩, 1), (⟨_, p8779⟩, 1)] (by decide) (by decide)

theorem p739 : Nat.Prime 739 := by norm_num

theorem p4423 : Nat.Prime 4423 :=
  pratt 4423 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime67⟩, 1)] (by decide) (by decide)

theorem p19611583 : Nat.Prime 19611583 :=
  pratt 19611583 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p739⟩, 1), (⟨_, p4423⟩, 1)] (by decide) (by decide)

theorem p24091 : Nat.Prime 24091 :=
  pratt 24091 7
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime73⟩, 1)] (by decide) (by decide)

theorem p80497185581 : Nat.Prime 80497185581 :=
  pratt 80497185581 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime29⟩, 1), (⟨_, p823⟩, 1), (⟨_, p24091⟩, 1)] (by decide) (by decide)

theorem p3001 : Nat.Prime 3001 :=
  pratt 3001 14
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 3)] (by decide) (by decide)

theorem p21649 : Nat.Prime 21649 :=
  pratt 21649 14
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime41⟩, 1)] (by decide) (by decide)

theorem p151 : Nat.Prime 151 := by norm_num

theorem p342469 : Nat.Prime 342469 :=
  pratt 342469 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 4), (⟨_, prime7⟩, 1), (⟨_, p151⟩, 1)] (by decide) (by decide)

theorem p1104183607972331 : Nat.Prime 1104183607972331 :=
  pratt 1104183607972331 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime53⟩, 1), (⟨_, prime281⟩, 1), (⟨_, p21649⟩, 1), (⟨_, p342469⟩, 1)] (by decide) (by decide)

theorem p6627310015049930663 : Nat.Prime 6627310015049930663 :=
  pratt 6627310015049930663 5
    [(⟨_, prime2⟩, 1), (⟨_, p3001⟩, 1), (⟨_, p1104183607972331⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p1129937413527075503733707977266873025693 : Nat.Prime 1129937413527075503733707977266873025693 :=
  pratt 1129937413527075503733707977266873025693 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 3), (⟨_, p19611583⟩, 1), (⟨_, p80497185581⟩, 1), (⟨_, p6627310015049930663⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p97017234237464999090723789551739711663815588649159 : Nat.Prime 97017234237464999090723789551739711663815588649159 :=
  pratt 97017234237464999090723789551739711663815588649159 11
    [(⟨_, prime2⟩, 1), (⟨_, prime11⟩, 3), (⟨_, prime167⟩, 1), (⟨_, p193139⟩, 1), (⟨_, p1129937413527075503733707977266873025693⟩, 1)] (by decide) (by decide)

theorem p1499 : Nat.Prime 1499 :=
  pratt 1499 2
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime107⟩, 1)] (by decide) (by decide)

theorem p70769 : Nat.Prime 70769 :=
  pratt 70769 3
    [(⟨_, prime2⟩, 4), (⟨_, p4423⟩, 1)] (by decide) (by decide)

theorem p51189340771 : Nat.Prime 51189340771 :=
  pratt 51189340771 7
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 4), (⟨_, prime5⟩, 1), (⟨_, prime19⟩, 1), (⟨_, prime47⟩, 1), (⟨_, p70769⟩, 1)] (by decide) (by decide)

theorem p5678228814363947 : Nat.Prime 5678228814363947 :=
  pratt 5678228814363947 2
    [(⟨_, prime2⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p1499⟩, 1), (⟨_, p51189340771⟩, 1)] (by decide) (by decide)

theorem p6793 : Nat.Prime 6793 :=
  pratt 6793 10
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime283⟩, 1)] (by decide) (by decide)

theorem p31079 : Nat.Prime 31079 :=
  pratt 31079 11
    [(⟨_, prime2⟩, 1), (⟨_, prime41⟩, 1), (⟨_, p379⟩, 1)] (by decide) (by decide)

theorem p1997 : Nat.Prime 1997 :=
  pratt 1997 2
    [(⟨_, prime2⟩, 2), (⟨_, p499⟩, 1)] (by decide) (by decide)

theorem p7667058137 : Nat.Prime 7667058137 :=
  pratt 7667058137 3
    [(⟨_, prime2⟩, 3), (⟨_, prime31⟩, 1), (⟨_, p113⟩, 1), (⟨_, prime137⟩, 1), (⟨_, p1997⟩, 1)] (by decide) (by decide)

theorem p3266166766363 : Nat.Prime 3266166766363 :=
  pratt 3266166766363 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime71⟩, 1), (⟨_, p7667058137⟩, 1)] (by decide) (by decide)

theorem p38614910586430529896217 : Nat.Prime 38614910586430529896217 :=
  pratt 38614910586430529896217 3
    [(⟨_, prime2⟩, 3), (⟨_, prime7⟩, 1), (⟨_, p6793⟩, 1), (⟨_, p31079⟩, 1), (⟨_, p3266166766363⟩, 1)] (by decide) (by decide)

theorem p7182373369076078560696363 : Nat.Prime 7182373369076078560696363 :=
  pratt 7182373369076078560696363 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 1), (⟨_, p38614910586430529896217⟩, 1)] (by decide) (by decide)

theorem p17137 : Nat.Prime 17137 :=
  pratt 17137 5
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 2), (⟨_, prime7⟩, 1), (⟨_, prime17⟩, 1)] (by decide) (by decide)

theorem p7608829 : Nat.Prime 7608829 :=
  pratt 7608829 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p17137⟩, 1)] (by decide) (by decide)

theorem p1753 : Nat.Prime 1753 :=
  pratt 1753 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime73⟩, 1)] (by decide) (by decide)

theorem p7013 : Nat.Prime 7013 :=
  pratt 7013 2
    [(⟨_, prime2⟩, 2), (⟨_, p1753⟩, 1)] (by decide) (by decide)

theorem p2741 : Nat.Prime 2741 :=
  pratt 2741 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime137⟩, 1)] (by decide) (by decide)

theorem p49339 : Nat.Prime 49339 :=
  pratt 49339 11
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, p2741⟩, 1)] (by decide) (by decide)

theorem p8304345769 : Nat.Prime 8304345769 :=
  pratt 8304345769 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, p7013⟩, 1), (⟨_, p49339⟩, 1)] (by decide) (by decide)

theorem p269 : Nat.Prime 269 := by norm_num

theorem p2153 : Nat.Prime 2153 :=
  pratt 2153 3
    [(⟨_, prime2⟩, 3), (⟨_, p269⟩, 1)] (by decide) (by decide)

theorem p2423 : Nat.Prime 2423 :=
  pratt 2423 5
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime173⟩, 1)] (by decide) (by decide)

theorem p5821 : Nat.Prime 5821 :=
  pratt 5821 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime97⟩, 1)] (by decide) (by decide)

theorem p546597383383 : Nat.Prime 546597383383 :=
  pratt 546597383383 5
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, p2153⟩, 1), (⟨_, p2423⟩, 1), (⟨_, p5821⟩, 1)] (by decide) (by decide)

theorem p708104852214721565218213 : Nat.Prime 708104852214721565218213 :=
  pratt 708104852214721565218213 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime13⟩, 1), (⟨_, p8304345769⟩, 1), (⟨_, p546597383383⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p21551394938288350689430921610309 : Nat.Prime 21551394938288350689430921610309 :=
  pratt 21551394938288350689430921610309 2
    [(⟨_, prime2⟩, 2), (⟨_, p7608829⟩, 1), (⟨_, p708104852214721565218213⟩, 1)] (by decide) (by decide)

theorem p1229 : Nat.Prime 1229 :=
  pratt 1229 2
    [(⟨_, prime2⟩, 2), (⟨_, prime307⟩, 1)] (by decide) (by decide)

theorem p2459 : Nat.Prime 2459 :=
  pratt 2459 2
    [(⟨_, prime2⟩, 1), (⟨_, p1229⟩, 1)] (by decide) (by decide)

theorem p44263 : Nat.Prime 44263 :=
  pratt 44263 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, p2459⟩, 1)] (by decide) (by decide)

theorem p1770521 : Nat.Prime 1770521 :=
  pratt 1770521 3
    [(⟨_, prime2⟩, 3), (⟨_, prime5⟩, 1), (⟨_, p44263⟩, 1)] (by decide) (by decide)

theorem p31869379 : Nat.Prime 31869379 :=
  pratt 31869379 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, p1770521⟩, 1)] (by decide) (by decide)

theorem p9566173 : Nat.Prime 9566173 :=
  pratt 9566173 5
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 2), (⟨_, prime7⟩, 2), (⟨_, prime11⟩, 1), (⟨_, prime17⟩, 1), (⟨_, prime29⟩, 1)] (by decide) (by decide)

theorem p5203998113 : Nat.Prime 5203998113 :=
  pratt 5203998113 3
    [(⟨_, prime2⟩, 5), (⟨_, prime17⟩, 1), (⟨_, p9566173⟩, 1)] (by decide) (by decide)

theorem p1151 : Nat.Prime 1151 :=
  pratt 1151 17
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 2), (⟨_, prime23⟩, 1)] (by decide) (by decide)

theorem p7001 : Nat.Prime 7001 :=
  pratt 7001 3
    [(⟨_, prime2⟩, 3), (⟨_, prime5⟩, 3), (⟨_, prime7⟩, 1)] (by decide) (by decide)

theorem p60169 : Nat.Prime 60169 :=
  pratt 60169 11
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime23⟩, 1), (⟨_, prime109⟩, 1)] (by decide) (by decide)

theorem p15121787280763 : Nat.Prime 15121787280763 :=
  pratt 15121787280763 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 1), (⟨_, prime193⟩, 1), (⟨_, p7001⟩, 1), (⟨_, p60169⟩, 1)] (by decide) (by decide)

theorem p348103543203164261 : Nat.Prime 348103543203164261 :=
  pratt 348103543203164261 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, p1151⟩, 1), (⟨_, p15121787280763⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p2309293677550186597171330299375393881 : Nat.Prime 2309293677550186597171330299375393881 :=
  pratt 2309293677550186597171330299375393881 3
    [(⟨_, prime2⟩, 3), (⟨_, prime5⟩, 1), (⟨_, p31869379⟩, 1), (⟨_, p5203998113⟩, 1), (⟨_, p348103543203164261⟩, 1)] (by decide) (by decide)

theorem p1301 : Nat.Prime 1301 :=
  pratt 1301 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 2), (⟨_, prime13⟩, 1)] (by decide) (by decide)

theorem p26021 : Nat.Prime 26021 :=
  pratt 26021 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, p1301⟩, 1)] (by decide) (by decide)

theorem p209885387 : Nat.Prime 209885387 :=
  pratt 209885387 2
    [(⟨_, prime2⟩, 1), (⟨_, prime37⟩, 1), (⟨_, prime109⟩, 1), (⟨_, p26021⟩, 1)] (by decide) (by decide)

theorem p311 : Nat.Prime 311 := by norm_num

theorem p1609 : Nat.Prime 1609 :=
  pratt 1609 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime67⟩, 1)] (by decide) (by decide)

theorem p3851 : Nat.Prime 3851 :=
  pratt 3851 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 2), (⟨_, prime7⟩, 1), (⟨_, prime11⟩, 1)] (by decide) (by decide)

theorem p12392519 : Nat.Prime 12392519 :=
  pratt 12392519 17
    [(⟨_, prime2⟩, 1), (⟨_, p1609⟩, 1), (⟨_, p3851⟩, 1)] (by decide) (by decide)

theorem p5056990443293 : Nat.Prime 5056990443293 :=
  pratt 5056990443293 3
    [(⟨_, prime2⟩, 2), (⟨_, prime17⟩, 2), (⟨_, p353⟩, 1), (⟨_, p12392519⟩, 1)] (by decide) (by decide)

theorem p347 : Nat.Prime 347 := by norm_num

theorem p2083 : Nat.Prime 2083 :=
  pratt 2083 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p347⟩, 1)] (by decide) (by decide)

theorem p1811 : Nat.Prime 1811 :=
  pratt 1811 6
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime181⟩, 1)] (by decide) (by decide)

theorem p3623 : Nat.Prime 3623 :=
  pratt 3623 5
    [(⟨_, prime2⟩, 1), (⟨_, p1811⟩, 1)] (by decide) (by decide)

theorem p1652089 : Nat.Prime 1652089 :=
  pratt 1652089 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime19⟩, 1), (⟨_, p3623⟩, 1)] (by decide) (by decide)

theorem p69266514317537 : Nat.Prime 69266514317537 :=
  pratt 69266514317537 3
    [(⟨_, prime2⟩, 5), (⟨_, prime17⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p2083⟩, 1), (⟨_, p1652089⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p23748290283801472341858421461119 : Nat.Prime 23748290283801472341858421461119 :=
  pratt 23748290283801472341858421461119 11
    [(⟨_, prime2⟩, 1), (⟨_, prime109⟩, 1), (⟨_, p311⟩, 1), (⟨_, p5056990443293⟩, 1), (⟨_, p69266514317537⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p29906514580824071121844506525456400608319 : Nat.Prime 29906514580824071121844506525456400608319 :=
  pratt 29906514580824071121844506525456400608319 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p209885387⟩, 1), (⟨_, p23748290283801472341858421461119⟩, 1)] (by decide) (by decide)

theorem p1093 : Nat.Prime 1093 :=
  pratt 1093 5
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime13⟩, 1)] (by decide) (by decide)

theorem p4373 : Nat.Prime 4373 :=
  pratt 4373 2
    [(⟨_, prime2⟩, 2), (⟨_, p1093⟩, 1)] (by decide) (by decide)

theorem p176347 : Nat.Prime 176347 :=
  pratt 176347 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime97⟩, 1), (⟨_, prime101⟩, 1)] (by decide) (by decide)

theorem p705389 : Nat.Prime 705389 :=
  pratt 705389 2
    [(⟨_, prime2⟩, 2), (⟨_, p176347⟩, 1)] (by decide) (by decide)

theorem p18507996583 : Nat.Prime 18507996583 :=
  pratt 18507996583 5
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p4373⟩, 1), (⟨_, p705389⟩, 1)] (by decide) (by decide)

theorem p74031986333 : Nat.Prime 74031986333 :=
  pratt 74031986333 2
    [(⟨_, prime2⟩, 2), (⟨_, p18507996583⟩, 1)] (by decide) (by decide)

theorem p3517 : Nat.Prime 3517 :=
  pratt 3517 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime293⟩, 1)] (by decide) (by decide)

theorem p647 : Nat.Prime 647 := by norm_num

theorem p223414277 : Nat.Prime 223414277 :=
  pratt 223414277 2
    [(⟨_, prime2⟩, 2), (⟨_, prime173⟩, 1), (⟨_, p499⟩, 1), (⟨_, p647⟩, 1)] (by decide) (by decide)

theorem p848607853185721 : Nat.Prime 848607853185721 :=
  pratt 848607853185721 13
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 3), (⟨_, prime5⟩, 1), (⟨_, p3517⟩, 1), (⟨_, p223414277⟩, 1)] (by decide) (by decide)

theorem p3863 : Nat.Prime 3863 :=
  pratt 3863 5
    [(⟨_, prime2⟩, 1), (⟨_, p1931⟩, 1)] (by decide) (by decide)

theorem p48751061 : Nat.Prime 48751061 :=
  pratt 48751061 3
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime631⟩, 1), (⟨_, p3863⟩, 1)] (by decide) (by decide)

theorem p148008221197 : Nat.Prime 148008221197 :=
  pratt 148008221197 6
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime23⟩, 1), (⟨_, p48751061⟩, 1)] (by decide) (by decide)

theorem p11544641253367 : Nat.Prime 11544641253367 :=
  pratt 11544641253367 10
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime13⟩, 1), (⟨_, p148008221197⟩, 1)] (by decide) (by decide)

theorem p102239342939818153 : Nat.Prime 102239342939818153 :=
  pratt 102239342939818153 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 3), (⟨_, prime41⟩, 1), (⟨_, p11544641253367⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p89923361635195477013169537997440980347877207 : Nat.Prime 89923361635195477013169537997440980347877207 :=
  pratt 89923361635195477013169537997440980347877207 5
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, p74031986333⟩, 1), (⟨_, p848607853185721⟩, 1), (⟨_, p102239342939818153⟩, 1)] (by decide) (by decide)

theorem p7649 : Nat.Prime 7649 :=
  pratt 7649 3
    [(⟨_, prime2⟩, 5), (⟨_, prime239⟩, 1)] (by decide) (by decide)

theorem p15299 : Nat.Prime 15299 :=
  pratt 15299 2
    [(⟨_, prime2⟩, 1), (⟨_, p7649⟩, 1)] (by decide) (by decide)

theorem p111973 : Nat.Prime 111973 :=
  pratt 111973 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime31⟩, 1), (⟨_, prime43⟩, 1)] (by decide) (by decide)

theorem p447893 : Nat.Prime 447893 :=
  pratt 447893 2
    [(⟨_, prime2⟩, 2), (⟨_, p111973⟩, 1)] (by decide) (by decide)

theorem p223946501 : Nat.Prime 223946501 :=
  pratt 223946501 10
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 3), (⟨_, p447893⟩, 1)] (by decide) (by decide)

theorem p10749432049 : Nat.Prime 10749432049 :=
  pratt 10749432049 13
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 1), (⟨_, p223946501⟩, 1)] (by decide) (by decide)

theorem p42073 : Nat.Prime 42073 :=
  pratt 42073 5
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, p1753⟩, 1)] (by decide) (by decide)

theorem p513482116297 : Nat.Prime 513482116297 :=
  pratt 513482116297 5
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime41⟩, 1), (⟨_, prime79⟩, 1), (⟨_, p157⟩, 1), (⟨_, p42073⟩, 1)] (by decide) (by decide)

theorem p2053928465189 : Nat.Prime 2053928465189 :=
  pratt 2053928465189 2
    [(⟨_, prime2⟩, 2), (⟨_, p513482116297⟩, 1)] (by decide) (by decide)

theorem p718874962816151 : Nat.Prime 718874962816151 :=
  pratt 718874962816151 7
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 2), (⟨_, prime7⟩, 1), (⟨_, p2053928465189⟩, 1)] (by decide) (by decide)

theorem p8429 : Nat.Prime 8429 :=
  pratt 8429 2
    [(⟨_, prime2⟩, 2), (⟨_, prime7⟩, 2), (⟨_, prime43⟩, 1)] (by decide) (by decide)

theorem p95307883061 : Nat.Prime 95307883061 :=
  pratt 95307883061 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime13⟩, 1), (⟨_, p157⟩, 1), (⟨_, prime277⟩, 1), (⟨_, p8429⟩, 1)] (by decide) (by decide)

theorem p14012736814926587 : Nat.Prime 14012736814926587 :=
  pratt 14012736814926587 2
    [(⟨_, prime2⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime41⟩, 1), (⟨_, prime163⟩, 1), (⟨_, p95307883061⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p92771144347686777516300137625571104334947582473 : Nat.Prime 92771144347686777516300137625571104334947582473 :=
  pratt 92771144347686777516300137625571104334947582473 3
    [(⟨_, prime2⟩, 3), (⟨_, prime7⟩, 1), (⟨_, p15299⟩, 1), (⟨_, p10749432049⟩, 1), (⟨_, p718874962816151⟩, 1), (⟨_, p14012736814926587⟩, 1)] (by decide) (by decide)

theorem p1831 : Nat.Prime 1831 :=
  pratt 1831 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime61⟩, 1)] (by decide) (by decide)

theorem p18311 : Nat.Prime 18311 :=
  pratt 18311 13
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, p1831⟩, 1)] (by decide) (by decide)

theorem p366221 : Nat.Prime 366221 :=
  pratt 366221 2
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, p18311⟩, 1)] (by decide) (by decide)

theorem p25601 : Nat.Prime 25601 :=
  pratt 25601 3
    [(⟨_, prime2⟩, 10), (⟨_, prime5⟩, 2)] (by decide) (by decide)

theorem p51203 : Nat.Prime 51203 :=
  pratt 51203 2
    [(⟨_, prime2⟩, 1), (⟨_, p25601⟩, 1)] (by decide) (by decide)

theorem p34408417 : Nat.Prime 34408417 :=
  pratt 34408417 10
    [(⟨_, prime2⟩, 5), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, p51203⟩, 1)] (by decide) (by decide)

theorem p11617 : Nat.Prime 11617 :=
  pratt 11617 10
    [(⟨_, prime2⟩, 5), (⟨_, prime3⟩, 1), (⟨_, prime11⟩, 2)] (by decide) (by decide)

theorem p96997 : Nat.Prime 96997 :=
  pratt 96997 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime59⟩, 1), (⟨_, prime137⟩, 1)] (by decide) (by decide)

theorem p1009 : Nat.Prime 1009 :=
  pratt 1009 11
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 2), (⟨_, prime7⟩, 1)] (by decide) (by decide)

theorem p1231 : Nat.Prime 1231 :=
  pratt 1231 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime41⟩, 1)] (by decide) (by decide)

theorem p745247401 : Nat.Prime 745247401 :=
  pratt 745247401 11
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 2), (⟨_, p1009⟩, 1), (⟨_, p1231⟩, 1)] (by decide) (by decide)

theorem p1156588194476753 : Nat.Prime 1156588194476753 :=
  pratt 1156588194476753 3
    [(⟨_, prime2⟩, 4), (⟨_, p96997⟩, 1), (⟨_, p745247401⟩, 1)] (by decide) (by decide)

theorem p241607681463261656905183 : Nat.Prime 241607681463261656905183 :=
  pratt 241607681463261656905183 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 5), (⟨_, prime37⟩, 1), (⟨_, p11617⟩, 1), (⟨_, p1156588194476753⟩, 1)] (by decide) (by decide)

theorem p15462891613648746041931713 : Nat.Prime 15462891613648746041931713 :=
  pratt 15462891613648746041931713 3
    [(⟨_, prime2⟩, 6), (⟨_, p241607681463261656905183⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p42260965547715496390905094752471441113979492989269 : Nat.Prime 42260965547715496390905094752471441113979492989269 :=
  pratt 42260965547715496390905094752471441113979492989269 14
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 2), (⟨_, prime19⟩, 1), (⟨_, prime23⟩, 1), (⟨_, prime59⟩, 1), (⟨_, prime181⟩, 1), (⟨_, p1291⟩, 1), (⟨_, p366221⟩, 1), (⟨_, p34408417⟩, 1), (⟨_, p15462891613648746041931713⟩, 1)] (by decide) (by decide)

theorem p1697 : Nat.Prime 1697 :=
  pratt 1697 3
    [(⟨_, prime2⟩, 5), (⟨_, prime53⟩, 1)] (by decide) (by decide)

theorem p3083 : Nat.Prime 3083 :=
  pratt 3083 2
    [(⟨_, prime2⟩, 1), (⟨_, prime23⟩, 1), (⟨_, prime67⟩, 1)] (by decide) (by decide)

theorem p911 : Nat.Prime 911 := by norm_num

theorem p218641 : Nat.Prime 218641 :=
  pratt 218641 14
    [(⟨_, prime2⟩, 4), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, p911⟩, 1)] (by decide) (by decide)

theorem p1348140407 : Nat.Prime 1348140407 :=
  pratt 1348140407 5
    [(⟨_, prime2⟩, 1), (⟨_, p3083⟩, 1), (⟨_, p218641⟩, 1)] (by decide) (by decide)

theorem p18873965699 : Nat.Prime 18873965699 :=
  pratt 18873965699 2
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, p1348140407⟩, 1)] (by decide) (by decide)

theorem p6149590999910977 : Nat.Prime 6149590999910977 :=
  pratt 6149590999910977 7
    [(⟨_, prime2⟩, 6), (⟨_, prime3⟩, 1), (⟨_, p1697⟩, 1), (⟨_, p18873965699⟩, 1)] (by decide) (by decide)

theorem p27529 : Nat.Prime 27529 :=
  pratt 27529 7
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 1), (⟨_, prime37⟩, 1)] (by decide) (by decide)

theorem p421 : Nat.Prime 421 := by norm_num

theorem p375533 : Nat.Prime 375533 :=
  pratt 375533 2
    [(⟨_, prime2⟩, 2), (⟨_, prime223⟩, 1), (⟨_, p421⟩, 1)] (by decide) (by decide)

theorem p829 : Nat.Prime 829 := by norm_num

theorem p42227 : Nat.Prime 42227 :=
  pratt 42227 2
    [(⟨_, prime2⟩, 1), (⟨_, prime43⟩, 1), (⟨_, p491⟩, 1)] (by decide) (by decide)

theorem p70012367 : Nat.Prime 70012367 :=
  pratt 70012367 5
    [(⟨_, prime2⟩, 1), (⟨_, p829⟩, 1), (⟨_, p42227⟩, 1)] (by decide) (by decide)

theorem p2473 : Nat.Prime 2473 :=
  pratt 2473 5
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime103⟩, 1)] (by decide) (by decide)

theorem p18013 : Nat.Prime 18013 :=
  pratt 18013 2
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime19⟩, 1), (⟨_, prime79⟩, 1)] (by decide) (by decide)

theorem p10987931 : Nat.Prime 10987931 :=
  pratt 10987931 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime61⟩, 1), (⟨_, p18013⟩, 1)] (by decide) (by decide)

theorem p82334654689891 : Nat.Prime 82334654689891 :=
  pratt 82334654689891 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime101⟩, 1), (⟨_, p2473⟩, 1), (⟨_, p10987931⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p238372396590879398122647067720517 : Nat.Prime 238372396590879398122647067720517 :=
  pratt 238372396590879398122647067720517 2
    [(⟨_, prime2⟩, 2), (⟨_, p27529⟩, 1), (⟨_, p375533⟩, 1), (⟨_, p70012367⟩, 1), (⟨_, p82334654689891⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p10100001011000101000110101011011011101111110100101011 : Nat.Prime 10100001011000101000110101011011011101111110100101011 :=
  pratt 10100001011000101000110101011011011101111110100101011 2
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime53⟩, 1), (⟨_, p6149590999910977⟩, 1), (⟨_, p238372396590879398122647067720517⟩, 1)] (by decide) (by decide)

theorem p211 : Nat.Prime 211 := by norm_num

theorem p61613 : Nat.Prime 61613 :=
  pratt 61613 2
    [(⟨_, prime2⟩, 2), (⟨_, prime73⟩, 1), (⟨_, p211⟩, 1)] (by decide) (by decide)

theorem p23291 : Nat.Prime 23291 :=
  pratt 23291 6
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime17⟩, 1), (⟨_, prime137⟩, 1)] (by decide) (by decide)

theorem p22825181 : Nat.Prime 22825181 :=
  pratt 22825181 3
    [(⟨_, prime2⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime7⟩, 2), (⟨_, p23291⟩, 1)] (by decide) (by decide)

theorem p182601449 : Nat.Prime 182601449 :=
  pratt 182601449 3
    [(⟨_, prime2⟩, 3), (⟨_, p22825181⟩, 1)] (by decide) (by decide)

theorem p1460811593 : Nat.Prime 1460811593 :=
  pratt 1460811593 3
    [(⟨_, prime2⟩, 3), (⟨_, p182601449⟩, 1)] (by decide) (by decide)

theorem p257102840369 : Nat.Prime 257102840369 :=
  pratt 257102840369 6
    [(⟨_, prime2⟩, 4), (⟨_, prime11⟩, 1), (⟨_, p1460811593⟩, 1)] (by decide) (by decide)

theorem p425866145431466316149 : Nat.Prime 425866145431466316149 :=
  pratt 425866145431466316149 2
    [(⟨_, prime2⟩, 2), (⟨_, prime11⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime47⟩, 1), (⟨_, p61613⟩, 1), (⟨_, p257102840369⟩, 1)] (by decide) (by decide)

theorem p1481 : Nat.Prime 1481 :=
  pratt 1481 3
    [(⟨_, prime2⟩, 3), (⟨_, prime5⟩, 1), (⟨_, prime37⟩, 1)] (by decide) (by decide)

theorem p271 : Nat.Prime 271 := by norm_num

theorem p95393 : Nat.Prime 95393 :=
  pratt 95393 3
    [(⟨_, prime2⟩, 5), (⟨_, prime11⟩, 1), (⟨_, p271⟩, 1)] (by decide) (by decide)

theorem p139201 : Nat.Prime 139201 :=
  pratt 139201 21
    [(⟨_, prime2⟩, 6), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 2), (⟨_, prime29⟩, 1)] (by decide) (by decide)

theorem p618052441 : Nat.Prime 618052441 :=
  pratt 618052441 11
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime37⟩, 1), (⟨_, p139201⟩, 1)] (by decide) (by decide)

theorem p2790813651918491968987 : Nat.Prime 2790813651918491968987 :=
  pratt 2790813651918491968987 5
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime761⟩, 1), (⟨_, p1481⟩, 1), (⟨_, p95393⟩, 1), (⟨_, p618052441⟩, 1)] (by decide) (by decide)

theorem p11163254607673967875949 : Nat.Prime 11163254607673967875949 :=
  pratt 11163254607673967875949 2
    [(⟨_, prime2⟩, 2), (⟨_, p2790813651918491968987⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p3003809856622568518833744725212849684319964168643 : Nat.Prime 3003809856622568518833744725212849684319964168643 :=
  pratt 3003809856622568518833744725212849684319964168643 2
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, prime31⟩, 1), (⟨_, prime43⟩, 1), (⟨_, prime79⟩, 1), (⟨_, p425866145431466316149⟩, 1), (⟨_, p11163254607673967875949⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p1513920167737774533492207341507276240897261940996073 : Nat.Prime 1513920167737774533492207341507276240897261940996073 :=
  pratt 1513920167737774533492207341507276240897261940996073 15
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 2), (⟨_, prime7⟩, 1), (⟨_, p3003809856622568518833744725212849684319964168643⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p1432168478679934708683628145065883323888809796182285059 : Nat.Prime 1432168478679934708683628145065883323888809796182285059 :=
  pratt 1432168478679934708683628145065883323888809796182285059 7
    [(⟨_, prime2⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime43⟩, 1), (⟨_, p1513920167737774533492207341507276240897261940996073⟩, 1)] (by decide) (by decide)

theorem p967 : Nat.Prime 967 := by norm_num

theorem p23209 : Nat.Prime 23209 :=
  pratt 23209 31
    [(⟨_, prime2⟩, 3), (⟨_, prime3⟩, 1), (⟨_, p967⟩, 1)] (by decide) (by decide)

theorem p1823 : Nat.Prime 1823 :=
  pratt 1823 5
    [(⟨_, prime2⟩, 1), (⟨_, p911⟩, 1)] (by decide) (by decide)

theorem p10939 : Nat.Prime 10939 :=
  pratt 10939 3
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p1823⟩, 1)] (by decide) (by decide)

theorem p2248519873031 : Nat.Prime 2248519873031 :=
  pratt 2248519873031 11
    [(⟨_, prime2⟩, 1), (⟨_, prime5⟩, 1), (⟨_, prime23⟩, 1), (⟨_, prime31⟩, 1), (⟨_, prime127⟩, 1), (⟨_, prime227⟩, 1), (⟨_, p10939⟩, 1)] (by decide) (by decide)

theorem p2003 : Nat.Prime 2003 :=
  pratt 2003 5
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, prime11⟩, 1), (⟨_, prime13⟩, 1)] (by decide) (by decide)

theorem p4007 : Nat.Prime 4007 :=
  pratt 4007 5
    [(⟨_, prime2⟩, 1), (⟨_, p2003⟩, 1)] (by decide) (by decide)

theorem p267353 : Nat.Prime 267353 :=
  pratt 267353 3
    [(⟨_, prime2⟩, 3), (⟨_, prime23⟩, 1), (⟨_, prime1453⟩, 1)] (by decide) (by decide)

theorem p98993 : Nat.Prime 98993 :=
  pratt 98993 3
    [(⟨_, prime2⟩, 4), (⟨_, prime23⟩, 1), (⟨_, p269⟩, 1)] (by decide) (by decide)

theorem p2897 : Nat.Prime 2897 :=
  pratt 2897 3
    [(⟨_, prime2⟩, 4), (⟨_, prime181⟩, 1)] (by decide) (by decide)

theorem p17383 : Nat.Prime 17383 :=
  pratt 17383 5
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 1), (⟨_, p2897⟩, 1)] (by decide) (by decide)

theorem p11750909 : Nat.Prime 11750909 :=
  pratt 11750909 2
    [(⟨_, prime2⟩, 2), (⟨_, prime13⟩, 2), (⟨_, p17383⟩, 1)] (by decide) (by decide)

theorem p1911050330671 : Nat.Prime 1911050330671 :=
  pratt 1911050330671 6
    [(⟨_, prime2⟩, 1), (⟨_, prime3⟩, 2), (⟨_, prime5⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime139⟩, 1), (⟨_, p11750909⟩, 1)] (by decide) (by decide)

theorem p1958949277581651341963549 : Nat.Prime 1958949277581651341963549 :=
  pratt 1958949277581651341963549 2
    [(⟨_, prime2⟩, 2), (⟨_, prime11⟩, 1), (⟨_, prime13⟩, 1), (⟨_, prime43⟩, 1), (⟨_, p421⟩, 1), (⟨_, p98993⟩, 1), (⟨_, p1911050330671⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p29380259742408595097427262194780107 : Nat.Prime 29380259742408595097427262194780107 :=
  pratt 29380259742408595097427262194780107 2
    [(⟨_, prime2⟩, 1), (⟨_, prime7⟩, 1), (⟨_, p4007⟩, 1), (⟨_, p267353⟩, 1), (⟨_, p1958949277581651341963549⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p1292731428665978184286799536570324709 : Nat.Prime 1292731428665978184286799536570324709 :=
  pratt 1292731428665978184286799536570324709 2
    [(⟨_, prime2⟩, 2), (⟨_, prime11⟩, 1), (⟨_, p29380259742408595097427262194780107⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem p131956356859807386250777405024493135451219537385261159117 : Nat.Prime 131956356859807386250777405024493135451219537385261159117 :=
  pratt 131956356859807386250777405024493135451219537385261159117 5
    [(⟨_, prime2⟩, 2), (⟨_, prime3⟩, 1), (⟨_, prime163⟩, 1), (⟨_, p23209⟩, 1), (⟨_, p2248519873031⟩, 1), (⟨_, p1292731428665978184286799536570324709⟩, 1)] (by decide) (by decide)

-- Source: https://oeis.org/A086884 and https://primepuzzles.net/puzzles/puzz_536.htm
-- Andreas Höglund (2008): 1000000010000011110100010001000101001010110111001
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem value11 : A374167 (Nat.count Nat.Prime 282607273285049 + 1) = 11 := by
  apply at_index_of_pattern 11 282607273285049 (by decide)
  · intro b hb
    fin_cases b
    · norm_num at hb
    · norm_num at hb
    · exact p282607273285049
    · exact p79778625518755688566231
    · exact p79229371832366624481423213889
    · exact p3552722774474136829853851572738251
    · exact p22452271075192681829172827769361612489
    · exact p36703374584162999724319518312214797399919
    · exact p22300746527764412640615739824336532064473601
    · exact p6362685588945084624279669878873489108009248579
    · exact p1000000010000011110100010001000101001010110111001
    · exact p97017234237464999090723789551739711663815588649159
  · change ¬ Nat.Prime 6319748729976991725084799189099955937359448461796289
    exact composite _ (by decide)

-- Jim Viebke (2022): 10100001011000101000110101011011011101111110100101011
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem value12 : A374167 (Nat.count Nat.Prime 5678228814363947 + 1) = 12 := by
  apply at_index_of_pattern 12 5678228814363947 (by decide)
  · intro b hb
    fin_cases b
    · norm_num at hb
    · norm_num at hb
    · exact p5678228814363947
    · exact p7182373369076078560696363
    · exact p21551394938288350689430921610309
    · exact p2309293677550186597171330299375393881
    · exact p29906514580824071121844506525456400608319
    · exact p89923361635195477013169537997440980347877207
    · exact p92771144347686777516300137625571104334947582473
    · exact p42260965547715496390905094752471441113979492989269
    · exact p10100001011000101000110101011011011101111110100101011
    · exact p1432168478679934708683628145065883323888809796182285059
    · exact p131956356859807386250777405024493135451219537385261159117
  · change ¬ Nat.Prime 8464796925606551530766977421873448346565029813972573631633
    exact composite _ (by decide)

theorem at_index_exists (n p : ℕ) (h : A374167 (Nat.count Nat.Prime p + 1) = n) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n :=
  ⟨Nat.count Nat.Prime p + 1, Nat.le_add_left _ _, h⟩

theorem extra_cases (n : ℕ) (hl : 11 ≤ n) (hu : n ≤ 12) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  interval_cases n
  · exact at_index_exists 11 282607273285049 value11
  · exact at_index_exists 12 5678228814363947 value12

theorem through_twelve (n : ℕ) (top : n ≤ 12) (bottom : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  by_cases h : n ≤ 10
  · exact through_ten n h bottom
  · exact extra_cases n (by omega) top

theorem power_gap (n p j : ℕ) (hp : p < 4^j)
    (test : p ∈ {p : ℕ | 2 ≤ p ∧ ¬ (baseVal p (n+1)).Prime ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ n →
          ∀ q : ℕ, q.Prime → q ≤ n^j → q ∣ baseVal p b → q = baseVal p b}) :
    ∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime := by
  intro b hb hbn
  have large : 2 ≤ baseVal p b := by
    refine test.1.trans ?_
    simpa only [baseVal, Nat.ofDigits_digits] using Nat.ofDigits_monotone (Nat.digits 2 p) hb
  have len : (Nat.digits 2 p).length ≤ 2*j := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 2) p).mpr
    rwa [pow_mul]
  have upper : baseVal p b < (n^j)^2 := by
    calc
      _ < b ^ (Nat.digits 2 p).length :=
        Nat.ofDigits_lt_base_pow_length hb fun _ h => (Nat.digits_lt_base (by decide) h).trans_le hb
      _ ≤ b ^ (2*j) := Nat.pow_le_pow_right (by omega) len
      _ ≤ n ^ (2*j) := Nat.pow_le_pow_left hbn _
      _ = _ := by rw [mul_comm, pow_mul]
  by_contra hn
  have hs := (Nat.minFac_sq_le_self (by omega) hn).trans_lt upper
  have hf : (baseVal p b).minFac ≤ n^j := by
    by_contra! h
    exact hs.not_ge (Nat.pow_le_pow_left h.le _)
  have hq : (baseVal p b).minFac.Prime := Nat.minFac_prime (by omega)
  exact hn ((test.2.2 b hb hbn _ hq hf (Nat.minFac_dvd _)) ▸ hq)

theorem from_growth (local_ok : H1) (growth : H2) (n : ℕ) (lo : 13 ≤ n) (hi : n ≤ 100) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  let T := fun j : ℕ => {p : ℕ | 2 ≤ p ∧ ¬ (baseVal p (n+1)).Prime ∧
        ∀ b : ℕ, 2 ≤ b → b ≤ n →
          ∀ q : ℕ, q.Prime → q ≤ n^j → q ∣ baseVal p b → q = baseVal p b}
  by_contra missing
  have lower (j : ℕ) : 4^j ≤ sInf (T j) := by
    by_contra! h
    have test : sInf (T j) ∈ T j := Nat.sInf_mem (local_ok n lo hi j)
    apply missing
    exact index_of_pattern n (sInf (T j)) (by omega)
      (fun b hb => power_gap n _ j h test _ hb (Nat.le_of_lt_succ b.isLt)) test.2.1
  apply growth n lo hi
  have hg : Summable (fun j : ℕ => ((1 : ℝ) / 4) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply hg.of_nonneg_of_le
  · intro j
    positivity
  intro j
  change 1 / (((sInf (T j) : ℕ) : ℝ) + 1) ≤ ((1 : ℝ) / 4)^j
  rw [div_pow, one_pow]
  have hl : (4 : ℝ)^j ≤ sInf (T j) := by exact_mod_cast lower j
  exact one_div_le_one_div_of_le (by positivity) (hl.trans (le_add_of_nonneg_right (by norm_num)))

theorem main : H1 → H2 → OMA.R_oeis_a374264_R1.H1 := by
  intro local_ok growth n hi lo
  by_cases h : n ≤ 12
  · exact through_twelve n h lo
  · exact from_growth local_ok growth n (by omega) hi

end OMA.R_oeis_a374264_R1_H1_R2
