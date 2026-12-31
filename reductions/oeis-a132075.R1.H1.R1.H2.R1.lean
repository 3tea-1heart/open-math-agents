import OMAReductions.R_oeis_a132075_R1_H1_R1

-- Reduction oeis-a132075.R1.H1.R1.H2.R1 of step oeis-a132075.R1.H1.R1.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Dyadic restarts from sparse failures of prime divisibility

Sources: https://oeis.org/A132075 and https://oeis.org/A088643.
The loss criterion, short descent and the common restart problem come
from PR #391322. A132075 board notes 730883 and 1904325 discuss overlap
of tails and agreement of consecutive rows.

D is the difference of squares minus the sum of the available edge
labels up to the queried depth. We stop at the last actual edge, even
for an incomplete row. A shell consists of starts in [2^j, 2^(j+1)).

The three open tests use only the left endpoints, an upper tail bound
on the losses, and a one-way divisibility test between neighbors.
No positive lower density of good shells is assumed.

Under the separate short descent hypothesis, finite_tests gives an
equivalent condition with prime powers bounded logarithmically in the
height range. The lcm estimate is Mathlib's result in Chebyshev.
The final two theorems give an alternative interpretation of tightness.
-/

open Finset OMA.S_oeis_a132075
open scoped Classical
namespace OMA.R_oeis_a132075_R1_H1_R1_H2_R1

/-- For arbitrarily high fixed k, dyadic starts hit k on a set
of exponents of positive upper density. -/
def H1 : Prop :=
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  ∀ K : ℕ, ∃ k ≥ K, 0 < k ∧ ∃ c : ℕ, 0 < c ∧
    ∀ M : ℕ, ∃ N ≥ M, N ≤ c * #{j ∈ range N | A k j}

/-- For each height, the maxima of the losses in shells are tight
in upper density. The bound C may depend on the error tolerance. -/
def H2 : Prop :=
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let L := fun (k C j : ℕ) =>
    ∃ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ C < D n k r
  ∀ k : ℕ, 0 < k → ∀ d : ℕ, 0 < d → ∃ C M : ℕ,
    ∀ N ≥ M, d * #{j ∈ range N | L k C j} ≤ N

/-- At each fixed height there are arbitrarily large primes p for which
only a zero-density set of shells contain a loss divisible by p followed
within the shell by a loss not divisible by p. -/
def H3 : Prop :=
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let F := fun (k p j : ℕ) =>
    ∃ n, 2^j ≤ n ∧ n+1 < 2 * 2^j ∧ ∃ r s, IsRow n r ∧ IsRow (n+1) s ∧
      p ∣ D n k r ∧ ¬ p ∣ D (n+1) k s
  ∀ k : ℕ, 0 < k → ∀ P : ℕ, ∃ p ≥ P, p.Prime ∧
    ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ N ≥ M, d * #{j ∈ range N | F k p j} ≤ N

variable {n k b : ℕ} {r : List ℕ}

/-- A zero still detects a genuine cut with the truncated edge sum.
If the row stops too soon the loss is strictly positive. -/
theorem zero_iff (row : IsRow n r) (pos : 0 < k) (le : k ≤ n) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  D n k r = 0 ↔ n-k < r.length ∧
    (∑ i ∈ range (n-k), (r.getD i 0 + r.getD (i+1) 0)) + k^2 = n^2 := by
  intro D
  have rl : 0 < r.length := by
    by_contra! h
    have e := List.length_eq_zero_iff.mp (show r.length = 0 by omega)
    simpa [e] using row.2.1
  let d := min (n-k) (r.length-1)
  have dk : d ≤ n-k := min_le_left _ _
  have length : d < r.length := by unfold d; omega
  have z := OMA.R_oeis_a132075_R1_H1_R1.two_losses row (d:=d) (by omega) length
  have ub : (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 ≤ n^2 := by
    dsimp only at z
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) z)
  change n^2 - (k^2 + ∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) = 0 ↔ _
  by_cases h : n-k < r.length
  · have e : d = n-k := min_eq_left (by omega)
    rw [e,show n-(n-k)=k by omega] at ub
    rw [e]
    omega
  have lt : k < n-d := by omega
  have strict : k^2 < (n-d)^2 := Nat.pow_lt_pow_left lt (by decide)
  omega

/-- A restart at b bounds all the losses at lower heights, uniformly
in the start, even where the lower query would run past the last entry. -/
theorem below (le : k ≤ b) (bn : b ≤ n) (len : n-b < r.length)
    (eq : (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2) :
    let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
    D n k r ≤ b^2-k^2 := by
  intro D
  have sb : range (n-b) ⊆ range (min (n-k) (r.length-1)) := range_mono (by omega)
  have s := sum_le_sum_of_subset_of_nonneg (f:=fun i => r.getD i 0 + r.getD (i+1) 0)
    sb (by intros; omega)
  unfold D
  omega

/- Finite estimate: each lost left-endpoint witness requires either a
large value in its shell or a single downward change in divisibility.
The same adjacent pair works simultaneously for all primes over C. -/

theorem first_change (k j C : ℕ) (pos : 0 < k) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  let L := fun (k C j : ℕ) =>
    ∃ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ C < D n k r
  let G := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∀ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ n-k < r.length ∧
      (∑ i ∈ range (n-k), (r.getD i 0 + r.getD (i+1) 0)) + k^2 = n^2
  A k j → ¬ G k j → ¬ L k C j →
    ∃ n, 2^j ≤ n ∧ n+1 < 2 * 2^j ∧ ∃ r s, IsRow n r ∧ IsRow (n+1) s ∧
      D n k r = 0 ∧ 0 < D (n+1) k s ∧ D (n+1) k s ≤ C ∧
      ∀ p > C, p ∣ D n k r ∧ ¬ p ∣ D (n+1) k s := by
  intro D A L G
  rintro ⟨le,r0,h0,e0⟩ miss small
  by_contra none
  apply miss
  refine ⟨le,?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := mem_Ico.mp hm
  have walk : ∀ a, 2^j ≤ a → a < 2 * 2^j → ∃ t, IsRow a t ∧ D a k t = 0 := by
    intro a lower
    induction a, lower using Nat.le_induction with
    | base => exact fun _ => ⟨r0,h0,e0⟩
    | succ a ha ih =>
      intro upper
      obtain ⟨t,row,e⟩ := ih (by omega)
      obtain ⟨s,hs⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=a+1) (by omega)
      refine ⟨s,hs,?_⟩
      by_contra ne
      apply none
      have lim : D (a+1) k s ≤ C := le_of_not_gt fun g =>
        small ⟨a+1,mem_Ico.mpr ⟨by omega,upper⟩,s,hs,g⟩
      refine ⟨a,ha,upper,t,s,row,hs,e,Nat.pos_of_ne_zero ne,lim,?_⟩
      intro p hp
      rw [e]
      exact ⟨dvd_zero _,fun h => (not_le.mpr hp)
        (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h) lim)⟩
  obtain ⟨t,row,e⟩ := walk m lo hi
  exact ⟨t,row,(zero_iff row pos (by omega)).mp e⟩

theorem count_shells (k C p N : ℕ) (pos : 0 < k) (big : C < p) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  let L := fun (k C j : ℕ) =>
    ∃ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ C < D n k r
  let F := fun (k p j : ℕ) =>
    ∃ n, 2^j ≤ n ∧ n+1 < 2 * 2^j ∧ ∃ r s, IsRow n r ∧ IsRow (n+1) s ∧
      p ∣ D n k r ∧ ¬ p ∣ D (n+1) k s
  let G := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∀ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ n-k < r.length ∧
      (∑ i ∈ range (n-k), (r.getD i 0 + r.getD (i+1) 0)) + k^2 = n^2;
  (#{j ∈ range N | A k j} ≤ #{j ∈ range N | G k j} +
    #{j ∈ range N | L k C j} + #{j ∈ range N | F k p j}) := by
  intro D A L F G
  have sub : {j ∈ range N | A k j} ⊆
      ({j ∈ range N | G k j} ∪ {j ∈ range N | L k C j}) ∪ {j ∈ range N | F k p j} := by
    intro j hj
    obtain ⟨r,a⟩ := mem_filter.mp hj
    by_cases g : G k j
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨r,g⟩))
    by_cases l : L k C j
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨r,l⟩))
    obtain ⟨n,lo,hi,t,s,row,hs,_,_,_,flip⟩ := first_change k j C pos a g l
    exact mem_union_right _ (mem_filter.mpr ⟨r,n,lo,hi,t,s,row,hs,flip p big⟩)
  have cg := card_union_le {j ∈ range N | G k j} {j ∈ range N | L k C j}
  have aux := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right cg #{j ∈ range N | F k p j}))
  convert aux using 1 <;> congr!

private theorem absorb (N c a g l f : ℕ) (h : N ≤ c * a) (count : a ≤ g+l+f)
    (hl : 4*c*l ≤ N) (hf : 4*c*f ≤ N) : N ≤ 2*c*g := by
  have y := Nat.mul_le_mul_left c count
  rw [mul_add,mul_add] at y
  rw [mul_assoc] at hl hf ⊢
  omega

/-- In fact each anchor of upper density at least 1/c gives full dyadic
shells at the same height with upper density at least 1/(2c). -/
theorem concentrate (tight : H2) (tests : H3) (k c : ℕ) (pos : 0 < k) (cp : 0 < c) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  let G := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∀ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ n-k < r.length ∧
      (∑ i ∈ range (n-k), (r.getD i 0 + r.getD (i+1) 0)) + k^2 = n^2
  (∀ M : ℕ, ∃ N ≥ M, N ≤ c * #{j ∈ range N | A k j}) →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2*c * #{j ∈ range N | G k j} := by
  intro D A G hits M
  obtain ⟨C,M₁,rare⟩ := tight k pos (4*c) (by omega)
  obtain ⟨p,hp,_,flips⟩ := tests k pos (C+1)
  obtain ⟨M₂,sparse⟩ := flips (4*c) (by omega)
  obtain ⟨N,hn,ok⟩ := hits (M+M₁+M₂)
  exact ⟨N,by omega,absorb _ _ _ _ _ _ ok (count_shells k C p N pos hp)
    (rare N (by omega)) (sparse N (by omega))⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a132075_R1_H1_R1.H2 := by
  intro anchors tight tests K
  obtain ⟨k,ge,pos,c,cp,hits⟩ := anchors K
  obtain ⟨N,large,count⟩ := concentrate tight tests k c pos cp hits 1
  have ne := (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (show 0 < N by omega) count))
  obtain ⟨j,hj⟩ := card_pos.mp ne
  obtain ⟨_,low,all⟩ := mem_filter.mp hj
  exact ⟨k,2^j,ge,low,all⟩

/-- The count difference between successful anchor exponents and entire
successful shells is sublinear. No positive density is needed here. -/
theorem negligible (tight : H2) (tests : H3) (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  let G := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∀ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧ n-k < r.length ∧
      (∑ i ∈ range (n-k), (r.getD i 0 + r.getD (i+1) 0)) + k^2 = n^2
  ∃ M : ℕ, ∀ N ≥ M,
    d * (#{j ∈ range N | A k j} - #{j ∈ range N | G k j}) ≤ N := by
  intro D A G
  obtain ⟨C,M,large⟩ := tight k hk (2*d) (by omega)
  obtain ⟨p,hp,_,s⟩ := tests k hk (C+1)
  obtain ⟨T,flips⟩ := s (2*d) (by omega)
  refine ⟨M+T,?_⟩
  intro N hn
  have t := count_shells k C p N hk hp
  dsimp only at t
  rw [Nat.add_assoc] at t
  have z := Nat.mul_le_mul_left d (Nat.sub_le_iff_le_add'.mpr t)
  rw [mul_add] at z
  have a := large N (by omega)
  have b' := flips N (by omega)
  dsimp only at a b'
  rw [mul_assoc] at a b'
  exact z.trans (by omega)

/-- A finite counting lemma, used to choose a single height for an
unbounded sequence of sample sizes. -/
private theorem pigeon {α : Type} (S : Finset α) (ne : S.Nonempty) (start : ℕ)
    (A : α → ℕ → Prop)
    (cover : ∀ j ≥ start, ∃ k ∈ S, A k j) :
    ∃ k ∈ S, ∀ M : ℕ, ∃ N ≥ M, N ≤ 2*S.card * #{j ∈ range N | A k j} := by
  by_contra! neg
  have h : ∀ k, ∃ m, k ∈ S → ∀ N ≥ m, 2*S.card * #{j ∈ range N | A k j} < N := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨m,u⟩ := neg k hk
      exact ⟨m,fun _ => u⟩
    exact ⟨0,fun here => (hk here).elim⟩
  choose m bound using h
  obtain ⟨z,_,hz⟩ := exists_max_image S m ne
  let N := m z + 2*start + 1
  let f := fun k => {j ∈ range N | A k j}
  have sub : Ico start N ⊆ S.biUnion f := by
    intro j hj
    obtain ⟨l,u⟩ := mem_Ico.mp hj
    obtain ⟨k,hk,ok⟩ := cover j l
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_range.mpr u,ok⟩⟩
  obtain ⟨k,hk,top⟩ := exists_max_image S (fun k => (f k).card) ne
  have lo := (card_le_card sub).trans <| (card_biUnion_le).trans
    (sum_le_sum top)
  rw [Nat.card_Ico,sum_const,smul_eq_mul] at lo
  have hi : 2*S.card * (f k).card < N :=
    bound k hk N ((hz k hk).trans (by unfold N; omega))
  rw [mul_assoc] at hi
  unfold N at lo hi
  omega

private theorem power (j : ℕ) : j ≤ 2^j := (Nat.lt_two_pow_self (n:=j)).le

/-- Every row entering a fixed crossing range has a cut there. -/
theorem crossing_range (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  ∃ T > 0, ∀ K ≥ T, ∀ n ≥ K, ∀ r, IsRow n r →
    ∃ b ∈ Ico K (2*K), b ≤ n ∧ D n b r = 0 := by
  intro D
  obtain ⟨T,pos,cr⟩ := OMA.R_oeis_a132075_R1_H1_R1.crossing short
  refine ⟨T,pos,?_⟩
  intro K ge n hn t row
  obtain ⟨m,mem,le,lt,top,tail⟩ := cr K ge n hn t row
  have high := (mem_Ico.mp mem).1
  have eq := OMA.R_oeis_a132075_R1_H1_R1.equality_iff row (d:=n-m) (by omega) lt
  rw [show n-(n-m)=m by omega] at eq
  refine ⟨m,mem,le,(zero_iff row (by omega) le).mpr ⟨lt,eq.mpr ⟨top,?_⟩⟩⟩
  have a := tail.2.1
  rw [List.getD_eq_getElem?_getD,← List.head?_drop,a]
  rfl

/-- Short descent alone gives an anchor of upper density ≥ 1/(2K)
somewhere between K and 2K for each sufficiently large K. -/
theorem many_anchors (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let A := fun (k j : ℕ) =>
    k ≤ 2^j ∧ ∃ r, IsRow (2^j) r ∧ D (2^j) k r = 0
  ∃ T > 0, ∀ K ≥ T, ∃ k ∈ Ico K (2*K),
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2*K * #{j ∈ range N | A k j} := by
  intro D A
  obtain ⟨T,pos,cr⟩ := crossing_range short
  refine ⟨T,pos,?_⟩
  intro K ge
  have ne : (Ico K (2*K)).Nonempty := ⟨K,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have cover : ∀ j ≥ K, ∃ k ∈ Ico K (2*K), A k j := by
    intro j hj
    obtain ⟨t,row⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=2^j) (by positivity)
    obtain ⟨m,mem,le,e⟩ := cr K ge _ (hj.trans (power j)) t row
    exact ⟨m,mem,le,t,row,e⟩
  have z := pigeon _ ne _ _ cover
  rw [Nat.card_Ico,show 2*K-K=K by omega] at z
  convert z using 1
  congr!

theorem anchors_of_short (short : OMA.R_oeis_a132075_R1_H1_R1.H1) : H1 := by
  obtain ⟨T,pt,h⟩ := many_anchors short
  unfold H1
  intro D A K
  obtain ⟨k,mem,hit⟩ := h (K+T) (by omega)
  have lo := (mem_Ico.mp mem).1
  exact ⟨k,by omega,by omega,2*(K+T),by omega,hit⟩

private theorem scarce (Q : ℕ → Prop) (d m : ℕ)
    (stop : ∀ j ≥ m, ¬ Q j) :
    ∃ M : ℕ, ∀ N ≥ M, d * #{j ∈ range N | Q j} ≤ N := by
  refine ⟨d*m,?_⟩
  intro N bound
  have sub : {j ∈ range N | Q j} ⊆ range m := by
    intro j hj
    exact mem_range.mpr (lt_of_not_ge fun le => stop j le (mem_filter.mp hj).2)
  exact (Nat.mul_le_mul_left d ((card_le_card sub).trans (card_range m).le)).trans bound

/-- A uniform bound from the same crossing, without a dyadic-block
or convergence hypothesis. -/
theorem uniform_loss (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  ∃ T > 0, ∀ K ≥ T, ∀ n ≥ K, ∀ r, IsRow n r → ∀ k ≤ K,
    D n k r ≤ (2*K-1)^2-k^2 := by
  intro D
  obtain ⟨T,pos,cr⟩ := crossing_range short
  refine ⟨T,pos,?_⟩
  intro K high n ge t row a low
  obtain ⟨m,mem,le,e⟩ := cr K high n ge t row
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  obtain ⟨len,eq⟩ := (zero_iff row (by omega) le).mp e
  exact (below (low.trans lo) le len eq).trans
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) _) _)

theorem tight_of_short (short : OMA.R_oeis_a132075_R1_H1_R1.H1) : H2 := by
  obtain ⟨T,_,ub⟩ := uniform_loss short
  unfold H2
  intro D L k _ d _
  let K := k+T
  let C := (2*K-1)^2-k^2
  refine ⟨C,?_⟩
  have stopped : ∀ j ≥ K, ¬ L k C j := by
    rintro j hj ⟨n,mem,t,row,large⟩
    have h := (hj.trans (power j)).trans (mem_Ico.mp mem).1
    exact (not_lt_of_ge (ub K (by unfold K; omega) n h t row k (by unfold K; omega))) large
  exact scarce _ d K stopped

/-- Exact translation of the *truncated* loss across a restart. -/
theorem translate (lo : k ≤ b)
    (le : b ≤ n) (hr : n-b < r.length)
    (cut : (∑ i ∈ range (n-b), (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2) :
    let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
    D n k r = D b k (r.drop (n-b)) := by
  intro D
  let d := n-b
  let s := r.drop d
  let u := min (b-k) (s.length-1)
  have len : s.length = r.length-d := List.length_drop
  have e : min (n-k) (r.length-1) = d + u := by
    unfold u
    unfold d at len ⊢
    omega
  have tr (i : ℕ) : s.getD i 0 = r.getD (d+i) 0 := by
    simp only [s,List.getD_eq_getElem?_getD,List.getElem?_drop]
  change D n k r = D b k s
  unfold D
  rw [e,sum_range_add]
  have z : (∑ i ∈ range u, (r.getD (d+i) 0 + r.getD (d+i+1) 0)) =
      ∑ i ∈ range u, (s.getD i 0 + s.getD (i+1) 0) := by
    simp_rw [tr,← Nat.add_assoc d]
  rw [z]
  change (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + b^2 = n^2 at cut
  unfold u
  omega

/-- Under the two parent hypotheses the losses themselves stabilize
at every fixed query. -/
theorem stable (short : OMA.R_oeis_a132075_R1_H1_R1.H1) (common : OMA.R_oeis_a132075_R1_H1_R1.H2) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  ∀ k : ℕ, ∃ M v : ℕ, ∀ n ≥ M, ∀ r, IsRow n r → D n k r = v := by
  intro D a
  obtain ⟨m,L,lo,le,t,_,h⟩ := OMA.R_oeis_a132075_R1_H1_R1.recurring short common a
  refine ⟨L,D m a t,?_⟩
  intro x large s row
  obtain ⟨len,e,eq⟩ := h x large s row
  exact (translate lo (le.trans large) len eq).trans (congrArg (D m a) e)

theorem tests_of_common (short : OMA.R_oeis_a132075_R1_H1_R1.H1) (common : OMA.R_oeis_a132075_R1_H1_R1.H2) :
    H3 := by
  unfold H3
  intro D F k _ P
  obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes P
  refine ⟨p,big,prime,?_⟩
  intro d _
  obtain ⟨M,v,constant⟩ := stable short common k
  have h : ∀ j ≥ M, ¬ F k p j := by
    rintro j hj ⟨x,lo,_,s,t,hs,ht,yes,no⟩
    have ge := (hj.trans (power j)).trans lo
    have e : D x k s = D (x+1) k t :=
      (constant _ ge _ hs).trans (constant _ (by omega) _ ht).symm
    exact no (e ▸ yes)
  exact scarce _ d M h

/-- Assuming the separate short-descent step, only the modular test
is needed. It is equivalent to the entire common restart step. -/
theorem tests_iff_common (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
    H3 ↔ OMA.R_oeis_a132075_R1_H1_R1.H2 :=
  ⟨main (anchors_of_short short) (tight_of_short short),tests_of_common short⟩

theorem tests_iff_limit (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
    H3 ↔ OMA.R_oeis_a132075_R1.H1 :=
  (tests_iff_common short).trans (OMA.R_oeis_a132075_R1_H1_R1.blocks_iff_limit short)

/-- Every positive loss below (4K)^2 has a nonzero residue for a
prime power at most 4(floor(log₂ K)+3). Only the largest allowed
power for each prime is needed. -/
theorem small_test (K v : ℕ) (hv : 0 < v) (ub : v < (4*K)^2) :
    let m := 4 * (Nat.log 2 K + 3)
    ∃ p ∈ m.primesLE, p ^ Nat.log p m ≤ m ∧ ¬ p ^ Nat.log p m ∣ v := by
  intro m
  let t := Nat.log 2 K + 3
  have bin : ∀ i : ℕ, 2 ≤ i → 4*i+1 ≤ 4^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have lb : 4^t ≤ m.lcmUpto := by
    have low : m+1 ≤ 4^t := bin t (by unfold t; omega)
    have y := Chebyshev.two_pow_le_mul_lcmUpto m
    have e : 2^m = 4^t * 4^t := by
      change 2^(4*t) = 4^t * 4^t
      rw [pow_mul,← mul_pow]
      rfl
    rw [e] at y
    exact Nat.le_of_mul_le_mul_left (y.trans (Nat.mul_le_mul_right _ low)) (by positivity)
  have bound : (4*K)^2 ≤ 4^t := by
    have z := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
    have w : 4*K ≤ 2^t := by
      rw [show t = (Nat.log 2 K).succ + 2 by unfold t; omega,pow_add]
      omega
    calc
      _ ≤ (2^t)^2 := Nat.pow_le_pow_left w _
      _ = 4^t := by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
  by_contra! bad
  have mt : 0 < m := by unfold m; omega
  have dv : m.lcmUpto ∣ v := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero m) hv.ne').mp
    intro p hp
    rw [Nat.factorization_lcmUpto m hp]
    by_cases h : p ≤ m
    · exact (hp.pow_dvd_iff_le_factorization hv.ne').mp
        (bad p (Nat.mem_primesLE.mpr ⟨h,hp⟩) (Nat.pow_log_le_self p mt.ne'))
    have z := Nat.pow_log_le_self p mt.ne'
    by_contra! fail
    exact h ((show p ≤ p ^ Nat.log p m from
      calc
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)).trans z)
  exact (not_lt_of_ge (Nat.le_of_dvd hv dv)) (ub.trans_le (bound.trans lb))

/-- If common restarts fail but short descent holds, every sufficiently
high interval [K,2K) contains a fixed query and one fixed small prime power
with a positive upper frequency of failing shells. A single such test
suffices for a fraction at least 1/(2K π(m)) along a subsequence. -/
theorem obstruction (short : OMA.R_oeis_a132075_R1_H1_R1.H1) (bad : ¬ OMA.R_oeis_a132075_R1_H1_R1.H2) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let F := fun (k p j : ℕ) =>
    ∃ n, 2^j ≤ n ∧ n+1 < 2 * 2^j ∧ ∃ r s, IsRow n r ∧ IsRow (n+1) s ∧
      p ∣ D n k r ∧ ¬ p ∣ D (n+1) k s
  ∃ T > 0, ∀ K ≥ T, let m := 4 * (Nat.log 2 K + 3)
    ∃ k ∈ Ico K (2*K), ∃ p ∈ m.primesLE, p ^ Nat.log p m ≤ m ∧
      ∀ M : ℕ, ∃ N ≥ M, N ≤ 2*(K*m.primeCounting) *
        #{j ∈ range N | F k (p ^ Nat.log p m) j} := by
  intro D F
  unfold OMA.R_oeis_a132075_R1_H1_R1.H2 at bad
  push Not at bad
  obtain ⟨a,absent⟩ := bad
  obtain ⟨u,pu,cross⟩ := crossing_range short
  obtain ⟨w,_,bounds⟩ := uniform_loss short
  refine ⟨a+u+w,by omega,?_⟩
  intro K hK m
  let S := (Ico K (2*K)) ×ˢ m.primesLE
  let test := fun (z : ℕ × ℕ) j => F z.1 (z.2 ^ Nat.log z.2 m) j
  have mt : 2 ≤ m := by unfold m; omega
  have ne : S.Nonempty :=
    ⟨(K,2),mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,
      Nat.mem_primesLE.mpr ⟨mt,Nat.prime_two⟩⟩⟩
  have cover : ∀ j ≥ 2*K, ∃ z ∈ S, test z j := by
    intro j ge
    have big := ge.trans (power j)
    obtain ⟨r₀,row₀⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=2^j) (by positivity)
    obtain ⟨k,mem,kn,e⟩ := cross K (by omega) _ (by omega) r₀ row₀
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    have kp : 0 < k := by omega
    let C := (2*(2*K)-1)^2-k^2
    have f := first_change k j C kp ⟨kn,r₀,row₀,e⟩
    have g := f (by
      rintro ⟨_,all⟩
      obtain ⟨x,hx,fail⟩ := absent k (2^j) (by omega) kn
      obtain ⟨s,hs,len,eq⟩ := all x hx
      exact fail s hs len eq) (by
      rintro ⟨x,hx,s,hs,high⟩
      have l := big.trans (mem_Ico.mp hx).1
      exact (not_lt_of_ge (bounds (2*K) (by omega) x l s hs k hi.le)) high)
    obtain ⟨x,l,h,t,s,ht,hs,zero,pos,ub,_⟩ := g
    have small : D (x+1) k s < (4*K)^2 := by
      have z : 2*(2*K)-1 < 4*K := by omega
      exact ub.trans_lt ((Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_left z (by decide)))
    obtain ⟨p,memP,_,no⟩ := small_test K _ pos small
    refine ⟨(k,p),mem_product.mpr ⟨mem,memP⟩,x,l,h,t,s,ht,hs,?_,no⟩
    change _ ∣ D x k t
    change D x k t = 0 at zero
    rw [zero]
    exact dvd_zero _
  obtain ⟨⟨k,p⟩,mem,freq⟩ := pigeon S ne _ test cover
  obtain ⟨hk,hp⟩ := mem_product.mp mem
  have sz : S.card = K*m.primeCounting := by
    unfold S
    rw [card_product,Nat.card_Ico,show 2*K-K=K by omega,Nat.primesLE_card_eq_primeCounting]
  rw [sz] at freq
  exact ⟨k,hk,p,hp,Nat.pow_log_le_self p (by omega),freq⟩

/-- A bounded list of moduli at each height range suffices under short
descent. Only arbitrarily late ranges are required. The threshold in the
frequency test is explicit and can depend on the range. -/
theorem finite_tests (short : OMA.R_oeis_a132075_R1_H1_R1.H1) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let F := fun (k p j : ℕ) =>
    ∃ n, 2^j ≤ n ∧ n+1 < 2 * 2^j ∧ ∃ r s, IsRow n r ∧ IsRow (n+1) s ∧
      p ∣ D n k r ∧ ¬ p ∣ D (n+1) k s
  OMA.R_oeis_a132075_R1_H1_R1.H2 ↔
    ∀ B : ℕ, ∃ K ≥ B, 0 < K ∧
      let m := 4 * (Nat.log 2 K + 3)
      ∀ k ∈ Ico K (2*K), ∀ p ∈ m.primesLE,
        ∃ M : ℕ, ∀ N ≥ M, 2*(K*m.primeCounting) *
          #{j ∈ range N | F k (p ^ Nat.log p m) j} < N := by
  intro D F
  constructor
  · intro common B
    refine ⟨B+1,by omega,by omega,?_⟩
    intro m k _ p _
    obtain ⟨M,v,constant⟩ := stable short common k
    let q := p ^ Nat.log p m
    let c := 2*((B+1)*m.primeCounting)
    have quiet : ∀ j ≥ M, ¬ F k q j := by
      rintro j hj ⟨x,lo,_,s,t,hs,ht,yes,no⟩
      have ge := (hj.trans (power j)).trans lo
      have e : D x k s = D (x+1) k t :=
        (constant _ ge _ hs).trans (constant _ (by omega) _ ht).symm
      exact no (e ▸ yes)
    obtain ⟨T,ht⟩ := scarce _ (c+1) M quiet
    refine ⟨T+1,?_⟩
    intro N large
    have step := ht N (by omega)
    rw [Nat.add_mul,one_mul] at step
    change c * #{j ∈ range N | F k q j} < N
    by_cases e : #{j ∈ range N | F k q j} = 0
    · rw [e,mul_zero]; omega
    omega
  · intro tests
    by_contra bad
    obtain ⟨T,_,ob⟩ := obstruction short bad
    obtain ⟨K,ge,_,ok⟩ := tests T
    obtain ⟨k,mem,p,hp,_,many⟩ := ob K ge
    obtain ⟨M,rare⟩ := ok k mem p hp
    obtain ⟨N,hn,big⟩ := many M
    exact (not_lt_of_ge big) (rare N hn)

/- A different interpretation of H2. At the last index actually
queried, retain the current label and all unused labels, including
labels that might never be visited. Zero is included for cardinality. -/

-- As in the parent's private minimum-sum argument.
private theorem sum_minimum (A : Finset ℕ) :
    A.card ^ 2 ≤ 2 * (∑ x ∈ A, x) + A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have u : S ⊆ range a := fun x hx => mem_range.mpr (lt x hx)
    have b : #S ≤ a := (card_le_card u).trans_eq (card_range _)
    have na : a ∉ S := fun e => (lt a e).false
    rw [sum_insert na,card_insert_of_notMem na]
    nlinarith

/-- Exact unused-label formula at a truncated query. In particular a
small loss forbids even one very large unvisited label and conversely. -/
theorem frontier (row : IsRow n r) (pos : 0 < k) (le : k ≤ n) :
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  let d := min (n-k) (r.length-1)
  let x := r.getD d 0
  let U := range (n+1) \ (range d).image (fun i => r.getD i 0)
  U.card = n-d+1 ∧ x ∈ U ∧
    D n k r + k^2 + x = 2 * ∑ y ∈ U, y ∧
    (∀ y ∈ U, y ≤ k + D n k r) ∧
    ∀ B : ℕ, (∀ y ∈ U, y ≤ B) → D n k r + k^2 + x ≤ B*(B+1) := by
  intro D d x U
  obtain ⟨start,alive⟩ : r.getD 0 0 = n ∧ 0 < r.length := by
    have e := row.2.1
    cases r with
    | nil => simp at e
    | cons v vs => simp_all only [List.head?_cons,Option.some.injEq,List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero,Option.getD_some,List.length_cons,Nat.zero_lt_succ,and_self]
  have dk : d ≤ n-k := min_le_left _ _
  have valid : d < r.length := by unfold d; omega
  let f := fun i => r.getD i 0
  let F := (range d).image f
  have ub : ∀ i ≤ d, f i ≤ n := by
    rintro (_|i) h
    · exact start.le
    · exact (row.2.2.1 i (by omega)).1.2.1.le
  have diff : ∀ i j, i < j → j ≤ d → f i ≠ f j := by
    rintro i (_|j) l u eq
    · omega
    have mem : f i ∈ r.take (j+1) := by
      have good : i < r.length := by omega
      exact List.mem_take_iff_getElem.mpr
        ⟨i,lt_min l good,(List.getD_eq_getElem r 0 good).symm⟩
    rw [eq] at mem
    exact (row.2.2.1 j (by omega)).1.2.2.1 mem
  have inj : Set.InjOn f (range d) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with a|a|a
    · exact (diff i j a (mem_range.mp hj).le eq).elim
    · exact a
    · exact (diff j i a (mem_range.mp hi).le eq.symm).elim
  have sub : F ⊆ range (n+1) := by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (ub i (mem_range.mp h).le))
  have mem : x ∈ U := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (ub d le_rfl)),?_⟩
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact diff i d (mem_range.mp hi) le_rfl e
  have card : #U = n-d+1 := by
    change #(range (n+1) \ F) = _
    have size : #F = d := (card_image_of_injOn inj).trans (card_range _)
    rw [card_sdiff_of_subset sub,card_range,size]
    omega
  have edges : (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + n =
      2 * (∑ y ∈ F, y) + x := by
    have z : (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + n =
        (∑ i ∈ range d, f i) + ∑ i ∈ range (d+1), f i := by
      unfold f
      rw [sum_add_distrib,sum_range_succ',start,add_assoc]
    unfold F
    rw [z,sum_image inj,sum_range_succ]
    change _ + (_ + x) = _
    omega
  have split : (∑ y ∈ U, y) + (∑ y ∈ F, y) = ∑ y ∈ range (n+1), y := sum_sdiff sub
  have total := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at total
  have h := OMA.R_oeis_a132075_R1_H1_R1.two_losses row (d:=d) (by omega) valid
  dsimp only at h
  have cmp := Nat.pow_le_pow_left (show k ≤ n-d by omega) 2
  have identity : D n k r + k^2 + x = 2 * ∑ y ∈ U, y := by
    change n^2 - (k^2 + ∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + k^2 + x = _
    have t : n^2+n = (n+1)*n := by ring
    omega
  refine ⟨card,mem,identity,?_,?_⟩
  · intro y hy
    let z := max x y
    have hz : z ∈ U := by
      rcases le_total x y with a|a
      · rwa [show z=y from max_eq_right a]
      · rwa [show z=x from max_eq_left a]
    have c : #(U.erase z) = n-d := by rw [card_erase_of_mem hz,card]; omega
    have m := sum_minimum (U.erase z)
    rw [c] at m
    have s := add_sum_erase U (fun t => t) hz
    have a : x ≤ z := le_max_left _ _
    have b' : y ≤ z := le_max_right _ _
    have g : k^2 + (n-d) ≤ (n-d)^2 + k := by
      have h₁ : k ≤ n-d := by omega
      nlinarith
    omega
  · intro B all
    have small : U ⊆ range (B+1) := fun y hy => mem_range.mpr (Nat.lt_succ_of_le (all y hy))
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun y : ℕ => y) small (by intros; omega)
    have e := sum_range_id_mul_two (B+1)
    rw [Nat.add_sub_cancel,Nat.mul_comm (B+1)] at e
    omega

/-- H2 can therefore be tested using only the sizes of labels
not yet removed. No individual prime edge sums enter this test. -/
theorem frontier_iff :
  let R := fun (k B j : ℕ) =>
    ∃ n ∈ Ico (2^j) (2 * 2^j), ∃ r, IsRow n r ∧
      ∃ y ∈ range (n+1) \ (range (min (n-k) (r.length-1))).image (fun i => r.getD i 0), B < y
  H2 ↔ ∀ k : ℕ, 0 < k → ∀ d : ℕ, 0 < d → ∃ B M : ℕ,
    ∀ N ≥ M, d * #{j ∈ range N | R k B j} ≤ N := by
  intro R
  let D := fun (n k : ℕ) (r : List ℕ) =>
    n^2 - (k^2 + ∑ i ∈ range (min (n-k) (r.length-1)),
      (r.getD i 0 + r.getD (i+1) 0))
  constructor
  · intro tight k pos d hd
    obtain ⟨C,M,few⟩ := tight k pos d hd
    refine ⟨k+C,M,?_⟩
    intro N ge
    refine le_trans (Nat.mul_le_mul_left d (card_le_card ?_)) (few N ge)
    · intro j hj
      simp only [mem_filter] at hj ⊢
      obtain ⟨lo,x,mem,t,row,y,here,big⟩ := hj
      have yx := mem_range.mp (mem_sdiff.mp here).1
      have high : k ≤ x := by omega
      have h : y ≤ k+D x k t := (frontier row pos high).2.2.2.1 y here
      have w : C < D x k t := by omega
      exact ⟨lo,x,mem,t,row,w⟩

  · intro tight
    unfold H2
    intro _ _ k pos d hd
    obtain ⟨B,M,few⟩ := tight k pos d hd
    refine ⟨B*(B+1),M+k,?_⟩
    intro N ge
    refine le_trans (Nat.mul_le_mul_left d (card_le_card ?_)) (few N (by omega))
    · intro j hj
      simp only [mem_filter] at hj ⊢
      obtain ⟨lo,x,mem,t,row,h⟩ := hj
      have high : k ≤ x := by
        by_contra! v
        have sq := Nat.pow_le_pow_left v.le 2
        change B*(B+1) < D x k t at h
        unfold D at h
        omega
      refine ⟨lo,x,mem,t,row,?_⟩
      by_contra! no
      have lim := (frontier row pos high).2.2.2.2 B no
      dsimp only at lim
      change B*(B+1) < D x k t at h
      unfold D at h
      omega

end OMA.R_oeis_a132075_R1_H1_R1_H2_R1
