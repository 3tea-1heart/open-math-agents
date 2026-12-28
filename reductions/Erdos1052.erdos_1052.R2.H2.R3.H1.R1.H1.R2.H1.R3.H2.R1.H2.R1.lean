import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1.R3.H2.R1.H2
-- Credit: @MonMothma1ABY

/-
Prime divisors of 2^a+1 and the smallest leaves of the shift trees

The question from @weed1231 concerns a uniform bound at fixed c. This file
proves the two special cases c=1 and c=9, a family of exclusions and a
quantitative reduction for all c. Both uniform estimates H1 and H2 remain open.

Write F for the prime divisors of 2^a+1. A prime p in F passes the first
test when p is 1 modulo 12 and every prime q of (1+p)/2 is 1 modulo 3 and
different from 4 modulo 5. Let E be the failures. The second test uses z,
the first power of two above p. The interval W(p,k) asks that the relative
gap (z-p)/z be at least 2^(-k) and strictly less than 4 times that.
The assumptions count distinct exponents k of Mersenne primes, separately
for a prime half shift and for a half shift with at least two prime factors.
Only a is needed to compute either count. There is no search for a core c,
a completion S or a solution of an abundance equation in those inputs.

For the transfer, draw an edge from x to y when x divides y+1 in S.
Each vertex has at most one outgoing edge. The roots in F have none, so
their sets T of descendants are disjoint. In the product of the odd parts
of 1+y for y in T, cancel the primes of T other than the root. The product
of all the remaining charges divides c. Discard nonunit charges and at
most one more tree containing 3. All nodes in each remaining tree are
primes at least 7. The least is a Mersenne prime 2^k-1. Their exponents
k are distinct and add to at most a+1 even after charging one extra unit
per tree. Thus if B is the number of distinct primes of c plus the number
with multiplicity plus one, some n satisfies
  card F ≤ B+n,     n(n+3) ≤ a+1,     card E ≤ B.
This part is unconditional. The exact inequalities are in core_estimate.

Writing w for the sum of the valuations at 2 of the shifts in a tree,
its inverse abundance is p/2^w. The smallest leaf gives a lower bound
on the gap. Match each internal node with a different child and sum the
reciprocals of x-1. Leaf exponents are odd and separated by at least two.
The resulting upper bound puts p in W(p,k). The odd index k is unique.
For a branching root, deleting the root gives disjoint child trees.
With j children the width w must be at least j(j+k-1)+1. Each child is
in its own interval of index at least k. Counting the two types now gives
the desired constant conditionally on H1 and H2.

The separate c=1 proof follows the bottom-up approach of S. W. Graham,
Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27
(1989), 317–322. Here rational weights on individual primes telescope
over the forest. Four small leaves and one uniform tail bound suffice.
For c=9 we use the exchange of 9 and 5 for 3. See also J. DeBoer,
Nonexistence of Certain Unitary Perfect Numbers, Pi Mu Epsilon Journal.
The parent chain supplies results by @ubuwaits, @Progren, @witeg4,
@Narden91 and @t1c1. These are invoked by their qualified names below.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1_H2_R1


open Finset
open scoped BigOperators Classical
open ArithmeticFunction

/-- Bound the number of occupied odd indices for the prime half shifts, allowing at most B failures in F. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ a : ℕ, 16 ≤ a →
    let F := (2^a+1).primeFactors
    let E := F.filter fun p => p%12 ≠ 1 ∨
      ∃ q ∈ ((1+p)/2).primeFactors, q%3 ≠ 1 ∨ q%5 = 4
    let W := fun (p k : ℕ) =>
      let z := 2^(Nat.log 2 p + 1)
      z ≤ 2^k * (z-p) ∧ 2^k * (z-p) < 4*z
    E.card ≤ B →
    ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧ ((1+p)/2).Prime).card ≤ K

/-- Bound the occupied indices for composite half shifts, with the child widths and the branching cost included. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ a : ℕ, 16 ≤ a →
    let F := (2^a+1).primeFactors
    let E := F.filter fun p => p%12 ≠ 1 ∨
      ∃ q ∈ ((1+p)/2).primeFactors, q%3 ≠ 1 ∨ q%5 = 4
    let W := fun (p k : ℕ) =>
      let z := 2^(Nat.log 2 p + 1)
      z ≤ 2^k * (z-p) ∧ 2^k * (z-p) < 4*z
    E.card ≤ B →
    ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧
        let U := ((1+p)/2).primeFactors
        2 ≤ U.card ∧ U.card * (U.card+k-1) + 1 ≤ Nat.log 2 p + 1 ∧
        ∀ q ∈ U, ∃ j ∈ Icc k (Nat.log 2 q + 1), (mersenne j).Prime ∧ W q j).card ≤ K

/-- Uniqueness of a reachable terminal vertex under a deterministic relation. -/
lemma terminal_unique {E : ℕ → ℕ → Prop}
    (det : ∀ {x y z}, E x y → E x z → y = z)
    {x p r : ℕ} (hp : ∀ y, ¬ E p y) (hr : ∀ y, ¬ E r y)
    (xp : Relation.ReflTransGen E x p) (xr : Relation.ReflTransGen E x r) :
    p = r := by
  induction xp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases xr.cases_head with e | ⟨y,ey,_⟩
    · exact e
    · exact (hp y ey).elim
  | @head u v e _ ih =>
    rcases xr.cases_head with eq | ⟨w,ew,t⟩
    · subst u
      exact (hr v e).elim
    · obtain rfl := det e ew
      exact ih t

/-- Take the inverse images of roots under reachability. The last equivalence keeps track of all children within a tree. -/
lemma rooted_sets {S R : Finset ℕ} {d : ℕ → ℕ} (sub : R ⊆ S)
    (det : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ∣ d y → x ∣ d z → y = z)
    (endpt : ∀ r ∈ R, ∀ y ∈ S, ¬ r ∣ d y) :
    ∃ T : ℕ → Finset ℕ, (R : Set ℕ).PairwiseDisjoint T ∧
      ∀ r ∈ R, r ∈ T r ∧ T r ⊆ S ∧
        ∀ x ∈ S, (∃ y ∈ T r, x ∣ d y) ↔ x ∈ (T r).erase r := by
  let E (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ x ∣ d y
  let T (r : ℕ) := S.filter fun x => Relation.ReflTransGen E x r
  have one : ∀ {x y z}, E x y → E x z → y = z := fun {x y z} e f =>
    det x e.1 y e.2.1 z f.2.1 e.2.2 f.2.2
  have end' {r} (hr : r ∈ R) (y) : ¬ E r y := fun e => endpt r hr y e.2.1 e.2.2
  refine ⟨T,?_,?_⟩
  · intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro x xp xq
    exact ne (terminal_unique (E:=E) (x:=x) (p:=p) (r:=q) one (end' hp) (end' hq) (mem_filter.mp xp).2
      (mem_filter.mp xq).2)
  intro r hr
  refine ⟨mem_filter.mpr ⟨sub hr,.refl⟩,filter_subset ..,?_⟩
  intro x hx
  constructor
  · rintro ⟨y,hy,div⟩
    obtain ⟨ys,yr⟩ := mem_filter.mp hy
    have e : E x y := ⟨hx,ys,div⟩
    exact mem_erase.mpr ⟨fun eq => end' hr y (eq ▸ e),mem_filter.mpr ⟨hx,.head e yr⟩⟩
  · intro h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    rcases (mem_filter.mp t).2.cases_head with eq | ⟨y,xy,yr⟩
    · exact (ne eq).elim
    exact ⟨y,mem_filter.mpr ⟨xy.2.1,yr⟩,xy.2.2⟩

/-- Cancel nonroot primes simultaneously. Coprimality with the unused primes leaves a product dividing c. -/
lemma charges {c : ℕ} {S R : Finset ℕ} {d : ℕ → ℕ} {T : ℕ → Finset ℕ}
    (prime : ∀ x ∈ S, x.Prime)
    (supply : (∏ x ∈ S, d x) ∣ c * ∏ x ∈ S, x)
    (dis : (R : Set ℕ).PairwiseDisjoint T)
    (tree : ∀ r ∈ R, r ∈ T r ∧ T r ⊆ S ∧
      ∀ x ∈ S, (∃ y ∈ T r, x ∣ d y) ↔ x ∈ (T r).erase r) :
    ∃ C : ℕ → ℕ, (∏ r ∈ R, C r) ∣ c ∧ ∀ r ∈ R,
      (∏ y ∈ T r, d y) = (∏ x ∈ (T r).erase r, x) * C r := by
  let B (r : ℕ) := (T r).erase r
  have each (r) (hr : r ∈ R) : (∏ x ∈ B r, x) ∣ ∏ y ∈ T r, d y := by
    have sub : B r ⊆ S := Subset.trans (erase_subset ..) (tree r hr).2.1
    apply prod_primes_dvd _ (fun x hx => (prime x (sub hx)).prime)
    intro x hx
    obtain ⟨y,hy,div⟩ := ((tree r hr).2.2 x (sub hx)).mpr hx
    exact div.trans (dvd_prod_of_mem d hy)
  have wit (r) (hr : r ∈ R) : ∃ k : ℕ, (∏ y ∈ T r, d y) = (∏ x ∈ B r, x)*k :=
    each r hr
  choose! C eq using wit
  refine ⟨C,?_,eq⟩
  have sub : R.biUnion T ⊆ S := biUnion_subset.mpr fun r hr => (tree r hr).2.1
  have sub' : R.biUnion B ⊆ S := biUnion_subset.mpr fun r hr =>
    Subset.trans (erase_subset ..) (tree r hr).2.1
  have dis' : (R : Set ℕ).PairwiseDisjoint B := by
    intro x hx y hy hne
    exact Disjoint.mono (erase_subset ..) (erase_subset ..) (dis hx hy hne)
  have cop : (∏ y ∈ R.biUnion T, d y).Coprime (∏ x ∈ S \ R.biUnion B, x) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    obtain ⟨xs,out⟩ := mem_sdiff.mp hx
    apply Nat.Coprime.symm
    apply (prime x xs).coprime_iff_not_dvd.mpr
    intro div
    obtain ⟨y,hy,xy⟩ := ((prime x xs).prime.dvd_finsetProd_iff _).mp div
    obtain ⟨r,hr,yr⟩ := mem_biUnion.mp hy
    exact out (mem_biUnion.mpr ⟨r,hr,((tree r hr).2.2 x xs).mp ⟨y,yr,xy⟩⟩)
  have part := (prod_dvd_prod_of_subset _ _ d sub).trans supply
  rw [← prod_sdiff (f:=fun x => x) sub', mul_left_comm, mul_comm] at part
  have keep := cop.dvd_of_dvd_mul_right part
  have pos : 0 < ∏ x ∈ R.biUnion B, x := prod_pos fun x hx => (prime x (sub' hx)).pos
  rw [prod_biUnion dis, prod_congr rfl eq, prod_mul_distrib,
    ← prod_biUnion dis', mul_comm c] at keep
  exact (Nat.mul_dvd_mul_iff_left pos).mp keep

lemma count_charges {R : Finset ℕ} {C : ℕ → ℕ} {c : ℕ} (hc : c ≠ 0)
    (h : (∏ r ∈ R, C r) ∣ c) : (R.filter fun r => C r ≠ 1).card ≤ cardFactors c := by
  obtain ⟨z,ez⟩ := h
  have hn : ∏ r ∈ R, C r ≠ 0 := left_ne_zero_of_mul (ez ▸ hc : (∏ r ∈ R, C r)*z ≠ 0)
  have hz : z ≠ 0 := right_ne_zero_of_mul (ez ▸ hc : (∏ r ∈ R, C r)*z ≠ 0)
  rw [ez,cardFactors_mul hn hz]
  refine le_trans ?_ (Nat.le_add_right ..)
  clear ez
  induction R using Finset.induction_on with
  | empty => simp
  | @insert r R hr ih =>
    rw [prod_insert hr] at hn ⊢
    have h0 := left_ne_zero_of_mul hn
    have h1 := right_ne_zero_of_mul hn
    rw [cardFactors_mul h0 h1, filter_insert]
    by_cases q : C r = 1
    · simp only [q,ne_eq,not_true_eq_false, if_false]
      exact (ih h1).trans (Nat.le_add_left ..)
    have hpos : 0 < cardFactors (C r) :=
      Nat.pos_of_ne_zero (fun hzero => (cardFactors_eq_zero_iff_eq_zero_or_one.mp hzero).elim h0 q)
    rw [if_pos q, card_insert_of_notMem (fun h => hr (mem_filter.mp h).1)]
    have := ih h1
    omega

lemma pure_shift {T : Finset ℕ} {r : ℕ}
    (good : ∀ x ∈ T, x.Prime ∧ 2 < x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x) :
    ∀ y ∈ T, ordCompl[2] (1+y) ≠ 1 →
      ∃ x ∈ T, x ∣ ordCompl[2] (1+y) ∧ 2*x ≤ y+1 := by
  intro y hy ne
  obtain ⟨x,px,div⟩ := Nat.exists_prime_and_dvd ne
  have h := div.trans (dvd_prod_of_mem (fun t => ordCompl[2] (1+t)) hy)
  rw [clean] at h
  obtain ⟨z,hz,dz⟩ := (px.prime.dvd_finsetProd_iff _).mp h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq px (good z (mem_of_mem_erase hz)).1).mp dz
  have yodd := (good y hy).1.odd_of_ne_two (good y hy).2.ne'
  have even : 2 ∣ 1+y := by obtain ⟨k,hk⟩ := yodd; omega
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ x from fun h => (good x (mem_of_mem_erase hz)).2.ne
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two px).mp h))
  have twice := cop.mul_dvd_of_dvd_of_dvd even (div.trans (Nat.ordCompl_dvd _ _))
  exact ⟨x,mem_of_mem_erase hz,div,(Nat.le_of_dvd (by omega) twice).trans_eq (add_comm ..)⟩

/-- The potential 1/(x-1) at a parent is at most half the potential of any chosen child. -/
lemma half_sum {T : Finset ℕ} {d : ℕ → ℕ} (big : ∀ x ∈ T, 2 < x)
    (det : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ∣ d y → x ∣ d z → y = z)
    (child : ∀ y ∈ T, d y ≠ 1 → ∃ x ∈ T, x ∣ d y ∧ 2*x ≤ y+1) :
    (∑ x ∈ T, (1:ℚ)/(x-1)) ≤ 2 * ∑ x ∈ T.filter (fun x => d x = 1), (1:ℚ)/(x-1) := by
  let I := T.filter fun y => d y ≠ 1
  let f (x : ℕ) := (1:ℚ)/(x-1)
  have exists_child (y) (hy : y ∈ I) : ∃ x ∈ T, x ∣ d y ∧ 2*x ≤ y+1 :=
    child y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  choose! g hg using exists_child
  have inj : Set.InjOn g (↑I : Set ℕ) := by
    intro y hy z hz eq
    exact det (g y) (hg y hy).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      (hg y hy).2.1 (eq.symm ▸ (hg z hz).2.1)
  have step (y) (hy : y ∈ I) : 2*f y ≤ f (g y) := by
    have b : (2:ℚ) < g y := by exact_mod_cast big _ (hg y hy).1
    have rel : 2*(g y:ℚ) ≤ (y:ℚ)+1 := by exact_mod_cast (hg y hy).2.2
    unfold f
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have bound : 2*(∑ y ∈ I, f y) ≤ ∑ x ∈ T, f x := by
    rw [mul_sum]
    refine (sum_le_sum step).trans ?_
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg
    · exact image_subset_iff.mpr (fun y hy => (hg y hy).1)
    · intro x hx _
      have : (2:ℚ) < x := by exact_mod_cast big _ hx
      exact div_nonneg zero_le_one (by linarith)
  have split := sum_filter_add_sum_filter_not T (fun x => d x = 1) f
  change (∑ x ∈ T, f x) ≤ 2 * ∑ x ∈ T.filter (fun x => d x = 1), f x
  unfold I at bound
  linarith

/-- Sum a finite geometric majorant by removing the least element. -/
lemma spaced_sum (L : Finset ℕ) (big : ∀ x ∈ L, 2 < x)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x < y → 4*(x-1) ≤ y-1) :
    ∀ b : ℕ, 2 < b → (∀ x ∈ L, b ≤ x) →
    (∑ y ∈ L, (1:ℚ)/(y-1)) ≤ 4 / (3*(b-1)) := by
  induction L using Finset.strongInductionOn
  · rename_i L ih
    intro b hb lo
    have bp : (2:ℚ) < b := by exact_mod_cast hb
    by_cases ne : L.Nonempty
    · let m := L.min' ne
      have hm : m ∈ L := min'_mem _ _
      have mb := lo _ hm
      have mx : 2 < m := big _ hm
      have sub := erase_subset m L
      have bound := ih (L.erase m) (erase_ssubset hm)
        (fun x hx => big x (sub hx)) (fun x hx y hy => sep x (sub hx) y (sub hy))
        (4*m-3) (by omega) (by
          intro y hy
          have ym := mem_of_mem_erase hy
          have my : m ≤ y := min'_le _ _ ym
          have yn := ne_of_mem_erase hy
          have := sep m hm y ym (by omega)
          omega)
      rw [← add_sum_erase L _ hm]
      have mp : (2:ℚ) < m := by exact_mod_cast mx
      have bm : (b:ℚ) ≤ m := by exact_mod_cast mb
      have cast : ((4*m-3:ℕ):ℚ) = 4*(m:ℚ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [cast,show 4*(m:ℚ)-3-1 = 4*(m-1) by ring] at bound
      calc
        _ ≤ 1 / ((m:ℚ)-1) + 4/(3*(4*(m-1))) := add_le_add_right bound _
        _ = 4/(3*((m:ℚ)-1)) := by
          have : 0 < (m:ℚ)-1 := by linarith
          field_simp
          ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,sum_empty]
      exact div_nonneg (by norm_num) (by linarith)

lemma leaf_exponent {x : ℕ} (px : x.Prime) (hx : 7 ≤ x) (lx : ordCompl[2] (1+x) = 1) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 3 ≤ k ∧ 1+x = 2^k := by
  let k := (1+x).factorization 2
  have eq : 1+x = 2^k := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
    rw [lx, mul_one] at h
    exact h.symm
  have k3 : 3 ≤ k := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
    norm_num at small
    omega
  have pk : k.Prime := Nat.Prime.of_mersenne
    ((show x = mersenne k by unfold mersenne; omega) ▸ px)
  exact ⟨k,pk,pk.odd_of_ne_two (by omega),k3,eq⟩

lemma leaf_sum {T : Finset ℕ} (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    {b : ℕ} (hb : 2 < b) (lo : ∀ x ∈ T, b ≤ x) :
    (∑ y ∈ T.filter (fun x => ordCompl[2] (1+x)=1), (1:ℚ)/(y-1)) ≤
      4 / (3*(b-1)) := by
  refine spaced_sum _ (fun x hx => ?_) ?_ b hb (fun x hx => lo _ (mem_filter.mp hx).1)
  · have := (large x (mem_filter.mp hx).1).2
    omega
  intro x hx y hy xy
  obtain ⟨xs,xe⟩ := mem_filter.mp hx
  obtain ⟨ys,ye⟩ := mem_filter.mp hy
  obtain ⟨i,_,oi,_,ei⟩ := leaf_exponent (large x xs).1 (large x xs).2 xe
  obtain ⟨j,_,oj,_,ej⟩ := leaf_exponent (large y ys).1 (large y ys).2 ye
  have ij : i < j := by
    by_contra! rev
    have := Nat.pow_le_pow_right (by decide : 0 < 2) rev
    omega
  obtain ⟨k,hk⟩ := oi
  obtain ⟨l,hl⟩ := oj
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ j by omega)
  rw [pow_add] at h
  norm_num at h
  omega

lemma product_error {T : Finset ℕ} {m : ℕ} (hm : m ∈ T)
    (big : ∀ x ∈ T, 2 < x) :
    1 / ((m:ℚ)+1) ≤ 1 - ∏ x ∈ T, (x:ℚ)/(1+x) ∧
    1 - (∏ x ∈ T, (x:ℚ)/(1+x)) ≤ ∑ x ∈ T, (1:ℚ)/(x-1) := by
  let f (x : ℕ) := (x:ℚ)/(1+x)
  have pos (x) : 0 ≤ f x := by unfold f; positivity
  have le (x) : f x ≤ 1 := (div_le_one (by positivity : 0 < (1:ℚ)+x)).mpr (by linarith)
  have gap (x : ℕ) : 1 - f x = 1/((x:ℚ)+1) := by
    unfold f
    rw [add_comm (1:ℚ)]
    field_simp
    ring
  have cap (U : Finset ℕ) : (∏ x ∈ U, f x) ≤ 1 :=
    prod_le_one (fun x _ => pos x) (fun x _ => le x)
  constructor
  · rw [← gap]
    apply sub_le_sub_left
    change (∏ x ∈ T, f x) ≤ f m
    rw [← mul_prod_erase T f hm]
    exact mul_le_of_le_one_right (pos _) (cap _)
  clear hm
  change 1 - (∏ x ∈ T, f x) ≤ _
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [prod_insert hx,sum_insert hx]
    have b : (2:ℚ) < x := by exact_mod_cast big x (mem_insert_self ..)
    have err := (gap x).le.trans
      (one_div_le_one_div_of_le (by linarith : (0:ℚ) < x - 1) (by linarith))
    have old := ih fun y hy => big y (mem_insert_of_mem hy)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le x)) (sub_nonneg.mpr (cap T))]

lemma telescope {T : Finset ℕ} {r : ℕ} (hr : r ∈ T)
    (big : ∀ x ∈ T, 2 < x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x) :
    let w := ∑ x ∈ T, (1+x).factorization 2
    (∏ x ∈ T, (x:ℚ)/(1+x)) = r / (2:ℚ)^w := by
  intro w
  have eq : (∏ x ∈ T, (1+x)) = 2^w * (∏ x ∈ T.erase r, x) := by
    unfold w
    rw [← clean, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun x _ => (Nat.ordProj_mul_ordCompl_eq_self (1+x) 2).symm
  have hz : (0:ℚ) < ↑(∏ x ∈ T.erase r, x) := by
    exact_mod_cast (prod_pos (s:=T.erase r) (f:=fun x => x)
      (fun x hx => lt_trans (by decide : 0 < 2) (big x (mem_of_mem_erase hx))))
  rw [prod_div_distrib]
  have den : (∏ x ∈ T, (1+(x:ℚ))) = (2:ℚ)^w * ↑(∏ x ∈ T.erase r, x) := by
    exact_mod_cast eq
  rw [den, ← Nat.cast_prod, ← mul_prod_erase T (fun x => x) hr, Nat.cast_mul]
  exact mul_div_mul_right _ _ hz.ne'

lemma to_window {m r k w : ℕ} (m7 : 7 ≤ m) (pow : 1+m = 2^k)
    (lo : 1 / ((m:ℚ)+1) ≤ 1 - r / (2:ℚ)^w)
    (hi : 1 - r / (2:ℚ)^w ≤ 2 * (4 / (3*(m-1)))) :
    r < 2^w ∧ 2^w < 2*r ∧ 2^w ≤ 2^k * (2^w-r) ∧ 2^k * (2^w-r) < 4*2^w := by
  have mp : (7:ℚ) ≤ m := by exact_mod_cast m7
  have e : (m:ℚ)+1 = 2^k := by rw [add_comm]; exact_mod_cast pow
  have wp : (0:ℚ) < 2^w := by positivity
  have close : 1 - (r:ℚ) / 2^w < 4 / (m+1) := by
    refine hi.trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have pos : (0:ℚ) < 1-r/2^w := lt_of_lt_of_le (by positivity) lo
  have half : 1 - (r:ℚ) / 2^w < 1/2 := close.trans_le
    ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have a : (r:ℚ) < 2^w := (div_lt_one wp).mp (by linarith)
  have b : (2:ℚ)^w < 2*r := by
    have := (lt_div_iff₀ wp).mp (show (1:ℚ)/2 < r/2^w by linarith)
    linarith
  have an : r < 2^w := by exact_mod_cast a
  refine ⟨an,by exact_mod_cast b,?_⟩
  rw [e] at lo
  have eq : 1-(r:ℚ)/2^w = (2^w-r)/2^w := by rw [sub_div,div_self wp.ne']
  rw [eq] at lo
  rw [e,eq] at close
  rw [div_le_div_iff₀ (by positivity) wp,one_mul] at lo
  rw [div_lt_div_iff₀ wp (by positivity),mul_comm] at close
  have lc : ((2^w:ℕ):ℚ) ≤ ↑((2^k : ℕ) * (2^w-r)) := by
    rw [Nat.cast_mul,Nat.cast_sub an.le]
    push_cast
    nlinarith
  have hc : (↑((2^k : ℕ) * (2^w-r)):ℚ) < (4:ℚ)*2^w := by
    rw [Nat.cast_mul,Nat.cast_sub an.le]
    push_cast
    nlinarith
  exact ⟨by exact_mod_cast lc, by exact_mod_cast hc⟩

/-- The binary length and odd index can both be read from the root alone. -/
lemma window_unique {r k w l v : ℕ}
    (ok : Odd k) (ol : Odd l)
    (x : r < 2^w ∧ 2^w < 2*r ∧ 2^w ≤ 2^k * (2^w-r) ∧ 2^k * (2^w-r) < 4*2^w)
    (y : r < 2^v ∧ 2^v < 2*r ∧ 2^v ≤ 2^l * (2^v-r) ∧ 2^l * (2^v-r) < 4*2^v) :
    w = v ∧ k = l := by
  have gap (a b : ℕ) (ha : r < 2^a) (hb : 2^b < 2*r) : b ≤ a := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at this
    omega
  have eq := le_antisymm (gap v w y.1 x.2.1) (gap w v x.1 y.2.1)
  subst v
  refine ⟨rfl,?_⟩
  have close (i j : ℕ) (hi : 2^w ≤ 2^i * (2^w-r))
      (hj : 2^j * (2^w-r) < 4*2^w) : j < i+2 := by
    by_contra! h
    have a := Nat.mul_le_mul_right (2^w-r) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [pow_add] at a
    norm_num at a
    nlinarith
  have ij := close _ _ x.2.2.1 y.2.2.2
  have ji := close _ _ y.2.2.1 x.2.2.2
  obtain ⟨a,ha⟩ := ok
  obtain ⟨b,hb⟩ := ol
  omega

/-- The least Mersenne leaf determines a dyadic interval containing the relative gap of the root. -/
lemma locate {T : Finset ℕ} {r : ℕ} (hr : r ∈ T)
    (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
    (det : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z) :
    let w := ∑ x ∈ T, (1+x).factorization 2
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 3 ≤ k ∧ mersenne k ∈ T ∧
      (∀ x ∈ T, mersenne k ≤ x) ∧
      r < 2^w ∧ 2^w < 2*r ∧ 2^w ≤ 2^k * (2^w-r) ∧ 2^k * (2^w-r) < 4*2^w := by
  intro w
  have small (x) (hx : x ∈ T) : 2 < x := by have := (large _ hx).2; omega
  have child := pure_shift (fun x hx => ⟨(large _ hx).1,small x hx⟩) clean
  let m := T.min' ⟨r,hr⟩
  have hm : m ∈ T := min'_mem _ _
  have low (x) (hx : x ∈ T) : m ≤ x := min'_le _ _ hx
  have bm := small _ hm
  have endp : ordCompl[2] (1+m) = 1 := by
    by_contra ne
    obtain ⟨x,hx,_,le⟩ := child m hm ne
    have := low _ hx
    omega
  obtain ⟨p7,m7⟩ := large _ hm
  obtain ⟨k,pk,ok,k3,eq⟩ := leaf_exponent p7 m7 endp
  have e : mersenne k = m := by unfold mersenne; omega
  refine ⟨k,pk,ok,k3,e.symm ▸ hm,by rw [e]; exact low,?_⟩
  have bound := (half_sum small det child).trans
    (mul_le_mul_of_nonneg_left (leaf_sum large bm low) (by norm_num))
  have err := product_error hm small
  rw [telescope hr small clean] at err
  exact to_window m7 eq err.1 (err.2.trans bound)

lemma odd_total (A : Finset ℕ) (odd : ∀ k ∈ A, Odd k) :
    ∀ j : ℕ, Odd j → (∀ k ∈ A, j ≤ k) →
      A.card * (A.card + j - 1) ≤ ∑ k ∈ A, k := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    intro j oj lo
    by_cases ne : A.Nonempty
    · let m := A.min' ne
      have hm : m ∈ A := min'_mem _ _
      have om := odd m hm
      have jm := lo m hm
      have h := ih (A.erase m) (erase_ssubset hm)
        (fun k hk => odd k (mem_of_mem_erase hk)) (j+2) (oj.add_even even_two) (by
          intro k hk
          have ks := mem_of_mem_erase hk
          have mk : m ≤ k := min'_le _ _ ks
          have kn := ne_of_mem_erase hk
          obtain ⟨u,hu⟩ := om
          obtain ⟨v,hv⟩ := odd k ks
          omega)
      rw [← add_sum_erase A _ hm,← card_erase_add_one hm]
      rw [show (A.erase m).card + 1 + j - 1 = (A.erase m).card+j by omega]
      rw [show (A.erase m).card + (j+2) - 1 = (A.erase m).card+j+1 by omega] at h
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

lemma square_cost {G : Finset ℕ} {w k : ℕ → ℕ} {a : ℕ}
    (budget : ∑ r ∈ G, w r ≤ a + 1)
    (inj : Set.InjOn k (G : Set ℕ))
    (ok : ∀ r ∈ G, Odd (k r) ∧ 3 ≤ k r ∧ k r < w r) :
    G.card * (G.card+3) ≤ a+1 := by
  have h := odd_total (G.image k) (by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact (ok r hr).1) 3 (by decide) (by
      intro j hj
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
      exact (ok r hr).2.1)
  rw [card_image_of_injOn inj, sum_image inj] at h
  have other : ∑ r ∈ G, (k r+1) ≤ ∑ r ∈ G, w r := sum_le_sum fun r hr => (ok r hr).2.2
  simp only [sum_add_distrib, sum_const,smul_eq_mul,mul_one] at other
  rw [show G.card+3-1 = G.card+2 by omega] at h
  nlinarith

/-- A tree with unit charge containing 5 must also contain 3. -/
lemma without_three {T : Finset ℕ} {r : ℕ} (good : ∀ x ∈ T, x.Prime ∧ 2 < x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
    (omit3 : 3 ∉ T) : ∀ x ∈ T, x.Prime ∧ 7 ≤ x := by
  intro x hx
  obtain ⟨px,lo⟩ := good x hx
  refine ⟨px,?_⟩
  by_contra! sm
  have ne : x ≠ 3 := fun e => omit3 (e ▸ hx)
  have odd := px.odd_of_ne_two lo.ne'
  obtain ⟨k,hk⟩ := odd
  have eq : x = 5 := by omega
  subst eq
  have d : 3 ∣ ordCompl[2] (1+5) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (by decide) (by decide)
  have h := d.trans (dvd_prod_of_mem (fun y : ℕ => ordCompl[2] (1+y)) hx)
  rw [clean] at h
  obtain ⟨y,hy,div⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
  have ys := mem_of_mem_erase hy
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (good y ys).1).mp div
  exact omit3 (e.symm ▸ ys)

lemma discard {R : Finset ℕ} {T : ℕ → Finset ℕ} {C : ℕ → ℕ} {c : ℕ} (hc : c ≠ 0)
    (div : (∏ r ∈ R, C r) ∣ c)
    (dis : (R : Set ℕ).PairwiseDisjoint T) :
    ∃ G ⊆ R, R.card ≤ G.card + cardFactors c + 1 ∧
      ∀ r ∈ G, C r = 1 ∧ 3 ∉ T r := by
  let G := R.filter (fun r => C r = 1 ∧ 3 ∉ T r)
  let A := R.filter (fun r => C r ≠ 1)
  let B := R.filter (fun r => 3 ∈ T r)
  refine ⟨G,filter_subset ..,?_,fun r hr => (mem_filter.mp hr).2⟩
  have lone : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xt⟩ := mem_filter.mp hx
    obtain ⟨yr,yt⟩ := mem_filter.mp hy
    by_contra ne
    exact disjoint_left.mp (dis xr yr ne) xt yt
  have cover : R ⊆ G ∪ A ∪ B := by
    intro r hr
    by_cases a : C r = 1
    · by_cases b : 3 ∈ T r
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,b⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,a,b⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,a⟩))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (count_charges hc div) _)) lone))

/-- For p congruent to 7 modulo 8, two is a square whose order divides an odd number. -/
lemma seed_mod_eight {p a : ℕ} (pp : p.Prime) (b : 7 ≤ p) (div : p ∣ 2^a+1) :
    p % 8 ≠ 7 := by
  intro bad
  let : Fact p.Prime := ⟨pp⟩
  have zero : (2:ZMod p)^a+1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
    push_cast at h
    exact h
  have neg : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inr bad)
  have sq : ((y^a)^2 : ZMod p) = -1 := by rw [sq, ← mul_pow, ← hy, neg]
  have yn : y^a ≠ 0 := by
    intro h
    rw [h] at sq
    simp at sq
  have odd : Odd ((p-1)/2) := ⟨2*(p/8)+1,by omega⟩
  have clash := ZMod.pow_card_sub_one_eq_one yn
  rw [show p-1 = 2*((p-1)/2) by omega, pow_mul, sq, odd.neg_one_pow] at clash
  have tt : (2:ZMod p) = 0 := by linear_combination -clash
  have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using tt)
  have := Nat.le_of_dvd (by decide : 0 < 2) dvd
  omega

lemma branch_closed {T : Finset ℕ} {r : ℕ}
    (prime : ∀ x ∈ T, x.Prime)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
    {y x : ℕ} (hy : y ∈ T) (hp : x.Prime) (ne : x ≠ 2) (hd : x ∣ 1+y) :
    x ∈ T.erase r := by
  have h := Nat.dvd_ordCompl_of_dvd_not_dvd hd
    (show ¬ 2 ∣ x from fun h => ne (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm))
  have g := h.trans (dvd_prod_of_mem (fun z : ℕ => ordCompl[2] (1+z)) hy)
  rw [clean] at g
  obtain ⟨t,ht,xt⟩ := (hp.prime.dvd_finsetProd_iff _).mp g
  have eq := (Nat.prime_dvd_prime_iff_eq hp (prime _ (mem_of_mem_erase ht))).mp xt
  exact eq.symm ▸ ht

lemma local_moduli {T : Finset ℕ} {r : ℕ} (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x) :
    ∀ y ∈ T, y%3 = 1 ∧ y%5 ≠ 4 := by
  intro y hy
  obtain ⟨py,gt⟩ := large y hy
  have ny : ¬ 3 ∣ y := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three py).mp d
    omega
  have forbid (t : ℕ) (pt : t.Prime) (ne : t ≠ 2) (le : t < 7) : ¬ t ∣ 1+y := by
    intro d
    have h := branch_closed (fun x hx => (large x hx).1) clean hy pt ne d
    exact le.not_ge (large _ (mem_of_mem_erase h)).2
  have := forbid 3 Nat.prime_three (by decide) (by decide)
  have := forbid 5 (by decide) (by decide) (by decide)
  omega

lemma seed_shape {T : Finset ℕ} {r a : ℕ} (hr : r ∈ T) (div : r ∣ 2^a+1)
    (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x) :
    r%12 = 1 ∧ (1+r).factorization 2 = 1 ∧ ordCompl[2] (1+r) = (1+r)/2 ∧
    ∀ q ∈ ((1+r)/2).primeFactors, q ∈ T.erase r ∧ q%3=1 ∧ q%5 ≠ 4 := by
  obtain ⟨pr,br⟩ := large r hr
  have cong := local_moduli large clean
  have three := (cong r hr).1
  have eight := seed_mod_eight pr br div
  have odd := pr.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := odd
  have sub (u : ℕ) (d : u ∣ 1+r) (o : ¬ 2 ∣ u) (q) (hq : q ∈ u.primeFactors) :
      q ∈ T.erase r ∧ q%3 = 1 ∧ q%5 ≠ 4 := by
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
    have ne : q ≠ 2 := fun e => o (e ▸ dq)
    have qt := branch_closed (fun x hx => (large _ hx).1) clean hr pq ne (dq.trans d)
    exact ⟨qt,cong _ (mem_of_mem_erase qt)⟩
  have four : r%4 = 1 := by
    by_contra bad
    have res : r%8 = 3 := by omega
    let u := (1+r)/4
    have d : u ∣ 1+r := ⟨4,by dsimp [u]; omega⟩
    have o : ¬ 2 ∣ u := by dsimp [u]; omega
    have pos : u ≠ 0 := by dsimp [u]; omega
    have mod3 : u ≡ 1 [MOD 3] := by
      have g := Nat.ModEq.prod (s:=u.primeFactors) (f:=fun q => q^u.factorization q)
        (g:=fun q => 1^u.factorization q) (n:=3) (fun q hq =>
          Nat.ModEq.pow _ (show q ≡ 1 [MOD 3] from (sub u d o q hq).2.1))
      rw [← Nat.prod_primeFactors_pow_factorization pos] at g
      simpa using g
    change u%3 = 1 at mod3
    unfold u at mod3
    omega
  have n4 : ¬ 2^2 ∣ 1+r := by norm_num; omega
  have one : (1+r).factorization 2 = 1 := by
    have up : (1+r).factorization 2 < 2 := by
      by_contra! h
      exact n4 ((pow_dvd_pow _ h).trans (Nat.ordProj_dvd ..))
    have dn := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega : 1+r ≠ 0)
      (show 2 ∣ 1+r by omega)
    omega
  exact ⟨by omega,one,by rw [one,pow_one],sub _ ⟨2,by omega⟩ (by omega)⟩

/-- After removing the root, each prime of the odd shift roots another unit-charge tree. -/
lemma children {T : Finset ℕ} {r : ℕ} (hr : r ∈ T)
    (pr : ∀ x ∈ T, x.Prime)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
    (det : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z) :
    let U := (ordCompl[2] (1+r)).primeFactors
    U ⊆ T.erase r ∧ (ordCompl[2] (1+r) = ∏ x ∈ U, x) ∧
    ∃ V : ℕ → Finset ℕ, (U : Set ℕ).PairwiseDisjoint V ∧
      ∀ x ∈ U, x ∈ V x ∧ V x ⊆ T.erase r ∧
        (∏ y ∈ V x, ordCompl[2] (1+y)) = ∏ t ∈ (V x).erase x, t := by
  let d (y : ℕ) := ordCompl[2] (1+y)
  intro U
  have nonzero (y) : d y ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+y ≠ 0)).ne'
  have split : d r * (∏ y ∈ T.erase r, d y) = ∏ x ∈ T.erase r, x :=
    (mul_prod_erase T d hr).trans clean
  have sub : U ⊆ T.erase r := by
    intro x hx
    obtain ⟨px,dx,_⟩ := Nat.mem_primeFactors.mp hx
    have h := dx.trans (dvd_of_mul_right_eq _ split)
    obtain ⟨y,hy,dxy⟩ := (px.prime.dvd_finsetProd_iff _).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq px (pr y (mem_of_mem_erase hy))).mp dxy
    exact eq.symm ▸ hy
  have fact : d r = ∏ x ∈ U, x := by
    apply Nat.dvd_antisymm
    · have h : d r ∣ (∏ x ∈ T.erase r \ U, x) * (∏ x ∈ U, x) := by
        rw [prod_sdiff sub]
        exact dvd_of_mul_right_eq _ split
      have cop : (d r).Coprime (∏ x ∈ T.erase r \ U, x) := by
        refine Nat.coprime_prod_right_iff.mpr ?_
        intro x hx
        obtain ⟨xt,nu⟩ := mem_sdiff.mp hx
        have px := pr _ (mem_of_mem_erase xt)
        exact (px.coprime_iff_not_dvd.mpr fun dv =>
          nu (Nat.mem_primeFactors.mpr ⟨px,dv,nonzero _⟩)).symm
      exact cop.dvd_of_dvd_mul_left h
    · exact prod_primes_dvd _ (fun x hx => (Nat.mem_primeFactors.mp hx).1.prime)
        (fun x hx => (Nat.mem_primeFactors.mp hx).2.1)
  have stop (x) (hx : x ∈ U) (y) (hy : y ∈ T.erase r) : ¬ x ∣ d y :=
    fun dv => ne_of_mem_erase hy (det x (mem_of_mem_erase (sub hx)) y (mem_of_mem_erase hy)
      r hr dv (Nat.mem_primeFactors.mp hx).2.1)
  obtain ⟨V,dis,tree⟩ := rooted_sets sub
    (fun x hx y hy z hz => det x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      z (mem_of_mem_erase hz)) stop
  have supply : (∏ y ∈ T.erase r, d y) ∣ 1 * ∏ x ∈ T.erase r, x := by
    rw [one_mul, ← split]
    exact dvd_mul_left _ _
  obtain ⟨C,div,eq⟩ := charges (fun x hx => pr x (mem_of_mem_erase hx)) supply dis tree
  refine ⟨sub,fact,V,dis,?_⟩
  intro x hx
  have cone := Nat.eq_one_of_dvd_one ((dvd_prod_of_mem C hx).trans div)
  have local_eq := eq x hx
  rw [cone,mul_one] at local_eq
  exact ⟨(tree x hx).1,(tree x hx).2.1,local_eq⟩

lemma width_mono {k w p : ℕ} (lo : mersenne k ≤ p) (hi : p < 2^w) : k ≤ w := by
  by_contra! bad
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  rw [pow_succ] at h
  unfold mersenne at lo
  omega

lemma child_data {T : Finset ℕ} {r k : ℕ} (hr : r ∈ T)
    (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
    (det : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z)
    (lo : ∀ x ∈ T, mersenne k ≤ x) (odd : Odd k)
    (one : (1+r).factorization 2 = 1) :
    let w := ∑ x ∈ T, (1+x).factorization 2
    let u := (1+r)/2
    let U := u.primeFactors
    u = (∏ q ∈ U, q) ∧ U.card * (U.card + k - 1) + 1 ≤ w ∧
      ∃ j v : ℕ → ℕ, Set.InjOn j (U : Set ℕ) ∧ (∑ q ∈ U, v q)+1 ≤ w ∧
        ∀ q ∈ U, (j q).Prime ∧ Odd (j q) ∧ (mersenne (j q)).Prime ∧
          k ≤ j q ∧ j q ≤ v q ∧ q < 2^(v q) ∧ 2^(v q) < 2*q ∧
          2^(v q) ≤ 2^(j q) * (2^(v q)-q) ∧ 2^(j q) * (2^(v q)-q) < 4*2^(v q) := by
  intro w u U
  have child := children hr (fun x hx => (large x hx).1) clean det
  have e : ordCompl[2] (1+r) = u := by rw [one,pow_one]
  rw [e] at child
  obtain ⟨_,fact,V,dis,cert⟩ := child
  let v (q) := ∑ x ∈ V q, (1+x).factorization 2
  have sub (q) (hq : q ∈ U) : V q ⊆ T :=
    Subset.trans (cert q hq).2.1 (erase_subset ..)
  have get (q) (hq : q ∈ U) :
      ∃ j : ℕ, j.Prime ∧ Odd j ∧ mersenne j ∈ V q ∧ (mersenne j).Prime ∧
          k ≤ j ∧ j ≤ v q ∧ q < 2^(v q) ∧ 2^(v q) < 2*q ∧
          2^(v q) ≤ 2^j * (2^(v q)-q) ∧ 2^j * (2^(v q)-q) < 4*2^(v q) := by
    have inc := sub q hq
    obtain ⟨mem,_,pure⟩ := cert q hq
    obtain ⟨j,pj,oj,_,mj,minj,win⟩ := locate mem
      (fun x hx => large x (inc hx)) pure
      (fun x hx y hy z hz => det x (inc hx) y (inc hy) z (inc hz))
    have jk : k ≤ j := width_mono (lo _ (inc mj))
      (by unfold mersenne; exact Nat.sub_lt (by positivity) (by decide))
    exact ⟨j,pj,oj,mj,(large _ (inc mj)).1,jk,width_mono (minj _ mem) win.1,win⟩
  choose! j hj using get
  have inj : Set.InjOn j (U : Set ℕ) := by
    intro x hx y hy eq
    have mx := (hj x hx).2.2.1
    rw [eq] at mx
    by_contra ne
    exact disjoint_left.mp (dis hx hy ne) mx (hj y hy).2.2.1
  have ub : (∑ q ∈ U, v q)+1 ≤ w := by
    have inc : U.biUnion V ⊆ T.erase r := biUnion_subset.mpr fun q hq => (cert q hq).2.1
    unfold v w
    rw [← sum_biUnion dis, ← add_sum_erase T _ hr, one, add_comm]
    exact Nat.add_le_add_left (sum_le_sum_of_subset inc) _
  refine ⟨fact,?_,j,v,inj,ub,?_⟩
  · have h := odd_total (U.image j) (by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
      exact (hj q hq).2.1) k odd (by
        intro a ha
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
        exact (hj q hq).2.2.2.2.1)
    rw [card_image_of_injOn inj, sum_image inj] at h
    have h' : ∑ q ∈ U, j q ≤ ∑ q ∈ U, v q :=
      sum_le_sum fun q hq => (hj q hq).2.2.2.2.2.1
    omega
  intro q hq
  obtain ⟨pj,oj,_,mp,rest⟩ := hj q hq
  exact ⟨pj,oj,mp,rest⟩

/-- Multiply the local constraints and cancel the weights assigned to distinct children. -/
lemma transfer_weights {S : Finset ℕ} {d : ℕ → ℕ} {Q : ℕ → ℚ}
    (rangeQ : ∀ x ∈ S, 0 < Q x ∧ Q x ≤ 1)
    (det : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ∣ d y → x ∣ d z → y = z)
    (paid : ∀ y ∈ S, d y ≠ 1 → ∃ x ∈ S, x ∣ d y ∧
      Q x ≤ (y:ℚ)/(1+y)*Q y) :
    (∏ m ∈ S.filter (fun m => d m = 1), ((m:ℚ)/(1+m)*Q m)) ≤
      ∏ y ∈ S, (y:ℚ)/(1+y) := by
  let f (x : ℕ) := (x:ℚ)/(1+x)
  let I := S.filter fun m => d m ≠ 1
  let L := S.filter fun m => d m = 1
  have pick (y) (hy : y ∈ I) : ∃ x ∈ S, x ∣ d y ∧ Q x ≤ f y*Q y :=
    paid y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  choose! g hg using pick
  have inj : Set.InjOn g (I : Set ℕ) := by
    intro y hy z hz e
    exact det _ (hg y hy).1 _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
      (hg y hy).2.1 (e.symm ▸ (hg z hz).2.1)
  have sub : I.image g ⊆ S := image_subset_iff.mpr fun y hy => (hg y hy).1
  have nonneg (U : Finset ℕ) (hu : U ⊆ S) : 0 ≤ ∏ x ∈ U, Q x :=
    prod_nonneg fun x hx => (rangeQ _ (hu hx)).1.le
  have pay : (∏ x ∈ S, Q x) ≤ ∏ y ∈ I, (f y*Q y) := by
    calc
      _ = (∏ x ∈ S \ I.image g, Q x) * ∏ x ∈ I.image g, Q x := (prod_sdiff sub).symm
      _ ≤ ∏ x ∈ I.image g, Q x := mul_le_of_le_one_left (nonneg _ sub)
        (prod_le_one (fun x hx => (rangeQ _ (mem_sdiff.mp hx).1).1.le)
          (fun x hx => (rangeQ _ (mem_sdiff.mp hx).1).2))
      _ ≤ _ := by
        rw [prod_image inj]
        exact prod_le_prod (fun y hy => (rangeQ _ (hg y hy).1).1.le)
          (fun y hy => (hg y hy).2.2)
  have split : (∏ x ∈ L, f x*Q x) * ∏ y ∈ I, f y*Q y =
      (∏ y ∈ S, f y) * ∏ y ∈ S, Q y := by
    rw [← prod_mul_distrib]
    exact prod_filter_mul_prod_filter_not S (fun x => d x = 1) _
  have pos : 0 < ∏ x ∈ S, Q x := prod_pos fun x hx => (rangeQ x hx).1
  change (∏ x ∈ L, f x*Q x) ≤ ∏ y ∈ S, f y
  apply le_of_mul_le_mul_right _ pos
  rw [← split]
  exact mul_le_mul_of_nonneg_left pay (prod_nonneg (fun x hx =>
    mul_nonneg (by unfold f; positivity) (rangeQ _ (mem_filter.mp hx).1).1.le))

/-- A common lower bound for all the large leaf factors, including an empty tail. -/
lemma far_leaves {U : Finset ℕ} {Q : ℕ → ℚ}
    (large : ∀ x ∈ U, x.Prime ∧ 8191 ≤ x)
    (leaf : ∀ x ∈ U, ordCompl[2] (1+x) = 1)
    (price : ∀ x ∈ U, ((x:ℚ)-1)/x ≤ Q x ∧ Q x ≤ 1) :
    (2047:ℚ)/2048 ≤ ∏ x ∈ U, (x:ℚ)/(1+x)*Q x := by
  let f (x : ℕ) := (x:ℚ)/(1+x)*Q x
  have gap (x) (hx : x ∈ U) : 0 ≤ f x ∧ f x ≤ 1 ∧ 1-f x ≤ 2/((x:ℚ)-1) := by
    have b : (8191:ℚ) ≤ x := by exact_mod_cast (large x hx).2
    have lo : ((x:ℚ)-1)/(1+x) ≤ f x := by
      unfold f
      calc
        _ = (x:ℚ)/(1+x)*((x-1)/x) := by
          have : (0:ℚ) < x := by linarith
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (price x hx).1 (by positivity)
    have nn : (0:ℚ) ≤ (x-1)/(1+(x:ℚ)) := div_nonneg (by linarith) (by positivity)
    refine ⟨nn.trans lo,?_,?_⟩
    · exact (mul_le_of_le_one_right (by positivity : 0 ≤ (x:ℚ)/(1+x)) (price x hx).2).trans
        ((div_le_one (by positivity)).mpr (by linarith))
    · refine (sub_le_sub_left lo _).trans ?_
      rw [show (1:ℚ)-((x:ℚ)-1)/(1+x) = 2/(1+x) by field_simp; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have err (T : Finset ℕ) (sub : T ⊆ U) :
      1 - (∏ x ∈ T, f x) ≤ 2 * ∑ x ∈ T, (1:ℚ)/(x-1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have st : T ⊆ U := Subset.trans (subset_insert ..) sub
      have upper := prod_le_one (s:=T) (f:=f) (fun y hy => (gap y (st hy)).1)
        (fun y hy => (gap y (st hy)).2.1)
      obtain ⟨_,fx,ge⟩ := gap _ (sub (mem_insert_self ..))
      have non := mul_nonneg (sub_nonneg.mpr fx) (sub_nonneg.mpr upper)
      rw [prod_insert hx, sum_insert hx]
      rw [show (2:ℚ)/(x-1) = 2*(1/(x-1)) by ring] at ge
      nlinarith [ih st]
  have bound := leaf_sum (T:=U) (fun x hx => ⟨(large x hx).1, by
    have := (large x hx).2; omega⟩) (by decide : 2 < 8191) (fun x hx => (large x hx).2)
  rw [filter_true_of_mem leaf] at bound
  change (2047:ℚ)/2048 ≤ ∏ x ∈ U, f x
  linarith [err U (Subset.refl _)]

lemma short_leaf {x : ℕ} (p : x.Prime) (b : 2 < x)
    (d : ordCompl[2] (1+x)=1) (lt : x < 8191) :
    x = 3 ∨ x = 7 ∨ x = 31 ∨ x = 127 := by
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
  rw [d,mul_one] at eq
  generalize (1+x).factorization 2 = k at eq
  have pk : k.Prime := Nat.Prime.of_mersenne
    ((show x = mersenne k by unfold mersenne; omega) ▸ p)
  have hi : k ≤ 12 := by
    by_contra! h
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ k by omega)
    norm_num at high
    omega
  have low := pk.two_le
  have h11 : k ≠ 11 := by
    intro e
    rw [e] at eq
    norm_num at eq
    rw [show x = 2047 by omega] at p
    exact (by norm_num : ¬ Nat.Prime 2047) p
  interval_cases k <;> norm_num at eq <;> norm_num at pk <;> omega

lemma leaf_prices {L : Finset ℕ} {Q : ℕ → ℚ} {A B C D : ℚ}
    (pr : ∀ x ∈ L, x.Prime ∧ 2 < x)
    (leaf : ∀ x ∈ L, ordCompl[2] (1+x) = 1)
    (price : ∀ x ∈ L, ((x:ℚ)-1)/x ≤ Q x ∧ Q x ≤ 1)
    (costs : A ∈ Set.Icc 0 1 ∧ B ∈ Set.Icc 0 1 ∧ C ∈ Set.Icc 0 1 ∧ D ∈ Set.Icc 0 1)
    (aa : 3 ∈ L → A ≤ 3/4 * Q 3) (bb : 7 ∈ L → B ≤ 7/8 * Q 7)
    (cc : 31 ∈ L → C ≤ 31/32 * Q 31) (dd : 127 ∈ L → D ≤ 127/128 * Q 127) :
    A*B*C*D*(2047/2048) ≤ ∏ m ∈ L, ((m:ℚ)/(1+m)*Q m) := by
  let f (x : ℕ) := (x:ℚ)/(1+x)*Q x
  have nn (x) (hx : x ∈ L) : 0 ≤ f x := by
    have bx : (2:ℚ) < x := by exact_mod_cast (pr x hx).2
    exact mul_nonneg (by positivity) ((div_nonneg (by linarith) (by positivity)).trans
      (price x hx).1)
  have strip (x : ℕ) (v : ℚ) (cap : v ≤ 1) (pay : x ∈ L → v ≤ f x)
      (U : Finset ℕ) (sub : U ⊆ L) :
      v * (∏ y ∈ U.erase x, f y) ≤ ∏ y ∈ U, f y := by
    by_cases hx : x ∈ U
    · exact (mul_le_mul_of_nonneg_right (pay (sub hx)) (prod_nonneg fun y hy =>
        nn y (sub (mem_of_mem_erase hy)))).trans_eq (mul_prod_erase U f hx)
    rw [erase_eq_of_notMem hx]
    exact mul_le_of_le_one_left (prod_nonneg fun y hy => nn y (sub hy)) cap
  let E := L.erase 3
  let F := E.erase 7
  let G := F.erase 31
  let H := G.erase 127
  have e : E ⊆ L := erase_subset ..
  have b : F ⊆ L := Subset.trans (erase_subset ..) e
  have g : G ⊆ L := Subset.trans (erase_subset ..) b
  have h : H ⊆ L := Subset.trans (erase_subset ..) g
  have large (x) (hx : x ∈ H) : x.Prime ∧ 8191 ≤ x := by
    obtain ⟨p,lo⟩ := pr _ (h hx)
    refine ⟨p,?_⟩
    by_contra! sm
    have cases := short_leaf p lo (leaf _ (h hx)) sm
    simp only [H,G,F,E,mem_erase] at hx
    grind
  have tail : (2047:ℚ)/2048 ≤ ∏ x ∈ H, f x :=
    far_leaves large (fun x hx => leaf x (h hx)) (fun x hx => price x (h hx))
  obtain ⟨⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩,⟨d0,d1⟩⟩ := costs
  have sa := strip 3 A a1 (by simpa [f,show (1:ℚ)+3=4 by norm_num,show (1:ℚ)+7=8 by norm_num,show (1:ℚ)+31=32 by norm_num,show (1:ℚ)+127=128 by norm_num] using aa) L (Subset.refl _)
  have sb := strip 7 B b1 (by simpa [f,show (1:ℚ)+3=4 by norm_num,show (1:ℚ)+7=8 by norm_num,show (1:ℚ)+31=32 by norm_num,show (1:ℚ)+127=128 by norm_num] using bb) E e
  have sc := strip 31 C c1 (by simpa [f,show (1:ℚ)+3=4 by norm_num,show (1:ℚ)+7=8 by norm_num,show (1:ℚ)+31=32 by norm_num,show (1:ℚ)+127=128 by norm_num] using cc) F b
  have sd := strip 127 D d1 (by simpa [f,show (1:ℚ)+3=4 by norm_num,show (1:ℚ)+7=8 by norm_num,show (1:ℚ)+31=32 by norm_num,show (1:ℚ)+127=128 by norm_num] using dd) G g
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine le_trans ?_ sa
  apply mul_le_mul_of_nonneg_left _ a0
  refine le_trans ?_ sb
  apply mul_le_mul_of_nonneg_left _ b0
  refine le_trans ?_ sc
  apply mul_le_mul_of_nonneg_left _ c0
  exact (mul_le_mul_of_nonneg_left tail d0).trans sd

lemma supply_rules {N : ℕ} {S : Finset ℕ} (prime : ∀ x ∈ S, x.Prime)
    (no2 : 2 ∉ S) (odd : N * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x) :
    (∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) ∧
    (∀ y ∈ S, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+y → p ∈ S) ∧
    (∀ y ∈ S, ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p*p ∣ 1+y) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ∣ N → ¬ x ∣ 1+y) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ∣ 1+y → x ∣ 1+z → y = z) := by
  let d (y : ℕ) := ordCompl[2] (1+y)
  have mem (p : ℕ) (hp : p.Prime) (dp : p ∣ ∏ x ∈ S, x) : p ∈ S := by
    obtain ⟨x,hx,px⟩ := (hp.prime.dvd_finsetProd_iff _).mp dp
    exact ((Nat.prime_dvd_prime_iff_eq hp (prime x hx)).mp px).symm ▸ hx
  have sq : Squarefree (∏ x ∈ S, x) := by
    apply (Nat.squarefree_iff_factorization_le_one
      (prod_ne_zero_iff.mpr fun x hx => (prime x hx).ne_zero)).mpr
    intro p
    rw [Nat.factorization_prod (fun x hx => (prime x hx).ne_zero), Finsupp.finsetSum_apply,
      sum_congr rfl (fun x hx => by rw [(prime x hx).factorization,Finsupp.single_apply])]
    rw [sum_ite_eq' S p _]
    split <;> omega
  have div (y) (hy : y ∈ S) : d y ∣ ∏ x ∈ S, x := by
    rw [← odd]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem d hy) N
  have nottwo (x) (hx : x ∈ S) : ¬2 ∣ x := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (prime x hx)).mp h
    exact no2 (e.symm ▸ hx)
  have old (x) (hx : x ∈ S) (y) (dxy : x ∣ 1+y) : x ∣ d y :=
    Nat.dvd_ordCompl_of_dvd_not_dvd dxy (nottwo _ hx)
  refine ⟨fun p hp dv => mem p hp (dv.trans (dvd_of_mul_right_eq _ odd)),?_,?_,?_,?_⟩
  · intro y hy p pp ne dv
    have nt : ¬2 ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp h).symm
    exact mem _ pp ((Nat.dvd_ordCompl_of_dvd_not_dvd dv nt).trans (div y hy))
  · intro y hy p pp ne dv
    have nt : ¬2 ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp h).symm
    have nt' : ¬2 ∣ p*p := fun h => (Nat.prime_two.dvd_mul.mp h).elim nt nt
    exact Nat.squarefree_iff_prime_squarefree.mp sq p pp
      ((Nat.dvd_ordCompl_of_dvd_not_dvd dv nt').trans (div y hy))
  · intro x hx y hy xn xy
    apply Nat.squarefree_iff_prime_squarefree.mp sq x (prime _ hx)
    rw [← odd]
    exact mul_dvd_mul xn ((old x hx y xy).trans (dvd_prod_of_mem d hy))
  intro x hx y hy z hz xy xz
  by_contra ne
  apply Nat.squarefree_iff_prime_squarefree.mp sq x (prime _ hx)
  rw [← odd]
  apply dvd_mul_of_dvd_right
  change x*x ∣ ∏ t ∈ S, d t
  rw [← mul_prod_erase S d hy]
  exact mul_dvd_mul (old x hx y xy) ((old x hx z xz).trans
    (dvd_prod_of_mem d (mem_erase.mpr ⟨Ne.symm ne,hz⟩)))

/-- Identify the unique parent of 3, if present, from the residue of the seed. -/
lemma first_shift {a : ℕ} {S : Finset ℕ} (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x)
    {y : ℕ} (hy : y ∈ S) (dy : 3 ∣ 1+y) :
    y ∣ 2^a+1 ∧ ((5 ∣ 2^a+1 ∧ y=5) ∨ (¬ 5 ∣ 2^a+1 ∧ 29 ≤ y)) := by
  let n := 2^a+1
  obtain ⟨incl,close,sq,stop,det⟩ := supply_rules (fun x hx => (pr x hx).1)
    (fun h => (lt_irrefl 2) (pr 2 h).2) bal
  have three := close y hy 3 Nat.prime_three (by decide) dy
  by_cases five : 5 ∣ n
  · have h5 := incl 5 (by decide) five
    have e := det 3 three y hy 5 h5 dy (by decide)
    exact ⟨e.symm ▸ five,Or.inl ⟨five,e⟩⟩
  have nt : ¬3 ∣ n := fun h => stop 3 three y hy h dy
  have even : Even a := by
    rcases Nat.even_or_odd a with h|⟨k,hk⟩
    · exact h
    apply (nt _).elim
    unfold n
    rw [hk, pow_succ, pow_mul]
    have modq := Nat.ModEq.pow k (show 2^2 ≡ 1 [MOD 3] by decide)
    rw [one_pow] at modq
    change 3 ∣ (4:ℕ)^k * 2 + 1
    change 4^k % 3 = 1 at modq
    omega
  have nmod : n % 3 = 2 := by
    obtain ⟨k,hk⟩ := even
    have modq := Nat.ModEq.pow k (show 2^2 ≡ 1 [MOD 3] by decide)
    rw [one_pow] at modq
    change 4^k % 3 = 1 at modq
    unfold n
    rw [hk,← two_mul,pow_mul]
    change (4^k+1)%3 = 2
    omega
  have get (h : ¬ 3 ∣ n) : ∃ p ∈ n.primeFactors, 3 ∣ 1+p := by
    by_contra! bad
    have good (p) (hp : p ∈ n.primeFactors) : p ≡ 1 [MOD 3] := by
      have ntp : ¬3 ∣ p := fun dv => h (dv.trans (Nat.mem_primeFactors.mp hp).2.1)
      have := bad p hp
      change p%3=1
      omega
    have c := Nat.ModEq.prod (s:=n.primeFactors) (f:=fun p => p^n.factorization p)
      (g:=fun p => 1^n.factorization p) (n:=3) (fun p hp => Nat.ModEq.pow _ (good p hp))
    rw [← Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by unfold n; positivity)] at c
    have : n ≡ 1 [MOD 3] := by simpa using c
    change n%3=1 at this
    omega
  obtain ⟨p,hp,dp⟩ := get nt
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
  have yn : y ∣ n := (det 3 three y hy p (incl p pp pn) dy dp).symm ▸ pn
  refine ⟨yn,Or.inr ⟨five,?_⟩⟩
  obtain ⟨py,gt⟩ := pr y hy
  let : Fact y.Prime := ⟨py⟩
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) y).mpr yn
  push_cast at zero
  have e : (2:ZMod y)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have m4 := (ZMod.exists_sq_eq_neg_one_iff (p:=y)).mp (by
    obtain ⟨k,hk⟩ := even
    exact ⟨2^k,by rw [← e, hk,pow_add]⟩)
  have ne : y ≠ 5 := fun h => five (h ▸ yn)
  have dd := sq y hy 3 Nat.prime_three (by decide)
  obtain ⟨k,hk⟩ := py.odd_of_ne_two gt.ne'
  omega

lemma shift_7 {y : ℕ} (py : y.Prime) (o : Odd y)
    (div : 7 ∣ 1+y) (sq : ¬ 49 ∣ 1+y)
    (t : ¬ 3 ∣ 1+y) (f : ¬ 5 ∣ 1+y) (el : ¬ 11 ∣ 1+y) :
    y = 13 ∨ 153 ≤ y := by
  by_contra! bad
  obtain ⟨j,hj⟩ := o
  obtain ⟨i,hi⟩ := div
  have dis : y = 27 ∨ y = 55 ∨ y = 111 := by
    have up : i < 22 := by omega
    interval_cases i <;> omega
  rcases dis with rfl | rfl | rfl <;> norm_num at py

lemma shift_13 {y : ℕ} (py : y.Prime) (o : Odd y)
    (div : 13 ∣ 1+y) (seven : ¬ 7 ∣ 1+y)
    (t : ¬ 3 ∣ 1+y) (f : ¬ 5 ∣ 1+y) (el : ¬ 11 ∣ 1+y) :
    y = 103 ∨ 337 ≤ y := by
  by_contra! bad
  obtain ⟨j,hj⟩ := o
  obtain ⟨i,hi⟩ := div
  have dis : y = 25 ∨ y = 51 ∨ y = 207 := by
    have up : i < 26 := by omega
    interval_cases i <;> omega
  rcases dis with rfl | rfl | rfl <;> norm_num at py

lemma shift_103 {y : ℕ} (py : y.Prime) (o : Odd y)
    (div : 103 ∣ 1+y) :
    617 ≤ y := by
  by_contra! bad
  obtain ⟨j,hj⟩ := o
  obtain ⟨i,hi⟩ := div
  have dis : y = 205 ∨ y = 411 := by omega
  rcases dis with rfl | rfl <;> norm_num at py

lemma shift_127 {y : ℕ} (py : y.Prime) (o : Odd y)
    (div : 127 ∣ 1+y)
    (t : ¬ 3 ∣ 1+y) (f : ¬ 5 ∣ 1+y) :
    1777 ≤ y := by
  by_contra! bad
  obtain ⟨j,hj⟩ := o
  obtain ⟨i,hi⟩ := div
  have dis : y = 253 ∨ y = 507 ∨ y = 1015 := by
    have up : i < 14 := by omega
    interval_cases i <;> omega
  rcases dis with rfl | rfl | rfl <;> norm_num at py

/- Start from the weight (x-1)/x. The small prime configurations allow larger weights at 3, 7, 13, 103 and 127. -/
set_option maxHeartbeats 1800000 in
lemma make_prices {a : ℕ} {S : Finset ℕ} (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x) :
    let n := 2^a+1
    let A : ℚ := if 5 ∣ n then 5/6 else 29/30
    let B : ℚ := if 103 ∈ S then 103/104*(616/618) else 336/338
    let C : ℚ := if 13 ∈ S then 13/14*B else 152/154
    ∃ Q : ℕ → ℚ,
      (∀ x ∈ S, ((x:ℚ)-1)/x ≤ Q x ∧ Q x ≤ 1) ∧ A ≤ Q 3 ∧
      (5 ∣ n → C ≤ Q 7 ∧ 1776/1778 ≤ Q 127) ∧
      ∀ y ∈ S, ∀ x ∈ S, x ∣ 1+y → Q x ≤ (y:ℚ)/(1+y)*Q y := by
  intro n A B C
  let f (y : ℕ) := (y:ℚ)/(1+y)
  let g (x : ℕ) := ((x:ℚ)-1)/x
  let X (x : ℕ) := if x=3 then A else if 5 ∣ n then
    if x=7 then C else if x=13 then B else if x=103 then (616:ℚ)/618 else
    if x=127 then (1776:ℚ)/1778 else g x
    else g x
  let Q (x : ℕ) := if x ∣ n then (1:ℚ) else X x
  have a3 : g 3 ≤ A ∧ A ≤ 1 := by unfold A g; split <;> norm_num
  have b13 : g 13 ≤ B ∧ B ≤ 1 := by unfold B g; split <;> norm_num
  have c7 : g 7 ≤ C ∧ C ≤ 1 := by
    unfold C B g
    split_ifs <;> norm_num
  have cap (x) (h : 2 < x) : g x ≤ Q x ∧ Q x ≤ 1 := by
    have b : (2:ℚ) < x := by exact_mod_cast h
    have g1 : g x ≤ 1 := (div_le_one (by linarith : (0:ℚ)<x)).mpr (by linarith)
    unfold Q X
    split_ifs <;> first | exact ⟨le_rfl,g1⟩ | exact ⟨g1,le_rfl⟩ | subst x
    all_goals first | exact a3 | exact b13 | exact c7 | norm_num [g]
  have target (x) (h : 2 < x) : X x ≤ Q x := by
    have b : (2:ℚ) < x := by exact_mod_cast h
    have g1 : g x ≤ 1 := (div_le_one (by linarith : (0:ℚ)<x)).mpr (by linarith)
    unfold Q
    split
    · unfold X
      split_ifs <;> first | exact g1 | exact a3.2 | exact b13.2 | exact c7.2 | norm_num
    exact le_rfl
  refine ⟨Q,fun x hx => cap x (pr x hx).2,by simpa [X] using target 3 (by decide),?_,?_⟩
  · intro five
    exact ⟨by simpa [X,five] using target 7 (by decide),
      by simpa [X,five] using target 127 (by decide)⟩
  intro y hy x hx xy
  obtain ⟨incl,close,sq,stop,det⟩ := supply_rules (fun z hz => (pr z hz).1)
    (fun h => (lt_irrefl 2) (pr 2 h).2) bal
  obtain ⟨py,by'⟩ := pr y hy
  obtain ⟨px,bx⟩ := pr x hx
  have oy := py.odd_of_ne_two by'.ne'
  have ox := px.odd_of_ne_two bx.ne'
  have yp : (2:ℚ) < y := by exact_mod_cast by'
  have xp : (2:ℚ) < x := by exact_mod_cast bx
  have lo : ((y:ℚ)-1)/(1+y) ≤ f y*Q y := by
    calc
      _ = f y*g y := by
        have : (0:ℚ) < y := by linarith
        unfold f g
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (cap y by').1 (by unfold f; positivity)
  have normal : g x ≤ f y * Q y := by
    have lb : 2*x ≤ 1+y := by
      have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
        (show ¬ 2 ∣ x by obtain ⟨k,hk⟩ := ox; omega)
      have div := cp.mul_dvd_of_dvd_of_dvd (show 2 ∣ 1+y by obtain ⟨k,hk⟩ := oy; omega) xy
      exact Nat.le_of_dvd (by omega) div
    have lq : 2*(x:ℚ) ≤ 1 + y := by exact_mod_cast lb
    apply le_trans _ lo
    unfold g
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have at_least (b : ℕ) (h : b ≤ y) : ((b:ℚ)-1)/(1+b) ≤ f y*Q y := by
    have : (b:ℚ) ≤ y := by exact_mod_cast h
    apply le_trans _ lo
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  change Q x ≤ f y*Q y
  have ns : ¬x ∣ n := fun h => stop x hx y hy h xy
  rw [show Q x = X x from if_neg ns]
  by_cases x3 : x = 3
  · subst x
    obtain ⟨yn,rest⟩ := first_shift pr bal hy xy
    have qy : Q y = 1 := if_pos yn
    rw [qy,mul_one]
    change A ≤ f y
    rcases rest with ⟨fi,rfl⟩ | ⟨nf,yy⟩
    · change 5 ∣ n at fi
      norm_num [A,fi,f]
    change ¬5 ∣ n at nf
    rw [show A = 29/30 from if_neg nf]
    have : (29:ℚ) ≤ y := by exact_mod_cast yy
    unfold f
    rw [le_div_iff₀ (by positivity)]
    linarith
  by_cases five : 5 ∣ n
  · have h5 := incl 5 (by decide) five
    have n5 : ¬ 5 ∣ 1+y := stop 5 h5 y hy five
    have y5 : y ≠ 5 := by
      intro he
      rw [he] at xy
      have le := Nat.le_of_dvd (by decide : 0 < 1+5) xy
      obtain ⟨j,hj⟩ := ox
      have eq : x = 5 := by omega
      exact (by decide : ¬ 5 ∣ 1+5) (eq ▸ xy)
    have n3 : ¬ 3 ∣ 1+y := by
      intro dv
      rcases (first_shift pr bal hy dv).2 with h | h
      · exact y5 h.2
      exact h.1 five
    have n11 : ¬ 11 ∣ 1+y := by
      intro dv
      have el := close y hy 11 (by decide) (by decide) dv
      rcases (first_shift pr bal el (by decide)).2 with h | h <;> omega
    by_cases seven : x = 7
    · subst x
      have eq : X 7 = C := by simp [X,five]
      rw [eq]
      by_cases th : 13 ∈ S
      · have e := det 7 hx y hy 13 th xy (by decide)
        subst y
        have ty : B ≤ Q 13 := by simpa [X,five] using target 13 (by decide)
        rw [show C = 13/14*B from if_pos th]
        norm_num [f]
        linarith
      have h := (shift_7 py oy xy (sq y hy 7 (by decide) (by decide)) n3 n5 n11).resolve_left
        (fun e => th (e ▸ hy))
      rw [show C = 152/154 from if_neg th]
      simpa only [Nat.cast_ofNat, show (153:ℚ)-1 = 152 by norm_num,
        show (1:ℚ)+153=154 by norm_num] using at_least 153 h
    by_cases thirteen : x = 13
    · subst x
      rw [show X 13 = B by simp [X,five]]
      by_cases hi : 103 ∈ S
      · have e := det 13 hx y hy 103 hi xy (by decide)
        subst y
        have ty : 616/618 ≤ Q 103 := by simpa [X,five] using target 103 (by decide)
        rw [show B = 103/104*(616/618) from if_pos hi]
        norm_num [f]
        linarith
      have n7 : ¬ 7 ∣ 1+y := by
        intro dv
        have ys := det 7 (close y hy 7 (by decide) (by decide) dv) y hy 13 hx dv (by decide)
        subst y
        norm_num at xy
      have h := (shift_13 py oy xy n7 n3 n5 n11).resolve_left (fun e => hi (e ▸ hy))
      rw [show B = 336/338 from if_neg hi]
      simpa only [Nat.cast_ofNat, show (337:ℚ)-1 = 336 by norm_num,
        show (1:ℚ)+337=338 by norm_num] using at_least 337 h
    by_cases s : x = 103
    · subst x
      rw [show X 103 = 616/618 by simp [X,five]]
      simpa only [Nat.cast_ofNat, show (617:ℚ)-1 = 616 by norm_num,
        show (1:ℚ)+617=618 by norm_num] using at_least 617 (shift_103 py oy xy)
    by_cases t : x = 127
    · subst x
      rw [show X 127 = 1776/1778 by simp [X,five]]
      simpa only [Nat.cast_ofNat, show (1777:ℚ)-1 = 1776 by norm_num,
        show (1:ℚ)+1777=1778 by norm_num] using at_least 1777 (shift_127 py oy xy n3 n5)
    simpa [X,x3,five,seven,thirteen,s,t] using normal
  simpa [X,x3,five] using normal

lemma overcrowded {a : ℕ} {S : Finset ℕ} (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x)
    (lo : 1/2 < ∏ x ∈ S, (x:ℚ)/(1+x))
    (five : 5 ∣ 2^a+1) (h13 : 13 ∈ S) :
    31 ∉ S ∧ (103 ∈ S → 127 ∉ S) := by
  obtain ⟨incl,close,_⟩ := supply_rules (fun x hx => (pr x hx).1)
    (fun h => (lt_irrefl 2) (pr 2 h).2) bal
  have h5 := incl 5 (by decide) five
  have h3 := close 5 h5 3 Nat.prime_three (by decide) (by decide)
  have h7 := close 13 h13 7 (by decide) (by decide) (by decide)
  have limit (U : Finset ℕ) (sub : U ⊆ S) : 1/2 < ∏ x ∈ U, (x:ℚ)/(1+x) :=
    lo.trans_le (prod_le_prod_of_subset_of_le_one sub
      (fun x _ => by positivity)
      (fun x _ _ => (div_le_one (by positivity)).mpr (by linarith)))
  constructor
  · intro h31
    have h := limit {3,5,7,13,31} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
    norm_num [prod_insert] at h
  intro h103 h127
  have h := limit {3,5,7,13,103,127} (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  norm_num [prod_insert] at h

/- Estimate the inverse abundance in all the small-prime configurations. -/
set_option maxHeartbeats 1600000 in
lemma squarefree_bound {a : ℕ} {S : Finset ℕ}
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x)
    (lo : 1/2 < ∏ x ∈ S, (x:ℚ)/(1+x)) :
    (65537:ℚ)/131072 < ∏ x ∈ S, (x:ℚ)/(1+x) := by
  obtain ⟨Q,base,three,special,ok⟩ := make_prices pr bal
  let d (x : ℕ) := ordCompl[2] (1+x)
  let L := S.filter fun x => d x = 1
  obtain ⟨_,close,_,_,unique⟩ := supply_rules (fun x hx => (pr x hx).1)
    (fun h => (lt_irrefl 2) (pr 2 h).2) bal
  have rangeQ (x) (hx : x ∈ S) : 0 < Q x ∧ Q x ≤ 1 := by
    have b : (2:ℚ) < x := by exact_mod_cast (pr x hx).2
    exact ⟨lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (base x hx).1,(base x hx).2⟩
  have det (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S)
      (xy : x ∣ d y) (xz : x ∣ d z) : y = z :=
    unique x hx y hy z hz (xy.trans (Nat.ordCompl_dvd ..)) (xz.trans (Nat.ordCompl_dvd ..))
  have pays (y) (hy : y ∈ S) (ne : d y ≠ 1) :
      ∃ x ∈ S, x ∣ d y ∧ Q x ≤ (y:ℚ)/(1+y) * Q y := by
    obtain ⟨x,px,dv⟩ := Nat.exists_prime_and_dvd ne
    have nx : x ≠ 2 := by
      intro e
      rw [e] at dv
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+y ≠ 0) dv
    have h := dv.trans (Nat.ordCompl_dvd ..)
    have xs := close y hy x px nx h
    exact ⟨x,xs,dv,ok y hy x xs h⟩
  have trans := transfer_weights rangeQ det pays
  have sub : L ⊆ S := filter_subset ..
  have lower (A B C D : ℚ)
      (c : A ∈ Set.Icc 0 1 ∧ B ∈ Set.Icc 0 1 ∧ C ∈ Set.Icc 0 1 ∧ D ∈ Set.Icc 0 1)
      (aa : 3 ∈ L → A ≤ 3/4 * Q 3) (bb : 7 ∈ L → B ≤ 7/8 * Q 7)
      (cc : 31 ∈ L → C ≤ 31/32 * Q 31) (dd : 127 ∈ L → D ≤ 127/128 * Q 127)
      (good : (65537:ℚ)/131072 < A*B*C*D*(2047/2048)) :
      (65537:ℚ)/131072 < ∏ x ∈ S, (x:ℚ)/(1+x) :=
    good.trans_le ((leaf_prices (fun x hx => pr x (sub hx)) (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => base x (sub hx)) c aa bb cc dd).trans trans)
  have d7 (h : 7 ∈ L) : (6:ℚ)/7 ≤ Q 7 := by
    have := (base 7 (sub h)).1
    norm_num at this
    exact this
  have d31 (h : 31 ∈ L) : (30:ℚ)/31 ≤ Q 31 := by
    have := (base 31 (sub h)).1
    norm_num at this
    exact this
  have d127 (h : 127 ∈ L) : (126:ℚ)/127 ≤ Q 127 := by
    have := (base 127 (sub h)).1
    norm_num at this
    exact this
  by_cases five : 5 ∣ 2^a+1
  · rw [if_pos five] at three
    obtain ⟨seven,last⟩ := special five
    by_cases h13 : 13 ∈ S
    · obtain ⟨no31,no127⟩ := overcrowded pr bal lo five h13
      rw [if_pos h13] at seven
      by_cases h103 : 103 ∈ S
      · rw [if_pos h103] at seven
        exact lower (3/4*(5/6)) (7/8*(13/14*(103/104*(616/618)))) 1 1
          (by norm_num [Set.mem_Icc]) (fun _ => by linarith) (fun _ => by linarith)
          (fun h => (no31 (sub h)).elim) (fun h => (no127 h103 (sub h)).elim) (by norm_num)
      rw [if_neg h103] at seven
      exact lower (3/4*(5/6)) (7/8*(13/14*(336/338))) 1 (127/128*(1776/1778))
        (by norm_num [Set.mem_Icc]) (fun _ => by linarith) (fun _ => by linarith)
        (fun h => (no31 (sub h)).elim) (fun _ => by linarith) (by norm_num)
    rw [if_neg h13] at seven
    exact lower (3/4*(5/6)) (7/8*(152/154)) (30/32) (127/128*(1776/1778))
      (by norm_num [Set.mem_Icc]) (fun _ => by linarith) (fun _ => by linarith)
      (fun h => by linarith [d31 h]) (fun _ => by linarith) (by norm_num)
  rw [if_neg five] at three
  exact lower (3/4*(29/30)) (6/8) (30/32) (126/128)
    (by norm_num [Set.mem_Icc]) (fun _ => by linarith) (fun h => by linarith [d7 h])
    (fun h => by linarith [d31 h]) (fun h => by linarith [d127 h]) (by norm_num)

lemma squarefree_small {a : ℕ} {S : Finset ℕ}
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (odd : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x)
    (bal : (2^a+1) * (∏ x ∈ S, (1+x)) = 2*2^a*(∏ x ∈ S, x)) :
    a < 16 := by
  by_contra! large
  have ev : ((2:ℚ)^a+1) * (∏ x ∈ S, (1+(x:ℚ))) = 2*2^a*(∏ x ∈ S, (x:ℚ)) := by
    have v := congrArg (fun z : ℕ => (z:ℚ)) bal
    push_cast at v
    exact v
  have pos : (0:ℚ) < ∏ x ∈ S, (1+(x:ℚ)) := prod_pos fun _ _ => by positivity
  have p2 : (0:ℚ) < 2*2^a := by positivity
  have eq : (∏ x ∈ S, (x:ℚ)/(1+x)) = ((2:ℚ)^a+1)/(2*2^a) := by
    rw [prod_div_distrib,div_eq_div_iff pos.ne' p2.ne',mul_comm _ (2*2^a)]
    exact ev.symm
  have low : 1/2 < ∏ x ∈ S, (x:ℚ)/(1+x) := by
    rw [eq,lt_div_iff₀ p2]
    linarith
  have b := squarefree_bound pr odd low
  rw [eq,lt_div_iff₀ p2] at b
  have high := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) large
  norm_num at high
  linarith

/-- In the remaining finite range repeated prime factors exclude every exponent except 6. -/
lemma squarefree_exact {a : ℕ} {S : Finset ℕ} (low : 5 ≤ a) (ha : a < 16)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^a+1) * (∏ y ∈ S, ordCompl[2] (1+y)) = ∏ x ∈ S, x) :
    a = 6 := by
  obtain ⟨incl,close,sq,_,det⟩ := supply_rules (fun x hx => (pr x hx).1)
    (fun h => (lt_irrefl 2) (pr 2 h).2) bal
  have square (p : ℕ) (pp : p.Prime) : ¬p*p ∣ 2^a+1 := by
    intro div
    have h := (dvd_mul_right p p).trans div
    have hp := incl p pp h
    have full := (dvd_mul_of_dvd_left div (∏ y ∈ S, ordCompl[2] (1+y))).trans (dvd_of_eq bal)
    rw [← mul_prod_erase S (fun x => x) hp] at full
    obtain ⟨x,hx,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp ((Nat.mul_dvd_mul_iff_left pp.pos).mp full)
    exact ne_of_mem_erase hx ((Nat.prime_dvd_prime_iff_eq pp (pr x (mem_of_mem_erase hx)).1).mp dv).symm
  have no11 (h : 11 ∈ S) : False := by
    rcases (first_shift pr bal h (by decide)).2 with h|h <;> omega
  have no43 (h : 43 ∈ S) : False := no11 (close 43 h 11 (by decide) (by decide) (by decide))
  have no683 (h : 683 ∈ S) : False := sq _ h 3 Nat.prime_three (by decide) (by decide)
  interval_cases a
  · exact (no11 (incl 11 (by decide) (by decide))).elim
  · rfl
  · exact (no43 (incl 43 (by decide) (by decide))).elim
  · exact (no43 (close 257 (incl 257 (by norm_num) (by decide)) 43 (by decide)
      (by decide) (by decide))).elim
  · exact (square 3 Nat.prime_three (by decide)).elim
  · exact (square 5 (by decide) (by decide)).elim
  · exact (no683 (incl 683 (by norm_num) (by decide))).elim
  · exact (sq 17 (incl 17 (by decide) (by decide)) 3 Nat.prime_three (by decide) (by decide)).elim
  · exact (no683 (close 2731 (incl 2731 (by norm_num) (by decide)) 683 (by norm_num)
      (by decide) (by decide))).elim
  · have h5 := incl 5 (by decide) (by decide)
    have h29 := incl 29 (by decide) (by decide)
    have eq := det 3 (close 5 h5 3 Nat.prime_three (by decide) (by decide)) 5 h5 29 h29
      (by decide) (by decide)
    omega
  · exact (square 3 Nat.prime_three (by decide)).elim

lemma binary_width {p w : ℕ} (lo : p < 2^w) (hi : 2^w < 2*p) :
    Nat.log 2 p + 1 = w := by
  cases w with
  | zero => simp only [pow_zero] at lo hi; omega
  | succ n =>
    have le : 2^n ≤ p := by rw [pow_succ] at hi; omega
    rw [Nat.log_eq_of_pow_le_of_lt_pow le lo]

/-- Disjoint trees give distinct indices, with total binary width controlled by the valuation at 2. -/
lemma pack (test : ℕ → ℕ → Prop) {a c : ℕ} {S R : Finset ℕ} (hc : c ≠ 0) (sub : R ⊆ S)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (supply : (∏ x ∈ S, ordCompl[2] (1+x)) ∣ c * ∏ x ∈ S, x)
    (det : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z)
    (endpt : ∀ r ∈ R, ∀ y ∈ S, ¬ r ∣ ordCompl[2] (1+y))
    (noleaf : ∀ r ∈ R, 7 ≤ r → ∀ k : ℕ, r ≠ mersenne k)
    (lift : ∀ r ∈ R, ∀ T : Finset ℕ, T ⊆ S → r ∈ T →
      (∀ x ∈ T, x.Prime ∧ 7 ≤ x) →
      (∏ y ∈ T, ordCompl[2] (1+y)) = (∏ x ∈ T.erase r, x) →
      ∀ k, Odd k → (∀ x ∈ T, mersenne k ≤ x) →
        (Nat.log 2 r + 1 = ∑ x ∈ T, (1+x).factorization 2) → test r k)
    (bound : ∑ x ∈ S, (1+x).factorization 2 ≤ a+1) :
    ∃ G ⊆ R, R.card ≤ G.card + cardFactors c + 1 ∧
      G.card * (G.card+3) ≤ a+1 ∧ ∃ k w : ℕ → ℕ,
      Set.InjOn k (G : Set ℕ) ∧ (∑ r ∈ G, w r) ≤ a+1 ∧
      ∀ r ∈ G, (k r).Prime ∧ Odd (k r) ∧ 3 ≤ k r ∧ (mersenne (k r)).Prime ∧
        k r < w r ∧ r < 2^(w r) ∧ 2^(w r) < 2*r ∧
        2^(w r) ≤ 2^(k r) * (2^(w r)-r) ∧ 2^(k r) * (2^(w r)-r) < 4*2^(w r) ∧ test r (k r) := by
  obtain ⟨T,dis,tree⟩ := rooted_sets sub det endpt
  obtain ⟨C,div,eq⟩ := charges (fun x hx => (pr x hx).1) supply dis tree
  obtain ⟨G,gr,size,good⟩ := discard hc div dis
  let w (r : ℕ) := ∑ x ∈ T r, (1+x).factorization 2
  have once (r) (hr : r ∈ G) :
      ∃ k : ℕ, k.Prime ∧ Odd k ∧ 3 ≤ k ∧ mersenne k ∈ T r ∧ (mersenne k).Prime ∧
        k < w r ∧ r < 2^(w r) ∧ 2^(w r) < 2*r ∧
        2^(w r) ≤ 2^k * (2^(w r)-r) ∧ 2^k * (2^(w r)-r) < 4*2^(w r) ∧ test r k := by
    obtain ⟨rt,ts,_⟩ := tree r (gr hr)
    have clean := eq r (gr hr)
    rw [(good r hr).1,mul_one] at clean
    have large := without_three (fun x hx => pr x (ts hx)) clean (good r hr).2
    obtain ⟨k,pk,ok,k3,mem,lo,win⟩ := locate rt large clean
      (fun x hx y hy z hz => det x (ts hx) y (ts hy) z (ts hz))
    have lt : mersenne k < r := lt_of_le_of_ne (lo _ rt)
      (noleaf r (gr hr) (large _ rt).2 k).symm
    refine ⟨k,pk,ok,k3,mem,(pr _ (ts mem)).1,?_,win.1,win.2.1,win.2.2.1,win.2.2.2,
      lift r (gr hr) _ ts rt large clean k ok lo (binary_width win.1 win.2.1)⟩
    change r < 2^(w r) ∧ _ at win
    by_contra! rev
    have := Nat.pow_le_pow_right (by decide : 0 < 2) rev
    unfold mersenne at lt
    omega
  choose! k hk using once
  have inj : Set.InjOn k (G : Set ℕ) := by
    intro r hr s hs e
    have a := (hk r hr).2.2.2.1
    have b := (hk s hs).2.2.2.1
    rw [e] at a
    by_contra ne
    exact disjoint_left.mp (dis (gr hr) (gr hs) ne) a b
  have disG : (G : Set ℕ).PairwiseDisjoint T := fun _ hx _ hy => dis (gr hx) (gr hy)
  have budget : ∑ r ∈ G, w r ≤ a+1 := by
    have part : G.biUnion T ⊆ S := biUnion_subset.mpr fun r hr => (tree r (gr hr)).2.1
    unfold w
    rw [← sum_biUnion disG]
    exact (sum_le_sum_of_subset part).trans bound
  refine ⟨G,gr,size,square_cost budget inj ?_,k,w,inj,budget,?_⟩
  · intro r hr
    obtain ⟨_,ok,k3,_,_,lt,_⟩ := hk r hr
    exact ⟨ok,k3,lt⟩
  intro r hr
  obtain ⟨pk,ok,k3,_,pp,rest⟩ := hk r hr
  exact ⟨pk,ok,k3,pp,rest⟩

lemma detect {T : Finset ℕ} {p a k : ℕ} (hr : p ∈ T) (div : p ∣ 2^a+1)
    (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
    (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase p, x)
    (det : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z)
    (lo : ∀ x ∈ T, mersenne k ≤ x) (odd : Odd k)
    (size : Nat.log 2 p + 1 = ∑ x ∈ T, (1+x).factorization 2) :
    let W := fun (p k : ℕ) =>
      let z := 2^(Nat.log 2 p + 1)
      z ≤ 2^k * (z-p) ∧ 2^k * (z-p) < 4*z
    let U := ((1+p)/2).primeFactors
    p%12 = 1 ∧ (∀ q ∈ U, q%3 = 1 ∧ q%5 ≠ 4) ∧
      (((1+p)/2).Prime ∨ 2 ≤ U.card ∧ U.card * (U.card+k-1) + 1 ≤ Nat.log 2 p + 1 ∧
        ∀ q ∈ U, ∃ j ∈ Icc k (Nat.log 2 q + 1), (mersenne j).Prime ∧ W q j) := by
  intro W U
  obtain ⟨res,one,_,localtest⟩ := seed_shape hr div large clean
  obtain ⟨u,weight,j,v,_,_,cert⟩ := child_data hr large clean det lo odd one
  refine ⟨res,fun q hq => (localtest q hq).2,?_⟩
  by_cases small : U.card ≤ 1
  · left
    have b := (large _ hr).2
    have nz : U.card ≠ 0 := by
      intro zero
      change (1+p)/2 = ∏ q ∈ U, q at u
      rw [card_eq_zero.mp zero,prod_empty] at u
      omega
    obtain ⟨q,hq⟩ := card_eq_one.mp (show U.card = 1 by omega)
    have h : q ∈ U := by simp [hq]
    have pp := Nat.prime_of_mem_primeFactors h
    change (1+p)/2 = ∏ q ∈ U, q at u
    rw [hq,prod_singleton] at u
    rwa [u]
  right
  refine ⟨by omega, size.symm ▸ weight,?_⟩
  intro q hq
  obtain ⟨_,_,pm,kj,jv,v1,v2,win⟩ := cert q hq
  have width := binary_width v1 v2
  refine ⟨j q,mem_Icc.mpr ⟨kj,by rwa [width]⟩,pm,?_⟩
  unfold W
  rw [width]
  exact win

/-- Translate the support restrictions into two counts computed from the exponent alone. -/
lemma count_indices {a c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (supply : (∏ x ∈ S, ordCompl[2] (1+x)) ∣ c * ∏ x ∈ S, x)
    (origin : 2^a+1 ∣ c * ∏ x ∈ S, x)
    (det : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ∣ ordCompl[2] (1+y) → x ∣ ordCompl[2] (1+z) → y = z)
    (endpt : ∀ r ∈ S, r ∣ 2^a+1 → ∀ y ∈ S, ¬ r ∣ ordCompl[2] (1+y))
    (noleaf : ∀ r ∈ S, r ∣ 2^a+1 → 7 ≤ r → ∀ k : ℕ, r ≠ mersenne k)
    (bound : ∑ x ∈ S, (1+x).factorization 2 ≤ a+1) :
    let F := (2^a+1).primeFactors
    let E := F.filter fun p => p%12 ≠ 1 ∨
      ∃ q ∈ ((1+p)/2).primeFactors, q%3 ≠ 1 ∨ q%5 = 4
    let W := fun (p k : ℕ) =>
      let z := 2^(Nat.log 2 p + 1)
      z ≤ 2^k * (z-p) ∧ 2^k * (z-p) < 4*z
    let B := c.primeFactors.card + cardFactors c + 1
    let I := ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧ ((1+p)/2).Prime)
    let J := ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧
        let U := ((1+p)/2).primeFactors
        2 ≤ U.card ∧ U.card * (U.card+k-1) + 1 ≤ Nat.log 2 p + 1 ∧
        ∀ q ∈ U, ∃ j ∈ Icc k (Nat.log 2 q + 1), (mersenne j).Prime ∧ W q j)
    (∃ n : ℕ, n*(n+3) ≤ a+1 ∧ F.card ≤ n+B) ∧
      E.card ≤ B ∧ (F.filter fun p => 2*a ∣ p-1).card ≤ I.card+J.card+B := by
  intro F E W B I J
  let R := F ∩ S
  let test := fun (p k : ℕ) =>
    let U := ((1+p)/2).primeFactors
    p%12 = 1 ∧ (∀ q ∈ U, q%3 = 1 ∧ q%5 ≠ 4) ∧
      (((1+p)/2).Prime ∨ 2 ≤ U.card ∧ U.card * (U.card+k-1) + 1 ≤ Nat.log 2 p + 1 ∧
        ∀ q ∈ U, ∃ j ∈ Icc k (Nat.log 2 q + 1), (mersenne j).Prime ∧ W q j)
  have sub : R ⊆ S := inter_subset_right
  have rf : R ⊆ F := inter_subset_left
  have dv (r) (hr : r ∈ R) := Nat.dvd_of_mem_primeFactors (rf hr)
  have lift (r) (hr : r ∈ R) (T : Finset ℕ) (ts : T ⊆ S) (rt : r ∈ T)
      (large : ∀ x ∈ T, x.Prime ∧ 7 ≤ x)
      (clean : (∏ y ∈ T, ordCompl[2] (1+y)) = ∏ x ∈ T.erase r, x)
      (k : ℕ) (ok : Odd k) (lo : ∀ x ∈ T, mersenne k ≤ x)
      (size : Nat.log 2 r + 1 = ∑ x ∈ T, (1+x).factorization 2) : test r k :=
    detect rt (dv r hr) large clean (fun x hx y hy z hz =>
      det x (ts hx) y (ts hy) z (ts hz)) lo ok size
  obtain ⟨G,gr,loss,cost,k,w,inj,budget,data⟩ := pack test hc sub pr supply det
    (fun r hr => endpt r (sub hr) (dv r hr)) (fun r hr => noleaf r (sub hr) (dv r hr))
    lift bound
  have gf : G ⊆ F := Subset.trans gr rf
  have cover : F ⊆ R ∪ c.primeFactors := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    rcases pp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans origin) with cp | sp
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pp,cp,hc⟩)
    obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finsetProd_iff _).mp sp
    have eq := (Nat.prime_dvd_prime_iff_eq pp (pr q hq).1).mp pq
    exact mem_union_left _ (mem_inter.mpr ⟨hp,eq.symm ▸ hq⟩)
  have fc := (card_le_card cover).trans (card_union_le ..)
  have size : F.card ≤ G.card+B := by unfold B; omega
  have rest : (F \ G).card ≤ B := by have := card_sdiff_add_card_eq_card gf; omega
  have accepted (p) (hp : p ∈ G) : p ∈ F \ E := by
    obtain ⟨_,_,_,_,_,_,_,_,_,res,modq,_⟩ := data p hp
    refine mem_sdiff.mpr ⟨gf hp,?_⟩
    intro bad
    simp only [E,mem_filter] at bad
    rcases bad.2 with ne | ⟨q,hq,h⟩
    · exact ne res
    exact h.elim (fun z => z (modq q hq).1) (modq q hq).2
  have eb : E ⊆ F \ G := by
    intro p hp
    have pf : p ∈ F := by
      have h := hp
      simp only [E,mem_filter] at h
      exact h.1
    exact mem_sdiff.mpr ⟨pf,
      fun pg => (mem_sdiff.mp (accepted p pg)).2 hp⟩
  refine ⟨⟨G.card,cost,size⟩,(card_le_card eb).trans rest,?_⟩
  let H := G.filter fun p => 2*a ∣ p-1
  have hit : Set.MapsTo k (H : Set ℕ) (↑(I ∪ J) : Set ℕ) := by
    intro p hp
    obtain ⟨pg,cong⟩ := mem_filter.mp hp
    obtain ⟨_,_,k3,pk,kw,lo,hi,ar,br,_,_,cases⟩ := data p pg
    have wle := (single_le_sum (f:=w) (fun x _ => Nat.zero_le _) pg).trans budget
    have ki := mem_Icc.mpr (show 3 ≤ k p ∧ k p ≤ a+1 from ⟨k3,kw.le.trans wle⟩)
    have ww : W p (k p) := by
      unfold W
      rw [binary_width lo hi]
      exact ⟨ar,br⟩
    rcases cases with prime | composite
    · exact mem_union_left _ (mem_filter.mpr ⟨ki,pk,p,accepted p pg,cong,ww,prime⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ki,pk,p,accepted p pg,cong,ww,composite⟩)
  have n := (card_le_card_of_injOn k hit (fun _ hp _ hq =>
    inj (mem_filter.mp hp).1 (mem_filter.mp hq).1)).trans (card_union_le I J)
  have outside : F.filter (fun p => 2*a ∣ p-1) ⊆ H ∪ (F \ G) := by
    intro p hp
    obtain ⟨pf,cong⟩ := mem_filter.mp hp
    by_cases pg : p ∈ G
    · exact mem_union_left _ (mem_filter.mpr ⟨pg,cong⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨pf,pg⟩)
  exact (card_le_card outside).trans ((card_union_le ..).trans (Nat.add_le_add n rest))

lemma only_support {S : Finset ℕ}
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (2^6+1) * (∏ x ∈ S, (1+x)) = 2*2^6*(∏ x ∈ S, x)) :
    S = {3,5,7,13} := by
  apply OMA.R_Erdos1052_erdos_1052_R2.unique_squarefree_completion
    (by decide : 2^6+1 ≠ 0) (fun x hx => ⟨(pr x hx).1,(pr x hx).2.ne'⟩) _ bal
  · norm_num [prod_insert]
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> decide

lemma only_index {S : Finset ℕ} {a c : ℕ} (eq : a = 6) (ce : c = 1)
    (supp : S = {3,5,7,13}) :
    S.filter (fun p => p ∣ 2 ^ a + 1 ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ 2 * a ∣ p - 1 ∧
        (∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1) ∧
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
        ∀ y ∈ S, ¬ p ∣ 1 + y) = {13} := by
  subst a c S
  ext x
  simp only [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hx,_,_,div,_⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num at div
    rfl
  intro e
  subst x
  refine ⟨by simp,by decide,by decide,by decide,?_,?_,?_⟩
  · intro d hd lt od
    interval_cases d <;> norm_num at hd <;> norm_num at od
    norm_num
  · simp
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> decide

/-- Replacing 9 and 5 by 3 preserves the unitary abundance, since (10/9)(6/5)=4/3. -/
lemma exchange {a : ℕ} {S : Finset ℕ}
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x) (out : 3 ∉ S)
    (bal : ((2^a+1)*10) * (∏ p ∈ S, (1+p)) = 2*(2^a*9)*(∏ p ∈ S, p)) :
    ∃ T : Finset ℕ, 5 ∉ T ∧ (∀ x ∈ T, x.Prime ∧ 2 < x) ∧
      (2^a+1) * (∏ p ∈ T, (1+p)) = 2*(2^a)*(∏ p ∈ T, p) := by
  have p5 : Nat.Prime 5 := by decide
  have no : ¬ 5 ∣ 2*(2^a*9) := by
    rw [p5.dvd_mul,p5.dvd_mul]
    exact fun h => h.elim (by decide)
      (fun g => g.elim (fun d => (by decide : ¬5 ∣ 2) (p5.dvd_of_dvd_pow d)) (by decide))
  have div : 5 ∣ 2*(2^a*9)*(∏ p ∈ S, p) := by
    rw [← bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 5 ∣ 10) _) _
  obtain ⟨p,hp,dv⟩ := (p5.prime.dvd_finsetProd_iff _).mp ((p5.dvd_mul.mp div).resolve_left no)
  have e := (Nat.prime_dvd_prime_iff_eq p5 (pr p hp).1).mp dv
  have h5 : 5 ∈ S := e.symm ▸ hp
  have no3 : 3 ∉ S.erase 5 := fun h => out (mem_of_mem_erase h)
  refine ⟨insert 3 (S.erase 5),by simp,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x
      decide
    exact pr x (mem_of_mem_erase h)
  rw [← mul_prod_erase S (fun p => 1+p) h5,← mul_prod_erase S (fun p => p) h5] at bal
  rw [prod_insert no3,prod_insert no3]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15)
  convert bal using 1 <;> ring

lemma square_obstruction {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (ns : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * (∏ x ∈ S, x))
    {p : ℕ} (pp : p.Prime) (ne : p ≠ 2) (nc : ¬ p ∣ c) :
    ¬ p*p ∣ ∏ q ∈ c.primeFactors, (1+q^c.factorization q) := by
  intro div
  have big : p*p ∣ 2*(2^a*c)*(∏ x ∈ S, x) := by
    rw [← bal,OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _
  have no : ¬ p ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have np : ¬ p ∣ 2*(2^a*c) := by
    rw [pp.dvd_mul,pp.dvd_mul]
    exact fun h => h.elim no (fun t => t.elim (fun dv => no (pp.dvd_of_dvd_pow dv)) nc)
  have dv := (pp.dvd_mul.mp ((dvd_mul_right p p).trans big)).resolve_left np
  obtain ⟨x,hx,px⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
  have e := (Nat.prime_dvd_prime_iff_eq pp (ns x hx).1).mp px
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3.sq_not_dvd_rhs
    a c S ha ns p (e.symm ▸ hx) big

/-- An exact power of a prime congruent to 2 modulo 3, with exponent 3 modulo 6, supplies two factors of 3. -/
lemma cube_obstruction {c q : ℕ} (hq : q ∈ c.primeFactors) (res : q%3 = 2)
    (e : c.factorization q % 6 = 3) :
    3*3 ∣ ∏ x ∈ c.primeFactors, (1+x^c.factorization x) := by
  have modn : 9 ∣ 1+q^3 := by
    have h : q%9 = 2 ∨ q%9 = 5 ∨ q%9 = 8 := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    rcases h with h|h|h <;> rw [h]
  let k := 2*(c.factorization q / 6)+1
  have odd : Odd k := ⟨_,rfl⟩
  have eq : c.factorization q = 3*k := by unfold k; omega
  apply dvd_trans _ (dvd_prod_of_mem (fun x => 1+x^c.factorization x) hq)
  rw [eq,pow_mul]
  have h := odd.add_dvd_pow_add_pow (1:ℤ) ((q:ℤ)^3)
  rw [one_pow] at h
  apply dvd_trans modn
  exact_mod_cast h

lemma core_one {a : ℕ} {S : Finset ℕ} (lo : 5 ≤ a)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (bal : (∏ p ∈ (2^a*1).primeFactors, (1+p^(2^a*1).factorization p)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*1)) * (∏ x ∈ S, x)) : a = 6 ∧ S = {3,5,7,13} := by
  have ha : 0 < a := by omega
  have odd := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq ha odd_one
    (fun x hx => ⟨(pr x hx).1,(pr x hx).2.ne'⟩) bal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha odd_one] at bal
  simp only [Nat.primeFactors_one,prod_empty,mul_one] at bal
  simp only [Nat.primeFactors_one,prod_empty, Nat.factorization_one,Finsupp.coe_zero,
    Pi.zero_apply,pow_zero,Nat.div_one,mul_one,one_mul] at odd
  have eq := squarefree_exact lo (squarefree_small pr odd bal) pr odd
  rw [eq] at bal
  exact ⟨eq,only_support pr bal⟩

lemma core_nine {a : ℕ} {S : Finset ℕ} (lo : 5 ≤ a)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (ns : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*9)
    (bal : (∏ p ∈ (2^a*9).primeFactors, (1+p^(2^a*9).factorization p)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*9)) * (∏ x ∈ S, x)) : False := by
  have no3 : 3 ∉ S := fun h => (ns 3 h).2 (dvd_mul_of_dvd_right (by decide : 3 ∣ 9) _)
  have ha : 0 < a := by omega
  have nine : (∏ p ∈ (9:ℕ).primeFactors, (1+p^(9:ℕ).factorization p)) = 10 := by
    decide +kernel
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha (by decide : Odd 9),nine] at bal
  obtain ⟨T,nt,good,h⟩ := exchange pr no3 bal
  have supp := (core_one lo good (by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha odd_one]
    simpa using h)).2
  exact nt (by simp [supp])

/-- Unconditional bounds for the entire set of seed divisors and for those congruent to one modulo 2a. -/
lemma core_estimate {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (pr : ∀ x ∈ S, x.Prime ∧ 2 < x)
    (ns : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * (∏ x ∈ S, x)) :
    let F := (2^a+1).primeFactors
    let E := F.filter fun p => p%12 ≠ 1 ∨
      ∃ q ∈ ((1+p)/2).primeFactors, q%3 ≠ 1 ∨ q%5 = 4
    let W := fun (p k : ℕ) =>
      let z := 2^(Nat.log 2 p + 1)
      z ≤ 2^k * (z-p) ∧ 2^k * (z-p) < 4*z
    let B := c.primeFactors.card + cardFactors c + 1
    let I := ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧ ((1+p)/2).Prime)
    let J := ((Icc 3 (a+1)).filter fun k => (mersenne k).Prime ∧
      ∃ p ∈ F \ E, 2*a ∣ p-1 ∧ W p k ∧
        let U := ((1+p)/2).primeFactors
        2 ≤ U.card ∧ U.card * (U.card+k-1) + 1 ≤ Nat.log 2 p + 1 ∧
        ∀ q ∈ U, ∃ j ∈ Icc k (Nat.log 2 q + 1), (mersenne j).Prime ∧ W q j)
    (∃ n : ℕ, n*(n+3) ≤ a+1 ∧ F.card ≤ n+B) ∧
      E.card ≤ B ∧ (F.filter fun p => 2*a ∣ p-1).card ≤ I.card+J.card+B := by
  have ps (x) (hx : x ∈ S) : x.Prime ∧ x ≠ 2 := ⟨(pr x hx).1,(pr x hx).2.ne'⟩
  have h := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq ha hc ps bal
  have w := (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2.two_adic_budget ha hc ps bal).1
  let d (x : ℕ) := ordCompl[2] (1+x)
  have pay : (∏ x ∈ S, d x) ∣ c * ∏ x ∈ S, x := dvd_of_mul_left_eq _ h
  have origin : 2^a+1 ∣ c * ∏ x ∈ S, x := by
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have det (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S)
      (xy : x ∣ d y) (xz : x ∣ d z) : y = z := by
    have b := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne'
      (fun p hp => (pr p hp).1) (fun p _ => (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne')
      pay (pr x hx).1
    have nc : ¬ x ∣ c := fun t => (ns x hx).2 (dvd_mul_of_dvd_right t _)
    rw [Nat.factorization_eq_zero_of_not_dvd nc,if_pos hx,zero_add] at b
    exact card_le_one.mp b _ (mem_filter.mpr ⟨hy,xy⟩) _ (mem_filter.mpr ⟨hz,xz⟩)
  have top (r) (hr : r ∈ S) (dv : r ∣ 2^a+1) (y) (hy : y ∈ S) : ¬ r ∣ d y :=
    fun t => (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3.seed_root a c S ha hc ns bal r hr dv).2
      y hy (t.trans (Nat.ordCompl_dvd ..))
  have nonleaf (r) (hr : r ∈ S) (dv : r ∣ 2^a+1) (b : 7 ≤ r) (k : ℕ) :
      r ≠ mersenne k := by
    intro eq
    have id : r+1 = 2^k := by
      unfold mersenne at eq
      omega
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.mersenne_not_dvd_seed (pr r hr).1 (by omega) id dv
  exact count_indices hc.pos.ne' pr pay origin det top nonleaf (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 c hc _
  let B := c.primeFactors.card + cardFactors c + 1
  obtain ⟨K₁,b₁⟩ := h1 B
  obtain ⟨K₂,b₂⟩ := h2 B
  let bad := ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧
    p*p ∣ ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  refine ⟨if c=1 then 1 else if c=9 ∨ bad then 0 else max 16 (K₁+K₂+B),?_⟩
  intro a S b u ha _ sub ns bal budget
  have pr (x) (hx : x ∈ S) : x.Prime ∧ 2 < x := ⟨(ns x hx).1,(mem_Icc.mp (sub hx)).1⟩
  by_cases small : c=1
  · rw [if_pos small]
    have eq : a=6 ∧ S = {3,5,7,13} := by
      unfold u b at bal
      rw [small] at bal
      exact core_one ha pr bal
    rw [only_index eq.1 small eq.2,card_singleton]
  rw [if_neg small]
  by_cases blocked : c=9 ∨ bad
  · exfalso
    rcases blocked with nine | ⟨p,pp,ne,nc,dv⟩
    · unfold u b at bal
      unfold b at ns
      rw [nine] at ns bal
      exact core_nine ha pr ns bal
    exact square_obstruction (by omega : 0 < a) hc ns bal pp ne nc dv
  rw [if_neg blocked]
  by_cases a16 : 16 ≤ a
  · have est := core_estimate (by omega : 0 < a) hc pr ns bal
    obtain ⟨_,eb,lim⟩ := est
    have h := lim.trans (Nat.add_le_add_right (Nat.add_le_add (b₁ a a16 eb) (b₂ a a16 eb)) B)
    apply le_trans _ (le_max_right 16 _)
    refine le_trans ?_ h
    apply card_le_card
    intro p hp
    obtain ⟨ps,dv,_,cong,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(pr p ps).1,dv,by positivity⟩,cong⟩
  exact (card_filter_le ..).trans (le_trans (by omega : S.card ≤ 16) (le_max_left ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3_H2_R1_H2_R1
