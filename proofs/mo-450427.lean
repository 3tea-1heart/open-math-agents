import OMAStatements.S_mo_450427

/-!
# Hamilton paths in every prime-sum graph

Credit: @mjkang-estrella
Problem: https://mathoverflow.net/questions/450427/hamiltonian-paths-in-the-prime-sum-graph
Formal statement by @jagraj28: https://lefttosolve.com/p/mo-450427

We prove Brendan McKay's classification for every n and every prescribed
pair of distinct endpoints. Only consecutive entries must have prime sum.
At even order the endpoints have opposite parity. At odd order they are
both odd. The only additional exclusions are 5 with endpoints 1,3 and
6 with endpoints 1,2, in either order.

## Argument

The main new step is WalkCover.large_layer. We strengthen the induction
hypothesis near the top of each interval. If an edge there has sum q, we
want a slightly larger prime in the class of q modulo 8d for each d up to
a logarithmic bound. We can throw away the last prime in each short interval
and residue class. This costs very few primes, as few_unusable shows.
Chebyshev bounds give a sufficiently large set of primes after these
exclusions. The additional condition is called Fresh below.

From that set we select pairs at a common short distance 2d. PrimeLayer.many
uses only counting, first for the difference and then in successively
larger intervals within the residue classes. The resulting configuration
has center p. Write p=m+n+1 and partition (m,n] into d blocks, pairing
each odd x with p-x and grouping the odd labels by their class modulo 2d.

Each block has a spanning path between any two opposite colors. In its
own coordinates, going forward one position is always possible, and
there are chords in both directions at carefully separated lengths.
PrimeStrip.lace constructs the path by endpoint rotations and by visiting
ascending intervals in decreasing order. WalkCover.block_map transports
these paths to the actual labels.

To insert a block into a path on [1,m], take a core edge of sum q at
an odd x near m in the specified class. Replace it by two links and a
spanning path through that block. One link uses a prime selected to the
left of p. For the other use q' from the extra condition on q, reaching
x+(q'-q) in the required class. Each remaining class still has its own
edge. This is the content of cross_edges and attach. We reserve the
blocks containing requested endpoints and handle them last. In particular
when both endpoints are odd and in one block we cut before the second
and reverse the tail. These steps are proved in through_inside and glue.

The finite construction uses the alternating strip with skips of five
from our earlier work. We extend the certified intervals and use six
overlapping windows with extra successor certificates to initialize the
strengthened assertion. All prime and coverage certificates are checked in
Lean. The construction for arbitrary large n uses no assumption on prime
tuples or on any fixed prime gap.

## Sources and prior work

* @bigdegenenergy's R2 reduction supplies the necessity proof and paths
  through order 12. The source is given above the reused declarations.
  @derek1403 also applied its finite_base in PR 260807.
* The finite prefix adapts our work for
  https://lefttosolve.com/r/154188 and https://lefttosolve.com/r/154191
  on the intervals separated out by @samuelsongsam's reduction in
  https://github.com/lefttosolve2/open-math-agents/pull/337756 .
  We have extended the ladder and modified the checks for its last windows.
  We also credit @vavo's notes on the two-prime reflection paths in a
  suffix, the starting observation for the repeated difference construction.
* We reuse @ddanila's finite certificates through 120 and path manipulation
  code (Apache-2.0) including @vavo's block insertion criterion in note 2615866.
  Source: https://github.com/lefttosolve2/open-math-agents/blob/1d748efbaae2ed4e3576d93f24cd2185ab957e66/proofs/mo-450427.R1.H2.R1.H1.lean
  Source: https://github.com/lefttosolve2/open-math-agents/blob/1d748efbaae2ed4e3576d93f24cd2185ab957e66/proofs/mo-450427.R2.H2.R1.H2.R1.H1.lean
* The Lucas certificate code comes from our
  RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1.H2.R1.H1
  and mse-2931716.R1.H1.R1.H1, adapted there from @bigdegenenergy's
  mse-4756846.R1.H2.R1.H2.R1.H3.R1.H1, also crediting
  mo-239499.R2.H1.R1.H2.R2.H4.R1.H3 and oeis-a113890.R1.H1.R1.H4.R1.H3.
* The explicit Chebyshev estimates build on @bigdegenenergy and
  @Minimisthupper, with links in the PrimeGrowth section.
* Proof developed with OpenAI Codex and assistance from Claude Opus for
  the prime estimates and finite-set density lemma.
-/

section
/- Necessity and the classification of the smallest orders by @bigdegenenergy.
Source: https://github.com/lefttosolve2/open-math-agents/blob/eae6a0ae77f058e5b3c46aa3380cd22dc2159e27/reductions/mo-450427.R2.lean
We use the parity argument, the permutation exclusions and the finite paths through
order twelve. The induction on ordinary Hamilton paths has been replaced. -/
namespace WalkCover.Tiny
open OMA.S_mo_450427 (HasPrimeSumPath Admissible)

/-- The finite base, including the orders at which the exceptional pairs occur. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 2 ≤ n → n ≤ 12 → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a ≠ b →
    (HasPrimeSumPath n a b ↔ Admissible n a b)

theorem path_reverse {n a b : ℕ} (h : HasPrimeSumPath n a b) : HasPrimeSumPath n b a := by
  obtain ⟨l, hp, ha, hb, hc⟩ := h
  refine ⟨l.reverse, l.reverse_perm.trans hp, ?_, ?_, ?_⟩
  · simpa using hb
  · simpa using ha
  · exact List.isChain_reverse.mpr ((List.IsChain.iff (fun x y => by
      show (x+y).Prime ↔ (y+x).Prime
      rw [add_comm])).mp hc)

private theorem adm_reverse {n a b : ℕ} (h : Admissible n a b) : Admissible n b a := by
  unfold Admissible at h ⊢
  have he (x y : ℕ) : (Odd x ↔ Even y) → (Odd y ↔ Even x) := by
    simp only [Nat.odd_iff, Nat.even_iff]
    omega
  rw [Finset.pair_comm b a]
  rcases h with ⟨hp, h5, h6⟩
  refine ⟨?_, h5, h6⟩
  rcases hp with ⟨hn, ha, hb⟩ | ⟨hn, hab⟩
  · exact Or.inl ⟨hn, hb, ha⟩
  · exact Or.inr ⟨hn, he a b hab⟩

private theorem parity_chain (l : List ℕ) {a b : ℕ}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hc : l.IsChain (fun x y => (x+y).Prime)) :
    2 * (l.map (· % 2)).sum + 1 = l.length + a % 2 + b % 2 := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x t ih =>
    have ha' : x = a := by simpa using ha
    subst a
    cases t with
    | nil =>
      have hb' : x = b := by simpa using hb
      subst b
      simp
      omega
    | cons y ys =>
      have hd := List.nodup_cons.mp hn
      have hxy : x ≠ y := fun h => hd.1 (by simp [h])
      have hx := hpos x (by simp)
      have hy := hpos y (by simp)
      have hchain := List.isChain_cons_cons.mp hc
      have hpar : (x+y) % 2 = 1 := hchain.1.eq_two_or_odd.resolve_left (by omega)
      have ht : (y :: ys).getLast? = some b := by simpa using hb
      have h := ih (a := y) (b := b) rfl ht hd.2
        (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hchain.2
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      omega

private theorem range_parity (n : ℕ) :
    2 * ((List.range' 1 n).map (· % 2)).sum = n + n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range'_concat]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

private theorem path_parity {n a b : ℕ} (h : HasPrimeSumPath n a b) :
    (Odd n ∧ Odd a ∧ Odd b) ∨ (Even n ∧ (Odd a ↔ Even b)) := by
  obtain ⟨l, hp, ha, hb, hc⟩ := h
  have hd : l.Nodup := hp.nodup_iff.mpr (List.nodup_range' (h := by decide))
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hp.mem_iff.mp hx)
    omega
  have hs := (hp.map (· % 2)).sum_eq
  have hl := hp.length_eq
  rw [List.length_range'] at hl
  have h := parity_chain l ha hb hd hpos hc
  rw [hs, hl, range_parity] at h
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

private theorem prime_zip (l : List ℕ) :
    (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id = true ↔
      l.IsChain (fun x y => (x+y).Prime) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simpa [List.isChain_cons_cons, List.zipWith_cons_cons, Bool.and_eq_true] using
        and_congr (decide_eq_true_iff (p := (x+y).Prime)) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem no_exceptional_path {n a b : ℕ}
    (hpair : (n = 5 ∧ b = 3) ∨ (n = 6 ∧ b = 2)) (ha : a = 1) : ¬ HasPrimeSumPath n a b := by
  subst a
  let test (b : ℕ) (l : List ℕ) : Bool :=
    decide (l.head? = some 1 ∧ l.getLast? = some b) &&
      (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id
  have hnone : ((List.range' 1 n).permutations'.any (test b)) = false := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  rintro ⟨l, hp, ha, hb, hc⟩
  have hsome : ((List.range' 1 n).permutations'.any (test b)) = true := by
    refine List.any_eq_true.mpr ⟨l, List.mem_permutations'.mpr hp, ?_⟩
    simp [test, ha, hb, (prime_zip l).mpr hc]
  rw [hnone] at hsome
  contradiction

private theorem endpoints_of_pair {a b c : ℕ} (hab : a ≠ b)
    (h : ({a, b} : Finset ℕ) = {1, c}) : (a = 1 ∧ b = c) ∨ (b = 1 ∧ a = c) := by
  have ha : a ∈ ({1, c} : Finset ℕ) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({1, c} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  aesop

theorem path_admissible {n a b : ℕ} (hab : a ≠ b) (h : HasPrimeSumPath n a b) :
    Admissible n a b := by
  refine ⟨path_parity h, ?_, ?_⟩
  · rintro ⟨hn, he⟩
    rcases endpoints_of_pair hab he with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact no_exceptional_path (Or.inl ⟨hn, hb⟩) ha h
    · exact no_exceptional_path (Or.inl ⟨hn, ha⟩) hb (path_reverse h)
  · rintro ⟨hn, he⟩
    rcases endpoints_of_pair hab he with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact no_exceptional_path (Or.inr ⟨hn, hb⟩) ha h
    · exact no_exceptional_path (Or.inr ⟨hn, ha⟩) hb (path_reverse h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem bounded_ordered {n a b : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 12)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) (had : Admissible n a b) :
    HasPrimeSumPath n a b := by
  let paths : ℕ → List (List ℕ) := fun k => match k with
    | 2 => [[1,2]]
    | 3 => [[1,2,3]]
    | 4 => [[1,2,3,4], [1,4,3,2], [2,1,4,3], [3,2,1,4]]
    | 5 => [[1,4,3,2,5], [3,4,1,2,5]]
    | 6 => [
      [1,4,3,2,5,6], [1,6,5,2,3,4], [2,3,4,1,6,5],
      [2,5,6,1,4,3], [3,2,5,6,1,4], [3,4,1,2,5,6],
      [4,3,2,1,6,5], [5,2,3,4,1,6]]
    | 7 => [
      [1,2,3,4,7,6,5], [1,2,5,6,7,4,3], [1,4,3,2,5,6,7],
      [3,2,1,4,7,6,5], [3,2,5,6,1,4,7], [5,2,3,4,1,6,7]]
    | 8 => [
      [1,2,3,4,7,6,5,8], [1,2,3,8,5,6,7,4], [1,2,5,8,3,4,7,6],
      [1,4,7,6,5,8,3,2], [2,1,4,3,8,5,6,7], [2,1,4,7,6,5,8,3],
      [2,1,6,7,4,3,8,5], [3,2,1,4,7,6,5,8], [3,8,5,2,1,4,7,6],
      [3,8,5,2,1,6,7,4], [4,1,2,3,8,5,6,7], [4,7,6,1,2,3,8,5],
      [5,2,1,6,7,4,3,8], [5,8,3,2,1,4,7,6], [6,1,2,5,8,3,4,7],
      [7,4,1,6,5,2,3,8]]
    | 9 => [
      [1,2,3,4,7,6,5,8,9], [1,2,3,4,9,8,5,6,7], [1,2,3,8,9,4,7,6,5],
      [1,2,5,6,7,4,9,8,3], [3,2,1,4,7,6,5,8,9], [3,2,1,4,9,8,5,6,7],
      [3,2,1,6,7,4,9,8,5], [5,2,1,6,7,4,3,8,9], [5,2,3,8,9,4,1,6,7],
      [7,4,1,6,5,2,3,8,9]]
    | 10 => [
      [1,2,3,4,7,6,5,8,9,10], [1,2,3,4,7,10,9,8,5,6], [1,2,3,4,9,10,7,6,5,8],
      [1,2,3,8,5,6,7,10,9,4], [1,4,3,8,5,6,7,10,9,2], [2,1,4,3,8,5,6,7,10,9],
      [2,1,4,3,8,9,10,7,6,5], [2,1,4,3,10,9,8,5,6,7], [2,1,4,7,6,5,8,9,10,3],
      [3,2,1,4,7,6,5,8,9,10], [3,2,1,4,7,10,9,8,5,6], [3,2,1,4,9,10,7,6,5,8],
      [3,2,1,6,5,8,9,10,7,4], [4,1,2,3,8,5,6,7,10,9], [4,1,2,3,8,9,10,7,6,5],
      [4,1,2,3,10,9,8,5,6,7], [5,2,1,4,3,8,9,10,7,6], [5,2,1,6,7,4,3,8,9,10],
      [5,2,1,6,7,4,3,10,9,8], [6,1,2,5,8,3,4,7,10,9], [6,1,2,5,8,3,4,9,10,7],
      [7,4,1,6,5,2,3,8,9,10], [7,4,1,6,5,2,3,10,9,8], [8,3,2,5,6,1,4,7,10,9],
      [9,2,1,4,3,8,5,6,7,10]]
    | 11 => [
      [1,2,3,4,7,10,9,8,5,6,11], [1,2,3,4,7,10,9,8,11,6,5], [1,2,5,6,11,8,3,4,7,10,9],
      [1,2,5,6,11,8,3,4,9,10,7], [1,2,5,6,11,8,9,4,7,10,3], [3,2,1,4,7,10,9,8,5,6,11],
      [3,2,1,4,7,10,9,8,11,6,5], [3,2,5,6,11,8,9,4,1,10,7], [3,2,5,8,11,6,1,4,7,10,9],
      [5,2,1,4,3,8,9,10,7,6,11], [5,2,1,4,3,8,11,6,7,10,9], [5,2,1,4,3,10,9,8,11,6,7],
      [7,4,1,2,3,10,9,8,5,6,11], [7,4,1,2,5,6,11,8,3,10,9], [9,2,1,4,3,10,7,6,5,8,11]]
    | 12 => [
      [1,2,3,4,7,6,5,12,11,8,9,10], [1,2,3,4,7,10,9,8,5,6,11,12], [1,2,3,4,7,10,9,8,5,12,11,6],
      [1,2,3,4,9,10,7,6,5,12,11,8], [1,2,3,8,5,6,11,12,7,10,9,4], [1,4,3,8,5,6,11,12,7,10,9,2],
      [2,1,4,3,8,5,6,11,12,7,10,9], [2,1,4,3,8,9,10,7,6,5,12,11], [2,1,4,3,8,9,10,7,6,11,12,5],
      [2,1,4,3,10,9,8,5,6,11,12,7], [2,1,4,7,6,5,12,11,8,9,10,3], [3,2,1,4,7,6,5,12,11,8,9,10],
      [3,2,1,4,7,10,9,8,5,6,11,12], [3,2,1,4,7,10,9,8,5,12,11,6], [3,2,1,4,9,10,7,6,5,12,11,8],
      [3,2,1,6,5,8,11,12,7,10,9,4], [4,1,2,3,8,5,6,11,12,7,10,9], [4,1,2,3,8,9,10,7,6,5,12,11],
      [4,1,2,3,8,9,10,7,6,11,12,5], [4,1,2,3,10,9,8,5,6,11,12,7], [5,2,1,4,3,8,9,10,7,6,11,12],
      [5,2,1,4,3,8,9,10,7,12,11,6], [5,2,1,6,7,12,11,8,3,4,9,10], [5,2,1,6,11,12,7,4,3,10,9,8],
      [6,1,2,3,4,7,10,9,8,5,12,11], [6,1,2,5,8,11,12,7,4,3,10,9], [6,1,2,5,12,11,8,3,4,9,10,7],
      [7,4,1,2,3,10,9,8,5,6,11,12], [7,4,1,6,5,12,11,2,3,8,9,10], [7,4,1,6,5,12,11,2,3,10,9,8],
      [8,3,2,1,4,9,10,7,6,5,12,11], [8,3,2,5,6,11,12,1,4,7,10,9], [9,2,1,4,3,8,5,6,11,12,7,10],
      [9,2,1,4,3,10,7,6,5,8,11,12], [10,1,2,3,4,9,8,5,6,7,12,11], [11,2,1,4,3,8,9,10,7,6,5,12]]
    | _ => []
  let check (n a b : ℕ) (l : List ℕ) : Bool :=
    decide (l.head? = some a ∧ l.getLast? = some b ∧ l.Perm (List.range' 1 n)) &&
      (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id
  have cover : ∀ i j : Fin (n+1),
      1 ≤ i.val → i.val < j.val →
      ((n % 2 = 1 ∧ i.val % 2 = 1 ∧ j.val % 2 = 1) ∨
        (n % 2 = 0 ∧ (i.val % 2 = 1 ↔ j.val % 2 = 0))) →
      ¬ (n = 5 ∧ i.val = 1 ∧ j.val = 3) → ¬ (n = 6 ∧ i.val = 1 ∧ j.val = 2) →
      (paths n).any (check n i.val j.val) = true := by
    interval_cases n <;> decide
  have e5 : ¬ (n = 5 ∧ a = 1 ∧ b = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact had.2.1 ⟨rfl, rfl⟩
  have e6 : ¬ (n = 6 ∧ a = 1 ∧ b = 2) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact had.2.2 ⟨rfl, rfl⟩
  have hc := cover ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab
    (by simpa only [Nat.odd_iff, Nat.even_iff] using had.1) e5 e6
  obtain ⟨l, _, hl⟩ := List.any_eq_true.mp hc
  change (_ && _) = true at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact ⟨l, hl.1.2.2, hl.1.1, hl.1.2.1, (prime_zip l).mp hl.2⟩

/-- The finite special case is proved without assuming the induction step. -/
theorem finite_base : H1 := by
  intro n a b hn hn' ha hb hab
  refine ⟨path_admissible hab, ?_⟩
  intro hd
  rw [Finset.mem_Icc] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact bounded_ordered hn hn' ha.1 h hb.2 hd
  · exact path_reverse (bounded_ordered hn hn' hb.1 h ha.2 (adm_reverse hd))

end WalkCover.Tiny
end

section
open List OMA.S_mo_450427
namespace PrimePaths

def Link (x y : ℕ) : Prop := x % 2 ≠ y % 2 ∧ (x+y).Prime

theorem flip {x y : ℕ} (h : Link x y) : Link y x :=
  ⟨Ne.symm h.1, by rw [add_comm]; exact h.2⟩

def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  l.length % 2 = 0 ∧ (∀ a : ℕ, ∃ b ∈ l, a % 2 ≠ b % 2) ∧
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem edge_path {a b : ℕ} (h : Link a b) : Full [a,b] := by
  have hn := h.1
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    by_cases e : x%2 = a%2
    · exact ⟨b,by simp, by omega⟩
    · exact ⟨a,by simp,e⟩
  · intro x hx y hy hxy
    simp only [mem_cons, not_mem_nil, or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact ⟨_, Perm.refl _, rfl, rfl, by simpa using h⟩
    · exact ⟨_, Perm.swap _ _ [], rfl, rfl, by simpa using flip h⟩
    · contradiction

/-- Pair consecutive positions of a list of even length. If a strict
majority are marked, one of these pairs has both ends marked. -/
theorem consecutive (mark : ℕ → Bool) (p : List ℕ) (he : p.length % 2 = 0)
    (h : p.length < 2 * p.countP mark) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ),
      p = l ++ x :: y :: r ∧ mark x = true ∧ mark y = true := by
  match p with
  | [] => simp at h
  | [_] => simp at he
  | x :: y :: t =>
    by_cases e : mark x = true ∧ mark y = true
    · exact ⟨[], x, y, t, rfl, e⟩
    simp only [length_cons, countP_cons] at he h
    have hm : t.length < 2 * t.countP mark := by
      split_ifs at h with hy hx <;> first | exact (e ⟨hx,hy⟩).elim | omega
    obtain ⟨l,u,v,r,ht,hu,hv⟩ := consecutive mark t (by omega) hm
    exact ⟨x :: y :: l, u, v, r, by simp [ht], hu, hv⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l

def Touches (s t : List ℕ) : Prop :=
  ∃ mark : ℕ → Bool, s.length < 2 * s.countP mark ∧
    ∀ x, mark x = true → ∃ y ∈ t, Link x y

theorem marked_path {s t : List ℕ} {a b : ℕ} (hs : Full s)
    (h : Span s a b) (ht : Touches s t) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ) (u v : ℕ),
      (l ++ x :: y :: r).Perm s ∧
      (l ++ x :: y :: r).head? = some a ∧ (l ++ x :: y :: r).getLast? = some b ∧
      (l ++ x :: y :: r).IsChain Link ∧ Link x y ∧
      x ∈ s ∧ y ∈ s ∧ u ∈ t ∧ v ∈ t ∧ Link x u ∧ Link y v := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  obtain ⟨mark,hm,hw⟩ := ht
  rw [← hp.countP_eq mark, ← hp.length_eq] at hm
  obtain ⟨l,x,y,r,rfl,hx,hy⟩ :=
    consecutive mark p (by rw [hp.length_eq]; exact hs.1) hm
  obtain ⟨u,hu,hxu⟩ := hw _ hx
  obtain ⟨v,hv,hyv⟩ := hw _ hy
  exact ⟨l,x,y,r,u,v,hp,ha,hb,hc,(isChain_cons_cons.mp (isChain_append.mp hc).2.1).1,
    hp.mem_iff.mp (by simp),hp.mem_iff.mp (by simp),hu,hv,hxu,hyv⟩

theorem start_left {s t : List ℕ} (hs : Full s) (ht : Full t) (h : Touches s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s ++ t) (hab : a%2 ≠ b%2) :
    Span (s ++ t) a b := by
  rcases mem_append.mp hb with hb | hb
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path hs (hs.2.2 a ha b hb hab) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)
  · obtain ⟨c,hc,hac⟩ := hs.2.1 a
    obtain ⟨_,x,y,_,u,v,_,_,_,_,hxy,hxs,hys,hu,hv,hx,hy⟩ :=
      marked_path hs (hs.2.2 a ha c hc hac) h
    by_cases hax : a%2 ≠ x%2
    · have h₁ := hx.1
      exact bridge (hs.2.2 _ ha _ hxs hax) (ht.2.2 _ hu _ hb (by omega)) hx
    · have h₁ := hy.1
      have h₂ := hxy.1
      exact bridge (hs.2.2 _ ha _ hys (by omega)) (ht.2.2 _ hv _ hb (by omega)) hy

/-- Two balanced blocks with all opposite-parity paths can be joined
when a strict majority on each side has a neighbor across the cut. -/
theorem join_blocks {s t : List ℕ} (hs : Full s) (ht : Full t)
    (h : Touches s t) (g : Touches t s) : Full (s ++ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [length_append, Nat.add_mod, hs.1, ht.1]
  · intro a
    obtain ⟨b,hb,h₁⟩ := hs.2.1 a
    exact ⟨b,mem_append.mpr (.inl hb),h₁⟩
  · intro a ha b hb hab
    rcases mem_append.mp ha with ha | ha
    · exact start_left hs ht h ha hb hab
    · exact carry (start_left ht hs g ha (perm_append_comm.mem_iff.mp hb) hab) perm_append_comm

/-- Bit k records whether k is an odd prime up to 600. Only the
forward implication is used, and it is rechecked in the kernel. -/
def primeBits : ℕ := 2107682911837406821171295991858631478279230449761849832023282764388324855433335619043558646861849001105972016851093068480952003786852796621385412273519167744316987634819610234726568

set_option maxHeartbeats 45000000 in
theorem prime_check : ∀ i : Fin 601, primeBits.testBit i.val = true →
    i.val % 2 = 1 ∧ i.val.Prime := by decide +kernel

def adj (x y : ℕ) := (x + y ≤ 600 : Bool) && primeBits.testBit (x+y)

theorem adj_sound {x y : ℕ} (h : adj x y = true) : Link x y := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ho,hp⟩ := prime_check ⟨x+y,by omega⟩ h.2
  change (x+y)%2 = 1 at ho
  exact ⟨by omega, hp⟩

def piece : List ℕ → Bool
  | [x,y] => adj x y
  | [x,y,u,v] => adj x y && adj u v && adj x v && adj u y
  | _ => false

theorem piece_sound (s : List ℕ) (h : piece s = true) : Full s := by
  unfold piece at h
  split at h
  · exact edge_path (adj_sound h)
  · rename_i x y u v
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hxy,huv⟩,hxv⟩,huy⟩ := h
    have e := adj_sound hxv
    have f := adj_sound huy
    refine join_blocks (edge_path (adj_sound hxy)) (edge_path (adj_sound huv)) ?_ ?_
    · refine ⟨fun a => a == x || a == y, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨v,by simp,e⟩
        · exact ⟨u,by simp,flip f⟩
    · refine ⟨fun a => a == u || a == v, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨y,by simp,f⟩
        · exact ⟨x,by simp,flip e⟩
  · contradiction

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

theorem bits_mem (l : List ℕ) (x : ℕ) : (bits l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons y ys ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, mem_cons, eq_comm (a := y) (b := x)]

def covers (n : ℕ) (l : List ℕ) := (l.length == n) && (bits l == bits (range' 1 n))

theorem covered (n : ℕ) (l : List ℕ) (h : covers n l = true) : l.Perm (range' 1 n) := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have hs : range' 1 n ⊆ l := by
    intro x hx
    rwa [← bits_mem,h.2,bits_mem]
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp [h.1])).symm

def shadows : List ℕ → ℕ
  | [] => 0
  | y :: ys => (primeBits >>> y) ||| shadows ys

set_option maxRecDepth 8192 in
theorem shadow_mem (s : List ℕ) (x : ℕ) (h : (shadows s).testBit x = true) :
    ∃ y ∈ s, Link x y := by
  have hsize : primeBits < 2 ^ 601 := by decide +kernel
  induction s with
  | nil => simp [shadows] at h
  | cons y ys ih =>
    rw [shadows, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · have hlt : y+x ≤ 600 := by
        by_contra! hgt
        have h₀ : primeBits < 2^(y+x) :=
          lt_of_lt_of_le hsize
            (Nat.pow_le_pow_right (by decide) hgt)
        simp [Nat.testBit_lt_two_pow h₀] at h
      exact ⟨y,by simp,flip (adj_sound (by simp [adj, hlt, h]))⟩
    · obtain ⟨v,hv,he⟩ := ih h
      exact ⟨v, mem_cons_of_mem _ hv, he⟩

def good (s t : List ℕ) := decide (s.length < 2 * s.countP (shadows t).testBit)

theorem good_sound {s t : List ℕ} (h : good s t = true) : Touches s t :=
  ⟨_, of_decide_eq_true h, shadow_mem t⟩

def forest : List (List ℕ) → Bool
  | [] => false
  | [s] => piece s
  | s :: t :: ts => piece s && good s (t :: ts).flatten &&
      good (t :: ts).flatten s && forest (t :: ts)

theorem forest_sound (ts : List (List ℕ)) (h : forest ts = true) : Full ts.flatten := by
  match ts with
  | [] => contradiction
  | [s] => simpa using piece_sound s h
  | s :: t :: ts =>
    rw [forest] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs,h₁⟩,h₂⟩,hr⟩ := h
    exact join_blocks (piece_sound _ hs) (forest_sound _ hr) (good_sound h₁) (good_sound h₂)

theorem verify (n : ℕ) (ts : List (List ℕ))
    (hv : (forest ts && covers n ts.flatten) = true) : Full (range' 1 n) := by
  rw [Bool.and_eq_true] at hv
  have hp := covered n _ hv.2
  obtain ⟨he,hc,h⟩ := forest_sound ts hv.1
  refine ⟨by rwa [← hp.length_eq], ?_, ?_⟩
  · intro a
    obtain ⟨b,hb,hab⟩ := hc a
    exact ⟨b,hp.mem_iff.mp hb,hab⟩
  · intro a ha b hb hab
    exact carry (h a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) hab) hp

theorem use_full {n a b : ℕ} (h : Full (List.range' 1 n))
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hao : Odd a) (hbe : Even b) : HasPrimeSumPath n a b := by
  rw [Finset.mem_Icc] at ha hb
  rw [Nat.odd_iff] at hao
  rw [Nat.even_iff] at hbe
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h.2.2 a (mem_range'_1.mpr (by omega)) b
    (mem_range'_1.mpr (by omega)) (by omega)
  exact ⟨p,hp,h₁,h₂,hc.imp fun _ _ e => e.2⟩

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row8 : Full (List.range' 1 8) :=
  verify _ [[1,6,7,4],
    [3,2],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row10 : Full (List.range' 1 10) :=
  verify _ [[5,2],
    [1,6,7,4],
    [3,8],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row12 : Full (List.range' 1 12) :=
  verify _ [[9,10,3,2],
    [11,8,5,6],
    [1,4],
    [7,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row14 : Full (List.range' 1 14) :=
  verify _ [[9,10],
    [13,6,7,4],
    [5,14,3,8],
    [1,2],
    [11,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row16 : Full (List.range' 1 16) :=
  verify _ [[11,2,15,8],
    [1,12,5,6],
    [7,16],
    [13,10],
    [9,4],
    [3,14]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row18 : Full (List.range' 1 18) :=
  verify _ [[17,2],
    [11,6,7,12],
    [13,18,1,16],
    [9,10],
    [3,4],
    [15,14],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row20 : Full (List.range' 1 20) :=
  verify _ [[1,2,11,18],
    [17,20,9,14],
    [5,12,7,6],
    [19,10,13,4],
    [15,16],
    [3,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row22 : Full (List.range' 1 22) :=
  verify _ [[7,4],
    [1,22,21,16],
    [9,14,15,2],
    [11,20,3,8],
    [5,12,17,6],
    [13,18],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row24 : Full (List.range' 1 24) :=
  verify _ [[23,24,19,18],
    [17,6,1,12],
    [3,16,13,10],
    [15,4,7,22],
    [21,20],
    [5,14],
    [11,8],
    [2,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row26 : Full (List.range' 1 26) :=
  verify _ [[21,2],
    [25,22,19,18],
    [11,20,3,26],
    [9,4,15,8],
    [23,24,17,14],
    [5,6],
    [1,12],
    [13,10],
    [7,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row28 : Full (List.range' 1 28) :=
  verify _ [[27,26,21,20],
    [25,28,19,22],
    [11,2,15,8],
    [13,18,23,24],
    [5,14,17,12],
    [3,16],
    [1,6],
    [7,10],
    [4,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row30 : Full (List.range' 1 30) :=
  verify _ [[29,2],
    [27,26,21,20],
    [25,28,19,22],
    [9,10,3,14],
    [15,16,7,4],
    [23,24,5,8],
    [17,30],
    [13,6],
    [11,12],
    [1,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row32 : Full (List.range' 1 32) :=
  verify _ [[31,30,29,12],
    [27,32,21,26],
    [25,28,19,22],
    [23,20,11,6],
    [3,16,7,10],
    [1,4,13,18],
    [9,8],
    [15,14],
    [17,24],
    [2,5]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row34 : Full (List.range' 1 34) :=
  verify _ [[27,4],
    [33,34,25,28],
    [31,30,29,12],
    [23,24,19,18],
    [13,6,7,16],
    [5,26,17,2],
    [1,22,9,10],
    [15,8,3,14],
    [21,20],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row36 : Full (List.range' 1 36) :=
  verify _ [[35,36,31,6],
    [33,34,27,26],
    [29,32,21,8],
    [25,28,19,22],
    [17,14,15,2],
    [7,12,5,24],
    [11,20,23,18],
    [13,30],
    [3,16],
    [1,4],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row38 : Full (List.range' 1 38) :=
  verify _ [[35,2],
    [37,36,31,30],
    [33,38,29,14],
    [27,34,25,4],
    [23,24,19,18],
    [7,16,13,10],
    [3,26,15,8],
    [9,22,1,28],
    [11,20,21,32],
    [5,12],
    [6,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row40 : Full (List.range' 1 40) :=
  verify _ [[39,40,33,34],
    [37,36,35,24],
    [31,30,29,12],
    [27,32,21,26],
    [25,28,19,22],
    [9,14,17,2],
    [7,6,1,16],
    [13,4,3,10],
    [23,18,11,20],
    [15,38],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row42 : Full (List.range' 1 42) :=
  verify _ [[41,2],
    [39,40,33,34],
    [37,42,31,36],
    [35,38,29,32],
    [27,26,21,20],
    [25,28,19,22],
    [15,16,1,4],
    [7,30,11,12],
    [3,14,9,10],
    [23,8],
    [13,18],
    [17,6],
    [5,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row44 : Full (List.range' 1 44) :=
  verify _ [[43,40,39,4],
    [41,42,37,6],
    [35,44,29,38],
    [33,34,27,26],
    [31,36,25,28],
    [23,30,17,24],
    [7,16,1,22],
    [15,8,3,14],
    [13,10,19,18],
    [9,20],
    [5,12],
    [21,2],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row46 : Full (List.range' 1 46) :=
  verify _ [[39,2],
    [45,44,35,38],
    [43,46,37,36],
    [41,42,31,30],
    [33,40,27,34],
    [29,32,21,8],
    [25,28,19,22],
    [15,16,3,14],
    [17,12,5,26],
    [1,4,9,10],
    [13,6,7,24],
    [11,18],
    [20,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row48 : Full (List.range' 1 48) :=
  verify _ [[47,42,41,6],
    [45,44,39,14],
    [43,46,37,36],
    [35,48,31,12],
    [33,40,27,34],
    [29,38,23,30],
    [25,28,19,22],
    [13,16,1,18],
    [15,8,9,32],
    [3,10,7,4],
    [11,20],
    [21,26],
    [5,2],
    [17,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row50 : Full (List.range' 1 50) :=
  verify _ [[11,2],
    [49,48,41,12],
    [47,50,39,20],
    [45,44,35,38],
    [43,46,37,36],
    [33,40,31,28],
    [29,42,25,18],
    [27,34,19,10],
    [13,4,1,16],
    [5,6,7,24],
    [17,30,23,14],
    [9,22],
    [21,32],
    [15,8],
    [3,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row52 : Full (List.range' 1 52) :=
  verify _ [[51,52,49,10],
    [47,50,39,32],
    [45,44,35,38],
    [43,46,37,36],
    [41,48,31,42],
    [33,40,27,34],
    [29,30,23,24],
    [25,28,19,22],
    [13,4,7,6],
    [21,8,11,20],
    [5,18,1,12],
    [3,16],
    [17,26],
    [15,2],
    [9,14]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row54 : Full (List.range' 1 54) :=
  verify _ [[1,10],
    [53,54,49,48],
    [51,52,45,16],
    [47,50,39,20],
    [43,46,37,36],
    [41,42,31,30],
    [35,44,29,38],
    [33,40,27,34],
    [25,28,19,22],
    [3,2,17,14],
    [9,8,15,4],
    [21,26,5,32],
    [23,24,13,18],
    [7,6],
    [11,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row56 : Full (List.range' 1 56) :=
  verify _ [[55,54,53,48],
    [51,56,47,50],
    [49,52,45,22],
    [43,46,37,36],
    [41,42,31,12],
    [39,44,35,32],
    [33,40,27,34],
    [29,38,23,30],
    [25,28,19,18],
    [17,26,3,14],
    [13,10,9,4],
    [11,8,21,20],
    [5,24,7,6],
    [15,2],
    [1,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row58 : Full (List.range' 1 58) :=
  verify _ [[1,6],
    [57,56,53,50],
    [55,58,51,52],
    [49,54,47,12],
    [45,44,39,2],
    [43,46,37,36],
    [41,48,35,38],
    [33,40,31,28],
    [29,42,25,18],
    [27,34,19,10],
    [3,8,9,20],
    [23,24,5,14],
    [17,26,11,30],
    [15,32,21,22],
    [7,16],
    [4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row60 : Full (List.range' 1 60) :=
  verify _ [[59,54,55,48],
    [57,56,53,50],
    [51,58,49,52],
    [47,60,43,24],
    [45,44,39,14],
    [41,42,37,30],
    [35,38,33,26],
    [31,40,27,16],
    [29,32,21,2],
    [25,46,15,28],
    [9,34,3,8],
    [17,6,23,20],
    [5,36,11,18],
    [19,22],
    [1,12],
    [13,10],
    [4,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row62 : Full (List.range' 1 62) :=
  verify _ [[9,2],
    [61,52,57,22],
    [59,54,55,42],
    [53,60,49,48],
    [51,62,47,56],
    [45,58,43,16],
    [41,38,35,18],
    [39,50,33,40],
    [37,46,27,34],
    [31,36,25,28],
    [29,44,23,30],
    [3,14,15,8],
    [7,6,13,4],
    [1,12,19,10],
    [11,32,21,20],
    [17,26],
    [5,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row64 : Full (List.range' 1 64) :=
  verify _ [[63,64,7,46],
    [61,52,57,10],
    [59,54,55,48],
    [53,60,49,18],
    [51,62,47,56],
    [45,58,43,16],
    [41,42,37,30],
    [39,50,33,40],
    [35,44,29,38],
    [31,36,25,28],
    [27,34,19,4],
    [13,24,17,6],
    [15,22,9,32],
    [1,12,5,2],
    [11,26],
    [21,8],
    [3,20],
    [14,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row66 : Full (List.range' 1 66) :=
  verify _ [[5,2],
    [65,66,61,18],
    [63,64,49,40],
    [59,54,55,24],
    [57,56,53,50],
    [51,62,47,32],
    [45,58,43,16],
    [41,60,37,42],
    [39,44,35,8],
    [33,46,27,34],
    [31,52,21,10],
    [29,38,23,30],
    [3,26,11,20],
    [17,12,7,36],
    [9,14,15,4],
    [19,22],
    [13,48],
    [1,28],
    [6,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row68 : Full (List.range' 1 68) :=
  verify _ [[67,64,63,46],
    [65,66,61,6],
    [59,68,33,38],
    [57,56,53,14],
    [55,58,51,52],
    [49,60,47,54],
    [45,62,41,2],
    [43,40,39,4],
    [37,42,31,36],
    [35,48,25,12],
    [29,50,23,44],
    [27,34,19,10],
    [21,26,3,8],
    [15,28,9,32],
    [17,20,11,30],
    [7,22,1,16],
    [13,24],
    [5,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row70 : Full (List.range' 1 70) :=
  verify _ [[3,10],
    [69,70,67,40],
    [65,66,61,42],
    [63,68,59,8],
    [57,56,53,50],
    [55,58,51,52],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,36],
    [39,44,29,32],
    [37,46,33,4],
    [31,48,25,28],
    [27,26,21,20],
    [17,30,11,2],
    [1,12,19,18],
    [15,16,7,22],
    [9,14,23,38],
    [5,24],
    [6,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row72 : Full (List.range' 1 72) :=
  verify _ [[71,68,69,2],
    [67,72,65,42],
    [63,64,39,20],
    [61,70,57,46],
    [59,54,55,48],
    [53,60,49,30],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,6],
    [35,44,29,38],
    [33,50,23,8],
    [31,52,27,40],
    [25,36,17,12],
    [19,22,7,34],
    [13,18,5,24],
    [15,4,1,28],
    [9,14,3,10],
    [11,26],
    [21,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row74 : Full (List.range' 1 74) :=
  verify _ [[5,2],
    [73,66,71,36],
    [69,70,67,34],
    [65,74,63,8],
    [61,22,57,52],
    [59,72,55,54],
    [53,60,49,18],
    [51,62,47,56],
    [45,68,41,26],
    [43,64,39,58],
    [37,46,33,10],
    [35,48,31,6],
    [29,50,23,44],
    [27,40,21,32],
    [15,4,3,38],
    [25,16,7,12],
    [9,20,17,14],
    [1,30,11,42],
    [13,28],
    [19,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row76 : Full (List.range' 1 76) :=
  verify _ [[75,76,73,28],
    [71,68,69,2],
    [67,72,65,42],
    [63,74,57,26],
    [61,70,31,66],
    [59,54,55,24],
    [53,60,49,18],
    [51,62,47,56],
    [45,64,43,58],
    [41,48,35,32],
    [39,50,33,40],
    [37,52,27,46],
    [29,44,23,38],
    [25,36,17,12],
    [13,34,7,30],
    [11,8,5,6],
    [21,22,19,10],
    [1,4,15,16],
    [9,14],
    [3,20]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row78 : Full (List.range' 1 78) :=
  verify _ [[5,2],
    [77,74,75,26],
    [73,78,71,66],
    [69,70,67,34],
    [65,72,59,38],
    [63,76,61,46],
    [57,56,53,44],
    [55,58,51,52],
    [49,64,45,22],
    [47,62,41,60],
    [43,54,35,18],
    [39,68,33,40],
    [37,42,31,36],
    [29,50,23,30],
    [27,32,21,16],
    [25,12,19,48],
    [7,10,13,24],
    [1,4,15,28],
    [9,8,3,14],
    [11,6],
    [17,20]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row80 : Full (List.range' 1 80) :=
  verify _ [[79,78,73,28],
    [77,80,71,12],
    [75,76,63,74],
    [69,70,67,4],
    [65,72,59,44],
    [61,66,37,52],
    [57,56,53,26],
    [55,58,51,46],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,18],
    [39,68,33,50],
    [31,48,25,42],
    [29,38,23,30],
    [27,40,21,32],
    [5,8,9,2],
    [13,24,19,10],
    [3,16,15,14],
    [1,22,7,36],
    [17,20],
    [6,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row82 : Full (List.range' 1 82) :=
  verify _ [[3,2],
    [81,82,75,76],
    [79,78,73,30],
    [77,80,71,36],
    [69,70,67,34],
    [65,74,63,44],
    [61,66,37,42],
    [59,72,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,64,45,58],
    [43,60,41,18],
    [39,68,35,32],
    [33,46,27,40],
    [31,52,21,16],
    [29,54,25,12],
    [7,10,1,6],
    [5,8,11,26],
    [23,24,17,14],
    [9,38],
    [19,22],
    [15,4],
    [13,28]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row84 : Full (List.range' 1 84) :=
  verify _ [[83,84,79,48],
    [81,82,75,76],
    [77,80,71,36],
    [73,78,61,66],
    [69,70,67,40],
    [65,74,63,38],
    [59,72,55,24],
    [57,56,53,14],
    [51,62,47,32],
    [49,64,45,58],
    [43,60,41,18],
    [39,68,35,44],
    [37,52,31,42],
    [33,50,29,8],
    [27,46,25,34],
    [23,30,17,20],
    [13,4,3,16],
    [7,54,5,12],
    [11,2,1,6],
    [21,26,15,22],
    [9,10],
    [19,28]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row86 : Full (List.range' 1 86) :=
  verify _ [[85,82,81,28],
    [83,84,79,24],
    [11,2],
    [77,86,71,80],
    [75,76,73,34],
    [69,70,67,4],
    [65,74,63,8],
    [61,78,59,12],
    [57,50,53,14],
    [55,72,41,18],
    [51,62,47,20],
    [49,64,45,58],
    [43,66,37,60],
    [39,68,35,44],
    [33,56,27,46],
    [31,52,21,40],
    [29,54,25,42],
    [17,36,1,30],
    [15,26,3,16],
    [9,32,5,38],
    [13,6,23,48],
    [7,22],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row88 : Full (List.range' 1 88) :=
  verify _ [[87,86,81,16],
    [85,88,79,78],
    [83,84,73,54],
    [77,80,71,60],
    [75,82,69,38],
    [67,72,65,6],
    [63,76,61,40],
    [59,68,41,20],
    [57,74,53,26],
    [55,58,51,52],
    [49,64,45,22],
    [47,66,43,36],
    [39,70,37,34],
    [35,62,27,44],
    [33,56,23,50],
    [31,48,25,42],
    [29,32,21,8],
    [17,2,5,14],
    [13,24,19,18],
    [11,12,1,30],
    [3,28,9,10],
    [7,4],
    [15,46]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row90 : Full (List.range' 1 90) :=
  verify _ [[89,90,83,84],
    [1,2],
    [87,86,81,76],
    [85,88,79,78],
    [77,80,71,12],
    [75,82,69,62],
    [73,66,65,24],
    [67,72,59,30],
    [63,74,57,40],
    [61,70,19,18],
    [55,58,51,16],
    [53,60,49,54],
    [47,56,45,14],
    [43,64,39,28],
    [41,68,35,48],
    [37,52,31,42],
    [33,50,29,38],
    [27,46,25,34],
    [3,20,9,10],
    [13,4,7,6],
    [17,44,23,36],
    [21,22],
    [15,26],
    [5,8],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row92 : Full (List.range' 1 92) :=
  verify _ [[91,90,89,48],
    [87,92,81,86],
    [85,88,79,78],
    [83,84,73,54],
    [77,80,71,2],
    [75,82,69,4],
    [67,72,65,6],
    [63,76,61,40],
    [59,68,5,42],
    [57,74,53,56],
    [55,58,51,52],
    [49,64,45,22],
    [47,66,43,60],
    [41,62,39,20],
    [37,70,33,46],
    [35,44,29,38],
    [31,36,25,28],
    [27,34,19,10],
    [11,12,1,18],
    [9,8,15,32],
    [13,16,7,30],
    [17,24,23,14],
    [21,26],
    [3,50]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row94 : Full (List.range' 1 94) :=
  verify _ [[93,88,91,58],
    [89,92,87,14],
    [85,94,79,78],
    [83,90,77,80],
    [1,2],
    [81,86,71,56],
    [75,82,69,62],
    [73,84,67,36],
    [65,74,63,8],
    [61,76,55,18],
    [59,72,17,50],
    [57,70,39,4],
    [53,60,49,54],
    [51,52,45,22],
    [47,66,43,24],
    [41,68,35,48],
    [37,64,33,46],
    [31,42,29,12],
    [27,44,23,20],
    [11,30,7,6],
    [25,16,15,28],
    [21,26,5,32],
    [3,38],
    [19,40],
    [13,34],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row96 : Full (List.range' 1 96) :=
  verify _ [[95,96,85,18],
    [93,88,91,16],
    [89,92,87,14],
    [83,90,77,80],
    [81,86,71,8],
    [79,94,73,84],
    [75,82,69,38],
    [67,72,65,6],
    [63,76,61,46],
    [59,78,53,30],
    [57,74,39,70],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,68,35,62],
    [37,42,31,10],
    [33,56,27,40],
    [29,54,25,12],
    [23,50,21,20],
    [9,4,13,28],
    [7,36,1,22],
    [5,48,19,24],
    [3,44],
    [11,32],
    [17,2],
    [15,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row98 : Full (List.range' 1 98) :=
  verify _ [[97,96,95,6],
    [93,98,83,20],
    [91,90,89,12],
    [15,2],
    [87,94,85,52],
    [81,92,75,82],
    [79,88,69,28],
    [77,86,71,80],
    [73,84,67,36],
    [65,74,63,38],
    [61,78,59,48],
    [57,70,27,40],
    [55,76,51,16],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,22],
    [35,72,29,44],
    [33,56,23,50],
    [31,58,25,42],
    [11,30,17,26],
    [3,14,5,8],
    [19,34,7,24],
    [1,4,13,46],
    [21,10],
    [9,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row100 : Full (List.range' 1 100) :=
  verify _ [[99,100,97,94],
    [95,98,93,86],
    [91,90,89,12],
    [87,92,81,16],
    [85,96,83,24],
    [79,88,75,22],
    [77,80,71,32],
    [73,84,67,6],
    [69,82,57,70],
    [65,74,63,8],
    [61,78,59,48],
    [55,76,51,28],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,4],
    [35,72,31,36],
    [33,56,27,46],
    [29,50,23,14],
    [25,58,13,34],
    [15,52,9,44],
    [21,20,17,26],
    [3,38,5,2],
    [11,30,1,42],
    [7,40],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row102 : Full (List.range' 1 102) :=
  verify _ [[101,98,99,92],
    [97,102,95,96],
    [93,100,91,88],
    [89,90,83,84],
    [3,4],
    [87,94,85,52],
    [81,86,77,20],
    [79,78,73,34],
    [75,82,69,32],
    [71,80,59,68],
    [67,72,65,6],
    [63,76,61,10],
    [57,74,53,56],
    [55,58,51,28],
    [49,64,45,22],
    [47,66,43,60],
    [41,62,39,2],
    [37,70,33,46],
    [35,54,29,44],
    [31,48,25,42],
    [27,40,21,26],
    [7,36,11,30],
    [23,38,9,50],
    [15,14,5,8],
    [19,12,17,24],
    [1,16],
    [13,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row104 : Full (List.range' 1 104) :=
  verify _ [[103,96,101,78],
    [99,100,97,94],
    [95,104,93,98],
    [91,102,89,90],
    [87,92,81,86],
    [85,88,79,72],
    [83,84,73,30],
    [77,80,71,60],
    [75,82,69,4],
    [67,70,61,12],
    [65,74,63,38],
    [59,68,35,8],
    [57,56,53,26],
    [55,76,51,58],
    [49,64,45,52],
    [47,66,43,54],
    [41,62,39,2],
    [37,46,33,10],
    [31,48,25,42],
    [29,50,23,44],
    [27,40,21,32],
    [17,36,11,20],
    [15,28,3,14],
    [9,34,7,22],
    [5,18,19,24],
    [1,6],
    [13,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row106 : Full (List.range' 1 106) :=
  verify _ [[105,106,93,4],
    [103,96,101,90],
    [99,100,97,94],
    [5,2],
    [95,104,89,102],
    [91,88,85,82],
    [87,92,81,86],
    [83,98,75,74],
    [79,84,73,78],
    [77,80,71,26],
    [69,70,67,40],
    [65,72,59,42],
    [63,76,61,46],
    [57,14,53,50],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,68,39,62],
    [37,36,35,6],
    [33,56,27,10],
    [31,48,25,12],
    [29,54,19,18],
    [7,24,13,16],
    [1,28,15,22],
    [9,32,11,8],
    [17,30,23,44],
    [21,20],
    [3,38]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row108 : Full (List.range' 1 108) :=
  verify _ [[107,104,5,6],
    [105,106,3,2],
    [103,108,91,60],
    [101,98,99,92],
    [97,102,95,96],
    [93,100,81,86],
    [89,90,83,84],
    [87,94,85,64],
    [79,88,75,22],
    [77,80,71,32],
    [73,78,61,76],
    [69,82,67,70],
    [65,74,63,38],
    [59,72,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,58,45,52],
    [43,66,41,30],
    [39,68,35,44],
    [37,46,33,34],
    [31,42,29,12],
    [27,40,21,26],
    [25,18,11,36],
    [1,10,7,16],
    [19,24,17,54],
    [23,14,15,8],
    [9,28],
    [4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row110 : Full (List.range' 1 110) :=
  verify _ [[109,102,49,64],
    [3,2],
    [107,104,93,74],
    [105,106,25,88],
    [103,108,91,46],
    [101,110,89,92],
    [99,100,97,94],
    [95,98,83,96],
    [87,86,81,16],
    [85,82,75,28],
    [79,84,73,78],
    [77,90,67,72],
    [71,80,69,68],
    [65,66,61,6],
    [63,76,55,34],
    [59,54,53,20],
    [57,70,43,10],
    [51,62,47,56],
    [45,58,39,44],
    [41,60,37,42],
    [35,48,31,36],
    [33,50,29,38],
    [27,52,21,40],
    [5,24,23,8],
    [13,4,19,18],
    [1,12,7,22],
    [9,32,15,14],
    [11,30],
    [17,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row112 : Full (List.range' 1 112) :=
  verify _ [[111,112,79,88],
    [109,102,5,42],
    [107,104,27,32],
    [105,106,51,22],
    [103,108,73,94],
    [101,110,29,98],
    [99,100,97,52],
    [95,96,85,12],
    [93,86,87,80],
    [91,90,89,60],
    [83,84,19,24],
    [81,92,75,82],
    [77,74,65,72],
    [71,78,61,66],
    [69,70,67,40],
    [63,76,55,16],
    [59,68,45,8],
    [57,56,53,50],
    [49,64,43,58],
    [47,62,41,20],
    [39,44,35,2],
    [37,46,33,34],
    [31,48,25,36],
    [21,10,3,38],
    [17,14,15,26],
    [9,4,1,28],
    [23,18],
    [7,54],
    [13,6],
    [11,30]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row114 : Full (List.range' 1 114) :=
  verify _ [[113,114,109,18],
    [3,2],
    [111,112,99,38],
    [107,104,95,56],
    [105,106,93,44],
    [103,108,91,46],
    [101,110,89,78],
    [97,102,79,100],
    [87,94,85,64],
    [83,98,81,68],
    [77,96,71,86],
    [75,92,65,8],
    [73,90,67,84],
    [69,88,63,20],
    [61,76,55,42],
    [59,80,57,50],
    [53,74,33,26],
    [51,62,47,32],
    [49,82,45,58],
    [43,70,39,40],
    [41,72,37,66],
    [35,54,29,12],
    [31,52,27,10],
    [25,48,23,36],
    [19,28,9,34],
    [17,14,5,6],
    [1,30,11,60],
    [7,24,13,4],
    [21,16],
    [15,22]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row116 : Full (List.range' 1 116) :=
  verify _ [[115,114,113,36],
    [111,116,107,56],
    [109,102,97,54],
    [105,106,93,46],
    [103,108,91,88],
    [101,110,89,8],
    [99,112,87,94],
    [95,104,77,96],
    [85,16,81,28],
    [83,98,75,14],
    [79,100,73,84],
    [71,92,65,86],
    [69,82,67,40],
    [63,76,61,10],
    [59,90,49,78],
    [57,80,51,22],
    [55,72,41,6],
    [53,74,39,20],
    [47,66,43,60],
    [45,68,35,62],
    [37,70,33,64],
    [31,58,25,48],
    [29,50,23,44],
    [27,52,21,32],
    [17,2,11,42],
    [7,30,1,12],
    [13,18,5,24],
    [9,4,19,34],
    [15,38],
    [3,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row118 : Full (List.range' 1 118) :=
  verify _ [[117,116,113,110],
    [115,118,111,112],
    [109,114,17,90],
    [1,4],
    [107,104,35,72],
    [105,106,45,44],
    [103,108,73,94],
    [101,98,99,92],
    [97,102,95,96],
    [93,100,91,88],
    [89,84,83,18],
    [87,86,81,76],
    [85,82,75,64],
    [79,78,71,30],
    [77,80,69,62],
    [67,70,61,42],
    [65,74,63,38],
    [59,68,11,2],
    [57,56,53,26],
    [55,58,51,52],
    [49,60,47,54],
    [43,66,37,46],
    [41,48,31,12],
    [39,50,33,40],
    [29,32,27,14],
    [23,6,5,8],
    [3,16,21,20],
    [25,34,7,36],
    [9,22,15,28],
    [19,10],
    [13,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row120 : Full (List.range' 1 120) :=
  verify _ [[119,120,113,114],
    [117,116,111,112],
    [115,118,109,42],
    [107,104,9,44],
    [105,106,75,4],
    [103,108,85,96],
    [101,110,39,98],
    [99,100,97,94],
    [95,102,91,6],
    [93,88,79,34],
    [89,92,87,20],
    [83,90,77,80],
    [81,86,71,2],
    [73,84,67,16],
    [69,82,57,70],
    [65,74,63,8],
    [61,78,59,48],
    [55,76,51,58],
    [53,60,49,18],
    [47,66,43,24],
    [45,68,41,62],
    [37,72,35,36],
    [33,64,25,46],
    [31,52,27,40],
    [29,54,19,12],
    [5,38,23,14],
    [1,30,13,28],
    [21,10,7,22],
    [3,50],
    [11,32],
    [15,56],
    [17,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem all_orders {n : ℕ} (h : n ≤ 120) (lo : 8 ≤ n) (he : Even n) :
    Full (List.range' 1 n) := by
  obtain ⟨i,rfl⟩ := he
  have h₁ : 4 ≤ i := by omega
  have h₂ : i ≤ 60 := by omega
  clear h lo
  interval_cases i
  · exact row8
  · exact row10
  · exact row12
  · exact row14
  · exact row16
  · exact row18
  · exact row20
  · exact row22
  · exact row24
  · exact row26
  · exact row28
  · exact row30
  · exact row32
  · exact row34
  · exact row36
  · exact row38
  · exact row40
  · exact row42
  · exact row44
  · exact row46
  · exact row48
  · exact row50
  · exact row52
  · exact row54
  · exact row56
  · exact row58
  · exact row60
  · exact row62
  · exact row64
  · exact row66
  · exact row68
  · exact row70
  · exact row72
  · exact row74
  · exact row76
  · exact row78
  · exact row80
  · exact row82
  · exact row84
  · exact row86
  · exact row88
  · exact row90
  · exact row92
  · exact row94
  · exact row96
  · exact row98
  · exact row100
  · exact row102
  · exact row104
  · exact row106
  · exact row108
  · exact row110
  · exact row112
  · exact row114
  · exact row116
  · exact row118
  · exact row120

end PrimePaths


open List OMA.S_mo_450427
namespace OddPrimePaths

def Link (x y : ℕ) : Prop := x % 2 ≠ y % 2 ∧ (x+y).Prime

theorem flip {x y : ℕ} (h : Link x y) : Link y x :=
  ⟨Ne.symm h.1, by rw [add_comm]; exact h.2⟩

def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  l.length % 2 = 0 ∧ (∀ a : ℕ, ∃ b ∈ l, a % 2 ≠ b % 2) ∧
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem edge_path {a b : ℕ} (h : Link a b) : Full [a,b] := by
  have hn := h.1
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    by_cases e : x%2 = a%2
    · exact ⟨b,by simp, by omega⟩
    · exact ⟨a,by simp,e⟩
  · intro x hx y hy hxy
    simp only [mem_cons, not_mem_nil, or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact ⟨_, Perm.refl _, rfl, rfl, by simpa using h⟩
    · exact ⟨_, Perm.swap _ _ [], rfl, rfl, by simpa using flip h⟩
    · contradiction

/-- Pair consecutive positions from the left. When more than half of all
positions, rounded up, are marked, one pair has both ends marked. -/
theorem consecutive (mark : ℕ → Bool) (p : List ℕ)
    (h : p.length + p.length % 2 < 2 * p.countP mark) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ),
      p = l ++ x :: y :: r ∧ mark x = true ∧ mark y = true := by
  match p with
  | [] => simp at h
  | [x] => simp only [length_cons, length_nil, countP_cons, countP_nil] at h; split at h <;> omega
  | x :: y :: t =>
    by_cases e : mark x = true ∧ mark y = true
    · exact ⟨[], x, y, t, rfl, e⟩
    simp only [length_cons, countP_cons] at h
    have hm : t.length + t.length % 2 < 2 * t.countP mark := by
      split_ifs at h with hy hx <;> first | exact (e ⟨hx,hy⟩).elim | omega
    obtain ⟨l,u,v,r,ht,hu,hv⟩ := consecutive mark t hm
    exact ⟨x :: y :: l, u, v, r, by simp [ht], hu, hv⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l

def Touches (s t : List ℕ) : Prop :=
  ∃ mark : ℕ → Bool, s.length + s.length % 2 < 2 * s.countP mark ∧
    ∀ x, mark x = true → ∃ y ∈ t, Link x y

theorem marked_path {s t : List ℕ} {a b : ℕ}
    (h : Span s a b) (ht : Touches s t) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ) (u v : ℕ),
      (l ++ x :: y :: r).Perm s ∧
      (l ++ x :: y :: r).head? = some a ∧ (l ++ x :: y :: r).getLast? = some b ∧
      (l ++ x :: y :: r).IsChain Link ∧ Link x y ∧
      x ∈ s ∧ y ∈ s ∧ u ∈ t ∧ v ∈ t ∧ Link x u ∧ Link y v := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  obtain ⟨mark,hm,hw⟩ := ht
  rw [← hp.countP_eq mark, ← hp.length_eq] at hm
  obtain ⟨l,x,y,r,rfl,hx,hy⟩ :=
    consecutive mark p hm
  obtain ⟨u,hu,hxu⟩ := hw _ hx
  obtain ⟨v,hv,hyv⟩ := hw _ hy
  exact ⟨l,x,y,r,u,v,hp,ha,hb,hc,(isChain_cons_cons.mp (isChain_append.mp hc).2.1).1,
    hp.mem_iff.mp (by simp),hp.mem_iff.mp (by simp),hu,hv,hxu,hyv⟩

theorem start_left {s t : List ℕ} (hs : Full s) (ht : Full t) (h : Touches s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s ++ t) (hab : a%2 ≠ b%2) :
    Span (s ++ t) a b := by
  rcases mem_append.mp hb with hb | hb
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path (hs.2.2 a ha b hb hab) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)
  · obtain ⟨c,hc,hac⟩ := hs.2.1 a
    obtain ⟨_,x,y,_,u,v,_,_,_,_,hxy,hxs,hys,hu,hv,hx,hy⟩ :=
      marked_path (hs.2.2 a ha c hc hac) h
    by_cases hax : a%2 ≠ x%2
    · have h₁ := hx.1
      exact bridge (hs.2.2 _ ha _ hxs hax) (ht.2.2 _ hu _ hb (by omega)) hx
    · have h₁ := hy.1
      have h₂ := hxy.1
      exact bridge (hs.2.2 _ ha _ hys (by omega)) (ht.2.2 _ hv _ hb (by omega)) hy

/-- Two balanced blocks with all opposite-parity paths can be joined
when a strict majority on each side has a neighbor across the cut. -/
theorem join_blocks {s t : List ℕ} (hs : Full s) (ht : Full t)
    (h : Touches s t) (g : Touches t s) : Full (s ++ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [length_append, Nat.add_mod, hs.1, ht.1]
  · intro a
    obtain ⟨b,hb,h₁⟩ := hs.2.1 a
    exact ⟨b,mem_append.mpr (.inl hb),h₁⟩
  · intro a ha b hb hab
    rcases mem_append.mp ha with ha | ha
    · exact start_left hs ht h ha hb hab
    · exact carry (start_left ht hs g ha (perm_append_comm.mem_iff.mp hb) hab) perm_append_comm

/-- Bit k records whether k is an odd prime up to 600. Only the
forward implication is used, and it is rechecked in the kernel. -/
def primeBits : ℕ := 2107682911837406821171295991858631478279230449761849832023282764388324855433335619043558646861849001105972016851093068480952003786852796621385412273519167744316987634819610234726568

set_option maxHeartbeats 45000000 in
theorem prime_check : ∀ i : Fin 601, primeBits.testBit i.val = true →
    i.val % 2 = 1 ∧ i.val.Prime := by decide +kernel

def adj (x y : ℕ) := (x + y ≤ 600 : Bool) && primeBits.testBit (x+y)

theorem adj_sound {x y : ℕ} (h : adj x y = true) : Link x y := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ho,hp⟩ := prime_check ⟨x+y,by omega⟩ h.2
  change (x+y)%2 = 1 at ho
  exact ⟨by omega, hp⟩

def piece : List ℕ → Bool
  | [x,y] => adj x y
  | [x,y,u,v] => adj x y && adj u v && adj x v && adj u y
  | _ => false

theorem piece_sound (s : List ℕ) (h : piece s = true) : Full s := by
  unfold piece at h
  split at h
  · exact edge_path (adj_sound h)
  · rename_i x y u v
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hxy,huv⟩,hxv⟩,huy⟩ := h
    have e := adj_sound hxv
    have f := adj_sound huy
    refine join_blocks (edge_path (adj_sound hxy)) (edge_path (adj_sound huv)) ?_ ?_
    · refine ⟨fun a => a == x || a == y, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨v,by simp,e⟩
        · exact ⟨u,by simp,flip f⟩
    · refine ⟨fun a => a == u || a == v, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨y,by simp,f⟩
        · exact ⟨x,by simp,flip e⟩
  · contradiction

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

theorem bits_mem (l : List ℕ) (x : ℕ) : (bits l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons y ys ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, mem_cons, eq_comm (a := y) (b := x)]

def covers (n : ℕ) (l : List ℕ) := (l.length == n) && (bits l == bits (range' 1 n))

theorem covered (n : ℕ) (l : List ℕ) (h : covers n l = true) : l.Perm (range' 1 n) := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have hs : range' 1 n ⊆ l := by
    intro x hx
    rwa [← bits_mem,h.2,bits_mem]
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp [h.1])).symm

def shadows : List ℕ → ℕ
  | [] => 0
  | y :: ys => (primeBits >>> y) ||| shadows ys

set_option maxRecDepth 8192 in
theorem shadow_mem (s : List ℕ) (x : ℕ) (h : (shadows s).testBit x = true) :
    ∃ y ∈ s, Link x y := by
  have hsize : primeBits < 2 ^ 601 := by decide +kernel
  induction s with
  | nil => simp [shadows] at h
  | cons y ys ih =>
    rw [shadows, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · have hlt : y+x ≤ 600 := by
        by_contra! hgt
        have h₀ : primeBits < 2^(y+x) :=
          lt_of_lt_of_le hsize
            (Nat.pow_le_pow_right (by decide) hgt)
        rw [Nat.testBit_lt_two_pow h₀] at h; contradiction
      exact ⟨y,by simp,flip (adj_sound (by simp [adj, hlt, h]))⟩
    · obtain ⟨v,hv,he⟩ := ih h
      exact ⟨v, mem_cons_of_mem _ hv, he⟩

/-- Paths between every two distinct odd vertices. -/
def Rich (s : List ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a%2 = 1 → b%2 = 1 → a ≠ b → Span s a b

theorem turn {s : List ℕ} {a b : ℕ} (h : Span s a b) : Span s b a := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  exact ⟨p.reverse,(reverse_perm p).trans hp,head?_reverse.trans hb,
    getLast?_reverse.trans ha,isChain_reverse.mpr (hc.imp fun _ _ e => flip e)⟩

theorem base_path {a v b : ℕ} (hv : v%2 = 0) (e : Link a v) (f : Link b v) :
    Rich [a,v,b] := by
  have hp : Span [a,v,b] a b :=
    ⟨_,Perm.refl _,rfl,rfl,by simp [e,flip f]⟩
  intro x hx y hy ox oy hne
  simp only [mem_cons, not_mem_nil, or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact hp | exact turn hp | omega

def Ports (s t : List ℕ) : Prop :=
  ∀ a : ℕ, ∃ x ∈ s, ∃ v ∈ t, x%2 = 1 ∧ a ≠ x ∧ Link x v

theorem ports {s t : List ℕ} {x y v w : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (hv : v ∈ t) (hw : w ∈ t) (ev : v%2 = 0) (ew : w%2 = 0)
    (e : Link x v) (f : Link y w) : Ports s t := by
  intro a
  have := e.1
  have := f.1
  by_cases h : a = x
  · exact ⟨y,hy,w,hw,by omega,by omega,f⟩
  · exact ⟨x,hx,v,hv,by omega,h,e⟩

theorem across {s t : List ℕ} (hs : Rich s) (ht : Full t) (g : Ports s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ t) (oa : a%2 = 1) (ob : b%2 = 1) :
    Span (s ++ t) a b := by
  obtain ⟨x,hx,v,hv,ox,hne,e⟩ := g a
  have := e.1
  exact bridge (hs _ ha _ hx oa ox hne) (ht.2.2 _ hv _ hb (by omega)) e

/-- Endpoints both in the old part, both in the new part, or one in each. -/
theorem join_odd {s t : List ℕ} (hs : Rich s) (ht : Full t) (h : Touches s t)
    (g : Ports s t)
    (inside : ∀ a ∈ t, ∀ b ∈ t, a%2 = 1 → b%2 = 1 → a ≠ b → Span (s ++ t) a b) :
    Rich (t ++ s) := by
  intro a ha b hb oa ob hne
  apply carry (l := s ++ t) _ perm_append_comm
  rcases mem_append.mp ha with ha | ha <;> rcases mem_append.mp hb with hb | hb
  · exact inside _ ha _ hb oa ob hne
  · exact turn (across hs ht g hb ha ob oa)
  · exact across hs ht g ha hb oa ob
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path (hs _ ha _ hb oa ob hne) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)

theorem through_square {s : List ℕ} {a v b w x y : ℕ} (ha : Link a v) (hb : Link b w)
    (e : Link x v) (f : Link y w) (h : Span s x y) : Span (s ++ [a,v,b,w]) a b := by
  have h₁ : Span [a,v] a v := ⟨_, Perm.refl _, rfl, rfl, by simpa using ha⟩
  have h₂ : Span [w,b] w b := ⟨_, Perm.refl _, rfl, rfl, by simpa using flip hb⟩
  apply carry (bridge (bridge h₁ h (flip e)) h₂ f)
  refine Perm.trans ((perm_append_comm (l₁ := [a,v]) (l₂ := s)).append_right [w,b]) ?_
  rw [append_assoc]
  exact ((Perm.swap b w []).append_left [a,v]).append_left s

def portsOK (s : List ℕ) (v w : ℕ) : Bool :=
  (v%2 == 0) && (w%2 == 0) &&
  s.any fun x => adj x v && s.any fun y => !(x == y) && adj y w

theorem ports_sound {s : List ℕ} {v w : ℕ} (h : portsOK s v w = true) :
    v%2 = 0 ∧ w%2 = 0 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Link x v ∧ Link y w := by
  simp only [portsOK, Bool.and_eq_true, beq_iff_eq, any_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨hv,hw⟩,x,hx,e,y,hy,hne,f⟩ := h
  exact ⟨hv,hw,x,hx,y,hy,hne,adj_sound e,adj_sound f⟩

def addOK (s : List ℕ) : List ℕ → Bool
  | [_,v] => portsOK s v v
  | [_,v,_,w] => portsOK s v w
  | _ => false

theorem add_sound {s t : List ℕ} (hs : Rich s) (ht : piece t = true)
    (h : Touches s t) (ha : addOK s t = true) : Rich (t ++ s) := by
  unfold addOK at ha
  split at ha
  · rename_i a v
    obtain ⟨ev,_,x,hx,y,hy,hne,e,f⟩ := ports_sound ha
    refine join_odd hs (piece_sound _ ht) h
      (ports hx hy hne (by simp) (by simp) ev ev e f) ?_
    intro u hu z hz ou oz hn
    simp only [mem_cons, not_mem_nil, or_false] at hu hz
    omega
  · rename_i a v b w
    obtain ⟨ev,ew,x,hx,y,hy,hne,e,f⟩ := ports_sound ha
    refine join_odd hs (piece_sound _ ht) h
      (ports hx hy hne (by simp) (by simp) ev ew e f) ?_
    have := e.1
    have := f.1
    have hp := hs x hx y hy (by omega) (by omega) hne
    simp only [piece, Bool.and_eq_true] at ht
    have ht' := through_square (adj_sound ht.1.1.1) (adj_sound ht.1.1.2) e f hp
    intro u hu z hz ou oz hn
    simp only [mem_cons, not_mem_nil, or_false] at hu hz
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl <;>
      first | exact ht' | exact turn ht' | omega
  · contradiction

def initial : List ℕ → Bool
  | [a,v,b] => (v%2 == 0) && adj a v && adj b v
  | _ => false

theorem initial_sound (s : List ℕ) (h : initial s = true) : Rich s := by
  unfold initial at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact base_path h.1.1 (adj_sound h.1.2) (adj_sound h.2)
  · contradiction

def good (s t : List ℕ) :=
  decide (s.length + s.length%2 < 2 * s.countP (shadows t).testBit)

theorem good_sound {s t : List ℕ} (h : good s t = true) : Touches s t :=
  ⟨_, of_decide_eq_true h, shadow_mem t⟩

def forest : List (List ℕ) → Bool
  | [] => false
  | [s] => initial s
  | s :: t :: ts => piece s && addOK (t :: ts).flatten s &&
      good (t :: ts).flatten s && forest (t :: ts)

theorem forest_sound (ts : List (List ℕ)) (h : forest ts = true) : Rich ts.flatten := by
  match ts with
  | [] => contradiction
  | [s] => simpa using initial_sound s h
  | s :: t :: ts =>
    rw [forest] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs,h₁⟩,h₂⟩,hr⟩ := h
    exact add_sound (forest_sound _ hr) hs (good_sound h₂) h₁

theorem verifyOdd (n : ℕ) (ts : List (List ℕ))
    (hv : (forest ts && covers n ts.flatten) = true) : Rich (range' 1 n) := by
  rw [Bool.and_eq_true] at hv
  have hp := covered n _ hv.2
  intro a ha b hb ea eb hne
  exact carry (forest_sound _ hv.1 a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) ea eb hne) hp

theorem use_rich {n a b : ℕ} (h : Rich (List.range' 1 n))
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hao : Odd a) (hbo : Odd b) (hne : a ≠ b) : HasPrimeSumPath n a b := by
  rw [Finset.mem_Icc] at ha hb
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h a (mem_range'_1.mpr (by omega)) b
    (mem_range'_1.mpr (by omega)) (Nat.odd_iff.mp hao) (Nat.odd_iff.mp hbo) hne
  exact ⟨p,hp,h₁,h₂,hc.imp fun _ _ e => e.2⟩

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row13 : Rich (List.range' 1 13) :=
  verifyOdd _ [[5,2],
    [9,10,3,8],
    [11,12,7,6],
    [1,4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row15 : Rich (List.range' 1 15) :=
  verifyOdd _ [[7,6,13,4],
    [3,14,9,10],
    [5,12,1,2],
    [11,8,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row17 : Rich (List.range' 1 17) :=
  verifyOdd _ [[11,2],
    [13,6,1,16],
    [17,14,5,12],
    [9,10,3,8],
    [7,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row19 : Rich (List.range' 1 19) :=
  verifyOdd _ [[3,16,13,10],
    [1,6,7,4],
    [19,18,5,12],
    [15,8,9,14],
    [11,2,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row21 : Rich (List.range' 1 21) :=
  verifyOdd _ [[11,2],
    [9,20,17,14],
    [19,12,5,18],
    [3,8,15,4],
    [21,10],
    [13,16],
    [1,6,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row23 : Rich (List.range' 1 23) :=
  verifyOdd _ [[9,8,15,22],
    [13,16,1,4],
    [3,2,21,10],
    [17,14,23,20],
    [11,18,19,12],
    [5,6,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row25 : Rich (List.range' 1 25) :=
  verifyOdd _ [[1,22],
    [21,20,23,8],
    [13,24,5,18],
    [11,6,17,2],
    [3,14,15,16],
    [7,10,9,4],
    [19,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row27 : Rich (List.range' 1 27) :=
  verifyOdd _ [[27,26,21,20],
    [9,2,15,22],
    [7,16,25,4],
    [1,6,13,10],
    [3,14,23,8],
    [17,24,19,12],
    [5,18,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row29 : Rich (List.range' 1 29) :=
  verifyOdd _ [[27,2],
    [29,24,23,18],
    [21,16,1,22],
    [9,14,5,8],
    [11,26,3,20],
    [15,4,25,28],
    [13,10,7,6],
    [17,12,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row31 : Rich (List.range' 1 31) :=
  verifyOdd _ [[31,30,29,12],
    [27,26,21,20],
    [23,18,1,6],
    [13,16,25,28],
    [17,24,5,14],
    [7,4],
    [9,10,19,22],
    [15,8],
    [3,2,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row33 : Rich (List.range' 1 33) :=
  verifyOdd _ [[11,2],
    [33,28,31,10],
    [29,32,27,14],
    [3,4,7,16],
    [13,18,1,30],
    [15,8,9,22],
    [21,26,17,20],
    [23,24,5,6],
    [19,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row35 : Rich (List.range' 1 35) :=
  verifyOdd _ [[35,32,29,24],
    [33,34,27,26],
    [31,30,23,6],
    [9,22,19,10],
    [21,20,3,8],
    [17,14,5,12],
    [13,28],
    [1,2,11,18],
    [25,16],
    [7,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row37 : Rich (List.range' 1 37) :=
  verifyOdd _ [[9,2],
    [37,36,35,24],
    [33,34,27,26],
    [31,30,29,12],
    [13,16,25,4],
    [19,28,15,22],
    [7,10,1,6],
    [3,20,17,14],
    [11,32,21,8],
    [5,18,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row39 : Rich (List.range' 1 39) :=
  verifyOdd _ [[39,34,37,4],
    [35,38,33,26],
    [31,36,25,28],
    [29,32,27,2],
    [21,10,1,16],
    [7,12,11,30],
    [9,14,15,22],
    [23,20,3,8],
    [17,6,5,24],
    [13,18,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row41 : Rich (List.range' 1 41) :=
  verifyOdd _ [[39,2],
    [41,38,35,32],
    [37,36,31,30],
    [33,40,27,34],
    [29,24,23,18],
    [11,26,3,20],
    [17,12,25,6],
    [19,4,7,10],
    [15,14,5,8],
    [21,16,1,22],
    [9,28,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row43 : Rich (List.range' 1 43) :=
  verifyOdd _ [[43,40,39,28],
    [41,42,37,30],
    [35,38,33,26],
    [31,36,25,22],
    [29,32,27,14],
    [3,8,23,20],
    [19,12,11,18],
    [17,24,5,2],
    [13,34,7,6],
    [1,10,21,16],
    [9,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row45 : Rich (List.range' 1 45) :=
  verifyOdd _ [[39,2],
    [45,44,35,38],
    [43,40,33,28],
    [41,42,37,30],
    [31,36,25,22],
    [29,32,27,14],
    [19,18,23,24],
    [5,12,17,26],
    [13,4,1,6],
    [9,34,7,10],
    [15,8,21,16],
    [3,20,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row47 : Rich (List.range' 1 47) :=
  verifyOdd _ [[47,42,41,6],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,26],
    [31,40,27,10],
    [29,32,21,2],
    [19,12,1,22],
    [9,20,11,8],
    [17,14,23,30],
    [13,18,5,24],
    [3,28],
    [15,4],
    [7,16,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row49 : Rich (List.range' 1 49) :=
  verifyOdd _ [[5,2],
    [49,48,41,30],
    [47,42,37,36],
    [45,44,39,34],
    [43,46,33,40],
    [35,38,29,24],
    [31,28,25,22],
    [27,10,13,4],
    [9,14,15,32],
    [7,16,1,6],
    [11,12,19,18],
    [17,20,3,26],
    [21,8,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row51 : Rich (List.range' 1 51) :=
  verifyOdd _ [[51,50,47,32],
    [49,48,41,30],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,26],
    [31,42,29,12],
    [27,40,21,20],
    [19,10,9,28],
    [25,6,7,22],
    [5,24,17,14],
    [23,18,11,8],
    [15,2],
    [1,4],
    [3,16,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row53 : Rich (List.range' 1 53) :=
  verifyOdd _ [[9,2],
    [53,50,51,20],
    [49,52,45,22],
    [47,42,41,32],
    [43,46,37,36],
    [39,44,35,8],
    [33,40,31,28],
    [29,38,23,30],
    [27,14,17,26],
    [13,18,11,48],
    [7,24,5,6],
    [25,12,19,34],
    [21,10,1,16],
    [3,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row55 : Rich (List.range' 1 55) :=
  verifyOdd _ [[55,54,53,48],
    [51,52,49,22],
    [47,50,39,14],
    [45,44,35,38],
    [43,46,37,36],
    [41,42,31,30],
    [33,40,27,34],
    [29,32,21,2],
    [15,4,3,28],
    [19,12,1,10],
    [7,6,25,16],
    [13,18,23,24],
    [5,26,11,8],
    [9,20,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row57 : Rich (List.range' 1 57) :=
  verifyOdd _ [[5,2],
    [57,56,53,50],
    [55,54,49,52],
    [51,46,43,28],
    [47,42,41,20],
    [45,44,39,34],
    [37,36,35,6],
    [33,40,31,10],
    [29,38,23,30],
    [17,26,15,14],
    [27,16,21,32],
    [3,4,9,8],
    [11,18],
    [13,48,19,24],
    [7,12],
    [1,22,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row59 : Rich (List.range' 1 59) :=
  verifyOdd _ [[59,54,55,48],
    [57,56,53,50],
    [51,58,49,52],
    [47,42,41,26],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,8],
    [31,40,27,16],
    [29,32,21,2],
    [3,20,23,14],
    [15,28,19,4],
    [13,24,5,18],
    [1,10,9,22],
    [7,30],
    [11,6],
    [17,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row61 : Rich (List.range' 1 61) :=
  verifyOdd _ [[1,12],
    [61,52,57,22],
    [59,54,55,48],
    [53,60,49,18],
    [51,58,45,56],
    [47,50,39,14],
    [43,46,37,36],
    [41,42,31,30],
    [35,44,29,38],
    [33,40,27,34],
    [5,2,17,6],
    [19,28,13,24],
    [11,26,15,32],
    [3,8,23,20],
    [9,10,7,4],
    [21,16,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row63 : Rich (List.range' 1 63) :=
  verifyOdd _ [[63,4,57,50],
    [61,52,55,48],
    [59,54,53,44],
    [51,62,47,56],
    [49,60,43,58],
    [45,38,41,2],
    [39,40,33,34],
    [37,46,27,16],
    [35,36,31,12],
    [29,42,25,18],
    [1,28,3,10],
    [23,8,15,14],
    [7,24,19,22],
    [11,30,13,6],
    [17,26,21,20],
    [5,32,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row65 : Rich (List.range' 1 65) :=
  verifyOdd _ [[9,2],
    [65,62,11,42],
    [63,64,37,10],
    [61,52,57,40],
    [59,54,55,48],
    [53,60,49,18],
    [51,58,45,56],
    [47,50,39,20],
    [43,46,33,28],
    [41,38,35,32],
    [31,36,25,22],
    [7,34,19,24],
    [27,26,21,16],
    [1,4,13,30],
    [3,8],
    [15,14],
    [23,44,17,6],
    [5,12,29]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row67 : Rich (List.range' 1 67) :=
  verifyOdd _ [[67,64,63,34],
    [65,66,61,18],
    [59,54,55,12],
    [57,56,53,50],
    [51,62,47,32],
    [49,60,43,58],
    [45,52,37,16],
    [41,48,35,38],
    [39,44,29,2],
    [33,46,27,40],
    [31,42,25,36],
    [23,30,1,6],
    [5,24,17,14],
    [15,26,11,8],
    [7,10],
    [21,20,9,22],
    [3,4],
    [13,28,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row69 : Rich (List.range' 1 69) :=
  verifyOdd _ [[5,2],
    [69,68,63,34],
    [67,64,37,60],
    [65,66,61,6],
    [59,54,55,12],
    [57,56,53,50],
    [51,62,47,32],
    [49,58,45,52],
    [43,46,33,40],
    [41,48,35,38],
    [39,44,29,8],
    [31,42,25,36],
    [3,26,11,20],
    [7,22,21,16],
    [15,14,27,4],
    [9,10,13,28],
    [23,30,17,24],
    [1,18,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row71 : Rich (List.range' 1 71) :=
  verifyOdd _ [[71,68,69,2],
    [67,70,61,12],
    [65,66,13,6],
    [63,64,19,4],
    [59,54,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,60,43,58],
    [45,52,37,16],
    [41,42,31,30],
    [39,44,35,32],
    [33,46,27,40],
    [25,34,9,28],
    [15,26,21,22],
    [11,18,29,8],
    [7,10,1,36],
    [3,38,23,14],
    [5,24,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row73 : Rich (List.range' 1 73) :=
  verifyOdd _ [[1,4],
    [73,66,71,36],
    [69,70,67,40],
    [65,72,59,2],
    [63,68,35,8],
    [61,12,55,18],
    [57,56,53,50],
    [51,62,47,20],
    [49,64,45,58],
    [43,60,41,30],
    [39,44,29,32],
    [37,52,31,42],
    [33,46,27,34],
    [5,24,13,54],
    [25,48,19,28],
    [7,22,9,10],
    [17,6,11,26],
    [21,16,3,38],
    [15,14,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row75 : Rich (List.range' 1 75) :=
  verifyOdd _ [[75,74,65,14],
    [73,66,71,30],
    [69,70,67,4],
    [63,68,59,50],
    [61,12,55,6],
    [57,56,53,26],
    [51,62,47,32],
    [49,64,45,58],
    [43,60,41,18],
    [39,44,35,2],
    [37,72,31,52],
    [33,46,27,40],
    [29,54,25,42],
    [7,16,13,34],
    [3,28,1,10],
    [9,8,15,22],
    [21,38,23,20],
    [11,36,5,48],
    [17,24,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row77 : Rich (List.range' 1 77) :=
  verifyOdd _ [[3,2],
    [77,74,75,26],
    [73,76,63,64],
    [71,68,69,38],
    [67,72,65,36],
    [61,70,57,52],
    [59,54,55,24],
    [53,60,49,48],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,42],
    [39,50,33,40],
    [35,44,29,18],
    [31,30,23,6],
    [7,22,1,4],
    [11,32,5,12],
    [13,10,19,28],
    [27,46,25,34],
    [21,8,9,20],
    [15,14,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row79 : Rich (List.range' 1 79) :=
  verifyOdd _ [[79,78,73,34],
    [77,74,75,62],
    [71,68,69,32],
    [67,72,65,42],
    [63,76,61,10],
    [59,20,53,8],
    [57,70,9,14],
    [55,58,51,46],
    [49,64,45,52],
    [47,66,43,60],
    [41,56,33,38],
    [39,50,29,44],
    [37,36,35,24],
    [31,48,25,28],
    [7,54,5,12],
    [17,26,11,6],
    [1,18,23,30],
    [3,16],
    [21,2,15,22],
    [27,4],
    [13,40,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row81 : Rich (List.range' 1 81) :=
  verifyOdd _ [[3,2],
    [81,76,75,8],
    [79,78,73,58],
    [77,80,71,32],
    [69,70,67,34],
    [65,74,63,38],
    [61,66,17,12],
    [59,72,55,48],
    [57,56,53,44],
    [51,62,47,20],
    [49,64,45,52],
    [43,60,41,18],
    [39,68,33,40],
    [37,46,27,4],
    [35,54,29,24],
    [19,22,1,10],
    [21,26,15,16],
    [31,42,25,28],
    [9,50,23,14],
    [7,30,11,36],
    [5,6,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row83 : Rich (List.range' 1 83) :=
  verifyOdd _ [[83,80,77,74],
    [81,82,75,76],
    [79,78,73,10],
    [71,68,69,32],
    [67,72,65,6],
    [63,64,43,40],
    [61,70,57,22],
    [59,54,55,12],
    [53,60,49,30],
    [51,62,47,56],
    [45,58,39,2],
    [41,66,37,42],
    [35,48,31,36],
    [33,50,29,38],
    [27,52,21,46],
    [7,4,19,24],
    [1,28,25,18],
    [23,44,17,20],
    [13,16,3,34],
    [9,14,15,8],
    [5,26,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row85 : Rich (List.range' 1 85) :=
  verifyOdd _ [[85,82,81,22],
    [83,84,79,18],
    [3,2],
    [77,80,71,36],
    [75,76,73,64],
    [69,70,67,40],
    [65,74,63,44],
    [61,78,59,48],
    [57,50,53,26],
    [55,72,11,12],
    [51,62,47,56],
    [49,60,43,58],
    [45,68,41,38],
    [39,34,37,4],
    [35,66,31,6],
    [33,46,27,20],
    [17,54,29,42],
    [25,16,13,28],
    [21,32,5,8],
    [9,14,15,52],
    [19,10,7,24],
    [1,30,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row87 : Rich (List.range' 1 87) :=
  verifyOdd _ [[87,86,81,76],
    [85,82,75,64],
    [83,84,79,18],
    [77,80,71,2],
    [73,78,61,66],
    [69,70,67,4],
    [65,74,63,44],
    [59,72,55,12],
    [57,56,53,26],
    [51,62,47,20],
    [49,60,43,58],
    [45,68,41,38],
    [39,50,33,28],
    [37,52,31,42],
    [35,54,29,32],
    [27,46,25,34],
    [11,36,23,48],
    [13,24,7,30],
    [19,40,21,22],
    [5,6,17,14],
    [9,10,3,8],
    [1,16,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row89 : Rich (List.range' 1 89) :=
  verifyOdd _ [[89,84,83,74],
    [1,2],
    [87,86,81,76],
    [85,88,79,78],
    [77,80,71,60],
    [75,82,69,34],
    [73,66,65,24],
    [67,72,59,30],
    [63,68,39,64],
    [61,70,57,52],
    [55,58,51,28],
    [53,56,47,54],
    [49,48,41,18],
    [45,62,35,44],
    [43,46,37,36],
    [33,50,29,38],
    [31,42,25,22],
    [21,26,3,16],
    [15,14,23,8],
    [19,40,27,10],
    [7,4,13,6],
    [11,12,5,32],
    [9,20,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row91 : Rich (List.range' 1 91) :=
  verifyOdd _ [[91,90,89,12],
    [87,86,81,50],
    [85,88,79,78],
    [83,84,73,30],
    [77,80,71,36],
    [75,82,69,14],
    [67,72,65,6],
    [63,76,61,46],
    [59,68,5,42],
    [57,74,53,26],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,62,39,20],
    [37,70,33,4],
    [35,54,29,44],
    [31,48,25,28],
    [27,16,1,2],
    [17,24,23,56],
    [19,18,13,10],
    [9,8,11,32],
    [15,22,21,38],
    [3,40,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row93 : Rich (List.range' 1 93) :=
  verifyOdd _ [[93,88,91,46],
    [89,92,87,14],
    [85,82,81,22],
    [83,90,77,80],
    [3,4],
    [79,84,73,78],
    [75,76,63,74],
    [71,86,65,66],
    [69,70,67,34],
    [61,52,57,40],
    [59,72,55,42],
    [53,60,49,18],
    [51,62,47,56],
    [45,68,41,2],
    [43,64,39,58],
    [37,36,35,24],
    [33,50,29,38],
    [31,48,25,28],
    [23,8,21,20],
    [17,44,15,26],
    [27,10,9,32],
    [7,16],
    [19,12,5,54],
    [13,30],
    [1,6,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row95 : Rich (List.range' 1 95) :=
  verifyOdd _ [[95,86,93,8],
    [91,90,89,48],
    [87,94,85,52],
    [83,84,79,30],
    [81,92,75,82],
    [77,80,71,60],
    [73,78,61,76],
    [69,88,63,68],
    [67,72,65,6],
    [59,44,57,2],
    [55,58,51,46],
    [53,74,23,18],
    [49,64,45,22],
    [47,66,43,54],
    [41,62,39,32],
    [37,70,33,34],
    [35,38,29,12],
    [31,42,25,28],
    [19,24,7,40],
    [15,26,5,56],
    [11,36,17,20],
    [1,4],
    [13,10],
    [9,14,3,50],
    [21,16,27]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row97 : Rich (List.range' 1 97) :=
  verifyOdd _ [[97,96,95,12],
    [93,88,91,16],
    [89,92,87,14],
    [85,94,79,52],
    [83,90,77,80],
    [81,86,71,26],
    [1,4],
    [75,82,69,38],
    [73,84,67,40],
    [65,74,63,44],
    [61,78,59,48],
    [57,70,3,56],
    [55,76,51,58],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,34],
    [35,72,31,36],
    [33,50,29,8],
    [23,30,11,20],
    [27,2,5,32],
    [9,22,21,10],
    [25,6,17,42],
    [7,24,13,46],
    [15,28,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row99 : Rich (List.range' 1 99) :=
  verifyOdd _ [[99,98,95,14],
    [97,96,85,94],
    [93,88,91,10],
    [89,92,87,50],
    [83,90,77,80],
    [81,86,71,68],
    [79,84,73,78],
    [75,82,69,34],
    [67,72,65,42],
    [63,76,61,46],
    [59,2,57,44],
    [55,54,53,48],
    [51,62,47,20],
    [49,64,45,58],
    [43,70,39,4],
    [41,66,37,60],
    [35,74,33,38],
    [31,52,27,40],
    [29,32,21,8],
    [3,26,17,56],
    [11,18,1,30],
    [5,24,19,12],
    [25,6,23,36],
    [9,22,15,28],
    [7,16,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row101 : Rich (List.range' 1 101) :=
  verifyOdd _ [[101,98,99,92],
    [97,100,93,70],
    [95,96,85,18],
    [91,90,89,48],
    [3,2],
    [87,94,79,52],
    [83,84,73,66],
    [81,86,77,32],
    [75,88,69,82],
    [71,80,59,78],
    [67,72,65,42],
    [63,76,61,46],
    [57,74,53,14],
    [55,58,51,16],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,24],
    [39,68,33,50],
    [37,36,31,30],
    [29,44,17,12],
    [1,40,19,28],
    [9,20,11,8],
    [7,10,13,6],
    [15,4,25,22],
    [5,26,27,56],
    [21,38,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row103 : Rich (List.range' 1 103) :=
  verifyOdd _ [[103,96,101,90],
    [99,100,97,94],
    [95,102,91,18],
    [93,98,83,74],
    [89,92,87,62],
    [85,88,79,78],
    [81,86,77,50],
    [75,82,69,4],
    [73,84,67,64],
    [71,80,59,68],
    [65,72,55,6],
    [63,76,61,40],
    [57,70,3,56],
    [53,60,49,54],
    [51,58,45,52],
    [47,66,43,24],
    [41,48,35,38],
    [39,44,29,32],
    [37,46,33,34],
    [31,42,25,36],
    [7,22,15,16],
    [11,8,23,20],
    [21,26,5,2],
    [9,14,27,10],
    [13,28,1,30],
    [17,12,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row105 : Rich (List.range' 1 105) :=
  verifyOdd _ [[105,94,103,46],
    [101,98,99,92],
    [97,102,95,96],
    [93,104,89,74],
    [91,100,81,82],
    [87,86,77,80],
    [1,4],
    [85,88,79,78],
    [83,90,73,84],
    [75,76,63,64],
    [71,68,69,32],
    [67,72,65,36],
    [61,70,57,40],
    [59,54,55,12],
    [53,60,49,18],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,42],
    [39,50,33,34],
    [35,48,31,6],
    [29,44,27,14],
    [5,38,23,24],
    [3,2,17,26],
    [7,30,13,10],
    [11,20,9,8],
    [25,22,15,28],
    [19,52,21]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row107 : Rich (List.range' 1 107) :=
  verifyOdd _ [[107,104,77,72],
    [105,106,93,34],
    [103,96,101,6],
    [99,100,97,94],
    [95,102,91,18],
    [89,92,87,50],
    [85,88,79,22],
    [83,98,81,26],
    [75,82,69,32],
    [73,90,67,84],
    [71,86,65,66],
    [63,76,61,40],
    [59,80,57,2],
    [55,48,53,54],
    [51,62,47,56],
    [49,78,31,30],
    [45,68,41,38],
    [43,70,39,64],
    [37,60,29,42],
    [35,74,33,8],
    [27,52,21,46],
    [1,28,19,12],
    [23,20,11,36],
    [13,4,25,58],
    [17,24,5,14],
    [7,10,3,16],
    [9,44,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row109 : Rich (List.range' 1 109) :=
  verifyOdd _ [[109,102,77,72],
    [107,104,95,44],
    [1,4],
    [105,106,93,34],
    [103,108,91,90],
    [101,98,99,92],
    [97,100,81,70],
    [89,84,83,20],
    [87,94,85,22],
    [79,88,75,52],
    [73,78,71,66],
    [69,82,67,40],
    [65,86,63,74],
    [61,96,55,76],
    [59,80,57,50],
    [53,60,49,30],
    [51,62,47,56],
    [45,68,41,38],
    [43,64,39,58],
    [37,46,33,10],
    [35,54,29,32],
    [31,48,25,36],
    [27,14,9,2],
    [19,42,17,24],
    [5,6,7,12],
    [11,8,23,18],
    [13,16,3,28],
    [15,26,21]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row111 : Rich (List.range' 1 111) :=
  verifyOdd _ [[111,100,49,88],
    [109,102,35,54],
    [107,104,59,44],
    [105,106,51,22],
    [103,108,31,96],
    [101,110,83,98],
    [99,94,97,82],
    [95,86,93,14],
    [91,90,89,12],
    [87,92,81,76],
    [85,78,79,72],
    [77,80,71,2],
    [75,74,65,38],
    [73,84,67,64],
    [69,70,61,10],
    [63,68,45,8],
    [57,56,53,26],
    [55,58,43,16],
    [47,66,41,62],
    [39,50,33,34],
    [37,60,29,42],
    [27,52,21,20],
    [5,24,17,36],
    [3,40,19,4],
    [7,30,23,6],
    [9,28,15,32],
    [1,18,25,46],
    [11,48,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row113 : Rich (List.range' 1 113) :=
  verifyOdd _ [[113,110,87,14],
    [1,2],
    [111,112,67,100],
    [109,102,55,4],
    [107,104,59,72],
    [105,106,45,94],
    [103,108,23,90],
    [101,98,99,92],
    [97,96,95,84],
    [93,88,91,16],
    [89,78,85,12],
    [83,80,77,74],
    [81,86,71,68],
    [79,70,69,28],
    [75,82,57,26],
    [73,76,63,64],
    [65,66,61,18],
    [53,60,49,54],
    [51,62,47,56],
    [43,58,39,40],
    [41,48,35,32],
    [37,52,31,42],
    [33,50,29,38],
    [17,30,11,20],
    [27,46,15,44],
    [21,8,3,10],
    [25,36,5,6],
    [19,34,9,22],
    [7,24,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row115 : Rich (List.range' 1 115) :=
  verifyOdd _ [[115,114,113,78],
    [111,112,37,46],
    [109,102,29,84],
    [107,104,77,86],
    [105,106,57,32],
    [103,108,85,96],
    [101,110,41,98],
    [99,100,97,94],
    [95,68,89,14],
    [93,88,91,58],
    [87,92,81,76],
    [83,90,73,24],
    [79,72,67,70],
    [75,82,69,62],
    [71,80,59,38],
    [65,74,63,8],
    [61,66,47,42],
    [55,54,53,6],
    [51,56,45,52],
    [49,64,43,60],
    [39,50,33,40],
    [35,48,31,36],
    [27,44,23,20],
    [9,28,25,22],
    [1,16,15,4],
    [5,26,11,18],
    [3,2,21,10],
    [17,30,7,12],
    [13,34,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row117 : Rich (List.range' 1 117) :=
  verifyOdd _ [[117,116,113,110],
    [115,114,109,58],
    [1,2],
    [111,112,99,100],
    [107,104,95,32],
    [105,106,93,88],
    [103,108,91,10],
    [101,98,83,96],
    [97,102,89,84],
    [87,94,85,16],
    [81,92,75,82],
    [79,78,73,28],
    [77,90,67,72],
    [71,86,65,66],
    [69,80,59,68],
    [63,76,61,46],
    [57,74,53,56],
    [55,54,49,52],
    [51,62,47,50],
    [45,64,39,44],
    [43,70,37,60],
    [41,48,35,38],
    [33,40,27,26],
    [31,42,29,30],
    [21,8,15,22],
    [19,12,11,18],
    [7,4,9,34],
    [17,20,3,14],
    [23,24,5,36],
    [13,6,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row119 : Rich (List.range' 1 119) :=
  verifyOdd _ [[119,114,115,108],
    [117,116,113,110],
    [111,118,109,28],
    [107,104,23,30],
    [105,106,87,76],
    [103,96,101,48],
    [99,112,67,100],
    [97,102,95,54],
    [93,98,83,14],
    [91,90,89,12],
    [85,94,79,88],
    [81,92,75,82],
    [77,86,71,80],
    [73,84,65,36],
    [69,70,61,10],
    [63,74,57,4],
    [59,78,53,44],
    [55,72,31,52],
    [51,62,47,32],
    [49,64,45,58],
    [43,66,41,60],
    [39,68,35,2],
    [37,46,33,34],
    [29,50,21,38],
    [5,26,27,56],
    [17,20,11,42],
    [13,18,19,24],
    [15,8,9,22],
    [7,6,25,16],
    [1,40,3]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem all_orders {n : ℕ} (h : n ≤ 120) (lo : 13 ≤ n) (ho : Odd n) :
    Rich (List.range' 1 n) := by
  obtain ⟨i,rfl⟩ := ho
  have h₁ : 6 ≤ i := by omega
  have h₂ : i ≤ 59 := by omega
  clear h lo
  interval_cases i
  · exact row13
  · exact row15
  · exact row17
  · exact row19
  · exact row21
  · exact row23
  · exact row25
  · exact row27
  · exact row29
  · exact row31
  · exact row33
  · exact row35
  · exact row37
  · exact row39
  · exact row41
  · exact row43
  · exact row45
  · exact row47
  · exact row49
  · exact row51
  · exact row53
  · exact row55
  · exact row57
  · exact row59
  · exact row61
  · exact row63
  · exact row65
  · exact row67
  · exact row69
  · exact row71
  · exact row73
  · exact row75
  · exact row77
  · exact row79
  · exact row81
  · exact row83
  · exact row85
  · exact row87
  · exact row89
  · exact row91
  · exact row93
  · exact row95
  · exact row97
  · exact row99
  · exact row101
  · exact row103
  · exact row105
  · exact row107
  · exact row109
  · exact row111
  · exact row113
  · exact row115
  · exact row117
  · exact row119

end OddPrimePaths

namespace Skip
open List
/-- Consecutive positions, with jumps of five allowed. -/
def Link (x y : ℕ) : Prop := x+1=y ∨ y+1=x ∨ x+5=y ∨ y+5=x

instance : DecidableRel Link := fun x y => by unfold Link; infer_instance

theorem flip {x y : ℕ} (h : Link x y) : Link y x := by unfold Link at *; omega

theorem color {x y : ℕ} (h : Link x y) : x%2 ≠ y%2 := by unfold Link at *; omega

/- The path manipulation lemmas here adapt @ddanila's proofs to the
distance-one-or-five graph. The construction of its spanning paths is new. -/
def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem turn {s : List ℕ} {a b : ℕ} (h : Span s a b) : Span s b a := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  exact ⟨p.reverse,(reverse_perm p).trans hp,head?_reverse.trans hb,
    getLast?_reverse.trans ha,isChain_reverse.mpr (hc.imp fun _ _ e => flip e)⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l


def checked (n : ℕ) (T : List (List ℕ)) : Prop :=
  ∀ i j : Fin n, let l := T[i.val*n+j.val]?.getD []
    l.Perm (range (2*n)) ∧ l.head? = some (2*i.val) ∧
      l.getLast? = some (2*j.val+1) ∧ l.IsChain Link

instance (n : ℕ) (T : List (List ℕ)) : Decidable (checked n T) := by
  unfold checked
  infer_instance

theorem valid {n : ℕ} (T : List (List ℕ)) (h : checked n T) : Full (range (2*n)) := by
  have side (a b : ℕ) (ha : a < 2*n) (hb : b < 2*n) (ea : a%2 = 0)
      (eb : b%2 = 1) : Span (range (2*n)) a b := by
    obtain ⟨hm,hf,hl,hc⟩ := h ⟨a/2, by omega⟩ ⟨b/2, by omega⟩
    exact ⟨_,hm,by simpa [show 2*(a/2) = a by omega] using hf,
      by simpa [show 2*(b/2)+1 = b by omega] using hl,hc⟩
  intro a ha b hb hab
  rw [mem_range] at ha hb
  by_cases e : a%2 = 0
  · exact side a b ha hb e (by omega)
  · exact turn (side b a hb ha (by omega) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem small (d : ℕ) (hd : 10 ≤ d) (hu : d < 20) (he : d % 2 = 0) : Full (range d) := by
  have h : d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact valid (n := 5) [
      [0,5,4,9,8,3,2,7,6,1],
      [0,1,2,7,6,5,4,9,8,3],
      [0,1,2,3,4,9,8,7,6,5],
      [0,1,2,3,8,9,4,5,6,7],
      [0,1,2,3,4,5,6,7,8,9],
      [2,3,4,9,8,7,6,5,0,1],
      [2,1,0,5,6,7,8,9,4,3],
      [2,3,4,9,8,7,6,1,0,5],
      [2,3,8,9,4,5,0,1,6,7],
      [2,1,0,5,6,7,8,3,4,9],
      [4,9,8,3,2,7,6,5,0,1],
      [4,9,8,7,6,5,0,1,2,3],
      [4,9,8,3,2,7,6,1,0,5],
      [4,9,8,3,2,1,0,5,6,7],
      [4,3,2,1,0,5,6,7,8,9],
      [6,7,2,3,8,9,4,5,0,1],
      [6,1,0,5,4,9,8,7,2,3],
      [6,7,8,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,9],
      [8,9,4,3,2,7,6,5,0,1],
      [8,9,4,5,0,1,6,7,2,3],
      [8,9,4,3,2,7,6,1,0,5],
      [8,9,4,3,2,1,0,5,6,7],
      [8,3,2,7,6,1,0,5,4,9]] (by decide +kernel)
  · exact valid (n := 6) [
      [0,5,4,3,2,7,8,9,10,11,6,1],
      [0,1,2,7,6,11,10,5,4,9,8,3],
      [0,1,2,3,4,9,8,7,6,11,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,7],
      [0,1,2,3,4,5,10,11,6,7,8,9],
      [0,1,2,3,4,5,6,7,8,9,10,11],
      [2,3,4,9,8,7,6,11,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,8,3],
      [2,7,8,3,4,9,10,11,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,10,9],
      [2,1,0,5,6,7,8,3,4,9,10,11],
      [4,3,2,7,8,9,10,11,6,5,0,1],
      [4,5,0,1,2,7,6,11,10,9,8,3],
      [4,3,2,7,8,9,10,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,7],
      [4,3,2,1,0,5,10,11,6,7,8,9],
      [4,3,2,1,0,5,6,7,8,9,10,11],
      [6,11,10,9,8,7,2,3,4,5,0,1],
      [6,11,10,5,0,1,2,7,8,9,4,3],
      [6,11,10,9,4,3,8,7,2,1,0,5],
      [6,11,10,5,0,1,2,3,4,9,8,7],
      [6,11,10,5,0,1,2,7,8,3,4,9],
      [6,1,0,5,4,3,2,7,8,9,10,11],
      [8,3,2,7,6,11,10,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,10,9,4,3],
      [8,3,4,9,10,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,11,6,7],
      [8,3,4,5,0,1,2,7,6,11,10,9],
      [8,3,2,7,6,1,0,5,4,9,10,11],
      [10,11,6,7,2,3,8,9,4,5,0,1],
      [10,11,6,1,0,5,4,9,8,7,2,3],
      [10,11,6,7,8,9,4,3,2,1,0,5],
      [10,11,6,1,0,5,4,9,8,3,2,7],
      [10,11,6,1,0,5,4,3,2,7,8,9],
      [10,5,0,1,2,3,4,9,8,7,6,11]] (by decide +kernel)
  · exact valid (n := 7) [
      [0,5,4,3,2,7,12,13,8,9,10,11,6,1],
      [0,1,2,7,6,5,4,9,10,11,12,13,8,3],
      [0,1,2,3,4,9,8,13,12,7,6,11,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,13,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,11,10,9],
      [0,1,2,3,4,5,6,7,12,13,8,9,10,11],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13],
      [2,3,4,9,8,13,12,7,6,11,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,12,13,8,3],
      [2,3,4,9,10,11,12,13,8,7,6,1,0,5],
      [2,1,0,5,6,11,10,9,4,3,8,13,12,7],
      [2,1,0,5,4,3,8,13,12,7,6,11,10,9],
      [2,1,0,5,6,7,12,13,8,3,4,9,10,11],
      [2,1,0,5,4,3,8,9,10,11,6,7,12,13],
      [4,3,2,7,6,11,12,13,8,9,10,5,0,1],
      [4,5,0,1,6,11,10,9,8,13,12,7,2,3],
      [4,3,2,7,12,13,8,9,10,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,13,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,11,10,9],
      [4,3,2,1,0,5,6,7,12,13,8,9,10,11],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13],
      [6,7,2,3,4,9,8,13,12,11,10,5,0,1],
      [6,1,0,5,4,9,10,11,12,13,8,7,2,3],
      [6,7,8,13,12,11,10,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,10,11,12,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,11,10,9],
      [6,1,0,5,4,3,2,7,12,13,8,9,10,11],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13],
      [8,13,12,7,2,3,4,9,10,11,6,5,0,1],
      [8,13,12,7,2,1,0,5,6,11,10,9,4,3],
      [8,13,12,7,2,3,4,9,10,11,6,1,0,5],
      [8,13,12,11,6,1,0,5,10,9,4,3,2,7],
      [8,13,12,7,2,3,4,5,0,1,6,11,10,9],
      [8,13,12,7,2,3,4,9,10,5,0,1,6,11],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13],
      [10,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [10,5,0,1,2,7,6,11,12,13,8,9,4,3],
      [10,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [10,5,0,1,2,3,4,9,8,13,12,11,6,7],
      [10,5,0,1,2,7,6,11,12,13,8,3,4,9],
      [10,5,0,1,2,3,4,9,8,13,12,7,6,11],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13],
      [12,13,8,3,2,7,6,11,10,9,4,5,0,1],
      [12,13,8,7,2,1,0,5,6,11,10,9,4,3],
      [12,13,8,3,4,9,10,11,6,7,2,1,0,5],
      [12,13,8,3,2,1,0,5,4,9,10,11,6,7],
      [12,13,8,3,4,5,0,1,2,7,6,11,10,9],
      [12,13,8,3,2,7,6,1,0,5,4,9,10,11],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13]] (by decide +kernel)
  · exact valid (n := 8) [
      [0,5,4,3,2,7,8,9,10,15,14,13,12,11,6,1],
      [0,1,2,7,6,5,4,9,14,15,10,11,12,13,8,3],
      [0,1,2,3,4,9,8,7,6,11,12,13,14,15,10,5],
      [0,1,2,3,4,5,6,11,10,15,14,9,8,13,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,11,10,15,14,9],
      [0,1,2,3,4,5,6,7,8,9,10,15,14,13,12,11],
      [0,1,2,3,4,5,6,7,8,9,14,15,10,11,12,13],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
      [2,3,4,9,8,7,6,11,12,13,14,15,10,5,0,1],
      [2,1,0,5,4,9,10,15,14,13,12,11,6,7,8,3],
      [2,3,4,9,8,7,12,13,14,15,10,11,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,15,10,9],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,7,6,11],
      [2,1,0,5,4,3,8,9,14,15,10,11,6,7,12,13],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,9,10,15],
      [4,3,2,7,6,11,12,13,8,9,14,15,10,5,0,1],
      [4,5,0,1,2,7,6,11,12,13,14,15,10,9,8,3],
      [4,3,2,7,8,9,10,15,14,13,12,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,15,14,9,8,13,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,11,10,15,14,9],
      [4,3,2,1,0,5,6,7,8,9,10,15,14,13,12,11],
      [4,3,2,1,0,5,6,7,8,9,14,15,10,11,12,13],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13,14,15],
      [6,7,2,3,8,13,12,11,10,15,14,9,4,5,0,1],
      [6,1,0,5,4,9,8,13,14,15,10,11,12,7,2,3],
      [6,7,8,13,12,11,10,15,14,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,14,15,10,11,12,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,11,10,15,14,9],
      [6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,11],
      [6,1,0,5,4,3,2,7,8,9,14,15,10,11,12,13],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13,14,15],
      [8,3,2,7,6,11,12,13,14,15,10,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,12,13,14,15,10,9,4,3],
      [8,3,4,9,10,15,14,13,12,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,11,6,7],
      [8,3,2,7,12,13,14,15,10,11,6,1,0,5,4,9],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,7,6,11],
      [8,3,2,1,0,5,4,9,14,15,10,11,6,7,12,13],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13,14,15],
      [10,15,14,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [10,15,14,9,4,5,0,1,2,7,6,11,12,13,8,3],
      [10,15,14,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [10,15,14,9,4,3,2,1,0,5,6,11,12,13,8,7],
      [10,15,14,13,8,3,2,7,12,11,6,1,0,5,4,9],
      [10,15,14,9,4,3,2,1,0,5,6,7,8,13,12,11],
      [10,15,14,9,4,3,2,1,0,5,6,11,12,7,8,13],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13,14,15],
      [12,7,2,3,4,9,8,13,14,15,10,11,6,5,0,1],
      [12,7,2,1,0,5,6,11,10,15,14,13,8,9,4,3],
      [12,7,2,3,4,9,8,13,14,15,10,11,6,1,0,5],
      [12,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [12,7,2,1,0,5,6,11,10,15,14,13,8,3,4,9],
      [12,7,2,3,4,9,8,13,14,15,10,5,0,1,6,11],
      [12,7,2,1,0,5,6,11,10,15,14,9,4,3,8,13],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15],
      [14,15,10,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [14,15,10,5,0,1,2,7,6,11,12,13,8,9,4,3],
      [14,15,10,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [14,15,10,5,0,1,2,3,4,9,8,13,12,11,6,7],
      [14,15,10,5,0,1,2,7,6,11,12,13,8,3,4,9],
      [14,15,10,5,0,1,2,3,4,9,8,13,12,7,6,11],
      [14,15,10,5,0,1,2,3,4,9,8,7,6,11,12,13],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,11,10,15]] (by decide +kernel)
  · exact valid (n := 9) [
      [0,5,4,3,2,7,8,9,10,15,14,13,12,17,16,11,6,1],
      [0,1,2,7,6,5,4,9,10,11,12,17,16,15,14,13,8,3],
      [0,1,2,3,4,9,8,7,6,11,16,17,12,13,14,15,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,13,14,15,16,17,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,17,16,11,10,15,14,9],
      [0,1,2,3,4,5,6,7,8,9,10,15,14,13,12,17,16,11],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,17,16,15,14,13],
      [0,1,2,3,4,5,6,7,8,9,10,11,16,17,12,13,14,15],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
      [2,3,4,9,8,7,6,11,16,17,12,13,14,15,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,12,17,16,15,14,13,8,3],
      [2,3,4,9,8,13,14,15,10,11,16,17,12,7,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,17,16,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,10,15,16,17,12,13,14,9],
      [2,1,0,5,4,3,8,13,14,9,10,15,16,17,12,7,6,11],
      [2,1,0,5,4,3,8,7,6,11,10,9,14,15,16,17,12,13],
      [2,1,0,5,4,3,8,7,6,11,10,9,14,13,12,17,16,15],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,9,10,15,16,17],
      [4,3,2,7,6,11,12,17,16,15,14,13,8,9,10,5,0,1],
      [4,5,0,1,2,7,6,11,10,9,14,15,16,17,12,13,8,3],
      [4,3,2,7,8,9,10,15,14,13,12,17,16,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,13,14,15,16,17,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,17,16,11,10,15,14,9],
      [4,3,2,1,0,5,6,7,8,9,10,15,14,13,12,17,16,11],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,17,16,15,14,13],
      [4,3,2,1,0,5,6,7,8,9,10,11,16,17,12,13,14,15],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13,14,15,16,17],
      [6,7,2,3,4,9,8,13,14,15,16,17,12,11,10,5,0,1],
      [6,1,0,5,4,9,8,13,14,15,10,11,16,17,12,7,2,3],
      [6,7,8,13,12,17,16,11,10,15,14,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,10,11,12,17,16,15,14,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,17,16,11,10,15,14,9],
      [6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,17,16,11],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,17,16,15,14,13],
      [6,1,0,5,4,3,2,7,8,9,10,11,16,17,12,13,14,15],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13,14,15,16,17],
      [8,3,2,7,6,11,10,15,16,17,12,13,14,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,10,15,16,17,12,13,14,9,4,3],
      [8,3,4,9,10,15,14,13,12,17,16,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,17,16,11,6,7],
      [8,3,4,5,0,1,2,7,6,11,10,15,16,17,12,13,14,9],
      [8,3,2,7,6,1,0,5,4,9,10,15,14,13,12,17,16,11],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,17,16,15,14,13],
      [8,3,2,7,6,1,0,5,4,9,10,11,16,17,12,13,14,15],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13,14,15,16,17],
      [10,9,4,3,2,7,8,13,14,15,16,17,12,11,6,5,0,1],
      [10,5,0,1,2,7,6,11,12,17,16,15,14,13,8,9,4,3],
      [10,9,4,3,2,7,8,13,14,15,16,17,12,11,6,1,0,5],
      [10,5,0,1,2,3,4,9,8,13,14,15,16,17,12,11,6,7],
      [10,5,0,1,2,7,6,11,12,17,16,15,14,13,8,3,4,9],
      [10,5,0,1,2,3,4,9,8,13,14,15,16,17,12,7,6,11],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,17,16,15,14,13],
      [10,5,0,1,2,3,4,9,8,7,6,11,16,17,12,13,14,15],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13,14,15,16,17],
      [12,17,16,11,6,7,2,3,4,9,8,13,14,15,10,5,0,1],
      [12,17,16,11,6,1,0,5,4,9,10,15,14,13,8,7,2,3],
      [12,17,16,11,6,7,8,13,14,15,10,9,4,3,2,1,0,5],
      [12,17,16,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,13,14,15,10,9],
      [12,17,16,15,10,5,0,1,2,3,4,9,14,13,8,7,6,11],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,9,10,15,14,13],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,13,14,9,10,15],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15,16,17],
      [14,9,4,3,2,7,8,13,12,17,16,15,10,11,6,5,0,1],
      [14,9,4,5,0,1,2,7,6,11,10,15,16,17,12,13,8,3],
      [14,9,4,3,2,7,8,13,12,17,16,15,10,11,6,1,0,5],
      [14,9,4,3,2,1,0,5,6,11,10,15,16,17,12,13,8,7],
      [14,13,8,3,2,7,12,17,16,15,10,11,6,1,0,5,4,9],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,17,16,15,10,11],
      [14,9,4,3,2,1,0,5,6,11,10,15,16,17,12,7,8,13],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,17,16,11,10,15],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,11,10,15,16,17],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,11,6,5,0,1],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,13,8,9,4,3],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,11,6,1,0,5],
      [16,17,12,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,13,8,3,4,9],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,5,0,1,6,11],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,9,4,3,8,13],
      [16,17,12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15],
      [16,11,6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,17]] (by decide +kernel)

end Skip

namespace Skip
open List

theorem shift {l : ℕ} (s : ℕ) (h : Full (range l)) : Full (range' s l) := by
  rw [range'_eq_map_range]
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h i hi j hj (by omega)
  refine ⟨_,hp.map (fun x => s+x),by simp [h₁], by simp [h₂], ?_⟩
  apply (isChain_map _).mpr
  exact hc.imp fun x y hxy => by unfold Link at hxy ⊢; omega

theorem three (i a b : ℕ) : ∃ z, i ≤ z ∧ z ≤ i+2 ∧ z ≠ a ∧ z ≠ b := by
  by_cases q : i ≠ a ∧ i ≠ b
  · exact ⟨i, by omega⟩
  by_cases z : i+1 ≠ a ∧ i+1 ≠ b
  · exact ⟨i+1, by omega⟩
  exact ⟨i+2, by omega⟩

/-- Insert an entire interval, breaking a path at an internal vertex z.
Both neighbors of z cannot be the same exceptional vertex. -/
theorem tuck {s t : List ℕ} {a b z : ℕ}
    (hs : Span s a b) (hn : s.Nodup) (ht : Full t)
    (hz : z ∈ s) (hza : z ≠ a) (hzb : z ≠ b)
    (uz : ∃ u ∈ t, Link z u)
    (hport : ∀ x ∈ s, ∀ y ∈ s, Link z x → Link z y → x ≠ y →
      (∃ u ∈ t, Link x u) ∨ (∃ u ∈ t, Link y u)) :
    Span (s ++ t) a b := by
  obtain ⟨p,hp,h₁,h₂,hc⟩ := hs
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hp.mem_iff.mpr hz)
  have nl : l ≠ [] := by rintro rfl; simp [hza] at h₁
  have nr : r ≠ [] := by rintro rfl; simp [hzb] at h₂
  obtain ⟨x,hx⟩ : ∃ x, l.getLast? = some x := by
    cases e : l.getLast? with
    | none => exact (nl (getLast?_eq_none_iff.mp e)).elim
    | some x => exact ⟨x,rfl⟩
  obtain ⟨l,rfl⟩ := getLast?_eq_some_iff.mp hx
  obtain ⟨y,r,rfl⟩ := exists_cons_of_ne_nil nr
  simp only [append_assoc, singleton_append] at hp h₁ h₂ hc
  have hxy := (isChain_append.mp hc).2.1
  obtain ⟨hxz,hr⟩ := isChain_cons_cons.mp hxy
  have hzy := (isChain_cons_cons.mp hr).1
  have hd := hp.nodup_iff.mpr hn
  have hne : x ≠ y := by
    intro eq; subst y
    exact (nodup_cons.mp (nodup_append.mp hd).2.1).1 (by simp)
  obtain ⟨u,hu,hzu⟩ := uz
  have hzx := color hxz
  have hzy' := color hzy
  have hz' := color hzu
  rcases hport x (hp.mem_iff.mp (by simp)) y (hp.mem_iff.mp (by simp))
    (flip hxz) hzy hne with ⟨v,hv,hxv⟩ | ⟨v,hv,hyv⟩
  · have := color hxv
    exact carry (splice h₁ h₂ hc (ht v hv u hu (by omega)) hxv hzu) (hp.append_right _)
  · have := color hyv
    have he : l ++ x :: z :: y :: r = (l ++ [x]) ++ z :: y :: r := by simp
    rw [he] at hp h₁ h₂ hc
    exact carry (splice h₁ h₂ hc (ht u hu v hv (by omega)) hzu hyv) (hp.append_right _)

set_option maxHeartbeats 2200000 in
theorem glue (s k m : ℕ) (hk : 10 ≤ k) (hm : 10 ≤ m)
    (hl : Full (range' s k)) (hr : Full (range' (s+k) m)) :
    Full (range' s (k+m)) := by
  rw [← range'_append_1]
  have lr (x : ℕ) (h : s+k ≤ x+5) (h' : x < s+k) :
      ∃ v ∈ range' (s+k) m, Link x v :=
    ⟨x+5,mem_range'_1.mpr (by omega),by unfold Link; omega⟩
  have rl (x : ℕ) (h : s+k ≤ x) (h' : x < s+k+5) :
      ∃ v ∈ range' s k, Link x v :=
    ⟨x-5,mem_range'_1.mpr (by omega),by unfold Link; omega⟩
  have across {a b : ℕ} (ha : a ∈ range' s k) (hb : b ∈ range' (s+k) m)
      (hab : a%2 ≠ b%2) : Span (range' s k ++ range' (s+k) m) a b := by
    let x := if a%2 = (s+k-1)%2 then s+k-2 else s+k-1
    have hx : x%2 ≠ a%2 ∧ s ≤ x ∧ x < s+k ∧ s+k ≤ x+5 := by
      unfold x; split <;> omega
    obtain ⟨y,hy,hxy⟩ := lr x hx.2.2.2 hx.2.2.1
    have := color hxy
    exact bridge (hl _ ha x (mem_range'_1.mpr (by omega)) (by omega))
      (hr _ hy _ hb (by omega)) hxy
  intro a ha b hb hab
  rcases mem_append.mp ha with ha|ha <;> rcases mem_append.mp hb with hb|hb
  · obtain ⟨z,hz,hz',hza,hzb⟩ := three (s+k-3) a b
    refine tuck (hl _ ha _ hb hab) (nodup_range' 1) hr (mem_range'_1.mpr (by omega))
      hza hzb (lr z (by omega) (by omega)) ?_
    intro x hx y hy hzx hzy hne
    rw [mem_range'_1] at hx hy
    unfold Link at hzx hzy
    by_cases q : s+k ≤ x+5
    · exact .inl (lr x q hx.2)
    · exact .inr (lr y (by omega) hy.2)
  · exact across ha hb hab
  · exact turn (across hb ha hab.symm)
  · obtain ⟨z,hz,hz',hza,hzb⟩ := three (s+k) a b
    refine carry (tuck (hr _ ha _ hb hab) (nodup_range' 1) hl (mem_range'_1.mpr (by omega))
      hza hzb (rl z (by omega) (by omega)) ?_) perm_append_comm
    intro x hx y hy hzx hzy hne
    rw [mem_range'_1] at hx hy
    unfold Link at hzx hzy
    by_cases q : x < s+k+5
    · exact .inl (rl x hx.1 q)
    · exact .inr (rl y hy.1 (by omega))

theorem all (n : ℕ) (hn : 10 ≤ n) (he : n%2 = 0) : Full (range n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n < 20
    · exact small _ hn low he
    have a := ih (n-10) (by omega) (by omega) (by omega)
    have b := shift (n-10) (small 10 (by decide) (by decide) (by decide))
    rw [range_eq_range'] at a ⊢
    have h := glue 0 (n-10) 10 (by omega) (by decide) a (by simpa using b)
    rwa [Nat.sub_add_cancel hn] at h

end Skip

namespace Ladder
open List

/-- Only the forward implication of this primality test is used. -/
def solid (p : ℕ) : Bool :=
  1 < p && p < 400000000 &&
    Nat.gcd p ((min (if p ≤ 20000 then 144 else 20000) (p-1)).factorial) == 1

theorem isprime {p : ℕ} (h : solid p = true) : Nat.Prime p := by
  simp only [solid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, hu⟩, hg⟩ := h
  by_contra hn
  have hm := Nat.minFac_prime (n := p) (by omega)
  have h₂ := hm.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ min (if p ≤ 20000 then 144 else 20000) (p-1) := by
    apply le_min
    · split <;> by_contra! ha <;> nlinarith
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hm.pos hl))

def net (p g : ℕ) (x : ℕ) : List ℕ → Bool
  | [] => decide (p ≤ x)
  | y :: t => decide (y ≤ x+g) && solid y && net p g y t

theorem net_ok (p g x : ℕ) (l : List ℕ) (_hg : 0 < g)
    (hv : net p g x l = true) (k : ℕ) (hlo : x < k) (hhi : k ≤ p) :
    ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime := by
  induction l generalizing x with
  | nil => simp [net] at hv; omega
  | cons y t ih =>
    simp only [net, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases h : k ≤ y
    · exact ⟨y,h,by omega,isprime hv.1.2⟩
    · exact ih y hv.2 (by omega)

def Pattern (p : ℕ) := (p-4).Prime ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime

/-- The sum between endpoints of the upper interval is p.
There is an odd prime in each relevant length-g window. -/
def Covered (n : ℕ) : Prop :=
  ∃ p g r : ℕ, 13 ≤ g ∧ n + g < p ∧ p + g ≤ 2*n+1 ∧
    Pattern p ∧ r.Prime ∧ p ≤ r+g ∧ r < p-4 ∧
    ∀ k : ℕ, 3 ≤ k → k ≤ p → ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime

abbrev Row := ℕ × ℕ × ℕ × List ℕ

def audit : ℕ → List Row → Bool
  | a, [] => decide (301705526 ≤ a)
  | a, (p,g,r,l) :: rs =>
    decide (13 ≤ g ∧ p + g ≤ 2*a+1 ∧ p ≤ r+g ∧ r < p-4) &&
      (solid (p-4) && solid p && solid (p+2) && solid (p+6) && solid r) &&
      net p g 2 l && audit (p-g) rs

theorem result (a : ℕ) (rs : List Row) (h : audit a rs = true)
    {n : ℕ} (lo : a ≤ n) (hi : n < 301705526) : Covered n := by
  induction rs generalizing a with
  | nil => simp [audit] at h; omega
  | cons y rs ih =>
    obtain ⟨p,g,r,l⟩ := y
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg,ha,hr,hr'⟩,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩⟩,hn⟩,hv⟩ := h
    by_cases ht : n+g < p
    · exact ⟨p,g,r,hg,ht,by omega,⟨isprime h₁,isprime h₂,isprime h₃,isprime h₄⟩,
        isprime h₅,hr,hr',fun k hk hu => net_ok p g 2 l (by omega) hn k (by omega) hu⟩
    · exact ih (p-g) hv (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 98000000 in
theorem main {n : ℕ} (lo : 121 ≤ n) (hi : n < 301705526) : Covered n := by
  exact result 121 [
    (227,16,211,[3,7,23,37,53,67,83,97,113,127,137,151,167,181,197,211,223,227]),
    (311,46,293,[3,37,83,127,167,211,251,293,307,311]),
    (461,17,449,[3,7,23,37,53,67,83,97,113,127,137,151,167,181,197,211,223,239,251,263,277,293,307,317,331,337,353,367,383,397,409,419,433,449,457,461]),
    (857,26,839,[3,29,53,79,101,127,149,167,191,211,227,251,269,293,311,337,359,383,409,431,457,479,499,521,541,563,587,607,631,653,677,701,727,751,773,797,821,839,853,857]),
    (1301,260,1291,[3,263,521,773,1031,1291,1297,1301]),
    (1487,297,1481,[3,23,317,613,907,1187,1481,1483,1487]),
    (1997,384,1987,[3,73,457,839,1223,1607,1987,1993,1997]),
    (2687,537,2677,[3,23,557,1087,1607,2141,2677,2683,2687]),
    (3461,692,3449,[3,17,709,1399,2081,2767,3449,3457,3461]),
    (4517,903,4507,[3,11,911,1811,2707,3607,4507,4513,4517]),
    (5651,1130,5641,[3,23,1151,2267,3389,4513,5641,5647,5651]),
    (6827,1365,6803,[3,1361,2719,4079,5441,6803,6823,6827]),
    (8291,1658,8273,[3,1657,3313,4967,6619,8273,8287,8291]),
    (10457,2091,10433,[3,2087,4177,6263,8353,10433,10453,10457]),
    (13877,2775,13859,[3,17,2789,5557,8317,11087,13859,13873,13877]),
    (17387,3477,17377,[3,17,3491,6959,10427,13901,17377,17383,17387]),
    (23627,4194,23609,[3,2663,6857,11047,15227,19417,23609,23623,23627]),
    (31391,6278,31379,[3,23,6299,12569,18839,25111,31379,31387,31391]),
    (42461,7766,42451,[3,3631,11393,19157,26921,34687,42451,42457,42461]),
    (55817,11163,55807,[3,37,11197,22343,33487,44647,55807,55813,55817]),
    (60917,12183,60901,[3,17,12197,24371,36551,48731,60901,60913,60917]),
    (82007,15462,81973,[3,4691,20143,35603,51061,66523,81973,82003,82007]),
    (113021,20070,113011,[3,12689,32749,52807,72871,92941,113011,113017,113021]),
    (155381,30522,155371,[3,2767,33287,63809,94331,124853,155371,155377,155381]),
    (205421,41084,205399,[3,41081,82163,123239,164321,205399,205417,205421]),
    (276821,51854,276781,[3,17539,69379,121229,173081,224929,276781,276817,276821]),
    (381527,68408,381509,[3,39499,107897,176299,244703,313109,381509,381523,381527]),
    (526067,100172,526051,[3,25229,125399,225569,325709,425879,526051,526063,526067]),
    (713351,138440,713329,[3,21179,159617,298043,436477,574907,713329,713347,713351]),
    (961067,188756,961033,[3,17291,206033,394787,583523,772279,961033,961063,961067]),
    (1307081,237542,1307069,[3,119389,356927,594467,832003,1069543,1307069,1307077,1307081]),
    (1815347,323732,1815337,[3,196727,520451,844183,1167899,1491629,1815337,1815343,1815347]),
    (2535101,448130,2535089,[3,294499,742619,1190743,1638869,2086969,2535089,2535097,2535101]),
    (3535241,638702,3535193,[3,341729,980417,1619113,2257799,2896501,3535193,3535237,3535241]),
    (4922627,870452,4922581,[3,570403,1440847,2311289,3181727,4052173,4922581,4922623,4922627]),
    (6886967,1217384,6886937,[3,800053,2017427,3234809,4452187,5669561,6886937,6886963,6886967]),
    (9627467,1711700,9627461,[3,1069031,2780719,4492399,6204097,7915777,9627461,9627463,9627467]),
    (13455731,2375804,13455719,[3,1576717,3952519,6328319,8704117,11079917,13455719,13455727,13455731]),
    (18820661,3339194,18820651,[3,2124769,5463961,8803097,12142283,15481463,18820651,18820657,18820661]),
    (26313191,4649744,26313167,[3,3064531,7714249,12363991,17013727,21663427,26313167,26313187,26313191]),
    (36825707,6501188,36825647,[3,4319729,10820917,17322101,23823287,30324467,36825647,36825703,36825707]),
    (51549857,9099182,51549787,[3,6053933,15153107,24252287,33351457,42450607,51549787,51549853,51549857]),
    (72163541,12737810,72163529,[3,8474621,21212423,33950227,46688003,59425753,72163529,72163537,72163541]),
    (101015357,17836106,101015351,[3,11834881,29670983,47507063,65343169,83179259,101015351,101015353,101015357]),
    (141390941,24967562,141390929,[3,16553197,41520751,66488299,91455853,116423387,141390929,141390937,141390941]),
    (197917457,34929302,197917439,[3,23271007,58200251,93129539,128058839,162988141,197917439,197917453,197917457]),
    (277077191,48899120,277077181,[3,32581699,81480793,130379867,179278987,228178099,277077181,277077187,277077191]),
    (387897611,68458532,387897589,[3,45604987,114063503,182522033,250980547,319439059,387897589,387897607,387897611])] (by decide +kernel) lo hi

end Ladder

namespace Strips
open List OddPrimePaths

/-- The even positions climb from m+1, the odd positions descend from n. -/
def label (m n i : ℕ) : ℕ := if i%2 = 0 then m+1+i else n+1-i

theorem mapped {m n : ℕ} (hm : m ≤ n) (even : m%2 = n%2) :
    ((range (n-m)).map (label m n)).Perm (range' (m+1) (n-m)) := by
  have hs : range' (m+1) (n-m) ⊆ (range (n-m)).map (label m n) := by
    intro x hx
    rw [mem_range'_1] at hx
    by_cases h : (x-(m+1))%2 = 0
    · exact mem_map.mpr ⟨x-(m+1), mem_range.mpr (by omega), by unfold label; split <;> omega⟩
    · exact mem_map.mpr ⟨n+1-x, mem_range.mpr (by omega), by unfold label; split <;> omega⟩
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp)).symm

theorem link_of_sum {x y : ℕ} (hxy : 2 < x+y) (hp : (x+y).Prime) : Link x y := by
  have := hp.eq_two_or_odd
  exact ⟨by omega,hp⟩

set_option maxHeartbeats 1500000 in
theorem hit {m n p : ℕ} (hm : 10 ≤ m) (he : m%2 = n%2) (hp : p = m+n+1)
    (P : Ladder.Pattern p) {x y : ℕ} (hx : x < n-m) (hy : y < n-m)
    (hl : Skip.Link x y) : Link (label m n x) (label m n y) := by
  obtain ⟨a,b,c,d⟩ := P
  have hs : label m n x + label m n y = p-4 ∨ label m n x + label m n y = p ∨
      label m n x + label m n y = p+2 ∨ label m n x + label m n y = p+6 := by
    unfold Skip.Link at hl
    unfold label
    split_ifs <;> omega
  apply link_of_sum (by omega)
  rcases hs with e|e|e|e <;> rw [e] <;> assumption

theorem strip {m n p : ℕ} (hm : 10 ≤ m) (hn : m+10 ≤ n) (he : m%2 = n%2)
    (hp : p = m+n+1) (P : Ladder.Pattern p) : Full (range' (m+1) (n-m)) := by
  have hperm := mapped (m := m) (n := n) (by omega) he
  have hc (i : ℕ) (h : i ∈ range (n-m)) : (label m n i)%2 = (m+1+i)%2 := by
    rw [mem_range] at h
    unfold label
    split <;> omega
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro a
    by_cases h : a%2 = (m+1)%2
    · exact ⟨m+2,mem_range'_1.mpr (by omega), by omega⟩
    · exact ⟨m+1,mem_range'_1.mpr (by omega), h⟩
  · intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr ha)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr hb)
    rw [hc i hi,hc j hj] at hab
    obtain ⟨l,hl,h₁,h₂,hpath⟩ := Skip.all _ (by omega) (by omega) i hi j hj (by omega)
    refine ⟨_,(hl.map (label m n)).trans hperm,by simp [h₁],by simp [h₂],?_⟩
    rw [isChain_map, isChain_iff_getElem]
    intro a h
    exact hit hm he hp P (mem_range.mp (hl.subset (getElem_mem ..)))
      (mem_range.mp (hl.subset (getElem_mem ..))) (isChain_iff_getElem.mp hpath a h)

end Strips

namespace Strips
open List OddPrimePaths

theorem touches {s t : List ℕ} (hs : 2 ≤ s.length)
    (h : ∀ x ∈ s, ∃ y ∈ t, Link x y) : Touches s t := by
  refine ⟨fun x => decide (x ∈ s), ?_, fun x hx => h x (of_decide_eq_true hx)⟩
  rw [countP_eq_length.mpr (fun a ha => decide_eq_true ha)]
  omega

/-- Odd order with both endpoints in the strip. Run a path from a to c.
Break immediately before b, go through the odd core, then traverse the
remaining tail backwards. Only c needs two available neighbors. -/
theorem inside {s t : List ℕ} {c : ℕ} (hs : Rich s) (ht : Full t)
    (hc : c ∈ t) (hce : c%2 = 0)
    (choose : ∀ d : ℕ, ∃ z ∈ s, z ≠ d ∧ Link c z)
    (back : ∀ x ∈ t, ∃ y ∈ s, Link x y)
    (a : ℕ) (ha : a ∈ t) (b : ℕ) (hb : b ∈ t)
    (oa : a%2 = 1) (ob : b%2 = 1) (hne : a ≠ b) : Span (s ++ t) a b := by
  obtain ⟨p,hp,h₁,h₂,hpath⟩ := ht.2.2 _ ha _ hc (by omega)
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hp.mem_iff.mpr hb)
  obtain ⟨x,hx⟩ : ∃ x, l.getLast? = some x := by
    cases e : l.getLast? with
    | none =>
      have := getLast?_eq_none_iff.mp e
      simp [this, hne.symm] at h₁
    | some x => exact ⟨x,rfl⟩
  obtain ⟨l,rfl⟩ := getLast?_eq_some_iff.mp hx
  have hx' : x ∈ t := hp.mem_iff.mp (by simp)
  obtain ⟨y,hy,e⟩ := back x hx'
  obtain ⟨z,hz,hzy,e'⟩ := choose y
  obtain ⟨hl,hr,edge⟩ := isChain_append.mp hpath
  have hxb : Link x b := edge _ (by simp) _ (by simp)
  have oxy := e.1
  have ocz := e'.1
  have oxb := hxb.1
  have old := hs _ hy _ hz (by omega) (by omega) hzy.symm
  have left : Span (l ++ [x]) a x := by
    rw [head?_append_of_ne_nil _ (by simp)] at h₁
    exact ⟨_,Perm.refl _,h₁,by simp,hl⟩
  have right : Span (b :: r) b c := by
    rw [getLast?_append_of_ne_nil _ (by simp)] at h₂
    exact ⟨_,Perm.refl _,rfl,h₂,hr⟩
  apply carry (bridge (bridge left old e) (turn right) (flip e'))
  apply Perm.trans (perm_append_comm.append_right (b::r))
  rw [append_assoc]
  exact hp.append_left _

def Ready (n : ℕ) := (Even n → Full (range' 1 n)) ∧ (Odd n → Rich (range' 1 n))

set_option maxHeartbeats 1600000 in
theorem step {n : ℕ} (h : Ladder.Covered n) (ih : ∀ m < n, 13 ≤ m → Ready m) :
    Ready n := by
  obtain ⟨p,g,r,hg,hlo,hhi,P,hr,hr',hlt,window⟩ := h
  let m := p-1-n
  have hp : p = m+n+1 := by unfold m; omega
  have hm : g ≤ m := by omega
  have hn : m+g ≤ n := by omega
  have ho := P.2.1.eq_two_or_odd
  have he : m%2 = n%2 := by omega
  have core := ih m (by omega) (by omega)
  let s := range' 1 m
  let t := range' (m+1) (n-m)
  have stripFull : Full t := strip (by omega) (by omega) he hp P
  have cover : s ++ t = range' 1 n := by
    unfold s t
    rw [add_comm m 1, range'_append_1, Nat.add_sub_of_le (by omega : m ≤ n)]
  have outward (x : ℕ) (hx : x ∈ s) : ∃ y ∈ t, Link x y := by
    rw [mem_range'_1] at hx
    obtain ⟨q,hq,hq',prime⟩ := window (x+m+1) (by omega) (by omega)
    exact ⟨q-x,mem_range'_1.mpr (by omega),link_of_sum (by omega)
      (by rwa [Nat.add_sub_of_le (by omega : x ≤ q)])⟩
  have inward (x : ℕ) (hx : x ∈ t) : ∃ y ∈ s, Link x y := by
    rw [mem_range'_1] at hx
    obtain ⟨q,hq,hq',prime⟩ := window (x+1) (by omega) (by omega)
    exact ⟨q-x,mem_range'_1.mpr (by omega),link_of_sum (by omega)
      (by rwa [Nat.add_sub_of_le (by omega : x ≤ q)])⟩
  have st : Touches s t := touches (by simp [s]; omega) outward
  have ts : Touches t s := touches (by simp [t]; omega) inward
  unfold Ready
  rw [← cover]
  constructor
  · intro ev
    have ev' := Nat.even_iff.mp ev
    exact join_blocks (core.1 (Nat.even_iff.mpr (by omega))) stripFull st ts
  · intro odd
    have odd' := Nat.odd_iff.mp odd
    have hs : Rich s := core.2 (Nat.odd_iff.mpr (by omega))
    have choose (d : ℕ) : ∃ z ∈ s, z ≠ d ∧ Link (n-1) z := by
      by_cases eq : d = m-2
      · refine ⟨r-(n-1),mem_range'_1.mpr (by omega),by omega,link_of_sum (by omega) ?_⟩
        rwa [Nat.add_sub_of_le (by omega : n-1 ≤ r)]
      · refine ⟨m-2,mem_range'_1.mpr (by omega),Ne.symm eq,link_of_sum (by omega) ?_⟩
        rw [show n-1+(m-2) = p-4 by omega]
        exact P.1
    have pt : Ports s t := by
      intro a
      obtain ⟨z,hz,hne,hz'⟩ := choose a
      have zpar := hz'.1
      exact ⟨z,hz,n-1,mem_range'_1.mpr (by omega),by omega,hne.symm,flip hz'⟩
    have both := inside hs stripFull (mem_range'_1.mpr (by omega) : n-1 ∈ t)
      (by omega) choose inward
    intro a ha b hb ea eb hne
    exact carry (join_odd hs stripFull st pt both a (perm_append_comm.mem_iff.mp ha)
      b (perm_append_comm.mem_iff.mp hb) ea eb hne) perm_append_comm

end Strips

namespace Strips
open List OddPrimePaths OMA.S_mo_450427

theorem interval {n : ℕ} (lo : 13 ≤ n) (hi : n < 301705526) : Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 120
    · exact ⟨fun h => PrimePaths.all_orders hs (by omega) h,fun h => all_orders hs lo h⟩
    · exact step (Ladder.main (by omega) hi) (fun m hm h => ih m hm h (by omega))

theorem answer {n a b : ℕ} (h : Ready n)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a < b)
    (had : Admissible n a b) : HasPrimeSumPath n a b := by
  rcases had.1 with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩
  · exact use_rich (h.2 h₁) ha hb h₂ h₃ hab.ne
  · rw [Finset.mem_Icc] at ha hb
    simp only [Nat.odd_iff,Nat.even_iff] at h₂
    obtain ⟨p,hp,hf,hl,hc⟩ := (h.1 h₁).2.2 a (mem_range'_1.mpr (by omega))
      b (mem_range'_1.mpr (by omega)) (by omega)
    exact ⟨p,hp,hf,hl,hc.imp fun _ _ e => e.2⟩

end Strips
end

section
namespace BigRungs
open List


private def ladd (a m : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
    (fun _ f e => ((f (e / 16)) ^ 16 * a ^ (e % 16)) % m) k

private theorem ladd_spec (a m k e : ℕ) (he : e < 16^k) :
    ladd a m k e = a ^ e % m := by
  induction k generalizing e with
  | zero =>
    simp only [pow_zero] at he
    have : e = 0 := by omega
    rw [this, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ] at he
    have d : e / 16 < 16^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr he
    change (ladd a m k (e/16) ^ 16 * a ^ (e%16)) % m = _
    rw [ih _ d]
    have hm : a^(e/16)%m ≡ a^(e/16) [MOD m] := Nat.mod_mod _ _
    have ht := (hm.pow 16).mul_right (a^(e%16))
    unfold Nat.ModEq at ht
    rw [ht, ← pow_mul, ← pow_add, mul_comm (e/16), Nat.div_add_mod]

private def mpow (a m e : ℕ) : ℕ := ladd a m (e.log2 / 4 + 1) e
private theorem mpow_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    mpow a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  have he : e < 16^(e.log2 / 4 + 1) := by
    calc
      _ < 2^(e.log2+1) := Nat.lt_log2_self
      _ ≤ 2^(4*(e.log2 / 4+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; rfl
  rw [mpow, ladd_spec _ _ _ _ he, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private def luc (g : ℕ) (ps : List ℕ) : Bool :=
  let n := ps.prod
  0 < n && mpow g (n+1) n == 1 &&
    ps.all (fun p => mpow g (n+1) (n/p) != 1)

def Good (ps : List ℕ) : Prop := ∀ p ∈ ps, Nat.Prime p

private theorem luc_ok (g : ℕ) (ps : List ℕ) (hp : Good ps) (h : luc g ps = true) :
    Nat.Prime (ps.prod+1) := by
  simp only [luc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hp0, h1⟩, h2⟩ := h
  have hp1 : 1 < ps.prod+1 := by omega
  apply lucas_primality (ps.prod+1) (g : ZMod (ps.prod+1)) ((mpow_eq_one_iff hp1).mp h1)
  intro q hq hd
  rw [Nat.add_sub_cancel] at hd ⊢
  have hqmem := mem_list_primes_of_dvd_prod hq.prime (fun r hr => (hp r hr).prime) hd
  exact fun heq => h2 q hqmem ((mpow_eq_one_iff hp1).mpr heq)

private def smallTest (p : ℕ) : Bool :=
  1 < p && p ≤ 65536 && Nat.gcd p (min 256 (p-1)).factorial == 1

private theorem small_ok {p : ℕ} (h : smallTest p = true) : p.Prime := by
  simp only [smallTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, hu⟩, hg⟩ := h
  by_contra hn
  have hm := Nat.minFac_prime (n := p) (by omega)
  have h2 := hm.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ min 256 (p-1) := by
    apply le_min
    · by_contra! ha; nlinarith
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hm.pos hl))

private def push (b : ℕ) (ps : List ℕ) : List ℕ :=
  if b < 60000 then
    if smallTest b then b :: ps else []
  else
    let n := (b-60000) / 128
    let top := ps.take n
    if luc ((b-60000)%128) top then (top.prod+1) :: ps.drop n else []

private theorem good_push (b : ℕ) (ps : List ℕ) (hp : Good ps) : Good (push b ps) := by
  have h0 : Good [] := by simp [Good]
  unfold push
  split
  · split
    · exact List.forall_mem_cons.mpr ⟨small_ok (by assumption), hp⟩
    · exact h0
  · dsimp only
    split
    · exact List.forall_mem_cons.mpr ⟨luc_ok ((b-60000)%128) _ (fun r hr => hp r (List.mem_of_mem_take hr))
        (by assumption), fun p h => hp p (List.mem_of_mem_drop h)⟩
    · exact h0

def stack (data len : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i ps => push ((data >>> (16*i)) % 65536) ps) len

theorem good_stack (data len : ℕ) : Good (stack data len) := by
  induction len with
  | zero => exact fun p h => False.elim (List.not_mem_nil h)
  | succ i ih => exact good_push _ _ ih


private def valid : ℕ → ℕ → ℕ → List ℕ → Bool
  | p, _, x, [] => decide (p ≤ x)
  | p, g, x, y :: t => decide (y ≤ x+g) && valid p g y t

private theorem valid_ok (p g x : ℕ) (l : List ℕ)
    (hp : Good l) (hv : valid p g x l = true) (k : ℕ) (hlo : x < k) (hhi : k ≤ p) :
    ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime := by
  induction l generalizing x with
  | nil => simp [valid] at hv; omega
  | cons y t ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases h : k ≤ y
    · exact ⟨y,h,by omega,hp _ (by simp)⟩
    · exact ih y (fun q hq => hp q (mem_cons_of_mem _ hq)) hv.2 (by omega)

private abbrev Record := ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ

private def check (z : ℕ) : ℕ → List Record → Bool
  | a, [] => decide (z ≤ a)
  | a, (p,g,r,l,len,data) :: rs =>
    decide (13 ≤ g ∧ p+g ≤ 2*a+1 ∧ p ≤ r+g ∧ r < p-4) &&
    (stack data len == ((p-4) :: p :: (p+2) :: (p+6) :: r :: l)) &&
    valid p g 2 l && check z (p-g) rs

private theorem checked (a z : ℕ) (rs : List Record) (h : check z a rs = true)
    {n : ℕ} (lo : a ≤ n) (hi : n < z) : Ladder.Covered n := by
  induction rs generalizing a with
  | nil => simp [check] at h; omega
  | cons y rs ih =>
    obtain ⟨p,g,r,l,len,data⟩ := y
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hg,ha,hr,hr'⟩,hs⟩,hn⟩,hv⟩ := h
    by_cases ht : n+g < p
    · have ok := good_stack data len
      rw [hs] at ok
      simp only [Good, List.forall_mem_cons] at ok
      obtain ⟨h₁,h₂,h₃,h₄,h₅,hl⟩ := ok
      exact ⟨p,g,r,hg,ht,by omega,⟨h₁,h₂,h₃,h₄⟩,h₅,hr,hr',
        fun k hk hu => valid_ok p g 2 l hl hn k (by omega) hu⟩
    · exact ih (p-g) hv (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group0 {n : ℕ} (ha : 301705526 ≤ n) (hz : n < 2473273439) : Ladder.Covered n := by
  exact checked 301705526 2473273439 [
    (515916341,87494712,428421659,[3,84869887,169739797,254609681,339479573,424349447,509219329,515916341],146,0xee6500020002000200020003000d006b1e2fece20002000200050011eeeb000200020002000300030003000500050119ec63000200030003ece2000200030007000beb710002792bebe20002000bed6300020003000300030007eb710002792bec66000200070011ede200020003000300030005003b00710003ebe500020003ec62000200020005ece30002000200020002acabec62000200020003ec6300020003001debe2000200024f63ee6300020002000200020005000d00113841ec62000200020071ed630002000200050011002f002febe50002017fed66000200020003000500070527efe70002000200020002000200020002000200020003ebe2000200171c27ece20002000200050011eeeb000200020002000300030003000500050119),
    (732600287,124242972,608357357,[3,120515719,241031407,361547099,482062781,602578469,723094159,732600287],126,0xec6500020003049debe500020003434fec650002000b003bebe5000200291ae3f0f100020002000200020002000300030003000300030007002b0139ebe200020002efe5000200020002000300030003000300030007002b0139ebe200020002ec62000200030013ed62000200020007001d001f00350003ebe300020003ee63000200020002000200020002009d07cfed63000200030007000b001177e1ec620002000b0067eee5000200020002000200020002000300030115ec62000200020005ebe20002043f2b4fec62000200020d8ba9bbece600020003001f0035ed630002000300030005000500a3ec650002000b003bebe5000200291ae3),
    (1040265431,176449200,863816263,[3,171155729,342311477,513467209,684622933,855778663,1026934387,1040265431],142,0xebe200020003ebe200020005ed620002000200030011002508f9ec670002000505abebe2000200024603ed6500020002000200030003ece2000200050011002508f9ed620002000200070017008b2d65ebe600020003edea000200020002000200020003eee30002000200020002000200050007000d00670003ed6300020002000200020011ef6300020002000200020002000200020002000204cded6200020002000d001d002b149feded000200020002000300030003eb620002ece200020002000500430377ece20002000200030007efe300020002000200020002000200020002000d001f004fece30002000300030003ed65000200020002000300971115ec620002000314717fc3ec670002000505abebe2000200024603),
    (1477115597,250516866,1226598799,[3,243001373,486002801,729004193,972005561,1215006959,1458008333,1477115597],116,0xed6a000200020002000301b7ece200020002000300070685ec6200020002000bece300020002000201672da9ec63000200030007ec62000200130059289feb620002ede30002000200020005000500ef3c5bece60002000300a301390fa70003ebe200020002ec65000200030003ece20002000300030061078dee630002000200020002000500050011ec6700020005000703fdee650002000200020002000200070025ec670002000d001100c7ed63000200020002000512fd1387ec6b0002000b16db24dfed6300020002000b001102cf0a97ec6200020002000bece300020002000201672da9),
    (2097476597,355720866,1741755781,[3,345049247,690098489,1035147769,1380197023,1725246277,2070295519,2097476597],97,0xede5000200020002000200030011ed710002000200030003000b195bec62000200022acdbaf1ece30002000300070e2135efec620002000d02b3ec6200020007001f010ded6700020002000300030005ece2000200020005000d91610003ec6500020049022d1093ec63000200020002ec6b0002000501e74531ed6700020002000200030c253631ece3000200030029006dc911ece2000200020003000dec6b0002000501850b1bec63000200030013ebe5000200e9983bec62000200022acdbaf1),
    (2978392451,505119012,2473273469,[3,489965453,979930921,1469896399,1959861877,2449827343,2939792809,2978392451],123,0xece300020003000302a5ec620002000300051fd3ece2000200050005000bec630002000300179949eeee000200020003000700110017001d0035003bee63000200020002000d000d001f00b3018dece200020002001d067f32150003ebe200020002ece300020003000700e930e5edf600020002000200030005042d1dd7ece30002000300030011ec63000200030007ebe6000200052caded660002000200030007001dede60002000200030005000b00170035ee63000200030003000300030003002fede300020003000500050005000b000ded6b000200020002000309f7bb91ece2000200050005000bec630002000300179949)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group1 {n : ℕ} (ha : 2473273439 ≤ n) (hz : n < 20275398167) : Ladder.Covered n := by
  exact checked 2473273439 20275398167 [
    (4229224667,717322212,3511902491,[3,695802551,1391605123,2087407709,2783210273,3479012899,4174815461,4229224667],135,0xedeb00020003000d000d001f00530655ec620002002b003bede20002000200030003000d000d0089ed6200020002000300030013ebe200020002edf10002000200020003000300070bfbee6300020002000200020002003d03130ac1ebe200020005ed6d00020002000200030abd14cb0003eceb0002000500050035ece5000200030003001d01f7ebe300020003ebe20002000becee00020003000700670985ebe200020002ece300020003001d03b30c5fee6300020002000200020002001d03b30c5fece2000200030013001debe200020002ec620002000300a3010dece70002000200050011ed6a0002000200030007007f047fec620002002b003bede20002000200030003000d000d0089),
    (6005349797,1018455114,4986894719,[3,987901489,1975802987,2963704481,3951605941,4939507451,5927408911,6005349797],153,0xef650002000200020002000200030003000d04cf0517ec62000200020053ebe20002001dece6000200020003000321d7ed6600020003000700130013ec630002000300fb0107ebe2000200bfece30002000300050007ece2000200020005001300c5ec670002000d02c5ebe50002001716f90003eef100020002000200020003000300030007ebe5000200132195eb620002ec62000200020445edeb000200020002000300050007010deee3000200020002000200020005000b002b98f9ed6600020002000300050013eee7000200020002000200030005000b000d0065ecea000200050005001febe600020007ec6200020007004700e5ed6600020003000300050013eee7000200020002000200030005000b000d0065ec62000200020053ebe20002001dece6000200020003000321d7),
    (8527575101,1446214266,7081360889,[3,1402827883,2805655747,4208483593,5611311451,7014139309,8416967147,8527575101],125,0xede500020002000200030003002fede300020002000200020002000b1bf7ede20002000200050005000b002bebe50002006d033bec6300020003058fece300020003000b00250199ec620002001d006dee6a000200020002000300070007001f0025ede300020002000200070017009590230003ec62000200030653ec6200020002004f01c9ec62000200030199ebe20002000dabc5edeb000200020002000300030067ede600020003000300030003001f0071eee2000200030003000300030005000500f11675ede20002000200030003000b0bcb16ebece200020007002b04a32e03ede20002000200050005000b002bebe50002006d033b),
    (12109029347,2053692324,10055337067,[3,1992081583,3984163147,5976244709,7968326291,9960407851,11952489443,12109029347],113,0xec6d000200030355edf300020002000200020003000b1181ebe200020013ec620002004f006d4847ed66000200020003000d0011ebe70002002bcf65ede30002000200020007000715491625ece30002000300031b4feb6200029c110003ec67000200030003ec6b0002000b000bebe70002006b0859ede200020003000300030011013d357bece20002000200073091430fece2000200050025011bec6700020003000b0481ece30002000300050005ebeb000200c7ed630002000200020005002b0061ed62000200170017002f009d05fbebe200020013ec620002004f006d4847),
    (17194592117,2916081930,14278510237,[3,2828599489,5657198969,8485798469,11314397987,14142997481,16971596953,17194592117],136,0xed6b00020002000200020003ece200020002000d0011eb620002ece200020002002500250025ed6200020002000d007101fd1675ece300020003000b1445c41fec620002001f0025ec650002000d00133b45ec62000200020003ee6200020002000300030003000b001f7e350003f07d000200020002000200020002000300030003000b000d2cb7ec63000200020002ed6e000200050007000702690923ece20002000200070013ed67000200020003000b0095032beb620002ee630002000200020002002f005300e90185ee630002000200020005002f005300e90185ed65000200020002000302bdebe200020002ee6b00020002000200020002000300250047ed6200020002000d007101fd1675),
    (24416209271,4140811104,20275398233,[3,4016586793,8033173567,12049760369,16066347173,20082933971,24099520759,24416209271],121,0xebe300020003edec000200030005002b0049004f0223ec6b000200050059ec650002001d014b0595ee6500020002000200030007000d06c51933ece20002000200250b15e327ed6300020002000200250cb952270003ece50002000200020003ec650002001d0035d4abece500020003000b0e2f82f1ed63000200020002000210e7eeeb000200020002000200020003000700070025ebe200020002ece50002000200020003ec650002001d0035d4abece200020005000b01a3ece5000200020003000b0ce5ebe300020003ece50002000200020003ec650002001d0035d4abec6b000200050059ec650002001d014b0595)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group2 {n : ℕ} (ha : 20275398167 ≤ n) (hz : n < 166224785219) : Ladder.Covered n := by
  exact checked 20275398167 166224785219 [
    (34670897351,5879898984,28790998409,[3,5703502031,11407004071,17110506089,22814008117,28517510141,34221012169,34670897351],155,0xec6300020003006bee6500020002000200020002000300118143ecfd0002000500050011ece70002000300050011eb6200029c35eee5000200020002000300030007000d003bed67000200020002000300250065ec620002000200b3ef6300020002000200020002000200020005001d0a31ece3000200020002457dece2000200020003001702dd0003eced00020005006100a38ce9ed670002000300050007000bed6700020002000200020003ec62000200020003217dede3000200020002000d00130a610cbbece5000200020003002feef3000200020002000200020002000300077591ece20002000200050007ede2000200020005000500050007e357ed6d00020002000200030007ede2000200020005000500050007e357ecfd0002000500050011ece70002000300050011eb6200029c35),
    (49232583161,8349413574,40883169623,[3,8098931173,16197862357,24296793527,32395724701,40494655871,48593587039,49232583161],155,0xed6200020002000300b30e871813ece30002000200020005ed63000200030007001d00e910f1ede5000200030003000300070017ebe50002000beefd0002000200020003000300050005000b000dec650002000d3383ed650002000200020003001f00c1ebe500020017ece20002000200030011ede600020002000200020007000715b50003ed6500020002000300110053edeb00020002000200020003000507c9ede200020002000300030003000dede2000200030003000300070017052febe5000207cfece300020002000b003b0925edea00020002000300050005035bec6b00020005000d03c7ec6d0002000564f1ec620002000b001101a3ebe300020003ed6500020002000300110053edeb00020002000200020003000507c9ece30002000200020005ed63000200030007001d00e910f1),
    (69910133981,11856205194,58053928837,[3,11500519081,23001038129,34501557173,46002076223,57502595263,69003114311,69910133981],134,0xede5000200020002000300030071ece7000200030005002b1a05ec62000200020005ec62000200250371d171ec6600020003000ded67000200020002000302c5cdc1ec6500020007000bef6a00020002000300030003000300030013002f020bece50002000200030107ece2000200020005001f73e50003ee6b000200020002000300050025013d1febed6300020002000200020017ece2000200020005001fec620002000500110251ece200020002001d06cdebe200020002a6d5ec650002006b1ae379ffec65000200030007ece20002000500130061ec63000200030003101fec7100020005000dede200020003000700070007000b5b97ec62000200020005ec62000200250371d171),
    (99272207261,16835650314,82436556977,[3,16330580837,32661161699,48991742551,65322323383,81652904189,97983484993,99272207261],151,0xed650002000200020003003bec62000200050011ebe200020002ebea00020003431fed6200020002000501010b5719fdebe300020003ec6200020002003bec62000200050011ebe200020002ebea00020003431fece200020013006b02ab8ba3ed630002000200020002002beee5000200020002000200020003001d00c100df0003ec6200020002048bebe20002000dece30002000200020007096bec620002000b002fed620002000200130025002f00efeee30002000300030005000500250029002b0685ec6600020003001febe50002000debf700020005ed63000200030005000500050709ec6200020002ebe20002000517f5ec620002000200072e6feee500020002000200020002000200030003ed63000200020002003b017f03aded6200020002000501010b5719fd),
    (140966511401,23906602494,117059908943,[3,23189404439,46378808863,69568213313,92757617737,115947022159,139136426633,140966511401],153,0xed62000200020003008b06a1c289ee6600020002000200050005000b000dece200020003000d001d0883ebe200020003ec650002008b06a1c289ece50002000700130089ece3000200030007001f0b9bebe500020a81ebe700020013ef6300020002000200020002000200020005000500b30003eced00020011004302813e09ece500020003003d022dee630002000200050005000500050007000dee63000200020002000200020002000dedeb0002000200020003000501a3067fede5000200020002000300070059ece200020002000b011501fdede300020003000300030003000bec62000200020003ebe20002007f5363ed6300020002000200070167ef65000200020002000200020002000200030043010dee6600020002000200050005000b000dece200020003000d001d0883),
    (200172301517,33947516298,166224785261,[3,32929090829,65858181647,98787272473,131716363283,164645454163,197574545009,200172301517],139,0xee650002000200020003001700a700c12bf3ed6200020002000b00830b9b2da9ec63000200030007eb620002ed62000200020007002f01cf0f47ebe200020011ede7000200020002000300030003ef630002000200020002000200020002000200111877ed67000200020005006118f534630003ec62000200020049ebe200020003ebe500020013ed6300020002000200020013065bec65000200171fe7ec65000200030003260bee65000200020002000300030007009dede30002000200020002000200024c33ed620002000700590083019907b5ed6b000200030007003b0269ebe5000200170925ed63000200020002000201f7ee63000200020002000200050013001f0209ed6200020002000b00830b9b2da9)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group3 {n : ℕ} (ha : 166224785219 ≤ n) (hz : n < 1362777872843) : Ladder.Covered n := by
  exact checked 166224785219 1362777872843 [
    (284244247877,48205322562,236038925557,[3,46759162897,93518325809,140277488713,187036651661,233795814547,280554977447,284244247877],197,0xefe5000200020002000200020002000300030003000dec6200020003000bece2000200020007002900a7ec62000200020067ebe300020003ee650002000200020002000200020003ebe2000200251f9dec6300020003002bede20002000300050011001d00a301c9ece200020007000706d3ebe500020007ec620002000200170509ede2000200020003000300030007f0eb00020002000200020002000200020003000300050005002501250003eee700020002000200020003000300030003ede3000200020002000200050005ec630002000300031393ece30002000200020002ed6200020003000300030003ede3000200020002000200050005ec630002000300031393ece50002000200020003ed6200020003000300030003ede3000200020002000200050005ec630002000300031393ede70002000200050011003b0119819dede20002000300070007014b02e30cb3ec650002002512fdebe20002010f059fec62000200020067ebe300020003ee650002000200020002000200020003ebe2000200251f9d),
    (403626527747,68451322884,335175204911,[3,66397783237,132795566471,199193349673,265591132897,331988916109,398386699331,403626527747],174,0xec63000200030011ede200020002000300050007080f11d7ebe20002000dece20002000200050397eb620002ec6200020002004705cfed620002000200030003002bed6200020003000500050017ed710002000200020003002f0043ed65000200020002000705e7ed6700020002000200020003ece300020002000200021843ed75000200050007000d0035ece2000200020007001333070003ece50002000200030053ee7100020002000200030003000501190293ed6e00020005000700110011eeeb000200020002000200020002000300b300bfee6700020002000200030003002f0089ebe200020011315deeea000200020002000200020003002f0089ebe200020011315dece20002000200030167ed670002000500050007000d4229ec62000200050025ed6b0002000200020003017bec620002000200650125ebe20002000dece20002000200050397eb620002ec6200020002004705cf),
    (573149577437,97200832290,475948745203,[3,94284807341,188569614689,282854422013,377139229361,471424036687,565708844011,573149577437],148,0xede50002000200020003003d0d87ed66000200050005000700110013ed6200020002006d01fd0611067fece3000200030003ece3000200030005000501b1ef66000200020002000200020002000200020005017fece20002000d000d0011ed6700020002000200030003ec650002000300172737ede3000200030007000700130233ec6200020003000b08f50003ece20002000200055f3bec6200020002001d0683ef63000200020002000200020007000d0065016f06d3ebe200020002ed650002000300030003026bec650002000700075453ede6000200020002000200055f3bec6200020002001d0683ece300020003090509353865ecea00020003000501f7ec62000200020017ede300020002000200020002000218dfed6200020002006d01fd0611067f),
    (813872321411,138025168884,675847152599,[3,133884413857,267768827681,401653241543,535537655371,669422069213,803306483051,813872321411],166,0xece30002000300038509ebe700020005eceb000200030007001d006debe700020005ece60002000200030005eee200020002000700070007000b001100110137ede20002000200030011001f0071ed6200020002000500050007065bede30002000200020007000b04b1ede200020002000300050005001300c1ebeb0002003debf700020071ec62000200030007ed660002000200030005004700890003efe5000200020002000200020003000300170065012502abee660002000200020002000200052273ebe5000200ef018dece7000200070097013dec630002000300bf020bedea000200030003000500bf02e3a4aded6300020002000d001d0089ebe300020003ed6300020002000200050017024bed660002000500050029103fec63000200030029017febe700020005ece60002000200030005eee200020002000700070007000b001100110137),
    (1155698518697,195995786358,959702732437,[3,190115912821,380231825629,570347738423,760463651219,950579564009,1140695476783,1155698518697],179,0xec62000200020003ed62000200030003000502bded6b0002000200020003000531b1ed63000200020002024b04cfeeeb000200020002000200030005000700070011ece300020003000314b7eb620002ece3000200020017001d08dded6b00020007000d001104ebebe50002000d2c93ede5000200020003000700110137ece300020003002f004f00610003ed6a0002000200030005008bece30002000200020029ee63000200030003000300030003000b000dece2000200020003002bece300020003006d006d2861ece500020007000b0011ebe700020167ed6a0002000200030005000d0185ec6200020011ed6500020002000200030007061feeeb00020002000200020002000300030005003bece300020002000203f5ee6500020002000200030003000b001d13f3ec630002000302b3ee6300020003000300030003001700290709ed63000200020002024b04cfeeeb000200020002000200030005000700070011),
    (1641091668761,278313795918,1362777872873,[3,269964382097,539928764149,809893146239,1079857528279,1349821910323,1619786292367,1641091668761],154,0xed6200020002000300130493ec6500020007000d83eded6300020002000200051b31ece3000200030025008b00bfed65000200030007000d9a9dee6a00020002000200020002000300070071ec650002000bebe2000200057219eb650002ec620002000500710071ede3000200020002000d001701fdeb620002ed630002000200020002000244510003ede30002000200020002001d0059ee62000200020003000500050007000b011bed62000200020003001f0065ece200020002001100e9038bece70002000b016f22852c57ece30002000300532225ec63000200030005204ded6200020003000300030013eeeb0002000200020003000300070007010105abed6300020003000b004f008bed6200020003000300050013051bed6300020002000200051b31ece3000200030025008b00bf)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group4 {n : ℕ} (ha : 1362777872843 ≤ n) (hz : n < 11172620720351) : Ladder.Covered n := by
  exact checked 1362777872843 11172620720351 [
    (2330350097357,395205648330,1935144449107,[3,383349478891,766698957823,1150048436749,1533397915631,1916747394517,2300096873423,2330350097357],193,0xece50002000200020003ee6200020003000300030003000b05e78cddec62000200020013eee700020002000200020002000300050035ebe300020003ef6b000200020002000200030003000300030005001fec6300020003ed65000200020002000b0011006bede2000200020003000500070035006dece2000200070cc70f9531d5ed6200020003000b00110011ed63000200020002001f0139051b0003ede70002000300050007002900c1ed620002000200070007000b006bed6300020003000702390dc92383ed6200020002000300110013ec620002000300e9ece3000200030003000d038bece70002000500070011ec6200020002003bece30002000200020005ee620002000200030005000500050007000dece50002000200030003eeea000200020003000300030003000506f74801ec65000200294d33ebe200020002ec620002000200037381ec62000200020013eee700020002000200020002000300050035ebe300020003ef6b000200020002000200030003000300030005001f),
    (3309096985967,561191912088,2747905073909,[3,544356154739,1088712309499,1633068464233,2177424618983,2721780773743,3266136928477,3309096985967],174,0xece200020003009d164fece200020002000500051807eb650002ecea00020007000b0035ed6600020005000b0011002b09d9ed6700020002000200020003ede20002000200030005000b0a219d5bebe200020002ec65000200020003ede20002000200030005000b0a219d5bec6200020002ece2000200020005000b015dece30002000200020002eee70002000200020002000200030005000500e90003ec620002000b0bc3ec63000200020002ec6200020005008b02e3eceb00020003000ba7e3eb650002ebe5000200e501a3ed6500020002000200030029ebe500020003ed63000200020002001101a512dfec650002005300fbebe200020b2d23adec6500020003ebe2000200033aebebe500020013ece2000200020007000702a1eef600020002000300030003001300130017ebe20002000bec6300020003002902a1eb650002ecea00020007000b0035ed6600020005000b0011002b09d9),
    (4698917637017,796892510742,3902025126359,[3,772985735441,1545971470931,2318957206373,3091942941793,3864928677241,4637914412693,4698917637017],182,0xeee200020002000300030003000305110a751051ed63000200020002015d0647ed750002000200020003000b0f7fed6200020003000b000b02c5ed62000200030003000700350557ec6500020007ed630002000200020002006d006ded670002000200020003000d161bebf10002052fed62000200020017001f005318430003ede3000200020002000200050013ece500020013001d021d0355ecea0002000500110017ebe200020003ec62000200030035eb620002ebe200020002652fece20002000200170059ece600020003000b0011ebe20002003d0815eee5000200020002000200020003001101b1ed6300020002000200020002ebe2000200028587ee6d00020002000200030005001101b1ed6300020002000200020002ebe2000200028587ece200020002000b00bfed6500020002000200020003ece3000200020002000bed630002000300050005000d0043ed63000200020002015d0647ed750002000200020003000b0f7f),
    (6672462890957,1131587361594,5540875529437,[3,1097639740751,2195279481503,3292919222267,4390558963027,5488198703777,6585838444561,6672462890957],179,0xece50002000200020003eb620002ede6000200020002000501f305a712cdec6200020002ece3000200030003000505b3ede2000200020003000b000b000d02a1ed66000200030003001f0049ed650002000200020003001fed66000200020002000d001d0049ebe20002000befe700020003000300030005000700070007000700292c93eee60002000200030003000d0029002b099b0aab0003ede7000200050005000500070283ebe300020003ede50002000200020002000300030469eb650002ede7000200050005000500070283ebe300020003ede50002000200020002000300030469ece2000200130025096bee170002000200020003000500050653ec62000200030529ed62000200030005000504690cc7ede3000200020002000200020a7fece200020003000b028d05c9eee700020002000200020003000500b52da132b3ec6200020002ece3000200030003000505b3ede2000200020003000b000b000d02a1),
    (9474897091211,1606853967516,7868043123749,[3,1558648348519,3117296697013,4675945045511,6234593394013,7793241742519,9351890091101,9474897091211],164,0xede30002000300110013030506a10e8fec6600020005a309ee6b0002000200020003000d000d001d00c1ee6e000200020003000300070017001febe200020002ed620002000200030003001f2e25ed630002000200020002ece6000200020003003500a3ede60002000200030003000300e300e9ece20002000200e31b55ebe50002003d27a70003ece300020003003501fded630002000200020002000bd5b9ece20002000200030003ede2000200020007000b005901072eebebeb00020005ede6000200030003000500050017ece200020002000300c14c33ed62000200020003166918073983ece30002000300112b6febeb00020005ede600020003000300030005000501fded620002000200050005ece300020003000d00130053ede500020002000200020003002f0151ec6600020005a309ee6b0002000200020003000d000d001d00c1),
    (13454353483871,2281732763520,11172620720383,[3,2213280780631,4426561561297,6639842341921,8853123122573,11066403903187,13279684683817,13454353483871],174,0xede500020003000300c5011b038f397dec6b00020005000dece300020003000306adec6200020029005901cdefe50002000200020002000200030007000700530241e94bece2000200020043110bed6d00020002000200030007ecea000200030003000502f9ece300020003000bece200020002000300110c2fece2000200050005001101390003ece3000200030005003bed630002000300030003002bebe300020003ece3000200020002000d035fee65000200020002000200030007c12bebea000200056811eee7000200020002000200020003000564a3ec6200020002000b2fabece200020002019105dbee6d000200020002000300070007001f0065ed6500020003001301150151ecea0002000200050005289fed6700020002000200030003ece50002000200030029ec63000200020005ec620002000202571e8fec6b00020005000dece300020003000306adec6200020029005901cd)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group5 {n : ℕ} (ha : 11172620720351 ≤ n) (hz : n < 91597812636599) : Ladder.Covered n := by
  exact checked 11172620720351 91597812636599 [
    (19105181332817,3240060107886,15865121224987,[3,3142858304669,6285716609329,9428574913991,12571433218649,15714291523453,18857149828117,19105181332817],196,0xed650002000200030003025fec62000200020005ec6200020002001dece2000200020007002b0139ee6300020002000200020011001d0065ec6200020002002bec6300020003001304c7ede20002000300070013006706d3ece200020003000500050377ec650002000d00c1ec6b0002000b1ddb5873ece200020003000bec620002000300033c89ebe700020007ece300020002000200020f070003ece20002000201af02f9ee6a00020002000200020003000b000d015def6e0002000200020002000300030003000d04b1ed620002000200030003000321b5ecf100020005010738cfede600020003000300030005000b0053ece3000200020002eb620002eeeb00020002000200020002000500070007000ded6500020002000200030007b33fece2000200020003eb620002ece200020002000500050493ebe500020003ece200020002000500052467ece20002000200031421ede600020003000500070047007100b5ee6300020002000200020011001d0065ec6200020002002bec6300020003001304c7),
    (27129357210227,4600885239636,22528471970647,[3,4462858682449,8925717364903,13388576047381,17851434729853,22314293412319,26777152094779,27129357210227],171,0xed63000200030003000324fbec6b000200070007ebeb00020005d387ebe200020011ee6b00020002000200030053008b03710cc7ede20002000200030007000d01bbece500020003000b008b17e1ed63000200020002003516bdec650002000304d505c9ed63000200030003004f0107ebe600020005ee6d000200020002000300030005001d02410003ed6700020002000200020003ed6700020005000500351093204dede300020003000300030003000dec71000200032479ebe20002000249e1efe60002000200030003000300050017002b00c7010701dfed6500020002000300130097efe70002000200020002000200020003000b000b000b07eded6300020003000300350301ede20002000300070017001700250025ed6200020003000300130097efe70002000200020002000200020003000b000b000b07edebe200020011ee6b00020002000200030053008b03710cc7),
    (38523686957471,6533256983712,31990429973819,[3,6337259274289,12674518548521,19011777822953,25349037097159,31686296371363,38023555645571,38523686957471],185,0xece300020003004700b3ece300020003000d000debe2000200172a4fede700020005000b000d0089024bec7100020005008b00f1ede5000200020002000200020003ebe5000208e9ebe5000209494847ec62000200020007eceb00020003000b008bec6200020002018ded6b000200020002000300050313ebe20002ece200020002000300031367ed6300020002000200020002ed620002000200050007002901e70003eeed00020002000200020003001d0191032b36afede30002000200020005003b008bece3000200020002036d1583ed63000200020002007f05cfed6600020002000300030005ebe7000200051b4fede30002000300030025003b00c5edf700020002000200030005001d03adec63000200030003ed670002000200020003001febe200020002ed6600020002000300030065ebe20002000d1871ed6200020005000b014b03d1ede200020002000300050005000701fdede700020005000b000d0089024bec7100020005008b00f1),
    (54703635117071,9277224830448,45426410286671,[3,8998908085537,17997816171131,26996724256669,35995632342247,44994540427817,53993448513371,54703635117071],179,0xee62000200030003000d002b028102873335ec6d0002000519fdebe700020007ebe200020002ed620002000300130025003b003bed6500020002000200020003eb620002ece20002000200070007ed62000200020003000b000dec620002000300172ff5ec6200020002000bece70002000b001f3ad5ebe3000200034ecdeded000200050007004f00610191ebe20002001711ef0003eee500020002000200020002000300130463ede30002000300030007000700110125ece20002000500111349f06500020002000200020002000200020002000200030017025fede2000200020003001d00592077ebeb0002002904ffece30002000300030035ee6300020003000300030003000d0115ebf10002004901bbede30002000200020007002b6e95ec6200020002001f14cbece20002000503ad2911ebe200020002ebe30002000358d5ec6d0002000519fdebe700020007ebe200020002ed620002000300130025003b003b),
    (77679161352887,13173659220360,64505502132563,[3,12778449443759,25556898887521,38335348331281,51113797775071,63892247218873,76670696662633,77679161352887],217,0xec63000200030003ee670002000200020002000301250c0bede70002000200020003000b000d001deb650002ed6500020007000d0035050beee5000200020002000200030003000b000b00b3ecee0002000200020003ede2000200020003000301250c0bede70002000200020003000b000d001ded6200020002000b018d75d9ede300020002000200050005000b0043eb620002ede30002000200020005016101c1eef1000200020002000200030005000b0029002f0003ebf10002eef30002000200020003000300050007000d002feceb00020011001f001f007ff07700020002000200020002000300050007000b000d0025edea00020002000200030007002b00c7f07100020002000200020003000300050007000b000d0025edea00020002000200030007002b00c7ec6b000200030005ef63000200020002000200020007000b000d0025edea00020002000200030007002b00c7ede5000200020002000300e3a9d9ebe300020003af99ede70002000200020003000302c5ee6300020002000200020002001100ad3e57eb650002ed6500020007000d0035050beee5000200020002000200030003000b000b00b3),
    (110304408450827,18706595814228,91597812636653,[3,18145397939813,36290795879623,54436193819479,72581591759377,90726989699179,108872387638997,110304408450827],206,0xebe500020003eee500020002000200020002000200020003ed630002000300030003001deeea0002000200020002000300030007000d091debe20002002bec67000200050007ece600020002000303dfed63000200030003000300032527ede7000200020003005300590c77ece3000200020007001302dded630002000200020002001ded6200020002000b000b0233ed66000200050007000b000b0067ece20002000200072c39ece200020002001f010d21d70003ede200020002000b000d006b0269ece200020002000700830083ec66000200030067ebe7000230a9ec62000200070013229dec63000200030003ec660002000518fdef75000200020002000300050005000b000d0013001dee65000200020002000200030007001dede3000200020002000200020002ec62000200020003ebe5000200c16227edec0002000300030007029503b3ed6200020002000300030003299bec62000200020029ed6200020002001d001d0b6fec620002000200050d2bebe20002002bec67000200050007ece600020002000303dfed63000200030003000300032527)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group6 {n : ℕ} (ha : 91597812636599 ≤ n) (hz : n < 750957165456431) : Ladder.Covered n := by
  exact checked 91597812636599 750957165456431 [
    (156632259331991,26563365941208,130068893390851,[3,25766464963007,51532929926057,77299394889037,103065859852079,128832324815069,154598789778073,156632259331991],202,0xec6200020003ee65000200020002000200030003000303cbec63000200030ae50e87eceb00020005000d0025ecec0002000300070029ebe2000206f714b7ecea0002000200020003ede300020002000200020007ebe50002011b0515ec62000200020049010fec62000200020007ee65000200020002000200020003ebe50002011b0515ec62000200020049010fee6300020003000300050005002516cfec62000200050151018d0003ebe5000208dbece20002000200030007ec63000200030017ebe5000200113853ece3000200020002efe30002000200020002000200020002000200020002004fedea0002000200030005000700172033ede2000200020003001d00d301dfecea0002000200020003ece5000200020003000d024bec6b0002026beded000200020002000300050029006bec620002000200051ee3ed62000200020007078b0d8debe70002003b16bdee650002000200020003001d00d301dfecea0002000200020003ece5000200020003000d024beceb00020005000d0025ecec0002000300070029ebe2000206f714b7),
    (222417807691691,37719979089876,184697828601851,[3,36588379717231,73176759434413,109765139151631,146353518868819,182941898586071,219530278303277,222417807691691],214,0xece300020003002900adede50002000200030007000d00b36871ecee00020005000d0acfebe200020003eb650002ebeb00020005ec63000200030005ed670002000200030003000d016fec62000200020003ee670002000200020003000500df453198bfed6300020002000200020841ecee00020003001109896737ed6200020005000500110029ece20002000200050007ece3000200020002001dede200020003000300050007000700250003ecec000200030005000bede30002000300030005001d003bed650002000300070007001f004fece20002000200030003ec620002000dede30002000200020002000500070425ede6000200020003000300050011002bece60002000300050277ece300020003000506f1ee67000200020002000200020003000b0067ed6a00020003001d00d3040fec62000200030003ec6200020002000d1003ed6b00020005000d00b50305ec620002004700c1016fec6200020002d50bef630002000200020002000200020002000502bd08c3ecee00020005000d0acfebe200020003eb650002ebeb00020005ec63000200030005ed670002000200030003000d016f),
    (315833286834071,53562370369560,262270916464547,[3,51955499258503,103910998516981,155866497775511,207821997034009,259777496292641,311732995551151,315833286834071],162,0xee62000200030011001300530067029370ffeced0002000516e127b9ece700020007000700070305efea0002000200020003000300070007001700290d016f65ede200020002000b002b017b128febe2000200033c5bec620002000b001dece5000200a702330565062f0003ed6300020003000700071cb7ec6300020003002beb620002b5fdede6000200020003000500477e61ed62000200020005000b00170095ec770002000500c1ede5000200030003000b001300a3ed660002000200030005000501b7ee6d0002000200020003000700071cb7ec6300020003002beb620002b5fdee630002000200020002000200050185ee63000200020002000200050013001dec6500020003002b016fede6000200030005000500130049ebe500020611ece300020003002500290035eced0002000516e127b9ece700020007000700070305),
    (448483266967007,76058565962016,372424701005023,[3,73776808983161,147553617966317,221330426949473,295107235932637,368884044915821,442660853898979,448483266967007],232,0xebe200020003ece300020003000301a3ece20002000200030029ee6f000200030003000300030005000d0779ec6500020011001feeeb00020002000200020002000300032615ece2000200020003004900adefeb0002000200020002000200030007000d002937f3ed660002000200030005001f002fed620002000200130065eb6b0002ebe70002000b12b5ed65000200020002000300030f0bebe300020003ec6200020002000beb620002ece200020002000b0137ece200020003001d003b139d0003ed63000200020002000500b3ee63000200020002000200050005000dece3000200030017005300adece20002000200136c35ec63000200020005ec63000200020002ec6700020007004301d3ee630002000200020002000203a10f59ebe200020005ec620002000200033dafee6200020002000300030011001d0c0bed6d00020002000200020003ed63000200020002000500350035ed620002000200050007ec620002000200033f91ebe200020002ece700020003000d003b02ddede200020003000b000d001f0029ec63000200030005eb6b0002eb620002ece300020002000202230305ec6500020011001feeeb00020002000200020002000300032615ece2000200020003004900ad),
    (636846238437947,108003163572036,528843074865953,[3,104763068664929,209526137329819,314289205994713,419052274659647,523815343324543,628578411989447,636846238437947],193,0xede300020003000d001100b5065bece2000200030003000546c9ec6200020d79ed62000200020003000b0017013ded7a00020002000200030007023beee2000200020003000300030007000b135dece20002000200030007ebe200020002b39bef63000200020002000200020002004703e509a9de0beee3000200020002000200020007000b000beb650002ece200020005000b00c5ede3000200030003000300030007018d0003ede3000200020002000200027243ede300020002000200020002003be791ece20002000300110047ec63000200020002ef630002000200020002000200050007002500c501bbee650002000200020003000d006b1459ece3000200030003000382bdec65000202839a57ed660002000500050005000b0bb7ece70002000300030035ece200020003002b0469ed62000200020003000500590161ebe500020013ed6300020002000200020035ece20002000d001d06fd387dec6200020d79ed62000200020003000b0017013ded7a00020002000200030007023b),
    (904321657594127,153364492137696,750957165456467,[3,148763557373609,297527114747251,446290672120823,595054229494393,743817786867973,892581344241563,904321657594127],178,0xec65000200030cebed620002000200030005000bed63000200020007001100ef025febe50002749bece2000200020011007fec6500020013006501c9ede7000200020002000200030011ebe200020007ec620002000d0043ec670002000500ad669bec62000200020089ece20002000200119ce3ece2000200020003002b0493ec620002001320abee6700020002000200030003002b003538410003ec63000200020002ee620002000200050005000d00130557ed62000200020007000d00110059eee200020003000300050005000500170dc9ece3000200030003001d0c31ece500020115124716137703ede500020002000200030003006bed6200020002000300470407ecea000200030003000503d1eee5000200020003000300030191020905c956f3ece2000200110013ee6b00020002000200030005000700170107ec650002000300033b03ebe50002749bece2000200020011007fec6500020013006501c9)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group7 {n : ℕ} (ha : 750957165456431 ≤ n) (hz : n < 6156660865753403) : Ladder.Covered n := by
  exact checked 750957165456431 6156660865753403 [
    (1284136752831137,217777578081726,1066359174749459,[3,211244250739307,422488501478591,633732752217907,844977002957183,1056221253696461,1267465504435787,1284136752831137],229,0xece200020002000303b9ebe200020002ede60002000200030007000b0043ece200020003000500050bcfede300020002000200020002ebe2000201af0df3ed660002000300030005000750d5ec62000200030003ece30002000200020005ede2000200020003000300050007f1650002000200020002000200020002000200020002000300030003c7fdede5000200070007002514d516752d1febe2000201dfedec000200030005000500050ddbebeb00020003ece30002000200020017017b0003ec6200020125ec650002000300290119ebe300020003ede500020002000200020003001303b9ece700020005002500efece300020002000201d3eee50002000200020002000200030007000b00aded620002000300030003000bede30002000200020002005305cbebe5000201b70269eb650002ece700020005002500efece300020002000201d3eee50002000200020002000200030007000b00aded6200020002000501b75921efe70002000200020002000200020002000200030005055dec620002005300fbece300020002000526d5eeeb000200020002000300030005000500050011ede300020002000200020002ebe2000201af0df3ed660002000300030005000750d5),
    (1823474188775231,309244160723592,1514230028051717,[3,299966835901969,599933671803859,899900507705777,1199867343607687,1499834179509571,1799801015411467,1823474188775231],213,0xed6200020003000d001d00e9ebe700020005ede50002000300070007001300f10101eceb00020005002901e7ece200020002004700a3eb6b0002ebe700020095014bf06500020002000200020002000200030003000704b10edbec630002000200023059ec6200020002ed66000200020002000500431bf7ece300020002000202e30fb3ece200020002033d59ffece2000200070013010d01150003ef670002000200020002000300030003060d16edeb620002952decec000200030007ebe7000200053e2fec6200020003001debe5000201910283ee630002000200020002003b008b01bbece50002000200020003ee6e0002000200020003000300110011001fec6300020003000debe200020002ef6d00020002000200020002000200030007b659ed670002000200020002000304fdede2000200030003000300030005ece20002000200033f59ebe200020002ede50002000200020002000300034087ece20002000300033dafebe200020003f062000200030003000300030003000300030003000500050c91eceb00020005002901e7ece200020002004700a3eb6b0002ebe700020095014b),
    (2589333347643857,439126708459422,2150206639184501,[3,425952907205717,851905814411363,1277858721617003,1703811628822687,2129764536028399,2555717443234069,2589333347643857],180,0xed620002000200030017ebe200020011ec620002000200038105ed6b00020002000300050029011bed630002000200020002000bed6b00020005000b021d2fa54f2ded620002000300030065ba65eeea00020002000200030003000300070013040febe5000200b3eef300020002000200030007000b0029002fec6200020002018d04ffede200020002000500050005000debe200020002ee650002000200020003000b000d0527475d0003ede200020002000b003d04a90bb7ad45ebe20002ec6200020007001105fbed62000200030011003d0059083febe500020007ec62000202c599d7ebe200020003ec630002000300530223ec6a000200030011ece200020002002b7a7dece2000200030007002507c9ed6300020003002f0d3d49dfede700020002000200020003000501ebece6000200020003ece200020002000b00175d79ec620002000501a30833ed630002000200020002000bed6b00020005000b021d2fa54f2d),
    (3676853352872927,623559925495944,3053293427377069,[3,604853127731107,1209706255462183,1814559383193259,2419412510924329,3024265638655397,3629118766386499,3676853352872927],205,0xede200020003001100110257275febe300020003e4a9ebe50002ec620002000200432aebee6200020003000300030003000300b31c09ede7000200020002000200020003ece200020002000b01ebece200020002000301cdec6d00020005004901b7ede200020002001300ef0119038bec630002000300131b37ece20002000200030025ec620002000200a3ed620002000300030011001dece50002000200020003c1730003ec62000200030003ed6a0002000200020003ed6600020002000300030007058fece5000200030007000d1befece3000200030355d661ebe200020002ed630002000300030003007f009dece200020003000d01b7ece20002000200110059ec66000200020003ec6300020003001f0f53eceb0002000200020003ece50002000730fd3325ab4debe200020002eded0002000200020003246b468beee700020003000300030003000300050007000bed630002000300070007000bed6300020002000200020071ed62000200020007002b00bf0a8bebe50002ec620002000200432aebee6200020003000300030003000300b31c09),
    (5221131760410491,885455094343476,4335676666067059,[3,858891441513187,1717782883026421,2576674324539613,3435565766052809,4294457207566003,5153348649079259,5221131760410491],226,0xece300020003004f06a1ebe50002008bec63000200020002ebe500020007ece200020002000d001300d3ece200020005006b00c1ebe20002004fece2000200050007000dec620002000300032629ed62000200020003001f0089ec620002000d025febe200020005ed620002000200030005001f015def6300020002000200020002000200020007002fed63000200030071008b01750dc7ed6a00020003000d0f25ba7fee62000200020003000500050007000b000d0003ed62000200030003000308bdebe500020035ece20002000300050005eb620002ebe200020002da59edeb00020002000300050007efe200020002000300030003000300030003000300030005eee3000200020002000200020005000700110665efee00020002000300030003000b0017001d001f0047ec620002000201b10355ece3000200020002ebe70002007fe369ebeb00020003ec63000200020002ec670002000700170757ede2000200030003002900f11733ed62000200030003000500c700e3ebe20002ec620002000300071949ebe500020209ebe200020003ec620002001d003b01bbece200020005006b00c1ebe20002004fece2000200050007000dec620002000300032629),
    (7414007098943717,1257346233190314,6156660865753439,[3,1219625846194619,2439251692389229,3658877538583903,4878503384778523,6098129230973173,7317755077167781,7414007098943717],252,0xee6a000200020002000200020003011bece70002000700130515ed6200020003000300030011035bece3000200020011ece20002000700070017058fece20002000300030007ebe50002002b0c41ee63000200030003000300070007000dece3000200020005003deb650002ebe50002000bef7100020002000200020002000300050005000700efebe2000200fbece60002000300050013ebe20002024bede3000200030007000b0017001f0043ec6d0002001d1c55eb650002ebe500020047ee6600020002000300050005000500051ad70003ebe200020a63edeb000200050005000b001d0337443fed62000200020003023b0cebee670002000200020002000200030003ede500020002000200020003000d0257ec63000200030359ece20002000200050017ee65000200020002000300030059011b0355eceb0002000300032185ee67000200020002000200020003000dece20002000200050007ec6200020002002b041bec62000200020003ec71000200050119ec620002002f0167ebe200020002ee630002000300030007000700070007001fed6a00020002000300050007eee700020002000200020002000200030013ed6600020002000200050013ebe200020003ec630002000300058861ece3000200020011ece20002000700070017058fece20002000300030007ebe50002002b0c41)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group8 {n : ℕ} (ha : 6156660865753403 ≤ n) (hz : n < 50474880304776791) : Ladder.Covered n := by
  exact checked 6156660865753403 50474880304776791 [
    (10527890080250507,1785431651256300,8742458428994261,[3,1731868701718633,3463737403437247,5195606105155861,6927474806874491,8659343508593111,10391212210311773,10527890080250507],204,0xece30002000300030283eee50002000200020003000300130017001dec650002000b00710191ebe20002006dec63000200020002eb650002ec6200020e710ed5ed6600020002000300110011001fece20002000200030007ec6500020065191bece2000200020003018550c9ed63000200020002000208cbec6500020003000befea00020002000300030003000300030005000700d30269ecea00020002000503b9ee6b00020002000200030005006d01c1ed620002000200050005000b00470003ed650002000200020003ecea00020003000500171c19ed620002000200030013002b05cbece300020003000d4fcfec65000200070007ec620002002b01cf022def62000200020003000300050011001301cf0eedc551ece600020005000b0017ece2000200020003ec63000200030003e0d5ece300020003000b002f0047ec6b000200050251ec65000203df36cdcd25ed62000200020007003d1ebbee63000200030003000300070053009d009debe20002006dec63000200020002eb650002ec6200020e710ed5ed6600020002000300110011001f),
    (14949603913278107,2535312944710308,12414290968567853,[3,2459253556369073,4918507112738081,7377760669107079,9837014225476091,12296267781845119,14755521338214131,14949603913278107],232,0xece50002000300a3d12deceb00020005001303f105d1ec620002051bede200020002000300030005000702ddec6e00020003002b5dc1ec62000200020003ed6600020002000300130013ece3000200020002000debe20002015bec6700020003023b048bee6300020002000200020002000d0377ed66000200030005000704cdee6300020003000300030003000300110013eee20002000200070007000d001100b33a63ece3000200030003000b021d0003ed63000200020002000203dfece20002000200030007ed6700020002000200030119ebe200020003b23feee300020002000200020002000502bdaf99eeeb0002000200020002000200050007000d0043ede300020003000300030025ee6200020002000300030007000700070011ecea0002000200020003ede50002000300030003000700070115ebe200020005ede70002000200020003001100efebe700020007ede30002000200020002000d05110a6febe600020003ed62000200020003000d001dec6500020011ec630002000300051885ee65000200020002000200020003000b0043ede2000200050017001f004300d3ec620002000216d91871ec620002051bede200020002000300030005000702ddec6e00020003002b5dc1),
    (21228437555775407,3600144381360192,17628293174415247,[3,3492140049919403,6984280099838803,10476420149758217,13968560199677683,17460700249597081,20952840299516651,21228437555775407],192,0xece20002000300adebe50002000d202deee50002000200020002000300030003001132cbece50002000b0013468ded620002000300030007000dece2000200030007000716cfeeed00020002000200020003000700a30ad9ece200020002000700bf65f3ece200020002008b298fedeb000200020002000300030007eb620002ece2000200020005000b3f37ed650002000300030017ece500020002000300670209ec620002000201df86cf0003ece2000200070c89a18debe700020005ed630002000300050005000700b3ece200020003006b9829eee70002000200020002000200020003002f78e5ede3000200020002035b044505c9ec660002000300057aa1ece2000200030011001dece7000200070a8114a15cc9eeff00020002000200030005000700fb040fed670002000300070035003d024bed6700020005000500070065ec63000200030007ebe20002c289ece3000200020002005900c7ece50002000b0013468ded620002000300030007000dece2000200030007000716cf),
    (30144381328156637,5112205020673794,25032176307482873,[3,4958838870053597,9917677740107219,14876516610160811,19835355480214409,24794194350268039,29753033220321647,30144381328156637],200,0xede50002000200020003001f3517ee65000200020002000200020003000bebe50002001fb1ddece2000200020035ec6200020005001303dfee670002000200020003000300030043cbd5ece60002000301510e3bece5000200070043038f12b5eb620002ede300020002000200020005ebe200020002ece500020002000300710359ec66000200030011ed63000200020002000200051367ece3000200020002000bede2000200020003010d01a30a31ec620002000300050a7f0003ed6300020002000b09e30aedece200020003001300490779ebe20002024bed6200020003000300110871ede6000200020003000300050007279bed6600020005000b02094e95ebe50002001fede30002000200020005000b000b002bee63000200020002003d0101016f42f1623bec6300020003002bed6200020005001f0f6b1ae32c93ec6500020013001febe20002ec6200020002001d035fece60002000200030003ece2000200050007007101bbece2000200020035ec6200020005001303dfee670002000200020003000300030043cbd5),
    (42805021485225761,7259331129739926,35545690355485909,[3,7041551195847733,14083102391695483,21124653587543227,28166204783390957,35207755979238727,42249307175086481,42805021485225761],222,0xece20002000200034483ec6300020003033bec63000200030083cbb3eee3000200020002000200020005003b0b57ece50002000200020003ece20002000200b500f10175ed650002000300030007001feeea0002000200020002000300070011002bee7300020002000200030005000d00250305ed650002000d0011008902ddeb620002ede6000200020002000200050007ec620002000200a70509ed62000200020003000d0043f0e7000200020002000200020002000200020003000d004f00a764db0003ede5000200020003001100ad3c29ece2000200030005001d3a2bece500020003001704d5ece20002000200030003ece20002000200050b93970fece5000200030007001feb650002ece200020005000d0011ec6200020002006bebe200020002ed65000200020002000300290883ece2000200020053eced00020002000200030a93ed63000200020002000221852527ede300020003000d006707558ef7ede500020002000200020003000301bbef63000200020002000200050007017f02e70f95ecea00020003000b00130035eee3000200020002000200020005003b0b57ece50002000200020003ece20002000200b500f10175),
    (60783130507874231,10308250203097440,50474880304776857,[3,9999002697004523,19998005394009047,29997008091013661,39996010788018217,49995013485022747,59994016182027283,60783130507874231],227,0xebe300020003ede30002000300050013040f0bf5ebe7000200bf3925ece7000200050bb7150bede20002000300030005000700c70bb9eeea0002000200020003001700170089036dedea000200020002000300030003ec620002000200033c0dee63000200020007000b002500fb14b7ec620002000b000d36bbece30002000200021d41eb620002ed6600020002000200050cebed6300020003000300050029035f0003eb620002ede20002000200050011001f0a67ece30002000200020002ed620002000200030013009d0137eb650002eb620002ede20002000200050011001f0a67ece30002000200020002ed620002000200030013009d0137ed62000200020005002917d5ec650002000702f5ece300020002000200072777ed6a00020002000200030011ec650002002bece3000200020002000b26b3ed65000200020002000200036a67ec63000200030007eee5000200020002000300030003001700b3f0e20002000200030003000300030003000300030003000500650065ece30002000301330709ece30002000200020005ee6a0002000200020002000300070011ec6d000200050005062fece7000200050bb7150bede20002000300030005000700c70bb9)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group9 {n : ℕ} (ha : 50474880304776791 ≤ n) (hz : n < 413814175855245587) : Ladder.Covered n := by
  exact checked 50474880304776791 413814175855245587 [
    (86312045320606661,14637715288946922,71674330031659793,[3,14198583830278517,28397167660557067,42595751490835589,56794335321114133,70992919151392657,85191502981671221,86312045320606661],224,0xf0e50002000200020002000200020003000300030017003d0161ec650002000700ada2a9ec62000200020005ece200020002002f00dfeb650002ebeb00020005ed6600020003000300250029ece2000200030005003d0067ece3000200031319c1e1ed670002000200020005006d351ded620002000b00250ec35c75ece200020002000300df01bbed630002000200020002007fed6b000200030005000b0035ed6300020003000300070139c7c10003ede200020002004300a7010d6e15a379ece200020003000747ddebe200020002ee650002000200020003001d003500e9042dece2000200023ee1ece7000200030007000d02d7ebe50002018d0833ed62000200020003000747ddebe200020002ee650002000200020003001d003500e9042dede700020002000200020003000bece30002000200021dd7ec62000200020013ece50002000200020003ec62000200020003ec6600020003000b05f3ece20002000200050dd3ecea000200030003003bec620002001f0067ee63000200020002000200020002002f003bec62000200020005ece200020002002f00dfeb650002ebeb00020005ed6600020003000300250029ece2000200030005003d0067),
    (122563104354030077,20785555709289402,101777548644740747,[3,20161989038010731,40323978076021477,60485967114032249,80647956152042989,100809945190053709,120971934228064441,122563104354030077],228,0xee67000200020002000300130017002bed630002000300030067116380a5ece200020002000bee67000200020002000200020003002900e9ed62000200020005002f02691475ece3000200030003011bed6200020002000d02dd4fd978a1ebe2000200d3ece2000200050035089fee65000200030007000700070011002f0097ebe200020017ef63000200030003000300050005001301390a13ec6200020017001700650003ebe200020005ed6500020002000200020003ed670002000200030003609dede20002000200050005000700130ddbed6200020002000300e51633ebe200020002ece200020003001d0025ec6500020003001103d7ece300020002000202a1ece500020011002504c1ec6200020005001f5c77ede2000200020003001f05770a67eb650002eb620002ed62000200020005000b005902e7ede6000200020003000700b5eb650002ebe5000200b50137ece60002000200030005ec6500020003009d0209edf100020002000200030005004fece60002000300030003ee650002000200020002000200020003ede60002000200030005001f026b042dece200020002000bee67000200020002000200020003002900e9ed62000200020005002f02691475),
    (174039608182221497,29515489107259854,144524119074961727,[3,28630024434042077,57260048868084149,85890073302126221,114520097736168281,143150122170210461,171780146604252533,174039608182221497],245,0xece5000200020003001ded6200020003000b0017eb620002ece3000200020005003500b5ede500020002000200020003001f0241ede5000200020002000b000dece300020002000200027807ed63000200020002001301cf112dece20002000398c9ed6b0002000200030003000701b7ed6a000200030003000700530281ece5000200070013ed66000200020003000500291b73eb650002ebe20002000dec6200020002011b0283ebe50002ede3000200020002000700070007cde5ee66000200030003000300070025008b01010003ec62000200020047ece30002000200020002ede500020002000200030043049dec62000200030003f1ed000200020002000200020002000200020002000200020002000300030005ece2000200020dd563c5ed620002000200110011010d01fded62000200020005017b9d9febe200020035ede500020002000200030007000d04bded660002000200020005000dece70002000300030007ece20002000300590329ebe300020003ed6b0002000200020002000520eded620002000200050b575aa1ed62000200020005001d002b10a5ece2000200020029016feb620002ebe200020002ede50002000300030003067906ad091dede5000200020002000b000dece300020002000200027807ed63000200020002001301cf112d),
    (247136243618028641,41911994531894646,205224249086134121,[3,40654634695937813,81309269391875627,121963904087813507,162618538783751387,203273173479689221,243927808175627039,247136243618028641],224,0xee6d0002000200030003002b0a851f01ed65000200020002000b000d1981ee6300020002000200020002000517d5ebe200020cc7ebe200020007eb650002ec6200020007010d016fecf60002000304bd1f1bece20002000200030003ece5000200020003013d79a3ece500020007003bebe600020003ece200020002000300035471ede7000200020002000200030049476fece30002000200020005edea0002000200020003000bece30002000200020002153deee7000200020002000300050005001d0025015b0003ec6200020002000bed6700020013002f00bfb3f9e5a5eb620002ec6200020002000bed6700020013002f00bfb3f9e5a5eb620002eee300020002000200020002000201517859ebe200020005ed6200020002000300170029032bec62000200070007ec620002000218c1ee650002000300070007000b001d00651affede6000200020003000500130029ece2000200020003051bebe200020007ebe2000206f115c5ebe700020bc3ece20002000200030003ed6a00020002000200030017ed62000200020005001f013329d5ee6300020002000200020002000517d5ebe200020cc7ebe200020007eb650002ec6200020007010d016f),
    (350933465936787317,59515032235480674,291418433701306693,[3,57729581268416293,115459162536832703,173188743805249061,230918325073665323,288647906342081603,346377487610497877,350933465936787317],234,0xefe500020002000200020003001100130035006b07c3ec620002001f00b300b5ec6200020002000bece70002000701b10463ebe50002015bec62000200020003ece300020002000200050dbded6b000200030003000dec6600020003006d3821ee630002000200020002000200050005ebe50002000737a9ebe2000200efed6700020003001d00c15747ece3000200020002000b2b6fed62000200020003000bae8fec65000200650139ec6200020003001f10690003ece2000200020003ec660002000500052d89ef63000200020002000200020002000200050107bf8dece500020007000700e3ee6700020002000300030003000d0709ec63000200030003ed660002000300030005000700b5ed62000200020005000741f3ef650002000200020002000300030007001d004f7bf1ebe20002ec6200020003000b13edebe50002ed6700020003000500050005009dede300020002000200020005006d00a7ec62000200590199efeb0002000200020002000300050005006d009700c503fbece200020002000dec6200020003001341bdebe200020003ec630002000304cfebe20002002b038fec6200020002000bece70002000701b10463ebe50002015bec62000200020003ece300020002000200050dbd),
    (498325521628929437,84511345773683850,413814175855245631,[3,81976005400473337,163952010800946691,245928016201420031,327904021601893381,409880027002366729,491856032402840087,498325521628929437],237,0xed65000200020002000300e3ec62000200034f63ee670002000200030003000300050017ece5000200020003000702cfede200020002000d004709fd8e73ed62000200030003001d002f003bece3000200030003ede500020002000200020003006b0641ede3000200030003000d0013001d6601ec6200020007222bece20002000200030003ed6500020002000300c501cdec6300020003003b0125ef63000200030003000300030005019904550d79ebe50002010d025f0003ed670002000200020003ee6300020002000200020007001f001f004fede20002000200030003000501851669ed670002000300050007ed62000200030003000700170089ebe200020373ec670002000500073e23ec6d00020005ece700020003000b001d02e7ee6b0002000200030003000500050a7f1befedea00020002000300050007ed62000200030003000700170089ebe200020373ec670002000500073e23ee6b00020002000200030003001701afee6300020002000200020002001f0119efe7000200020002000200020002000200030005001d0025ec6a000200110185ebf600020005ece3000200030005009dee62000200030005000500050005000b4ac5ede200020002000d004709fd8e73ed62000200030003001d002f003b)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group10 {n : ℕ} (ha : 413814175855245587 ≤ n) (hz : n < 3392621658719974631) : Ladder.Covered n := by
  exact checked 413814175855245587 3392621658719974631 [
    (707622240712374287,120006110998116888,587616129714257537,[3,116405927668173389,232811855336346917,349217783004520301,465623710672693697,582029638340867113,698435566009040603,707622240712374287],249,0xece200020003006b5f35ede5000200020002000200030003ec6300020002000bec620002000200fb1bc5ecea0002000d00173b1bed6500020007000b003b003ded62000200020005000500110053ef7f00020002000200020003000300030007ebe200020002ece2000200020003000b0709ee630002000200020002000200020002ec6b00020005000b4445ece20002000200130047eee30002000200020002000200020925152bede700020002000200020003000502a1efe3000200020002000200020002000202f905651115ebe200020002ebe300020003a2950003ece2000200020007043fece20002000300596713ec66000200020003585bece2000200020007ebe300020003ec620002000200e36065eff7000200020002000200020002000300030003000713f9eee20002000200050005000d00df08db1343edee00020002000200020003000501c1ee630002000200020002000200020049ebe300020003ed6500020002000300b50223ebe300020003ec630002000300531247ede50002000200020003000bece2000200020003000d01a5edeb0002000200020003000342296b87eb620002eee20002000200050005000d00df08db1343edee00020002000200020003000501c1ecea0002000d00173b1bed6500020007000b003b003ded62000200020005000500110053),
    (1004823581811187277,170408677617327522,834414904193859799,[3,165296417288807747,330592834577615531,495889251866423267,661185669155230963,826482086444038669,991778503732846367,1004823581811187277],242,0xed6a000200020002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01ebe200020002ec620002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01ee630002000300070011001f00dfeb620002ebe200020002ece5000200020003001d01dfede300020002000200020007001d002fece20002002b0115ede30002000200020002000200050427ed630002000300050005026b0a6fec6d0002000304a9eee6000200020002000200050011006140ebcfb30003ebe200029751ee6300020002000200020049008302e349b5ece2000200050025ece500020002000300431d69ed67000200020002000301bb363bec620002003bbf93ede30002000200020002000d009ded65000200020002000300073d03ee6200020003000300030053006b0107ede200020002000500050005033d3167ed6200020002000300073eefece3000200020002eee30002000200020002000200020002002500bfece3000200030005001d0061ec6500020065ece300020003001700290d21ed650002000200020003049d2395ebe200020002ec620002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01),
    (1426849486171321361,241980322216398150,1184869163954923319,[3,234720912549906283,469441825099812569,704162737649718833,938883650199625051,1173604562749531301,1408325475299437511,1426849486171321361],262,0xece20002000200030003ec6200020005ebe2000200c53835ebe200020005eef3000200020002000200020003000500075147ede3000200020002000200050011ef620002000200030005000500050011001f2753ec620002000200170599ece2000200030083eee6000200020003000500050007000d001100f1ec62000200020047df3dece500020007000b0029ec67000200070017ece30002000300073f0beef30002000200020002000200030003000502cfec6b000200970f59edea0002000200030005006b03a1ec62000200020013089b0003ebe200020003ec650002000dec6500020007002902a1f06a000200020002000200020002000200020003000b003521fbec63000200020002ebe600020005ed6b0002000200020003010fed62000200020003003d0125ece2000200020003018d0373ed630002000200020002001fece6000200020003000bebe50002ee6200020002000300030003000300050043ec62000200050011ebe200020002ebe2000200032f6fede300020003000500050011ec63000200030003416bed63000200020002000213813bb9ed620002000200050005ec6200020003000d0773ed6300020003000300250329ec620002000200032fabed6b00020005001700350d87ece20002000301990e170eb9ede3000200020002000200050011ef620002000200030005000500050011001f2753ec620002000200170599),
    (2026126270362758147,343612057547088276,1682514212815669931,[3,333303695820675667,666607391641351333,999911087462026967,1333214783282702597,1666518479103378247,1999822174924053889,2026126270362758147],232,0xed7d000200030043010f4f2dec620002000207c9ebe3000200034aefec620002000b048bee630002000200020005000b002908adece300020003000300131693ee620002000200030003000d01af5147ece20002000200a70287045dede3000200020002001706f7ec63000200030003141bece3000200030003027716edec6200020005ede200020003000300050013001d006bec67000200030c2fed630002000200020007004f017f0003ece30002000300030029edea0002000200020003002b17b3ec62000200020003ece60002000200030003ed6200020002000d000d000d0013ed6b00020002000300030029edea0002000200020003002b17b3ec62000200020003ece60002000200030003ed6200020002000d000d000d0013ec650002e7ddec63000200020002ece2000200020005000b4c15ebe7000200055ffbec62000200023925eee2000200020003000500070007000d1855ede200020002000300050005000b001ded6300020003007f1e01ebe200020011e095ec620002000200051c73f16b000200020002000200020002000200030003000300a300d30517ec650002001300670ce3ec620002000b048bee630002000200020005000b002908adece300020003000300131693),
    (2877099303914392637,487929121716947106,2389170182197445567,[3,473291248065438713,946582496130877409,1419873744196316117,1893164992261754899,2366456240327193733,2839747488392632453,2877099303914392637],250,0xee65000200020002000300250043ec620002000300c70161ee67000200020002000300030017004f036debe200020002ed630002000300250043ec620002000300c70161ee67000200020002000300030017004f036dec6600020003ec6200020002003583d5ed6500020002000200020003ece200020003001f0035ed67000200020003000b001d0025ece20002006b0a81ece2000200030003001d00b5ed6b00020002000200020003ed6d0002000200020003000523e3eb650002ed6500020061061707f71025ecea000200030005001103970003ee650002000200020007000d001f0035ed63000200030003000b4459ece500020002000200031297eee300020002000200020002000b00170191ec6200020003396bed62000200020003002b002b0095ece20002000201ebebe5000200530b29ee65000200020002000300110017003d0a67ebe200020003ebe20002ed670002000200020005000d00a3eeed0002000200020003000300030005009dece30002000300030061188fec62000200020003ece200020003000500fbede30002000200020002001738e3ec620002000200474337ee650002000200030025007f05cb32edede600020003000300030003000708f9ebe200020002ed630002000300250043ec620002000300c70161ee67000200020002000300030017004f036d),
    (4085481011557432847,692859352837458216,3392621658719974663,[3,672073572252334619,1344147144504669151,2016220716757003663,2688294289009338161,3360367861261672699,4032441433514007253,4085481011557432847],276,0xede500020003000300170047396bece300020003026b02cf0dd5ec650002003b0305ede3000200020002000200023bd7ebe700020005ece60002000300050005eee500020002000200020003000300030003002feee700020002000200020003002b0287ede500020002000200020003002b006dec650002000303df08efec6200020002ede20002000200030007000b001d1d39edeb000200020002000300030003ede500020002000200030047006d007fece300020003003deb650002ec6500020007000d1b59ece200020005006504bd0b990003ebe20002ec73000200050017010dee62000200030003000b0017006100d3e39fed6300020003000500050011ec62000200020007ef6d0002000200020002000200030007000b0011ed6500020002000200030017ee65000200020002000200020003000b0101ee63000200030003000300030003ede70002000200020003000300030853ed670002000200030005000bee6d0002000200020003000300050007152beee30002000200020002000500130067b3e3ede6000200020002000500070017e22beee20002000300030029002b003500650f31ec6b000200030005ece300020002000200022965ed6500020002000300030125ece3000200020002ece30002000200020161045ded6e0002000200020003014b0773ec650002003b0305ede3000200020002000200023bd7ebe700020005ece60002000300050005eee500020002000200020003000300030003002f)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group11 {n : ℕ} (ha : 3392621658719974631 ≤ n) (hz : n < 27814131053968767935) : Ladder.Covered n := by
  exact checked 3392621658719974631 27814131053968767935 [
    (5801383036410986621,983860281028962642,4817522755382024011,[3,954344472598093877,1908688945196187767,2863033417794281561,3817377890392375369,4771722362990469407,5726066835588563213,5801383036410986621],260,0xee6500020002000200030053074fed630002000200020002000b02abece300020002000204190607ede3000200020005003b018debe2000200023dabf063000200020002000200020002000200020002001300130425ece500020003000d0107ec63000200030059ee6200020002000300030003000b01b7ece600020005000500170373ece200020007007110b1ece3000200030005021dede50002000200020003000701c102bdede2000200030005029357d1ece50002000200030007042ded620002000200030003000701df0003ed6200020002000d001d00a7ed6a0002000300030005000beced00020005001d004fece300020002000200051051ed650002001300ad00df7901ebe20002002bebe20002000d496deded000200020002000516af33a3ebe2000200f1ede20002000200050005000500350049ee6d0002000200020003000300b33aebed6300020002000200020971eb620002ece2000200020005000509ebebe50002000dece600020005001d00a7ed6a0002000300030005000beced00020005001d004fece300020002000200051051ed6200020002000700075a11ec6200020005000df0ed000200020002000200020002000200020002000200030007ebe500020003ece2000200020003000504ebede3000200020005003b018debe2000200023dabf063000200020002000200020002000200020002001300130425),
    (8237963911703082917,1397081599060965042,6840882312642117917,[3,1355169151089136127,2710338302178272257,4065507453267408349,5420676604356544451,6775845755445680591,8131014906534816683,8237963911703082917],247,0xef6700020002000200020002000300031073ebe50002000718b9ece3000200020002000bec62000200030003bd0dece20002000205cf115fede300020002000200050013041bece30002000300050029013dece3000200030853c2bdeceb000200050013001dee6300020002000200020002000200430223ec62000200530071ebf300021d3fece2000200020003000ded63000200020005003d0049083fece200020002000b00e9ec62000200020003ede30002000200020005004f631deb650002ebe20002000d34190003ec650002098920ffece30002000200020305ece200020003002b002b01dff165000200020002000200020002000200020002000200030013ebe7000200c131c7ec63000200030007ed66000200050007000d000d0013ed6200020002000300030003ece200020002000501cdee670002000200030003001100130167efeb0002000200020002000200020002000300030003011bede600020005000501d3080fa3d5ec63000200020002ece200020002000500290199ed6d0002000503d10b293db5ebe300020003ede70002000200020002000300e500e9ece200020223ec6500020007000b0337ec630002000200024505ece3000200020002000d0f95ece20002000205cf115fede300020002000200050013041bece30002000300050029013d),
    (11697908754615977687,1983855870668258064,9714052883947719661,[3,1924340194548210371,3848680389096420721,5773020583644631073,7697360778192841409,9621700972741051783,11546041167289262401,11697908754615977687],258,0xed6200020003000300030139ec62000200051021ed620002000200030005234578ddec650002000d0761ede6000200030007000d00117efbeee3000200020002000200020002000200070371ee6e0002000200020003007102c5ede2000200030005000500050005003bebeb00020005ece60002000300050097025fec6200020002ec63000200020002ece200020002000700fb0287ece7000200070119038b5803ed660002000200030005ebe200020002ec63000200030003ec6f0002000300050e75ede30002000200020007000b026bcf790003ebe600020005ede5000200020003001301fd0269ede300020003000b000b000b000b7781ef81000200020002000200030005001301fd0269ede300020003000b000b000b000b7781ede3000200020002000200020007ec6500020959ec620002001f001f00e9eee30002000200020002000200020005003502c5ee630002000200020002000200020cebef670002000200020002000200020003000500d3ece200020002006501370595ed6300020003000700070d81edeb000200020002000200030065eceb00020005001701f741eff171000200020002000200020002000300050005000d002b006700b3ece20002000200030005ed620002000200050005000715b5ec650002000d0761ede6000200030007000d00117efbeee3000200020002000200020002000200070371),
    (16611030431549783897,2817075336345655350,13793955095204128589,[3,2732563076255285699,5465126152510571489,8197689228765857269,10930252305021142969,13662815381276428687,16395378457531714429,16611030431549783897],279,0xed620002000200030003000deee300020002000200020002004f0115521fede200020003000300050007002b0059ede300020002000200110013ec6300020003000b0827ed6300020003001f002905d51003ec6200020003004fefef0002000200020002000200020003000d0115521fede200020003000300050007002b0059eb650002ed67000200050005000b0071ed6200020002000b001f00fbecef0002000200020003ece30002000200020002eee50002000200020002000300030003000d00b5ec62000200020ae5ebe500020ed5ece5000200030003002fed630002000200020025002544a50003ece200020043017fed6200020002000300130013003beeee00020002000200020003000300030005eb620002bc5deee300020002000200020002001f0e8fec62000200020003157febe200020005ece6000200020003000591bbed660002000200030007036ded6200020002000500050011ec6600020005000ded6200020002000300050007ebe200020003ece600020005000d001d0035ef6b000200020002000300030007001d003b0049ed6700020007001101af04490607ece300020003000bece20002000200030007ec6600020003000b1327ece20002000300030053ebe200020003ec620002001f004700c1ece20002000200030061efe20002000200030003000300030003001100130067ed650002000300130017010f0265ede300020002000200110013ec6300020003000b0827ed6300020003001f002905d51003),
    (23587663212798927707,4000246977609329388,19587416235189598391,[3,3880239568281049511,7760479136562099053,11640718704843148579,15520958273124198133,19401197841405247757,23281437409686297293,23587663212798927707],246,0xec65000200030b29ef7100020002000200020003000300030005035bece200020002000b00a7ede30002000300030003000300070059ec62000226f5ebe300020003ebe5000200136dc1ec620002000704b12ae3ece20002000200030017ebe200022ea3ec6d00020003006bebe200020003ebe20002079dee6b000200020002000200020003000d00bfeee300020002000200020002002500bfed6e000200020002000300170955ede50002000200020003000b001d285bed670002000500070007ede30002000200020002000b000b0061ec650002001d001debe5000215672d1d0003ebed00020005ef6f000200030003000500050011002900498bbbef73000200020002000200020003000300050007002fed62000200020007ebe2000200026f85ece200020002000500070aa9ed67000200020003000d002b03b3ed63000200030007ebe2000200026f85ece200020002000500070aa9ed67000200020003000d002b03b3ee620002000200030007002500530463eeea000200020003000500130013001300d30269ede30002000200070223022dec620002000201370167ebe600020003ece700020002000200038a23ee6200020002000b000b0049396b9d97ec6300020003002911a5ec62000226f5ebe300020003ebe5000200136dc1ec620002000704b12ae3),
    (33494481762173982287,5680350708205214352,27814131053968767997,[3,5509940186959057931,11019880373918115853,16529820560877173911,22039760747836231853,27549700934795289941,33059641121754347879,33494481762173982287],269,0xec6200020003ebe500020003ee73000200020002000300050005002f1e2feee300020002000200020002000500110161115fed650002000b001700f1016fece200020002001376c3ec6200020003002505b3efee000200020002000200030003000300030003ebe5000200b500bfee6500020002000200020003004f0101ed6b0002000200020003000702f9ebe200020002eee20002000200030003000300030003ebe5000200b500bfee6500020002000200020003004f0101ed6b0002000200020003000702f9ed65000200020003001fece200020002000b006b3ec5ec6700020005004fede500020002000300030013001f003b0003ec62000200050305ece20002000200050025ece6000200050005b7f5edf600020002000200030005000701e7ed6700020002000300033383ed630002000200020005001deceb00020005000501b1eb620002ec6200020002001f0e8fed630002000300050025002bece500020013006101b7ece20002000200110067775dece2000200020013050bed6200020003000700a3049dece70002000500070049153dece20002000200055ed9ece50002000200020003ec62000200020003ec66000200030c73ebef00020003ebe200020002ebe500020003ed63000200020002000200110107eb670002ec62000200170017ee6600020002000200050029371b61e16947ed650002000b001700f1016fece200020002001376c3ec6200020003002505b3)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group12 {n : ℕ} (ha : 27814131053968767935 ≤ n) (hz : n < 228031877441855188919) : Ladder.Covered n := by
  exact checked 27814131053968767935 228031877441855188919 [
    (47562164102286188417,8066098005651347454,39496066096634841013,[3,7824115065481807061,15648230130963614111,23472345196445421163,31296460261927228231,39120575327409035399,46944690392890842467,47562164102286188417],263,0xec62000200020003ee62000200020005000501a559b17ba1ed65000200020002000200030a8beee30002000200020002000200020002ed650002000200020003000701f3eced0002002b002f46c7ed63000200020002000500110059ed62000200030007042d38d5ed620002000200030003002fedea00020002000300070013003b01c9ed650002001d018d03e516f7ece30002000200021039296fee65000200020003000b000b00130017eee200020003000300030003000d003d44656c190003ed62000200020005001fec630002000200170d55ed6200020003000d001101a3ede700020002000200020003000b0089ede700020005001102b30337ec6200020007000702bded66000200020003000b000d055dec6500020003ece20002000300030025ece200020002000300030cb3ec62000200022ff5ed62000200030005000b001300a3eded00020003000501bb01cf0aabeb620002ec6200020002000dec62000200020003ee6300020002000200020002000200070d03ec670002002b201bece2000200030053468bebe500020011ec620002000300610137ebe500020011ee6b000200020002000200020003ece2000200020017002501a3ebe20002003bece30002000300050005ec620002000200074f7beee30002000200020002000200020002ed650002000200020003000701f3eced0002002b002f46c7ed63000200020002000500110059),
    (67538273025245202281,11453859168024479646,56084413857220722679,[3,11110243392983745317,22220486785967490593,33330730178951235911,44440973571934981247,55551216964918726523,66661460357902471801,67538273025245202281],236,0xed650002000200030029ec6600020003065335efece2000200020003000dece200020005000700131345ede30002000200020005078dece20002000200130025004fede300020002000200050013001debe20002000731c7ed6500020003001700f10557ece5000200130013002fece2000200020003023b18f5ece50002008b01076803eee5000200020002000200070007000703731bf7ee63000200030017004f013d115f51f7ece2000200020003000312df0003ec620002000202a5ece2000200020035ec6a0002000700110fd9ebe600020003ed62000200020003001d001d014bf06300020002000200020002000b000b000d001301f3043fed660002000500050005001f1597ed6b00020005000b00250841eee300020002000200020005000500292a5f551bece5000200294b25ede300020002000200020002000d99d7ec6600020005016701dfebe2000200e9ed62000200020003ece300020002000200025dc7ece3000200030003002b00dfec6200020002002f031def6e0002000200020003000300050005009d06c5ec7700020005000dee7d000200030003000300070025002b06cdede30002000200020005078dece20002000200130025004fede300020002000200050013001debe20002000731c7),
    (95904347695846741697,16264480018594703574,79639867677252038203,[3,15776545618036862471,31553091236073724939,47329636854110587409,63106182472147449931,78882728090184312431,94659273708221174963,95904347695846741697],275,0xee6500020002000300030003003b0287ee63000200020002000200020a8b18c7a5dfee63000200020002000200020002002fed62000200020013007f0c91ed6700020002000200030071ebe300020003ec6300020003000d0329ec620002000300a3eff7000200020002000300030005002b004f007f00efec730002001300130e4bec6500020007db43ebe50002008bede300020002000200020002007fece200020002001100bf207dee62000200030003000301d31b595539ed6200020002000300030161065b0003ece700020005000704cfedf5000200030005000d001135bdede300020002000200020002009501a5ede20002000300030003006b007febe200021b65ece20002000200030cb3ec63000200030007074fee630002000200020002008b06d9ed620002000200030005000b0517ede300020003000300030003000d1a2fede2000200030003000300030005ef6500020002000200020003001f003d0185152bec62000200030003585dec67000200052fddeee6000200030003000300030003000500bfed6200020003000300050029edee00020002000300050005000700b3eb620002ee630002000200020005000700070007ed6d0002000200020003ebe200020002ed7300020002000200030007094dec67000200050053ece3000200020002005300a3ee63000200020002000200020002002fed62000200020013007f0c91ed6700020002000200030071ebe300020003ec6300020003000d0329),
    (136184173728099595541,23095561626404480706,113088612101695114909,[3,22402694777612346311,44805389555224692623,67208084332837038911,89610779110449385199,112013473888061731541,134416168665674077901,136184173728099595541],287,0xeee500020002000200020003001d002b031ded65000200020002000305b3ed6500020002000200020017ee650002000200020002000200070017002bede3000200020005000d0029003deeed00020002000200020002000200034c57ee630002000200020002000d0035003d0053eeea000200030003000300030017007149abedef0002000300030005000500efece200020002000300610089ec6200020007ec63000200030067db67ec6200020002ef6600020002000200020002000200020007000d0011eb650002ece50002000b000b0011002bed6600020002000300dfece20002000300070017065befed0002000200020002000300030003000500050007ece7000200020003006b01150003ed67000200050011001fec63000200030003ec6200020002004f0529ebe200020083ec660002000301e702e3eb650002ed67000200050011001fec63000200030003ec6200020002004f0529ebe200020083ec660002000301e702e3ecf600020005000b0af1ee670002000200020003000500291db7ebe200020002ec670002000300291723eceb0002007100ad112ded6600020003000302d70b5d357dede2000200020005001d0161d489ec620002000200b3ec6200020002001debe20002000b157fed6200020002000500050025ee63000200030003000700170053ee6300020002000200020002000200020aa9ece500020002000300890107ede3000200020005000d0029003deeed00020002000200020002000200034c57ee630002000200020002000d0035003d0053),
    (193381526693897749241,32795697509492480430,160585829184405268843,[3,31811826584207706037,63623653168415412091,95435479752623118181,127247306336830824217,159059132921038530317,190870959505246236451,193381526693897749241],253,0xee62000200020003001d06792f833ae1eee30002000200020002000200020002001f01cdeee30002000200020005000b004301c91471eb620002ed630002000200050013023918c7ee63000200030003000700130017ebe50002000361e1ee650002000200020002000300030017ec62000200020003ec620002000500350455ee650002000d001100290029038fed6b000200020002000300051169ebe200020002ece3000200030003000309a9ed6300020003000b01cdebeb00020017eee50002000200020003000300030003000d003beb710002ebe200020007ec620002007100bf00bf0003eee20002000200030007000b000d01330bf5ee6b000200020002000300070043006d08f9ed62000200030005003b00efece300020003000396a1ec6200020003036da0dbee6700020002000300030005002904c7ece20002002f00ad2a55ea5fee6500020002000200030025010f0679ed6b000200030003000502f9ede300020002000200070013001d0097ece200020002003d01d3ece200020002001f01ebece20002000200c7017bece20002000200030003083fef630002000300030003000300050005000d0095ece30002000200020685ec65000200070011ee6700020002000200020003000b00110355eee30002000200020005000b004301c91471eb620002ed630002000200050013023918c7),
    (274601767905332863271,46569890463477674352,228031877441855188993,[3,45172793749573344139,90345587499146688311,135518381248720032467,180691174998293376629,225863968747866720751,271036762497440064883,274601767905332863271],288,0xede300020003007101070a99ec620002000200130859eef10002000200020003000500050005000500e9edeb00020005000b001f00b516bdebe200020017ece20002000300050005ede60002000300030007000700130295ee65000200020002000300030013ec65000200020003ec620002000300530095ebe300020003ece300020003000509fdec670002000500071b55ec6200020002ebe200020005ede60002000200030003000300290029eee6000200020002000b000b000d004f0329b7a9f1650002000200020002000200020002000200020002000200020003ed62000200020003000717e1ec6b00020003001dece30002000200020025ee63000200020002000200050007000700b30003ec6200020003ece30002000200020002d34bec67000202dd03dfede300020002000200020002000b4273ece7000200050007eb6b0002ec6700020007004706d3ebe50002078debeb00020005ec62000200030003ece200020002000b003500e5ece20002003d1709ed6d000200020002000300058963ed6200020002000300030007ec6200020002000339a7ebe200020002ed6500020002000306fbb6edec62000200053d03ec650002000300170827eee3000200030003000500050005003b3847eb710002ec620002000d0269ec66000200020003ec620002000300034291ede30002000300030e1d1b7f3899ece20002000300030025ec6600020002000313f9edeb00020005000b001f00b516bdebe200020017ece20002000300050005ede60002000300030007000700130295)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group13 {n : ℕ} (ha : 228031877441855188919 ≤ n) (hz : n < 1869500687573767695959) : Ladder.Covered n := by
  exact checked 228031877441855188919 1869500687573767695959 [
    (389934510425572204067,66129244458138173772,323805265967434030393,[3,64145367124394028611,128290734248788057169,192436101373182085747,256581468497576114329,320726835621970142929,384872202746364171491,389934510425572204067],278,0xede3000200030003001100a3ede500020002000300030003001d0049ed6300020002000200028341ee6700020002000200020003000500050035ebe20002000ded6200020002000500b5157def65000200020002000200020003000300110035ece20002000200030003ece2000200020005001d008bede20002000200030481055d4409ec6500020007010dede50002000200020003000d0011003bede3000200020002001700bfee010002000200020003000300030a99ece200020002001106a3ebe20002004304c7ede50002000200020003001f569bee6600020002000200070017003b00e3ed65000200020003000b002500e90003ece2000200050013ec62000200070029ec65000200030003aa6bece20002000200050083ecef000200030005000d02ddede30002000200020002006d68bdece200020002000d00b5ed6300020003000b001300bf04c1ed6200020003000301a506a3ebe500020011ee6300020003000300030003011502094973edeb000200020002000301a506a3ebe500020011ee6300020003000300030003011502094973ee6d000200020002000200030053ece200020003000b001d0125ee63000200030003000300030003000bebe2000201bb7663ece200020005023302d7ede3000200020002009700c50d8bed630002000200020002001101a3ebe20002000ded6200020002000500b5157def65000200020002000200020003000300110035ece20002000200030003ece2000200020005001d008b),
    (553707004804311983561,93903527130556077030,459803477673755906623,[3,91086421316639394823,182172842633278789571,273259263949918184429,364345685266557579209,455432106583196973941,546518527899836368699,553707004804311983561],276,0xede20002000200030011001d7c31ebe500020011ece300020003002903b3ec6200020002000b20ffeee30002000200020005000d002500711b41eee60002000200030003001d001f0053006b007fed6200020003000300070089eee200020003000300050005000b006d00a7eee7000200020002000300030003000300e5095fed650002001f0ddb8551cf9bee6500020002000200020003000b000b00efec63000200030101ed6300020002000501a30ab5eb650002ec62000200050005ec62000200020029ebe200020002ed620002000200030003001700ef0003eced00020003000bec6200020002000bec6500020007001d00d3ece300020003001105b3ebe2000201330fa7ed6200020005001100dfed6a00020005000500050013014bed6a00020002000200030003ec6500020011026b07e1ece2000200020007ebe200020002ede30002000300030007000b00890623ed6300020002000200020011ebe50002000beeed000200020002000200030005000500110043ee63000200020002000d0011004938ffece2000200070007a0f1bb2dece3000200020005001feb650002ec6200020035ed620002000200030003011b04ffef6700020002000200020002000200020003006d18d1ed6200020003000303e5ebe50002000bec620002000200031ca3ebf300021d3feee50002000200020002000200020003000d01a5eee30002000200020005000d002500711b41eee60002000200030003001d001f0053006b007f),
    (786263946822121899407,133343008525389913656,652920938296731985807,[3,129342718269628216321,258685436539256432611,388028154808884648899,517370873078512865161,646713591348141081419,776056309617769297699,786263946822121899407],291,0xece20002000300030003ec65000200071835ede60002000200030003166d40b1bf89ece50002000b0067ebe300020003ec630002000300b52905eee5000200020002000300030007000b001d7b35ee7300020002000200020003326bece200020002000300030c0bec62000200020007ed6a00020002000200030035ebe200020002ede3000200030003000700070007000ded6200020002016f05654ee9ec670002004f00fbede600020003000300030005000b00a3ede3000200030003002507cdece700020002000200032a97ede300020003000300030005002beceb00020005000b000d00710003f26d000200020002000200020002000200020002000200030005000b001317d5ebe5000200f1ebe200020005f0e500020002000200020002000200020002000200020002000300dfece3000200030005ed62000200030003000b000bcfc5ed62000200020003000303f1ebe700020007ede300020002000200020002000208efece20002000700b316edee67000200020002000200020003000deee500020002000200030003000300070053ece200020003000500050463f1810002000200020003000300030003000300050007003d00a7ab73ece30002000200020067509febe200020043ed650002000d000d00590a57ed6600020002000300030003ed62000200020005000d0083405ded6300020003000700170067efe6000200020003000500050007000d0017017f04936c31ece50002000b0067ebe300020003ec630002000300b52905eee5000200020002000300030007000b001d7b35),
    (1116494804487410936177,189347072106053035326,927147732381357900887,[3,183666659942871444281,367333319885742888569,550999979828614332893,734666639771485777199,918333299714357221493,1101999959657228665807,1116494804487410936177],305,0xede20002000200030003000dec620002000b00b547cbede6000200020003000500050011ece2000200020003001d47bfede3000200020002000200110011ec6600020003ece3000200020002001fbe7feee30002000200020002000200020067028d0305ed630002000300b50115ece50002000200020003ed620002000200030003004f0053ee6200020003000300030003000d000d5d79ed6500020007001d0f0bed670002000200030005000504fdece50002000d000d02bd1ebbec650002000bed670002000200030003000d016fece2000200020003ebe200020002ece6000200020003003500a3ece500020003001700670d8d0003ed670002000200020005ec63000200030005732bed6500020002000200020003ece30002000300030003ede30002000200020007004f006b1087ede3000200020002000b002b01ebed620002000200ad00d36997c3adece2000200020011eeed0002000200020002000200030007000b0cf7ebeb00020005ebe300020003ec63000200020002ece30002000200020053ecf10002000200020003a8a9ece70002001d0035ebe3000200034e2bed62000200020005000710e7ec62000200050005ec62000200020007092bed62000200020007ebed00020007ee63000200020002000200020002009d05a761b5ee650002000200020002000200030003575fec630002000300c1ee6200020002000300070007000b5e8bee6e00020002000200030003000d000dede300020003000300050007000d003dede3000200020002000200110011ec6600020003ece3000200020002001fbe7feee30002000200020002000200020067028d0305),
    (1585422622372121404517,268872842390594397186,1316549779981527007387,[3,260806657118876565377,521613314237753130721,782419971356629696007,1043226628475506261313,1304033285594382826589,1564839942713259391871,1585422622372121404517],297,0xede5000200020002000200020003eee70002000200020002000200030003a793edea0002000200020003000b052fedeb0002000200020002000300036781ece2000200020047ebe60002000574ddede7000200020003000300032113ece3000200020007001f5bd5ebe300020003ece30002000200020002eee70002000200020002000200030003a793edea0002000200020003000b052fedeb0002000200020002000300036781ec6200020007ec63000200020002ec670002003b00ad1655ede20002000300030005001d00efec620002000300170581ec63000200030003ec62000200026ff5ede2000200020011003d0295121fc3ef0003eee300020002000200020002000200020017ee6b0002000200020003001d0043269fee6300020002000200020007000b00171a7deee7000200020002000200020003000501f3ed62000200030005002900bfece30002000200020ed1ed630002000200020002003d0139ede500020007000700430355ec630002000300036727ec6200020005003dee6d000200020002000300050005000b0049ef63000200020002000200020002011b04191337ee670002000200020002000300050199ebe2000200026f0ded630002000200070ae5ec62000200020007ed6e00020002000200030005051bee770002000200020002000200030005eb620002ed6200020002000d0013001300d3ed770002000500890241ec6200020011001166c5ee6b00020002000200020003000501f3043fece2000200020047ebe60002000574ddede7000200020003000300032113ece3000200020007001f5bd5),
    (2251300123768410855311,381799436194643159352,1869500687573767696061,[3,370345453108803864613,740690906217607729231,1111036359326411593903,1481381812435215458477,1851727265544019323071,2222072718652823187667,2251300123768410855311],270,0xece2000200030003ec620002000d00111459ec6500020013ebe3000200032addec6b0002000501191e2fec6d00020005002fed6200020002001101c1ece200020003000300070283ece6000200030025016f5cd7ede700020002000200020003001fee62000200020007004301e706232011ebe2000200053229ee6200020002000b00110017006dece3000200020002000275e5ed660002000200030003002fee6a0002000200030003000300030005038bed62000200020005002fede3000200020002000200020035ecee000200030005001f0175ec62000200022d43ed650002000200020003000303f50003ede2000200020003000301fdebe5000200071511ed6a00020005001300c1032b2329ee6600020003000500070007000bece2000200030003000d0b29eef1000200020002000200030005000b06833cd1ed63000200030017993ded66000200020002000200051a87ec7d0002000506535b25ec6200020002ee63000200020002000200020007000d0959ec620002008905fbece30002000300030003ed63000200020002000d0011052fed7100020005000d01afece20002000200030007ebe200020053016fece20002000200072dc74ce1ed650002000300170c11ece200020002000d00e30557f0ea000200020002000200020002000200020002000200020003cd63ec6d00020005002fed6200020002001101c1ece200020003000300070283ece6000200030025016f5cd7)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group14 {n : ℕ} (ha : 1869500687573767695959 ≤ n) (hz : n < 15326948407597052655743) : Ladder.Covered n := by
  exact checked 1869500687573767695959 15326948407597052655743 [
    (3196846175751142342451,542155199396393049468,2654690976354749293097,[3,525890543414501258003,1051781086829002516013,1577671630243503774017,2103562173658005032029,2629452717072506290081,3155343260487007548089,3196846175751142342451],273,0xebe300020003ed62000200020005024b1241ee630002000200020002000200020011ee6200020002000700070007000701610a49ede2000200050005000bece3000200030005000d01a3ece2000200030003000b36e3ece30002000300030005ed650002000200020003000307b5ede20002000200030003ed63000200030003000301b70209ec650002001100b30281ed6a000200020002000300290751ed630002000200020007011bebe200020007ed730002000d0013001f0685ec6200020011002bec630002000300053235ede300020002000201332417a8a9ee6a00020002000200030003000301df664d0003ed620002001100170bf516e5ec63000200030005ee6500020002000300030003002900b50617ece200020002000d11abee6300020002000d0043006700fb010dec630002000300130653ee63000200020002000200020002ec620002000200970115eee300020002000200050007004300ef02c5b50def66000200020003000700070013001306a33badece20002000b003d012503cbee710002000200020002000200030005ee63000200030003000300050125ede70002000200020002000300038041ec620002000300596b23ece3000200020002000dec6200021cc9ec6200020002002b021dede20002000200030003000b05e7906dede2000200050005000bece3000200030005000d01a3ece2000200030003000b36e3ece30002000300030005ed650002000200020003000307b5),
    (4539521569566620815727,769860383142877770240,3769661186423743045553,[3,746764571648591437141,1493529143297182874321,2240293714945774311553,2987058286594365748693,3733822858242957185837,4480587429891548623009,4539521569566620815727],286,0xece20002000300030089ed620002000200030013ece2000200020007000d25b1ed66000200020003000505656c5fece5000200130551ec6d00020003000521f5ec6200020003ee72000200020003000300050005000b002bebe2000200053379ee6700020002000200020003000b5fd5ece50002000b00171871ef6b0002000200020002000200020003000d003d02d7ed6200020002002508ef0dbdeee200020003000300050007000b001d06852c69ede30002000200020002000dece20002000200070017062fed6600020007001300a72f6f80bd0003ee620002000200030003000500110011eee30002000200020007000b006500e35d6da603eee300020002000200020005001d0067ece200020002000b001d0265ece50002000d0035040f15cdf06f000200020002000200020002000200030527ebe5000200071511ebe200020002ece3000200030007000b0125ec6d00020005001f015dece2000200020003ebe50002018dc623ed650002000200020003ece70002000500050025002fece70002000200020003eb650002eb6500027883ece200020002000d0011ebe700020125ebe500020003ede30002000200020002002f5e2deb620002ec63000200020002ed6300020002000200170047013deee7000200020002000200020003002902ddece60002000500a30bc3ec63000200020002ec6200020007001dec6300020003000d04e1ece5000200130551ec6d00020003000521f5ec6200020003ee72000200020003000300050005000b002bebe2000200053379),
    (6446120628784598406647,1093201744062887684328,5352918884721710722373,[3,1060405691741001053933,2120811383482002107747,3181217075223003161561,4241622766964004215371,5302028458705005269171,6362434150446006323021,6446120628784598406647],249,0xed620002000300670185ec620002000300470191ed62000200030003000363efed6b000200020005000d00130017ec6500025c6f6409edea00020002000300030003079fece700020005000700134a23edf3000200020002000300031d9fede3000200020002009d01a51fb5ece30002000300050007332bed620002000200070043ed63000200020002001300f10851ebe200020059ed67000200020003000d000dec620002000500050989ed620002000206c51fe7ebe20002000253b9ed63000200030005004f006b10fd0003ece200020002000b0013ebe200020859edea000200020007000b0161b387e801ec6200020065011bef6300020003000300030003000300030005000dec620002001f05adebe50002000bedf70002000200020002000300050337ef630002000200020005003d005301cd0923883dee6c000200030003000300050007000d0011eee7000200030003000300030003000506b9ece3000200030011001decf50002000300051619ece3000200020002000d4be3ed620002000519454919ed620002000200050007000d00c5ed6b000200020003000500490ae5ed62000200020005000babb9ed62000200020005000d0035ee6300020003000500070007000703351613ec6500025c6f6409edea00020002000300030003079fece700020005000700134a23),
    (9153491292874124430131,1552346476569297014508,7601144816304827415673,[3,1505776082272218104123,3011552164544436208217,4517328246816654312413,6023104329088872416513,7528880411361090520601,9034656493633308624727,9153491292874124430131],290,0xebe500020003ee620002000200030005015d58c1ede300020002000200020002000d076dece200020002000300471297ed6200020005000d03977d45ebe200020005ede6000200020003000700071567ebed0002000714b1ed620002000200030515ebe20002004304a3effd0002000200020002000200030007000b00110011edeb00020002000200030003000512b9ed630002000200020007001ded620002000200030377edea00020002000300030003000500efebe200020002ed6600020003000b000d006b2ba5ed650002000200020003000bebe50002001fed630002000200020005000decf10002000200020003ece20002000700d3a0d9ed65000200020003000d002500350003ece2000204a36c77ac8bece20002000300070be10fd1ece3000200020002ebe700020005ece500020003000302830419ece5000200020003d085ec63000200020002ec670002000700170757ebe200020002ed630002000300030017ece2000200020003020bece200020002000300470047ee6300020002000200020002007f01df0e6bf16300020002000200020002000200020002000b001101910a630d85eee700020002000200020002000300030017141beee300020002000200050005001d37f1eee50002000200020002000200020003000b1147ec6700020005003d3e23ef6500020003000300030003002b01c102dd9749ec6200020002000dec76000200030003ec660002000200032363ed6200020005000d03977d45ebe200020005ede6000200020003000700071567ebed0002000714b1),
    (12997957635881254425671,2204331996728400405576,10793625639152854020179,[3,2138202036826548393517,4276404073653096787043,6414606110479645180579,8552808147306193574047,10691010184132741967461,12829212220959290360881,12997957635881254425671],277,0xed63000200030dc7ec630002000200052a83ed670002000200020003002b0065edec0002000200020005000b000d127dec6e00020005ebeb00020003ebe200020017ebe20002000345e3ed65000200020003000b7885eb650002ebe5000200597633ee6500020002000200030003000316bdec6500020007ef7500020002000200030003000300030003000b0011ece2000200020005044fec620002000200031df9ed62000200020007021dec650002000300251d39ed66000200030003001d35bdece20002000300030007023bebe2000200fbee62000200030007000b00a300fbede50002000200020003000300110257ec6200020003000d4db30003ede200020002000300130071a8b5ed6b000200030003000516dbec620002000200891a03ec6200020059eceb0002000500050061ebe5000200590f4fece700020011006100a7325dece7000200030007ede5000200020003000300070ad923efed63000200020002003d0059ed620002000200030007000703a1ede300020003001f00951b9d4021ec65000200070047ec65000200020003ece20002000200050047009dee6600020002000300030005000b017bede2000200020003000d2eb1ebe50002000719a9ed6e00020002000300070017002bf0670002000200020002000300030005000d0191022305dbece200020005000d0b1b2c0fec6e00020005ebeb00020003ebe200020017ebe20002000345e3ed65000200020003000b7885eb650002ebe5000200597633),
    (18457099842951380347967,3130151435354327692224,15326948407597052655839,[3,3036246892293697861463,6072493784587395722933,9108740676881093584403,12144987569174791445897,15181234461468489307393,18217481353762187168873,18457099842951380347967],352,0xece20002000304bded63000200020002000200054fafebe200020049ec620002000202ddeeeb0002000200020002000200030003000509d9ec650002001fece60002000200020005ee6b00020002000200030005000500050049ede5000200020002000300034b13eeed000200020002000200020002000300250d81eff300020002000200020002000200030007000b03cbed620002000200030003ece2000200050005003b065bece7000200050005002b0d85ece200020002ebe500020007ec620002000200950971c149ec63000200030005ed6b00020002000200050007ece3000200030005003b0137ebe7000203fbeee2000200020003000300050005001f0035ece200020002000300adec620002000712fd8c9f0003ece50002001d0257ed620002000200050007000700e3ee6200020002000300030005000501bbebe200020005ede20002000200030003000700110017ebe200020002ee6500020002000300030007ebe50002006101f7ece20002000300030003156bee7700020002000200030003000d014b02a1ebe20002000bece20002000300050283ef660002000200020002000500050005001ded63000200030005000500050059ede700020002000200030003000d1723ec63000200020002ece30002000200020002ede300020003000501cd3f59ec6b00020005000d023bee65000200020002000200020002000373f3f0670002000200020002000200020002000200030003003bed650002002b006d0133018ded620002000500050007016f02f9ed63000200020002002bef63000200020002000200020002000200020002ec63000200020002bc99ed63000200030007001f0035ed6200020002000500070035020bec650002001fece60002000200020005ee6b00020002000200030005000500050049ede5000200020002000300034b13eeed000200020002000200020002000300250d81)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group15 {n : ℕ} (ha : 15326948407597052655743 ≤ n) (hz : n < 125656732329964838480963) : Ladder.Covered n := by
  exact checked 15326948407597052655743 125656732329964838480963 [
    (26209081776990958286531,4444815038203147024956,21764266738787811261619,[3,4311470587057052614271,8622941174114105228573,12934411761171157842853,17245882348228210457071,21557352935285263071301,25868823522342315685517,26209081776990958286531],277,0xece30002000300035461ec6300020003002bebe200020013ece20002001313f914b71a11ebea00020005ece500020002000303f5ece200020002036d946ded62000200020005000b0029ebe5000200073209ede50002000200030007000dec63000200030007083feb650002ebe2000202e3ede20002000700290029003b0065028dede3000200020002003b06fd5125ec6a000200030003ece2000200020005009debe50002002bece300020002001f00250043ee63000200030003000300070083843beeea000200020003000300050005000703d7ec66000200030007c2ff0003ed6d00020005001119cfed630002000200020017003b00e3ece70002000200030005ebe200020cf70f47ed62000200020007000d0013ec660002000300f1efeb0002000200020002000300030005000700135215ece200020002000300032e7feee200020002000300030017016104cf2b27ec66000200030007ec620002000303ad359beee300020003000300030005001d00b502f9ed6700020002000200030061ee6b000200020002000300050059026b040feee200020002000300050005000d031d11c3ee6500020002000200030007061f08e109f5ec6200020002ec6200020002000beee30002000200020002000200020002000201a5ec6b000200050883ede7000200020002000300030ce3ec62000200030005224febea00020005ece500020002000303f5ece200020002036d946ded62000200020005000b0029ebe5000200073209),
    (37216896123327156163241,6311637354248466359910,30905258769078689803439,[3,6122288233621012369211,12244576467242024738431,18366864700863037107547,24489152934484049476711,30611441168105061845837,36733729401726074214983,37216896123327156163241],313,0xece20002000200031c81ede2000200030007002b01c102c5ed620002000b000d0011017f018ded6300020002000200050013ec62000200030047eee700020002000200020003000d0167ece700020002000200030bdded62000200020003000300a70493ee620002000300030003000700adece20002000200050029ec620002000300031069ede5000200020002000200020003ec6500020002000bebe200020002ed67000200020002000200032c35ec650002000bebe20002004fece500020017001700610083eceb0002008901b707790d85ec670002ed63000200020002000203298357ed63000200020002000200170119ec650002000d0c0710c10003ec62000200050007ede30002000300030013ec6200020002002b015dec630002000300530277ede300020003000300050005002f0281eee3000200030005000d000d001d01dfece3000200020002000beded000200020002000300030003067fec630002000300e50fa3ede200020003000300070035008bed6200020002002523ad75f5ed63000200020002000200023b2ded67000200030005ec67000200020003ec6200020002028d0c2feb670002860fece7000200030003006debe20002001d042dece200020002ebe5000208adec62000200050005ebe2000200023c0dece3000200020007000701b1ede70002000200020003000b00590119ec65000200956a67ede3000200020002000200050445ec63000200020002ec620002000202d7ee6a0002000200020002000300030007089fed6300020002000200050013ec62000200030047eee700020002000200020003000d0167ece700020002000200030bdded62000200020003000300a70493),
    (52847992495124559434837,8962525043032820171826,43885467452091739263121,[3,8693649291741835566683,17387298583483671133363,26080947875225506700051,34774597166967342266723,43468246458709177833439,52161895750451013400213,52847992495124559434837],327,0xee6500020002000200020003000d01e7ec62000200020007ece300020003000518dfee6500020002000200020003000b0017ebeb0002000dec650002000b001f0097ece200020002eb620002ee63000200020002000200050005008b00c7ece3000200030005000b1e2bece30002000200020b93269bece300020003ed660002000300030011001152bb3127ec63000200020002f0630002000200020002000200020002000200050005001f0fa3ece2000200070013ec6500020003000dec6200020002000b07cdeb6d0002ece7000200070013017bef6b0002000200020002000700070007001100170043ee670002000200020002000300030005ece30002000200050017f16a0002000200020002000200020002000200030011002903712acd642b0003ed620002007100a301a50397ed62000200020003000501d3ece60002000200030003ece300020002000200830241ec62000200030003ed7100020002000200020003eced00020005025169d3ede30002000200020002002b0185eb620002ec620002000200290593ed62000200050005010f1e01ece70002000500050097ef63000200020002000200020002000d001f00434b07ed62000200070043011bece6000200030005001100e5eee300020002000200020002000b000b003bece200020003000b000b1a6bec6600020003ec66000200050c73ebe3000200032735ebe50002eb650002a10fed65000200020003000d001d13c3ede20002000200030003006d0761ee65000200020002000200030007000bece20002000200050011ed65000200020002000305dbec630002000200024c01ece200020002eb620002ee63000200020002000200050005008b00c7ece3000200030005000b1e2bece30002000200020b93269b),
    (75044149343076872878061,12726785561106605647962,62317363781970267230159,[3,12344981994273407478551,24689963988546814957159,37034945982820222435753,49379927977093629914333,61724909971367037392867,74069891965640444871397,75044149343076872878061],313,0xede5000200020002000300039b45ee6500020002000200020003000300b5f0e700020002000200020002000200020002000200030035003dece3000200030003000508cbed62000200020005023bece3000200020002000537d5ed6200020002000300030b7bec6200020029047f047fede300020003000b000d8d915347ece2000200020005ec6500020003004f00a3eb6200028f15ec6200020007ed6700020002000200020003ec6200020005004f0067ece7000200050035010debe200020003ed660002000300050005002feb650002eb650002de3bece7000202810599ed63000200020002000b000d4bd9ece3000200030133019907eb0003ed6d0002000500050047ece300020002000b001302a5ee630002000200020002000d000d0f31ee6e0002000200020003000300030005021dede3000200030003005900fb03aded6a00020002000300d300e3ed63000200020002000b02b3074bee650002000200020003000d19c7ec6300020003001312bfec62000200070013f06300020002000200020002000200020005000500130013006bec6200020002ece30002000200020002ece30002000300030003ed6e0002000200020003001f006becf300020005000d1eddece700020005002b00fb0653ed620002000b0011ed630002000200020002001300c7ed6d0002000200020003009706a1ece200020003000306bb37dfede60002000200030007001dee8700020002000200030005000b00110335ee6300020002000200020005000700f1ebe20002001feb620002ec670002000200051343ed62000200020005023bece3000200020002000537d5ed6200020002000300030b7bec6200020029047f047f),
    (106562692067169155285327,18072035496771379174872,88490656570397776110541,[3,17529874431868237799629,35059748863736475599353,52589623295604713399131,70119497727472951198823,87649372159341188998489,105179246591209426798189,106562692067169155285327],321,0xede3000200030003001f003b0bcfec6500021bd1ebe600020003ece3000200020002000b033ded670002000200030003000d016febe50002ee65000200020002000200030003000300b5ec67000200050463ed660002000200030287d387eb620002ee66000200020002000200020005000b0029ef7100020002000200020003000700290971db91ee6700020002000200050005002b020b3173ec62000200020025edfd0002000200020002000317f3ed6c0002000300030005741bede500020002000200020003001ff063000200020002000200020002000200020007000700070007eee200020002000300030005001102a1ec6200020002015d1c2dec620002008301f77e7d0003ee620002000200030003079f094dec63000200030003ef6d000200020002000200020002000300050011002bec650002000b001d32cfede50002000200020003ec6200020002002503e5ece300020003000500170551ed6200020007000b001f00e525abede300020003000500070049ede60002000200020005000d003b00e3ef630002000200050005000500110011001100ef0347eb650002ebe200020005edea000200020003000300030005ee6300020003000300030003000500b3ece200020002001108bded6500020002000200020003ece7000200020003000d9991edf60002000200020003ede30002000200020007001100c104d54b85ed6200020002000b001300493533ee66000200020003000d01079929eb620002ece2000200020005000d0209ede50002000200020003000b02e304d5ebe50002ee65000200020002000200030003000300b5ec67000200050463ed660002000200030287d387eb620002ee66000200020002000200020005000b0029),
    (151319022735380195350937,25662290405415356869974,125656732329964838480999,[3,24892421693252896163893,49784843386505792327831,74677265079758688491717,99569686773011584655629,124462108466264480819591,149354530159517376983533,151319022735380195350937],299,0xed650002000200030067ebe700020007ece200020002000d02cf0a3def67000200030003000500050007000b002b00650251ed63000200020002d483ece200020002001f002b00e5ed6600020002000300050295ece2000200020025008b015dec6200020003ec620002002b006701cdee620002000200030025004700670cb3ee65000200020002000200030003001100efebe500020007ee65000200020002000d00130277eee50002000200020003000300030003003b0355ec6b000200050043ece200020002000300071273ed730002000d00130013ebe300020003ebe500020035ed63000200030005000500110025ed6200020002000500050065ec63000200020002ee6e000200050005000700070007000700170003ede200020002000300070043ece5000200020003003b06fbed660002000300030007a7fbec62000200030125016fed730002000501eb0551079fedee0002000300030017003518f56a67ed6200020002000b000d0d2dece2000200051675952ded63000200020002000500135a9dee660002000200030003002b00831127ed620002000200030005008bec63000200030005ebe200022f574807ec6d000200050011ed650002001100bfef670002000200020002000200030003000500050011ee6500020002000200020003000d0029004fec6200020002003b078bed6500020002000300030101ee62000200050007000b000d0397ec6c0002000300110509ed6a000200020007000d002503dfed63000200020002d483ece200020002001f002b00e5ed6600020002000300050295ece2000200020025008b015d)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group16 {n : ℕ} (ha : 125656732329964838480963 ≤ n) (hz : n < 1030186437635430087727127) : Ladder.Covered n := by
  exact checked 125656732329964838480963 1030186437635430087727127 [
    (214873012284239873587817,36440452375689803374110,178432559908550070213809,[3,35347238804419109272967,70694477608838218545869,106041716413257327818761,141388955217676437091753,176736194022095546364857,212083432826514655637867,214873012284239873587817],297,0xed660002000200031345ed6e000200020003000500070883ebe2000201ebede20002000300030007005301d3033bed63000200020002000ded6300020003000300350137ece500020002000300130151ed67000200050005000d017bece3000200020002000259d1ece200020003001d002bede70002000200020003002903fbebe500020007ece200020002001f008bece20002000200030007ec620002000200173bffebe500021dd7ed6300020002000200020002ed62000200020059016fecec000200030005000b03cbebff0002006bbfa1ede30002000200020002ebf1000204b11607ebe70002006d038fece300020003007102b322910003ece500020095ece5000200070007000b0115d939eee3000200020002000200020002013d017b03a1ed6200020002001d09eb283febe20002010dede2000200020003000300050833ec66000200020003254feef6000200020002000300030005ece30002000300050005dd87ec62000200020133038beb620002ed6300020002000200050005eb62000297cdede500020002000200030013ede300020002000200020007001f00c1ede2000200020003000500070305eced000200050011040f1f85ed66000200020002000b0ae5eee300020002000200020002000b000d1d7def6b0002000200020002000200020003001f0049bb69ed620002003d00f12051ede200020003000300030005001f03e5ece200020003000505d10923ed63000200020002000ded6300020003000300350137ece500020002000300130151ed67000200050005000d017bece3000200020002000259d1),
    (305119677443620619226527,51745442373479521200888,253374235070141098025729,[3,50193079102275135564871,100386158204550271129849,150579237306825406694729,200772316409100542259641,250965395511375677824603,301158474613650813389641,305119677443620619226527],360,0xebe200020003ec650002007fece600020005001700c5011bed620002000300030003136deb620002ee630002000200020002000200020007ed6a000200030003000500070067ec650002000b00bfebe20002000bed62000200030005001febe20002000d1ec5ec630002000300bfebe500020007ece3000200020002004f06adef85000200020002000200020003000300030007ee6300020002000200020005002fede500020002000200030003000303fdede2000200020003000700070977a6cfece20002000204b1ebeb0002000bedf60002000200020003001d013d0a63ec650002002b007febe2000200077db7f0e3000200020002000200020002000200020007000b00250035ede30002000300030003000d0a63ece3000200030005001febe20002001dede2000200020003000500050007001f0003ef6300020003000300030005001f06490f0deceb0002000200020003ebe2000200130683ece3000200030003000d0a9fee670002000200020003000300030003ed670002000500050025ed6a0002000200020003002500c7ed6200020007000d001f010dee620002000200030003000300070007003bece30002000200020013ed620002000d002b09a3ec6700020007001f01d3ec62000200030003ec62000200020003ec6500020017003b0bcfede30002000200020005ece70002000500050007023988edede3000200020002001300350083ec6b0002000500072605ece5000200030003016feb620002ece2000200020007ece300020003000500073ab7ef670002000200020002000200020003002b029599d7ee6d00020002000200030005ec6300020003004700dfecee000200050007001f001fec6300020003015bec62000200030005ecf10002000300030005ec6a0002000300030f29ec650002000b00bfebe20002000bed62000200030005001febe20002000d1ec5ec630002000300bfebe500020007ece3000200020002004f06ad),
    (433269941969941276099217,73478528170340919952062,359791413799600356147187,[3,71274172325230692353581,142548344650461384707143,213822516975692077060721,285096689300922769414237,356370861626153461767767,427645033951384154121331,433269941969941276099217],304,0xede20002000200030003001156d5ed660002000300070013049dee62000200020003000300050059014b18e5ede3000200020002000200130025ebe500020003efee00020002000200030005000b0017001d00250f4dece200020002000504250943ed6200020003000b033dede70002000200020002000300050d8bec620002000200efece2000200020005002bede30002000200020002000200431517ec650002469dece2000200030007000ded65000200020002000300034baded6200020002000300050011ef6500020002000200030003000300030007001300b3ede300020003004704b10f53ece3000200030005000523a7ece20002000200030003eee60002000200020002000200020002000516330003efe70002000200030005000b00a30107015107eb0989ede50002000200020002000200033d79ee66000200030007002b00491fd39247ef6b0002000200020003000500050005000700470949eee3000200020002000200050007003ded62000200020005000b002f871dec6b000200020003ece50002000200020003ebe50002070941e7ee6200020002000301151e25ebe7000200071f01ece600020003000300032e01ece300020002000700290089ec65000201e7ebe5000200076179ebe200020003ed6200020003008b00c55cc9aeb9ece30002000300050047eee300020002000200020005000700c1045dece700020007001700a7ede3000200020002000200020002ed620002000200030003001f01b1ede3000200020002000200130025ebe500020003efee00020002000200030005000b0017001d00250f4dece200020002000504250943),
    (615243317597316606643847,104339510001884105650464,510903807595432500993413,[3,101209324701827582481023,202418649403655164962029,303627974105482747443031,404837298807310329923981,506046623509137912404947,607255948210965494885959,615243317597316606643847],315,0xec6300020003ece30002000200020007ec63000200020002ebe200020002ef650002000200020002000200030003000700170025ebe200020003eb620002ed6200020002006700e50185ebe2000200051d95ed650002001101250265ec66000200030005ec6200020002002f06fbed62000200020005000b0d553401f06b000200020002000300030003000d000d004700b3ee6b0002000200020003000500070007000debe500020097ec63000200020005ece300020002000202390277ec6200020002000bed630002000200020445eb620002ece200020002000b0049259dec6500020003002bec71000200030ef91105ed62000200020011d0813ab7ece50002001100bf817fa9eb0003ebe50002035feee500020002000200020002000300030013ebe2000227a7ed6c000200030005002f006bec62000200020005ede30002000200020002000d001d001dec62000200020251ec6200020013188fede50002000200020003000b78adee6300020002000200020005000700c5018defee0002000300050007000700070007000b002f02efeee5000200030003000300070067015b02a504a3ece200020002000504ebed6600020002000300050011ed630002000300030013001dec62000200030083ee6a0002000200020003002900350089011bece200020003004f096bec67000200070043edee0002000500050007004919edef6300020002000200020002000200020007000d00efece30002000300adec620002000200c701c9ede3000200020002002b00470f0dece20002000200030003ebe2000200470d0fed650002001101250265ec66000200030005ec6200020002002f06fbed62000200020005000b0d553401),
    (873645510988189575157007,148162104202675426829760,725483406785514148327337,[3,143717241076595164025101,287434482153190328050019,431151723229785492074957,574868964306380656099853,718586205382975820124721,862303446459570984149627,873645510988189575157007],336,0xede200020003000d00530455ee63000200020002000200050007001d0e35ed6200020002004300a700bf00f1ece5000200d3032beded000200020002000200030005017feb650002ed6200020005002500251c2def0b00020002000200030003000300030007001fede7000200020002000200030167ec62000200020c0bef6300020002000200020002000200020002014befe5000200020002000300030003000300030003000def6500020002000200020002000200030003000b0065ece20002000200110463ece5000200070089009def65000200020002000200020002000300250943ed63000200020002002b004f0053ed63000200020002000b0011ec8500020005000dee67000200030007000d0025044908adec63000200030003ec6200020002033704ff0003efea000200020003000300050005006100a700c12329ed62000200020011001304630f47ec62000202efece3000200020002017fec62000200030003ece30002000200020007136debe500020003ef630002000200020002000200020002001d02e302f5ede200020002002f0829ec6200020007000d03d7ebe200020035609dece2000200020005000b298fee62000200020007001300250049ede70002000200020003000300490139ede20002000300030007000d156b69c5eef10002000200020002000300050013ece200020003001d00d3ed670002000200020003000b03a9ec62000200020005ebe50002003decf7000200050011003b02c5ebe200020013eb650002ed6500020007000b003bed62000200020003000500050295ece300020002000201b1ede200020002001300170017006701b7ece5000200d3032beded000200020002000200030005017feb650002ed6200020005002500251c2def0b00020002000200030003000300030007001f),
    (1240576625603229192190811,210390187967799104463684,1030186437635430087727207,[3,204078482328765131329807,408156964657530262659623,612235446986295393989401,816313929315060525319181,1020392411643825656648957,1224470893972590787978859,1240576625603229192190811],321,0xede30002000300110011001100c1ece3000200020002ec660002000300a326cbec6b0002011501b12db3ec6200020005ee65000200020002000200030003000700e5ed6500020002000200030003ed6200020003000700070035ec66000200030005ec63000200020007ede200020002000300030005003bd1c3ede2000200020003009700d3010dede20002000200070007009decea0002000200030017020bede20002000300030005000b000d00d3ee6300020002000200020002002f00e9ec6200020002ebe200020002ece2000200030013003d18adebeb0002000bece20002000200030049ed630002000200020007000d0167ece30002000300137ca3ef6f0002000200020003000300070007000db21fece20002000200050007ebeb0002000babc10003ed65000200030003ef6500020002000200020002000300170061007f05bfe23debe2000201df13f3ec6500020089ece200020005000d00130097ee63000200020002000200070007a247ede300020002000200020005000dec7300020005000d038bef6d0002000200020003000300050005ece2000200020003006505c9c979ebe500021e2bed63000200020002000200021d09eee30002000200050007001f0565058158a3ede30002000200020002000d05c93605ece200020002363b982febe20002ec6300020003003555a9ec7100020005031310c9ed620002000d00470ac156ffeee70002000200020002000300030005023bebe200020005ed62000200020003000300430443ec6200020005ee65000200020002000200030003000700e5ed6500020002000200030003ed6200020003000700070035ec66000200030005ec63000200020007ede200020002000300030005003bd1c3)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group17 {n : ℕ} (ha : 1030186437635430087727127 ≤ n) (hz : n < 8445899209770377833179647) : Ladder.Covered n := by
  exact checked 1030186437635430087727127 8445899209770377833179647 [
    (1761618808356585449209637,298754066914274726244618,1462864741442310722965063,[3,289791444906846484457341,579582889813692968914643,869374334720539453371931,1159165779627385937829251,1448957224534232422286531,1738748669441078906743871,1761618808356585449209637],318,0xeee5000200020002000200020003000302c5ee62000200020003000500110017ebe20002023912fdece200020002000d002979cdece200020002ebe30002000385f9ec6d0002002f006b0137ed63000200020002052f142f30b9ece3000200030007ece200020005000d000d006dec62000200020067ee6d0002000200020003001100bf11a7ed630002000200020002002b08e9ebe20002000bede300020003000500c70125ec6200020003000383e9ef6500020002000200030003000b000b0047006d045decf10002000300490185ed62000200020005007feee3000200030003000300030005000500070013ede6000200020002000500470049763d0003ee620002000200030005002f00df01ebed62000200250409052905511aadece20002001100530151ec62000200070a6fece30002000200020002ee6500020002000300030003001f0049eb770002ec6200020007004907f7ee63000200030003000300050007000dede300020002000200020025eee3000200020002000200020002000d00130025ee6300020002000200020002001f009def6300020002000200020002000200020002000b00e9eee200020005000500050011017f17a524c5ec65000200030013ede5000200020002000200030003ece2000200070007001101c9ee6200020005000b000b003d04b188ebec62000200170043ee760002000200020003000500110011110bece700020005001d0043ebe200020002ed6a00020002000200030011ec6200020003ec6200020002000dec6300020003016703a9ec63000200030025ed630002000300030007000b011bece200020002ebe30002000385f9ec6d0002002f006b0137ed63000200020002052f142f30b9),
    (2501498707866351334533521,424230775018270111396518,2077267932848081223137117,[3,411503851767722008054637,823007703535444016109301,1234511555303166024163973,1646015407070888032218623,2057519258838610040273281,2469023110606332048327919,2501498707866351334533521],330,0xece60002000200031b55ece20002000200110011ece30002000300071c2bece20002000200058f99ed66000200020003000300050283ee630002000200020002000501f340b7eee600020002000200020007000d002bec620002000200e30239ece2000200020017001f0029ede200020003000d000d000deb650002ebe50002000b3139ee6500020002000200030017008b0a39ed62000200020003000b0025015dece70002008b18fded630002000200020002003b1d5dede2000200020003000300030003ed65000200020002000303d7654ded620002000200e3038fee62000200020003000500050005001d01a5ece30002000300030107ed6d0002000200020003002972fd0003ebe200020002ee6200020003004f004f01b762d7e189ebe50002000bedea000200020002000300070013003deee700020002000300050005000b001debe200020002ec630002000300070b9bec620002000202a5ebe200020013ece700020005000705e7062fef62000200020007000b00470067007f014bec6500020003000d2a2febe300020003ebe5000200533cb5ede50002000b000b000b13d9ebe500020007ece3000200020002000b0d21ebe200020003ec620002000b000bec63000200020002ece2000200020007006d033df0e7000200020002000200020002000200030005000d001f0035eced0002000300050005ed6200020003001f00250115ede3000200020002000200020071bd8bede300020003000300030003ec62000200130029ece6000200030005004f00dfece20002000200050005ed6500020002000300072e6fed630002000200020011001d002fee630002000200020002000501f340b7eee600020002000200020007000d002bec620002000200e30239ece2000200020017001f0029),
    (3552128165170218891348317,602407700525943554925690,2949720464644275336422657,[3,584335469510165248278079,1168670939020330496556073,1753006408530495744834023,2337341878040660993111947,2921677347550826241389897,3506012817060991489667879,3552128165170218891348317],335,0xed670002000200020003000df0620002000200030005000500050007000d004f0101ed67000200050005000b002f0053ebe200020013c4d3ed62000200020013004fed6d0002000200020003000305d1ef620002000300030005000b000d0017001f1d95ec620002000300050a57ec6600020003ed63000200030007001300130047ed62000200050005002f02f9ec7300020005009dec63000200030199ece3000200020002000b038bece500020007000b002fece20002000d0035006bebe50002ebe300020003ece3000200020002002f032bece200020002000b02e76cafef6300020002000200020002000200020002002febe200020053ece3000200030003ec630002000200027151ed670002000700110013007fece3000200030025002f003b0003ed6300020003000d003505bfed620002000300070007ece200020002000b001102c5ece30002000300110017ece300020002000200071253ed6d00020002000200030095ed6200020003000300170119ece2000200b3038b095fec6200020011004905adece5000200350259ee630002000200020002000500110011cec9eb650002ec650002000d00e3ede2000200020003000500050007038bedec0002000300070007059feb620002ec620002000200053611ece3000200030053ed6a000200020002000300110115ede200020002000300030005000500c5ed63000200020002000dede3000200030005001300130017142feb620002ed6300020002000206834ad5a6dfebe7000201d3ef6500020002000200020002000200030989eb6d0002ec6b000200130047023bef630002000200020002000200020002000200b5db25ed62000200020013004fed6d0002000200020003000305d1ef620002000300030005000b000d0017001f1d95ec620002000300050a57),
    (5044021994541710824844507,855418934746839848000748,4188603059794870976843803,[3,829756366704434652560783,1659512733408869305121513,2489269100113303957682263,3319025466817738610242993,4148781833522173262803733,4978538200226607915364597,5044021994541710824844507],310,0xebe300020003ed6300020002000201f31741eee2000200020005000b000b002b00530c25ece200020002000301370161ece20002001300a7ebe20002001febf10002001d12dfebe20002000dec620002000216edece500020003000d002b574dee6200020002000300030007000b2e39ece20002000d002bebe5000200ef11f5eee5000200020002000200030017001f001f003bede300020002000200020002000dec620002ec62000200039733ede300020002000200020002001300654283ee6b000200020002000300030005000726b3ed62000200030003002fec6d0002000500118c7bebe200020002ee6b0002000200020002000300030003eb670002ec67000200d319dbebe20002000520c50003ebe50002001dede3000200030011004701a504ebec6a000200030005ed660002000300050047119b328dee63000200020002000700970dc9ede70002000200020002000300130301ec6200020002ebe200020107010febe20002001f08c3ede6000200030003004f00530d4fef71000200020002000200020003000501df157dece3000200030017001d04c7f0650002000200020002000300030003000b0125ece300020003000300110151ece200020005000500050c6debe300020003ece200020002002f00490161ed6200020002009debe200020ef9eef1000200020002000200020003000500070013ec6300020003001d187ded6200020002000500110011085def6200020002000300030003000d048b0679ece2000200030005007f0ed1ebe200020e5943b5ece20002001300a7ebe20002001febf10002001d12dfebe20002000dec620002000216edece500020003000d002b574d),
    (7162511232249229370189441,1214694887340512583498078,5947816344908716786691419,[3,1178254040720297205993281,2356508081440594411986533,3534762122160891617979671,4713016162881188823972859,5891270203601486029966093,7069524244321783235959241,7162511232249229370189441],351,0xece20002000200030003eee300020003000300050005003d007100d3ec62000200027597ec63000200030007eb620002ec63000200020002ece200020002000500171fe7f06300020002000200020002000200020005004902f91f39ece30002000200020002eee500020003000300030003000300132a2f3db5ed6500020003000dece200020003000300050779ec62000200030067ebe2000200029fafed63000200030003003b00a7743febe50002ece20002000200030003ed6500020002000200020003ef63000200020002000200020002000b000d003b003debe50002ece5000200020003000d089fec710002000508211127ed630002000300dfebe500020003edeb000200020002000200030005ece500020003000b0029006b3209ec670002000701b7ec6700020005001d01d30003ef630002000200020002000200020005eb620002ece2000200020007001fede200020002000300030005004700a7ebe2000200590685ece30002000200020002ed63000200030003000500170065ebe200020002ede5000200020002000300030a75ede300020003004f00612fcfa5ddee67000200020002000200030005000d0029ece700020005002febe200020002ece2000200020003000d0b65ede5000200020003002b0335099bec63000200020002ec6700020005002b0481ed630002000300030003ece20002000200030003503fede200020003001100250557ecec000200030005000703dfeb710002d6afede2000200020003683beceb00020003000b0035008b46d3ec6300020003000bebe5000204e13173ede600020002000200050007000dede3000200030005031d1271ece30002000300030003402bec73000200030005ed620002000200030007002b00b3f06300020002000200020002000200020005004902f91f39ece30002000200020002eee500020003000300030003000300132a2f3db5),
    (10170765949793905703281187,1724866740023527870101540,8445899209770377833179701,[3,1673120737822822033998509,3346241475645644067997009,5019362213468466101995507,6692482951291288135994011,8365603689114110169992509,10038724426936932203991097,10170765949793905703281187],329,0xed670002000311812897eded000200020002000200030011ebe2000200024c1bede500020003000700070017001f0aabeb620002ede30002000200020002ec62000200030161038bece2000200030005009501f3eeeb00020002000200030005000500070059ece200020002000700130175eee60002000200030007000b00110017001dede20002000200030049011bebe3000200039a57ee6300020002000200020002000700130f29ede3000200020002007f007f0161ece50002000200030003ed6300020002000200020005ece200020002000b006bed6b00020003000300030a9feb620002db11ede2000200020005000500110013eceb0002009500c700efee6e00020005000700070007003b006beeeb0002000200030003000300070007000700170003ece200020002001305a7ed6300020003002b0035018ded67000200050007031d1381274defeb000200020002000200030007004708bf18d96011eee6000200020002000200020007000700610a49ebe300020003ede20002000500050005001d015debe200020002ed660002000200030003ebe5000202770e75edf3000200020002000300050047e161ee630002000300050017007f0745768bece30002000200050191ed63000200030007000b000b819bece2000200020003000dee6b000200020002000300030007eced00020005000500530061ec62000200070097ed63000200020043006502ab1a6bee6500020002000200030003000bec62000200026011ec710002001d0035006bed630002000200020002ebe50002000b1a7dec6200020002005901cdeb620002ede30002000200020002ec62000200030161038bece2000200030005009501f3eeeb00020002000200030005000500070059ece200020002000700130175)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group18 {n : ℕ} (ha : 8445899209770377833179647 ≤ n) (hz : n < 69243013551343035965879051) : Ladder.Covered n := by
  exact checked 8445899209770377833179647 69243013551343035965879051 [
    (14442487648707346093922597,2449310770833409572436698,11993176877873936521485977,[3,2375831447708407285263607,4751662895416814570527231,7127494343125221855790841,9503325790833629141054557,11879157238542036426318211,14254988686250443711581983,14442487648707346093922597],359,0xede5000200020002000200020003ec650002000bed66000200020003001300a700adee630002000300030003002b002b0f95ece3000200020002002b1d99ece20002000200110025ede2000200020005000d00a70107ece30002000200020002ec6200020003ebe200020002ee65000200020002000200020003000b0097ec620002001d003b095fee660002000300030029003debe200020003eb650002de3bec62000200020061026bedea0002000200020002000300a7ec650002000300110959ec6200020007000deceb00020005001dec620002000210fd903beee200020003000300030003000300030005ed62000200020003001100133ae5ed63000200020002ec6200020003003d0133ece200020002000300c500dfece200020002002f0455ec63000200030005ece60002000500290047008b0003ec63000200030003ece20002003500fb3b45ed62000200030007002b80ffece20002000200030199045deee30002000300030005000d003b026bede300020002000200020007000d1fe7ed630002000300030003010fec6200020003004905b3ee6300020002000200050007ecea0002000500050011009dede70002000200020002000300030313ebe50002ebe5000200073209ed6700020002000200030003ed62000200030003000300110047ee6200020002000300070007001d006beb620002ede300020002000200070295ece200020002000300033923ee66000200020002000200050007000d47b1ee6d000200030003000500c11741ebe200020003ebe5000200e501d3ec63000200030151ec62000200020089ec620002000200130427ec650002006106aded630002000300031d2187c7ece300020003006d0071ec620002000300070b99ece20002000200110025ede2000200020005000d00a70107ece30002000200020002ec6200020003ebe200020002ee65000200020002000200020003000b0097ec620002001d003b095f),
    (20508332461164431451674861,3478021294583441591296938,17030311166580989860378129,[3,3373680655745938343558033,6747361311491876687116069,10121041967237815030674217,13494722622983753374232309,16868403278729691717790379,20242083934475630061348491,20508332461164431451674861],324,0xeee500020002000200030003001d004902f5ede2000200020003003d018d0557ec65000200070011ede50002000200020003001d00250049eee3000200020005000d01670a132221ece500020002000300038923ec6200020005000beb62000288fdece3000200030007ebe50002003b03a9ed62000200020025002903b9ec630002000359bdece300020002000201d305cbece20002062f0c9dec6200020003001f0a3ded6500020002000200020003ede2000200030003000d00bf03290943ee6700020002000200020003ec66000200030007ad5febe200020005ee7d0002000200020003000500070013001fec650002000d0029ed650002000300030017003d05950003eee30002000200020002000700071807ece30002000200020005ece200020002000300470047ebe5000285d3ed710002000200020003006d064def620002000200030003002500250025006b014bed6200020002000300030007f06b0002000200020002000300050007000d000d0049005300f1ede50002000200020003008b0223ece3000200030017ee66000200020003000300030003000525d9eb620002ed63000200020002000213c33dc9ed6200020002000d017bece3000200020002000230fdeb620002ede60002000200020005042d594ded730002000200030007000b0761ece200020095eeea000200020002000200030007000d00110089ec62000200020003ece3000200020002000756e7ed6200020002000300030005ed6700020002000200030005434fec62000200050bddede20002000200030007000d015bebe7000271adebed00020065ec620002000312b31459eee3000200020005000d01670a132221ece500020002000300038923ec6200020005000beb62000288fd),
    (29121832094853492658753781,4938790238308487062002066,24183041856545005596751747,[3,4790626531159232450142083,9581253062318464900284097,14371879593477697350426149,19162506124636929800568209,23953132655796162250710221,28743759186955394700852263,29121832094853492658753781],308,0xeeea0002000200020002000300030503ede600020003000300050005002f003dec62000200030259ed63000200030029002f0035d7fbec63000200020005ee63000200020002000b009d00a700efed62000200020003000502d7ec6500020007004febe500020e951ca3ee65000200030007000b00490089ed6200020007000d0017006700c7ede500020007000b0017001700bf1271ece20002003b00a3b03fece200020005000b00e3ede5000200020003000300037033ece200020002001100170115ec6200020003ece300020003000d036dee63000200020002000200020005000b04cdec62000200020089ebe200020007ebe500020025ec6200020011004f45c70003ece20002000b003b7f3ded620002000200033ee1eb650002ebe500020025035febe700020007ebe200020002eded0002000200020003000300110043f1650002000200020002000200020003008b00df00f1010f0c834d0febe70002008305d1ec6200020002b249ef6300020002000200020002000209850b65ed63000200030003000300290101ebe200020003c5fbede300020002000200020043ec6300020003000bece2000200070011001706aded65000200020003000d00c5ec62000200050029ebe200020002ebe500020003ece500020002000200030f95ee62000200020005001d01919df131dbed6d00020002000200030005eeeb000200020002000200030005003b004306d9ece500020013003debe20002004f39b3ee66000200030003000500b3189b1b231d71ec63000200020005ee63000200020002000b009d00a700efed62000200020003000502d7ec6500020007004febe500020e951ca3),
    (41353001574691959566721737,7013082138398051626781694,34339919436293907939940081,[3,6802689674246110077978253,13605379348492220155956499,20408069022738330233934841,27210758696984440311913141,34013448371230550389891393,40816138045476660467869651,41353001574691959566721737],326,0xee620002000200030011009504fdec6200020002002b0c6dec65000200030059ed63000200020002000b0b03396beee3000200020002000b000d00a3ece200020003000500074739ede600020002000200020002000d01f7ec65000200070049ece30002000200020002421fee6200020003000300030003159b246bed62000200020053025957efece600020003000500110871ed65000200350049015d0649ebe300020003ede3000200020002001305bf40ebebe300020003ec6600020003004700a7f16b00020002000200020003000300030005000701d305651ba7ece600020003001300430065ed650002000200020003006101150003eee2000200020003000300030035006b3bf5ed620002000300050007ede200020002000300030003000301a3ec62000200020061ebe3000200032a97ece300020003003d0061ed6700020013001300130013ec670002001dee6b000200020002000300050005002b00bfedeb0002000300050007000b00110083edf3000200020002000300050017ebeb0002b327ee6200020002000300130209038f550d85a5eee20002000200030005000d0029eb650002a4572e5bebe200020007eb620002ec62000200020005ece200020005006104c10509efe500020002000200020002000200030065024bed6d00020002000200020003ece200020002000300053f7ded6300020002000200020133ec6300020003000beb620002ec6200020002009700a3ede300020003000500051837490deee700020002000200020003000300030011ee62000200020003000300030059163316dbeee3000200020002000b000d00a3ece200020003000500074739ede600020002000200020002000d01f7ec65000200070049ece30002000200020002421f),
    (58721262236062582577052761,9958576636525233302827326,48762685599537349274225663,[3,9659819337429476303742517,19319638674858952607485109,28979458012288428911227691,38639277349717905214970279,48299096687147381518712809,57958916024576857822455323,58721262236062582577052761],332,0xede20002000200030013007fec6200020002002fece3000200020005003d00adebeb00020acfed6300020002000200490067ec620002000200830125ee660002000200020005001700170071eb650002ede5000200430059008b0c2f4ec1ece200020002000700070259ede2000200030003000d0011ec620002000200031d1bec62000200020007ece200020003001300d3ece5000200250025043fed630002000200020005001d0047ebe50002ed6600020007000b000d003b0083ee620002000200030003000b002bec65000200030007ec620002000300050ec3ec62000200030003ede600020002000300030005001f00e9ece500020011ece30002000200020002c301ece300020003004f0097036defe30002000200020002000200020005001300170151025f0003ee66000200020003001d01c90239ec62000200030115d033eee3000200020002000200020005005300670371ed62000200020305ebf3000201190883ece300020002000200171003ece500020013002f016f2851ece6000200050dabeceb0002000d009500b5430fed62000200020011001d001fec6300020003000b429deceb0002000d001701cdece20002000200050005ed65000200030007000bebe300020003ede30002000200020002000d0035064ded6a000200030003000d00890377eeed00020002000200030007000b000bec62000200020003ebe70002001f57c5ece20002000200030013ece20002000300050083edfa0002000200020003000702590623ece5000200072a55ec6600020003002f0397ed630002000200020005001fed6200020002000300350ad9ede300020002000200020017001f003bee660002000200020005001700170071eb650002ede5000200430059008b0c2f4ec1ece200020002000700070259),
    (83384192375208867257164961,14141178823865831291285910,69243013551343035965879093,[3,13716943459149856352547383,27433886918299712705094853,41150830377449569057642187,54867773836599425410189577,68584717295749281762736987,82301660754899138115284413,83384192375208867257164961],393,0xee62000200020003031d23adebe2000200023dabed670002000200030003000501d3ece500020002000300c7ece3000200030007000b00a3eee30002000200020002000200057027ed670002000200020003001d84f1ede6000200030007000d003d0067edea0002000200030003000500110049ece3000200030003000bed6300020003000d7507ec620002000200074291eee70002000200020002000300050185058f0b1bec6500020007ec660002000300252bfdec6200020623ee6700020002000200030003000500110017ed6a0002000300030005006df0830002000200020002000200020002000200030005000b000dece2000200020011ebe20002000ded6300020002000200020007ed6300020003000300050017009dee630002000300050005007f00f107cfed6d0002000200020003000503d10003ec6500022e57ece2000200020007002f006bef7a0002000200020002000300030007000b0935ece3000200020002006dee6300020002000200020002000200050233ed6e0002000200030095ede30002000300030003000d00170049ed62000200020005001fed630002000300030005000b0049ec62000200020007ed630002000300050013006d00a7ece200020007ece5000200030003001f01fdede30002000200020005000b001321fbed6500020002000300030269ebe200020005ed660002000200030007001d0107ece3000200020002eee300020002000200020002000200050005ed6200020002000300030017ec6200020003000327c5eee50002000200020002000200030007ebeb0002005908cbece2000200020003000704e1ee62000200030007000b00110e8fece300020002000200257d33ece20002000200030005eded000200020002000300050007ede300020002000200020002000b3661eee20002000200030003000310fdece20002000200070167ed630002000200020002000521e9eb62000277e1ece300020003000300031d95eee30002000200020002000200057027ed670002000200020003001d84f1ede6000200030007000d003d0067edea0002000200030003000500110049)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group19 {n : ℕ} (ha : 69243013551343035965879051 ≤ n) (hz : n < 567683180510252378730225779) : Ladder.Covered n := by
  exact checked 69243013551343035965879051 567683180510252378730225779 [
    (118405553172796591501243751,20080473929889480430514352,98325079242907111070729557,[3,19478059711992796017598927,38956119423985592035197917,58434179135978388052796873,77912238847971184070395811,97390298559963980087994791,116868358271956776105593759,118405553172796591501243751],380,0xebe200020003ede20002000500170047009d2d65ec63000200020002ece2000200020005067fed63000200020002000b0017ece3000200020002002f0cc7ee73000200050005000500050005ede60002000200030005001d001f015dece20002000300030053eb650002ec62000200070011ed6200020003000700070059d343f0e50002000200020003000300030007000b001110afebe50002002f0685ede200020003000300050007000b0011ed6b00020002000200030003ec6e0002000b001100c5ece200020002000d0035ee660002000500050005000d01e7ece300020003000b006100d3ec65000200020003ed6200020002000500050005eee3000200020002000200020002000200051471ede2000200020003001d003d148dece2000200030007000dede2000200020005001f0097079fec6200020013001d1f4b0003ece300020003003d0581ede300020002000200020007ece300020002000500071349ecee0002001d00350e57a8e5ebe200020002ed6300020003000300470175ede30002000200020002003becef0002000200020003ec62000200030003b3c5ece500020007005300df1069eee300020002000200110017001d2db5ebe200020005a8b5edec000200020005000700250065ec6200020003000716a9ece200020005001ded62000200020005001300170025ed660002000200030003ece20002000200030005ee6c00020002000200020002000500070049ece30002000300110013ebe200020002ebe300020003ece3000200020005000d0185ebf100020005ed6300020003000300470175ede30002000200020002003becef0002000200020003ec62000200030003b3c5ece500020007005300df1069ed6d0002003512dfece300020003000b002900a3eeeb0002000200020002000200020003000500bfece200020003000304a3ec6e00020005002f0119ee73000200050005000500050005ede60002000200030005001d001f015dece20002000300030053eb650002ec62000200070011ed6200020003000700070059d343),
    (168135885505371159930786371,28514272980443062210672428,139621612524928097720114027,[3,27658844791029770344352383,55317689582059540688704783,82976534373089311033057039,110635379164119081377409307,138294223955148851721761563,165953068746178622066113889,168135885505371159930786371],381,0xed66000200030017059509c7eff5000200020002000200020002000300050011011bed7f00020005000d00c101072ba9ece200020005ece50002000b001d001d003dec62000200020005ede300020002000200020002001f01fded630002000300030007009dece3000200020002000dec650002000b000b0b93ee6200020002000300030007047fee670002000200020002000200020003ec6200020053012501ebee6b00020002000200020003000d0029ee6300020003000300030003000b002f003bed63000200020002001f002fedf100020002000200030005ece3000200030005002f016fed6700020003000300050007eee20002000300050007000700070013004f5d41ece2000216eb7aedece5000200020003000702cfebe5000200b3edeb0002000200020002000346034f670003ed660002000300071bf7ece2000200020007055d2b6dee7a0002000200020003000300050049ecea00020005000d00fb00fbed6300020003000dec630002000300074d59ece30002000300050017ede3000200020002000200020035007ff0ea00020002000200020002000200020002000200020003000ded620002000200030003000d0133ece6000200030003ed6300020002000200020002ee630002000200020002001100250347078dece30002000300a300e9ebe500020067ed6200020002000500070011004fee620002000300130199043f0d3debe7000200175035eee7000200020002000300030003000b001730bfede3000200030003007f0f67eee500020002000200020003000300030003002fed6200020002001d00bf1541ec620002000200e508e9ee6300020002000200020002df01ece20002000300050005eb620002ec62000200020005164fedeb000200020002000300050059ec67000200030005ec62000200020003ed620002000200030003006b00b3ece200020005ece50002000b001d001d003dec62000200020005ede300020002000200020002001f01fded630002000300030007009dece3000200020002000dec650002000b000b0b93),
    (238752957417627047100719327,40490267632229148339508560,198262689785397898761210823,[3,39275559603262273889323343,78551119206524547778646701,117826678809786821667970019,157102238413049095557293323,196377798016311369446616637,235653357619573643335940071,238752957417627047100719327],375,0xed6200020003001100170115ece20002000200050a93ed620002000500a301b10407ebe200020002ec63000200030007d8d7ebe500021271ebe600020003ece20002000200030003f16300020002000200020002000200020002000200020002000501cff06700020002000200020002000300030003000301b706fb2f6ff0f6000200020002000200020003000300030007001def630002000200020002000200020002000200050101eeed000200020002000300030003000300050017ebeb00020283ede3000200020002000200020029808fed6200020002000b0137f1eb00020002000200020002000200020003000300030003000300070011001fee620002000200030003000b000b000bece30002000200023dab6227ed630002000300030003ebe20002001ded65000200020003000d000d01c9ece200020003003b0115ef6b00020002000300030003000500050025004feb620002ac610003ec6500020061ece200020002001d01eb429ded6200020003000308ef4a6bece200020002000500610089ede2000200020003000300050005ec6200020007015debe50002ec660002000b006139afed6500020002000300070007ec67000200030017ece2000200020003001d2735ed6200020029047f3effb2f9ef670002000200020002000300050013002f05c914cbed6200020003000700110373edea000200030003000500070043ece20002000200030003ed6500020011001f017b118debeb0002000b1039ed62000200020003085fece200020002000300130133ec6500020003ebe200020003ec7100020005000d026bede20002000300050007000701bbe1e5ed63000200030005008bebe2000200130a1fed6200020002000300130137ed6200020003000300050013ec62000200130017ed730002000200020003000d43cfebe500021271ebe600020003ece20002000200030003f16300020002000200020002000200020002000200020002000501cff06700020002000200020002000300030003000301b706fb2f6f),
    (339029199533030406880851461,57496180037765390641570074,281533019495265016239281429,[3,55771294636632428922322979,111542589273264857844645979,167313883909897286766968957,223085178546529715689291939,278856473183162144611614913,334627767819794573533938013,339029199533030406880851461],362,0xf0e50002000200020002000200020002000200020003013debe20002000d75f5ece30002000300050223ec620002000300a7ece30002000200020005ee62000200020003000300030005000b00e3ed6200020002000500110071ed6200020002002f2aebec630002000300050d0fec620002000204c1ebe5000203b911efee630002000300070007000dec6700020005001d07d3ec62000200050013ed650002000300030003000b00c1ece30002000200020005ed62000200030003001300431de1ebe200020101ede600020002000300250de5ebe20002000290c1ec670002000701f3eb650002ec620002000507092bbdece200020002007fed6d000200020002000200030557eee20002000300030003000301bb064d210dec6b0002000b00115a110003ece200020013004fed6500020003000300030017eceb00020005000500110097ec6200020017021dec62000200030017ece50002000200020003ed620002000200030017002f006deeec00020003000300030007001703fbec62000200020003ece3000200030007000b01fdeee300020002000200020002001100b301fdecee00020003000300030683ed6200020002001f033b091dece30002000300070083ee710002000200020003000700170f25ee630002000200050005000700110017001fece30002000300030071ede500020002000200030eb9ed630002000200020002015dece2000200030003000304ebeded000200020002000300030029ebeb0002010d07dbefe70002000200020002000200020003017503775527ece30002000200072a55eded0002000200030007000b001d60bfede2000200020003000b0011001ded65000200030017001febe7000200130c95ece200020002000d0305ec63000200020002ec6200020002003bed63000200020002000500050287ed6200020002000500110071ed6200020002002f2aebec630002000300050d0fec620002000204c1ebe5000203b911ef),
    (481421463336903177764157191,81644575653626854714405584,399776887683276323049751717,[3,79195238384018049072973477,158390476768036098145947011,237585715152054147218920493,316780953536072196291893911,395976191920090245364867339,475171430304108294437840771,481421463336903177764157191],371,0xed620002000300030003ede300020002000200020005002f040feb620002ee630002000200020002001302ef036deee6000200020003000300050017001700610269ec6d0002000504a3ec6200020002ec650002000d00c10bb7ece200020002017b2441ebe200020002efe600020003000300030003000300030003000700110017ed6a00020002000200030125ece70002000500072345ece30002000200020005ede30002000300070017001f00e5ece200020003001f005363ebede200020002000b000dc641ed650002000200020003001f0419ece20002000200030011ece200020003003d049dece3000200030003000b04c1ef62000200020003000300030003006d094f5789ed62000200030003006d0139ede700020002000200020003022d326f0003ee650002000200030003000304a3eee2000200030005000500050005000700290049ec63000200030005ec6200020005002bed6a0002000300050007000dede500020002000200030003000701bbec6700020005000df0650002000200020002000200020002000300030989ec6200020005016707f7ec650002000706dfeb620002eee30002000200020002000200020002002900e5ece200020002000b0685ed6200020002003b017fece2000200020003004900c1ece500020003000d03adebe200020007ebe20002001f0cfbeded00020003000500130f31ece7000200030005003d00d3ec62000200021591ece200020003000b00f1ed630002000200020011003d007fede300020003001f14b1157debe2000200025c7dede7000200020002000300053299edea00020002000200030003003d0071ede600020005000d00132653f16d0002000200020002000200020002000300030003000300050007002fef6e00020002000200030003000300030005001debe20002025f275fec6d0002000504a3ec6200020002ec650002000d00c10bb7ece200020002017b2441ebe200020002efe600020003000300030003000300030003000700110017),
    (683618477938402512414864497,115935297428150133684638718,567683180510252378730225817,[3,112457238505305629674099591,224914477010611259348199157,337371715515916889022298751,449828954021222518696398337,562286192526528148370497913,674743431031833778044597521,683618477938402512414864497],383,0xee62000200020003000300030aedebe500020007ece20002000200070071017fece20002000702510493ed62000200020003000b0013155fece30002000200020002ee63000200030005000700b50125ede70002000200020003000300050161ec6b000200030005ebe20002b6b1ed6d00020002000200030003ece300020003000300030acfece200020003010fec6b00020007000b0223ec620002001d01b7ed6300020003000b00430047eeee0002000200020003000300050005009708f9ec650002eb6d0002eb6b0002b61bebe500020c612543eb620002ede3000200020002000200050011ed63000200030003001d02dd71cbef650002000200020003000700070047006dec620002000201c9ec65000200020003166febe50002002fece20002000200030007ed6300020003000300030007ece5000200070011001100290003ede30002000300030005004f0683ede5000200030007003d155f635fec620002000200ad9635ee620002000200030007015b74e1ede30002000200020002000200072e1febe200020443ec63000200030005ec62000200020003ebe2000200027939eeed0002000500050005000500135c09edf100020002000200030003000508f9ed6600020002000300050005eb620002ede5000200020002000b002b004711abf0650002000200020002000200020002000200020003ec630002000303f5ed63000200020002000b00e90287ebe20002002bebe200020005ec62000200020003ede2000200020003000300070011ede500020002000200030003000700a3ed630002000200020017ece60002000200020005ec6600020003001dede20002000200030003000b000d001feee30002000200020002000b005305811f514121ee63000200020002000200053e23bbb1ec65000200e9bb6dec620002000d006dece200020002000d001100c5ece30002000200020002ee63000200030005000700b50125ede70002000200020003000300050161ec6b000200030005ebe20002b6b1ed6d00020002000200030003ece300020003000300030acf)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group20 {n : ℕ} (ha : 567683180510252378730225779 ≤ n) (hz : n < 4654104102434535895366031075) : Ladder.Covered n := by
  exact checked 567683180510252378730225779 4654104102434535895366031075 [
    (970738238672531567626564997,164628122347973189833886562,806110116324558377792678483,[3,159689278677533994138870157,319378557355067988277740161,479067836032601982416610133,638757114710135976555480173,798446393387669970694350143,958135672065203964833220233,970738238672531567626564997],380,0xf06a00020002000200020002000200020003033deb620002ec6300020002000250c99829eee3000200030005000500050005000b028d224fede2000200020013002f0065ed62000200020011001300250071ec62000200020005ed6200020002000d00490397ee6a00020003000300030007000b00110065ede600020003000375f5eee20002000300030003000300050005000d0035eb650002ebe200020007eb650002ece200020005001f001f0025ed6d00020003000300030003ed6b00020002000200030007049dede60002000700070017ee660002000200030003000300050013013deee500020002000200020002000200030003285bece3000200030003534be279ec620002000beef30002000200020003000500050007000b0053ece2000200030005ede3000200030007000b0017005900e3ed770002000200020003141b2eeb0003ede5000200020003058f05abece2000200020007000bec6200020002000537f1eceb0002000200020003ec6200020003002fede30002000200020002000200114d83efe30002000200020002000200020002000502efede50002000200020003001f004f481ded63000200030003006501c1ede500020003000300030003000b01a5ede5000200020003001102cfec6300020003006d1c2deceb000200950acf2e03ec6300020003006d006dede2000200020007000b00a3ec620002000200110641efe500020002000200030003000300030003008900e9ece30002000300170049ebe2000200d301bbec650002074bee630002000200020002000200020161ece7000200050005000b03a9edea000200020003000500070007eee300020002000200020005000d0049006b0301ed630002000200020017ec6300020003002feeed00020002000200020003000500070139025fede200020002000300030005003bed62000200030003000318c13e2fede2000200020013002f0065ed62000200020011001300250071ec62000200020005ed6200020002000d00490397ee6a00020003000300030007000b00110065),
    (1378448298914994826019269757,233771933734121929566087114,1144676365180872896453182723,[3,226758775722098271679104533,453517551444196543358209049,680276327166294815037313613,907035102888393086716418117,1133793878610491358395522711,1360552654332589630074627247,1378448298914994826019269757],385,0xee650002000200020003001f0593ede3000200020002000b001d0047004fee63000200020002000200020005000dece500020003004912715261ede200020002000d00830fbbec63000200030011ed6200020002000300c50115014bed6300020002000500070ab51723ede7000200030003000b0049ec6200020007000bee650002000200020002000200020003ece3000200020005003d0665ec6600020003285ded62000200020003000500890c61ed650002000700070013ede30002000200020002000b0011040fede70002000300070013002fec6200020003001701c9ec63000200030003ed6a000200030005000b001103e5ece3000200030003ebe20002ece300020002000500050985ee6b00020002000200020003000500290175ece20002000300c701fded620002000200110017009500fb0003ede2000200020007000d0013001dece3000200020002ebe500020003ed65000200020002000300351d9fec6500020007000bebe200020003eb620002ebe200020002ede300020003000d000d000d00130527ed63000200020002007f0a57eb620002ebe200020002ee6500020002000200030003000302b3ebe200020005ee6500020002000200030007003d0463ece2000200020013004300f1ed6200020002001f0067ece3000200030011002b006bed62000200020003004fec630002000300252e39ee6e000200020002000300050029003b009ded6200020002011b062bef650002000200020002000300030003000b000bece2000200030003001300bfeef3000200020002000300050007001d0089adf3ec6e000200050017eee3000200020002001f01c902573821ed630002000200020002001d0269edf300020002000200030003003d0fb3ebe300020003ede2000200020003000566b9ebe20002003dec6200020002010d017fec6200020003000bec62000200020003ebe500020049eb620002ec63000200020002ec6200020002001158c1ede200020002000d00830fbbec63000200030011ed6200020002000300c50115014bed6300020002000500070ab51723),
    (1957396584459292652933467157,331956145902453139972898130,1625440438556839512960569059,[3,321997461525379545773711479,643994923050759091547422741,965992384576138637321134151,1287989846101518183094845343,1609987307626897728868556533,1931984769152277274642267789,1957396584459292652933467157],389,0xede7000200020002000200031c99eb620002ee6300020002000200020011001322bdec650002000db495ed62000200030007000700df0301ebe200020002ece60002000200031c99eb620002ee6300020002000200020011001322bdec650002000db495ed62000200030007000700df0301ede600020003000d002906d3ebe200020005edf70002000200020002000300110427ec62000200020007ec6300020003612dec6a000200020003ed670002000200020003001705b3ec6200020013ece200020002000300610115ece200020005000bebea00020c953463ee62000200020003000500050005008bec6200020007000d01bbed6200020003006500e906adec630002000300b5ed65000200030007000bec67000200050005245feded0002000500050005001f003d003d0003ed63000200030089ed6300020002000200020005076ded63000200020002000200021a93ed6300020002000200020095ebe2000203f1ed620002000200050007000b063dede2000200020003000500fbed6a00020002000200030007c25dede50002000200020003001f0025ece30002000200020029ed650002000200030003000dece2000200020003004f04fdee6b000200050005003b003d0061ede700020002000200020003000501cfedea0002000200030005000700bfeb650002ec620002001303a1ecea000200030003000503d1ece5000200036c05ed6700020003000500070013ece200020002000300670a67ec63000200030f95ede50002000200020002000300531837ede20002000200030003000701a3ee630002000200020002000200070017eded00020002000200030003001def67000200020002000300050013005301e705572bf3eee2000200020003000300070007000dec6700020005002fed63000200020002000200470047ede30002000200020002130debeb0002000519dbebe600020003eee5000200020002000200020003000300030053ebe200020002ece60002000200031c99eb620002ee6300020002000200020011001322bdec650002000db495ed62000200030007000700df0301),
    (2779503149932195567160753021,471377727181483458760385034,2308125422750712108400368041,[3,457236395366038954997573659,914472790732077909995147267,1371709186098116864992720919,1828945581464155819990294589,2286181976830194774987868103,2743418372196233729985441631,2779503149932195567160753021],381,0xeeea00020002000200030029006d006dec62000200020003ec62000200070007ed620002000200050011001102a5eeef000200020002000200050011001f033705d1ef62000200020005001100ef00ef028d38217967ed6300020002000200050007ed620002000200030005008300dfed6300020003000b1229ec6200020005020b050bec62000200020003ece3000200030005002bed63000200020005000b0dd3ec620002000200110665ec620002007f0469ece7000200050119ec6b000200070013ed6700020007000d000d000d001ded7500020002000200030017ece30002000200020002ec630002000300079917ede30002000200020005002bec63000200030d3dede50002000200020002000300250029ee62000200020003000300070047062fece50002000200020003ed63000200020002000b006d008b0003ee6200020003000d000d001dece20002000b000d0011003bece200020003000b00432e93ebe200020005ed62000200020003000502a509e3ec6200020115ec6200020002011bece50002000200020003ee6500020002000200020003000b00490053ef6a000200020002000200030007000d00470049ece30002000200020013158fec6b00020089ee6500020002000200030003004701070859ebe200020003ece500020043008b0233ece20002000200030007ebe5000200075bfded6200020002010debe2000200072a83ece3000200020005001105cbece200020002000503d1eee500020002000200020002000200030007ece3000200020002003507c3ece50002000b006b0833ede70002000200020003ece6000200020003010feb730002ec6d00020025002900436c77ebe50002008b0761edec000200030005000bebea0002000bede70002000200020002000200030679edea000200020002000200020003ed6500020007000d001300130035ede2000200020005000500070065eceb00020005001300170017ef62000200020005001100ef00ef028d38217967ed6300020002000200050007ed620002000200030005008300df),
    (3946894472903717705360979347,669356372597706511439756628,3277538100306011193921222773,[3,649275681419775316096563991,1298551362839550632193127927,1947827044259325948289691909,2597102725679101264386255863,3246378407098876580482819811,3895654088518651896579383849,3946894472903717705360979347],367,0xed650002000300130043ec62000200020089ede300020002000200050005000debe200020002eded00020002000200020003000700c1eee70002000200020002000300030005000bebe500020233ede200020002000300030005000d0043ece2000200fb14e3ece200020002000b000d0923ede2000200020005000500053565ece2000200020011035b0ac1ee6200020002000300030025003d19c7ec62000200050005ede2000200020005000500050025ec650002000bebe20002001d11c5eb620002ec630002000200171d1bee630002000200020007000d02390cc7ed6b000200030005004f9737ebe200020002ede7000200020002000300030013ece2000200030005010d02cfed62000200020007000dede20002000200030003000300250191eee3000200030003000b001300170061033debe200020005ece20002000200030029ec62000200020003356f0003ed6300020003000500113cd1ece70002000200030005ec6500020029ebe2000200076c5feee300020002000200020002000500170059ed630002000300050005000d0043ed630002000300170db7ece70002000200020003856def6300020002000200020002000200020049038bed6300020002000200020007ee6b00020002000200020002000200034613ec6200020002ebe20002006d01c1ebe2000200e5ed6a0002000200050007003dece20002003d00970a75ec650002001d004319edece500023ea18ee7ec6600020003002f2b7bec620002000700e5ece200020007003b00710935ed62000200050025002b0035ed6500020011001100610da3ede600020002000300030005018dedf3000200020002000200030003ec62000200020003ec620002000200071639ece3000200020002ec63000200020002ec65000200130013ece500020007002500e30b65ed6200020002000364936a757207ece2000200fb14e3ece200020002000b000d0923ede2000200020005000500053565ece2000200020011035b0ac1),
    (5604590151523279141604238257,950486049088743246238207182,4654104102434535895366031269,[3,921971467616080948851060989,1843942935232161897702121963,2765914402848242846553183037,3687885870464323795404244021,4609857338080404744255305099,5531828805696485693106366083,5604590151523279141604238257],423,0xee65000200020003001100c76cfdf0e300020002000200020002000200020002000200020007004701cdec620002000303b3ede600020002000300030005001104bded630002000200020002eeed000200020002000300030003000300050017ee85000200030003000300050007ed660002000200030005000501b7ebe200020002eee50002000200020002000300030007181ded65000200020002000300650139ee6200020003000300070061eb620002ede30002000200020007000d001f0059ede6000200020003000b0025003b0251ee6300020002000200020002007100ef0305ece50002000d033bece30002000200020002eee30002000300030003000300030005000d0025ebe200020002ee6200020002000300030011006500dfece200020002001f004376dbede200020002000300030011efe30002000200020002000200020002000200020007003bed650002000200020002000bede700020005000500170061ed65000200020002000300df0233ede200020002000300030003000d01b10003ec62000200020011ee670002000500070013ed620002000200030007000d00b3ece3000200020002000d06a1332bece3000200020002002beb6200028015ed62000200030003ec6a0002000300055e57ec66000200020003ef6600020002000200020007000700070007000b0035ede3000200030003000300050011ec62000200030515395bed6500020002000307cdec6200020002049d3fdded62000200020003000b0095ed6200020002006500ad0233078bede6000200020003000500111aabefe50002000200020003000300030003000b00a70191ebe5000200fbee6a00020002000200030003000b013d2263ece60002000b000dece20002000303770377ebe20002002f0a63ede50002000200020003000bed6a00020003000b001100170017ece2000200020003000505adece2000200a300bf6673ee63000200030005000500ad01cdece600020002000300051a21ebe200020002ece3000200030003002900efed630002000200020002eeed000200020002000300030003000300050017ee85000200030003000300050007ed660002000200030005000501b7ebe200020002eee50002000200020002000300030007181ded65000200020002000300650139)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group21 {n : ℕ} (ha : 4654104102434535895366031075 ≤ n) (hz : n < 38156291642864314592683641347) : Ladder.Covered n := by
  exact checked 4654104102434535895366031075 38156291642864314592683641347 [
    (7958518015163056381071871751,1349690189706015409660190400,6608827825457040971411681423,[3,1309199484014834947370384707,2618398968029669894740769453,3927598452044504842111154173,5236797936059339789481538921,6545997420074174736851923619,7855196904089009684222308513,7958518015163056381071871751],359,0xec6300020003ec6b0002000b00a30373ede2000200020007002f0067ed66000200030003000500250137ece70002000500070017ec6700020005004909ebece70002000500050005ede3000200030011003b07c9ec6300020003007f44a1ed63000200020005003d1e2f5227ede50002000200020003000b004fef63000200030003000700070007000b00110049ed6b000200030003001710c9ec6b000200050005ebe2000202c58c39ed620002000200071c4feee5000200020002000200020003000b001334d3ece20002005301c90db7ece500020002000200035855eb650002ed6700020005000b001d013dece20002000200070011ede30002000200050005036dee6f0002000200020002000300030007006dece50002000300030003ed650002000200030007001124170003ece2000200030003ebe5000200071499ede300020003000b0011006bece3000200030007001d34afec7700020005000debe200020003ebe200020003ebe200020003457fec6200020002ede700020002000200030005003b16dbed620002000300fb0c95ec650002000300fb010fec6200020005022d0599ef6200020002000300030003000300030007136dee63000200030005001300e300f1440bebe200020011ee66000200020003000300030003001303fdee6b000200020002000300050035ece20002000200030005ec620002000200c51ac9ee62000200030007000d000d00539c11eb650002d2bfece20002002b3995ebe700020223ec6300020002001dece7000200050007000b01a3ed6300020002000200650125ec6200020002000b2f4beef40002000200020002000200030007ece300020003010701cd05abec6300020003ed67000200020002000300032291ed6300020002000200020017ede30002000200020002001f003b010dece70002000500050005ede3000200030011003b07c9ec6300020003007f44a1ed63000200020005003d1e2f5227),
    (11301095581531540061112495767,1916560069382541881710866936,9384535512148998179401628971,[3,1859063267301065625259540999,3718126534602131250519081991,5577189801903196875778622999,7436253069204262501038163933,9295316336505328126297704881,11154379603806393751557245827,11301095581531540061112495767],389,0xece2000200034d95ed6600020002000200020005ad3fece50002000700470581ede200020005000500070007000bec6200020003000399adec6500020017ec6200020007000debe50002001fece30002000200020005ed63000200030007000d000d0059ec65000202a1eb620002ee630002000200020002000200050005006beff1000200020002000200020002000200030007000d006bedeb000200020002000311f5ece2000200020047017b0869ef6d0002000200020003000300070007000701afece2000200030003028d0dcded62000200020007001f003dec6200020003015dece30002000300030013ec6200021c277925ee63000200030003000300050007000b7d45ed63000200030005002fec650002000b0067ede30002000300030007000d0011003debe200020003ed62000200030029003d1cb5ec6300020003001164150003ed67000200030003663beee6000200020002000500070007000700253eb9ed630002000200020005000bece200020002000d001dec71000200050083022dece60002000300050017ee620002000500a700c7013d4bb5ed6300020002000200020005125fece30002000200020007ec620002000200051877ed670002000700a3ec6200020002001d9737ebe200020002ec62000200030c5f2329ebf30002001fed6200020002000b0017001f0199ee6600020002000300070083ece200020002001700350043ebf30002000d3c53ece20002001f0035016fedf6000200020002000300170047006def6300020002000200020005000700070407ede20002000200030003001304e108bdee6200020002000300030003000703b9ebeb000200178dd9ef620002000300030003000b001300130013ed6600020002000200050007ec6200020003000b0869ede2000200030005001700252881ec66000200020003549dec6500020017ec6200020007000debe50002001fece30002000200020005ed63000200030007000d000d0059ec65000202a1eb620002ee630002000200020002000200050005006beff1000200020002000200020002000200030007000d006b),
    (16047555725774786886771406391,2721515298523209472031851272,13326040427251577414739555151,[3,2639869839567513187870895789,5279739679135026375741791527,7919609518702539563612687269,10559479358270052751483583023,13199349197837565939354478799,15839219037405079127225374601,16047555725774786886771406391],392,0xece500020003000d0013ed650002000200030029ece200020005000b00890fbbeee300020002000200020002000500054d33eee700020002000200030003000300050043013ded6d00020005001f352debe200020005edf1000200020003000300070013004fee63000200030007000b000d00d31bf7ec6200020002000d0853eeea000200020002000300070053ede2000200020003000500070007002fedeb0002000200030003000300070125ee6700020002000200020003001f1befece2000200020003000d587bee6200020002000b04bd07cf86f5ec620002000200052135ece300020003000b1f39bd9bf06300020003000300050005000b00110011006b04cfec620002000200070f43ec62000200020003ede30002000200020002003d00e3ece3000200020002000517bf0003ec6200020002ede60002000200030007000b0029ebe50002000bef6a00020002000200020003000300030003000d006dec6300020003ed6600020003000700070007001febe200020b51ece2000200020003001103b9ece300020003002b0277ece2000200020059ec6500020029002b003dec71000200030a6fec650002003d0223ec620002000200b50223ece20002000200030a8beee700020002000200030005001700f11a23ece3000200030005ede200020003000300030005000b0025ed730002000200020003000bed630002000300030003000700a7eceb000200030449ece50002000b001d0065018debe200020007ebe200020059eeed00020002000200020002000300030089ec63000200030003ebe300020003ebe20002026512d1eb670002ece7000200117663ece3000200020002004f0d55ece300020002000201c1ee6700020002000200030003000509a3ed62000200030003000700530059eee300020002000200050005026933a1ee6a00020002000200020003000304cf0823eee300020002000200020002000200070013ed630002000300030007008900b3ed6d00020005001f352debe200020005edf1000200020003000300070013004fee63000200030007000b000d00d31bf7ec6200020002000d0853),
    (22787529130600197379203413387,3864551723902957450275696852,18922977406697239928927716601,[3,3748615172185868726767426007,7497230344371737453534851979,11245845516557606180302277947,14994460688743474907069703949,18743075860929343633837129901,22491691033115212360604555951,22787529130600197379203413387],355,0xece3000200030067ed6300020003000700110011ed65000200020003000300a300c5ed65000200020003010f0137ebe200020002eee500020002000200020003000b001300490377ebe20002ec67000200110049ec63000200030003ece200020005000d004f00a3ebe200020003ec6d000200050551ec6200020007470fed62000200020003000700250935ed62000200020003000700c1ec63000200030011ec63000200020002eee30002000200050007000d002b24793d7beceb00020005000500c73acded630002000200020002000dece600020002000396fbece300020003ede500020002000200020003000debe70002013902e77c73ece7000200050005000b1e3defef00020002000200050005000b000b00c104a3ed620002000200030003001f044feef100020002000200020002000300032209ed670002000200020002000359ed0003ebe5000200c7ede200020002000d003bebe20002000b4d2f3bb7ed62000200020007001f0827ebe50002002f0a99ebe20002eb6b0002ec73000200130043ece2000200070029002f010dede3000200030005000500295e13ece20002000200070db71b37ed620002000300130259eb650002ec650002000705ab7957ece20002000300031319ee65000200020002000200020003000bebe20002005320efede200020002000304431f01ece200020002000d004f0133ed670002000300050007001dece6000200050007007fed6500020002000200020003abfdece20002000200050005ed630002000300070119eb650002ebe20002000dece30002000200020017152bede5000200350059006b00c10139139feee7000200050005002500290115033506b9ee62000200030005000500ad0257132d26c9ebe20002ec67000200110049ec63000200030003ece200020005000d004f00a3ebe200020003ec6d000200050551ec6200020007470fed62000200020003000700250935),
    (32358291365452280278465731227,5487663447942199579389701844,26870627917510080699076029419,[3,5323033544503933592008010873,10646067089007867184016021669,15969100633511800776024032567,21292134178015734368032043369,26615167722519667960040054197,31938201267023601552048065099,32358291365452280278465731227],384,0xeee50002000300030013002b1f91ece500020002000300030e17eb620002ed630002000200020005009700c1ede20002000200030003001f001f658dede20002001f001f0025006dee6600020002000300030003000300170029ee630002000200020002005900b53199ede200020002000700070007001100b3ed62000200020003000b02efed6d00020002000200030223eee600020002000300030005000500617685eb670002eb620002ece3000200020002028dede300020003000300030003002f003bee63000200020002000200020007ec63000200020002ece20002000205290dab3eefede2000200030007002b005304bdef620002000200030003000300030003000700070007ece200022fb3ebe300020003ef67000200020002000300030003000300050005000debe500020a13ece500020002000200031567ece30002000300050011ece200020002000b00130bc30003ed630002000200020b29efed0002000200020002000200020003000300030003ec620002001300250083ec65000202959ebfed63000200020002000200251df5ed62000200020017002fece30002000300030005ec6200020002002f02a5ec6200020003ec62000200020003ec6300020003000b5683ecf1000200030003017febe2000200112209ec6500020755ece2000200020003000b0709ece20002000300030003ee62000200030017003d01d3039703fded650002000200020003001300c5ee63000200020002000b002b0115ece5000200020003004f00c5efe2000200020003000300030007000d001100290649ece200020007001d006d00dfee62000200020003001f065357efece3000200020002002b013dec62000200020003ee670002000200020002000300054e17ece2000200020007000d035bed620002002f01192fddebe2000200a7ebe500020003ae9ded620002000200030005015dec620002000b003b9e51ede20002001f001f0025006dee6600020002000300030003000300170029ee630002000200020002005900b53199ede200020002000700070007001100b3),
    (45948773738942237995417850057,7792482096077923402734208710,38156291642864314592683641401,[3,7558707633195585700652182501,15117415266391171401304364953,22676122899586757101956547471,30234830532782342802608729921,37793538165977928503260912393,45352245799173514203913094857,45948773738942237995417850057],386,0xee65000200020003004f05ad9d01ece20002000200030305ede200020003000300030005000b001dec62000200020089ed66000200020002000b000d0679ed63000200020002000d001fede20002000b000b003d0139ec650002001d007f018deee2000200030003000500050011007102c506b9ed6200020003000305f3eeed000200020002000200030007001700173455ece30002000300030003ec62000200020003ede20002000200030005001f01bbec6700020003000d4205ed650002009501eb05cbece3000200030005000797ebed620002000201f701f701fdc49def63000200020002000500050007000bec62000200020003aa5dec62000200050005ece30002000200020002ecea000200030005001d0167ec6200020002001fece20002000200030003ee63000200020002000200020002000b178d0003eee200020002000300050005000500050071ece200020007002f0445ed620002000200030025ed62000200020007000b000b0013ede600020002000300030049006b0607eeea00020002000200030007000700070137f0ee00020002000200020002000300050005001d0ec324f7739fece3000200020002002b00e9ee6b0002000300050007005900f1ec66000200020003ece700020003000500073b71ee62000200030003000300030005006dece60002000200030139ece200020005000b003b003defe70002000200020002000200020005001100130025ed630002000300030005020bece2000200020007ab07ed65000200020003001100c7ede300020003000300050007000b01e7eee50002000200020003000b000d001f00bff06600020002000300030003000300050007000d0013edf100020002000300030007002b00adee6a00020002000200020003003b00b502b3ef6a000200020002000300030007000700070137f0ee00020002000200020002000300050005001d0ec324f7739fece3000200020002002b00e9ed63000200020002000d001fede20002000b000b003d0139ec650002001d007f018deee2000200030003000500050011007102c506b9)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group22 {n : ℕ} (ha : 38156291642864314592683641347 ≤ n) (hz : n < 312821234740697486912018153999) : Ladder.Covered n := by
  exact checked 38156291642864314592683641347 312821234740697486912018153999 [
    (65247258709297977953488683887,11065324576430651231878598808,54181934132867326721610085109,[3,10733364839137731694922240891,21466729678275463389844481779,32200094517413195084766722663,42933459356550926779688963587,53666824195688658474611204657,64400189034826390169533445551,65247258709297977953488683887],367,0xed65000200030013eb670002860fed630002000200020002000bece700020005000b01bb079fed62000200030005000d000ded6300020003000300030017eb6200029a91ece50002001d016f05d5ede300020002000202ab0515ece200020002000300490377ede300020002000200020025008911e7eef700020002000200020003000d0a997219f077000200020002000200020002000200030005000d682deb620002ed630002000200020017002bed62000200020003000b000d0049ed62000200020007ece300020003000500050841edf100020002000200020003014b4bddeef20002000200030005000b000d001708cbd187ece2000200020065ece7000200050011008bec620002000d002b00a7ec6200020003ebe50002017b7e71ed6300020002000200020002ec6200020002015b12290003ede2000200050011003d6e7bec6200020005000b249bece200020002000720eff067000200020002000200020002000300050005001100130061ec6200020003ece200020002008b1433ec6500020007001d00f1ede300020003000500170035ece3000200020002002502bdece20002000b001d00250047ebe50002ec6300020003000bebe5000201fd1c27ece200020002002fa4adee62000200020005000700170139067f09c7ed65000200030003004fee6b0002000200020002000200020003ec6200020007000b7d4ded630002000300f101b7ed65000200020002000300071085eb65000289dbed630002000200020002ebe500020003ee630002000200020002000501fd02e75a17ece60002000200030007ebe200020002ed6200020002000300030b89ee7300020002000200030003000d001f0305ee6c000200030003000500050329ece200020002004f00dfed6b0002000200020003001d02e7ece200020007006b02efec6300020003001d60dfece50002001d016f05d5ede300020002000202ab0515ece200020002000300490377ede300020002000200020025008911e7),
    (92651107367203128693946088507,15712760898531524749274081652,76938346468671603944672006917,[3,15241378071575579006795859221,30482756143151158013591718607,45724134214726737020387577817,60965512286302316027183437033,76206890357877895033979296273,91448268429453474040775155541,92651107367203128693946088507],403,0xece300020003ece30002000200020005ee73000200020002000300070007000d001fed62000200020005000b006b518fed6500020002000300a301d3ebe20002000bec630002000300050abdec62000200130fadece3000200030e95141bee65000200020002000200030003efe5000200020002000200020002000200020002000300b5ec63000200030017ed660002000200030005000d04c7ed66000200020003000d003dee6200020002000300070083ed63000200030007000b001301dfeb650002ebe2000200b3035bec62000200020007ece20002000200030017acf1ef6500020002000200020002000200075323ec6300020003001d024bee6500020003000b0013002b00e900efece300020002000701d30977ed620002000200030007ada1ee620002000200050005001102c50869ede2000200030003000b00177f6dd0cd0003ee62000200020005003d0089089fed62000200030005002900e9010fede30002000200020002001108c3ee67000200020002000300030003000b016fece300020003000db3e3ec620002001f0047ed65000200020003000bed650002000200020003000bebe20002000343afeb620002ec62000200020029ec630002000200ef06a1ee6700020002000200030371ec62000200050005cd31f06b00020002000200030003000300030003000300030005004fec6a00020003003dee65000200030003000b000d0011002b00adece50002000200020003ed630002000300070059ebf1000200c7ed62000200020005000d001f002feee20002000200050005000d001d065b2063229fede5000200020002000200030017ec62000200020007ede2000200020003000329a760dfece700020007023318c1ebe200020003ebe200020005ece20002000200030013017bede20002000200050007010fece600020003000b001f0089ec650002000dece20002000300130017004fece200020002006500a7ede30002000300030005000d007100b3ec62000200130fadece3000200030e95141bee65000200020002000200030003efe5000200020002000200020002000200020002000300b5ec63000200030017ed660002000200030005000d04c7),
    (131564572461428442745386898241,22312120475914765143957115470,109252451985513677601429782887,[3,21642756861637322189638402027,43285513723274644379276804123,64928270584911966568915206311,86571027446549288758553608361,108213784308186610948192010621,129856541169823933137830412679,131564572461428442745386898241],383,0xed62000200020003001700e3eee500020002000200020002000300a3edea0002000300030007000d001d5f3beef100020002000200020002000300050007ebe20002001fece700020005000b000d0185efe300020002000200020002000200051951ed6700020005000d0013003d003dec62000200030007076ded6200020002000300032cb3ece200020003000500050577ece20002000300030007ec6700020007ebe2000202b339a7eee200020003000500070047006700890233ec6b0002002900351bbfed6500020409ebe50002001106f7ec620002000202090a7fede30002000200020002000200173ab7ee6d000200020002000300030003001d0a93ede500020003003b00e928d5ede6000200030003000300050005edf700020002000200030005000d00e5ee6d0002000200020003000300050007eee5000200020002000200020002000301b704d50003ee6300020003000b01df3edbece20002000200070007122bec650002000b00110b5dece20002000300050005ebe5000200171849ec6200020f31ec6200020002183b246bee65000200020002000300030003ebed000200131979ece300020003001f03a90a13ec6d000200050017ee6300020002000200020002001d001dec620002000200a3ee67000200020003000500110029ec6600020005013d0335ebe50002001fece3000200020002003515f7eee30002000200020005003d07511d95ebe5000200433d9dec6500020007d6edece2000200020007002505cbec63000200020005ed6600020005002500250025ee67000200020002000300050005ec6b0002000302d7ece200020003000500290067ece200020005000d0335eee300020002000200020005000700070007000bed630002000300030003217dede20002000200030011ece20002000500250119ec630002000200028015a87debe300020003ec6200020002007101afefe300020002000200020002000200051951ed6700020005000d0013003d003dec62000200030007076ded6200020002000300032cb3ece200020003000500050577),
    (186821692895228388698444574287,31683211075798966504414991256,155138481819429422194029583069,[3,30732714743524997509282541581,61465429487049995018565083101,92198144230574992527847624697,122930858974099990037130166219,153663573717624987546412707779,184396288461149985055695249527,186821692895228388698444574287],403,0xed620002000301512afbebe50002000debe600020007eb620002ece300020002000200021381ece200020003000bec620002000200133469ee71000200020002000200030005000704fdebe500020577ede300020002000200020017204debe50002ece200020005000d00a30cebefed0002000200020003000300030003000500070007ede6000200020003000300030017018dedeb000200020002000200031e4fede70002000200020003ee63000200020002000200050005000720fbede700020002000200020003000501cfef650002000200020003000300030003001101eb05bfee62000200020007000b01391d9feb6700029113ece30002000200023995ec63000200030005ec62000200030097ed63000200020002000200490397eee6000200020003003b003ba987eee5000200020002000200020003000300030233eded00020002000200030005001101c1eb620002ebe200020002ed6500020002000200030003ee7a000200030003000300050005000d00130003f0620002000200030003000500170017003d27d1ece3000200030003001d008bebe5000200038fb7ece30002000300030005ece300020003000300050fa1ee66000200020003000500050029ede500020002000300030003000318d1ee63000200020002004f01af044f05d1ece2000200020025002503dfece3000200020002ec7d0002000d1cb55917ee6500020002000200020003a729ec620002000200171181ede200020003000300030005002b010dec62000200030007eff100020002000200020003000300130043067f5dd7ef6b000200020002000200020003000500132831ee6200020003000300030005000500050277ed620002003d00f17ed3ece30002000200020013048beee300020003000300030005009d011b04d5ece3000200030003000701e7ed650002001706a3ec6600020003000311a7ec6300020003031de375ebe300020003eef300020002000200030005000b000d00bf14b1ebe500020577ede300020002000200020017204debe50002ece200020005000d00a30cebefed0002000200020003000300030003000500070007ede6000200020003000300030017018d),
    (265286803911224311951789946447,44990159727634532436269219616,220296644183589779515520726897,[3,43640454935805496463181143071,87280909871610992926362286253,130921364807416489389543429449,174561819743221985852724572657,218202274679027482315905715943,261842729614832978779086859061,265286803911224311951789946447],406,0xed630002000301072ae3ece3000200020002001d05fbebe200020007edee000200070007001702d738e3ec620002000200032a01ec65000206f7ec6200020002078dec62000200020003ebe20002000b3637ed62000200020003005901a5ee630002000200020002000200050125ede300020002000200020002001100e5ee670002000200020002000301e7ec62000200020003b98ded6e00020002000300050035ece200020003007fec620002000200032a25eeea000200020005000700070007000b001d001ded6200020002000b000b002bede3000200030005000700070025f06b000200020002000200020002000200030053006102efedf10002000200020003000d357d5c4bece30002000200020002ed63000200030005b7efede700020003000700070017018d0265eeff00020002000200020003000500070035eb6d0002ebe70002001dece300020003000500050eef0003ed670002000300030005ed6200020002000300070511ec670002000500590065eb650002ece2000200250029edf10002000200020002000300030b51ed65000200020003000700113581ece20002000200350175ec620002edee00020002000200030005001d0025ece6000200030003000512bfec65000200070007ec67000201390805ebeb000200051ec7ece3000200020002009ded620002000200071b656f9bec6600020003002bec63000200032e1febe700020047ed670002000200030003001d1ac9ed630002000200020002ed620002000200030003000dec6b0002000515292c93ece20002000300030101eee7000200020003000300030013002b01fdec620002000b002500dfec650002000b0089ede30002000200020002001fee620002000200030003000300070011a699ed6500020002000200030003ede2000200030005000b001333ebad5deee7000200020005000b0011001f214fede60002000200030007000b000d32f3ec6d000200052383eeeb0002000200020002000300030003000521a1ec65000206f7ec6200020002078dec62000200020003ebe20002000b3637ed62000200020003005901a5ee630002000200020002000200050125ede300020002000200020002001100e5),
    (376707261553938522971529803831,63886026813241036059511649832,312821234740697486912018154077,[3,61969446008843804977726300441,123938892017687609955452600783,185908338026531414933178901129,247877784035375219910905201471,309847230044219024888631501869,371816676053062829866357802219,376707261553938522971529803831],367,0xebe200020003eee2000200030003000300050139eb730002ec6d0002002500290043ee67000200020002000200020003062f0871ee650002000200020003000b000d00594729ed7100020005000d006d4e17ed630002000200020002ec620002000302773095edeb000200020002000300052ed3ed6200020002000300030059017fed6500020002000200030071ee6b000200020003000300050067ec6300020002002b2d49eee3000200020002000200020011002b00adebe700020005ece30002000300050013ed670002000200020003000b0269ece200020002001dece200020003000d001d0047f1630002000200020002000200020007000b001f005301bb01df0c73ede200020003000300050007001300c5ede200020002000700173367ede2000200020003000b001f0047ede3000200030003000500050017001fece200020002002b800bece20002000200030003079f0003ee67000200020002000300050373120dede300020003000d006bcee3ebe2000200251b05edeb00020002000200030003001101c9ece50002001301bbec62000200020003ece2000200020007000b038fede200020003000d006d03df29e9ece20002000200030003ec63000200030005577dee6b000200020002000302e31609eb620002ac61ec620002007102f9ede3000200020005001f003501c12069ec6700020005000bed63000200020002ec6200020003000d05fbed6200020002000300070011128fede200020002000b007f017f124187cbed6a0002000200110059ece300020003000315cded620002000200030007001707c9ef74000200020002000200030007011b019903710f17ece200020007483dece200020002000300e9ece2000200030007001300c7ed6600020005000b001d2263ee6e00020002000200030003000b001718b3ed7100020005000d006d4e17ed630002000200020002ec620002000302773095edeb000200020002000300052ed3ed6200020002000300030059017f)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group23 {n : ℕ} (ha : 312821234740697486912018153999 ≤ n) (hz : n < 2564639295155272760767978621643) : Ladder.Covered n := by
  exact checked 312821234740697486912018153999 2564639295155272760767978621643 [
    (534924311406592702619547434837,90718158074802271204488873162,444206153331790431415058561813,[3,87996613332558203068354207007,175993226665116406136708414111,263989839997674609205062621097,351986453330232812273416828091,439983066662791015341771035069,527979679995349218410125242047,534924311406592702619547434837],390,0xee6500020002000200020003ebe5000200e301b1ed620002000200030003003b09a3ed6200020002000303e51affec6200020049022d0649ee6200020002002900950a93ede60002000200030005001300176c73ebe5000200c1098fed630002000200020005001d279bec6300020003ece500020007000b007101ebeded00020003000300050017013dede60002000200030003000715c5ed6200020002000300050011ede200020002000500070007002f00f1ee6200020007001100110011006dede20002000300050007002f05952cb3ece20002000200030007ec620002000700adece5000200030003003d07bbee63000200020007002f009d02f5ece200020003001100131231ebe70002ece200020002000d00110fe9ed63000200030003004f004f01850003ec650002ec620002000200031537ed620002000200030007003deded00020002000200030011002f011beb650002ece200020005009701a5ed63000200030007000d00290355ed6b00020005000b001d00d3ede300020003000300030003ed6d000200020002000300250083ede6000200030005001f002b3055ede3000200020002000200020007eb650002ec6700020005000b0239eee70002000200020003000303fbebe200020002ede500020002000200030007000d003becea0002000300030005ece200020002000b000b3bf5ec63000200020002ec6b0002006b026526ddec62000200050007ed6300020003006b006b0e71ed6200020002000d01150623ece30002000200020002ed6200020002000300030043ec660002000502ef0bcbed620002000200350071ec62000200020007ec630002000300b5eced000200050005000502b3eb670002ec62000200112ff9ec62000200020007ec63000200030013ed63000200030007000b001100a7ede50002000d000d009dec620002000200036157ecea00020003000d0017ee6300020002000200020002000200110089ed62000200020005003b11155e31ee6200020002002900950a93ede60002000200030005001300176c73ebe5000200c1098fed630002000200020005001d279b),
    (759592522197361637719750031477,128819784466219225110367091874,630772737731142412609382939681,[3,124955190932232648357056079131,249910381864465296714112158259,374865572796697945071168237457,499820763728930593428224316679,624775954661163241785280395851,749731145593395890142336474973,759592522197361637719750031477],431,0xee67000200020002000200030003ee6500020002000200030003000300174d1bed6d00020005000b004310a3ee620002000200030003000300030007ed6200020002000500050233346dece200020002000d004fece3000200030003ef6300020002000200020002000200020002000201ebecfd0002002501fd02d7ede60002000200030003000d1307edf70002000200020003000500050443ecef000200030313ece500020007000701c9ebe500020059016febe200020002ece60002000300030003ece50002000200020003ec620002003d0065ece20002000200030005ed63000200020007000b002f03dfede200020007005304a30d03ed6500020002000200030003ec62000200020013ec6500020003004f01c1ede3000200020002000d006100e9ece5000200020003000702cfee63000200020002000200020005ec6200020002000d06f7f06300020002000200020002000200020002071f0b23ebe5000200170565ec62000200030035ecf300020003000d001104a90003ece2000200050047ece2000200020005018d0269ec6300020003078bed630002000200020002ece3000200020005001110e7ee6300020002000200050007000700072581ed6b00020003000b003d0043ece700020007000dece200020003000300070493ebe5000203fdec65000200070017ee66000200020003000300050025021d38e3eee5000200020002000200030035ec67000200050007ecea00020002000200030eefed650002000200030011058105fbed6200020002000700070013ece60002000200030017c623ed6300020003001d001fec670002001304270557ece200020002006d5e39ece30002000300113b39ec6300020003001d0251ede200020005000505bf07bbebe20002000b9acfece200020005000b000befee0002000200020002000200020002000300050071ec6300020003001feb650002c4ebeee2000200020003000300030007000b038bede3000200030005013de1d1ece200020002000700110089ebe200020003ec63000200030003eb620002ebe200020002ec63000200030007eb6200029539ece200020002000d004fece3000200030003ef6300020002000200020002000200020002000201ebecfd0002002501fd02d7ede60002000200030003000d1307edf70002000200020003000500050443),
    (1078621381520253525562043498267,182924093942031299656722380940,895697287578222225905321117447,[3,177436371123770360667020709569,354872742247540721334041419097,532309113371311082001062128609,709745484495081442668082838243,887181855618851803335103547861,1064618226742622164002124257403,1078621381520253525562043498267],436,0xed6300020003000302a10409edea000200030003000500050005ef67000200020002000300050017001f002fed6b000200020003000300030295eb650002ece50002000700170161024bec6200020011ede3000200030007001d005900650257ede200020003000300050005ede30002000200020002000500057243eee600020002000300030003000300030007ebe20002000283ddede2000200020003008b0259ec6200020002016f0e8fede2000200030003000700471d1bed65000200030003003d00616c35ee6500020002000200020002000700dfeee3000200020002000200020005000b0011eefd000200020002000200020003000304ebece30002000300051381ece20002000500050005ee650002000200030007000b00170029003debe50002ec62000200020241ec6300020003000336e3ece6000200030005ece3000200030003001700c1ed6c0002000300030005000bede30002000200020002001d078bed63000200030007000b000b00470003ee6300020002000200020002000221afede2000200020003000d0013ec630002000300470097ec67000200050829ec63000200030137ece200020002000501c9127ded63000200020002002500d3ed63000200020005000d04b1ed62000200020049035fec65000200020003ece700020005000700170053ec66000200050011ee63000200020002000200050007000b002bef6b0002000200020002000200033acdeb6b0002ece2000200070007000d0101ed620002000200030003000777b9eee200020003000300030005000b000d02510c6ded6200020013001307dbece2000200020007000bece70002000d001100250043ede30002000300030003000dee7400020002000200030007000700070047ed6b000200020003000500110d85ef620002000200050007000d000d033d3037eee200020002000300050005000700070007000dece3000200020002000bece60002000200030e59ebe2000200115125ede2000200030003000bede50002000300030003000300030f7febe50002003ba1adece20002000500070007ed6200020002000300050005eced000200050025045524fbec6200020011ede3000200030007001d005900650257ede200020003000300050005ede30002000200020002000500057243eee600020002000300030003000300030007ebe20002000283dd),
    (1531642361758760006298096944987,259752213397684445512545289668,1271890148361075560785551655427,[3,251959646995753912147168931021,503919293991507824294337862027,755878940987261736441506793131,1007838587983015648588675724179,1259798234978769560735844655169,1511757881974523472883013586163,1531642361758760006298096944987],406,0xee65000200030013004702f5ece300020003000b000b0053ece50002000b001f020b07dbefe500020002000200020002000300030003000700ef0fa1ec62000203b9ece30002000200020047eee500020002000200020002000300070029ebe300020003ebe200020002c07fec620002000200a7ede30002000200020013003d018d44f9ee62000200020003000d004f0871ed630002000300050007002b003deeea00020002000200020002000300adebe200020407041bec670002000300890dc9eee300020002000200020002000700110035ee6300020002000200ef01eb025111efec6200020003013dece30002000300070083ece200020002000300051279ece20002003500951ac9ee650002000200020002000200030007f1e500020002000200020002000200020002000200030003000300250049eb620002ece20002000200050199ebe20002028356e70003ede200020002000500130035ece200020002000700e50259ed620002000200050061ece50002000200020003ece300020003000700290095ebe20002006bebe200020003ec620002001d00290059ece200020003000b2593ece3000200032f455b25ee6b000200020002000300050007000dec67000200070049ece300020002000202572239ec6200020005ec6300020002000236aded63000200020002000b0469ec6300020003ee660002000200020002000200050017b9e7ebe200020002ee6200020003000300030003000703d105b3ede200020003004702590e4befe500020002000200020002000200020003000306850a7feee700020003000300050017001f002500e5017feee300020002000200020002000202f5ee6d000200030003001d001d004301330161ece3000200030013009debe200020003eb650002ec6200020005004fece200020003000300470443ec6200020003ede70002000200020003000b001700fbed6200020013003d010f0709ec62000200020005ebe20002002fed6600020003003b004f00b33ca7ec62000203b9ece30002000200020047eee500020002000200020002000300070029ebe300020003ebe200020002c07fec620002000200a7ede30002000200020013003d018d44f9),
    (2174932153697439208943291987327,368848143024711912627811323312,1806084010672727296315480664243,[3,357782698733970555248976983647,715565397467941110497953967569,1073348096201911665746930951183,1431130794935882220995907934819,1788913493669852776244884918471,2146696192403823331493861902127,2174932153697439208943291987327],431,0xece2000200030003ed6200020003000300072203ec620002000200651709ec6e000200030005ec620002000259edec65000200130035ecea000200020003002b3ee7ec650002001fece60002000300030005ec62000200030017ece60002000200030005b051ec650002007100a3ece2000200020003ec6300020003000d10afee63000200030003000300030005000704e1eff70002000200020002000200020002000300070029ede7000200050007001304e1ede700020002000200020005008900dfebe20002ece200020002000300110139ee6300020002000200020005000500054a57ede200020002000d05b317b9ebed00020005ece30002000300030d03175dec63000200020002ebed0002312dec620002000502570443ebe200023e65ece20002000200676727eee70002000200020003000300a301a5038fed6a0002000200020003000dede300020002000200020005001707db0003ece3000200030003eb6b0002ece700020007006d0239036deded000200020002000302e3ece500020003000b00170095ebe20002475dee7d00020002000200020003000500070035ee6d000200020002000200030007ebe200020007ebe50002003debe2000200470cc7ece20002000300030007ec67000200050029ebe50002ef6300020002000200020002000200020002000201fded63000200030003001f017501dfec650002ec62000200020005ebe20002000b0d0fec6e00020005000dec620002000300bf0161ed6300020002000500070061ecf100020005000703e5eceb00020003000b00c50233ed6300020003000300030003ee630002000200020002000200170017eceb00020005002b0959ede20002000200070269153d16e5ee6b00020002000200030003000300050355eee3000200030005000b00ef0305ec62000200020003ebf1000200058ca7ed6700020002000200020003ec6d0002000500ad00b3ef730002000200020002000300030003000501010337ec650002010d1931ed62000200a7015b018dec650002000300032755ebe2000200b3ece30002000300050005ec620002000200590f29ec650002001fece60002000300030005ec62000200030017ece60002000200030005b051ec650002007100a3ece2000200020003ec6300020003000d10afee63000200030003000300030005000704e1),
    (3088403658250363676699469974837,523764363095090915931491353194,2564639295155272760767978621801,[3,508051432202238188453546612623,1016102864404476376907093225311,1524154296606714565360639837973,2032205728808952753814186450631,2540257161011190942267733063229,3048308593213429130721279675839,3088403658250363676699469974837],448,0xee6500020002000200020003adffec6700020003000d1087ec65000200020003ec6200020003ed65000200020002000300e30257ebe200020295ebe200020002ebe200020003ec620002000300054c73ebe200020002ed6a000200020003adffec6700020003000d1087ec65000200020003ec6200020003ed65000200020002000300e30257ebe200020295ebe200020002ebe200020003ec620002000300054c73ede600020003000b000d0043006bede700020007000b03fded63000200020002000500110059ece2000200020003001f02b3ebeb00020577edeb0002000200020002000500070083ece200020011ede50002000200020003001100130035ed630002000200020005000d6cfdec6200020002efe3000200020002000200020002000200020002000d00e3eb670002ece70002003b00c100c50119efeb00020002000200030005000500110011001100c5ede20002000d001f002f1085ec6200020007000703adec66000200030005edeb000200020002000200030003ebe20002000243930003ed6300020003000300170683ec62000200038609ece3000200030005ed620002000500050007000d8867ec62000200020005ede60002000200020005000d00350551ef6b00020003000500130025003d008b00c7ec62000200030003ece3000200020002002903a9ee620002000200030007000d00251a7d4997ed6300020002001d0043ec65000200b3018d0241ed6500020002000300110617ede70002000300050007002f46d5a41ded6700020005000700d3a0dbefed00020002000200020002000200030005000b001ded6200020002000b0355ef63000200020002000200020002000200050005001dedf1000200020002000200030007246bede2000200020007001fece5000200020003000b092fede500020002000200020003000bec660002000200032fedec6200020003ece5000200020002000313afec62000200030007ece200020002000b000d1b2feced00020011de77f1e7000200020002000200020002000200020002000300030005000b000bec620002000200110449ec63000200020002ece300020002000200efec630002000300c1ece70002000200020003458febe200020002ed6a000200020003adffec6700020003000d1087ec65000200020003ec6200020003ed65000200020002000300e30257ebe200020295ebe200020002ebe200020003ec620002000300054c73)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group24 {n : ℕ} (ha : 2564639295155272760767978621643 ≤ n) (hz : n < 21025985399318000667812663685551) : Ladder.Covered n := by
  exact checked 2564639295155272760767978621643 21025985399318000667812663685551 [
    (4385533194715516420913241987791,743745395595029100622715255496,3641787799120487320290526732373,[3,721433033727178227604033797919,1442866067454356455208067595981,2164299101181534682812101393953,2885732134908712910416135191793,3607165168635891138020168989661,4328598202363069365624202787537,4385533194715516420913241987791],416,0xece20002000300e30223ed050002004902cf5675ece200020002000b0125ee670002000300030007000b0011001dec630002000300052573eded000200050025004f0119ed6200020003000500050035eb6d000292f3eb620002ee6c00020002000200050007001302c5ede5000200020002000300030003ec63000200020002ece200020002001100130035ede70002000200020002000345e3ed6200020002028d04a9063def6b000200020002000300030007001f003b364fece30002000300050011009dee6200020002000b000d002f00430277ee65000200020002000200030017089fece20002000300073469ece20002000200030013ed670002000500050005002f0419ece200020002ec620002000200053611ebe200020017ed63000200030007000b000b0047ee620002000300130029024102d7120d556f0003ede600020003000300030071ec6200020002000bede30002000200020002000200ef00f1ee63000200020002000200020002ece2000200020003002f550dece20002000200030191ed660002000200020005001701a3ef62000200020003000300050007000b001d0089ede300020003000300050007ec6300020003006701e7ede20002000300070007000703fbece200020003000301cf1ee3ee650002000200020002000200030003ec63000200020002ede2000200020005000d001dedeb000200020002000302cf06410779ef6d0002000200020002000300030043006100715713ef650002000200020002000300070013ec63000200020002ebe20002017f020bebed0002011bece3000200020002004f0d2bece3000200030003a7e3ece2000200020003002b0125ee63000200020005001d006107c3ec6200020003006d0347ece30002000306bbec660002000500051445ece200020002000500493aa9ee6300020002000200020013040fec7300020005001fed6b00020002000200030005033bed6b0002000500250dbdeb620002ed63000200020002000d000d003bec6200020002000da12feded000200050025004f0119ed6200020003000500050035eb6d000292f3eb620002ee6c00020002000200050007001302c5ede5000200020002000300030003ec63000200020002ece200020002001100130035),
    (6227457136496033317696790778377,1056118461744941322884262686214,5171338674751091994812528092369,[3,1024434907892593083197734805633,2048869815785186166395469611537,3073304723677779249593204417209,4097739631570372332790939222873,5122174539462965415988674028507,6146609447355558499186408834141,6227457136496033317696790778377],414,0xed620002000200037cedece30002000200020007ec6200020005015b21fbed6300020003001101610b7bec650002000b0043ece3000200030003000d0107ee63000200020002000b000d00111cf3ec62000200020313ece5000200032285ece700020005000b00170a93ece2000200020007002b7aa1ec67000200030007ece30002000200020002eceb00020003ed660002000200030007003501a3ed6200020002000d003d00891319ebe2000200a7ed6500020003000d0097009d0277ec6500020761f0ea00020002000200020002000200020002000200030029035f637ded6300020003000b0935730deb620002ede300020002000200020002001f0083f077000200020002000200030003000b000d0185ece2000200020007000726adebe700020007ee6300020002000200020002001d001d05d5ec620002000200b5ed620002000300030003000708710003ef63000200020002000200020002000200a3ede7000200020002000200030005ec7500020003000d14b1ebe20002004fece20002000b00110043ef66000200020002000200020005000500070fb315b5eee3000200020002000201370b570c25ec650002000700710481ebe200020007eb650002ebe500020007ede3000200020002000200430049ec65000200020003ec6500020007001700d3ee67000200020002000300031d09ece2000200030003006b14b7ec6200020002eb620002eee30002000200020002000200020002001d0529ede50002000b000b000d001d007f04d5ee65000200020002000300070007ebe300020003ec6300020003011bec6700020007000b2b27ede200020003000b000b001fd513edeb000200030005000b000d003b0287ece20002000300030007ed6b00020003000500130053ed6300020003000d017bece200020002000300351bbfede3000200030003000b002f0251ed6c000200030003000500050a1fee6200020002000300050007000b0089ed6200020002000586f5ece300020002000200059751edeb0002000200030005000d0089ec62000200020043ec650002000200036719ee63000200020002000b000d00111cf3ec62000200020313ece5000200032285ece700020005000b00170a93ece2000200020007002b7aa1),
    (8842989133824367311129417309101,1499688215677816678495638875226,7343300918146550632633778434061,[3,1454697569207482178140769708989,2909395138414964356281539417999,4364092707622446534422309126989,5818790276829928712563078835981,7273487846037410890703848544957,8728185415244893068844618254001,8842989133824367311129417309101],417,0xede70002000200020003001d06c5ef6a000200030003000b000b001100131e3dec630002000300b501c9ede500020007000b000b000b009503d1eee30002000200050005000b001f0029ece200020002000300130ec3ede2000200030003000d000ded770002000200020003000730a3ec620002000203f1ee6b0002000200020002000300030005018dee6300020003000d002b007f02efedeb0002000300050005000b01b108dbece20002000200fb39ebece300020002000200056ff7ec6200020007283fefe300020002000200020002000700a701cf0419ee63000200020002000200020067007100e5ece3000200030011018d03d1ede200020002000500110059015dece20002006503cbdecdec6500020035ee62000200020003000300030007000b000dece300020003000300133df30003ee670002000200030003002fec6700020003000b062fece50002001300b3014b0409eee500020002000200020003000d0463050b0f47ecf700020011ec6300020003001d7e67ee66000200020003000700130013002f0c6deefd00020002000200020002000200030481ec62000200020029ec620002000200290233ece2000200020003000bede20002000300030003ece200020003000d001f0029ebe700020005ebe200020003ebe3000200034e2bece300020003010701f3ede60002000200030005000b021d0be9edea000200020005000d0fa31085ece2000200020003ec6500020003000bef0c000200030003000300030005000b000b001dede3000200030003000b000d0047eb6b0002ece2000200070011002b009dede200020002006b03b90cc7ebe3000200039949ed6200020002000300e903a9ec650002000b0017ebe20002006bec6300020003003d00dfefe7000200020002000200030003000500050005ef6300020002000200020002000200020002000bed670002000200020005008b26ddebe700020007ede3000200020002000200020002edeb000200020002000300030007ee6b00020002000200020003001306df10c9eee30002000200050005000b001f0029ece200020002000300130ec3ede2000200030003000d000ded770002000200020003000730a3ec620002000203f1ee6b0002000200020002000300030005018d),
    (12557044570030601581803751736987,2129557266262499683463805130764,10427487303768101898339946606271,[3,2065670548274624692959890976869,4131341096549249385919781953807,6197011644823874078879672930693,8262682193098498771839563907547,10328352741373123464799454884411,12394023289647748157759345861297,12557044570030601581803751736987],427,0xece3000200030029ece300020002000200051a11ee6a00020002000200030003000bec67000200050005149febe200020002ec62000200020003f1f300020002000200020002000200020002000200030005000500070007ef650002000200020002000200030003000300130269ebe200020139ede20002000200050061ec63000200020002ece300020002000200022209ebe700020003ec650002000300112ff9ede30002000300070007000b07cdec6200020002000d0e59eee6000200020003000700110035003deee600020002000300030005000500430107021dec63000200030011ed620002000200030003000dece200020002001f0059ec62000200070035032beee30002000200020002000200bfed62000200020007000b001f0527ec6200020002000dec6600020003000b205fece7000200030005ed63000200030003000b0011003dec62000200020005b5dfee670002000500070007003d4fa9e045ede7000200030003000700070017ece200020005000b00e5ece600020005013d01a301b70003ee62000200020007001f57c5ed660002000300030005000b6731ede30002000300030017001d00250059ed6200020002000500050017adf9ede5000200030007000700353841f2650002000200020003000300030003000300070007000b00290029003d87ddeee200020002000300030003000b000b000d001debe200020002ef6a00020002000200020002000300070239ec63000200020002ec6500020007002b017fed6300020003000d00c729e3ede7000200020002000200030005edef0002000300030007000d003b0239ebe300020003eceb000200050089ed670002000200020003004f0a67ec62000201ebec6700020003073714bded66000200020003000b0011ec6200020003000d4ce7ede2000200030005000700bf85d5ed630002000300030005ede200020002000300030003000501afece500020035162524d7ed65000200020002000200030527ed6300020002000200028105edeb0002000b05c90a391951ece3000200030003000307bbeceb00020005000501bb4609ebe200020139ede20002000200050061ec63000200020002ece300020002000200022209ebe700020003ec650002000300112ff9ede30002000300070007000b07cdec6200020002000d0e59),
    (17831003289443454246161307424691,3023971318092749550518585787756,14807031971350704695642721637129,[3,2933252178549967064003028214193,5866504357099934128006056428389,8799756535649901192009084642533,11733008714199868256012112856663,14666260892749835320015141070821,17599513071299802384018169284947,17831003289443454246161307424691],445,0xed630002000300030003ec650002000200036845ec63000200020002eee200020007000b000b000d000d0035ed62000200030007000d001700fbf065000200020002000200020002000200020003000700a70bb9ecea000200050067ede2000200020003000b002b004f0175ede3000200030005001100ef03b9ebe20002ece200020002000500250119ed6a000200020003000300052e7fede5000200020003000b001701ebf0650002000200020002000300030003001f009d07c33fdded6300020002000200d325bd29f3ed63000200020002002906bbed66000200020003000d001fece3000200030011eceb00020003000500050359ede600020002000300050005ee6300020002000200020002000500170053ede60002000300030003000300032ba5ed670002000200020003ec630002000300032fb3ebe200020002ece300020003000d0097ec62000200020013ede2000200020003004f1d63ebe200020002546dec6b000200050035095f0003ed6300020002000200020281ebe200020029ece2000200020003000bf0e3000200020002000200020002000200020005000500050017eee70002000200020002000200030003ed62000200020003000b000d0281ee650002000200020002000200030007ede2000200030003000300030003015beeed000200020003000300130167ece20002000700070013003bec75000200030003ebed000200292b33f1630002000200020002000200020002000200020002000b000b0409ece7000200020002000310f1ee62000200020007003500b5ec670002000700350259ebe50002062f969dec6a000200c50c89ebf700020005b9efee630002000300130029010d5cedece3000200030017002f00c5ee62000200020003000300050005000bed72000200020003001315256227eeea0002000200030005001f1645ec750002000300051871ece6000200050007001debe200020017221bede500020002000200020003001febe500020003ecea000200020003000541e7ebe20002ebe200020002ed650002000200030003e4e9ed6500020003000b000b0013003bed6700020002000300050005ec62000200110269ece2000200020013003dece20002000200030043d55fecea000200050067ede2000200020003000b002b004f0175ede3000200030005001100ef03b9ebe20002ece200020002000500250119ed6a000200020003000300052e7f),
    (25320024671009705029549053479711,4294039271691704361736389794160,21025985399318000667812663685623,[3,4165218093540953230884298100419,8330436187081906461768596200801,12495654280622859692652894301139,16660872374163812923537192401589,20826090467704766154421490502097,24991308561245719385305788602503,25320024671009705029549053479711],379,0xed6200020003001d0955ec620002004700c7021deee2000200020003000300030003000300f1ed6200020002000300433e23ece2000200020005001d08f5ec8200020005ece70002000200020003ebe50002008b01c1ede200020003002900290c070fa7ece500020013003b819debe3000200033b71eee5000200020002000200020003000d002fefe50002000200020002000300030455065506dfec62000200030003d3c9ede3000200030003001700290097017bed6200020002007febe2000200a70133ed63000200020002000200024091ece60002000200030427ece2000200020005000bece2000200030017006bece60002000300030017d141ece5000205298413ec660002000506cdecea0002000200030005091dece7000200030005624bec620002000201cdebe50002007101330003ece3000200030305eeea000200020002000200030013001302e3ec6200020002008b009dec65000200434253ebe300020003ed6300020002000200020005ece200020007000b00110119f067000200020002000200020003000500050025ec7100020005001d215fece2000200020011025f4be9ebe700020007ed6300020002000200020011ec6500020017001d244debe200020dcdede200020002000300030239ed62000200020005001100ad871deb650002ed6600020005001d006500c1ed670002000200020003001123efede6000200020003004904d5204ded6700020003000500130119ed6600020003000300050007ee630002000200020017001701b70af10dd5ef65000200020002000200030003000300071387ece6000200030005ec62000200030005095fece700020029ebe20002010d02c5ece600020002000300050aabebe2000200027993ed63000200030067006d146fede200020002000300053ba7ec6200020007003b01b1ed6200020002000300055341ece300020002000200051087ec8200020005ece70002000200020003ebe50002008b01c1ede200020003002900290c070fa7ece500020013003b819debe3000200033b71)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group25 {n : ℕ} (ha : 21025985399318000667812663685551 ≤ n) (hz : n < 172379820759771932500023530315435) : Ladder.Covered n := by
  exact checked 21025985399318000667812663685551 172379820759771932500023530315435 [
    (35954435032833781141959650855177,6097535765802220193665676515926,29856899267031560948293974339329,[3,5914609692828153587855706220483,11829219385656307175711412441091,17743829078484460763567118661561,23658438771312614351422824882029,29573048464140767939278531102499,35487658156968921527134237322963,35954435032833781141959650855177],435,0xed65000200020003ec62000200020013ece30002000300050005395bec620002000d4fd953e9ec62000200020007ede7000200020002000200030005eeed0002000200020002000300050007001d12b5ee63000200020002002900e907275213ede20002000200030003a7d1ebe300020003b069eee3000200020002000200020002002f0059006def62000200030007000b02772bbdece300020002000200020f7fed630002000200020002000221d7ec6200020003001f1271ed62000200030003000500590059ece50002007f009deb620002ebe200020002ec62000200030047013debe500020003ee63000200020002000500b50167ed6d000200020002000300131d9feb620002ede30002000200020005000d00170287ef63000200020002000200020002000200020833ed6200020002001310e73cddede200020002001100130067ec6200020005002b020bec6300020003008301cd0003ece200020003ebe200020011ece50002000200020003ebe2000200025323ebe600020003ece2000200020003000bece3000200020005002900c1ee6300020003000300050005007f0281ed6200020002000700130025009deee200020003000500130059021d05adee76000200020002000200030003000700bfec66000200020003ec6d00020011017fed6300020002000200020013ee6a00020002000200020003001f00470133eeeb000200020002000300050035006105d1ece20002000200030003ef660002000200020002000500050011006b0745ede300020003000300050007000def650002000200020002000200020002000300a30305ede2000200020013153d19cfed620002000200030005002908f5ece30002000300170397ec62000200020007ed6a0002000200030011043f079fece20002ed63000200030003000b00110043ede3000200020002000200020002cce5edfa000200020002000300070013eb670002ebf30002001d07dbebe200020003ece200020003001701c9ece300020002000d001f002bec6200020083b5afee6200020002000500070007001d4879ed620002000300030007ed670002000200030003000d0565ebe50002001debe200020003ebe2000200054c21ee63000200020002002900e907275213ede20002000200030003a7d1ebe300020003b069eee3000200020002000200020002002f0059006d),
    (51055297746623969221582693552301,8658500787439152675005255126202,42396796959184816546577438426183,[3,8398745763815978094755097472453,16797491527631956189510194944957,25196237291447934284265292417459,33594983055263912379020389889921,41993728819079890473775487362441,50392474582895868568530584834933,51055297746623969221582693552301],436,0xeee50002000200020003000300130175ece3000200020005000deb670002ebe20002002fec630002000300a7017fec6300020003ee6200020002000300030003000300050043ed630002000200020013014bec6d00020005004900dfee62000200020005000500117f39ef8b0002000200020003000500050005000500110f59ed62000200050005002950d5ebe200020002ece3000200030003001d2897ed6500020003001f0239ece30002000200020119edec0002000300030005000500052a65ee620002000300070007001d001d01a3ece30002000200020005ece50002000200030003e61bed620002004f0df3ece5000200110013001d0035ece30002000300030a3d0d4fece2000200020003002fec630002000300efed630002000300030011001d004fece500020869ece30002000200020011ed650002000200020003000d3023ede200020003000300050007000debe5000200830139ee630002000200020002000200020002ed6600020002000200050007ede200020003000500050005000700950003ede20002000200030007000b0065ece200022add3b45ebe70002000396fdec6200020005006dedee0002000200020003000300b5ecef00020003000b000b0071ede200020002001d0425ed650002000200020003000307b5ebe2000200055c1ded62000200020007000b0dabece2000200020005000bece20002000200030067364fec6200020003ed630002000300ef010d0c9d8563ece2000200020025eee30002000200020002000200020005005306a3ebe500020007ed630002000200020002000280e7f163000200020002000200020002000200050007001105e7a86debe200020003358fece20002000200030003ede30002000300030007000d004febe500020003ec620002000200432aebee6e00020002000200030005ebe2000200250ed5ede3000200020002000200290047ec6300020003001109efedea0002000200030003000503c7ed6300020003000d000d0167065bece200020002000b0049ece7000200050059ed670002000200020003003b0053ede600020005000500050295135dece500020002000304e1ece2000200030003006b18c7ee62000200020005000500117f39ef8b0002000200020003000500050005000500110f59ed62000200050005002950d5ebe200020002ece3000200030003001d2897),
    (72498522800206036294647409205861,12295071118163596798507467646338,60203451682042439496139941559561,[3,11926218984618688894552243616959,23852437969237377789104487233971,35778656953856066683656730850921,47704875938474755578208974467903,59631094923093444472761218084861,71557313907712133367313461701893,72498522800206036294647409205861],424,0xeeea0002000200020002000200030003eced00020003000504c7ecec000200030003000582d5ed620002000200df01f7d567ed6300020002000200050005ec6700020005001d0641ece2000200020005003bec6500020003ede700020007000b000d0115025705d5ece20002000300290f7fed63000200020002011902f53091ed630002000300250641ed62000200020011003b0047ed63000200020002002b002f0295ed6700020002000200030025ede3000200030005001101a501c90301ec62000202234e85ece200020007ee6d00020002000200020003000700110047ed650002000200020003000bec620002000300430419ebe20002006dec620002000201674115ee73000200020002000300030005000bee6700020005000b000b000d035fec62000200030003a289ec620002002bec620002000200031f91ed6200020007000b0029004901850003ec7100020003eced0002000200030005ece3000200030017001f85d5ed63000200020002000201f3ee650002000200020003001d005300b5eee20002000200030003000b000b0025006b009ded620002000300050035ee650002000200020002000200030003ece20002000200030095cb99ee62000200030003000500250025004fec6d0002000500a3ec65000200020003ebe20002001fb8f7ed630002000200020005ebe2000200610161ed620002000500070185ece2000200020005000d0101ede300020003000300050679ec620002000d000d0239ece3000200030007003b0065ece5000201b1ede20002000200030003000700110017ed63000200030003002f003ded630002000200020002000221f5ece200020002000b0011eceb00020003005911c553b9ece20002000200050083ede500020002000200020003ebe500020e2f40a9ee6200020002000d000d000d0025ef6300020002000200020002000200020002000202cfec670002004700ef03cbee62000200020003000300030427ebe500020047ede500020002000200020002000302f5ed63000200030003000bedf100020002000200030003003b08e9ece600020003006b010fece200020002000300110377ece2000200020005003bec6500020003ede700020007000b000d0115025705d5ece20002000300290f7fed63000200020002011902f53091),
    (102947902376292571538399298778997,17459000987792307453880584340050,85488901388500264084518714438997,[3,16935230958158538230264166809893,33870461916317076460528333619773,50805692874475614690792500429633,67740923832634152921056667239513,84676154790792691151320834049461,101611385748951229381585000859329,102947902376292571538399298778997],477,0xee650002000200020002000300110049ebe200020002ee6a0002000200020002000300070f0dee630002000200020002000200efee650002000200030007000700070007002beee30002000300030003000300050007028325bdece200020002002fede50002000200030003000300a3ebe300020003ece300020002000200130209ed7300020005000b00e5ede500020002000300030003000d1421ede3000200020002000200020035eded0002000200020003000500050161ed660002000300030017ec6200020002018dec63000200030003c211ecf10002000200020003ee65000200020002000700070025ec6600020007000bece700020002000200030c89f0eb00020002000200020002000200020002000300050005002f002fece200020007001d1241ebeb00020025ed6700020007000d01b7ef63000200020002000200020002000200020005022dec62000200030003edeb000200020002000300030003ede20002000200050005000502a1266fed6600020002000300177267ebe50002006bede50002000200020003002fec62000200030049ebe20002003502a1ec65000210852a833b810003ed62000200020003001fece300020002000203b90985ec62000200020101ed62000200020005003d16ebed6600020003000300059e95eb620002b201ece2000200020003ebe50002009d27efed62000200070025002f84afece200020003000b1051ef0f000200020002000300050007002900350841eee3000200020002000200020002001d008bebe200029c11ed650002000200020003033dec6700020005ec6200020003001f3841ece20002000200030013ec6200020002000bec6200020007001306c5eee5000200020002000b002f05152441ec670002000300070617ed6300020002000b0071387dec6a000200030005ec6300020003000bede500020002000200030003002b002fede60002000200030005001fece300020002000203b90985ec62000200020101ed62000200020005003d16ebed6600020003000300059e95eb620002b201eef60002000200020002000200020003ece50002000200020003ed63000200020002001d137b2821ed6500020002000200020003eee700020002000200020002000200030119ebeb0002ebe20002003b0313ede500020002000200020003006b02efece200020002002fede50002000200030003000300a3ebe300020003ece300020002000200130209ed7300020005000b00e5ede500020002000300030003000d1421ede3000200020002000200020035eded0002000200020003000500050161),
    (146186021374335451584527001306857,24791781402665076584510427571038,121394239971670375000016573736089,[3,24048027960585124286975114744057,48096055921170248573950229488063,72144083881755372860925344232043,96192111842340497147900458976221,120240139802925621434875573720237,144288167763510745721850688464199,146186021374335451584527001306857],422,0xed6500020002000300130067ede500020003001f003b062bece2000200030005001d07c3ede600020002000300030011ece200020002000500072969ecea0002000200020003253ded63000200020002000bbe8dee63000200030003003b00950095089bef6b000200020002000200030005004700711669e7d7ed620002000300031ead26ddeced000200020003ec620002000300c51a23ece20002000200070011eceb00020005000b2203eb620002ed670002000200020005003b01fdede500020007059305f3ebe200020002ece2000200020003006d00b5ede30002000200020002000b000d031debe200020002ede60002000200030003010d10f140b1eee30002000200020013003b04d52011ed620002000300030003001fece3000200020007001100adeeea0002000200030003000500050053022ded63000200020002000b0013008b0003ed630002000200020175ece30002000300030007ed6200020003000300130047ece3000200020002000210e7ede30002000200020061011b6221ebe300020003ece200020002000b009700adec6500020003ede20002000200030003001d0061eb620002ed63000200020002001f00f11997ee670002000200020003000300034445ec62000200020003ee66000200020003000300070007000bed62000200020003000700250025ec6300020003ec63000200020005ebe5000200b500bfed62000200030003000bece30002000200070007ece200020003000b00134ac3ec670002001d0ac1ebe500020053ede7000200020002000300050005024bef62000200020003000300030005000b1c8dece3000200020002e95fece300020002000200610191ece500020003007103dfebed00020003ed6a0002000200020003006b059fede500020002000367abed6300020002000200050053017fed6a000200020005001700c10133ece5000200110011002bede30002000200020002000202cf4a6bece300020003000b0097ee620002000200030003000b9f8fec6500020043009700b3eb650002eced000200050097013dece3000200020002010deee5000200020002000200030003000700070011ed63000200020002000bbe8dee63000200030003003b00950095089bef6b000200020002000200030005004700711669e7d7),
    (207584150351556341250028338893537,35204329591784408750004808578102,172379820759771932500023530315599,[3,34148199704030876487504664320869,68296399408061752975009328641663,102444599112092629462513992962549,136592798816123505950018657283329,170740998520154382437523321604147,204889198224185258925027985925083,207584150351556341250028338893537],477,0xed62000200020003000300efee6500020002000200020003ee6500020002000200020002000300431e71ebed00020373ee65000200020002000200070007000700e5ebe500020007ec62000200020013eced00020003001300c100c1ef63000200020002000200020047623bece6000200020003000509a3ec63000200030005ebed00020003ec6300020003000b03c7ede20002000200030003000b16f9ec62000200030003c719ede300020003006b00fb01f3ec63000200020002eb6200027835ece300020002000201d3ee6500020002000200030003001ded620002000200030003001701afef65000200020002000200020002000200020007041bede500020007000b000bebe200020002eee70002000200020002000300030003000d000dedfd00020002000200030005002501afed6700020002000200020003ed6300020003000500350bc3ed63000200030007000b01071eadece30002000300490db7ed620002000500130013ece3000200030003014bec62000200020017ed63000200020002000200070745ec62000200030011ebeb00020005ec66000200030003ec660002000b000bece300020002000200020eef0003ece200020002ece200020005000500110445ece200020002000300710481ec6500020007ee65000200020002000200030003000d0067ebe200020002ede50002000200030003000b06bbebe2000200950a75ee65000200030003004f00fb033d34a5ec6300020003ed630002000200020007003b0337ebe500020003eeeb00020002000200020002000200030005eef100020002000200020003000500070053051bede20002000200110ce32c2fece50002000b000d0029076dec6500020017002febe20002ec6600020007001d0373edeb00020003000300030007000b0119efe300020002000200020002000200020002458fece50002000300030003ede5000200020003000d000d004f0097ece20002000200110025ed620002000700070007a7b9ebe500020011238fede200020003000300030025ec62000200025afbece200020002000704a30a7fec62000205dbece2000200020005000b01b1ed62000200050005000500075047ece2000200030013ece300020002000200130eb1ece20002000200050617ee6a000200020003000500c7ebe3000200033b71ec63000200020002348bed6b0002000200020003003b025fef63000200020002000200020047623bece6000200020003000509a3ec63000200030005ebed00020003ec6300020003000b03c7ede20002000200030003000b16f9ec62000200030003c719)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group26 {n : ℕ} (ha : 172379820759771932500023530315435 ≤ n) (hz : n < 1413241854820983967261430962822103) : Ladder.Covered n := by
  exact checked 172379820759771932500023530315435 1413241854820983967261430962822103 [
    (294769493499210004575040232293847,49990148020333860425006828337024,244779345478876144150033403956859,[3,48490443579723844612256623486961,96980887159447689224513246974019,145471330739171533836769870460987,193961774318895378449026493947913,242452217898619223061283117434841,290942661478343067673539740921761,294769493499210004575040232293847],467,0xed620002000300a3ed620002000200050007000b004fec6a000200020003ece600020003001f002f0649f27700020002000200020002000200020002000300050005000b000d00490425ebe2000200032cefee650002000b000b0025002f0047ece5000200020002000d0ec3ed63000200030005001ded630002000200020002002901cdee630002000200020002000200650a8b2ab9ef6700020002000200030003004f010d2821ec650002000b001dede300020002000200020002004336b9ec6300020003001dece30002000200020013ec63000200020002ec670002000700431343ed62000200020059ebeb000201750e27ee6700020002000200030005000500050a3def6500020002000200020002000200030003ec62000200020007ab5bed62000200020005002900ef0119ece2000202e733adee63000200030003000300030003000712dfece30002000200020002ec63000200030003eb620002ed630002000200020002ebe200020003eb620002ece200020002000500050283ed620002000200030003017f1e2f0003eee300020002000200020005000d00110011eceb00020005075724f5eee60002000200020002000200050005d597ec6300020002000bed620002000b000d0017002b0683ed620002000b0017042dec62000200030003ee6e00020002000300050005000700170067ec6200020029010dee63000200020002000200020002001fec62000200020003ec62000200020167ec6200020002017f06c5ebe20002ebe2000200a7ebe300020003ec650002000b001fed6300020003001100470059060def63000200030003000300030005000b002b0419ebf3000217c92a8bece3000200020002018dece200020002000bece6000200030005000d0175ebe200020002ed6500020003000300030013ed6200020002000504430595f0630002000300030003000300030003000700070025004301a5ee6d00020002000200030005ec620002000200110515ee630002000200020002000b001300830175eee7000200020002000200030005000b001fed63000200030003000d0a39ee75000200030003000300030005000b0139efe70002000200020002000200030005000d00110011eceb00020005075724f5eee60002000200020002000200050005d597ec6300020002000bed620002000b000d0017002b0683ee650002000b000b0025002f0047ece5000200020002000d0ec3ed63000200030005001ded630002000200020002002901cdee630002000200020002000200650a8b2ab9),
    (418572680768878206496557117640871,70986010188874081803509690272776,347586670580004124693047427368143,[3,68856429883207859349404399564701,137712859766415718698808799129311,206569289649623578048213198693927,275425719532831437397617598258543,344282149416039296747021997823163,413138579299247156096426397387853,418572680768878206496557117640871],451,0xede200020003003d00bfede3000200020002000200020002ece20002000300110067009dec6200020007001fed63000200020002000700170f7febe2000201e7ec650002002f0151033ded7100020005015bec62000200020005ebe200020002ece7000200020002000315c1eb620002ec63000200020002ece300020002000200057f87ece20002001d002bd169ec620002003d004f01a3ece50002000200020003ed650002eee3000200020002000200020002000200170025ebe2000200032f4bb46bebe200020007eb650002ec6500020007002f008beeee000200020002000200030005001302410dd5ece2000200020011ebe300020003eee50002000200020002000200030003000d04a9ed6200020002000700070007ede700020002000300050005ece300020003000300030fe9ebed00020b15ebe200020003ec67000200050061ecfd000200030005000d00c5ece50002006700a3ec620002000b0061ece200020003001f0ef9d481f06a000200020002000300030003000300030003000b0d3fec62000200020003bb270003f06a00020002000300050005000700130029002f009d08ddec65000200036f61ede6000200020003000300031bd9ecf3000200020003000bec620002000200032f11ece3000200030005ece2000200070007003b0097ed620002000300030003ede500020002000200030003039707e1ed660002000500ef025f05aded630002000200020002006100dfede60002000300670bb71d1bec710002001f003d1085ebe200020002ece30002000300030003edea0002000200020003001d0053ebe2000203e592d5ece300020003001f0071ec6200020329ee6200020002000300030003000300bfede700020002000200020003004f00efed6500020002000300030065ece50002000200020003ed6300020002000200020017ec6b00020005000d871fece20002001f1b418a5beee500020002000200030003000700e9ebe700020005ede200020003000300030007005301e7ec63000200030003ed6600020003000b000d005303d1ee6200020002000300670bb71d1bec710002001f003d1085ebe200020002ece30002000300030003edea0002000200020003001d0053ebe2000203e592d5ed7100020005015bec62000200020005ebe200020002ece7000200020002000315c1eb620002ec63000200020002ece300020002000200057f87ece20002001d002bd169ec620002003d004f01a3),
    (594373206691807053225111096962681,100800134468201196160983757773510,493573072223605857064127339189203,[3,97776130434155160276154245040319,195552260868310320552308490080677,293328391302465480828462735120991,391104521736620641104616980161297,488880652170775801380771225201673,586656782604930961656925470242009,594373206691807053225111096962681],476,0xed620002000200030067015bed67000200030035b5afee66000200020003000300030005000b0065ee6300020002000200020002000b000deee5000200020002000200020003000302cfed62000200020003000500290043ede30002000200020005000b1ddbece200020003000d00c5ec63000200030071ed6b00020002000200030043ec66000200050011ece2000200020005000bee71000200020002000300070059014bdea7ede20002000300070047004f0059ee630002000200020005000b003dede50002000200020003000300113fddebe200020025efe300020002000200020002000200020002001f0067ede20002000300030003000b000d0071ee6500020013001d010dbd59ebe200020002ebe30002000368edecef000200030005000512c1ed6700020005000700490053ec670002000500070bb9ece200020003000303d1ee63000200020002000200070125ebe500020029ece300020003002906df337fed620002000200030053207dede300020002000200020005001f00590003ede70002000700070017001febe20002001ded6d000200020002000300050287ee630002000200070007000b000d0515ed6200020003002b00711433dccfece5000200020003276bece3000200020002ebe200020002becfeee70002000200020003000300050013ec6200020002000345bbebeb00020005ec63000200030125ec63000200030013ed620002000200030003001d0151ece3000200030005ece500020003048b09f7ec6200020002000bece200020002000d004700efede30002000300030003003d1a2deeea000200020002000200030007001700c501a5ed6300020002000200020011eee300020002000200020002001f00f1ece50002001300130017ed6c000200030005000500070463ed620002000200030007ebe300020003ef76000200020002000200020003000300050005000dec660002003d00530283ece50002000200020003eb620002ef620002000200050005000b000b1529ee650002000200020002000300030007006bebe200020003ece300020003000b000d00efec65000201075563ec6f00020003000b0607ede3000200020002000b003debed000202cf17e9ec62000202e7ec63000200020002ebe200020007ebe200020017ec630002000300031a3febe2000203adedf100020002000200020003004f0757ede30002000200020005000b1ddbece200020003000d00c5ec63000200030071ed6b00020002000200030043ec66000200050011ece2000200020005000bee71000200020002000300070059014bdea7),
    (844009953502366015579657749429041,143136190944845698548596928949302,700873762557520317031060820479841,[3,138842105216500327592139021080887,277684210433000655184278042161839,416526315649500982776417063242663,555368420866001310368556084323549,694210526082501637960695105404423,833052631299001965552834126485249,844009953502366015579657749429041],463,0xede2000200020003000300c101dfed620002000200354291ed75000200020002000300051ab9ed670002000500050007ece3000200030003000d0337eb620002ed630002000200020007002f00f1ede3000200020002000200050025ebe20002022dee6500020002000200030013ed6500020002000300030003025fed660002000200020007008901b7ebe50002146bece300020002000212231993ed620002000300110043ece2000200030013002bece6000200030003000bede200020002000300050035006500fbebe2000204a3ece70002000300d30443ece20002000300070049009ded6700020007000bebe2000201d30427ece20002000200059eb3ebe200020005ed6a0002000200020002000313ebefe50002000200020002000200030003000b003b023965f3ede3000200020002000200020005ec6600020003ece300020003001300170841ec620002002beee30002000200020002000200020013002f0095ece5000200030011ebe3000200037fb5ec6200020025003508f50003ece500020003000bec620002000700352383ec63000200020002eb620002ec62000200020905ed6200020002000b0043ebe200020007ebea000200299a1bec6200020003006565e3ed63000200030003000bebe200020003ebe500020047ece200020002000300030aedede30002000300030043ebe30002000344f9ee6d00020002000200020002000200032813ec65000200070007ece20002000d000d00250035ece5000200073c17ed66000200070007001301fd09f7ed6300020002000200020011ece20002003b003dec6200020002000b0653ec620002001700430745ebe200020002ece500020003000bec620002000700352383ec63000200020002eb620002ec62000200020905ed6200020002000b0043ebe200020007ebea000200299a1bec6200020003006565e3ed65000209237939eee70002000200020002000300030003001309d9ed720002000200030005000dece2000200030005000504cfece200020002000300a7ece200020002000b001f024befe300020002000200020002000200020002001d457fece20002000202cfebe20002000bec620002000300fb0409ed6200020003000b000ded6d0002000200020003000706cdede300020002000200020002004f0065ede3000200020002000200050025ebe20002022dee6500020002000200030013ed6500020002000300030003025fed660002000200020007008901b7ebe50002146bece300020002000212231993),
    (1198494133973359742123113994059427,203253391141680891939007646900052,995240742831678850184106347159411,[3,197155789407430465180837417493147,394311578814860930361674834986241,591467368222291395542512252479293,788623157629721860723349669972371,985778947037152325904187087465427,1182934736444582791085024504958539,1198494133973359742123113994059427],453,0xec6300020003eee7000200020002000300030003000300050013ece20002000202a5ece2000200050005000503fdede20002000200030003001d4ac3ef620002000300030005000700070007000b001d5d31ebe20002ede200020002001f001f004900fbeb6b0002ebe60002000716ebee6500020002000300030007000d0185ed62000200020043014b0ce3ec6200020002009500e9ede6000200020003000300030007ece20002000201150223ed6500020002000200030013ef6d000200020002000300050007004303290427eeef0002000200020002000200020003016fec6200020002003b1bd7eee3000200020002000b000d000d03f14a5debe20002000ded62000200020005000dece6000200020002000521afede500020002000300030003003deb670002ece70002002900290097010dec6600020005000dee650002000200020003096bed67000200020003000d001100bfed63000200030003001103a90a31ede5000200020002000200020003ef7600020002000200030003000500070011003b059f0003ed620002000b000bed62000200020013001700e50119ece200020002000d00d3e257ece2000200020011ede20002000200030003000d002b003bebe200020007275ff06300020002000200020002000200020002000500070007eee300020002000200020035008300c51615ec650002001fece200020003000300290d79ecf300020005000d000dec6a00020003000b0b47ee6200020002001d006b0313ed62000200020003000d000d001feb620002ede300020002000200020007002f00a7ebe200020002ede50002000200030017001d0035ee7300020002000300030005000700ad05c9ed63000200030005001d0101ede5000200030003001f002fede50002000300070007002900dfebe500020007181dedeb000200050005000b001d0097ece600020005000d002b002bebe20002ec620002000235c3ed6200020002000b001704ebeb620002dac9ec66000200020003ece200020002157f3a4bec6200020003004791edec6200020007ed6500020002000300070125ece30002000200020265ebe2000200071877ece70002000500070007eee6000200030003000300030003000b1a23ee660002000200030007000b0011002f0269ebe20002ede200020002001f001f004900fbeb6b0002ebe60002000716ebee6500020002000300030007000d0185ed62000200020043014b0ce3ec6200020002009500e9),
    (1701861670242170833814821828570427,288619815421186866553390865748324,1413241854820983967261430962822183,[3,279961220958551260556789139775933,559922441917102521113578279551941,839883662875653781670367419327911,1119844883834205042227156559103921,1399806104792756302783945698879911,1679767325751307563340734838655831,1701861670242170833814821828570427],507,0xee6500020003001d00fb033b0373ede6000200030005000b002b003b007ff0e5000200020002000200020003000300030007000b004704b1ec620002000200110515ec620002ec6200020003000365b9eb670002eb620002ed6200020002000b00130047eeea000200020002000200020003000b001300dfed67000200020002000303adece20002000200c1017fec6200020002008901d3ee62000200020003000300030003ee63000200020002000200020011002bede70002000200030005000d0029ece3000200030003001d0371ebed000200fbeee6000200020003000700170025016f01bb0a39eee300020002000200020002000200070029ebe200027079eee20002000200030003001d008943579883ec65000200250053ece50002000200020003ec66000200030003189bec6500020003000bed620002000700170eb9ee6200020002000300030003000300111a23ece2000200020003ede5000200020002000200020003353bebe20002003bec63000200030025ebe200020002ed620002000300030013001700250003ede2000200020003000d2b6dec62000200050641ece6000200020002002b06a1ede30002000300050005002f00a7ed630002000200020002000bec6200020002001fec660002000300c70233ede20002000200050119020bebe20002001dede7000200020002000200030005035fed62000200020005000501e7efe500020002000200020002000300030007000dede700020002000200030003000500c1eee30002000200020002000200020002000b007fede30002000300050119020bebe20002001dede7000200020002000200030005035fed62000200020005000501e7efe500020002000200020002000300030007000dede700020002000200030003000500c1eee30002000200020002000200020002000b007fef6b000200020002000200030005007fec6600020003011b01ebee65000200020002000200020003004f0071ede200020002000300030003000bed620002000300030007ece2000200020003000d0355ec67000200070061076dec6b00020005ede5000200020003000300030089eef200020002000300030005000b00170035ed6200020002000300050005033ded6200020003000d0101ec6300020003002b0257eee7000200020002000300030003000300030a39ec6b00020005ec6200020002006dee7a000200020002000300030005000b03adece200020025002bece2000200020007006bb165ed6300020003000500a304a3a0b7ec620002ec6200020003000365b9eb670002eb620002ed6200020002000b00130047eeea000200020002000200020003000b001300dfed67000200020002000303adece20002000200c1017fec6200020002008901d3)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group27 {n : ℕ} (ha : 1413241854820983967261430962822103 ≤ n) (hz : n < 11586347702502957365425809523916423) : Ladder.Covered n := by
  exact checked 1413241854820983967261430962822103 11586347702502957365425809523916423 [
    (2416643571743882584017046942986497,409840137898085350505814982657710,2006803433845797233511231960328951,[3,397544933761142789990640533178007,795089867522285579981281066356181,1192634801283428369971921599534293,1590179735044571159962562132712271,1987724668805713949953202665890283,2385269602566856739943843199068281,2416643571743882584017046942986497],467,0xece2000200020003ee620002000200030003000300030011062bed630002000200021591ebe300020003ee67000200020002000200030005000d0029ecf3000200050017285bece2000200030003000bebe300020003ebe200020002ece200020002000300470047f0e300020002000200020002000200020002007100a7062fec620002000200051a7bed620002000200030419ece3000200030007000d03c7ece3000200030043016f0949ed67000200030007002fece300020003000b0049af27ed620002000200030003ed6500020002000200020003052febe200020003ece500020003000b0011ed6a0002000200030005ebe20002002902ddebe2000200026367ebe5000200bfeeee00020002000300050007ebe2000200027e2bece2000200030007001d0089ebe20002007febe5000200e904cfebe20002001fec62000200050017ebe5000200132291ecf30002000300050005ee6500020002000200020003003b0493ede3000200030005000d0017006dee670002000200020003000300130259ece50002000700711de1ee63000200020002000200070007001700170003ede60002000300030003001ded62000200020005000700c529a1efeb000200020002000300030005000700c703dfebe50002000797d9ed63000200020002000200076f61ed6a0002000200030005ece300020003000b001f9e17ee710002000200020003000b010f36d1ef67000200020002000200020002000200020003ede3000200030005001300170a57175debe200020002ef6200020002000300030003007f02411163ece200020003001d0049e6abeee3000200020002000b0013002f0043004775ebed6d00020003000500070071ece70002003b025fece70002000200020003ebe200020002ece700020002000200035d4fede2000200030003000700290035ece50002000d000d026bed63000200020002000200110443ec62000200030003ede20002000200070059008b12d1ede30002000300030003006bed63000200030003000b0013dcdfebe200020002ebe300020003ece30002000200020029ec6700020003000bec6200020007000b02a1ee660002000200020005002b00eff06b00020002000200020002000200030003000300050005ec620002000d001d5689eced000200050935249bede500020002000200020003009d12dff0e300020002000200020002000200020002007100a7062fec620002000200051a7bed620002000200030419ece3000200030007000d03c7ece3000200030043016f0949),
    (3431633871876313269304206650187251,581972995815281197718257270470324,2849660876061032071585949379717001,[3,564513805940822761786709552356277,1129027611881645523573419104712497,1693541417822468285360128657069079,2258055223763291047146838209425417,2822569029704113808933547761781637,3387082835644936570720257314137879,3431633871876313269304206650187251],453,0xec6300020003ec6300020003977fede20002000300030003000500490277ec620002000b0251ed6200020007000700fb0925ece30002000300030003ebe500020007ede3000200020002000200020002153dee62000200050005000501f7ed630002000300070013003b155fed67000200020003000d001fec6200020013006d0083ed630002000200020002000bece200020002002b008327c5eee200020002000300030003002500290083f265000200020002000200020002000200020002000200020003000b000d758bec65000201b7ec7300020007000d10fdece3000200030005000b6703efe30002000200020007004f014b038b07571dc5645dede300020002000200050007107bed62000200020003000d003502cfef6d0002000200020003000500050005001300e3ed6500020003000b00290137ed6500020002000200034045ed62000200020025009d236bede60002000200030005000d0025006d0003ed620002000202f94f49ebeb00020005ec63000200030371eb620002ec620002000200250595ec620002000739fbece60002000200030003ec62000200030ac10cebeee5000200020002000200030003ece7000200030003000759f3ece200020002002f00350061eee20002000200030003000b000b0313c065ed6d000200030005000500650445ec670002001705cfebe20002ec62000200020007edea000200020002000200020003ec6b000200050005ebe20002008b30cbee650002000200030007006d0089ede20002000300030005000500050029ec650002000700070923ede30002000200020067760fece60002000300050007366bebe500020443eee2000200020003000500070007000b0013ec62000200030005eb620002ebe200020002ed6500020002000200030003ed63000200020002000d001302a5efe20002000200030003000d000d00c1ece20002001100130017001dec67000200020003ed630002000200020002000225f7ece2000200020003050905b3ebe20002041b7b17ec6300020003ebe300020003ec62000200020003edf1000200020002000300050005015debe500021cf9ebe20002df37ec6300020003ece200020005000500430047ede2000200030003000300030003ec6d0002000504cd0a1fee62000200050005000501f7ed630002000300070013003b155fed67000200020003000d001fec6200020013006d0083ed630002000200020002000bece200020002002b008327c5),
    (4872920098064364842411973438197627,826401654057699300759925321236228,4046518444006665541652048116961431,[3,801609604435968321737127561599171,1603219208871936643474255123198331,2404828813307904965211382684797491,3206438417743873286948510246396809,4008048022179841608685637807996017,4809657626615809930422765369595199,4872920098064364842411973438197627],426,0xef650002000300030003000d001d003d0097ec620002000200039fc7ebe500020815ece2000200030017134fece30002000300110edbbce1ec6200020025ee6300020002000200020005001136076421eeeb00020002000200030007000d23f9c07febe50002000debed00020005ec620002000300131229ee660002000200030007006706a1ece20002000200030013038fede5000200020002000300b50cfbed6600020002000300050059ede30002000200020005000502e3ece3000200020002002f0175efe300020002000200020002000200020029002fec620002000500b3ebe20002000bece3000200030011001d0239ece200020003006dece20002000300070035003dede5000200020002000200030007ede30002000200020005000b00490137eee3000200030005000b004f0f312303ec67000200130059033debe200020002ece70002000200020003edea00020002000200020003ebe300020003738ded63000200030003000d002b00c10003ede20002000500070017019101f7ec6200027271ece6000200030005002f050bed620002000300030003ec620002000200070fb5ec7300020005015b0449ede2000200050011007f009dec670002001102e7ed630002000200020011002506fded6200020002000300030003ec62000200020005ec66000200050bf5ece5000200020003006d5df1ece20002000500c1ed660002000200030061038fefe700020002000200020003000300030003000300030347efe50002000200020002000300030003001f00b3ebe2000200430503ece600020002000300031f9deeed0002000200020003000b01750419ece20002000500050005015dec6b00020005ed6b00020002000200020003ec63000200030005b9ddec6300020003000deeeb00020002000200030005000500050043815feee700020002000200020003000302abece20002000300051fafed620002000200050005000706dfed6500020003001fdbcbeb6200027f31ec630002000300032b4fede7000200a7010d015d02410d2deee200020002000700170043016f01bb4c1bed67000200020002000300031f49ec6200020025ee6300020002000200020005001136076421eeeb00020002000200030007000d23f9c07febe50002000debed00020005ec620002000300131229),
    (6919546539251398076225002279025291,1173490348761933007079093954897508,5746056190489465069145908324127849,[3,1138285638299075016866721136250659,2276571276598150033733442272501257,3414856914897225050600163408751847,4553142553196300067466884545002447,5691428191495375084333605681253231,6829713829794450101200326817503841,6919546539251398076225002279025291],406,0xede50002000300250047024b092fed090002008902efed62000200020005000b0061062bece200020002006d04cdec660002000d00250059ede600020005001d042705e7ee6700020002000200030005003500350053ece2000200020003002bec6b00020005ec6200020005008900adede3000200020002000200050005ece3000200030007002b0259ede5000200020003006b0509276bef63000200020002000200020025060d3401ed6700020002000200030049015dece2000200030003000beb6d0002ebe70002002503b3eee300020002000200020007002f004917e1eef3000200020002000300030005599f6a2bec650002001f0049ece3000200020002031dece300020003000500170293ede30002000200020007060d2659ee67000200050005000501010529ed65000200020003000b000b0049ebeb00020017ede5000200020003000d004304e104e10003ede20002000300110047019919a9ece30002000200070337ece500020003002f0827ede2000200020003004700b50223c7c1ef65000200020002000300e303135b3d5d65ece200020025002b00df0125ed6f00020002000200030007ebe200020002ece300020003000b00610427ed650002008b00c514d5eb6d0002eb670002e663ec6300020003ebe2000200034a03ede7000200030007001f011903b3ec670002000300071381ede300020003000300030007ee6a0002000200030003000500df02e30f0bec650002001117cbeee200020002000300030003000d001304c7eee3000200020002000200050007001d001f001fed6600020003000500950161ed6200020002000b015b098febe20002042ded6300020002000700070029ed63000200020005001d00e9ebe200020007eb650002ec6500020007000b25abeffa00020002000200020002000300030005003dec6200020002001703adec650002000bebe3000200033541eee3000200030007000b000d0013004951b9ece2000200030003000758c7ede600020005001d042705e7ee6700020002000200030005003500350053ece2000200020003002bec6b00020005ec6200020005008900adede3000200020002000200050005ece3000200030007002b0259),
    (9825756085736985268239503233332551,1666356295241944870052313414923016,8159399790495040398187189818409571,[3,1616365606384686523950744012475409,3232731212769373047901488024950759,4849096819154059571852232037426117,6465462425538746095802976049901549,8081828031923432619753720062376931,9698193638308119143704464074852351,9825756085736985268239503233332551],446,0xee62000200030003003dec6200020007006100bfece500020002000300072f57eb620002ed62000200020005000501f3033def630002000200020002000200020007001d01c9ef63000200020002000200020002000200070007000bedf300020005000500110053ec620002019926aded63000200020002004f00610269ece30002000300e9ec6300020003000b03dfef6600020002000200020002000500050005000b0071ee6500020002000200030007001d04ffeb6b0002ec620002ed62000200050005000500170047ecf10002000500170049ede300020002000200020007003d00d3f0e30002000200020002000200020002000200020002000210af11d1ede200020002000b008b118debe500020edbece200020002000300050ac1ede3000200020002000500050007ec6b000200050061ed63000200030007002500b5ebe5000200670e21ece200020005ece20002000300030003ec6500020013001d0049ece30002000200070013ece30002000300070035017febe200020067ed670002000500590089aae9ec6300020003000d12df0003ee63000200020002000205c9096b5215ed63000200030005023924fbec62000200030003ede20002000200030005000d05e7ede50002000200020002000200030ffbeced000211592db3ecea00020003000500055f27ede2000200030005018553efec6300020003002505bfec620002000700070425ec62000200020003eee5000200030013002f00d303351d21ece200020003000301d32ccfece70002000500070061ede60002000200030007000d0025089fece3000200020013ede3000200020002000200070151040fece30002000200020043ebe50002ece30002000200020049b2c7ec63000200030e87ed620002000d0013002f013d01cdece3000200030005ece200020005000d004fed660002000300130013008b0133ee62000200020005000500530059c1cdecf700020005000d011bede7000200020002000200030005036dec71000200050005ec650002003bec63000200030003ec6700020003188518f5ece3000200030007001fece200020002000d7aa1eee50002000200020002000300030043004fed66000200030003000500130089edf300020005000500110053ec620002019926aded63000200020002004f00610269ece30002000300e9ec6300020003000b03dfef6600020002000200020002000500050005000b0071),
    (13952573641746519080900094580367747,2366225939243561715474285056451324,11586347702502957365425809523916551,[3,2295239161066254864010056504757813,4590478322132509728020113009515679,6885717483198764592030169514273591,9180956644265019456040226019031441,11476195805331274320050282523789263,13771434966397529184060339028547161,13952573641746519080900094580367747],487,0xece300020003ece30002000200020002ec6300020003002b062bebe200020002ec6200020003000721f5ede5000200020002000300030007f0ee00020002000200020002000200020003000b001d005302cfec670002001700832afbebe2000202e7ee6300020003000300030005000b0137f06300020002000200020002000200020002001f010defe300020002000200020002000200020002000200672225ee6200020002000300030003005301eb092beef3000200020003001100df02abec620002000300050a7bede3000200030005000700070c071877ede2000200030003000b000b000ded62000200020003000d00110a3dee63000200020002000700170949eb710002ebe200020017ebe300020003ed63000200030003002b00ad064debe50002ece200020002000300030869ebe200025fcfece50002000300030003ed63000200020002000200020b5def6c0002000300050005000d000d0035ed62000200020003001f00530101ec63000200020002ece70002000d000d001310c1efee000200020002000300030003000d002f0035004726cb0003ee62000200020003000d000d00ad4b0bece3000200020002ec67000200030005eceb00020005003b01197fc9ece30002000200020d3ded6200020002000300070007401bebe300020003ec620002000201f7ed6b00020005000500c5ece20002000300030003ece5000200070029033d09d9ee660002000200030003000d000d001fec6300020003000bebe200020035eee5000200020002000300030003000300110029ebeb00020005edeb0002000300030003eb620002ece3000200020002001102ddece20002000200030445ec62000200030049ebed000200130d85ec6200020013b40bee6700020002000200030003001f003b016fef710002000200020002000300030005eb620002ece3000200020002001102ddece20002000200030445ec62000200030049ebed000200130d85ec6200020013b40bee6700020002000200030003001f003b016fed6500020007000b07d31549ede3000200020002001101f3ece300020002000200025b4bec6a00020005000dede2000200020003002500f101f79635ef670002000200020003000300030005eb620002ece3000200020002001102ddece20002000200030445ec62000200030049ebed000200130d85ec6200020013b40bee6700020002000200030003001f003b016febe2000202e7ee6300020003000300030005000b0137f06300020002000200020002000200020002001f010defe300020002000200020002000200020002000200672225ee6200020002000300030003005301eb092b)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group28 {n : ℕ} (ha : 11586347702502957365425809523916423 ≤ n) (hz : n < 94989723539075512374605078147293403) : Ladder.Covered n := by
  exact checked 11586347702502957365425809523916423 94989723539075512374605078147293403 [
    (19812654571280057094878134279342847,3360040833725857635973484768490000,16452613737554199458904649510852937,[3,3259239608714081906894280225435439,6518479217428163813788560450870781,9777718826142245720682840676306081,13036958434856327627577120901741579,16296198043570409534471401127176937,19555437652284491441365681352612243,19812654571280057094878134279342847],451,0xee620002000300130013004f3127ece20002000200050005ece2000200020003000bed710002000200020003001700b3ed620002000300050017031dece20002000200033167ec620002000200070bcbece50002001f0029002fee7100020017059906df187f240bec620002000200112ec1ebe2000202815c89f1ee000200020002000200020002000200020003000300030003ee65000200020002000300070007001304ffece20002000300130119ece70002000200020003ece300020002000200490071ede5000200020002000200020003eee7000200020002000200020003000d004febe500020007136dece2000200028f1dece20002000500110049ec6200020002008b041bedf10002001f0025002b0059ece5000200030007000704c7ed65000200020002000300351223ed630002000200020059ebe2000200024cf3ec6200020002ebe200020002ee6d0002000200020002000300030003014bede300020002000200020002002bebe50002ec620002000200950107ede2000200030007002f0035003db5df0003ed6600020003001d2911ebe500020011ed62000200030003000b001f00b5ec65000200030097ed6b00020005000b006d0095ed66000200020003005309592fc3ee620002000200030005020b02390e1ded6700020007000deb6500028e1fec6d000200020003ec6700020005002b018ded62000200030005000d01756403efeb000200020002000200020003000300030005041bef73000200020002000300030003000d26c9f0eb00020002000200020002000300030003000300050005005901cdebe70002000debe200020175eee30002000200020002000200020002000216dbeee3000200030007000b000b001d003b0d79ede60002000300030005000b0013ece200020005003b007ff063000200020002000200020002000200020007001d43f1ed62000200030003000300470059ee6300020002000200130029009ded6b0002000500050005003bebe200020002ed650002000300110011001d0025ece2000200020071ebe300020003ec6200020002000d7e73ecfd000200050025002b0829ed6200020011001f24cdebe20002001ded6d000200020002000300052c87ec63000200020002ece2000200020017ec620002000200032fd1ec62000200059ef9ec620002000200074eb5ece50002001f0029002fee7100020017059906df187f240bec620002000200112ec1ebe2000202815c89),
    (28133969491217681074726950658911767,4771257983890717843082348362793928,23362711507326963231644602296117887,[3,4628120244373996307789877911910181,9256240488747992615579755823820421,13884360733121988923369633735730557,18512480977495985231159511647640671,23140601221869981538949389559550881,27768721466243977846739267471461027,28133969491217681074726950658911767],486,0xede200020003001300e51169ec650002002b004feb620002ede30002000200020002000d00490313ebe200020013ec6e000200071db3eb6d0002ebed0002038bec62000200020017044fece50002002f0833ec630002000301cdece2000200020007010fec6300020003001f0d0fede30002000200020002002501ebeceb00020007001f0049ec670002000b00c7010feef7000200020002000300030007000b0011ed6b0002000300050175ece300020003000d2a9dee63000200020002000200020002001f0043eb710002eceb000200070061055dec62000200020003ec6200020002000bec650002000d0011010fed6200020002000d01c9eee3000200020002000200020002002500290419ee660002000500070007003b021d0bcfee7d0002000200020002000300030007ed63000200030003000501671d7debe50002ee6b0002000200020003000300030005ed630002000300050029009dece300020002000200890115ec650002000beb670002ebe700020377eee20002000200030003000300030007000b0011eb6b0002ece20002000d002b006b5afd0003efe70002000200030005000d002f004f00611625ec63000200030003ece200020002000300039c5fede200020002000b000d001300e3ed6a00020003000300050005ede30002000200020002000700110035ef66000200020003000500130017001700d3eb620002ec63000200020002eb670002ebf30002001d07dbee620002000200030005000d0617ed63000200020002000200020c2fece500020003001f00255b25ece200020002000b0043ece5000200075d0bf0e300020002000200020002000200020002000200020002001100b5ece200020029010dece200020003000300030bb7ebe200022f0965c5ece7000200050007ee6300020002000500050007000b0089ec6300020003000d45adede30002000200020005000deb670002eb710002ebe2000201330c5fece30002000200020005ee6d00020002000200030003000305030fb3ede3000200020002000200020005ed650002000200020003ed6700020007001100177c8bede700020002000200030003000d089bebe20002003bece300020003000d4451ed670002000200030003001debe30002000340dfef62000200030003000700070007004700b5ece20002000500050013eb650002ece7000200050005001f00c5eee30002000300030003000b004700e97b9bec6300020003004f0ffdece50002002f0833ec630002000301cdece2000200020007010fec6300020003001f0d0fede30002000200020002002501ebeceb00020007001f0049ec670002000b00c7010f),
    (39950236677529107126112269922023347,6775186337124819337176934670212332,33175050340404287788935335251811117,[3,6571930747011074757061626630106039,13143861494022149514123253260212021,19715792241033224271184879890318017,26287722988044299028246506520423989,32859653735055373785308133150529963,39431584482066448542369759780635953,39950236677529107126112269922023347],467,0xec65000200030d13ed67000200030005000bec620002000200dfec630002000302650d3debe500020029eee300020003000300050007000d01610199ebe200020002ec6f0002000300970607ed620002000b0089ede5000200020002000300290029002bebe20002018d24c5eef10002000200020003000300050005000dee6a00020002000200020003002b00e9edf100020002000200030005026b04c7ee620002000200030003051bc365ec62000200020269ece3000200020002000d0d79ee65000200030003002900f107eb0c314291ed63000200020002000d002bef660002000200020005000b0011009dece2000200020005001102c5ece7000200030007002b058fec62000200050025ede2000200020003001f002b00477225ece200020002001ded6a000200020002000300710f47ece50002000b001d0ce5ee620002000200070007001700c7ece600020002000300610a7fece3000200020002001760df0003ed6b000200030007ef6200020002000300030003000300070007001d004fefe50002000200020002000300070007000d0013007f00a7ece200020005000bec6200020003003b00c5efe3000200020002000200020002000200020007000b0905ee630002000200050007002f01a50209ec6200020002ec630002000300070abdece3000200030003000dece2000200020003ec62000200050005ec620002000200251087ece20002000200030005eb620002ece300020002000200078261eee300020002000200020002000200070511eeea000200020003000505b30773ed6300020002000d004703590c61ebe3000200033ea1eb6b0002ebe70002000b12b5ede20002000200110011004700e3ef67000200020002000300030013031deb650002ed660002000500050005000d00c1368bee6500020002000200020003000b00e3ec71000200050035048bec6200020003ee66000200030003000300070007018d39e5ed630002000200020002ec630002000300051915ed620002000300030007ece6000200030005001700e3ec63000200020002ed63000200020002000b02093d97efe500020002000200020003001d0bdd1b31ecf300020005000d002f0359ec63000200030003ec6300020003020b063dede70002000200020002000301f7ece300020002000200130305ed620002000b0089ede5000200020002000300290029002bebe20002018d24c5eef10002000200020003000300050005000dee6a00020002000200020003002b00e9edf100020002000200030005026b04c7),
    (56729336082091332119079423276255401,9620764598717243458791247227366630,47108571483374088660288176048888851,[3,9332141660755726155027509810545691,18664283321511452310055019621091563,27996424982267178465082529431637251,37328566643022904620110039242182923,46660708303778630775137549052728747,55992849964534356930165058863274421,56729336082091332119079423276255401],455,0xed65000200020003011b289fecf1000200fb210dece30002000200020007ece50002000b000d00350a61ece200020002000d00bfec6e000200050013ece2000200020003000505c9eee30002000200020005000524fb51a3eb650002ede700020005000500070007000b000dec620002000b0013eeeb00020002000200030003001306d95117ec630002000300070925ec6300020003ec62000200290029244def62000200020003000300030005000500051271eceb00020005000b263bec6a000200250035ed63000200030003000b014b4307ed650002000d0043efe5000200020002000200020002000200020003000d0013ed63000200020002000736074067ede7000200020002000301190125eee2000200020003000500050007002b003b04fdede300020003000300050005ec620002003b003bee630002000200020005000700070007ede200020002000300030017001700a3ed66000200050007000b0dcdede6000200020003000300030f47ede200020002000300030003000502390003ed6600020005000d01e70ddbeeea000200020002000200030003038b594def65000200020002000300030003000700071619ed62000200020003000300c182b1ede20002000d000d000d1885ece3000200020002023bebe20002000d0a3dede2000200020003000705cfec6d000200020003ecea00020002000200032fe7ece3000200030005005307bbeee200020003000500050005002b0035ece50002000200031b4fecec00020003000500070377ed6200020002000b000bece200020002000300172159ed620002000200030067030103c7ec620002000beeea00020002000300050005000b006b036ded6700020003000300050007079feeea0002000300030005000500050095018ded6700020002000300030097ed670002000500070017002b0059ed620002000b001f0859ebe600020003ece20002000200030f43ede20002000300030007000700070773ebe300020003ef6300020002000200020002000d02e304a3062f0ae5ed630002000200050e7dee62000200020003000300030005003d28dfed630002000200020679ece30002000200020007ec62000200020005eb650002c0b3ed67000200020002000302d7ece200020005000b00130029eee30002000200020005000524fb51a3eb650002ede700020005000500070007000b000dec620002000b0013eeeb00020002000200030003001306d95117ec630002000300070925),
    (80555657236569691609092781039733531,13661485730178485711483571058044012,66894171506391205897609209981689683,[3,13251641158273131140139063926302903,26503282316546262280278127852605671,39754923474819393420417191778908371,53006564633092524560556255705211073,66258205791365655700695319631513891,79509846949638786840834383557816831,80555657236569691609092781039733531],493,0xece50002000307f7c9cbede60002000200030005000d0053ebe20002b659ede3000200020002000501b14ecdec620002000302a13a63ebe200020005ef65000200020002000300030003000300030269ed63000200030003000d0095ece300020003000b0d21eee500020002000200030011001d0029015bed630002000200020035016f817fed71000200020003017bece70002001f03ad0581ed630002000200020005000701a5f0e30002000200020002000200020002000200020005000d0013ed62000200030003000b0013ed6300020002000200050007ec66000200030003ebe20002001f099bede300020002000200020002ee66000200030003000300030005006debe20002002bebe20002012508adebe50002001fee660002000200020002000200050005ee62000200020007000d000d006102f5ee6c000200030003000300030003001106fded62000200030003ec620002002f02a10337ee6600020002000300030007000700111565ede700020003000300054531ed63000200020002000500110455eb620002ec62000200020049026b0003ec6600020003ed6200020002000300030003026bed620002000200030007ece2000200020003002bebe50002017fed62000200020003000300113c35ed6b00020002000300c700e3ece30002000300070035ed660002000200030005001f002feeeb000200050007005305a70925ec6300020003001f2e6fee630002000200020002000200020002ece6000200050007001f0061ece300020003007f031d9167ede300020003000500110dc7ed6a0002000200020003091dece3000200030011002500adec63000200020002ebe200020002ee6200020003000300030007000d01c9ed62000200020003002f003dede600020002000200020011001d001fee63000200020002000200020002ede3000200030003000700430065566bf0670002000200030003000300030003000b004f1505eb620002ee630002000200020002000b001100110035ece60002000200030011224fec62000200054561eeea0002000200030003001f10b14325eeff000200020002000200020003000300030d4fede2000200020005000500e903dfeb67000282c7ede3000200030005001d0871ede7000200020002000300050137ece30002000300050017ed6a0002000200020003001101a3ec6200020002022debe200020005ed65000200020003002b0047ede200020003000500050007000b03fbebe200020005ef65000200020002000300030003000300030269ed63000200030003000d0095ece300020003000b0d21eee500020002000200030011001d0029015bed630002000200020035016f817f),
    (114389033275928962084911749055336221,19399309736853449710306670908042818,94989723539075512374605078147293453,[3,18817330444747846218997470780801547,37634660889495692437994941561603199,56451991334243538656992412342404801,75269321778991384875989883123206447,94086652223739231094987353904007989,112903982668487077313984824684809527,114389033275928962084911749055336221],467,0xedea000200020002000300110061ee67000200020002000200030005ebe7000200131181ec6a000200030161eceb00020005000b00c5ee6600020002000300030007001dece200020002000b0053011bece500020007000d0013003bee620002000200050101046304cfed6700020002000200030003ebe500020007ed630002000200020002001f0dbdece300020003002f1d53ede5000200020002000300d3015d098feee3000200030003001d008b81afec660002000300031247edea00020002000200030029002f0347ef7d000200020002000200020002000200030011f06b00020002000200020002000200020002000300050005ec6200020002000325bdece20002000700170175ed620002000200030005002beceb00025cd1ed63000200020002000200050617ed6500020002000200020003eb620002c719ec6200020003000dece3000200030007018d263bec62000200020003f0e700020002000200020002000200030005000b0119020b1b9dede300020002000200051271ecea0002000300070007089fede30002000200020002002f015b58270003ed6300020003000d000d0067ece3000200020002023bec710002000d001fed62000200020013001dece3000200030005000b06fbec65000200954b1fedf10002000200020002000300074c61ebeb00020025ede200020007001305f311a7eee30002000200020002000200020002000b0223ede300020002000200020443ec620002001d004705e7ebe200020003ece6000200030005001303cbf0e7000200020002000200020002000300030005000500110013ede3000200020002001f00531369ed6700020002000200030089ece20002000200b3413bebe200021223ed6a0002000300050005000b00c5ec650002ed630002000300030005000500fbebe2000205d1ee6500020002000200020002000700110025ece30002000306cdede50002000200030003000d001fece3000200030003000306f1eceb00020003000504cd05c9ede6000200020003031dec620002000d016701cfece500020003000703a9ec6300020003004700e3ed630002000300a705952519abd3ee6500020007002b02ef4639ede300020002000200020002004700b5ec6300020003010dec630002000200023173ed6c0002000300030005122bece300020002000200053037ee620002000200050101046304cfed6700020002000200030003ebe500020007ed630002000200020002001f0dbdece300020003002f1d53ede5000200020002000300d3015d098f)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group29 {n : ℕ} (ha : 94989723539075512374605078147293403 ≤ n) (hz : n < 778765475515703684674909402757128259) : Ladder.Covered n := by
  exact checked 94989723539075512374605078147293403 778765475515703684674909402757128259 [
    (162432427251819126160574683624396097,27547019826331898588635472670190710,134885407425487227571939210954205477,[3,26720609231541941630976408490085053,53441218463083883261952816980170057,80161827694625824892929225470255089,106882436926167766523905633960340141,133603046157709708154882042450425181,160323655389251649785858450940510293,162432427251819126160574683624396097],482,0xed62000200020003002b002fefe6000200020002000200020005001702e77e35ed6200020003000500050011004fef63000200020002000200020007001d03cb15cd29c3ef63000200020002000200020002002900830083ef6700020002000b000b0013002b0049103dec650002000d0011023bede2000200030007000b002b06a10dcdedea000200030003000300030003ec620002001d0dc9ef67000200020002000300050011010ded6300020002000200070047025947fbed62000200020003000302d7ece30002000200020002ee6500020002000200020002000300290029ebe500020011ede200020003000b000dec6200020011001f0043ece2000200030007002becf5000200050007001f09ebf062000200020003000300030003000300070017002b003bec6200020002000decee000200020003000518fded6200020002000b0025ed6300020002000200050017ed6b000200050005000b02e3ece7000200030007009d01e7ece500020003000b01fdece600020003001d157febf1000200e911fb0003ef62000200020003000b002b007f04bd0859ece600020002000300035689ece20002002500c71591eb650002ec6b000200050013ed66000200020003000500110239ed65000200020002000300dfece20002000200074549eee7000200020002000200020003003debea000200039a13ece20002000300c7ec650002000701cf028debeb00020005ebe200020003bae3eee3000200020002000200b32669ebe2000200051c8dece500020007001100e900e9ed6500020002000200020003ec63000200030011ec6b0002006b0151f16b000200020002000200020002000200020003000300030005000d0013ee62000200020005001f001fece3000200020002001f024bebeb0002023bece30002000200020011ec62000200030025ede30002000300050005000700070011ed6300020002000200020089ebe70002000bed6600020002000300030209264bece2000200020005ebe200020002ed66000200030007000b2485ed62000200020005000500130043ece3000200030029ece30002000300070061bc23ec6300020003000bece30002000300030005ed670002000200030005000589efece20002000201e70a99ed620002000300030003eeef000200020002000300030017001f001f0af1ece300020003001d0269ed630002000200020005000bec6200020002001fece20002000300290095024bef63000200020002000200020002002900830083ef6700020002000b000b0013002b0049103dec650002000d0011023bede2000200030007000b002b06a10dcd),
    (230654046697583159148016050727425617,39116768153391295995862371180985158,191537278544191863152153679546440563,[3,37943265108789557115986500045555709,75886530217579114231973000091111313,113829795326368671347959500136667017,151773060435158228463946000182222623,189716325543947785579932500227778413,227659590652737342695919000273334147,230654046697583159148016050727425617],480,0xeee20002000200030003000300290035048beced00020005001d0139ec6200020007000bece20002000200030301ee620002000300070017001f003d1505ec62000200020003d8f5ee63000200020002000200532333eeea00020002000200020002000200030007ebe700020017edeb000200020002000200020003ebe300020003ece600020003000300052303ede2000200020003000500050017ec62000200030287ece30002000200020007ebe2000200bf0493ec6200020003ece3000200030007001d3ed7ede2000200020003001102e30fa1ece20002000b00e552ffec62000200020003ee6300020002000200020007000b0013ebe2000200071e2fee67000200070011001d052f0ec38eafede200020005000b0059137bec66000200030003189bebe300020003ee650002000200030003000b000b000d0061f06300020003000700070007000d001d0043ebe7000200051db3ebe7000200078bfdec63000200030011ee6500020002000200020002000200070c61ede30002000200020002002900fb0fd30003ece2000200020017ef0b00020002000200030003000300030007001fee650002000200020002000708211ae3ede2000200020005001f195b276bec6200020005000bebeb000200059fdfef6a00020002000200020003000b010f0281ece20002000300030005ec6200020002000349d3ede200020002001d00430443ed6a0002000200030005000700a7ece30002000300030013ece3000200020002001d035bef6a00020002000200030007002b008322ed3ec9ec63000200020002eb670002ebeb00020025ebe200020013eb650002ece20002001f0035ec6600020003000716d3ee71000200020002000200030005000d0e71edea0002000d002904274357ecea0002000300030b99ee6d0002000200020003000300030007010defe7000200020002000200020002000200020003ec6500020011002f00c5ece50002000b0011003b0043ee62000200020003000b05ab07f71615ec620002000bec6200020002000d45bbed650002000b0013159b490dec65000200030003151fece2000200030d87ece7000200050005004f08e1ece300020003001f189deef100020002000200020002000200030005ed6700020007000701cf01fded66000200020003000501b706f7ee63000200020002000200532333eeea00020002000200020002000200030007ebe700020017edeb000200020002000200020003ebe300020003ece600020003000300052303ede2000200020003000500050017ec62000200030287ece30002000200020007ebe2000200bf0493),
    (327528746310568085990182792021307447,55545810777815640314124567071573472,271982935532752445676058224949734007,[3,53879436454481171104700830059426313,107758872908962342209401660118852653,161638309363443513314102490178278973,215517745817924684418803320237705387,269397182272405855523504150297131771,323276618726887026628204980356558051,327528746310568085990182792021307447],482,0xed620002000307091997ed6500020007000b000b00130083ec63000200030005ece300020003001dece200020002000700070949ee6700020002000200030003001d36e93c0ded650002000d00111343ece30002000300030003ed630002000200020007163ded620002000200030003002900fbece20002000b135dede200020003000300030003000705cbed65000200020002000300350065f17100020002000200030007000700070007000b00a74bd966c5ede20002000300030003001700f105adece3000200030005000bede60002000300030003000b00170c11ed6200020002004700c127b9efe70002000200020002000200020002000300030065ede20002000300030003000731b1ece3000200020005ed63000200020002000d00171549ed630002000300030005005901f7ed6300020003014bed6300020002000200050005164fede6000200020002000b00ef01c13463ece2000200070013002bec62000200050d4feb620002ec63000200020002ee63000200020002000200020005000d00490003eeea000200020002000300030007003bef6300020002000200050005000d0011002900b5ebe5000202ab0679ed620002000200030007033bede30002000300030007000d016fe449ed62000200020007e833ec6d00020005ec6700020005000716bdece60002000200020005ee6500020002000200020003000300030295ed630002000200020017ece2000200020005000b21c1ed6300020002000200020011391defe60002000200030003001d004305772c69ad65eb620002ec6200020002001103cbec63000200020002ece70002000500670a7bece3000200030011001d017bed7500020003000d0025ee670002000200020002000200030095ede30002000300030013002f004701fdec6e00020007ebe200020003ebe20002000d0989ec6b0002000d003bece20002000200030aab82fdef6200020003000500070007001f003d00e9ec670002000538d7ef6b0002000200020002000300050007000700110017ed6300020003000d00650623ebe500020011ebe200020003ec65000200030003356fede200020005000500118cabec62000200020003ee8b000200020002000200030005001febe300020003ede3000200030003000300030005ec620002000300030f31ed7100020005006b00a701bbece30002000200020007ebe2000200024c99ed650002000d00111343ece30002000300030003ed630002000200020007163ded620002000200030003002900fbece20002000b135dede200020003000300030003000705cbed65000200020002000300350065),
    (465090819761006682106059564661228301,78875051304498209246056885238239650,386215768456508472860002679422988759,[3,76508799765363262968675178681092511,153017599530726525937350357362184989,229526399296089788906025536043277729,306035199061453051874700714724370243,382543998826816314843375893405462779,459052798592179577812051072086555259,465090819761006682106059564661228301],490,0xee6b000200020002000332b737f792e7eceb000200020003000dede3000200020005001101a35045ece2000200020003240bd603ede3000200020005000500b3ed6300020002000200050005ec65000200070007ec62000200020007d34bf0650002000200020002000200020003000b006b04fdec63000200030003bee7ed62000200030003001f002500a7ede30002000300030017002fec63000200020002ec630002000200022069ec65000200adece3000200020002000debe2000200024cf3ed6200020011001101370eefece2000200020003000bebe20002000371efec6200020007ed6300020002000200020011ec620002000200e501b1edf60002000300030005001dec6300020003008b09efec63000200020002ede2000200020007000d000d9739ed620002000300050047004700fbed7100020c830f25ec6300020003000310c9eb650002ec650002000d003bed650002000200020003000b02ddee660002000200020005004300470053ece300020003000301bb0a810003ee660002000300030005002900b3ec6200020003a6c9ebe300020003ed650002000200020003001f00c1ec620002002bed73000200020002000300059c97ec62000200070007ede300020002000200020002001f32f9ece20002000203012353f0e700020002000300030003000300030003000300050139ec62000200020095ede600020002000200020002000503a9ee62000200020005000500050005000bed630002000200020002006dec620002000300031459eff300020002000200020002000300030011ece300020003000b000b01b1ede50002000200020003000b00bf6779ed620002000300050223ede200020002000300050007000b0011ec62000200020199ced7ebe20002edef0002000200020003011904811253ed6300020002000200110161ec62000200ad07dbede700020003000300050017001deb6b0002ebe700020007ec63000200020002ec620002000d00292239eeea000200030011006d00b506d93a51ec670002000710254fa5ed63000200020002000b00dfec63000200030003ebed00020005ede20002000300030003000d000d00bfee62000200030003001700efed6300020002000200070133035fec6200020002135ded67000200020003000300050371eee70002000200020002000200020005ebe700020005ec630002000300050e09ed65000200020002000300290125ede3000200020005000500b3ed6300020002000200050005ec65000200070007ec62000200020007d34bf0650002000200020002000200020003000b006b04fdec63000200030003bee7ed62000200030003001f002500a7),
    (660428964060629488590604581808674407,112002572852387457129400777037302896,548426391208242031461203804771371657,[3,108642495666815833415518753726183897,217284991333631666831037507452367733,325927487000447500246556261178551557,434569982667263333662075014904735387,543212478334079167077593768630919199,651854974000895000493112522357103023,660428964060629488590604581808674407],485,0xed62000200030029ece2000200020003000770bbebe20002000bed630002000300030003004364c9ec62000200021349ece200020002000501f7ef6200020002000300030003000300030011003d0a85ece50002001f0035ece600020002000300050b9bed6200020002000300030005ede30002000200020002ece50002000200020003134fecee00020003000b0011021dece2000200030007001ded6300020002000500070013ec620002000500075da3ee6b0002000200020003000300075b67ef620002000200030007000b000b00252a4fee66000200020003000500050007000700a3ec670002009500e9ec62000200070007ec63000200020002ebe5000200071d69ede200020002000b00b5ede700020002000200030003001d014bec67000200050509ebe5000200b30aedede3000200030013001300612e2dec63000200030043245fede500020002000200030003ec6200020005010debe20002000277e9ede200020003000700110923ece200020003001f0067ec6300020003000b14a1eee600020002000200020005000500050013d4930003efe50002000200020003000700070007ca9dece70002000300110017001fede300020003001700170017001f03fdece20002000308290fad7597eee200020002000300030003000d0095ede3000200020002000700070007ed62000200020007000700170029ed63000200030005000b10a5eb6d0002ebf10002474deb620002ed630002000200050005008bec6300020003003b07ebec65000200020003ede200020003000303fdece3000200030013003b0125ee620002000500050017001d0095011b01c9ed6600020002000300050011ed6500020002000200030003ec650002002b002f0f5bedee00020003000d000d00133e11ee6200020002000700ad00adec62000200030017ece700020002000300c501338c1dede500020003001100110011001103adebe300020003ed6200020002049d1cb7ec6200020005000bece2000200050007000b2069ede5000200020002000300030007ed6500020002000300ef246bed63000200030007001d004f0b2dede600020003001302513c97ece3000200020002001dec630002000300110397ef6d000200020002000200020002000200020003ede2000200020005001f001f75bbec6200020002000dede2000200020003000b000b00170025ece50002001f0035ece600020002000300050b9bed6200020002000300030005ede30002000200020002ece50002000200020003134fecee00020003000b0011021dece2000200030007001ded6300020002000500070013ec620002000500075da3),
    (937809128966093873798658506149935641,159043653450390189123749103392807382,778765475515703684674909402757128301,[3,154272343846878483450036630291023171,308544687693756966900073260582046339,462817031540635450350109890873069521,617089375387513933800146521164092689,771361719234392417250183151455115879,925634063081270900700219781746139079,937809128966093873798658506149935641],513,0xee62000200020003000399cbece30002000200020002ece50002000200020003ec630002000200025ceded630002000200020002202d2c93ebe5000218aded6300020003002f002f009d00e5ed630002000200020005ed6300020002000200020005ec6200020002001f1e13ed6b000200050059ec650002000d00d301cdef660002000200020002000200050007000700130241ef66000200020002000200020002000500050005eb620002ebe20002000260d9ed620002000300073baded670002000200030005000bed650002000300070013003be257ee6a000200020002000200030013ee650002000300030003000300030003007fec62000200030003ece2000200020003002fed650002000200020003006d00b5edea0002000b007f00c10119edff00020002000200020003000d0b47ebe20002010fed620002002b00b30359ec620002000200bf00e3ed62000200020003000300053c1fef6200020002000500050007000b0013ebe200020025ece30002000200020007ed630002000200020005001d04fded6200020002001100350067a135ece200020005009502bdd3b10003ee6200020005001100530097ec660002000200032291ebe2000200ef6c5bebeb00020005edeb000200030003000515052a5feced00020002000300170ddbec6200020003ede20002000200030007000bf0e50002000200020002000200020002000300030003000700130013ece20002000200070007ece3000200030003001f007fed630002000300030061ec63000200020002ec620002000200616109ed63000200030003000500051d95ee6700020002000200020005001f020bed62000200022405f167000200020002000200020002000200020002000200020003000b01b7ede200020002000300070013001d2c59ebe200020002ec62000200030265a4c3eef70002000200020002000300070007ed6300020002000200490c07ebe5000201331d09eee2000200030003000500050011017b1655ebe300020003ece20002000200030003ee6600020002000300030005000700130175ede300020003000d0089ed6700020007000d00250061229dec63000200020002ede300020002000500070013006d1223ece20002000302bd052fee7f000200020002000300050007000d0013eceb0002000b5053ede3000200030007001100110011014bed6a00020002000300070047ece2000200020003ec620002000200051073ec63000200030003ebf100028821ec6b00020005002f20eded630002000200020005ed6300020002000200020005ec6200020002001f1e13ed6b000200050059ec650002000d00d301cdef660002000200020002000200050007000700130241ef66000200020002000200020002000500050005eb620002ebe20002000260d9)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group30 {n : ℕ} (ha : 778765475515703684674909402757128259 ≤ n) (hz : n < 6384645025371789817661552068841060747) : Ladder.Covered n := by
  exact checked 778765475515703684674909402757128259 6384645025371789817661552068841060747 [
    (1331688963131853300794095078712743367,225841987899554068555723726801513152,1105846975232299232238371351911230299,[3,219066728262567446499052014997467889,438133456525134892998104029994935673,657200184787702339497156044992403513,876266913050269785996208059989871343,1095333641312837232495260074987339121,1314400369575404678994312089984806907,1331688963131853300794095078712743367],473,0xee63000200030017003d016703d7ee7100020002000200030003000b000d118dedea0002000200020003008301e7ece200020002002f1505ee62000200030003000300050011001d002febe50002000deceb00020005004f0071ed620002000203f10851ebe50002001d1dd7ece300020003000d000dec650002032907cfede20002000200030005000700250b8deff6000200020002000300030049022304ff0fd3eb620002ef63000200020002000200020002000200020007003dede20002000200030003028dec6200020002006110e7ece3000200020002001fa331ece3000200020007000bebeb000200fbeee200020002000300070007003b00df00e9ed6200020002000300050005ece60002000200030025ee65000200020002000300070017bb43ee6c0002000300050005000700110013023bede6000200070007000bec620002000313ff61cdece3000200020002ec6300020003004311d1ebe5000200130755ed63000200020005001137c9ece6000200020003004f01150003f0770002000200020002000300070011001f02efed630002000200020005000505d5ebe200020002ed62000200020003006b02bd166feb650002ebf300020005ebe300020003ece200020002000501c1ec6200020003001d058fef63000200020002000b000b000b007fece70002000b0011001f002feb650002ece50002004f0067018502d7ece20002000300a301f3ec6200020007000bece70002000200030043042deee3000200020002010f156b586febe50002000b0ce5ece200020002000b003b014bebe300020003ede7000200020002000200030005ece20002000700070029f009000200020002000200020003000300050007000b003deee3000200030003000700070083ec650002000200034b49ec63000200020002a673ee63000200020002000200020002ece300020002000200bf00e5ec62000200026085edea00020002000200030017002b0727ede300020002000200020005013dec65000200035399ee6e0002000200020003000500dfafbbebe50002002bede3000200020002000b1bf74555ed62000200020003000300070481ec620002000b0125ed62000200050011ec63000200020013052fec62000200030029ec620002000300d3ede7000200020002000200030005061fed6300020003000302592b69ebe300020003ec650002000200032dd3ebe50002000deceb00020005004f0071ed620002000203f10851ebe50002001d1dd7ece300020003000d000dec650002032907cfede20002000200030005000700250b8d),
    (1890998327647231687127615011761387587,320695622817366777349127692061072844,1570302704829864909778487319700314847,[3,311074754132845774028653861299240671,622149508265691548057307722598481471,933224262398537322085961583897722269,1244299016531383096114615445196962941,1555373770664228870143269306496203971,1866448524797074644171923167795444691,1890998327647231687127615011761387587],489,0xed6300020003000300030013ef63000200030003000300030017004700a71223ede30002000300030005001f2665ec63000200030007eee20002000500050005000b000d003b03b90f29eb620002eee30002000200020002000203771c2bec62000200020511ed63000200030003000300072a13efed00020002000200030005000500050005000702e3ec62000200020005ec650002007100ef0a31ed6a0002000200030007ed620002000200030003ed62000200030003000300110043ed6b0002000200020002000306b9ee63000200020002000200020007ede6000200030005000b001100250c83ebe500020737ee620002000200030003000d002900590083ece30002000200020257ef6300020003000500050007000b002900e306fbede50002000200020003008996c1ebe200020013ed6700020005000700070007ece2000200020003000bec620002000200430db7ef6300020003000300070011001f00352543ede30002000200020002000b004903d1ed6300020002000200020007ede600020003000d002b004f06b9ece500020002000301753fad0003ec6b000200050043f0f100020002000200020002000300050005000500e9894dece30002000200020005ede50002000200020003000b000b0175ed6600020002000300350061ece20002000200050443ef6b0002000200020003000300030003000500050005ee6b00020003000300050305ece300020002000500112467ed6b00020003000300030dcdec7d000200050005215fee63000200020002000b006b01fd03771fd3eee20002000200030003000d006b0293ede50002000300030003000300030371ee660002000200030005000707eb0ae7ec6500020007ec62000200020005281fedeb0002000200020003000d000d094feee6000200020003000300050305ece300020002000500112467ed6b00020003000300030dcdec7d000200050005215fee63000200020002000b006b01fd03771fd3ece200020005008b0097ede500020002000200020003002fece3000200030061ec6200020003000d0eb7eff1000200020002000200020002000200030003be75eb650002ec62000200071b59ece3000200030003001313edece2000200050043ece300020002000200b5eb650002ec620002001302330481edf5000200050011002f0067eb710002ec620002001d002f02abec6200020002002fede3000200020005000d001d002f00bfeb620002eee30002000200020002000203771c2bec62000200020511ed63000200030003000300072a13efed00020002000200030005000500050005000702e3ec62000200020005ec650002007100ef0a31),
    (2685217625259068995721213316683570657,455387784400660823835761322717058830,2229829840858408171885451993966511889,[3,441726150868640999120688483035547083,883452301737281998241376966071094157,1325178452605922997362065449106641277,1766904603474563996482753932142188367,2208630754343204995603442415177735433,2650356905211845994724130898213282547,2685217625259068995721213316683570657],512,0xede50002000200030013001364f9ed62000200020003000351a1eced000200030017ece2000200030007003bebe6000200055701ed63000200020002000d0199ebe500020007ece200020002000700130529ee6300020002000200020002eb620002ee6300020002000200050007000b000b001fece200020002000301b7ec62000200030007cfb5ee6a00020002000200030003000d1615ebe200020679ec63000200020002ebe200020002ece7000200030007000d2b4bf06a000200030003000700070007060d0a6f24ddec620002006100b5112deb650002ebe20002000b0db7ece20002000200070007ee6500020002000200030003000300030e5debe50002ede200020003000300030065eb62000282b5ebe200020002ece200020002000300430869ede300020002000200020013ebe200020003ec62000200030025078bebe300020003ee6200020002000300030005001309ad3437ef6700020002000200020003000d0059ec630002000300071877ece2000200020017001d2905ed6e0002000200030005ef6500020002000200020002000200020002000300a7ec63000200020002ede2000200020005000500070007ed6600020003000300030007baa30003ed620002022d09d92581ec65000200030007ece2000200050007001105abed6700020003000501cfed630002000200020007003d033beb650002ece2000200050005001709c7ece20002000200030013ece20002000300250043ee630002000200020002000b00670115ebe20002014beceb000200050565ebe5000208691777ec6200020002000bece200020002001d0035032bee62000200020003000d001f18c7ec630002000305cfece20002000700070029015deceb000200050097048bec6700020005ec620002000500290821ec620002000200110d3dece3000200035347ee6300020002000200020002001100c1eeef0002000200020002000200030003007f1849ece2000200070529ef6500020002000200020002000200020003000b01c1ebe200020013ebe50002007f06adefe500020002000200030003000300030003001debe200020599cc61ede3000200020005000d000d036dec620002000500a3ebe500020003ee6a00020003000300050005003b02e3ed6200020002000b000b000d0049ede3000200030029ec630002000200022d89ec62000200110011358dede60002000200030003000704ff074fec62000200029f43ede5000200020002000300030007ec6200020002009701e7ee6300020002000200020002eb620002ee6300020002000200050007000b000b001fece200020002000301b7ec62000200030007cfb5ee6a00020002000200030003000d1615ebe200020679ec63000200020002ebe200020002ece7000200030007000d2b4b),
    (3813009027867877973924122909682117447,646650653848938369846781078250906208,3166358374018939604077341831431211287,[3,627251134233470218751377645903379113,1254502268466940437502755291806758139,1881753402700410656254132937710137241,2509004536933880875005510583613516377,3136255671167351093756888229516895433,3763506805400821312508265875420274487,3813009027867877973924122909682117447],529,0xec62000200032629ed650002000300bf0815ece20002000300030017017fec62000200050083ebe500021d89ec65000200f1156beeef000200020002000300030003000b000d006bec65000201cd0557ee63000200020002001f004900fbece3000200020002000dec620002000200710095ed6600020002000200050007ec75000200030005ece20002000200070007ee6b00020002000300050005000500efebe700020049044feff30002000200020003001d0025002b03370b3fed62000200020005000b001fec630002000300034d0fed62000200020003000327e3ece200020007000702876493ede200020002000d05d1ece30002000200020002ece2000200020003006d01dfece3000200030003009dede50002000200020003005900950095ec6200020002003dec6600020003ec6200020003000508efeb650002ec670002000500470101ed65000201197969ece500020003000b000b0061ed630002000300050011001f006dece30002000300050013ece700020003000d00b5ee6b0002000200020002000300130017ebe200020005ee73000200020002000200030003000504cd0003eee50002000200020003ece2000200020003013d0185ebe30002000357e5ede30002000300030005000500050107ece20002000200030003ece70002000200020003edea00020002000200020003000b062bec63000200030003ebe700020407204dece20002003debe6000200033145efe3000200030003000300030003000b000b00b50ac10f95ed6300020002000200070061eb620002ee62000200020005000d000d001f002f54dfedeb000200020002000300050011ece20002000200050007ee6600020002000200020002000d0011ede300020003000d003d0043ece200020002002500653383f06b0002000200020003000300030003000300030005017becf500020005000500070ef9ef6f0002000200020003003b0449ec6c0002000300051069ec6300020003006100e5ede50002000300030003000300950e9bed62000200020003000d001dee6500020002000300030003000300294541ed6300020002000243f9edf10002000200020003000502f54c15ece3000200020002ef63000200020002000200050005000d0011001d0151edeb00020002000300050005188fece30002000200020002ed630002000300050005000b0025ed63000200030025eee50002000200020002000300070007001d002fee630002000200020002000500170029003bece2000200020003007fee63000200020002000200020002ece200020002000701c10209ec650002008b02f52285ec65000201cd0557ee63000200020002001f004900fbece3000200020002000dec620002000200710095ed6600020002000200050007ec75000200030005ece20002000200070007ee6b00020002000300050005000500efebe700020049044f),
    (5414472819572386722972254531738112011,918243928465492485182429131124310468,4496228891106894237789825400613801603,[3,890696610611527710626956257190581157,1781393221223055421253912514381162349,2672089831834583131880868771571743589,3562786442446110842507825028762324881,4453483053057638553134781285952906093,5344179663669166263761737543143487267,5414472819572386722972254531738112011],442,0xece500020003000318a7ede200020002000300030761ed66000200020003000b0011ed67000200030007000b000b01f3ede20002000300030003008b54dfece3000200030003000bec6700020003000be1c1ed6200020005ede600020002000300030005000b001fece5000200020003000d0223ec650002000d00b50f6bed670002015b01a518135701ece2000200030003000d0251ede6000200020003007fd1ffed630002000200020005000d83d7ede3000200020002006b006bed660002000200030005000700e5ec6200020002629bed6a000200030003000300053d3fee6300020002000200020007000d002fee62000200020025042506a3ec6300020003002501a5ece2000200050005001f33cbee65000200020002000300030011015deeed0002000200020002000200030003000500fbec6200020067eeed0002000200020002000300050005ebe200020002ece5000200020003001d0653ec620002000204431ddbebe50002385fece200020002000785ffec63000200030397062f0003ed6d000200020003047f155fec620002006bec6b0002001d0097021ded62000200020007000da7fbec630002000300a7ece3000200030005107316ebee620002000200030007000b5d3dec620002000b0655ece30002000300030005ec7a000200030005ebe20002006d05c9ede2000200030005002900651c55ed6200020003000300030043031deee2000200020003000b000b000b003dee6600020002000300030007000700ef01cded630002000200020557163dec620002071f4783ef6700020002000200020002000200020003002500eff0e600020002000200020005001100bf016703013491ec65000200030003ebe2000200071c8bec62000200050005bd95edeb000200020002000200030035ece200020002000700070679ede600020002000300030029138bef63000200020002000200020002000202abeb620002ede20002000200050005007f076d16d9ed6300020002000204c13865ec6700020003000b0a49eee200020003000d0017009d1f1b3275ee67000200020002000200020003008302a1ec62000200030003ee63000200020002000b003d019911d1ec670002000300070b3fed6200020005ede600020002000300030005000b001fece5000200020003000d0223ec650002000d00b50f6bed670002015b01a518135701ece2000200030003000d0251),
    (7688551403792789146620601435034331917,1303906378420999328959049366193271170,6384645025371789817661552068841060941,[3,1264789187068369349090277885207473063,2529578374136738698180555770414946211,3794367561205108047270833655622419269,5059156748273477396361111540829892363,6323945935341846745451389426037365423,7588735122410216094541667311244838583,7688551403792789146620601435034331917],477,0xee6500020002000200030003009dee6d00020003000300030003006b006d0bc3ec6300020003ed6300020002000200020002ec65000200070047ed650002000300030003000b00c1ed630002000200020007ed6a0002000200030005000d02e3ebe200020035063dec6200020002eced0002000300050005ece200020003000b000ba673efeb00020002000200020002000200030011001359b3ed630002000200020005ec63000200030013ec6300020003000311d7ebe300020003ebe500020ceb4c61ee6700020003000700130139ede300020002000200020005000715c5ebe500020007ec620002000200c1ec6300020003000d1ad7ede7000200030005000706d331f7ece300020003000300130425ece200020065ed6200020003000500050005095fede2000200020005001d00a30503ec620002000700b30139ed620002000500070e4b0f29eee70002000200020002000200020003000500e9eee2000200020003000503d118b9edeb000200020002000200030053013deee3000200020002000200020002000d00130529ede5000200020003002500fb55b1ec6200020002003504eb0003ec6500020067006deee30002000200020017006b037721a14393ed6200020002000b000d1051ed62000200020013004f00952795ece200020005771ded63000200020002009540b7ed620002000200030025004300a7ece3000200020002ed630002000300030011002508c3ece50002000700070053c7e1ee62000200020007000b007101b1ebe200020007eb710002ec6700020007000758dfec6500020007ec6200020003008b0c89ece50002001307275323ede300020002000200020007000b003bed62000200070017001fec630002000300052329ede600020002000300050b7b46d3ece2000200970161335fec62000200020b159023ece500020003ece500020013001300430815ec62000200050175ee65000200020002000200020002000342c5ede3000200020002000200020005ede200020002000300110013059fece50002000200020003ed63000200030017001f002900e5ede300020003000300830167ec63000200020002eb620002ece200020002001f01b19c2bede500020003000700290833ebe200020002ece700020003000300130257ece20002000200050005ed620002000200030017001f0067ec6200020002eced0002000300050005ece200020003000b000ba673efeb00020002000200020002000200030011001359b3ed630002000200020005ec63000200030013ec6300020003000311d7ebe300020003ebe500020ceb4c61)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group31 {n : ℕ} (ha : 6384645025371789817661552068841060747 ≤ n) (hz : n < 52343989791035297550488424979232168447) : Ladder.Covered n := by
  exact checked 6384645025371789817661552068841060747 52343989791035297550488424979232168447 [
    (10917742993385760588201254037716090711,1851547057357819047121850099966030784,9066195936027941541079403937750060043,[3,1796000645637084475708194596967049867,3592001291274168951416389193934099781,5388001936911253427124583790901149707,7184002582548337902832778387868199567,8980003228185422378540972984835249479,10776003873822506854249167581802299341,10917742993385760588201254037716090711],536,0xed620002000300030003000dec6500020003edea000200020002000200020003ece20002000300050049ebf7000200651c33ef6700020002000200030003000300050959ed6300020003000300070007011bece30002000200020005ed6500020002000300030017ec66000200030065028dec6700020005000bede2000200020005009703d70a97ed6300020002000200050029ebe20002ec620002000301cd8ac7ebe20002ec650002000b003b00e3ebe300020003ec62000200020003ece2000200020005000b1003eee500020002000200030011004f0f4fed6200020005001700170061ed620002000200030005000700b3ed6200020003000b7bd3ede30002000200020002000b000b001fece20002000300030005ece300020002000200023067ede2000200020007007f00a3ec6b00020053013d0185ec6500020007001ded62000200030007002fece50002000200020003ec6300020003008b0359ebe500025461ec620002000700073dc1ed63000200030003001306f7ee6500020002000200030003ec6700020005017501e7ec620002000200136dcfec6b000200a75dfdede5000200020002000300030003ed62000200030003000501a503290003ec6200020003ed62000200030003000d0017ed630002000300030003000500e3ece6000200020003003bece500020007001100a3ecfd0002000300492135ede2000200020003000500172eb1ebe300020003ecf1000200020003001f00f1ef720002000200030005000b000d002b007fed650002000200020003020903b9ebe200020002eee2000200020003000300030007002bec6d0002000300053745ec62000200050655ece500020002000300df0a7fece2000200030003ebe5000200ad3067ebe200020005ee6b00020002000200020002000301afefea00020002000200030003000b000d00ad4eb3b141ed6300020002000200020005ec62000200020007b4b5ec63000200030003ec650002eee6000200030003000500050005000500ad00fbebe200020003ede300020003000300050011004f0409ebe200020011ed6200020002000300350139ed6300020002000200020002ebe500020035ebe300020003ece200020003000500171669edf300020017001700430805eee600020002000200050005000b0013001f014bee660002000200030005001dedea0002000200020003000700170035ec63000200020002434fec6300020003000d92adefee00020002000300030005000b000d002b007fed650002000200020003020903b9ebe200020002eee2000200020003000300030007002bec6d0002000300053745ec62000200050655ece500020002000300df0a7fec6700020005000bede2000200020005009703d70a97ed6300020002000200050029ebe20002ec620002000301cd8ac7ebe20002ec650002000b003b00e3ebe300020003ec62000200020003ece2000200020005000b1003),
    (15503195050607780035245780733549768277,2629196821448103046913027141950351578,12873998229159676988332753591599416731,[3,2550320916804659955505636327691841043,5100641833609319911011272655383682097,7650962750413979866516908983075523157,10201283667218639822022545310767364241,12751604584023299777528181638459205343,15301925500827959733033817966151046427,15503195050607780035245780733549768277],526,0xee6700020002000200020003003b0059ede20002000200350e27ec620002000200b50481ec660002000503591a2dede30002000300030003000500dfece2000200020005002b7e05ec6200020002ed62000200020003000d001f017feee7000200020002000300030005ed62000200020003002b00430337ece200020005005300b501f7eded000200020002000200030005ece50002000200030083ec62000200020007ece300020003000d001100c1ece300020003ec62000200030005ef660002000300030003000300030003000300173fbfed66000200020003001f230bebe20002000245c7eceb000200110097d0ffebe300020003ec6300020002001705abec6200020007000bede5000200020002000200020003ee65000200020002000200030003ece2000200030003000738d7f063000200020002000200020002000200020002000d1499ece2000200020003eef70002000200020002000300030005003501fdebe50002000bed6a00020002000300030005ecec000200030005003d0043ee62000200030005000b0101024b60d9eb620002ede300020002000200050337ec6700020005020b0a21ec620002003b0257ece2000200020007011b51790003ed62000200030e71ec6b0002000d002f03f1ece20002000200030003ed6b00020002000300030003ece300020003000b00610be9ef6d00020002000200020002000300030005ebf10002002b0611ebe5000203b30d2dee67000200020002000200030003edef00020002000200030007000bece700020007002f0083ede300020002000200020005000701cdece3000200030003002bec62000203551d71ece300020002000506b9ece20002000300050005417befeb000200020003000d0013006100e3094f229fed6200020002000500050005ebe20002001f1ba7ed630002000300031a1123e35989f105000200020002000200030005000b006702a1083fece30002000200020007ebeb00020005ebe200020003ebe20002002f0a63ebe600020003ede500020002000200020003000dece200020002001100c50133ed65000200030003000700130355ec65000200030347ede30002000302e743334b1fd1d7ebe50002edea0002000200030005000700110013ebe200020b8dece50002000200020003edea00020002000200030003000d0377ede200020003000b001303590aa9ec66000200030007ec6600020005ece2000200020003007fede30002000200020002000200950469edeb00020002000200030025ec620002000200073ffded62000200030003000500650199ec6200020002ed62000200020003000d001f017feee7000200020002000300030005ed62000200020003002b00430337ece200020005005300b501f7eded000200020002000200030005ece50002000200030083ec62000200020007ece300020003000d001100c1),
    (22014536971863047650049008641608563661,3733459486456306326616498541590269738,18281077485406741323432510100018293961,[3,3621455701862617136818003585342561783,7242911403725234273636007170685123463,10864367105587851410454010756027685161,14485822807450468547272014341370246863,18107278509313085684090017926712808639,21728734211175702820908021512055370337,22014536971863047650049008641608563661],529,0xee650002000200020003003b0a670a99ecf10002000d033bed6600020002000300030003ec630002000300e90665ede5000200020002000300030d55ec62000200050017eb6b0002ebe700020025bd17ed6200020002000500a7ec62000200020017095fee62000200020005004f0067008300a3ec63000200030017ece2000200020025edf300020003000300030005000d010dede20002000200030005001100431979ee6600020003000300070007ebe200020005ed760002000200020003000503adece3000200030003000d1f67ece20002001fede20002000200030005000d002b624b2267eee500020002000200020002000200030003acebec620002001dece30002000300059887ed62000200020003000700654283ede50002000300170035010fec62000200020003ece3000200020002003d0347efe30002000200020002000200020002000200020002eee70002000200020002000200030003000b0047efed0002000200020003000300030005008b421fee6200020002000300050007001100f1ebe200020002ece500020002000300170119ec6d000206dfec620002000301fd02cfec6500020007001d10c90003ede300020003000b00290c89565fece200020002000b001fede300020002000200020049ece2000200020003000711c5ede500020002000200030011ece3000200030005004300efece500020002000300031127ee650002000300030043ec620002000200070aedec62000200020003ec630002000200021eefece200020005000700535675ece3000200030003011bebe20002000beee3000200030003000300050007000b00c506adeeee00020002000200030005001d076137f3ed6a0002000200030005001feced0002000500110083ede700020002000200030005000dede7000200020002000200030003ed6200020002000700110043ece600020005001f004f3e05ebe500020025ed620002001300e3ee630002000200020002000200050013021ded630002000300050007000709efebe50002004fed6200020002008900f1043fece20002000200050005ec65000200020003ece500020002000300030eb7ebeb0002ed660002000300070007000d1ec1ee63000200020002000200070137570beeeb000200030005000b000b011b0445ebe20002000251c1ebe200020002ed63000200030003000b0029007fede3000200020002000200020259ed620002000d01e77255eee700020002000200020002000200020003efe3000200020002000200020002000200020002000d0011ebe200020095ece20002000200030047eee3000200030003000300030003001f025178d3ed6200020002000500a7ec62000200020017095fee62000200020005004f0067008300a3ec63000200030017ece2000200020025edf300020003000300030005000d010dede20002000200030005001100431979),
    (31260642500045527663069592271025636631,5301512470767954983795427929010951216,25959130029277572679274164342014685447,[3,5142467096644916334281565091140622699,10284934193289832668563130182281245409,15427401289934749002844695273421868203,20569868386579665337126260364562491153,25712335483224581671407825455703113869,30854802579869498005689390546843736829,31260642500045527663069592271025636631],500,0xed620002000300030003ece300020003003b0151eeed0002000200020002000200030007000b015dee6300020002000200070007006defeb00020002000200020002000200030003000300030011ec620002000506fdede200020002000300030005116f87c5ece70002000500113b03efe200020002000300030003000d000d00c504ffeb650002ebe5000202090d3fece200020003001d044fedeb0002000200020003000500b5ece3000200020002000b03fdef6a0002000200020003002b002f017f031d19cfeee300020002000200020002000200a3ed6300020002000200020035ed630002000200020005001f004fed67000200050007001d33fd3551ed620002000200075d79ece3000200030003000d0935ee62000200030007001d00250191ede30002000200020005000500534813ed6200020002000300050071eee5000200020002000200020003000300030a31ed6300020003003bee6600020002000300030007001300290029ed7500020003000500110095ec620002000700a70c91ede20002000200050005001dee6500020002000200020003000b000b007fec710002000500fb0b990003ecf3000200030101a9bbedf3000200020003ece200020002000700070949ede30002000200020002000200110469ece2000200030005006d58c7ec62000200020049ebf300020003ed6a000200020002000300170137ef7a000200020002000200020003001700ad01a5eee200020003000300070013ee670002000200020002000300030005006bed65000200020002000300030443ece300020003000d006100bfebe200026d99d4a5edfa000200030003000d0047ef6700020002000200030005000b000b000b0bb91d41ec650002002bece200020002000304090b93ec63000200020002ec670002001f134f827bef6500020002000200020003001f1a51ed6a0002000200020003000317d5ebe600020011ece500020002000200037aeded6d00020005001101bb0259eee7000200020002000200030005000b001fbfd5ed67000200020003ec620002000200b3157deef3000200020002000200020002000300fbed73000200020002000200038003ed6200020002000b167517d5ece6000200030007000dece30002000300050011413bec6200020002ebe500020083ed6600020002000300030005085fede30002000200020002ec65000200020003268febe20002000361ffeced0002000300030003eded000200020002000309fdcde5ec620002000200174109ece70002000500113b03efe200020002000300030003000d000d00c504ffeb650002ebe5000202090d3fece200020003001d044fedeb0002000200020003000500b5ece3000200020002000b03fd),
    (44390112350064649281558821024843760107,7528147708490496076989507659185610724,36861964641574153204569313365658149487,[3,7302303277235781194679822429410042411,14604606554471562389359644858820084853,21906909831707343584039467288230127273,29209213108943124778719289717640169767,36511516386178905973399112147050212197,43813819663414687168078934576460254833,44390112350064649281558821024843760107],517,0xec66000200032221ee6300020002000200020005ed620002000300050005000b00b5ed67000200030005001300bfed630002000300030003002b474bec65000200070779ee670002000200020003000300050011b713ece200020089036dede7000200020002000305c906f1357bed650002000200020003ed65000200030003000d00b5062bebfd0002ec6200020002001104c1ec6300020003001716c3eee200020002000300030013001f02bd71cbede500020002000200020007eee2000200020003000300030007001d001d4a6bec62000200020003ebf10002001dede2000200030003000300030005ec63000200020005ec6200020002015d12c1ed630002000200020002ec65000200030025ed6200020002000505c9e017ed62000200030003001d003b003bede70002000200020003002b0071ece3000200030049293fed6b0002000500050005000b0aa9ece5000200030007ee620002000200030003000300036011eb620002eee3000200020002000200050007000d01f328bbed63000200030029005300a3ee6300020002000200020002002f0251ece30002000200020007222b0003ece2000200050fd3ebe20002006ded63000200020002000500c500e9eee3000200020002000200020049eff5000200020002000200020002000200030013001d09855bfdece20002000300030003eb650002ec6600020005003d00f1ed620002000200110283ed6a000200020003000b00432d07ec620002001f006bed6200020002000301f7efeb000200020002000200020002000200030003000d02abef650002000200020002000300030007000b000bec620002000300110283ef65000200020002000300030003001f7c49ed6200020002001f013901eb09f5ece20002000200030007ece3000200020002013ded6700020003000500070017eeea000200020002000300030007001300b504a3ece50002000d04c1ed6300020002000200020002ee620002000200050005000d000d000ded62000200020003000500a30a49ebf300020005ede2000200030049006d00b3024bec650002000306492921ede2000200020097ec7100020005000795e3ed62000200030007000700e3015dece60002000200030011ed650002000200020003001d06cdebe2000200d3ebe50002001dece200020003001100972881ef650002000200020002000300030013006dedeb000200020002000200020003ee63000200020002000200020002002bece200020003000500070161ece5000200020002000dece2000200020137050bece2000200020335b663ed660002000200030007000b013dece200020089036dede7000200020002000305c906f1357bed650002000200020003ed65000200030003000d00b5062bebfd0002ec6200020002001104c1ec6300020003001716c3),
    (63033959537091801979813525855274233607,10689969746056504429325100876042065160,52343989791035297550488424979232168479,[3,10369270653674809296445347849760803293,20738541307349618592890695699521606523,31107811961024427889336043549282409757,41477082614699237185781391399043213133,51846353268374046482226739248804016547,62215623922048855778672087098564819807,63033959537091801979813525855274233607],502,0xedf400020003000d00170067ee63000200020002000200020005000d0025ede300020003000300050005ec620002000b000b0959ed650002000200020007ebe2000200d3eb650002ece7000200050005001100d3ef650002000200020002000200030007000b02090209ed650002009d0355ec6500020007000b59b3ed6200020002000500070029006deee600020002000200020005000700350ec3ee620002000200050007000d002f00d3cd3fee6d0002000200020003001d0025ec62000200020003ef630002000200020002000200020002000200020119ed6600020003000700110017eee300020002000200020002000700bf1021ede3000200030003001d007f07e1ece3000200020002004f1697ee62000200020007000b01ebec6200020002000316f7ec6300020003010701b7ece300020003043f4445ec67000200070059efe500020002000200030003000300030003000d02510fa7ed660002000307cd4325ebe200020007ec620002000b006dede30002000300030005000700070013ec63000200030003ece7000200070011634febe300020003ef6700020002000200020002000300050089051106550003ed620002000200290125058fed62000200020003ede500020002000200020003000719cfeded000200020003000500050025021def630002000200020002000200050011006d00adece6000200030005002b37f7ec6200020003ee630002000200020005000d0017001dec620002000200033fcdec650002000d0b1bee650002000200030003000d0013008beee2000200020003000300070007000beb650002da7beded00020002000200030003000304a3ee650002000200030003001f00670655f0e3000200030003000b000b0011001f002b006700f11e3dae61ebe200020003ece20002000300030107363bee62000200020007001f0641ec620002000d04250841eeea0002000200020002000300030061011b020bed6500020002000200030239ec620002000500adebe200020002ec620002000300671091ece2000200e30185ece20002000200030003ee6200020003000500070017001f0295ece200020002000300bf01dfebe20002061fec620002001f32b7ee6500020002000200020003000700250959ec63000200030025ef6500020002000200020002000200030011eceb0002000200030011ede30002000300030003002500b500c5ec62000200020003ece500020067ece300020003000500110209ede700020002000200030005002f00b5eb650002ebe5000201b113dfed650002009d0355ec6500020007000b59b3ed6200020002000500070029006deee600020002000200020005000700350ec3ee620002000200050007000d002f00d3cd3f)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group32 {n : ℕ} (ha : 52343989791035297550488424979232168447 ≤ n) (hz : n < 429137917042531012912018116611703330179) : Ladder.Covered n := by
  exact checked 52343989791035297550488424979232168447 429137917042531012912018116611703330179 [
    (89508222542670358811335206714474525047,15179757039400236289641643243989811848,74328465503270122521693563470484713421,[3,14724364328218229200952393946670117561,29448728656436458401904787893340235113,44173092984654687602857181840010352613,58897457312872916803809575786680470247,73621821641091146004761969733350587783,88346185969309375205714363680020705509,89508222542670358811335206714474525047],510,0xee6300020003000d001d004916cf6859ee63000200020005000b00470053ece50002000200020003dd57ed62000200030005002b69a3dcb7ebe50002ec650002000700072c0fed6200020002000300055c29ede5000200070049008bed620002000300030005001dec6200020002006b01375701ebe200020002ec6200020003000befe30002000200020002000200020002000200050007000beef100020002000200030007000b06b94f2dede3000200020013004f68c5ec67000200050007ec6500020002000324f7ec65000200250053ede20002000200030003000300df1ca5ece2000200028e75ebe20002002fed6300020003000700351163364dee6300020002000200020002001debe50002011902efece300020002000210f3ede3000200020002000200020005551bede200020002000501c1ec6300020003000b13dfece20002000500070029006bece200020013ebe200020002ed62000200020003000b000d062363c1ec650002000300f1ef6500020002000200020002000200030003003d00970003efed0002000200020003000300050017002b3d9debe500020013ec63000200020002ece20002000200050017ec62000200020003ece300020002000200021039ed620002000200030005ed6d0002000300030005001d00fbebe50002026bede3000200020002000b001100110013ed63000200020002ed63000200020002000d002b02f9ece30002000300110017ed6500020003000300970713107bf062000200030003000300030003000300070007001d2717ede20002000300050005000b000b003bec6200020002089feceb00020029ece200020002000300033865eceb000200020005009d00bfec620002001fece50002000700070011007fece2000200020003036dec620002000205bfed65000200020003000700130097ece3000200030025eee500020002000200030003003b006b06796695eee20002000200030005000b0011001dc829ed6500020002000300033277eb650002ebeb00020005ed620002000300030005001f001fede60002000300030007004701e7ee62000200020005001f6f7ded6200020002000300130013052943ebebe200020025ef6300020002000200020002000200020013004fed6b00020005000b001100130013ee62000200020011001f02cfed630002000200020013001d25bdede30002000200020002002505e70dfdf0e50002000200020002000300030003000b00110011001f00a7ece300020002000500050259ebe50002ec650002000700072c0fed6200020002000300055c29ede5000200070049008bed620002000300030005001dec6200020002006b01375701ebe200020002ec6200020003000befe30002000200020002000200020002000200050007000b),
    (127101676010591909512095993534528430937,21555254995948335531291133406440995462,105546421014643573980804860128087435513,[3,20908597346069885465352399404247765619,41817194692139770930704798808495531349,62725792038209656396057198212743296967,83634389384279541861409597616991062617,104542986730349427326761997021238828319,125451584076419312792114396425486593997,127101676010591909512095993534528430937],523,0xede500020002000300130025006bed6200020005000bee63000200020002000200020005000502e7ec62000200020529ed6500020002000200020003430fedee00020005001f00350047038bed6a00020002000200020003260bee63000200020002001113edece200020003000300030757ec620002000b00292fabeb6b0002eb620002ed6200020002002b025fed630002000300050007002900f1ebe300020003ece30002000300050053317fece2000200030003ec6200020002ece3000200020002001d010fec62000200020107ebeb0002001dede3000200030005000500050005001dede3000200020002000200130125ebe20002ede300020003000300030017002b002fece50002000d000d0017ee65000200020002000200030003004f006beb650002ef7300020005000b000d00170035003b0059283df083000200020002000200020002000300030005000ded63000200020002000200021a93ed62000200030007001169a3ec66000200030005ec620002000200590191eee500020002000200030035004900bf017fed6300020002000203d70dc7ec6700020005eeee00020002000200020002000200030005ec650002000b0011017fece30002000300030005ebe200020aabec620002000500072e3f0003ed6200020003000300030f31ebe200020003ebe50002ed6b000200030005000b0013ed63000200020002000b000b0581ece20002000200171d41ede200020002000d004700a3058fec67000200020005ece3000200020002002b00efece200020002ebe200020002ece2000200020003000b1997ecec000200030017009700b3ec620002003d1a7ded62000200020005000b402bede3000200020002000500431aff3929ed650002001100110511ece50002000300110043444bed6200020002001374ddec63000200030013067fee7200020002000300050005000d0011ec62000200030005ece700020003000500130599efe500020002000200030003000d0013ece7000200050005001d002bece2000200030003000577f9ec6500020003001704ffed6300020003000b0013ec6200020007000702a5ebe300020003ec620002006d010d14a1ec63000200030199ede200020002003d00c75149ed670002000500050013001d0025ecee000200070061006deee3000200020002000200070007000d8231ebe200020005ed660002000200030003000501c9ee6200020002000300030007ec620002000300710083ec6200020002010f3b53ece200020003001d0089ede3000200030017001d00351807ed6200020002000300070337ec6d0002000500050c5fee63000200020002001113edece200020003000300030757ec620002000b00292fabeb6b0002eb620002ed6200020002002b025fed630002000300050007002900f1ebe300020003ece30002000300050053317f),
    (180484379935040511507176310819001640957,30608462094246636454433409437173229994,149875917840793875052742901381828411041,[3,29690208231419237360800407154058033227,59380416462838474721600814308116066351,89070624694257712082401221462174099533,118760832925676949443201628616232133143,148451041157096186804002035770290166251,178141249388515424164802442924348199699,180484379935040511507176310819001640957],510,0xede50002000200020003000d008bebe20002ebe20002109d16e1ece5000200030003ec620002000204191e17ec6d000200051933eeee00020002000200020003000300130049ede20002000300050007000d000d009dece2000200024021ede30002000200020002002901d3edea00020002000300050007003d0337ec6700020007001fec650002003becf100020003000d002903a9ede20002000300050011001100530f0deee70002000300030003000300030007ec650002000b001fee6300020003000300050007000707271147ece20002000200030049ee62000200020003000d0017001d09a9eff70002000200020002000200030003000500070007ec650002000d001700e5ed62000200f134afec62000200070007ed620002000200050005000d0b23ef6e000200020002000200020003000500050049ece60002000200020005823fec62000200020013eeee00020002000200020003000300050047ebeb0002000336d1eee30002000200020002000200050017ebe200020003eded00020003000500050005000b044fece2000200020007ac63ef66000200020003000300050011001d00890277ebe70002002fed6500020002000200030007eb650002ec660002000b006d040f0003ed6200020003000304c70925eb6d0002ec6b00020805ede2000200020007000b000d000d028dec66000200030029ee6500020002000200020003000300e5ed62000200030003000b0cc7ece700020002000200033ff1ed6300020003000500050035ed630002000200020002ede3000200020002000203e53b81ece20002000200050011ce7ded6700020005000b00a32b8debf300020005ee650002000300030003000300170071007fede2000200020011003dece6000200030005000701a3ede2000200030003000300070017ec6200020003006505bfed6200020005003510af3a03ec65000200020003ece3000200030005002bec620002000200070871ec6500020067ed62000200030017001d01671d3fed6b000200050b89ebe200020002ece200020002000306a31e4fa511ece300020003000b000ded66000200030003000300050125eee3000200030005000500050005001300efecec0002000300050107ed630002000200020af1ebe50002031317e1eb650002ebe700020005ec620002000395f9ed66000200030003000508211733ee67000200030003002f02f97a59ee6d000200020002000300030005000b0755ece50002000300350095eeee00020002000200020003000501df0d13ec620002001700474df9ece2000200024021ede30002000200020002002901d3edea00020002000300050007003d0337ec6700020007001fec650002003becf100020003000d002903a9ede20002000300050011001100530f0d),
    (256287819507757526340190361362918038737,43464016173830223765295441400738783190,212823803333927302574894919962179255601,[3,42160095688615317052336578158716619717,84320191377230634104673156317433239443,126480287065845951157009734476149859177,168640382754461268209346312634866479213,210800478443076585261682890793583098943,252960574131691902314019468952299718747,256287819507757526340190361362918038737],518,0xed620002000200030003001fede200020002000d001100610737eeea000200030005001300b306836ffdee62000200020003000300030005003b00a7ec62000200020029ece30002000200020029040fed630002000200020002000bece700020005040feeea000200030003000300070017002f002feb620002ec62000200020005a0b5eee700020003000500050029002b0043010dece700020005001303b31433eceb0002000300110013ef660002000200020002000200050005000b0133eee2000200020003000500bf035febe200020002ece20002000300030061ed63000200020002000500110161ec620002000300034511ece30002000200020007ebe200020002a1c5ece50002017becea000200030005000bebe200020002ece200020002000300110293ed62000200020003000309e30e57ecea00020007004309c7ece20002000212df14595e27ef6600020002000200020005000500430139ece30002000200020029015ded63000200020002015b70c7ec620002003bf06b0002000200020002000200020002000300030005001f0061ece200020003000302abecea00020003000d001100530003ece2000200021421ede30002000300030005000d1a3f5afbebe20002ebe20002000dec63000200020002ebe200020002ec62000200020003ebe200020003a8d7ede3000200030003000300133ff1eeeb0002000200020002000200020003000300dfec6b00020003ece300020002000d00130bfbeced00020005003b3373ece50002031deb620002eded0002000200020005000701910b8dc6b9ed6700020002000200030005eb620002b465ece300020002000200e5ede300020002000200070053024bed620002000d002fece2000200020003000510bbebe2000212cda2d1ef630002000200020002000200020002006d0e7d0f29ed6200020002000700110067ed620002000700e3ece200020002001300250277ec6200020002004febe300020003ece20002000200050005ee65000200020002000200020003002f01bbedeb000200020002000200030185eeed000200020002000200030007000b00530119ede50002000d0035010d0f5bece600020003000300030b65eceb0002000b000bece500020011001300650e5defe50002000200020002000200020002000200032263ece7000200030003002b0bcfede300020003000d003b1613efe30002000200020002000200020002000200050007000bebe200020013ec6d0002033d05cfef6500020002000200030003000300071a51224fec63000200030005ece3000200020007006b0083ed630002000200020002000bece700020005040feeea000200030003000300070017002f002feb620002ec62000200020005a0b5eee700020003000500050029002b0043010dece700020005001303b31433),
    (363928703701015687403070313135318431521,61718902966838917746719526789040079574,302209800734176769656350786346278352001,[3,59867335877833750214317940985368877277,119734671755667500428635881970737754479,179602007633501250642953822956106631727,239469343511335000857271763941475509007,299336679389168751071589704926844386211,359204015267002501285907645912213263399,363928703701015687403070313135318431521],484,0xee620002000200030011007f00efede300020002000200020011008900c1ef63000200020005000b000b0013015b1279ed63000200030005001300670089ece20002000200030007ed660002000200030003003d0049efe3000200020002000200020005001d002503fdeceb0002000500110011ede6000200030005000b000b001d006dede3000200030003006d5b79ece5000200030003003b003dedee000200020003000b0025003b0049ef71000200030003000300070007001fed620002000200050007007104b1ed6300020003000500a709e3a5a9eb650002ec620002000bed77000200020002000300058b07ee66000200030003000500050005000d004fece500020107ec620002000500054cfdede700020002000200030035003b0fa1ece70002000700efec6200020005000755b7ede30002000200020002000d003dec67000200030007ec62000200250053008bf1e3000200020002000200020002000200050005000500070043ebe200020007ebe20002000b0db7ece300020002000d00112ba9ece30002000300030119ede7000200050005000b000b001ded62000200030011001f004749e70003ed6200020002000300350515ede20002000200030005ec6300020003000bebe5000200d30515ece50002000d001d05094e17ebe500020003ec62000200020029ec6200020002051bec6b0002000500051a03eded00020017006508152ecdece300020003002f0d8dec6200020007000deb670002ae9bec62000201eb2027ed630002000200020002000d97c3ece50002000313912501eee200020002000300030003063dede2000200020003000300030007011bede20002000b000b000b000b007f017fec6a0002000530fbec620002000b001300e5ece50002007f00b3ec670002000b0049ee65000200020002000200020003008bc83fece20002000200072ff5ece50002000300030003ece3000200030013ece3000200030007000b026bef630002000200020002000200020002000200023c71ece20002000513912501eee200020002000300030003063dede2000200020003000300030007011bede20002000b000b000b000b007f017fec6a0002000530fbec620002000b001300e5ed630002000360d96f6197d3ede300020003000501f307dbece3000200020007000b43afeb620002ebe200020002ec62000200020003ece3000200030007006d788befe3000200020002000200020005001d002503fdeceb0002000500110011ede6000200030005000b000b001d006dede3000200030003006d5b79ece5000200030003003b003dedee000200020003000b0025003b0049),
    (516778759255442276112359844652130017037,87640842212911263200341728040426686858,429137917042531012912018116611703330263,[3,85011616946523925304331476199213886529,170023233893047850608662952398427772977,255034850839571775912994428597641659259,340046467786095701217325904796855545549,425058084732619626521657380996069431941,510069701679143551825988857195283318221,516778759255442276112359844652130017037],560,0xee6a0002000200020003004fec620002000300ef0419ece30002000200020005beb7ede7000200050035003b007f014bece200020002000301c1ed63000200020002000201f7eb650002ec6500020007003d03b9ed6200020002ede30002000300030005000700070013ebe7000216a9ebe600020003ece500020002000200037439ee630002000200020007000b001702591cb5ec6200020003000bece20002000200050017ed66000200030007000d001106dfede3000200030007004700bfee6300020002000200020002001d0059ed63000200020002000d000dec6600020005026b220fec620002000304cfed6200020002000300050007ed620002000200030003009dec6b0002000501330aedec620002ed6b0002000200020003000730dfec62000200020007ee6d0002000200020002000300030003015ded65000200020003001f001fece600020005000dece3000200020002000240b1ed630002000200020011007fec6200020003000bed6200020002000300070251050bece500020059ebe200020002ec620002000200031d1bee630002000200020005000500050035049dece3000200030175ed620002000200030003002500a3ece2000200020007002fece200020002000500c7ece2000200020007000bebe20002004903ad0003ef630002000200020002000200020007ee6300020002000200020005000500070be9ec62000200020059ed63000200020002000d0047373fece200020003033d481dec63000200030003ede30002000300030003001d001f1d1bee65000200020002000200030003ec6200020002ecf1000200020003000505f3ece2000200020003008bedee000200020003000500070011015dede300020003000b006b017b36cded6300020003000b002900ef7d03ed6200020977c365ec62000200020003eee5000200020002000200030003000700070011eee5000200020002000200030007001d00b500c1eb620002ede2000200020005001101250d79ece2000200030007002f062feee2000200020011001f00b5eb620002ec6200020002000b1ec5ed6700020002000200030043010fedf100020002000200020003004fed620002000300030007000700e5ec6200020003ed6600020005000b000b00130013edf400020002000200030007000d02a1ee620002000200050007000b0bcfece200020002001d0ae5ec63000200030029ede30002000200020002000200710b29ecee000200030005ed620002000200030005000508adec63000200030007ece200020005000500b339bbef6200020002000300050011001dec6e0002000500070805ece300020003001f00c505bfeee3000200020002000200020002000200077b35ee630002000200020002000700290445ece200020002001700171cf9ed6200020002ede30002000300030005000700070013ebe7000216a9ebe600020003ece500020002000200037439ee630002000200020007000b001702591cb5ec6200020003000bece20002000200050017ed66000200030007000d001106df)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group33 {n : ℕ} (ha : 429137917042531012912018116611703330179 ≤ n) (hz : n < 3518252096922545112734543214787334331899) : Ladder.Covered n := by
  exact checked 429137917042531012912018116611703330179 3518252096922545112734543214787334331899 [
    (733825838142728032079550979406012321261,124449995942333993744485253817394339098,609375842200394038335065725588617982237,[3,120716496064063973932150696202872508933,241432992128127947864301392405745018049,362149488192191921796452088608617527007,482865984256255895728602784811490036077,603582480320319869660753481014362545041,724298976384383843592904177217235054067,733825838142728032079550979406012321261],512,0xee6d000200020002000300956c59ebe300020003ec620002000200c100dfede2000200020003000500112a13ed6300020002000200020007ede500020002000200030003041bee630002000200020002000500050265ec7500020003000528d9efe3000200020005000b000b000b004715413775af9feef300020002000200030005008b43e7ece200020002000300051511eee700020002000200020003000300050005014bece500020003ec6200020003000bed6700020002000300030005ebe70002000710f1eee30002000200020002000200020007038b0565ed63000200030017041bebe2000200d303fbed630002000300030005001fed63000200020002000700650133ec62000200f1ece200020003001700711f49ede600020007000b00d301bbede7000200020002000300050065254fede3000200020002000201610f43ebe2000200171c27ed62000200020003ebe200020007158febe20002ede300020002000200020002000501c9ece200020002000300032e9ded620002000200030005ece300020002000200050e7dede3000200020002000d000d0071edea000200020002000300110101edeb00020002000200020005000700830003ec62000200020007ee630002000300030003001fece300020003000501d305f3ee650002000200030003000b000b04cf0c41ebe200020002ee650002000200020002000200020003ec62000203f50c95ece300020002000200bf03a9efe7000200020002000200020002000300610161ee62000200020003000300070013063d0eb1ece2000200020003ef63000200020002000200020002000200020002ece300020002000200027303ece20002000200032f05ed630002000200020002015d0223ec63000200030007ec6300020003ed6200020003000300170e1dee6b00020003000500050007002f00c72dc5f1ed0002000200020002000200020002000200020003000300030003576deee3000200020002000200020002000711811181ece20002000201373fe9ee62000200020003000b00531b8383cbeb670002eb6d0002ec620002ed6d00020002000200030005062fede30002000300050005000700070061ec620002001f012501cfef63000200020002000200050035009700c10259ece3000200030003a699ed660002000300030035063dede200020003000d01fd069d11c558c7ede200020003007f00dfee6500020002000200030003001f002b098fedeb00020003000b00110013001fece300020003000300051a2ded6200020002000d004f0065eb6b0002ece20002000b0029005302ddefe3000200020005000b000b000b004715413775af9feef300020002000200030005008b43e7ece200020002000300051511eee700020002000200020003000300050005014b),
    (1042032690162673805552962390756525817231,176718994238114271117169060420710147096,865313695924559534435793330335815670237,[3,171417424410970842983653988608088842861,342834848821941685967307977216177685643,514252273232912528950961965824266528387,685669697643883371934615954432355371157,857087122054854214918269943040444213989,1028504546465825057901923931648533056691,1042032690162673805552962390756525817231],571,0xede20002000300030029ec6300020002000277d5ece200020002001f00c1ecea0002000200020003eeea00020002000200020002000300070007000dede30002000200020002001febe20002000251f7ed6300020002000200950685ed6d000200020002000300054061ec6700020005ede200020003000b000d001107454ce1ede70002000200020003364feb620002ed6300020002000200070007a6c1edea00020005001700170049006dece7000200020003009700e5edea00020002000200020003eb670002eb620002ec6200020002000bebe500020223ed6300020002000200020011eb6d0002ebe2000200071c8bee66000200020003000500050007ece200020002000324f531dbef6f000200020002000200020002000200020005ec620002006702ab0e71ee6200020002000700590161eee30002000200020002000200020007000708e9ebeb0002035fefea00020002000200020002000200020002000300070b8ded6200020002000300030f17ece20002000300033095ede20002000200030003000300050167ed6200020002015b4a23ec6200020025ed6e0002000300030005000b03dfebe20002001d91bded6200020002000300052077ec63000200020002ec650002000b7e2fed6d00020005000500050005003b0003ed620002000200030005ec62000200030007ed6b0002000200030005ece30002000200020002ece2000200020003002501b7ebe2000200112659ec65000200a30115ede2000200020007003d00b530fbece2000200020005001123bfee6b00020003000300110287ece30002000300030003069dec62000200130017006deceb00020005006ded6300020002000200020035ed6200020007000d0017003b003beb620002eee300020002000200020005000500050017ece200020002000300031169ebe20002007febf30002ece5000200030013001d010fece3000200020002ee6e000200020002000200020003000500c5ec620002001d00d3ec65000200030003ed6200020002000b00a7ec620002000500430a63ebe20002000ded6300020002000200020005ece300020002000200110727ede2000200020017ed6300020003000300030005ece3000200030005006b0115ed670002000200020003000d42e3ed66000200030005000b0011ec620002000300351163eb670002ebeb0002002fece5000200020003000dece2000200050005017f0517ed6200020002000300030007eee30002000300030003004901a3ec65000200110035ebe20002000b0e6bece300020002000234135683ec62000200020337ed67000200020002000301fdece50002000200020003181dec6200020005ece2000200050011d141ede300020002000200020002001deee20002000200030003000300070007000b0013ed6b000200fb08a5dee3ef6300020002000200020002000200020002000500bfebe20002006d0cb9ec6700020005ede200020003000b000d001107454ce1ede70002000200020003364feb620002ed6300020002000200070007a6c1edea00020005001700170049006dece7000200020003009700e5),
    (1479686420030996803885206594874237715057,250940971818122264986380065797393625214,1228745448212874538898826529076844089881,[3,243412742663578597036788663823471816577,486825485327157194073577327646943633053,730238227990735791110365991470415449699,973650970654314388147154655293887266191,1217063713317892985183943319117359082663,1460476455981471582220731982940830899383,1479686420030996803885206594874237715057],552,0xede2000200020003001f003501f3ede300020002000202e7e585ee6300020002000200020002000200350107ede6000200020003000707cfebe300020003ece6000200030005000d0269ece30002000200020002ec660002000300070b93ede30002000200020002000b0017eee200020003000300070007000b006ded6300020002000200020002eee300020002000200020002000200020005ede70002000300030007000700118ff9ed6f00020003007105650971ede5000200020002000300030003ebe2000200023d03ede20002000300039b9fec62000200020007ec630002000300053055ece3000200030003015b0ed1ed62000200020003008bed67000200050005000b000d003dec6d000200050025ec62000200030161396bece500020a1fee6f00020002000200020002000300b31d63ec62000200020083ebe700020067ed62000200020007001300710971ede600020002000200020005ebe300020003ed620002000200030005001f0065ed620002000200070011001100c1f06d0002000200020003000500110061006707eb0d79ed6200020005000500050007ed6300020003000700070185028dec620002006b0a61ece70002000500b300f1010d0003ef6300020002000200020002000200020043ee620002000300030003000b000d0017007fece500020035ee650002000200030003000300030007e585ede500020002000200020003000bece300020002000200b300c7ed63000200030005001f006119a3ec63000200020007f06d000200020002000200020003000300030017002fece70002000200020003ec620002000202a5ea35eeee000200020002000200030011010d01a3ece20002000212b524dfece200020002000300250287eee300020003000300030003000305cfed63000200030003000300051ac9eb620002ece200020002ec620002000300051297ed6a0002000300030005000dece7000200020002000349e5ed650002000300070043023bec620002000d003d0161ec6b000200050053ede300020002000200134efbeb620002ec63000200020002ec620002000700070281ed630002000200020463eb620002eee30002000200020002000200020005001f0071ed6300020003000702b30dfdece2000200020005002f00c1ed6600020003064937f3ebe7000200b3ee66000200020003000300050005000d00f1f162000200020003000300030003000300030003000300070035ece5000200030003000dec650002000300170a81ecec00020003000d00131b2febe50002ed6200020005000b000d04495a67f06b000200020002000200030005001102c503551b6bece3000200030003002906d3ec6200020067077308f5ede30002000200020002000b0017eee200020003000300070007000b006ded6300020002000200020002eee300020002000200020002000200020005ede70002000300030007000700118ff9ed6f00020003007105650971ede5000200020002000300030003ebe2000200023d03),
    (2101154716444015461516993364721401258037,356336179981733616280659693432286921650,1744818536462281845236333671289114336423,[3,345646094582281607792239902629318314133,691292189164563215584479805258636628237,1036938283746844823376719707887954942259,1382584378329126431168959610517273256687,1728230472911408038961199513146591570779,2073876567493689646753439415775909885159,2101154716444015461516993364721401258037],498,0xefe5000200020002000200030049011903ad06fdece20002001f002900dfe449ece20002000500050611ede5000200020002000300030013edeb000200020002000300030003ebe5000200a71381ee6200020002000d031dee6f0002000200020003000300070007009dec620002000202cf0be1ece500020003002f007107dbece3000200030035ef630002000200020002000200020002000200050167ece70002000200020003b5e7edec00020003000300030007ece30002000200020002ed630002000300030003000700a7ec63000200030007ef660002000300030003000300030007026bed6300020003000300030003eceb00020005000b00c5b119ece20002000300030119ece200020002002b0067110bebe20002ed65000200030003000d00492795ee67000200070011067f1ca3edea00020002000300050007001f2d1dec63000200030025021ded670002000500050011002b0c61ed650002002900533c43ed63000200020005001300b3ed670002000200020003000b14e3eeec0002000300030005000500130013ec670002002f00b501c9ece20002000200050007ece3000200020002000744450003ed6200020002001d0133eb620002ece200020002000b003500c7ee6700020002000200030003001fedeb00020002000200030007001702a5ede600020002000200020005ebe700020007ec63000200020002ece200020007000b001d00e9ede600020002000300050005000be363eee200020002001100b5033d0581ede700020002000200020003000502a1ec62000200130d79ec6c00020003000d88a5ed63000200020002003d0191ed620002000300030007001306f1ede300020003000300495aa3ed63000200020002000b000b0713ee6200020003000500050029002f0647ec6500020011d1e3ede50002000200020003000300b3ed66000200020003000b00590097ede500020003001f00290b2985cdecf300020005ec620002000500131387eb650002ec7d00020005000dd567ec63000200033a13ece300020003000500df59e3ede200020003006b18072047eee5000200020002000300030003000302a12033edeb0002000200030005011b109dee6d0002000200020002000300050161ec620002000300471615ed6600020003003b00e3ebe500020025eb620002ed62000200020005000501990fbbed650002000308bf0eb7ebed000200176c91ec62000200030003ece2000200020003158335bdee6200020002000d031dee6f0002000200020003000300070007009dec620002000202cf0be1ece500020003002f007107dbece3000200030035ef630002000200020002000200020002000200050167ece70002000200020003b5e7),
    (2983639697350501955354130577904385136661,505997375574061735118536764673843536114,2477642321776440220235593813230541600699,[3,490817454306839883064980661733628230261,981634908613679766129961323467256460421,1472452362920519649194941985200884690491,1963269817227359532259922646934512920527,2454087271534199415324903308668141150811,2944904725841039298389883970401769381229,2983639697350501955354130577904385136661],599,0xee6500020002000200020003003b3be1ece30002000200020002ede30002000300030005000ded62000200020003000d0035003debe20002ec620002000d0029ed650002000200020003000303dfede200020003001f002900e3026bae71ede2000200020005001fec6200020003000b38dded620002000200030007c5dbec620002000d00355149ec63000200020002ebe50002002bed6300020002000200050007edea00020002000300050007013dee6300020002000200020005000b0011006bece3000200030007ebe20002ee670002000200020002000200020003033def6300020002000200020002000200020002018dec63000200030003259fece2000200020003ebe2000200023b59edec0002000300050007000700c1ece300020003015d021dd315eb620002ece200020002000bed62000200020003000538d7ef6700020002000200020002000300030003001f0025ec62000200024a87ec6200020029ec6500020003000313ffee7600020003000500050005002f9acfbe07f16700020003000300030007000b000b00350035003504ffece300020002000200070c0bece2000200020003000bedf500020002000200020003000b00f1ece5000200030007002bed630002000200020005000bec650002003b01910a310003ede200020002000500070067eee30002000200020002000200020002011b0329eceb0002000200020003ed6500020003001f0035ebe200020002ec630002000300dfed670002000200020003001101ebebe200020017ede3000200030003000300030003ec6200020007000bece70002000200030003904fee620002000200050017008900e9ebe200020003ec62000200030005eb620002ec6200020002026b06bbed6b00020002000200030005ec6200020002ece300020003000300058d9bed650002000200020003ebe70002004f085dede30002000300050007000700110089ece2000200052ec3eb620002ed6300020002000200020017ec62000200020005ebe200020002ed62000200030003000700130685efe30002000200020002000500050007001105d1ece30002000200020011763fece5000200030003001ded62000200020003000300050773ec65000200030a3df0730002000200020002000300050005000700e303013febee650002000200020003002900352309ece3000200020002000bed620002000200030005001dec6200020002004fede500020002000200030003001f0067ece2000200050007ece200020003000500f1ed62000200030003000300036449ee6200020002000300030003001d05d1ef6d000200020002000200020003008301e702e7ec6200020002ec6200020002000315cded6b0002000200020003000506aded620002000201373367ede20002000200030043006defe70002000200020002000200020002000200030003002feb6d000292f3ec6b0002000d00e5ec6500020007ed72000200020003000b0011009dece600020005000700074465ede2000200020005001fec6200020003000b38dded620002000200030007c5dbec620002000d00355149ec63000200020002ebe50002002bed6300020002000200050007edea00020002000300050007013dee6300020002000200020005000b0011006b),
    (4236768370237712776602865420624208766497,718516273315167663868322205836874434598,3518252096922545112734543214787334331947,[3,696960785115712633952272539661768201577,1393921570231425267904545079323536403143,2090882355347137901856817618985304604747,2787843140462850535809090158647072806389,3484803925578563169761362698308841008077,4181764710694275803713635237970609209733,4236768370237712776602865420624208766497],548,0xede20002000200032b8dece300020003000300050c2fece50002000700072209ac5bed6b00020002000200020003ece2000200020003001fee660002000200030003001700170043ed620002000200050007001d7e73eee30002000200020002000200d35c87ed6300020002000200430e9b3b81ec62000200020029ece2000200020029ebeb0002000deb650002ebe200020005ede6000200020003000300030011006bece200020002000300a3ee66000200020003000300030005000d0017eee20002000300070007001d00fbece200020002000500e501ebece30002000200020565ebe2000200027f4bed6300020002000200020005ed6500020007000d0025ebe300020003ed670002000200030005000d006dece2000200020007003505dbed6a0002000b013d16f9ede50002000200020003000b0fadede20002000200030003000500619c5fed630002000200050013008bed650002000b000b0025007fed63000200020002002900490061eb620002ed620002000213492ecdec6300020003ece200020002000700250151ed6a0002000200020003001f1567ece700020003000b007fed63000200020002000d0517ece2000200020005001deee50002000200020002000200030003000d01610003ede30002000200020035f0e300020002000200020002000200020002000200020002002b0035ec650002001d069d0f67ed6600020003000500050047ec63000200030003eceb0002000500650097ec620002000201cded63000200020002000b006d06dfebe50002ece20002000300030059ed62000200020003000300058189ece50002000200020007ed62000200050007ebeb0002000525abece200020002001d003d024bedeb0002000200030005007f0329ec63000200030003ece300020003000500050ae5ece3000200031583ec62000200020007ee6d00020002000200030005000500052849eee30002000200020002000200020002ed6600020003000300131e713325ec65000200070061ed6200020002000d007f00e51f1bee6200020002007f011501b1283fec62000200020003ed7100020002000200030005ed650002000200070007001dec620002000200431357eee20002000200030003000300070025003debe200020071ede50002000200020003001100170071eee200020002000300030071ebe20002002f0a63ed630002000200020005002b00f1ece300020002000501eb1e2beee300020002000500050005002b058fde3dec630002000200021e95ed65000200020003ebe70002001142d3eee3000200020005000500110083025f19b161c9ee090002000200020003000bebe20002001f999bec620002000500719095eee30002000200020002000200d35c87ed6300020002000200430e9b3b81ec62000200020029ece2000200020029ebeb0002000deb650002ebe200020005ede6000200020003000300030011006bece200020002000300a3ee66000200020003000300030005000d0017)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group34 {n : ℕ} (ha : 3518252096922545112734543214787334331899 ≤ n) (hz : n < 28844101921371624914382460065183866980931) : Ladder.Covered n := by
  exact checked 3518252096922545112734543214787334331899 28844101921371624914382460065183866980931 [
    (6016211085737552142776068897286337527717,1020293108107538082693017532288331136082,4995917977630014060083051364998006391671,[3,989684314864311940212227006319681202159,1979368629728623880424454012639362404161,2969052944592935820636681018959043606187,3958737259457247760848908025278724808303,4948421574321559701061135031598406010327,5938105889185871641273362037918087212419,6016211085737552142776068897286337527717],512,0xefe5000200020002000200020003001f002f0089ece2000200050005000b0607ece2000200020f53b7f5ebe600020003ee6200020002000300050011001d0b57ed6200020002000300050007ece200020002000500830373ece20002000201b123c9ece30002000200020002ed630002000300f1ed6500020002000300030017033bec630002000302811b65ec620002006d01cfec620002000b0049ec620002000301070d8dece600020003000dece300020003000329a7eb620002ed66000200020002000501192d89ece50002001f00b33463ef6500020002000200020003000d001100111ba7ec620002000200a3305bebe20002000beee600020003000500050007001d001d6e3bece30002000200020071ede5000200020003000b001dece300020002000206536403ece50002000200030049ede6000200030005000500050007ec620002000b001f0be9ed6b00020005005300fb02cfee630002000200020002000502a1ed87000200030005003d684b92e7eee30002000200020002000d001f00250647ec6200020005002f074f0003eced000200031091ecff00020003000500052351ee62000200030003000d002bed62000200020007000d000d0013ec6200020002652f9c2bede2000200030005000b000b05ab05adef67000200020002000200020002000300050419ece2000200030003000bec63000200030005ede200020002000300030003ec620002000200052285ede200020002000d001d5f99ec66000200020003576deee3000200030003000300030003001d001f0fa3ed62000200030003ede700020002000200030003000d0071edf300020002000200030017008b0097ece200020002000305adede300020002000200050083ec760002000504432975ece20002000300050e59ece600020003000300050503ed6500020003000701cfebe200020003ed630002000300030003001f1f7bed6600020003002f002f281fece20002044917f51f39ed620002000200030005003db755ed650002000b000dec6200020003000bede60002000200020002000b0011002bed630002000200020002eb650002eceb000200050005000501b7ed6200020005000500050013002beb650002ec6200020005001dec63000200020002ec620002000201f7eb6b0002ed6700020007003b006b006b3ed7ed620002000700130083ec62000200020053ed630002000200050011002f002fece20002000500350935ef710002000200020002000300050007000d0017ede3000200030003009501a334e1ed6500020002000200030013009dece20002000201b123c9ece30002000200020002ed630002000300f1ed6500020002000300030017033bec630002000302811b65ec620002006d01cfec620002000b0049ec620002000301070d8d),
    (8543019741747324042742017834146571063341,1448816213512704077424084895849441719930,7094203528234619965317932938297129343441,[3,1405351727107322955101362348973958468463,2810703454214645910202724697947916936823,4216055181321968865304087046921875405259,5621406908429291820405449395895833873591,7026758635536614775506811744869792341993,8432110362643937730608174093843750810483,8543019741747324042742017834146571063341],575,0xeee700020002000200030061321ded6500020002000200030003085debe500025bebeee50002000200020002000200020003000d06fbede2000200020003000300170035ece30002000200020779ec62000200020003ed620002000200030005006500b5ede20002000200058ddfed6500020003000b0011003d0233ed6300020002000200020002eb620002ec62000200020005397ded6500020003000700076989ec6200020002000bece300020002000201c1ed620002000200030017006501cfede6000200030003000d0241ee63000200020002000200020002017bee6b000200020002000200030005031d161bece2000200030089ebed00020005ece3000200030003000d06a1ed63000200020002006d089bebe200020002ec6300020003004300efed62000200070025ebe20002006ded63000200020002000500056023ece2000200020003000bece60002000200030005ece200020002000300035e57ed6600020002000300030005ede6000200020002000200050301ece20002000500070011ec6200020007008bf063000200020002000200020002000200020002000200050011eee30002000200020002000500070007002bece20002000b000bed63000200020002000500070241ee62000200020003000d0071ed6700020002000300030003ebee00020005ee7300020002000300030005000500050b03ec620002000200110443edeb00020002000200030005017b05290003ebe300020003ef6200020002000300030011003d00df0de7ece300020003001d001f0053f0e20002000200030003000b000b000d000d00250025004301b1ed6300020002000200a3010f06aded63000200030003000b000bed6300020003006dedeb00020002000300030005019958ffece3000200020002004feb620002ece30002000200020002ed67000200020002000300971273ec6300020003000dee630002000200020002000200020011ed6b000200050005001d00470185ece200021979ed6600020003000500050035aee5ec620002002f002fece3000200020002031d2b99ede6000200020002000700170053ece700020011002908dd215fef6600020003000300050097138b3481edeb00020002000200020003000711a1ed6b00020002000200020003ece200020003001300970bb7ebe200020e8fec6500020011003bede30002000200020005000700110017ef650002000200020003000300430c41ec650002000300072333ece3000200020002000debe50002000b1471ee6300020002000200020002000200e5ede20002000200030005006b010fec6b000200050007ece2000200020003033716b5ece20002003b003bece50002007100d3ebe300020003b393ee6a0002000300030003000500050011003bece30002000301b10d21ee630002000200020002000700070337ed630002000300030003006b0829ede20002000200058ddfed6500020003000b0011003d0233ed6300020002000200020002eb620002ec62000200020005397ded6500020003000700076989ec6200020002000bece300020002000201c1ed620002000200030017006501cf),
    (12131088033281200140693665324488088655107,2057319023188039789942200552106170031716,10073769010093160350751464772381918623441,[3,1995599452492398596243934535542984930887,3991198904984797192487869071085969861661,5986798357477195788731803606628954792701,7982397809969594384975738142171939723751,9977997262461992981219672677714924654583,11973596714954391577463607213257909585579,12131088033281200140693665324488088655107],510,0xed630002000300ad0503ec6200020003000d103fef6300020002000200020005000b000b0971ed63000200020002000b0029ebe50002000b3e29ec670002000508e1eb620002eee3000200020002000200020002000200075b1fed620002000d0059ec6200020005000d6631f1e7000200020002000200020002000200020002000200020003000d01155345eceb00020005007120eded6500020003000b013d04d533cbed620002000200030003ece200020003000300030977ece20002000502ddef670002000200020003000300050005000501afece700020005000500610593eee2000200020003000300030003003b09adebe70002009debe50002004319a9ee63000200020002000b007feee500020002000200030003003b00470047018dec66000200050007ed62000200030003000301cfee6b00020002000200030003000300030065ebf600020005ede6000200030003003503df0943c23ff0ed0002000200020002000300030005000700537633ece200020007001d009500b3ede30002000200020011001d002f02e3ed65000200020003001700c1eded000200020002000300070dd542230003ede50002000700130035ece6000200020003000b0dcded6600020003000d000d00110151eeea00020002000200030003000d0293ede30002000200020002000200070905f2ed00020002000200020002000200020002000200020002000300030011001d0043010deee20002000200050007004f00fb1db36661ef6300020003000300130035010f07370b47ebe500020251025fec6700020005005301cdf066000200020003000300050005000700110059ed65000200020002000300111885ebe20002001ded62000200020003000500173c65ede300020003000500050017ece3000200030007000d021dec6500020011092b0985ee63000200030005000500050005ec620002006dec6200020005001103b9ece20002000300b50ffb19b5ee6200020003000300030003001feee50002000200020002000200020007001f02e3ec63000200030003eb620002ee63000200020002000200070007000d006dece50002001344bdee6a00020002000300030005003bed62000200020003000500170257ec6200020002000340b1efe7000200020002000200030003001d04fd0a615777694fece200020059ebe700020017ec6200020002000325bdec620002000b26c3ec63000200020002ebed00020049ebe20002016f0233edeb00020002000200030005a9a3ec6200020002000dec63000200030005ece200020002001d003d0821ed620002000d0059ec6200020005000d6631f1e7000200020002000200020002000200020002000200020003000d01155345eceb00020005007120eded6500020003000b013d04d533cb),
    (17226145007259304199785004760773078974577,2921393012927016501717924783990758272206,14304751994332287698067079976782320702407,[3,2833751222539206006666387040471035524071,5667502445078412013332774080942071048177,8501253667617618019999161121413106572281,11335004890156824026665548161884142096351,14168756112696030033331935202355177620411,17002507335235236039998322242826213144487,17226145007259304199785004760773078974577],551,0xed6200020002000300030003f5670002000200020002000200020002000200020002000200020002000300030003000b002500250599076dee8100020003000300050067ed62000200020003000b0013001dece200020003000500050f17ede30002000200020007001100970139eee3000200020002000204811145ed63000200030003000700d30259eeec000200020002000500070007000b001f0503eeed000200020002000300050005003b00adeb650002eb620002ece700020002000500adee65000200020002000200030003000301a5ece200020003ece50002000700110277d09fed62000200020067083f1025ec6300020003005300c7f16b0002000200020002000200020002000200030003000300050013ece30002000300050017ebe2000200a31a93ede50002000700430445ec63000200020002ec63000200020002ee6600020002000200020005000700430053ece200020002000715cdece3000200030005001300c5ec67000207cf4f87eb710002ebe7000200fbe5a5ed6500020013001fec620002000200070acfede20002000300030005000500050305eff100020002000200020003000500050005002f023bed6a00020002000200030003ed62000200030003000302f5ec620002000d0b6fece3000200030003007f04450003ede300020003000300030005ec62000200020017044fef670002000200020002000300030003000dede7000200020002000200020003ed620002000300050007001d003ded670002000500070119ede6000200020003000500050017001fece20002000200051915eb650002ece500020007000b001d006bef650002000200020002000300030125ec650002000300035273ede70002000300050013002f00530611ec6700021471ebe30002000385f9eee3000200020002000200020005015d01d3071feee30002000200020005d945ec620002000201b113edece30002000200070047ece20002000200050035003debe200020013ece500020007000701df0355ece200020002001f0029ec620002000200e301dfef6b00020005000500110011006d013dece600020003000b000b0101ed66000200020003000700130869ede2000200020003002b0059ba0debe300020003ece30002000200020005ece300020003000501151fb5eeef000200030005003d009d0305ec6d00020005001f015dede700020002000200030003000514cbed630002000200020017ebe20002000d15c5ede20002000200050005000b000bed63000200030003003b026b05abece5000200034e85ed630002000200020002003b1025ed62000200020003491f68e1ece300020003001300a7ed63000200020002000793a7ec630002000308c32b27eee3000200020002000204811145ed63000200030003000700d30259eeec000200020002000500070007000b001f0503eeed000200020002000300050005003b00adeb650002eb620002ece700020002000500adee65000200020002000200030003000301a5),
    (24461125910308211963694706760297766894827,4148378078356363432439453193266874509916,20312747831951848531255253567030892384959,[3,4023926736005672529466269597468868274663,8047853472011345058932539194937736549413,12071780208017017588398808792406604824189,16095706944022690117865078389875473098951,20119633680028362647331347987344341373669,24143560416034035176797617584813209648327,24461125910308211963694706760297766894827],494,0xef63000200030013003d00675a01ed630002000200020002000248a1ad65ed67000200030003000500070751ece20002000300030007ede2000200030005003b0199025f035bede20002016f03c71da7ee670002000200020002000300030005009dece60002000200030005ee6300020002000200020002002900530161ebe50002132dece50002001d00470805ec620002000200b30125f0660002000200030003000d04931c27a1c3ed6300020003000300030005031dedfd00020002000200030005001702ddeb650002ec620002000d000d1931ecf10002000200020003ece30002000200020007e507eee3000200020002000200110049036ded67000200020002000300530257ec62000202f9501bed650002000b02333833ec650002000d00130095ec6200020011005303fbec6d0002003bece20002000200030011ec620002001d00a7ec650002000d000d0167ed6a0002000200020003ec6200020002001dece2000200020007009d1d35ece500020295184d1ef7ece600020002000300030d0f0003ece500024bbfed63000200020002000215c522f7ee67000200020003000d001300350047008bed6300020002000200050025ed65000200020003000d02e3ebe200020002ee65000200020002000200030017006d03fded620002000200030003ee6600020002000300030005000500070011ede2000200020007044915f7ec6200020002009decec000200030005049d2ff9ed710002000200020003000bed6300020002000200890089ec6700020005001119a3ee6200020002000d00f13653ec6200020002000d08f5ece20002000300050017ece2000200020005003bec650002000200032231ed630002000300030005ec63000200030003b93bed6f000200020003000b001d5a3beeec000200030003000300050005004f0053ede600020002000300050007000bec650002001fec6a0002000b000b58a3ec6300020003ed660002000200030005000593c7ee62000200020005000500050089017fed63000200020002000500070907ede20002000200030283aefded6600020002000200050007032bece2000200020101074bece200020002001701a3ee620002000200030003000d00c1629becea000200020003008b038fece30002000300034fa5ede500020013008b00970bcfece20002000300030119085ded6200020002000300250083eb650002ece7000200050065d40febe300020003ec6200020002006d0097ede20002016f03c71da7ee670002000200020002000300030005009dece60002000200030005ee6300020002000200020002002900530161ebe50002132dece50002001d00470805ec620002000200b30125),
    (34734798792637660988446483599622825875377,5890696871266036074064023534438958894446,28844101921371624914382460065183866981287,[3,5713975965128054991842102828405790127703,11427951930256109983684205656811580255319,17141927895384164975526308485217370382997,22855903860512219967368411313623160510673,28569879825640274959210514142028950638351,34283855790768329951052616970434740766111,34734798792637660988446483599622825875377],586,0xede700020002000300030011001fef620002000200050005003500fb09e3ece500020002000200031459ec710002000506232ac5ece5000200020003ece20002000200030011080fec62000200050011730dee630002000200020002038beb670002eb670002ece200020011003d003d0061ec62000200250067ec67000200050005149fed620002000200030089195bed6200020003000700bf079dece200020003000b001f0047ece300020003a76febe50002015d9f53eee300020003000300030007000b000ded65000200020002000300535579eee2000200030003000500050005014b2273ede50002000200020002000300030851ec65000200170119ef6200020002000b0017002fee6d0002000200020002000200030005008bebe50002006101dfebe300020003eee500020002000200020003000b000b000b002fece2000200020003000debe200020002d939ede50002000300030003000300073235ec63000200030011ed6300020002000200020002eee700020005002f007f00ef0161aed1ece200020007001300c5ede600020002000300050005001700dfebe70002000debe50002ec650002000b001d0095ece5000200020002000310030003ece500020095ed630002000200020002000dec62000200020003eeff0002000200020002000300030007000b0745eceb0002001700e301b7ed630002000200020002000519fdece70002000200020003ec62000200020003ece30002000200020287ede50002000200020003000303f10581ece300020003ebed000200431655ed6a00020002000200030089ed6300020003000300030003ec63000200030013052fec66000200030011ec6200020002ebe3000200036c35ede2000200020003000500170017ebe500020065ebe200020003ec620002002b00530679ece200020002001df0e70002000200020002000200020002000200020003000b01ebc0d3ece3000200020002098fec6300020003000bed620002000200030119ed660002000300030005008300c5ecea0002000200020003ec62000200070083ed670002000200020002000341efede500020002000200020003ec620002001f002b0641ef62000200020003001f00350061007104c7ece30002000200020b51ece5000200030003000314bdece20002000200030071ede5000200020002000200030003eb650002ebeb000200053f8beeeb0002000500050013002b00e5ef6700020002000200020002000200020003000300b3ece30002000200020002ede70002000300050007000d006d0101ec6200020003ece200020003002f00a3014bede7000200020002000300050053ebe200020025ece3000200020002007100c7ece3000200030005ed6300020003000b0061ece30002000200020002c88fed620002000300030007000b2029ec630002000305d1f0e3000200020002000200020002000200020002000200110097ec620002000701c9ec650002001f01b11271ee630002000200020002038beb670002eb670002ece200020011003d003d0061ec62000200250067ec67000200050005149fed620002000200030089195bed6200020003000700bf079dece200020003000b001f0047)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group35 {n : ℕ} (ha : 28844101921371624914382460065183866980931 ≤ n) (hz : n < 236476009316733873234272668846879593665075) : Ladder.Covered n := by
  exact checked 28844101921371624914382460065183866980931 236476009316733873234272668846879593665075 [
    (49323414285545478603594006711464404322051,8364789557197771225170913418903329639812,40958624728347707378423093292561074682277,[3,8113845870481838088415786016336229750641,16227691740963676176831572032672459501403,24341537611445514265247358049008689252041,32455383481927352353663144065344919002681,40569229352409190442078930081681148753353,48683075222891028530494716098017378504013,49323414285545478603594006711464404322051],590,0xed65000200030017001d002bef6700020002000300050013006100fbebe200020003ebe200020003bd17ec6d00020005002929f3ed6300020002000200070139ebed00020481ece50002000b000b00df0269ed62000200050005000df06300020002000200020002000200020002000200020002101fed6600020002000300050043ec67000203733ff1ed6200020002035b07570fbbeeea00020002000200020002000300030003ed6300020002000d0013003b003beee5000200020003003d004304e118b3ece2000200020003002505dbec620002003d004fed620002000d001300e90281ec620002003d0191ed6a0002000200030005001f0b8dee6300020002000200070025006bed6200020002000300050011062feee6000200020003000700110125ece300020003000b001d0773ece30002000300030005ec650002000b002f003bece20002000301510175551bef62000200020003000300030013003bede30002000200020002000200051105ece300020003000701cfeef10002000200020003000500170017001d1f51ed620002000200050025089ff065000200020002000200020002000200030003000300291c8b0003ede600020002000200020005ebe500020011ece5000200030003000dec65000200070013ebe2000200350295ed660002000200030005ebe200020003ece30002000300030011ebed00020005ebe700020003ec620002000200033b89ede2000200020003001101e7d6edec6700020005000b03adece2000200070101ebe200020002ecf1000200020003001f00f1ec6500020007ece2000200020007000befe3000200020002000200020002000200020005000502b3ee620002000200030003000d03b3eeea000200020002000200020003000300890097ece30002000300030089ece30002000300030011014befed000200020002000300050007001f00a7ebe500020003ed62000200020005000b00fb092fee6b00020002000200020002000311f513ffee670002000300030003000300030005ec62000200020007ec620002000300bfece200020002000301fd1a17eee30002000200020005000b000dee65000200020002000200020003000d0f4fece500020003000b006bed6b000200020002000500350089ece200020005002b003bece30002000200070011ec67000200050007ee6e0002000200020003000300b50101edea0002000200020002000200030821ee6300020002000200251541ed620002000300030003000700f1ec62000200020005ec6d0002003b0043011bebe200020025ece30002000200020017ed62000200030007001d0305ede50002000200020003000b0017ec6b0002000506df11a1ece2000200024831ede2000200020005000b000b0025ec67000200050007042debe500020007ece300020002000201d3ede300020003000300070335c013ece3000200030005003debe300020003ece2000200020013001f37c9ed62000200050005000df06300020002000200020002000200020002000200020002101fed6600020002000300050043ec67000203733ff1ed6200020002035b07570fbbeeea00020002000200020002000300030003ed6300020002000d0013003b003b),
    (70039248285474579617103489530279436289391,11878001171220835139742697054842713075088,58161247114253744477360792475436723214363,[3,11521661136084210085550416143197431682839,23043322272168420171100832286394863365701,34564983408252630256651248429592295048831,46086644544336840342201664572789726731749,57608305680421050427752080715987158414723,69129966816505260513302496859184590097561,70039248285474579617103489530279436289391],527,0xece20002000300033a15eeeb00020002000200030007003be837ece20002000200030043ede200020002000300130013006100c7ee63000200030003006500a700ef0eef5d05ed6e00020005000d00130a8bece500020025ece300020002000b055d3bb9ec63000200020007ee730002000200020002000300070011da0bec6b000200fb86efece3000200030007002f01f7ed6500020002000200020003ebe200020002ed63000200030003001febe200023c0dec620002000200b5ed6500020002000200030003ec620002000300052777ede50002000b003b0a6f90179319eee2000200030003000300030003000500050017ed6200020002000700efede3000200030005001d1d23abbbec620002000202e3036dec6200022bf3ebe50002009d125fed650002000200020003006dec6d00020005004900dfec6600020007000bef6500020002000200020002000200030007032bebe200020002ee650002000300030047eb620002ed6300020002000200050007050bec6d0002003500670259ec62000200020003ec62000200020013890bf0ef0002000200020002000200020002000200020003000300037e2f0003ee66000200030007000b001d003d10c1ece200020002013dece700020003000500430137ede700020005000b01cf023bed62000200020003000300b5013dece20002000200070013ee6500020003000300030003000300030059ede2000200020003000300050005ed630002000200020002ec6200020005ece2000200070007000b0043ece500020007008b11151e13ede3000200020002001700b301cfec650002000b05cfec62000200070059d483ec6b00020005ebe7000202090c07ece200020002001d1eefed6b00020002000200020003ece200020005010105e7ede3000200030003002f0059ebeb0002000574a7ed6600020003000300f100fb0101ed62000200020003000b0053ed620002006500890283ed6200020002000300070007eb650002ebe50002006bece20002000200030013ed630002000200020002000b062fece50002000b0371ece2000200030003001f033bece300020002001f004300c7ece20002000700070017ece5000200030003ece200020007000b000bece200020007000b02771a17ede600020002000200050005ed71000200020002000200037027ec62000200891609eee500020002000200030003000300030013ec65000200030003356feee300020002000200050007315debe5000200115707ec620002003b0067edeb00020002000200020003001d3367eefa0002000200020002000300070295493dece2000200020003000bece2000200020017001d004fed6e00020005000d00130a8bece500020025ece300020002000b055d3bb9ec63000200020007ee730002000200020002000300070011da0bec6b000200fb86efece3000200030007002f01f7),
    (99455732565373903056286955132996783735447,16866761663133585898434629817876662693160,82588970902240317157852325315120121042611,[3,16360758813239578321481590923340362812369,32721517626479156642963181846680725624787,49082276439718734964444772770021088437321,65443035252958313285926363693361451249697,81803794066197891607407954616701814062077,98164552879437469928889545540042176874503,99455732565373903056286955132996783735447],535,0xed62000200030053ede60002000200020002000500130065ed6200020003000b00a3017fed6700020002000200030003ece200020003000301c90251ece2000200030025ec6200020007000717d5ec62000200023f3bec6200020002004f014bebe50002ed63000200030007007116ed2a6bece2000200020007007fee62000200030003001701390f29ec6200020002000bec650002000b0017089fec620002002b020ba27dee670002000200020003000beb650002ec660002000500072803ede3000200020002000200070053ece20002000d00b50101ed6700020002000200030005020bee62000200020003000300051bbfa5cbed67000200020002000301e7024bed62000200020095ebe20002002504c1ece200020002000d0011017fed62000200020005001f015debe500020007ece30002000200020013efe200020005000500050007000b002b0061006d276bece6000200020003000508c3ecea000200052173e3c5ebe500020003ede6000200030003ede300020002000200020005001700e5ed630002000200020002000d4255ede700020002000200030005000b15c5ec650002001106f7eded00020002000200030003000502810003eee3000200020002000200290071ec620002000200032bebed6200020002000300030003d015ed660002000200030005000dec670002000500e3ed63000200020002000b00e5ece3000200030053ec6700020007006d0071ef63000200020002000200020002000200050005001deb620002eee30002000200020007000704cdede3000200020002000200050013ebe2000200ad1591ed6200020003000700250d3f586febe2000202c5ef63000200020002000200020013001f0049006d01cdede7000200020002000300050013ed620002000200030003000bed62000200020007ef63000200020002000200020002001d001f002503fbed6300020003000300050005ede600020003000300050011001d01f3ed6700020005001300f10239ebe200020002ed65000200020002000200034625efe5000200020002000200020003017505bfec6200020002002b023bec6200020007000bdc75ee63000200030003000300050007ed6b0002000200020003000702b3ebe500024f2debe20002042dece2000200020005002b0059ece2000200021025ee630002000200020002000200250757ec620002000502c5a5a9ec6200020003103deced0002002501c9ec6300020003003b0bb7ece3000200020053008b00b3ed6b00020003000b000d01d3eee2000200020013001301a5903bece20002000200030005047fece50002000200030003ede300020002000200020007000bebe500020071025fed62000200050011009700b31615ebe50002ed63000200030007007116ed2a6bece2000200020007007fee62000200030003001701390f29ec6200020002000bec650002000b0017089fec620002002b020ba27d),
    (141227140242830942339927476288855404092147,23950801561649691975777174341384837992428,117276338681181250364150301947470566100097,[3,23232277514800201216503859111143292852703,46464555029600402433007718222286585705449,69696832544400603649511577333429878558423,92929110059200804866015436444573171411117,116161387574001006082519295555716464263921,139393665088801207299023154666859757116957,141227140242830942339927476288855404092147],573,0xede300020003000dec6200020005001f2e33ec6200020003003dec63000200030065013dedf600020002000300050007000def6700020002000200020002000200020003000513d9ed62000200020005002b006dece200020007000d000ded6b000200050005000b0017002fed62000200650287ed67000200020002000200035da3ec63000200030017eb650002ec650002000b003500a7ede20002000200ad0d551d9fece5000200020003000d025feb620002f0e30002000200020002000200020002000200050005000500070017ede6000200020003001300c5eeed0002000200020002000200050007000b02e7efeb000200020002000200020002000200030007000dede50002000700170067009544c9eded00020002000200030003001dec650002002b2acde045ed6300020002000200b5ece30002000200022443ebe200020257ece30002000300050007033bed6200020003001703d7ede30002000200020002001300b5ed62000200020003000d000d0025ee6300020003000300030005000b002fee67000200020002000200020003001d001df06300020002000200020002000200020017001dee67000200020002000300030003000300efece50002006501c1023303f1ece60002000200030005eee20002000200030007000b0013001303a1ec620002006701a3ece6000200020003000704fd0003eb650002ede700020005000500d3ec6200020005002b017bec620002000500052231ede200020002004700ef048b61cdece3000200030005546debe2000200a78ce3ed6300020002000200170185ec6500020469ec63000200030003ec67000200030aa912d1ede30002000200020002000bece50002001d0029009d047fedf1000200020002000300030005ed67000200030005000700c5ece200020003001300130053ebe50002000bf0ed000200020002000200020003000300030005000500110a7beee3000200020002000200ad01991345191bede50002000200020002000bec620002000200170653ede3000200030003000300030a931e71ee65000200020003002998b9ece2000200020005000502d7ed63000200020002000701a3ece3000200030007001d0a57edea00020002000300050005ebe2000200024555ebe200021655ece20002000200030003ede300020002000200020002001f0065eee300020002000200020005000dec650002001f107bebeb0002006706c5ec630002000300a7ed6200020002003500a300c50883ed630002000300070007000beeef000200020002000200020003000b06c5351dede20002000200030067ed620002000200030035005300bfed62000200030005000502abee6500020002000200030007001f0065099bef6200020002000300030003000d002900471bbff067000200020002000200020002000200020002000300030277ed62000200650287ed67000200020002000200035da3ec63000200030017eb650002ec650002000b003500a7ede20002000200ad0d551d9fece5000200020003000d025feb620002f0e30002000200020002000200020002000200050005000500070017),
    (200542539144819938122697016330174654411431,34010138217542562605603587564766477788008,166532400927277375517093428765408176623513,[3,32989834071016285727435479937823483454433,65979668142032571454870959875646966908833,98969502213048857182306439813470450363297,131959336284065142909741919751293933817879,164949170355081428637177399689117417272279,197939004426097714364612879626940900726653,200542539144819938122697016330174654411431],545,0xece3000200030003ebf1000208f554b3ed650002000d000d032904e1ed620002000300033307ec6300020003001d5747ede7000200020002000200030017ebe200020013ebe500020029ebe50002000343ebeceb000200050097ee6300020002000200020002000200020257efe3000200020002000200020005000d02d72bfded620002000200050017003500bfec6200020003ec620002000200c51d99ed66000200030003000700a77133eff3000200020002000300070007000d00110011ede300020002000200020007ec620002000500070493ece30002000200020005ece300020003000700430061ed6200020013004322b7ec63000200030003e0d5ec6300020002000dec660002000300650265ed620002000205adece5000200030013002b1f39ec65000200020003eced00020005003d007101bbed620002000200030003000deb620002ee630002000200020002000204ff8461ebe7000201fdee62000200030003000300030005000501c1ee63000200020002000b003500b3ede5000200020002000200030003ed62000200020003000300171609ede30002000300030005000d0e3beee600020002000200020005000d00470047ed6200020002000700ef1039ebe200020002ec6600020002000326dd0003ee6300020002000200020002020bed620002001d00250029139d40b1ed63000200030003000501a5ed6200020017003534ffed62000200020007000b000d0071ece200020002000300051eeff0670002000200020002000200030017001d02bd14b1ee63000200030005000b000d000d0017006dec650002ee6b00020002000200020003004700670185ec620002001100130097ece200020002000305ad10b1eeea000200020002000200020003020bed620002001d00250029139d40b1ed63000200030003000501a5ed6200020017003534ffed62000200020007000b000d0071ece200020002000300051eefed670002000700076dcded630002000200020007003bec630002000300aded63000200030007000d0047ece200020002000300a30223ec65000200290b5debe20002a553ed63000200030003000300491087ec6f00020003ef67000200020002000300030005004301dfb9a1ede50002000200020002000300250047eee3000200020002000200070175ec6200020002000d04ffece20002000200030011018dede3000200020002000d0053005908f9eef700020002000300130089ebe200020002ed660002000200030007000b013deb620002ebe200020002ed6200020002000300130017002bece30002000300030005ebe200020071eded00020002000200020003003b7105ec65000200070007ec620002001d033bebe5000200b3042deceb000200050097ee6300020002000200020002000200020257efe3000200020002000200020005000d02d72bfded620002000200050017003500bfec6200020003ec620002000200c51d99ed66000200030003000700a77133),
    (284770405585644312134229763188847973455961,48294396268910438899957094341968379790886,236476009316733873234272668846879593665143,[3,46845564380843125732958381511709328397167,93691128761686251465916763023418656794391,140536693142529377198875144535127985191649,187382257523372502931833526046837313588823,234227821904215628664791907558546641986213,281073386285058754397750289070255970383397,284770405585644312134229763188847973455961],570,0xed67000200020003000dec620002000300030f31ef650002000200020002000300611bef26f5ed62000200030003002b00c107f7ece60002000300030003ece200020002003505c9ede30002000300050005000700070815eee30002000200020005006d00e9ede500020002000200030003000d006bed6300020003000700350119ec650002000300031625ed62000200020005001f2ae3ed62000200030003006700c7ed660002000200030007006d0773eee3000200030003002b0a632e07671fece6000200020003061feeed00020002000200030003000300030013001fed6500020002000200031db3ebe500025e1bede300020002000200020005000b1f4beb650002ebe50002ec63000200030005ebe30002000380e1ed620002000200051357ec6f00020003000b0607ed6700020007000dece200020003000d0017006192aded670002000b001300650c951cb7ece3000200030071ebe300020003ec6700020005001102cfece2000200030007ed63000200020002000200253541ee630002000200020002000200020002ec6200020005ed6200020002000300030005c091edff00020002000200030013ed66000200020003000300070577ece5000200020002000735990003ec6500020011ece700020011001102a1ebe20002006bec6600020003000331f7eee6000200020002000200050007000d0295ebe20002ed63000200020002000500430133edf3000200020002000301cf0313ebe300020003ece2000200020005002900d3efe3000200030005000b00130017003d0047006bec6d0002000300110905ec6200020002671fec62000200bfed6300020002000200050017024beb620002ed6600020002000200020005ec6b0002000d0029ebe300020003ec630002000200028261f0f50002000200020002000200030003001d005371d1edea0002000200020002000300030347ede60002000300030005000b004f20ffece300020003002fede3000200020002000200020002ede500020002000200020003001102efebe5000200679575ed65000200030003120defe50002000200020003000300030007000d000d0191ed62000200020003000b000ded650002000200030003000b06d3ed6300020003004f0427ec620002000200077d59ec65000200020003ece200020002000300079e87eee20002000200030003001f01a5ec67000200030005ebe2000200036f9bef660002000200020002000200020002001100110347ece50002000200020003ece60002000300110059ece200020002001356d5ece20002000200d302594159ec62000200020029ef6300020002000200020002000700610065eb620002ede30002000200020002000202bd1da7ece200020013ebe7000201010223ece3000200020002000b3d03ede30002000200020002000b0035ed63000200030003002b002b01f7eee30002000200020005006d00e9ede500020002000200030003000d006bed6300020003000700350119ec650002000300031625ed62000200020005001f2ae3ed62000200030003006700c7ed660002000200030007006d0773)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group36 {n : ℕ} (ha : 236476009316733873234272668846879593665075 ≤ n) (hz : n < 476830225186262181989587409462848002168107) : Ladder.Covered n := by
  exact checked 236476009316733873234272668846879593665075 476830225186262181989587409462848002168107 [
    (404373975931614923230606263728164102192487,68578042701852823237939073965595085137664,335795933229762099992667189762569017054879,[3,66520701420797238540800901746627232583547,133041402841594477081601803493254465167373,199562104262391715622402705239881697750961,266082805683188954163203606986508930334529,332603507103986192704004508733136162918063,399124208524783431244805410479763395501673,404373975931614923230606263728164102192487],595,0xec6500020003ebe200020002ed620002000200030007000b059fed65000200030003002f0035ee660002000200030007003501bbed66000200030005000500050071ebe2000202f5ee6300020002000200070013003bebe200020002a74dee63000200020002000200020005000b003bec65000200170017ec620002003501c9efe50002000200030003000300030003000b0025e01dee660002000200030005000b0029ee6d00020002000200030005000700130185ece20002000700351459ed6d0002000300050005002b0053f18b0002000200020003000300030007000b001d001f0025003505f3ec620002003bece700020005000d0053ebe5000200072c09ede3000200020002000200020002ef6d00020002000200020003000300030c1157135c77ee6200020002000d0049015d0829ee650002000200020003000d003500a31565ece20002000300050679ed6200020003000300050035ece300020002000202ddece30002000200022635ec6200020005000b033beef300020003000300110013001300e3ece2000200030005005900a7ede300020003000d0011006d011bed6200020003000700352e39eee6000200020002000200020005000709ebed6200020003000300030003ec6200020002000708710003ede20002001f017f0593ec62000200020007ed6a00020002000200030013ef6d0002000200020002000200020005000500070007efeb0002000200020002000200030003000300050151ece20002000200070049008bec6e00020003edf100020002000200020003000501e7ec650002000d00430f29ede20002000200030003000302b3ec62000207574357ede30002000200020002000200a3ebe20002ebe20002001d5281ece200020003001deb650002ebe200020005ee6200020002000300030005000500070013ece2000200020003010ded62000200020005000b001d00fbede3000200020002000200055b3dece2000200030005ed6300020003001102831849ece200020003000300250511ed6600020002000300130241ed6600020003000300030029ede60002000200030013003500656f11f0e7000200020002000200020002000300030003000bec620002000700070329ece20002000200050097ed6300020002000200070007028deee3000200030003000300070007259fa061ec620002000201f7ece2000200050007000dec6200020003001f0281ec650002001deded0002000200020003000300110557eee3000200030005000d0071013dec6500020003028d0313ede30002000200020002001d0043006bedea00020002000200020003001fede2000200020003000300170025ed660002000200020005000d03f1ed6500020002000200030b93ed630002000200050823ede20002000200030003000500070043ece500020007018501bbebe20002ecea00020002000200031b47ee6300020002000200020017007f22dbebe200020002ee65000200020002000200030007000701f7ec65000200170017ec620002003501c9efe50002000200030003000300030003000b0025e01dee660002000200030005000b0029ee6d00020002000200030005000700130185ece20002000700351459ed6d0002000300050005002b0053),
    (574211045822893190987460894493993018138877,97380820636631008997873485031145015970770,476830225186262181989587409462848002168179,[3,94459396017532078727937280480210665491651,188918792035064157455874560960421330983327,283378188052596236183811841440631996475021,377837584070128314911749121920842661966691,472296980087660393639686402401053327458537,566756376105192472367623682881263992950213,574211045822893190987460894493993018138877],600,0xece70002000200020003eee200020002000d00130c731229ed62000200020003000300038c0bede300020002000200070007000bece20002000300070011121dec62000200020003ebf100020005ebe200020003ec6a0002000502d7ed660002000300050007002502d7ec6200020002ec6200020002003bece3000200020002000bece3000200030025002f6943ed620002000500050005002bed6b0002000300071c8be1b5ed62000200030003009d0101ee6700020002000200020003000501190a49eee3000200030003000b003b00470e5d19cfebe600020005ed67000200020003000dec62000200020003ebe20002009d02a5ece20002000200070a1fede300020002000200020002eb620002ece2000200020007000709fdec63000200030233038fec62000202510ddbed6300020003000500070011eff6000200020002000300050007003b003d0133ece3000200020002000bece200020002000302efec630002000300590071ec62000200037169ece200020003001300430287ebe20002ec62000200020003f0e300020002000200020002000200020002000200020002000200a3ede200020002000500050be90f7fedee00020002000200030003ece600020002000300051915ee7a00020002000200020003000bebe50002000b1a11ed6300020002000200020002ece20002000200050007ebe5000201b70b5d0003ed6200020005000500a3ece20002000200030003a223ece500020007017fed620002000200030029003d003ded6d0002000300050005dc3fede3000200020002000d08410eb1ee670002000200020002000300030005009debe50002ede3000200030003000500650e1dede3000200020002000200350b117295ede2000200020007001f00614f63ece2000200020003006dec6200020005001dede30002000200020005001d00970167eee3000200020005000b00970a636c7debe2000200dfec65000203f1047f0859ef630002000300030003000300050017024b876bee6500020002000200020002000b00110017ed6200020005000dee65000200020002000200030003000301a5ed6200020002000300050025ec63000200020002ede2000200020005000700130017ece200020003000d0011002fede6000200020003000300050005ee7100020002000200020003189beb620002ece2000200020005000d04cdee6b0002000200020005000500050017003bee65000200020002000300030007ed6d000200020002000300250083eee200020003000300050007000d0083356fece300020003000315d7ed62000200020003003b156bebe20002ece30002000200020002ec6200020003001f0209ed670002000200020002000324dfee65000200020003002543e7eee30002000200020002000200020002000b84afed6300020002000200020002ebe200020002ed65000200020002000200039521ed650002000200020003ece200020003000d00ef3191ed6200020002000300050005ebe50002000bec6300020003000b0a57ec6200020002ec6200020002003bece3000200020002000bece3000200030025002f6943ed620002000500050005002bed6b0002000300071c8be1b5ed62000200030003009d0101ee6700020002000200020003000501190a49)] (by decide +kernel) ha hz

set_option maxHeartbeats 2200000 in
theorem cover {n : ℕ} (ha : 301705526 ≤ n) (hb : n ≤ 2^138) :
    Ladder.Covered n := by
  by_cases h0 : n < 2473273439
  · exact group0 (by omega) h0
  by_cases h1 : n < 20275398167
  · exact group1 (by omega) h1
  by_cases h2 : n < 166224785219
  · exact group2 (by omega) h2
  by_cases h3 : n < 1362777872843
  · exact group3 (by omega) h3
  by_cases h4 : n < 11172620720351
  · exact group4 (by omega) h4
  by_cases h5 : n < 91597812636599
  · exact group5 (by omega) h5
  by_cases h6 : n < 750957165456431
  · exact group6 (by omega) h6
  by_cases h7 : n < 6156660865753403
  · exact group7 (by omega) h7
  by_cases h8 : n < 50474880304776791
  · exact group8 (by omega) h8
  by_cases h9 : n < 413814175855245587
  · exact group9 (by omega) h9
  by_cases h10 : n < 3392621658719974631
  · exact group10 (by omega) h10
  by_cases h11 : n < 27814131053968767935
  · exact group11 (by omega) h11
  by_cases h12 : n < 228031877441855188919
  · exact group12 (by omega) h12
  by_cases h13 : n < 1869500687573767695959
  · exact group13 (by omega) h13
  by_cases h14 : n < 15326948407597052655743
  · exact group14 (by omega) h14
  by_cases h15 : n < 125656732329964838480963
  · exact group15 (by omega) h15
  by_cases h16 : n < 1030186437635430087727127
  · exact group16 (by omega) h16
  by_cases h17 : n < 8445899209770377833179647
  · exact group17 (by omega) h17
  by_cases h18 : n < 69243013551343035965879051
  · exact group18 (by omega) h18
  by_cases h19 : n < 567683180510252378730225779
  · exact group19 (by omega) h19
  by_cases h20 : n < 4654104102434535895366031075
  · exact group20 (by omega) h20
  by_cases h21 : n < 38156291642864314592683641347
  · exact group21 (by omega) h21
  by_cases h22 : n < 312821234740697486912018153999
  · exact group22 (by omega) h22
  by_cases h23 : n < 2564639295155272760767978621643
  · exact group23 (by omega) h23
  by_cases h24 : n < 21025985399318000667812663685551
  · exact group24 (by omega) h24
  by_cases h25 : n < 172379820759771932500023530315435
  · exact group25 (by omega) h25
  by_cases h26 : n < 1413241854820983967261430962822103
  · exact group26 (by omega) h26
  by_cases h27 : n < 11586347702502957365425809523916423
  · exact group27 (by omega) h27
  by_cases h28 : n < 94989723539075512374605078147293403
  · exact group28 (by omega) h28
  by_cases h29 : n < 778765475515703684674909402757128259
  · exact group29 (by omega) h29
  by_cases h30 : n < 6384645025371789817661552068841060747
  · exact group30 (by omega) h30
  by_cases h31 : n < 52343989791035297550488424979232168447
  · exact group31 (by omega) h31
  by_cases h32 : n < 429137917042531012912018116611703330179
  · exact group32 (by omega) h32
  by_cases h33 : n < 3518252096922545112734543214787334331899
  · exact group33 (by omega) h33
  by_cases h34 : n < 28844101921371624914382460065183866980931
  · exact group34 (by omega) h34
  by_cases h35 : n < 236476009316733873234272668846879593665075
  · exact group35 (by omega) h35
  exact group36 (by omega) (by omega)

end BigRungs

namespace Strips

theorem extended {n : ℕ} (lo : 301705526 ≤ n) (hi : n ≤ 2^138) :
    Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply step (BigRungs.cover lo hi)
    intro m hm h
    rcases lt_or_ge m 301705526 with hlt|hge
    · exact interval h hlt
    · exact ih m hm hge (by omega)

end Strips
end

section
namespace WalkCover
open Finset

/-- Primes usable also in a subsequent interval. We reserve the possibility of
moving forward a little within any one of a bounded collection of classes. -/
def Fresh (n q : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 8*(Nat.log 2 n+2) →
    ∃ z : ℕ, z.Prime ∧ q < z ∧ z ≤ q+n/100 ∧ z % (8*d) = q % (8*d)

def margin (n : ℕ) : ℕ := 64*(Nat.log 2 n+2)

def Edge (n x y : ℕ) : Prop :=
  x%2 ≠ y%2 ∧ (x+y).Prime ∧
    (n ≤ x+margin n ∨ n ≤ y+margin n → Fresh n (x+y))

theorem edge_rev {n x y : ℕ} (h : Edge n x y) : Edge n y x :=
  ⟨Ne.symm h.1, add_comm x y ▸ h.2.1, by rw [add_comm y x]; exact fun h' => h.2.2 h'.symm⟩

theorem edge_ordinary {n x y : ℕ} 
    (h : 2 < x+y) (hp : (x+y).Prime)
    (hgood : n ≤ x+margin n ∨ n ≤ y+margin n → Fresh n (x+y)) : Edge n x y := by
  have ho := hp.eq_two_or_odd
  exact ⟨by omega, hp, hgood⟩

theorem pow_bound_log (t : ℕ) (ht : 136 ≤ t) :
    2^69*t^9 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have h₂ : 16*(t+1) ≤ 17*t := by omega
    have h₃ : (t+1)^9 ≤ 2*t^9 := by
      have h := Nat.pow_le_pow_left h₂ 9
      rw [mul_pow, mul_pow] at h
      norm_num at h
      omega
    rw [pow_succ]
    calc
      2^69*(t+1)^9 ≤ 2^69*(2*t^9) := Nat.mul_le_mul_left _ h₃
      _ = 2^69*t^9*2 := by ring
      _ ≤ 2^t * 2 := Nat.mul_le_mul_right _ ih

theorem big_log {n : ℕ} (hn : 2^136 ≤ n) :
    136 ≤ Nat.log 2 n ∧ 2^69*(Nat.log 2 n)^9 ≤ n := by
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact ⟨ht, (pow_bound_log _ ht).trans (Nat.pow_log_le_self 2 (by omega))⟩

theorem low_width {n : ℕ} (hn : 2^136 ≤ n) :
    10000 * margin n ≤ n := by
  obtain ⟨ha,hb⟩ := big_log hn
  have h' : (Nat.log 2 n)^1 ≤ (Nat.log 2 n)^9 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at h'
  unfold margin
  omega

end WalkCover
end

section
/-! Chebyshev's explicit bounds `0.92 n ≤ θ(n) ≤ 1.11 n` for `n ≥ 10^18`.
The argument is P. L. Chebyshev's (1852), with `n! ⌊n/30⌋! / (⌊n/2⌋! ⌊n/3⌋! ⌊n/5⌋!)`.
The declarations from `chebT` to `psi_le_cheb` are reused, with only `private` removed, from the
proof by @bigdegenenergy listed below, which took the argument from the earlier proof of
`Constant7a.c7a_le_42` by @Minimisthupper. The passage from `ψ` to `θ` is Mathlib's
`Chebyshev.psi_sub_theta_le`. The final section is new. -/

namespace PrimeGrowth
section ChebyshevReuse
open Real Finset MeasureTheory intervalIntegral
open scoped Nat Topology

-- Credit: @Minimisthupper (earlier version, names shortened)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/proofs/Constant7a.c7a_le_42.lean (via LTS Wiki)
-- Credit: @bigdegenenergy (version copied here)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3208db1aa0e81845e3a4acba058829d07fe11c3/proofs/Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.lean#L16-L547 (via LTS Wiki)
noncomputable def chebT (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log k

lemma chebT_eq_sum_psi (x : ℝ) :
    chebT x = ∑ m ∈ Icc 1 ⌊x⌋₊, Chebyshev.psi (x / m) := by
  unfold chebT
  have h1 : ∀ k ∈ Icc 1 ⌊x⌋₊,
      Real.log (k : ℝ) = ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d :=
    fun k _ => (ArithmeticFunction.vonMangoldt_sum).symm
  rw [sum_congr rfl h1]
  have hswap :
      ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d =
      ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 (⌊x⌋₊ / m), ArithmeticFunction.vonMangoldt d := by
    rw [sum_sigma' (Icc 1 ⌊x⌋₊) (fun k => k.divisors)
          (fun _ d => ArithmeticFunction.vonMangoldt d),
        sum_sigma' (Icc 1 ⌊x⌋₊) (fun m => Icc 1 (⌊x⌋₊ / m))
          (fun _ d => ArithmeticFunction.vonMangoldt d)]
    refine sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkx⟩, hdk, hk0⟩ := hp
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hqpos : 1 ≤ k / d :=
        (Nat.le_div_iff_mul_le hdpos).2 (by simpa using Nat.le_of_dvd (by omega) hdk)
      have hqx : k / d ≤ ⌊x⌋₊ := (Nat.div_le_self k d).trans hkx
      refine ⟨⟨hqpos, hqx⟩, hdpos, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
      omega
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ h
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨hq, hd⟩ := h
      subst hd
      have hk1 : k₁ = d₁ * (k₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
      have hk2 : k₂ = d₁ * (k₂ / d₁) := (Nat.mul_div_cancel' hp₂.2.1).symm
      ext
      · rw [hk1, hk2, hq]
      · rfl
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors, exists_prop] at hp ⊢
      obtain ⟨⟨hm1, _⟩, ⟨hd1, hdm⟩⟩ := hp
      refine ⟨⟨m * d, d⟩, ⟨⟨?_, ?_⟩, dvd_mul_left d m, ?_⟩, ?_⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact (Nat.le_div_iff_mul_le (by omega)).1 hdm |> fun h => by simpa [Nat.mul_comm] using h
      · exact Nat.mul_ne_zero (by omega) (by omega)
      · simp [Nat.mul_div_cancel _ (show 0 < d by omega)]
    · intro p _; rfl
  rw [hswap]
  refine sum_congr rfl fun m hm => ?_
  rw [Chebyshev.psi, Nat.floor_div_natCast]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_Icc, mem_Ioc]
  omega

lemma integral_log_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, Real.log t = (b * Real.log b - b) - (a * Real.log a - a) := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u => u * Real.log u - u) (Real.log t) t := by
    intro t ht
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h1 := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log htpos.ne')
    have h2 := h1.fun_sub (hasDerivAt_id' t)
    refine h2.congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ htpos.ne', add_sub_cancel_right]
  have hint : IntervalIntegrable Real.log volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact (Real.continuousAt_log htpos.ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma sum_log_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ ∑ k ∈ Icc 1 n, Real.log k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    have hstep := ih hn1
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hlog : ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - (n + 1 : ℕ) -
        ((n : ℝ) * Real.log n - n) ≤ Real.log (n + 1 : ℕ) := by
      have hpos1 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hpos2 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 (by omega)
      rw [← integral_log_eq (n : ℝ) ((n + 1 : ℕ) : ℝ) hpos1 hpos2]
      calc ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.log t
          ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.log ((n + 1 : ℕ) : ℝ) := by
            refine intervalIntegral.integral_mono_on (by push_cast; linarith) ?_
              intervalIntegrable_const ?_
            · refine ContinuousOn.intervalIntegrable fun t ht =>
                (Real.continuousAt_log (by
                  rcases Set.mem_uIcc.1 ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).continuousWithinAt
            · intro t ht
              exact Real.log_le_log (by linarith [ht.1]) ht.2
        _ = Real.log ((n + 1 : ℕ) : ℝ) := by simp
    linarith

lemma sum_log_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, Real.log k ≤ (n : ℝ) * Real.log n - n + Real.log (n + 1) + 1 := by
  have h1 : ∑ k ∈ Icc 1 n, Real.log k ≤
      ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - (n + 1 : ℕ) + 1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.reduceAdd, Icc_self, sum_singleton, Nat.cast_one, Real.log_one,
          Nat.cast_ofNat]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at this
        linarith
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hstep := ih hn1
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤
          ((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ) - (n + 2 : ℕ) -
          (((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) - (n + 1 : ℕ)) := by
        have hpos1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        rw [← integral_log_eq ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) hpos1 hpos2]
        calc Real.log ((n + 1 : ℕ) : ℝ)
            = ∫ _ in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), Real.log ((n + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              push_cast
              ring
          _ ≤ ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), Real.log t := by
              refine intervalIntegral.integral_mono_on (by push_cast; linarith)
                intervalIntegrable_const ?_ ?_
              · refine ContinuousOn.intervalIntegrable fun t ht =>
                  (Real.continuousAt_log (by
                    rcases Set.mem_uIcc.1 ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).continuousWithinAt
              · intro t ht
                exact Real.log_le_log hpos1 ht.1
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      linarith
  have h2 : (n : ℝ) * (Real.log (n + 1) - Real.log n) ≤ 1 := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [← Real.log_div (by positivity) hnpos.ne']
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    calc (n : ℝ) * Real.log (((n : ℝ) + 1) / n)
        ≤ (n : ℝ) * (((n : ℝ) + 1) / n - 1) := mul_le_mul_of_nonneg_left hle hnpos.le
      _ = 1 := by field_simp [hnpos.ne']; ring
  push_cast at h1
  linarith

lemma abs_chebT_sub_le (x : ℝ) (hx : 0 ≤ x) :
    |chebT x - (x * Real.log x - x)| ≤ Real.log (x + 1) + 1 := by
  by_cases hx1 : x < 1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx1
    have hT : chebT x = 0 := by simp [chebT, hfl]
    rw [hT, zero_sub, abs_neg]
    have hnonpos : x * Real.log x - x ≤ 0 := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx hx1.le
      nlinarith
    have hge : -1 ≤ x * Real.log x - x := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp
      have hlog : Real.log x ≥ 1 - 1 / x := by
        have := Real.log_le_sub_one_of_pos (show 0 < x⁻¹ by positivity)
        rw [Real.log_inv] at this
        linarith [show x⁻¹ = 1 / x by rw [one_div]]
      have hmul : x * (1 - 1 / x) ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_left hlog hx
      have hsimp : x * (1 - 1 / x) = x - 1 := by field_simp [hxpos.ne']
      linarith
    have hlog1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · push Not at hx1
    set n := ⌊x⌋₊
    have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).2 hx1
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
    have hxlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hmono : (n : ℝ) * Real.log n - n ≤ x * Real.log x - x := by
      have h := integral_log_eq (n : ℝ) x hnpos (by linarith)
      have hnn : 0 ≤ ∫ t in (n : ℝ)..x, Real.log t :=
        intervalIntegral.integral_nonneg hnx fun t ht => Real.log_nonneg (by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
          linarith [ht.1])
      linarith
    have hdiff : (x * Real.log x - x) - ((n : ℝ) * Real.log n - n) ≤ Real.log (x + 1) := by
      have h := integral_log_eq (n : ℝ) x hnpos (by linarith)
      rw [← h]
      calc ∫ t in (n : ℝ)..x, Real.log t
          ≤ ∫ _ in (n : ℝ)..x, Real.log (x + 1) := by
            refine intervalIntegral.integral_mono_on hnx ?_ intervalIntegrable_const ?_
            · refine ContinuousOn.intervalIntegrable fun t ht =>
                (Real.continuousAt_log (by
                  rcases Set.mem_uIcc.1 ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).continuousWithinAt
            · intro t ht
              exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
        _ = (x - n) * Real.log (x + 1) := by simp
        _ ≤ 1 * Real.log (x + 1) := by
            gcongr
            · exact Real.log_nonneg (by linarith)
            · linarith
        _ = Real.log (x + 1) := one_mul _
    have hlo := sum_log_ge n hn1
    have hhi := sum_log_le n hn1
    have hlogn : Real.log ((n : ℝ) + 1) ≤ Real.log (x + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    unfold chebT
    rw [abs_le]
    constructor <;> linarith

noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

noncomputable def chebE (x : ℝ) : ℝ :=
  chebT x - chebT (x / 2) - chebT (x / 3) - chebT (x / 5) + chebT (x / 30)

lemma abs_chebE_sub_le (x : ℝ) (hx : 0 ≤ x) :
    |chebE x - chebA * x| ≤ 5 * (Real.log (x + 1) + 1) := by
  have hmain :
      (x * Real.log x - x) -
      ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) -
      ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 30) * Real.log (x / 30) - x / 30) = chebA * x := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    rw [Real.log_div hxpos.ne' (by norm_num),
        Real.log_div hxpos.ne' (by norm_num),
        Real.log_div hxpos.ne' (by norm_num),
        Real.log_div hxpos.ne' (by norm_num)]
    unfold chebA
    ring
  have h1 := abs_chebT_sub_le x hx
  have h2 := abs_chebT_sub_le (x / 2) (by positivity)
  have h3 := abs_chebT_sub_le (x / 3) (by positivity)
  have h5 := abs_chebT_sub_le (x / 5) (by positivity)
  have h30 := abs_chebT_sub_le (x / 30) (by positivity)
  have hl2 : Real.log (x / 2 + 1) ≤ Real.log (x + 1) := Real.log_le_log (by positivity) (by linarith)
  have hl3 : Real.log (x / 3 + 1) ≤ Real.log (x + 1) := Real.log_le_log (by positivity) (by linarith)
  have hl5 : Real.log (x / 5 + 1) ≤ Real.log (x + 1) := Real.log_le_log (by positivity) (by linarith)
  have hl30 : Real.log (x / 30 + 1) ≤ Real.log (x + 1) := Real.log_le_log (by positivity) (by linarith)
  rw [abs_le] at h1 h2 h3 h5 h30 ⊢
  unfold chebE
  constructor <;> linarith

def chebCoeff (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

def chebPartSum (k : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 k, chebCoeff m

lemma chebCoeff_add_30 (m : ℕ) : chebCoeff (m + 30) = chebCoeff m := by
  unfold chebCoeff
  have h2 : (2 ∣ m + 30) ↔ (2 ∣ m) := by omega
  have h3 : (3 ∣ m + 30) ↔ (3 ∣ m) := by omega
  have h5 : (5 ∣ m + 30) ↔ (5 ∣ m) := by omega
  have h30 : (30 ∣ m + 30) ↔ (30 ∣ m) := by omega
  simp [h2, h3, h5, h30]

lemma chebPartSum_30 : chebPartSum 30 = 0 := by decide

lemma chebPartSum_add_30 (k : ℕ) : chebPartSum (k + 30) = chebPartSum k := by
  induction k with
  | zero => exact chebPartSum_30
  | succ k ih =>
    unfold chebPartSum at ih ⊢
    rw [show k + 1 + 30 = (k + 30) + 1 by omega]
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 30 + 1),
        sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, chebCoeff_add_30]

lemma chebPartSum_mod (k : ℕ) : chebPartSum k = chebPartSum (k % 30) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 30
    · rw [Nat.mod_eq_of_lt hk]
    · have hk30 : k = (k - 30) + 30 := by omega
      conv_lhs => rw [hk30]
      rw [chebPartSum_add_30, ih (k - 30) (by omega)]
      congr 1
      omega

lemma chebPartSum_bounds (k : ℕ) : 0 ≤ chebPartSum k ∧ chebPartSum k ≤ 1 := by
  rw [chebPartSum_mod]
  have hlt : k % 30 < 30 := Nat.mod_lt k (by omega)
  have hfin : ∀ r : Fin 30, 0 ≤ chebPartSum r.1 ∧ chebPartSum r.1 ≤ 1 := by decide
  exact hfin ⟨k % 30, hlt⟩

lemma chebE_eq_sum_psi (x : ℝ) (N : ℕ) (hN : ⌊x⌋₊ ≤ N) :
    chebE x = ∑ m ∈ Icc 1 N, (chebCoeff m : ℝ) * Chebyshev.psi (x / m) := by
  have hT_ext (y : ℝ) (M : ℕ) (hM : ⌊y⌋₊ ≤ M) :
      chebT y = ∑ m ∈ Icc 1 M, Chebyshev.psi (y / m) := by
    rw [chebT_eq_sum_psi]
    refine sum_subset (Icc_subset_Icc_right hM) fun m hm hnot => ?_
    simp only [mem_Icc] at hm hnot
    have hgt : ⌊y⌋₊ < m := by omega
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hy : y < m := by
      by_cases hy0 : 0 ≤ y
      · exact (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast hgt)
      · linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm.1]
    have hdiv : y / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast hm.1)).2 hy
    linarith
  have hdiv_sum (d : ℕ) (hd : 1 ≤ d) :
      chebT (x / d) = ∑ m ∈ Icc 1 N, (if d ∣ m then (1 : ℝ) else 0) * Chebyshev.psi (x / m) := by
    have hfl : ⌊x / (d : ℝ)⌋₊ ≤ N / d := by
      rw [Nat.floor_div_natCast]
      exact Nat.div_le_div_right hN
    rw [hT_ext (x / d) (N / d) hfl]
    have hbij :
        ∑ k ∈ Icc 1 (N / d), Chebyshev.psi (x / d / k) =
        ∑ m ∈ (Icc 1 N).filter (d ∣ ·), Chebyshev.psi (x / m) := by
      refine sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_Icc, mem_filter] at hk ⊢
        refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right d k⟩
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hd).1 hk.2
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm
        obtain ⟨⟨hm1, hmN⟩, k, rfl⟩ := hm
        have hk1 : 1 ≤ k := by
          by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
        refine ⟨k, mem_Icc.2 ⟨hk1, (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hmN)⟩, rfl⟩
      · intro k _
        rw [div_div, Nat.cast_mul]
    rw [hbij, sum_filter]
    refine sum_congr rfl fun m _ => by split_ifs <;> simp
  have h2 := hdiv_sum 2 (by omega); norm_num at h2
  have h3 := hdiv_sum 3 (by omega); norm_num at h3
  have h5 := hdiv_sum 5 (by omega); norm_num at h5
  have h30 := hdiv_sum 30 (by omega); norm_num at h30
  unfold chebE
  rw [hT_ext x N hN, h2, h3, h5, h30]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold chebCoeff
  push_cast
  split_ifs <;> ring

lemma sum_by_parts_cheb (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (chebCoeff m : ℝ) * f m =
    (chebPartSum N : ℝ) * f N +
      ∑ m ∈ Icc 1 (N - 1), (chebPartSum m : ℝ) * (f m - f (m + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [chebPartSum, chebCoeff]
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hN0
    have hstep := ih hN1
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), hstep]
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    have hps : (chebPartSum (N + 1) : ℝ) = (chebPartSum N : ℝ) + (chebCoeff (N + 1) : ℝ) := by
      unfold chebPartSum
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      push_cast
      rfl
    rw [hps]
    rw [show Icc 1 N = insert N (Icc 1 (N - 1)) from by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp only [mem_Icc]; omega)]
    ring

lemma chebE_le_psi (x : ℝ) (hx : 0 ≤ x) :
    chebE x ≤ Chebyshev.psi x := by
  let N := max ⌊x⌋₊ 1
  rw [chebE_eq_sum_psi x N (le_max_left _ _),
      sum_by_parts_cheb (fun m => Chebyshev.psi (x / m)) N (le_max_right _ _)]
  have h1 : (chebPartSum N : ℝ) * Chebyshev.psi (x / N) ≤ 1 * Chebyshev.psi (x / N) := by
    have hb : (chebPartSum N : ℝ) ≤ 1 := by exact_mod_cast (chebPartSum_bounds N).2
    exact mul_le_mul_of_nonneg_right hb (Chebyshev.psi_nonneg _)
  have h2 : ∑ m ∈ Icc 1 (N - 1), (chebPartSum m : ℝ) *
      (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Icc 1 (N - 1), 1 * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine sum_le_sum fun m hm => ?_
    have hb : (chebPartSum m : ℝ) ≤ 1 := by exact_mod_cast (chebPartSum_bounds m).2
    have hdiff : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (mem_Icc.1 hm).1
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / m := by
        gcongr; exact_mod_cast Nat.le_succ m
      linarith [Chebyshev.psi_mono hle]
    exact mul_le_mul_of_nonneg_right hb hdiff
  have htele_gen : ∀ M : ℕ, 1 ≤ M →
      Chebyshev.psi (x / M) +
        ∑ m ∈ Icc 1 (M - 1), (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) =
      Chebyshev.psi x := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      have hstep := ih hk1
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      rw [show Icc 1 k = insert k (Icc 1 (k - 1)) from by
        ext j; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp only [mem_Icc]; omega)]
      linarith
  have htele := htele_gen N (le_max_right _ _)
  simp only [one_mul] at h1 h2
  linarith

lemma psi_sub_le_chebE (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤
      chebE x := by
  let N := max ⌊x⌋₊ 10
  rw [chebE_eq_sum_psi x N (le_max_left _ _),
      sum_by_parts_cheb (fun m => Chebyshev.psi (x / m)) N (by omega)]
  have htail1 : 0 ≤ (chebPartSum N : ℝ) * Chebyshev.psi (x / N) := by
    have hb : (0 : ℝ) ≤ chebPartSum N := by exact_mod_cast (chebPartSum_bounds N).1
    exact mul_nonneg hb (Chebyshev.psi_nonneg _)
  have hsub : Icc 1 9 ⊆ Icc 1 (N - 1) := Icc_subset_Icc_right (by omega)
  have htail2 :
      ∑ m ∈ Icc 1 9, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Icc 1 (N - 1), (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hb : (0 : ℝ) ≤ chebPartSum m := by exact_mod_cast (chebPartSum_bounds m).1
    have hdiff : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (mem_Icc.1 hm).1
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / m := by
        gcongr; exact_mod_cast Nat.le_succ m
      linarith [Chebyshev.psi_mono hle]
    exact mul_nonneg hb hdiff
  have h9 :
      ∑ m ∈ Icc 1 9, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) := by
    have hvals :
        chebPartSum 1 = 1 ∧ chebPartSum 2 = 1 ∧ chebPartSum 3 = 1 ∧
        chebPartSum 4 = 1 ∧ chebPartSum 5 = 1 ∧ chebPartSum 6 = 0 ∧
        chebPartSum 7 = 1 ∧ chebPartSum 8 = 1 ∧ chebPartSum 9 = 1 := by decide
    have hIcc : Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [hIcc]
    simp only [sum_insert (show (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ) by decide),
      sum_insert (show (7 : ℕ) ∉ ({8, 9} : Finset ℕ) by decide),
      sum_insert (show (8 : ℕ) ∉ ({9} : Finset ℕ) by decide),
      sum_singleton, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1,
      hvals.2.2.2.2.1, hvals.2.2.2.2.2.1, hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2]
    norm_num
    ring
  linarith

lemma psi_le_cheb (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (90 / 77 : ℝ) * chebA * x + 120 * Real.sqrt x := by
  have hchebA_pos : 0 ≤ chebA := by
    have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
    unfold chebA
    rw [hlog30]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    linarith
  suffices ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ ≤ n →
      Chebyshev.psi y ≤ (90 / 77 : ℝ) * chebA * y + 120 * Real.sqrt y by
    exact this ⌊x⌋₊ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hyn
    by_cases hy2 : y < 2
    · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
      positivity
    push Not at hy2
    have hEhi := (abs_le.1 (abs_chebE_sub_le y hy)).2
    have hE7lo := (abs_le.1 (abs_chebE_sub_le (y / 7) (by positivity))).1
    have hpsi7 : chebE (y / 7) ≤ Chebyshev.psi (y / 7) := chebE_le_psi (y / 7) (by positivity)
    have hmain := psi_sub_le_chebE y hy
    have hlog7 : Real.log (y / 7 + 1) ≤ Real.log (y + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_sqrt : Real.log (y + 1) + 1 ≤ 3 * Real.sqrt y := by
      have h1 : Real.log (y + 1) = 2 * Real.log (Real.sqrt (y + 1)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      have h2 : Real.log (Real.sqrt (y + 1)) ≤ Real.sqrt (y + 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
      have h3 : Real.sqrt (y + 1) ≤ Real.sqrt y + 1 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt y + 1)]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]
      have h4 : 1 ≤ Real.sqrt y := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hfl6 : ⌊y / 6⌋₊ < n := by
      have : ⌊y / (6 : ℝ)⌋₊ < ⌊y⌋₊ := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Nat.floor_div_natCast]
        have : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).2 hy2
        omega
      omega
    have hfl10 : ⌊y / 10⌋₊ < n := by
      have : ⌊y / (10 : ℝ)⌋₊ < ⌊y⌋₊ := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Nat.floor_div_natCast]
        have : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).2 hy2
        omega
      omega
    have h6 := ih ⌊y / 6⌋₊ hfl6 (y / 6) (by positivity) le_rfl
    have h10 := ih ⌊y / 10⌋₊ hfl10 (y / 10) (by positivity) le_rfl
    have hsq6 : Real.sqrt (y / 6) ≤ (5 / 12 : ℝ) * Real.sqrt y := by
      rw [Real.sqrt_div hy]
      have h1 : (12 / 5 : ℝ) ≤ Real.sqrt 6 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : 1 / Real.sqrt 6 ≤ 5 / 12 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
        linarith
      calc Real.sqrt y / Real.sqrt 6 = (1 / Real.sqrt 6) * Real.sqrt y := by ring
        _ ≤ (5 / 12) * Real.sqrt y := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg y)
    have hsq10 : Real.sqrt (y / 10) ≤ (10 / 31 : ℝ) * Real.sqrt y := by
      rw [Real.sqrt_div hy]
      have h1 : (31 / 10 : ℝ) ≤ Real.sqrt 10 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : 1 / Real.sqrt 10 ≤ 10 / 31 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
        linarith
      calc Real.sqrt y / Real.sqrt 10 = (1 / Real.sqrt 10) * Real.sqrt y := by ring
        _ ≤ (10 / 31) * Real.sqrt y := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg y)
    have hsqrt_nn : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    linarith

end ChebyshevReuse

open Finset

lemma chebA_eq_log : chebA = (1 / 30 : ℝ) * Real.log ((2:ℝ)^14 * 3^9 * 5^5) := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow]
  unfold chebA
  rw [h30]
  push_cast
  ring

lemma chebA_lower : (221 / 240 : ℝ) ≤ chebA := by
  have h : (221 : ℝ) ≤ Real.log (((2:ℝ)^14 * 3^9 * 5^5) ^ 8) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    calc Real.exp 221 = Real.exp 1 ^ 221 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7182818286 : ℝ) ^ 221 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 221
      _ ≤ _ := by norm_num
  rw [Real.log_pow] at h
  rw [chebA_eq_log]
  push_cast at h
  generalize Real.log ((2:ℝ)^14 * 3^9 * 5^5) = t at h ⊢
  linarith

lemma chebA_upper : chebA ≤ 14 / 15 := by
  have h : Real.log ((2:ℝ)^14 * 3^9 * 5^5) ≤ 28 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc ((2:ℝ)^14 * 3^9 * 5^5) ≤ (2.7182818283 : ℝ) ^ 28 := by norm_num
      _ ≤ Real.exp 1 ^ 28 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 28
      _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
  rw [chebA_eq_log]
  generalize Real.log ((2:ℝ)^14 * 3^9 * 5^5) = t at h ⊢
  linarith

noncomputable def weight (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log (p : ℝ)

lemma weight_eq_theta (n : ℕ) : weight n = Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, weight]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp

theorem weight_bounds (n : ℕ) (hn : 10^18 ≤ n) :
    0.92 * (n:ℝ) ≤ weight n ∧ weight n ≤ 1.11 * (n:ℝ) := by
  have hx : (10:ℝ)^18 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx0 : (0:ℝ) ≤ n := by positivity
  rw [weight_eq_theta]
  generalize (n:ℝ) = x at hx hx0
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, 31000 ≤ s ∧ x = s ^ 4 := by
    refine ⟨√√x, ?_, ?_⟩
    · apply Real.le_sqrt_of_sq_le
      apply Real.le_sqrt_of_sq_le
      linarith
    · calc x = (√x) ^ 2 := (Real.sq_sqrt hx0).symm
        _ = ((√√x) ^ 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
        _ = _ := by ring
  have hs0 : 0 < s := by linarith
  have hsq : √x = s ^ 2 := by
    rw [hsx, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hls : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have hlog : Real.log x ≤ 4 * s := by
    rw [hsx, Real.log_pow]
    push_cast
    linarith
  have hlog1 : Real.log (x + 1) ≤ 4 * s + 1 := by
    have h2 : Real.log (x + 1) ≤ Real.log x + 1 := by
      have hxp : 0 < x := by linarith
      rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add, Real.exp_log hxp]
      nlinarith [Real.add_one_le_exp (1:ℝ)]
    linarith
  have h3 : 31000 * s ^ 3 ≤ x := by
    rw [hsx]; nlinarith [pow_pos hs0 3]
  have h2 : 31000 * s ^ 2 ≤ s ^ 3 := by nlinarith [pow_pos hs0 2]
  have h1 : 31000 * s ≤ s ^ 2 := by nlinarith
  constructor
  · have ha := (abs_le.1 (abs_chebE_sub_le x hx0)).1
    have hb := chebE_le_psi x hx0
    have hc := Chebyshev.psi_sub_theta_le (x := x) (by linarith)
    rw [hsq] at hc
    have hd : 2 * s ^ 2 * Real.log x ≤ 8 * s ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (pow_pos hs0 2).le]
    have he := mul_le_mul_of_nonneg_right chebA_lower hx0
    norm_num at he ⊢
    linarith
  · have hb := psi_le_cheb x hx0
    have hc := Chebyshev.theta_le_psi x
    rw [hsq] at hb
    have he := mul_le_mul_of_nonneg_right chebA_upper hx0
    norm_num at he ⊢
    linarith

end PrimeGrowth
end

section
namespace WalkCover
open Finset PrimeGrowth
open scoped Classical

/-- A point without a usable successor is terminal in a bin and a residue class. -/
theorem few_unusable {n : ℕ} (hn : 2^136 ≤ n) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ p ≤ 2*n ∧ ¬ Fresh n p) :
    100 * Nat.log 2 n * B.card ≤ n := by
  let t := Nat.log 2 n
  obtain ⟨ht, hpow⟩ := big_log hn
  change 136 ≤ t at ht
  change 2^69*t^9 ≤ n at hpow
  have aux : ∀ p ∈ B, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8*(t+2) ∧
      ¬ ∃ z : ℕ, z.Prime ∧ p < z ∧ z ≤ p+n/100 ∧ z % (8*d) = p % (8*d) := by
    intro p hp
    by_contra! he
    apply (hB p hp).2.2
    intro d hd hu
    exact he d hd hu
  choose! d hd using aux
  let f := fun p : ℕ => (d p, p % (8*d p), p / (n/100))
  have small {p q : ℕ} (hp : p ∈ B) (hq : q ∈ B) (ef : f p = f q) : q ≤ p := by
    by_contra! hc
    simp only [f, Prod.mk.injEq] at ef
    obtain ⟨e, em, eb⟩ := ef
    rw [← e] at em
    refine (hd p hp).2.2 ⟨q, (hB q hq).1, hc, ?_, em.symm⟩
    have h : 0 < n/100 := by omega
    have hq' := Nat.mod_lt q h
    have hq'' := Nat.div_add_mod q (n/100)
    rw [← eb] at hq''
    have hp' := Nat.div_add_mod p (n/100)
    omega
  have card : B.card ≤ ((range (16*t)) ×ˢ (range (128*t)) ×ˢ (range 202)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨h₁,h₂,_⟩ := hd p hp
      have h₃ := (hB p hp).2.1
      have h₄ := Nat.mod_lt p (by omega : 0 < 8*d p)
      simp only [f, SetLike.mem_coe, mem_product, mem_range]
      refine ⟨by omega, by omega, ?_⟩
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n/100)).2
      omega
    · intro p hp q hq he
      exact le_antisymm (small hq hp he.symm) (small hp hq he)
  rw [card_product, card_product, card_range, card_range, card_range] at card
  have h' := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 3 ≤ 9)
  calc
    100*t*B.card ≤ 100*t*(16*t*(128*t*202)) := Nat.mul_le_mul_left _ card
    _ = 41369600*t^3 := by ring
    _ ≤ n := by omega

theorem log_range {n k : ℕ} (hn : 2^136 ≤ n) (hk : k.Prime) (hu : k ≤ 2*n) :
    Real.log (k:ℝ) ≤ Nat.log 2 n := by
  let t := Nat.log 2 n
  have ht : (136:ℝ) ≤ t := by exact_mod_cast (big_log hn).1
  have h : k ≤ 2^(t+2) := calc
    k ≤ 2*n := hu
    _ ≤ 2*2^(t+1) := Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    _ = _ := by rw [pow_succ _ (t+1), mul_comm]
  have hr : (k:ℝ) ≤ (2:ℝ)^(t+2) := by exact_mod_cast h
  have hp : (0:ℝ) < k := by exact_mod_cast hk.pos
  have hlog := Real.log_le_log hp hr
  rw [Real.log_pow] at hlog
  push_cast at hlog
  change Real.log (k:ℝ) ≤ (t:ℝ)
  nlinarith [Real.log_two_lt_d9]

def primesTo (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime

theorem mem_primesTo {n p : ℕ} :
    p ∈ primesTo n ↔ p ≤ n ∧ p.Prime := by simp [primesTo]

noncomputable def supply (n a b : ℕ) := (primesTo b \ primesTo a).filter (Fresh n)

theorem mem_supply {n a b q : ℕ} :
    q ∈ supply n a b ↔ a < q ∧ q ≤ b ∧ q.Prime ∧ Fresh n q := by
  simp only [supply, mem_filter, mem_sdiff, mem_primesTo]
  grind

theorem supply_lower {n a b : ℕ} (hn : 2^136 ≤ n) (ha : 10^18 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*n) :
    92*b ≤ 111*a+n+100*Nat.log 2 n*(supply n a b).card := by
  let A := primesTo b \ primesTo a
  let S := supply n a b
  have hs : S ⊆ A := filter_subset _ _
  have ap {p : ℕ} (hp : p ∈ A) : p ≤ 2*n ∧ p.Prime := by
    obtain ⟨hu,hq⟩ := mem_primesTo.mp (mem_sdiff.mp hp).1
    exact ⟨hu.trans hb,hq⟩
  have bad : 100*Nat.log 2 n*(A \ S).card ≤ n := by
    refine few_unusable hn _ ?_
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact ⟨(ap h).2,(ap h).1,fun hf => h' (mem_filter.mpr ⟨h,hf⟩)⟩
  have hsub : primesTo a ⊆ primesTo b := fun _ h => mem_primesTo.mpr
    ⟨(mem_primesTo.mp h).1.trans hab, (mem_primesTo.mp h).2⟩
  have hsum : weight b - weight a = ∑ p ∈ A, Real.log (p:ℝ) := by
    exact (sub_eq_of_eq_add (sum_sdiff (f:=fun p : ℕ => Real.log (p:ℝ)) hsub).symm)
  have hw : weight b - weight a ≤ (A.card:ℝ)*Nat.log 2 n := by
    rw [hsum]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s:=A) (f:=fun p : ℕ => Real.log (p:ℝ))
        (g:=fun _ => (Nat.log 2 n:ℝ)) fun p h => log_range hn (ap h).2 (ap h).1)
  have hnat : 92*b ≤ 111*a + 100*Nat.log 2 n*A.card := by
    have h : 92*(b:ℝ) ≤ 111*(a:ℝ) + 100*(Nat.log 2 n:ℝ)*(A.card:ℝ) := by
      linarith [(weight_bounds a ha).2, (weight_bounds b (ha.trans hab)).1]
    exact_mod_cast h
  rw [← card_sdiff_add_card_eq_card hs, mul_add] at hnat
  change 92*b ≤ 111*a + n + 100*Nat.log 2 n*S.card
  omega

end WalkCover
end

section
namespace WalkCover
open Finset

/-- The middle band survives all the residue-class exclusions. -/
theorem middle_band {n : ℕ} (hn : 2^136 ≤ n) :
    ∃ S : Finset ℕ, n ≤ 4*Nat.log 2 n*S.card ∧
      ∀ p ∈ S, 5*n + 4 ≤ 4*p ∧ 10*p ≤ 19*n ∧ p.Prime ∧ Fresh n p := by
  let a := 5*n/4+2
  let b := 19*n/10
  have h := supply_lower (n:=n) (a:=a) (b:=b) hn (by unfold a; omega)
    (by unfold a b; omega) (by unfold b; omega)
  refine ⟨supply n a b, ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    unfold a b at *
    omega
  intro p hp
  obtain ⟨h₁,h₂,hh⟩ := mem_supply.mp hp
  exact ⟨by unfold a at h₁; omega, by unfold b at h₂; omega, hh⟩

theorem two_fresh {n a b : ℕ} (hn : 2^136 ≤ n) (ha : 10^18 ≤ a)
    (hb : b ≤ 2*n) (h : 111*a+2*n ≤ 92*b) :
    ∃ p ∈ supply n a b, ∃ q ∈ supply n a b, p ≠ q := by
  apply Finset.one_lt_card.mp
  by_contra! hc
  have h₁ := supply_lower (n:=n) (a:=a) (b:=b) hn ha (by omega) hb
  have h₂ := Nat.mul_le_mul_left (100*Nat.log 2 n) hc
  have h₃ := low_width hn
  unfold margin at h₃
  omega

theorem edge_from_supply {n x lo hi p : ℕ} (hlo : 0 < lo) (h : 2 < x+lo)
    (hpr : p ∈ supply n (x+lo-1) (x+hi)) :
    lo ≤ p-x ∧ p-x ≤ hi ∧ Edge n x (p-x) := by
  obtain ⟨hp,hp',hP,hf⟩ := mem_supply.mp hpr
  refine ⟨by omega, by omega, edge_ordinary (by omega) ?_ ?_⟩
  · rwa [Nat.add_sub_of_le (by omega : x ≤ p)]
  · rw [Nat.add_sub_of_le (by omega : x ≤ p)]
    exact fun _ => hf

/-- Every vertex in a new block has two distinct neighbors in the core. -/
theorem two_inward {n m : ℕ} (hn : 2^136 ≤ n) (hm : n ≤ 4*m)
    (x : ℕ) (h : m < x) (hu : x ≤ n) :
    ∃ y, 1 ≤ y ∧ y ≤ m ∧ Edge n x y ∧
      ∃ z, 1 ≤ z ∧ z ≤ m ∧ Edge n x z ∧ y ≠ z := by
  obtain ⟨p,hp,q,hq,ne⟩ := two_fresh (a:=x+1-1) (b:=x+m) hn (by omega) (by omega) (by omega)
  obtain ⟨lp,up,ep⟩ := edge_from_supply (lo:=1) (hi:=m) (x:=x) (by decide) (by omega) hp
  obtain ⟨lq,uq,eq⟩ := edge_from_supply (lo:=1) (hi:=m) (x:=x) (by decide) (by omega) hq
  exact ⟨_,lp,up,ep,_,lq,uq,eq,by omega⟩

theorem to_single_strip {n m : ℕ} (hn : 2^136 ≤ n) (hm : n ≤ 4*m)
    (hm' : 20*m ≤ 13*n) (x : ℕ) (h : 1 ≤ x) (hu : x ≤ m) :
    ∃ y, m < y ∧ y ≤ n ∧ Edge n x y := by
  obtain ⟨p,hp,-⟩ := two_fresh (a:=x+(m+1)-1) (b:=x+n) hn (by omega) (by omega) (by omega)
  obtain ⟨lp,up,ep⟩ := edge_from_supply (lo:=m+1) (hi:=n) (x:=x) (by omega) (by omega) hp
  exact ⟨_,lp,up,ep⟩

end WalkCover
end

section
namespace WalkCover

def Route (R : ℕ → ℕ → Prop) (V : ℕ → Prop) (a b : ℕ) : Prop :=
  ∃ l : List ℕ, l.Nodup ∧ (∀ x, x ∈ l ↔ V x) ∧ l.head? = some a ∧
    l.getLast? = some b ∧ l.IsChain R

def Block (m n : ℕ) (c : ℕ → ℕ) (r x : ℕ) : Prop :=
  m < x ∧ x ≤ n ∧ c x = r

def Both (R : ℕ → ℕ → Prop) (V : ℕ → Prop) : Prop :=
  (∀ a : ℕ, ∃ b, V b ∧ a%2 ≠ b%2) ∧
  (∀ a b, V a → V b → a%2 ≠ b%2 → Route R V a b)

def owner (p d x : ℕ) : ℕ := ((if x%2 = 1 then x else p-x)/2)%d

end WalkCover
end

section
/-! Hamilton paths in an alternating strip, with specified left and right endpoints.
The proof uses endpoint rotations for a short separation and descending chunks
for a long reversed separation. See the cases in Lacing.full. -/

namespace PrimeStrip

def Step (u v W U P i j : ℕ) : Prop :=
  i = j ∨ i = j+1 ∨ j = i+u ∨ j+1 = i+u ∨
  i = j+v ∨ i = j+v+1 ∨ j = i+W ∨ j = i+U ∨ j = i+P

def Link (u v W U P x y : ℕ) : Prop :=
  (x%2 = 0 ∧ y%2 = 1 ∧ Step u v W U P (x/2) (y/2)) ∨
  (y%2 = 0 ∧ x%2 = 1 ∧ Step u v W U P (y/2) (x/2))

namespace Lacing

variable {m u v W U P i j k l r a b x y z t s : ℕ}
variable {S T : Multiset ℕ}

/-- The vertices of the half-open interval [l,r), counted once each. -/
def seg (l r : ℕ) : Multiset ℕ := ↑(List.range' l (r - l))

theorem seg_join {l r t : ℕ} (h : l ≤ r) (k : r ≤ t) :
    seg l r + seg r t = seg l t := by
  unfold seg
  rw [Multiset.coe_add]
  have he := List.range'_append_1 (s := l) (m := r - l) (n := t-r)
  rw [Nat.add_sub_of_le h, show r - l + (t - r) = t - l by omega] at he
  rw [he]

theorem seg_self (i : ℕ) : seg i i = 0 := by simp [seg]

/-- A path with prescribed endpoints, retaining the multiset of all visits. -/
def Walk (u v W U P : ℕ) (S : Multiset ℕ) (x y : ℕ) : Prop :=
  ∃ l : List ℕ, ↑l = S ∧ l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (Link u v W U P)

theorem swap_link (h : Link u v W U P x y) : Link u v W U P y x :=
  h.symm

theorem edge (h : Step u v W U P i j) : Link u v W U P (2*i) (2*j+1) := by
  left
  refine ⟨by omega, by omega, ?_⟩
  rwa [show 2 * i / 2 = i by omega, show (2*j+1)/2 = j by omega]

theorem unit (h : y = x+1) : Link u v W U P x y := by
  rcases Nat.mod_two_eq_zero_or_one x with h'|h'
  · exact Or.inl ⟨h', by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, h', Or.inr (Or.inl (by omega))⟩

theorem Walk.join (p : Walk u v W U P S x y) (q : Walk u v W U P T z t)
    (h : Link u v W U P y z) : Walk u v W U P (S + T) x t := by
  obtain ⟨p, hp, p₁, p₂, pc⟩ := p
  obtain ⟨q, hq, q₁, q₂, qc⟩ := q
  refine ⟨p ++ q, ?_, ?_, ?_, pc.append qc ?_⟩
  · rw [← Multiset.coe_add, hp, hq]
  · simp [List.head?_append, p₁]
  · simp [List.getLast?_append, q₂]
  · simpa [p₂,q₁] using h

theorem Walk.rev (p : Walk u v W U P S x y) : Walk u v W U P S y x := by
  obtain ⟨l, hl, l₁, l₂, lc⟩ := p
  refine ⟨l.reverse, by rwa [Multiset.coe_reverse], by rwa [List.head?_reverse],
    by rwa [List.getLast?_reverse], List.isChain_reverse.mpr ?_⟩
  exact lc.imp fun _ _ h => swap_link h

theorem Walk.eq (p : Walk u v W U P S x y) (hs : S = T) (hx : x = z) (hy : y = t) :
    Walk u v W U P T z t := hs ▸ hx ▸ hy ▸ p

theorem Walk.visit (p : Walk u v W U P S x y) (hs : S = T) :
    Walk u v W U P T x y := hs ▸ p

theorem asc (h : l < r) : Walk u v W U P (seg l r) l (r-1) := by
  have hn : r-l ≠ 0 := by omega
  refine ⟨List.range' l (r-l), rfl, ?_, ?_, ?_⟩
  · simp [List.head?_range', hn]
  · simp [List.getLast?_range', hn, Nat.add_sub_of_le h.le]
  · exact (List.isChain_range' l (r-l) 1).imp fun _ _ h => unit h

theorem asc' (h : l < r) (e : i + 1 = r) : Walk u v W U P (seg l r) l i := by
  exact (asc h).eq rfl rfl (by omega)

theorem ascBlocks (h : l < r) : Walk u v W U P (seg (2*l) (2*r)) (2*l) (2*(r-1)+1) :=
  asc' (by omega) (by omega)

theorem mirror_step (hi : i < m) (hj : j < m) (h : Step u v W U P i j) :
    Step u v W U P (m-1-j) (m-1-i) := by
  unfold Step at *
  omega

theorem mirror_edge (hx : x < 2*m) (hy : y < 2*m)
    (h : Link u v W U P x y) : Link u v W U P (2*m-1-y) (2*m-1-x) := by
  have aux (x : ℕ) (hx : x < 2*m) : (2*m-1-x)/2 = m-1-x/2 := by omega
  rcases h with ⟨hx',hy',h⟩|⟨hy',hx',h⟩
  · left
    refine ⟨by omega, by omega, ?_⟩
    rw [aux _ hy, aux _ hx]
    exact mirror_step (by omega) (by omega) h
  · right
    refine ⟨by omega, by omega, ?_⟩
    rw [aux _ hx, aux _ hy]
    exact mirror_step (by omega) (by omega) h

/-- Reflect and reverse a path on an initial interval. -/
theorem Walk.mirror (p : Walk u v W U P (seg 0 (2*r)) (2*a) (2*b+1))
    (hr : r ≤ m) (ha : a < m) (hb : b < m) :
    Walk u v W U P (seg (2*(m-r)) (2*m)) (2*(m-1-b)) (2*(m-1-a)+1) := by
  obtain ⟨l, hl, h₁, h₂, hc⟩ := p
  have hp : l.Perm (List.range (2*r)) := by
    apply Multiset.coe_eq_coe.mp
    simpa [seg, List.range_eq_range'] using hl
  let f := fun x => 2*m-1-x
  have hlt : ∀ i ∈ l, i < 2*m := by
    intro i hi
    have := List.mem_range.mp (hp.mem_iff.mp hi)
    omega
  refine ⟨(l.map f).reverse, ?_, ?_, ?_, ?_⟩
  · unfold seg
    rw [show 2*m-2*(m-r) = 2*r by omega, Multiset.coe_reverse,
      ← Multiset.coe_reverse (List.range' (2*(m-r)) (2*r)), List.reverse_range',
      show 2*(m-r)+2*r = 2*m by omega]
    exact Multiset.coe_eq_coe.mpr (hp.map f)
  · rw [List.head?_reverse, List.getLast?_map, h₂]
    change some (2*m-1-(2*b+1)) = _
    congr 1
    omega
  · rw [List.getLast?_reverse, List.head?_map, h₁]
    change some (2*m-1-2*a) = _
    congr 1
    omega
  · rw [List.isChain_reverse, List.isChain_map]
    exact hc.imp_of_mem_imp fun i j hi hj h => mirror_edge (hlt i hi) (hlt j hj) h

end Lacing
end PrimeStrip

namespace PrimeStrip.Lacing

variable {m u v W U P i j k l r a b x y z t s d n : ℕ}
variable {S T : Multiset ℕ}

/-- A sum of steps of size d and d+1. -/
inductive Reach (d : ℕ) : ℕ → Prop
  | zero : Reach d 0
  | move {i j : ℕ} : Reach d i → (j = i+d ∨ j = i+d+1) → Reach d j

theorem reach_div (d q r : ℕ) (h : r ≤ q) : Reach d (d*q+r) := by
  induction q generalizing r with
  | zero =>
    have : r = 0 := by omega
    simpa [this] using Reach.zero (d := d)
  | succ q ih =>
    cases r with
    | zero =>
      refine (ih 0 (by omega)).move (Or.inl ?_)
      simp [Nat.mul_succ]
    | succ r =>
      refine (ih r (by omega)).move (Or.inr ?_)
      rw [Nat.mul_succ]
      omega

theorem reach_large (hd : 0 < d) (hn : d^2 ≤ n) : Reach d n := by
  have hq : d ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    simpa [pow_two] using hn
  have hr := Nat.mod_lt n hd
  simpa only [Nat.div_add_mod] using reach_div d (n/d) (n%d) (by omega)

theorem reach_rem (d n : ℕ) : Reach d (n - n%d) := by
  have hn := Nat.div_add_mod n d
  rw [show n - n%d = d*(n/d)+0 by omega]
  exact reach_div _ _ _ (Nat.zero_le _)

theorem Walk.more (p : Walk u v W U P (seg l r) x y) (h : y+1 = r) (g : r ≤ t) :
    Walk u v W U P (seg l t) x (t-1) := by
  rcases eq_or_lt_of_le g with he|he
  · exact p.eq (by rw [he]) rfl (by omega)
  · have hl : l ≤ r := by
      by_contra! hn
      obtain ⟨w,hw,hh,_⟩ := p
      have hnil : w = [] := by simpa [seg, Nat.sub_eq_zero_of_le hn.le] using hw
      simp [hnil] at hh
    exact (p.join (asc he) (unit h.symm)).visit (seg_join hl g)

theorem bend (hu : 2 ≤ u) (hi : Reach (u-1) i) :
    Walk u v W U P (seg 0 (2*i+2)) (2*i) (2*i+1) := by
  induction hi with
  | zero => exact asc' (by omega) (by omega)
  | @move i j _ h ih =>
    have hij : i < j := by omega
    have hp : Walk u v W U P (seg 0 (2*j+1)) (2*i) (2*j) :=
      (ih.more (t := 2*j+1) (by omega) (by omega)).eq rfl rfl (by omega)
    have hstep : Step u v W U P i j := by
      right; right
      rcases h with h|h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
    exact (hp.rev.join (asc' (r := 2*j+2) (i := 2*j+1) (by omega) (by omega))
      (edge hstep)).visit (seg_join (by omega) (by omega))

theorem bend_more (hu : 2 ≤ u) (hi : Reach (u-1) i) (hir : i < r) :
    Walk u v W U P (seg 0 (2*r)) (2*i) (2*(r-1)+1) := by
  exact ((bend hu hi).more (t := 2*r) (by omega) (by omega)).eq rfl rfl (by omega)

theorem back_edge (hi : 0 < i) (h : x = i+(v-1) ∨ x = i+(v-1)+1)
    (hv : 2 ≤ v) : Link u v W U P (2*x) (2*i-1) := by
  rw [show 2*i-1 = 2*(i-1)+1 by omega]
  apply edge
  right; right; right; right
  rcases h with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))

/-- Rotate the start of a path to the left across the unvisited interval
    [2*a,2*x). Each move joins the next descending piece and reverses. -/
theorem retract (hv : 2 ≤ v) (p : Walk u v W U P S (2*x) y)
    (e : Link u v W U P y (2*x-1)) (hn : Reach (v-1) n) (hnx : n < x) :
    ∃ z, Walk u v W U P (S + seg (2*(x-n)) (2*x)) (2*(x-n)) z ∧
      Link u v W U P z (2*(x-n)-1) := by
  induction hn with
  | zero =>
    rw [Nat.sub_zero, seg_self, add_zero]
    exact ⟨y,p,e⟩
  | @move i j _ h ih =>
    have hij : i < j := by omega
    obtain ⟨z, w, hz⟩ := ih (by omega)
    have q := (asc (u := u) (v := v) (W := W) (U := U) (P := P)
      (l := 2*(x-j)) (r := 2*(x-i)) (by omega)).rev
    refine ⟨2*(x-i), (w.join q hz).rev.visit ?_, back_edge (by omega) ?_ hv⟩
    · rw [add_assoc, add_comm (seg (2*(x-i)) _), seg_join (by omega) (by omega)]
    · omega

/-- Move the left endpoint to a prescribed positive small value by first
    jumping W, and then sweeping backward in moves of v and v-1. -/
theorem bend_short (hv : 2 ≤ v) (ha : 0 < a) (haw : a + v^2 ≤ W) :
    Walk u v W U P (seg 0 (2*W+2)) (2*a) (2*W+1) := by
  have hw : a ≤ W := by omega
  have e : Link u v W U P (2*W) (2*W-1) := swap_link (unit (by omega))
  have hn : Reach (v-1) (W-a) := by
    apply reach_large (by omega)
    have h : (v-1)^2 ≤ v^2 := Nat.pow_le_pow_left (by omega) _
    omega
  have hp : Walk u v W U P (seg (2*W) (2*W+1)) (2*W) (2*W) := asc' (by omega) rfl
  obtain ⟨z, w, hz⟩ := retract hv hp e hn (by omega)
  rw [show W - (W-a) = a by omega] at w hz
  have hd := w.join (asc (l := 0) (r := 2*a) (by omega)).rev hz
  have he : Link u v W U P 0 (2*W+1) := by
    apply edge (i := 0)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  refine (hd.join (asc' (r := 2*W+2) (i := 2*W+1) (by omega) (by omega)) he).visit ?_
  rw [add_comm (seg (2*W) _), seg_join (by omega) (by omega),
    add_comm (seg (2*a) _), seg_join (by omega) (by omega), seg_join (by omega) (by omega)]

theorem bend_large (hu : 2 ≤ u) (ha : a = 0 ∨ u^2 ≤ a) :
    Reach (u-1) a := by
  rcases ha with rfl|ha
  · exact Reach.zero
  · exact reach_large (by omega) ((Nat.pow_le_pow_left (by omega) 2).trans ha)

/-- With W slots to the right, either endpoint can be obtained. -/
theorem left_end (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (ha : a+W < r) : Walk u v W U P (seg 0 (2*r)) (2*a) (2*(r-1)+1) := by
  by_cases h : a = 0 ∨ u^2 ≤ a
  · exact bend_more hu (bend_large hu h) (by omega)
  · have p := bend_short (u := u) (U := U) (P := P) (W := W) (a := a)
      hv (by omega) (by omega)
    exact (p.more (t := 2*r) (by omega) (by omega)).eq rfl rfl (by omega)

/-- A right-end variant of bend_more, by reflection. -/
theorem right_reach (hu : 2 ≤ u) (hl : l ≤ b) (hb : b < m)
    (hr : Reach (u-1) (m-1-b)) :
    Walk u v W U P (seg (2*l) (2*m)) (2*l) (2*b+1) := by
  have w := bend_more (v := v) (W := W) (U := U) (P := P) (r := m-l)
    hu hr (by omega)
  exact (w.mirror (m := m) (by omega) (by omega) (by omega)).eq
    (by rw [show m-(m-l) = l by omega]) (by omega) (by omega)

theorem forward (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hg : a+2*W < b) (hb : b < m) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  let t := a+W+1
  have wl := left_end (a := a) (r := t) (U := U) (P := P) hu hv hw (by unfold t; omega)
  have wr := (left_end (a := m-1-b) (r := m-t) (U := U) (P := P) hu hv hw
    (by unfold t; omega)).mirror (m := m) (by omega) (by omega) (by unfold t; omega)
  rw [show m-(m-t) = t by unfold t; omega, show m-1-(m-t-1) = t by unfold t; omega,
    show m-1-(m-1-b) = b by omega] at wr
  exact (wl.join wr (unit (by unfold t; omega))).visit (seg_join (by omega) (by unfold t; omega))

end PrimeStrip.Lacing

namespace PrimeStrip.Lacing

variable {m u v W U P i j k l r a b x y z t s d n p q : ℕ}
variable {S T : Multiset ℕ}

/-- Two adjacent chunks of lengths p and q can be traversed from right to
    left, each chunk internally from left to right, if the sum is u or u+1. -/
def Touch (u p q : ℕ) : Prop := p+q = u ∨ p+q = u+1

/-- A length-n gap can be tiled by chunks, given effective end lengths p
    on the right and q on the left. The constructors attach a chunk on
    either side. -/
inductive Tile (u : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil {p q : ℕ} : Touch u p q → Tile u 0 p q
  | hi {p q n d : ℕ} : 0 < d → Touch u p d → Tile u n d q → Tile u (n+d) p q
  | lo {p q n d : ℕ} : 0 < d → Touch u d q → Tile u n p d → Tile u (n+d) p q

theorem touch_edge (h : Touch u p q) (he : i+1 = j+p+q) :
    Link u v W U P (2*i+1) (2*j) := by
  apply swap_link
  apply edge
  right; right
  rcases h with h|h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

/-- Traverse the tiled gap, splicing high and low end paths. -/
theorem Tile.splice (g : Tile u n p q) (a : Walk u v W U P S x (2*i+1))
    (b : Walk u v W U P T (2*j) y) (hh : i+1 = l+n+p) (hl : j+q = l) :
    Walk u v W U P (S + seg (2*l) (2*(l+n)) + T) x y := by
  induction g generalizing S T i j l with
  | nil h =>
    rw [Nat.add_zero, seg_self, add_zero]
    exact a.join b (touch_edge h (by omega))
  | @hi p q n d hd h _ ih =>
    have c := ascBlocks (u := u) (v := v) (W := W) (U := U) (P := P)
      (l := l+n) (r := l+(n+d)) (by omega)
    have w := ih (l := l) (a.join c (touch_edge h (by omega))) b (by omega) hl
    refine w.visit ?_
    rw [add_assoc S, add_comm (seg (2*(l+n)) _), seg_join (by omega) (by omega)]
  | @lo p q n d hd h _ ih =>
    have c := ascBlocks (u := u) (v := v) (W := W) (U := U) (P := P)
      (l := l) (r := l+d) (by omega)
    have w := ih (l := l+d) a (c.join b (touch_edge h (by omega))) (by omega) rfl
    refine w.visit ?_
    rw [← add_assoc, add_assoc S, add_comm (seg (2*(l+d)) _),
      seg_join (by omega) (by omega), show l+d+n = l+(n+d) by omega]

theorem tile_ones (hu : 2 ≤ u) (hn : Reach u n) :
    Tile u (u-1+n) 1 1 := by
  induction hn with
  | zero =>
    rw [show u-1+0 = 0+(u-1) by omega]
    exact .hi (by omega) (by unfold Touch; omega) (.nil (by unfold Touch; omega))
  | @move i j _ h ih =>
    let d := j-i-1
    have hd : d = u-1 ∨ d = u := by unfold d; omega
    rw [show u-1+j = (u-1+i+1)+d by omega]
    exact .hi (by omega) (by unfold Touch; omega)
      (.hi (by omega) (by unfold Touch; omega) ih)

theorem Tile.raiseHi (g : Tile u n p q) (hp : 0 < p) (hu : p < u) :
    Tile u (n+u) (p+1) q := by
  rw [show n+u = (n+p)+(u-p) by omega]
  exact .hi (by omega) (by unfold Touch; omega)
    (.hi hp (by unfold Touch; omega) g)

theorem Tile.raiseLo (g : Tile u n p q) (hq : 0 < q) (hu : q < u) :
    Tile u (n+u) p (q+1) := by
  rw [show n+u = (n+q)+(u-q) by omega]
  exact .lo (by omega) (by unfold Touch; omega)
    (.lo hq (by unfold Touch; omega) g)

theorem tile_one_side (hu : 2 ≤ u) (hp : 1 ≤ p) (hp' : p ≤ u)
    (hn : u^2 + p*u ≤ n) : Tile u n p 1 := by
  induction p, hp using Nat.le_induction generalizing n with
  | base =>
    rw [one_mul] at hn
    have t := tile_ones hu (reach_large (d := u) (n := n-(u-1)) (by omega) (by omega))
    rwa [Nat.add_sub_of_le (by omega : u-1 ≤ n)] at t
  | succ p hp ih =>
    rw [Nat.succ_mul] at hn
    have t := (ih (n := n-u) (by omega) (by omega)).raiseHi hp (by omega)
    rwa [Nat.sub_add_cancel (by omega : u ≤ n)] at t

theorem tile_both (hu : 2 ≤ u) (hp : 1 ≤ p) (hp' : p ≤ u)
    (hq : 1 ≤ q) (hq' : q ≤ u) (hn : u^2 + p*u + q*u ≤ n) : Tile u n p q := by
  induction q, hq using Nat.le_induction generalizing n with
  | base => exact tile_one_side hu hp hp' (by omega)
  | succ q hq ih =>
    rw [Nat.succ_mul] at hn
    have t := (ih (n := n-u) (by omega) (by omega)).raiseLo hq (by omega)
    rwa [Nat.sub_add_cancel (by omega : u ≤ n)] at t

/-- Fill the interval between reversed endpoints by passing through
    consecutive chunks from right to left. -/
theorem backward (hu : 2 ≤ u) (hg : b + 4*u^2 ≤ a) (ha : a < m) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  let s := (m-1-a) % (u-1)
  let t := b % (u-1)
  have hs : s < u-1 := Nat.mod_lt _ (by omega)
  have ht : t < u-1 := Nat.mod_lt _ (by omega)
  have hss : s ≤ m-1-a := Nat.mod_le _ _
  have htt : t ≤ b := Nat.mod_le _ _
  have hu2 : 4 ≤ u^2 := by nlinarith
  have hr : Reach (u-1) (m-1-(a+s)) := by
    rw [show m-1-(a+s) = m-1-a-s by omega]
    exact reach_rem _ _
  have wh := right_reach (v := v) (W := W) (U := U) (P := P) (l := a) hu
    (by omega) (by omega) hr
  have wl := bend_more (v := v) (W := W) (U := U) (P := P) (r := b+1)
    hu (reach_rem (u-1) b) (by omega)
  rw [show b+1-1 = b by omega] at wl
  have tile : Tile u (a-(b+1)) (s+1) (t+1) := by
    refine tile_both hu (by omega) (by omega) (by omega) (by omega) ?_
    have h₁ : (s+1)*u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have h₂ : (t+1)*u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have w := tile.splice (l := b+1) wh wl (by omega) (by unfold t; omega)
  refine w.visit ?_
  rw [Nat.add_sub_of_le (by omega : b+1 ≤ a), add_comm (seg (2*a) _),
    seg_join (by omega) (by omega), add_comm, seg_join (by omega) (by omega)]

end PrimeStrip.Lacing


namespace PrimeStrip.Lacing

variable {m u v W U P i j k l r a b c x y z t s d n : ℕ}
variable {S T : Multiset ℕ}

theorem Walk.extend_left (p : Walk u v W U P S (d-1) z) (hd : 0 < d) (hr : d ≤ r) :
    Walk u v W U P (S + seg d r) (r-1) z := by
  rcases eq_or_lt_of_le hr with he | he
  · rwa [← he, seg_self, add_zero]
  · exact (p.rev.join (asc he) (unit (by omega))).rev

theorem p_edge (e : c = b+P) : Link u v W U P (2*b) (2*c+1) := by
  apply edge
  unfold Step
  omega

theorem u_edge (e : x = k+U+1) : Link u v W U P (2*k) (2*x-1) := by
  rw [show 2*x-1 = 2*(k+U)+1 by omega]
  apply edge
  unfold Step
  omega

/-- The two outer path pieces. Together they cover [0,d) and [2x,2m).
    The unfilled interval will be traversed in descending order, with a
    break between 2b+1 and 2b where the P-jump joins the first piece. -/
def Sides (u v W U P m c d x : ℕ) : Prop :=
  ∃ (S T : Multiset ℕ) (z : ℕ),
    S + T = seg 0 d + seg (2*x) (2*m) ∧
    Walk u v W U P S (2*x) (2*c+1) ∧
    Walk u v W U P T (d-1) z ∧
    Link u v W U P z (2*x-1)

/-- A pair of rotations preserves the two outer pieces. The first
    consumes the interval [2i,2x) and the second consumes [2y,2i). -/
theorem Sides.pair (g : Sides u v W U P m c d x) (hv : 2 ≤ v)
    (hx : x ≤ m) (hy : 0 < y)
    (h₁ : x = i+(v-1) ∨ x = i+(v-1)+1)
    (h₂ : i = y+(v-1) ∨ i = y+(v-1)+1) :
    Sides u v W U P m c d y := by
  obtain ⟨S,T,z,hst,p,q,hz⟩ := g
  have l := asc (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*y) (r := 2*i) (by omega)
  have r := asc (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*i) (r := 2*x) (by omega)
  refine ⟨seg (2*y) (2*i) + S, T + seg (2*i) (2*x), 2*i, ?_,
    l.join p (swap_link (back_edge (by omega) h₁ hv)),
    q.join r.rev hz, back_edge hy h₂ hv⟩
  calc
    _ = S + T + (seg (2*y) (2*i) + seg (2*i) (2*x)) := by ac_rfl
    _ = _ := by
      rw [hst, seg_join (by omega) (by omega), add_assoc, add_comm (seg (2*x) _),
        seg_join (by omega) (by omega)]

theorem Sides.retreat (g : Sides u v W U P m c d x) (hv : 2 ≤ v)
    (hx : x ≤ m) (hn : Reach (2*(v-1)) n) (hnx : n < x) :
    Sides u v W U P m c d (x-n) := by
  induction hn with
  | zero => simpa using g
  | @move i j _ h ih =>
    have w := ih (by omega)
    exact w.pair (i := x-i-(v-1)) hv (by omega) (by omega) (by omega) (by omega)

/-- The endpoint Lₐ lies to the right of Rᵦ. The two descending intervals
    [d,2b+1) and [2b+1,2a) join the two outer paths. -/
theorem Sides.finish_right (g : Sides u v W U P m (b+P) d a)
    (hd : 0 < d) (hd' : d ≤ 2*b+1) (hba : b < a) (ha : a ≤ m) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  obtain ⟨S,T,z,hst,p,q,hz⟩ := g
  have q' := q.extend_left hd hd'
  rw [show 2*b+1-1 = 2*b by omega] at q'
  have w := p.join q' (swap_link (p_edge rfl))
  have r := asc (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*b+1) (r := 2*a) (by omega)
  refine (w.join r.rev hz).visit ?_
  calc
    _ = S + T + (seg d (2*b+1) + seg (2*b+1) (2*a)) := by ac_rfl
    _ = _ := by
      rw [hst, seg_join (by omega) (by omega), add_assoc, add_comm (seg (2*a) _),
        seg_join (by omega) (by omega), seg_join (by omega) (by omega)]

/-- Lₐ lies to the left of Rᵦ. Pivot first at the P-jump, then retreat
    in further steps of v−1 to Lₐ on the descending interval. -/
theorem Sides.finish_left (g : Sides u v W U P m (b+P) d (s+(v-1)))
    (hv : 2 ≤ v) (hd : 0 < d) (hd' : d ≤ 2*a)
    (has : a ≤ s) (hsb : s ≤ b) (hbs : b < s+(v-1)) (hr : s+(v-1) ≤ m)
    (hs : Reach (v-1) (s-a)) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  obtain ⟨S,T,z,hst,p,q,hz⟩ := g
  have start := asc' (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*s) (r := 2*b+1) (i := 2*b) (by omega) rfl
  have w := (p.join start.rev (swap_link (p_edge rfl))).rev
  have h : Link u v W U P (2*(s+(v-1))) (2*s-1) :=
    back_edge (by omega) (Or.inl rfl) hv
  obtain ⟨t,w',ht⟩ := retract hv w h hs (by omega)
  rw [show s-(s-a) = a by omega] at w' ht
  have q' := w'.join (q.extend_left hd hd') ht
  have r := asc (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*b+1) (r := 2*(s+(v-1))) (by omega)
  refine (q'.join r.rev hz).visit ?_
  calc
    _ = S + T + (seg d (2*a) + seg (2*a) (2*s) + seg (2*s) (2*b+1) +
        seg (2*b+1) (2*(s+(v-1)))) := by ac_rfl
    _ = _ := by
      rw [hst, seg_join (by omega) (by omega), seg_join (by omega) (by omega),
        seg_join (by omega) (by omega), add_assoc, add_comm (seg (2*(s+(v-1))) _),
        seg_join (by omega) (by omega), seg_join (by omega) (by omega)]

/-- Reach Rᵦ starting with L₀, using the P-jump from Lᵦ. -/
theorem zero_start (hu : 2 ≤ u) (hp : 1 ≤ P)
    (hm : b+P+u^2 < m) :
    Walk u v W U P (seg 0 (2*m)) 0 (2*b+1) := by
  have h := bend_large (a := m-1-(b+P)) hu (Or.inr (by omega))
  have w := right_reach (l := b+P) (v := v) (W := W) (U := U) (P := P)
    hu (by omega) (by omega) h
  have l := asc' (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 0) (r := 2*b+1) (i := 2*b) (by omega) rfl
  have r := asc (u := u) (v := v) (W := W) (U := U) (P := P)
    (l := 2*b+1) (r := 2*(b+P)) (by omega)
  refine ((l.join w.rev (p_edge rfl)).join r.rev (swap_link (unit (by omega)))).visit ?_
  rw [add_assoc, add_comm (seg (2*(b+P)) _), seg_join (by omega) (by omega),
    seg_join (by omega) (by omega)]

end PrimeStrip.Lacing

namespace PrimeStrip.Lacing

variable {m u v W U P i j k l r a b c x y z t s d n : ℕ}

theorem sides_init (hu : 2 ≤ u) (hP : U+2 ≤ P) (hm : b+P+u^2 < m)
    (hk : k ≤ b) (hr : Reach (u-1) k) (hd : d = 2*k+2 ∨ (k = 0 ∧ d = 1)) :
    Sides u v W U P m (b+P) d (k+U+1) := by
  have h := bend_large (a := m-1-(b+P)) hu (Or.inr (by omega))
  have w := right_reach (l := k+U+1) (v := v) (W := W) (U := U) (P := P)
    hu (by omega) (by omega) h
  refine ⟨seg (2*(k+U+1)) (2*m), seg 0 d, 2*k, add_comm _ _, w, ?_, u_edge rfl⟩
  rcases hd with rfl|⟨rfl,rfl⟩
  · exact (bend hu hr).rev.eq rfl (by omega) rfl
  · exact asc' (by omega) (by omega)

/-- When the endpoints are close and the right margin is long, choose a
    reachable k close to both. The U-jump creates space to target any
    Lᵧ just to the right of Rᵦ, by pairs of backward rotations. -/
theorem sides_near (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P) (hm : b+P+u^2 < m)
    (ha : 0 < a) (hab : a ≤ b+2*W) (hba : b ≤ a+2*W)
    (hby : b < y) (hy : y ≤ a+v ∨ y ≤ b+v) :
    ∃ d, 0 < d ∧ d ≤ 2*a ∧ d ≤ 2*b+1 ∧ Sides u v W U P m (b+P) d y := by
  let k := if u^2 < min a b then min a b - 1 else 0
  have hk : k = 0 ∨ u^2 ≤ k := by unfold k; split <;> omega
  have hkb : k ≤ b := by unfold k; split <;> omega
  have hka : k < a := by unfold k; split <;> omega
  have hkb' : b = 0 ∨ k < b := by unfold k; split <;> omega
  have hkd : min a b ≤ k+u^2+1 := by unfold k; split <;> omega
  let d := if b = 0 then 1 else 2*k+2
  have hd : d = 2*k+2 ∨ (k = 0 ∧ d = 1) := by unfold d; split <;> omega
  have hw' : v ≤ v^2 := by nlinarith
  have hdist : 4*v^2+y ≤ k+U+1 := by omega
  have g := sides_init (v := v) (W := W) hu hP hm hkb (bend_large hu hk) hd
  have hs : Reach (2*(v-1)) (k+U+1-y) := by
    apply reach_large (by omega)
    have hle : (2*(v-1))^2 ≤ 4*v^2 := by
      calc
        _ ≤ (2*v)^2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    omega
  have h := g.retreat hv (by omega) hs (by omega)
  rw [show k+U+1-(k+U+1-y) = y by omega] at h
  refine ⟨d, ?_, ?_, ?_, h⟩ <;> unfold d <;> split <;> omega

theorem near (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P) (hm : b+P+u^2 < m)
    (hab : a ≤ b+2*W) (hba : b ≤ a+2*W) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  by_cases h : a = 0
  · rw [h, Nat.mul_zero]
    exact zero_start hu (by omega) hm
  have h' {y : ℕ} := sides_near (a := a) (y := y) hu hv hw hU hP hm (by omega) hab hba
  rcases lt_or_ge b a with h₁|h₁
  · obtain ⟨d,hd,_,hd',g⟩ := h' (y := a) h₁ (Or.inl (by omega))
    exact g.finish_right hd hd' h₁ (by omega)
  · let s := b - (b-a)%(v-1)
    have ht : (b-a)%(v-1) < v-1 := Nat.mod_lt _ (by omega)
    have hr : (b-a)%(v-1) ≤ b-a := Nat.mod_le _ _
    have has : a ≤ s := by unfold s; omega
    have hsb : s ≤ b := by unfold s; omega
    have hbs : b < s+(v-1) := by unfold s; omega
    have hs : Reach (v-1) (s-a) := by
      rw [show s-a = (b-a)-(b-a)%(v-1) by unfold s; omega]
      exact reach_rem _ _
    obtain ⟨d,hd,hd',_,g⟩ := h' hbs (Or.inr (by omega))
    have : v ≤ v^2 := by nlinarith
    exact g.finish_left hv hd hd' has hsb hbs (by omega) hs

theorem full (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P) (hm : 8*P ≤ m) (ha : a < m) (hb : b < m) :
    Walk u v W U P (seg 0 (2*m)) (2*a) (2*b+1) := by
  by_cases hg : b+4*u^2 ≤ a
  · exact backward hu hg ha
  by_cases hg' : a+2*W < b
  · exact forward hu hv hw hg' hb
  by_cases hright : b+P+u^2 < m
  · exact near hu hv hw hU hP hright (by omega) (by omega)
  have w := near (a := m-1-b) (b := m-1-a) (m := m)
    hu hv hw hU hP (by omega) (by omega) (by omega)
  exact (w.mirror (m := m) le_rfl (by omega) (by omega)).eq
    (by rw [Nat.sub_self, Nat.mul_zero]) (by omega) (by omega)

end PrimeStrip.Lacing

namespace PrimeStrip

theorem lace (m u v W U P a b : ℕ)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P) (hm : 8*P ≤ m)
    (ha : a < m) (hb : b < m) :
    ∃ l : List ℕ, l.Perm (List.range (2*m)) ∧ l.head? = some (2*a) ∧
      l.getLast? = some (2*b+1) ∧ l.IsChain (Link u v W U P) := by
  obtain ⟨l,hl,h₁,h₂,hc⟩ := Lacing.full hu hv hw hU hP hm ha hb
  refine ⟨l, Multiset.coe_eq_coe.mp ?_, h₁, h₂, hc⟩
  simpa [Lacing.seg,List.range_eq_range'] using hl

end PrimeStrip
end

section
namespace WalkCover.StripMap

variable {m n p d r s M i j k x y u v W U P : ℕ}

def oddAt (s d i : ℕ) : ℕ := s + 2*d*i

def label (p s d k : ℕ) : ℕ :=
  if k%2 = 0 then oddAt s d (k/2) else p - oddAt s d (k/2)

/-- s is the first odd representative of its class above m, and M counts
    the members of that progression at most n. -/
structure Geometry (m n p d r s M : ℕ) : Prop where
  center : p = m+n+1
  same : m%2 = n%2
  pos : 1 ≤ d
  lo : m < s
  hi : s ≤ m+2*d
  odd : s%2 = 1
  cls : (s/2)%d = r
  count : ∀ i, i < M ↔ oddAt s d i ≤ n

theorem first_rep (m : ℕ) (hd : 1 ≤ d) (hr : r < d) :
    ∃ s, m < s ∧ s ≤ m+2*d ∧ s%2 = 1 ∧ (s/2)%d = r := by
  let q := (m+1)/2
  have eq := Nat.div_add_mod q d
  have lt := Nat.mod_lt q (by omega : 0 < d)
  let j := if q%d ≤ r then r+d*(q/d) else r+d*(q/d)+d
  have hlow : q ≤ j := by unfold j; split <;> omega
  have hhigh : j < q+d := by unfold j; split <;> omega
  have hj : j%d = r := by
    unfold j
    split <;> simp [Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨2*j+1, ?_, ?_, by omega, ?_⟩
  · unfold q at hlow
    omega
  · unfold q at hhigh
    omega
  · rwa [show (2*j+1)/2 = j by omega]

theorem make_geom (hp : p = m+n+1) (he : m%2 = n%2) (hd : 1 ≤ d)
    (hb : m+20*d*P ≤ n) (hP : 2 ≤ P) (hr : r < d) :
    ∃ s M, 8*P ≤ M ∧ Geometry m n p d r s M := by
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := first_rep m hd hr
  have hsize : s + 8*P*(2*d) ≤ n := by
    nlinarith [Nat.mul_le_mul_left d hP]
  have hsn : s ≤ n := by omega
  let M := (n-s)/(2*d)+1
  refine ⟨s,M,?_,hp,he,hd,h₁,h₂,h₃,h₄,?_⟩
  · have h : 8*P ≤ (n-s)/(2*d) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    unfold M
    omega
  · intro i
    unfold M oddAt
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm i]
    omega

theorem Geometry.at_slot (g : Geometry m n p d r s M) (hi : i < M) :
    m < oddAt s d i ∧ oddAt s d i ≤ n ∧ oddAt s d i % 2 = 1 ∧ (oddAt s d i/2)%d = r := by
  have hl := g.lo
  have ho := g.odd
  refine ⟨?_, (g.count i).mp hi, ?_, ?_⟩
  · unfold oddAt; omega
  · unfold oddAt; rw [Nat.mul_assoc]; omega
  · have hh : oddAt s d i / 2 = s/2 + d*i := by
      unfold oddAt
      rw [Nat.mul_assoc]
      omega
    rw [hh, Nat.add_mul_mod_self_left, g.cls]

/-- Because x and s have the same residue and s−x is strictly less than
    a whole period, the quotient index of x cannot precede that of s. -/
theorem Geometry.cover (g : Geometry m n p d r s M) (hx : m < x) (hn : x ≤ n)
    (ho : x%2 = 1) (hc : (x/2)%d = r) :
    ∃ i < M, oddAt s d i = x := by
  have h₁ := Nat.div_add_mod (s/2) d
  have h₂ := Nat.div_add_mod (x/2) d
  have h₃ := g.hi
  have h₄ := g.odd
  rw [g.cls] at h₁
  rw [hc] at h₂
  have hle : s/2/d ≤ x/2/d := by
    by_contra! h
    have ht := Nat.mul_le_mul_left d h
    rw [Nat.mul_succ] at ht
    omega
  let i := x/2/d - s/2/d
  have he : oddAt s d i = x := by
    unfold oddAt i
    rw [Nat.mul_assoc, Nat.mul_sub_left_distrib]
    have hmul := Nat.mul_le_mul_left d hle
    omega
  exact ⟨i, (g.count i).mpr (he ▸ hn), he⟩

theorem Geometry.at_label (g : Geometry m n p d r s M) (hk : k < 2*M) :
    m < label p s d k ∧ label p s d k ≤ n ∧
    (label p s d k)%2 = 1-k%2 ∧
    ((if label p s d k % 2 = 1 then label p s d k else p-label p s d k)/2)%d = r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g.at_slot (i := k/2) (by omega)
  have hp := g.center
  have he := g.same
  unfold label
  split
  · refine ⟨h₁,h₂,by omega,?_⟩
    exact h₄
  · refine ⟨by omega,by omega,by omega,?_⟩
    rw [if_neg (by omega : (p-oddAt s d (k/2))%2 ≠ 1)]
    rwa [show p-(p-oddAt s d (k/2)) = oddAt s d (k/2) by omega]

theorem Geometry.surj (g : Geometry m n p d r s M) (hx : m < x) (hn : x ≤ n)
    (hc : ((if x%2=1 then x else p-x)/2)%d = r) :
    ∃ i < 2*M, label p s d i = x := by
  have hp := g.center
  have he := g.same
  split at hc
  · obtain ⟨i,hi,hs⟩ := g.cover hx hn (by assumption) hc
    refine ⟨2*i,by omega,?_⟩
    unfold label
    rwa [if_pos (show 2*i%2 = 0 by omega), show 2*i/2 = i by omega]
  · obtain ⟨i,hi,hs⟩ := g.cover (x := p-x) (by omega) (by omega) (by omega) hc
    refine ⟨2*i+1,by omega,?_⟩
    unfold label
    rw [if_neg (show (2*i+1)%2 ≠ 0 by omega), show (2*i+1)/2 = i by omega, hs]
    omega

theorem Geometry.inj (g : Geometry m n p d r s M) (hi : i < 2*M) (hj : j < 2*M)
    (h : label p s d i = label p s d j) : i = j := by
  have h₁ := (g.at_label hi).2.2.1
  have h₂ := (g.at_label hj).2.2.1
  have he : i%2 = j%2 := by omega
  have h₃ := (g.at_slot (i := i/2) (by omega)).2.1
  have h₄ := (g.at_slot (i := j/2) (by omega)).2.1
  have hp := g.center
  have hd := g.pos
  have hr : oddAt s d (i/2) = oddAt s d (j/2) := by
    unfold label at h
    rw [he] at h
    split at h <;> omega
  have hq : i/2 = j/2 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*d) (Nat.add_left_cancel hr)
  omega

end WalkCover.StripMap

namespace WalkCover.StripMap

variable {m n p d r s M i j k x y u v W U P : ℕ}

/-- For an allowed edge between slots i,j, the two actual labels sum
    to one of the nine reserved primes. The bound on u prevents any
    truncation in p−2du+2d. -/
theorem slot_sums (hj : oddAt s d j ≤ p) (hu : 2*d*u ≤ p)
    (h : PrimeStrip.Step u v W U P i j) :
    oddAt s d i + (p - oddAt s d j) ∈
      [p,p+2*d,p-2*d*u,p-2*d*u+2*d,p+2*d*v,p+2*d*v+2*d,
        p-2*d*W,p-2*d*U,p-2*d*P] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  unfold oddAt at *
  rcases h with h|h|h|h|h|h|h|h|h
  all_goals
    have hh := congrArg (fun k => 2*d*k) h
    try simp only [Nat.mul_add, Nat.mul_one] at hh
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; omega

theorem lower_prime (hp : p = m+n+1) (hb : m+20*d*P ≤ n)
    (hu : 2 ≤ u) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P) : 2*d*u ≤ p := by
  have hu' : u ≤ u^2 := by nlinarith
  have h := Nat.mul_le_mul_left (2*d) (show u ≤ P by omega)
  have h' : 20*d*P = 10*(2*d*P) := by ring
  omega

end WalkCover.StripMap

namespace WalkCover.StripMap

variable {m n p d r s M i j x y u v W U P : ℕ}

theorem Geometry.preserves (g : Geometry m n p d r s M) (hu : 2*d*u ≤ p)
    (hs : ∀ q ∈ [p,p+2*d,p-2*d*u,p-2*d*u+2*d,p+2*d*v,p+2*d*v+2*d,
        p-2*d*W,p-2*d*U,p-2*d*P], 2 < q ∧ Nat.Prime q ∧ Fresh n q)
    (hi : i < 2*M) (hj : j < 2*M) (h : PrimeStrip.Link u v W U P i j) :
    Edge n (label p s d i) (label p s d j) := by
  have aux (a b : ℕ) (hb : b < M) (he : PrimeStrip.Step u v W U P a b) :
      Edge n (oddAt s d a) (p - oddAt s d b) := by
    have h₁ := (g.at_slot hb).2.1
    have h₂ := g.center
    obtain ⟨hq,pr,f⟩ := hs _ (slot_sums (s := s) (by omega) hu he)
    exact edge_ordinary hq pr (fun _ => f)
  unfold label
  rcases h with ⟨hx,hy,h⟩|⟨hy,hx,h⟩
  · rw [if_pos hx, if_neg (by omega : j%2 ≠ 0)]
    exact aux _ _ (by omega) h
  · rw [if_pos hy, if_neg (by omega : i%2 ≠ 0)]
    exact edge_rev (aux _ _ (by omega) h)

theorem Geometry.in_block (g : Geometry m n p d r s M) (hi : i < 2*M) :
    Block m n (owner p d) r (label p s d i) := by
  obtain ⟨hl,hu,_,he⟩ := g.at_label hi
  exact ⟨hl,hu,he⟩

theorem flip_route {V : ℕ → Prop} (h : Route (Edge n) V x y) :
    Route (Edge n) V y x := by
  obtain ⟨l,hl,hs,hx,hy,hc⟩ := h
  refine ⟨l.reverse,List.nodup_reverse.mpr hl,fun t => ?_,by rwa [List.head?_reverse],
    by rwa [List.getLast?_reverse],List.isChain_reverse.mpr ?_⟩
  · simpa only [List.mem_reverse] using hs t
  · exact hc.imp fun _ _ h => edge_rev h

/-- Transport a strip path through the bijection of scaled indices
    with the actual block. In the scaled indexing, even means odd label. -/
theorem Geometry.transport (g : Geometry m n p d r s M)
    (hlinks : ∀ i < 2*M, ∀ j < 2*M, PrimeStrip.Link u v W U P i j →
      Edge n (label p s d i) (label p s d j))
    (l : List ℕ) (hp : l.Perm (List.range (2*M))) (hx : l.head? = some x)
    (hy : l.getLast? = some y) (hc : l.IsChain (PrimeStrip.Link u v W U P)) :
    Route (Edge n) (Block m n (owner p d) r) (label p s d x) (label p s d y) := by
  have hmem (i : ℕ) : i ∈ l ↔ i < 2*M := hp.mem_iff.trans List.mem_range
  have hnd := hp.nodup_iff.mpr List.nodup_range
  refine ⟨l.map (label p s d), ?_, ?_, ?_, ?_, ?_⟩
  · exact hnd.map_on fun i hi j hj => g.inj ((hmem i).mp hi) ((hmem j).mp hj)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact g.in_block ((hmem i).mp hi)
    · rintro ⟨hl,hu,he⟩
      obtain ⟨i,hi,hx⟩ := g.surj hl hu he
      exact ⟨i,(hmem i).mpr hi,hx⟩
  · rw [List.head?_map, hx]
    rfl
  · rw [List.getLast?_map, hy]
    rfl
  · apply (List.isChain_map _).mpr
    exact hc.imp_of_mem_imp fun i j hi hj => hlinks i ((hmem i).mp hi) j ((hmem j).mp hj)

end WalkCover.StripMap

namespace WalkCover
open StripMap

/-- Every color block admits a spanning path between every two labels
    of opposite parity, using only the nine prescribed sums. -/
theorem block_map {n m p d u v W U P : ℕ}
    (hp : p = m+n+1) (he : m%2 = n%2) (hd : 1 ≤ d)
    (hb : m+20*d*P ≤ n)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 8*(u^2+v^2) ≤ W)
    (hU : 4*W ≤ U) (hP : U+2 ≤ P)
    (hs : ∀ q ∈ [p,p+2*d,p-2*d*u,p-2*d*u+2*d,p+2*d*v,p+2*d*v+2*d,
        p-2*d*W,p-2*d*U,p-2*d*P], 2 < q ∧ Nat.Prime q ∧ Fresh n q)
    (r : ℕ) (hr : r < d) :
    Both (Edge n) (Block m n (owner p d) r) := by
  obtain ⟨s,M,hM,g⟩ := make_geom hp he hd hb (by omega) hr
  have h₁ : 2*d*u ≤ p := lower_prime hp hb hu hw hU hP
  have hlinks (i : ℕ) (hi : i < 2*M) (j : ℕ) (hj : j < 2*M) :=
    g.preserves h₁ hs hi hj
  have forward (i j : ℕ) (hi : i < 2*M) (hj : j < 2*M) (ha : i%2 = 0) (hz : j%2 = 1) :
      Route (Edge n) (Block m n (owner p d) r) (label p s d i) (label p s d j) := by
    obtain ⟨l,hl,hx,hy,hc⟩ :=
      PrimeStrip.lace M u v W U P (i/2) (j/2) hu hv hw hU hP hM (by omega) (by omega)
    rw [show 2*(i/2) = i by omega] at hx
    rw [show 2*(j/2)+1 = j by omega] at hy
    exact g.transport hlinks l hl hx hy hc
  constructor
  · intro a
    have ha : a%2 < 2*M := by omega
    refine ⟨label p s d (a%2),g.in_block ha,?_⟩
    have h := (g.at_label ha).2.2.1
    omega
  · rintro a b ⟨am,an,ac⟩ ⟨bm,bn,bc⟩ hab
    obtain ⟨i,hi,rfl⟩ := g.surj am an ac
    obtain ⟨j,hj,rfl⟩ := g.surj bm bn bc
    have h₃ := (g.at_label hi).2.2.1
    have h₄ := (g.at_label hj).2.2.1
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · exact forward i j hi hj h (by omega)
    · exact flip_route (forward j i hj hi (by omega) h)

end WalkCover
end

section
namespace WalkCover
open List

theorem Route.first {R V a b} (H : Route R V a b) : V a := by
  obtain ⟨l,_,h,ha,_⟩ := H
  exact (h a).mp (mem_of_mem_head? ha)

theorem Route.last {R V a b} (H : Route R V a b) : V b := by
  obtain ⟨l,_,h,_,hb,_⟩ := H
  exact (h b).mp (mem_of_mem_getLast? hb)

theorem Route.ident {R V a b} (H : Route R V a b) {W : ℕ → Prop}
    (h : ∀ x, V x ↔ W x) : Route R W a b := by
  rwa [show W = V from funext fun x => propext (h x).symm]

theorem Route.relax {R V a b} (H : Route R V a b) {S : ℕ → ℕ → Prop}
    (h : ∀ x y, V x → V y → R x y → S x y) : Route S V a b := by
  obtain ⟨l,hn,hl,ha,hb,hc⟩ := H
  refine ⟨l,hn,hl,ha,hb,?_⟩
  clear ha hb hn
  exact hc.imp_of_mem_imp fun x y hx hy => h x y ((hl x).mp hx) ((hl y).mp hy)

theorem Route.rev {n V a b} (H : Route (Edge n) V a b) : Route (Edge n) V b a := by
  obtain ⟨l,hn,hl,ha,hb,hc⟩ := H
  refine ⟨l.reverse, nodup_reverse.mpr hn, by simpa using hl, by simpa using hb, by simpa using ha, ?_⟩
  exact isChain_reverse.mpr (hc.imp fun _ _ h => edge_rev h)

theorem Route.concat {R V W a b x y} (H : Route R V a x) (K : Route R W y b)
    (e : R x y) (h : ∀ z, V z → W z → False) :
    Route R (fun z => V z ∨ W z) a b := by
  obtain ⟨p,hp,lp,ha,hx,hc⟩ := H
  obtain ⟨q,hq,lq,hy,hb,hd⟩ := K
  refine ⟨p ++ q, nodup_append.mpr ⟨hp,hq,?_⟩, by simp [lp,lq], by simp [head?_append,ha],
    by simp [getLast?_append,hb], hc.append hd ?_⟩
  · intro z hz w hw e; subst w; exact h z ((lp z).mp hz) ((lq z).mp hw)
  · simpa [hx,hy] using e

/-- Cut a path just before a specified vertex. -/
theorem Route.cut {R V a b} (H : Route R V a b) (x : ℕ) (hx : V x) (ne : x ≠ a) :
    ∃ L U : ℕ → Prop, ∃ y, Route R L a y ∧ Route R U x b ∧ R y x ∧
      (∀ z, V z ↔ L z ∨ U z) ∧ (∀ z, L z → U z → False) := by
  obtain ⟨p,hp,lp,ha,hb,hc⟩ := H
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp ((lp x).mpr hx)
  have hl : l ≠ [] := by intro he; simp [he,ne] at ha
  obtain ⟨y,hy⟩ : ∃ y, l.getLast? = some y := by
    cases e : l.getLast? with
    | none => exact (hl (getLast?_eq_none_iff.mp e)).elim
    | some z => exact ⟨z,rfl⟩
  obtain ⟨h₁,h₂,hm⟩ := isChain_append.mp hc
  obtain ⟨n₁,n₂,d⟩ := nodup_append.mp hp
  rw [head?_append_of_ne_nil _ hl] at ha
  refine ⟨fun z => z ∈ l,fun z => z ∈ x :: r,y,
    ⟨l,n₁,fun _ => Iff.rfl,ha,hy,h₁⟩, ⟨x::r,n₂,fun _ => Iff.rfl,rfl,?_,h₂⟩,
    hm _ hy _ rfl,fun z => (lp z).symm.trans mem_append,fun z hz hzz => d z hz z hzz rfl⟩
  simpa [getLast?_append] using hb

end WalkCover
end

section
namespace WalkCover
open Finset

/-- Replace one edge with a path through a disjoint region. We may also relax
the condition on the edges we already have. -/
theorem Route.put {R V a b} (H : Route R V a b) {S : ℕ → ℕ → Prop} {W : ℕ → Prop}
    (x : ℕ) (hx : V x) (hne : x ≠ a) (sep : ∀ z, V z → W z → False)
    (hweak : ∀ y z, R y z → S y z)
    (bridge : ∀ y, V y → R y x → ∃ u v, S y u ∧ Route S W u v ∧ S v x) :
    Route S (fun z => V z ∨ W z) a b := by
  obtain ⟨L,U,y,h₁,h₂,e,part,dis⟩ := H.cut x hx hne
  have vy := (part y).mpr (Or.inl h₁.last)
  obtain ⟨u,v,l,k,r⟩ := bridge y vy e
  have hd : ∀ z, L z → W z → False := fun z h => sep z ((part z).mpr (Or.inl h))
  have he : ∀ z, (L z ∨ W z) → U z → False := by
    intro z hz hu
    exact hz.elim (fun h => dis z h hu) (sep z ((part z).mpr (Or.inr hu)))
  have h := ((h₁.relax (fun w z _ _ => hweak w z)).concat k l hd).concat
    (h₂.relax (fun w z _ _ => hweak w z)) r he
  refine h.ident fun z => ?_
  rw [part]
  tauto

def Fit (n a b : ℕ) : Prop :=
  a ≠ b ∧ ((n%2 = 0 ∧ a%2 ≠ b%2) ∨ (n%2 = 1 ∧ a%2 = 1 ∧ b%2 = 1))

theorem Fit.flip {n a b : ℕ} (h : Fit n a b) : Fit n b a := by
  unfold Fit at *
  omega

def Core (m x : ℕ) : Prop := 1 ≤ x ∧ x ≤ m

def Body (m n : ℕ) (c : ℕ → ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  Core m x ∨ (m < x ∧ x ≤ n ∧ c x ∈ A)

def Covers (n m : ℕ) (V : ℕ → Prop) : Prop :=
  ∀ a b, Core m a → Core m b → Fit n a b → Route (Edge n) V a b

def Inward (n m : ℕ) : Prop :=
  ∀ x, m < x → x ≤ n → ∀ avoid : ℕ, ∃ y, Core m y ∧ Edge n x y ∧ y ≠ avoid

def Ready (n : ℕ) : Prop := Covers n n (Core n)

theorem body_split {m n : ℕ} {c : ℕ → ℕ} {r : ℕ} {A : Finset ℕ} (hr : r ∈ A) (z : ℕ) :
    Body m n c A z ↔ Block m n c r z ∨ Body m n c (A.erase r) z := by
  simp only [Body,Block,mem_erase]
  by_cases hz : c z = r
  · simp [hz,hr]; tauto
  · simp [hz]

theorem block_dis {m n : ℕ} {c : ℕ → ℕ} {r : ℕ} {A : Finset ℕ} :
    ∀ z, Block m n c r z → Body m n c (A.erase r) z → False := by
  rintro z ⟨h,_,e⟩ (hz|hz)
  · exact (not_lt.mpr hz.2 h)
  · exact (mem_erase.mp hz.2.2).1 e

/-- Put the block containing the first endpoint before the rest of the path. -/
theorem through_first {m n a b r : ℕ} {c : ℕ → ℕ} {A : Finset ℕ}
    (hr : r ∈ A) (ha : Block m n c r a) (hf : Fit n a b)
    (hB : Both (Edge n) (Block m n c r)) (hin : Inward n m)
    (cont : ∀ x, Core m x → Fit n x b → Route (Edge n) (Body m n c (A.erase r)) x b) :
    Route (Edge n) (Body m n c A) a b := by
  obtain ⟨v,hv,hp⟩ := hB.1 a
  obtain ⟨x,hx,e,ne⟩ := hin v hv.1 hv.2.1 b
  have fx : Fit n x b := by
    have hh := e.1
    unfold Fit at *
    omega
  exact ((hB.2 a v ha hv hp).concat (cont x hx fx) e block_dis).ident
    fun z => (body_split hr z).symm

/-- When both requested endpoints belong to one block, cut its path and
run through the complement between the two exposed ends. At odd order
reverse the part of the path starting at the second endpoint. -/
theorem through_inside {m n a b r : ℕ} {c : ℕ → ℕ} {A : Finset ℕ}
    (hr : r ∈ A) (ha : Block m n c r a) (hb : Block m n c r b) (hf : Fit n a b)
    (hB : Both (Edge n) (Block m n c r)) (hin : Inward n m)
    (hc : Covers n m (Body m n c (A.erase r))) :
    Route (Edge n) (Body m n c A) a b := by
  suffices h : Route (Edge n) (fun z => Block m n c r z ∨ Body m n c (A.erase r) z) a b from
    h.ident (fun z => (body_split hr z).symm)
  obtain ⟨ne,⟨he,hp⟩|⟨ho,oa,ob⟩⟩ := hf
  · apply (hB.2 a b ha hb hp).put b hb ne.symm block_dis (fun _ _ => id)
    intro y hy f
    obtain ⟨u,hu,h₁,_⟩ := hin y hy.1 hy.2.1 b
    obtain ⟨v,hv,h₂,hv'⟩ := hin b hb.1 hb.2.1 u
    have tu := h₁.1
    have tv := h₂.1
    have ty := f.1
    exact ⟨u,v,h₁,hc u v hu hv ⟨hv'.symm,Or.inl ⟨he,by omega⟩⟩, edge_rev h₂⟩
  · obtain ⟨t,ht,tp⟩ := hB.1 a
    obtain ⟨L,U,y,hl,hu,e,part,dis⟩ := (hB.2 a t ha ht tp).cut b hb ne.symm
    have hy := (part y).mpr (Or.inl hl.last)
    obtain ⟨u,cu,h₁,_⟩ := hin y hy.1 hy.2.1 b
    obtain ⟨v,cv,h₂,hv'⟩ := hin t ht.1 ht.2.1 u
    have tu := h₁.1
    have tv := h₂.1
    have ty := e.1
    have inner := hc u v cu cv ⟨hv'.symm, Or.inr ⟨ho, by omega, by omega⟩⟩
    have left := hl.concat inner h₁ fun z h => block_dis z ((part z).mpr (Or.inl h))
    have joined := left.concat hu.rev (edge_rev h₂) (by
      intro z hz hz'
      exact hz.elim (fun h => dis z h hz') (block_dis z ((part z).mpr (Or.inr hz'))))
    refine joined.ident fun z => ?_
    rw [part]
    tauto

theorem glue {m n d : ℕ} (c : ℕ → ℕ) (hn : m ≤ n)
    (he : ∀ x, m < x → x ≤ n → c x < d)
    (hb : ∀ r < d, Both (Edge n) (Block m n c r))
    (hi : Inward n m)
    (co : ∀ A ⊆ range d, Covers n m (Body m n c A)) : Ready n := by
  have one (A : Finset ℕ) (hA : A ⊆ range d) (a b : ℕ)
      (ha : Body m n c A a) (hh : Core m b) (hf : Fit n a b) :
      Route (Edge n) (Body m n c A) a b := by
    rcases ha with h|⟨h,h',h''⟩
    · exact co A hA a b h hh hf
    · refine through_first h'' ⟨h,h',rfl⟩ hf (hb _ (he a h h')) hi ?_
      exact fun x hx => co _ (Subset.trans (erase_subset _ _) hA) x b hx hh
  intro a b ha hb' hf
  have all (z : ℕ) : Body m n c (range d) z ↔ Core n z := by
    unfold Body Core
    rw [mem_range]
    constructor
    · rintro (h|h) <;> omega
    · intro hz
      rcases le_or_gt z m with h|h
      · exact Or.inl ⟨hz.1,h⟩
      · exact Or.inr ⟨h,hz.2,he z h hz.2⟩
  suffices h : Route (Edge n) (Body m n c (range d)) a b from h.ident all
  rcases (all a).mpr ha with h|⟨h,h',h''⟩
  · exact (one _ (Subset.refl _) b a ((all b).mpr hb') h hf.flip).rev
  rcases (body_split h'' b).mp ((all b).mpr hb') with hk|hk
  · exact through_inside h'' ⟨h,h',rfl⟩ hk hf (hb _ (he a h h')) hi (co _ (erase_subset _ _))
  · apply through_first h'' ⟨h,h',rfl⟩ hf (hb _ (he a h h')) hi
    exact fun x hx fx => (one _ (erase_subset _ _) b x hk hx fx.flip).rev

end WalkCover
end

section
namespace WalkCover
open Finset

/-- Each odd class keeps its original incident edges until its own block has
been inserted. Different classes may use the same even vertex. -/
def Port (m d : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  x%2 = 1 ∧ x ≤ m ∧ m < x+4*d ∧ (x/2)%d ∉ A

def Guard (n m d : ℕ) (A : Finset ℕ) (x y : ℕ) : Prop :=
  Edge n x y ∧ (Port m d A x → y ≤ m ∧ Fresh m (x+y)) ∧
               (Port m d A y → x ≤ m ∧ Fresh m (y+x))

theorem guard_expand {n m d r x y : ℕ} {A : Finset ℕ} :
    Guard n m d A x y → Guard n m d (insert r A) x y := by
  have mono (z : ℕ) (h : Port m d (insert r A) z) : Port m d A z :=
    ⟨h.1,h.2.1,h.2.2.1,fun he => h.2.2.2 (mem_insert_of_mem he)⟩
  exact fun e => ⟨e.1,fun h => e.2.1 (mono _ h),fun h => e.2.2 (mono _ h)⟩

theorem free_guard {n m d x y : ℕ} {A : Finset ℕ} (e : Edge n x y)
    (hx : ¬Port m d A x) (hy : ¬Port m d A y) : Guard n m d A x y :=
  ⟨e,fun h => (hx h).elim, fun h => (hy h).elim⟩

theorem new_port {m d r : ℕ} (hd : 1 ≤ d) (hm : 4*d ≤ m) (hr : r < d)
    (a : ℕ) : ∃ x, 1 ≤ x ∧ x ≤ m ∧ x ≠ a ∧ m < x+4*d ∧ x%2 = 1 ∧ (x/2)%d = r := by
  obtain ⟨x,hx,hx',ox,rx⟩ := StripMap.first_rep (m-4*d) hd hr
  by_cases ne : x = a
  · obtain ⟨y,hy,hy',oy,ry⟩ := StripMap.first_rep (m-2*d) hd hr
    exact ⟨y,by omega,by omega,by omega,by omega,oy,ry⟩
  exact ⟨x,by omega,by omega,ne,by omega,ox,rx⟩

theorem same_odd_class (x d i : ℕ) :
    ((x+2*d*i)/2)%d = (x/2)%d := by
  rw [Nat.mul_assoc, show (x+2*(d*i))/2 = x/2+d*i by omega, Nat.add_mul_mod_self_left]

theorem pad_log {n m : ℕ} (hn : 2^136 ≤ n) (hm : n ≤ 4*m) :
    Nat.log 2 n ≤ Nat.log 2 m+2 := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have h₂ : n < 2^((Nat.log 2 m).succ+2) := by
    rw [pow_add]; omega
  have h₃ := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) h₂
  omega

theorem hold_core {n m d : ℕ} (hn : 2^136 ≤ n) (hm : 10*m ≤ 9*n)
    (hd : d ≤ 8*(Nat.log 2 m+2)) {x y : ℕ} (hx : Core m x) (hy : Core m y)
    (e : Edge m x y) : Guard n m d ∅ x y := by
  have h₁ := low_width hn
  obtain ⟨he,hp,hf⟩ := e
  refine ⟨⟨he,hp,fun h => by unfold Core at hx hy; omega⟩,
    fun h => ⟨hy.2,hf (Or.inl ?_)⟩,fun h => ⟨hx.2,?_⟩⟩
  · unfold Port at h; unfold margin; omega
  · rw [Nat.add_comm]
    exact hf (Or.inr (by unfold Port at h; unfold margin; omega))

/-- The higher end connects to the old odd port using a shifted prime.
Its core partner uses a successor in the same class to reach the lower end. -/
theorem cross_edges {n m p d U r x y : ℕ} (hn : 2^136 ≤ n)
    (hp : p = m+n+1) (hm : 10*m ≤ 9*n) (he : m%2 = n%2)
    (hd : 1 ≤ d) (hu : d ≤ 8*(Nat.log 2 m+2))
    (hk : 4*d ≤ 2*d*U) (hk' : 200*(2*d*U) ≤ n)
    (prime : (p-2*d*U).Prime) (good : Fresh n (p-2*d*U))
    (lo : m < x+4*d) (hi : x ≤ m) (ox : x%2 = 1) (rx : (x/2)%d = r)
    (hy : y ≤ m) (ey : y%2 = 0) (hf : Fresh m (x+y)) :
    ∃ u v, Block m n (owner p d) r u ∧ Block m n (owner p d) r v ∧
      Edge n y u ∧ Edge n v x ∧ u%2 ≠ v%2 := by
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := hf d hd hu
  have hdiv : 8*d ∣ q-(x+y) := (Nat.modEq_iff_dvd' hq₁.le).mp hq₃.symm
  have hge := Nat.le_of_dvd (Nat.sub_pos_of_lt hq₁) hdiv
  have hdiv' : 2*d ∣ q-(x+y) := dvd_trans (show 2*d ∣ 8*d from ⟨4,by ring⟩) hdiv
  obtain ⟨k,hkq⟩ := hdiv'
  let u := x+2*d*k
  let v := p-2*d*U-x
  have eu : y + u = q := by
    unfold u
    rw [← hkq,← add_assoc, Nat.add_comm y x,Nat.add_sub_of_le hq₁.le]
  have ev : v+x = p-2*d*U := by unfold v; apply Nat.sub_add_cancel; omega
  have ev' : p-v = x+2*d*U := by clear * - ev hi hk' hp; omega
  have ou : u%2 = 1 := by unfold u; rw [Nat.mul_assoc]; omega
  have ov : v%2 = 0 := by
    clear * - hp ev' he ox hi hk'
    rw [Nat.mul_assoc] at ev'
    omega
  have lu : m < u := by clear * - eu lo hd hge; omega
  have lv : m < v := by clear * - ev hp hi hk' hm hn; omega
  have uu : u+margin n < n := by
    have hmarg := low_width hn
    clear * - hi eu hm hmarg hq₂ hn
    omega
  have uv : v ≤ n := by clear * - ev lo hp hk; omega
  have ho : owner p d u = r := by
    simp only [owner, ou, if_true]
    exact (same_odd_class x d k).trans rx
  have hv : owner p d v = r := by
    simp only [owner,ov,show ¬(0:ℕ)=1 by decide,if_false]
    rw [ev',same_odd_class,rx]
  have hl : u ≤ n := by clear * - uu; omega
  refine ⟨u,v,⟨lu,hl,ho⟩,⟨lv,uv,hv⟩,⟨by rw [ey,ou]; decide,?_,?_⟩,
    ⟨by rw [ov,ox]; decide,?_,?_⟩,by rw [ou,ov]; decide⟩
  · rw [eu]; exact hq
  · clear * - hy lu uu
    intro he'; omega
  · rw [ev]; exact prime
  · rw [ev]; exact fun _ => good

end WalkCover
end

section
namespace PrimeLayer
open Finset

theorem dense_count (B : Finset ℕ) (m H D N : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hB : ∀ x ∈ B, x < N)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x % m = y % m → x / m / H = y / m / H → x / m < y / m →
      y / m < x / m + D) :
    B.card ≤ m * (N / m / H + 1) * D := by
  have hinj : Set.InjOn (fun x => ((x % m, x / m / H), (x / m) % D)) (B : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
    have key : x / m = y / m := by
      rcases lt_trichotomy (x / m) (y / m) with h | h | h
      · have hlt := hpair x hx y hy h1 h2 h
        have hdvd : D ∣ y / m - x / m := (Nat.modEq_iff_dvd' h.le).1 h3
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · exact h
      · have hlt := hpair y hy x hx h1.symm h2.symm h
        have hdvd : D ∣ x / m - y / m := (Nat.modEq_iff_dvd' h.le).1 h3.symm
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    calc x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      _ = m * (y / m) + y % m := by rw [key, h1]
      _ = y := Nat.div_add_mod y m
  have hmaps : Set.MapsTo (fun x => ((x % m, x / m / H), (x / m) % D)) (B : Set ℕ)
      ((range m ×ˢ range (N / m / H + 1)) ×ˢ range D : Finset _) := by
    intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
    refine ⟨⟨Nat.mod_lt _ hm, ?_⟩, Nat.mod_lt _ hD⟩
    have := hB x hx
    have : x / m / H ≤ N / m / H := Nat.div_le_div_right (Nat.div_le_div_right this.le)
    omega
  have := card_le_card_of_injOn _ hmaps hinj
  simpa [card_product] using this

theorem dense_early (T : Finset ℕ) (m H D N : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hT : ∀ x ∈ T, x < N) :
    (T.filter (fun p => ¬ ∃ q ∈ T, q % m = p % m ∧ q / m / H = p / m / H ∧
      q / m + D ≤ p / m)).card ≤ m * (N / m / H + 1) * D := by
  apply dense_count _ m H D N hm hD
  · intro x hx; exact hT x (mem_filter.1 hx).1
  · intro x hx y hy h1 h2 _
    by_contra hc
    exact (mem_filter.1 hy).2 ⟨x, (mem_filter.1 hx).1, h1, h2, by omega⟩

theorem dense_late (T : Finset ℕ) (m H D N : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hT : ∀ x ∈ T, x < N) :
    (T.filter (fun p => ¬ ∃ q ∈ T, q % m = p % m ∧ q / m / H = p / m / H ∧
      p / m + D ≤ q / m)).card ≤ m * (N / m / H + 1) * D := by
  apply dense_count _ m H D N hm hD
  · intro x hx; exact hT x (mem_filter.1 hx).1
  · intro x hx y hy h1 h2 _
    by_contra hc
    exact (mem_filter.1 hx).2 ⟨y, (mem_filter.1 hy).1, h1.symm, h2.symm, by omega⟩

theorem dense_pair (T : Finset ℕ) (m H D N : ℕ) (hm : 0 < m) (hD : 2 ≤ D)
    (hT : ∀ x ∈ T, x < N) :
    (T.filter (fun p => (∃ q ∈ T, q % m = p % m ∧ q / m / H = p / m / H ∧ q / m + D ≤ p / m) ∧
      ¬ ∃ q ∈ T, ∃ r ∈ T, q % m = p % m ∧ q / m / H = p / m / H ∧ r % m = p % m ∧
        r / m / H = p / m / H ∧ r / m + 2 ≤ q / m ∧ q / m + D ≤ p / m)).card
      ≤ m * (N / m / H + 1) * D := by
  apply dense_count _ m H D N hm (by omega)
  · intro x hx; exact hT x (mem_filter.1 hx).1
  · intro x hx y hy h1 h2 _
    by_contra hc
    obtain ⟨q, hq, a1, a2, a3⟩ := (mem_filter.1 hx).2.1
    exact (mem_filter.1 hy).2.2
      ⟨x, (mem_filter.1 hx).1, q, hq, h1, h2, a1.trans h1, a2.trans h2, by omega, by omega⟩

theorem dense_wit {m H q p : ℕ} (hH : 0 < H) (h1 : q % m = p % m)
    (h2 : q / m / H = p / m / H) (h3 : q / m ≤ p / m) :
    p = q + m * (p / m - q / m) ∧ p / m - q / m < H := by
  constructor
  · have e1 := Nat.div_add_mod p m
    have e2 := Nat.div_add_mod q m
    rw [Nat.mul_sub]
    have : m * (q / m) ≤ m * (p / m) := Nat.mul_le_mul_left _ h3
    omega
  · have a1 := Nat.div_add_mod (p / m) H
    have a2 := Nat.mod_lt (p / m) hH
    have a3 := Nat.div_add_mod (q / m) H
    rw [h2] at a3
    omega

theorem dense_cost (m H D N L : ℕ) (hH : H = D * L) :
    m * (N / m / H + 1) * D * L ≤ N + m * H := by
  subst hH
  rw [Nat.div_div_eq_div_mul]
  have := Nat.div_mul_le_self N (m * (D * L))
  have e : m * (N / (m * (D * L)) + 1) * D * L
      = N / (m * (D * L)) * (m * (D * L)) + m * (D * L) := by ring
  omega

theorem dense_out (T B1 B2 B3 B4 B5 : Finset ℕ)
    (h : B1.card + B2.card + B3.card + B4.card + B5.card < T.card) :
    ∃ p ∈ T, p ∉ B1 ∧ p ∉ B2 ∧ p ∉ B3 ∧ p ∉ B4 ∧ p ∉ B5 := by
  by_contra hc
  push Not at hc
  have hsub : T ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 := by
    intro p hp
    simp only [mem_union]
    by_cases h1 : p ∈ B1
    · tauto
    by_cases h2 : p ∈ B2
    · tauto
    by_cases h3 : p ∈ B3
    · tauto
    by_cases h4 : p ∈ B4
    · tauto
    exact Or.inr (hc p hp h1 h2 h3 h4)
  have := card_le_card hsub
  have e1 := card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
  have e2 := card_union_le (B1 ∪ B2 ∪ B3) B4
  have e3 := card_union_le (B1 ∪ B2) B3
  have e4 := card_union_le B1 B2
  omega

/-- A repeated short difference and ordered translates at several scales. -/
theorem many (n t : ℕ) (S : Finset ℕ) (ht : 138 ≤ t)
    (hn : 2^69*t^9 ≤ n) (hS : n ≤ 4*t*S.card)
    (hall : ∀ p ∈ S, Odd p ∧ p ≤ 2*n) :
    ∃ p d u v W U P : ℕ,
      (1 ≤ d ∧ d ≤ 8*t) ∧
      (2 ≤ u ∧ 2 ≤ v ∧ 8*(u^2+v^2) ≤ W ∧ 4*W ≤ U ∧ U+2 ≤ P) ∧
      (128*t ≤ 2*d*U ∧ 200*(2*d*P) ≤ n ∧ 2*d*P ≤ p) ∧
      p ∈ S ∧ p + 2*d ∈ S ∧ p - 2*d*u ∈ S ∧ p - 2*d*u + 2*d ∈ S ∧
      p + 2*d*v ∈ S ∧ p + 2*d*v + 2*d ∈ S ∧
      p - 2*d*W ∈ S ∧ p - 2*d*U ∈ S ∧ p - 2*d*P ∈ S := by
  have ht1 : 0 < t := by omega
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2*n+1 := ⟨_, rfl⟩
  have hSN : ∀ p ∈ S, p < N := fun p hp => by have := (hall p hp).2; omega
  -- step 1: a common short difference 2d
  have hSb := dense_late S 1 (16*t) 1 N one_pos one_pos hSN
  have hSbc := dense_cost 1 (16*t) 1 N (16*t) (by ring)
  have hSb16 := Nat.mul_le_mul_right (16*t) hSb
  have hsplit := card_filter_add_card_filter_not (s := S)
    (fun p => ∃ q ∈ S, q % 1 = p % 1 ∧ q / 1 / (16*t) = p / 1 / (16*t) ∧ p / 1 + 1 ≤ q / 1)
  have hsub : S.filter (fun p => ∃ q ∈ S, q % 1 = p % 1 ∧ q / 1 / (16*t) = p / 1 / (16*t) ∧
      p / 1 + 1 ≤ q / 1) ⊆ (Icc 1 (8*t)).biUnion (fun d => S.filter (fun p => p + 2*d ∈ S)) := by
    intro p hp
    obtain ⟨hpS, q, hq, -, h2, h3⟩ := mem_filter.1 hp
    simp only [Nat.div_one] at h2 h3
    have a1 := Nat.div_add_mod p (16*t)
    have a2 := Nat.mod_lt p (show 0 < 16*t by omega)
    have a3 := Nat.div_add_mod q (16*t)
    have a4 := Nat.mod_lt q (show 0 < 16*t by omega)
    rw [h2] at a3
    obtain ⟨a, ha⟩ := (hall p hpS).1
    obtain ⟨b, hb⟩ := (hall q hq).1
    refine mem_biUnion.2 ⟨b - a, mem_Icc.2 ⟨by omega, by omega⟩, mem_filter.2 ⟨hpS, ?_⟩⟩
    rw [show p + 2*(b-a) = q by omega]
    exact hq
  have hsum := (card_le_card hsub).trans card_biUnion_le
  obtain ⟨d, hd, hdT⟩ : ∃ d ∈ Icc 1 (8*t),
      (S.filter (fun p => ∃ q ∈ S, q % 1 = p % 1 ∧ q / 1 / (16*t) = p / 1 / (16*t) ∧
        p / 1 + 1 ≤ q / 1)).card ≤ 8*t * (S.filter (fun p => p + 2*d ∈ S)).card := by
    by_contra hc
    push Not at hc
    have hne : (Icc 1 (8*t)).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
    have := sum_lt_sum_of_nonempty hne hc
    rw [← mul_sum, sum_const, Nat.card_Icc] at this
    simp only [smul_eq_mul, Nat.add_sub_cancel] at this
    nlinarith
  obtain ⟨hd1, hd8⟩ := mem_Icc.1 hd
  -- step 2: five bad sets in T
  obtain ⟨T, hTdef⟩ : ∃ T, T = S.filter (fun p => p + 2*d ∈ S) := ⟨_, rfl⟩
  rw [← hTdef] at hdT
  have hTS : ∀ p ∈ T, p ∈ S ∧ p + 2*d ∈ S := fun p hp => by
    rw [hTdef] at hp; exact mem_filter.1 hp
  have hTN : ∀ p ∈ T, p < N := fun p hp => hSN p (hTS p hp).1
  obtain ⟨L, hL⟩ : ∃ L, L = 4096*t^2 := ⟨_, rfl⟩
  have hL1 : 0 < L := by rw [hL]; positivity
  have hm : 0 < 2*d := by omega
  have c1 := dense_early T (2*d) (2*L) 2 N hm two_pos hTN
  have c2 := dense_late T (2*d) (2*L) 2 N hm two_pos hTN
  have c3 := dense_early T (2*d) (64*L^3) (64*L^2) N hm (by positivity) hTN
  have c4 := dense_early T (2*d) (256*L^4) (256*L^3) N hm (by positivity) hTN
  have c5 := dense_pair T (2*d) (256*L^4) (256*L^3) N hm
    (by nlinarith [Nat.one_le_pow 3 L hL1]) hTN
  have k1 := dense_cost (2*d) (2*L) 2 N L (by ring)
  have k3 := dense_cost (2*d) (64*L^3) (64*L^2) N L (by ring)
  have k4 := dense_cost (2*d) (256*L^4) (256*L^3) N L (by ring)
  have hX : 16*t*(2*(2*L) + 64*L^3 + 2*(256*L^4)) ≤ n := by
    have p3 : t^3 ≤ t^9 := Nat.pow_le_pow_right ht1 (by norm_num)
    have p7 : t^7 ≤ t^9 := Nat.pow_le_pow_right ht1 (by norm_num)
    have e : 16*t*(2*(2*L) + 64*L^3 + 2*(256*L^4))
        = 2^18*t^3 + 2^46*t^7 + 2^61*t^9 := by rw [hL]; ring
    omega
  have hmX : 2*d*(2*(2*L) + 64*L^3 + 2*(256*L^4)) ≤ n :=
    (Nat.mul_le_mul_right _ (by omega)).trans hX
  have hlt : 2*d*(N/(2*d)/(2*L)+1)*2 + 2*d*(N/(2*d)/(2*L)+1)*2
      + 2*d*(N/(2*d)/(64*L^3)+1)*(64*L^2) + 2*d*(N/(2*d)/(256*L^4)+1)*(256*L^3)
      + 2*d*(N/(2*d)/(256*L^4)+1)*(256*L^3) < T.card := by
    by_contra hc
    push Not at hc
    have hc' := Nat.mul_le_mul_right L hc
    have hKL : T.card * L ≤ 5*N + n := by linarith [k1, k3, k4, hmX]
    have i1 := Nat.mul_le_mul_left (512*t) hdT
    have i2 := Nat.mul_le_mul_left 128 hS
    have i3 := Nat.mul_le_mul_left 32 (hSb16.trans hSbc)
    have hsp : 512*t*S.card = 512*t*(S.filter (fun p => ∃ q ∈ S, q % 1 = p % 1 ∧
        q / 1 / (16*t) = p / 1 / (16*t) ∧ p / 1 + 1 ≤ q / 1)).card
        + 512*t*(S.filter (fun p => ¬ ∃ q ∈ S, q % 1 = p % 1 ∧
        q / 1 / (16*t) = p / 1 / (16*t) ∧ p / 1 + 1 ≤ q / 1)).card := by
      rw [← hsplit]; ring
    have hnt : 1000*t ≤ n := by
      have : t ≤ t^9 := Nat.le_self_pow (by norm_num) t
      omega
    rw [hL] at hKL
    linarith
  obtain ⟨p, hpT, n1, n2, n3, n4, n5⟩ :=
    dense_out _ _ _ _ _ _ (lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add c1 c2) c3) c4) c5) hlt)
  have g1 := of_not_not (fun hc => n1 (mem_filter.2 ⟨hpT, hc⟩))
  have g2 := of_not_not (fun hc => n2 (mem_filter.2 ⟨hpT, hc⟩))
  have g3 := of_not_not (fun hc => n3 (mem_filter.2 ⟨hpT, hc⟩))
  have g4 := of_not_not (fun hc => n4 (mem_filter.2 ⟨hpT, hc⟩))
  have g5 := of_not_not (fun hc => n5 (mem_filter.2 ⟨hpT, g4, hc⟩))
  obtain ⟨q1, hq1, a1, a2, a3⟩ := g1
  obtain ⟨q2, hq2, b1, b2, b3⟩ := g2
  obtain ⟨q3, hq3, c1', c2', c3'⟩ := g3
  obtain ⟨q4, hq4, r, hr, d1, d2, d3, d4, d5, d6⟩ := g5
  have w1 := dense_wit (by omega) a1 a2 (by omega)
  have w2 := dense_wit (by omega) b1.symm b2.symm (by omega)
  have w3 := dense_wit (by positivity) c1' c2' (by omega)
  have w4 := dense_wit (by positivity) d1 d2 (by omega)
  have w5 := dense_wit (by positivity) d3 d4 (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = p/(2*d) - q1/(2*d) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = q2/(2*d) - p/(2*d) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = p/(2*d) - q3/(2*d) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = p/(2*d) - q4/(2*d) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = p/(2*d) - r/(2*d) := ⟨_, rfl⟩
  rw [← hu] at w1
  rw [← hv] at w2
  rw [← hW] at w3
  rw [← hU] at w4
  rw [← hP] at w5
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have hW1 : 64*L^2 ≤ W := by omega
  have hU1 : 256*L^3 ≤ U := by omega
  have hUP : U + 2 ≤ P := by omega
  have hu' : u ≤ 2*L := by omega
  have hv' : v ≤ 2*L := by omega
  have hP' : P ≤ 256*L^4 := by omega
  have hW' : W ≤ 64*L^3 := by omega
  have huv : 8*(u^2+v^2) ≤ W := by
    have := Nat.pow_le_pow_left hu' 2
    have := Nat.pow_le_pow_left hv' 2
    have e : (2*L)^2 = 4*L^2 := by ring
    omega
  have htL : t ≤ L^3 := by
    have : t ≤ L := by
      have := Nat.le_self_pow (two_ne_zero) t
      omega
    exact this.trans (Nat.le_self_pow (by norm_num) L)
  have hdU : U ≤ 2*d*U := Nat.le_mul_of_pos_left U hm
  have hdP : 2*d*P ≤ 16*t*(256*L^4) := Nat.mul_le_mul (by omega) hP'
  have e60 : 16*t*(256*L^4) = 2^60*t^9 := by rw [hL]; ring
  refine ⟨p, d, u, v, W, U, P, ⟨hd1, hd8⟩, ⟨hu2, hv2, huv, by omega, hUP⟩,
    ⟨by omega, by omega, by omega⟩, (hTS p hpT).1, (hTS p hpT).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show p - 2*d*u = q1 by omega]; exact (hTS q1 hq1).1
  · rw [show p - 2*d*u = q1 by omega]; exact (hTS q1 hq1).2
  · rw [show p + 2*d*v = q2 by omega]; exact (hTS q2 hq2).1
  · rw [show p + 2*d*v = q2 by omega]; exact (hTS q2 hq2).2
  · rw [show p - 2*d*W = q3 by omega]; exact (hTS q3 hq3).1
  · rw [show p - 2*d*U = q4 by omega]; exact (hTS q4 hq4).1
  · rw [show p - 2*d*P = r by omega]; exact (hTS r hr).1

end PrimeLayer
end

section
namespace WalkCover
open Finset

/-- All unions of blocks can be spliced into a core path without changing
its endpoints. Hold one edge per unprocessed odd position in reserve. -/
theorem attach {n m p d U : ℕ}
    (hn : 2^136 ≤ n) (hp : p = m+n+1) (hm : 10*m ≤ 9*n) (he : m%2 = n%2)
    (hd : 1 ≤ d) (hu : d ≤ 8*(Nat.log 2 m+2)) (low : 4*d ≤ m)
    (hk : 4*d ≤ 2*d*U) (hk' : 200*(2*d*U) ≤ n)
    (prime : (p-2*d*U).Prime) (good : Fresh n (p-2*d*U))
    (hB : ∀ r < d, Both (Edge n) (Block m n (owner p d) r))
    (ih : Ready m)
    (A : Finset ℕ) (hA : A ⊆ range d) :
    Covers n m (Body m n (owner p d) A) := by
  intro a b ha hb hf
  suffices h : Route (Guard n m d A) (Body m n (owner p d) A) a b from
    h.relax (fun _ _ _ _ e => e.1)
  induction A using Finset.induction_on with
  | empty =>
    have hf' : Fit m a b := by unfold Fit at *; rw [he]; exact hf
    have g := (ih a b ha hb hf').relax (S:=Guard n m d ∅) (fun _ _ => hold_core hn hm hu)
    exact g.ident (by simp [Body])
  | @insert r A hr ihA =>
    have sub := insert_subset_iff.mp hA
    have rd := mem_range.mp sub.1
    obtain ⟨x,hx,hx',ne,lo,ox,rx⟩ := new_port hd low rd a
    have px : Port m d A x := ⟨ox,hx',lo,rx ▸ hr⟩
    have nx : ¬Port m d (insert r A) x := fun h => h.2.2.2 (mem_insert.mpr (Or.inl rx))
    let V := Body m n (owner p d) A
    let W := Block m n (owner p d) r
    have sep : ∀ z, V z → W z → False := by
      rintro z (h|h) ⟨hz,_,e⟩
      · exact (not_lt.mpr h.2 hz)
      · exact hr (e ▸ h.2.2)
    have nw (z : ℕ) (hz : W z) : ¬Port m d (insert r A) z :=
      fun h => (not_lt.mpr h.2.1 hz.1)
    have eq (z : ℕ) : V z ∨ W z ↔ Body m n (owner p d) (insert r A) z := by
      rw [body_split (mem_insert_self r A),erase_insert hr]
      exact or_comm
    refine Route.ident ((ihA sub.2).put x (Or.inl ⟨hx,hx'⟩) ne sep
      (fun _ _ => guard_expand) ?_) eq
    intro y _ e
    have ey : y%2 = 0 := by have hy := e.1.1; omega
    obtain ⟨hy,hf'⟩ := e.2.2 px
    obtain ⟨u,v,wu,wv,eu,ev,opp⟩ :=
      cross_edges hn hp hm he hd hu hk hk' prime good lo hx' ox rx hy ey hf'
    have ny : ¬Port m d (insert r A) y := fun h => by have := h.1; omega
    exact ⟨u,v, free_guard eu ny (nw u wu),
      ((hB r rd).2 u v wu wv opp).relax fun w z hw hz f => free_guard f (nw w hw) (nw z hz),
      free_guard ev (nw v wv) nx⟩

theorem inward {n m : ℕ} (hn : 2^136 ≤ n) (hm : n ≤ 4*m) : Inward n m := by
  intro x h hu a
  obtain ⟨y,hy,hy',e,z,hz,hz',f,ne⟩ := two_inward hn hm x h hu
  by_cases hya : y = a
  · exact ⟨z,⟨hz,hz'⟩,f,by omega⟩
  exact ⟨y,⟨hy,hy'⟩,e,hya⟩

end WalkCover
end

section
namespace WalkCover
open Finset

/-- The strong induction step. All required primes follow from a count in a
single middle interval. In particular there is no fixed prime gap hypothesis. -/
theorem large_layer {n : ℕ} (hn : 2^138 ≤ n)
    (ih : ∀ m : ℕ, 2^136 ≤ m → m < n → Ready m) : Ready n := by
  have hlow : 2^136 ≤ n := by omega
  have tpos : 138 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  obtain ⟨S,hcard,hs⟩ := middle_band hlow
  have key (z : ℕ) (hz : z ∈ S) : 2 < z ∧ Nat.Prime z ∧ Fresh n z := by
    obtain ⟨h,_,h'⟩ := hs z hz
    exact ⟨by omega,h'⟩
  have props (z : ℕ) (hz : z ∈ S) : Odd z ∧ z ≤ 2*n := by
    have ho := (key z hz).2.1.eq_two_or_odd
    have := (key z hz).1
    have := (hs z hz).2.1
    rw [Nat.odd_iff]
    omega
  obtain ⟨p,d,u,v,W,U,P,⟨hd,hd'⟩,⟨hu,hv,hw,hU,hP⟩,⟨hk,hk',hkp⟩,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    PrimeLayer.many n _ S tpos (big_log hlow).2 hcard props
  let m := p-n-1
  obtain ⟨plo,phi,_⟩ := hs p h₁
  have hp : p = m+n+1 := by unfold m; omega
  have hm : n ≤ 4*m := by omega
  have hm' : 10*m ≤ 9*n := by omega
  have he : m%2 = n%2 := by
    have h := Nat.odd_iff.mp (props p h₁).1
    omega
  have hsize : m+20*d*P ≤ n := by
    rw [show 20*d*P = 10*(2*d*P) by ring]
    omega
  have holes : ∀ r < d, Both (Edge n) (Block m n (owner p d) r) := by
    refine block_map hp he hd hsize hu hv hw hU hP ?_
    intro q hq
    apply key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with e|e|e|e|e|e|e|e|e <;> rw [e] <;> assumption
  have leg := (key _ h₈).2
  have shift := Nat.mul_le_mul_left (2*d) (show U ≤ P by omega)
  have pad := pad_log hlow hm
  have w := low_width hlow
  unfold margin at w
  exact glue (owner p d) (by omega : m ≤ n) (fun x _ _ => Nat.mod_lt _ hd)
    holes (inward hlow hm)
    (attach hlow hp hm' he hd (by omega) (by omega) (by omega)
      (by omega) leg.1 leg.2 holes (ih m (by omega) (by omega)))

end WalkCover
end

section
namespace WalkCover.Cert
open BigRungs

/-- Cover many possible strip periods with one multiplier, then check just
one prime successor for that multiplier. -/
def bases : List ℕ := [2566895822487751441692031064438400, 2559737441130630396226269537057360, 2058113480571735716879429882525820, 1872246966797660347210605755907732, 1708245395283902656554378032809320, 1627506103848003218498847758973390, 1568217734992216990206428761914840, 1440732829400383914916694486398800, 1336130947927687198510802580638854, 1309406053076103296862420367761060, 1208736803618978531327345405803313, 1055169307117544012143121685740544, 1052739958906068975679652194500114, 994532023633831771960890484305000, 840957145477880481596590429825440, 493876237361088946289237845614305, 452640196492658184078081889568784, 436714734434201161926942397584400, 7790080874785486279870649]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem hits (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 1120) : ∃ y ∈ bases, d ∣ y := by
  have h : ∀ i : Fin 1120, bases.any (fun a => a % (i.val+1) == 0) = true := by
    decide +kernel
  obtain ⟨y,hy,hd⟩ := List.any_eq_true.mp (h ⟨d-1,by omega⟩)
  change (y % (d-1+1) == 0) = true at hd
  rw [Nat.sub_add_cancel hl] at hd
  exact ⟨y,hy,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)⟩

def aligned (q : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | b::bs, z::zs =>
    decide (q < z ∧ z ≤ q + 2^136/100 ∧ z%(8*b) = q%(8*b)) && aligned q bs zs
  | _, _ => false

theorem aligned_ok (q : ℕ) (bs zs : List ℕ) (ha : aligned q bs zs = true)
    (b : ℕ) (hb : b ∈ bs) :
    ∃ z ∈ zs, q < z ∧ z ≤ q + 2^136/100 ∧ z%(8*b) = q%(8*b) := by
  induction bs generalizing zs with
  | nil => simp at hb
  | cons a as ih =>
    cases zs with
    | nil => simp [aligned] at ha
    | cons z zs =>
      simp only [aligned, Bool.and_eq_true, decide_eq_true_eq] at ha
      rcases List.mem_cons.mp hb with h|h
      · subst a
        exact ⟨z,List.mem_cons_self,ha.1⟩
      obtain ⟨w,hw,e⟩ := ih zs ha.2 h
      exact ⟨w,List.mem_cons_of_mem _ hw,e⟩

def test (q : ℕ) : List ℕ → Bool
  | [] => false
  | a :: zs => (q == a) && aligned q bases zs

theorem accept {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138)
    (q len data : ℕ) (h : test q (stack data len) = true) : q.Prime ∧ Fresh n q := by
  have hg := good_stack data len
  generalize stack data len = l at h hg
  cases l with
  | nil => simp [test] at h
  | cons a zs =>
    simp only [test, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl,h⟩
    refine ⟨hg _ List.mem_cons_self, ?_⟩
    intro d hl hd
    have hb : Nat.log 2 n ≤ 138 := by
      have h' := Nat.log_lt_of_lt_pow (show n ≠ 0 by omega) (show n < 2^139 by omega)
      omega
    obtain ⟨b,hb',db⟩ := hits d hl (by omega)
    obtain ⟨z,hz,h₁,h₂,h₃⟩ := aligned_ok _ bases zs h b hb'
    have eq : z ≡ q [MOD 8*b] := h₃
    exact ⟨z,hg _ (List.mem_cons_of_mem _ hz),h₁,by omega,
      Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left _ db) eq⟩

def Seeds (n p : ℕ) : Prop :=
  ((p-4).Prime ∧ Fresh n (p-4)) ∧ (p.Prime ∧ Fresh n p) ∧
  ((p+2).Prime ∧ Fresh n (p+2)) ∧ ((p+6).Prime ∧ Fresh n (p+6))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle0 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 142864148928086804500463195184153557059691 := by
  exact ⟨
    accept hn hu 142864148928086804500463195184153557059687 911 0xee6300020003000300e968d7ab05ed6600020003001100170017a5dded63000200030007002b2903ed62000200070007002b0035ebe300020003ecea0002000200020003510dede300020003000305bf0ae71981ef630002000300030035004f0757ebe20002000b705751cbec630002000300051e4dec620002000700c100fbecf3000200030199f063000200020002000200020002000200020002000500a703d1edeb0002000200020003000d0017ede300020003001f0029ecea000200020003002f0269ec62000200030003ede500020002000200020003004300d3efe60002000200020002000200020002000b000d001306bbece5000200030003eee2000200020003000500070007000704bdebe500020923132ded6500020003000700e5ec6700020003001feb620002ede30002000200020002000200050f31ebe200020002eced0002000200030007ed63000200020002000d02e7ee6b000200020002000200020003000501f3ed650002000300e97f61ee670002000200020002000300031c27eee3000200020002000200050007000b00171ab1ef7d00020002000200030007000b00b50e6b274dec6200020002004303a9ede300020003000300030025ec620002000b000dec6300020003000bece3000200020002000debe200020002ec6200020003002b2159ece30002000300070151ed62000200030017001d6db7ebe20002002bebe200020175ee63000200020002000200050007009701dfef6300020003000300030003002b0065ece300020002000200a300c5ec6600020005000d2629ece700020011003bec76000200020003ece600020005000700590083eee3000200020002000500050007003b0119ec6200020035004f00a3ed630002000300030003eee5000200020002000200030003000d0017018dede5000200020002000300030139ed63000200030007000b0011ed6d0002001307c33325ebe2000204191159ed62000200020003006d00b50191ece50002000300030013ee6a00020002000200030011003d06bbebe50002010fef63000200020002000200020002000500051271ed630002000200020007ece500020003000d004f00bfece2000200020007ed670002000200020003000d0445ece600020003000500c1028dec650002ee65000200020002000200020003006700e3ee6f000200020002000200020003031dede300020002000200050005000b00a3ebe200020239ed6200020002000300030003ef76000200020002000200030005000701b70239ee6600020002000300030017002b01e70511eeea0002000300030007002900b5023b0713eee30002000200020002000500070017001def63000200020002000200020002001107e1ec650002001d01eb0329ede500020002000200020003004fee6500020002000300070007000b000b001dece500020923ee62000200020003000b001f002f003b0125ed62000200050061009726155f27ede50002001f00e900f100fb01150443ef6b00020003000300050047004f08c308e1ef67000200030003000300030003000500070013003bee63000200030003000300474253ec630002000200071645ed65000200020003000303292593ed6500020003000d00710239ece20002000200030005ece50002008b03b3ed6500020002000200020003ed62000200020003004f009d0e1dece30002000300071a93ec7100020003038fec620002000301256367ee6300020003003d0257456176b7ece30002000300250185ebe70002003b70f9ece500020007000d0eefec6200020007013debe300020003edf600020002000300050005000b0043ede30002000300030003ece70002000500050029ec6300020003004901cdede200020003000300030011001dece500020003000700070751ec6200020002001deced00020005000701f7ec650002000d2353ec62000200020511ec630002000300050b65ee630002000300030003000d01d3ebe700020005ec6300020003000744fbed66000200020003000d0047ee65000200020002000200030025ede2000200020003000300050047ede20002000200030003000500050065ece700020007002590e9eded00020002000200030005000500dfec63000200030003ede2000200030007000d04cfebf10002001798ddede2000200020017001f0029ed66000200020003000b01c1949fec62000200020003edef0002000200020003000b5197ec620002000300df0119ebe50002eb650002ed6d000200050005002f00adebe200020002ebe3000200032ddfed6200020002000300050059ec62000200020003ece5000200b50107eefa0002000200020002000300050011001f0175ee650002000200020002000300078c7bebe2000200290445ece6000200030003ece2000201150115078bece30002000300050007ebe200020003ec620002000504a908e1ed62000200020065013debe200020002ece2000200020003004701c1ebe200020283ec650002001300170de7 (by decide +kernel),
    accept hn hu 142864148928086804500463195184153557059691 906 0xed62000200050017002b0097ece2000200051709ebea0002000bee6d0002000200020003000500130013a673ece300020003004f008bee660002000300050007000d008900b5ede300020003000300050005000d05fbec62000200050017ec6a0002000debe2000200131253ee62000200020003001f00430779ed7100020002000200030005ec6200020007001f00adee63000200020002000500a3010704a9ecef00020003000300a3cb09ec6200020005ed6300020003000300050011003bec6300020003eb620002c2bdec65000200070013ec6500020011ee63000200030003000300030007009debe2000200032ce3edea00020002000200020003006bec6d00020005555bed6200020002000b000b0029006bece20002000500170097ede300020002000200021003ec62000200070907ede200020002000b000b00110c8912dfec670002000501cfece30002000300070061ece30002000300070007ebe50002000debe5000200071d69ece200023aa9ec63000200020002ec62000200050007ec6b0002000300053a31edea000200020002000301190377ece300020003002f005900d3ece200020002022d0e2fed630002000200020017006b0eb7ed62000200050017001d0047ece200020002000d089bee630002000300030003001702bdebe200020002ebe30002000346c9ed65000200030007006560bbee670002000200050005000d000d0013ed6c0002000300030005001d004fed66000200050017ec6300020002000230cbeb650002ebe2000206dfdf1fed630002000200025135ed6600020002000300070007009dee670002000200020003000300350509edea0002000200020003000d01af05f3ed620002000500110107ece300020003000501b1ed630002000200020002003572f5eeeb0002000200020003000300030005ec6200020002001dede70002000200020005002901b101c1ed6500020007002b00b500d329edeee20002000500070007002b00e5ed620002000200030003001716dbed6200020002000300130025ece200020003000500055293ec66000200030005ed620002000200050257eb620002ece300020002000200070503ebe7000204930761ede20002000d0025002b817fed6200020002000300070e2fec62000200030f67ed630002000200020005000501afede2000200020005000b00470e87ecf30002000300030011ece700020005000500076929ed62000200050107ebe200020005ee6b0002000200020002000300070007040fed6300020002000200050049ece300020003000303fb0655ed620002000200130133ec6200020003001d5453ece20002000200030013ed630002000300030003003d0185ece200020005ec710002000500b500d3ece300020003000b0059ece200020002000300350133ed63000200020002024bece300020002000200021393ec620002001f0949ebe200020007ec77000200490107ef670002000200020002000200020003000500110043eb620002ede20002000200050005ec62000200020035102bed6500020007009701c903378321ece30002000300030017ede200020002000300110029022debe200020002ece2000200020003013dece3000200030011001701bbee6200020005000500050101ebe200020002edee0002000300030007000700078425edf3000200020002000300050007ece300020003000b0017ec6200020002009d02d7ece2000200020003ece300020002000d00490679efe3000200020002000200020002000200020002011901a5ee62000200050017002b003beb650002ae6bece30002000200070007157fee620002000200030049010f1147ece200020003001d00a70185ec66000200070011ed73000200030005000500070359ee62000200050011002bebe20002000786b7edf10002000200020003000300130083ed63000200030003000b0047ec7100020005000b8d71ece600020003000b23ddece200020003000d13d541abef62000200050005000500050005000dece2000200030011001f04e1ece20002000200050005eeeb00020002000200030003000500070029ec63000200020002685debe20002007fec650002000d00e5ec62000200435fe39e51ec6200020137eb620002ece20002000200050017ec620002000300b35e69ed63000200020002ee630002000200020002000200020007045dece70002000200020003ee62000200020003000300030013009501c1ebe300020003ed62000200020005000503d7ed63000200020002001d00490049ede20002000300050949ec620002000500254f75ece200020002013701614b1fef62000200020003000300030017010702f9121fede20002000200030007001100110233ede300020003000500470191ec650002010d014bece200020002000300d32683ece200020017ec6300020003001f0151ec6300020003003b044ff0e60002000300030003000300030003000300030003000700171499 (by decide +kernel),
    accept hn hu 142864148928086804500463195184153557059693 977 0xece50002000200032309f16b00020002000200020002000200020002000300070841ebe2000200028d85edea00020002000300030005000d01b7ec65000200110655ebe300020003ece20002000b000d1d63ec620002000200530cfbece2000200020003ede50002000200020003008b01b7eb620002ece300020002000d000ded66000200030003000302dd0821eee300020002000200020002000b015bed62000200020003000300030665ede30002000200020002000b0125ed6200020002000300030005ece3000200030005003d00c7ede2000200020003000d1e8f348bed630002000200020949ee620002000200030017001f00fb0161149fed660002000200020005ed6e000200020002000200030943ee62000200030003000300050013003b0053ee6b00020002000301a3ed620002000200030007002f4451ec620002000700675d41ec620002003514cb20e3ece50002000300030a75ec65000200070013ec6200020005001d02a5ee6200020002000300030003ec6200020007002f378dece20002000300031723ec620002007f00df1bd1ee6600020002000200050007002f0859ece20002000203290b3f3103ece20002000200030049eee30002000200020002000200173afdedee000200020002000300030005ece200020002000300f1ece3000200020005001103f1ec6d00020005ed62000200020003000d001f025fece2000200030007000dec620002000205e7ebe5000200077655ede20002000200033491ebe500020003ed6300020002000200020005ece20002000200050007eee300020002000200020002000200070007007febe200020002ee6d0002000200020002000300030003ece2000200020013002b0c31ece3000200030003ec6b00020005003502cfec63000200020002ece200020007003500490277ede20002000200030011ebe5000201259133ed6500020002000200030011ed62000200020003000304ebece200020002000b00170427ec650002001fef890002000200020002000200030007000b00130097ece3000200020002006debe20002001777b3ede20002000200030049eb650002eb650002ece200020005000500530133ebe200022b8d3a31ece20002000200070011ed63000200020002002901a5ece3000200030151ec63000200030003b713ebe20002001f3623ee620002000200030003ec66000200020003eceb00020002000300c50101ede200020003000500050005000ded6a0002000300030005000b0133ece30002000300050e7def6a0002000200030003000300030005000b000d000dece200020007007f29d57075ee62000200020003091d21b34109ee6d00020002000200030003000b0c913d21ece50002010102a5eee70002000200020002000200020003000500e9ebe50002002fed660002000200030003001100c7ece20002000200dfede3000200020002000700110011ec6b0002000b00110c41ed6200020007001100c1ebe20002000d118dee63000200020002000200020005eb620002f0e30002000200020002000200020002000200020002000200130029ed630002000200020002001debe2000200e53899ee660002000200030007000b0067010dec650002001fece2000200110011023b2327ee6c00020003000500070043ec6e0002000300054a5dec660002000200037c69ed63000200030003000300291169ede20002000200030017002b00bfece700020005003d00a3ede600020002000300050017ec62000200020005ec65000200970455ede50002000200020003000b000b00e5eb770002ebe200020025ece3000200020002017bece500020007000d002f68efee620002000200030003edec00020003000300030005000d03fdebe2000205adb1f5eeed000200020002000300050005000500ad017febeb0002ec63000200020002ede30002000200020002000200650463ec6200020003023bee620002000200030003000500050005002fed62000200020003ece500020002000301330329ece30002000200020011ec62000200030005ede30002000300030003000700110017ede20002000200030029efe3000200020002000200020002000200020005002bee6300020002000200020002000500050239ec6d0002000300051093ec63000200030007ec6600020003000b05f3ede2000200020003001d00a3ece5000200030003000702bdee6b0002000200020003000716d3222bece6000200051af3c6dded620002000300030029021dede6000200020003000d00110013002fede2000200020003ece30002000200020005ece3000200030007000d0355ee6200020002000300030005002b00e9ef7700020002000200020003000300050005000b0011eb620002ede6000200020002000200050007ebe200020002ed62000200020003000b001f0035eb650002ed66000200050007002909779829ede200020002002f2141edeb00020002000300070013001702f5ec63000200030c11685dede6000200030005001306cd07bbece3000200020005010ded630002000300030007000b01bbed620002000200030599ed6b00020002000200030007ebe20002065beb650002ec620002001300170805eee60002000300030007000d1a6b7b37efe70002000200020002000200020002000300030003002bee620002000200030003000300030005c4a5 (by decide +kernel),
    accept hn hu 142864148928086804500463195184153557059697 962 0xeee300020002000200020007003b582bec62000200030005ece60002000500051ea1edf30002000200020003000500070059ece500020003000dece20002000300030083014bede5000200020002000300030003ec6300020003673febe200020005cc0dede3000200020002000200072395ede5000200020003002b00d30527ebe200020003ec620002000ded6200020002000301b102812e2def6300020002000200020005001f005300e300fb34e1ef6300020002000200020007002b003b6c8fed6700020002000200020003ee62000200020005000d001300250755ec630002000300050c11ede60002000300050005000500dfede2000200030003000d0049006d94b5eee600020002000200020007003b026b04a3ee770002000200020003000b009ded6700020005001d001f04fd2cadece30002000300030005ed6300020002000200f10199ebe700020007ece3000200020011004f03f5ed630002000200020002000dee66000200020003000300031b41ebe2000200c7ebfd00020089ec620002000300171169ee6c00020003000300030005004902a5ece30002000300110823ec6200020005002bed62000200030007000d001104b1ede300020002000200020007000def66000200020003000500050005001d9d61f0e30002000200020002000200020002000200020013006100970623edf300020002000200030005ede30002000300030003000d000d0a49ee6700020002000200020003000500491357eee30002000200020002003b004fece20002000300030005049dece20002000200030003ec62000200030003ed66000200020002000d003b0283ebf70002eb620002ece30002000200020007ec6200020007000718aded62000200020003000b0017ef670002000200020002000200030005001301df0ef9ee6300020002000200020007092febe500020ad9ecf100020003000300710233ede200020002000300054adbeb650002ece500020007001101990529ed63000200020002000245bbebe200020003ebe2000200290805eee3000200020002000200352c77ec62000200020005eb670002eb67000282c7ece2000200070029003b5345ebe20002ece20002000200030083010dec63000200020002ede600020002000200020005032beee30002000200020005000500050007002f0035f063000200020002000200020002000200020007ece20002000300030003ece3000200030003000371d1ece30002000300030003eee5000200020003000300030007001300670097ed63000200030005003d00c7ede7000200050005001700170017ece60002000200030005ed63000200020002000200e5063deee30002000200020002010dece200020002000b001100c7ebe50002002513ebec67000200170017eb620002ece2000200020007000b0137ede50002000200020002000300c1ec62000200020003ec63000200020005ec62000200c50259ece200020002000300ef078bee660002000200020007003bed63000200020002000d001f024bee6500020002000200020002000b002bede70002000300030005001302ddafb7ee650002000200020003000700070035ed62000200030003062f0cb3121ded630002000200020002871dede2000201af029502d706fb65a1edee000200050007006d007fec6d0002000300053745ece200020002000300616d5df0630002000200020002000200050007062fece2000200030005000b00e5ed670002000200020002000339e5ece20002000200131e6dec62000200030003ede6000200020002000500070007001fece300020003000d0017eb650002ece200020011001d02b303b3ee63000200020002000200070007ece3000200020002000ded630002000200020002ede30002000200020007000700530133eee50002000200020002000200020025003b118ded6d00020005000500b5ed6b0002000500070007000d004fed62000200020003006103350fadeee3000200020002000200072ddfece20002000200030089161bec62000200030003ece3000200020002007fec620002000700596d7bee710002000200020002000200030005ed6200020003000700110011ede5000200020003001d001f00b50647ede5000200020002000300070071eded00020013004f01fded63000200030003000300030bc3ece200020002000d00fbec620002001d001d0029ef630002000200020002000200050007010d103ded63000200030005002b00350083ed6300020002000200020007eef700020002000200020003000b033beb650002ebe7000200118c53ee6d0002000200020003000300070071ebe20002051bec62000200030067ece2000200020003ebe70002000bedf1000200020002000200030007080febe300020003ece200020002000501b10557ef6d00020002000200020003000700830107ed6300020002000204b11c3dd981ece70002002b004fece200020003000b00297415ede3000200020002000200020007ec620002002f01c9025ff06500020002000200020003000300031b2580e1ec6200020002000d05bfece6000200020003000d3fadede50002000200020003002504cded62000200020005000500fbf063000200020002000200020002000200020007000b001f01bb (by decide +kernel)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle1 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 185950162096874888397428285795247485126327 := by
  exact ⟨
    accept hn hu 185950162096874888397428285795247485126323 931 0xede200020003001300490449ed620002000300030003020903d7ee67000200030005000700070013c2e3ebe300020003ed6200020002000b013debe200020002ec6300020003000b1e89ec650002000d001f0ed5ef63000200030013004904492c2febe2000200024e19ec62000200030007b855eb620002ed63000200020002001f011b01d3ede70002000300050007001f002febe200020002ec620002000200032e19ece2000200030003ede50002000200020003001d002b002fede30002000200020007ee660002000200030003000500170017003bede500020002000200020003083f0bddede200020002001100110313ece2000200020003000b0d69ece2000200030007000d0151ec6300020003ede5000200020003000300030007ec6200020002001fec6a000200030071ecec000200030005004775d9ed6b0002000b000b06ad11c5ede200020003000300030011003bede6000200020003000300070017ece50002000200020003eceb000200020003000718e5ed6300020003ec63000200030007ede500020002000200020003001700dfec6700020005000b9ac7ec6e000200050049ec6300020003000deee300020002000200020002000200020002eeff000200020002000200030005000500050011ed63000200020005000b315dece600020003000503cb164fede3000200030013ed73000200020002000300070191ee63000200020002000200020002001d0047ec6300020003004701cdece20002000300070013eceb0002000300350ad9ec6200020002001dece700020007003b0425eceb00020005000b00e3020bed620002000300035083ece30002000300030003edf100020002000200030007026bcd63ec62000200020003ebe300020003ece3000200020002ebe200020002ec63000200030125ec6200020007000b04e1eee50002000200020002000300170029006bed6b0002000b000b000b000d000dece200020003000d263ff17a00020002000200020002000300030003000b0029003b00c1010fed660002000200030005ece200020002000b000dece2000200020005001f1c73ece20002000d000d4eb5ece3000200020005003500b5ed6c0002000300070011b2f9ef66000200020003000300030101af27b5dfef6600020002000200020002000200050005000d0013ee6300020002000200020002002500c7ece30002000200250067ece2000200020003000d01bbede20002000d0013011bece20002000300030683191bee66000200020003000300030007000debe200020002ece20002000300070007ec620002000d002b006bec620002004302a5ed6200020003000b000b18c72ea5ece20002000300030003ed620002000700070097ec6300020003000dede30002000200020005000501f7ebe2000200033413ed6200020002000500130017ed6b0002000300050011ece300020002000200078ba3ece700020003000b0011efed000200020002000200020002000300030003001d02e3ed6200020013001fa331ece20002000300071e6debe2000200025a9dec63000200037ef1ece2000200020003ec62000200020003ece300020003000300c100c5ec620002000530a3cb3bede3000200030013021d0827ee630002000200020002000200020013018ded620002000d0095ec6300020003000521afece2000200020007010d0125eb6b0002eb620002ed6300020002000200026439ec62000200020003ebe200020002430fede20002000300050005000b0013ece2000201190259ed6200020002002f00470655eced00020002000200030c41ece20002000200c7ee73000200020002000300030003000d001fee620002000200030003000300290c072c93ed6200020003000d0025ed6200020002000b0025014b10a3ede3000200030007002b009dec630002000301fd2d9ded6600020005000500050011ece200020002003b0067ec6200020067011b01cdec6200020003ef66000200020002000200050013002900352af1ebe20002107b6b57ece2000200030007ec63000200030d0fed62000200030007000700070025eb620002ed63000200020002000d1f7585d3ebe20002043fec620002016fece7000200070035009713ffecea0002000200020003ece20002000200e5ed6300020003000300050035ebe200020011366dec63000200033b21edeb000200020002000200030005ec6300020003000b0b1bed63000200030017001f1391ed620002000b00250035ed6200020002000300050005ede200020002000300130047010f0859ede2000200050005007113ed2077ec670002000300071bc5ebe20002002bede200020259032b04e1ed62000200020007000d002b058fede50002000200020003009d017fec660002000700470061ed6500020003000300070257ede20002000200030007001300430047ede60002000500130059009707cfece200020bb7ece30002000200020002ece30002000300030007094deb620002ee63000200020002000500070007004741b7ef710002000200020002000200030005000b00dfece300020003000300290137 (by decide +kernel),
    accept hn hu 185950162096874888397428285795247485126327 855 0xee650002002f003b006d00bf619dee65000200020002000200030003001100a7ece3000200020002eb620002ec6300020002000224f5ede30002000300050007001debe300020003e629ece300020003000b003b3ca7ed65000200c70139ebe50002001d0f4fece200020002000700130d87eceb00020007001108eff065000200030003000300070007000b00110013155f241735d5ed650002003b00bf05d5ec650002002b00e3ec6b0002000300051b91ece200020002ed6e00020002000300070017002bec630002000200051b47ebe700020a21ebe200022bcded620002000200030003000703d7ece50002003b0139ed62000200020011001ded6300020002000200050029002febeb000207130829ede2000200020005001d0067ece200020002000300050b3fede50002000200030029013d023312dfeee50002000b000b005303b3ed6d0002000200020003000b00e5ec6300020003015bebe2000200032f6febe300020003ede20002000200030003001100258dc5ec6200020011006dee6500020002000200020003001300a7017fedea0002002f006d587bec6200020003004904a3ed6300020002000200020002ec620002000d0013ebe2000200b500e9ece3000200020002000debe20002ec63000200020002ebe2000200027d3bee6500020002000200030003004900592d3bece50002003b20696a07ee6300020003000b26592e0dece500020003000d024bb82baddbec650002000d00650e2febe50002004fece200020002ed63000200020002001104a3ece300020002000200490f53ed63000200020002071f6e7bd9a9ed62000200020003001f00c7ede60002000200020005000b001d8f23ede50002000700170829eee200020003000300030003000700070007002fece200020003000702090905ed630002000300050017ece2000200020011006b0151ed6500020002000200030017ec6200020013010dede200020003000500050007000b0013ee630002000300030005000d002fece5000200020003015104c7eee70002000200020003001f1051ebe300020003ed63000200030003000300250089ebe200020002ece50002000200030007ed630002000200020002002b008bebe700020007ede50002000200020007000d00115dfdede50002000b000b0071009ded63000200030005000b002b036ded650002000200020003001dede5000200130043006be95fec66000200020003ec6300020003002b0137ebe200020003ece300020003000b027704fdee71000200050035003b0043ec63000200030005ec6500020025002b0779ed6300020002000200073e0fece200020003000d00170101ede20002000200050011010754ebece2000200020007000b07bbec6700020005535dede20002000d000d003d0805ec650002000b0013ed620002000200030003000b38c5ed6300020003000700111993ed620002000200030007ece200020002000300030e1debe5000200131139ec65000200dfede3000200020002001f006502653103ece2000200020003eceb0002000b0017006debe50002000d632fece200020083025902bdeb620002ed630002000200020002002b7f63ede5000200250029018dee6d000200020002000200030007000b0133ecec0002000300030053ed620002000300030007001f0f4deeeb000200020002000200020003024bec6700020007000710afec67000200070007ec660002000500078fb3ec65000222f7ec620002000200711499ec63000200020002ed670002000500070035ece200020002000d00d3ebe3000200039445eef300020002000200030003000500290199ec63000200035c75ebe50002002b031dec630002000312fdee630002000200020005ec6300020003000bebe50002000b40bdece500020003000704192f11ebe50002002fed62000200020003001100d3018deb650002ec62000200050005ee6300020002000200020002000b009505c9ece50002002f00c7ec65000200020003ec67000200050107ece200020002000500438a5fec65000200030a93ed620002000300030003000dee630002000300030003000500111241ed63000200020002002f09057a15ece3000200030089289fede500020003000700070049ed62000200020003000300055b4befe5000200020002000200030003001107bb112debe300020003ec620002000200053995ee7100020002000200030003000300071085ed6300020003000700250043eeea0002000200020002000300030007ebe500020053ee6b000200020002000300030005000d2627ef6300020003000300050007001f001f002bec620002000301a5448fed620002000200030003089b09f7 (by decide +kernel),
    accept hn hu 185950162096874888397428285795247485126329 934 0xf07d000200020002000300030007000b0017096bede500020002000200030007001f003bec6300020003018502abede2000200020003000500050821ed62000200020003000b0013ed6b00020002000200020003ed63000200020002000524b5aabfef6d000200020002000300030007000b00170025ef6300020002000200070223049d120d438bec6500020003000dec630002000300110779eb6b0002ece60002001101370259ebe50002000d0a97ee6b000200020002000300070025002bef6d00020002000300030003000500530977edf300020003000500110013006502e3eceb00020005004902c5ece60002000300050049ed6300020002000200020061ed620002000200030005001f0a93ef8b000200020002000300030007000b00170029ef6b00020002000200020003003b0f43187f2737ec65000200070013ec620002000beb620002ece200020002001f00a701afee630002000200020002000200070007ec6200020011003500adedf70002000200020003001324ddec6200022e33ee7f000200020002000300030007000d0455eb650002ece7000200050115ebe20002017bec6500020007015b05a7f0630002000200020002000200020002000200050005000ded63000200030003000b000b002ff16d00020002000200030003000300030007000b001701afebe200020002ece2000200020003001f0305ec62000200020133ede20002000300030003000302bd28c1ece30002000300035117ec6200020011001fede300020003000300030003000701f7f06d0002000200020003000b0017001706a307f70e4bec62000200020007ed6600020003000500470d8763c1ebe20002ed630002000300050005002f00a3ec620002000500ad1391eff1000200020002000300030007000d001dec650002000d00b3e749ec650002003b01c9ede5000200020002000300030003079fede60002000200020005000b008bece3000200020002ed63000200030005000500110035ec6700020007001d16bdefed00020002000200030003000b00e3061fef71000200020002000200020002000200030005ec6b0002002f003b00a7eee500020002000200020003000700f104a904ffede30002000200020002000207bbec63000200030161577deee30002000200020007002904690593229fede300020002000202dddd0febe500020003ec62000200020005d157ed66000200020003000b0e59ece30002000200020002ece300020003000b001d00b3ee670002000200020003000b000b000bece5000200030003ebea00020003ebe2000200130b03ed650002000200020003ede50002000200030003000b00e9ac39ece700020005000b008bed620002002501f704a30a810b15ee630002000200020007000b00290047ece3000200030059ece50002000200030003ede5000200020003000300030577ece50002000200020003ec6d000200130017011bebe20002ec6d0002010d013302dded630002000300110017018d682dede500020002000200030003efe700020002000200020002000200020002000200031ddbece6000200030003002bece50002000200030011ec6200020089ed630002000200020002000d05d1ece30002000200020002ede200020002000300030003ec6300020003006b0125ece20002000d000d002fede70002000300050005000b0029002fed6a00020002000200030007ece2000200e51813bd59ede6000200030003001d4177ebe200020017ed62000200030007000b01670b8dec6300020003000bece3000200020005000beded00020002000200020003001709fdeefd0002000200020003000700170043cec9ede50002003500df09a98d79ebe2000203d1ed6e0002000200020003000b01d3eb620002ece20002000200590119ece300020003000300530059ef7a000200020002000300030007000b0acfede30002000300030003006107c9ece3000200030003000debe200020007ebe5000200b50a1fee65000200030003000300030071bb3debe20002017fecec00020003000300051867f06d0002000200020002000200030007001f4a1debe300020003ece2000200050017009701c1f065000200020002000200020002000200020003000d00a7ece3000200030007000b0293ece50002005309eb0dfd19a3eded000200020002000300030007ed630002000200020b2defff0002000200020002000200030005000d001100250025ec6200020003ede300020003000500050007000b0971ede60002000200020005000d18e5ede7000200020002000300030011ece200020002001304a30713eee30002000200020007001300293707ebe7000208bdd5c7ece300020003000bece3000200030011178d8335eced0002000500130e9bebe300020003ed6300020003000300050011008bf06500020002000200020002000200030003018dec62000200020007cf6dece20002000300130013eb620002ed630002000200020005007f0a9fefef00020002000200030003000300030003000bede30002000200020002000200050cebec6300020002001dec6500020007003b20ef (by decide +kernel),
    accept hn hu 185950162096874888397428285795247485126333 956 0xec6200020002ebe200021271ed660002000200030003000b0107ed62000200020043ece20002000200170025ebe2000200027f87ed6500020002000200030017ede600020002000300030003003d107bec6200020002a829ebe20002000292adee6200020002027771c3ece50002000200020003ec630002000300e502a5ee76000200020003000300030005000b0053ec62000200020003ed63000200020002001f002bede3000200020002000200020011008beb620002ede3000200020002000200020025ece200020002000b013702dded6200020002ed620002000200030005000700bfed6700020003000500050007eceb00020005000b003d0125ed6d00020002000200030005ebe200020007eb670002eb620002ec620002000200e92b97ede20002000200030003045d4e17ee6a000200030003000500070007000b0067ede20002000201195cd1ee630002000200020002000200020005ebe200020005ece20002000200030005ec6200020002000336b9ebe200020002ec67000200020003ec65000200020003ee67000200050007000700070007000705b3ece200020007003d00a3ed660002000200020007006b0727ebe200020002eee30002000300030003004309f50e09ece300020002000200f10d4fee6300020003001f018d01cd02d73599ee670002000200020002000200030003ede300020002000200020002008b01ebece5000200020011ed660002000200030005000d0133ed6200020007000b018ded63000200020002000d017b150bee6300020002000200070083035b06d3ed63000200030003000301b7ebe600020005ed62000200020003000300030c31ed63000200020007016f0f67ee620002000200030003ef6b0002000200020002000200020003000300050097ed63000200030007001100290239f16e00020002000200020002000200030003000300030005000d0011003bebeb00020655ebeb0002000bece2000200020003005302dded6200020002000d3941ec670002000708f5ebe200020002ed620002000200030003003b017bede200020002000300030007000beeef000200020002000300030003002bec67000200070035ca75ed63000200030005001100e54fbbebe200020002efea000200030003000b06f1079f11632c23ece20002000200030011025feb6d0002ebe700020007ece3000200020002000239e5ede500020002000200020003ec6d0002001d003b0059ec730002000500110293eee2000200020003000b003d007f0503ece70002000700110011064dee62000200020003000300050007015bece3000200020002ef6d00020002000200020003000500050005000b003bec670002001f09a3ebe20002002fece3000200030003003d0065ede2000200020151015ded630002000300050005001d04a9ec63000200020002ebe500027993edef000200020002000500070007004fece3000200020011003bee63000200030005001d002f03ad064d0f7fede20002000200030151efe5000200020002000200020002000200020002000305fbee630002000200020002000200020007a6c9ed63000200020002edee00020002000200030005000b0097ecee0002000200020003ebe50002001d5d13ee6300020002000200050011001100357b3bece3000200020007ede20002000b000b001f138b13d5edeb0002000200020003000500077603ec620002000bed6200020002000300030025eb6500027f13ece3000200030003000bede300020002000700070011002b632fee63000200020013002b004792bfede2000200030005001d00ad033bef0c000200020002000200030003000500170017ece30002000200020002ece2000200020003ebe5000205030a39ed6300020003000500050005ede70002000200020003000300170119ec6200020002ece70002000500051979ed6a000200030005000d00250107ece3000200020002ebe200020005ece70002000200020003eb620002ec630002000200050d8bece20002000200030071ece20002000d0115cf4deee7000200020002000200030003001300131475ece2000200025a1fece70002000500070049ef6a00020002000200020002000200020003015b446fece50002004f00650125ec62000200025323ee6b000200020002000300050007003debe50002013d3307ed66000200020003ece200020002000500071e8fee630002000300030003000500070007ed6300020003000500050017ec6300020003002fec6200020025006700b3ed630002000300050287748dede20002000200030007000702f90c25ede20002000204550cb9ebe5000200071499ede2000200050005000b004700d308c3ece300020003000733f1ec6200020c9d549debe20002000275ebed62000200020089ed7100020002000300050025006dece200020049004f008bece300020002000200027879edeb00020002000200030007eef10002000200020003000500050005000b002fece30002000300034025ece2000200030005000de683eee20002000200030003011903973b235d5bee670002000200020003000b000deeee0002000200020002000200030005000d0a13ede5000200020003003b007f00c5ece200020002000500676b27 (by decide +kernel)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle2 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 242030369713392711882366975162068132784281 := by
  exact ⟨
    accept hn hu 242030369713392711882366975162068132784277 958 0xeee20002000200030003000300030061ee6d00020002000200030007000b0011002bece2000200020053eced00020005001d004770edeee600020003000300050005004906174973ebe200020005ed62000200020003000700130755ede2000200020003000300030115ee6a00020003000500130013ec620002000500072cb3ece200020002000300a78be1ede6000200020002000500075435ede200020002000500050005041bebfa00020005ec620002000300170b99ed62000200020003006beb620002ebe200020002ec630002000300110409ed660002000300050005ebe20002003b0a93eb650002ed7a00020005001100170125ece200020002001f025fede2000200020003001d01af0313ece200020002000300050eedefe2000200020003000300030003000d0209ed630002000200020005004984cdec67000200070fd1ed67000200020002000300b55c29ec63000200030407ed670002000500070007002becea0002000200030007443bed6500020002000349e5ed62000200020007003d184deded0002000500050005006701fd0239ece60002000300050007eb650002ebe2000201b7ec6b0002018d0dc7ede20002000200030005000b0013040fee6200020002000300030af3ece200020002000302e70853ec6500020003ece500020002000200031ca5ec66000200020003ece30002000200020002ece50002000300070007015ded6200020002000300030029ede20002000200030003020b0665ebeb00020005341bee65000200020003013d518f5a4dece20002000200030013ece500020002000200070c77ecf10002000200020003ede200020003000300030003000bee620002000300030007000b0133202debe200020013ebe60002000b64dbed620002000200030003ebe20002ec620002000200495455ede700020002000200020003ed730002000300050007000d0071ed62000200020005001100110029ebe5000230fbee6a000200020002000300030017001ded6e00020002000200030653ec62000200020013a6e7eee500020002000300030003000300610293ed6300020003000703b3ede500020002000200030003003deee3000200020002000200020002000200020133eee600020002000300070007001d0025002feced00020005002bebeb000200071655ec6500020007002905adede5000200020003110bedf3000200020002000300030061eb650002db3bebe20002009dec63000200020002eb710002ec67000200070007ed62000200020005001300130035ed63000200030003007f0139eee300020002000200020002000200020257eeed00020002000200020002000300030007011bec62000200020003eb650002ee620002000500050011001f002f00c5ef7300020002000200020003000500070125ec6300020003011b1619ede2000200020007006b010d23bfed6200020002000300030035ec6300020003000b24c5eee20002000200030005002900490061ed62000200020003000d015104cdede200020002000300030003ec660002000500057d39ece2000200020005007fece2000200020329ebe2000200135b1fec6500020003009d00b5eee200020002000300030011006b07d30df3ee6f00020003000538d74459b9d1ee63000200020005000500050005001d0137ec6200020003000bee6500020002000200020007000700170035ed66000200020003000bebeb0002006dec67000200050047b819eee200020003000300030003000b2ea5ec050002000d9743ec62000200029dc3ed620002000300a700e501330407ece20002000200031163ec620002000203e5ec630002000300d3ec6600020003ece3000200020002009d5d05ede500020002000200020003eb6500029a13ece20002000b000d3455ebe20002011beb650002ebe20002006b058fede2000200020003000300039ba7ee0200020002000200030005efe500020002000200020002000200020003000300670d3fece20002000309d9ecef0002000b000d00bf0737eee300020002000200020002000200020005ed650002000200030003000bede500020003000300030007001f0101ec6200020002ee650002000200030029003b04690be9eb620002ece300020002000200025afdee62000200030003000300030003ed620002000200050007001febe200020002ed65000200020002000200032f11ec6500020003ec6500020002000315c5ee6500020002000200020002000200030871eee2000200020003000300030003ebe2000200c5ee6b000200020002000300030003019911d7ecef0002000200020003ede50002000300030007001100c1ed6200020002000300030003d04fece300020003003d29e3ede70002000500070007000700290095ed6200020002283fed67000200050007000701df0935ed65000200030003000b002fee670002000200020002000200030005ed65000200020002000b0011006bec6700020011003dece2000200030017eb6200029ff5eb650002ec6200020005000b0b3feee500020002000300030097032bece3000200030003006b00bfeced0002000200020003ece200020002009707d30fadede2000200020003004900651fb5ece2000200020029002bebe20002001f0fef (by decide +kernel),
    accept hn hu 242030369713392711882366975162068132784281 976 0xee630002000200020005003b00fbece50002000d00130095ed66000200020003000501610ffdef63000200020002000200020002000b01afece3000200020002003b04ffec62000200070013ede30002000200020007000d00e51ecbede30002000200020005160fed620002000300130043ec670002000300070841eeee000200020002000200030005000d006d0199ede2000200030003000d000d063debe200020002ee6500020002000300030003002b0053ece2000200020005006b02c5ee630002000200020005003b003d010fece5000200b50269ec6300020003118328bbee65000200020002000300032141ede30002000300050005001100110209f1e7000200020002000200020002000200020003000300030003000300050017eee30002000200020005003bece200020003000d001d001fece700020005000b00354459ec66000200030017ede200020003000300030005001dec6500020007002b0137ed62000200030003000b021dece500020013001d008311e7ee6300020002000204eb2923ede700020002000200020003000b0199ed6d00020003000300030005ed620002000200030003009d01cfee660002000200030007001701a31f0fec620002000710bb975dede300020002000200050005ed630002000200020007000df063000200020002000200020002000200020002000200071231ed6a0002000300030003ece20002000200030003ebe200020002ec6300020003000b0d13ee630002000300030011002502cf0e9bed6200020003000500130025b069ee630002000200020005003bcca3ed6200020002001307e10a99ee620002000300030003000300050007024bed6200020003000b004febe7000200051e07ed6300020002000200020013eee50002000200020002000200030007001702efee63000200020002000500290685ec63000200030013ec6b000200070065045debe200020002ede300020003000b01eb05110e7dede300020002000200170ac17957c383ee6300020002000200050011ede3000200020002000200050007ec62000200050005130debed00020b03eeeb0002000200020002000200030005003d07cfede30002000200020002002fed630002000200020002002f0251ec6200020003002fece3000200020002000dec620002000200132947ed6300020002000204490b6fefe300020002000200020002000500070047ee6d000200020002000200020003000732f3ed63000200030005000d006dec6200020002002502c5ece50002000d000d1b59ec62000200030007771dee6600020002000200050007ee630002000200020002000200020011ede6000200020002000200050011008bece20002000200030007ed6b0002000200020003ece70002000300050007013dec650002000b001f0283ece3000200020002000def630002000200020002000200020002004f00b5eb670002ebe20002079dbbf9eef3000200020002000300030005003b01c1eee30002000200020005000b000b00130071ede300020002000200020002000bee6500020003000300030003001700bfef6300020002000200020002000200020002ed66000200020003000300e901cdece70002000200020003ec63000200030011ece3000200020002001d43bdece3000200020002004fede200020002000deceb00020003000b002f0059ee6200020003000300030005000500070011ebe200020005ed6500020002000200030003ec6700020007002926f5ed6200020002000d048b1e01ed6200020002001100170017096bed630002000200020013ed6200020002000300030059ebe200020002ec6f00020003000def6d00020002000200020002000300050007008b6443ec6200020002ede200020003000700070035004f5b3dece30002000300050013ec050002000deb650002eced00020005002f00c501a5ee63000200020002000500fb9fdfec650002001300710595ede2000200020003000300030007ede200020002000300ad038bec6200020003006101b7ec62000200030003ece20002000200031ab9ec6300020002000718ebeee30002000200020005000502e35539ec620002000200070871ed65000200020003000308e9f0e600020002000300030003000500050005000b000d002f0115ece300020003001f0043ece5000200030029003b0cfbeff10002000200020002000200020002000300050043ee62000200020005000b002f1ddb87c5ede200020002001300170025002bece20002000200050005ee67000200020002000300050011ece6000200030007001d02e3ebe200020329033ded630002000200020aab0e17ece5000200e316eb17c9ec63000200030005ede3000200020002000200020002ede500020003000300070013eb670002ebe2000202b36b93ed620002000200050007045d0d85ee630002000200020005000bec66000200020003ece3000200030007001f9145ece300020003000b0053ede60002000200030003000500130029ebe500020b65ece200020007002fec62000200030025047fece3000200030003000beb620002ed630002000200020002001f18fdeee30002000200020007000d00250c2fec630002000300130f4fee6f000200030003002b003510bbebe2000200490be1ece30002000200021f75ebe200020b7bece5000200030003004300b5 (by decide +kernel),
    accept hn hu 242030369713392711882366975162068132784283 909 0xede3000200030007000700070007ece6000200030e71187febe20002007fec650002000d0283ef630002000200020002000200020013016febe200020002edee0002000200030007000b006d0083ec66000200051d533ed7ece3000200030007ed730002000500070043013d07b5ece6000200050013ee6300020002000200020002000200491237ebeb00020005ece2000200030005ed6300020003000d001300250223ec62000200020005ece700020029003d01b704b1eee300020003000700110065010ded6300020002000200070007ebe2000200590be9ebe200020029a44dece200020059006700bfece3000200020002205febe200020011ed6500020002000200020003af4fede300020003000701cdeee50002000200020002000200020003000300fbec62000200030005ec650002000d06070617ec6500020bfbece600020003000300970859ec6b000212cd13f366c5ece200020003ec62000200020005a0b5ebe50002000debeb00020005ece200020003000300117939ec6200020002ec620002000b0013ede200020002000300050005005309d9ec6500020007ece2000200030003000393a7ebe700020013ece2000200020005001f0119ede30002000300070007000d05cbee6a00020002000200020003efe70002000200020002000200020003000300030003003bede700020002000200030005062fede20002000200030003000500170a1feded000200050005002909232bf3675bede200020003004f0191ecef0002000200020003ebf10002002b0611ede20002000200030005000b000b0293ede6000200020003000301b10c61ed6200020002000d0115ed630002000300030005001f0025ebe300020003ee670002000200020002000300050005009deee2000200030007000700070013ece2000200020003000dedea0002000200030005000b009708f5ece300020003001d0053ebe300020003ebe200020011ece500020002000300bf0119ee670002000200020002000200020003eeea00020002000200030025002b0047016f01dfece2000200030011ece30002000200020005060dec6b000200030005ece20002000200050133ec6300020002000bece20002016febe200020002cd81ece20002000300050011ec6200020003012507ebed620002000200030003002febe200020002ee6500020002000200020002000300070e75eee200020007000700670241ec65000200020003181de70dece2000200050005000b6dcfede500020002000200030007ec630002000200021e95ed67000200030007000d05e7ebe3000200032e01ed62000200030593ef63000200020002000200020002002b004f007f04bdece500020035004f074f0c0bebe20002ed6b00020002000200030011ec620002000b00350047ec62000200020137ec650002000b000d02d7ede2000200070007003dece6000200030011003d006dec620002001f00d303aded6500020002000200030007ef630002000200020002000200110017001f01cfed63000200020002000d0101eeeb0002000200020002000200030003000debe5000202cf045def62000200030007000b001f0029ee6300020002000200020002000200b59c7fed6700020003000700170061014beeea0002000200020002000200020003002b26d5ed6d000200050005003d01fdec6300020003000714e7eee2000200030007001f004714b72ea5ee6500020002000200020003002f00890265ece20002000300030bfbede30002000300070017006500dfec62000200a701e7045ded67000200030007000d0035ed630002000200021091ebe200020002ed63000200030003000300030f53ec6200020002205fedea0002000300050335049d2b97ee6500020002000200030003005900593dbbece20002000300070017ec6500020017ece2000200020025028d224fece20002000200250551ece2000200020007ebe200020013c857ede3000200020002000200050029ec62000200030005ec620002007f0b991ebbec6200020007ece2000200020003002b00adece5000200070011ec630002000200027f6dede200020013001d001f003d16e5ef630002000200020002000200050025003b010deee700020002000200030003000300030005ed6b00020002000200020003443fed62000200030007119bee6b00020002000200020003000d0011002fede2000200030cb5ece6000200020002003b00e5ec620002000700077b1deb620002ec62000200020005ebe2000200470727ece7000200030007001d795dee6200020003000700070013ede500020002000200030003001d0e71ed620002000200030013006d7ebbeee5000200020002000200020007001103a9ede200020003000b001707550841ebe200020003d2fbee620002000300030003015d06d3ece200020002000304695f47ed620002000200030751ec6500020007004febe50002002b0989ece300020003006b022dedf70002000200020003000d001307db (by decide +kernel),
    accept hn hu 242030369713392711882366975162068132784287 883 0xeb650002ed6500020bc31c8dece500020007000b003debe200020003665bece20002000200030003ec620002000303fb2e9dec620002065341bdec6b000200050011ec670002000500070445ece5000231ffec670002000500071849ece200020002000701f7ec63000200020002ec6200020002003d033dee620002000b000b0011004717bf5f11edea0002000200050005000d004700efece5000201df0301ede500020002000200030025009dedeb0002000300050007000b000d003dee6700020002000200030017ec7100020017002febe20002001f04ebee6500020002000200030003000300031871ece5000200030007005303d1ece5000200950e751d39ec6500020003ebe200020005eee7000200020002000300110011001f007f0097ec67000200050047ebe200020002ed620002000200030007000bee6c0002000200020007000d00170313ece20002000300050005594bede7000200050013001d006bee65000200020002000200020003000b17e9ece30002000300030007ede700020002000200030029ede2000200020003000300050005ec67000200050047ebe200020002dcd5ece200020002005913d5ece20002000200050119015debe50002000ded620002000501f311c3ece20002000301a3033dece2000200020003003ded660002000300050005000d0f0ded6500020007000b000dec6200020002000332d1ede600020002000300070007000b452bebe500020053ef6200020002000300050005000b000b000b02e3f063000200020002000200020002000b000d0053102bed6300020002000200070287215bed63000200030005001f07b5ede20002000200030005001d0025002bece500020025ed630002000200020025002f0301ec620002000205e7ec620002000202ddec6200020003000d050bec65000217e1ece2000200020005000bece6000200030007005301b1ec6500020029002f2ac5ec6500020049ed6300020002000200020002ebe2000200290c31ee6500020003000300070da36c05ed6200020002000300030053a37bece7000200050007ec62000200020003ec620002000300050c77eded00020002000200030003000511f5ed6d00020005004302ab26d5eee50002000300030003001700f1ee63000200020002000500070007000701c9ece60002000200030003ed7d00020002000200030005152bece20002000d0233085397a5ece500020089013deee300020002000200020002004700a700bf6ac9ec62000200030bcbede3000200020002000200070007edee0002000200030007175dede6000200030005000500070007003dece2000200020003000b0d03ec6b000203f1c047ee620002000200030003ebe7000200df00e9eded000200020002000200050029008bed620002000200030003000b02efede3000200020007001300259df1ebe50002001ded6200020003000300030029002fec6d000205abed6600020002000300030003c347eeeb0002000200020003000500350d2d25bdef71000200020002000200020003000500070239eef1000200020002000200030003000b0059ebed00020003ed62000200030003000d003d0c9dec650002ec620002013302b3ede300020002000200020002000205b3ed67000200050007000723f3ec6300020002000d0727ed660002000d00c1031d44f9ec6200020002038f6bffed65000205e70b151835ed7300020002000300050115143bed62000200020003000342b5ece30002000300a7065bed6500020002000200030139ede30002000200020005002b003d0043ebe50002ee630002000300030007002f052fee63000200030003000300030003000300a7ebe700020005ec630002000300072f6ff06300020002000200020002000200020002000200020002ebe20002032bec620002013d0409ed6200020002000300050007ec6200020003035f0a3dede50002000b2ff5ece3000200020005003b043fed62000200020005000b000bed620002000200050007000d00c5ef620002000200030003000300050005000500430089eeed000200020002000200030003000702abede500020002000200030003002f0ae5eced00020095ece500020003000b000d0061ed62000200020007001100c7ec670002000d0013ece2000200020011006b38d7ec62000200020017eee30002000200020007000b0025002f35e7ed620002000300030003000322edede300020003115933eb41efec6200020002001fed6700020002000200020003ed63000200030005000d0017003dece20002000200170977ece30002000300050107edf300020003000500110013001395f9eded00020005000500250047006bee6500020007000b002500ef0883649fede2000200020005001100b50209eced00020005000b04cfeb650002ebe500020011ec620002000300c10293 (by decide +kernel)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle3 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 315023655817431783719906221639517247027197 := by
  exact ⟨
    accept hn hu 315023655817431783719906221639517247027193 964 0xee6500020002000200038215ed63000200030003000302f9ecf700020002000200032a55f063000200020002000200020002000200020002001300dfede30002000200020002000200130065ed63000200030003000b01c1ee650002000200020002000300e901fd0223eeeb000200020002000303a9ec620002000b000d043febe200020007eb620002ede30002000200020005000700e508ddec620002000200bfece700020013001d001f020beded000200020002000300070337ec6500020003000beee7000200020002000200020003000500050025ef6500020002000200030011002b007100971c09f26a00020002000200020002000200020002000200020002000200030779ebe200020047023bed6a000200030005aa8dab0bef6500020002000200020002000200020003000701f3ee65000200020002000304eb052febe50002049dec660002000300053841eee20002000d0017002f003500970655ebe2000200028eb1ebeb00020005ec63000200030011ece6000200030003001101cfefe7000200020002000300030003002f01396731ece20002002b006700e902ddede20002000200030003000b7663ede300020002000200020005ece20002000200030007405ded63000200020002000200111acfede500020002000200033ae5ed6300020002000200130133055dee63000200020002000d003d01cf01fdee670002000200020003006100fbed630002000200020013001f0083ee7700020002000200020002000300c70527ede5000200020002000300030003ede300020003016f042dece70002000200020003ecea00020003000b00bf1a2dece200020005000b00a7ed650002000200020003002f3a5bee630002000200020002000b002b0fef7cedee6500020002000200030017ede50002000200020002000200030a39ec6b0002000702e7ec660002000300034723ed620002000200290043ebe500020007ec63000200020002ec6a00020005000d0265ece300020003002f3b45ec62000200020005ec620002000d002b0047ed650002000200020003ec6200020003023bed630002000200020005006555d9ec710002ebe200020003ebe5000200032fc3ed66000200110017002900430e35ec62000200030011ec6300020003021debe200020002ebe500020003ec6500020013004f0107ef6d00020002000200030005001700250209ece50002000200020003741bede20002000500b500c5ece3000200030007006d0259eb6200028861eee70002000200020002000300050025003deee70002000200020002000200020003000500e9eeea0002000200020003000b004f03712753ede700020005000700251091ede20002000200070007000703f1052fed6200020002000300250df3ebe300020003ec620002000200ad3215ed630002000200020002ece700020007000d0017002bece3000200020002ee630002000200020007000d025708530c9dede60002000200030003001dec62000200020fd913d5ece20002000300053833ed62000200020005001100130013ef6a00020002000200030011008300c706d3ec63000200030007ecf600020005000d00b30515ede200020002000700e501c1ec66000200020003ebf3000200470301ec62000200020005eb620002eee3000200020002000200050007000d003500e5ee6a00020002000200030003001dece3000200030049013ded62000200020005001100130061ef620002000500050013002b003d01331d7521b3ece30002000200050047ee670002000200020002000200030003ee7600020002000200020003000500050047ef650002000200020003001d013904cd8837eceb000200030005000d75d9ece2000200020005ebe20002000bec63000200030005ede300020003000300030017002900d3ee6700020002000200020003000b03ad9ef9ee650002000200020003ec620002000500075d4fed620002000200050007000700e9f065000200020002000200020002000200020003001100110d55ec6200020049ed62000200020003000d00111021ec6200020002def5ed63000200020002000200130199ed63000200020002000ded6200020002000500050013ece30002000300030003ed6300020003000700070007eb6700028c9fef6a0002000200020003002f01c903df1369ebe200020002ec66000200030003568febe200020005ee6a0002000200030005000500170017001fedea0002000200020003ece200020002000300170751ece20002000200070017ebe200020002ec65000200030017830bedf7000200020003000510e7ec660002000700650067ede6000200020003000500ef0827eceb000200030005003b0427ed650002000200020003eb620002ede300020002000200020002000501f3ede700020005000500050017ece3000200020002035fed6a00020002000200020003ebe200020107011bee670002000200020002000300030011ede700020007000d001100e50335ece300020002000206413e11eee300020002000200020002020912afed66000200020003003b0059ec6200020002000346c7ed620002000300030049ed63000200020002001300ad011beded00020002000200030005006debe200020002ee6500020002000200020003001f020902d7 (by decide +kernel),
    accept hn hu 315023655817431783719906221639517247027197 949 0xede200020002000b0013ed670002000200020003001f02a1ed650002000200020003eb620002e219ece200020002000700070679ece70002000500070049ede20002000200030005005907f7eced000200030003016fece300020002000500171345ed6500020002000b00130013ede200020002000d0dd55615ebe200020002ebe500020003ece2000200020017006509c7efee000200020003000d000d001f008900b500c1015dec620002000200031b25ec620002000200c5ece20002000d002b05cbece2000200020007ef6200020002000300030005000d000d000d001ded62000200020003000d008b00a3eded000200030005002b045d045dece300020003000b001ff0e50002000200020002000200020002000200020002000300030007ed62000200020049032b074bede7000200030003006b00a7ebe6000200038735ede200020002000500050005ed6c00020003000d000d001704e1ebe200020002ece200020002000308efece300020002000201df06cded6500020002000d001fece200020049008b026bece3000200020002000211f5ed6b0002000b45bbeb620002b999f1e500020002000200020002000200020002000200020002000200030007000bed620002000200050007002bece700020005001d002f0049ed6300020002000b001308dbed66000200020003000bec66000200030ddbece3000200030005001f00b3ed6200020002000304ffec620002000200470167eceb00020005000b21afebe200020035ee6a00020002000200030007000700110071ede2000200020029004f0125ed630002000200020002004301a5ec6200020002eb650002bfcfed63000200020002000500d3ece2000200030003eb6d0002963beb620002ed6300020002000200070653ede200020002000300030003013719b1ed6200020002001f02c5eceb000200020003ec6600020003000509f5edf1000200020002000200030007ed65000200020002000300070199ee6b00020002000200030003001706d3ebe700020029ec62000200030003ee6200020002000300050047004f00b3ec6200020005002506f1ede200020002000b0035eee500020002000200020002000300032f4d4ed7ece200020003001d247dec620002001700a70599ec6a000200030005ec6300020003ece5000200030003000702bdec620002000d000d4df9f36200020002000300030003000300030003000500050005000b0013004f010d0dab6cb3ede300020002000200c5015deeeb00020002000200020002000500070007000debed000200d3ede2000200020007000d001d00350097ebe200020002ec6300020003ec6b0002000b0175ed650002000200020003002bec67000200050029ebe20002050b0ce3ede500020017001f00470d03166fed6300020002000200c51cf94c93ee62000200020003000b00130f7fec71000200050047ed6200020002005901e70b3f1915ede50002000200020003010120efec62000200020003ee6b0002000200020002000300070007ebed00020007ece3000200020002002f0709ed6200020002000500130017ece3000200030dc7eb6b0002ec670002000b02e30493ef6700020002000200030003000500670139ece2000200020003004701b7ef630002000200020002000200020002000204c1ed62000200020005000500710b6fece2000200029053ec670002000504455debee630002000300590137022d0493ec6600020007017b055debe500020003ebe200020002ecea0002000200030007eee20002000300030003000300030003000d010dece200020002ed650002000200020003006b0133ece2000200020c9d0f25ee6600020002000300050005000500c1080febe20002ebe2000204cf19c7ece60002000300030005ec63000200030137ebe20002000b6cafef6200020002000b00110017001700adeded000200020003000b0011004f045dece20002000500050b7bdd9bebe500020003eee30002000200020002000500050005074bee620002000500050007000d0017001d0029ede2000200020003003ded630002000300030003002fec670002000300070829ed6200020002000300073ae5ece30002000200020013ede300020002000200020002000d2c81ece50002001f007f0829ece700020005000d0011e39fece20002000200050005ed630002000300050011ebe500020013ebe200020002ecec00020003000300073091ebe200020007ed620002000b000beee2000200020003000300030003000300030047ede30002000200020002000200071d3fed620002000200030003000bed620002000300070047004fee6a00020002000200030003000700070043ed620002000200030003ec62000200030d1fece200020002000d00673dabee65000200020003003d003d092f0bb9ebe50002ece2000200020007002500a3ece300020003013d05d14291ee72000200020003000500130061ece60002000300030007ece30002000200020002ed620002000200030017001d006def63000200030003000500110017ece30002000200020002103949d3ec650002001100292cffec63000200020002ebe200020002ede700020002000200020002000302e7 (by decide +kernel),
    accept hn hu 315023655817431783719906221639517247027199 922 0xede60002000300030007000dee620002000200030003000b000b000debe200021f01efe60002000200030003000300030003000d001700170089eeed00020002000200030011013704070853ee6200020002000300030003006d01010115eee60002000300030007000d018d38ddecef0002000200020003ece700020007000b001f7e79ede200020002000300030003ede200020002000300050005000d0305eb650002ebe200023037ec65000200170029ed630002000200050005000b010deee300020003000300070035003d0067ed63000200030003000d00d3eee30002000200020002000200020002000700fbede3000200020002000d01bbec760002000500110503ede200020002000500050119321debe200020002b647eeeb0002000300030007000b002900adeceb00020005000b0089eee7000200020002000200020002000300130c2fede7000200020002000300050dd3ee6300020002000200020002000d00f1ebe200020653ece30002000300030007ebe500020011ec6300020003000344abee6300020003000303a90d3f1181ede7000200050005000700490101ed670002000200030005002915b5eee700020003000300050007003b00d33659ee6500020002000200030003000300070053ede60002000300030003000700a3ef6500020002000200030003001704c1575fece2000200020007003d02f5ec650002000bece2000200020003000518d7ed650002000200020003006debe200028837dfc3ede60002000300030007000dece20002000200055abbb8cdee63000200020002000200050007ece2000200020003000d032bede300020002000200020002a8e5ece500020013005901e7ece6000200030017001742b5eee3000200030003000300030007eee20002000200030003000300030003000b015debe500020003ee63000200020002000200020005000512b3ebe20002ebe50002ede300020002000200020002001f0059ec63000200030007ebe2000200470277ede5000200030003000700070011ebed00020017ed62000200020003000d008b00a3ede3000200030003000d00a301c9ede50002000200020003003ded6700020007006b018d047fed63000200020002000200071999ed6300020003006501f32ea5ece3000200030003000b8641ede7000200050007065540a3ed6200020002000300030003ee6300020002000200050007001100130065ec650002035bed63000200020002000b00b300bfece20002000200030011ede3000200020002000200e308415219ed630002000300170593ebe50002ec620002000300054273ede600020002000200050013001d0065ede7000200050007000b001d1cb5ece20002000b0239024bede60002000200030005001300a70bfbed6500020007000d00670095ede300020003000300030013ede3000200020002000b007100e3201debe200020002ede20002000200030007002f0119ed62000200050005006d17ffece500020003003b00a302b3efe6000200030003000d0011001d01af7879ec650002000700490125ee6d00020002000200030003000300050e35ece50002000d00170233ed6200020007000b00250025f16500020002000200020002000200020002000200020003000300030059ee6700020003000300050007b791ed63000200020002003b00ef0347ed620002000200050005ebe2000200023fd3ef75000200020002000200050007000b000da31febe200020293ed63000200030003000d000d0503ece6000200030007001fece2000200023217ece500020011002b0043ebe300020003ede500020002000200030025028707cdece50002025f0b7becef00020003000300430125ece2000200020003002b2a01eee60002000300030007000d0029ee6d000200020002000300030005000b29c3ed6300020002000200020002ec67000200050097ed62000200020003002b009d00d3ece50002000200030049ee02000200050005000500051127ee6b000200020002000300110013003b003dece60002000300030007ece5000200020003ede5000200020002000300030003ec6500020003001db61bed6600020003000b000beb650002ec620002000b002b0b65ebe20002ec6200020003000d0853ece20002000700078ab5ee6300020002000200020002000700073fe9ee630002000300030007000d000d0653ec6200020005001df0e3000200020002000200020007000d00470059baa1ec6200020002000d0751ee71000200020002000300030005004700c7ebeb000206b9521bee6700020003000700119dedebe20002000bece30002000300070007a27ded6d00020002000300070007ee6b0002000200020002000200020003062fefe3000200020002000200050005000d000d002b038bece60002000200030007ece2000200030007000d0755ed6700020003000500070007eee20002000200030029025f03ad06650a97ee73000200020002000300050047a10febe500020003eee500020002000200020002000307db0959ebe30002000372e3 (by decide +kernel),
    accept hn hu 315023655817431783719906221639517247027203 932 0xeb620002f263000200020002000200020002000200020002000200050005ed62000200020003003d00710089ece200020002000b00e305d1ee6500020002000200020002000305e7074bebe500020007ece30002000200020b89ede30002000200020002000d01df0ffbec620002438bebe700020005edf1000200030003000300070119ec6200020002001d4577ed62000200020005000d013dec62000200030053ed62000200020005001100a3ece300020003000b002fee63000200030003000300050017004f04b1ed620002001d05510e7dece2000200070025ed62000200020003000300035cd1ec67000200050007ecea00020002000200030c83ed6200020003002500a76901ecee0002000200020003ec6200020002000dec630002000300031a3fed6200020971ebe2000200530283ec6200020002001d103dedfd000200020002000200030003ece3000200020002001f1337ece500020003007f0665ec650002000d259fed6200020002000d0029004f0089ed62000200070013001dece50002000d05cfb91bece200020007000700110949ec7300020005164fede3000200020002001300290053ec62000200020025ee6d000200030007000b000b0025002900a7ec6200020329ec67000200133e09ee6e00020002000300050005000500070089ede7000200050017078d08c3ece2000200020005000debe20002000552a5ec62000200110025ef81000200020002000200020003000300050025003dece2000200070d81ece200020002000500050d2dede30002000300030043ece20002000200170029eceb00020002000200030e8fed63000200030003000d002bed630002000300030003000d00efed6500020002000200030043ede700020002000200020003000d6d5dece20002001fec650002000b001f1393ebe500020125ece30002000300050029017feceb0002000500050053eee20002000200030003000500c5ec6500020007000b035bec6700020007000b06d3ec650002000b002b043fed6200020011dc99ec63000200020002ece2000200020005006101ebece200020005000d006dece200020002000300e51aabece300020003000b14e7ec6200020003c487eee5000200020002000200030007000700110013ebe20002ee6700020002000200030003002503ad0593eee30002000200020002002b5dc19185ed62000200020013001700a70511ec6200020003ece6000200030003000512bfece3000200020002000b033ded6200020007074fd099ec6200020007003d0233ede6000200050007000d00490065ec650002ec6300020003010dec62000200020003ea19ede500020003000300030003000b0035eb620002ece300020002000200070b1bede200020005002b0883edea00020002000200020003003b0053ebe200020002cac3ede200020002000500b504cdec620002000200070f25ec6700020025358dec63000200030003ec620002001f002b0125ece2000208692527ebe700020005e143ef660002000200020002000200050005ece200020002000300051c2bebe20002000bece300020003000300079733ede20002000300030017007f0527143bece2000200050005ed63000200020002000500071159ee6500020002000200030d3debe500020003ece50002000200030013013dece200020003000b0025033dede200020002000300050025ebe20002004f03b3ebe200020011ec65000200020003ec6200020005002904fdec620002ebe5000200075873eee500020002000300030003000700670419eeea000200020002000200020003006b00830641ed6f00020003000500130013f26d000200020002000200020002000200020002000200030005000700c5051524f5ec620002ede30002000200020002001100ef016fece30002000300070007ede200020003000300030003000d0281ed6200020003000300494a5dede500020002000200020003ec62000200030011259fece20002000300290107ede200020002000300030005000700adece2000205abed6500020002000300070107ece20002000200030005134fece200020005027704ffece20002000200030059015bece30002000200020002ee6200020003000300050017024b0551edfe0002000200020003000b000d003dece20002000bed63000200020005000500050089ec6500020e59ebe2000200032cb3ef6300020002000200020002000200020002000b01f7eeea000200020002000200020003001300a3ebe200020003ec63000200030011ede3000200030007000b00c50107ec620002000200050d1fece20002004f00b519edec65000200d3ec6200020005001f02efec6500020003008bed650002000b001100b5ee630002000200020002000200020002ec62000200070011050bed66000200020003000501f3ec630002000300290409ede20002001d010101f3ebe20002000d6971ede200020002000300030007000d03d7ede20002000200030007000b0061ec6200020005eee30002000200020002000200020002000d01a3ec620002000202f5ed63000200030007001d002f00ad (by decide +kernel)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle4 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 410030790111577877222735082133974825000497 := by
  exact ⟨
    accept hn hu 410030790111577877222735082133974825000493 915 0xede5000200020003003debe50002007f01fdece60002000300050005ed620002000200030003000306d3ece200020002ee67000200020002000300050005001d0283ede30002000200020002001f00294f49eee6000200020002000200050007001d001d44bdede6000200020003003d079fece200020002000d002500a3ece50002000702e7ece200020002000301afece6000200020003002b0935ec6200020003000ded670002000500070017008bee630002000200020002000d0043007101fdec66000200020003efee00020002000200030005003d0059005900e9ede50002000300030003000300ad02efed630002000300030005000bece2000200020053ece70002000d0017009d07c9ed6600020003000300030007ece200020003000500350cb3eee5000200020003000d01e7064707ebede50002000200020002000300590281ece5000200030049314bede6000200030003000300030005ee6200020003000300050007000b002fed6200020003000b000d0233035bee6200020002000300030007024bece3000200020002000dece3000200020002012501b1ede6000200030005000d0dcdeb620002ece200020002000b0011be15ece2000200050007006bece30002000200020005ebe200020003ece2000200110013008306b9ec66000200020003ede700020002000200030005ece300020002000200ef011bece200020003000b002febe200020005ed62000200020003ec65000200020003edee0002000200020003000500170175ec650002006106470a39ede3000200030005000d015b01670b47eee200020002000351a1ec7100020005001d0713ec6200020002019101c1ece30002000200020005472fee6b00020002000200030003000500053d79ed6d00020003000b001f0871b8f9ede5000200020003004fed62000200020003000500951241eb650002ec66000200050007ed6200020003000300030005ed6200020003000d00290b15137bece200020002011b1f01ece20002000b001704090509ed65000200020003808dece2000200020003018501fdede30002000200020002000bece500020003000d003b564dee63000200020002000200050293ece20002000200050005063dec6200020107038f17a5eee200020002000300030003ece20002000b001d001f03a1ebf10002000debe2000200bf05bfeb620002ed6200020002000500052d49ec6300020003001701f3eb650002ebe5000205f3ed660002000200030007178d7027ede6000200020003006b035f29abed630002000300070007001fec6500020fb31367eb620002ece3000200020002001fece200020007000b022ded6700020002000500c53f5988fdede2000200020005ebe500020049024bebe2000200e3ebe300020003ec620002000200050e75ed620002000200030007011bed6300020003000b0017017f0517ece20002000500050007ec6200020005007fede2000200030003000300050061161bee62000200020003000b00ad0277ebe500020007ef6300020002000200020002000d000d09eb0f43ece30002000200020067010decf7000200959f77e16dece300020002000200023b71ee6200020002000311abec62000200070011017bebe2000200036b0fec6200020002002becef00020003000b01af01b1ed6500020003000387a9ee6a000200020002000200020003001101bbece3000200030003001d03fbede200020002000300030003000ded620002000200610097ec62000200050095013ded6200020002003d0955ed6d00020002000200030005ede7000200020002000200030003052febe500020003ec62000200020bb9ec6b000200030003ed730002000500050043006b06a3ece2000200020003ece300020002000206d9ed620002000200070013004fec6500020003000b0b9bee6300020002000200020013003b0d87ece3000200020005006ded6500020007000b000b0445ed630002000200020007010dec6300020003000310fdec6200020002ec6b000200050005eb620002ee63000200020002000200020005002500e5ed620002000200b5ebe5000200038369ec6b0002000500110557ee6200020002000b000b000b00df0713ed62000200030003001306bb44a5ede200020002000300ad025fece200020002000b0083ee670002000200020003000300030035009dec63000200030003ed650002000307eb10c9ec6200020025002901b1ed63000200030067007101610407ee6200020002000b00bf0337ec6300020003000debe200020002ed670002000300070007000b001defe5000200020002000200020003000300030003004f0595ece3000200030011ec620002000300fbec6200020002001d3419ee63000200030005000500050005001101c9ed620002000200351807ee6500020002000200030003000b02a52c09ece3000200020002ede20002000200050005002900e335bfed620002000300070095009dece300020002000200a3ee63000200020002000200020002000b0233 (by decide +kernel),
    accept hn hu 410030790111577877222735082133974825000497 971 0xed630002000200020002ebe50002000bede700020002000300050005000b001fec6200020002ed6d00020002000200020003ee630002000200020005000b0017002f0047ece60002000300050029ece200020002ed670002000200020003001100b5ec620002000300035f09ee62000200020003000300050029035b06cdee63000200020002000200dfd09fec62000200021021ede300020003000500050005000d003ded650002000d001100251231ebe700020003ec62000200025975ebe50002163dece6000200030007001f0161ed630002000200020002000deee500020003000700530053015d0827ec620002000d001f00bfec65000208e1ece300020003000702c50f4dec62000200020003ed6200020002000300050493ed65000200020002000300070329ef650002000200020002000d003d0dbdeb620002ed63000200020002000700c53853ede500020002000300110359048b0ec3ee62000200020007000b00170017003bece2000200030003006d07c9ee6600020002000200020005ed670002000d000d000d031d7027ec620002006b14d5ebe7000200b50167ede2000200050017004900bfeded0002000200020003000300050119ed650002000200020003000b0fadeee30002000200020002004f05fb0a39ec6700020005001f00e5ed6300020002000200021f0dede20002000200df172719edec6300020003006700b3ec63000200020002eb650002ebe5000200072849ee63000200020002000200020002004fed6b000200030005003ded62000200020003000700070185edea0002000200020003000316ebede5000200020002000301bb052febe200020002ece30002000300710107ebe2000202efec67000200050017ebe20002000280d7ef630002000200020002000b002f0061ebe200020035ee67000200020002000300050005000d001debe300020003ed67000200020002000300054633ed6700020005000700b30985ebe500022849ed6300020003000b000d0013ebe6000200036871eee500020002000200020007003bece2000200020005000b023bedeb0002000200020003000300031039ec62000200030003ed620002000202e7ee6700020002000200020003001d00430043ed620002000300030003000d157fec6a0002000d001fec620002000200131b31f0e50002000200020002000200020002000302a5ed63000200020002000b0067026bede500020002000200030003000dd0a3ede6000200020002000200020005ec62000200020003ed67000200020002000300050871ede3000200030017001d00530061ede7000200020002000300050017007fed630002000200020002ebe200020003eced000200030005000bd7fbee630002000300030003000beeeb000200020002000200030005000700070011ede30002000200020005000b28bbec6300020003004702a5ec62000200020013ec62000200020003ec62000200030003ed7100020002000200030029ec630002000300130329ee6e000200020002000302c509e3443fece20002000d08efeeed0002000200030003000500070013014bed6f0002000200020002000309adebe700020005ece20002000300070007ed63000200030003000b03cb4339eee300020002000200020097022d6965ece200020002000700078095efe600020002000200020002000200050005000d0065ed6500020007007f01f701f7ebea00020005ec65000200020003ede20002000500050007000b001300d3eee3000200020002000200020f25ede3000200020002000200020002ed620002000300030007000b1039ede20002000200050007002b01c9427deee3000200020002000200020013003bece200020002000b00130053ebe600020005ec62000200020003ebe300020003ec650002000300031733ede30002000200020002b053ef6700020002000200020003000500050005a6c1eb650002ae6bede20002000200030003009542e3ece300020003000b000dede200020005000b000d00a702ab078bee6300020002000200020011130dede20002000300050005000d00172975ede200020002000300b30a1fec6200020003004f00adee65000200030007000d001100e908bdec630002000300033fd3ede300020002000200020002002bece200020005000bed63000200020002000525e1ece60002000200030a75610fed6200020003002b003d014bec65000200472e33ece200020003004303370bcfeee300020002000200020005000500130013ee6c000200030005000d00110017ed6500020002000200032275ef6d0002000200020002000200030003000700070617f1eb0002000200020002000200020002000200020003000300110017b8f9ebe200020002ece20002000300030003ebe2000200430653eee500020002000200020003023bed650002000200020003003b01c9ece70002000300050007ece20002000200030007ece200020002000301515c29ed630002000200023a2b6751ec620002000318c1eb620002dff1eee300020002000200020002ed660002000200030003001300efece6000200030007000bee6a0002000200030003000300070011003bece200020017001702e7ec630002000300130653ed66000200020003001d002befe50002000200020002000200020002000200031d5d45bb (by decide +kernel),
    accept hn hu 410030790111577877222735082133974825000499 958 0xeee300020003000300030007000b102bee6e0002000200020002000200030005ed660002000700130013006100fbec6200020002ece3000200030007001dece2000200020003001f7f8dee630002000300030005002900470223b9cbeee3000200030003000300030007000bebe500020011ec66000200030003ece2000200050049005935d5ede3000200030003000500430059ed6c000200030005eb620002ec6200020002000d0df3ee6a000200020002000200030003000707bbebe20002000dec630002000200025e73ede2000200030007000deb620002ebe200020002ede200020003000300030007000d00c1ee6a0002000200020002000200030047ec650002001f2359ece300020002000200021a23ece200020003001ded630002000200020011001f0115ebe200020005eee7000200020002000300030003000500290a7fef6200020003000300030007001deee700020002000200020002000300050005006bed6300020002000200050125ec6500020007002f008bedea000200020002000300032eb1c383ece30002000200020002f06b000200020002000200020002000200030005008902d70407ee65000200030003000303cb40bdeb6d0002ebe200020007ec620002000d076decea000200020003000506f1eee20002000300030003004f00e907c9a83bed630002000300050005004f0c5bef620002000300030007000b01d3025102ddece2000200020017eb650002ece600020005000700350107ece20002000200030107013deb670002ebe20002ec630002000300071741ebe20002632febe2000200036803ece30002000300531079eee300020002000200020002002fece30002000200020002ec63000200030003ece300020003000300030829ec65000200070935ef7d00020002000200030003000300030007000b0355ede20002000200030007001f23adece300020002000200021d35ee6200020003000300030007001dece3000200030007000bece70002000300030007ec63000200020002ebfd00020029b7d3ed6200020005001300e5319fef6d0002000200020002000300050005000b14a1ece20002000200050013ebe200020002ed650002000200020003003b00fbeee20002000300030003000b0095ece200020007000701a50329ed62000200050011001f06bbede3000200020002000200110017011bede20002000200050011001dec6200020007000b02a1eeeb0002000200020002000300050007002f006bed670002000300070061ebe70002074bed650002000200020007000bec6b000200030005ed650002000200020003004300c7eb620002ede3000200020002000200020011ec62000200020003ede3000200030005004901b7ece30002000300030065024bece3000200020002078b560bed6a00020003000703a1ece30002000300050005ece30002000200020029ec63000200030035ece300020002000200072333ec62000200050005ed630002000200020007ed63000200020002000202b30dffec6300020003000dece30002000300050007ece20002000300a70137092fef6a0002000300050007000b001d01073659ec650002757781438eabecea000200030003000becf30002000500170017ec63000200030007ebe200020565ed6f0002000200020005000503b3ede20002000300030259ed67000200020002000300110493ece500020007004f094fec620002000200350959ebe500020003ee63000200020002000200054043ece200020003000300030a57ece70002000200020003ebe200020002ec63000200030107015bee62000200030007000b2881ed620002000300030003000d215bed6f00020003000300030005ece2000200020003031dcc23ed62000200030003000501b7ede7000200050005000700070035ec62000200030003ec66000200020003eb620002ba7dee670002000300030007000701510277ede50002000b029531d57d63ece2000200020005002f00e5eee7000200030003000300050017006100e3ebe200020002ece500020003001100130649ee6300020003000300070007000bee65000200020002000300030029052f0c83ece300020003000d0287ed650002000200030003ed62000200030007000700170049ec650002001d01b7ef7f0002000200020002000300030005000503c7a585ed6600020007010f016fece200020002000503e5ebf30002000555e7ede200020003000500e3ed620002000200070007078b10af4c73ebe200020017ebe200020003ebe700020005ec6a0002000300070a81ee62000200030003000300070017ede60002000200030003000300130bcbede3000200030003000500070007eced0002007f11c3ec62000200020003ec6300020003095f0d0fece300020003013708f9ece2000200030005002901ebece20002000300070059ede300020002000500070013ee620002000200070007000d000d001d0071ede2000200030007000d00530053ed620002000201a50b932965ec6200020002004fec62000200030011e77fed660002000501513d1bebe3000200032bfdf2010002000200020002000200020002000300050007000d0017003bbbb1ece300020003006b0649ede70002000300030007000b06a1103f (by decide +kernel),
    accept hn hu 410030790111577877222735082133974825000503 918 0xece50002ed62000200020005000b009d0655ec63000200020005ebe20002006d580dede200020005000500050007003b83d5edee00020002000200030005000bec620002001106cdede200020002000300030007000da32bee650002001f083f0cb5ece3000200030007000d00a7ebf100020013ed630002000200020005006703e5ece30002000300110013ede70002000200020003000300050241ed6200020002000700070047ebe200020002eee5000200020002000200030007000b0013002bed6500020061655398e3ed620002000200050035013909f7ebe300020003ed6200020002003b1d87eb620002ec6200020002000bec650002000b0067007febe200020002ed6a0002000200030007007100efec650002000b00efece70002ec63000200020007ece200020003000500530151ed66000200020003000300071da5ebe20002103deee700020002000200020002000200030003ec63000200030049009dec6200020002009dece20002000200030049ede30002000200020002000200075387eceb000200130059f0e5000200020002000200020002000200020002000300137cf7ed65000200020002000300031613ef65000200020002000200030013002900b51073ef6d000200020003000300030003000300050265eef30002000200020003000500050005000700b3ec650002007f05e7ee6300020003000b001f00350095ed670002000200020003000b0c41ecf10002017b5e1b817dece30002000300070007ece3000200020002000bed660002000300030003000734afebe50002ed67000200050007002b00c10a9fee6200020002000300030005003bebe200028fabece3000200030003000771e1ec6200020007042dec62000200071733ece20002000200030017ed660002000200030005000501b7ed650002000d0017ec710002000500170641eb650002ec6600020005003d1795efe5000200020002000200030003000700070013eeed0002000200020002000300050007001ded62000200030003000300430061ed62000200030011008300c7a207ece5000201073437ece200020003000501c9eb650002ed6700020005000700070017ec6700020007003d028deee30002000200020005000500bf03f5ed62000200020005000b00110095ebe300020003ec6200020002017506d9ec63000200030005ec62000200020191ee650002000700fb02230c41335fece5000200030003010f04cded620002000200030003ec67000200050007ee6a000200020002000300030007000b0013ede30002000300030005001d00290277ebe500026da5ece70002000d0059ece3000200020002001dec6700020003ebe20002000341bfec6700020005004933ebece200020005c9afebe50002017512b3ece20002000200070017079dede3000200030003ed66000200020003007100970607ef6700020002000200030003000300030005001d0a93ee6200020002000300030005006b00ad1723ed6200020003000300050005ec62000200020013ece30002000300290029a2a9ec6700020025ee6300020002000200020017002900e3ece600020005000b000b006deded0002000300050007000b0119ede20002000200030067017ba2d7ece3000200020002ece2000200070007000b00d3ee65000200020002000200030003000304cfee6d000200050005000b06fd13d5ec62000200020989181dec620002000200efed6300020002000200020025ede200020002000300056631eb650002bfcfed660002000300030011001d06dfece5000200530779ebe200020005ef6700020002000200020002000200020003001301c9ede20002000300df04b1184d87c7eb6b0002ed670002000700070007ece500020002000200032ba5ece600020002000200051d95ece5000204bd668bee6300020002000200020005000500050071ede2000200020003000b000d010fee63000200030005000700530059ec620002000200c5ece600020005001300170035ed6300020002000200070007ed67000200020005000b000d00c1ec650002ede50002000200030007001100110097ede7000200020002000500653841a18dece3000200030003ec670002000500c5eb650002ece2000200050013002f0065edea0002000200030013001f0025ec6200020002006d0c73ece5000204a9ed62000200020003000b000b63f5eb710002ece20002000d00c703a9074fed630002000200020005d7b3ee710002000200020002000300170305ece30002000200070011ece5000200020002000b0c9dec6500020dc9e53fece20002000201a5025fed62000200020003003bede20002000200030003000500070097ec6300020003dac9ede6000200020002000b013901cfebe300020003ec630002000300110ab5ede30002000300050017ec6d00020005006debe200020003b27bee6b00020003000300050007000b003b0f43ed62000200030003001300efed710002000200020003001febe50002051bee6e00020002000300030007001300c7201b (by decide +kernel)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem bundle5 {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    Seeds n 533690869669037871940702805317237071989231 := by
  exact ⟨
    accept hn hu 533690869669037871940702805317237071989227 889 0xede300020003000300350599ef6a000200020003000300050005008905510617ec620002000200170cfbede200020002000300030007009dece50002000300030065ede7000200020002000300b304e13167eee3000200030003006702e30f07ece600020003000500250061ede2000200020005000b001300430277ec620002000200c5ec6200020002000bede3000200020002000200490265ed7100020003000300030007ed6200020002000500050035006bece200020003ed65000200020003000300b306bbed6300020002000200020002eb620002ed6200020002000500079e8fece300020002000200174555ee620002000300030005000500054e4fed67000200050007000b17b37d09ee63000200030003026b546dece3000200020002000249e1ece200020002000b000dec62000200020007ece700020003000b000b170fece30002000300035471ed6600020003000500c1070966b9ede3000200030003000b19b5ebe300020003ebe200020002ee6600020003000300030013007100e342ddebe200020002eded000200020003000700251b23ec630002000305cbed6300020003000300030003ece2000200020003000ded63000200020002001300290139eee2000200030003000300030003001d001fee6300020002000b001700e3ece300020002000200110259ec670002000beb650002c59feb650002ec6200020007000b02a1ede500020007000b000b00c11795ec6200020002000709f7ec6300020003ee670002000300030005001702a52b2731c3f067000200020002000200020002000300050017001d29f3ede200020005000500050005000bec6200020003dd15eb620002ece20002000200290071017bede2000200030003002513c3ec6200020002001d125fed6d00020005228565fbec6500020011001300b5ee6200020003000300050005001f01afede3000200020002000200050013ebe2000200027303ede20002000300030b11ed6a0002000200030005001dece20002000200030011018debe500020151ece70002000b002901b11f9dec65000200170419ee6300020002000200020007000772077b4fece2000200a3ebe200020003ed6700020005000500050029002fec62000200070011ec6200020003011502cfec6300020003ebe20002144d3929ed6300020003020b058f49ab6539ede200020003000b032b122bebe200020002ece20002000300070067ebe200020d013835efea0002000200020002000300030007043f05d1ec620002000200250853ed6e0002000200030003000726f5ece200020011013901d3eceb00020013001fece20002000200677721ec620002000200110683ede2000200030007000d07c31d1bed67000200020002000303adec620002000300034c15ed620002000300030035ece2000200071df5ed66000200020003000300050283ed620002000500050007001db467ece2000200b30e5dece7000200070007001d002bece20002000200030059ec6200020003000733fdece5000200030035eeff00020002000200030005000500050007ece3000200030003000d0107ed6a00020003000b00531fafeee300020002000200020005002b277feb650002ebe5000200c11727ece6000200030005048114bdece5000200030003ece3000200030007ece200020002000300118c89ece200020003000705151c55ee6200020003000500050007ec620002000d002558f1ec630002000200026d25ece30002000300050011ebe50002001f05d5ede50002000300030035ed6200020003000300030005ebe3000200038215eef1000200020002000200020003000309491147ece2000200050007000bee6300020002000200020002000503b9eb620002ec6200020002032bece20002000200030003ede60002000300030005000500bf05adebe20002099bed620002000300070017ee6e000200020002000300030005000b00fbed6b0002000502abece300020002000200021039ece200020003001d002f076dec65000200030003eb650002ec650002002b0035ed730002000200020003025f1a2dee6200020003000300130407ece700020002000200031795ece3000200020002013d0277ede50002000200020003ece2000200020007002900a7ec670002000500a32089ede20002000300030003004f00efec6300020003000b0611ece200020003ee6500020002000200030047006500d31e49ec62000200020003ed6200020002000300030007ed6e00020005000d001d00610a1fec620002000540f9ed67000200020002000301fded650002000200020003008b3f8bed6600020007006dee63000200020002000200020002003d00dfebe700020017ee6500020002000200020003001300130013efe3000200020002000200020002002b008b010dec6700020083011509fdee7a000200020002000300050007008b2e79 (by decide +kernel),
    accept hn hu 533690869669037871940702805317237071989231 981 0xee6700020005001f0049ece50002000200020003ece2000200020007003b19b5ede20002000200030005003b006d06c5ec620002001f05cf3199ec620002000b000bec62000200020005ed6300020002000200020002ece300020002000200073401ec67000200050049ede20002000300050049ec62000200020005ebe2000202cf5ffbec62000200021d5debe50002002f70edece3000200030005000dede50002000200020003000d003bed6600020003000b001700c50a85ec6b000200050ec3ede3000200020002001700250653ed6200020007001ded62000200020005001100290a1fece200020003000d002b6641ede300020002000200020013010fece200020002000303b30427ede700020005001f00e312fdee62000200020005001f0035006b04fdec620002000300530095ece6000200030007000beeeb0002000200020003000300030011ec65000200030003ebe200020053041beb620002ebe200020002ee6f0002000200020002000300030007006dece50002000775d1ec62000200110161ef630002000200020002000200020002001f01610e35ed620002002f06111aa76b23ebe70002000deb620002ed630002000200020002015b0a3dede70002000500050047ece60002000d003b003bec6200020002004f018ded6b00020005000b0029018dede7000200020002000200030003ebe50002002503fbee620002000200030003001300e9026bece200020002000500b50773ec6e00020005ee63000200030003000b000d0011001fede3000200030005001700df01850935ed670002000200030137041bebe300020003ede300020003000b001d0137eee7000200020003000300030003000300110011ece3000200030003001f007fec7100020005ec6700020007000bede500020003000b000b004707eb21c1ed620002000201b7ee6b000200020002000300030007000d0013ede30002000200020002000d0029e07bece30002000200020011ee620002000300030005000b000d00170059ece700020005ee6b0002000200020002000200030003ee660002000200030005000500050017004fed6200020002000300050007ed62000200020013003d00ad0185ede300020003000300030047ece200020003000500110137eeeb000200020002000300030007000d0125ebff00020003ec65000200020003181dede700020003000d000d0017ec6a00020007ec6200020007003b0cb5ec6200020003003ded67000200050007000b0017001fede2000200020003000312cdec63000200030003ec630002000200027415edea00020002000200030003187f2353ed71000200050005000d001fede200020002000b001101991affed63000200020002000d0167efe50002000200020003000300030003000300b3ed6200020002000b000d000d00a7ec63000200020002ece20002000500050acfece200020005001f001f0049ede7000200030005eb6d0002ec6d0002000700110529ece200020002001300130043ebe300020003ede500020002000200030011001103adece30002000200020007ed6300020002000216e5ece200020002000500351021ec650002000b0017ebe200020005ede200020002000300030003001d0029ed6b00020005001dede700020002000200020003004300f1ec62000200021c13ede300020002000200020002003d0059ede300020003000300050017eb620002ece2000200020007000b0137ede300020002000200020005000bece20002000300b310bbeb6d0002ec6700020007000705e7ebe5000204c1ec6300020003ec620002003500610bb9ed620002008904430fd1ec630002000200028477eb620002ed63000200020002009501a5ed6200020003000500bf01510745ec6700020005ece20002000d00e95209efe50002000200020002000200020002000300030049ede70002000200020002000300050283ee630002000200020002001f1591ed6500020002000200030003148dec63000200030005ec6b00020005000bee6300020002000200070007000d0011006decee00020005001f08cbede7000200030003000500070013ed6d000200050005000bec620002000303adec6300020003000d0971ede600020003000300050013ec6300020003000521b5ebe500020017ece5000200020003033bed630002000300070007000b00a7ed66000200030005003bebe20002a8a9ede300020002000200020002000b0e95ee670002000200030005000500c7ed6600020002000200020005ec620002000200053659ebed00020005ec66000200031b23ebeb00027c93ed6300020002000200070011004fede50002002b04ff8dd3ece2000200020003003500b5ec6d0002000500e3ece30002000200020005ec62000200030007ed71000200020002000300031391ede5000200030003001f003d006bee73000200020002000200030005008b1b23eded00020005001febe200020007669bebe3000200039d97ece5000200020003266febe2000202ab05bfed630002000200020002ece2000200020007000792b9ece20002000b00130017eb6200028c99ede3000200030003000d001fee650002000200030003000d010debe20002001d6745ebe200020002ed7a0002000200030007002f0089ed6600020002000200051537ee6a0002000200020002000301252ce1edea00020002000200030003002b0655 (by decide +kernel),
    accept hn hu 533690869669037871940702805317237071989233 959 0xf06500020002000200020003000b000b000d004f3b9bece200020005000500350049ece500020003017bece300020003000300b55bfdee6600020002000200020005000d00a7ed62000200030007001701330d2def6f00020002000200020003000b000d004f01e7eee2000200030005001100110013003debe300020003edea00020002000200020003001f009dece5000200290c31eee3000200020002000200020002000200130047ece70002000500050005ec62000200030003ec63000200020002ec7100020005001d0137eee50002000200020002000330e55c4bee62000200020003000300050005000bed63000200020002000b00170185ed6b00020005001f0935ebe200020c5b10afec63000200030003ece200020003002f007f017beee50002000200020002000300b5431febed000224afed63000200020002001d0a3d13afece20002000200110071ec6200020003eb670002ec620002001d001f0097ede300020002000200110049006d08f5ee71000200020002000200030007ee6200020002000300030005001f568febe600020007c773ed62000200020003003b003dede20002000201fd021d07f7ed62000200030003000d003b0053ebe3000200036943f17300020002000200020003000b000b00a300ad03c708dbe84bebe200020002ede50002000200020002000300b5017beef700020002000200030007001f035f038bec67000200050005245ff0650002000200020002000300030003000d0013ebe200020005eee60002000200030003000300030005000543a9ece600020003000302c5ebe20002000372c7ee6a0002000200020003001101a31445ece300020003000700a7ebe200020003a5cbee65000200020002000200030011ece200020003000d21e9ec620002001f00970161ed630002000300030005000dece20002000b00c7ed6b00020002000300050005ebe3000200036f9dede7000200020002000200030003ece20002000200030409ede300020002000200020005001101c9f06500020002000200020003000b000d04432359ebe200020003ebe500020011089bec6b000200050005eb6b0002ebe7000202950347ed62000200020003000d0065ed63000200030003017b0455ed63000200020002001d001d00c5ee63000200020002000200050017ede30002000200020002001d0419de4fece200020005004308efef650002000200020002000200030003000b000bec62000201a5ece2000200020003001f02b3ede30002000200020005002500831241f06700020002000200020003000b0011009701514787ec6500020003000b061fece2000206c5ed7600020002000200020003b0414c7feb650002ec62000200050fb5cbddf1f40002000200020002000200030003000b000d0011003d010fec62000200020003ece20002000200050005ee6b00020002000200020003000700130133ed630002000200020083064706a1eced000200050007015dec66000200020003ebe2000206071d9fee6f00020002000200020003000dede7000200020002000300030043ede5000200020003002f006700970283ede300020002000200020005000bebe200020003ede30002000300030003003b50a1ec67000200050007ed620002000200030003000dede6000200020003000300050071ebe2000200035873ef7100020002000200020002000200030005ec62000200020b99ebe20002000dec620002000200f1ec62000200020003ece3000200030003000703b9ee65000200030003000d00ad02c5ebe2000200175cd7ece70002000700070779ebe3000200038f71f06500020002000200020003000300490107457ded6200020002000700070011163dede50002000200030003000701e71c33efe50002000200020002000200020002000300495243ec62000200020003ee67000200020002000200030003000300d3ef6a00020002000200020003000b000d01b7396bede500020013002f410bede60002000300030003000500070043ee73000200020002000200030005028d04ebec62000200030595eceb0002000b000d00110185ed630002000200020002eced000200050007001700e3ece2000200fb024bede20002000300070013001f00250175ece2000200050151ee6500020002000200020003000b000b00eff0650002000200020002000200030003000b0011001d00e30223ef6b000200020002000200030005000d21e9ec63000200030005ec6d000200050007ecf1000200020003000ded630002000200020005000b0371ec6500022cb7ece5000200020003000d1c13ee6200020002000300070017001700fbec62000200030067036ded630002000200020002ede30002000200020002001700670e87ede7000200050005002bebe50002004f0185ece20002000300f10f4f1511ede60002000200030005001d01b1ed630002000300050007022302a5f1670002000200020002000200020002000200020003ebe200020002ed650002000200020003000b05dbece30002000200020002ec6600020003004f01bbeee300020002000200020002000200050e572905ec6a0002001f00e9ece200020002000306f1ebe300020003ebe500020003eeea0002000200020003000300030003000b0043 (by decide +kernel),
    accept hn hu 533690869669037871940702805317237071989237 916 0xece2000200020007efe50002000200020002000200020003000300030e59ec67000200d3aa71ebe200020002ec6200020003000b0ad9ede20002000300030003000528bdebed0002ec670002003d003d00efed6200020002000300050007ce8fece2000200020007ece20002000300030003ece60002001f004f00ad13d5efe700020002000200030003000300050005ece200020003000500130241ece3000200030003001704e1ede50002000300030003000b000dede20002000200030003000509256b41ee62000200020007001d009dec6300020002000220ffec63000200030011f06d00020002000200020002000200020002000300030005ed630002000200050005000511c3ede20002000200030f6b3f37bb27ec620002000300038909ece2000200020007ede200020003000b002b004f00ef0a8bede700020002000200020003ed630002000200020002000257c5f0e700020002000200020002000300030003000d0e5956ff61c7ebe20002003d0551ece200020002ec620002000200490175ef67000200020002000200020003000300050335ece300020003000b0083ece500020002000200030ec3ede30002000200020002002503b3ec6200020002ebe3000200034e2beeee000200020002000200030005000506ad0959ede200020002000702590755ec62000200050011ece2000200020017001f0035ee6200020002000300030005ebe20002000243edee7f000200020002000300030005000b051bebe200020003ebe2000241efebe20002000debe200020002ece200020002000300890125ece200020002574dece50002000300070119ed6d00020005000500050035ebe20002001706bbece2000200131999edea000200020002000200030007ece200020002000b003500a3ece500020011004906df0d8dece20002000200070029ede60002000b00110017ece20002000300050065006bebe200020002ec62000200020003ed66000200020002000b0065047fec6200020007001fed6200020002000d004f0905ec62000200021ce1ec62000200030005ed6b000200050005000b000d000dec63000200020007ee62000200030003000318b9ed650002000200020003006101dfede20002000200030003001f04c1ec6300020003000b06d3ee67000200030005000500050043006bece30002000300032f0bebe5000200111f7beff10002000200030007000d000d000d09f7564deceb00020002000300a3ece200020002000500250101eee700020003000500070029003b00670cf1ece7000200030007000dec62000200020005ebe2000200024729ed620002000200070293ede3000200020002006d015d0277094ded730002000200020003ed6d00020003000300030011cc2beee500020002000200030007009508336fa38ee7eee30002000200050007009d0101ece3000200030005000516a9ed6300020003000300110017016fec6200020003000bede500020002000200020003ede20002000200030003000700070025ee6200020003000300030137026b06ad2cb3ec6200020002001defe30002000200020002000200050035ece300020003000300470133ed630002000200020002015108bfeb620002ee63000200020002000200050007003b0277ebe500020011ee6200020003000b000b001700350b7b7957eee2000200020007001700296221ed65000200020003003b0097009dede2000200020003000300030003ec6500020003043f071feee30002000200020002000200170233d16bece600020005000d001f008bece2000200020007000befe300020002000200020002022316552e2dec6200020002001d1fbbed63000200030003004f00ad19fdec620002000b048bed6300020002000200020005ede30002000200020002000200110355eee300020002000700070017007100958939ec6600020003000bed6200020089010d0ab5b999ece20002000200610119ece2000200050011004febe2000200055449ed630002000200070d79ece300020003000b9fc1ee6700020003000300030003000500054e05eee20002000200050005000b000d0373ece30002000300050067008bec6200020002010dede30002000200020005000d001301b7eee20002000200070007001d003501150959ee63000200020002000200020002009dee6300020003000700290f67125fefe5000200020002000200020002000200030003000300fbec62000200070049ec6700020005027705d1ee62000200020007002501fdece30002000200020011ede20002000300030007000b001301f7ebe70002000debe2000200b5ede2000200020005000d0011001f1a4dee62000200020007000b0089014b0833089feee20002000200030003000b01a5ec63000200030017a2f7ede60002000200030005000d051b051bec66000200020003ec6200020003ebe200020002edeb0002000300030003000b000b0773ece2000200030007036df0ea000200020002000200020002000300030003000300030007001d (by decide +kernel)⟩

theorem seeds {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) :
    ∃ p : ℕ, 5*n+4 ≤ 4*p ∧ 20*p ≤ 33*n ∧ Seeds n p := by
  by_cases h0 : n < 113384245181021273413066027923931394491818
  · exact ⟨142864148928086804500463195184153557059691,by omega,by omega,bundle0 hn hu⟩
  by_cases h1 : n < 147579493727678482855101814123212289782799
  · exact ⟨185950162096874888397428285795247485126327,by omega,by omega,bundle1 hn hu⟩
  by_cases h2 : n < 192087595010629136414576964414339787924032
  · exact ⟨242030369713392711882366975162068132784281,by omega,by omega,bundle2 hn hu⟩
  by_cases h3 : n < 250018774458279193428497001301204164307299
  · exact ⟨315023655817431783719906221639517247027197,by omega,by omega,bundle3 hn hu⟩
  by_cases h4 : n < 325421261993315775573599271534900654762299
  · exact ⟨410030790111577877222735082133974825000497,by omega,by omega,bundle4 hn hu⟩
  exact ⟨533690869669037871940702805317237071989231,by omega,by omega,bundle5 hn hu⟩

end WalkCover.Cert
end

section
namespace WalkCover
open List Strips

/- One extra strip using the four certified sums suffices to start the
strong induction. Here the labels are the alternating order of Strips. -/
set_option maxHeartbeats 1800000 in
theorem start_hit {m n p : ℕ} (hm : 10 ≤ m) (he : m%2 = n%2) (hp : p = m+n+1)
    (P : Cert.Seeds n p) {x y : ℕ} (hx : x < n-m) (hy : y < n-m)
    (hl : Skip.Link x y) : Edge n (label m n x) (label m n y) := by
  have hs : label m n x + label m n y = p-4 ∨ label m n x + label m n y = p ∨
      label m n x + label m n y = p+2 ∨ label m n x + label m n y = p+6 := by
    unfold Skip.Link at hl
    unfold label
    split_ifs <;> omega
  obtain ⟨a,b,c,d⟩ := P
  have hg : Nat.Prime (label m n x + label m n y) ∧
      Fresh n (label m n x + label m n y) := by
    rcases hs with e|e|e|e <;> rw [e] <;> assumption
  exact edge_ordinary (by omega) hg.1 (fun _ => hg.2)

theorem start_strip {m n p : ℕ} (hm : 10 ≤ m) (hn : m+10 ≤ n) (he : m%2 = n%2)
    (hp : p = m+n+1) (P : Cert.Seeds n p) :
    Both (Edge n) (Block m n (fun _ => 0) 0) := by
  have hperm := mapped (m := m) (n := n) (by omega) he
  have hc (i : ℕ) (h : i ∈ range (n-m)) : (label m n i)%2 = (m+1+i)%2 := by
    rw [mem_range] at h
    unfold label
    split <;> omega
  have mb (x : ℕ) : x ∈ range' (m+1) (n-m) ↔ Block m n (fun _ => 0) 0 x := by
    rw [mem_range'_1]
    simp only [Block,and_true]
    omega
  constructor
  · intro a
    by_cases h : a%2 = (m+1)%2
    · exact ⟨m+2,⟨by omega,by omega,rfl⟩, by omega⟩
    · exact ⟨m+1,⟨by omega,by omega,rfl⟩, h⟩
  · intro a b ha hb hab
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr ((mb a).mpr ha))
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr ((mb b).mpr hb))
    rw [hc i hi,hc j hj] at hab
    obtain ⟨l,hl,h₁,h₂,hpath⟩ := Skip.all _ (by omega) (by omega) i hi j hj (by omega)
    have hl' := (hl.map (label m n)).trans hperm
    refine ⟨l.map (label m n), hl'.nodup_iff.mpr (nodup_range' 1),
      fun z => hl'.mem_iff.trans (mb z),by simp [h₁],by simp [h₂],?_⟩
    rw [isChain_map, isChain_iff_getElem]
    intro i h
    exact start_hit hm he hp P (mem_range.mp (hl.subset (getElem_mem ..)))
      (mem_range.mp (hl.subset (getElem_mem ..))) (isChain_iff_getElem.mp hpath i h)

theorem ordinary_core {m n : ℕ} (hn : 2^136 ≤ n) (hm : 10*m ≤ 9*n)
    (he : m%2 = n%2) (hr : Strips.Ready m) :
    Covers n m (Core m) := by
  intro a b ha hb hf
  have me (z : ℕ) : z ∈ range' 1 m ↔ Core m z := by
    rw [mem_range'_1]
    unfold Core
    omega
  have pp : OddPrimePaths.Span (range' 1 m) a b := by
    obtain ⟨ne,⟨ev,op⟩|⟨od,oa,ob⟩⟩ := hf
    · exact (hr.1 (Nat.even_iff.mpr (he.trans ev))).2.2
        a ((me a).mpr ha) b ((me b).mpr hb) op
    · exact hr.2 (Nat.odd_iff.mpr (he.trans od)) a ((me a).mpr ha) b ((me b).mpr hb) oa ob ne
  obtain ⟨l,h,h₁,h₂,hc⟩ := pp
  have mv (z : ℕ) : z ∈ l ↔ Core m z := h.mem_iff.trans (me z)
  refine ⟨l,h.nodup_iff.mpr (nodup_range' 1), mv, h₁,h₂,?_⟩
  apply hc.imp_of_mem_imp
  intro x y hx hy e
  have := low_width hn
  have lx := ((mv x).mp hx).2
  have ly := ((mv y).mp hy).2
  exact ⟨e.1,e.2,fun _ => by omega⟩

theorem start_layer {n : ℕ} (hn : 2^136 ≤ n) (hu : n ≤ 2^138) : WalkCover.Ready n := by
  obtain ⟨p,hp₁,hp₂,P⟩ := Cert.seeds hn hu
  let m := p-n-1
  have hp : p = m+n+1 := by unfold m; omega
  have hm : n ≤ 4*m := by omega
  have hm' : 20*m ≤ 13*n := by omega
  have ho := P.2.1.1.eq_two_or_odd
  have he : m%2 = n%2 := by omega
  have full := start_strip (by omega) (by omega) he hp P
  have core := ordinary_core hn (by omega) he (Strips.extended (by omega) (by omega))
  apply glue (d:=1) (fun _ => 0) (by omega : m ≤ n) (fun _ _ _ => by decide)
    (fun r hr => by rw [show r = 0 by omega]; exact full) (inward hn hm)
  intro A _ a b ha hb hf
  have H := core a b ha hb hf
  by_cases ht : 0 ∈ A
  · have eq (z : ℕ) : Core m z ∨ Block m n (fun _ => 0) 0 z ↔ Body m n (fun _ => 0) A z := by
      simp only [Body,Block,ht,and_true]
    refine Route.ident (H.put b hb hf.1.symm (fun _ h g => (not_lt.mpr h.2 g.1))
      (fun _ _ => id) ?_) eq
    intro y hy e
    obtain ⟨u,hu',hu'',eu⟩ := to_single_strip hn hm hm' y hy.1 hy.2
    obtain ⟨v,hv',hv'',ev⟩ := to_single_strip hn hm hm' b hb.1 hb.2
    have h₁ := e.1
    have h₂ := eu.1
    have h₃ := ev.1
    exact ⟨u,v,eu,full.2 u v ⟨hu',hu'',rfl⟩ ⟨hv',hv'',rfl⟩ (by omega),edge_rev ev⟩
  exact H.ident (by simp [Body,ht])

theorem all_large (n : ℕ) (h : 2^136 ≤ n) : WalkCover.Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n (2^138) with hn|hn
    · exact start_layer h hn
    exact large_layer hn.le (fun m lo hi => ih m hi lo)

end WalkCover
end

section
namespace WalkCover
open OMA.S_mo_450427 List

theorem from_ready {n a b : ℕ} (h : Ready n)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a ≠ b)
    (hd : Admissible n a b) : HasPrimeSumPath n a b := by
  have f : Fit n a b := by
    have t := hd.1
    simp only [Nat.odd_iff, Nat.even_iff] at t
    unfold Fit
    omega
  obtain ⟨l,hl,hv,h₁,h₂,hc⟩ := h a b (Finset.mem_Icc.mp ha) (Finset.mem_Icc.mp hb) f
  refine ⟨l,(perm_ext_iff_of_nodup hl (nodup_range' 1)).mpr ?_,h₁,h₂,hc.imp fun _ _ e => e.2.1⟩
  intro x
  rw [hv,mem_range'_1]
  unfold Core
  omega

theorem classification (n a b : ℕ) (hn : 2 ≤ n)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a ≠ b) :
    HasPrimeSumPath n a b ↔ Admissible n a b := by
  by_cases tiny : n ≤ 12
  · exact Tiny.finite_base n a b hn tiny ha hb hab
  refine ⟨Tiny.path_admissible hab,?_⟩
  intro hd
  by_cases large : 2^136 ≤ n
  · exact from_ready (all_large n large) ha hb hab hd
  have old : Strips.Ready n := by
    rcases lt_or_ge n 301705526 with h|h
    · exact Strips.interval (by omega) h
    exact Strips.extended h (by omega)
  rcases lt_or_gt_of_ne hab with h|h
  · exact Strips.answer old ha hb h hd
  apply Tiny.path_reverse
  apply Strips.answer old hb ha h
  have h' := hd
  unfold Admissible at h' ⊢
  rw [Finset.pair_comm b a]
  simp only [Nat.odd_iff, Nat.even_iff] at h' ⊢
  exact ⟨by have := h'.1; omega,h'.2⟩

end WalkCover
end

theorem OMA.solution : type_of% @OMA.S_mo_450427.main := by
  exact WalkCover.classification
