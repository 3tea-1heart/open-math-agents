import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386454
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387034
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380152
-- The diagonal collision framework is due to @nnkostov. The path argument
-- adapts my horizontal entrance calculation to the sum of the coordinates.

/-!
# Diagonal entrance clocks from a terminal count and common paths

Write s = 2^m. Work at times 3s and 7s only. H1 bounds the total
number of sites on the later entrance by the earlier total. H2 asks
for occupied paths only for sites on the earlier entrance, with no
length or timing requirement. Their translates must be occupied too.

A path stays beyond the fastest diagonal at its initial time. Starting
from the tip, every step advances the birth clock by one, since parity
excludes ties and a backward move would have to revisit the unique
parent. The two clocks therefore agree after translating time by 4s.
The cardinality bound rules out any extra late sites, so agreement holds
throughout the interval and hence on all speed and parity samples.
Both terminal estimates remain hypotheses.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs knight_mem mem_nbrs' gen_mono gen_sw one_nbr)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (speed jump birth_parity)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1 (birth_iff shift_nbr)

/-- A single cardinality inequality for each scale, summing all three levels. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    let zone (p : ℤ × ℤ) := 7*s ≤ p.1+p.2 ∧ p.1+p.2 ≤ 7*s+2 ∧
      p.2 < p.1 ∧ 2*p.1-p.2 ≤ 6*s+10
    let v : ℤ × ℤ := (6*s,6*s)
    (((gen (7*2^m)).image (fun q => q-v)).filter zone).card ≤
      ((gen (3*2^m)).filter zone).card

/-- Nonbacktracking paths common to the two terminal boards. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    let v : ℤ × ℤ := (6*s,6*s)
    ∀ z : ℤ × ℤ, 7*s ≤ z.1+z.2 → z.1+z.2 ≤ 7*s+2 →
      z.2 < z.1 → 2*z.1-z.2 ≤ 6*s+10 → z ∈ gen (3*2^m) →
      ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), p 0 = (4*s,2*s) ∧ p n = z ∧
        (∀ i ≤ n, 6*s ≤ (p i).1+(p i).2 ∧ p i ∈ gen (3*2^m) ∧ p i+v ∈ gen (7*2^m)) ∧
        (∀ i < n, p (i+1) ∈ nbrs (p i)) ∧
        ∀ i, i+2 ≤ n → p (i+2) ≠ p i

lemma persists {a b : ℕ} (h : a ≤ b) : gen a ⊆ gen b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (gen_mono _)

private lemma reverse {p q : ℤ × ℤ} (h : p ∈ nbrs q) : q ∈ nbrs p := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub p q]
  rcases (knight_mem _).mp h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private lemma only {p q r : ℤ × ℤ} {t : ℕ}
    (hp : p ∈ gen (t+1) \ gen t) (hq : q ∈ nbrs p) (hr : r ∈ nbrs p)
    (aq : q ∈ gen t) (ar : r ∈ gen t) : q = r := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (one_nbr hp)
  have a := mem_filter.mpr (And.intro hq aq)
  have b := mem_filter.mpr (And.intro hr ar)
  rw [hz, mem_singleton] at a b
  exact a.trans b.symm

/-- Once an occupied neighbour exists, a site which is ever hit must
already be hit by the following instant. -/
private lemma by_next {p q : ℤ × ℤ} {t u : ℕ} (hp : p ∈ gen t)
    (edge : p ∈ nbrs q) (hq : q ∈ gen u) : q ∈ gen (t+1) := by
  induction u with
  | zero => exact persists (by omega : 0 ≤ t+1) hq
  | succ u ih =>
    by_cases old : q ∈ gen u
    · exact ih old
    by_cases le : u ≤ t
    · exact persists (by omega : u+1 ≤ t+1) hq
    have born : q ∈ gen (u+1) \ gen u := mem_sdiff.mpr ⟨hq, old⟩
    rw [birth_iff]
    refine Or.inr (card_eq_one.mpr ⟨p, ?_⟩)
    ext r
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr, ar⟩
      exact only born hr edge (persists (by omega : t ≤ u) ar) (persists (by omega : t ≤ u) hp)
    · rintro rfl
      exact ⟨edge, hp⟩


/-- In an occupied path to the far side of the leading diagonal, every step is one tick.
The previous vertex is already the unique parent, so a step cannot
go backwards in time without immediately retracing an edge. -/
lemma path_birth {n A U : ℕ} (p : ℕ → ℤ × ℤ)
    (start : p 0 ∈ gen A) (pos : 0 < A)
    (right : ∀ i ≤ n, 3*(A:ℤ) ≤ (p i).1 + (p i).2)
    (live : ∀ i ≤ n, p i ∈ gen U)
    (edge : ∀ i < n, p (i+1) ∈ nbrs (p i))
    (turn : ∀ i, i+2 ≤ n → p (i+2) ≠ p i) :
    ∀ i ≤ n, p i ∈ gen (A+i) \ gen (A+i-1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero =>
      refine mem_sdiff.mpr ⟨start, ?_⟩
      intro old
      have := (speed _ _ old).2.1
      have := right 0 hi
      omega
    | succ i =>
      have prev := ih i (by omega) (by omega)
      have ne := edge i hi
      have now : p i ∈ gen (A+i-1+1) \ gen (A+i-1) := by
        rwa [show A+i-1+1 = A+i by omega]
      have early : p (i+1) ∉ gen (A+i-1) := by
        intro h
        cases i with
        | zero =>
          have := right (0+1) hi
          have := (speed _ _ h).2.1
          omega
        | succ i =>
          have old := (mem_sdiff.mp (ih i (by omega) (by omega))).1
          have old' : p i ∈ gen (A+(i+1)-1) := by
            rwa [show A+(i+1)-1 = A+i by omega]
          exact turn i hi (only now ne (reverse (edge i (by omega))) h old')
      have late : p (i+1) ∉ gen (A+i) := by
        intro h
        have h' : p (i+1) ∈ gen (A+i-1+1) \ gen (A+i-1) := by
          rw [show A+i-1+1 = A+i by omega]
          exact mem_sdiff.mpr ⟨h,early⟩
        have ha := birth_parity _ _ now
        have hb := birth_parity _ _ h'
        rw [mem_nbrs'] at ne
        rcases ne with h|h|h|h|h|h|h|h <;> omega
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      exact mem_sdiff.mpr ⟨by_next (mem_sdiff.mp prev).1 (reverse ne) (live (i+1) hi), late⟩

private lemma on_path {n A U : ℕ} (p : ℕ → ℤ × ℤ)
    (start : p 0 ∈ gen A) (pos : 0 < A)
    (right : ∀ i ≤ n, 3*(A:ℤ) ≤ (p i).1 + (p i).2)
    (live : ∀ i ≤ n, p i ∈ gen U)
    (edge : ∀ i < n, p (i+1) ∈ nbrs (p i))
    (turn : ∀ i, i+2 ≤ n → p (i+2) ≠ p i) (u : ℕ) :
    p n ∈ gen (A+u) ↔ n ≤ u := by
  obtain ⟨h, h'⟩ := mem_sdiff.mp (path_birth p start pos right live edge turn n le_rfl)
  constructor
  · intro hu
    by_contra! hlt
    exact h' (persists (by omega : A+u ≤ A+n-1) hu)
  · intro hle
    exact persists (by omega : A+n ≤ A+u) h

/-- Both starting sites are on the leading diagonal. -/
lemma tips (m : ℕ) :
    (4*(2:ℤ)^m, 2*(2:ℤ)^m) ∈ gen (2*2^m) ∧
    (10*(2:ℤ)^m, 8*(2:ℤ)^m) ∈ gen (6*2^m) := by
  have h : 0 < (2:ℤ)^m := by positivity
  have a := jump (m+1) 0 (4*(2:ℤ)^m)
  simp only [zero_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,mul_zero,gen,
    mem_singleton,Prod.mk.injEq,pow_succ] at a
  have first : (4*(2:ℤ)^m,2*(2:ℤ)^m) ∈ gen (2*2^m) := by
    rw [show 3*((2:ℤ)^m*2)-4*2^m = 2*2^m by ring] at a
    rw [mul_comm (2:ℕ) (2^m), a]
    omega
  refine ⟨first, ?_⟩
  have b := jump (m+2) (2*2^m) (10*(2:ℤ)^m)
  rw [show (2:ℕ)*2^m+2^(m+2) = 6*2^m by rw [pow_succ,pow_succ]; ring] at b
  push_cast at b
  rw [show 3*(6*(2:ℤ)^m)-10*2^m = 8*2^m by ring,
      show 10*(2:ℤ)^m-2^(m+2) = 6*2^m by rw [pow_succ,pow_succ]; ring,
      show 10*(2:ℤ)^m-2*2^(m+2) = 2*2^m by rw [pow_succ,pow_succ]; ring,
      show 3*(2*(2:ℤ)^m)-2*2^m = 4*2^m by ring] at b
  apply b.mpr
  intro e
  have bad := (speed _ _ (e.mpr ((gen_sw _ _ _).mpr first))).1
  dsimp only at bad
  push_cast at bad
  omega

private lemma back (z v : ℤ × ℤ) (t : ℕ) :
    z ∈ (gen t).image (fun q => q-v) ↔ z+v ∈ gen t := by
  rw [mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · intro h
    exact ⟨z+v, h, add_sub_cancel_right _ _⟩

/-- The scalar bound is enough because paths already give one inclusion. -/
lemma no_extras (count : H1) (paths : H2) (m : ℕ) (hm : 4 ≤ m) (z : ℤ × ℤ)
    (low : 7*(2:ℤ)^m ≤ z.1+z.2) (high : z.1+z.2 ≤ 7*(2:ℤ)^m+2)
    (right : z.2 < z.1) (cap : 2*z.1-z.2 ≤ 6*(2:ℤ)^m+10)
    (hit : z + (6*(2:ℤ)^m,6*(2:ℤ)^m) ∈ gen (7*2^m)) : z ∈ gen (3*2^m) := by
  let s := (2:ℤ)^m
  let v : ℤ × ℤ := (6*s,6*s)
  let zone (q : ℤ × ℤ) := 7*s ≤ q.1+q.2 ∧ q.1+q.2 ≤ 7*s+2 ∧
    q.2 < q.1 ∧ 2*q.1-q.2 ≤ 6*s+10
  let A := (gen (3*2^m)).filter zone
  let B := ((gen (7*2^m)).image (fun q => q-v)).filter zone
  have sub : A ⊆ B := by
    intro w hw
    obtain ⟨live, hz⟩ := mem_filter.mp hw
    obtain ⟨n,p,_,hn,inside,_,_⟩ := paths m hm w hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 live
    have h := (inside n le_rfl).2.2
    rw [hn] at h
    exact mem_filter.mpr ⟨(back w v _).mpr h, hz⟩
  have eq := eq_of_subset_of_card_le sub (show B.card ≤ A.card from count m hm)
  have hz : z ∈ B := mem_filter.mpr ⟨(back z v _).mpr hit,low,high,right,cap⟩
  rw [← eq] at hz
  exact (mem_filter.mp hz).1

lemma all_times (count : H1) (paths : H2) (m : ℕ) (hm : 4 ≤ m) (z : ℤ × ℤ)
    (low : 7*(2:ℤ)^m ≤ z.1+z.2) (high : z.1+z.2 ≤ 7*(2:ℤ)^m+2)
    (right : z.2 < z.1) (cap : 2*z.1-z.2 ≤ 6*(2:ℤ)^m+10)
    (u : ℕ) (hu : u ≤ 2^m) :
    z ∈ gen (2*2^m+u) ↔ z + (6*(2:ℤ)^m,6*(2:ℤ)^m) ∈ gen (6*2^m+u) := by
  by_cases hit : z ∈ gen (3*2^m)
  · obtain ⟨n,p,h0,hn,inside,edge,turn⟩ := paths m hm z low high right cap hit
    let v : ℤ × ℤ := (6*(2:ℤ)^m,6*(2:ℤ)^m)
    have fst := on_path (n := n) (A := 2*2^m) (U := 3*2^m) p
      (by rw [h0]; exact (tips m).1) (by positivity)
      (fun i le => by push_cast; have := (inside i le).1; omega)
      (fun i le => (inside i le).2.1) edge turn u
    have snd := on_path (n := n) (A := 6*2^m) (U := 7*2^m) (fun i => p i + v)
      (by rw [h0]; simp only [v,Prod.mk_add_mk]
          rw [show 4*(2:ℤ)^m+6*2^m = 10*2^m by ring,show 2*(2:ℤ)^m+6*2^m = 8*2^m by ring]
          exact (tips m).2)
      (by positivity)
      (fun i le => by
        simp only [v, Prod.fst_add, Prod.snd_add]
        push_cast
        have := (inside i le).1
        omega)
      (fun i le => (inside i le).2.2)
      (fun i lt => (shift_nbr _ _ _).mpr (edge i lt))
      (fun i le h => turn i le (add_right_cancel h)) u
    simpa only [hn,v] using fst.trans snd.symm
  · have miss := mt (no_extras count paths m hm z low high right cap) hit
    exact iff_of_false (fun h => hit (persists (by omega : 2*2^m+u ≤ 3*2^m) h))
      (fun h => miss (persists (by omega : 6*2^m+u ≤ 7*2^m) h))

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro count paths m hm x y low high right cap
  dsimp only
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  have lt := mem_range.mp (mem_filter.mp hj).1
  simpa only [Prod.mk_add_mk] using
    all_times count paths m hm (x,y) low high right cap j (by omega)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
