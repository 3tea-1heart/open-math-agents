import OMAReductions.R_oeis_a399492_R1

/-!
# An aggregate criterion for the small-gap bound in A399492

Write R(N,d) for the number of pairs at distance d among a(0),...,a(N).
For each distinct gap d, take a snapshot of its count at the first occurrence.
H1 controls the total deficit of current counts relative to gap sizes.
H2 controls the total increase in counts since those snapshots.
Both are open estimates. Neither asks for a bound on each individual ratio.

In a prefix of L² gaps, all occurrences of D ≤ L except possibly the first
position have distinct predecessors d. Their snapshot counts are below L.
Each predecessor at least (A+1)L therefore costs at least L units of the
combined budget. Smaller predecessors are counted directly.

Source: Paul Agyemang, https://oeis.org/A399492
Credit: @dronhond
-/

namespace OMA.R_oeis_a399492_R1_H1_R2

open Finset OMA.S_oeis_a399492

/-- Total shortfall of pair counts, allowing a uniform scale factor A.
    Subtraction in the summand is truncated at zero. -/
def H1 : Prop :=
  let gap (i : ℕ) := a (i+1) - a i
  let reps (n d : ℕ) := (((range (n+1)) ×ˢ (range (n+1))).filter
    fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = d).card
  ∃ A B : ℕ, ∀ n : ℕ,
    (∑ d ∈ (range n).image gap, (d - A * reps n d)) ≤ B * n

/-- Count only representations that arrive after the first occurrence of d as a gap. -/
def H2 : Prop :=
  let gap (i : ℕ) := a (i+1) - a i
  let reps (n d : ℕ) := (((range (n+1)) ×ˢ (range (n+1))).filter
    fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = d).card
  let first (d : ℕ) := sInf {i : ℕ | gap i = d}
  ∃ C : ℕ, ∀ n : ℕ,
    (∑ d ∈ (range n).image gap, (reps n d - reps (first d + 1) d)) ≤ C * n

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a399492_R1.H1 := by
  classical
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/558366f5467cea4f78bb2a041ac21c38ac3116db/reductions/oeis-a399492.R1.lean
  -- Credit: @masmt555 for the prefix, recurrence and no_repeat arguments below.
  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  rintro ⟨A, B, deficit⟩ ⟨C, increase⟩
  refine ⟨1 + (A+1) + (B + A*C), ?_⟩
  intro L hL D hD
  let N := L^2
  let S := (range N).image gap
  let first (d : ℕ) := sInf {i : ℕ | gap i = d}
  let r (d : ℕ) := (pairs N d).card
  let start (d : ℕ) := (pairs (first d + 1) d).card
  let cost (d : ℕ) := (d - A * r d) + A * (r d - start d)
  have budget : (∑ d ∈ S, cost d) ≤ (B + A*C) * N := by
    unfold cost
    rw [sum_add_distrib, ← Finset.mul_sum, add_mul, mul_assoc A C]
    exact Nat.add_le_add (deficit N) (Nat.mul_le_mul_left A (increase N))

  let heavy := S.filter fun d => L ≤ cost d
  have few : heavy.card ≤ (B + A*C) * L := by
    apply Nat.le_of_mul_le_mul_right _ hL
    calc
      heavy.card * L = ∑ _d ∈ heavy, L := by simp
      _ ≤ ∑ d ∈ heavy, cost d := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ d ∈ S, cost d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)
      _ ≤ (B + A*C) * N := budget
      _ = (B + A*C) * L * L := by rw [show N = L * L by exact pow_two L, mul_assoc (B + A*C)]

  let J := (range N).filter fun i => gap (i+1) = D
  have mapped : Set.MapsTo gap (J : Set ℕ) (↑(range ((A+1)*L) ∪ heavy) : Set ℕ) := by
    intro i hi
    obtain ⟨hiN, he⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases low : gap i < (A+1)*L
    · exact .inl (mem_range.mpr low)
    right
    refine mem_filter.mpr ⟨mem_image_of_mem gap hiN, ?_⟩
    have before : first (gap i) ≤ i :=
      Nat.sInf_le (show i ∈ {j : ℕ | gap j = gap i} from rfl)
    have hstart : start (gap i) ≤ (pairs (i+1) (gap i)).card := by
      apply card_le_card
      apply filter_subset_filter
      exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
    rw [step] at he
    have bound := Nat.mul_le_mul_left A (show start (gap i) ≤ L by omega)
    rw [add_mul, one_mul] at low
    unfold cost
    rw [Nat.mul_sub]
    omega
  have unique : Set.InjOn gap (J : Set ℕ) := by
    intro i hi j hj hij
    exact no_repeat (Prod.ext hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have sizeJ := (card_le_card_of_injOn gap mapped unique).trans (card_union_le _ _)
  rw [card_range] at sizeJ
  have cover : ((range N).filter fun i => gap i = D) ⊆ insert 0 (J.image Nat.succ) := by
    intro i hi
    obtain ⟨hr, he⟩ := mem_filter.mp hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ j =>
      exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self j) (mem_range.mp hr)), he⟩, rfl⟩)
  have final := (card_le_card cover).trans (card_insert_le _ _)
  have imageBound : (J.image Nat.succ).card ≤ J.card := card_image_le
  change ((range N).filter fun i => gap i = D).card ≤ _
  rw [add_mul, add_mul 1, one_mul]
  omega

end OMA.R_oeis_a399492_R1_H1_R2
