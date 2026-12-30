import OMAReductions.R_oeis_a399492_R2_H1_R1_H1_R1

-- Credit: @inho6019-star
/-!
Two different issues can make a label's first response small. Its two-gap
representations may be scarce even over the whole trajectory, or enough may
exist but appear too late.  Both requirements below allow square-root many
exceptional labels per scale.  H1 is purely spatial and can use any horizon;
H2 requires a fixed fraction of the observed pairs to have occurred already
when the label is queried (equivalently, at its first query). The exceptional
sets may differ and need not be nested.

Related: @intellicoins1's root R3.H1 uses a uniform first-response bound.
@sashaMSU discussed stronger freezing conditions in notes #3019792/#3019794.
@Mikurox's notes #3237079-#3238061 study cumulative all-time versus late
counts at record crossings. Here the tests are per occupied width and at
its own query time, with independent square-root exceptional sets.
The recurrence and pair injectivity proofs adapt @masmt555's PR #124713
and the submitted leaf proof #383772. No uniform freezing or no-skip
assumption is used here.
-/
open Finset OMA.S_oeis_a399492

namespace OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1


/-- Many two-gap representations eventually exist for all but sparsely many labels. -/
def H1 : Prop :=
  let gap (i : ℕ) := a (i+1) - a i
  let diag (N y : ℕ) := ((range N).filter fun j => gap j + gap (j+1) = y).card
  ∃ A K : ℕ, ∀ Y : ℕ, ∃ E : Finset ℕ, E.card ≤ K * (Y.sqrt+1) ∧
    ∀ i : ℕ, gap i ≤ Y → gap i ∉ E → ∃ N : ℕ, gap i ≤ A * (1 + diag N (gap i))

/-- At a query time one already sees a fixed fraction of the two-gap
representations at any horizon, outside a potentially different sparse set. -/
def H2 : Prop :=
  let gap (i : ℕ) := a (i+1) - a i
  let diag (N y : ℕ) := ((range N).filter fun j => gap j + gap (j+1) = y).card
  ∃ B L : ℕ, ∀ Y : ℕ, ∃ E : Finset ℕ, E.card ≤ L * (Y.sqrt+1) ∧
    ∀ i N : ℕ, gap i ≤ Y → gap i ∉ E →
      1 + diag N (gap i) ≤ B * (1 + diag i (gap i))

section
set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_oeis_a399492_R2_H1_R1_H1_R1.H2 := by
  classical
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

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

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
        exact ⟨by simp only [mem_product, mem_range]; constructor <;> omega, by omega, same.symm⟩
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
  let diag (N y : ℕ) := ((range N).filter fun j => gap j + gap (j+1) = y).card
  have mono : StrictMono a := strictMono_nat_of_lt_succ advance
  have gap_le (i : ℕ) : gap i ≤ i+1 := by
    cases i with
    | zero => decide
    | succ k =>
      rw [step k]
      have bnd : (pairs (k+1) (gap k)).card ≤ (range (k+1)).card := by
        apply card_le_card_of_injOn (fun t : ℕ × ℕ => t.1)
        · intro t ht
          obtain ⟨hm, lt, _⟩ := mem_filter.mp ht
          have := mem_range.mp (mem_product.mp hm).2
          exact mem_range.mpr (show t.1 < k+1 by omega)
        · intro t ht w hw eq
          obtain ⟨_,tl,te⟩ := mem_filter.mp ht
          obtain ⟨_,wl,we⟩ := mem_filter.mp hw
          change t.1 = w.1 at eq
          apply Prod.ext eq
          apply mono.injective
          have tl' := mono tl
          have wl' := mono wl
          rw [eq] at te tl'
          omega
      simp only [card_range] at bnd
      omega
  have visible (i : ℕ) : 1 + diag i (gap i) ≤ gap (i+1) := by
    rw [step i]
    apply Nat.add_le_add_left
    apply card_le_card_of_injOn (fun j : ℕ => (j,j+2))
    · intro j hj
      obtain ⟨mem,eq⟩ := mem_filter.mp hj
      have hj' := mem_range.mp mem
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (show j < i+1+1 by omega),mem_range.mpr (show j+2 < i+1+1 by omega)⟩, show j < j+2 by omega, ?_⟩
      change a (j+2) - a j = gap i
      have hj1 : a j < a (j+1) := advance j
      have hj2 : a (j+1) < a (j+2) := advance (j+1)
      change (a (j+1)-a j) + (a (j+2)-a (j+1)) = gap i at eq
      omega
    · intro j _ k _ eq
      exact congrArg Prod.fst eq
  rintro ⟨A,K,hA⟩ ⟨B,L,hB⟩
  let C := A*B+K+L+2
  refine ⟨2*C+1, ?_⟩
  intro n
  let T := n.sqrt+1
  let c (i : ℕ) := ((range i).filter fun j => gap j = gap i).card
  obtain ⟨E,smallE,hE⟩ := hA n
  obtain ⟨F,smallF,hF⟩ := hB n
  have firstBound (j : ℕ) (jlt : j<n) (ej : gap j ∉ E) (fj : gap j ∉ F) :
      gap j ≤ A*B*gap (j+1) := by
    have yb : gap j ≤ n := (gap_le j).trans (by omega)
    obtain ⟨N,hn⟩ := hE j yb ej
    change gap j ≤ A*(1+diag N (gap j)) at hn
    have hn' := hF j N yb fj
    change 1 + diag N (gap j) ≤ B*(1+diag j (gap j)) at hn'
    calc
      gap j ≤ A*(B*(1+diag j (gap j))) := hn.trans (Nat.mul_le_mul_left _ hn')
      _ = (A*B)*(1+diag j (gap j)) := by ring
      _ ≤ A*B*gap (j+1) := Nat.mul_le_mul_left _ (visible j)
  have row (i : ℕ) (ilt : i<n) (hi : gap i ≤ T) : c i ≤ C*T := by
    let labels := range (A*B*T+1) ∪ (E∪F)
    let code (j : ℕ) := if j = 0 then 0 else gap (j-1) + 1
    have hcard : c i ≤ (insert 0 (labels.image Nat.succ)).card := by
      apply card_le_card_of_injOn code
      · intro j hj
        obtain ⟨m,e⟩ := mem_filter.mp hj
        have ji := mem_range.mp m
        cases j with
        | zero => simp [code]
        | succ j =>
          have mem : gap j ∈ labels := by
            by_cases ej : gap j ∈ E
            · exact mem_union_right _ (mem_union_left _ ej)
            by_cases fj : gap j ∈ F
            · exact mem_union_right _ (mem_union_right _ fj)
            apply mem_union_left
            apply mem_range.mpr
            have bd := firstBound j (by omega) ej fj
            have sm : gap (j+1) ≤ T := e.trans_le hi
            have := bd.trans (Nat.mul_le_mul_left (A*B) sm)
            omega
          exact mem_insert_of_mem (by simpa [code] using mem_image_of_mem Nat.succ mem)
      · intro j hj k hk eq
        obtain ⟨_,je⟩ := mem_filter.mp hj
        obtain ⟨_,ke⟩ := mem_filter.mp hk
        cases j with
        | zero =>
          cases k with
          | zero => rfl
          | succ k => simp [code] at eq
        | succ j =>
          cases k with
          | zero => simp [code] at eq
          | succ k =>
            have z : gap j = gap k := by simpa [code] using eq
            have t : j=k := no_repeat (Prod.ext z (je.trans ke.symm))
            omega
    have b1 := card_union_le (range (A*B*T+1)) (E∪F)
    have b2 := card_union_le E F
    have b3 := card_image_le (f := Nat.succ) (s := labels)
    have b4 := card_insert_le 0 (labels.image Nat.succ)
    change labels.card ≤ _ at b1
    simp only [card_range] at b1
    change E.card ≤ K*T at smallE
    change F.card ≤ L*T at smallF
    have pos : 1 ≤ T := by dsimp [T]; omega
    dsimp [C]
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega
  change (∑ i ∈ range n, if gap i ≤ T ∧ T < c i + 1 ∧ 2 * gap (i+2) < c i + 1
    then 2*c i+1 else 0) ≤ (2*C+1)*n*T
  calc
    _ ≤ ∑ _i ∈ range n, (2*C+1)*T := by
      apply sum_le_sum
      intro i im
      split_ifs with e
      · have bd := row i (mem_range.mp im) e.1
        have ht : 0<T := Nat.succ_pos _
        rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
        omega
      · exact Nat.zero_le _
    _ = _ := by simp; ring

end

end OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1
