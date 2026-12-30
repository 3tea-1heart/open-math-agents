import OMAReductions.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1

-- Credit: @inho6019-star
/-!
For a width y use the first gap at least y, not necessarily an occurrence of
y. At that single checkpoint, count all ordered-in-time pairs of terms at
distance r, and add 2 to obtain a lower bound on every later response to r.
The children bound two different defects of this finite profile outside
square-root-sized sets: an adjacent-sum defect on its inner band and a
response-floor defect on a larger band. Very large future inputs are handled
by a *different* good checkpoint near that input, which exists by sparsity.
The conclusion is all-horizon stabilization outside the combined exceptional
set. Neither finite-profile hypothesis is asserted to hold here.

The recurrence conversion follows @masmt555's #124713 and the parent reduction
#385625. The freezing question was discussed by @sashaMSU (#3019792/#3019794)
and @Mikurox (notes #3237079-#3238061).
-/

open Finset OMA.S_oeis_a399492

namespace OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-- The inner band at first crossing has enough visible differences to force
a strict adjacent-sum barrier, except on sparsely many widths. -/
def H1 : Prop :=
  let g (i : ℕ) := a (i+1) - a i
  let q (t r : ℕ) := 2 + (((range (t+1)) ×ˢ (range (t+1))).filter
    fun z : ℕ×ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = r).card
  ∃ K : ℕ, ∀ Y : ℕ, ∃ E : Finset ℕ, E.card ≤ K * (Y.sqrt+1) ∧
    ∀ y : ℕ, y ≤ Y → y ∉ E → ∀ t : ℕ, y ≤ g t → (∀ s < t, g s < y) →
      ∀ r : ℕ, 3*y ≤ 7*r → 7*r ≤ 4*y → y < r + q t r

/-- The larger band at first crossing has enough visible differences to keep
responses above the floor, except on sparsely many widths. -/
def H2 : Prop :=
  let g (i : ℕ) := a (i+1) - a i
  let q (t r : ℕ) := 2 + (((range (t+1)) ×ˢ (range (t+1))).filter
    fun z : ℕ×ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = r).card
  ∃ K : ℕ, ∀ Y : ℕ, ∃ E : Finset ℕ, E.card ≤ K * (Y.sqrt+1) ∧
    ∀ y : ℕ, y ≤ Y → y ∉ E → ∀ t : ℕ, y ≤ g t → (∀ s < t, g s < y) →
      ∀ r : ℕ, 3*y ≤ 7*r → r ≤ 4*y → 3*y ≤ 7*q t r

section
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1.H2 := by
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

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  let q (t r : ℕ) := 2 + (pairs t r).card
  have floor {t j : ℕ} (tj : t ≤ j) : q t (gap j) ≤ gap (j+1) := by
    have grow : pairs t (gap j) ⊂ pairs (j+1) (gap j) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
      · apply Finset.filter_subset_filter
        exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
      · refine ⟨(j,j+1),?_,?_⟩
        · apply mem_filter.mpr
          exact ⟨by simp only [mem_product, mem_range]; constructor <;> omega, by omega, rfl⟩
        · simp [pairs] <;> omega
    have := card_lt_card grow
    rw [step]
    dsimp [q]
    omega
  have first (j y : ℕ) (hit : y ≤ gap j) :
      ∃ t ≤ j, y ≤ gap t ∧ ∀ s < t, gap s < y := by
    have ex : ∃ t, y ≤ gap t := ⟨j,hit⟩
    exact ⟨Nat.find ex,Nat.find_min' ex hit,Nat.find_spec ex,
      fun s hs => Nat.lt_of_not_ge (Nat.find_min ex hs)⟩
  have nearby (K r : ℕ) (E : Finset ℕ) (size : E.card ≤ K*(r.sqrt+1))
      (large : (8*(K+1))^2 ≤ r) : ∃ z, r/2 < z ∧ z ≤ r ∧ z ∉ E := by
    have hs := Nat.le_sqrt'.mpr large
    have h8 : 8*K ≤ r.sqrt := by omega
    have hpos : 1 ≤ r.sqrt := by omega
    have h1 := Nat.mul_le_mul_right r.sqrt h8
    have h2 := Nat.mul_le_mul_left (4*K) (show r.sqrt+1 ≤ 2*r.sqrt by omega)
    have h3 := Nat.sqrt_le' r
    have h4 : 4*(K*(r.sqrt+1)) ≤ r := by nlinarith only [h1,h2,h3]
    by_contra! nope
    have sub : Ico (r/2+1) (r+1) ⊆ E := by
      intro z hz
      have hm := mem_Ico.mp hz
      exact nope z (by omega) (by omega)
    have hcard := card_le_card sub
    rw [Nat.card_Ico] at hcard
    have hr : 0 < r := (show 0 < r.sqrt by omega).trans_le (Nat.sqrt_le_self r)
    omega
  rintro ⟨K,hbar⟩ ⟨L,hfloor⟩
  let D := (8*(L+1))^2
  refine ⟨1,K+L+(D+1),?_⟩
  intro Y
  obtain ⟨E,hE,bar⟩ := hbar Y
  obtain ⟨F,hF,band⟩ := hfloor Y
  refine ⟨(E ∪ F) ∪ range (D+1),?_,?_⟩
  · have h := card_union_le (E ∪ F) (range (D+1))
    have h' := card_union_le E F
    rw [card_range] at h
    have one : D+1 ≤ (D+1)*(Y.sqrt+1) := by
      calc
        _ = (D+1)*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · intro i N bound good
    let y := gap i
    change y ≤ Y at bound
    change y ∉ (E ∪ F) ∪ range (D+1) at good
    simp only [mem_union,mem_range,not_or] at good
    obtain ⟨⟨ne,nf⟩,past⟩ := good
    obtain ⟨t,ti,ht,early⟩ := first i y (by rfl)
    have barY (r : ℕ) (h : 3*y ≤ 7*r) (h' : 7*r ≤ 4*y) : y < r + q t r :=
      bar y bound ne t ht early r h h'
    have bandY (r : ℕ) (h : 3*y ≤ 7*r) (h' : r ≤ 4*y) : 3*y ≤ 7*q t r :=
      band y bound nf t ht early r h h'
    have kept : ∀ j ≥ t, 3*y ≤ 7*gap j := by
      intro j tj
      induction j, tj using Nat.le_induction with
      | base => omega
      | succ j tj ih =>
        by_cases inside : gap j ≤ 4*y
        · have hh := bandY (gap j) ih inside
          have hh' := floor tj
          omega
        · obtain ⟨F',sz,band'⟩ := hfloor (gap j)
          have big : D ≤ gap j := by omega
          obtain ⟨z,zh,zr,zgood⟩ := nearby L (gap j) F' sz big
          obtain ⟨u,uj,hu,earlyU⟩ := first j z zr
          have hh : 3*z ≤ 7*q u (gap j) :=
            band' z zr zgood u hu earlyU (gap j) (by omega) (by omega)
          have hh' := floor uj
          omega
    have exclude (j : ℕ) (ij : i ≤ j) : y < gap j + gap (j+1) := by
      have tj : t ≤ j := ti.trans ij
      by_cases inside : 7*gap j ≤ 4*y
      · have hb := barY (gap j) (kept j tj) inside
        have hf := floor tj
        omega
      · have hnext := kept (j+1) (by omega)
        omega
    let diag (n : ℕ) := (filter (fun j => gap j + gap (j+1) = y) (range n)).card
    change 1 + diag N ≤ 1*(1+diag i)
    have hcard : diag N ≤ diag i := by
      apply card_le_card
      intro j hj
      obtain ⟨_,hj⟩ := mem_filter.mp hj
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,hj⟩
      by_contra! ij
      exact (exclude j ij).ne' hj
    omega

end

end OMA.R_oeis_a399492_R2_H1_R1_H1_R1_H2_R1_H2_R1
