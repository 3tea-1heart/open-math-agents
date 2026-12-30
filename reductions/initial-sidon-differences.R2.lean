import OMAStatements.S_initial_sidon_differences

-- Reduction initial-sidon-differences.R2 of Is the initial run of Sidon differences bounded by O(n^(3/2))?
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_initial_sidon_differences_R2

/- If the initial run has length at least 2r−1, move an interval of
length 2r independently at each mark a, by any multiple 2r*s(a)
between 2r and 2r*K. Count other marks in these shifted windows.
Their sum is always at least r − 2√K n√n. Thus H2 is a question
about sparse choices strictly beyond the short labels in use. For
large r all the choices would have to be simultaneously expensive.

The proof smooths twice by a length-r box and uses the energy H1
of the first difference. H1 follows from the window identity used in
J. Johnson, Long initial intervals in Sidon difference sets, section 2.
For two distinct offsets in [0,2r), the translated indicators have
inner product one. Each has squared norm n. Expanding the norm of
their signed sum with r plus and r minus signs gives 2r(n−1).
H2 is open. The reverse implication from the desired bound to H2
follows by selecting the first interval everywhere and bounding its
number of occupied labels by 2r. -/

open Finset OMA.S_initial_sidon_differences
open scoped Pointwise

/-- Adjacent windows have a bounded total squared difference, even when
the set of start positions extends far outside the occupied interval. -/
def H1 : Prop :=
  ∀ (A : Finset ℤ) (r : ℕ), IsSidon A → 2 * r ≤ L A + 1 →
    ∀ X : Finset ℤ,
      let F := fun x : ℤ => ∑ i ∈ range r, if x + i ∈ A then (1 : ℝ) else 0
      ∑ x ∈ X, (F (x+r) - F x)^2 ≤ 2 * (r : ℝ) * A.card

/-- At each marked origin, select one of a bounded number of disjoint
later intervals of width 2r. Bound the total number of incidences of
selected intervals with marks. Only labels from 2r onward are charged. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (A : Finset ℤ) (r : ℕ), 2 ≤ A.card →
    IsSidon A → 0 < r → 2 * r ≤ L A + 1 →
      ∃ s : ℤ → ℕ, (∀ a ∈ A, 1 ≤ s a ∧ s a ≤ K) ∧
        (∑ a ∈ A, ∑ i ∈ range (2*r),
          if a + ((2*r*s a : ℕ) : ℤ) + i ∈ A then (1 : ℝ) else 0)
          ≤ K * (A.card : ℝ) * Real.sqrt A.card

lemma covered (A : Finset ℤ) : Icc (1 : ℤ) (L A) ⊆ A - A := by
  let S := {k : ℕ | Icc (1 : ℤ) k ⊆ A - A}
  have z : 0 ∈ S := by simp [S]
  have bd : BddAbove S := by
    refine ⟨∑ a ∈ A - A, a.natAbs, ?_⟩
    intro n hn
    by_cases h : n = 0
    · simp [h]
    have hm : (n : ℤ) ∈ A - A := hn (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simpa using single_le_sum (f := fun a : ℤ => a.natAbs) (fun _ _ => Nat.zero_le _) hm
  exact Nat.sSup_mem ⟨0,z⟩ bd

lemma pairOne (A : Finset ℤ) (ha : IsSidon A) (d : ℕ) (hd : 0 < d) (hl : d ≤ L A)
    (b : ℤ → ℝ) (hb : ∀ x, b x = if x ∈ A then 1 else 0) :
    ∑ a ∈ A, b (a+d) = 1 := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_sub.mp (covered A ((mem_Icc (x := (d : ℤ))).mpr
    ⟨by omega, by omega⟩))
  rw [sum_eq_single_of_mem y hy]
  · rw [hb, show y+(d:ℤ)=x by omega, if_pos hx]
  · intro a ha' hne
    rw [hb, if_neg]
    intro h
    have eq : (a + (d : ℤ), a) = (x,y) :=
      ha d (by omega) ⟨h,ha',by simp⟩ ⟨hx,hy,he⟩
    exact hne (congrArg Prod.snd eq)

lemma mass214 (A : Finset ℤ) (ha : IsSidon A) (hn : 2 ≤ A.card)
    (r : ℕ) (hl : 2*r ≤ L A + 1)
    (b : ℤ → ℝ) (hb : ∀ x, b x = if x ∈ A then 1 else 0)
    (F G : ℤ → ℝ) (hf : ∀ x, F x = ∑ i ∈ range r, b (x+i))
    (hg : ∀ x, G x = ∑ i ∈ range r, F (x+i)) :
    (r : ℝ)^2 ≤ ∑ a ∈ A, G a := by
  simp only [hg, hf]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range r, ∑ _j ∈ range r, (1 : ℝ) := by simp [sq]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm (s := A)]
      refine sum_le_sum fun j hj => ?_
      rw [show (fun a : ℤ => b (a+i+j)) = (fun a : ℤ => b (a+↑(i+j : ℕ))) from
        funext fun a => by simp [add_assoc]]
      by_cases h : i+j = 0
      · simp only [h, Nat.cast_zero, add_zero]
        calc
          _ ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
          _ = _ := by
            symm
            calc
              _ = ∑ _a ∈ A, (1 : ℝ) := sum_congr rfl fun a hmem => by rw [hb, if_pos hmem]
              _ = _ := by simp
      · have := mem_range.mp hi
        have := mem_range.mp hj
        exact (pairOne A ha (i+j) (by omega) (by omega) b hb).ge

lemma step214 (h1 : H1) (A : Finset ℤ) (ha : IsSidon A) (r : ℕ) (hl : 2*r ≤ L A + 1)
    (F G : ℤ → ℝ)
    (hf : ∀ x, F x = ∑ i ∈ range r, if x+i ∈ A then (1:ℝ) else 0)
    (hg : ∀ x, G x = ∑ i ∈ range r, F (x+i)) (x : ℤ) (d : ℕ) :
    (G (x+d) - G x)^2 ≤ d * (2 * (r : ℝ) * A.card) := by
  have e : ∀ z, G (z+1) - G z = F (z+r) - F z := by
    intro z
    have e' := sum_range_sub (fun k : ℕ => F (z+k)) r
    simp only [Nat.cast_zero,add_zero, Nat.cast_add, Nat.cast_one, sum_sub_distrib] at e'
    rw [hg, hg, ← e']
    congr 1
    exact sum_congr rfl fun i _ => by congr 1; omega
  let f := fun i : ℕ => F (x+i+r) - F (x+i)
  have hs : ∑ i ∈ range d, f i = G (x+d) - G x := by
    simpa only [Nat.cast_zero,add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc, e, f]
      using sum_range_sub (fun k : ℕ => G (x+k)) d
  let X := (range d).image (fun i : ℕ => x+i)
  have hX : ∑ i ∈ range d, (f i)^2 ≤ 2 * (r : ℝ) * A.card := by
    have hj : Set.InjOn (fun i : ℕ => x+i) ↑(range d) :=
      fun i _ j _ h => by dsimp at h; omega
    change ∑ i ∈ range d, (fun z : ℤ => (F (z+r) - F z)^2) (x+i) ≤ _
    rw [← sum_image (f := fun z : ℤ => (F (z+r) - F z)^2) hj]
    simpa only [hf] using h1 A r ha hl X
  rw [← hs]
  calc
    _ ≤ d * (∑ i ∈ range d, (f i)^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1:ℝ)) f
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

lemma ceiling214 (A : Finset ℤ) (r : ℕ)
    (F G : ℤ → ℝ)
    (hf : ∀ x, F x = ∑ i ∈ range r, if x+i ∈ A then (1:ℝ) else 0)
    (hg : ∀ x, G x = ∑ i ∈ range r, F (x+i)) (x : ℤ) :
    G x ≤ (r : ℝ) * (∑ i ∈ range (2*r), if x+i ∈ A then (1:ℝ) else 0) := by
  rw [hg]
  let b := fun i : ℕ => if x+i ∈ A then (1:ℝ) else 0
  suffices h : ∀ i ∈ range r, F (x+i) ≤ ∑ j ∈ range (2*r), b j by
    simpa [nsmul_eq_mul, b] using sum_le_card_nsmul _ _ _ h
  intro i hi
  rw [hf]
  have hj : Set.InjOn (fun j : ℕ => i+j) ↑(range r) := fun j _ k _ h => Nat.add_left_cancel h
  calc
    _ = ∑ j ∈ (range r).image (fun j => i+j), b j := by
      rw [sum_image hj]
      simp [b, add_assoc]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold b; split <;> norm_num)
      intro k hk
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hj'; omega)

/-- Moving the interval independently at each mark can lose at most a square-root
error in the total. The lower bound is uniform over all such choices. -/
lemma move214 (h1 : H1) (A : Finset ℤ) (ha : IsSidon A) (hn : 2 ≤ A.card)
    (r K : ℕ) (hr : 0 < r) (hl : 2*r ≤ L A + 1)
    (s : ℤ → ℕ) (hs : ∀ a ∈ A, s a ≤ K) :
    (r : ℝ) ≤
      (∑ a ∈ A, ∑ i ∈ range (2*r),
        if a + ((2*r*s a : ℕ) : ℤ) + i ∈ A then (1 : ℝ) else 0)
        + 2 * Real.sqrt K * A.card * Real.sqrt A.card := by
  let b := fun x : ℤ => if x ∈ A then (1 : ℝ) else 0
  let F := fun x : ℤ => ∑ i ∈ range r, b (x+i)
  let G := fun x : ℤ => ∑ i ∈ range r, F (x+i)
  let P := fun a : ℤ => ∑ i ∈ range (2*r), b (a+↑(2*r*s a : ℕ)+i)
  let E := 2 * Real.sqrt K * Real.sqrt A.card
  have eq : E^2 = (4:ℝ)*K*A.card := by
    unfold E
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have single : ∀ a ∈ A, G a ≤ (r:ℝ) * (P a + E) := by
    intro a h
    let d := 2*r*s a
    have dB : (d:ℝ) ≤ 2*r*(K:ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (2*r) (hs a h)
    have hsq : (G (a+d) - G a)^2 ≤ ((r:ℝ)*E)^2 := calc
      _ ≤ _ := step214 h1 A ha r hl F G (fun _ => rfl) (fun _ => rfl) a d
      _ ≤ (2*r*(K:ℝ))*(2*r*A.card) := mul_le_mul_of_nonneg_right dB (by positivity)
      _ = _ := by rw [mul_pow, eq]; ring
    have delta : G a - G (a+d) ≤ (r:ℝ)*E := by
      have pos : 0 ≤ (r:ℝ)*E := by unfold E; positivity
      exact le_of_sq_le_sq (by rw [sub_sq_comm]; exact hsq) pos
    have u : G (a+d) ≤ (r:ℝ)*P a := ceiling214 A r F G (fun _ => rfl) (fun _ => rfl) _
    linarith
  have lb := mass214 A ha hn r hl b (fun _ => rfl) F G (fun _ => rfl) (fun _ => rfl)
  have f := lb.trans (sum_le_sum single)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sq] at f
  have t := le_of_mul_le_mul_left f (show 0 < (r : ℝ) by positivity)
  change (r : ℝ) ≤ (∑ a ∈ A, P a) + _
  unfold E at t
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_initial_sidon_differences.main := by
  rintro h1 ⟨K,hK,hs⟩
  refine ⟨2 * ((K : ℝ) + 2 * Real.sqrt K), by positivity, ?_⟩
  intro n hn A hc ha
  subst n
  let r := (L A + 1) / 2
  have hrL : 2*r ≤ L A + 1 := by unfold r; omega
  have rL : L A ≤ 2*r := by unfold r; omega
  by_cases hr : r = 0
  · rw [show L A = 0 by omega, Nat.cast_zero]
    positivity
  obtain ⟨s,h,hu⟩ := hs A r hn ha (by omega) hrL
  have e := move214 h1 A ha hn r K (by omega) hrL s (fun a h' => (h a h').2)
  have ex : (A.card : ℝ) ^ ((3:ℝ)/2) = A.card * Real.sqrt A.card := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [ex]
  have lr : (L A : ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast rL
  linarith

end OMA.R_initial_sidon_differences_R2
