import OMAStatements.S_oeis_a367746

-- Credit: @bjquinn
-- A return to x at distance g = r.length + 1 can be tested using only
-- the prefix ending at that return. If g >= x and both g-1 and g-x are
-- absent, then the next three values are g-1, g-x, x-2.
-- Even x gives two new values of opposite parity, hence another even
-- input for H1. H2 only needs odd x whose lower neighbor is still absent.

namespace OMA.R_oeis_a367746_R2
open OMA.S_oeis_a367746

/-- Each positive even value once seen admits a return with two unused lengths. -/
def H1 : Prop :=
  ∀ x i : ℕ, 2 ≤ x → x % 2 = 0 → x ∈ seqList i →
    ∃ (n : ℕ) (l r : List ℕ), seqList n = l ++ [x] ++ r ++ [x] ∧ x ∉ r ∧
      x ≤ r.length + 1 ∧ r.length ∉ seqList n ∧ r.length + 1 - x ∉ seqList n

/-- For odd x the test is needed only if x-2 was not already seen. -/
def H2 : Prop :=
  ∀ x i : ℕ, 3 ≤ x → x % 2 = 1 → x ∈ seqList i → x - 2 ∉ seqList i →
    ∃ (n : ℕ) (l r : List ℕ), seqList n = l ++ [x] ++ r ++ [x] ∧ x ∉ r ∧
      x ≤ r.length + 1 ∧ r.length ∉ seqList n ∧ r.length + 1 - x ∉ seqList n

theorem grows {i j x : ℕ} (le : i ≤ j) (mem : x ∈ seqList i) :
    x ∈ seqList j := by
  induction j, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => rw [seqList]; exact List.mem_append_left _ ih

theorem occurs {n x : ℕ} (h : x ∈ seqList n) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  have aux : ∀ m : ℕ, j < (seqList m).length →
      (seqList m)[j]? = (seqList (j + 1))[j]? := by
    have len (k : ℕ) : (seqList k).length = k + 2 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [seqList, ih]
    have ext (k m : ℕ) (le : k ≤ m) (hk : j < (seqList k).length) :
        (seqList m)[j]? = (seqList k)[j]? := by
      induction m, le using Nat.le_induction with
      | base => rfl
      | succ m le ih =>
        rw [seqList, List.getElem?_append_left, ih]
        rw [len] at hk ⊢
        omega
    intro m hm
    rcases le_total m (j+1) with hl | hl
    · exact (ext m _ hl hm).symm
    · exact ext _ _ hl (by rw [len]; omega)
  refine ⟨j+1, by omega, ?_⟩
  simp [a, List.getD_eq_getElem?_getD, ← aux n hj, List.getElem?_eq_getElem hj, he]

theorem firstStep (x : ℕ) (l r : List ℕ) (hr : x ∉ r) :
    step (l ++ [x] ++ r ++ [x]) = r.length := by
  have rev : x ∉ r.reverse := by simpa using hr
  simp only [step, List.getLast?_append, List.getLast?_singleton, List.dropLast_concat]
  change (if x ∈ l ++ [x] ++ r then (l ++ [x] ++ r).reverse.idxOf x else
    ((x : ℤ) - ((l ++ [x] ++ r).getLastD 0 : ℕ) + 1).natAbs) = _
  rw [if_pos (by simp), List.reverse_append, List.idxOf_append_of_notMem rev]
  simp

theorem nextStep (u v : ℕ) (l : List ℕ) (h : v ∉ l ++ [u]) :
    step (l ++ [u] ++ [v]) = ((v : ℤ) - u + 1).natAbs := by
  simp only [step, List.getLast?_append, List.getLast?_singleton, List.dropLast_concat]
  change (if v ∈ l ++ [u] then (l ++ [u]).reverse.idxOf v else
    ((v : ℤ) - ((l ++ [u]).getLastD 0 : ℕ) + 1).natAbs) = _
  rw [if_neg h]
  simp

theorem triple {n x : ℕ} {l r : List ℕ} (hx : 2 ≤ x)
    (he : seqList n = l ++ [x] ++ r ++ [x]) (hr : x ∉ r)
    (hg : x ≤ r.length + 1) (hy : r.length ∉ seqList n)
    (hz : r.length + 1 - x ∉ seqList n) :
    seqList (n+3) = seqList n ++ [r.length, r.length + 1 - x, x - 2] := by
  have h1 : step (seqList n) = r.length := by rw [he, firstStep x l r hr]
  have h2 : step (seqList n ++ [r.length]) = r.length + 1 - x := by
    rw [he] at hy ⊢
    rw [nextStep _ _ _ hy]
    omega
  have h3 : step (seqList n ++ [r.length] ++ [r.length + 1 - x]) = x - 2 := by
    rw [nextStep]
    · omega
    · simp [hz, show r.length + 1 - x ≠ r.length by omega]
  simp only [seqList, h1, h2, h3]
  simp

theorem descend (h1 : H1) (h2 : H2) {x i : ℕ} (hx : 2 ≤ x)
    (hi : x ∈ seqList i) : ∃ j, x - 2 ∈ seqList j := by
  by_cases seen : x - 2 ∈ seqList i
  · exact ⟨i, seen⟩
  have test : ∃ (n : ℕ) (l r : List ℕ), seqList n = l ++ [x] ++ r ++ [x] ∧ x ∉ r ∧
      x ≤ r.length + 1 ∧ r.length ∉ seqList n ∧ r.length + 1 - x ∉ seqList n := by
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hp | hp
    · exact h1 x i hx hp hi
    · exact h2 x i (by omega) hp hi seen
  obtain ⟨n,l,r,he,hr,hg,hy,hz⟩ := test
  exact ⟨n+3, by rw [triple hx he hr hg hy hz]; simp⟩

-- For any cutoff there is a later birth of an even and an odd value together.
theorem births (h1 : H1) (b : ℕ) :
    ∃ n y z : ℕ, b ≤ n ∧ y % 2 ≠ z % 2 ∧ y ∉ seqList n ∧ z ∉ seqList n ∧
      y ∈ seqList (n+3) ∧ z ∈ seqList (n+3) := by
  have extend (x i : ℕ) (hx : 2 ≤ x) (hp : x % 2 = 0) (hi : x ∈ seqList i) :
      ∃ n y z : ℕ, x ∈ seqList n ∧ y % 2 ≠ z % 2 ∧ y ∉ seqList n ∧ z ∉ seqList n ∧
        y ∈ seqList (n+3) ∧ z ∈ seqList (n+3) := by
    obtain ⟨n,l,r,he,hr,hg,hy,hz⟩ := h1 x i hx hp hi
    refine ⟨n,r.length,r.length + 1 - x, by rw [he]; simp, by omega, hy, hz, ?_⟩
    rw [triple hx he hr hg hy hz]
    simp
  induction b with
  | zero =>
    obtain ⟨n,y,z,_,h⟩ := extend 2 1 le_rfl rfl (by decide)
    exact ⟨n,y,z,Nat.zero_le n,h⟩
  | succ b ih =>
    obtain ⟨n,y,z,hn,hp,hy,hz,my,mz⟩ := ih
    have even : ∃ x, x % 2 = 0 ∧ x ∉ seqList n ∧ x ∈ seqList (n+3) := by
      by_cases h : y % 2 = 0
      · exact ⟨y,h,hy,my⟩
      · exact ⟨z,by omega,hz,mz⟩
    obtain ⟨x,hx,absent,present⟩ := even
    have nz : x ≠ 0 := by
      intro eq
      exact absent (grows (Nat.zero_le n) (by rw [eq]; decide))
    obtain ⟨m,u,v,old,h⟩ := extend x (n+3) (by omega) hx present
    have lt : n < m := Nat.lt_of_not_ge (fun le => absent (grows le old))
    exact ⟨m,u,v,by omega,h⟩

-- Only finitely many first occurrences can have value below k.
theorem cutoff (k : ℕ) : ∃ b, ∀ x i : ℕ, x < k → x ∈ seqList i → x ∈ seqList b := by
  induction k with
  | zero => exact ⟨0, by intro x i h; omega⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    by_cases old : ∃ i, k ∈ seqList i
    · obtain ⟨i,hi⟩ := old
      refine ⟨max b i, ?_⟩
      intro x j hx hj
      by_cases eq : x = k
      · subst x
        exact grows (le_max_right _ _) hi
      · exact grows (le_max_left _ _) (h x j (by omega) hj)
    · refine ⟨b, ?_⟩
      intro x j hx hj
      have ne : x ≠ k := fun eq => old ⟨j,eq ▸ hj⟩
      exact h x j (by omega) hj

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367746.main := by
  intro h1 h2 k
  obtain ⟨b,hb⟩ := cutoff k
  obtain ⟨n,y,z,hn,hp,hy,hz,my,mz⟩ := births h1 b
  have high : ∃ x, k ≤ x ∧ x % 2 = k % 2 ∧ x ∈ seqList (n+3) := by
    by_cases eq : y % 2 = k % 2
    · exact ⟨y, Nat.le_of_not_gt (fun h => hy (grows hn (hb _ _ h my))),eq,my⟩
    · exact ⟨z, Nat.le_of_not_gt (fun h => hz (grows hn (hb _ _ h mz))),by omega,mz⟩
  have down (d : ℕ) : (∃ i, k + 2*d ∈ seqList i) → ∃ j, k ∈ seqList j := by
    induction d with
    | zero => simp
    | succ d ih =>
      rintro ⟨i,hi⟩
      apply ih
      have step := descend h1 h2 (by omega : 2 ≤ k + 2*(d+1)) hi
      rwa [show k + 2*(d+1) - 2 = k + 2*d by omega] at step
  obtain ⟨x,le,eq,mem⟩ := high
  obtain ⟨j,hj⟩ := down ((x-k)/2) ⟨n+3,by rwa [show k + 2*((x-k)/2) = x by omega]⟩
  exact occurs hj

end OMA.R_oeis_a367746_R2
