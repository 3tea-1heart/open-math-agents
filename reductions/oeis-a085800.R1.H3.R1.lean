import OMAReductions.R_oeis_a085800_R1
import Mathlib

-- Reduction oeis-a085800.R1.H3.R1 of step oeis-a085800.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085800_R1_H3_R1

-- Count the nonzero columns of a single row. The standard row
-- admits a direct injection and the reflected staircase is handled
-- by the sign of a permutation on two copies of Fin n.
--
-- Put m = k(k+1)/2. Let R count the odd partitions of m below 2k.
-- For staircase columns containing a 2, erase it. Otherwise lower
-- a largest part by two. The only ambiguity comes from a tie.
-- Two successive removals give the extra bound on the tied maximum.
-- Thus upper_count gives at most 2R + D + 1, where D counts the
-- possible ties in the inverse map. The two-stage shift adj_rate
-- gives 3(D+1) ≤ 2R unconditionally.
--
-- H1 asks for a sharper estimate. With P(t,a) counting odd
-- partitions of a below 2t, the contribution to D of a maximum
-- 2j+1 is P(j+1,m−4j) for j from 1 through k−2, zero for m < 4j.
--
-- In H2 a cycle is split into identical parts prime to p. Folding
-- the sorted list subtracts each part from a single exponent, with
-- colliding states killed by alternation. The terminal sum has at
-- most one term. By Frobenius every column above the same key has
-- the same residue, so the whole fibre counts when this walk survives.
-- H2 concerns only small support at p = 5. For example, at k = 7
-- the shape (9,6,4,4,2,2,1,1,1) has weights 428 and 508 at 5 and 13
-- respectively by enumeration, with R = 173. This example is only
-- motivation for the estimate.

open OMA.S_oeis_a085800 Finset MvPolynomial

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  let m := k*(k+1)/2
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)
  2*(D.card+1) ≤ R.card

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  let m := k*(k+1)/2
  let n := m+2
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
  ∀ s : Nat.Partition n,
  (¬ ∀ i : Fin n, rowLength s i.val = if i.val = 0 then k+2 else k-i.val) →
  (¬ ∀ i : Fin n, rowLength s i.val = if i.val < k then k-i.val else
       if i.val < k+2 then 1 else 0) →
  (¬ ∀ i : Fin n, rowLength s i.val =
       if i.val = 0 then n-1 else if i.val = 1 then 1 else 0) →
  let weight := fun p : ℕ =>
    let strip := fun r : ℕ => Multiset.replicate (p^r.factorization p) (r / p^r.factorization p)
    let key := fun t : Nat.Partition n => t.parts.bind strip
    let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => rowLength s i.val + (n-1-i.val))
    let base := fun d : Fin n →₀ ℕ =>
      ((∑ σ : Equiv.Perm (Fin n), if ∀ i, d i = (σ i).val then
        (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0 : ℤ) : ZMod p)
    let move := fun (r : ℕ) (g : (Fin n →₀ ℕ) → ZMod p) (d : Fin n →₀ ℕ) =>
      if ∀ i j, d i = d j → i = j then
        ∑ i : Fin n, if r ≤ d i then g (d - Finsupp.single i r) else 0
      else 0
    let roots := (Finset.univ.image key).filter (fun u => (u.sort (· ≥ ·)).foldr move base e ≠ 0)
    (∑ u ∈ roots, (Finset.univ.filter (fun t => key t = u)).card)
  2*weight 5 ≤ 5*R.card →
  ∃ p : ℕ, p.Prime ∧ p ≤ 2*k+1 ∧ 8*R.card < 3*weight p

-- Adapted the alternating coefficient argument of @nixhound in
-- reductions/oeis-a085800.R1.lean to retain a surviving exponent.
lemma collision {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (e : Fin n →₀ ℕ) (i j : Fin n)
    (anti : rename (Equiv.swap i j) p = -p) (eq : e i = e j) :
    p.coeff e = 0 := by
  have he : e.mapDomain (Equiv.swap i j) = e := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases hi : x = i
    · subst x; simpa using eq.symm
    by_cases hj : x = j
    · subst x; simpa using eq
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective p e
  rw [anti, he, coeff_neg] at h
  omega

lemma anti_coeff (n : ℕ) (s : Multiset ℕ) (i j : Fin n) (hij : i ≠ j) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  rename (Equiv.swap i j) (V * (s.map f).prod) = -(V * (s.map f).prod) := by
  intro V f
  let vand (n : ℕ) : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)

  have vand_det (n : ℕ) : vand n = (Matrix.vandermonde (fun i : Fin n =>
      -(X i : MvPolynomial (Fin n) ℤ))).det := by
    dsimp only [vand]
    rw [Matrix.det_vandermonde, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    congr 1
    · ext j; simp
    · funext j; ring

  have swapVand (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
      rename (Equiv.swap i j) (vand n) = -vand n := by
    let V := Matrix.vandermonde (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))
    rw [vand_det, AlgHom.map_det]
    have h : V.map (rename (Equiv.swap i j)) = V.submatrix (Equiv.swap i j) id := by
      ext a b
      simp [V, Matrix.vandermonde_apply]
    change (V.map (rename (Equiv.swap i j))).det = -V.det
    rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hij]
    simp

  let psum (n r : ℕ) : MvPolynomial (Fin n) ℤ := ∑ i, X i ^ r

  have psum_invariant (n r : ℕ) (σ : Equiv.Perm (Fin n)) :
      rename σ (psum n r) = psum n r := by
    simp only [psum, map_sum, map_pow, rename_X]
    exact Equiv.sum_comp σ (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ)^r)

  have allPowersInvariant (n : ℕ) (s : Multiset ℕ) (σ : Equiv.Perm (Fin n)) :
      rename σ (s.map (psum n)).prod = (s.map (psum n)).prod := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [psum_invariant,ih]

  change rename _ (vand n * (s.map (psum n)).prod) = - (vand n * (s.map (psum n)).prod)
  rw [map_mul,swapVand n i j hij,allPowersInvariant,neg_mul]

lemma vandTerms {n : ℕ} (d : Fin n →₀ ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  V.coeff d = ∑ σ : Equiv.Perm (Fin n),
    if ∀ i, d i = (σ i).val then
      (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0 := by
  classical
  intro V
  have hv : V = (Matrix.vandermonde (fun i : Fin n =>
      -(X i : MvPolynomial (Fin n) ℤ))).det := by
    dsimp only [V]
    rw [Matrix.det_vandermonde, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    congr 1
    · ext j; simp
    · funext j; ring
  rw [hv,← Matrix.det_transpose,Matrix.det_apply',coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  have hp : ∀ i : Fin n, (-(X i : MvPolynomial (Fin n) ℤ))^(σ i).val =
      C ((-1:ℤ)^(σ i).val) * X i^(σ i).val := by
    intro i
    rw [map_pow,map_neg,map_one,← mul_pow,neg_one_mul]
  simp only [hp,Finset.prod_mul_distrib]
  rw [← map_prod,← mul_assoc,← map_intCast (C : ℤ →+* MvPolynomial (Fin n) ℤ),← map_mul,
    coeff_C_mul,coeff_prod_X_pow,Int.cast_id,Equiv.prod_comp σ (fun i : Fin n => (-1:ℤ)^i.val)]
  have he : d = Finsupp.indicator univ (fun i _ => (σ i).val) ↔ ∀ i, d i = (σ i).val := by
    constructor
    · rintro rfl i
      simp
    · intro h
      ext i
      simp [h]
  rw [if_congr he rfl rfl]
  split <;> simp

lemma vandPerm {n : ℕ} (d : Fin n →₀ ℕ) (τ : Equiv.Perm (Fin n))
    (ht : ∀ i, d i = (τ i).val) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  V.coeff d = (Equiv.Perm.sign τ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) := by
  intro V
  rw [vandTerms,sum_eq_single_of_mem τ (mem_univ _),if_pos ht]
  intro σ _ hne
  refine if_neg (fun h => hne ?_)
  ext i
  exact (h i).symm.trans (ht i)

lemma vandHigh {n : ℕ} (d : Fin n →₀ ℕ) (h : ∃ i, n ≤ d i) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  V.coeff d = 0 := by
  intro V
  obtain ⟨i,hi⟩ := h
  rw [vandTerms]
  apply sum_eq_zero
  intro σ _
  refine if_neg (fun h => ?_)
  rw [h i] at hi
  exact (σ i).isLt.not_ge hi

lemma two_blocks (n : ℕ) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  Function.Injective idx ∧ (∀ i, idx i < 2*n) ∧ (∀ a < 2*n, ∃ i, idx i = a) := by
  intro idx
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) (j|j) h <;> simp [idx] at h ⊢ <;> try omega
  · rintro (i|i) <;> simp [idx] <;> omega
  · intro a ha
    by_cases h : a < n
    · exact ⟨Sum.inl ⟨a,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨2*n-1-a,by omega⟩,by simp [idx]; omega⟩

lemma smallPerm {n : ℕ} (d : Fin n →₀ ℕ) (hd : Function.Injective d)
    (h : ∀ i, d i < n) : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i = (σ i).val := by
  let g := fun i => (⟨d i,h i⟩ : Fin n)
  have hin : Function.Injective g := fun i j hij => hd (congrArg Fin.val hij)
  exact ⟨Equiv.ofBijective g ⟨hin,Finite.injective_iff_surjective.mp hin⟩,fun i => rfl⟩

lemma complementary {n : ℕ} (e b : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n ⊕ Fin n)) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  (∀ i : Fin n, idx (σ (.inl i)) = e i) →
  (∀ j : Fin n, idx (σ (.inr j)) + b j + 1 = 2*n) →
  Function.Injective e ∧ Function.Injective b ∧
  (∀ i, e i < 2*n) ∧ (∀ j, b j < 2*n) ∧
  (∀ i j, e i + b j + 1 ≠ 2*n) ∧
  (∀ a < 2*n, (∃ i, e i = a) ∨ ∃ j, a+b j+1 = 2*n) := by
  intro idx he hb
  obtain ⟨hin,hlt,hcov⟩ := two_blocks n
  change Function.Injective idx at hin
  change ∀ a < 2*n, ∃ i, idx i = a at hcov
  refine ⟨fun i j h => Sum.inl.inj (σ.injective (hin ((he i).trans (h.trans (he j).symm)))),?_,?_,?_,?_,?_⟩
  · intro i j h
    apply Sum.inr.inj
    apply σ.injective
    apply hin
    have := hb i
    have := hb j
    omega
  · intro i
    rw [← he]
    exact hlt _
  · intro j
    have := hb j
    omega
  · intro i j h
    have hij : idx (σ (.inl i)) = idx (σ (.inr j)) := by
      rw [he]
      have := hb j
      omega
    exact Sum.inl_ne_inr (σ.injective (hin hij))
  · intro a ha
    obtain ⟨v,hv⟩ := hcov _ ha
    obtain ⟨i|j,rfl⟩ := σ.surjective v
    · exact Or.inl ⟨i,(he i).symm.trans hv⟩
    · exact Or.inr ⟨j,by rw [← hv]; exact hb _⟩

lemma upper_both {n : ℕ} {e b : Fin n →₀ ℕ} (he : Function.Injective e)
    (hb : ∀ j, b j < 2*n) (hc : ∀ i j, e i + b j + 1 ≠ 2*n)
    (hl : ∀ i, e i < n) : ∀ j, b j < n := by
  obtain ⟨τ,ht⟩ := smallPerm e he hl
  intro j
  by_contra! hh
  have := hb j
  obtain ⟨i,hi⟩ := τ.surjective (⟨2*n-1-b j,by omega⟩ : Fin n)
  apply hc i j
  rw [ht,hi]
  dsimp
  omega

lemma dual_vand {n : ℕ} (e b : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n ⊕ Fin n)) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  (∀ i : Fin n, idx (σ (.inl i)) = e i) →
  (∀ j : Fin n, idx (σ (.inr j)) + b j + 1 = 2*n) →
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  V.coeff e = (Equiv.Perm.sign σ : ℤ) * V.coeff b := by
  intro idx he hb V
  obtain ⟨hei,hbi,helt,hblt,hdis,_⟩ := complementary e b σ he hb
  by_cases h : ∀ i, e i < n
  · obtain ⟨τ,ht⟩ := smallPerm e hei h
    obtain ⟨υ,hu⟩ := smallPerm b hbi (upper_both hei hblt hdis h)
    have hp : σ = Equiv.sumCongr τ υ := by
      have hin : Function.Injective idx := (two_blocks n).1
      apply Equiv.ext
      rintro (i|j)
      · apply hin
        rw [he,ht]
        rfl
      · apply hin
        have h1 := hb j
        rw [hu] at h1
        change idx (σ (.inr j)) = 2*n-1-(υ j).val
        omega
    rw [vandPerm e τ ht,vandPerm b υ hu,hp,Equiv.Perm.sign_sumCongr,Units.val_mul]
    have hy : (Equiv.Perm.sign υ : ℤ) * (Equiv.Perm.sign υ : ℤ) = 1 := by
      exact congrArg Units.val (Int.units_mul_self (Equiv.Perm.sign υ))
    rw [← mul_assoc,mul_assoc _ _ (Equiv.Perm.sign υ : ℤ),hy,mul_one]
  · have h' : ¬ ∀ j, b j < n := fun h0 =>
      h (upper_both hbi helt (fun i j ht => hdis j i (by omega)) h0)
    push Not at h h'
    rw [vandHigh e h,vandHigh b h',mul_zero]

lemma matched_sum {n r : ℕ} (hr : 0 < r) (s : Multiset ℕ) (e b : Fin n →₀ ℕ)
    (het : ∀ i, e i < 2*n) (hbt : ∀ j, b j < 2*n)
    (hbi : Function.Injective b)
    (cover : ∀ a < 2*n, (∃ i, e i = a) ∨ ∃ j, a+b j+1 = 2*n) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (V * ((r ::ₘ s).map f).prod).coeff e =
    ∑ i : Fin n, ∑ j : Fin n,
      if e i + b j + 1 = 2*n+r then (V * (s.map f).prod).coeff (e - Finsupp.single i r) else 0 := by
  intro V f
  let P := V * (s.map f).prod
  rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (f r),← mul_assoc]
  change (P * ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r).coeff e = _
  rw [Finset.mul_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [X_pow_eq_monomial,coeff_mul_monomial']
  simp only [Finsupp.single_le_iff,mul_one]
  by_cases h : ∃ j, e i + b j + 1 = 2*n+r
  · obtain ⟨j,hj⟩ := h
    have := hbt j
    rw [if_pos (by omega : r ≤ e i),sum_eq_single_of_mem j (mem_univ _),if_pos hj]
    intro l _ hl
    exact if_neg (fun he => hl (hbi (by omega)))
  · push Not at h
    rw [sum_eq_zero (fun j _ => if_neg (h j))]
    split_ifs with hi
    · obtain ⟨a,ha⟩|⟨j,hj⟩ := cover (e i-r) (by have := het i; omega)
      · have hai : a ≠ i := by intro h'; subst a; omega
        apply collision _ _ i a (anti_coeff n s i a hai.symm)
        simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hai,ha]
      · exact (h j (by omega)).elim
    · rfl

lemma shift_pair {n r : ℕ} (e b : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n ⊕ Fin n))
    (i j : Fin n) (hij : e i + b j + 1 = 2*n+r) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  (∀ a : Fin n, idx (σ (.inl a)) = e a) →
  (∀ d : Fin n, idx (σ (.inr d)) + b d + 1 = 2*n) →
  let τ := σ * Equiv.swap (.inl i) (.inr j)
  (∀ a : Fin n, idx (τ (.inl a)) = (e - Finsupp.single i r) a) ∧
  (∀ d : Fin n, idx (τ (.inr d)) + (b - Finsupp.single j r) d + 1 = 2*n) := by
  intro idx he hb τ
  constructor
  · intro a
    by_cases h : a = i
    · subst a
      simp only [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Finsupp.tsub_apply,Finsupp.single_eq_same]
      have := hb j
      omega
    · simp [τ,Equiv.swap_apply_of_ne_of_ne (show (Sum.inl a : Fin n ⊕ Fin n) ≠ .inl i by simpa using h)
        Sum.inl_ne_inr,he,Finsupp.tsub_apply,Finsupp.single_eq_of_ne h]
  · intro d
    by_cases h : d = j
    · subst d
      simp only [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_right,Finsupp.tsub_apply,Finsupp.single_eq_same,he]
      have ht := (two_blocks n).2.1 (σ (.inl i))
      change idx (σ (.inl i)) < 2*n at ht
      rw [he] at ht
      omega
    · simp [τ,Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
        (show (Sum.inr d : Fin n ⊕ Fin n) ≠ .inr j by simpa using h),
        Finsupp.tsub_apply,Finsupp.single_eq_of_ne h,hb]

lemma dual_coeff {n : ℕ} (s : Multiset ℕ) (hs : ∀ r ∈ s, 0 < r)
    (e b : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n ⊕ Fin n)) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  (∀ i : Fin n, idx (σ (.inl i)) = e i) →
  (∀ j : Fin n, idx (σ (.inr j)) + b j + 1 = 2*n) →
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (V * (s.map f).prod).coeff e =
    (-1:ℤ)^s.card * (Equiv.Perm.sign σ : ℤ) * (V * (s.map f).prod).coeff b := by
  induction s using Multiset.induction generalizing e b σ with
  | empty =>
    intro idx he hb V f
    simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,Multiset.card_zero,pow_zero,one_mul]
    exact dual_vand e b σ he hb
  | cons r s ih =>
    intro idx he hb V f
    have hr := hs r (by simp)
    have hrest : ∀ a ∈ s, 0 < a := fun a ha => hs a (by simp [ha])
    obtain ⟨hei,hbi,het,hbt,_,hc⟩ := complementary e b σ he hb
    have hc' : ∀ a < 2*n, (∃ j, b j = a) ∨ ∃ i, a+e i+1 = 2*n := by
      intro a ha
      obtain ⟨i,hi⟩|⟨j,hj⟩ := hc (2*n-1-a) (by omega)
      · exact Or.inr ⟨i,by omega⟩
      · exact Or.inl ⟨j,by omega⟩
    rw [matched_sum hr s e b het hbt hbi hc,matched_sum hr s b e hbt het hei hc',
      Multiset.card_cons,pow_succ,Finset.mul_sum,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (b j) (e i)]
    split_ifs with h
    · obtain ⟨h1,h2⟩ := shift_pair e b σ i j h he hb
      have hu := ih hrest _ _ _ h1 h2
      rw [hu,map_mul,Equiv.Perm.sign_swap (by simp),Units.val_mul]
      simp only [Units.val_neg,Units.val_one]
      ring
    · exact (mul_zero _).symm

lemma signed_pair {n : ℕ} (e b : Fin n →₀ ℕ)
    (he : Function.Injective e) (hb : Function.Injective b)
    (het : ∀ i, e i < 2*n) (hbt : ∀ j, b j < 2*n)
    (hc : ∀ i j, e i + b j + 1 ≠ 2*n) :
  let idx := Sum.elim (fun i : Fin n => i.val) (fun j : Fin n => 2*n-1-j.val)
  ∃ σ : Equiv.Perm (Fin n ⊕ Fin n),
    (∀ i : Fin n, idx (σ (.inl i)) = e i) ∧
    (∀ j : Fin n, idx (σ (.inr j)) + b j + 1 = 2*n) := by
  intro idx
  let v := Sum.elim (fun i : Fin n => e i) (fun j : Fin n => 2*n-1-b j)
  have hv : Function.Injective v := by
    rintro (i|i) (j|j) h <;> simp only [v,Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (he h)
    · exact False.elim (hc i j (by have := hbt j; omega))
    · exact False.elim (hc j i (by have := hbt i; omega))
    · exact congrArg Sum.inr (hb (by have := hbt i; have := hbt j; omega))
  have hw : ∀ a, v a < 2*n := by
    rintro (i|i)
    · exact het i
    · change 2*n-1-b i < 2*n
      have := hbt i
      omega
  have ha (x) : ∃ y, idx y = v x := (two_blocks n).2.2 (v x) (hw x)
  choose g hg using ha
  have hin : Function.Injective g := fun i j h =>
    hv ((hg i).symm.trans ((congrArg idx h).trans (hg j)))
  let σ := Equiv.ofBijective g ⟨hin,Finite.injective_iff_surjective.mp hin⟩
  refine ⟨σ,fun i => hg (.inl i),?_⟩
  intro j
  change idx (g (.inr j)) + b j + 1 = 2*n
  rw [hg]
  have := hbt j
  simp only [v,Sum.elim_inr]
  omega

lemma mirror {n : ℕ} (c s : Nat.Partition n)
    (hc : StrictAnti (fun i : Fin n => rowLength c i.val + (n-1-i.val)))
    (hs : StrictAnti (fun i : Fin n => rowLength s i.val + (n-1-i.val)))
    (hc' : ∀ i : Fin n, rowLength c i.val + (n-1-i.val) < 2*n)
    (hs' : ∀ i : Fin n, rowLength s i.val + (n-1-i.val) < 2*n)
    (hd : ∀ i j : Fin n, rowLength c i.val + (n-1-i.val) +
      (rowLength s j.val + (n-1-j.val)) + 1 ≠ 2*n) (t : Nat.Partition n) :
    characterValue c t ≠ 0 ↔ characterValue s t ≠ 0 := by
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => rowLength c i.val + (n-1-i.val))
  let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => rowLength s i.val + (n-1-i.val))
  obtain ⟨σ,h1,h2⟩ := signed_pair e b hc.injective hs.injective hc' hs' hd
  have h : characterValue c t = (-1:ℤ)^t.parts.card * (Equiv.Perm.sign σ : ℤ) *
      characterValue s t := dual_coeff t.parts (fun _ h => t.parts_pos h) e b σ h1 h2
  rw [h]
  simp [Units.ne_zero]

lemma dual_stair {n k : ℕ} (hk : 6 ≤ k) (hkn : k+2 ≤ n) (c s : Nat.Partition n)
    (hc : ∀ i : Fin n, rowLength c i.val = extendedStaircase k i.val)
    (hs : ∀ i : Fin n, rowLength s i.val = if i.val < k then k-i.val else
       if i.val < k+2 then 1 else 0)
    (t : Nat.Partition n) : characterValue c t ≠ 0 ↔ characterValue s t ≠ 0 := by
  apply mirror
  · intro i j h
    change i.val < j.val at h
    simp only [hc,extendedStaircase]
    split_ifs <;> omega
  · intro i j h
    change i.val < j.val at h
    simp only [hs]
    split_ifs <;> omega
  · intro i
    rw [hc,extendedStaircase]
    split <;> omega
  · intro i
    rw [hs]
    split_ifs <;> omega
  · intro i j
    rw [hc,hs,extendedStaircase]
    split_ifs <;> omega

lemma peel {n : ℕ} (e : Fin n →₀ ℕ) (r : ℕ) (s : Multiset ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (V * ((r ::ₘ s).map f).prod).coeff e ≠ 0 →
  ∃ i : Fin n, r ≤ e i ∧
    Function.Injective (fun j => (e - Finsupp.single i r) j) ∧
    (V * (s.map f).prod).coeff (e - Finsupp.single i r) ≠ 0 := by
  classical
  intro V f h
  let P := V * (s.map f).prod
  rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (f r),← mul_assoc] at h
  change (P * ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r).coeff e ≠ 0 at h
  rw [Finset.mul_sum,coeff_sum] at h
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro i _
  rw [X_pow_eq_monomial,coeff_mul_monomial']
  simp only [Finsupp.single_le_iff,mul_one]
  split_ifs with hi
  · by_contra hne
    apply hn
    refine ⟨i,hi,?_,hne⟩
    intro a b hab
    by_contra hab'
    exact hne (collision _ _ a b (anti_coeff n s _ _ hab') hab)
  · rfl

lemma floor_bound {n k r : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) (hr : 0 < r)
    (he : ∀ j : Fin n, k ≤ j.val → e j = n-1-j.val)
    (hi : r ≤ e i)
    (hu : Function.Injective (fun j => (e - Finsupp.single i r) j)) :
    k > i.val ∧ r+(n-k) ≤ e i ∧
    ∀ j : Fin n, k ≤ j.val → (e - Finsupp.single i r) j = n-1-j.val := by
  have hm : n-k ≤ e i - r := by
    by_contra! h
    let j : Fin n := ⟨n-1-(e i-r),by omega⟩
    have hj : e j = e i-r := by rw [he]; all_goals dsimp [j]; omega
    have hji : j ≠ i := by intro eq; rw [eq] at hj; omega
    apply hji
    apply hu
    simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,hj]
  have hik : k > i.val := by
    by_contra! hh
    have hu' := he i hh
    omega
  refine ⟨hik,by omega,?_⟩
  intro j hj
  have hji : j ≠ i := by intro eq; subst j; omega
  simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,he j hj]

lemma remove_two {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (e : Fin n →₀ ℕ)
    (he : ∀ j : Fin n, e j = extendedStaircase k j.val + (n-1-j.val))
    (s : Multiset ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (V * ((2 ::ₘ s).map f).prod).coeff e ≠ 0 →
  ∃ e' : Fin n →₀ ℕ, (∀ j : Fin n, e' j = (k-j.val)+(n-1-j.val)) ∧
     (V * (s.map f).prod).coeff e' ≠ 0 := by
  intro V f h
  obtain ⟨i,hi,hu,hv⟩ := peel e 2 s h
  have ht (j : Fin n) (hj : k ≤ j.val) : e j = n-1-j.val := by
    rw [he,extendedStaircase,if_neg (by omega)]
    omega
  obtain ⟨hik,hmin,_⟩ := floor_bound e i (by decide : 0 < 2) ht hi hu
  have iz : i.val = 0 := by
    by_contra hh
    have htop := he i
    rw [extendedStaircase,if_neg hh] at htop
    let a : Fin n := ⟨i.val+1,by omega⟩
    have had : a.val = i.val+1 := rfl
    have hai : a ≠ i := by intro h; subst a; omega
    have hsame : a = i := by
      apply hu
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hai,tsub_zero,Finsupp.single_eq_same]
      rw [he a,extendedStaircase,if_neg (by omega)]
      omega
    exact hai hsame
  refine ⟨_,?_,hv⟩
  intro j
  by_cases hji : j = i
  · subst j
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same,he,extendedStaircase,if_pos iz]
    omega
  · have hj : j.val ≠ 0 := fun h => hji (Fin.ext (h.trans iz.symm))
    simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,he,extendedStaircase,hj]

lemma cycle_caps {n k a : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) (e : Fin n →₀ ℕ)
    (he : ∀ j : Fin n, e j = (if j.val = 0 then k+a else k-j.val)+(n-1-j.val))
    (s : Multiset ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (V * (s.map f).prod).coeff e ≠ 0 →
    (∀ r ∈ s, r ≤ 2*k-1+a) ∧
    (∀ r u : ℕ, ∀ w : Multiset ℕ, s = r ::ₘ u ::ₘ w → r+u ≤ 4*k-6+a) := by
  intro V f h
  have ht (j : Fin n) (hj : k ≤ j.val) : e j = n-1-j.val := by
    rw [he,if_neg (by omega)]
    omega
  have single (r) (hr : r ∈ s) : r ≤ 2*k-1+a := by
    by_cases hpos : 0 < r
    · obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem hr
      rw [hw] at h
      obtain ⟨i,hi,hu,hv⟩ := peel e r w h
      obtain ⟨hik,hmin,_⟩ := floor_bound e i hpos ht hi hu
      have ha := he i
      split at ha <;> omega
    · omega
  refine ⟨single,?_⟩
  rintro r u w rfl
  have hr : 0 < r ∨ r+u ≤ 4*k-6+a := by
    have := single u (by simp)
    omega
  have hs : 0 < u ∨ r+u ≤ 4*k-6+a := by
    have := single r (by simp)
    omega
  rcases hr with hr|hr
  · rcases hs with hs|hs
    · obtain ⟨i,hi,hu,hv⟩ := peel e r _ h
      obtain ⟨hik,hmin,ht'⟩ := floor_bound e i hr ht hi hu
      obtain ⟨j,hj,huj,hvj⟩ := peel _ u w hv
      obtain ⟨hjk,hmin',_⟩ := floor_bound _ j hs ht' hj huj
      have h1 := he i
      by_cases hji : j = i
      · subst j
        simp only [Finsupp.tsub_apply,Finsupp.single_eq_same] at hmin'
        split at h1 <;> omega
      have h2 := he j
      have hne : i.val ≠ j.val := fun h0 => hji (Fin.ext h0.symm)
      have hdist : e i - r ≠ e j - u := by
        intro h0
        apply hji
        apply huj
        simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,
          Finsupp.single_eq_of_ne (Ne.symm hji),Finsupp.single_eq_same,tsub_zero,h0]
      have hlow : e i - r ≠ n-k+1 := by
        intro h0
        by_cases hii : i.val = k-1
        · rw [if_neg (by omega)] at h1
          omega
        let b : Fin n := ⟨k-1,by omega⟩
        have hb : b.val = k-1 := rfl
        have hb' : b ≠ i := fun h => hii (congrArg Fin.val h.symm)
        apply hb'
        apply hu
        simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hb',tsub_zero,
          Finsupp.single_eq_same,h0]
        rw [he b,if_neg (by omega)]
        omega
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,tsub_zero] at hmin'
      by_cases hjk' : j.val = k-1
      · rw [if_neg (by omega)] at h2
        split at h1 <;> omega
      by_cases hik' : i.val = k-1
      · rw [if_neg (by omega)] at h1
        split at h2 <;> omega
      have hlow' : e j - u ≠ n-k+1 := by
        intro h0
        let b : Fin n := ⟨k-1,by omega⟩
        have hb : b.val = k-1 := rfl
        have hbi : b ≠ i := fun h => hik' (congrArg Fin.val h.symm)
        have hbj : b ≠ j := fun h => hjk' (congrArg Fin.val h.symm)
        apply hbj
        apply huj
        simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hbi,
          Finsupp.single_eq_of_ne hbj,Finsupp.single_eq_of_ne hji,tsub_zero,
          Finsupp.single_eq_same,h0]
        rw [he b,if_neg (by omega)]
        omega
      split at h1 <;> split at h2 <;> omega
    · exact hs
  · exact hr

lemma both_caps {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) (c t : Nat.Partition n)
    (hc : ∀ j : Fin n, rowLength c j.val = extendedStaircase k j.val)
    (hh : characterValue c t ≠ 0) :
    let a := if 2 ∈ t.parts then 0 else 2
    let s := t.parts.erase 2
    (∀ r ∈ s, r ≤ 2*k-1+a) ∧
    (∀ r u : ℕ, ∀ w : Multiset ℕ, s = r ::ₘ u ::ₘ w → r+u ≤ 4*k-6+a) := by
  let e : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => rowLength c i.val + (n - 1 - i.val))
  have he (i : Fin n) : e i = extendedStaircase k i.val + (n-1-i.val) := by simp [e,hc]
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  change (V * (t.parts.map f).prod).coeff e ≠ 0 at hh
  by_cases h : 2 ∈ t.parts
  · rw [← Multiset.cons_erase h] at hh
    obtain ⟨e',he',h'⟩ := remove_two (by omega : 1 ≤ k) hkn e he _ hh
    simp only [if_pos h]
    apply cycle_caps (a:=0) hk hkn e' _ _ h'
    intro j
    rw [he']
    split <;> omega
  · simp only [if_neg h,Multiset.erase_of_notMem h]
    apply cycle_caps (a:=2) hk hkn e _ _ hh
    intro j
    exact he j

lemma shorten_odd {k m : ℕ} (t : Nat.Partition (m+2))
    (ho : ∀ r ∈ t.parts, Odd r)
    (h1 : ∀ r ∈ t.parts, r ≤ 2*k+1)
    (h2 : ∀ r u : ℕ, ∀ w : Multiset ℕ, t.parts = r ::ₘ u ::ₘ w → r+u ≤ 4*k-4) :
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)
  let up := fun u : Nat.Partition m => fun d : ℕ =>
    let r := u.parts.toFinset.sup id - d
    (r+2) ::ₘ u.parts.erase r
  t.parts ∈ (R.image (fun u => up u 0)) ∪ (D.image (fun u => up u 2)) ∪
     {Multiset.replicate (m+2) 1} := by
  intro R D up
  by_cases hall : ∀ r ∈ t.parts, r = 1
  · have hr := Multiset.eq_replicate_of_mem hall
    have hc := t.parts_sum
    rw [hr,Multiset.sum_replicate,smul_eq_mul,mul_one] at hc
    rw [hc] at hr
    exact mem_union_right _ (mem_singleton.mpr hr)
  push Not at hall
  obtain ⟨a,ha,ha1⟩ := hall
  obtain ⟨v,hv,hmax⟩ := exists_max_image t.parts.toFinset id ⟨a,Multiset.mem_toFinset.mpr ha⟩
  have hv' := Multiset.mem_toFinset.mp hv
  have va : a ≤ v := hmax a (Multiset.mem_toFinset.mpr ha)
  have hpos := t.parts_pos ha
  obtain ⟨b,hb⟩ := ho v hv'
  have hv3 : 3 ≤ v := by omega
  have vmax := h1 v hv'
  obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem hv'
  have wm (i : ℕ) (hi : i ∈ w) : i ≤ v ∧ Odd i ∧ i < 2*k := by
    have hit : i ∈ t.parts := by rw [hw]; simp [hi]
    have hil : i ≤ v := hmax i (Multiset.mem_toFinset.mpr hit)
    obtain ⟨z,hz⟩ := Multiset.exists_cons_of_mem hi
    have hu := h2 v i z (by rw [hw,hz])
    exact ⟨hil,ho i hit,by omega⟩
  let u : Nat.Partition m :=
    ⟨(v-2) ::ₘ w,by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h|h
      · omega
      · apply t.parts_pos
        rw [hw]
        simp [h],by
      have hh := t.parts_sum
      rw [hw,Multiset.sum_cons] at hh
      rw [Multiset.sum_cons]
      omega⟩
  have hu : u ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    change i ∈ (v-2) ::ₘ w at hi
    rcases Multiset.mem_cons.mp hi with h|h
    · exact ⟨⟨b-1,by omega⟩,by omega⟩
    · exact (wm i h).2
  have hr : v-2 ∈ u.parts := Multiset.mem_cons_self _ _
  have hmaxu (x : ℕ) (hx : x ∈ u.parts) (hy : ∀ j ∈ w, j ≤ x) (hz : v-2 ≤ x) :
      u.parts.toFinset.sup id = x := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr hx))
    intro i hi
    have h' := Multiset.mem_toFinset.mp hi
    change i ∈ (v-2) ::ₘ w at h'
    rcases Multiset.mem_cons.mp h' with h|h
    · exact h ▸ hz
    · exact hy i h
  have lift (d : ℕ) (h : u.parts.toFinset.sup id - d = v-2) : up u d = t.parts := by
    unfold up
    rw [h,hw]
    change (v-2+2) ::ₘ (((v-2) ::ₘ w).erase (v-2)) = v ::ₘ w
    rw [Multiset.erase_cons_head,Nat.sub_add_cancel (by omega)]
  apply mem_union_left
  by_cases h : ∀ j ∈ w, j ≤ v-2
  · exact mem_union_left _ (mem_image.mpr ⟨u,hu,lift 0 (by rw [hmaxu _ hr h le_rfl,Nat.sub_zero])⟩)
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  obtain ⟨hjv,⟨d,hd⟩,_⟩ := wm j hj
  have hjv' : j = v := by omega
  rw [hjv'] at hj
  have hvu : v ∈ u.parts := Multiset.mem_cons_of_mem hj
  have hvmax := hmaxu v hvu (fun i hi => (wm i hi).1) (by omega)
  obtain ⟨z,hz⟩ := Multiset.exists_cons_of_mem hj
  have bound := h2 v v z (by rw [hw,hz])
  have hu' : u ∈ D := by
    apply mem_filter.mpr
    refine ⟨hu,?_⟩
    rw [hvmax]
    exact ⟨by omega,hr⟩
  exact mem_union_right _ (mem_image.mpr ⟨u,hu',lift 2 (by rw [hvmax])⟩)

lemma upper_count {m k : ℕ} (hk : 6 ≤ k) (hn : k ≤ m+2)
    (c : Nat.Partition (m+2))
    (hc : ∀ i : Fin (m+2), rowLength c i.val = extendedStaircase k i.val) :
  let A := (univ : Finset (Nat.Partition (m+2))).filter (fun t =>
    (t.parts.filter (fun j => 4 ≤ j ∧ Even j)).card = 0 ∧ t.parts.count 2 ≤ 1)
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)
  (A.filter (fun t => characterValue c t ≠ 0)).card ≤ 2*R.card + D.card + 1 := by
  intro A R D
  let up := fun u : Nat.Partition m => fun d : ℕ =>
    let r := u.parts.toFinset.sup id - d
    (r+2) ::ₘ u.parts.erase r
  let Y := (R.image (fun u => up u 0)) ∪ (D.image (fun u => up u 2)) ∪
     {Multiset.replicate (m+2) 1}
  let Z := R.image (fun u => 2 ::ₘ u.parts)
  let S := A.filter (fun t => characterValue c t ≠ 0)
  have sub : S.image Nat.Partition.parts ⊆ Y ∪ Z := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨htA,htv⟩ := mem_filter.mp ht
    obtain ⟨htb,htt⟩ := (mem_filter.mp htA).2
    have he := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp htb)
    have odd (j) (hj : j ∈ t.parts) (hne : j ≠ 2) : Odd j := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨b,hb⟩
      have := t.parts_pos hj
      exact he j hj ⟨by omega,⟨b,hb⟩⟩
    obtain ⟨h1,h2⟩ := both_caps hk hn c t hc htv
    by_cases h : 2 ∈ t.parts
    · obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem h
      rw [if_pos h,hw,Multiset.erase_cons_head] at h1
      rw [hw,Multiset.count_cons_self] at htt
      let u : Nat.Partition m := ⟨w,fun {i} hi => t.parts_pos (by rw [hw]; simp [hi]), by
        have ht := t.parts_sum
        rw [hw,Multiset.sum_cons] at ht
        omega⟩
      have hu : u ∈ R := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro j hj
        change j ∈ w at hj
        have hj2 : j ≠ 2 := by
          rintro rfl
          have := Multiset.count_pos.mpr hj
          omega
        have hu' := h1 j hj
        exact ⟨odd j (by rw [hw]; simp [hj]) hj2,by omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨u,hu,hw.symm⟩)
    · simp only [if_neg h,Multiset.erase_of_notMem h] at h1 h2
      apply mem_union_left
      apply shorten_odd t (fun j hj => odd j hj (by rintro rfl; exact h hj))
      · intro r hr
        have := h1 r hr
        omega
      · intro r u w hw
        have := h2 r u w hw
        omega
  have hin : Set.InjOn Nat.Partition.parts (S : Set (Nat.Partition (m+2))) :=
    fun _ _ _ _ h => Nat.Partition.ext h
  have hcard := card_le_card sub
  rw [card_image_of_injOn hin] at hcard
  have hY : Y.card ≤ R.card + D.card + 1 := by
    unfold Y
    apply le_trans (card_union_le _ _)
    rw [card_singleton]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) _
  have hZ : Z.card ≤ R.card := card_image_le
  have htot := card_union_le Y Z
  change S.card ≤ _
  omega

lemma raise_top {m k : ℕ} (u : Nat.Partition m) :
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)

  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)

  let E := D.filter (fun u => u.parts ≠ (3 ::ₘ Multiset.replicate (m-3) 1))
  let oneTop := fun u : Nat.Partition m =>
    let r := u.parts.toFinset.sup id
    r ∉ u.parts.erase r
  let S := E.filter oneTop
  let B := R \ D
  let Z := B.filter (fun v => 5 ≤ v.parts.toFinset.sup id ∧ oneTop v)
  let down := fun v : Nat.Partition m =>
    let z := v.parts.toFinset.sup id
    let d := if z = 5 then 3 else z-4
    (z-2) ::ₘ d ::ₘ ((v.parts.erase z).erase (d-2))
  u ∈ E → ∃ v ∈ Z ∪ S, down v = u.parts ∧ (oneTop u → v ∈ Z) := by
  intro R D E oneTop S B Z down he
  obtain ⟨hu,hne⟩ := mem_filter.mp he
  obtain ⟨hur,ha⟩ := mem_filter.mp hu
  have hall := (mem_filter.mp hur).2
  let r := u.parts.toFinset.sup id
  change r+2 < 2*k ∧ r-2 ∈ u.parts at ha
  obtain ⟨hrk,hr2⟩ := ha
  have h₃ : 3 ≤ r := by have := u.parts_pos hr2; omega
  obtain ⟨z,hz,hzm⟩ := exists_max_image u.parts.toFinset id
    ⟨r-2,Multiset.mem_toFinset.mpr hr2⟩
  have hzr : r = z := le_antisymm (Finset.sup_le hzm) (Finset.le_sup (f:=id) hz)
  rw [← hzr] at hz
  have hr := Multiset.mem_toFinset.mp hz
  obtain ⟨a,ha⟩ := (hall r hr).1
  have hub (j : ℕ) (hj : j ∈ u.parts) : j ≤ r :=
    Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr hj)
  obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem hr
  let d := if r = 3 then 3 else r-2
  have hdd : 3 ≤ d ∧ d ≤ r ∧ Odd d := by
    unfold d
    split
    · exact ⟨by omega, by omega, ⟨1, rfl⟩⟩
    · exact ⟨by omega, by omega, ⟨a-1, by omega⟩⟩
  have hd : d ∈ w := by
    unfold d
    split
    · rename_i h
      by_contra h3
      have hones (j : ℕ) (hj : j ∈ w) : j = 1 := by
        have hh : j ∈ u.parts := by rw [hw]; simp [hj]
        obtain ⟨x,hx⟩ := (hall _ hh).1
        have := hub j hh
        have hne3 : j ≠ 3 := by rintro rfl; contradiction
        omega
      rw [Multiset.eq_replicate_of_mem hones] at hw
      have hsum := u.parts_sum
      rw [hw,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one] at hsum
      exact hne (by rw [hw,h,show m-3 = w.card by omega])
    · rw [hw] at hr2
      exact (Multiset.mem_cons.mp hr2).resolve_left (by omega)
  obtain ⟨b,hb⟩ := Multiset.exists_cons_of_mem hd
  rw [hb] at hw
  have hmem (j : ℕ) (hj : j ∈ b) : j ∈ u.parts := by rw [hw]; simp [hj]
  let v : Nat.Partition m := ⟨(r+2) ::ₘ (d-2) ::ₘ b, by
    intro i hi
    rcases Multiset.mem_cons.mp hi with h|h
    · omega
    rcases Multiset.mem_cons.mp h with h|h
    · omega
    · exact u.parts_pos (hmem _ h), by
    have hsum := u.parts_sum
    rw [hw,Multiset.sum_cons,Multiset.sum_cons] at hsum
    rw [Multiset.sum_cons,Multiset.sum_cons]
    omega⟩
  have hv : v.parts = (r+2) ::ₘ (d-2) ::ₘ b := rfl
  have hsm (i : ℕ) (hi : i ∈ (d-2) ::ₘ b) : i ≤ r := by
    rcases Multiset.mem_cons.mp hi with h|h
    · omega
    · exact hub _ (hmem _ h)
  have hvR : v ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj
    rw [hv] at hj
    rcases Multiset.mem_cons.mp hj with h|h
    · exact ⟨⟨a+1,by omega⟩,by omega⟩
    rcases Multiset.mem_cons.mp h with h|h
    · obtain ⟨e,he⟩ := hdd.2.2
      exact ⟨⟨e-1,by omega⟩,by omega⟩
    · exact hall j (hmem _ h)
  have hvm : v.parts.toFinset.sup id = r+2 := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id)
      (Multiset.mem_toFinset.mpr (by rw [hv]; simp)))
    intro j hj
    have := Multiset.mem_toFinset.mp hj
    rw [hv] at this
    rcases Multiset.mem_cons.mp this with h|h
    · exact le_of_eq h
    · exact (hsm j h).trans (by omega)
  have hov : oneTop v := by
    dsimp only [oneTop]
    rw [hvm,hv,Multiset.erase_cons_head]
    intro h
    have := hsm _ h
    omega
  have hdv : down v = u.parts := by
    dsimp only [down]
    rw [hvm,hv,hw,Multiset.erase_cons_head]
    have he : (if r+2 = 5 then 3 else r+2-4) = d := by
      unfold d
      split <;> split <;> omega
    rw [he,Multiset.erase_cons_head,Nat.add_sub_cancel]
  by_cases hvd : v ∈ D
  · have hvE : v ∈ E := by
      refine mem_filter.mpr ⟨hvd,?_⟩
      intro he
      have hm : r+2 ∈ v.parts := by rw [hv]; simp
      rw [he] at hm
      rcases Multiset.mem_cons.mp hm with h|h
      · omega
      · have := (Multiset.mem_replicate.mp h).2
        omega
    refine ⟨v,mem_union_right _ (mem_filter.mpr ⟨hvE,hov⟩),hdv,?_⟩
    intro hou
    have hr' := (mem_filter.mp hvd).2.2
    rw [hvm,Nat.add_sub_cancel,hv] at hr'
    rcases Multiset.mem_cons.mp hr' with h|h
    · omega
    rcases Multiset.mem_cons.mp h with h|h
    · omega
    apply False.elim
    apply hou
    change r ∈ u.parts.erase r
    rw [hw,Multiset.erase_cons_head]
    exact Multiset.mem_cons_of_mem h
  · have hvz : v ∈ Z := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hvR,hvd⟩,by rw [hvm]; omega,hov⟩
    exact ⟨v,mem_union_left _ hvz,hdv,fun _ => hvz⟩

lemma two_spare {m k : ℕ} (hm : 14 ≤ m) (hk : 6 ≤ k) :
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)

  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)

  let oneTop := fun u : Nat.Partition m =>
    let r := u.parts.toFinset.sup id
    r ∉ u.parts.erase r
  let B := R \ D
  let Z := B.filter (fun v => 5 ≤ v.parts.toFinset.sup id ∧ oneTop v)
  Z.card + 2 ≤ B.card := by
  intro R D oneTop B Z
  let u : Nat.Partition m := ⟨Multiset.replicate m 1, by
    intro i hi
    have := (Multiset.mem_replicate.mp hi).2
    omega, by simp⟩
  let v : Nat.Partition m := ⟨7 ::ₘ 7 ::ₘ Multiset.replicate (m-14) 1, by
    intro i hi
    simp only [Multiset.mem_cons,Multiset.mem_replicate] at hi
    omega, by simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one]; omega⟩
  have hu (i : ℕ) (hi : i ∈ u.parts) : i = 1 := (Multiset.mem_replicate.mp hi).2
  have hv (i : ℕ) (hi : i ∈ v.parts) : i = 7 ∨ i = 1 := by
    change i ∈ 7 ::ₘ 7 ::ₘ Multiset.replicate (m-14) 1 at hi
    simp only [Multiset.mem_cons,Multiset.mem_replicate] at hi
    tauto
  have hv7 : 7 ∈ v.parts := by change 7 ∈ 7 ::ₘ 7 ::ₘ Multiset.replicate (m-14) 1; simp
  have hvu : v ≠ u := by
    intro he
    rw [he] at hv7
    have := hu 7 hv7
    omega
  have hmu : u.parts.toFinset.sup id ≤ 1 :=
    Finset.sup_le (fun i hi => (hu i (Multiset.mem_toFinset.mp hi)).le)
  have hmv : v.parts.toFinset.sup id = 7 := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr hv7))
    intro i hi
    have := hv i (Multiset.mem_toFinset.mp hi)
    change i ≤ 7
    omega
  have huB : u ∈ B := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i hi
      rw [hu i hi]
      exact ⟨⟨0,rfl⟩,by omega⟩
    · intro h
      have := hu _ (mem_filter.mp h).2.2
      omega
  have hvB : v ∈ B := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i hi
      rcases hv _ hi with h|h
      · exact ⟨⟨3,by omega⟩,by omega⟩
      · exact ⟨⟨0,by omega⟩,by omega⟩
    · intro h
      have := hv _ (mem_filter.mp h).2.2
      omega
  have huz : u ∉ Z := fun h => by have := (mem_filter.mp h).2.1; omega
  have hvz : v ∉ Z := by
    intro h
    have := (mem_filter.mp h).2.2
    dsimp only [oneTop] at this
    rw [hmv] at this
    apply this
    change 7 ∈ (7 ::ₘ 7 ::ₘ Multiset.replicate (m-14) 1).erase 7
    simp
  have hsub : insert v (insert u Z) ⊆ B :=
    insert_subset hvB (insert_subset huB (filter_subset _ _))
  have hh := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hvu,hvz]),card_insert_of_notMem huz] at hh
  exact hh

lemma adj_rate {m k : ℕ} (hm : 14 ≤ m) (hk : 6 ≤ k) :
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)

  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)

  3*(D.card+1) ≤ 2*R.card := by
  intro R D
  let E := D.filter (fun u => u.parts ≠ (3 ::ₘ Multiset.replicate (m-3) 1))
  let oneTop := fun u : Nat.Partition m =>
    let r := u.parts.toFinset.sup id
    r ∉ u.parts.erase r
  let S := E.filter oneTop
  let B := R \ D
  let Z := B.filter (fun v => 5 ≤ v.parts.toFinset.sup id ∧ oneTop v)
  let down := fun v : Nat.Partition m =>
    let z := v.parts.toFinset.sup id
    let d := if z = 5 then 3 else z-4
    (z-2) ::ₘ d ::ₘ ((v.parts.erase z).erase (d-2))
  have inj (T : Finset (Nat.Partition m)) :
      (T.image Nat.Partition.parts).card = T.card :=
    card_image_of_injOn (fun _ _ _ _ h => Nat.Partition.ext h)
  have hDE : D.image Nat.Partition.parts ⊆
      insert (3 ::ₘ Multiset.replicate (m-3) 1) (E.image Nat.Partition.parts) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    by_cases h : u.parts = (3 ::ₘ Multiset.replicate (m-3) 1)
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,rfl⟩))
  have he := (card_le_card hDE).trans (card_insert_le _ _)
  rw [inj,inj] at he
  have hE : E.image Nat.Partition.parts ⊆ (Z ∪ S).image down := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,hvc,_⟩ := raise_top (k:=k) u hu
    exact mem_image.mpr ⟨v,hv,hvc⟩
  have he' := (card_le_card hE).trans (card_image_le.trans (card_union_le _ _))
  rw [inj] at he'
  have hS : S.image Nat.Partition.parts ⊆ Z.image down := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨huE,hut⟩ := mem_filter.mp hu
    obtain ⟨v,_,hvc,hvz⟩ := raise_top (k:=k) u huE
    exact mem_image.mpr ⟨v,hvz hut,hvc⟩
  have hs := (card_le_card hS).trans card_image_le
  rw [inj] at hs
  have hb : Z.card + 2 ≤ B.card := two_spare hm hk
  have hr : B.card = R.card - D.card := card_sdiff_of_subset (filter_subset _ _)
  omega

lemma walk_value {n p : ℕ} (e : Fin n →₀ ℕ) (w : List ℕ) :
  let base := fun d : Fin n →₀ ℕ =>
    ((∑ σ : Equiv.Perm (Fin n), if ∀ i, d i = (σ i).val then
      (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0 : ℤ) : ZMod p)
  let move := fun (r : ℕ) (g : (Fin n →₀ ℕ) → ZMod p) (d : Fin n →₀ ℕ) =>
    if ∀ i j, d i = d j → i = j then
      ∑ i : Fin n, if r ≤ d i then g (d - Finsupp.single i r) else 0
    else 0
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  w.foldr move base e = (((V * ((w : Multiset ℕ).map f).prod).coeff e : ℤ) : ZMod p) := by
  intro base move V f
  induction w generalizing e with
  | nil =>
    rw [List.foldr_nil,Multiset.coe_nil, Multiset.map_zero,Multiset.prod_zero,mul_one]
    dsimp only [V]
    rw [vandTerms]
  | cons r w ih =>
    rw [List.foldr_cons,← Multiset.cons_coe]
    dsimp only [move]
    split
    · rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (f r),← mul_assoc]
      let P := V * ((w : Multiset ℕ).map f).prod
      change _ = (((P * ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r).coeff e : ℤ) : ZMod p)
      rw [Finset.mul_sum,coeff_sum,Int.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [X_pow_eq_monomial,coeff_mul_monomial']
      simp only [Finsupp.single_le_iff,mul_one]
      split
      · exact ih _
      · exact Int.cast_zero.symm
    · rename_i h
      push Not at h
      obtain ⟨i,j,hij,hne⟩ := h
      have hz : (V * ((r ::ₘ (w : Multiset ℕ)).map f).prod).coeff e = 0 :=
        collision _ _ i j (anti_coeff _ _ _ _ hne) hij
      rw [hz,Int.cast_zero]

lemma mod_count {n p : ℕ} (hp : p.Prime) (s : Nat.Partition n) :
  let strip := fun r : ℕ => Multiset.replicate (p^r.factorization p) (r / p^r.factorization p)
  let key := fun t : Nat.Partition n => t.parts.bind strip
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => rowLength s i.val + (n-1-i.val))
  let base := fun d : Fin n →₀ ℕ =>
    ((∑ σ : Equiv.Perm (Fin n), if ∀ i, d i = (σ i).val then
      (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0 : ℤ) : ZMod p)
  let move := fun (r : ℕ) (g : (Fin n →₀ ℕ) → ZMod p) (d : Fin n →₀ ℕ) =>
    if ∀ i j, d i = d j → i = j then
      ∑ i : Fin n, if r ≤ d i then g (d - Finsupp.single i r) else 0
    else 0
  let roots := (Finset.univ.image key).filter (fun u => (u.sort (· ≥ ·)).foldr move base e ≠ 0)
  (∑ u ∈ roots, (Finset.univ.filter (fun t => key t = u)).card) ≤
    (Finset.univ.filter (fun t => characterValue s t ≠ 0)).card := by
  intro strip key e base move roots
  let : Fact p.Prime := ⟨hp⟩
  let cast := MvPolynomial.map (Int.castRingHom (ZMod p)) (σ:=Fin n)
  let W : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let g := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  let f := fun r : ℕ => ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))^r
  have simple (m : Multiset ℕ) : cast (m.map g).prod = (m.map f).prod := by
    induction m using Multiset.induction with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,ih,Multiset.map_cons,Multiset.prod_cons]
      simp only [cast,g,f,map_sum,map_pow,map_X]
  have hf (r : ℕ) : cast (g r) = ((strip r).map f).prod := by
    simp only [cast,g,strip,f,map_sum,map_pow,map_X,Multiset.map_replicate,Multiset.prod_replicate]
    rw [sum_pow_char_pow p (r.factorization p)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul,mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hprod (m : Multiset ℕ) : cast (m.map g).prod = ((m.bind strip).map f).prod := by
    induction m using Multiset.induction with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,hf,ih,Multiset.cons_bind,
        Multiset.map_add,Multiset.prod_add]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro t ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hu : ((key t).sort (· ≥ ·)).foldr move base e ≠ 0 :=
    (mem_filter.mp (mem_filter.mp ht).2).2
  intro hzero
  apply hu
  have hw := walk_value (p:=p) e ((key t).sort (· ≥ ·))
  dsimp only at hw
  rw [Multiset.sort_eq] at hw
  refine hw.trans ?_
  change Int.castRingHom (ZMod p) ((W * ((key t).map g).prod).coeff e) = 0
  rw [← MvPolynomial.coeff_map, map_mul, simple,show ((key t).map f).prod = cast (t.parts.map g).prod from (hprod _).symm,← map_mul]
  rw [MvPolynomial.coeff_map]
  change Int.castRingHom (ZMod p) (characterValue s t) = 0
  rw [hzero,map_zero]

lemma descending (n : ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => n-1-j.val)
  V.coeff d ≠ 0 := by
  classical
  intro V d
  have hd (i : Fin n) : d i = (Fin.revPerm i).val := by
    simp [d,Fin.val_rev]
    omega
  rw [vandPerm _ Fin.revPerm hd]
  exact mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by decide)))

lemma head_recurrence {n : ℕ} (hn : 2 ≤ n) (e : Fin n →₀ ℕ)
    (ht : ∀ j : Fin n, 2 ≤ j.val → e j = n-1-j.val)
    {r : ℕ} (hr : 0 < r) (s : Multiset ℕ) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let P := V * (s.map f).prod
  let term := fun i => if r ≤ e i then P.coeff (e - Finsupp.single i r) else 0
  (V * ((r ::ₘ s).map f).prod).coeff e = term z + term o := by
  intro V f z o P term
  rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (f r),← mul_assoc]
  change (P * ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r).coeff e = _
  rw [Finset.mul_sum,coeff_sum]
  have he : ∀ i : Fin n, (P * X i ^ r).coeff e = term i := by
    intro i
    rw [X_pow_eq_monomial,coeff_mul_monomial']
    simp only [Finsupp.single_le_iff,mul_one,term]
  simp_rw [he]
  have hz : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z,o] at this
  rw [← add_sum_erase _ term (mem_univ z)]
  congr 1
  apply sum_eq_single_of_mem _ (mem_erase.mpr ⟨Ne.symm hz,mem_univ _⟩)
  intro i hi hio
  have hiz := (mem_erase.mp hi).1
  have hi2 : 2 ≤ i.val := by
    have h1 : i.val ≠ 1 := fun h => hio (Fin.ext h)
    have h0 : i.val ≠ 0 := fun h => hiz (Fin.ext h)
    omega
  dsimp only [term]
  split_ifs with h
  · let j : Fin n := ⟨i.val+r,by have := ht i hi2; omega⟩
    have hj : j.val = i.val+r := rfl
    have hji : j ≠ i := by intro hj'; have := congrArg Fin.val hj'; omega
    apply collision _ _ i j (anti_coeff n s _ _ hji.symm)
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hji,tsub_zero]
    rw [ht i hi2,ht j (by omega)]
    omega
  · rfl

lemma blocked_tail {n : ℕ} (e : Fin n →₀ ℕ)
    (ht : ∀ j : Fin n, 2 ≤ j.val → e j = n-1-j.val)
    {r : ℕ} (hr : 0 < r) (s : Multiset ℕ) (i : Fin n) (hi : e i < r+(n-2)) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  (if r ≤ e i then (V * (s.map f).prod).coeff (e - Finsupp.single i r) else 0) = 0 := by
  intro V f
  split_ifs with h
  · by_contra hne
    have hu : Function.Injective (fun j => (e - Finsupp.single i r) j) := by
      intro a b hab
      by_contra h'
      exact hne (collision _ _ a b (anti_coeff n s a b h') hab)
    exact hi.not_ge (floor_bound e i hr ht h hu).2.1
  · rfl

set_option maxHeartbeats 800000 in
lemma first_two {n : ℕ} (hn : 2 ≤ n) (s : Multiset ℕ) (hs : ∀ r ∈ s, 0 < r) :
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  let A := fun m : ℕ => Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
    if i.val = 0 then m+(n-1) else n-1-i.val)
  let B := fun m : ℕ => Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
    if i.val = 0 then m+(n-2) else if i.val = 1 then n-1 else n-1-i.val)
  let u := V.coeff (A 0)
  (V * (s.map f).prod).coeff (A s.sum) = u ∧
  (V * (s.map f).prod).coeff (B s.sum) = ((s.count 1 : ℤ)-1)*u := by
  intro V f A B u
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  have tz (i : Fin n) : i = z ↔ i.val = 0 := by exact Fin.ext_iff
  have to' (i : Fin n) : i = o ↔ i.val = 1 := by exact Fin.ext_iff
  have hA (m) (i : Fin n) (hi : 2 ≤ i.val) : A m i = n-1-i.val := by
    simp [A,show i.val ≠ 0 by omega]
  have hB (m) (i : Fin n) (hi : 2 ≤ i.val) : B m i = n-1-i.val := by
    simp [B,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z,o] at this
  induction s using Multiset.induction with
  | empty =>
    have hs : (A 0).mapDomain (Equiv.swap z o) = B 0 := by
      ext i
      rw [Finsupp.mapDomain_equiv_apply]
      by_cases hi : i = z
      · subst i
        simp [A,B,z,o]
        omega
      by_cases ho : i = o
      · subst i
        simp [A,B,z,o]
      rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hi ho]
      have h0 : i.val ≠ 0 := mt (tz i).mpr hi
      have h1 : i.val ≠ 1 := mt (to' i).mpr ho
      simp [A,B,h0,h1]
    have hv : rename (Equiv.swap z o) V = -V := by
      simpa only [Multiset.map_zero,Multiset.prod_zero,mul_one] using
        anti_coeff n 0 z o hzo
    have hx := coeff_rename_mapDomain (Equiv.swap z o) (Equiv.swap z o).injective V (A 0)
    rw [hv,hs,coeff_neg] at hx
    simp [u,← hx]
  | cons r s ih =>
    have hr : 0 < r := hs r (by simp)
    obtain ⟨ia,ib⟩ := ih (fun j hj => hs j (by simp [hj]))
    have az : r ≤ A (r+s.sum) z := by simp [A,z]; omega
    have bz : r ≤ B (r+s.sum) z := by simp [B,z]; omega
    have ad : (A (r+s.sum) - Finsupp.single z r) = A s.sum := by
      ext i
      by_cases hi : i = z
      · subst i
        simp [Finsupp.tsub_apply,A,z]
        omega
      · simp [Finsupp.tsub_apply,A,Finsupp.single_eq_of_ne hi,mt (tz i).mpr hi]
    have bd : (B (r+s.sum) - Finsupp.single z r) = B s.sum := by
      ext i
      by_cases hi : i = z
      · subst i
        simp [Finsupp.tsub_apply,B,z]
        omega
      · simp [Finsupp.tsub_apply,B,Finsupp.single_eq_of_ne hi,mt (tz i).mpr hi]
    rw [Multiset.sum_cons]
    constructor
    · have ht := head_recurrence hn _ (hA (r+s.sum)) hr s
      have ho := blocked_tail _ (hA (r+s.sum)) hr s o (by simp [A,o]; omega)
      rw [ht]
      change (if r ≤ A (r+s.sum) z then (V * (s.map f).prod).coeff (A (r+s.sum) - Finsupp.single z r) else 0) +
        (if r ≤ A (r+s.sum) o then (V * (s.map f).prod).coeff (A (r+s.sum) - Finsupp.single o r) else 0) = u
      rw [if_pos az,ad,ia,ho,add_zero]
    · have ht := head_recurrence hn _ (hB (r+s.sum)) hr s
      rw [Multiset.count_cons,ht]
      change (if r ≤ B (r+s.sum) z then (V * (s.map f).prod).coeff (B (r+s.sum) - Finsupp.single z r) else 0) +
        (if r ≤ B (r+s.sum) o then (V * (s.map f).prod).coeff (B (r+s.sum) - Finsupp.single o r) else 0) = _
      rw [if_pos bz,bd,ib]
      by_cases h1 : 1 = r
      · subst r
        have bo : 1 ≤ B (1+s.sum) o := by simp [B,o]; omega
        have be : B (1+s.sum) - Finsupp.single o 1 = A s.sum := by
          ext i
          by_cases hi : i = o
          · subst i
            simp [Finsupp.tsub_apply,A,B,o]
          · simp [Finsupp.tsub_apply,B,A,Finsupp.single_eq_of_ne hi,mt (to' i).mpr hi]
            split <;> omega
        rw [if_pos bo,be,ia,if_pos rfl]
        push_cast
        ring
      · have ho := blocked_tail _ (hB (r+s.sum)) hr s o (by simp [B,o]; omega)
        rw [ho,add_zero,if_neg h1,add_zero]

lemma standard_nonzero {n : ℕ} (hn : 2 ≤ n) (s t : Nat.Partition n)
    (hs : ∀ i : Fin n, rowLength s i.val =
      if i.val = 0 then n-1 else if i.val = 1 then 1 else 0) :
    characterValue s t ≠ 0 ↔ t.parts.count 1 ≠ 1 := by
  let V : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)
  let f := fun r : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)^r
  let A := fun m : ℕ => Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
    if i.val = 0 then m+(n-1) else n-1-i.val)
  let B := fun m : ℕ => Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
    if i.val = 0 then m+(n-2) else if i.val = 1 then n-1 else n-1-i.val)
  have hu : V.coeff (A 0) ≠ 0 := by
    have he : A 0 = Finsupp.equivFunOnFinite.symm (fun i : Fin n => n-1-i.val) := by
      ext i
      simp [A]
      omega
    rw [he]
    exact descending n
  have he : Finsupp.equivFunOnFinite.symm (fun i : Fin n => rowLength s i.val + (n-1-i.val)) =
      B t.parts.sum := by
    ext i
    simp [B,hs,t.parts_sum]
    split_ifs <;> omega
  have hh : characterValue s t = ((t.parts.count 1 : ℤ)-1)*V.coeff (A 0) := by
    change (V * (t.parts.map f).prod).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => rowLength s i.val + (n-1-i.val))) = _
    rw [he]
    exact (first_two hn t.parts (fun _ h => t.parts_pos h)).2
  rw [hh,ne_eq,mul_eq_zero,or_iff_left hu,sub_eq_zero]
  simp

lemma isolate_one {n : ℕ} (hn : 6 ≤ n) (t : Nat.Partition n)
    (ht : (t.parts.filter (fun j => 4 ≤ j ∧ Even j)).card = 0 ∧ t.parts.count 2 ≤ 1)
    (h1 : t.parts.count 1 = 1) :
    ∃ (r : ℕ) (m : Multiset ℕ), t.parts = 1 ::ₘ r ::ₘ m ∧ 3 ≤ r ∧ Even (r+1) := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < t.parts.count 1 by omega))
  have hno := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp ht.1)
  have h2 := ht.2
  rw [hs,Multiset.count_cons_self] at h1
  rw [hs,Multiset.count_cons_of_ne (by decide : 2 ≠ 1)] at h2
  have he : ∃ r ∈ s, 3 ≤ r := by
    by_contra! h
    have hs' : s ≤ (2 ::ₘ (0 : Multiset ℕ)) := by
      rw [Multiset.le_iff_count]
      intro i
      by_cases hi : i = 2
      · subst i
        simpa using h2
      have h0 : i ∉ s := by
        intro hm
        have hpos : 0 < i := t.parts_pos (by rw [hs]; simp [hm])
        have he := h i hm
        have hne : i ≠ 1 := by
          intro h'
          subst i
          have hcount := Multiset.count_pos.mpr hm
          omega
        omega
      simp [Multiset.count_eq_zero.mpr h0]
    obtain ⟨u,hu⟩ := exists_add_of_le hs'
    have hsum := congrArg Multiset.sum hu
    rw [Multiset.sum_add,Multiset.sum_cons,Multiset.sum_zero] at hsum
    have ht' := t.parts_sum
    rw [hs,Multiset.sum_cons] at ht'
    omega
  obtain ⟨r,hr,hr3⟩ := he
  obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem hr
  refine ⟨r,m,by rw [hs,hm],hr3,?_⟩
  rcases Nat.even_or_odd r with ⟨b,hb⟩|⟨b,hb⟩
  · exact False.elim (hno r (by rw [hs]; simp [hr]) ⟨by omega,⟨b,hb⟩⟩)
  · exact ⟨b+1,by omega⟩

lemma fold_one {n : ℕ} (hn : 6 ≤ n) :
  let A := (univ : Finset (Nat.Partition n)).filter (fun t =>
    (t.parts.filter (fun j => 4 ≤ j ∧ Even j)).card = 0 ∧ t.parts.count 2 ≤ 1)
  (A.filter (fun t => t.parts.count 1 = 1)).card ≤
    ((univ \ A).filter (fun t => t.parts.count 1 = 0)).card := by
  intro A
  let L := A.filter (fun t => t.parts.count 1 = 1)
  let U := (univ \ A).filter (fun t => t.parts.count 1 = 0)
  have hA (t : L) := (mem_filter.mp (mem_filter.mp t.property).1).2
  have h1 (t : L) := (mem_filter.mp t.property).2
  have ex (t : L) := isolate_one hn t.val (hA t) (h1 t)
  choose r m he hr ho using ex
  have hf (t : L) : ((m t).filter (fun j => 4 ≤ j ∧ Even j)) = 0 := by
    have ha := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (hA t).1)
    apply Multiset.filter_eq_nil.mpr
    exact fun j hj => ha j (by rw [he]; simp [hj])
  let g (t : L) : Nat.Partition n :=
    ⟨(r t + 1) ::ₘ m t,by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h|h
      · omega
      · apply t.val.parts_pos
        rw [he]
        simp [h],by
      have h := t.val.parts_sum
      rw [he,Multiset.sum_cons,Multiset.sum_cons] at h
      rw [Multiset.sum_cons]
      omega⟩
  have hg (t : L) :
      (g t).parts.filter (fun j => 4 ≤ j ∧ Even j) = (r t+1) ::ₘ (0 : Multiset ℕ) := by
    have h := hr t
    exact (Multiset.filter_cons_of_pos (p:=fun j : ℕ => 4 ≤ j ∧ Even j) _ (show 4 ≤ r t + 1 ∧ Even (r t+1) from
      ⟨by omega,ho t⟩)).trans (by rw [hf])
  have hm (t : L) : g t ∈ U := by
    have h := hr t
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro h0
      have ha := (mem_filter.mp h0).2.1
      rw [hg] at ha
      simp at ha
    · have h0 := h1 t
      rw [he,Multiset.count_cons_self,Multiset.count_cons_of_ne (by omega : 1 ≠ r t)] at h0
      change Multiset.count 1 ((r t + 1) ::ₘ m t) = 0
      rw [Multiset.count_cons_of_ne (by omega : 1 ≠ r t + 1)]
      omega
  apply Finset.card_le_card_of_injective (f:=fun t : L => (⟨g t,hm t⟩ : U))
  intro t u h
  have eq : (g t).parts = (g u).parts := congrArg (fun v : U => v.val.parts) h
  have hq := congrArg (Multiset.filter (fun j => 4 ≤ j ∧ Even j)) eq
  rw [hg,hg] at hq
  have hh := congrArg Multiset.sum hq
  simp at hh
  change (r t + 1) ::ₘ m t = (r u + 1) ::ₘ m u at eq
  rw [hh,Multiset.cons_inj_right] at eq
  apply Subtype.ext
  apply Nat.Partition.ext
  rw [he,he,hh,eq]

lemma compensate_one {n : ℕ} (hn : 6 ≤ n) (s : Nat.Partition n)
    (hs : ∀ t : Nat.Partition n, t.parts.count 1 ≠ 1 → characterValue s t ≠ 0) :
  let A := (univ : Finset (Nat.Partition n)).filter (fun t =>
    (t.parts.filter (fun j => 4 ≤ j ∧ Even j)).card = 0 ∧ t.parts.count 2 ≤ 1)
  A.card < (univ.filter (fun t => characterValue s t ≠ 0)).card := by
  intro A
  let good := (univ : Finset (Nat.Partition n)).filter (fun t => characterValue s t ≠ 0)
  let X := A.filter (fun t => t.parts.count 1 ≠ 1)
  let Y := (univ \ A).filter (fun t => t.parts.count 1 = 0)
  have hx : X ⊆ good := fun t ht =>
    mem_filter.mpr ⟨mem_univ _,hs t (mem_filter.mp ht).2⟩
  have hy : Y ⊆ good := fun t ht =>
    mem_filter.mpr ⟨mem_univ _,hs t (by rw [(mem_filter.mp ht).2]; decide)⟩
  have hxy : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    exact fun _ ht hu => (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp ht).1
  let v : Nat.Partition n :=
    ⟨4 ::ₘ Multiset.replicate (n-4) 1,by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h|h
      · omega
      · have := Multiset.eq_of_mem_replicate h
        omega,by
      rw [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one]
      omega⟩
  have hv : v.parts.count 1 = n-4 := by simp [v,Multiset.count_replicate_self]
  have hva : v ∉ A := by
    intro h
    have h0 := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (mem_filter.mp h).2.1)
    exact h0 4 (by simp [v]) (by decide)
  have hlt : X ∪ Y ⊂ good := by
    refine ⟨union_subset hx hy,?_⟩
    intro hsub
    have hg : v ∈ good := mem_filter.mpr ⟨mem_univ _,hs v (by omega)⟩
    rcases mem_union.mp (hsub hg) with h|h
    · exact hva (mem_filter.mp h).1
    · have := (mem_filter.mp h).2
      omega
  have hc := Finset.card_lt_card hlt
  rw [Finset.card_union_of_disjoint hxy] at hc
  have hd : (A.filter (fun t => t.parts.count 1 = 1)).card ≤ Y.card := fold_one hn
  have he : (A.filter (fun t => t.parts.count 1 = 1)).card + X.card = A.card :=
    card_filter_add_card_filter_not _
  change A.card < good.card
  omega

lemma from_count {n : ℕ} (A : Finset (Nat.Partition n)) (s : Nat.Partition n)
    (b : ℕ) (h : b < (univ.filter (fun t => characterValue s t ≠ 0)).card)
    (hl : (A.filter (fun t => characterValue s t ≠ 0)).card < b) :
    b - (A.filter (fun t => characterValue s t ≠ 0)).card <
      ((univ \ A).filter (fun t => characterValue s t ≠ 0)).card := by
  let g := fun t => characterValue s t ≠ 0
  have hx : A.filter g ∪ ((univ \ A).filter g) = univ.filter g := by
    ext t
    simp only [mem_union,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have he := card_union_le (A.filter g) ((univ \ A).filter g)
  rw [hx] at he
  change b < (univ.filter g).card at h
  change (A.filter g).card < b at hl
  change b - (A.filter g).card < ((univ \ A).filter g).card
  omega

lemma special_compare {n : ℕ} (hn : 6 ≤ n) (s : Nat.Partition n)
    (hs : ∀ i : Fin n, rowLength s i.val =
      if i.val = 0 then n-1 else if i.val = 1 then 1 else 0) :
  let A := (univ : Finset (Nat.Partition n)).filter (fun t =>
    (t.parts.filter (fun j => 4 ≤ j ∧ Even j)).card = 0 ∧ t.parts.count 2 ≤ 1)
  A.card < (univ.filter (fun t => characterValue s t ≠ 0)).card :=
    compensate_one hn s (fun t => (standard_nonzero (by omega) s t hs).mpr)

theorem main : H1 → H2 → OMA.R_oeis_a085800_R1.H3 := by
  intro h₁ h₂ k hk n A inside c s hc hl
  have hkn : k+2 ≤ n := by
    have := Nat.mul_le_mul_left k (by omega : 2 ≤ k+1)
    unfold n
    omega
  have hdiff (he : ∀ t, characterValue c t ≠ 0 ↔ characterValue s t ≠ 0) : False := by
    have hset : A.filter (fun t => characterValue c t ≠ 0) =
        A.filter (fun t => characterValue s t ≠ 0) := by
      ext t
      simp only [mem_filter,he t]
    exact hl.ne (congrArg Finset.card hset.symm)
  have hcs : ¬ ∀ i : Fin n, rowLength s i.val = if i.val = 0 then k+2 else k-i.val := by
    intro he
    apply hdiff
    intro t
    unfold characterValue
    simp only [hc,he,extendedStaircase]
  have hds : ¬ ∀ i : Fin n, rowLength s i.val = if i.val < k then k-i.val else
       if i.val < k+2 then 1 else 0 := fun he => hdiff (dual_stair hk hkn c s hc he)
  apply from_count A s (inside c) _ hl
  by_cases hstd : ∀ i : Fin n, rowLength s i.val =
      if i.val = 0 then n-1 else if i.val = 1 then 1 else 0
  · exact lt_of_le_of_lt (card_filter_le A _) (special_compare (by omega) s hstd)
  let m := k*(k+1)/2
  let R := (Finset.univ : Finset (Nat.Partition m)).filter
    (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
  let D := R.filter (fun u =>
    let r := u.parts.toFinset.sup id
    r+2 < 2*k ∧ r-2 ∈ u.parts)
  have htop : inside c ≤ 2*R.card + D.card + 1 :=
    upper_count hk (by omega : k ≤ m+2) c hc
  let weight := fun p : ℕ =>
    let strip := fun r : ℕ => Multiset.replicate (p^r.factorization p) (r / p^r.factorization p)
    let key := fun t : Nat.Partition n => t.parts.bind strip
    let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => rowLength s i.val + (n-1-i.val))
    let base := fun d : Fin n →₀ ℕ =>
      ((∑ σ : Equiv.Perm (Fin n), if ∀ i, d i = (σ i).val then
        (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0 : ℤ) : ZMod p)
    let move := fun (r : ℕ) (g : (Fin n →₀ ℕ) → ZMod p) (d : Fin n →₀ ℕ) =>
      if ∀ i j, d i = d j → i = j then
        ∑ i : Fin n, if r ≤ d i then g (d - Finsupp.single i r) else 0
      else 0
    let roots := (Finset.univ.image key).filter (fun u => (u.sort (· ≥ ·)).foldr move base e ≠ 0)
    (∑ u ∈ roots, (Finset.univ.filter (fun t => key t = u)).card)
  have hlow (p : ℕ) (hp : p.Prime) :
      weight p ≤ (univ.filter (fun t => characterValue s t ≠ 0)).card := mod_count hp s
  by_cases h5 : 2*weight 5 ≤ 5*R.card
  · have hm : 14 ≤ m := by
      have := Nat.mul_le_mul hk (by omega : 7 ≤ k+1)
      unfold m
      omega
    have hadj : 3*(D.card+1) ≤ 2*R.card := adj_rate hm hk
    obtain ⟨p,hp,_,hv⟩ := h₂ k hk s hcs hds hstd h5
    change 8*R.card < 3*weight p at hv
    have := hlow p hp
    omega
  · have hbase : 2*(D.card+1) ≤ R.card := h₁ k hk
    have := hlow 5 (by decide)
    omega

end OMA.R_oeis_a085800_R1_H3_R1
