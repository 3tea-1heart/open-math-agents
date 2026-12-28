import OMAStatements.S_oeis_a374140
import Mathlib

-- Reduction oeis-a374140.R3 of A374140: a(n) is the permanent of the symmetric Toeplitz matrix of order n whose element (i,j) equals abs(i-j) or 1 if i = j.
-- Credit: @Valdemar1703

/-!
# Spezia's permanent and reflection of minors

A lower label t(d) < d is harmless whenever it lies sufficiently far
out that t(d) + d ≥ n. More precisely, the permanent cannot decrease
if every positive distance receives at least min(d,n-d). This includes
all rearrangements of the last half and the forward cyclic shift.

The proof compares minors on two different diagonals by reflecting
the vacancy, then compares total band weights using a maximum term
and finally sorts the logarithms. We use the weighted-log approach of
@sunidhiashtekar on A085807 and the band projection idea of
@ordinarybob and @qtyan0721 there. Here the diagonal weight is one.
The induction on reflected sets and the comparisons for d+e ≥ n
are independent of any asymptotic or computational estimates.
-/
open Finset
open scoped Classical
open OMA.S_oeis_a374140

namespace OMA.R_oeis_a374140_R3

variable {n : ℕ}

/-- The contribution with one specified image, between two finite types. -/
lemma matching_fiber {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : α → β → ℝ) (x : α) (y : β) :
    (∑ e : {σ : α ≃ β // σ x = y}, ∏ i, A i (e.val i)) =
    A x y * ∑ e : {i // i ≠ x} ≃ {j // j ≠ y}, ∏ i, A i.val (e i).val := by
  let L := Equiv.optionSubtypeNe x
  let E : {σ : α ≃ β // σ x = y} ≃ ({i // i ≠ x} ≃ {j // j ≠ y}) :=
    (Equiv.subtypeEquiv (L.symm.equivCongr (Equiv.refl β))
      (p := fun σ => σ x = y) (q := fun σ => σ none = y) (by intro σ; rfl)).trans
        (Equiv.optionSubtype y)
  rw [mul_sum]
  apply Fintype.sum_equiv E
  intro σ
  rw [← Equiv.prod_comp L (fun i => A i (σ.val i)), Fintype.prod_option]
  change A x (σ.val x) * _ = _
  rw [σ.property]
  rfl

lemma matching_relabel {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (l : α ≃ γ) (r : β ≃ δ) (A : α → β → ℝ) (B : γ → δ → ℝ)
    (h : ∀ i j, A i j = B (l i) (r j)) :
    (∑ e : α ≃ β, ∏ i, A i (e i)) = ∑ e : γ ≃ δ, ∏ i, B i (e i) := by
  apply Fintype.sum_equiv (l.equivCongr r)
  intro e
  apply Fintype.prod_equiv l
  intro i
  change A i (e i) = B (l i) (r (e (l.symm (l i))))
  rw [l.symm_apply_apply, h]

lemma erased_relabel {I : Finset (Fin n)} (x : I) :
    ∃ e : {a : I // a ≠ x} ≃ ↥(I.erase x.val), ∀ u, (e u).val = u.val.val := by
  let e : {a : I // a ≠ x} ≃ ↥(I.erase x.val) :=
    { toFun := fun a => ⟨a.val.val, mem_erase.mpr
        ⟨fun h => a.property (Subtype.ext h), a.val.property⟩⟩
      invFun := fun a => ⟨⟨a.val,(mem_erase.mp a.property).2⟩,
        fun h => (mem_erase.mp a.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e, fun _ => rfl⟩

section Minors

variable (A : Fin n → Fin n → ℝ)
  (P : Finset (Fin n) → Finset (Fin n) → ℝ)
  (hp : ∀ I J, P I J = ∑ σ : ↥I ≃ ↥J, ∏ i, A i.val (σ i).val)

include hp

lemma expand_minor (I J : Finset (Fin n)) (x : Fin n) (hx : x ∈ I) :
    P I J = ∑ y ∈ J, A x y * P (I.erase x) (J.erase y) := by
  let i : I := ⟨x,hx⟩
  rw [hp, ← Fintype.sum_fiberwise (fun e : ↥I ≃ ↥J => e i), ← sum_coe_sort J]
  refine sum_congr rfl fun y _ => ?_
  rw [matching_fiber (fun a : I => fun b : J => A a.val b.val) i y, hp]
  obtain ⟨l,hl⟩ := erased_relabel i
  obtain ⟨r,hr⟩ := erased_relabel y
  congr 1
  refine matching_relabel l r (fun u v => A u.val.val v.val.val)
    (fun u v => A u.val v.val) ?_
  intro u v
  rw [hl,hr]

lemma minor_symmetric (hs : ∀ i j, A i j = A j i) (I J : Finset (Fin n)) :
    P I J = P J I := by
  rw [hp,hp]
  let inv : (↥I ≃ ↥J) ≃ (↥J ≃ ↥I) :=
    ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv inv
  intro e
  apply Fintype.prod_equiv e
  intro i
  change A i.val (e i).val = A (e i).val (e.symm (e i)).val
  rw [e.symm_apply_apply, hs]

lemma minor_nonneg (hn : ∀ i j, 0 ≤ A i j) (I J : Finset (Fin n)) :
    0 ≤ P I J := by
  rw [hp]
  exact sum_nonneg fun σ _ => prod_nonneg fun i _ => hn _ _

omit hp in
lemma erase_pair (c : ℕ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, c < 2*i.val → ∃ j ∈ s, i.val + j.val = c)
    {x y : Fin n} (he : x.val + y.val = c) :
    ∀ i ∈ (s.erase x).erase y, c < 2*i.val →
      ∃ j ∈ (s.erase x).erase y, i.val + j.val = c := by
  simp only [mem_erase]
  rintro i ⟨hy,hx,hi⟩ hplus
  obtain ⟨j,hj,hij⟩ := h i hi hplus
  exact ⟨j,⟨by omega,by omega,hj⟩,hij⟩

omit hp in
lemma pair_total (c : ℕ) (s : Finset (Fin n)) (f : Fin n → ℝ)
    (h : ∀ i ∈ s, c < 2*i.val → ∃ j ∈ s, i.val + j.val = c)
    (h1 : ∀ i ∈ s, 2*i.val ≤ c → 0 ≤ f i)
    (h2 : ∀ x ∈ s, ∀ y ∈ s, x < y → x.val + y.val = c → 0 ≤ f x + f y) :
    0 ≤ ∑ i ∈ s, f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases has : ∃ y ∈ s, c < 2*y.val
    · obtain ⟨y,hy,hyc⟩ := has
      obtain ⟨x,hx,hxy⟩ := h y hy hyc
      have hlt : x < y := by omega
      have hx' : x ∈ s.erase y := mem_erase.mpr ⟨hlt.ne,hx⟩
      have sub : (s.erase y).erase x ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      have rest := ih ((s.erase y).erase x)
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hy))
        (erase_pair c s h hxy) (fun i hi => h1 i (sub hi))
        (fun i hi j hj => h2 i (sub hi) j (sub hj))
      rw [← sum_erase_add _ _ hy, ← sum_erase_add _ _ hx', add_assoc]
      exact add_nonneg rest (h2 x hx y hy hlt (by omega))
    · exact sum_nonneg fun i hi => h1 i hi (not_lt.mp fun ht => has ⟨i,hi,ht⟩)

/-- Reflect across c/2. Every point strictly on the upper side has
a partner. Deleting the lower row gives the larger minor. -/
lemma reflected_minor (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hm : ∀ i j k l : Fin n,
      Nat.dist i.val j.val ≤ Nat.dist k.val l.val → A i j ≤ A k l)
    (c : ℕ) (I J : Finset (Fin n)) (hc : I.card = J.card + 1)
    (hi : ∀ i ∈ I, c < 2*i.val → ∃ j ∈ I, i.val + j.val = c)
    (hj : ∀ i ∈ J, c < 2*i.val → ∃ j ∈ J, i.val + j.val = c)
    (x y : Fin n) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (he : x.val + y.val = c) :
    P (I.erase y) J ≤ P (I.erase x) J := by
  generalize hsiz : J.card = k
  induction k using Nat.strong_induction_on generalizing I J x y with
  | _ k ih =>
    have hx' : x ∈ I.erase y := mem_erase.mpr ⟨hxy.ne,hx⟩
    have hy' : y ∈ I.erase x := mem_erase.mpr ⟨hxy.ne',hy⟩
    rw [expand_minor A P hp _ _ x hx', expand_minor A P hp _ _ y hy',
        erase_right_comm (a := y) (b := x), ← sub_nonneg, ← sum_sub_distrib]
    apply pair_total c _ _ hj
    · intro i _ h
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hm _ _ _ _ (by unfold Nat.dist; omega)))
        (minor_nonneg A P hp hn _ _)
    · intro i h1 j h2 hlt hij
      have hI : ((I.erase x).erase y).card + 1 = J.card := by
        have pos : 0 < J.card := card_pos.mpr ⟨i,h1⟩
        rw [card_erase_of_mem hy',card_erase_of_mem hx]
        omega
      have smaller : P ((I.erase x).erase y) (J.erase j) ≤
          P ((I.erase x).erase y) (J.erase i) := by
        rw [minor_symmetric A P hp hs _ (J.erase j),
            minor_symmetric A P hp hs _ (J.erase i)]
        exact ih ((I.erase x).erase y).card (by omega) J ((I.erase x).erase y)
          hI.symm hj (erase_pair c I hi he) i j h1 h2 hlt hij rfl
      have u : A y j = A x i :=
        le_antisymm (hm _ _ _ _ (by unfold Nat.dist; omega))
          (hm _ _ _ _ (by unfold Nat.dist; omega))
      have v : A x j = A y i :=
        le_antisymm (hm _ _ _ _ (by unfold Nat.dist; omega))
          (hm _ _ _ _ (by unfold Nat.dist; omega))
      have le : A x i ≤ A y i := hm _ _ _ _ (by unfold Nat.dist; omega)
      rw [u,v]
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr smaller)]

/-- Move a missing column inward if the other missing site reflects off the board. -/
lemma move_right (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hm : ∀ i j k l : Fin n,
      Nat.dist i.val j.val ≤ Nat.dist k.val l.val → A i j ≤ A k l)
    (i j k : Fin n) (hjk : j ≤ k) (hc : n + i.val ≤ j.val + k.val) :
    P (univ.erase i) (univ.erase k) ≤ P (univ.erase i) (univ.erase j) := by
  rcases hjk.eq_or_lt with rfl | lt
  · exact le_rfl
  rw [minor_symmetric A P hp hs (univ.erase i) (univ.erase k),
      minor_symmetric A P hp hs (univ.erase i) (univ.erase j)]
  apply reflected_minor A P hp hn hs hm (j.val + k.val) univ
    (univ.erase i) _ _ _ j k (mem_univ _) (mem_univ _) lt rfl
  · simp only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  · intro a _ h
    exact ⟨⟨j.val+k.val-a.val,by omega⟩,mem_univ _,by dsimp; omega⟩
  · intro a _ h
    refine ⟨⟨j.val+k.val-a.val, by omega⟩,?_,by dsimp; omega⟩
    exact mem_erase.mpr ⟨by intro e; have hval := congrArg Fin.val e; dsimp at hval; omega,mem_univ _⟩

omit hp in
lemma erase_rev (i : Fin n) :
    ∃ e : ↥(univ.erase i) ≃ ↥(univ.erase i.rev),
      ∀ x, (e x).val = x.val.rev := by
  exact ⟨Fin.revPerm.subtypeEquiv (fun j => by simp [Fin.revPerm_apply]),
    fun _ => rfl⟩

lemma minor_reverse (hm : ∀ i j k l : Fin n,
      Nat.dist i.val j.val ≤ Nat.dist k.val l.val → A i j ≤ A k l)
    (i j : Fin n) :
    P (univ.erase i) (univ.erase j) = P (univ.erase i.rev) (univ.erase j.rev) := by
  obtain ⟨l,hl⟩ := erase_rev i
  obtain ⟨r,hr⟩ := erase_rev j
  rw [hp, hp]
  refine matching_relabel l r (fun x y => A x.val y.val) (fun x y => A x.val y.val) ?_
  intro x y
  rw [hl,hr]
  exact le_antisymm (hm _ _ _ _ (by simp only [Fin.val_rev, Nat.dist]; omega))
    (hm _ _ _ _ (by simp only [Fin.val_rev, Nat.dist]; omega))

/-- The interval [k,l] is contained in the interval [i,j].
The sum of their lengths being at least n permits both reflections. -/
lemma nested_minor (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hm : ∀ i j k l : Fin n,
      Nat.dist i.val j.val ≤ Nat.dist k.val l.val → A i j ≤ A k l)
    (i j k l : Fin n) (hik : i ≤ k) (hlj : l ≤ j)
    (hc : n + i.val + k.val ≤ j.val + l.val) :
    P (univ.erase i) (univ.erase j) ≤ P (univ.erase k) (univ.erase l) := by
  have move := move_right A P hp hn hs hm
  refine (move i l j hlj (by omega)).trans ?_
  rw [minor_symmetric A P hp hs (univ.erase i) (univ.erase l),
      minor_symmetric A P hp hs (univ.erase k) (univ.erase l),
      minor_reverse A P hp hm l i, minor_reverse A P hp hm l k]
  exact move l.rev k.rev i.rev (by simp only [Fin.le_def,Fin.val_rev]; omega)
    (by simp only [Fin.val_rev]; omega)

end Minors

/-- There are r extra positions in the larger list. Use each of them
for an extra copy of a maximum of the smaller list. -/
lemma nested_mean (m r : ℕ) (f g : ℕ → ℝ) (hm : 0 < m)
    (dom : ∀ i, i < m → ∀ j, i ≤ j → j ≤ i+r → g i ≤ f j) :
    ((m:ℝ) + r) * (∑ i ∈ range m, g i) ≤
      (m:ℝ) * (∑ i ∈ range (m+r), f i) := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range m) g ⟨0,mem_range.mpr hm⟩
  have hsum : ∑ i ∈ range m, g i ≤ (m:ℝ) * g k := by
    simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul _ g _ hmax
  have km := mem_range.mp hk
  have h0 : ∑ i ∈ range k, g i ≤ ∑ i ∈ range k, f i :=
    sum_le_sum fun i hi => dom i ((mem_range.mp hi).trans km) i le_rfl (by omega)
  have h1 : (r:ℝ)*g k ≤ ∑ i ∈ range r, f (k+i) := by
    have H : ∑ _ ∈ range r, g k ≤ ∑ i ∈ range r, f (k+i) :=
      sum_le_sum fun i hi => dom k km (k+i) (by omega) (by have := mem_range.mp hi; omega)
    simpa only [sum_const,card_range,nsmul_eq_mul] using H
  have h2 : ∑ i ∈ range (m-k), g (k+i) ≤ ∑ i ∈ range (m-k), f (k+r+i) := by
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    exact dom (k+i) (by omega) (k+r+i) (by omega) (by omega)
  have hall : (∑ i ∈ range m, g i) + r*g k ≤ ∑ i ∈ range (m+r), f i := by
    have h3 := sum_range_add g k (m-k)
    have h4 := sum_range_add f (k+r) (m-k)
    rw [show k+(m-k)=m by omega] at h3
    rw [show k+r+(m-k)=m+r by omega, sum_range_add f k r] at h4
    rw [h3,h4]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left hall (Nat.cast_nonneg (α := ℝ) m)]

/-- The diagonal statistic obtained by marking a single edge of a matching. -/
lemma mark_one (A : Fin n → Fin n → ℝ)
    (P : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hp : ∀ I J, P I J = ∑ σ : ↥I ≃ ↥J, ∏ i, A i.val (σ i).val)
    (i j : Fin n) :
    (∑ e : {σ : Equiv.Perm (Fin n) // σ i = j}, ∏ k, A k (e.val k)) =
    A i j * P (univ.erase i) (univ.erase j) := by
  rw [matching_fiber A i j, hp]
  let r (a : Fin n) : {x // x ≠ a} ≃ ↥(univ.erase a) :=
    (Equiv.refl (Fin n)).subtypeEquiv (fun _ => by simp)
  congr 1
  refine matching_relabel (r i) (r j) (fun u v => A u.val v.val)
    (fun u v => A u.val v.val) ?_
  exact fun _ _ => rfl

lemma mark_band (A : Fin n → Fin n → ℝ)
    (P : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hp : ∀ I J, P I J = ∑ σ : ↥I ≃ ↥J, ∏ i, A i.val (σ i).val)
    (d : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = d then ∏ k, A k (σ k) else 0) =
    ∑ i : Fin n, ∑ j : Fin n, if Nat.dist i.val j.val = d then
      A i j * P (univ.erase i) (univ.erase j) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_fiberwise (fun σ : Equiv.Perm (Fin n) => σ i)]
  refine sum_congr rfl fun j _ => ?_
  have h (e : {σ : Equiv.Perm (Fin n) // σ i = j}) :
      (if Nat.dist i.val (e.val i).val = d then ∏ k, A k (e.val k) else 0) =
      if Nat.dist i.val j.val = d then ∏ k, A k (e.val k) else 0 := by
    rw [e.property]
  simp_rw [h]
  split <;> simp_all only [↓reduceIte, sum_const_zero, mark_one A P hp]

-- Adapted from @ordinarybob and @qtyan0721, using arbitrary minor weights.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a085807.R2.H1.R1.H1.lean#L399-L439 (via LTS Wiki)
lemma forward_sum (W : Fin n → Fin n → ℝ) (B : ℕ → ℕ → ℝ)
    (hb : ∀ d i, B d i = if h : i+d < n then W ⟨i,by omega⟩ ⟨i+d,h⟩ else 0)
    (d : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + d = j.val then W i j else 0) =
      ∑ i ∈ range (n-d), B d i := by
  have row (i : Fin n) :
      (∑ j : Fin n, if i.val + d = j.val then W i j else 0) = B d i.val := by
    by_cases hi : i.val + d < n
    · let j : Fin n := ⟨i.val+d, hi⟩
      have e (k : Fin n) : i.val + d = k.val ↔ j = k := by rw [Fin.ext_iff]
      simp_rw [e]
      rw [sum_ite_eq, if_pos (mem_univ _), hb, dif_pos hi]
    · rw [hb, dif_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (B d) n]
  symm
  apply sum_subset (range_mono (Nat.sub_le n d))
  intro i _ hi
  rw [mem_range] at hi
  rw [hb, dif_neg (by omega)]

-- Adapted from the projection argument of @ordinarybob and @qtyan0721.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a085807.R2.H1.R1.H1.lean#L399-L439 (via LTS Wiki)
lemma two_orientations (A W : Fin n → Fin n → ℝ) (B : ℕ → ℕ → ℝ)
    (ha : ∀ i j, i ≠ j → A i j = (Nat.dist i.val j.val : ℝ))
    (hs : ∀ i j, W i j = W j i)
    (hb : ∀ d i, B d i = if h : i+d < n then W ⟨i,by omega⟩ ⟨i+d,h⟩ else 0)
    (d : ℕ) (hd : 0 < d) :
    (∑ i : Fin n, ∑ j : Fin n,
      if Nat.dist i.val j.val = d then A i j * W i j else 0) =
      2 * ((d:ℝ) * ∑ i ∈ range (n-d), B d i) := by
  have pair (i j : Fin n) :
      (if Nat.dist i.val j.val = d then A i j * W i j else 0) =
      (d:ℝ) * ((if i.val + d = j.val then W i j else 0) +
               (if j.val + d = i.val then W j i else 0)) := by
    by_cases h : Nat.dist i.val j.val = d
    · have hne : i ≠ j := by unfold Nat.dist at h; omega
      rw [if_pos h, ha i j hne, h]
      unfold Nat.dist at h
      split_ifs <;> first | omega | simp only [hs j i, zero_add, add_zero]
    · rw [if_neg h]
      unfold Nat.dist at h
      rw [if_neg (by omega), if_neg (by omega), zero_add, mul_zero]
  have backward :
      (∑ i : Fin n, ∑ j : Fin n, if j.val + d = i.val then W j i else 0) =
      ∑ i ∈ range (n-d), B d i := by
    rw [sum_comm]
    exact forward_sum W B hb d
  simp_rw [pair, ← mul_sum, sum_add_distrib, forward_sum W B hb d, backward]
  ring

lemma weighted_means {d e : ℕ} (h : d < e) (he : e < n) (hh : n ≤ d+e)
    (F G : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i)
    (hdom : ∀ i, i < n-e → ∀ j, i ≤ j → j ≤ i+(e-d) → G i ≤ F j) :
    (e:ℝ) * (∑ i ∈ range (n-e), G i) ≤ (d:ℝ) * (∑ i ∈ range (n-d), F i) := by
  have cmp := nested_mean (n-e) (e-d) F G (by omega) hdom
  rw [← Nat.cast_add,show n-e+(e-d) = n-d by omega] at cmp
  have w : (e:ℝ)*((n-e:ℕ):ℝ) ≤ (d:ℝ)*((n-d:ℕ):ℝ) := by
    rw [Nat.cast_sub he.le, Nat.cast_sub (h.trans he).le]
    have h₁ : (0:ℝ) ≤ e-(d:ℝ) := by exact sub_nonneg.mpr (Nat.cast_le.mpr h.le)
    have h₂ : (n:ℝ) ≤ (d:ℝ)+e := by exact_mod_cast hh
    nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < n-d by omega) : (0:ℝ) < _)
  have nn : 0 ≤ ∑ i ∈ range (n-d), F i := sum_nonneg fun _ _ => hF _
  nlinarith [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α := ℝ) e),
    mul_le_mul_of_nonneg_right w nn]

/-- The expected number of uses of distance d, without normalizing
by the permanent, is at least that of e when d < e and d+e ≥ n. -/
theorem complementary_scores (d e : ℕ) (hd : 1 ≤ d) (h : d < e)
    (he : e < n) (hh : n ≤ d+e) :
    let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = u then
        ∏ k, (toep n id k (σ k) : ℝ) else 0
    S e ≤ S d := by
  let A (i j : Fin n) : ℝ := toep n id i j
  let P (I J : Finset (Fin n)) := ∑ σ : ↥I ≃ ↥J, ∏ i, A i.val (σ i).val
  let W (i j : Fin n) := P (univ.erase i) (univ.erase j)
  let B (r i : ℕ) := if h : i+r < n then W ⟨i,by omega⟩ ⟨i+r,h⟩ else 0
  have hn : ∀ i j, 0 ≤ A i j := fun _ _ => Nat.cast_nonneg _
  have hs : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, toep, Matrix.of_apply, id_eq, Nat.dist_comm i.val j.val, eq_comm (a := i)]
  have ha (i j : Fin n) (h : i ≠ j) : A i j = (Nat.dist i.val j.val : ℝ) := by
    simp [A,toep,h]
  have hm : ∀ i j k l : Fin n,
      Nat.dist i.val j.val ≤ Nat.dist k.val l.val → A i j ≤ A k l := by
    intro i j k l h
    apply Nat.cast_le.mpr
    simp only [toep,Matrix.of_apply,id_eq,Nat.dist] at *
    split_ifs <;> omega
  have hp : ∀ I J, P I J = ∑ σ : ↥I ≃ ↥J, ∏ i, A i.val (σ i).val := fun _ _ => rfl
  have hw (i j : Fin n) : W i j = W j i :=
    minor_symmetric A P hp hs _ _
  have eq (r : ℕ) (hr : 0 < r) :
      (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
        if Nat.dist i.val (σ i).val = r then ∏ k, A k (σ k) else 0) =
        2*((r:ℝ) * ∑ i ∈ range (n-r), B r i) :=
    (mark_band A P hp r).trans (two_orientations A W B ha hw (fun _ _ => rfl) r hr)
  change (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = e then ∏ k, A k (σ k) else 0) ≤
    (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = d then ∏ k, A k (σ k) else 0)
  rw [eq e (by omega), eq d hd]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply weighted_means h he hh
  · intro i
    unfold B
    split
    · exact minor_nonneg A P hp hn _ _
    · exact le_rfl
  · intro i hi j hij hj
    unfold B
    rw [dif_pos (by omega), dif_pos (by omega)]
    apply nested_minor A P hp hn hs hm <;> simp only [Fin.le_def] <;> omega

lemma swap_cost (D : Finset ℕ) (S : ℕ → ℝ) (t : ℕ → ℕ)
    (d j : ℕ) (hd : d ∈ D) (hj : j ∈ D) (hj' : d < j)
    (hS : S j ≤ S d) (ht : t j = d) (hd' : 0 < d) (hle : d ≤ t d) :
    (∑ i ∈ D, S i * (Real.log ((t ∘ Equiv.swap d j) i) - Real.log i)) ≤
    ∑ i ∈ D, S i * (Real.log (t i) - Real.log i) := by
  let L (f : ℕ → ℕ) (i : ℕ) := S i * (Real.log (f i) - Real.log i)
  have hjd : j ∈ D.erase d := mem_erase.mpr ⟨hj'.ne',hj⟩
  have rest : ∑ i ∈ (D.erase d).erase j, L (t ∘ Equiv.swap d j) i =
      ∑ i ∈ (D.erase d).erase j, L t i := by
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_erase] at hi
    simp only [L, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
  have logle := Real.log_le_log (Nat.cast_pos.mpr hd' : (0:ℝ) < _) (Nat.cast_le.mpr hle)
  change (∑ i ∈ D, L (t ∘ Equiv.swap d j) i) ≤ ∑ i ∈ D, L t i
  rw [← sum_erase_add _ _ hd, ← sum_erase_add _ _ hd, ← sum_erase_add _ _ hjd,
      ← sum_erase_add _ _ hjd, rest]
  simp only [L, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr logle)]

/-- The domination condition only concerns downward moves. Restoring
the smallest remaining weight preserves this same condition. -/
lemma sort_scores (S : ℕ → ℝ)
    (hs : ∀ d e, 1 ≤ d → d < e → e < n → n ≤ d+e → S e ≤ S d)
    (D : Finset ℕ) (hd : ∀ i ∈ D, 1 ≤ i ∧ i < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (D : Set ℕ) (D : Set ℕ))
    (h : ∀ i ∈ D, min i (n-i) ≤ t i) :
    0 ≤ ∑ i ∈ D, S i * (Real.log (t i) - Real.log i) := by
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with hem | ne
    · simp [hem]
    let d := D.min' ne
    have dd : d ∈ D := min'_mem D ne
    have le (i : ℕ) (hi : i ∈ D) : d ≤ i := min'_le D i hi
    have hdd := hd d dd
    have dmin : d ≤ t d := le _ (ht.mapsTo dd)
    obtain ⟨j,hj,hjd⟩ := ht.surjOn (show d ∈ (D : Set ℕ) from dd)
    have hje := h j hj
    have lj := le j hj
    have hdis : d < j → n ≤ d+j := by omega
    let u := t ∘ Equiv.swap d j
    have ud : u d = d := by simpa [u] using hjd
    have ub : Set.BijOn u (D : Set ℕ) (D : Set ℕ) :=
      ht.comp (Equiv.bijOn_swap dd hj)
    have u' : Set.BijOn u (↑(D.erase d) : Set ℕ) ↑(D.erase d) := by
      simpa only [coe_erase,ud] using ub.sdiff_singleton dd
    have bound : ∀ i ∈ D.erase d, min i (n-i) ≤ u i := by
      intro i hi
      obtain ⟨id,im⟩ := mem_erase.mp hi
      by_cases ji : i = j
      · subst i
        simp only [u,Function.comp_apply, Equiv.swap_apply_right]
        omega
      · simp only [u,Function.comp_apply, Equiv.swap_apply_of_ne_of_ne id ji]
        exact h i im
    have low := ih (D.erase d) (erase_ssubset dd)
      (fun i hi => hd i (mem_erase.mp hi).2) u u' bound
    have zero : 0 ≤ ∑ i ∈ D, S i * (Real.log (u i) - Real.log i) := by
      rw [← sum_erase_add _ _ dd, ud, sub_self, mul_zero, add_zero]
      exact low
    rcases lj.eq_or_lt with rfl | lt
    · simpa [u] using zero
    · exact zero.trans (swap_cost D S t d j dd hj lt
        (hs d j hdd.1 lt (hd j hj).2 (hdis lt)) hjd hdd.1 dmin)

lemma toeplitz_positive {t : ℕ → ℕ} (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (i j : Fin n) : (0:ℝ) < (toep n t i j : ℝ) := by
  apply Nat.cast_pos.mpr
  by_cases ij : i = j
  · simp [toep,ij]
  simp only [toep,Matrix.of_apply,if_neg ij]
  exact (ht.mapsTo (show Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) by
    simp only [Set.mem_Icc, Nat.dist]; omega)).1

-- The marked-product comparison adapts @sunidhiashtekar's logarithmic
-- bound for a zero diagonal to a fixed unit diagonal.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a085807.R2.H1.R1.lean#L45-L91 (via LTS Wiki)
lemma unit_log (A B : Fin n → ℝ) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i) :
    (∏ i, A i) * (∑ i, (Real.log (B i) - Real.log (A i))) ≤
      (∏ i, B i) - (∏ i, A i) := by
  have ap : 0 < ∏ i, A i := prod_pos fun i _ => ha i
  have bp : 0 < ∏ i, B i := prod_pos fun i _ => hb i
  rw [sum_sub_distrib, ← Real.log_prod (fun i _ => (hb i).ne'),
      ← Real.log_prod (fun i _ => (ha i).ne'), ← Real.log_div bp.ne' ap.ne']
  calc
    _ ≤ (∏ i, A i) * ((∏ i, B i)/(∏ i, A i) - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos bp ap)) ap.le
    _ = _ := by field_simp

lemma distance_log (t : ℕ → ℕ) (i j : Fin n) :
    (∑ d ∈ Icc 1 (n-1), if Nat.dist i.val j.val = d then
      Real.log (t d) - Real.log d else 0) =
    Real.log (toep n t i j) - Real.log (toep n id i j) := by
  rw [sum_ite_eq]
  by_cases eq : i = j
  · simp [toep,eq]
  · have h : Nat.dist i.val j.val ∈ Icc 1 (n-1) := by
      simp only [mem_Icc,Nat.dist]; omega
    simp [h,toep,eq]

lemma natural_total (n : ℕ) (t : ℕ → ℕ) :
    ((toep n t).permanent : ℝ) =
    ∑ σ : Equiv.Perm (Fin n), ∏ k, (toep n t k (σ k) : ℝ) := by
  have eq (i j : Fin n) : toep n t i j = toep n t j i := by
    simp only [toep,Matrix.of_apply,eq_comm (a := i), Nat.dist_comm i.val j.val]
  simp only [Matrix.permanent, Nat.cast_sum,Nat.cast_prod]
  exact sum_congr rfl fun σ _ => prod_congr rfl fun i _ => congrArg Nat.cast (eq (σ i) i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a085807.R2.H1.R1.lean#L45-L91 (via LTS Wiki)
lemma unit_score_bound (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = u then
        ∏ k, (toep n id k (σ k) : ℝ) else 0
    (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d)) ≤
      ((toep n t).permanent : ℝ) - a n := by
  dsimp only
  rw [a,natural_total,natural_total,← sum_sub_distrib]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro σ _
  rw [sum_comm]
  have bound := unit_log (fun i => (toep n id i (σ i) : ℝ))
    (fun i => (toep n t i (σ i) : ℝ))
    (fun i => toeplitz_positive (Set.bijOn_id _) i (σ i))
    (fun i => toeplitz_positive ht i (σ i))
  refine le_trans (le_of_eq ?_) bound
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← distance_log t i (σ i), mul_sum]
  simp only [mul_ite,mul_zero]

theorem complementary_log (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (hs : ∀ i, 1 ≤ i → i < n → min i (n-i) ≤ t i) :
    let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = u then
        ∏ k, (toep n id k (σ k) : ℝ) else 0
    0 ≤ ∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d) := by
  intro S
  refine sort_scores (n := n) S (fun d e => complementary_scores d e)
    (Icc 1 (n-1)) ?_ t (by rwa [coe_Icc]) ?_
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro i hi; rw [mem_Icc] at hi; exact hs i hi.1 (by omega)

/-- Spezia's inequality for every permissible assignment that stays
above the smaller of a distance and its complement. -/
theorem complementary_minimum (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (hs : ∀ i, 1 ≤ i → i < n → min i (n-i) ≤ t i) :
    a n ≤ (toep n t).permanent := by
  exact_mod_cast sub_nonneg.mp ((complementary_log t ht hs).trans (unit_score_bound t ht))

/-- Reduce the total shortfall on distances at or before the midpoint.
Only assignments with negative logarithmic score need a descent. -/
def H1 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℕ), Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = u then
        ∏ k, (toep n id k (σ k) : ℝ) else 0
    let q := fun f : ℕ → ℕ => ∑ i ∈ Icc 1 (n/2), (i - f i)
    (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d)) < 0 →
    0 < q t →
    ∃ u : ℕ → ℕ, Set.BijOn u (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) ∧
      q u < q t ∧ (toep n u).permanent ≤ (toep n t).permanent

/-- After all short distances have been covered, reduce the shortfall
from the complementary distances while preserving that coverage. -/
def H2 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℕ), Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if Nat.dist i.val (σ i).val = u then
        ∏ k, (toep n id k (σ k) : ℝ) else 0
    let q := fun f : ℕ → ℕ => ∑ i ∈ Icc 1 (n/2), (i - f i)
    let r := fun f : ℕ → ℕ => ∑ i ∈ Icc (n/2+1) (n-1), (n - i - f i)
    (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d)) < 0 →
    q t = 0 → 0 < r t →
    ∃ u : ℕ → ℕ, Set.BijOn u (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) ∧
      q u = 0 ∧ r u < r t ∧ (toep n u).permanent ≤ (toep n t).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374140.main := by
  intro step₁ step₂ n
  let S := fun u : ℕ => ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if Nat.dist i.val (σ i).val = u then
      ∏ k, (toep n id k (σ k) : ℝ) else 0
  let q := fun f : ℕ → ℕ => ∑ i ∈ Icc 1 (n/2), (i - f i)
  let r := fun f : ℕ → ℕ => ∑ i ∈ Icc (n/2+1) (n-1), (n - i - f i)
  have enough (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
      (hs : 0 ≤ (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d))) :
      a n ≤ (toep n t).permanent := by
    exact_mod_cast sub_nonneg.mp (hs.trans (unit_score_bound t ht))
  have long (k : ℕ) : ∀ t : ℕ → ℕ, Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
      q t = 0 → r t = k → a n ≤ (toep n t).permanent := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hz hk
      by_cases ok : 0 ≤ (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d))
      · exact enough t ht ok
      have pos : 0 < r t := by
        by_contra! hle
        apply ok
        apply complementary_log t ht
        intro i hi hin
        by_cases sh : i ≤ n/2
        · have hb : i - t i ≤ q t := single_le_sum (f := fun j => j - t j)
            (fun _ _ => Nat.zero_le _) (show i ∈ Icc 1 (n/2) by rw [mem_Icc]; omega)
          omega
        · have hb : n - i - t i ≤ r t := single_le_sum (f := fun j => n - j - t j)
            (fun _ _ => Nat.zero_le _) (show i ∈ Icc (n/2+1) (n-1) by rw [mem_Icc]; omega)
          omega
      obtain ⟨u,hu,hu0,hlt,hle⟩ := step₂ n t ht (lt_of_not_ge ok) hz pos
      exact (ih (r u) (hlt.trans_eq hk) u hu hu0 rfl).trans hle
  have short (k : ℕ) : ∀ t : ℕ → ℕ, Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
      q t = k → a n ≤ (toep n t).permanent := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk
      by_cases ok : 0 ≤ (∑ d ∈ Icc 1 (n-1), S d * (Real.log (t d) - Real.log d))
      · exact enough t ht ok
      rcases (Nat.zero_le (q t)).eq_or_lt with hz | pos
      · exact long (r t) t ht hz.symm rfl
      obtain ⟨u,hu,hlt,hle⟩ := step₁ n t ht (lt_of_not_ge ok) pos
      exact (ih (q u) (hlt.trans_eq hk) u hu rfl).trans hle
  intro t ht
  exact short (q t) t ht rfl

end OMA.R_oeis_a374140_R3
