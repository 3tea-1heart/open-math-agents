import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.H2.R1 of step minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.H2
-- Credit: @minimumnz

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1

open Finset

/- Contract one supported matching. Either a nontrivial alternating cycle
remains or the matching is unique. In the latter case negate the off-diagonal
entries and apply H1. With U and V the potentials obtained by pushing the two
deficit vectors through the minor table, failure on every matched cell
would give a cut {j | T < U j} whose weighted net flux exceeds its entire
supply. The threshold K in diagonal_witness keeps the proof integral. -/

/-- A matching with acyclic contracted support. The matrix of first minors
scaled by the matching weight is an inverse to the signed transpose.
This identity needs no line sums or expansion assumption. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n),
  x ≠ v → h ≠ i → ∀ p : Equiv.Perm (Fin n), p h = x → p i = v →
  let s := (univ.erase h).erase i
  (∀ j ∈ s, 0 < D j (p j)) →
  (∀ X ⊆ s, X.Nonempty → ∃ j ∈ X, ∀ k ∈ X, k ≠ j → D j (p k) = 0) →
  let P := ∏ j ∈ s, (D j (p j) : ℤ)
  let F (j k : Fin n) := ((∑ q : Equiv.Perm (Fin n),
    if q x = h ∧ q (p k) = j ∧ q v = i then
      ∏ b ∈ ((univ.erase x).erase (p k)).erase v, D (q b) b else 0 : ℕ) : ℤ)
  (∀ j ∈ s, D j (p j) * F j j = P) ∧
  ∀ j ∈ s, ∀ k ∈ s, 2 * D j (p j) * F j k -
    (∑ t ∈ s, D t (p j) * F t k) = if j = k then P else 0

/-- Only the alternating-cycle case remains. The closed nonempty set
in the contracted support contains a directed cycle. Its edges let
one flip the given matching to a distinct supported matching. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    (∀ X Y : Finset (Fin n), X.Nonempty → h ∉ X → i ∉ X → x ∉ Y → v ∉ Y →
      (∑ j ∈ X, r j) ≤ 1 →
      (∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) → X.card < Y.card) →
    (∀ Y X : Finset (Fin n), Y.Nonempty → x ∉ Y → v ∉ Y → h ∉ X → i ∉ X →
      (∑ y ∈ Y, c y) ≤ 1 →
      (∀ y ∈ Y, ∀ j, 0 < D j y → j ∈ X) → Y.card < X.card) →
    (∃ p : Equiv.Perm (Fin n), p h = x ∧ p i = v ∧
      (∀ j, j ≠ h → j ≠ i → 0 < D j (p j)) ∧
      ∃ X ⊆ (univ.erase h).erase i, X.Nonempty ∧
        ∀ j ∈ X, ∃ k ∈ X, k ≠ j ∧ 0 < D j (p k)) →
    ∃ j y, 0 < D j y ∧
      0 ≤ Matrix.permanent (Matrix.of fun a b =>
        if b = v then (if a = i then (1 : ℤ) else 0)
        else if b = x then (r a : ℤ) - (if a = j then 1 else 0)
        else if a = h then (c b : ℤ) - (if b = y then 1 else 0)
        else (D a b : ℤ))


namespace PermanentFlow

set_option maxHeartbeats 1400000 in
/-- For a regular matrix with balanced sources and sinks, two nonnegative
potentials satisfying local conservation and a pointwise throughput bound
have a common diagonal witness. Neither triangularity nor a permanent is
needed by this lemma. -/
theorem diagonal_witness {ι : Type*} (s : Finset ι) (D : ι → ι → ℤ)
    (r c U V : ι → ℤ) (d P T : ℤ) (hd : 0 < d) (hp : 0 < P) (ht : 0 ≤ T)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (ha : ∀ i ∈ s, D i i ≤ d)
    (hflow : ∀ i ∈ s, (∑ j ∈ s, D i j) - (∑ j ∈ s, D j i) = c i - r i)
    (hdef : ∀ i ∈ s, 0 ≤ r i ∧ 0 ≤ c i)
    (hpot : ∀ i ∈ s, 0 ≤ U i ∧ 0 ≤ V i)
    (hc : ∑ i ∈ s, c i = d)
    (hrU : ∑ i ∈ s, r i * U i = T)
    (hcV : ∑ i ∈ s, c i * V i = T)
    (hloc : ∀ i ∈ s, (∑ j ∈ s, D i j * U i * V j) -
        (∑ j ∈ s, D j i * U j * V i) = P * (c i * V i - r i * U i))
    (hcap : ∀ i ∈ s, D i i * U i * V i ≤ P * T) :
    ∃ i ∈ s, D i i * (U i + V i) ≤ D i i * T + P := by
  classical
  by_contra! hbad
  have split (i : ι) (hi : i ∈ s) :
      (T < U i ∧ V i ≤ T ∧ P < d * U i) ∨ (U i ≤ T ∧ T < V i) := by
    have pos : 0 < D i i := by
      by_contra! hh
      have he := le_antisymm hh (hn i hi i hi)
      have hb := hbad i hi
      rw [he] at hb
      simp only [zero_mul, zero_add] at hb
      exact (not_lt_of_ge hp.le) hb
    have hb := hbad i hi
    by_cases hu : T < U i
    · have hv : V i ≤ T := by
        by_contra! h
        have hmul := mul_pos (mul_pos pos (sub_pos.mpr hu)) (sub_pos.mpr h)
        nlinarith only [hmul, hcap i hi, mul_le_mul_of_nonneg_right hb.le ht]
      exact Or.inl ⟨hu, hv, by
        nlinarith only [hb, mul_le_mul_of_nonneg_left hv pos.le,
          mul_le_mul_of_nonneg_right (ha i hi) (hpot i hi).1]⟩
    · have hu' := le_of_not_gt hu
      refine Or.inr ⟨hu', ?_⟩
      by_contra! hv
      have hmul := mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr hu')) (sub_nonneg.mpr hv)
      rcases ht.eq_or_lt with h | h
      · have := (hpot i hi).1
        have := (hpot i hi).2
        have zu : U i = 0 := by omega
        have zv : V i = 0 := by omega
        rw [← h, zu, zv] at hb
        simp only [zero_add, mul_zero] at hb
        omega
      · nlinarith only [hmul, hcap i hi, mul_lt_mul_of_pos_right hb h]
  let A := s.filter fun i => T < U i
  have haS : A ⊆ s := filter_subset _ _
  have left (i : ι) (hi : i ∈ A) : T < U i ∧ V i ≤ T ∧ P < d * U i := by
    have hi' := mem_filter.mp hi
    exact (split i hi'.1).resolve_right fun h => not_lt_of_ge h.1 hi'.2
  have right (i : ι) (hi : i ∈ s) (hnA : i ∉ A) : U i ≤ T ∧ T < V i :=
    (split i hi).resolve_left fun h => hnA (mem_filter.mpr ⟨hi, h.1⟩)
  have hr0 (i : ι) (hi : i ∈ A) : r i = 0 := by
    have h := haS hi
    have hb : r i * U i ≤ T := hrU ▸ single_le_sum
      (f := fun j => r j * U j) (fun j hj => mul_nonneg (hdef j hj).1 (hpot j hj).1) h
    by_contra hh
    have h1 : 1 ≤ r i := by have := (hdef i h).1; omega
    have hm := mul_le_mul_of_nonneg_right h1 (hpot i h).1
    have := (left i hi).1
    linarith
  have hc0 (i : ι) (hi : i ∈ s) (hnA : i ∉ A) : c i = 0 := by
    have hb : c i * V i ≤ T := hcV ▸ single_le_sum
      (f := fun j => c j * V j) (fun j hj => mul_nonneg (hdef j hj).2 (hpot j hj).2) hi
    by_contra hh
    have h1 : 1 ≤ c i := by have := (hdef i hi).2; omega
    have hm := mul_le_mul_of_nonneg_right h1 (hpot i hi).2
    have := (right i hi hnA).2
    linarith
  have hAc : ∑ i ∈ A, c i = d := (sum_subset haS hc0).trans hc
  have hAV : ∑ i ∈ A, c i * V i = T :=
    (sum_subset haS (fun i hi hnA => by rw [hc0 i hi hnA, zero_mul])).trans hcV
  let K := max P (d * T)
  let f := fun i j => d * (D i j * U i * V j) - (K * T + 1) * D i j
  have hcut (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ s) (ho : j ∉ A) :
      f j i ≤ f i j := by
    obtain ⟨u, v, b⟩ := left i hi
    obtain ⟨u', v'⟩ := right j hj ho
    have hK : K < d * U i := max_lt b (mul_lt_mul_of_pos_left u hd)
    have hKL : d * T ≤ K := le_max_right _ _
    have hH : K * T + 1 ≤ d * U i * V j := by
      have hT := mul_le_mul_of_nonneg_right hK.le ht
      have hu := mul_lt_mul_of_pos_left v' (mul_pos hd (ht.trans_lt u))
      omega
    have hL : d * U j * V i ≤ K * T + 1 := by
      have hT := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left u' hd.le).trans hKL) ht
      have hV := mul_le_mul_of_nonneg_left v (mul_nonneg hd.le (hpot j hj).1)
      omega
    unfold f
    nlinarith only [mul_le_mul_of_nonneg_left hH (hn i (haS hi) j hj),
      mul_le_mul_of_nonneg_left hL (hn j hj i (haS hi))]
  have hsum : (∑ i ∈ A, ∑ j ∈ s, f j i) ≤ ∑ i ∈ A, ∑ j ∈ s, f i j := by
    calc
      (∑ i ∈ A, ∑ j ∈ s, f j i) =
          (∑ i ∈ A, ∑ j ∈ s \ A, f j i) + ∑ i ∈ A, ∑ j ∈ A, f j i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => (sum_sdiff haS).symm
      _ ≤ (∑ i ∈ A, ∑ j ∈ s \ A, f i j) + ∑ i ∈ A, ∑ j ∈ A, f i j := by
        apply add_le_add
        · exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
            hcut i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
        · exact le_of_eq sum_comm
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_sdiff haS
  have he (i : ι) (hi : i ∈ A) : (∑ j ∈ s, f i j) - (∑ j ∈ s, f j i) =
      (d * P) * (c i * V i) - (K * T + 1) * c i := by
    simp only [f, sum_sub_distrib, ← mul_sum]
    have h₁ := hloc i (haS hi)
    have h₂ := hflow i (haS hi)
    rw [hr0 i hi] at h₁ h₂
    linear_combination d * h₁ - (K * T + 1) * h₂
  have hh := sub_nonneg.mpr hsum
  rw [← sum_sub_distrib, sum_congr rfl he, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hAc, hAV] at hh
  have := mul_le_mul_of_nonneg_right (show P ≤ K from le_max_left _ _) ht
  have hk : (d * P) * T < (K * T + 1) * d := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right this hd.le]
  exact (not_lt_of_ge (sub_nonneg.mp hh)) hk

/-- A nonnegative integer matrix with row-sum target k, column sums at
most k and total row shortfall below k supports a permutation. -/
theorem deficient_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ι → ℕ) (r : ι → ℕ) (k : ℕ) (hr : ∑ i, r i < k)
    (hrow : ∀ i, (∑ j, D i j) + r i = k)
    (hcol : ∀ j, ∑ i, D i j ≤ k) :
    ∃ p : Equiv.Perm ι, ∀ i, 0 < D i (p i) := by
  let t (i : ι) := univ.filter fun j => 0 < D i j
  have hall (s : Finset ι) : s.card ≤ (s.biUnion t).card := by
    let u := s.biUnion t
    have hs : (∑ i ∈ s, ∑ j ∈ u, D i j) + ∑ i ∈ s, r i = s.card * k := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i ∈ s, k := by
          refine sum_congr rfl fun i hi => ?_
          have h : ∑ j ∈ u, D i j = ∑ j, D i j :=
            sum_subset (subset_univ _) fun j _ hj =>
              Nat.eq_zero_of_not_pos fun hp => hj (mem_biUnion.mpr
                ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
          rw [h, hrow]
        _ = _ := by simp
    have hb : (∑ i ∈ s, ∑ j ∈ u, D i j) ≤ u.card * k := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ u, k :=
          sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ s)).trans (hcol j)
        _ = _ := by simp
    have hh : (∑ i ∈ s, r i) < k :=
      lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ s)) hr
    change s.card ≤ u.card
    by_contra! h
    have h' := Nat.mul_le_mul_right k h
    rw [Nat.succ_mul] at h'
    omega
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (ht i)).2⟩

/-- Add two fixed edges of weight d+1 to the empty rows and columns.
Deleting them again leaves a supported bijection on the active indices. -/
theorem match_two {n d : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (r c : Fin n → ℕ) (hxv : x ≠ v) (hhi : h ≠ i)
    (hr : ∑ t, r t = d)
    (hrow : ∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1)
    (hcol : ∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1) :
    ∃ p : Equiv.Perm (Fin n), p h = x ∧ p i = v ∧
      ∀ j, j ≠ h → j ≠ i → 0 < D j (p j) := by
  let A := fun j y => D j y +
    (if j = h then (if y = x then d+1 else 0) else 0) +
    (if j = i then (if y = v then d+1 else 0) else 0)
  have hA (j) : (∑ y, A j y) + r j = d+1 := by
    simp only [A, sum_add_distrib]
    have hj := hrow j
    by_cases h₁ : j = h
    · subst j; rw [if_pos (Or.inl rfl)] at hj; simp [hhi]; omega
    by_cases h₂ : j = i
    · subst j; rw [if_pos (Or.inr rfl)] at hj; simp [hhi.symm]; omega
    simpa [h₁,h₂] using hj
  have hB (y) : ∑ j, A j y ≤ d+1 := by
    simp only [A, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have hy := hcol y
    by_cases h₁ : y = x
    · subst y; rw [if_pos (Or.inl rfl)] at hy; simp only [if_true, if_neg hxv]; omega
    by_cases h₂ : y = v
    · subst y; rw [if_pos (Or.inr rfl)] at hy; simp only [if_true, if_neg hxv.symm]; omega
    simp [h₁,h₂] at hy ⊢
    omega
  obtain ⟨p,hp⟩ := deficient_matching A r (d+1) (by omega) hA hB
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra hh
    have hb := hp h
    have he := single_le_sum (f := D h) (fun j _ => Nat.zero_le _) (mem_univ (p h))
    have hq := hrow h
    rw [if_pos (Or.inl rfl)] at hq
    simp [A,hh,hhi] at hb
    omega
  · by_contra hh
    have hb := hp i
    have he := single_le_sum (f := D i) (fun j _ => Nat.zero_le _) (mem_univ (p i))
    have hq := hrow i
    rw [if_pos (Or.inr rfl)] at hq
    simp [A,hh,hhi.symm] at hb
    omega
  · exact fun j hj hi => by simpa [A,hj,hi] using hp j

/-- A one-sided integer inverse up to a nonzero scalar works on both sides,
including when the matrix indices form just a finite subset of a larger type. -/
theorem flip_inverse {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (D F : ι → ι → ℤ) (P : ℤ) (hp : 0 < P)
    (hf : ∀ i ∈ s, ∀ j ∈ s,
      2 * D i i * F i j - (∑ t ∈ s, D t i * F t j) = if i=j then P else 0) :
    ∀ i ∈ s, ∀ j ∈ s,
      2 * D i i * F j i - (∑ t ∈ s, D i t * F j t) = if i=j then P else 0 := by
  let B : Matrix ↥s ↥s ℚ := Matrix.of fun i j =>
    (if i = j then 2 * (D i i : ℚ) else 0) - (D j i : ℚ)
  let G : Matrix ↥s ↥s ℚ := Matrix.of fun i j => (F i j : ℚ) / P
  have hP : (P : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
  have h₁ : B * G = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [B, G, Matrix.of_apply, ← mul_div_assoc, ← sum_div, sub_mul, ite_mul,
      zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    apply (div_eq_iff hP).mpr
    rw [Finset.sum_coe_sort s (fun t => (D t i : ℚ) * F t j)]
    have H := hf i i.property j j.property
    simp only [ite_mul, one_mul, zero_mul, Subtype.ext_iff]
    exact_mod_cast H
  have h₂ : G * B = 1 := mul_eq_one_comm.mp h₁
  intro i hi j hj
  have h := congrFun (congrFun h₂ (⟨j,hj⟩ : ↥s)) (⟨i,hi⟩ : ↥s)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [B, G, Matrix.of_apply, div_mul_eq_mul_div, ← sum_div, mul_sub, mul_ite,
    mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at h
  rw [← sub_div] at h
  replace h := (div_eq_iff hP).mp h
  rw [Finset.sum_coe_sort s (fun t => (F j t : ℚ) * D i t), ite_mul, one_mul,
    zero_mul] at h
  simp only [Subtype.ext_iff, eq_comm (a := j)] at h
  simp_rw [mul_comm (F j _ : ℚ)] at h
  exact_mod_cast h

/-- In acyclic support the part of a potential passing any fixed
vertex does not exceed the potential itself. -/
theorem dominates {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (D F : ι → ι → ℤ) (P : ℤ) (hp : 0 < P)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (ha : ∀ i ∈ s, 0 < D i i)
    (hdag : ∀ X ⊆ s, X.Nonempty → ∃ i ∈ X, ∀ j ∈ X, j ≠ i → D i j = 0)
    (hf : ∀ i ∈ s, ∀ j ∈ s,
      2 * D i i * F j i - (∑ t ∈ s, D i t * F j t) = if i=j then P else 0)
    (hdiag : ∀ i ∈ s, D i i * F i i = P)
    (r V : ι → ℤ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hv : ∀ i ∈ s, 2 * D i i * V i - (∑ t ∈ s, D i t * V t) = P * r i) :
    ∀ j ∈ s, ∀ i ∈ s, D j j * V j * F j i ≤ P * V i := by
  intro j hj
  let L (i : ι) := P * V i - D j j * V j * F j i
  suffices ∀ i ∈ s, 0 ≤ L i from fun i hi => sub_nonneg.mp (this i hi)
  by_contra! bad
  let X := s.filter fun i => L i < 0
  obtain ⟨t,ht,hlt⟩ := bad
  obtain ⟨i,hi,hout⟩ := hdag X (filter_subset _ _) ⟨t,mem_filter.mpr ⟨ht,hlt⟩⟩
  obtain ⟨his,hli⟩ := mem_filter.mp hi
  have hij : i ≠ j := by
    intro h
    subst i
    have hz : L j = 0 := by
      unfold L
      linear_combination -V j * hdiag j hj
    exact (ne_of_lt hli) hz
  have hs : 0 ≤ ∑ k ∈ s.erase i, D i k * L k := by
    refine sum_nonneg ?_
    intro k hk
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    by_cases h : L k < 0
    · rw [hout k (mem_filter.mpr ⟨hk,h⟩) hki, zero_mul]
    exact mul_nonneg (hn i his k hk) (le_of_not_gt h)
  have eq : 2 * D i i * L i - (∑ k ∈ s, D i k * L k) = P * (P * r i) := by
    have hf' := hf i his j hj
    rw [if_neg hij] at hf'
    have sm : (∑ k ∈ s, D i k * L k) =
        P * (∑ k ∈ s, D i k * V k) - D j j * V j * (∑ k ∈ s, D i k * F j k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by unfold L; ring
    rw [sm]
    unfold L
    linear_combination P * hv i his - (D j j * V j) * hf'
  rw [← add_sum_erase s _ his] at eq
  have hpos := mul_nonneg hp.le (mul_nonneg hp.le (hr i his))
  nlinarith only [eq, hs, hpos, mul_neg_of_pos_of_neg (ha i his) hli]

theorem act {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B F : ι → ι → ℤ) (P : ℤ)
    (hf : ∀ i ∈ s, ∀ j ∈ s,
      2 * B i i * F i j - (∑ t ∈ s, B i t * F t j) = if i=j then P else 0)
    (c : ι → ℤ) (i : ι) (hi : i ∈ s) :
    2 * B i i * (∑ j ∈ s, c j * F i j) -
      (∑ t ∈ s, B i t * ∑ j ∈ s, c j * F t j) = P * c i := by
  simp only [mul_sum]
  rw [sum_comm (f := fun t j => B i t * (c j * F t j)), ← sum_sub_distrib]
  calc
    _ = ∑ j ∈ s, c j * (2 * B i i * F i j - (∑ t ∈ s, B i t * F t j)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_sum]
      congr 1
      · ring
      exact sum_congr rfl fun t _ => by ring
    _ = ∑ j ∈ s, c j * (if i = j then P else 0) :=
      sum_congr rfl fun j hj => by rw [hf i hi j hj]
    _ = _ := by simp [mul_ite, hi, mul_comm]

set_option maxHeartbeats 1000000 in
/-- A certificate for the signed test using a one-sided inverse of the
triangular matrix with negated off-diagonal entries. -/
theorem acyclic {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (D F : ι → ι → ℤ) (P d : ℤ) (hd : 0 < d) (hp : 0 < P)
    (r c : ι → ℤ) (hdef : ∀ i ∈ s, 0 ≤ r i ∧ 0 ≤ c i)
    (hc : ∑ i ∈ s, c i = d)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ D i j)
    (ha : ∀ i ∈ s, 0 < D i i ∧ D i i ≤ d)
    (hflow : ∀ i ∈ s, (∑ j ∈ s, D i j) - (∑ j ∈ s, D j i) = c i - r i)
    (hdag : ∀ X ⊆ s, X.Nonempty → ∃ i ∈ X, ∀ j ∈ X, j ≠ i → D i j = 0)
    (hF : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ F i j)
    (hdiag : ∀ i ∈ s, D i i * F i i = P)
    (hf : ∀ i ∈ s, ∀ j ∈ s,
      2 * D i i * F i j - (∑ t ∈ s, D t i * F t j) = if i=j then P else 0) :
    ∃ i ∈ s, (∑ j ∈ s, c j * ∑ t ∈ s, r t * F t j) + F i i ≥
      (∑ j ∈ s, c j * F i j) + (∑ t ∈ s, r t * F t i) := by
  let U (i : ι) := ∑ j ∈ s, c j * F i j
  let V (j : ι) := ∑ i ∈ s, r i * F i j
  let T := ∑ j ∈ s, c j * V j
  have hrev := flip_inverse s D F P hp hf
  have hu : ∀ i ∈ s, 2 * D i i * U i - (∑ t ∈ s, D t i * U t) = P * c i :=
    act s (fun i j => D j i) F P hf c
  have hv : ∀ i ∈ s, 2 * D i i * V i - (∑ t ∈ s, D i t * V t) = P * r i :=
    act s D (fun i j => F j i) P hrev r
  have hpot : ∀ i ∈ s, 0 ≤ U i ∧ 0 ≤ V i := fun i hi =>
    ⟨sum_nonneg fun j hj => mul_nonneg (hdef j hj).2 (hF i hi j hj),
      sum_nonneg fun j hj => mul_nonneg (hdef j hj).1 (hF j hj i hi)⟩
  have ht : 0 ≤ T := sum_nonneg fun i hi => mul_nonneg (hdef i hi).2 (hpot i hi).2
  have hrU : ∑ i ∈ s, r i * U i = T := by
    simp only [U, T, V, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have loc (i) (hi : i ∈ s) : (∑ j ∈ s, D i j * U i * V j) -
      (∑ j ∈ s, D j i * U j * V i) = P * (c i * V i - r i * U i) := by
    have h : (∑ j ∈ s, D i j * U i * V j) = U i * ∑ j ∈ s, D i j * V j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h, ← sum_mul]
    linear_combination V i * hu i hi - U i * hv i hi
  have cap (i) (hi : i ∈ s) : D i i * U i * V i ≤ P * T := by
    have key := dominates s D F P hp hn (fun j hj => (ha j hj).1) hdag hrev hdiag
      r V (fun j hj => (hdef j hj).1) hv i hi
    change D i i * (∑ j ∈ s, c j * F i j) * V i ≤ P * ∑ j ∈ s, c j * V j
    rw [mul_sum s (fun j => c j * F i j) (D i i), sum_mul, mul_sum s (fun j => c j * V j) P]
    refine sum_le_sum fun j hj => ?_
    nlinarith only [mul_le_mul_of_nonneg_left (key j hj) (hdef j hj).2]
  obtain ⟨i,hi,h⟩ := diagonal_witness s D r c U V d P T hd hp ht hn
    (fun i hi => (ha i hi).2) hflow hdef hpot hc hrU rfl loc cap
  refine ⟨i,hi,?_⟩
  change U i + V i ≤ T + F i i
  exact le_of_mul_le_mul_left (by rw [mul_add (D i i) T, hdiag i hi]; exact h) (ha i hi).1

end PermanentFlow

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc437d955cd14d5fd7370fb598d2dd358c5e7a84/reductions/minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.lean#L123
-- Credit: @iKzN
-- The border and formula lemmas are from the parent reduction.
private theorem border {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (hx : x ≠ v) (hi : h ≠ i)
    (U V : Fin n → ℤ) (uh : U h = 0) (vx : V x = 0) (vv : V v = 0) :
    Matrix.permanent (Matrix.of fun a b =>
      if b = v then (if a = i then (1 : ℤ) else 0)
      else if b = x then U a else if a = h then V b else (D a b : ℤ)) =
    ∑ z, ∑ t, V z * U t *
      ((∑ p : Equiv.Perm (Fin n), if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0 : ℕ) : ℤ) := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b =>
    if b = v then (if a = i then (1 : ℤ) else 0)
    else if b = x then U a else if a = h then V b else (D a b : ℤ)
  let W (p : Equiv.Perm (Fin n)) (z : Fin n) :=
    ∏ b ∈ ((univ.erase x).erase z).erase v, (D (p b) b : ℤ)
  let T (p : Equiv.Perm (Fin n)) (z : Fin n) :=
    if p z = h ∧ p v = i then V z * U (p x) * W p z else 0
  have splitRow (p : Equiv.Perm (Fin n)) : (∏ b, B (p b) b) = ∑ z, T p z := by
    rw [sum_eq_single (p.symm h)]
    · let z := p.symm h
      have hz : p z = h := p.apply_symm_apply h
      change _ = T p z
      by_cases hv : p v = i
      · have zv : z ≠ v := fun e => hi (hz.symm.trans ((congrArg p e).trans hv))
        simp only [T, hz, hv, and_self, if_true]
        by_cases zx : z = x
        · rw [zx, vx, zero_mul, zero_mul]
          apply prod_eq_zero (mem_univ x)
          rw [zx] at hz
          simp [B, hx, hz, uh]
        rw [← mul_prod_erase _ _ (mem_univ x),
          ← mul_prod_erase _ _ (show z ∈ univ.erase x by simp [zx]),
          ← mul_prod_erase _ _ (show v ∈ (univ.erase x).erase z by simp [Ne.symm hx, Ne.symm zv])]
        have w : (∏ b ∈ ((univ.erase x).erase z).erase v, B (p b) b) = W p z := by
          apply prod_congr rfl
          intro b hb
          simp only [mem_erase, mem_univ, and_true] at hb
          have ne : p b ≠ h := fun e => hb.2.1 (p.injective (e.trans hz.symm))
          simp [B, hb.1, hb.2.2, ne]
        rw [w]
        simp only [B, Matrix.of_apply, hx, zv, zx, hz, hv, if_true, if_false, one_mul]
        ring
      · simp only [T, hv, and_false, if_false]
        apply prod_eq_zero (mem_univ v)
        simp [B, hv]
    · intro b _ hb
      have ne : p b ≠ h := fun e => hb ((p.eq_symm_apply).mpr e)
      simp [T, ne]
    · simp
  change B.permanent = _
  unfold Matrix.permanent
  simp_rw [splitRow]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases zv : z = v
  · subst z
    simp [T, vv]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_prod, Nat.cast_zero, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  let e := Equiv.mulRight (Equiv.swap x z)
  rw [← Equiv.sum_comp e (fun p => T p z)]
  apply sum_congr rfl
  intro p _
  have ep (b) : (e p) b = p (Equiv.swap x z b) := rfl
  have ew : W (e p) z = W p z := by
    apply prod_congr rfl
    intro b hb
    simp only [mem_erase, mem_univ, and_true] at hb
    rw [ep, Equiv.swap_apply_of_ne_of_ne hb.2.2 hb.2.1]
  rw [sum_eq_single (p z)]
  · simp only [T, ew, ep, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm zv), true_and]
    split <;> simp [W]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private theorem formula {n : ℕ} (r c : Fin n → ℕ) (j y : Fin n)
    (F : Fin n → Fin n → ℕ) :
    (∑ z, ∑ t, ((c z : ℤ) - (if z = y then 1 else 0)) *
      ((r t : ℤ) - (if t = j then 1 else 0)) * (F z t : ℤ)) =
    ((∑ z, c z * ∑ t, r t * F z t : ℕ) : ℤ) + (F y j : ℤ) -
      ((∑ t, r t * F y t : ℕ) : ℤ) - ((∑ z, c z * F z j : ℕ) : ℤ) := by
  simp only [Nat.cast_sum, Nat.cast_mul, mul_assoc]
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum]
  simp [mul_sub, sum_sub_distrib]
  ring

private theorem unpin {n : ℕ} (h i : Fin n)
    (f : Fin n → ℤ) (fh : f h = 0) (fi : f i = 0) :
    (∑ t ∈ (univ.erase h).erase i, f t) = ∑ t, f t := by
  refine sum_subset (subset_univ _) ?_
  intro j _ hj
  by_cases u : j = h
  · exact u.symm ▸ fh
  by_cases v : j = i
  · exact v.symm ▸ fi
  exact (hj (by simp [u,v])).elim

private theorem reindex {n : ℕ} (x v h i : Fin n) (p : Equiv.Perm (Fin n))
    (px : p h = x) (pv : p i = v)
    (f : Fin n → ℤ) (fx : f x = 0) (fv : f v = 0) :
    (∑ t ∈ (univ.erase h).erase i, f (p t)) = ∑ t, f t :=
  (unpin h i (fun j => f (p j)) (by rw [px,fx]) (by rw [pv,fv])).trans (Equiv.sum_comp p f)

private theorem room {n d : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (r : Fin n → ℕ)
    (x v h i : Fin n)
    (row : ∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d+1)
    (expand : ∀ X Y : Finset (Fin n), X.Nonempty → h ∉ X → i ∉ X → x ∉ Y → v ∉ Y →
      (∑ j ∈ X, r j) ≤ 1 →
      (∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) → X.card < Y.card)
    (j y : Fin n) (jh : j ≠ h) (ji : j ≠ i) (yx : y ≠ x) (yv : y ≠ v) :
    D j y ≤ d := by
  have e := row j
  rw [if_neg (not_or.mpr ⟨jh,ji⟩)] at e
  rw [← add_sum_erase univ _ (mem_univ y)] at e
  by_contra! hbad
  have adj (k) (hk : k ∈ ({j} : Finset (Fin n))) (w) (hw : 0 < D k w) :
      w ∈ ({y} : Finset (Fin n)) := by
    rw [mem_singleton] at hk ⊢
    subst k
    by_contra hwy
    have := single_le_sum (f := D j) (fun t _ => Nat.zero_le _)
      (show w ∈ univ.erase y by simp [hwy])
    omega
  have h := expand {j} {y} (singleton_nonempty _) (by simp [jh.symm]) (by simp [ji.symm])
    (by simp [yx.symm]) (by simp [yv.symm]) (by rw [sum_singleton]; omega) adj
  simp at h

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ n d hd hn D x v h i r c hxv hhi lines zeros expR expC
  obtain ⟨p,px,pv,support⟩ := PermanentFlow.match_two D x v h i r c hxv hhi
    lines.1 lines.2.2.1 lines.2.2.2
  let s := (univ.erase h).erase i
  by_cases dag : ∀ X ⊆ s, X.Nonempty → ∃ j ∈ X, ∀ k ∈ X, k ≠ j → D j (p k) = 0
  swap
  · push Not at dag
    obtain ⟨X,hs,he,hk⟩ := dag
    refine h₂ n d hd hn D x v h i r c hxv hhi lines zeros expR expC
      ⟨p,px,pv,support,X,hs,he,?_⟩
    intro j hj
    obtain ⟨k,hk,hne,hpos⟩ := hk j hj
    exact ⟨k,hk,hne,Nat.pos_of_ne_zero hpos⟩
  have active (j) (hj : j ∈ s) : j ≠ h ∧ j ≠ i ∧ p j ≠ x ∧ p j ≠ v := by
    obtain ⟨a,b⟩ := mem_erase.mp hj
    have g := (mem_erase.mp b).1
    exact ⟨g,a,fun z => g (p.injective (z.trans px.symm)),
      fun z => a (p.injective (z.trans pv.symm))⟩
  have occ (j) (hj : j ∈ s) := support j (active j hj).1 (active j hj).2.1
  let E (j k) := (D j (p k) : ℤ)
  let P := ∏ j ∈ s, E j j
  let G (z t) := ∑ q : Equiv.Perm (Fin n),
    if q x = h ∧ q z = t ∧ q v = i then
      ∏ b ∈ ((univ.erase x).erase z).erase v, D (q b) b else 0
  let F (j k) := (G (p k) j : ℤ)
  have hh := h₁ n D x v h i hxv hhi p px pv occ dag
  have rh := lines.2.2.1 h
  have ri := lines.2.2.1 i
  have cx := lines.2.2.2 x
  have cv := lines.2.2.2 v
  simp only [true_or, or_true, ite_true, Nat.add_eq_zero_iff] at rh ri cx cv
  have H (y) : D h y = 0 :=
    Nat.eq_zero_of_le_zero (rh.1 ▸ single_le_sum (f := D h)
      (fun _ _ => Nat.zero_le _) (mem_univ y))
  have I (y) : D i y = 0 :=
    Nat.eq_zero_of_le_zero (ri.1 ▸ single_le_sum (f := D i)
      (fun _ _ => Nat.zero_le _) (mem_univ y))
  have X (j) : D j x = 0 :=
    Nat.eq_zero_of_le_zero (cx.1 ▸ single_le_sum (f := fun t => D t x)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
  have V (j) : D j v = 0 :=
    Nat.eq_zero_of_le_zero (cv.1 ▸ single_le_sum (f := fun t => D t v)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hdiag (j) (hj : j ∈ s) : 0 < E j j ∧ E j j ≤ (d : ℤ) := by
    obtain ⟨jh,ji,yx,yv⟩ := active j hj
    unfold E
    exact ⟨by exact_mod_cast occ j hj,
      by exact_mod_cast room D r x v h i lines.2.2.1 expR j (p j) jh ji yx yv⟩
  have hP : 0 < P := prod_pos fun j hj => (hdiag j hj).1
  have cd : (∑ j ∈ s, (c (p j) : ℤ)) = (d : ℤ) := by
    rw [reindex x v h i p px pv (fun z => (c z : ℤ)) (by simp [cx.2]) (by simp [cv.2])]
    exact_mod_cast lines.2.1
  have line (j) (hj : j ∈ s) :
      (∑ k ∈ s, E j k) - (∑ k ∈ s, E k j) = (c (p j) : ℤ) - r j := by
    obtain ⟨jh,ji,yx,yv⟩ := active j hj
    have hr : (∑ y, D j y) + r j = d+1 := by
      simpa [jh,ji] using lines.2.2.1 j
    have hc : (∑ t, D t (p j)) + c (p j) = d+1 := by
      simpa [yx,yv] using lines.2.2.2 (p j)
    unfold E
    rw [reindex x v h i p px pv (fun y => (D j y : ℤ)) (by simp [X]) (by simp [V]),
      unpin h i (fun t => (D t (p j) : ℤ)) (by simp [H]) (by simp [I]),
      ← Nat.cast_sum, ← Nat.cast_sum]
    omega
  have dag' : ∀ Y ⊆ s, Y.Nonempty → ∃ j ∈ Y, ∀ k ∈ Y, k ≠ j → E j k = 0 := by
    intro Y hs he
    obtain ⟨j,hj,hk⟩ := dag Y hs he
    exact ⟨j,hj,fun k hky hne => by simp [E,hk k hky hne]⟩
  obtain ⟨j,hj,good⟩ := PermanentFlow.acyclic s E F P d (by omega) hP
    (fun t => r t) (fun k => c (p k)) (fun _ _ => ⟨by positivity,by positivity⟩)
    cd (fun _ _ _ _ => Int.natCast_nonneg _) hdiag line dag'
    (fun _ _ _ _ => Int.natCast_nonneg _) hh.1 hh.2
  refine ⟨j,p j,occ j hj,?_⟩
  obtain ⟨jh,ji,yx,yv⟩ := active j hj
  rw [border D x v h i hxv hhi (fun a => (r a : ℤ) - (if a = j then 1 else 0))
    (fun b => (c b : ℤ) - (if b = p j then 1 else 0))
    (by simp [rh.2, jh.symm]) (by simp [cx.2,yx.symm]) (by simp [cv.2,yv.symm])]
  change 0 ≤ ∑ z, ∑ t, ((c z : ℤ) - (if z = p j then 1 else 0)) *
      ((r t : ℤ) - (if t = j then 1 else 0)) * (G z t : ℤ)
  rw [formula]
  have R (z) : (∑ t ∈ s, (r t : ℤ) * G z t) = ((∑ t, r t * G z t : ℕ) : ℤ) := by
    rw [unpin h i (fun t => (r t : ℤ) * G z t) (by simp [rh.2]) (by simp [ri.2])]
    simp
  have C (f : Fin n → ℕ) :
      (∑ k ∈ s, (c (p k) : ℤ) * f (p k)) = ((∑ z, c z * f z : ℕ) : ℤ) := by
    rw [reindex x v h i p px pv (fun z => (c z : ℤ) * f z) (by simp [cx.2]) (by simp [cv.2])]
    simp
  unfold F at good
  simp_rw [R] at good
  rw [C (fun z => ∑ t, r t * G z t), C (fun z => G z j)] at good
  omega

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1

