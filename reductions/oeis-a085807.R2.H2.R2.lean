import OMAReductions.R_oeis_a085807_R2

-- Reduction of oeis-a085807.R2.H2
-- Credit: @qtyan0721 (AI assistance, OpenAI GPT-6)

namespace OMA.R_oeis_a085807_R2_H2_R2

open Finset OMA.S_oeis_a085807

/-!
Sweep from natural to assigned labels, changing one row at a time.
The resulting mixed cofactor sums G are generally not in decreasing
order. Even comparisons at individual oppositely moving pairs can fail.
Use lower level sets instead. A cut is automatic unless two labels cross
in opposite directions and the outgoing label exceeds the incoming one.
Only levels attained by an upward displacement below G 1 need testing.
-/

lemma relabel {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (w : ℕ → ℤ) :
    (∑ d ∈ Ico 1 n, w (f d)) = ∑ d ∈ Ico 1 n, w d := by
  apply sum_bij (fun d _ => f d)
  · exact fun _ hd => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hd))
  · exact fun _ hd _ he => hf.injOn (mem_Ico.mp hd) (mem_Ico.mp he)
  · intro e he
    obtain ⟨d, hd, rfl⟩ := hf.surjOn (mem_Ico.mp he)
    exact ⟨d, mem_Ico.mpr hd, rfl⟩
  · exact fun _ _ => rfl

/-- If the two sets of labels exchanged across a cut are separated in
the right order, subtract a common separator before reindexing. -/
lemma separated_cut {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (g : ℕ → ℤ) (t : ℤ)
    (sep : ¬ ∃ u ∈ Ico 1 n, ∃ v ∈ Ico 1 n,
      g u ≤ t ∧ t < g (f u) ∧ t < g v ∧ g (f v) ≤ t ∧ f v < f u) :
    (∑ d ∈ Ico 1 n, if g d ≤ t then (f d : ℤ) - d else 0) ≤ 0 := by
  let S := (Ico 1 n).filter (fun u => g u ≤ t ∧ t < g (f u))
  obtain ⟨m, ha, hb⟩ : ∃ m : ℕ,
      (∀ u ∈ Ico 1 n, g u ≤ t → t < g (f u) → f u ≤ m) ∧
      (∀ v ∈ Ico 1 n, t < g v → g (f v) ≤ t → m ≤ f v) := by
    by_cases h : S.Nonempty
    · obtain ⟨u, hu, hmax⟩ := exists_max_image S f h
      obtain ⟨hu', hu1, hu2⟩ := mem_filter.mp hu
      refine ⟨f u, fun x hx h1 h2 => hmax x (mem_filter.mpr ⟨hx, h1, h2⟩), ?_⟩
      intro v hv h1 h2
      exact le_of_not_gt (fun hlt => sep ⟨u, hu', v, hv, hu1, hu2, h1, h2, hlt⟩)
    · exact ⟨0, fun u hu h1 h2 => (h ⟨u, mem_filter.mpr ⟨hu, h1, h2⟩⟩).elim,
        fun v _ _ _ => Nat.zero_le (f v)⟩
  let w (d : ℕ) : ℤ := if g d ≤ t then (d : ℤ) - m else 0
  have eq : (∑ d ∈ Ico 1 n, (w (f d) - w d)) = 0 := by
    rw [sum_sub_distrib, relabel hf w, sub_self]
  apply le_trans _ eq.le
  apply sum_le_sum
  intro d hd
  dsimp only [w]
  by_cases hu : g d ≤ t
  · by_cases hv : g (f d) ≤ t
    · simp only [if_pos hu, if_pos hv]
      omega
    · have := ha d hd hu (lt_of_not_ge hv)
      simp only [if_neg hv, if_pos hu]
      omega
  · by_cases hv : g (f d) ≤ t
    · have := hb d hd (lt_of_not_ge hu) hv
      simp only [if_pos hv, if_neg hu]
      omega
    · simp [hu, hv]

/-- It suffices to inspect a cut at its last positive displacement. -/
lemma lower_cut {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    {g : ℕ → ℤ}
    (top : ∀ d ∈ Ico 1 n, f d < d → g d ≤ g 1)
    (cross : ∀ i ∈ Ico 1 n, i < f i → g i < g 1 →
      (∃ u ∈ Ico 1 n, ∃ v ∈ Ico 1 n,
        g u ≤ g i ∧ g i < g (f u) ∧ g i < g v ∧ g (f v) ≤ g i ∧ f v < f u) →
      (∑ d ∈ Ico 1 n, if g d ≤ g i then (f d : ℤ) - d else 0) ≤ 0)
    (t : ℤ) :
    (∑ d ∈ Ico 1 n, if g d ≤ t then (f d : ℤ) - d else 0) ≤ 0 := by
  by_cases ht : g 1 ≤ t
  · have hzero : (∑ d ∈ Ico 1 n, ((f d : ℤ) - d)) = 0 := by
      rw [sum_sub_distrib, relabel hf (fun x => (x : ℤ)), sub_self]
    apply le_trans _ hzero.le
    apply sum_le_sum
    intro d hd
    split
    · exact le_rfl
    · by_cases hfd : f d < d
      · have := top d hd hfd
        omega
      · omega
  let S := (Ico 1 n).filter (fun d => d < f d ∧ g d ≤ t)
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image S g hS
    obtain ⟨hi', hpos, hle⟩ := mem_filter.mp hi
    have hcut : (∑ d ∈ Ico 1 n, if g d ≤ g i then (f d : ℤ) - d else 0) ≤ 0 := by
      by_cases he : ∃ u ∈ Ico 1 n, ∃ v ∈ Ico 1 n,
          g u ≤ g i ∧ g i < g (f u) ∧ g i < g v ∧ g (f v) ≤ g i ∧ f v < f u
      · exact cross i hi' hpos (by omega) he
      · exact separated_cut hf g (g i) he
    apply le_trans _ hcut
    apply sum_le_sum
    intro d hd
    have aux : d < f d → g d ≤ t → g d ≤ g i :=
      fun h1 h2 => hmax d (mem_filter.mpr ⟨hd, h1, h2⟩)
    by_cases hp : d < f d
    · by_cases hdg : g d ≤ t
      · have := aux hp hdg
        split_ifs <;> omega
      · split_ifs <;> omega
    · split_ifs <;> omega
  · apply sum_nonpos
    intro d hd
    have aux : d < f d → g d ≤ t → False :=
      fun h1 h2 => hS ⟨d, mem_filter.mpr ⟨hd, h1, h2⟩⟩
    split
    · rename_i h
      have : f d ≤ d := le_of_not_gt (fun hp => aux hp h)
      omega
    · exact le_rfl

lemma count_above (B : ℕ) (z a : ℤ) (hz : 0 ≤ z) (hb : z.toNat ≤ B) :
    (∑ t ∈ range B, if z ≤ (t : ℤ) then 0 else a) = a * z := by
  have sub : range z.toNat ⊆ range B := range_mono hb
  rw [← sum_subset sub (by
    intro t ht h
    rw [mem_range] at h
    exact if_pos (by omega))]
  calc
    _ = ∑ _t ∈ range z.toNat, a := by
      apply sum_congr rfl
      intro t ht
      rw [mem_range] at ht
      exact if_neg (by omega)
    _ = a * z := by rw [sum_const, card_range, nsmul_eq_mul, Int.toNat_of_nonneg hz, mul_comm]

/-- A discrete layer sum, with no division and no strict ordering of tied prices. -/
lemma layer_bound (s : Finset ℕ) (w g : ℕ → ℤ)
    (hw : ∑ d ∈ s, w d = 0) (hg : ∀ d ∈ s, 0 ≤ g d)
    (hc : ∀ t : ℤ, (∑ d ∈ s, if g d ≤ t then w d else 0) ≤ 0) :
    0 ≤ ∑ d ∈ s, w d * g d := by
  let B := ∑ d ∈ s, (g d).toNat
  have sub (d : ℕ) (hd : d ∈ s) : (g d).toNat ≤ B :=
    single_le_sum (f := fun i => (g i).toNat) (fun _ _ => Nat.zero_le _) hd
  calc
    0 ≤ ∑ t ∈ range B, ∑ d ∈ s, if g d ≤ (t : ℤ) then 0 else w d := by
      apply sum_nonneg
      intro t _
      have eq : (∑ d ∈ s, if g d ≤ (t : ℤ) then 0 else w d) =
          (∑ d ∈ s, w d) - ∑ d ∈ s, if g d ≤ (t : ℤ) then w d else 0 := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro d _
        split <;> simp
      rw [eq, hw]
      exact sub_nonneg.mpr (hc t)
    _ = ∑ d ∈ s, w d * g d := by
      rw [sum_comm]
      exact sum_congr rfl (fun d hd => count_above B (g d) (w d) (hg d hd) (sub d hd))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a085807.R1.H1.R3.lean
-- The row product identity below is reused from PR #381410.
theorem sweep_product {n : ℕ} (a b : Fin n → ℤ) :
    (∏ i, a i) - (∏ i, b i) =
      ∑ i : Fin n, (a i - b i) *
        ∏ k ∈ univ.erase i, if k < i then a k else b k := by
  let h (t : ℕ) (k : Fin n) := if k.val < t then a k else b k
  let p (t : ℕ) := ∏ k, h t k
  have step (i : Fin n) :
      p (i.val+1) - p i.val = (a i - b i) *
        ∏ k ∈ univ.erase i, if k < i then a k else b k := by
    have same : (∏ k ∈ univ.erase i, h (i.val+1) k) = ∏ k ∈ univ.erase i, h i.val k := by
      apply prod_congr rfl
      intro k hk
      have ne := (mem_erase.mp hk).1
      have iff : k.val < i.val + 1 ↔ k.val < i.val := by omega
      simp only [h, iff]
    unfold p
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (h i.val) (mem_univ i),
      same, ← sub_mul]
    have h1 : h (i.val + 1) i = a i := if_pos (Nat.lt_succ_self _)
    have h0 : h i.val i = b i := if_neg (lt_irrefl _)
    rw [h1, h0]
    rfl
  have endpts : p n = ∏ k, a k := prod_congr rfl (fun i _ => if_pos i.isLt)
  have start : p 0 = ∏ k, b k := prod_congr rfl (fun i _ => if_neg (Nat.not_lt_zero _))
  simp_rw [← step]
  rw [Fin.sum_univ_eq_sum_range (fun t => p (t+1) - p t), sum_range_sub, endpts, start]

/-- Group the exact row expansion by unsigned distance. The diagonal
has zero displacement and need not be included in the band index set. -/
theorem exact_bands {n : ℕ} {f : ℕ → ℕ} (hz : f 0 = 0) :
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then
      (∏ k ∈ univ.erase i, if k < i then (f (D k (σ k)) : ℤ) else (D k (σ k) : ℤ))
    else 0
  matrixPerm (toeplitzMatrix n f) - a n =
    ∑ d ∈ Ico 1 n, ((f d : ℤ) - d) * G d := by
  intro D G
  dsimp only [a, matrixPerm, toeplitzMatrix, id_eq, G]
  rw [← sum_sub_distrib]
  simp_rw [sweep_product, mul_sum]
  rw [sum_comm (s := Ico 1 n)]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm (s := Ico 1 n)]
  apply sum_congr rfl
  intro i _
  let e := D i (σ i)
  let p := ∏ k ∈ univ.erase i, if k < i then (f (D k (σ k)) : ℤ) else (D k (σ k) : ℤ)
  change ((f e : ℤ) - e) * p =
    ∑ d ∈ Ico 1 n, ((f d : ℤ) - d) * (if e = d then p else 0)
  rw [sum_eq_single e]
  · simp
  · intro b _ hbe
    rw [if_neg (Ne.symm hbe), mul_zero]
  · intro he
    have he0 : e = 0 := by
      dsimp only [e, D] at he ⊢
      rw [mem_Ico] at he
      omega
    simp [he0, hz]

/-- The first band dominates the mixed prices of the downward moves.
No comparison to other upward moves is required. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 ≠ 1 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then
      (∏ k ∈ univ.erase i, if k < i then (f (D k (σ k)) : ℤ) else (D k (σ k) : ℤ))
    else 0
  ∀ d ∈ Ico 1 n, f d < d → G d ≤ G 1

/-- Net displacement only on exceptional lower level sets.
Both directions must cross the cut, with the larger label leaving it.
The weights in this inequality are integers of size less than n. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 ≠ 1 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then
      (∏ k ∈ univ.erase i, if k < i then (f (D k (σ k)) : ℤ) else (D k (σ k) : ℤ))
    else 0
  ∀ i ∈ Ico 1 n, i < f i → G i < G 1 →
    (∃ u ∈ Ico 1 n, ∃ v ∈ Ico 1 n,
      G u ≤ G i ∧ G i < G (f u) ∧ G i < G v ∧ G (f v) ≤ G i ∧ f v < f u) →
    (∑ d ∈ Ico 1 n, if G d ≤ G i then (f d : ℤ) - d else 0) ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2.H2 := by
  intro htop hcross n f hn hz hf hfirst _ _ _
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then
      (∏ k ∈ univ.erase i, if k < i then (f (D k (σ k)) : ℤ) else (D k (σ k) : ℤ))
    else 0
  have nonneg : ∀ d ∈ Ico 1 n, 0 ≤ G d := by
    intro d _
    apply sum_nonneg
    intro σ _
    apply sum_nonneg
    intro i _
    split
    · apply prod_nonneg
      intro k _
      split <;> exact Int.natCast_nonneg _
    · exact le_rfl
  have zero : (∑ d ∈ Ico 1 n, ((f d : ℤ) - d)) = 0 := by
    rw [sum_sub_distrib, relabel hf (fun x => (x : ℤ)), sub_self]
  apply sub_nonneg.mp
  have eq : matrixPerm (toeplitzMatrix n f) - a n =
      ∑ d ∈ Ico 1 n, ((f d : ℤ) - d) * G d := exact_bands (n := n) hz
  rw [eq]
  exact layer_bound (Ico 1 n) (fun d => (f d : ℤ) - d) G zero nonneg
    (lower_cut hf (g := G) (htop n f hn hz hf hfirst) (hcross n f hn hz hf hfirst))

end OMA.R_oeis_a085807_R2_H2_R2
