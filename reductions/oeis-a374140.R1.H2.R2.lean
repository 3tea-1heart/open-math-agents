import OMAReductions.R_oeis_a374140_R1

-- Reduction oeis-a374140.R1.H2.R2 of step oeis-a374140.R1.H2
-- Credit: @flash631

namespace OMA.R_oeis_a374140_R1_H2_R2

open Finset OMA.S_oeis_a374140

/-- The scaled distance matrix has permanent within a fixed factor
of the van der Waerden lower bound. Only one distance ordering occurs here. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → ∀ y : Fin n → ℝ,
    (∀ i, 0 < y i) →
    (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp 12 * ((n.factorial : ℝ) / (n : ℝ)^n)

/-- When the displacement penalty is small, it covers any decrease
in the permanent after both matrices are scaled to row sums one. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
    ∀ (x y : Fin n → ℝ) (m : ℝ),
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1) →
    (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →
    (∀ i, m ≤ x i) → (∃ i, x i = m) →
    let cost := m^2 * ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2
    cost < 12 →
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp cost * (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent

open Finset OMA.S_oeis_a374140

namespace PTGrid

lemma compare_cost (A B : Finset ℕ) (w : ℕ → ℝ) (r : ℝ) (h : A.card = B.card)
    (hl : ∀ i ∈ A, w i ≤ r) (hr : ∀ i ∉ A, r ≤ w i) :
    ∑ i ∈ A, w i ≤ ∑ i ∈ B, w i := by
  have ha : A ⊆ A ∪ B := subset_union_left
  have hb : B ⊆ A ∪ B := subset_union_right
  have he : ((A ∪ B) \ B).card = ((A ∪ B) \ A).card := by
    rw [card_sdiff_of_subset hb, card_sdiff_of_subset ha, h]
  have hle : ∑ i ∈ (A ∪ B) \ B, w i ≤ ∑ i ∈ (A ∪ B) \ A, w i := by
    refine (sum_le_card_nsmul _ _ r ?_).trans ?_
    · intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact hl i ((mem_union.mp hi).resolve_right hn)
    · rw [he]
      exact card_nsmul_le_sum _ _ r fun i hi => hr i (mem_sdiff.mp hi).2
  linarith [sum_sdiff (f := w) ha, sum_sdiff (f := w) hb]

lemma codes {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    ∃ f : Fin n × Fin n → ℕ,
      (∀ p, toep n t p.1 p.2 = max 1 (Nat.dist (f p) n)) ∧
      (∀ p q, f p = f q → p.1.val + q.2.val = q.1.val + p.2.val) := by
  let d (k : ℕ) := if k = 0 then 0 else t k
  have hd (k : ℕ) (hk : k ≤ n-1) (h : k ≠ 0) : 1 ≤ d k ∧ d k ≤ n-1 := by
    rw [show d k = t k from if_neg h]
    exact ht.mapsTo (show k ∈ Set.Icc 1 (n-1) from ⟨by omega, hk⟩)
  have hdi (k l : ℕ) (hk : k ≤ n-1) (hl : l ≤ n-1) (e : d k = d l) : k = l := by
    have h0 : d 0 = 0 := rfl
    by_cases h : k = 0
    · by_contra hne
      have := hd l hl (by omega)
      rw [h, h0] at e
      omega
    by_cases h' : l = 0
    · have := hd k hk h
      rw [h', h0] at e
      omega
    exact ht.injOn ⟨by omega, hk⟩ ⟨by omega, hl⟩ (by simpa only [d, if_neg h, if_neg h'] using e)
  let D (p : Fin n × Fin n) := Nat.dist p.1.val p.2.val
  let f (p : Fin n × Fin n) := if p.1 < p.2 then n - d (D p) else n + d (D p)
  have hD (p) : D p ≤ n-1 := by simp only [D, Nat.dist]; omega
  have hz (p) : d (D p) = 0 ↔ p.1 = p.2 := by
    constructor
    · intro e
      have h := hdi (D p) 0 (hD p) (by omega) e
      simp only [D, Nat.dist] at h
      omega
    · intro e
      simp [D, e, Nat.dist, d]
  have hf (p) : Nat.dist (f p) n = d (D p) := by
    have h : d (D p) ≤ n := by
      by_cases h : D p = 0
      · simp [h, d]
      · have := hd _ (hD p) h
        omega
    simp only [f, Nat.dist]
    split <;> omega
  refine ⟨f, ?_, ?_⟩
  · intro p
    rw [hf]
    change (if p.1 = p.2 then 1 else t (D p)) = _
    by_cases h : p.1 = p.2
    · rw [if_pos h, (hz p).mpr h]
      rfl
    · have h' : D p ≠ 0 := by simp only [D, Nat.dist]; omega
      rw [if_neg h, max_eq_right (hd _ (hD p) h').1]
      exact (if_neg h').symm
  · intro p q e
    have ed : d (D p) = d (D q) := by rw [← hf, ← hf, e]
    have h := hdi _ _ (hD p) (hD q) ed
    simp only [D, Nat.dist] at h
    have hz' := hz p
    simp only [f, ← ed] at e
    split_ifs at e <;> omega

lemma chain_inj {n : ℕ} {X Y : Finset (Fin n)} {a b : Fin n}
    (ha : ∀ i ∈ X, a ≤ i) (hb : ∀ j ∈ Y, b ≤ j)
    {f : Fin n × Fin n → ℕ}
    (hf : ∀ p q, f p = f q → p.1.val + q.2.val = q.1.val + p.2.val) :
    Set.InjOn f ↑((X ×ˢ Y).filter (fun p => p.1 = a ∨ p.2 = b)) := by
  intro p hp q hq e
  obtain ⟨hp, hpa⟩ := mem_filter.mp hp
  obtain ⟨hq, hqa⟩ := mem_filter.mp hq
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hx', hy'⟩ := mem_product.mp hq
  have h := hf p q e
  have h1 := ha _ hx
  have h2 := hb _ hy
  have h3 := ha _ hx'
  have h4 := hb _ hy'
  exact Prod.ext (by omega) (by omega)

lemma chain_rest {n : ℕ} (X Y : Finset (Fin n)) (a b : Fin n) :
    (X ×ˢ Y).filter (fun p => ¬ (p.1 = a ∨ p.2 = b)) = X.erase a ×ˢ Y.erase b := by
  ext p
  simp only [mem_filter, mem_product, mem_erase, not_or]
  exact ⟨fun ⟨⟨h, k⟩, r, s⟩ => ⟨⟨r, h⟩, s, k⟩, fun ⟨⟨r, h⟩, s, k⟩ => ⟨⟨h, k⟩, r, s⟩⟩

lemma centered_min {n s m : ℕ} {U : Finset (Fin n)}
    (hs : n ≤ s) (hm : s + m ≤ 2 * n)
    (hu : ∀ i : Fin n, i ∈ U ↔ s ≤ 2 * i.val + m ∧ 2 * i.val < s + m)
    (hne : U.Nonempty) :
    ∃ a ∈ U, (∀ i ∈ U, a ≤ i) ∧ 2 * a.val + m ≤ s + 1 ∧
      ∀ i : Fin n, i ∈ U.erase a ↔
        s + 1 ≤ 2 * i.val + (m - 1) ∧ 2 * i.val < s + 1 + (m - 1) := by
  let a := U.min' hne
  have ha : a ∈ U := U.min'_mem hne
  have hmin : ∀ i ∈ U, a ≤ i := fun i hi => U.min'_le i hi
  have ha' := (hu a).mp ha
  have hlo : 2 * a.val + m ≤ s + 1 := by
    by_contra h
    let i : Fin n := ⟨a.val - 1, by omega⟩
    have hi : i.val = a.val - 1 := rfl
    have := hmin i ((hu i).mpr (by omega))
    omega
  refine ⟨a, ha, hmin, hlo, fun i => ?_⟩
  rw [mem_erase, hu]
  omega

lemma centered_codes {n s m k : ℕ} {U V : Finset (Fin n)} {a b : Fin n}
    (hm : s + m ≤ 2 * n) (hk : s + k ≤ 2 * n)
    (hu : ∀ i : Fin n, i ∈ U ↔ s ≤ 2 * i.val + m ∧ 2 * i.val < s + m)
    (hv : ∀ j : Fin n, j ∈ V ↔ s ≤ 2 * j.val + k ∧ 2 * j.val < s + k)
    (ha : a ∈ U) (hb : b ∈ V) (ha' : 2 * a.val + m ≤ s + 1)
    (hb' : 2 * b.val + k ≤ s + 1) (z : ℕ)
    (hz : Nat.dist z n < (m + k - 1) / 2) :
    z ∈ ((U ×ˢ V).filter (fun p => p.1 = a ∨ p.2 = b)).image
      (fun p => n + p.1.val - p.2.val) := by
  have h1 := (hu a).mp ha
  have h2 := (hv b).mp hb
  unfold Nat.dist at hz
  by_cases h : n + a.val ≤ z + b.val
  · let i : Fin n := ⟨z + b.val - n, by omega⟩
    have hi : i.val = z + b.val - n := rfl
    have hiu := (hu i).mpr (by omega)
    exact mem_image.mpr ⟨(i, b), mem_filter.mpr
      ⟨mem_product.mpr ⟨hiu, hb⟩, Or.inr rfl⟩, show n + i.val - b.val = z by omega⟩
  · let j : Fin n := ⟨n + a.val - z, by omega⟩
    have hj : j.val = n + a.val - z := rfl
    have hjv := (hv j).mpr (by omega)
    exact mem_image.mpr ⟨(a, j), mem_filter.mpr
      ⟨mem_product.mpr ⟨ha, hjv⟩, Or.inl rfl⟩, show n + a.val - j.val = z by omega⟩

lemma chain_count {n : ℕ} (X Y : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ X) (hb : b ∈ Y) :
    ((X ×ˢ Y).filter (fun p => p.1 = a ∨ p.2 = b)).card +
      (X.card - 1) * (Y.card - 1) = X.card * Y.card := by
  have h := card_filter_add_card_filter_not (s := X ×ˢ Y) (fun p => p.1 = a ∨ p.2 = b)
  rw [chain_rest, card_product, card_product, card_erase_of_mem ha, card_erase_of_mem hb] at h
  exact h

lemma chain_split {n : ℕ} (X Y : Finset (Fin n)) (a b : Fin n) (t : ℕ → ℕ) :
    (∑ i ∈ X, ∑ j ∈ Y, (toep n t i j : ℝ)) =
      (∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = a ∨ p.2 = b), (toep n t p.1 p.2 : ℝ)) +
      ∑ i ∈ X.erase a, ∑ j ∈ Y.erase b, (toep n t i j : ℝ) := by
  have h := sum_filter_add_sum_filter_not (X ×ˢ Y) (fun p => p.1 = a ∨ p.2 = b)
    (fun p => (toep n t p.1 p.2 : ℝ))
  rw [chain_rest, sum_product, sum_product] at h
  exact h.symm

lemma chain_compare {n s : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    {X Y U V : Finset (Fin n)} {x y a b : Fin n}
    (hm : s + X.card ≤ 2 * n) (hk : s + Y.card ≤ 2 * n)
    (hu : ∀ i : Fin n, i ∈ U ↔ s ≤ 2 * i.val + X.card ∧ 2 * i.val < s + X.card)
    (hv : ∀ j : Fin n, j ∈ V ↔ s ≤ 2 * j.val + Y.card ∧ 2 * j.val < s + Y.card)
    (hc : U.card = X.card) (hd : V.card = Y.card)
    (hx : x ∈ X) (hy : y ∈ Y) (ha : a ∈ U) (hb : b ∈ V)
    (hx' : ∀ i ∈ X, x ≤ i) (hy' : ∀ j ∈ Y, y ≤ j)
    (ha' : ∀ i ∈ U, a ≤ i) (hb' : ∀ j ∈ V, b ≤ j)
    (h1 : 2 * a.val + X.card ≤ s + 1) (h2 : 2 * b.val + Y.card ≤ s + 1) :
    (∑ p ∈ (U ×ˢ V).filter (fun p => p.1 = a ∨ p.2 = b), (toep n id p.1 p.2 : ℝ)) ≤
      ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = x ∨ p.2 = y), (toep n t p.1 p.2 : ℝ) := by
  let A := (U ×ˢ V).filter (fun p => p.1 = a ∨ p.2 = b)
  let B := (X ×ˢ Y).filter (fun p => p.1 = x ∨ p.2 = y)
  let g (p : Fin n × Fin n) := n + p.1.val - p.2.val
  obtain ⟨f, hf, he⟩ := codes t ht
  have hfi : Set.InjOn f ↑B := chain_inj hx' hy' he
  have hgi : Set.InjOn g ↑A := chain_inj ha' hb' (by
    intro p q h
    unfold g at h
    omega)
  have hc' : (A.image g).card = (B.image f).card := by
    rw [card_image_of_injOn hgi, card_image_of_injOn hfi]
    have h := chain_count U V ha hb
    rw [hc, hd] at h
    exact Nat.add_right_cancel (h.trans (chain_count X Y hx hy).symm)
  let w (z : ℕ) := (↑(max 1 (Nat.dist z n)) : ℝ)
  let r := (X.card + Y.card - 1) / 2
  have hcost : ∑ z ∈ A.image g, w z ≤ ∑ z ∈ B.image f, w z := by
    apply compare_cost _ _ _ (↑(max 1 r)) hc'
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hp).1
      have hi' := (hu _).mp hi
      have hj' := (hv _).mp hj
      unfold w r g Nat.dist
      apply Nat.cast_le.mpr
      omega
    · intro z hz
      have h : ¬ Nat.dist z n < r :=
        fun hl => hz (centered_codes hm hk hu hv ha hb h1 h2 z hl)
      unfold w
      apply Nat.cast_le.mpr
      omega
  have hg (p : Fin n × Fin n) : toep n id p.1 p.2 = max 1 (Nat.dist (g p) n) := by
    change (if p.1 = p.2 then 1 else Nat.dist p.1.val p.2.val) = _
    simp only [Nat.dist, g]
    split <;> omega
  rw [sum_image hgi, sum_image hfi] at hcost
  simp only [hg, hf]
  exact hcost

lemma grid_aux {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (X Y U V : Finset (Fin n)) (s : ℕ)
    (hs : n ≤ s) (hm : s + X.card ≤ 2 * n) (hk : s + Y.card ≤ 2 * n)
    (hu : ∀ i : Fin n, i ∈ U ↔ s ≤ 2 * i.val + X.card ∧ 2 * i.val < s + X.card)
    (hv : ∀ j : Fin n, j ∈ V ↔ s ≤ 2 * j.val + Y.card ∧ 2 * j.val < s + Y.card)
    (hc : U.card = X.card) (hd : V.card = Y.card) :
    (∑ i ∈ U, ∑ j ∈ V, (toep n id i j : ℝ)) ≤
      ∑ i ∈ X, ∑ j ∈ Y, (toep n t i j : ℝ) := by
  induction X using Finset.strongInductionOn generalizing Y U V s with
  | _ X ih =>
    by_cases hX : X.card = 0
    · simp [card_eq_zero.mp hX, card_eq_zero.mp (hc.trans hX)]
    by_cases hY : Y.card = 0
    · simp [card_eq_zero.mp hY, card_eq_zero.mp (hd.trans hY)]
    have hX' : X.Nonempty := card_pos.mp (by omega)
    have hY' : Y.Nonempty := card_pos.mp (by omega)
    let x := X.min' hX'
    let y := Y.min' hY'
    have hx : x ∈ X := X.min'_mem hX'
    have hy : y ∈ Y := Y.min'_mem hY'
    obtain ⟨a, ha, ha', h1, hu'⟩ := centered_min hs hm hu (card_pos.mp (by omega))
    obtain ⟨b, hb, hb', h2, hv'⟩ := centered_min hs hk hv (card_pos.mp (by omega))
    rw [chain_split U V a b id, chain_split X Y x y t]
    apply add_le_add
    · exact chain_compare t ht hm hk hu hv hc hd hx hy ha hb
        (fun i hi => X.min'_le i hi) (fun j hj => Y.min'_le j hj) ha' hb' h1 h2
    · refine ih _ (erase_ssubset hx) _ _ _ (s + 1) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [card_erase_of_mem hx]
        omega
      · rw [card_erase_of_mem hy]
        omega
      · rw [card_erase_of_mem hx]
        exact hu'
      · rw [card_erase_of_mem hy]
        exact hv'
      · rw [card_erase_of_mem hx, card_erase_of_mem ha, hc]
      · rw [card_erase_of_mem hy, card_erase_of_mem hb, hd]

theorem grid {n : ℕ} (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (X Y U V : Finset (Fin n))
    (hu : ∀ i : Fin n, i ∈ U ↔ n ≤ 2 * i.val + X.card ∧ 2 * i.val < n + X.card)
    (hv : ∀ j : Fin n, j ∈ V ↔ n ≤ 2 * j.val + Y.card ∧ 2 * j.val < n + Y.card)
    (hc : U.card = X.card) (hd : V.card = Y.card) :
    (∑ i ∈ U, ∑ j ∈ V, (toep n id i j : ℝ)) ≤
      ∑ i ∈ X, ∑ j ∈ Y, (toep n t i j : ℝ) := by
  have hX : X.card ≤ n := by simpa using card_le_univ X
  have hY : Y.card ≤ n := by simpa using card_le_univ Y
  exact grid_aux t ht X Y U V n le_rfl (by omega) (by omega) hu hv hc hd

end PTGrid

open Finset OMA.S_oeis_a374140

namespace PTTotal

lemma upper_sum {n : ℕ} (w : ℕ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then w (j.val - i.val) else 0) =
      ∑ d ∈ Icc 1 (n-1), ((n-d : ℕ) : ℝ) * w d := by
  let U := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter (fun p => p.1 < p.2)
  let V := (Icc 1 (n-1)).sigma (fun d => (univ : Finset (Fin (n-d))))
  let f (p : Fin n × Fin n) (hp : p ∈ U) : (Σ d : ℕ, Fin (n-d)) :=
    ⟨p.2.val - p.1.val, ⟨p.1.val, by
      have h := (mem_filter.mp hp).2
      omega⟩⟩
  have hsum : (∑ p ∈ U, w (p.2.val - p.1.val)) = ∑ q ∈ V, w q.1 := by
    refine sum_bij f ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_sigma.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), mem_univ _⟩
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      have h1 : p.2.val - p.1.val = q.2.val - q.1.val := congrArg Sigma.fst he
      have h2 : p.1.val = q.1.val := congrArg (fun a : Σ d : ℕ, Fin (n-d) => a.2.val) he
      exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
    · rintro ⟨d, i⟩ hi
      have hd : 1 ≤ d := (mem_Icc.mp (mem_sigma.mp hi).1).1
      let p : Fin n × Fin n := (⟨i.val, by omega⟩, ⟨i.val + d, by omega⟩)
      refine ⟨p, mem_filter.mpr ⟨mem_univ _, show i.val < i.val + d by omega⟩, ?_⟩
      have he : i.val + d - i.val = d := by omega
      refine Sigma.ext he ?_
      have hfin {m k : ℕ} (hk : m = k) {a : Fin m} {b : Fin k}
          (hval : a.val = b.val) : HEq a b := by
        subst k
        exact heq_of_eq (Fin.ext hval)
      exact hfin (congrArg (fun e => n-e) he) rfl
  calc
    _ = ∑ p ∈ U, w (p.2.val - p.1.val) := by
      unfold U
      rw [sum_filter, sum_product]
    _ = ∑ q ∈ V, w q.1 := hsum
    _ = _ := by
      unfold V
      rw [sum_sigma]
      simp [nsmul_eq_mul]

lemma matrix_sum {n : ℕ} (t : ℕ → ℕ) :
    (∑ i, ∑ j, (toep n t i j : ℝ)) =
      n + 2 * ∑ d ∈ Icc 1 (n-1), ((n-d : ℕ) : ℝ) * (t d : ℝ) := by
  have hentry (i j : Fin n) : (toep n t i j : ℝ) =
      (if i = j then 1 else 0) + (if i < j then (t (j.val-i.val) : ℝ) else 0) +
        (if j < i then (t (i.val-j.val) : ℝ) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [toep, if_neg (ne_of_lt h), h, not_lt_of_ge h.le,
        Nat.dist_eq_sub_of_le (show i.val ≤ j.val from h.le)]
    · simp [toep]
    · simp [toep, if_neg (ne_of_gt h), h, not_lt_of_ge h.le,
        Nat.dist_eq_sub_of_le_right (show j.val ≤ i.val from h.le)]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then (t (i.val-j.val) : ℝ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (t (j.val-i.val) : ℝ) else 0 :=
    sum_comm
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0) = n := by
    simp
  simp_rw [hentry, sum_add_distrib]
  rw [hdiag, hswap, upper_sum (fun d => (t d : ℝ))]
  ring

lemma relabel_sum {n : ℕ} {t : ℕ → ℕ}
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (n-1), w (t d)) = ∑ d ∈ Icc 1 (n-1), w d := by
  refine sum_bij (fun d _ => t d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    exact mem_Icc.mpr (ht.mapsTo (mem_Icc.mp hd))
  · intro d hd e he h
    exact ht.injOn (mem_Icc.mp hd) (mem_Icc.mp he) h
  · intro d hd
    obtain ⟨e, he, h⟩ := ht.surjOn (mem_Icc.mp hd)
    exact ⟨e, mem_Icc.mpr he, h⟩

theorem total_displacement {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    (∑ i, ∑ j, (toep n id i j : ℝ)) +
      (∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) = ∑ i, ∑ j, (toep n t i j : ℝ) := by
  have hlinear := relabel_sum ht (fun d => (d : ℝ))
  have hquadratic := relabel_sum ht (fun d => (d : ℝ)^2)
  have hpoint (d : ℕ) (hd : d ∈ Icc 1 (n-1)) :
      2 * (((n-d : ℕ) : ℝ) * (t d : ℝ)) -
        (2 * (((n-d : ℕ) : ℝ) * (d : ℝ)) + ((t d : ℝ) - d)^2) =
        2 * (n : ℝ) * ((t d : ℝ) - d) - ((t d : ℝ)^2 - (d : ℝ)^2) := by
    have hd' := (mem_Icc.mp hd).2
    rw [Nat.cast_sub (by omega : d ≤ n)]
    ring
  have hsum := sum_congr rfl hpoint
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [hlinear, hquadratic] at hsum
  rw [matrix_sum id, matrix_sum t]
  simp only [id_eq]
  linarith

end PTTotal

open Finset OMA.S_oeis_a374140

namespace PTLayer

lemma sorting {n : ℕ} (x : Fin n → ℝ) :
    ∃ s : Equiv.Perm (Fin n), Antitone (fun k => x (s k)) := by
  classical
  let r (a b : Fin n) := x b < x a ∨ x a = x b ∧ a ≤ b
  let : IsTrans (Fin n) r := ⟨by
    intro a b c hab hbc
    rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hbc with hbc | ⟨hbc, hbc'⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, hab'.trans hbc'⟩⟩
  let : Std.Antisymm r := ⟨by
    intro a b hab hba
    rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hba with hba | ⟨hba, hba'⟩
    · exact False.elim (lt_asymm hab hba)
    · exact False.elim ((ne_of_lt hab) hba)
    · exact False.elim ((ne_of_lt hba) hab)
    · exact le_antisymm hab' hba'⟩
  let : Std.Total r := ⟨by
    intro a b
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)⟩
  let l := (univ : Finset (Fin n)).sort r
  have hlen : l.length = n := by simp [l]
  let f (i : Fin n) : Fin n := l.get (Fin.cast hlen.symm i)
  have hinj : Function.Injective f := by
    intro a b h
    have hnd : l.Nodup := sort_nodup _ _
    have hne (i j : Fin n) (hij : i < j) : f i ≠ f j := by
      exact List.pairwise_iff_get.mp hnd _ _ (show Fin.cast hlen.symm i < Fin.cast hlen.symm j from hij)
    rcases lt_trichotomy a b with hab | hab | hab
    · exact False.elim (hne a b hab h)
    · exact hab
    · exact False.elim (hne b a hab h.symm)
  let s := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  refine ⟨s, fun a b hab => ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hab
  · exact le_rfl
  have h : r (f a) (f b) :=
    List.pairwise_iff_get.mp (pairwise_sort _ _) _ _
      (show Fin.cast hlen.symm a < Fin.cast hlen.symm b from hab)
  exact h.elim le_of_lt (fun h => le_of_eq h.1.symm)

lemma central_rank (n : ℕ) :
    ∃ r : Equiv.Perm (Fin n), ∀ (i : Fin n) (a : ℕ),
      (r i).val < a ↔ n ≤ 2 * i.val + a ∧ 2 * i.val < n + a := by
  let f (i : Fin n) : Fin n :=
    ⟨if 2 * i.val < n then n - 1 - 2 * i.val else 2 * i.val - n, by split <;> omega⟩
  have hf (i : Fin n) : (f i).val =
      if 2 * i.val < n then n - 1 - 2 * i.val else 2 * i.val - n := rfl
  have hinj : Function.Injective f := by
    intro i j h
    have hv := congrArg Fin.val h
    rw [hf, hf] at hv
    apply Fin.ext
    split_ifs at hv <;> omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), ?_⟩
  intro i a
  change (f i).val < a ↔ _
  rw [hf]
  split <;> omega

lemma telescope (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Ico a b, (g k - g (k + 1))) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, ih]
    ring

lemma prefix_card {n : ℕ} (e : Equiv.Perm (Fin n)) (b : Fin n) :
    (univ.filter fun i => e i ≤ b).card = b.val + 1 := by
  have hs : (univ.filter fun i => e i ≤ b) = (Iic b).map e.symm.toEmbedding := by
    ext i
    constructor
    · intro hi
      exact mem_map.mpr ⟨e i, mem_Iic.mpr (mem_filter.mp hi).2, e.symm_apply_apply i⟩
    · intro hi
      obtain ⟨j, hj, he⟩ := mem_map.mp hi
      have he' : e.symm j = i := he
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rw [← he', e.apply_symm_apply]
      exact mem_Iic.mp hj
  rw [hs, card_map, Fin.card_Iic]

lemma weighted_pair {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (L : α → Finset β) (w : α → ℝ) (C : β → β → ℝ) (v : β → ℝ)
    (hv : ∀ i, v i = ∑ a, if i ∈ L a then w a else 0) :
    (∑ i, ∑ j, v i * v j * C i j) =
      ∑ a, ∑ b, w a * w b * (∑ i ∈ L a, ∑ j ∈ L b, C i j) := by
  classical
  let f (i : β) (a : α) := if i ∈ L a then w a else 0
  have h_expand (i j : β) :
      v i * v j * C i j = ∑ a, ∑ b, f i a * f j b * C i j := by
    rw [hv i, hv j]
    change (∑ a, f i a) * (∑ b, f j b) * C i j = _
    rw [sum_mul]
    simp only [sum_mul, mul_sum]
  have hfilter (S : Finset β) (g : β → ℝ) :
      (∑ i, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
    have hs : univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp
    rw [← sum_filter, hs]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f i a * f j b * C i j := by simp_rw [h_expand]
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f i a * f j b * C i j := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f i a * f j b * C i j := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [mul_sum]
      calc
        _ = ∑ i, ∑ j, if i ∈ L a then
            (if j ∈ L b then w a * w b * C i j else 0) else 0 := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases hi : i ∈ L a <;> by_cases hj : j ∈ L b <;> simp [f, hi, hj]
        _ = ∑ i, if i ∈ L a then
            (∑ j, if j ∈ L b then w a * w b * C i j else 0) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ L a <;> simp [hi]
        _ = _ := by simp_rw [hfilter]

theorem rearrange {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (x : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) (hx : ∀ i, m ≤ x i)
    (D : ℝ)
    (htot : (∑ i, ∑ j, (toep n id i j : ℝ)) + D ≤ ∑ i, ∑ j, (toep n t i j : ℝ)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∑ i, ∑ j, x (σ i) * x (σ j) * (toep n id i j : ℝ)) + m ^ 2 * D ≤
        ∑ i, ∑ j, x i * x j * (toep n t i j : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := sorting x
  obtain ⟨r, hr⟩ := central_rank n
  let g (k : ℕ) := if hk : k < n then x (s ⟨k, hk⟩) else m
  let L (e : Equiv.Perm (Fin n)) : Option (Fin n) → Finset (Fin n)
    | none => univ
    | some b => univ.filter fun i => e i ≤ b
  let w : Option (Fin n) → ℝ
    | none => m
    | some b => g b.val - g (b.val + 1)
  have hw (k : Option (Fin n)) : 0 ≤ w k := by
    cases k with
    | none => exact hm
    | some b =>
      change 0 ≤ g b.val - g (b.val + 1)
      apply sub_nonneg.mpr
      by_cases h : b.val + 1 < n
      · simp only [g, dif_pos b.isLt, dif_pos h]
        exact hs (show b ≤ (⟨b.val + 1, h⟩ : Fin n) from Nat.le_succ _)
      · simpa only [g, dif_pos b.isLt, dif_neg h] using hx (s b)
  have hval (e : Equiv.Perm (Fin n)) (i : Fin n) :
      x (s (e i)) = ∑ a, if i ∈ L e a then w a else 0 := by
    rw [Fintype.sum_option]
    simp only [L, w, mem_univ, mem_filter, true_and, if_true]
    change x (s (e i)) = m + ∑ k : Fin n,
      if (e i).val ≤ k.val then g k.val - g (k.val + 1) else 0
    rw [Fin.sum_univ_eq_sum_range
      (fun k => if (e i).val ≤ k then g k - g (k + 1) else 0), ← sum_filter]
    have hf : (range n).filter (fun k => (e i).val ≤ k) = Ico (e i).val n := by
      ext k
      simp [and_comm]
    rw [hf, telescope g _ _ (e i).isLt.le]
    simp [g, (e i).isLt]
  let U := L r
  let X := L s.symm
  have hcards (a : Option (Fin n)) : (U a).card = (X a).card := by
    cases a with
    | none => rfl
    | some b => exact (prefix_card r b).trans (prefix_card s.symm b).symm
  have hcenter (a : Option (Fin n)) (i : Fin n) :
      i ∈ U a ↔ n ≤ 2 * i.val + (X a).card ∧ 2 * i.val < n + (X a).card := by
    cases a with
    | none =>
      have hn : (X none).card = n := by simp [X, L]
      rw [hn]
      simp [U, L]
      omega
    | some b =>
      have hc : (X (some b)).card = b.val + 1 := prefix_card s.symm b
      rw [hc]
      simp only [U, L, mem_filter, mem_univ, true_and]
      change (r i).val ≤ b.val ↔ _
      simpa only [Nat.lt_succ_iff] using hr i (b.val + 1)
  let E (a b : Option (Fin n)) := if a = none ∧ b = none then D else 0
  have hpair (a b : Option (Fin n)) :
      (∑ i ∈ U a, ∑ j ∈ U b, (toep n id i j : ℝ)) + E a b ≤
        ∑ i ∈ X a, ∑ j ∈ X b, (toep n t i j : ℝ) := by
    by_cases h : a = none ∧ b = none
    · obtain ⟨rfl, rfl⟩ := h
      simpa [E, U, X, L] using htot
    · simpa only [E, if_neg h, add_zero] using
        PTGrid.grid t ht (X a) (X b) (U a) (U b) (hcenter a) (hcenter b) (hcards a) (hcards b)
  have hdelta : (∑ a, ∑ b, w a * w b * E a b) = m ^ 2 * D := by
    simp [E, Fintype.sum_option, w, pow_two]
  have hcompare :
      (∑ a, ∑ b, w a * w b * ((∑ i ∈ U a, ∑ j ∈ U b, (toep n id i j : ℝ)) + E a b)) ≤
        ∑ a, ∑ b, w a * w b * (∑ i ∈ X a, ∑ j ∈ X b, (toep n t i j : ℝ)) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hpair a b) (mul_nonneg (hw a) (hw b))
  simp only [mul_add, sum_add_distrib, hdelta] at hcompare
  have hxval (i : Fin n) : x i = ∑ a, if i ∈ X a then w a else 0 := by
    simpa only [s.apply_symm_apply] using hval s.symm i
  refine ⟨r.trans s, ?_⟩
  calc
    _ = (∑ a, ∑ b, w a * w b * (∑ i ∈ U a, ∑ j ∈ U b, (toep n id i j : ℝ))) + m ^ 2 * D :=
      congrArg (fun z : ℝ => z + m ^ 2 * D)
        (weighted_pair U w (fun i j => (toep n id i j : ℝ)) (fun i => x (s (r i))) (hval r))
    _ ≤ ∑ a, ∑ b, w a * w b * (∑ i ∈ X a, ∑ j ∈ X b, (toep n t i j : ℝ)) := hcompare
    _ = _ := (weighted_pair X w (fun i j => (toep n t i j : ℝ)) x hxval).symm

end PTLayer

open Finset OMA.S_oeis_a374140

namespace PTMax

lemma sym_scale {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hw : ∀ j k, 0 ≤ W j k) (hs : ∀ j k, W j k = W k j) (f : Fin n → ℝ) :
    (∑ j, ∑ k, f j * f k * W j k) ≤ ∑ j, (f j)^2 * ∑ k, W j k := by
  have he : (∑ j, ∑ k, (f k)^2 * W j k) = ∑ j, ∑ k, (f j)^2 * W j k := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hs k j]
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  calc
    _ ≤ ∑ j, ∑ k, ((f j)^2 * W j k + (f k)^2 * W j k) := by
      simp only [mul_sum]
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      linarith only [mul_nonneg (sq_nonneg (f j - f k)) (hw j k)]
    _ = _ := by
      rw [two_mul]
      simp only [sum_add_distrib, he, mul_sum]

lemma tangent {r p q z : ℝ} (hr : 0 < r) (hp : 0 < p) (hz : z ≤ q + 1 - r)
    (h : r⁻¹ * p * Real.exp (-z) ≤ p * Real.exp (-q)) : r = 1 := by
  have hle : Real.exp (r - 1) ≤ r := by
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-q))).mp
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr (show r - 1 + -q ≤ -z by linarith only [hz])).trans ?_
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_assoc] at h
    exact (inv_mul_le_iff₀ hr).mp h |>.trans_eq (by ring)
  by_contra hne
  linarith only [hle, Real.add_one_lt_exp (sub_ne_zero.mpr hne)]

set_option maxHeartbeats 800000 in
theorem extremum {n : ℕ} (A : Fin n → Fin n → ℝ) (hp : ∀ i j, 0 < A i j)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i ≤ 2) ∧
      (∀ i, ∑ j, x i * x j * A i j = 1) ∧
      ∀ y : Fin n → ℝ, (∀ i, 0 < y i ∧ y i ≤ 2) →
        (∏ i, y i)^2 * Real.exp (-(∑ i, ∑ j, y i * y j * A i j)) ≤
          (∏ i, x i)^2 * Real.exp (-(∑ i, ∑ j, x i * x j * A i j)) := by
  let B := Set.Icc (0 : Fin n → ℝ) (fun _ => 2)
  let Q (x : Fin n → ℝ) := ∑ i, ∑ j, x i * x j * A i j
  let F (x : Fin n → ℝ) := (∏ i, x i)^2 * Real.exp (-(Q x))
  have hQ : Continuous Q := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  have hP : Continuous (fun x : Fin n → ℝ => ∏ i, x i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  have hF : Continuous F := (hP.pow 2).mul hQ.neg.rexp
  have h1 : (fun _ => (1 : ℝ)) ∈ B :=
    ⟨fun _ => zero_le_one, fun _ => by change (1 : ℝ) ≤ 2; norm_num⟩
  obtain ⟨x, hx, hm⟩ := (show IsCompact B from isCompact_Icc).exists_isMaxOn ⟨_, h1⟩ hF.continuousOn
  have hmax := isMaxOn_iff.mp hm
  have hFx : 0 < F x := by
    refine lt_of_lt_of_le ?_ (hmax _ h1)
    simp only [F, prod_const_one, one_pow, one_mul]
    exact Real.exp_pos _
  have hxpos (i) : 0 < x i := by
    refine lt_of_le_of_ne (hx.1 i) fun he => ?_
    have h0 := prod_eq_zero (mem_univ i) (show x i = 0 from he.symm)
    simp [F, h0] at hFx
  refine ⟨x, fun i => ⟨hxpos i, hx.2 i⟩, ?_, fun y hy =>
    hmax y ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩⟩
  intro i
  let W (j k) := x j * x k * A j k
  let R (j) := ∑ k, W j k
  have hw (j k) : 0 ≤ W j k :=
    (mul_pos (mul_pos (hxpos j) (hxpos k)) (hp j k)).le
  have hsym (j k) : W j k = W k j := by
    unfold W
    rw [hs j k, mul_comm (x j) (x k)]
  have hdiag : (x i)^2 ≤ R i := by
    have h := single_le_sum (f := W i) (fun j _ => hw i j) (mem_univ i)
    exact le_trans (by simp [W, hd, sq]) h
  have hr : 0 < R i := lt_of_lt_of_le (pow_pos (hxpos i) 2) hdiag
  let s := Real.sqrt (R i)⁻¹
  have hs2 : s^2 = (R i)⁻¹ := Real.sq_sqrt (inv_pos.mpr hr).le
  let f (j : Fin n) := if j = i then s else 1
  let y (j) := f j * x j
  have hy : y ∈ B := by
    have hsq : (s * x i)^2 ≤ 1 := by
      rw [mul_pow, hs2, inv_mul_le_iff₀ hr, mul_one]
      exact hdiag
    constructor
    · intro j
      have hf : 0 ≤ f j := by
        unfold f
        split
        · exact Real.sqrt_nonneg _
        · exact zero_le_one
      exact mul_nonneg hf (hxpos j).le
    · intro j
      change y j ≤ 2
      by_cases hj : j = i
      · simp only [y, f, hj, if_true]
        nlinarith only [hsq]
      · simpa only [y, f, if_neg hj, one_mul] using (show x j ≤ 2 from hx.2 j)
  have hyQ : Q y ≤ Q x + 1 - R i := by
    calc
      Q y = ∑ j, ∑ k, f j * f k * W j k := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        unfold y W
        ring
      _ ≤ ∑ j, (f j)^2 * R j := sym_scale W hw hsym f
      _ = (∑ j, R j) + 1 - R i := by
        have he : (∑ j ∈ univ.erase i, (f j)^2 * R j) = ∑ j ∈ univ.erase i, R j := by
          refine sum_congr rfl fun j hj => ?_
          simp [f, (mem_erase.mp hj).1]
        rw [← add_sum_erase univ (fun j => (f j)^2 * R j) (mem_univ i),
          ← add_sum_erase univ R (mem_univ i), he, show f i = s by simp [f],
          hs2, inv_mul_cancel₀ hr.ne']
        ring
  have hyP : (∏ j, y j)^2 = (R i)⁻¹ * (∏ j, x j)^2 := by
    have hpf : (∏ j, f j) = s := by simp [f]
    unfold y
    rw [prod_mul_distrib, hpf, mul_pow, hs2]
  have hm' := hmax y hy
  unfold F at hm'
  rw [hyP] at hm'
  exact tangent hr (pow_pos (prod_pos fun j _ => hxpos j) 2) hyQ hm'

end PTMax

open Finset OMA.S_oeis_a374140

namespace PTCost

lemma positive {n : ℕ} {t : ℕ → ℕ}
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (i j : Fin n) :
    0 < (toep n t i j : ℝ) := by
  change 0 < ((if i = j then 1 else t (Nat.dist i.val j.val) : ℕ) : ℝ)
  split
  · simp
  · rename_i h
    have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hmem : Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) := by
      unfold Nat.dist
      constructor <;> omega
    exact_mod_cast (ht.mapsTo hmem).1

lemma symmetric {n : ℕ} (t : ℕ → ℕ) (i j : Fin n) :
    (toep n t i j : ℝ) = (toep n t j i : ℝ) := by
  simp only [toep, Matrix.of_apply, eq_comm (a := i), Nat.dist_comm i.val j.val]

/-- The displacement of the distance labels forces an exponential separation
between the two scaling products. -/
theorem penalty {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    ∃ (x y : Fin n → ℝ) (m : ℝ), (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      (∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1) ∧
      (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) ∧
      0 < m ∧ (∀ i, m ≤ x i) ∧ (∃ i, x i = m) ∧
      (∏ i, x i)^2 * Real.exp (m^2 * ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) ≤
        (∏ i, y i)^2 := by
  obtain ⟨x,hx,rx,_⟩ := PTMax.extremum (fun i j : Fin n => (toep n t i j : ℝ))
    (positive ht) (symmetric t) (by intro i; simp [toep])
  obtain ⟨y,hy,ry,hmax⟩ := PTMax.extremum (fun i j : Fin n => (toep n id i j : ℝ))
    (positive (Set.bijOn_id _)) (symmetric id) (by intro i; simp [toep])
  have non : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨i₀,_,minx⟩ := exists_min_image univ x non
  let m := x i₀
  have hp : 0 < m := (hx i₀).1
  have hm : ∀ i, m ≤ x i := fun i => minx i (mem_univ _)
  refine ⟨x, y, m, fun i => (hx i).1, fun i => (hy i).1, rx, ry, hp, hm, ⟨i₀,rfl⟩, ?_⟩
  let D := ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2
  obtain ⟨σ, hσ⟩ := PTLayer.rearrange t ht x m hp.le hm D
    (PTTotal.total_displacement hn t ht).le
  have high := hmax (fun i => x (σ i)) (fun i => hx (σ i))
  rw [Equiv.prod_comp σ x] at high
  have tx : (∑ i, ∑ j, x i * x j * (toep n t i j : ℝ)) = (n : ℝ) := by
    simp only [rx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have ty : (∑ i, ∑ j, y i * y j * (toep n id i j : ℝ)) = (n : ℝ) := by
    simp only [ry, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [tx] at hσ
  rw [ty] at high
  change (∏ i, x i)^2 * Real.exp (m^2 * D) ≤ _
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(n : ℝ)))).mp
  rw [mul_assoc, ← Real.exp_add]
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hσ])) (sq_nonneg _)) high

end PTCost

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a47bca861df75a2a19361c65eabdf0be9ce559f/proofs/minc-integer-regular-minimum-permanent.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/minc-integer-regular-minimum-permanent.R1.H1.lean#L763-L908 (via LTS Wiki)


open scoped BigOperators
open Finset OMA.S_oeis_a374140

-- Adapted from the formalization in PR 370764, inlining four auxiliary definitions.
namespace GurvitsPermanent

private lemma aeval_finSuccEquiv {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {k : ℕ} (p : MvPolynomial (Fin (k + 1)) R) (w : S) (z : Fin k → S) :
    Polynomial.eval w ((MvPolynomial.finSuccEquiv R k p).map (MvPolynomial.aeval z).toRingHom) =
      MvPolynomial.aeval (Fin.cons w z) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma eval_finSuccEquiv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (w : ℝ) (x : Fin k → ℝ) :
    Polynomial.eval w ((MvPolynomial.finSuccEquiv ℝ k p).map (MvPolynomial.eval x)) =
      MvPolynomial.eval (Fin.cons w x) p := by
  simpa [MvPolynomial.aeval_def] using aeval_finSuccEquiv (R := ℝ) (S := ℝ) p w x

private lemma finSuccEquiv_coeff_coeff_eq {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (i : ℕ) (m : Fin k →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ k p).coeff i).coeff m = p.coeff (Finsupp.cons i m) := by
  simpa using MvPolynomial.finSuccEquiv_coeff_coeff m p i

private lemma sum_finsupp_cons {k : ℕ} (i : ℕ) (m : Fin k →₀ ℕ) :
    (∑ j : Fin (k + 1), (Finsupp.cons i m) j) = i + ∑ j : Fin k, m j := by
  rw [Fin.sum_univ_succ]
  simp

private lemma posHomog_coeff_one {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) = k + 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) ≠ k + 1 → MvPolynomial.coeff m p = 0)) :
    (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) = k → 0 < MvPolynomial.coeff m ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1)) ∧
      (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) ≠ k → MvPolynomial.coeff m ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) = 0) := by
  constructor
  · intro m hm
    rw [finSuccEquiv_coeff_coeff_eq]
    exact hp.1 (Finsupp.cons 1 m) (by rw [sum_finsupp_cons, hm]; omega)
  · intro m hm
    rw [finSuccEquiv_coeff_coeff_eq]
    exact hp.2 (Finsupp.cons 1 m) (by rw [sum_finsupp_cons]; omega)

private lemma posHomog_eval_pos {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hk : 0 < k ∨ d = 0)
    (hp : (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) = d → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) ≠ d → MvPolynomial.coeff m p = 0)) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq']
  have hnonneg : ∀ m ∈ p.support, 0 ≤ p.coeff m * ∏ i, x i ^ m i := by
    intro m _
    have hc : 0 ≤ p.coeff m := by
      by_cases hd : (∑ j : Fin k, m j) = d
      · exact le_of_lt (hp.1 m hd)
      · rw [hp.2 m hd]
    exact mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hx i)) _)
  obtain ⟨m0, hm0⟩ : ∃ m0 : Fin k →₀ ℕ, (∑ j : Fin k, m0 j) = d := by
    rcases hk with hkpos | rfl
    · refine ⟨Finsupp.single ⟨0, hkpos⟩ d, ?_⟩
      simp
    · exact ⟨0, by simp⟩
  have hpos0 : 0 < p.coeff m0 * ∏ i, x i ^ m0 i :=
    mul_pos (hp.1 m0 hm0) (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  have hmem0 : m0 ∈ p.support := MvPolynomial.mem_support_iff.mpr (ne_of_gt (hp.1 m0 hm0))
  exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg hmem0)

private lemma finSuccEquiv_coeff_top {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) = k + 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) ≠ k + 1 → MvPolynomial.coeff m p = 0)) :
    (MvPolynomial.finSuccEquiv ℝ k p).coeff (k + 1) =
      MvPolynomial.C (p.coeff (Finsupp.single 0 (k + 1))) ∧
    0 < p.coeff (Finsupp.single 0 (k + 1)) ∧
    ∀ i > k + 1, (MvPolynomial.finSuccEquiv ℝ k p).coeff i = 0 := by
  have htop_pos : 0 < p.coeff (Finsupp.single 0 (k + 1)) := by
    apply hp.1
    rw [Fintype.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro j hj; simp [hj]
  refine ⟨?_, htop_pos, ?_⟩
  · ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm
      have hcons : Finsupp.cons (k + 1) (0 : Fin k →₀ ℕ) = Finsupp.single 0 (k + 1) := by
        ext j
        refine Fin.cases ?_ ?_ j <;> simp
      simp [hcons]
    · have hsum_pos : 0 < ∑ j : Fin k, m j := by
        by_contra h0
        push Not at h0
        have hall : ∀ j : Fin k, m j = 0 := fun j => by
          have hle : m j ≤ ∑ i : Fin k, m i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        exact hm (Finsupp.ext hall)
      simp only [if_neg (Ne.symm hm)]
      exact hp.2 _ (by rw [sum_finsupp_cons]; omega)
  · intro i hi
    ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_zero]
    exact hp.2 _ (by rw [sum_finsupp_cons]; omega)

private lemma prod_X_sub_C_eval_zero_and_coeff_one (s : Multiset ℂ) (hs : ∀ ρ ∈ s, ρ ≠ 0) :
    let Q : Polynomial ℂ := (s.map fun ρ => Polynomial.X - Polynomial.C ρ).prod
    Q.eval 0 ≠ 0 ∧ Q.coeff 1 = Q.eval 0 * (s.map fun ρ => (-ρ)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | cons ρ t ih =>
    have hρ : ρ ≠ 0 := hs ρ (Multiset.mem_cons_self ρ t)
    have ht : ∀ r ∈ t, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    obtain ⟨hQt_nz, hQt_c1⟩ := ih ht
    set Qt : Polynomial ℂ := (t.map fun r => Polynomial.X - Polynomial.C r).prod
    have hQ : ((ρ ::ₘ t).map fun r => Polynomial.X - Polynomial.C r).prod =
        (Polynomial.X - Polynomial.C ρ) * Qt := by
      simp [Qt]
    rw [hQ]
    have hne : -ρ ≠ 0 := neg_ne_zero.mpr hρ
    refine ⟨?_, ?_⟩
    · simp [Polynomial.eval_mul, hρ, hQt_nz]
    · have hc1 : ((Polynomial.X - Polynomial.C ρ) * Qt).coeff 1 =
          Qt.coeff 0 + (-ρ) * Qt.coeff 1 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        ring
      have hev0 : ((Polynomial.X - Polynomial.C ρ) * Qt).eval 0 = (-ρ) * Qt.eval 0 := by
        simp [Polynomial.eval_mul]
      rw [hc1, hev0, hQt_c1, Polynomial.coeff_zero_eq_eval_zero, Multiset.map_cons,
          Multiset.sum_cons, mul_add]
      have hcancel : (-ρ) * Qt.eval 0 * (-ρ)⁻¹ = Qt.eval 0 := by
        field_simp [hne]
      rw [hcancel]
      ring

private lemma strongStable_coeff_one {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) = k + 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) ≠ k + 1 → MvPolynomial.coeff m p = 0))
    (hs : ∀ z : Fin (k + 1) → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
        MvPolynomial.aeval z p ≠ 0) :
    ∀ z : Fin k → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
      MvPolynomial.aeval z ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) ≠ 0 := by
  intro z hz_ge ⟨i0, hi0⟩
  let P := MvPolynomial.finSuccEquiv ℝ k p
  let f : Polynomial ℂ := P.map (MvPolynomial.aeval z).toRingHom
  obtain ⟨htop_eq, htop_pos, habove⟩ := finSuccEquiv_coeff_top hp
  have hf_top : f.coeff (k + 1) = Complex.ofReal (p.coeff (Finsupp.single (0 : Fin (k + 1)) (k + 1))) := by
    simp [f, P, Polynomial.coeff_map, htop_eq]
  have hf_top_ne : f.coeff (k + 1) ≠ 0 := by
    rw [hf_top]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt htop_pos)
  have hf_deg_le : f.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [f, P, Polynomial.coeff_map, habove i hi]
  have hf_deg : f.natDegree = k + 1 :=
    le_antisymm hf_deg_le (Polynomial.le_natDegree_of_ne_zero hf_top_ne)
  have hf_nz_upper : ∀ w : ℂ, 0 ≤ w.im → f.eval w ≠ 0 := by
    intro w hw
    have hev : f.eval w = MvPolynomial.aeval (Fin.cons w z) p := aeval_finSuccEquiv p w z
    rw [hev]
    apply hs (Fin.cons w z)
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using hw
      · intro i; simpa using hz_ge i
    · exact ⟨i0.succ, by simpa using hi0⟩
  have hroots_im : ∀ ρ ∈ f.roots, ρ.im < 0 := by
    intro ρ hρ
    have hroot : f.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    by_contra hge
    push Not at hge
    exact hf_nz_upper ρ hge hroot
  have hroots_nz : ∀ ρ ∈ f.roots, ρ ≠ 0 := by
    intro ρ hρ h0
    have := hroots_im ρ hρ
    rw [h0] at this
    simp at this
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hfact : f = Polynomial.C f.leadingCoeff *
      (f.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod :=
    hsplits.eq_prod_roots
  have hcard : f.roots.card = k + 1 := by
    rw [← hf_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  obtain ⟨_, hQ_c1⟩ := prod_X_sub_C_eval_zero_and_coeff_one f.roots hroots_nz
  have hf_c1 : f.coeff 1 = f.eval 0 * (f.roots.map fun ρ => (-ρ)⁻¹).sum := by
    conv_lhs => rw [hfact]
    rw [Polynomial.coeff_C_mul, hQ_c1]
    have hev0 : f.eval 0 = f.leadingCoeff *
        ((f.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod).eval 0 := by
      conv_lhs => rw [hfact]
      simp [Polynomial.eval_mul]
    rw [hev0, mul_assoc]
  have hsum_im_neg : ((f.roots.map fun ρ => (-ρ)⁻¹).sum).im < 0 := by
    have hterm : ∀ ρ ∈ f.roots, ((-ρ)⁻¹).im < 0 := by
      intro ρ hρ
      have him : ρ.im < 0 := hroots_im ρ hρ
      have hnsq : 0 < Complex.normSq (-ρ) := Complex.normSq_pos.mpr (neg_ne_zero.mpr (hroots_nz ρ hρ))
      rw [Complex.inv_im, Complex.neg_im, neg_neg]
      exact div_neg_of_neg_of_pos him hnsq
    have hmap_im : ((f.roots.map fun ρ => (-ρ)⁻¹).sum).im =
        (f.roots.map fun ρ => ((-ρ)⁻¹).im).sum := by
      have : ∀ s : Multiset ℂ, (s.sum).im = (s.map Complex.im).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]
      rw [this, Multiset.map_map]
      rfl
    rw [hmap_im]
    have hne_empty : f.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨ρ0, hρ0⟩ := Multiset.exists_mem_of_ne_zero hne_empty
    have hsplit_s : f.roots = ρ0 ::ₘ (f.roots.erase ρ0) := (Multiset.cons_erase hρ0).symm
    rw [hsplit_s, Multiset.map_cons, Multiset.sum_cons]
    have hrest_le : ((f.roots.erase ρ0).map fun ρ => ((-ρ)⁻¹).im).sum ≤ 0 := by
      have : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) → s.sum ≤ 0 := by
        intro s hs'
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.sum_cons]
          exact add_nonpos (hs' a (Multiset.mem_cons_self _ _))
            (ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr))
      apply this
      intro r hr
      obtain ⟨ρ, hρ_er, rfl⟩ := Multiset.mem_map.mp hr
      exact le_of_lt (hterm ρ (Multiset.mem_of_mem_erase hρ_er))
    linarith [hterm ρ0 hρ0]
  have hsum_ne : (f.roots.map fun ρ => (-ρ)⁻¹).sum ≠ 0 := by
    intro h0
    rw [h0] at hsum_im_neg
    simp at hsum_im_neg
  have hf_c1_ne : f.coeff 1 ≠ 0 := by
    rw [hf_c1]
    exact mul_ne_zero (hf_nz_upper 0 (by simp)) hsum_ne
  simpa [f, P, Polynomial.coeff_map] using hf_c1_ne

private lemma eval_map_ofReal (g : Polynomial ℝ) (t : ℝ) :
    (g.map (algebraMap ℝ ℂ)).eval (Complex.ofReal t) = Complex.ofReal (g.eval t) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma list_sum_fin (L : List ℝ) (f : ℝ → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem]
    exact congrArg (f a + ·) ih

private lemma list_prod_fin (L : List ℝ) (f : ℝ → ℝ) :
    (L.map f).prod = ∏ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      List.get_eq_getElem]
    exact congrArg (f a * ·) ih

private lemma eval_map_ofReal_conj (g : Polynomial ℝ) (w : ℂ) :
    (g.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((g.map (algebraMap ℝ ℂ)).eval w) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma capGe_step_zero' {C : ℝ} {p : MvPolynomial (Fin 1) ℝ}
    (hp : (∀ m : Fin 1 →₀ ℕ, (∑ j : Fin 1, m j) = 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin 1 →₀ ℕ, (∑ j : Fin 1, m j) ≠ 1 → MvPolynomial.coeff m p = 0))
    (hcap : ∀ x : Fin 1 → ℝ, (∀ i, 0 < x i) →
        C * (∏ i, x i) ≤ MvPolynomial.eval x p) :
    ∀ x : Fin 0 → ℝ, (∀ i, 0 < x i) →
      ((((0 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ)) ^ 0 * C) * (∏ i, x i) ≤ MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ 0 p).coeff 1) := by
  intro x _
  simp only [Nat.cast_zero, zero_div, pow_zero, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  have h1 := hcap (fun _ => 1) (fun _ => zero_lt_one)
  simp only [Finset.prod_const_one, mul_one] at h1
  have hP0 : (MvPolynomial.finSuccEquiv ℝ 0 p).coeff 0 = 0 := by
    ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_zero]
    exact hp.2 _ (by rw [sum_finsupp_cons]; simp)
  obtain ⟨_htop_eq, _, habove⟩ := finSuccEquiv_coeff_top hp
  have hev1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ 0 p).coeff 1) := by
    have hcons : (fun _ : Fin 1 => (1 : ℝ)) = Fin.cons (1 : ℝ) x := by
      ext i
      fin_cases i
      rfl
    rw [hcons, ← eval_finSuccEquiv]
    let g := (MvPolynomial.finSuccEquiv ℝ 0 p).map (MvPolynomial.eval x)
    have hg_deg : g.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp [g, Polynomial.coeff_map, habove i hi]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg_deg)]
    simp [g, Finset.sum_range_succ, Polynomial.coeff_map, hP0]
  linarith

set_option maxHeartbeats 1500000 in
private lemma capGe_step_pos {k : ℕ} (hk_pos : 0 < k) {C : ℝ} (_hC : 0 < C)
    {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) = k + 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) ≠ k + 1 → MvPolynomial.coeff m p = 0))
    (hs : ∀ z : Fin (k + 1) → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
        MvPolynomial.aeval z p ≠ 0)
    (hcap : ∀ x : Fin (k + 1) → ℝ, (∀ i, 0 < x i) →
        C * (∏ i, x i) ≤ MvPolynomial.eval x p) :
    ∀ x : Fin k → ℝ, (∀ i, 0 < x i) →
      (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) * (∏ i, x i) ≤ MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  intro x hx
  set Xprod : ℝ := ∏ i : Fin k, x i
  have hXprod : 0 < Xprod := Finset.prod_pos fun i _ => hx i
  let P := MvPolynomial.finSuccEquiv ℝ k p
  let g : Polynomial ℝ := P.map (MvPolynomial.eval x)
  obtain ⟨htop_eq, htop_pos, habove⟩ := finSuccEquiv_coeff_top hp
  have hg_top : g.coeff (k + 1) = p.coeff (Finsupp.single 0 (k + 1)) := by
    simp [g, P, Polynomial.coeff_map, htop_eq]
  have hg_deg_le : g.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [g, P, Polynomial.coeff_map, habove i hi]
  have hg_deg : g.natDegree = k + 1 :=
    le_antisymm hg_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hg_top]; exact ne_of_gt htop_pos))
  have hg_coeff_pos : ∀ j ≤ k + 1, 0 < g.coeff j := by
    intro j hj
    simp only [g, P, Polynomial.coeff_map]
    apply posHomog_eval_pos (d := k + 1 - j) (Or.inl hk_pos)
    · constructor
      · intro mm hmm
        rw [finSuccEquiv_coeff_coeff_eq]
        exact hp.1 _ (by rw [sum_finsupp_cons, hmm]; omega)
      · intro mm hmm
        rw [finSuccEquiv_coeff_coeff_eq]
        exact hp.2 _ (by rw [sum_finsupp_cons]; omega)
    · exact hx
  have hg_nonneg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g.eval t := by
    intro t ht
    rw [Polynomial.eval_eq_sum_range' (by omega : g.natDegree < k + 2)]
    have h0_mem : 0 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have h0_pos : 0 < g.coeff 0 * t ^ 0 := by
      simpa using hg_coeff_pos 0 (Nat.zero_le _)
    have hnn : ∀ j ∈ Finset.range (k + 2), 0 ≤ g.coeff j * t ^ j := by
      intro j hj
      have hj' : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
      exact mul_nonneg (le_of_lt (hg_coeff_pos j hj')) (pow_nonneg ht j)
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn h0_mem)
  let gC : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  have hgC_eval : ∀ w : ℂ, gC.eval w = MvPolynomial.aeval (Fin.cons w (fun i => (x i : ℂ))) p := by
    intro w
    have hmap : gC = P.map (MvPolynomial.aeval (fun i => (x i : ℂ))).toRingHom := by
      dsimp [gC, g]
      rw [Polynomial.map_map]
      congr 1
      ext a
      · simp
      · simp
    rw [hmap]
    exact aeval_finSuccEquiv p w (fun i => (x i : ℂ))
  have hroots_real : ∀ ρ ∈ gC.roots, ρ.im = 0 ∧ ρ.re < 0 := by
    intro ρ hρ
    have hroot : gC.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    have him0 : ρ.im = 0 := by
      rcases lt_trichotomy ρ.im 0 with hneg | hzero | hpos
      · exfalso
        have hconj_pos : 0 < (starRingEnd ℂ ρ).im := by simp [hneg]
        have hnz : gC.eval (starRingEnd ℂ ρ) ≠ 0 := by
          rw [hgC_eval]
          apply hs
          · intro j
            refine Fin.cases ?_ ?_ j
            · simpa using le_of_lt hconj_pos
            · intro i; simp
          · exact ⟨0, by simpa using hconj_pos⟩
        have hzero' : gC.eval (starRingEnd ℂ ρ) = 0 := by
          rw [eval_map_ofReal_conj, hroot, map_zero]
        exact hnz hzero'
      · exact hzero
      · exfalso
        have hnz : gC.eval ρ ≠ 0 := by
          rw [hgC_eval]
          apply hs
          · intro j
            refine Fin.cases ?_ ?_ j
            · simpa using le_of_lt hpos
            · intro i; simp
          · exact ⟨0, by simpa using hpos⟩
        exact hnz hroot
    have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hg_zero : g.eval ρ.re = 0 := by
      have : ((g.eval ρ.re : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal, ← hρ_eq]
        exact hroot
      exact Complex.ofReal_eq_zero.mp this
    have hre_neg : ρ.re < 0 := by
      by_contra hge
      push Not at hge
      exact ne_of_gt (hg_nonneg_pos ρ.re hge) hg_zero
    exact ⟨him0, hre_neg⟩
  have hsplits : gC.Splits := IsAlgClosed.splits gC
  have hgC_deg : gC.natDegree = k + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hg_deg]
  have hgC_lc : gC.leadingCoeff = (g.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (show Function.Injective (algebraMap ℝ ℂ) from Complex.ofReal_injective) g
  have hfact : gC = Polynomial.C (g.leadingCoeff : ℂ) *
      (gC.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod := by
    rw [← hgC_lc]
    exact hsplits.eq_prod_roots
  have hcard : gC.roots.card = k + 1 := by
    rw [← hgC_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hroots_nz : ∀ ρ ∈ gC.roots, ρ ≠ 0 := by
    intro ρ hρ h0
    have := (hroots_real ρ hρ).2
    rw [h0] at this
    simp at this
  set Λ : Multiset ℝ := gC.roots.map fun ρ => -ρ.re
  have hΛ_card : Λ.card = k + 1 := by simp [Λ, hcard]
  have hΛ_pos : ∀ r ∈ Λ, 0 < r := by
    intro r hr
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hr
    linarith [(hroots_real ρ hρ).2]
  have hg_eval_prod : ∀ t : ℝ, g.eval t = g.leadingCoeff * (Λ.map fun r => t + r).prod := by
    intro t
    apply Complex.ofReal_injective
    have hlhs : ((g.eval t : ℝ) : ℂ) = gC.eval (t : ℂ) := (eval_map_ofReal g t).symm
    rw [hlhs, hfact]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Complex.ofReal_mul]
    congr 1
    have hmap_eq : (gC.roots.map fun ρ => (t : ℂ) - ρ) =
        (Λ.map fun r => ((t + r : ℝ) : ℂ)) := by
      dsimp [Λ]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun ρ hρ => ?_
      have him0 := (hroots_real ρ hρ).1
      apply Complex.ext
      · simp [sub_eq_add_neg]
      · simp [him0]
    rw [hmap_eq]
    have hprod_cast : ((Λ.map fun r => t + r).prod : ℂ) =
        ((Λ.map fun r => t + r).map (algebraMap ℝ ℂ)).prod :=
      map_multiset_prod (algebraMap ℝ ℂ) _
    rw [hprod_cast]
    conv_rhs => rw [Multiset.map_map]
    rfl
  have hg0_pos : 0 < g.eval 0 := hg_nonneg_pos 0 (le_refl 0)
  have hΛ_prod_pos : 0 < Λ.prod := by
    have : ∀ s : Multiset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.prod := by
      intro s hs'
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.prod_cons]
        exact mul_pos (hs' a (Multiset.mem_cons_self _ _))
          (ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr))
    exact this Λ hΛ_pos
  have hg_eval_ratio : ∀ t : ℝ, g.eval t = g.eval 0 * (Λ.map fun r => 1 + t * r⁻¹).prod := by
    intro t
    rw [hg_eval_prod t, hg_eval_prod 0]
    simp only [zero_add, Multiset.map_id', mul_assoc]
    congr 1
    have hmul_prod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≠ 0) →
        s.prod * (s.map fun r => 1 + t * r⁻¹).prod = (s.map fun r => t + r).prod := by
      intro s hs'
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a u ih =>
        have ha : a ≠ 0 := hs' a (Multiset.mem_cons_self _ _)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [show a * u.prod * ((1 + t * a⁻¹) * (u.map fun r => 1 + t * r⁻¹).prod) =
            (a * (1 + t * a⁻¹)) * (u.prod * (u.map fun r => 1 + t * r⁻¹).prod) by ring]
        rw [ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr)]
        congr 1
        field_simp [ha]
        ring
    exact (hmul_prod Λ (fun r hr => ne_of_gt (hΛ_pos r hr))).symm
  set S : ℝ := (Λ.map fun r => r⁻¹).sum
  have hg_c1 : g.coeff 1 = g.eval 0 * S := by
    apply Complex.ofReal_injective
    have hlhs : ((g.coeff 1 : ℝ) : ℂ) = gC.coeff 1 := by simp [gC, Polynomial.coeff_map]
    rw [hlhs]
    obtain ⟨_, hQ_c1⟩ := prod_X_sub_C_eval_zero_and_coeff_one gC.roots hroots_nz
    have hgC_c1 : gC.coeff 1 = gC.eval 0 * (gC.roots.map fun ρ => (-ρ)⁻¹).sum := by
      conv_lhs => rw [hfact]
      rw [Polynomial.coeff_C_mul, hQ_c1]
      have hev0 : gC.eval 0 = (g.leadingCoeff : ℂ) *
          ((gC.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod).eval 0 := by
        conv_lhs => rw [hfact]
        simp [Polynomial.eval_mul]
      rw [hev0, mul_assoc]
    rw [hgC_c1]
    have hev0C : gC.eval 0 = ((g.eval 0 : ℝ) : ℂ) := by
      have h0 := eval_map_ofReal g 0
      simpa only [Complex.ofReal_zero] using h0
    have hSC : (gC.roots.map fun ρ => (-ρ)⁻¹).sum = (S : ℂ) := by
      have hsum_cast : (S : ℂ) = ((Λ.map fun r => r⁻¹).map (algebraMap ℝ ℂ)).sum :=
        map_multiset_sum (algebraMap ℝ ℂ) _
      rw [hsum_cast]
      dsimp [Λ]
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun ρ hρ => ?_
      have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [(hroots_real ρ hρ).1])
      conv_lhs => rw [hρ_eq]
      simp [Function.comp_def]
    rw [hev0C, hSC, Complex.ofReal_mul]
  have hS_pos : 0 < S := by
    have hg1_pos : 0 < g.coeff 1 := hg_coeff_pos 1 (by omega)
    nlinarith
  set t : ℝ := ((k + 1 : ℕ) : ℝ) / ((k : ℝ) * S)
  have ht_pos : 0 < t := by positivity
  have hcap_t : C * (t * Xprod) ≤ g.eval t := by
    have hcons_pos : ∀ j : Fin (k + 1), 0 < (Fin.cons t x : Fin (k + 1) → ℝ) j := by
      intro j
      cases j using Fin.cases with
      | zero => simpa using ht_pos
      | succ i => simpa using hx i
    have h := hcap (Fin.cons t x) hcons_pos
    rw [Fin.prod_univ_succ] at h
    simpa [Xprod, eval_finSuccEquiv, g, P] using h
  -- AM-GM on Λ (size k + 1)
  let L : List ℝ := Λ.toList
  have hL_len : L.length = k + 1 := by
    dsimp [L]
    rw [Multiset.length_toList, hΛ_card]
  let lam : Fin (k + 1) → ℝ := fun i => L.get (i.cast hL_len.symm)
  have hlam_mem : ∀ i : Fin (k + 1), lam i ∈ Λ := by
    intro i
    exact Multiset.mem_toList.mp (List.get_mem L _)
  have hlam_pos : ∀ i : Fin (k + 1), 0 < lam i := fun i => hΛ_pos _ (hlam_mem i)
  have hsum_lam : ∑ i : Fin (k + 1), (lam i)⁻¹ = S := by
    have h1 : S = (L.map fun r => r⁻¹).sum := by
      dsimp [S, L]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, list_sum_fin]
    refine Finset.sum_equiv (finCongr hL_len.symm) (by simp) fun i _ => ?_
    rfl
  have hprod_lam : ∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) =
      (Λ.map fun r => 1 + t * r⁻¹).prod := by
    have h1 : (Λ.map fun r => 1 + t * r⁻¹).prod = (L.map fun r => 1 + t * r⁻¹).prod := by
      dsimp [L]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, list_prod_fin]
    refine Finset.prod_equiv (finCongr hL_len.symm) (by simp) fun i _ => ?_
    rfl
  have hamgm : (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹)) ≤
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ)⁻¹) :=
      fun _ _ => by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin (k + 1))), (((k + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk1_ne]
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ 1 + t * (lam i)⁻¹ :=
      fun i _ => by have := hlam_pos i; positivity
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (((k + 1 : ℕ) : ℝ)⁻¹)) (fun i => 1 + t * (lam i)⁻¹) hw_nn hw_sum hz_nn
    have havg : ∑ i : Fin (k + 1), (((k + 1 : ℕ) : ℝ)⁻¹) * (1 + t * (lam i)⁻¹) =
        ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_lam]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      dsimp [t]
      field_simp [hk_ne, hk1_ne, hS_ne]
      push_cast
      ring
    rw [havg] at h1
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (hz_nn i (Finset.mem_univ i)) _) h1 (k + 1)
    have hlhs_pow : (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k + 1) =
        ∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nn i (Finset.mem_univ i))]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hk1_ne, Real.rpow_one]
    rw [hlhs_pow] at hpow
    exact hpow
  have hbound : C * (t * Xprod) ≤ g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
    calc C * (t * Xprod) ≤ g.eval t := hcap_t
      _ = g.eval 0 * (Λ.map fun r => 1 + t * r⁻¹).prod := hg_eval_ratio t
      _ = g.eval 0 * (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹)) := by rw [hprod_lam]
      _ ≤ g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hamgm (le_of_lt hg0_pos)
  have hcoeff1_eq : g.coeff 1 = MvPolynomial.eval x (P.coeff 1) := by
    simp [g, Polynomial.coeff_map]
  rw [← hcoeff1_eq, hg_c1]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk1_pos_r : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmul_pos : 0 < ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S := by positivity
  have hfinal := mul_le_mul_of_nonneg_left hbound (le_of_lt hmul_pos)
  have hlhs_simp : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S * (C * (t * Xprod)) =
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C * Xprod := by
    dsimp [t]
    rw [pow_succ]
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_r
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos_r
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hk_ne, hk1_ne, hS_ne]
  have hrhs_simp : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S *
      (g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) = g.eval 0 * S := by
    have hinv : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_r
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos_r
      rw [show (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 by
        field_simp [hk_ne, hk1_ne]]
      simp
    calc ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S *
          (g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1))
        = (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) * (g.eval 0 * S) := by ring
      _ = 1 * (g.eval 0 * S) := by rw [hinv]
      _ = g.eval 0 * S := one_mul _
  rw [hlhs_simp, hrhs_simp] at hfinal
  exact hfinal

private lemma capGe_step {k : ℕ} {C : ℝ} (hC : 0 < C) {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) = k + 1 → 0 < MvPolynomial.coeff m p) ∧
        (∀ m : Fin (k + 1) →₀ ℕ, (∑ j : Fin (k + 1), m j) ≠ k + 1 → MvPolynomial.coeff m p = 0))
    (hs : ∀ z : Fin (k + 1) → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
        MvPolynomial.aeval z p ≠ 0)
    (hcap : ∀ x : Fin (k + 1) → ℝ, (∀ i, 0 < x i) →
        C * (∏ i, x i) ≤ MvPolynomial.eval x p) :
    ∀ x : Fin k → ℝ, (∀ i, 0 < x i) →
      (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) * (∏ i, x i) ≤ MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  cases k with
  | zero => exact capGe_step_zero' hp hcap
  | succ m => exact capGe_step_pos (Nat.succ_pos m) hC hp hs hcap

private lemma onesFinsupp_apply (k : ℕ) (i : Fin k) :
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin k => (1 : ℕ))) i = 1 := by
  rfl

private lemma onesFinsupp_succ (k : ℕ) :
    Finsupp.cons 1 (Finsupp.equivFunOnFinite.symm (fun _ : Fin k => (1 : ℕ))) =
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 1) => (1 : ℕ))) := by
  ext j
  refine Fin.cases ?_ ?_ j <;> simp

private lemma gurvits_induct : ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ) (C : ℝ),
    0 < C →
    ((∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) = k → 0 < MvPolynomial.coeff m p) ∧
      (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) ≠ k → MvPolynomial.coeff m p = 0)) →
    (∀ z : Fin k → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
      MvPolynomial.aeval z p ≠ 0) →
    (∀ x : Fin k → ℝ, (∀ i, 0 < x i) →
      C * (∏ i, x i) ≤ MvPolynomial.eval x p) →
    (k.factorial : ℝ) / (k : ℝ) ^ k * C ≤ p.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin k => (1 : ℕ))) := by
  intro k
  induction k with
  | zero =>
    intro p C _ _ _ hcap
    have h0 := hcap Fin.elim0 (fun i => Fin.elim0 i)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, pow_zero, div_one, one_mul] at h0 ⊢
    have hev : MvPolynomial.eval Fin.elim0 p = p.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 => (1 : ℕ))) := by
      rw [MvPolynomial.eval_eq']
      have hsub : Subsingleton (Fin 0 →₀ ℕ) :=
        ⟨fun a b => Finsupp.ext fun i => Fin.elim0 i⟩
      have h0eq : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 => (1 : ℕ))) = 0 := Subsingleton.elim _ _
      rw [h0eq]
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · have hsup : p.support = {0} := by
          ext m
          simp [Subsingleton.elim m 0, hmem]
        rw [hsup, Finset.sum_singleton]
        simp
      · have hsup : p.support = ∅ := by
          ext m
          simp [Subsingleton.elim m 0, hmem]
        rw [hsup, Finset.sum_empty]
        exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    linarith
  | succ k ih =>
    intro p C hC hp hs hcap
    let p' := (MvPolynomial.finSuccEquiv ℝ k p).coeff 1
    have hp' := posHomog_coeff_one hp
    have hs' := strongStable_coeff_one hp hs
    have hcap' := capGe_step hC hp hs hcap
    have hC' : 0 < ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C := by
      cases k with
      | zero => simpa using hC
      | succ m => positivity
    have hih := ih p' (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) hC' hp' hs' hcap'
    have hcoeff :
        p'.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin k => (1 : ℕ))) =
          p.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 1) => (1 : ℕ))) := by
      dsimp [p']
      rw [finSuccEquiv_coeff_coeff_eq, onesFinsupp_succ]
    rw [hcoeff] at hih
    have htel : (k.factorial : ℝ) / (k : ℝ) ^ k * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) =
        (((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k + 1)) * C := by
      cases k with
      | zero => simp
      | succ m =>
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ, div_pow]
        field_simp [hm1_ne, hm2_ne]
        push_cast
        ring
    rw [htel] at hih
    exact hih

private lemma exists_fun_with_counts {n : ℕ} (m : Fin n →₀ ℕ) (hm : (∑ i : Fin n, m i) = n) :
    ∃ f : Fin n → Fin n, ∀ i : Fin n, (Finset.univ.filter fun j => f j = i).card = m i := by
  have hlist : ∃ L : List (Fin n), L.length = n ∧ ∀ i : Fin n, L.count i = m i := by
    let L : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (m i) i
    refine ⟨L, ?_, ?_⟩
    · dsimp [L]
      rw [List.length_flatMap]
      simp only [List.length_replicate]
      rw [← Fin.sum_univ_def]
      exact hm
    · intro i
      dsimp [L]
      rw [List.count_flatMap]
      simp only [Function.comp_def]
      have hsum : (List.map (fun x => (List.replicate (m x) x).count i) (List.finRange n)).sum =
          ∑ x : Fin n, (List.replicate (m x) x).count i := (Fin.sum_univ_def _).symm
      rw [hsum]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [List.count_replicate, hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  obtain ⟨L, hlen, hcnt⟩ := hlist
  refine ⟨fun j => L.get (j.cast hlen.symm), fun i => ?_⟩
  rw [← hcnt i]
  rw [List.count_eq_length_filter]
  have hcard : (Finset.univ.filter fun j : Fin n => L.get (j.cast hlen.symm) = i).card =
      (Finset.univ.filter fun j : Fin L.length => L.get j = i).card := by
    refine Finset.card_bij (fun j _ => j.cast hlen.symm) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j1 _ j2 _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      refine ⟨j.cast hlen, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  rw [hcard]
  have hlen_filt : (L.filter (· == i)).length =
      (Finset.univ.filter fun j : Fin L.length => L.get j = i).card := by
    clear hcard hcnt hlen hm m
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      rw [Fin.card_filter_univ_succ]
      by_cases h : a = i
      · subst h
        simp [ih]
      · have hb : (a == i) = false := beq_false_of_ne h
        simp [hb, h, ih]
  exact hlen_filt.symm

lemma permanent_ge_of_pos_doubly_stochastic {n : ℕ} (_hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ i j, 0 < B i j)
    (hrow : ∀ i, ∑ j, B i j = 1)
    (hcol : ∀ j, ∑ i, B i j = 1) :
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ B.permanent := by
  let p : MvPolynomial (Fin n) ℝ :=
    ∏ j : Fin n, ∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i
  have hp_expand : p = ∑ f : Fin n → Fin n,
      MvPolynomial.monomial (∑ j : Fin n, Finsupp.single (f j) 1) (∏ j : Fin n, B (f j) j) := by
    dsimp [p]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hX : (∏ j : Fin n, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.monomial (∑ j : Fin n, Finsupp.single (f j) 1) 1 := by
      have : ∀ s : Finset (Fin n),
          (∏ j ∈ s, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)) =
            MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul, one_mul]
      exact this Finset.univ
    rw [hX, MvPolynomial.C_mul_monomial, mul_one]
  have hp_coeff : ∀ m : Fin n →₀ ℕ,
      p.coeff m = ∑ f ∈ (Finset.univ.filter fun f : Fin n → Fin n =>
        (∑ j : Fin n, Finsupp.single (f j) 1) = m), ∏ j : Fin n, B (f j) j := by
    intro m
    rw [hp_expand, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [← Finset.sum_filter]
  have hp_homog :
      (∀ m : Fin n →₀ ℕ, (∑ j : Fin n, m j) = n → 0 < MvPolynomial.coeff m p) ∧
      (∀ m : Fin n →₀ ℕ, (∑ j : Fin n, m j) ≠ n → MvPolynomial.coeff m p = 0) := by
    constructor
    · intro m hm
      rw [hp_coeff]
      obtain ⟨f0, hf0⟩ := exists_fun_with_counts m hm
      have hf0_eq : (∑ j : Fin n, Finsupp.single (f0 j) 1) = m := by
        ext i
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        rw [Finset.sum_boole]
        exact_mod_cast hf0 i
      have hmem : f0 ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
          (∑ j : Fin n, Finsupp.single (f j) 1) = m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_eq⟩
      have hpos0 : 0 < ∏ j : Fin n, B (f0 j) j := Finset.prod_pos fun j _ => hpos _ _
      exact lt_of_lt_of_le hpos0
        (Finset.single_le_sum (f := fun f : Fin n → Fin n => ∏ j : Fin n, B (f j) j)
          (fun f _ => Finset.prod_nonneg fun j _ => le_of_lt (hpos (f j) j)) hmem)
    · intro m hm
      rw [hp_coeff]
      apply Finset.sum_eq_zero
      intro f hf
      have heq := (Finset.mem_filter.mp hf).2
      exfalso
      apply hm
      rw [← heq]
      simp only [Finsupp.finsetSum_apply]
      rw [Finset.sum_comm]
      simp
  have hp_stable : ∀ z : Fin n → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) →
        MvPolynomial.aeval z p ≠ 0 := by
    intro z hz_ge ⟨i0, hi0⟩
    dsimp [p]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [map_sum]
    intro hzero
    have him0 : (∑ i : Fin n, MvPolynomial.aeval z (MvPolynomial.C (B i j) * MvPolynomial.X i)).im = 0 := by
      rw [hzero]; simp
    have him_eq : (∑ i : Fin n, MvPolynomial.aeval z (MvPolynomial.C (B i j) * MvPolynomial.X i)).im =
        ∑ i : Fin n, B i j * (z i).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_im]
    rw [him_eq] at him0
    have hpos_i0 : 0 < B i0 j * (z i0).im := mul_pos (hpos i0 j) hi0
    have hle := Finset.single_le_sum (f := fun i => B i j * (z i).im)
      (fun i _ => mul_nonneg (le_of_lt (hpos i j)) (hz_ge i)) (Finset.mem_univ i0)
    linarith
  have hp_cap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
        1 * (∏ i, x i) ≤ MvPolynomial.eval x p := by
    intro x hx
    rw [one_mul]
    dsimp [p]
    rw [map_prod]
    have hrow_amgm : ∀ j : Fin n,
        ∏ i : Fin n, (x i) ^ (B i j) ≤ MvPolynomial.eval x (∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i) := by
      intro j
      rw [map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => B i j) x
        (fun i _ => le_of_lt (hpos i j)) (hcol j) (fun i _ => le_of_lt (hx i))
    have hprod_le : (∏ j : Fin n, ∏ i : Fin n, (x i) ^ (B i j)) ≤
        ∏ j : Fin n, MvPolynomial.eval x (∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i) :=
      Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_of_lt (hx i)) _)
        (fun j _ => hrow_amgm j)
    have hswap : (∏ j : Fin n, ∏ i : Fin n, (x i) ^ (B i j)) = ∏ i : Fin n, x i := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_sum_of_pos (hx i), hrow i, Real.rpow_one]
    linarith
  have hmain := gurvits_induct n p 1 zero_lt_one hp_homog hp_stable hp_cap
  rw [mul_one] at hmain
  have hperm_eq : p.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))) = B.permanent := by
    rw [hp_coeff]
    change _ = ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, B (σ j) j
    refine Finset.sum_bij (fun f hf => Equiv.ofBijective f ?_) ?_ ?_ ?_ ?_
    · have heq := (Finset.mem_filter.mp hf).2
      have hcnt : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => f j = i).card = 1 := by
        intro i
        have h1 := congrArg (fun m : Fin n →₀ ℕ => m i) heq
        rw [Finsupp.finsetSum_apply, onesFinsupp_apply] at h1
        simp only [Finsupp.single_apply] at h1
        rw [Finset.sum_boole] at h1
        exact_mod_cast h1
      have hsurj : Function.Surjective f := by
        intro i
        have h1 := hcnt i
        have hne : (Finset.univ.filter fun j : Fin n => f j = i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ heq
      funext j
      exact congrArg (fun σ : Equiv.Perm (Fin n) => σ j) heq
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext i
        rw [Finsupp.finsetSum_apply, onesFinsupp_apply]
        simp only [Finsupp.single_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp
        · intro b _ hb
          have : σ b ≠ i := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · ext j; rfl
    · intro f _; rfl
  rw [hperm_eq] at hmain
  exact hmain

end GurvitsPermanent

open Finset OMA.S_oeis_a374140

namespace PTCost

/-- Scaling each row and the matching column multiplies every summand by
the same square. -/
lemma expanded {n : ℕ} (t : ℕ → ℕ) (x : Fin n → ℝ) :
    (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent =
      (∏ i, x i)^2 * ((toep n t).permanent : ℝ) := by
  unfold Matrix.permanent
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, prod_mul_distrib, Equiv.prod_comp σ x, sq]

lemma lower {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hr : ∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1) :
    (n.factorial : ℝ) / (n : ℝ)^n ≤
      (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent := by
  apply GurvitsPermanent.permanent_ge_of_pos_doubly_stochastic (by omega : 1 ≤ n)
  · exact fun i j => mul_pos (mul_pos (hx i) (hx j)) (positive ht i j)
  · exact hr
  · intro j
    simp only [Matrix.of_apply]
    refine (sum_congr rfl fun i _ => ?_).trans (hr j)
    rw [symmetric t i j, mul_comm (x i) (x j)]

end PTCost

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1.H2 := by
  intro upper close n hn t ht
  obtain ⟨x, y, m, hx, hy, rx, ry, _, hm, he, hp⟩ := PTCost.penalty hn t ht
  let cost := m^2 * ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2
  have hscaled :
      (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
        Real.exp cost * (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent := by
    rcases lt_or_ge cost 12 with h | h
    · exact close n hn t ht x y m hx hy rx ry hm he h
    · have hg := PTCost.lower hn t ht x hx rx
      exact (upper n hn y hy ry).trans (mul_le_mul (Real.exp_le_exp.mpr h) hg
        (by positivity) (Real.exp_pos cost).le)
  rw [PTCost.expanded, PTCost.expanded] at hscaled
  have pp : 0 < (∏ i, y i)^2 :=
    pow_pos (prod_pos fun i _ => hy i) _
  unfold a
  suffices h : ((toep n id).permanent : ℝ) ≤ ((toep n t).permanent : ℝ) by
    exact_mod_cast h
  apply (mul_le_mul_iff_right₀ pp).mp
  refine hscaled.trans ?_
  rw [← mul_assoc, mul_comm (Real.exp cost)]
  exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)

end OMA.R_oeis_a374140_R1_H2_R2
