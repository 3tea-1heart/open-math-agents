import OMAStatements.S_oeis_a047968
import Mathlib

-- Credit: @Carson1903

namespace ShortA047968
open Finset

private abbrev p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private def P (k n : ℕ) : ℕ :=
  ((univ : Finset (Nat.Partition n)).filter fun μ => ∀ x ∈ μ.parts, k ≤ x).card

private lemma P_one (n : ℕ) : P 1 n = p n := by
  classical
  simp only [P, p, ← card_univ]; congr 1; ext μ
  simp only [mem_filter, mem_univ, true_and, iff_true]; exact fun x hx => μ.parts_pos hx

private lemma P_mono {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) : P k₂ n ≤ P k₁ n :=
  card_le_card fun _ hμ => mem_filter.mpr ⟨mem_univ _, fun x hx => h.trans ((mem_filter.mp hμ).2 x hx)⟩

private lemma P_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : P k n = P k (n - k) + P (k + 1) n := by
  classical
  let S := (univ : Finset (Nat.Partition n)).filter fun μ => ∀ x ∈ μ.parts, k ≤ x
  change S.card = _
  rw [← card_filter_add_card_filter_not (s := S) (p := fun μ => k ∈ μ.parts)]
  congr 1
  · refine card_bij (fun μ hμ =>
      ⟨μ.parts.erase k, fun h => μ.parts_pos (Multiset.mem_of_mem_erase h), by
        have hs := Multiset.sum_erase (mem_filter.mp hμ).2; rw [μ.parts_sum] at hs; omega⟩) ?_ ?_ ?_
    · exact fun μ hμ => mem_filter.mpr ⟨mem_univ _, fun x hx =>
        (mem_filter.mp (mem_filter.mp hμ).1).2 x (Multiset.mem_of_mem_erase hx)⟩
    · intro μ₁ h₁ μ₂ h₂ heq
      have her : μ₁.parts.erase k = μ₂.parts.erase k := congrArg Nat.Partition.parts heq
      ext : 1; rw [← Multiset.cons_erase (mem_filter.mp h₁).2, ← Multiset.cons_erase (mem_filter.mp h₂).2, her]
    · intro ν hν
      refine ⟨⟨k ::ₘ ν.parts, fun h => by rcases Multiset.mem_cons.mp h with rfl | h; omega; exact ν.parts_pos h,
        by simp [ν.parts_sum]; omega⟩, ?_, by ext : 1; simp⟩
      simp only [S, mem_filter, mem_univ, true_and, Multiset.mem_cons, true_or, and_true]
      intro x hx; rcases hx with rfl | hx; exact le_rfl; exact (mem_filter.mp hν).2 x hx
  · congr 1; ext μ; simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hge, hn⟩ x hx => by have := hge x hx; have : x ≠ k := fun h => hn (h ▸ hx); omega,
      fun h => ⟨fun x hx => by have := h x hx; omega, fun hk' => by have := h k hk'; omega⟩⟩

/-- With a lower bound exceeding the total, only the empty partition survives. -/
private lemma P_above {k n : ℕ} (h : n < k) : P k n = if n = 0 then 1 else 0 := by
  split
  · subst n
    simp [P]
  · rename_i hn
    rw [P, card_eq_zero, filter_eq_empty_iff]
    intro μ _ hμ
    have he : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx =>
      (not_lt_of_ge (Nat.Partition.le_of_mem_parts hx)) (h.trans_le (hμ x hx))
    exact hn (by simpa [he] using μ.parts_sum.symm)

/-- Each recursive step lowers the remaining gap between the total and the minimum part. -/
private def countAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n = 0 then 1 else 0
  | t + 1, k, n => if k ≤ n then countAux t k (n - k) + countAux t (k + 1) n
                   else if n = 0 then 1 else 0

private lemma countAux_eq (t k n : ℕ) (hk : 1 ≤ k) (ht : n < k + t) :
    P k n = countAux t k n := by
  induction t generalizing k n with
  | zero => exact P_above (by omega)
  | succ t ih =>
    rw [countAux]
    split
    · rename_i h
      rw [P_rec hk h, ih k _ hk (by omega), ih (k + 1) n (by omega) (by omega)]
    · exact P_above (by omega)

private lemma small_step {m : ℕ} (hm : 7 ≤ m) (h : m < 16) :
    (∑ d ∈ m.divisors, p d) < ∑ d ∈ (m + 1).divisors, p d := by
  have hp : p = fun n => countAux n 1 n := by
    funext n
    rw [← P_one, countAux_eq n 1 n le_rfl (by omega)]
  rw [hp]
  interval_cases m <;> decide

private lemma P_le_p (d : ℕ) : ∀ k, 2 ≤ k → P k (k + d) ≤ p d := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.add_zero, P_rec (by omega : 1 ≤ k) le_rfl, Nat.sub_self, P_above (by omega : 0 < k),
      P_above (Nat.lt_succ_self k)]
    simp [p, Fintype.card_unique, show k ≠ 0 by omega]
  | succ d ih =>
    intro k hk
    have h1 := P_rec (k := k) (n := k + (d + 1)) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 : P k (d + 1) ≤ P 2 (d + 1) := P_mono hk
    have h3 : P (k + 1) (k + (d + 1)) ≤ p d := by
      rw [show k + (d + 1) = (k + 1) + d by omega]; exact ih (k + 1) (by omega)
    have h4 : p (d + 1) = p d + P 2 (d + 1) := by
      simpa [P_one] using P_rec (k := 1) (n := d + 1) le_rfl (by omega)
    omega

private lemma p_le_add (r : ℕ) : p (r + 2) ≤ p (r + 1) + p r := by
  have h1 : p (r + 2) = p (r + 1) + P 2 (r + 2) := by simpa [P_one] using P_rec (k := 1) (n := r + 2) le_rfl (by omega)
  have h2 : P 2 (r + 2) ≤ p r := by simpa [add_comm] using P_le_p r 2 le_rfl
  omega

private lemma P2_mono {n : ℕ} (hn : 2 ≤ n) : P 2 n ≤ P 2 (n + 1) := by
  classical
  have hne : ∀ μ : Nat.Partition n, μ.parts.toFinset.Nonempty := fun μ => by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have h0 : μ.parts = 0 := Multiset.toFinset_eq_empty.mp h
    have hs := μ.parts_sum; simp [h0] at hs; omega
  let mP (μ : Nat.Partition n) : ℕ := μ.parts.toFinset.max' (hne μ)
  have hm (μ : Nat.Partition n) : mP μ ∈ μ.parts := Multiset.mem_toFinset.mp (max'_mem _ _)
  have hge (μ : Nat.Partition n) {x : ℕ} (hx : x ∈ μ.parts) : x ≤ mP μ := le_max' _ x (Multiset.mem_toFinset.mpr hx)
  refine card_le_card_of_injOn (fun μ =>
    ⟨(mP μ + 1) ::ₘ μ.parts.erase (mP μ),
      fun h => by rcases Multiset.mem_cons.mp h with rfl | h; omega; exact μ.parts_pos (Multiset.mem_of_mem_erase h),
      by have hs := Multiset.sum_erase (hm μ); rw [μ.parts_sum] at hs; simp; omega⟩) ?_ ?_
  · intro μ hμ; simp only [mem_coe, mem_filter, mem_univ, true_and]
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · have := (mem_filter.mp hμ).2 _ (hm μ); omega
    · exact (mem_filter.mp hμ).2 x (Multiset.mem_of_mem_erase hx)
  · intro μ₁ _ μ₂ _ heq
    have hp : (mP μ₁ + 1) ::ₘ μ₁.parts.erase (mP μ₁) = (mP μ₂ + 1) ::ₘ μ₂.parts.erase (mP μ₂) :=
      congrArg Nat.Partition.parts heq
    have hle : ∀ a b : Nat.Partition n,
        (mP a + 1) ::ₘ a.parts.erase (mP a) = (mP b + 1) ::ₘ b.parts.erase (mP b) → mP a ≤ mP b := fun a b h => by
      rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self _ _) with h | h
      · omega
      · have := hge b (Multiset.mem_of_mem_erase h); omega
    have hmeq : mP μ₁ = mP μ₂ := le_antisymm (hle μ₁ μ₂ hp) (hle μ₂ μ₁ hp.symm)
    rw [hmeq] at hp
    ext : 1; rw [← Multiset.cons_erase (hm μ₁), hmeq, (Multiset.cons_inj_right _).mp hp, Multiset.cons_erase (hm μ₂)]

/-- Double all parts and use one odd part to encode the original total. -/
private lemma sum_p_le_P2_odd (r : ℕ) : (∑ t ∈ range r, p t) ≤ P 2 (2 * r + 1) := by
  classical
  have hmul2 : ∀ s : Multiset ℕ, (s.map (2 * ·)).sum = 2 * s.sum := fun s => by
    induction s using Multiset.induction <;> simp_all [mul_add]
  let f : (Σ t : Fin r, Nat.Partition t.1) → Nat.Partition (2 * r + 1) := fun ⟨t, μ⟩ =>
    ⟨(2 * r + 1 - 2 * t.1) ::ₘ μ.parts.map (2 * ·),
      fun h => by
        rcases Multiset.mem_cons.mp h with rfl | h; omega
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h; have := μ.parts_pos hx; omega,
      by rw [Multiset.sum_cons, hmul2, μ.parts_sum]; omega⟩

  have hinj : Function.Injective f := by
    rintro ⟨t₁, μ₁⟩ ⟨t₂, μ₂⟩ heq
    have he : (2 * r + 1 - 2 * t₁.1) ::ₘ μ₁.parts.map (2 * ·) =
        (2 * r + 1 - 2 * t₂.1) ::ₘ μ₂.parts.map (2 * ·) := congrArg Nat.Partition.parts heq
    have ht : t₁ = t₂ := by
      have hx := Multiset.mem_cons_self (2 * r + 1 - 2 * t₁.1) (μ₁.parts.map (2 * ·))
      rw [he, Multiset.mem_cons] at hx
      rcases hx with hx | hx
      · exact Fin.ext (by omega)
      · obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hx
        omega
    subst ht
    have hμ : μ₁ = μ₂ := Nat.Partition.ext (Multiset.map_injective
      (fun _ _ h => by omega) ((Multiset.cons_inj_right _).mp he))
    rw [hμ]
  calc ∑ t ∈ range r, p t
      = ∑ t : Fin r, p t.1 := (Fin.sum_univ_eq_sum_range p r).symm
    _ = Fintype.card (Σ t : Fin r, Nat.Partition t.1) := (Fintype.card_sigma).symm
    _ = (univ.image f).card := by rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ _ := card_le_card fun ν hν => by
      obtain ⟨⟨t, μ⟩, _, rfl⟩ := mem_image.mp hν
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
      rcases Multiset.mem_cons.mp hx with rfl | hx; omega
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := μ.parts_pos hy; omega

private lemma step_lt {m : ℕ} (hm : 7 ≤ m) :
    (∑ d ∈ m.divisors, p d) < ∑ d ∈ (m + 1).divisors, p d := by
  by_cases h : m < 16
  · exact small_step hm h
  obtain ⟨r, hr⟩ := Nat.even_or_odd' m
  have hsum : (∑ t ∈ range r, p t) ≤ P 2 (m + 1) := by
    rcases hr with rfl | rfl
    · exact sum_p_le_P2_odd r
    · exact (sum_p_le_P2_odd r).trans (P2_mono (by omega))
  -- The only possible proper divisor larger than m/3 is m/2.
  have hsub : m.properDivisors ⊆ insert r (range (r - 2)) := by
    intro x hx
    obtain ⟨⟨q, hq⟩, hlt⟩ := Nat.mem_properDivisors.mp hx
    rw [mem_insert, mem_range]
    by_cases hq3 : 3 ≤ q
    · have : 3 * x ≤ m := by nlinarith
      omega
    · interval_cases q <;> omega
  have hle := sum_le_sum_of_subset (f := p) hsub
  rw [sum_insert (by rw [mem_range]; omega)] at hle
  have hpr := p_le_add (r - 2)
  rw [show r - 2 + 2 = r by omega] at hpr
  conv_lhs at hsum => rw [show r = (r - 2) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
  have hpm : p (m + 1) = p m + P 2 (m + 1) := by
    simpa [P_one] using P_rec (k := 1) (n := m + 1) le_rfl (by omega)
  have hnext := sum_le_sum_of_subset (f := p)
    (show ({1, m + 1} : Finset ℕ) ⊆ (m + 1).divisors from fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact Nat.one_mem_divisors.mpr (by omega)
      · rw [mem_singleton.mp hx]
        exact Nat.mem_divisors_self _ (by omega))
  rw [sum_pair (by omega : 1 ≠ m + 1), show p 1 = 1 from Fintype.card_unique, hpm] at hnext
  rw [← Nat.cons_self_properDivisors (by omega : m ≠ 0), sum_cons]
  omega

end ShortA047968

theorem OMA.solution : type_of% @OMA.S_oeis_a047968.main := by
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact ShortA047968.step_lt hm
  | succ k hk ih => exact ih.trans (ShortA047968.step_lt (by omega))
