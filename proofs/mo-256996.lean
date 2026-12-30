import OMAStatements.S_mo_256996
import Mathlib
open OMA.S_mo_256996

def S256996 (e : ℕ → ℤ) (d t : ℕ) : ℤ := ∑ k ∈ Finset.range t, e k * e (k + d)

theorem scan_spec256996 (e : ℕ → ℤ) (d : ℕ) : ∀ t, (scan e d t).1 = S256996 e d t ∧
    (∀ s ≤ t, (scan e d t).2.1 ≤ S256996 e d s ∧ S256996 e d s ≤ (scan e d t).2.2) ∧
    (∃ a ≤ t, (scan e d t).2.1 = S256996 e d a) ∧ (∃ b ≤ t, (scan e d t).2.2 = S256996 e d b)
  | 0 => by
    refine ⟨by simp [scan, S256996], ?_, ⟨0, le_rfl, by simp [scan, S256996]⟩, ⟨0, le_rfl, by simp [scan, S256996]⟩⟩
    intro s hs
    have : s = 0 := by omega
    subst this
    simp [scan, S256996]
  | k+1 => by
    obtain ⟨h1, h2, ⟨a, ha, h3⟩, ⟨b, hb, h4⟩⟩ := scan_spec256996 e d k
    have hk : scan e d (k+1) = ((scan e d k).1 + e k * e (k + d),
        min (scan e d k).2.1 ((scan e d k).1 + e k * e (k + d)),
        max (scan e d k).2.2 ((scan e d k).1 + e k * e (k + d))) := rfl
    have hS : S256996 e d (k+1) = S256996 e d k + e k * e (k + d) := Finset.sum_range_succ _ _
    rw [hk]
    refine ⟨by rw [h1, hS], ?_, ?_, ?_⟩
    · intro s hs
      rcases (show s ≤ k ∨ s = k + 1 by omega) with hs | rfl
      · have := h2 s hs
        exact ⟨min_le_of_left_le this.1, le_max_of_le_left this.2⟩
      · rw [hS, ← h1]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rcases min_choice (scan e d k).2.1 ((scan e d k).1 + e k * e (k + d)) with h | h
      · exact ⟨a, by omega, by rw [h, h3]⟩
      · exact ⟨k + 1, le_rfl, by rw [h, hS, h1]⟩
    · rcases max_choice (scan e d k).2.2 ((scan e d k).1 + e k * e (k + d)) with h | h
      · exact ⟨b, by omega, by rw [h, h4]⟩
      · exact ⟨k + 1, le_rfl, by rw [h, hS, h1]⟩

theorem key256996 (e : ℕ → ℤ) (d1 d2 m : ℕ) (h : d1 ≤ d2) :
    (Finset.range m).sum (fun i => e (i + d1) * e (i + d2)) =
      S256996 e (d2 - d1) (d1 + m) - S256996 e (d2 - d1) d1 := by
  unfold S256996
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [show i + d1 = d1 + i by omega, show i + d2 = d1 + i + (d2 - d1) by omega]

theorem lower256996 (N : ℕ) (e : ℕ → ℤ) (d p q : ℕ) (hd : 1 ≤ d) (hpq : p ≤ q) (hq : q ≤ N - d)
    (hdN : d ≤ N) : (S256996 e d q - S256996 e d p).natAbs ≤ brute N e := by
  by_cases hp : p = N - d
  · have : q = p := by omega
    subst this; simp
  unfold brute
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.2 (show p + d < N by omega)))
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.2 (show p < p + d by omega)))
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.2 (show q - p < N - (p + d) + 1 by omega)))
  rw [key256996 e p (p + d) (q - p) (by omega), show p + d - p = d by omega,
    show p + (q - p) = q by omega]
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  apply le_antisymm
  · unfold brute
    apply Finset.sup_le; intro d2 hd2
    apply Finset.sup_le; intro d1 hd1
    apply Finset.sup_le; intro m hm
    simp only [Finset.mem_range] at hd2 hd1 hm
    rw [key256996 e d1 d2 m (by omega)]
    unfold fast
    refine le_trans ?_ (Finset.le_sup (Finset.mem_range.2 (show d2 - d1 - 1 < N by omega)))
    rw [show d2 - d1 - 1 + 1 = d2 - d1 by omega]
    obtain ⟨_, h2, _, _⟩ := scan_spec256996 e (d2 - d1) (N - (d2 - d1))
    show (S256996 e (d2 - d1) (d1 + m) - S256996 e (d2 - d1) d1).natAbs ≤
      ((scan e (d2 - d1) (N - (d2 - d1))).2.2 - (scan e (d2 - d1) (N - (d2 - d1))).2.1).toNat
    have x := h2 (d1 + m) (by omega)
    have y := h2 d1 (by omega)
    omega
  · unfold fast
    apply Finset.sup_le; intro j hj
    simp only [Finset.mem_range] at hj
    obtain ⟨_, h2, ⟨a, ha, h3⟩, ⟨b, hb, h4⟩⟩ := scan_spec256996 e (j + 1) (N - (j + 1))
    show ((scan e (j + 1) (N - (j + 1))).2.2 - (scan e (j + 1) (N - (j + 1))).2.1).toNat ≤ brute N e
    rcases le_total a b with hab | hab
    · have := lower256996 N e (j + 1) a b (by omega) hab hb (by omega)
      omega
    · have := lower256996 N e (j + 1) b a (by omega) hab ha (by omega)
      omega
