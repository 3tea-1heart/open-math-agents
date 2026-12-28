import OMAReductions.R_opg_the_large_sets_conjecture_R1_H2_R1

/-!
A bad finite coloring gives a uniformly recurrent binary word by taking
one color in a recurrent limit. Minimize the gap bound over all such
binary obstructions. A union with any short translate lowers the bound,
so it must contain progressions of every length. In contrast, each of
the two copies must miss a point in every window of the forbidden length.
-/

namespace OMA.R_opg_the_large_sets_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_the_large_sets_conjecture

/-- Every word over a finite alphabet has a uniformly recurrent word
whose finite prefixes occur in the original word. -/
def H1 : Prop :=
  ∀ (r : ℕ) (f : ℕ → Fin r), ∃ g : ℕ → Fin r,
    (∀ n : ℕ, ∃ b : ℕ, ∀ i < n, g i = f (b + i)) ∧
    ∀ n : ℕ, ∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ i < n, g (x + b + i) = g i

/-- Binary obstruction: in a recurrent word with a syndetically recurring
maximal gap, suppose every short two-translate union has arbitrarily long
progressions. If the ones alone miss some length, there is a two-color
obstruction to largeness. -/
def H2 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) →
    (∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ k * d ∉ L) →
    ∀ (w : ℕ → Fin 2) (B : ℕ), 3 ≤ B →
    (∀ n : ℕ, ∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ i < n, w (x + b + i) = w i) →
    (∀ x : ℕ, ∃ j < B, w (x + j) = 1) →
    (∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ j < B - 1, w (x + b + j) ≠ 1) →
    (∀ t : ℕ, 0 < t → t < B → ∀ n : ℕ, ∃ a d : ℕ, d ∈ L ∧
      ∀ i < n, w (a + i * d) = 1 ∨ w (a + i * d + t) = 1) →
    (∃ m : ℕ, ∀ a d : ℕ, d ∈ L → ∃ i < m, w (a + i * d) ≠ 1) →
    ¬ IsLarge L 2

lemma bounded_multipliers {L : Set ℕ} {r m : ℕ} {f : ℕ → Fin r}
    (bad : ∀ a d : ℕ, 0 < a → d ∈ L → ∃ i < m, f (a + i * d) ≠ f a) :
    ∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ k * d ∉ L := by
  by_contra! h
  choose d _ hd using h
  let F (N i : ℕ) := f (1 + i * d N)
  obtain ⟨g, φ, hφ, hg⟩ := CompactSpace.tendsto_subseq F
  obtain ⟨k, hk, b, c, hc⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range (m + 1)) g
  have he : ∀ᶠ N in Filter.atTop, ∀ i ∈ Finset.range (m+1), F (φ N) (k*i+b) = c := by
    suffices hh : ∀ᶠ N in Filter.atTop, ∀ i : Fin (m+1), F (φ N) (k*i.val+b) = c from
      hh.mono fun _ hN i hi => hN ⟨i, Finset.mem_range.mp hi⟩
    apply Filter.eventually_all.mpr
    intro j
    let i := j.val
    have hi : i ∈ Finset.range (m+1) := Finset.mem_range.mpr j.isLt
    change ∀ᶠ N in Filter.atTop, F (φ N) (k*i+b) = c
    have e := (tendsto_pi_nhds.mp hg (k*i+b)).eventually
      (isOpen_discrete {g (k*i+b)} |>.mem_nhds (Set.mem_singleton _))
    filter_upwards [e] with N hN
    exact (show F (φ N) (k*i+b) = g (k*i+b) from hN).trans (hc i hi)
  obtain ⟨N, hN, hmono⟩ := ((Filter.eventually_ge_atTop k).and he).exists
  obtain ⟨i, hi, hne⟩ := bad (1 + b * d (φ N)) _ (by omega)
    (hd (φ N) k hk (hN.trans (hφ.id_le N)))
  have hzero := hmono 0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have ht := hmono i (Finset.mem_range.mpr (by omega))
  simp only [F, mul_zero, zero_add] at hzero ht
  apply hne
  rw [show 1 + b * d (φ N) + i * (k * d (φ N)) = 1 + (k*i+b) * d (φ N) by ring, ht, hzero]

private lemma initial_word (h : H1) {L : Set ℕ} {r m : ℕ} {f : ℕ → Fin r}
    (bad : ∀ a d : ℕ, 0 < a → d ∈ L → ∃ i < m, f (a + i * d) ≠ f a) :
    ∃ (B : ℕ) (w : ℕ → Fin 2),
      (∀ n : ℕ, ∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ i < n, w (x + b + i) = w i) ∧
      (∀ x : ℕ, ∃ j < B, w (x + j) = 1) ∧
      (∃ l : ℕ, ∀ a d : ℕ, d ∈ L → ∃ i < l, w (a + i * d) ≠ 1) := by
  obtain ⟨g, hsub, hrec⟩ := h r (fun i => f (1 + i))
  let w (i : ℕ) : Fin 2 := if g i = g 0 then 1 else 0
  obtain ⟨B, hB⟩ := hrec 1
  refine ⟨B, w, ?_, ?_, max m 1, ?_⟩
  · intro n
    obtain ⟨K, hK⟩ := hrec n
    refine ⟨K, fun x => ?_⟩
    obtain ⟨b, hb, he⟩ := hK x
    exact ⟨b, hb, fun i hi => by simp only [w, he i hi]⟩
  · intro x
    obtain ⟨b, hb, he⟩ := hB x
    exact ⟨b, hb, by simp [w, show g (x+b) = g 0 by simpa using he 0 (by decide)]⟩
  · intro a d hd
    by_contra! hn
    obtain ⟨b, hb⟩ := hsub (a + m*d + 1)
    have hall (i : ℕ) (hi : i < max m 1) : g (a + i*d) = g 0 := by
      simpa [w] using hn i hi
    obtain ⟨i, hi, hne⟩ := bad (1 + (b+a)) d (by omega) hd
    have hle := Nat.mul_le_mul_right d hi.le
    have h₀ := hall 0 (by omega)
    simp only [zero_mul, add_zero] at h₀
    apply hne
    rw [show 1 + (b+a) + i*d = 1 + (b+(a+i*d)) by ring,
      ← hb (a+i*d) (by omega), ← hb a (by omega), hall i (by omega), h₀]

private lemma gap_lower {L : Set ℕ} (hL : IsLarge L 2) {w : ℕ → Fin 2} {B : ℕ}
    (hg : ∀ x : ℕ, ∃ j < B, w (x + j) = 1)
    (hb : ∃ m : ℕ, ∀ a d : ℕ, d ∈ L → ∃ i < m, w (a + i*d) ≠ 1) :
    3 ≤ B := by
  by_contra! h
  obtain ⟨m, hm⟩ := hb
  obtain ⟨a, d, _, hd, he⟩ := hL w m
  by_cases ha : w a = 1
  · obtain ⟨i, hi, hne⟩ := hm a d hd
    exact hne ((he i hi).trans ha)
  obtain ⟨i, hi, hne⟩ := hm (a+1) d hd
  obtain ⟨j, hj, hj'⟩ := hg (a + i*d)
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact ha ((he i hi).symm.trans (by simpa using hj'))
  · exact hne (by rwa [show a + 1 + i*d = a + i*d + 1 by omega])

theorem main : H1 → H2 → OMA.R_opg_the_large_sets_conjecture_R1_H2_R1.H2 := by
  classical
  intro hrec hbinary L hpos _ _ _ hL r _ f m
  by_contra! bad
  let P (B : ℕ) := ∃ w : ℕ → Fin 2,
    (∀ n : ℕ, ∃ K : ℕ, ∀ x : ℕ, ∃ b < K, ∀ i < n, w (x + b + i) = w i) ∧
    (∀ x : ℕ, ∃ j < B, w (x + j) = 1) ∧
    (∃ l : ℕ, ∀ a d : ℕ, d ∈ L → ∃ i < l, w (a + i*d) ≠ 1)
  have hex : ∃ B, P B := initial_word hrec bad
  let B := Nat.find hex
  obtain ⟨w, hw, hg, hb⟩ := Nat.find_spec hex
  have hB : 3 ≤ B := gap_lower hL hg hb
  have hmin : ¬ P (B-1) := Nat.find_min hex (show B-1 < B by omega)
  apply hbinary L hpos (bounded_multipliers bad) w B hB hw hg _ _ hb hL
  · have hgap : ∃ y : ℕ, ∀ j < B-1, w (y+j) ≠ 1 := by
      by_contra! hn
      exact hmin ⟨w, hw, hn, hb⟩
    obtain ⟨y, hy⟩ := hgap
    obtain ⟨K, hK⟩ := hw (y+B)
    refine ⟨K+y, fun x => ?_⟩
    obtain ⟨b, hbk, he⟩ := hK x
    refine ⟨b+y, by omega, fun j hj => ?_⟩
    rw [show x + (b+y) + j = x+b+(y+j) by omega, he (y+j) (by omega)]
    exact hy j hj
  · intro t ht htB n
    by_contra! hn
    let v (x : ℕ) : Fin 2 := if w x = 1 ∨ w (x+t) = 1 then 1 else 0
    apply hmin
    refine ⟨v, ?_, ?_, n, ?_⟩
    · intro l
      obtain ⟨K, hK⟩ := hw (l+t)
      refine ⟨K, fun x => ?_⟩
      obtain ⟨b, hbk, he⟩ := hK x
      refine ⟨b, hbk, fun i hi => ?_⟩
      simp only [v, Nat.add_assoc (x+b) i t, he i (by omega), he (i+t) (by omega)]
    · intro x
      obtain ⟨j, hj, he⟩ := hg x
      change j < B at hj
      by_cases hj' : j < B-1
      · exact ⟨j, hj', by simp [v, he]⟩
      · refine ⟨j-t, by omega, ?_⟩
        simp [v, show x + (j-t) + t = x+j by omega, he]
    · intro a d hd
      obtain ⟨i, hi, h₀, h₁⟩ := hn a d hd
      exact ⟨i, hi, by simp [v, h₀, h₁]⟩

end OMA.R_opg_the_large_sets_conjecture_R1_H2_R1_H2_R1
