import OMAReductions.R_g_thomasse_charbit_R1_H2_R1

-- Reduction g-thomasse-charbit.R1.H2.R1.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1
open Finset

/-- An uncoloured short predecessor system, allowing one extra vertex. -/
def H1 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card ≤ t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v

/-- In the tight case only, colour arcs which co-occur in a minimum
predecessor system differently. Can this be done using just t+1 colours? -/
def H2 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    (∀ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty →
      (∀ v ∈ S, p v ∈ S ∧ p v ∈ D v) → t+1 ≤ S.card) →
    (∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card = t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v) →
    ∀ (k : ℕ) (J : Finset (Fin k)), J.card = t+1 →
    ¬ ∃ C : Fin N → Fin N → Fin k, (∀ u v, C u v ∈ J) ∧
      ∀ (S : Finset (Fin N)) (p : Fin N → Fin N), S.card = t+1 →
        (∀ v ∈ S, p v ∈ S ∧ p v ∈ D v) → Set.InjOn (fun v => C (p v) v) ↑S

theorem main : H1 → H2 → OMA.R_g_thomasse_charbit_R1_H2_R1.H1 := by
  intro small tight t N d k ht hn hd D reg J hj B cap
  obtain ⟨j, hj'⟩ := card_pos.mp (show 0 < J.card by omega)
  have extend (u v : Fin N) : ∃ c ∈ J, u ∈ D v → ∀ i ∈ J, i ∈ B u v → c = i := by
    by_cases h : ∃ i ∈ J, i ∈ B u v
    · obtain ⟨a, ha, hab⟩ := h
      exact ⟨a, ha, fun e i _ hi => card_le_one.mp (cap v u e) a hab i hi⟩
    · exact ⟨j, hj', fun _ i hi hb => (h ⟨i, hi, hb⟩).elim⟩
  choose C palette agrees using extend
  by_contra fail
  have lower (S : Finset (Fin N)) (p : Fin N → Fin N) (ne : S.Nonempty)
      (sys : ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v) :
      t+1 ≤ (S.image (fun v => C (p v) v)).card := by
    rw [← hj]
    apply card_le_card
    intro i hi
    by_contra miss
    apply fail
    refine ⟨i, hi, S, ne, fun v hv => ⟨p v, (sys v hv).1, (sys v hv).2, ?_⟩⟩
    intro hit
    exact miss (mem_image.mpr ⟨v, hv, agrees _ _ (sys v hv).2 i hi hit⟩)
  have bound (S : Finset (Fin N)) (p : Fin N → Fin N) (ne : S.Nonempty)
      (sys : ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v) : t+1 ≤ S.card :=
    (lower S p ne sys).trans card_image_le
  obtain ⟨T, q, hT, size, hq⟩ := small t N d ht hn hd D reg
  have eq := size.antisymm (bound T q hT hq)
  apply tight t N d ht hn hd D reg bound ⟨T, q, hT, eq, hq⟩ k J hj
  refine ⟨C, palette, ?_⟩
  intro S p hs sys
  have ne : S.Nonempty := card_pos.mp (by omega)
  exact card_image_iff.mp (card_image_le.antisymm (hs.le.trans (lower S p ne sys)))

end OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1

