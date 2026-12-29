import OMAReductions.R_erdos_301_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

open Finset

namespace TotientTiles

/-- Each complete block contributes exactly one totient. -/
lemma blocks (D k : ℕ) :
    ((Ico 1 (1 + k * D)).filter (fun d => D.Coprime d)).card = k * D.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← add_assoc,
      ← Ico_union_Ico_eq_Ico (Nat.le_add_right 1 (k * D)) (Nat.le_add_right _ D),
      filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ico_disjoint_Ico_consecutive _ _ _)

/-- Counting the complete periods up to N/s loses at most φ(D), even when s > N. -/
lemma one_mark (D N s : ℕ) (hD : 0 < D) (hs : 0 < s) :
    (D.totient : ℝ) / D * (1 / s) * N ≤
      ((((Icc 1 N).filter (fun d => d.Coprime D)).filter
        (fun d => s ≤ N / d)).card : ℝ) + D.totient := by
  let k := N / (D * s)
  have full : k * D * s ≤ N := by
    rw [mul_assoc]
    exact Nat.div_mul_le_self _ _
  have sub : (Ico 1 (1 + k * D)).filter (fun d => D.Coprime d) ⊆
      ((Icc 1 N).filter (fun d => d.Coprime D)).filter (fun d => s ≤ N / d) := by
    intro d hd
    obtain ⟨h, hc⟩ := mem_filter.mp hd
    obtain ⟨hd, hu⟩ := mem_Ico.mp h
    have hprod := (Nat.mul_le_mul_right s (show d ≤ k * D by omega)).trans full
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hd, (Nat.le_mul_of_pos_right d hs).trans hprod⟩, hc.symm⟩,
      (Nat.le_div_iff_mul_le hd).mpr ((mul_comm s d).le.trans hprod)⟩
  have hcard := card_le_card sub
  rw [blocks] at hcard
  have hnext : (N : ℝ) ≤ (k + 1 : ℝ) * (D * (s : ℝ)) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.mul_pos hD hs)).mp (Nat.lt_succ_self k) |>.le
  calc
    _ ≤ (D.totient : ℝ) / D * (1 / s) * ((k + 1 : ℝ) * (D * (s : ℝ))) :=
      mul_le_mul_of_nonneg_left hnext (by positivity)
    _ = (k : ℝ) * D.totient + D.totient := by field_simp
    _ ≤ _ := add_le_add_left (by exact_mod_cast hcard) _

end TotientTiles

theorem OMA.solution : OMA.R_erdos_301_R1_H2_R1.H2 := by
  intro D hD T hT N
  let R := (Icc 1 N).filter (fun d => d.Coprime D)
  have swap : (∑ d ∈ R, (T.filter (fun s => s ≤ N / d)).card) =
      ∑ s ∈ T, (R.filter (fun d => s ≤ N / d)).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [swap, Nat.cast_sum, mul_sum, sum_mul, mul_comm (D : ℝ),
    ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hpos := Nat.pos_of_mem_divisors (hT hs)
  exact (TotientTiles.one_mark D N s hD hpos).trans
    (add_le_add_right (by exact_mod_cast Nat.totient_le D) _)
