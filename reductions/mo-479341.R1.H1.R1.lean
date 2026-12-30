import OMAReductions.R_mo_479341_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_479341_R1_H1_R1

open OMA.S_mo_479341 MvPolynomial Finset

-- It suffices to realize each irreducible factor as the determinant of a
-- rational compression, up to a rational scalar. This step only concerns
-- polynomial factors and rational matrices. Rotation and reflection give
-- explicit candidates for the columns of the compression.
def H1 : Prop := ∀ n, ∀ g : Sym, Irreducible g → g ∣ (meander n).det →
  ∃ (k : ℕ) (B : Matrix (Matching n) (Fin k) ℚ) (q : ℚ),
    q ≠ 0 ∧ g = C q * (Matrix.det (fun i j : Fin k => ∑ a, ∑ b, C (B a i * B b j) * meander n a b))

def H2 : Prop := ∀ n k, ∀ B : Matrix (Matching n) (Fin k) ℚ,
  SchurPositive (Matrix.det (fun i j : Fin k => ∑ a, ∑ b, C (B a i * B b j) * meander n a b))

theorem schurPositive_scale {q : ℚ} (hq : 0 ≤ q) {f : Sym} (hf : SchurPositive f) :
    SchurPositive (C q * f) := by
  obtain ⟨ts, ht, rfl⟩ := hf
  refine ⟨ts.map (fun t => (q * t.1, t.2)), ?_, ?_⟩
  · intro t h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ⟨mul_nonneg hq (ht _ hv).1, (ht _ hv).2⟩
  · rw [List.map_map]
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_mul, mul_add, mul_assoc]
      rw [ih (fun v hv => ht v (List.mem_cons_of_mem _ hv))]

theorem main : H1 → H2 → OMA.R_mo_479341_R1.H1 := by
  intro hr hp n g hi hd
  obtain ⟨k, B, q, _, rfl⟩ := hr n g hi hd
  rcases le_total 0 q with h | h
  · exact Or.inl (schurPositive_scale h (hp _ _ B))
  · exact Or.inr (by simpa only [map_neg, neg_mul] using
      schurPositive_scale (neg_nonneg.mpr h) (hp _ _ B))

end OMA.R_mo_479341_R1_H1_R1
