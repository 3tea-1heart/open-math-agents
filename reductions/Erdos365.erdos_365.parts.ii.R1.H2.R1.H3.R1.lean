import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1_H2_R1

/-!
For @bennybuoy's discriminant step, pass to the fundamental positive
norm-one unit. Separate conductors already dividing its second coordinate
from those requiring a proper power. The latter pay for the index in
the height bound. All divisibilities below include the prime two.
-/
namespace OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1
open Pell Pell.Solution₁

def H1 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ S : Finset ℕ, S.card ≤ m ^ k ∧
      ∀ d : ℕ, Squarefree d → ∀ a : Solution₁ (d : ℤ), IsFundamental a →
        a.x ≤ 2 * 2 ^ m + 1 → (d : ℤ) ∣ a.y → d ∈ S

def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ S : Finset ℕ, S.card ≤ m ^ k ∧
      ∀ d : ℕ, Squarefree d → ∀ a : Solution₁ (d : ℤ), IsFundamental a →
        ¬ (d : ℤ) ∣ a.y → ∀ r : ℕ, 2 ≤ r → a.x ^ r ≤ 2 * 2 ^ m + 1 →
          (d : ℤ) ∣ (r : ℤ) * a.y → d ∈ S

/-- Modulo d, the product of the coordinates is additive on norm-one units. -/
lemma add_coord {d : ℤ} (a b : Solution₁ d) :
    d ∣ (a*b).x * (a*b).y - a.x*a.y - b.x*b.y := by
  rw [x_mul, y_mul]
  refine ⟨2 * (a.x*a.y*b.y^2 + b.x*b.y*a.y^2), ?_⟩
  linear_combination b.x*b.y * a.prop + a.x*a.y * b.prop

lemma index_dvd {d : ℤ} (a : Solution₁ d) (r : ℕ) :
    d ∣ (a^r).y ↔ d ∣ (r : ℤ)*a.y := by
  have aux (n : ℕ) : d ∣ (a^n).x * (a^n).y - (n : ℤ)*a.x*a.y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have he : (a^n*a).x * (a^n*a).y - ((n : ℤ)+1)*a.x*a.y =
          ((a^n*a).x * (a^n*a).y - (a^n).x*(a^n).y - a.x*a.y) +
          ((a^n).x*(a^n).y - (n : ℤ)*a.x*a.y) := by ring
      rw [he]
      exact dvd_add (add_coord (a^n) a) ih
  have cancel (b : Solution₁ d) (z : ℤ) (h : d ∣ b.x*z) : d ∣ z := by
    have e : z = b.x * (b.x*z) - d*(b.y^2*z) := by
      linear_combination -z * b.prop
    exact e.symm ▸ dvd_sub (dvd_mul_of_dvd_right h b.x) (dvd_mul_right d _)
  constructor
  · intro h
    apply cancel a
    rw [show a.x * ((r : ℤ)*a.y) = (a^r).x*(a^r).y -
      ((a^r).x*(a^r).y - (r : ℤ)*a.x*a.y) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h (a^r).x) (aux r)
  · intro h
    apply cancel (a^r)
    rw [show (a^r).x*(a^r).y = ((a^r).x*(a^r).y - (r : ℤ)*a.x*a.y) +
      a.x*((r : ℤ)*a.y) by ring]
    exact dvd_add (aux r) (dvd_mul_of_dvd_right h a.x)

lemma growth {d : ℤ} {a : Solution₁ d} (ha : IsFundamental a) (r : ℕ) :
    a.x ^ r ≤ (a ^ r).x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, x_mul]
    have hy : 0 ≤ (a^r).y := by
      cases r with
      | zero => simp
      | succ i => exact (y_pow_succ_pos ha.x_pos ha.2.1 i).le
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ih ha.x_pos.le)
      (mul_nonneg ha.d_pos.le (mul_nonneg hy ha.2.1.le))

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1.H3 := by
  rintro ⟨k,M,h⟩ ⟨l,N,g⟩
  refine ⟨max k l + 1, max 2 (max M N), fun m hm => ?_⟩
  obtain ⟨S,hs,hs'⟩ := h m (by omega)
  obtain ⟨T,ht,ht'⟩ := g m (by omega)
  refine ⟨S ∪ T, ?_, ?_⟩
  · calc
      _ ≤ S.card + T.card := Finset.card_union_le _ _
      _ ≤ m ^ max k l + m ^ max k l := Nat.add_le_add
        (hs.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        (ht.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      _ ≤ _ := by rw [← mul_two, pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  intro d n y hd hn hn' e
  have hd0 : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  have eq : (n : ℤ) * (n + 1) = (d : ℤ)^3 * (y : ℤ)^2 := by exact_mod_cast e
  let b : Solution₁ (d : ℤ) := mk (2*n+1) (2*d*y) (by linear_combination 4 * eq)
  have bx : 1 < b.x := by simp only [b, x_mk]; omega
  have by0 : 0 ≤ b.y := by simp only [b, y_mk]; positivity
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare hd0 (d_nonsquare_of_one_lt_x bx)
  obtain ⟨r,hr⟩ := ha.eq_pow_of_nonneg (by omega : 0 < b.x) by0
  have cap : b.x ≤ 2 * 2 ^ m + 1 := by
    simp only [b,x_mk]
    gcongr
    exact_mod_cast hn'
  have div : (d : ℤ) ∣ (a^r).y := by
    rw [← hr]
    exact ⟨2*y, by simp only [b,y_mk]; ring⟩
  rw [Finset.mem_union]
  by_cases h0 : (d : ℤ) ∣ a.y
  · exact Or.inl (hs' d hd a ha ((ha.2.2 bx).trans cap) h0)
  right
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    interval_cases r
    · simp [hr] at bx
    · exact h0 (by simpa using div)
  exact ht' d hd a ha h0 r hr2 ((growth ha r).trans (hr ▸ cap : (a^r).x ≤ _))
    ((index_dvd a r).mp div)

end OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1
