import OMAReductions.R_arxiv_2107_03197_R1

/-!
Scale the base so that the endpoints are at ±C². The third vertex has
abscissa A² − B² and squared height Y given by the area product.
The two sides and three medians give integral distances to five points.
Factor each difference of squares using the same Y.
-/

namespace OMA.R_arxiv_2107_03197_R1_H2_R1

/-- Encode an integral distance by a positive complementary divisor pair. -/
def H1 : Prop :=
  ∀ Y t : ℤ, 0 < Y → IsSquare (t^2 + Y) →
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u*v = Y ∧ v-u = 2*t

/-- Among signed differences of complementary divisors of a square,
a three-term progression cannot extend at both triple offsets. -/
def H2 : Prop :=
  ∀ Y : ℤ, 0 < Y → IsSquare Y →
    let D := {z : ℤ | ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u*v = Y ∧ v-u = z}
    ∀ x d : ℤ, 0 < d → x ∈ D → x-d ∈ D → x+d ∈ D →
      x-3*d ∈ D → x+3*d ∉ D

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R1.H2 := by
  rintro pairs obstruction ⟨A,B,C,hA,hAB,hBC,ht,_,_,hY,hU,hV,hW⟩
  rw [Rat.isSquare_intCast_iff] at hY hU hV hW
  let a : ℤ := A
  let b : ℤ := B
  let c : ℤ := C
  let x := a^2 - b^2
  let d := c^2
  let Y := (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)
  have ha : 0 < a := by dsimp [a,b,c]; exact_mod_cast hA
  have hab : a ≤ b := by dsimp [a,b,c]; exact_mod_cast hAB
  have hbc : b ≤ c := by dsimp [a,b,c]; exact_mod_cast hBC
  have ht' : c < a+b := by dsimp [a,b,c]; exact_mod_cast ht
  have pos : 0 < Y :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hd : 0 < d := pow_pos (by omega : 0 < c) _
  have mid : IsSquare (x^2 + Y) := by
    rw [show x^2 + Y = c^2 * (2*a^2 + 2*b^2 - c^2) by unfold x Y; ring]
    exact (IsSquare.sq c).mul hW
  have left : IsSquare ((x-d)^2 + Y) := by
    rw [show (x-d)^2 + Y = (2*b*c)^2 by unfold x d Y; ring]
    exact IsSquare.sq _
  have right : IsSquare ((x+d)^2 + Y) := by
    rw [show (x+d)^2 + Y = (2*a*c)^2 by unfold x d Y; ring]
    exact IsSquare.sq _
  have farL : IsSquare ((x-3*d)^2 + Y) := by
    rw [show (x-3*d)^2 + Y = (2*c)^2 * (2*b^2 + 2*c^2 - a^2) by unfold x d Y; ring]
    exact (IsSquare.sq _).mul hU
  have farR : IsSquare ((x+3*d)^2 + Y) := by
    rw [show (x+3*d)^2 + Y = (2*c)^2 * (2*a^2 + 2*c^2 - b^2) by unfold x d Y; ring]
    exact (IsSquare.sq _).mul hV
  apply obstruction Y pos hY (2*x) (2*d) (by omega) (pairs Y x pos mid)
  · rw [← mul_sub]
    exact pairs Y _ pos left
  · rw [← mul_add]
    exact pairs Y _ pos right
  · rw [show 2*x-3*(2*d) = 2*(x-3*d) by ring]
    exact pairs Y _ pos farL
  · rw [show 2*x+3*(2*d) = 2*(x+3*d) by ring]
    exact pairs Y _ pos farR

end OMA.R_arxiv_2107_03197_R1_H2_R1
