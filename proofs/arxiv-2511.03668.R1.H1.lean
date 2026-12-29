import OMAReductions.R_arxiv_2511_03668_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Borsuk's conjecture on two-distance sets (`arxiv-2511.03668.R1.H1`)

Kelly's 1947 theorem: every two-distance set in `ℝ²` has at most `5` points.

Proof outline:
1. By pigeonhole on the distances from one point, a `6`-point two-distance set contains an
   equilateral triangle `p q r`, of side `s` (lemma `triangle`).
2. Identify `ℝ²` with `ℂ` and normalize the triangle to `0, 1, w`, and let `g x y` be the squared
   distance of the images of `x` and `y`. The squared distances of any point to the three vertices
   satisfy the quadratic relation `Q x y z + 1 = x + y + z` (the vanishing of the Cayley-Menger
   determinant), and three times the squared distance of two points is the same quadratic form `Q`
   of the differences (`planar`).
3. For two further points every one of these squared distances is `1` or `R`, which is impossible
   (lemma `num`).
-/

namespace OMA.Proof_arxiv_2511_03668_R1_H1

/-- The quadratic form appearing in the Cayley-Menger determinant of an equilateral triangle. -/
def Q (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2 - x * y - x * z - y * z

/-- A normalized squared distance of a two-distance set: `1`, or the other value `R`. -/
def P (R v : ℝ) : Prop := v = 1 ∨ v = R ∧ R ≠ 0

lemma num {R d x y z x' y' z' : ℝ}
    (hx : P R x) (hy : P R y) (hz : P R z) (hx' : P R x') (hy' : P R y') (hz' : P R z') (hd : P R d)
    (h : Q x y z + 1 = x + y + z) (h' : Q x' y' z' + 1 = x' + y' + z')
    (hD : Q (x - x') (y - y') (z - z') = 3 * d) : False := by
  unfold P Q at *
  rcases hx, hy, hz with ⟨rfl | ⟨rfl, _⟩, rfl | ⟨rfl, _⟩, rfl | ⟨rfl, _⟩⟩ <;> grind

lemma triangle (X : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 6 ≤ X.card)
    (a b : ℝ) (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ p ∈ X, ∃ q ∈ X, ∃ r ∈ X, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      dist p r = dist p q ∧ dist q r = dist p q := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨c, hc, hS⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := X.erase v)
    (t := {a, b}) (f := dist v) (n := 2) (fun w hw => by simp at hw ⊢; exact h2 v hv w hw.2 (Ne.symm hw.1))
    (by have := Finset.card_erase_of_mem hv; have := Finset.card_le_two (a := a) (b := b); omega)
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 hS
  simp at hc hp hq hr
  by_contra H
  push Not at H
  have key : ∀ x y, (x ≠ v ∧ x ∈ X) ∧ dist v x = c → (y ≠ v ∧ y ∈ X) ∧ dist v y = c → x ≠ y →
      dist x y = a + b - c := by
    intro x y hx hy h
    have := H v hv x hx.1.2 y hy.1.2 hx.1.1.symm hy.1.1.symm h (by rw [hx.2, hy.2])
    have := h2 x hx.1.2 y hy.1.2 h
    grind
  exact H p hp.1.2 q hq.1.2 r hr.1.2 hpq hpr hqr (by rw [key p r hp hr hpr, key p q hp hq hpq])
    (by rw [key q r hq hr hqr, key p q hp hq hpq])

end OMA.Proof_arxiv_2511_03668_R1_H1

open OMA.Proof_arxiv_2511_03668_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2511_03668_R1.H1 := by
  intro X hcard ⟨a, b, h2⟩
  obtain ⟨p, hp, q, hq, r, hr, hpq, -, -, h13, h23⟩ := triangle X hcard a b h2
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1
    (by grind [Finset.le_card_sdiff, Finset.card_le_three] : 1 < (X \ {p, q, r}).card)
  simp at hu hv
  set s := dist p q
  have hs0 : s ≠ 0 := dist_ne_zero.2 hpq
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f x := (e x - e p) / (e q - e p)
  let g x y := Complex.normSq (f x - f y)
  have hg x y : g x y = (dist x y / s) ^ 2 := by
    simp only [g, f, Complex.normSq_eq_norm_sq, ← sub_div, sub_sub_sub_cancel_right, norm_div,
      ← dist_eq_norm, e.dist_map, dist_comm q, s]
  have pair x (hx : x ∈ X) y (hy : y ∈ X) (h : x ≠ y) : P (((a + b - s) / s) ^ 2) (g x y) := by
    have := dist_ne_zero.2 h
    have := h2 p hp q hq hpq
    have := h2 x hx y hy h
    rw [hg]
    unfold P
    grind
  have h0 : f p = 0 := by simp [f]
  have h1 : f q = 1 := div_self (sub_ne_zero.2 (e.injective.ne hpq.symm))
  have w1 : g r p = 1 := by rw [hg, dist_comm, h13, div_self hs0, one_pow]
  have w2 : g r q = 1 := by rw [hg, dist_comm, h23, div_self hs0, one_pow]
  have planar x y : Q (g x p) (g x q) (g x r) + 1 = g x p + g x q + g x r ∧
      Q (g x p - g y p) (g x q - g y q) (g x r - g y r) = 3 * g x y := by
    simp only [g, h0, h1, Q, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im] at w1 w2 ⊢
    grind
  have U := pair u hu.1
  have V := pair v hv.1
  exact num (U p hp hu.2.1) (U q hq hu.2.2.1) (U r hr hu.2.2.2) (V p hp hv.2.1)
    (V q hq hv.2.2.1) (V r hr hv.2.2.2) (U v hv.1 huv) (planar u v).1 (planar v u).1 (planar u v).2
