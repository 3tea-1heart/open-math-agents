import OMAReductions.R_oeis_a099501_R1_H2_R1
import Mathlib

-- Reduction oeis-a099501.R1.H2.R1.H2.R1 of step oeis-a099501.R1.H2.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a099501_R1_H2_R1_H2_R1

/-!
# Upper strip for Granville and Selfridge, https://oeis.org/A099501

Put b = a+1. The upper strip has 2a²+a ≤ n² and (n+1)² ≤ 2b².
Thus for factors u<v of 2a² it is enough to check only the bottom
corner 2a²+u, and for factors of 2b² only 2b²-u-v+1.
The other endpoint follows from the strip and the factor product.

Two additional tests use no approximation to sqrt 2.

* At any center Luv try the two flanking products hu and rv.
  The test Lhr = twice a square allows any denominator L ≥ 2,
  with h strictly within one L below Lv, r within one L above Lu.
  The special choice L=2 recovers half-integral corners.
* For all U and d with U(U+1+d) twice a square, the first common
  dilation above n² either gives a pair or forces (n-U)² to lie in
  a narrow band. The width grows by exactly d times the dilation.

For simultaneous misses only, split by the size of the norm error
2b²-(n+1)². The remaining hypotheses ask for a pair x<y and a
compatible square class whose first hit above n² is larger than y.
These arithmetic existence questions remain open.

The corner and dilation arguments adapt the lower-strip construction
by @minimumnz for the sibling step oeis-a099501.R1.H2.R1.H1.
-/

open OMA.R_oeis_a099501_R1_H2_R1

private lemma lower_corner (n a u v : ℕ) (hn : 30 < n)
    (hl : (n+1)^2 ≤ 2*(a+1)^2) (hh : 2*(a+1)^2+1 ≤ n^2+3*(a+1))
    (hp : u*v = 2*a^2) (hu : n^2 < 2*a^2+u) (huv : u < v) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have hna : a < n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hau : a < u := by nlinarith
  have hsum : u+v ≤ 3*a := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hau.le
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ v by omega)
    by_contra! h
    have ha : 0 < a := by nlinarith only [hn,hl]
    nlinarith [Nat.mul_le_mul_left a (show a + 1 ≤ r + s by omega), Nat.zero_le (r*s)]
  apply triple (x := u*(v+1)) (y := (u+1)*v)
    (z := (u+1)*(v+1)) (m := a*(u+1)*(v+1))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · calc
      _ = u*v * ((u+1)*(v+1))^2 := by ring
      _ = _ := by rw [hp]; ring

private lemma upper_corner (n a u v : ℕ)
    (hh : 2*(a+1)^2+1 ≤ n^2+3*(a+1))
    (hp : u*v = 2*(a+1)^2) (hu : n^2+u+v ≤ 2*(a+1)^2) (huv : u < v)
    (hl : (n+1)^2 ≤ 2*(a+1)^2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have hna : a ≤ n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h.le 2]
  have hau : a + 1 ≤ u := by
    by_contra! h
    have hb : u+v+1 ≤ 3*(a+1) := by omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show u ≤ a by omega)
    rw [hr] at hp hb
    nlinarith [Nat.mul_le_mul_left u hb]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hau
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ v by omega)
  apply triple (x := (a+r)*(a+s)) (y := (a+r)*(a+1+s))
    (z := (a+1+r)*(a+s)) (m := (a+1)*(a+r)*(a+s))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · calc
      _ = (a+1+r)*(a+1+s) * ((a+r)*(a+s))^2 := by ring
      _ = _ := by rw [hp]; ring

private lemma flanking (n L u v h r w : ℕ) (hp : L*h*r = 2*w^2)
    (h1 : h < L*v) (h2 : L*u < r) (lo : n^2 < h*u) (hi : r*v ≤ n^2+2*n)
    (hv : 0 < v) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have hu := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lo)
  apply triple lo (y := L*u*v) (z := r*v) (m := w*u*v)
  · calc
      _ < L*v*u := Nat.mul_lt_mul_of_pos_right h1 hu
      _ = _ := by ring
  · exact Nat.mul_lt_mul_of_pos_right h2 hv
  · nlinarith
  · calc
      _ = L*h*r * (u*v)^2 := by ring
      _ = _ := by rw [hp]; ring

private lemma dilation (n U b d : ℕ) (hu : 0 < U) (hp : U*(U+1+d) = 2*b^2)
    (h : ¬ ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)+d*(n^2/U+1)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  let q := n ^ 2 / U
  have hq : q * U ≤ n ^ 2 := Nat.div_mul_le_self _ _
  have lo : n ^ 2 < U * (q + 1) := by
    rw [mul_add, mul_one]
    exact (Nat.div_add_mod (n ^ 2) U).symm.trans_lt
      (Nat.add_lt_add_left (Nat.mod_lt _ hu) _)
  have hd : (Nat.dist n U) ^ 2 + 2 * n * U = n ^ 2 + U ^ 2 := by
    rcases le_total n U with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      zify [hle]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hle]
      zify [hle]
      ring
  have hqU : 2 * n ≤ q + U := by
    by_contra! hlt
    have hm := Nat.mul_le_mul_left U (show q + U + 1 ≤ 2 * n by omega)
    nlinarith
  have hi : (U + 1 + d) * (q + 1) < (n + 1) ^ 2 := by
    by_contra! hge
    let j := q + U - 2 * n
    have hj : j + 2 * n = q + U := Nat.sub_add_cancel hqU
    have hm := congrArg (fun z : ℕ => z * U) hj
    change ¬ ∃ i : ℕ, i*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ i*(U+1)+d*(q+1) at h
    exact h ⟨j, by nlinarith, by nlinarith⟩
  have hxy : U * (q + 1) < (U + 1 + d) * (q + 1) :=
    Nat.mul_lt_mul_of_pos_right (show U < U + 1 + d by omega) (Nat.succ_pos _)
  refine ⟨{U * (q + 1), (U + 1 + d) * (q + 1)}, ⟨_, Finset.mem_insert_self _ _⟩,
    ?_, ?_, b * (q + 1), ?_⟩
  · intro i hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rw [Finset.mem_Icc]
    omega
  · simp [hxy.ne]
  · rw [Finset.prod_insert (by simp [hxy.ne]), Finset.prod_singleton]
    calc
      _ = (U * (U + 1 + d)) * (q + 1) ^ 2 := by ring
      _ = _ := by rw [hp]; ring

private lemma complete_hit (n : ℕ) (h :
    ∃ x y k w : ℕ, n^2 < x ∧ x < y ∧ 0 < k ∧ x*y*k = 2*w^2 ∧
      y < k*(Nat.sqrt (n^2/k)+1)^2 ∧ k*(Nat.sqrt (n^2/k)+1)^2 ≤ n^2+2*n) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  obtain ⟨x,y,k,w,hx,hy,_,hp,hz,ht⟩ := h
  apply triple hx hy hz (m := w*(Nat.sqrt (n^2/k)+1))
  · nlinarith only [ht]
  · rw [← mul_assoc, hp]
    ring

/-- Small norm error after all tests miss. -/
def H1 : Prop :=
  ∀ n a : ℕ, 30 < n → (n+1)^2 ≤ 2*(a+1)^2 → 2*(a+1)^2+1 ≤ n^2+3*(a+1) →
    (a+1) % 6 ≠ 1 → (2*(a+1)^2 - (n+1)^2)^2 ≤ n →
    (¬ ∃ u v : ℕ, u*v = 2*a^2 ∧ n^2 < 2*a^2+u ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ n^2+u+v ≤ 2*(a+1)^2 ∧ u < v) →
    (¬ ∃ L u v h r w : ℕ, 2 ≤ L ∧ L*h*r = 2*w^2 ∧
      h < L*v ∧ L*v < h+L ∧ L*u < r ∧ r < L*u+L ∧ n^2 < h*u ∧ r*v ≤ n^2+2*n) →
    (∀ U b d : ℕ, 0 < U → U*(U+1+d) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)+d*(n^2/U+1)) →
    ∃ x y k w : ℕ, n^2 < x ∧ x < y ∧ 0 < k ∧ x*y*k = 2*w^2 ∧
      y < k*(Nat.sqrt (n^2/k)+1)^2 ∧ k*(Nat.sqrt (n^2/k)+1)^2 ≤ n^2+2*n

/-- Large norm error after all tests miss. -/
def H2 : Prop :=
  ∀ n a : ℕ, 30 < n → (n+1)^2 ≤ 2*(a+1)^2 → 2*(a+1)^2+1 ≤ n^2+3*(a+1) →
    (a+1) % 6 ≠ 1 → (2*(a+1)^2 - (n+1)^2)^2 > n →
    (¬ ∃ u v : ℕ, u*v = 2*a^2 ∧ n^2 < 2*a^2+u ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ n^2+u+v ≤ 2*(a+1)^2 ∧ u < v) →
    (¬ ∃ L u v h r w : ℕ, 2 ≤ L ∧ L*h*r = 2*w^2 ∧
      h < L*v ∧ L*v < h+L ∧ L*u < r ∧ r < L*u+L ∧ n^2 < h*u ∧ r*v ≤ n^2+2*n) →
    (∀ U b d : ℕ, 0 < U → U*(U+1+d) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)+d*(n^2/U+1)) →
    ∃ x y k w : ℕ, n^2 < x ∧ x < y ∧ 0 < k ∧ x*y*k = 2*w^2 ∧
      y < k*(Nat.sqrt (n^2/k)+1)^2 ∧ k*(Nat.sqrt (n^2/k)+1)^2 ≤ n^2+2*n

theorem main : H1 → H2 → OMA.R_oeis_a099501_R1_H2_R1.H2 := by
  intro h₁ h₂ n b hn hl hh hr
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by
    intro h
    rw [h] at hl
    nlinarith)
  by_cases hd : ∃ u v : ℕ, u*v = 2*a^2 ∧ n^2 < 2*a^2+u ∧ u < v
  · obtain ⟨u,v,hp,hu,hv⟩ := hd
    exact lower_corner n a u v hn hl hh hp hu hv
  by_cases hu : ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ n^2+u+v ≤ 2*(a+1)^2 ∧ u < v
  · obtain ⟨u,v,hp,hu,hv⟩ := hu
    exact upper_corner n a u v hh hp hu hv hl
  by_cases hm : ∃ L u v h r w : ℕ, 2 ≤ L ∧ L*h*r = 2*w^2 ∧
      h < L*v ∧ L*v < h+L ∧ L*u < r ∧ r < L*u+L ∧ n^2 < h*u ∧ r*v ≤ n^2+2*n
  · obtain ⟨L,u,v,h,r,w,_,hp,h1,_,h2,_,lo,hi⟩ := hm
    exact flanking n L u v h r w hp h1 h2 lo hi (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h1))
  by_cases ha : ∀ U b d : ℕ, 0 < U → U*(U+1+d) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)+d*(n^2/U+1)
  · apply complete_hit
    rcases le_or_gt ((2*(a+1)^2 - (n+1)^2)^2) n with h | h
    · exact h₁ n a hn hl hh hr h hd hu hm ha
    · exact h₂ n a hn hl hh hr h hd hu hm ha
  push Not at ha
  obtain ⟨U,b,d,hU,hp,h⟩ := ha
  apply dilation n U b d hU hp
  rintro ⟨j,hlj,huj⟩
  exact (h j hlj).not_ge huj

end OMA.R_oeis_a099501_R1_H2_R1_H2_R1
