import OMAReductions.R_PartitionParity_ono_polynomial_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Prove the parity identity via a finite, centered Gaussian sum. The two
rows a and b implement the two Pascal steps. In characteristic two the
product on the right cancels with two truncated partition series. For
each fixed coefficient only finitely many triangular shifts survive.
-/

namespace CenteredGauss

open Finset

variable {R : Type*} [CommRing R]

def tri (j : ℕ) := j * (j + 1) / 2

lemma tri_step (j : ℕ) : tri (j+1) = tri j + (j+1) := by
  unfold tri
  rw [show (j+1)*(j+1+1) = j*(j+1) + (j+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- Gaussian coefficient of index u in row u + v. -/
def box (A P : ℕ → R) (u v : ℕ) : R := A (u+v) * P u * P v

variable (x : R) (A P : ℕ → R)
  (ha : ∀ n, A (n+1) = A n * (1 - x^(n+1)))
  (hp : ∀ n, (1 - x^(n+1)) * P (n+1) = P n)

lemma symm_box (u v : ℕ) : box A P u v = box A P v u := by
  unfold box
  rw [Nat.add_comm u v]
  ring

include ha hp in
lemma box_step (u v : ℕ) :
    box A P (u+1) (v+1) = box A P u (v+1) + x^(u+1) * box A P (u+1) v := by
  unfold box
  rw [show u+1+(v+1) = u+v+1+1 by omega, show u+1+v = u+v+1 by omega,
    ← Nat.add_assoc u v 1, ha (u+v+1), ← hp v, ← hp u,
    show x^(u+v+1+1) = x^(u+1)*x^(v+1) by rw [← pow_add]; congr 1; omega]
  ring

def a (n j : ℕ) : R := x^(tri j) * box A P (n-j) (n+1+j)
def b (n j : ℕ) : R := x^(tri j) * box A P (n-j) (n+j)

include ha hp in
lemma step1 (n j : ℕ) (hj : j ≤ n) :
    a x A P (n+1) j = b x A P (n+1) j + x^(n+1) * b x A P (n+1) (j+1) := by
  unfold a b
  rw [show n+1-j = n-j+1 by omega, show n+1-(j+1) = n-j by omega,
    show n+1+1+j = n+1+j+1 by omega, ← Nat.add_assoc (n+1) j 1,
    symm_box A P (n-j+1) (n+1+j+1), box_step x A P ha hp,
    symm_box A P (n+1+j+1) (n-j), symm_box A P (n+1+j) (n-j+1), tri_step,
    pow_add x (tri j), show x^(n+1+j+1) = x^(n+1)*x^(j+1) by rw [← pow_add, Nat.add_assoc (n+1) j 1]]
  ring

include ha hp in
lemma step2 (n j : ℕ) (hj : j < n) :
    b x A P (n+1) (j+1) = a x A P n (j+1) + x^(n+1) * a x A P n j := by
  unfold a b
  rw [show n+1-(j+1) = n-(j+1)+1 by omega, show n-j = n-(j+1)+1 by omega,
    ← Nat.add_assoc (n+1) j 1, box_step x A P ha hp, tri_step, pow_add,
    show x^(n+1) = x^(j+1)*x^(n-(j+1)+1) by rw [← pow_add]; congr 1; omega]
  ring

variable (h0 : A 0 = 1) (h1 : P 0 = 1)

include ha hp h0 h1 in
lemma cancel (n : ℕ) : A n * P n = 1 := by
  induction n with
  | zero => simp [h0,h1]
  | succ n ih => rw [ha, mul_assoc, hp, ih]

include ha hp h0 h1 in
lemma edge (v : ℕ) : box A P 0 v = 1 := by
  simp [box, h1, cancel x A P ha hp h0 h1]

include ha hp h0 h1 in
lemma grow (n : ℕ) :
    (∑ j ∈ range (n+2), a x A P (n+1) j) =
    (1 + x^(n+1))^2 * ∑ j ∈ range (n+1), a x A P n j := by
  have right : a x A P (n+1) (n+1) = b x A P (n+1) (n+1) := by
    simp [a,b,edge x A P ha hp h0 h1]
  have last : b x A P (n+1) (n+1) = x^(n+1) * a x A P n n := by
    simp [a,b,edge x A P ha hp h0 h1,tri_step,pow_add,mul_comm]
  have mid : b x A P (n+1) 0 = (1 + x^(n+1)) * a x A P n 0 := by
    simp only [b,a, Nat.sub_zero,Nat.add_zero,box_step x A P ha hp n n,
      symm_box A P (n+1) n]
    ring
  have r1 : (∑ j ∈ range (n+2), a x A P (n+1) j) =
      (∑ j ∈ range (n+2), b x A P (n+1) j) +
      x^(n+1) * ∑ j ∈ range (n+1), b x A P (n+1) (j+1) := by
    rw [sum_range_succ _ (n+1), sum_range_succ (b x A P (n+1)) (n+1),
      right, add_right_comm _ (b x A P (n+1) (n+1)), mul_sum, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun j hj => step1 x A P ha hp n j
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have r2 : (∑ j ∈ range (n+1), b x A P (n+1) (j+1)) =
      (∑ j ∈ range n, a x A P n (j+1)) +
        x^(n+1) * ∑ j ∈ range (n+1), a x A P n j := by
    rw [sum_range_succ, last, sum_range_succ (a x A P n), mul_add, ← add_assoc,
      mul_sum, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun j hj => step2 x A P ha hp n j (mem_range.mp hj))
  rw [r1, sum_range_succ' (b x A P (n+1)), mid, r2, sum_range_succ' (a x A P n)]
  ring

include ha hp h0 h1 in
theorem finite_gauss (n : ℕ) :
    (∑ j ∈ range (n+1), a x A P n j) = (∏ i ∈ range n, (1 + x^(i+1)))^2 := by
  induction n with
  | zero => simp [a,tri,edge x A P ha hp h0 h1]
  | succ n ih => rw [grow x A P ha hp h0 h1 n, ih, prod_range_succ, mul_pow, mul_comm]


include ha hp h0 h1 in
lemma normalize (n : ℕ) (eq : ∀ i : ℕ, 1 + x^(i+1) = 1 - x^(i+1)) :
    P (2*n+1) = (∑ j ∈ range (n+1), x^(tri j) * (P (n-j) * P (n+1+j))) * P n ^ 2 := by
  have prod (k : ℕ) : (∏ i ∈ range k, (1 + x^(i+1))) = A k := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [prod_range_succ, ih, eq, ha]
  have e := finite_gauss x A P ha hp h0 h1 n
  rw [prod] at e
  calc
    _ = (∑ j ∈ range (n+1), a x A P n j) * P (2*n+1) * P n ^ 2 := by
      rw [e, mul_right_comm, ← mul_pow, cancel x A P ha hp h0 h1, one_pow, one_mul]
    _ = _ := by
      rw [sum_mul]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [a,box,show n-j+(n+1+j) = 2*n+1 by have := mem_range.mp hj; omega]
      rw [show ∀ r s t u v : R, r * (s * t * u) * v = r * (s*v) * (t*u) by intros; ring,
        cancel x A P ha hp h0 h1, mul_one]

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology PowerSeries

noncomputable section

def geom (i : ℕ) : (PowerSeries (ZMod 2)) := ∑' j : ℕ, X^((i+1)*j)
def part (n : ℕ) : (PowerSeries (ZMod 2)) := ∏ i ∈ range n, geom i
def allPart : (PowerSeries (ZMod 2)) := PowerSeries.mk fun n => (Nat.partitionNumber n : (ZMod 2))

lemma conv : Tendsto part atTop (𝓝 allPart) := by
  have e := Nat.Partition.hasProd_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  unfold part geom
  simpa [allPart, Nat.partitionNumber, Nat.Partition.restricted]
    using e.tendsto_prod_nat

lemma stepP (n : ℕ) : (1 - X^(n+1)) * part (n+1) = part n := by
  simp only [part, prod_range_succ, geom, pow_mul]
  rw [← mul_assoc, mul_right_comm, one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp), one_mul]

lemma fourth (p : (PowerSeries (ZMod 2))) : PowerSeries.expand 4 (by decide) p = p^4 := by
  have aux (r : (PowerSeries (ZMod 2))) : PowerSeries.expand 2 (by decide) r = r^2 := by
    have e := MvPowerSeries.map_frobenius_expand 2 (by decide) (σ := Unit) (R := (ZMod 2)) (f := r)
    have id2 : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by ext; simp
    rw [id2,MvPowerSeries.map_id] at e
    exact e
  exact (PowerSeries.expand_mul 2 (by decide) 2 (by decide) p).trans (by rw [aux, aux, ← pow_mul])


/-- Remove the finite Euler factors before taking any limits. -/
lemma cut (n : ℕ) :
    part (2*n+1) = ∑ j ∈ range (n+1), X^(tri j) *
      (part (n-j) * part (n+1+j) * part n ^ 2) := by
  let D (k : ℕ) : (PowerSeries (ZMod 2)) := ∏ i ∈ range k, (1 - X^(i+1))
  have hh (k : ℕ) : D (k+1) = D k * (1 - X^(k+1)) := prod_range_succ _ _
  rw [normalize X D part hh stepP (by simp [D]) (by simp [part]) n
    (fun _ => by ext; rw [map_add, map_sub, CharTwo.sub_eq_add]), sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma tri_mono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun n => by rw [tri_step]; omega

lemma tri_eq (j : ℕ) : j*(j+1) = 2 * tri j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tri_step]; nlinarith

open scoped Classical in
def theta : (PowerSeries (ZMod 2)) := PowerSeries.mk fun m => if ∃ j : ℕ, j * (j+1) = 2*m then 1 else 0

lemma theta_part (d : ℕ) (p : (PowerSeries (ZMod 2))) :
    coeff d (theta * p) = coeff d (∑ j ∈ range (d+1), X^(tri j) * p) := by
  classical
  rw [← sum_mul, coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ h
  have dij : i + j = d := mem_antidiagonal.mp h
  rw [theta, coeff_mk, map_sum]
  split_ifs with hi
  · obtain ⟨k,hk⟩ := hi
    have tk : tri k = i := by have := tri_eq k; omega
    have kd : k ∈ range (d+1) := by
      have hk0 : k ≤ tri k := tri_mono.id_le k
      rw [mem_range]
      omega
    rw [sum_eq_single_of_mem k kd, coeff_X_pow, tk, if_pos rfl]
    intro l _ ne
    rw [coeff_X_pow, if_neg (by exact fun h => ne (tri_mono.injective (h.symm.trans tk.symm)))]
  · rw [sum_eq_zero]
    intro l _
    rw [coeff_X_pow, if_neg (fun h => hi ⟨l, by rw [tri_eq, h]⟩)]

theorem parity : allPart = theta * PowerSeries.expand 4 (by decide) allPart := by
  rw [fourth]
  ext d
  rw [theta_part]
  have lhs : Tendsto (fun n : ℕ => part (2*n+1)) atTop (𝓝 allPart) :=
    conv.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)
  have rhs : Tendsto (fun n : ℕ => ∑ j ∈ range (d+1), X^(tri j) *
        (part (n-j) * part (n+1+j) * part n ^ 2))
      atTop (𝓝 (∑ j ∈ range (d+1), X^(tri j) * allPart ^ 4)) := by
    apply tendsto_finsetSum
    intro j _
    have l : Tendsto (fun n : ℕ => part (n-j)) atTop (𝓝 allPart) :=
      conv.comp (tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k+j, fun n hn => by omega⟩)
    have r : Tendsto (fun n : ℕ => part (n+1+j)) atTop (𝓝 allPart) :=
      conv.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ n+1+j by omega) tendsto_id)
    rw [show allPart ^ 4 = allPart * allPart * allPart ^ 2 by ring]
    exact tendsto_const_nhds.mul ((l.mul r).mul (conv.pow 2))
  apply tendsto_nhds_unique ((tendsto_iff_coeff_tendsto (ZMod 2) _ _ _).mp lhs d)
  apply ((tendsto_iff_coeff_tendsto (ZMod 2) _ _ _).mp rhs d).congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  simp only [cut n, map_sum]
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  rw [coeff_X_pow_mul', if_neg]
  simp only [mem_range] at hj
  have hj0 : j ≤ tri j := tri_mono.id_le j
  omega

end
end CenteredGauss

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R1_H2_R1.H1 :=
  CenteredGauss.parity
