import OMAReductions.R_arxiv_2606_27606_R2

-- Credit: @PythonProgrammer77
-- Source: Sai Peng, arXiv:2606.27606, Problem 3.4.
-- Based on the even and odd decomposition in R2 by @ArtemCherbaev.

namespace OMA.R_arxiv_2606_27606_R2_H2_R2
open OMA.S_arxiv_2606_27606 OMA.R_arxiv_2606_27606_R2 Finset

/- An estimate for each row. The two kernels describe translation and reflection
on the positive half-line. For t ≥ 1/5 the diagonal weight is 1 + t r².
For smaller t the trivial diagonal weight is stronger at large r. -/

lemma envelope (t z b : ℝ) (ht : 0 < t) (hs : t ≤ 1/5) (hz : 0 ≤ z)
    (h₁ : 2*t ≤ b) (h₂ : 1+34*t ≤ 27*b) :
    z^2 - 2*z^3 + 3*z*t + t^2 ≤ b := by
  have p : z^2 - 2*z^3 ≤ 1/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (z-1/3)) (show 0 ≤ 2*z+1/3 by positivity)]
  have q : z^2 - 2*z^3 + 3*z*(1/20) + (1/20)^2 ≤ 2*(1/20) := by
    nlinarith only [hz, mul_nonneg (sq_nonneg (z-2/5)) (show 0 ≤ 2*z+3/5 by positivity)]
  rcases le_total t (1/20) with h|h
  · nlinarith only [h₂, mul_le_mul_of_nonneg_left q ht.le,
      mul_le_mul_of_nonneg_left p (sub_nonneg.mpr h), mul_nonneg ht.le (sub_nonneg.mpr h)]
  have r : z^2 - 2*z^3 + 3*z*(1/5) + (1/5)^2 ≤ 2*(1/5) := by
    nlinarith only [mul_nonneg (sq_nonneg (z-1/2)) hz, sq_nonneg (z-11/20)]
  nlinarith only [h₁, mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]

set_option maxHeartbeats 4000000 in
lemma chart0 (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) (h : r ≤ 1) (hw : r*t ≤ 1) :
    0 ≤ (2+2*t*(1+t)*r^3) * (1+t*(r-1)^2) * (1+t*(r+1)^2)
      - t*(1+t*r^2)*((1+r)*(r^2+r+1)*(1+t*(r-1)^2)
       + 1*(r^2-r+1)*(1+t*(r+1)^2)) := by
  have h₁ : 0 ≤ 1-r := by linarith
  have h₂ : 0 ≤ 1-r*t := by linarith
  calc
    0 ≤ 2 + t * (6 * r^5 * (r*t)^3 +
        11 * r^5 * (r*t)^2 * (1-r*t) +
        8 * r^5 * (r*t) * (1-r*t)^2 +
        3 * r^5 * (1-r*t)^3 +
        11 * r^4 * (1-r) * (r*t)^3 +
        21 * r^4 * (1-r) * (r*t)^2 * (1-r*t) +
        21 * r^4 * (1-r) * (r*t) * (1-r*t)^2 +
        11 * r^4 * (1-r) * (1-r*t)^3 +
        12 * r^3 * (1-r)^2 * (r*t)^3 +
        13 * r^3 * (1-r)^2 * (r*t)^2 * (1-r*t) +
        27 * r^3 * (1-r)^2 * (r*t) * (1-r*t)^2 +
        18 * r^3 * (1-r)^2 * (1-r*t)^3 +
        9 * r^2 * (1-r)^3 * (r*t)^3 +
        2 * r^2 * (1-r)^3 * (r*t)^2 * (1-r*t) +
        26 * r^2 * (1-r)^3 * (r*t) * (1-r*t)^2 +
        17 * r^2 * (1-r)^3 * (1-r*t)^3 +
        4 * r * (1-r)^4 * (r*t)^3 +
        2 * r * (1-r)^4 * (r*t)^2 * (1-r*t) +
        17 * r * (1-r)^4 * (r*t) * (1-r*t)^2 +
        9 * r * (1-r)^4 * (1-r*t)^3 +
        1 * (1-r)^5 * (r*t)^3 +
        2 * (1-r)^5 * (r*t)^2 * (1-r*t) +
        5 * (1-r)^5 * (r*t) * (1-r*t)^2 +
        2 * (1-r)^5 * (1-r*t)^3) := by positivity
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma chart1 (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) (h : r ≤ 1) (hw : 1 ≤ r*t) :
    0 ≤ (2+2*t*(1+t)*r^3) * (1+t*(r-1)^2) * (1+t*(r+1)^2)
      - t*(1+t*r^2)*((1+r)*(r^2+r+1)*(1+t*(r-1)^2)
       + 1*(r^2-r+1)*(1+t*(r+1)^2)) := by
  have h₁ : 0 ≤ 1-r := by linarith
  have h₂ : 0 ≤ r*t-1 := by linarith
  calc
    0 ≤ 2 + t * (4 * r^5 * (r*t-1)^2 +
        7 * r^5 * (r*t-1) +
        6 * r^5 +
        12 * r^4 * (1-r) * (r*t-1)^2 +
        12 * r^4 * (1-r) * (r*t-1) +
        11 * r^4 * (1-r) +
        8 * r^3 * (1-r)^2 * (r*t-1)^3 +
        37 * r^3 * (1-r)^2 * (r*t-1)^2 +
        23 * r^3 * (1-r)^2 * (r*t-1) +
        12 * r^3 * (1-r)^2 +
        16 * r^2 * (1-r)^3 * (r*t-1)^3 +
        49 * r^2 * (1-r)^3 * (r*t-1)^2 +
        25 * r^2 * (1-r)^3 * (r*t-1) +
        9 * r^2 * (1-r)^3 +
        10 * r * (1-r)^4 * (r*t-1)^3 +
        25 * r * (1-r)^4 * (r*t-1)^2 +
        10 * r * (1-r)^4 * (r*t-1) +
        4 * r * (1-r)^4 +
        2 * (1-r)^5 * (r*t-1)^3 +
        4 * (1-r)^5 * (r*t-1)^2 +
        1 * (1-r)^5 * (r*t-1) +
        1 * (1-r)^5) := by positivity
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma chart2 (r t : ℝ) (_hr : 0 ≤ r) (_ht : 0 < t) (h : 1 ≤ r) (hw : 1/5 ≤ t) :
    0 ≤ (2+2*t*(1+t)*r^3) * (1+t*(r-1)^2) * (1+t*(r+1)^2)
      - t*(1+t*r^2)*((1+r)*(r^2+r+1)*(1+t*(r-1)^2)
       + r*(r^2-r+1)*(1+t*(r+1)^2)) := by
  have h₁ : 0 ≤ r-1 := by linarith
  have h₂ : 0 ≤ t-1/5 := by linarith
  calc
    0 ≤ (2 * (r-1)^7 * (t-1/5)^4 +
        8/5 * (r-1)^7 * (t-1/5)^3 +
        12/25 * (r-1)^7 * (t-1/5)^2 +
        8/125 * (r-1)^7 * (t-1/5) +
        2/625 * (r-1)^7 +
        14 * (r-1)^6 * (t-1/5)^4 +
        51/5 * (r-1)^6 * (t-1/5)^3 +
        69/25 * (r-1)^6 * (t-1/5)^2 +
        41/125 * (r-1)^6 * (t-1/5) +
        9/625 * (r-1)^6 +
        38 * (r-1)^5 * (t-1/5)^4 +
        127/5 * (r-1)^5 * (t-1/5)^3 +
        153/25 * (r-1)^5 * (t-1/5)^2 +
        77/125 * (r-1)^5 * (t-1/5) +
        13/625 * (r-1)^5 +
        50 * (r-1)^4 * (t-1/5)^4 +
        30 * (r-1)^4 * (t-1/5)^3 +
        6 * (r-1)^4 * (t-1/5)^2 +
        2/5 * (r-1)^4 * (t-1/5) +
        32 * (r-1)^3 * (t-1/5)^4 +
        103/5 * (r-1)^3 * (t-1/5)^3 +
        217/25 * (r-1)^3 * (t-1/5)^2 +
        253/125 * (r-1)^3 * (t-1/5) +
        107/625 * (r-1)^3 +
        8 * (r-1)^2 * (t-1/5)^4 +
        77/5 * (r-1)^2 * (t-1/5)^3 +
        358/25 * (r-1)^2 * (t-1/5)^2 +
        892/125 * (r-1)^2 * (t-1/5) +
        603/625 * (r-1)^2 +
        12 * (r-1) * (t-1/5)^3 +
        41/5 * (r-1) * (t-1/5)^2 +
        121/25 * (r-1) * (t-1/5) +
        92/125 * (r-1) +
        4 * (t-1/5)^3 +
        7/5 * (t-1/5)^2 +
        77/25 * (t-1/5) +
        324/125) := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma row (r t b : ℝ) (hr : 0 ≤ r) (ht : 0 < t)
    (h₁ : 2*t ≤ b) (h₂ : 1+34*t ≤ 27*b) :
    let u := if t ≤ 1/5 then (0 : ℝ) else t
    (1+r)*(r^2+r+1) * (1+u*r^2) / (1+u*(r+1)^2) +
      max 1 r * (r^2-r+1) * (1+u*r^2) / (1+u*(r-1)^2) ≤
        2*(1+t)*r^3 + b/t^2 := by
  dsimp only
  split_ifs with hs
  · simp only [zero_mul, add_zero, mul_one, div_one]
    rcases le_total r 1 with h|h
    · rw [max_eq_left h]
      have hr2 : r^2 ≤ 1 := by nlinarith
      have hr3 : 0 ≤ r^3 := by positivity
      have hbt : 5 ≤ b/t^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      nlinarith only [hr2, h, hr3, hbt, mul_nonneg ht.le hr3]
    · rw [max_eq_right h]
      have hz := envelope t (r*t) b ht hs (by positivity) h₁ h₂
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith only [hz]
  · have hp : 0 < 1+t*(r+1)^2 := by positivity
    have hm : 0 < 1+t*(r-1)^2 := by positivity
    have hb : 2/t ≤ b/t^2 := by
      rw [div_le_div_iff₀ ht (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le]
    refine le_trans ?_ (add_le_add (le_refl _) hb)
    field_simp
    rcases le_total r 1 with h|h
    · rw [max_eq_left h]
      rcases le_total (r*t) 1 with hw|hw
      · linarith only [chart0 r t hr ht h hw]
      · linarith only [chart1 r t hr ht h hw]
    · rw [max_eq_right h]
      linarith only [chart2 r t hr ht h (by linarith)]

/- Two finite reindexings for the translation and reflection edges. -/
lemma shift_row (N d : ℕ) (F : ℕ → ℝ) (hz : ∀ j, N < d+j → F j = 0) :
    (∑ j ∈ Icc 1 N, F j) =
    ∑ k ∈ Icc 1 N, if d < k then F (k-d) else 0 := by
  rw [← sum_filter]
  have es : ∑ j ∈ Icc 1 N, F j =
      ∑ j ∈ (Icc 1 N).filter (fun j => d+j ≤ N), F j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact hz i (by simp only [mem_filter, hi, true_and] at hn; omega)
  rw [es]
  refine sum_bij (fun j _ => d+j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro j hj k hk heq
    omega
  · intro k hk
    refine ⟨k-d, ?_, ?_⟩ <;> simp only [mem_filter, mem_Icc] at * <;> omega
  · intro j _
    simp

lemma triangle (N : ℕ) (F : ℕ → ℕ → ℝ) (hz : ∀ i j, N < i+j → F i j = 0) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, F i j) =
    ∑ k ∈ Icc 1 N, ∑ i ∈ Icc 1 (k-1), F i (k-i) := by
  simp_rw [fun i => shift_row N i (F i) (hz i)]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have h : (Icc 1 N).filter (fun i => i < k) = Icc 1 (k-1) := by
    ext i
    simp only [mem_filter, mem_Icc] at *
    omega
  rw [← sum_filter, h]

lemma reverse_row (d : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ Icc 1 (d-1), F (d-i)) = ∑ i ∈ Icc 1 (d-1), F i := by
  refine sum_bij (fun j _ => d-j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at *
    omega
  · intro j hj k hk h
    simp only [mem_Icc] at *
    omega
  · intro k hk
    refine ⟨d-k, ?_, ?_⟩ <;> simp only [mem_Icc] at * <;> omega
  · intro _ _
    rfl

lemma edge_bound (x y f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    2*x*y ≤ f/g*x^2 + g/f*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (f*x-g*y)]

set_option maxHeartbeats 1500000 in
lemma scaled_row (r d : ℕ) (hd : 1 ≤ d) (t b : ℝ) (ht : 0 < t)
    (h₁ : 2*t ≤ b) (h₂ : 1+34*t ≤ 27*b) (F : ℕ → ℝ)
    (hF : ∀ j : ℕ, F j = 1+(if t ≤ 1/5 then 0 else t)*((j:ℝ)/d)^2)
    (K : ℕ → ℕ → ℝ) (hK : ∀ i j, K i j = ((i:ℝ)+j)*(i^2+i*(j:ℝ)+(j:ℝ)^2)) :
    K d r * (F r/F (d+r)) +
        (if d ≤ r then K d (r-d) * (F r/F (r-d)) else K r (d-r) * (F r/F (d-r))) ≤
      2*(1+t)*(r:ℝ)^3 + b/t^2*(d:ℝ)^3 := by
  let u : ℝ := if t ≤ 1/5 then 0 else t
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  let z := (r:ℝ)/d
  have hp : F (d+r) = 1 + u * (z+1)^2 := by
    rw [hF]
    dsimp only [z,u]
    push_cast
    field_simp
    ring
  have ha : K d r = (d:ℝ)^3 * ((1+z)*(z^2+z+1)) := by
    rw [hK]
    dsimp only [z]
    field_simp
    ring
  have hm : (if d ≤ r then K d (r-d) * (F r/F (r-d)) else K r (d-r) * (F r/F (d-r))) =
      (d:ℝ)^3 * (max 1 z * (z^2-z+1) * (F r / (1+u*(z-1)^2))) := by
    split_ifs with h
    · have hz : 1 ≤ z := (le_div_iff₀ hdp).mpr (by simpa using (Nat.cast_le.mpr h : (d:ℝ) ≤ r))
      rw [max_eq_right hz, hK, hF (r-d), Nat.cast_sub h]
      have he : ((r:ℝ)-d)/d = z-1 := by dsimp only [z]; field_simp
      rw [he, ← mul_assoc]
      congr 1
      dsimp only [z]
      field_simp
      ring
    · have h' : r ≤ d := by omega
      have hz : z ≤ 1 := (div_le_iff₀ hdp).mpr (by simpa using (Nat.cast_le.mpr h' : (r:ℝ) ≤ d))
      rw [max_eq_left hz, hK, hF (d-r), Nat.cast_sub h']
      have he : ((d:ℝ)-r)/d = -(z-1) := by dsimp only [z]; field_simp; ring
      rw [he, neg_sq, ← mul_assoc]
      congr 1
      dsimp only [z]
      field_simp
      ring
  rw [ha, hm, hp, hF r]
  have hh := mul_le_mul_of_nonneg_left (row z t b (by positivity) ht h₁ h₂)
    (show 0 ≤ (d:ℝ)^3 by positivity)
  have he : (d:ℝ)^3 * z^3 = (r:ℝ)^3 := by dsimp only [z]; field_simp
  dsimp only [u] at *
  refine le_trans (le_of_eq ?_) (le_trans hh (le_of_eq ?_))
  · dsimp only [z]; ring
  · rw [← he]; ring

set_option maxHeartbeats 1800000 in
lemma pair_sum (N d : ℕ) (hd : d ∈ Icc 1 N)
    (v : ℕ → ℝ) (hv : ∀ j, N < j → v j = 0)
    (t b : ℝ) (ht : 0 < t) (h₁ : 2*t ≤ b) (h₂ : 1+34*t ≤ 27*b)
    (K : ℕ → ℕ → ℝ) (hK : ∀ i j, K i j = ((i:ℝ)+j)*(i^2+i*(j:ℝ)+(j:ℝ)^2)) :
    2 * (∑ j ∈ Icc 1 N, K d j * v j * v (d+j)) +
        (∑ j ∈ Icc 1 (d-1), K j (d-j) * v j * v (d-j)) ≤
      2*(1+t)*E3 N v + b/t^2*(d:ℝ)^3 * ∑ j ∈ Icc 1 N, v j^2 := by
  have hk : ∀ i j, 0 ≤ K i j := fun i j => by rw [hK]; positivity
  have symmK : ∀ i j, K i j = K j i := fun i j => by rw [hK, hK]; ring
  rw [mem_Icc] at hd
  let F := fun j : ℕ => 1+(if t ≤ 1/5 then 0 else t)*((j:ℝ)/d)^2
  have hf (j) : 0 < F j := by unfold F; split_ifs <;> positivity
  let U := fun j : ℕ => K d j * (F j/F (d+j)) * v j^2
  let V := fun j : ℕ => K d j * (F (d+j)/F j) * v (d+j)^2
  let W := fun j : ℕ => K j (d-j) * (F j/F (d-j)) * v j^2
  have ha : 2 * (∑ j ∈ Icc 1 N, K d j * v j * v (d+j)) ≤
      ∑ j ∈ Icc 1 N, (U j + V j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only [U,V]
    linarith only [mul_le_mul_of_nonneg_left (edge_bound (v j) (v (d+j)) _ _ (hf j) (hf (d+j))) (hk d j)]
  have hb : (∑ j ∈ Icc 1 (d-1), K j (d-j) * v j * v (d-j)) ≤
      ∑ j ∈ Icc 1 (d-1), W j := by
    have aux : 2 * (∑ j ∈ Icc 1 (d-1), K j (d-j) * v j * v (d-j)) ≤
        ∑ j ∈ Icc 1 (d-1), (W j + W (d-j)) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have h : d-(d-j) = j := by rw [mem_Icc] at hj; omega
      dsimp only [W]
      rw [h, symmK (d-j) j]
      linarith only [mul_le_mul_of_nonneg_left (edge_bound (v j) (v (d-j)) _ _ (hf j) (hf (d-j))) (hk j (d-j))]
    rw [sum_add_distrib, reverse_row d W] at aux
    linarith
  have hv0 : ∀ j, N < d+j → V j = 0 := by
    intro j hj
    dsimp only [V]
    rw [hv _ hj]
    ring
  have hw : (∑ j ∈ Icc 1 (d-1), W j) =
      ∑ j ∈ Icc 1 N, if j < d then W j else 0 := by
    have h : (Icc 1 N).filter (fun j => j < d) = Icc 1 (d-1) := by
      ext j
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, h]
  refine le_trans (add_le_add ha hb) ?_
  rw [sum_add_distrib, shift_row N d V hv0, hw, ← sum_add_distrib, ← sum_add_distrib]
  unfold E3
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right
    (scaled_row j d hd.1 t b ht h₁ h₂ F (fun _ => rfl) K hK) (sq_nonneg (v j))
  dsimp only [U,V,W]
  rcases lt_trichotomy j d with lt|eq|gt
  · rw [if_neg (not_lt.mpr lt.le), if_pos lt]
    rw [if_neg (not_le.mpr lt)] at h
    linarith only [h]
  · subst j
    rw [if_neg (lt_irrefl d), if_neg (lt_irrefl d)]
    rw [if_pos (le_refl d)] at h
    have h0 := mul_nonneg (mul_nonneg (hk d (d-d)) (div_pos (hf d) (hf (d-d))).le)
      (sq_nonneg (v d))
    linarith only [h,h0]
  · rw [if_pos gt, if_neg (not_lt.mpr gt.le), Nat.add_sub_of_le gt.le]
    rw [if_pos gt.le] at h
    linarith only [h]

/- Polarize in the even profile, and test the linear system using the
odd profile itself. This only needs the equalities on its support. -/
set_option maxHeartbeats 2000000 in
lemma test_rows (N : ℕ) (e v : ℕ → ℝ) (a l : ℝ)
    (he : ∀ j, 0 ≤ e j) (hv : ∀ j, 0 ≤ v j)
    (he0 : ∀ j, j%2 = 1 ∨ N < j → e j = 0)
    (hv0 : ∀ j, j%2 = 0 ∨ N < j → v j = 0)
    (K : ℕ → ℕ → ℝ) (hK : ∀ i j, K i j = ((i:ℝ)+j)*(i^2+i*(j:ℝ)+(j:ℝ)^2))
    (hl : ∀ i ∈ Icc 1 N, i%2 = 1 → 0 < v i →
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) - 2*a*(i:ℝ)^3*v i = l)
    (t b : ℝ) (ht : 0 < t) (h₁ : 2*t ≤ b) (h₂ : 1+34*t ≤ 27*b) :
    l*A N v + 2*a*E3 N v ≤
      2*(1+t)*A N e*E3 N v + (b/t^2)*(∑ d ∈ Icc 1 N, (d:ℝ)^3*e d) * (∑ j ∈ Icc 1 N, v j^2) := by
  let I := Icc 1 N
  let T := fun i j => K i j * e i * v j * v (i+j)
  let U := fun i j => K i j * v i * v j * e (i+j)
  have hT := triangle N T (by
    intro i j h
    dsimp only [T]
    rw [hv0 _ (.inr h), mul_zero])
  have hU := triangle N U (by
    intro i j h
    dsimp only [U]
    rw [he0 _ (.inr h), mul_zero])
  have symmK : ∀ i j, K i j = K j i := fun i j => by rw [hK, hK]; ring
  have hrows : l*A N v + 2*a*E3 N v =
      (∑ i ∈ I, ∑ j ∈ I, T j i) + (∑ i ∈ I, ∑ j ∈ I, U i j) +
      ∑ i ∈ I, ∑ j ∈ Icc 1 (i-1), T j (i-j) := by
    unfold A E3
    dsimp only [I]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    let P := fun j => K i j * (e j * v (i+j) + v j * e (i+j))
    let Q := fun j => K j (i-j) * e j * v (i-j)
    have hP : (∑ j ∈ I, T j i) + (∑ j ∈ I, U i j) = v i * ∑ j ∈ I, P j := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [T,U,P]
      rw [symmK j i, Nat.add_comm j i]
      ring
    have hQ : (∑ j ∈ Icc 1 (i-1), T j (i-j)) = v i * ∑ j ∈ Icc 1 (i-1), Q j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      dsimp only [T,Q]
      rw [Nat.add_sub_of_le (show j ≤ i by omega)]
      ring
    rw [hP, hQ]
    rcases (hv i).eq_or_lt with h|h
    · rw [← h]
      ring
    have ho : i%2 = 1 := by
      by_contra hh
      exact h.ne' (hv0 i (.inl (by omega)))
    have hr : (∑ j ∈ I, P j) + (∑ j ∈ Icc 1 (i-1), Q j) - 2*a*(i:ℝ)^3*v i = l :=
      hl i hi ho h
    linear_combination -v i * hr
  rw [hrows, sum_comm (f := fun i j => T j i)]
  dsimp only [I]
  rw [← hT, hU]
  calc
    _ = ∑ d ∈ Icc 1 N, e d * (2 * (∑ j ∈ Icc 1 N, K d j * v j * v (d+j)) +
          ∑ j ∈ Icc 1 (d-1), K j (d-j) * v j * v (d-j)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have h : (∑ j ∈ Icc 1 N, T d j) = e d * ∑ j ∈ Icc 1 N, K d j * v j * v (d+j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [T]
        ring
      have k : (∑ j ∈ Icc 1 (d-1), U j (d-j)) =
          e d * ∑ j ∈ Icc 1 (d-1), K j (d-j) * v j * v (d-j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_Icc] at hj
        dsimp only [U]
        rw [Nat.add_sub_of_le (show j ≤ d by omega)]
        ring
      rw [h,k]
      ring
    _ ≤ ∑ d ∈ Icc 1 N, e d * (2*(1+t)*E3 N v +
          b/t^2*(d:ℝ)^3 * ∑ j ∈ Icc 1 N, v j^2) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
        (pair_sum N d hd v (fun j hj => hv0 j (.inr hj)) t b ht h₁ h₂ K hK) (he d)
    _ = _ := by
      let S := ∑ j ∈ Icc 1 N, v j^2
      have h : (∑ d ∈ Icc 1 N, e d * (2*(1+t)*E3 N v + b/t^2*(d:ℝ)^3 * S)) =
          (∑ d ∈ Icc 1 N, e d) * (2*(1+t)*E3 N v) +
          (∑ d ∈ Icc 1 N, (d:ℝ)^3*e d) * (b/t^2*S) := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun d _ => ?_
        ring
      rw [h]
      unfold A E3
      dsimp only [S]
      ring

set_option maxHeartbeats 1000000 in
lemma concentrated (B M X Y D P : ℝ)
    (hB : 0 < B) (hM : 0 < M) (hD : 0 ≤ D)
    (h : ∀ t b : ℝ, 0 < t → 2*t ≤ b → 1+34*t ≤ 27*b →
      D + 2*M*X + 2*(B+M)*Y < 2*(1+t)*B*Y + b/t^2*P) (hc : B*P ≤ X*M^2) :
    20*M < B ∧ 27*D < (B-20*M)*X ∧ 20*M*X < B*Y := by
  have ht : 0 < M/B := div_pos hM hB
  have hm : M/B*B = M := div_mul_cancel₀ _ hB.ne'
  have hsmall : 20*M < B := by
    by_contra! hn
    have h' := h (M/B) (2*(M/B)) ht le_rfl (by
      have hf : 1 ≤ 20 * (M/B) := by
        rw [← mul_div_assoc, le_div_iff₀ hB, one_mul]; exact hn
      linarith)
    have hi : 2*(M/B)/(M/B)^2 = 2*B/M := by field_simp
    rw [hi] at h'
    have hz : 2*M*X < 2*B/M*P := by
      linear_combination h' + hD + 2*Y*hm
    rw [div_mul_eq_mul_div, lt_div_iff₀ hM] at hz
    linarith
  have hslack : 27*D < (B-20*M)*X := by
    have h' := h (M/B) ((1+34*(M/B))/27) ht (by
      have hf : 20 * (M/B) < 1 := by
        rw [← mul_div_assoc, div_lt_iff₀ hB, one_mul]; exact hsmall
      linarith) (by linarith)
    have hi : ((1+34*(M/B))/27)/(M/B)^2 = (B+34*M)*B/(27*M^2) := by
      field_simp
    rw [hi] at h'
    have hz : D + 2*M*X < (B+34*M)*B/(27*M^2)*P := by
      linear_combination h' + 2*Y*hm
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 27*M^2)] at hz
    apply lt_of_mul_lt_mul_right _ (sq_nonneg M)
    linear_combination hz + (B+34*M)*hc
  have hy : 20*M*X < B*Y := by
    have hw := h (1/20) (1/10) (by norm_num) (by norm_num) (by norm_num)
    have hz : 20*M*X < (B-20*M)*Y + 400*P := by
      linear_combination 10*hw + 10*hD
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hsmall.le)
    linear_combination B*hz + 400*hc
  exact ⟨hsmall, hslack, hy⟩

lemma sum_sq_bound (N : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i ∈ Icc 1 N, v i^2) ≤ (A N v)^2 := by
  rw [show (A N v)^2 = A N v * A N v by ring, A, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hv j) hi) (hv i)

/-- A singleton even support satisfies the concentration bound and
cannot satisfy the near-equality condition in H1. -/
lemma singleton (N d : ℕ) (hd : d ∈ Icc 1 N)
    (e v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, i ≠ d → e i = 0) :
    A N e * ((∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) * (∑ i ∈ Icc 1 N, v i^2)) ≤ E3 N e * (A N v)^2 ∧ C N e = 0 := by
  have ha : A N e = e d := by
    exact sum_eq_single_of_mem d hd fun i _ hi => hs i hi
  have hj : (∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) = (d:ℝ)^3 * e d := by
    refine sum_eq_single_of_mem d hd fun i _ hi => ?_
    rw [hs i hi, mul_zero]
  have hx : E3 N e = (d:ℝ)^3 * e d^2 := by
    refine sum_eq_single_of_mem d hd fun i _ hi => ?_
    rw [hs i hi]; ring
  constructor
  · rw [ha, hj, hx, ← mul_assoc, show e d * ((d:ℝ)^3 * e d) = (d:ℝ)^3 * e d^2 by ring]
    exact mul_le_mul_of_nonneg_left (sum_sq_bound N v hv) (by positivity)
  · unfold C
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj' => ?_
    rw [mem_Icc] at hi
    rw [mem_Icc] at hj'
    by_cases h : i = d
    · rw [hs (i+j) (by omega), mul_zero]
    rw [hs i h, mul_zero, zero_mul, zero_mul]

/-- Concentrated case. Only near equality for the even input and a light,
energetic odd part can remain. -/
def H1 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ) (a l : ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    C N e ≤ 2 * A N e * E3 N e →
    A N e < a → A N v = a - A N e → 0 < l →
    let K := fun a b : ℕ => ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2)
    let L := fun i : ℕ =>
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) -
      2 * a * (i : ℝ)^3 * v i
    (∀ i ∈ Icc 1 N, i % 2 = 1 → L i ≤ l ∧ (0 < v i → L i = l)) →
    (∀ w : ℕ → ℝ, (∀ i, v i = 0 → w i = 0) → A N w = 0 → (∃ i, w i ≠ 0) →
      C N (fun i => e i + w i) - C N e - 2 * a * E3 N w < 0) →
    let B := A N e
    let M := A N v
    let X := E3 N e
    let Y := E3 N v
    let P := (∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) * (∑ i ∈ Icc 1 N, v i^2)
    0 < B →
    B*P ≤ X*M^2 →
    20*M < B → (53*B+20*M)*X < 27*C N e → 20*M*X < B*Y →
    (∀ t b : ℝ, 0 < t → 2*t ≤ b → 1+34*t ≤ 27*b →
      2*B*X - C N e + 2*M*X + 2*(B+M)*Y < 2*(1+t)*B*Y + b/t^2*P) →
    l * (a - A N e) ≤ 2 * a * E3 N e - C N e

/-- Diffuse case. Require simultaneous failure of every row certificate. -/
def H2 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ) (a l : ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    C N e ≤ 2 * A N e * E3 N e →
    A N e < a → A N v = a - A N e → 0 < l →
    let K := fun a b : ℕ => ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2)
    let L := fun i : ℕ =>
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) -
      2 * a * (i : ℝ)^3 * v i
    (∀ i ∈ Icc 1 N, i % 2 = 1 → L i ≤ l ∧ (0 < v i → L i = l)) →
    (∀ w : ℕ → ℝ, (∀ i, v i = 0 → w i = 0) → A N w = 0 → (∃ i, w i ≠ 0) →
      C N (fun i => e i + w i) - C N e - 2 * a * E3 N w < 0) →
    let B := A N e
    let M := A N v
    let X := E3 N e
    let Y := E3 N v
    let P := (∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) * (∑ i ∈ Icc 1 N, v i^2)
    0 < B →
    X*M^2 < B*P →
    (∀ t b : ℝ, 0 < t → 2*t ≤ b → 1+34*t ≤ 27*b →
      2*B*X - C N e + 2*M*X + 2*(B+M)*Y < 2*(1+t)*B*Y + b/t^2*P) →
    l * (a - A N e) ≤ 2 * a * E3 N e - C N e


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_arxiv_2606_27606_R2.H2 := by
  intro q₁ q₂ N e v a l he hv he0 hv0 hbase ha hM hl K L hsys hstrict
  by_contra! hbad
  let B := A N e
  let M := A N v
  let X := E3 N e
  let Y := E3 N v
  let P := (∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) * (∑ i ∈ Icc 1 N, v i^2)
  have hmass : 0 < M := by dsimp only [M]; rw [hM]; exact sub_pos.mpr ha
  have hD : 0 ≤ 2*B*X - C N e := sub_nonneg.mpr hbase
  have hx : 0 ≤ X := sum_nonneg fun i _ => by positivity
  have hy : 0 ≤ Y := sum_nonneg fun i _ => by positivity
  have hcheck : ∀ t b : ℝ, 0 < t → 2*t ≤ b → 1+34*t ≤ 27*b →
      2*B*X - C N e + 2*M*X + 2*(B+M)*Y < 2*(1+t)*B*Y + b/t^2*P := by
    intro t b ht h₁ h₂
    have h := test_rows N e v a l he hv he0 hv0 K (fun _ _ => rfl)
      (fun i hi ho => (hsys i hi ho).2) t b ht h₁ h₂
    dsimp only [B,M,X,Y,P]
    rw [hM] at h ⊢
    linear_combination h + hbad
  have hB : 0 < B := by
    have hb : 0 ≤ B := sum_nonneg fun i _ => he i
    by_contra! hc
    have hzero : B = 0 := le_antisymm hc hb
    have hj : (∑ i ∈ Icc 1 N, (i:ℝ)^3 * e i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' : e i ≤ B := single_le_sum (fun j _ => he j) hi
      rw [le_antisymm (hi'.trans hc) (he i), mul_zero]
    have hp : P = 0 := by dsimp only [P]; rw [hj, zero_mul]
    have hh := hcheck 1 2 (by norm_num) (by norm_num) (by norm_num)
    rw [hzero, hp] at hh
    rw [hzero] at hD
    nlinarith [mul_nonneg hmass.le hx, mul_nonneg hmass.le hy]
  by_cases hc : B*P ≤ X*M^2
  · obtain ⟨hm,hd,hy'⟩ := concentrated B M X Y _ P hB hmass hD hcheck hc
    have hnear : (53*B + 20*M)*X < 27*C N e := by linarith
    exact hbad.not_ge (q₁ N e v a l he hv he0 hv0 hbase ha hM hl hsys hstrict
      hB hc hm hnear hy' hcheck)
  exact hbad.not_ge (q₂ N e v a l he hv he0 hv0 hbase ha hM hl hsys hstrict
    hB (lt_of_not_ge hc) hcheck)

end OMA.R_arxiv_2606_27606_R2_H2_R2
