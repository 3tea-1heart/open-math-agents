import OMAStatements.S_legendre_pair_115

-- Reduction legendre-pair-115.R2
-- Credit: @adamtaheri
-- AI assistance: OpenAI Codex (GPT-6).
/-
H1 asks for a short integer vector whose simultaneous cyclic shifts
generate a self-orthogonal subspace modulo 29. For a fixed such subspace
the lift is a lattice problem with two prescribed sums. Binarity follows
from the norm gap, and all dot products need only vanish modulo 29.
H2 is a local extremal inequality for binary rows at three successive lags.
There is no modular hypothesis in H2.

For the signs 2x-1 and 2y-1 write R(s) for the combined correlation plus 2.
Then R(s) is a multiple of 116. A negative value forces a positive value
at twice the lag. Doubling is bijective, so summing forces equality in
this accounting. An exceptional lag d would then give correlations
-118, 114 at d, 2d. H2 forces a second negative at 3d and hence a positive
at 4d, whereas equality precludes a positive successor to 2d.
-/

namespace OMA.R_legendre_pair_115_R2

open OMA.S_legendre_pair_115

def H1 : Prop :=
  ∃ x y : Fin 115 → ℤ, (∑ i, x i) = 58 ∧ (∑ i, y i) = 58 ∧
    (∑ i, (x i*x i + y i*y i)) < 174 ∧
    ∀ s : Fin 115, 29 ∣ ∑ i, (x i * x (i+s) + y i * y (i+s))

def H2 : Prop :=
  ∀ (a b : Fin 115 → ℤ) (d : Fin 115), d ≠ 0 →
    (∀ i, a i = 1 ∨ a i = -1) → (∀ i, b i = 1 ∨ b i = -1) →
    let C := fun s : Fin 115 => ∑ i, (a i * a (i+s) + b i * b (i+s))
    C d = -118 → C (d+d) = 114 → C (d+(d+d)) < -2

lemma gap (u : ℤ) : u ≤ u*u ∧ (u*u = u → u = 0 ∨ u = 1) ∧ 2 ∣ u*u-u := by
  have he : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hn : u ≤ u*u := by
    rcases le_or_gt u 0 with h | h
    · exact h.trans (mul_self_nonneg _)
    · nlinarith [show 1 ≤ u by omega]
  refine ⟨hn, fun h => ?_, ?_⟩
  · have eq : u * (u-1) = 0 := by linarith
    rcases mul_eq_zero.mp eq with k | k <;> omega
  · rw [← mul_sub_one]
    rcases he with h | h
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _

lemma binaryLift (x y : Fin 115 → ℤ) (sx : ∑ i, x i = 58) (sy : ∑ i, y i = 58)
    (h : (∑ i, (x i*x i + y i*y i)) < 174)
    (hm : 29 ∣ ∑ i, (x i*x i + y i*y i)) :
    (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, y i = 0 ∨ y i = 1) := by
  let f := fun i => x i*x i - x i + (y i*y i - y i)
  have hp (i) : 0 ≤ f i := by
    dsimp [f]
    exact add_nonneg (sub_nonneg.mpr (gap _).1) (sub_nonneg.mpr (gap _).1)
  have hev : 2 ∣ ∑ i, f i := Finset.dvd_sum fun i _ =>
    dvd_add (gap (x i)).2.2 (gap (y i)).2.2
  have eq : (∑ i, f i) = (∑ i, (x i*x i + y i*y i)) - 116 := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, sx, sy]
    ring
  have hpos : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hp i
  have hz : ∑ i, f i = 0 := by omega
  have he (i) : x i*x i = x i ∧ y i*y i = y i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hz i (Finset.mem_univ i)
    dsimp [f] at hi
    have hx := (gap (x i)).1
    have hy := (gap (y i)).1
    omega
  exact ⟨fun i => (gap _).2.1 (he i).1, fun i => (gap _).2.1 (he i).2⟩

lemma shiftSum (a : Fin 115 → ℤ) (s : Fin 115) :
    ∑ i, a (i+s) = ∑ i, a i :=
  Equiv.sum_comp (Equiv.addRight s) a

lemma doublePerm : Function.Bijective (fun i : Fin 115 => i+i) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  change i+i = j+j at h
  have h' := congrArg Fin.val h
  simp only [Fin.val_add] at h'
  omega

lemma force_zero (R : Fin 115 → ℤ) (hz : R 0 = 232) (hs : ∑ i, R i = 232)
    (hm : ∀ i, 116 ∣ R i) (hl : ∀ i, -228 ≤ R i)
    (ht : ∀ i j, -224 ≤ R i + R j + R (i+j))
    (he : ∀ d, d ≠ 0 → R d = -116 → R (d+d) = 116 → R (d+(d+d)) < 0) :
    ∀ d, d ≠ 0 → R d = 0 := by
  let e : Fin 115 ≃ Fin 115 := Equiv.ofBijective _ doublePerm
  let f (i : Fin 115) := max (R (i+i)) 0 - max (-R i) 0 - (if i = 0 then 232 else 0)
  have hpos : ∀ i, 0 ≤ f i := by
    intro i
    by_cases h : i = 0
    · subst i
      simp [f, hz]
    · dsimp [f]
      rw [if_neg h]
      have h1 := ht i i
      have h2 := hl i
      have h3 := hm i
      have h4 := hm (i+i)
      omega
  have hsum : (∑ i, f i) = 0 := by
    have hperm : ∑ i, max (R (i+i)) 0 = ∑ i, max (R i) 0 :=
      Equiv.sum_comp e (fun i => max (R i) 0)
    have diff : ∀ i, max (R i) 0 - max (-R i) 0 = R i := by intro i; omega
    unfold f
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hperm, ← Finset.sum_sub_distrib]
    simp [diff, hs]
  have exactf (i) (hi : i ≠ 0) : max (R (i+i)) 0 = max (-R i) 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp hsum i (Finset.mem_univ i)
    simp only [f, if_neg hi] at h
    omega
  have nonneg (d : Fin 115) : 0 ≤ R d := by
    by_contra! h
    have hd : d ≠ 0 := by rintro rfl; omega
    have hd2 : d+d ≠ 0 := fun heq => hd (doublePerm.injective (show d+d = 0+0 by simpa using heq))
    have h1 := exactf d hd
    have h2 := exactf (d+d) hd2
    have h3 := hm d
    have h4 := hl d
    have h5 := he d hd (by omega) (by omega)
    have h6 := hm (d+(d+d))
    have h7 := ht d (d+(d+d))
    rw [← add_assoc d d (d+d)] at h7
    omega
  intro d hd
  obtain ⟨i, rfl⟩ := doublePerm.surjective d
  change R (i+i) = 0
  have hi : i ≠ 0 := by rintro rfl; exact hd (by simp)
  have h0 := exactf i hi
  have h1 := nonneg i
  have h2 := nonneg (i+i)
  omega

lemma triVal (u v w : ℤ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hw : w = 1 ∨ w = -1) : -1 ≤ u*v + v*w + u*w := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> decide

lemma triSum (a : Fin 115 → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (s t : Fin 115) :
    -115 ≤ (∑ i, a i * a (i+s)) + (∑ i, a i * a (i+t)) + ∑ i, a i * a (i+(s+t)) := by
  have sh := shiftSum (fun j => a j * a (j+t)) s
  rw [← sh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    -115 = ∑ _i : Fin 115, (-1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [add_assoc i s t]
      exact triVal _ _ _ (ha i) (ha (i+s)) (ha (i+(s+t)))

lemma minSum (a : Fin 115 → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (s : Fin 115) :
    -115 ≤ ∑ i, a i * a (i+s) := by
  calc
    -115 = ∑ _i : Fin 115, (-1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rcases ha i with h | h <;> rcases ha (i+s) with k | k <;> rw [h, k] <;> decide

lemma corrTotal (a : Fin 115 → ℤ) (h : ∑ i, a i = 1) :
    (∑ s, ∑ i, a i * a (i+s)) = 1 := by
  have aux (i : Fin 115) : ∑ s, a (i+s) = 1 := by
    rw [← h]
    exact Equiv.sum_comp (Equiv.addLeft i) a
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, aux, mul_one, h]

lemma corrZero (a : Fin 115 → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    (∑ i, a i * a (i+0)) = 115 := by
  have h : ∀ i, a i * a i = 1 := by
    intro i
    rcases ha i with h | h <;> rw [h] <;> decide
  simp [h]

lemma signCorr (x : Fin 115 → ℤ) (hx : ∑ i, x i = 58) (s : Fin 115) :
    (∑ i, (2*x i-1)*(2*x (i+s)-1)) = 4 * (∑ i, x i*x (i+s)) - 117 := by
  have exp (i : Fin 115) : (2*x i-1)*(2*x (i+s)-1) =
      4*(x i*x (i+s)) - 2*x i - 2*x (i+s) + 1 := by ring
  simp only [exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, shiftSum, hx]
  norm_num
  ring

theorem main : H1 → H2 → type_of% @OMA.S_legendre_pair_115.main := by
  rintro ⟨x, y, sx, sy, norm, hd⟩ extremal
  obtain ⟨hx, hy⟩ := binaryLift x y sx sy norm (by simpa using hd 0)
  let a := fun i => 2*x i-1
  let b := fun i => 2*y i-1
  have ha (i) : a i = 1 ∨ a i = -1 := by dsimp [a]; rcases hx i with h | h <;> omega
  have hb (i) : b i = 1 ∨ b i = -1 := by dsimp [b]; rcases hy i with h | h <;> omega
  have sa : ∑ i, a i = 1 := by simp [a, Finset.sum_sub_distrib, ← Finset.mul_sum, sx]
  have sb : ∑ i, b i = 1 := by simp [b, Finset.sum_sub_distrib, ← Finset.mul_sum, sy]
  let R := fun s : Fin 115 => (∑ i, (a i * a (i+s) + b i * b (i+s))) + 2
  have hz : R 0 = 232 := by
    dsimp [R]
    rw [Finset.sum_add_distrib, corrZero a ha, corrZero b hb]
    decide
  have hs : ∑ i, R i = 232 := by
    simp only [R, Finset.sum_add_distrib, corrTotal a sa, corrTotal b sb]
    norm_num
  have hm (s) : 116 ∣ R s := by
    dsimp [R, a, b]
    rw [Finset.sum_add_distrib, signCorr x sx, signCorr y sy]
    have H := hd s
    rw [Finset.sum_add_distrib] at H
    omega
  have hl (s) : -228 ≤ R s := by
    dsimp [R]
    rw [Finset.sum_add_distrib]
    linarith [minSum a ha s, minSum b hb s]
  have ht (s t) : -224 ≤ R s + R t + R (s+t) := by
    simp only [R, Finset.sum_add_distrib]
    linarith [triSum a ha s t, triSum b hb s t]
  have he (d) (ne : d ≠ 0) (h1 : R d = -116) (h2 : R (d+d) = 116) :
      R (d+(d+d)) < 0 := by
    have h := extremal a b d ne ha hb
    dsimp [R] at h1 h2 ⊢
    dsimp only at h
    have := h (by omega) (by omega)
    omega
  refine ⟨a, b, ha, hb, ?_⟩
  intro s hs1 hs2
  let d : Fin 115 := ⟨s, by omega⟩
  have nd : d ≠ 0 := by
    intro e
    have : s = 0 := congrArg Fin.val e
    omega
  have h := force_zero R hz hs hm hl ht he d nd
  dsimp [R] at h
  rw [Finset.sum_add_distrib] at h
  change (∑ i, a i * a (i+d)) + (∑ i, b i * b (i+d)) = -2
  omega

end OMA.R_legendre_pair_115_R2
