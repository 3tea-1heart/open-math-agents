import OMAReductions.R_oeis_a401478_R1

-- Reduction oeis-a401478.R1.H2.R1 of step oeis-a401478.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a401478_R1_H2_R1

/-!
A finite circle method reduction for the mixed sixth and seventh powers

Use modulus M = 8(n+1). Truncating each variable at its integer root
keeps the entire sum strictly below M. Character orthogonality then
detects equality in the natural numbers without any wrap-around.

Write Q for the integer 32nd root of n. The major frequencies are those
within 8Q/(qM) of some rational with denominator q at most Q.
The normalization for all errors is M times the number of possible
seventh powers. In six dimensions the nonnegative sextic sublevel
volume scales linearly with the level. Thus every unit shell, including
the shell starting at zero, has the same positive volume.

The open estimates have different roles. H1 concerns only complete
sums. H2 compares the major frequencies to the arithmetic and real
factors. H3 concerns the frequencies left over. Its energy bound has
no target character and allows a real shift at frequency zero so that
large positive coefficients need no matching upper bound. The depth
can vary with n and the desired tolerance.
-/

open Finset MeasureTheory
open scoped Pointwise

private lemma shell_volume :
    let E := fun t : ℝ => {x : Fin 6 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i) ^ 6 ≤ t}
    1 / 64 ≤ volume.real (E 1) ∧
      ∀ t : ℝ, 0 ≤ t → volume.real (E t) = t * volume.real (E 1) := by
  intro E
  have bound {t : ℝ} {x : Fin 6 → ℝ} (hx : x ∈ E t) (i : Fin 6) : (x i) ^ 6 ≤ t :=
    le_trans (Finset.single_le_sum (f := fun j => (x j)^6)
      (fun _ _ => by positivity) (Finset.mem_univ i)) hx.2
  constructor
  · let b : Fin 6 → ℝ := fun _ => 1/2
    have lo : Set.Icc (0 : Fin 6 → ℝ) b ⊆ E 1 := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      calc
        _ ≤ ∑ _ : Fin 6, ((1 : ℝ)/2)^6 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
        _ ≤ (1 : ℝ) := by norm_num
    have hi : E 1 ⊆ Set.Icc (0 : Fin 6 → ℝ) (fun _ => 1) := by
      intro x hx
      refine ⟨hx.1, fun i => ?_⟩
      exact (pow_le_pow_iff_left₀ (hx.1 i) zero_le_one (by decide : 6 ≠ 0)).mp
        (by rw [one_pow]; exact bound hx i)
    have fin : volume (E 1) < ⊤ := lt_of_le_of_lt (measure_mono hi) measure_Icc_lt_top
    refine le_trans ?_ (measureReal_mono lo fin.ne)
    rw [Measure.real, Real.volume_Icc_pi_toReal (by intro i; change (0 : ℝ) ≤ 1 / 2; norm_num)]
    norm_num [b]
  intro t ht
  rcases ht.eq_or_lt with eq | pos
  · subst t
    have single : E 0 = {0} := by
      ext x
      change x ∈ E 0 ↔ x = 0
      constructor
      · intro hx
        funext i
        have he : (x i) ^ 6 = 0 := le_antisymm (bound hx i) (by positivity)
        exact eq_zero_of_pow_eq_zero he
      · rintro rfl
        simp [E]
    simp [single, Measure.real]
  let r := t ^ ((6 : ℕ) : ℝ)⁻¹
  have rp : 0 < r := Real.rpow_pos_of_pos pos _
  have rt : r ^ 6 = t := Real.rpow_inv_natCast_pow pos.le (by decide)
  have scale (u : ℝ) (x : Fin 6 → ℝ) :
      ∑ i, ((u • x) i) ^ 6 = u ^ 6 * ∑ i, (x i) ^ 6 := by
    simp [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have dil : E t = r • E 1 := by
    ext x
    rw [Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr rp.le) (hx.1 i), ?_⟩,
        smul_inv_smul₀ rp.ne' x⟩
      rw [scale, inv_pow, rt, inv_mul_le_iff₀ pos, mul_one]
      exact hx.2
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => mul_nonneg rp.le (hy.1 i), ?_⟩
      rw [scale, rt]
      exact mul_le_of_le_one_right pos.le hy.2
  rw [dil, Measure.real, Measure.addHaar_smul_of_nonneg volume rp.le,
    Module.finrank_pi, Fintype.card_fin, rt, ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le]
  rfl

private lemma total_shells (n : ℕ) :
    let B := Finset.range (Nat.nthRoot 7 n + 1)
    let E := fun t : ℝ => {x : Fin 6 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i) ^ 6 ≤ t}
    let J := ∑ g ∈ B, (volume.real (E ((n : ℝ) - (g : ℝ)^7 + 1)) -
      volume.real (E ((n : ℝ) - (g : ℝ)^7)))
    (B.card : ℝ) / 64 ≤ J := by
  intro B E J
  have h : ∀ g ∈ B, (1 : ℝ) / 64 ≤
      volume.real (E ((n : ℝ) - (g : ℝ)^7 + 1)) -
      volume.real (E ((n : ℝ) - (g : ℝ)^7)) := by
    intro g hg
    have le : g ^ 7 ≤ n := (Nat.le_nthRoot_iff (by decide : 7 ≠ 0)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hg))
    have nonneg : 0 ≤ (n : ℝ) - (g : ℝ)^7 := sub_nonneg.mpr (by exact_mod_cast le)
    have lo : (1 : ℝ) / 64 ≤ volume.real (E 1) := shell_volume.1
    have sc : ∀ t : ℝ, 0 ≤ t → volume.real (E t) = t * volume.real (E 1) := shell_volume.2
    rw [sc _ (by positivity), sc _ nonneg]
    linarith
  have total := Finset.sum_le_sum h
  simpa [J, div_eq_mul_inv] using total

private lemma strip_sum {I : Type} [Fintype I] (s : Finset ℕ)
    (w : I → ℂ) (f : I → ℕ → ℂ)
    (h : ∀ a ∈ s, (∑ j, w j * f j a) = 0) :
    (∑ j, w j * ∑ a ∈ s, f j a) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero h

private lemma strip_pow {I : Type} [Fintype I] (s : Finset ℕ)
    (w : I → ℂ) (f : I → ℕ → ℂ) (k : ℕ)
    (h : ∀ a ∈ s, (∑ j, (w j * f j a) * (∑ b ∈ s, f j b) ^ k) = 0) :
    (∑ j, w j * (∑ a ∈ s, f j a) ^ (k+1)) = 0 := by
  simp only [pow_succ, ← mul_assoc]
  apply strip_sum
  intro a ha
  suffices he : (∑ j, w j * (∑ b ∈ s, f j b) ^ k * f j a) =
      ∑ j, (w j * f j a) * (∑ b ∈ s, f j b) ^ k by rw [he, h _ ha]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

private lemma ortho_bounded {M : ℕ} [NeZero M] {u n : ℕ} (hu : u < M)
    (hn : n < M) (hne : u ≠ n) :
    (∑ j : ZMod M, ZMod.stdAddChar (j * ((u : ZMod M) - (n : ZMod M)))) = 0 := by
  have h : (u : ZMod M) - (n : ZMod M) ≠ 0 := by
    intro eq
    have e := congrArg ZMod.val (sub_eq_zero.mp eq)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn] at e
    exact hne e
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), if_neg h, Nat.cast_zero]

private lemma summand_bound {k a n : ℕ} (hk : k ≠ 0)
    (h : a ∈ Finset.range (Nat.nthRoot k n + 1)) : a ^ k ≤ n :=
  (Nat.le_nthRoot_iff hk).mp (Nat.le_of_lt_succ (mem_range.mp h))

private lemma no_mixed {n : ℕ} (miss : ¬ ∃ a b c d e f g : ℕ, a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 7 = n) :
    let A := Finset.range (Nat.nthRoot 6 n + 1)
    let B := Finset.range (Nat.nthRoot 7 n + 1)
    let W : ZMod (8 * (n + 1)) → ℂ := fun j =>
      (∑ a ∈ A, ZMod.stdAddChar (j * ((a ^ 6 : ℕ) : ZMod (8 * (n + 1))))) ^ 6 *
        (∑ g ∈ B, ZMod.stdAddChar (j * ((g ^ 7 : ℕ) : ZMod (8 * (n + 1)))))
    (∑ j, W j * ZMod.stdAddChar (j * (-(n : ZMod (8 * (n + 1)))))) = 0 := by
  dsimp only
  simp only [mul_right_comm _ (∑ g ∈ range (Nat.nthRoot 7 n + 1), _) _, mul_comm _ (ZMod.stdAddChar (_ * (-(n : ZMod (8 * (n + 1))))))]
  apply strip_sum
  intro g hg
  simp only [mul_right_comm _ _ (ZMod.stdAddChar (_ * ((g ^ 7 : ℕ) : ZMod (8 * (n + 1)))))]
  apply strip_pow _ _ _ 5
  intro a ha
  apply strip_pow _ _ _ 4
  intro b hb
  apply strip_pow _ _ _ 3
  intro c hc
  apply strip_pow _ _ _ 2
  intro d hd
  apply strip_pow _ _ _ 1
  intro e he
  apply strip_pow _ _ _ 0
  intro f hf
  have hag := summand_bound (by decide : 7 ≠ 0) hg
  have haa := summand_bound (by decide : 6 ≠ 0) ha
  have hab := summand_bound (by decide : 6 ≠ 0) hb
  have hac := summand_bound (by decide : 6 ≠ 0) hc
  have had := summand_bound (by decide : 6 ≠ 0) hd
  have hae := summand_bound (by decide : 6 ≠ 0) he
  have haf := summand_bound (by decide : 6 ≠ 0) hf
  have ne : a^6 + b^6 + c^6 + d^6 + e^6 + f^6 + g^7 ≠ n :=
    fun eq => miss ⟨a,b,c,d,e,f,g,eq⟩
  have h := ortho_bounded (M := 8 * (n+1)) (by omega) (by omega) ne
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  simp only [pow_zero, mul_one, Nat.cast_add, sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
  ring

/-- A self-convolution squares the twisted sum. -/
private lemma square_sum {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (t : ZMod M) :
    (∑ j, h j * ZMod.stdAddChar (j * t)) ^ 2 =
      ∑ j, (∑ i, h i * h (j - i)) * ZMod.stdAddChar (j * t) := by
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j i =>
    h i * h (j - i) * ZMod.stdAddChar (j * t))]
  apply Finset.sum_congr rfl
  intro i _
  let f (j : ZMod M) := h i * h (j - i) * ZMod.stdAddChar (j * t)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight i) f)
  apply Finset.sum_congr rfl
  intro j _
  dsimp [f]
  rw [add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul]
  ring

private lemma energy_bound {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (t : ZMod M) :
    ‖∑ j, h j * ZMod.stdAddChar (j * t)‖ ^ 2 ≤ (M : ℝ) * ∑ j, ‖h j‖ ^ 2 := by
  have h1 : ‖∑ j, h j * ZMod.stdAddChar (j * t)‖ ≤ ∑ j, ‖h j‖ := by
    apply le_trans (norm_sum_le _ _)
    exact Finset.sum_le_sum fun j _ => le_of_eq (by
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one])
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod M => (1 : ℝ))
    (fun j => ‖h j‖)
  simpa [ZMod.card] using h2

private lemma high_energy {M : ℕ} [NeZero M] (h : ZMod M → ℂ) (t : ZMod M) (d : ℕ) :
    let D : (ZMod M → ℂ) → ZMod M → ℂ := fun w j => ∑ i, w i * w (j - i)
    ‖∑ j, h j * ZMod.stdAddChar (j * t)‖ ^ (2 ^ (d + 1)) ≤
      (M : ℝ) * ∑ j, ‖(D^[d] h) j‖ ^ 2 := by
  intro D
  induction d generalizing h with
  | zero =>
    simpa using energy_bound h t
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ' 2 (d + 1), pow_mul, ← norm_pow, square_sum]
    exact ih (D h)

/-- Subtraction at frequency zero shifts every coefficient by the same real
number. This permits large positive deviations, since only a lower bound
on the real part of the sum is needed. -/
private lemma small_part {m : ℕ} [NeZero m] (w : ZMod m → ℂ) (P : Finset (ZMod m))
    (t : ZMod m) (u : ℝ) (hu : 0 < u)
    (h :
      let k := fun j => if j ∈ P then 0 else w j
      let D : (ZMod m → ℂ) → ZMod m → ℂ := fun f j => ∑ i, f i * f (j - i)
      ∃ b : ℝ, 0 ≤ b ∧ ∃ d : ℕ,
        let f := fun j => k j - (if j = 0 then (b : ℂ) else 0)
        (m : ℝ) * (∑ j, ‖(D^[d] f) j‖ ^ 2) < (b + u) ^ (2 ^ (d+1))) :
    -u < (∑ j ∈ Pᶜ, w j * ZMod.stdAddChar (j * t)).re := by
  let k := fun j => if j ∈ P then 0 else w j
  obtain ⟨b, hb, d, hd⟩ := h
  let f := fun j => k j - (if j = 0 then (b : ℂ) else 0)
  have hv := lt_of_le_of_lt (high_energy f t d) hd
  have hs := (pow_lt_pow_iff_left₀ (norm_nonneg _) (add_nonneg hb hu.le)
    (by positivity : 2 ^ (d+1) ≠ (0 : ℕ))).mp hv
  have eq : (∑ j ∈ Pᶜ, w j * ZMod.stdAddChar (j * t)) =
      ∑ j, k j * ZMod.stdAddChar (j * t) := by
    rw [← Finset.sum_add_sum_compl P (fun j => k j * ZMod.stdAddChar (j * t))]
    rw [Finset.sum_eq_zero (s := P) (f := fun j => k j * ZMod.stdAddChar (j * t))
      (fun j hj => by simp [k, hj]), zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    simp [k, Finset.mem_compl.mp hj]
  have val : (∑ j, f j * ZMod.stdAddChar (j * t)) =
      (∑ j, k j * ZMod.stdAddChar (j * t)) - b := by
    simp [f, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [val] at hs
  have ht := lt_of_le_of_lt (Complex.abs_re_le_norm _) hs
  rw [Complex.sub_re, Complex.ofReal_re] at ht
  rw [eq]
  linarith [(abs_lt.mp ht).1]

private lemma nonzero_of_parts {m : ℕ} [NeZero m] (w : ZMod m → ℂ) (P : Finset (ZMod m))
    (t : ZMod m) (u : ℝ)
    (big : u ≤ (∑ j ∈ P, w j * ZMod.stdAddChar (j * t)).re)
    (small : -u < (∑ j ∈ Pᶜ, w j * ZMod.stdAddChar (j * t)).re) :
    (∑ j, w j * ZMod.stdAddChar (j * t)) ≠ 0 := by
  intro eq
  rw [← Finset.sum_add_sum_compl P] at eq
  have hz := congrArg Complex.re eq
  rw [Complex.add_re, Complex.zero_re] at hz
  linarith

private lemma numerical_margin {M X c S J T : ℝ}
    (hm : 0 < M) (hx : 0 < X) (hc : 0 < c) (hs : c ≤ S)
    (hj : X / 64 ≤ J) (h : M * J * S - c / 128 * (M * X) ≤ T) :
    c / 128 * (M * X) ≤ T := by
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have hu : M * (X / 64) * c ≤ M * J * S := by gcongr
  linarith
/-- Uniform positive lower bound on the truncated singular series for
locally soluble targets. The l-th summand uses denominator l+1. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c d e f g : ℕ,
      Nat.ModEq (p ^ k) (a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 7) n) →
    let Q := Nat.nthRoot 32 n
    let S : ℂ := ∑ l ∈ Finset.range Q,
      ∑ a ∈ (Finset.range (l+1)).filter (fun a => Nat.Coprime a (l+1)),
        let χ := fun x : ℕ => ZMod.stdAddChar ((a : ZMod (l+1)) * (x : ZMod (l+1)))
        ((∑ x ∈ Finset.range (l+1), χ (x^6)) / ((l : ℂ)+1))^6 *
        ((∑ x ∈ Finset.range (l+1), χ (x^7)) / ((l : ℂ)+1)) * star (χ n)
    c ≤ S.re

/-- Major-arc approximation from below. The shell expression keeps the
geometric factor separate from the complete residue sums. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let Q := Nat.nthRoot 32 n
    let S : ℂ := ∑ l ∈ Finset.range Q,
      ∑ a ∈ (Finset.range (l+1)).filter (fun a => Nat.Coprime a (l+1)),
        let χ := fun x : ℕ => ZMod.stdAddChar ((a : ZMod (l+1)) * (x : ZMod (l+1)))
        ((∑ x ∈ Finset.range (l+1), χ (x^6)) / ((l : ℂ)+1))^6 *
        ((∑ x ∈ Finset.range (l+1), χ (x^7)) / ((l : ℂ)+1)) * star (χ n)
    let A := Finset.range (Nat.nthRoot 6 n + 1)
    let B := Finset.range (Nat.nthRoot 7 n + 1)
    let W : ZMod (8 * (n + 1)) → ℂ := fun j =>
      (∑ a ∈ A, ZMod.stdAddChar (j * ((a ^ 6 : ℕ) : ZMod (8 * (n + 1))))) ^ 6 *
        (∑ g ∈ B, ZMod.stdAddChar (j * ((g ^ 7 : ℕ) : ZMod (8 * (n + 1)))))
    let P := Finset.univ.filter fun j : ZMod (8 * (n+1)) =>
      ∃ q : Fin Q, let u := ((q.val + 1 : ℕ) : ZMod (8 * (n+1))) * j
                   min u.val (-u).val ≤ 8 * Q
    let E := fun t : ℝ => {x : Fin 6 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i) ^ 6 ≤ t}
    let J := ∑ g ∈ B, (volume.real (E ((n : ℝ) - (g : ℝ)^7 + 1)) -
      volume.real (E ((n : ℝ) - (g : ℝ)^7)))
    let M : ℝ := ↑(8 * (n+1) : ℕ)
    M * J * S.re - ε * (M * B.card) ≤
      (∑ j ∈ P, W j * ZMod.stdAddChar (j * (-(n : ZMod (8 * (n+1)))))).re

/-- A one-sided high moment bound for the minor frequencies. Every
iteration is a self-convolution in the finite additive group. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let Q := Nat.nthRoot 32 n
    let A := Finset.range (Nat.nthRoot 6 n + 1)
    let B := Finset.range (Nat.nthRoot 7 n + 1)
    let W : ZMod (8 * (n + 1)) → ℂ := fun j =>
      (∑ a ∈ A, ZMod.stdAddChar (j * ((a ^ 6 : ℕ) : ZMod (8 * (n + 1))))) ^ 6 *
        (∑ g ∈ B, ZMod.stdAddChar (j * ((g ^ 7 : ℕ) : ZMod (8 * (n + 1)))))
    let P := Finset.univ.filter fun j : ZMod (8 * (n+1)) =>
      ∃ q : Fin Q, let u := ((q.val + 1 : ℕ) : ZMod (8 * (n+1))) * j
                   min u.val (-u).val ≤ 8 * Q
    let h := fun j => if j ∈ P then 0 else W j
    let D : (ZMod (8*(n+1)) → ℂ) → ZMod (8*(n+1)) → ℂ := fun w j => ∑ i, w i * w (j - i)
    let M : ℝ := ↑(8 * (n+1) : ℕ)
    ∃ b : ℝ, 0 ≤ b ∧ ∃ d : ℕ,
      let f := fun j => h j - (if j = 0 then (b : ℂ) else 0)
      M * (∑ j, ‖(D^[d] f) j‖ ^ 2) < (b + ε * (M * B.card)) ^ (2 ^ (d+1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401478_R1.H2 := by
  rintro ⟨c, hc, N, loc⟩ major minor
  have hp : 0 < c / 128 := by positivity
  obtain ⟨N₂, h₂⟩ := major (c / 128) hp
  obtain ⟨N₃, h₃⟩ := minor (c / 128) hp
  refine ⟨max N (max N₂ N₃), ?_⟩
  intro n hn localReps
  have hS := loc n (by omega) localReps
  have hM := h₂ n (by omega)
  have hE := h₃ n (by omega)
  let m := 8 * (n+1)
  let : NeZero m := ⟨by unfold m; omega⟩
  let Q := Nat.nthRoot 32 n
  let A := Finset.range (Nat.nthRoot 6 n + 1)
  let B := Finset.range (Nat.nthRoot 7 n + 1)
  let W : ZMod (8 * (n + 1)) → ℂ := fun j =>
    (∑ a ∈ A, ZMod.stdAddChar (j * ((a ^ 6 : ℕ) : ZMod (8 * (n + 1))))) ^ 6 *
      (∑ g ∈ B, ZMod.stdAddChar (j * ((g ^ 7 : ℕ) : ZMod (8 * (n + 1)))))
  let P := Finset.univ.filter fun j : ZMod (8 * (n+1)) =>
    ∃ q : Fin Q, let u := ((q.val + 1 : ℕ) : ZMod (8 * (n+1))) * j
                 min u.val (-u).val ≤ 8 * Q
  let t := -(n : ZMod (8 * (n+1)))
  let u := c / 128 * ((m : ℝ) * (B.card : ℝ))
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have hb : 0 < (B.card : ℝ) := by
    simp [B]
    positivity
  have big : u ≤ (∑ j ∈ P, W j * ZMod.stdAddChar (j * t)).re :=
    numerical_margin hm hb hc hS (total_shells n) hM
  have small := small_part W P t u (by unfold u; positivity) hE
  by_contra miss
  exact nonzero_of_parts W P t u big small (no_mixed miss)

end OMA.R_oeis_a401478_R1_H2_R1
