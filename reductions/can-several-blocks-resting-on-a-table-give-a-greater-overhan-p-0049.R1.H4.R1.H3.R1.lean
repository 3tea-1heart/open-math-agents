import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H3.R1 of step can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H3
-- Credit: @jobiweiss

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1

open Finset Real
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

-- A finite weighted version of Hoeffding's lemma on a unit interval.
private theorem tilt {ι : Type} [Fintype ι] (f x : ι → ℝ) (c b : ℝ)
    (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (hp : 0 < ∑ i, f i)
    (hx : ∀ i, f i ≠ 0 → x i ∈ Set.Icc (c - 1/2) (c + 1/2)) :
    ∑ i, f i * exp (b*x i) ≤ (∑ i, f i) *
      exp (b * ((∑ i, f i * x i) / ∑ i, f i) + b^2/8) := by
  let M := fun t : ℝ => ∑ i, f i * exp (t * x i)
  let J := fun t : ℝ => ∑ i, f i * exp (t * x i) * x i
  let K := fun t : ℝ => ∑ i, f i * exp (t * x i) * x i * x i
  have pos (t) : 0 < M t := by
    obtain ⟨i,hu⟩ : ∃ i, 0 < f i := by
      by_contra! h
      exact hp.not_ge (Finset.sum_nonpos fun j _ => h j)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hf j) (exp_pos _).le)
      ⟨i,Finset.mem_univ _,mul_pos hu (exp_pos _)⟩
  have term (t : ℝ) (i) : HasDerivAt (fun z => f i * exp (z * x i))
      (f i * exp (t * x i) * x i) t := by
    simpa [mul_assoc] using (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (f i))
  have dm (t) : HasDerivAt M (J t) t := HasDerivAt.fun_sum fun i _ => term t i
  have dj (t) : HasDerivAt J (K t) t :=
    HasDerivAt.fun_sum fun i _ => (term t i).mul_const (x i)
  have var (t) : K t - 2*c*J t + c^2*M t ≤ (1/4)*M t := by
    unfold K J M
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : f i = 0
    · simp [h]
    have h1 := mul_nonneg (sub_nonneg.mpr (hx i h).1) (sub_nonneg.mpr (hx i h).2)
    linarith only [mul_nonneg (mul_nonneg (hf i) (exp_pos (t * x i)).le) h1]
  have dp (t : ℝ) := ((dj t).fun_div (dm t) (pos t).ne').fun_sub
    ((hasDerivAt_id' t).div_const 4)
  have mono : Antitone (fun t => J t / M t - t / 4) := by
    apply antitone_of_deriv_nonpos (fun t => (dp t).differentiableAt)
    intro t
    rw [(dp t).deriv, sub_nonpos, div_le_iff₀ (sq_pos_of_pos (pos t))]
    linarith only [mul_le_mul_of_nonneg_right (var t) (pos t).le, sq_nonneg (J t - c*M t)]
  let m := J 0 / M 0
  have dl (t : ℝ) := (((dm t).log (pos t).ne').fun_sub
    ((hasDerivAt_id' t).mul_const m)).fun_sub (((hasDerivAt_id' t).pow 2).div_const 8)
  have anti : AntitoneOn (fun t => log (M t) - t*m - t^2/8) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (dl t).continuousAt.continuousWithinAt)
      (fun t _ => (dl t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dl t).deriv]
    have h := mono (show 0 ≤ t from interior_subset ht)
    dsimp [m] at *
    norm_num at h ⊢
    linarith
  have h := anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hb) hb
  have m0 : M 0 = ∑ i, f i := by simp [M]
  have j0 : J 0 = ∑ i, f i * x i := by simp [J]
  have g : log (M b) ≤ log (M 0) + (b*m + b^2/8) := by linarith
  have l := (log_le_iff_le_exp (pos b)).mp g
  rw [exp_add, exp_log (pos 0)] at l
  unfold m at l
  rw [m0, j0] at l
  exact l

-- Compare the two sets of contact loads with the same force and moment.
private theorem transfer {ι : Type} [Fintype ι] (f x g y : ι → ℝ) (c b a : ℝ)
    (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hp : 0 < ∑ i, f i)
    (hx : ∀ i, f i ≠ 0 → x i ∈ Set.Icc (c - 1/2) (c + 1/2))
    (hw : ∑ i, g i = ∑ i, f i) (hm : ∑ i, g i * y i = ∑ i, f i * x i) :
    ∑ i, f i * exp (b*x i - a) ≤ ∑ i, g i * exp (b*y i - (a-b^2/8)) := by
  let m := (∑ i, f i * x i) / ∑ i, f i
  have bal : m * ∑ i, f i = ∑ i, f i * x i := div_mul_cancel₀ _ hp.ne'
  have mean : ∑ i, g i * (b*y i - b*m + 1) = ∑ i, f i := by
    simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_left_comm (g _) b]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hm, hw, mul_comm _ m, bal]; ring
  calc
    _ = (∑ i, f i * exp (b*x i)) * exp (-a) := by
      simp only [Finset.sum_mul, sub_eq_add_neg, exp_add, mul_assoc]
    _ ≤ ((∑ i, f i) * exp (b*m+b^2/8)) * exp (-a) :=
      mul_le_mul_of_nonneg_right (tilt f x c b hb hf hp hx) (exp_pos _).le
    _ = (∑ i, g i * (b*y i - b*m + 1)) * exp (b*m + b^2/8 - a) := by
      rw [mean, mul_assoc, ← exp_add, sub_eq_add_neg]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hg i)
      calc
        _ ≤ exp (b*y i - b*m) * exp (b*m + b^2/8 - a) :=
          mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring

private theorem moments {N : ℕ} {s : Stack N} (hs : IsBalanced s)
    (b : ℝ) (hb : 0 ≤ b) :
    (∑ i, exp (b*s.x i - (s.layer i:ℝ)*b^2/8)) ≤ N := by
  obtain ⟨_, F, p, nn, touch, force, moment⟩ := hs
  let T := fun i j => F i j * exp (b*p i j - (supportLayer s.layer j:ℝ)*b^2/8)
  have row (i : Fin N) : exp (b*s.x i - (s.layer i:ℝ)*b^2/8) +
      ∑ k, T k (some i) ≤ ∑ j, T i j := by
    let f : Option (Fin N) → ℝ := fun j => j.elim 1 (fun k => F k (some i))
    let x : Option (Fin N) → ℝ := fun j => j.elim (s.x i) (fun k => p k (some i))
    have n (j) : 0 ≤ f j := by cases j; exact zero_le_one; exact nn _ _
    have hp : 0 < ∑ j, f j := by
      rw [Fintype.sum_option]
      exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => n _)
    have h (j) (hj : f j ≠ 0) : x j ∈ Set.Icc (s.x i - 1/2) (s.x i + 1/2) := by
      cases j with
      | none => change s.x i ∈ _; constructor <;> linarith
      | some k => exact (touch k (some i) hj).2.2
    have hw : ∑ j, F i j = ∑ j, f j := by rw [force, Fintype.sum_option f]; rfl
    have hm : ∑ j, F i j * p i j = ∑ j, f j * x j := by
      rw [moment, Fintype.sum_option (fun j => f j * x j)]
      simp [f,x]
    have t := transfer f x (F i) (p i) _ b ((s.layer i:ℝ)*b^2/8) hb n (nn i) hp h hw hm
    rw [Fintype.sum_option] at t
    refine le_trans (le_of_eq ?_) (le_trans t (le_of_eq ?_))
    · simp [T, f, x, supportLayer]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : F i j = 0
    · simp [T, hz]
    unfold T
    rw [(touch i j hz).1, Nat.cast_add, Nat.cast_one]
    ring_nf
  have table : ∑ i, F i none = (N : ℝ) := by
    have tot := Finset.sum_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ from rfl) (fun i _ => force i)
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib] at tot
    rw [Finset.sum_comm (f := fun i k => F k (some i))] at tot
    simpa using tot
  have ht : ∑ i, T i none ≤ ∑ i, F i none := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : F i none = 0
    · simp [T,hz]
    have hp : p i none ≤ 0 := (touch i none hz).2.2
    simp only [T, supportLayer, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact mul_le_of_le_one_right (nn _ _) (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hp))
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp_rw [Fintype.sum_option, Finset.sum_add_distrib] at tot
  rw [Finset.sum_comm (f := fun i k => T k (some i))] at tot
  exact (le_of_add_le_add_right tot).trans (ht.trans_eq table)

-- Only the part to the right of the table edge is controlled.
private theorem pointwise {N : ℕ} {s : Stack N} (hs : IsBalanced s)
    (i : Fin N) (hx : 0 ≤ s.x i) : 2*(s.x i)^2 ≤ (s.layer i:ℝ)*log N := by
  let L : ℝ := s.layer i
  have hl : 0 < L := by
    have h : 0 < s.layer i := (hs.1.1 i).1
    exact Nat.cast_pos.mpr h
  let b := 4 * s.x i / L
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) hx) hl.le
  have bound : exp (b*s.x i - L*b^2/8) ≤ N :=
    (Finset.single_le_sum (f := fun j => exp (b*s.x j - (s.layer j:ℝ)*b^2/8))
      (fun j _ => (exp_pos _).le) (Finset.mem_univ i)).trans (moments hs b hb)
  have he := log_le_log (exp_pos _) bound
  rw [log_exp] at he
  have eq : b*s.x i - L*b^2/8 = 2*(s.x i)^2 / L := by
    unfold b
    field_simp
    ring
  rw [eq, div_le_iff₀' hl] at he
  exact he

/-- If all blocks lie in the first H layers, this bounds the rightmost edge
    in units of one block length, measured from the edge of the table. -/
private theorem overhang_bound {N : ℕ} (hN : 0 < N) {s : Stack N} (hs : IsBalanced s)
    (H : ℕ) (height : ∀ i, s.layer i ≤ H) :
    overhang hN s ≤ 1/2 + Real.sqrt ((H:ℝ) * Real.log N / 2) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hl := Real.log_nonneg hn
  unfold overhang
  apply Finset.sup'_le
  intro i _
  by_cases hx : 0 ≤ s.x i
  · have hh : (s.layer i:ℝ) ≤ H := by exact_mod_cast height i
    have le := (pointwise hs i hx).trans (mul_le_mul_of_nonneg_right hh hl)
    have h : s.x i ≤ Real.sqrt ((H:ℝ)*Real.log N / 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith
  linarith [Real.sqrt_nonneg ((H:ℝ)*Real.log N / 2)]

def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (i : Fin N), IsBalanced s →
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    (∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t) ∨
    (∀ d m : ℕ, 3+d*(d+1)*(2*d+1) = 3*m → m ≤ N → (d:ℝ)/2 + (C N-C m) < s.x i)

def H2 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (i : Fin N), IsBalanced s →
    let U := univ.filter (fun j => 1 < s.layer j)
    (∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t) ∨
    ∀ z : ℝ, ∃ c v : U → ℝ,
      (∀ j k : U, s.layer j.1 = s.layer k.1 + 1 →
        ∀ x ∈ Set.Icc (s.x j.1-1/2) (s.x j.1+1/2),
        x ∈ Set.Icc (s.x k.1-1/2) (s.x k.1+1/2) →
          c j+x*v j ≤ c k+x*v k) ∧
      (∀ j : U, s.layer j.1 = 2 → c j+z*v j ≤ 0 ∧ c j+(z+1)*v j ≤ 0) ∧
      0 < ∑ j : U, (c j+s.x j.1*v j)

theorem main : H1 → H2 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H3 := by
  intro h1 h2 N hN s i hs
  let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
  rcases h1 N hN s i hs with h | hc
  · exact Or.inl h
  rcases h2 N hN s i hs with h | hv
  · exact Or.inl h
  have mono : C 1 ≤ C N := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
    intro k _ _
    exact div_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hx : 0 ≤ s.x i := by
    have h : ((0:ℕ):ℝ)/2 + (C N-C 1) < s.x i := hc 0 1 (by decide) hN
    rw [Nat.cast_zero, zero_div, zero_add] at h
    exact (sub_nonneg.mpr mono).trans h.le
  exact Or.inr ⟨hc, pointwise hs i hx, moments hs, hv⟩

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H3_R1
