import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1
import Mathlib

/-!
# From paired diagonal offsets to the mass of three blocking families
Credit: @Zihanbubu. Source: https://oeis.org/A317190 and https://oeis.org/A274528.
Uses row_inj, col_inj and anti_inj from the R1 reduction by @Dub-Cee.

For each offset d look for the label on both diagonals of offsets d
and -d, with larger coordinate at most s*d + u. Ordinary offsets supply
row and column attacks. Even lower offsets 2i supply attacks at the
midpoint, so their slope is 2s-1. For s = (3+sqrt(5))/2 the two cutoffs
satisfy 2/s + 1/(2s-1) = 1. Density one for the paired test with any
positive linear allowance remains conjectural, separately for each label.
-/

namespace OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1
open Finset Filter Classical OMA.S_oeis_a317190 OMA.R_oeis_a317190_R1

private lemma transfer (p : ℕ) (X E : Finset ℕ) (f : ℕ → ℕ)
    (inj : Function.Injective f) (R : ℕ → ℕ → Prop)
    (uniq : ∀ i j n, R i n → R j n → i = j)
    (can : ∀ i ∈ Icc 1 p, f i ∉ E → ∃ n ∈ X, R i n) :
    p ≤ X.card + E.card := by
  let U := (Icc 1 p).filter fun i => f i ∉ E
  have pick : ∀ i ∈ U, ∃ n ∈ X, R i n := by
    intro i hi
    exact can i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  choose! g hg hR using pick
  have good : U.card ≤ X.card :=
    card_le_card_of_injOn g (fun i h => hg i h) (by
      intro i hi j hj eq
      exact uniq i j (g j) (eq ▸ hR i hi) (hR j hj))
  have bad : ((Icc 1 p).filter fun i => f i ∈ E).card ≤ E.card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn
  have tot := card_filter_add_card_filter_not (s := Icc 1 p) (fun i => f i ∈ E)
  rw [Nat.card_Icc] at tot
  unfold U at good
  omega

def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ (v t p q : ℕ) (s u : ℝ), 1 ≤ s → p ≤ t → 2*q ≤ t →
    s*p+u ≤ t → (2*s-1)*q+u ≤ t →
    let G := fun d : ℕ =>
      (∃ k : ℕ, a k (k+d) = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u) ∧
      (∃ k : ℕ, a (k+d) k = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u)
    2*p+q ≤
      ((Icc 1 t).filter fun n => ∃ k < n, a k n = v).card +
      ((Icc 1 t).filter fun n => ∃ k < n, a n k = v).card +
      ((Icc 1 t).filter fun n => ∃ k < n, a (2*n-k) k = v).card +
      3*((Icc 1 t).filter fun d => ¬ G d).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 ≤ 300 →
    (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop,
    let s := (3+Real.sqrt 5)/2
    let u := δ*t
    let G := fun d : ℕ =>
      (∃ k : ℕ, a k (k+d) = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u) ∧
      (∃ k : ℕ, a (k+d) k = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u)
    (((Icc 1 t).filter fun d => ¬ G d).card : ℝ) ≤ δ*t

theorem rays : H1 := by
  intro a ha v t p q s u hs hp hq bp bq
  let G := fun d : ℕ =>
    (∃ k : ℕ, a k (k+d) = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u) ∧
    (∃ k : ℕ, a (k+d) k = v ∧ ((k+d:ℕ):ℝ) ≤ s*d+u)
  let E := (Icc 1 t).filter fun d => ¬ G d
  let A := (Icc 1 t).filter fun n => ∃ k < n, a k n = v
  let B := (Icc 1 t).filter fun n => ∃ k < n, a n k = v
  let C := (Icc 1 t).filter fun n => ∃ k < n, a (2*n-k) k = v
  have good (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ t) (h₃ : i ∉ E) : G i := by
    by_contra hn
    exact h₃ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,hn⟩)
  have bd (i k : ℕ) (hi : i ≤ p) (h : ((k+i:ℕ):ℝ) ≤ s*i+u) : k+i ≤ t := by
    have ht : ((k+i:ℕ):ℝ) ≤ t := h.trans (le_trans (by gcongr) bp)
    exact_mod_cast ht
  have upper : p ≤ A.card + E.card := by
    apply transfer p A E id Function.injective_id
      (fun i n => ∃ k : ℕ, n = k+i ∧ a k n = v)
    · rintro i j n ⟨k,hk,ek⟩ ⟨l,hl,el⟩
      have := col_inj ha (ek.trans el.symm)
      omega
    intro i hi he
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    obtain ⟨k,hk,h⟩ := (good i il (iu.trans hp) he).1
    exact ⟨k+i,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,bd i k iu h⟩,k,by omega,hk⟩,
      k,rfl,hk⟩
  have lower : p ≤ B.card + E.card := by
    apply transfer p B E id Function.injective_id
      (fun i n => ∃ k : ℕ, n = k+i ∧ a n k = v)
    · rintro i j n ⟨k,hk,ek⟩ ⟨l,hl,el⟩
      have := row_inj ha (ek.trans el.symm)
      omega
    intro i hi he
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    obtain ⟨k,hk,h⟩ := (good i il (iu.trans hp) he).2
    exact ⟨k+i,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,bd i k iu h⟩,k,by omega,hk⟩,
      k,rfl,hk⟩
  have mid : q ≤ C.card + E.card := by
    apply transfer q C E (fun i => 2*i) (by intro i j hij; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hij)
      (fun i n => ∃ k : ℕ, n = k+i ∧ a (k+2*i) k = v)
    · rintro i j n ⟨k,hk,ek⟩ ⟨l,hl,el⟩
      have h := anti_inj ha (show k+2*i+k=l+2*j+l by omega) (ek.trans el.symm)
      omega
    intro i hi he
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    obtain ⟨k,hk,h⟩ := (good (2*i) (by omega) (by omega) he).2
    have hz : (2*s-1)*i+u ≤ t := le_trans (by gcongr; linarith) bq
    push_cast at h
    have hb : (k:ℝ)+i ≤ t := by linarith
    have hu : k+i ≤ t := by exact_mod_cast hb
    refine ⟨k+i,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,k,by omega,?_⟩,k,rfl,hk⟩
    rwa [show 2*(k+i)-k = k+2*i by omega]
  change 2*p+q ≤ A.card + B.card + C.card + 3*E.card
  omega

theorem main : H1 → H2 → OMA.R_oeis_a317190_R1_H2_R1_H1_R1.H2 := by
  intro geo dens a h0 ha v
  dsimp only
  intro ε he
  let δ := min (ε/7) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have he' : 7*δ ≤ ε := by linarith [show δ ≤ ε/7 from min_le_left _ _]
  obtain ⟨N,hN⟩ := exists_nat_gt (3/δ)
  filter_upwards [dens a h0 ha v δ hd,eventually_ge_atTop N] with t ht tn
  let s := (3+Real.sqrt 5)/2
  let x := (3-Real.sqrt 5)/2
  let y := Real.sqrt 5-2
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs : 2 ≤ s := by unfold s; nlinarith only [hsq, Real.sqrt_nonneg 5]
  have hx : 0 ≤ x := by unfold x; nlinarith only [hsq]
  have hy : 0 ≤ y := by unfold y; nlinarith only [hsq, Real.sqrt_nonneg 5]
  have ix : s*x = 1 := by unfold s x; nlinarith only [hsq]
  have iy : (2*s-1)*y = 1 := by unfold s y; nlinarith only [hsq]
  have tot : 2*x+y = 1 := by unfold x y; ring
  let L := (1-δ)*t
  have pos : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hδ) (by positivity)
  let p := ⌊x*L⌋₊
  let q := ⌊y*L⌋₊
  have bp : s*p + δ*t ≤ t := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hx pos))
      (show 0 ≤ s by linarith)
    rw [← mul_assoc s x L,ix,one_mul] at h
    change s * p ≤ L at h
    unfold L at h
    linarith
  have bq : (2*s-1)*q + δ*t ≤ t := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hy pos))
      (show 0 ≤ 2*s-1 by linarith)
    rw [← mul_assoc (2*s-1) y L,iy,one_mul] at h
    change (2*s-1) * q ≤ L at h
    unfold L at h
    linarith
  have hp : p ≤ t := by
    have : (p:ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have hq : 2*q ≤ t := by
    have : 2*(q:ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have mass := geo a ha v t p q s (δ*t) (by linarith) hp hq bp bq
  dsimp only at mass ht
  have cover : L-3 ≤ 2*p+(q:ℝ) := by
    have pp : x*L < (p:ℝ)+1 := Nat.lt_floor_add_one _
    have qq : y*L < (q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [pp,qq,congrArg (fun b => b * L) tot]
  have big : 3 ≤ δ*t := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp (hN.trans_le (by exact_mod_cast tn))).le
  have massR := (Nat.cast_le (α := ℝ)).mpr mass
  unfold s at massR
  push_cast at massR ht
  unfold L at cover
  linarith only [massR,ht,cover,big,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) t)]

end OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R1
