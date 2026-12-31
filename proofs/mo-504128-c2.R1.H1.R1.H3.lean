import OMAReductions.R_mo_504128_c2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

/-!
# Twisting by a Jacobi symbol without a coprimality assumption on the moduli

A large squarefree q has a prime divisor p absent from m. The Chinese remainder
theorem prescribes a nonsquare at p and 1 modulo m(q/p).
-/

noncomputable section
namespace GreenAnalytic
open Finset DirichletCharacter

lemma jac_mod {x y q : ℕ} (h : x ≡ y [MOD q]) :
    jacobiSym x q = jacobiSym y q := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_mod, ← Int.natCast_mod]
  exact congrArg Nat.cast (show x%q=y%q from h)

lemma jac_mul (x y q : ℕ) :
    jacobiSym (↑(x*y:ℕ)) q = jacobiSym x q * jacobiSym y q := by
  rw [Nat.cast_mul,jacobiSym.mul_left]

lemma jac_nonunit {x q : ℕ} [NeZero q] (h : ¬ x.Coprime q) :
    jacobiSym x q = 0 := by
  rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast]
  exact h

/-- Simultaneous inflation of the two characters to the product modulus. -/
def twist {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (q : ℕ) [NeZero q] :
    DirichletCharacter ℂ (m*q) where
  toFun x := χ x.val * (jacobiSym x.val q : ℂ)
  map_one' := by
    have e : (1 : ZMod (m*q)).val ≡ 1 [MOD m*q] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by simp)
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr (e.of_dvd (Nat.dvd_mul_right m q))
    rw [he,jac_mod (e.of_dvd (Nat.dvd_mul_left q m))]
    simp [jacobiSym.one_left]
  map_mul' x y := by
    have e : (x*y).val ≡ x.val*y.val [MOD m*q] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by simp)
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr (e.of_dvd (Nat.dvd_mul_right m q))
    rw [he,jac_mod (e.of_dvd (Nat.dvd_mul_left q m)),jac_mul,Nat.cast_mul,map_mul,Int.cast_mul]
    ring
  map_nonunit' x hx := by
    have e : ¬ x.val.Coprime (m*q) := by
      rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
      exact hx
    rw [Nat.coprime_mul_iff_right] at e
    by_cases hm : x.val.Coprime m
    · rw [jac_nonunit (fun hq => e ⟨hm,hq⟩),Int.cast_zero,mul_zero]
    · rw [χ.map_nonunit (fun hu => hm ((ZMod.isUnit_iff_coprime _ _).mp hu)),zero_mul]

lemma twist_apply {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (q : ℕ) [NeZero q] (n : ℕ) :
    twist χ q n = χ n * (jacobiSym n q : ℂ) := by
  have e : (n : ZMod (m*q)).val ≡ n [MOD m*q] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _)
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr (e.of_dvd (Nat.dvd_mul_right m q))
  change χ ((n : ZMod (m*q)).val) * (jacobiSym (n : ZMod (m*q)).val q : ℂ) = _
  rw [he,jac_mod (e.of_dvd (Nat.dvd_mul_left q m))]

lemma new_prime {m q : ℕ} (hm : m ≠ 0) (hl : m < q) (hs : Squarefree q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ m := by
  by_contra! h
  have he : q.primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hu,hv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hu, h p hu hv, hm⟩
  have ht := (prod_dvd_prod_of_subset _ _ (fun i => i) he).trans (Nat.prod_primeFactors_dvd m)
  rw [Nat.prod_primeFactors_of_squarefree hs] at ht
  exact (not_le.mpr hl) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ht)

lemma jac_witness {m q : ℕ} (hm : m ≠ 0) (hl : m < q) (ho : Odd q) (hs : Squarefree q) :
    ∃ n : ℕ, (n : ZMod m) = 1 ∧ jacobiSym n q = -1 := by
  obtain ⟨p,hp,hpq,hpm⟩ := new_prime hm hl hs
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hpq)
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hp (ZMod.natCast_self p)]
    exact h2
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare hch
  obtain ⟨r,rfl⟩ := hpq
  have hr : r ≠ 0 := by rintro rfl; simp at hl
  have he := (hp.coprime_iff_not_dvd.mpr hpm).mul_right (Nat.coprime_of_squarefree_mul hs)
  obtain ⟨n,hn,hn'⟩ := Nat.chineseRemainder he b.val 1
  have hbase : (n : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (hn'.of_dvd (Nat.dvd_mul_right m r))
  have hneg : legendreSym p n = -1 := by
    apply (legendreSym.eq_neg_one_iff' p).mpr
    rwa [(ZMod.natCast_eq_natCast_iff ..).mpr hn,ZMod.natCast_zmod_val]
  refine ⟨n,hbase,?_⟩
  rw [jacobiSym.mul_right' _ hp.ne_zero hr,← jacobiSym.legendreSym.to_jacobiSym,
    hneg,jac_mod (hn'.of_dvd (Nat.dvd_mul_left r m))]
  simp [jacobiSym.one_left]

lemma twist_nontrivial {m q : ℕ} [NeZero m] [NeZero q] (χ : DirichletCharacter ℂ m)
    (hl : m < q) (ho : Odd q) (hs : Squarefree q) : twist χ q ≠ 1 := by
  obtain ⟨n,he,hj⟩ := jac_witness (NeZero.ne m) hl ho hs
  intro heq
  have hw := twist_apply χ q n
  rw [heq,he,map_one,hj] at hw
  by_cases hu : IsUnit (n : ZMod (m*q))
  · rw [MulChar.one_apply hu] at hw
    norm_num at hw
  · rw [MulChar.map_nonunit _ hu] at hw
    norm_num at hw

end GreenAnalytic
end

noncomputable section
namespace GreenAnalytic
open Finset DirichletCharacter
open scoped ArithmeticFunction
variable {D : ℕ} [NeZero D]
def a (χ : DirichletCharacter ℂ D) (n : ℕ) : ℂ := χ n * (Λ n : ℂ)
def raw (χ : DirichletCharacter ℂ D) (t : ℕ) := ∑ n ∈ Icc 1 t, a χ n
end GreenAnalytic
end

/-! # Selecting residue classes by Dirichlet orthogonality -/

noncomputable section
namespace GreenAnalytic
open Complex Finset DirichletCharacter
open scoped ArithmeticFunction
variable {m q t : ℕ} [NeZero m] [NeZero q]

def w (q n : ℕ) : ℂ := (jacobiSym n q : ℂ) * (Λ n : ℂ)

lemma norm_w (q n : ℕ) : ‖w q n‖ ≤ Λ n := by
  have hu : ‖(jacobiSym n q : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy n q with h|h|h <;> simp [h]
  rw [w,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hu

def classSum (m q r t : ℕ) :=
  ∑ n ∈ Icc 1 t, if r = n % m then w q n else 0

lemma class_eq (q t : ℕ) [NeZero q] {r : ℕ} (hr : r < m) (hc : r.Coprime m) :
    (m.totient:ℂ) * classSum m q r t =
      ∑ χ : DirichletCharacter ℂ m, χ (r:ZMod m)⁻¹ * raw (twist χ q) t := by
  classical
  unfold raw classSum
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n hn
  have hu : IsUnit (r:ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hc
  have h := sum_char_inv_mul_char_eq ℂ hu (n:ZMod m)
  simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr] at h
  calc
    _ = (if r = n % m then (m.totient:ℂ) else 0) * w q n := by split <;> simp
    _ = _ := by
      rw [← h, sum_mul]
      apply sum_congr rfl
      intro χ hχ
      rw [a,twist_apply,w]
      ring

lemma class_bound {r : ℕ} (hr : r < m) (hc : r.Coprime m) {B : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ m, ‖raw (twist χ q) t‖ ≤ B) :
    ‖classSum m q r t‖ ≤ B := by
  classical
  have hp : (0:ℝ) < m.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hk : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [← mul_le_mul_iff_right₀ hp,← Complex.norm_natCast m.totient,← norm_mul,
     class_eq q t hr hc]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _χ : DirichletCharacter ℂ m, B)
  · apply sum_le_sum
    intro χ hχ
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)
  · rw [sum_const,card_univ,nsmul_eq_mul,hk,Complex.norm_natCast]

def picked (m q : ℕ) (R : Finset ℕ) (t : ℕ) :=
  ∑ n ∈ Icc 1 t, if n % m ∈ R then w q n else 0

lemma picked_eq (m q : ℕ) (R : Finset ℕ) (t : ℕ) :
    picked m q R t = ∑ r ∈ R, classSum m q r t := by
  unfold picked classSum
  rw [sum_comm (s := R)]
  apply sum_congr rfl
  intro n _
  simp

lemma picked_bound {R : Finset ℕ} (hr : ∀ r ∈ R, r < m ∧ r.Coprime m) {B : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ m, ‖raw (twist χ q) t‖ ≤ B) :
    ‖picked m q R t‖ ≤ R.card * B := by
  rw [picked_eq]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _r ∈ R, B)
  · exact sum_le_sum fun r hrr => class_bound (hr r hrr).1 (hr r hrr).2 h
  · rw [sum_const,nsmul_eq_mul]

end GreenAnalytic
end

/-!
# The prime powers where residue selection and green support disagree

Only higher powers can differ. Their entire mass is at most ψ(t) − θ(t).
-/

noncomputable section
namespace GreenAnalytic
open Complex Finset OMA.S_mo_504128_c2
open scoped ArithmeticFunction

def greenMass (m q : ℕ) (R : Finset ℕ) (t : ℕ) :=
  ∑ n ∈ greenIntegers m R t, (jacobiSym n q : ℝ) * Λ n

lemma green_error (m q : ℕ) (R : Finset ℕ) (t : ℕ) :
    ‖(greenMass m q R t : ℂ) - picked m q R t‖ ≤ Chebyshev.psi t - Chebyshev.theta t := by
  classical
  have he : Ioc 0 t = Icc 1 t := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  rw [greenMass,Complex.ofReal_sum,greenIntegers,Finset.sum_filter,picked,← sum_sub_distrib,
    Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,he,Finset.sum_filter]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro n hn
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
  by_cases hp : n.Prime
  · simp [hp,w]
  · rw [if_pos hp]
    have hw : ‖(jacobiSym n q : ℂ) * ↑(Λ n)‖ ≤ Λ n := norm_w _ _
    unfold w
    split <;> split <;> simp only [sub_self,sub_zero,zero_sub,norm_zero,norm_neg] <;>
      first | exact hw | exact ArithmeticFunction.vonMangoldt_nonneg

end GreenAnalytic
end

open GreenAnalytic
theorem OMA.solution : OMA.R_mo_504128_c2_R1_H1_R1.H3 := by
  intro m q t hm hq hl ho hs R hr B h
  have he := picked_bound (q := q) (t := t) hr (fun χ => h (twist χ q) (twist_nontrivial χ hl ho hs))
  have hd := (norm_sub_norm_le (greenMass m q R t : ℂ) (picked m q R t)).trans
    (green_error m q R t)
  rw [Complex.norm_real,Real.norm_eq_abs] at hd
  exact (sub_le_iff_le_add'.mp hd).trans (add_le_add he le_rfl)
