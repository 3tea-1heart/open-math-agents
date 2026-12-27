import OMAStatements.S_mo_364828
import Mathlib

-- Problem: mo-364828
-- Upstream: https://mathoverflow.net/questions/364828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_364828
open OMA.S_mo_364828
open Finset PowerSeries

lemma fs (n : ℕ) (f : ℕ → ℤ) : finSum n f = ∑ i ∈ range (n+1), f i := by
  induction n <;> simp [finSum, sum_range_succ, *]

def enc2 (f : PS2) : ℤ⟦X⟧⟦X⟧ := .mk fun a => .mk (f a)
def enc4 (f : PS4) : ℤ⟦X⟧⟦X⟧⟦X⟧⟦X⟧ := .mk fun a => .mk fun b => enc2 (f a b)

lemma enc2_inj : Function.Injective enc2 := fun f g h => by
  funext a b
  simpa [enc2] using congr(coeff b (coeff a $h))
lemma enc4_inj : Function.Injective enc4 := fun f g h => by
  funext a b c d
  simpa [enc4, enc2] using congr(coeff d (coeff c (coeff b (coeff a $h))))

lemma enc2_mul (f g : PS2) : enc2 (mul2 f g) = enc2 f * enc2 g := by
  ext a b
  simp only [enc2, coeff_mk, mul2, fs, coeff_mul, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
lemma enc4_mul (f g : PS4) : enc4 (mul4 f g) = enc4 f * enc4 g := by
  ext a b c d
  simp only [enc4, enc2, coeff_mk, mul4, fs, coeff_mul, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma comm4 (f g : PS4) : mul4 f g = mul4 g f := enc4_inj (by simp [enc4_mul, mul_comm])
lemma assoc4 (f g h : PS4) : mul4 (mul4 f g) h = mul4 f (mul4 g h) :=
  enc4_inj (by simp [enc4_mul, mul_assoc])
lemma lc4 (f g h : PS4) : mul4 f (mul4 g h) = mul4 g (mul4 f h) :=
  enc4_inj (by simp [enc4_mul, mul_left_comm])
lemma comm2 (f g : PS2) : mul2 f g = mul2 g f := enc2_inj (by simp [enc2_mul, mul_comm])
lemma lc2 (f g h : PS2) : mul2 f (mul2 g h) = mul2 g (mul2 f h) :=
  enc2_inj (by simp [enc2_mul, mul_left_comm])

def mono4 (i j k l : ℕ) : PS4 := fun a b c d =>
  if a = i ∧ b = j ∧ c = k ∧ d = l then 1 else 0
def mono2 (i j : ℕ) : PS2 := fun a b => if a = i ∧ b = j then 1 else 0

lemma mono4_mul (i j k l : ℕ) (f : PS4) (a b c d : ℕ) :
    mul4 (mono4 i j k l) f a b c d =
      if i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ l ≤ d then f (a-i) (b-j) (c-k) (d-l) else 0 := by
  simp only [mul4, mono4, fs, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_irrel, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp_all

lemma mono2_mul (i j : ℕ) (f : PS2) (a b : ℕ) :
    mul2 (mono2 i j) f a b =
      if i ≤ a ∧ j ≤ b then f (a-i) (b-j) else 0 := by
  simp only [mul2, mono2, fs, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_irrel, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp_all

lemma mono4_s (i j k l : ℕ) (h : i+j = k+l) : IsSegre (mono4 i j k l) :=
  fun _ _ _ _ _ => if_neg (by omega)
lemma mono2_s (i j : ℕ) (h : (i+j)%2 = 0) : IsVeronese (mono2 i j) :=
  fun _ _ _ => if_neg (by omega)

def j4 := mono4 2 0 2 0
def k4 := mono4 2 0 0 2
lemma j4_J : InJ4 j4 := ⟨mono4_s 2 0 2 0 rfl, fun _ _ _ _ _ => if_neg (by omega)⟩

lemma j4_cancel {f g : PS4} (h : mul4 j4 f = mul4 j4 g) : f = g := by
  funext a b c d
  simpa [j4, mono4_mul] using congr($h (a+2) b (c+2) d)

lemma t_mul (f : PS4) (a b c d : ℕ) :
    mul4 tElem4 f a b c d =
      (if 1 ≤ a ∧ 1 ≤ d then f (a-1) b c (d-1) else 0) -
      (if 1 ≤ b ∧ 1 ≤ c then f a (b-1) (c-1) d else 0) := by
  have h : mul4 tElem4 f a b c d =
      mul4 (mono4 1 0 0 1) f a b c d - mul4 (mono4 0 1 1 0) f a b c d := by
    simp only [mul4, tElem4, mono4, fs, sub_mul, sum_sub_distrib]
  simp [h, mono4_mul]

lemma segre_mul {f g : PS4} (hf : IsSegre f) (hg : IsSegre g) :
    IsSegre (mul4 f g) := by
  intro a b c d h
  simp only [mul4, fs]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => sum_eq_zero fun k hk =>
    sum_eq_zero fun l hl => ?_
  simp only [mem_range] at hi hj hk hl
  by_cases hh : i+j = k+l
  · rw [hg _ _ _ _ (by omega), mul_zero]
  · rw [hf _ _ _ _ hh, zero_mul]

lemma t_cancel {n : ℕ} {f g : PS4}
    (h : ∀ a b c d, c < n → mul4 tElem4 f a b c d = mul4 tElem4 g a b c d)
    (a b c d : ℕ) (hc : c < n) : f a b c d = g a b c d := by
  induction c generalizing a b d with
  | zero => simpa [t_mul] using h (a+1) b 0 (d+1) hc
  | succ c ih => simpa [t_mul, ih _ _ _ (by omega : c < n)] using h (a+1) b (c+1) (d+1) hc

lemma tpow_cancel (m : ℕ) {n : ℕ} {f g : PS4}
    (h : ∀ a b c d, c < n → mul4 (tPow4 m) f a b c d = mul4 (tPow4 m) g a b c d) :
    ∀ a b c d, c < n → f a b c d = g a b c d := by
  induction m with
  | zero => simpa [show tPow4 0 = mono4 0 0 0 0 from rfl, mono4_mul] using h
  | succ m ih => exact ih (t_cancel (by simpa [tPow4, assoc4] using h))

lemma loc_trans {x y z : PS4 × Nat} (h : LocEquiv x y) (h' : LocEquiv x z) : LocEquiv y z := by
  unfold LocEquiv at *
  have e : mul4 (tPow4 x.2) (mul4 (tPow4 z.2) y.1) = mul4 (tPow4 x.2) (mul4 (tPow4 y.2) z.1) := by
    rw [lc4, ← h, lc4, h', lc4]
  funext a b c d
  exact tpow_cancel x.2 (n := c+1) (fun _ _ _ _ _ => by rw [e]) a b c d (by omega)

lemma J_mul {a f : PS4} (ha : IsSegre a) (hf : InJ4 f) : InJ4 (mul4 a f) :=
  ⟨segre_mul ha hf.1, fun _ _ _ _ _ => by simp (disch := omega) [mul4, fs, hf.2]⟩

def twist4 (f : PS4) : PS4 := fun a b c d =>
  if 2 ≤ d then f a b (c+2) (d-2) else 0

lemma twist_s {f : PS4} (hf : InJ4 f) : IsSegre (twist4 f) :=
  fun _ _ _ _ _ => ite_eq_right_iff.2 fun _ => hf.1 _ _ _ _ (by omega)

lemma twist_eq {f : PS4} (hf : InJ4 f) : mul4 j4 (twist4 f) = mul4 k4 f := by
  funext a b c d
  by_cases hc : 2 ≤ c <;> simp (disch := omega) [j4, k4, mono4_mul, twist4, hf.2, hc, ite_and]

lemma twist_mul {a f : PS4} (ha : IsSegre a) (hf : InJ4 f) :
    twist4 (mul4 a f) = mul4 a (twist4 f) := by
  apply j4_cancel
  rw [twist_eq (J_mul ha hf), lc4 j4, twist_eq hf, lc4]

def idJ : SegreJDual := ⟨id, fun _ h => h.1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

def twJ : SegreJDual := ⟨twist4, fun _ => twist_s, fun f g _ _ => by
  funext a b c d
  simp [twist4, add4, ite_add_ite], fun _ _ => twist_mul⟩

lemma dualRel (phi : SegreJDual) (f : PS4) (hf : InJ4 f) :
    mul4 j4 (phi.toFun f) = mul4 (phi.toFun j4) f := by
  rw [← phi.map_smul j4 f j4_J.1 hf, comm4, phi.map_smul f j4 hf.1 j4_J, comm4]

def idK : LocJDual := ⟨id, fun _ h => h.1, fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩

def twK : LocJDual := ⟨fun p => (twist4 p.1, p.2), fun _ hp => twist_s hp,
  fun p q hp hq (h : _ = _) => j4_cancel (by rw [lc4, twist_eq hp, lc4, h, lc4, ← twist_eq hq, lc4]),
  fun _ _ _ ha hp => congrArg (mul4 _) (twist_mul ha hp)⟩

lemma dualRelK (phi : LocJDual) (p : PS4 × Nat) (hp : InJK p) :
    LocEquiv (mul4 (phi.toFun (j4,0)).1 p.1, (phi.toFun (j4,0)).2 + p.2)
      (mul4 j4 (phi.toFun p).1, 0 + (phi.toFun p).2) :=
  loc_trans (by simpa only [comm4, add_comm] using phi.map_smul p.1 p.2 (j4,0) hp.1 j4_J)
    (phi.map_smul j4 0 p j4_J.1 hp)

lemma psiK_J (Psi : LocJDoubleDual) : InJK (Psi.toFun idK) := by
  have h := Psi.map_smul_eq j4 k4 0 0 twK idK j4_J.1 (mono4_s 2 0 0 2 rfl)
    (fun _ hr => congrArg (mul4 _) (twist_eq hr))
  simp only [LocEquiv, Nat.zero_add] at h
  rw [lc4, lc4 (tPow4 _)] at h
  refine ⟨Psi.maps_segre idK,
    tpow_cancel (Psi.toFun twK).2 (g := fun _ _ _ _ => 0) fun a b c d hc => ?_⟩
  refine .trans (b := 0) ?_ (by simp [mul4, fs])
  simpa [j4, k4, mono4_mul, show ¬ 2 ≤ c by omega] using congr($h (a+2) b c (d+2)).symm

def u2 := mono2 2 0
def v2 := mono2 0 2

lemma u2_M : InMax2 u2 := ⟨mono2_s 2 0 rfl, rfl⟩
lemma v2_M : InMax2 v2 := ⟨mono2_s 0 2 rfl, rfl⟩

lemma u2_cancel {f g : PS2} (h : mul2 u2 f = mul2 u2 g) : f = g := by
  funext a b
  simpa [u2, mono2_mul] using congr($h (a+2) b)

def idM : MaxDual := ⟨id, fun _ h => h.1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma maxRel (phi : MaxDual) : mul2 v2 (phi.toFun u2) = mul2 u2 (phi.toFun v2) := by
  rw [← phi.map_smul v2 u2 v2_M.1 u2_M, comm2, phi.map_smul u2 v2 u2_M.1 v2_M]

def extM (phi : MaxDual) : PS2 := fun a b => phi.toFun u2 (a+2) b

lemma extM_eq (phi : MaxDual) : mul2 u2 (extM phi) = phi.toFun u2 := by
  funext a b
  have e := congr($(maxRel phi) a (b+2))
  by_cases ha : 2 ≤ a <;> simp [u2, v2, mono2_mul, ha, extM] at e ⊢
  omega

def badM : MaxDoubleDual := ⟨extM, fun phi _ _ _ => phi.maps_veronese u2 u2_M _ _ (by omega),
  fun a b phi1 phi2 _ _ h => u2_cancel (by
    rw [lc2, lc2 u2, extM_eq, extM_eq]; exact h u2 u2_M)⟩

end OMA.Aux_mo_364828

open OMA.S_mo_364828 OMA.Aux_mo_364828 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_364828.main := by
  refine ⟨⟨fun _ _ _ _ h => h idJ, fun Psi => ?_⟩, ⟨fun _ _ _ _ h => h idK, fun Psi => ?_⟩,
    ⟨fun f _ => ?_, fun f hf => ⟨fun h => ⟨hf, fun a b c d hc => ?_⟩,
      fun h => ⟨segre_mul (fun a b c d _ => ?_) hf, fun a b c d _ => ?_⟩⟩,
      fun f hf => ?_, fun g hg => ?_⟩,
    badM, fun g hg h => zero_ne_one (hg.2.symm.trans congr($(h idM) 0 0))⟩
  · have h : mul4 j4 (Psi.toFun twJ) = mul4 k4 (Psi.toFun idJ) :=
      Psi.map_smul_eq j4 k4 twJ idJ j4_J.1 (mono4_s 2 0 0 2 rfl) fun _ => twist_eq
    have hf : InJ4 (Psi.toFun idJ) := ⟨Psi.maps_segre idJ, fun a b c d _ => by
      simpa [j4, k4, mono4_mul, show ¬ 2 ≤ c by omega] using congr($h (a+2) b c (d+2)).symm⟩
    exact ⟨_, hf, fun phi => j4_cancel ((dualRel phi _ hf).trans
      (Psi.map_smul_eq j4 _ phi idJ j4_J.1 (phi.maps_segre j4 j4_J) (dualRel phi)).symm)⟩
  · refine ⟨_, psiK_J Psi, fun phi => j4_cancel ?_⟩
    have h := loc_trans (dualRelK phi _ (psiK_J Psi))
      (Psi.map_smul_eq _ j4 _ 0 idK phi (phi.maps_segre (j4,0) j4_J) j4_J.1 (dualRelK phi))
    simp only [LocEquiv, Nat.zero_add] at h
    rwa [lc4, lc4 (tPow4 _)] at h
  · funext p q
    simp only [specMap, fs, t_mul, sum_sub_distrib]
    rw [sub_eq_zero, sum_range_succ', sum_range_succ _ p]
    simp
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [sum_range_succ, sum_range_succ']
    simp (disch := omega) [Nat.sub_add_eq, if_pos]
    exact sum_congr rfl fun x hx => if_pos (by simp at hx; omega)
  · exact t_cancel (g := fun _ _ _ _ => 0) (fun _ _ _ _ hc => (h.2 _ _ _ _ hc).trans
      ((t_mul _ _ _ _ _).trans (by simp)).symm) a b c d hc
  · simp (disch := omega) [tElem4, if_neg]
  · simp (disch := omega) [t_mul, h.2]
  · refine ⟨fun p q => specMap f (p+2) q, ⟨fun p q _ => ?_, ?_⟩, ?_⟩
    · simp only [specMap, fs]
      exact sum_eq_zero fun a ha => sum_eq_zero fun b hb =>
        hf.1 _ _ _ _ (by simp at ha hb; omega)
    · simp (disch := omega) [specMap, fs, sum_range_succ, hf.2, hf.1 0 0 2 0]
    · funext p q
      by_cases hp : 2 ≤ p
      · simp [shiftU2, hp]
      · simp (disch := omega) [shiftU2, hp, specMap, fs, hf.2]
  · refine ⟨fun a b c d => if a+b = c+d ∧ 2 ≤ c ∧ a = (a+c-(b+d))/2 then g (a+c-2) (b+d) else 0,
      ⟨fun _ _ _ _ h => if_neg fun e => h e.1, fun _ _ _ _ _ => if_neg (by omega)⟩, ?_⟩
    funext p q
    simp only [specMap, fs, shiftU2]
    by_cases hp : 2 ≤ p
    · rw [if_pos hp]
      trans ∑ a ∈ range (p+1), ∑ b ∈ range (q+1),
        if a = (p-q)/2 then if b = (p+q)/2 - (p-q)/2 then g (p-2) q else 0 else 0
      · refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        rw [mem_range] at ha hb
        rw [show a+(p-a) = p by omega, show b+(q-b) = q by omega, ← ite_and]
        by_cases hz : g (p-2) q = 0
        · simp [hz]
        have : (p-2+q)%2 ≠ 1 := mt (hg.1 _ _) hz
        have : p-2+q ≠ 0 := fun h => hz (by
          rw [show p-2 = 0 by omega, show q = 0 by omega]; exact hg.2)
        exact if_congr (by omega) rfl rfl
      · simp (disch := omega) [sum_ite_irrel, sum_ite_eq', if_pos]
    · rw [if_neg hp]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg (by omega)
