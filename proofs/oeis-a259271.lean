import OMAStatements.S_oeis_a259271
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic

/-!  Coefficientwise continuity of normalized substitution

Agreement in degrees below n is divisibility of the difference by xⁿ.
Composition preserves this agreement when the inner series have
constant term zero. Multiplying two such series improves the agreement
by one degree when both factors vary.
-/

namespace Conjectures.Reversion
-- Adapted from the original fixed-point proof of Hanna’s conjecture.
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev Vanish (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem close_iff (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem close_refl (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem close_prod {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : Vanish a) (hg : Vanish g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem close_pow {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem vanish_pow {a : PS R} (h : Vanish a) {k : ℕ} (hk : 0<k) : Vanish (a^k) := by
  simp only [Vanish,map_pow,h,zero_pow hk.ne']

theorem close_pow_succ {n : ℕ} {a b : PS R} (h : Close n a b) (ha : Vanish a) (hb : Vanish b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact close_prod (close_pow h j) h (vanish_pow ha hj) hb

theorem comp_constant {a : PS R} (ha : Vanish a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  intro j hj
  simp only [coeff_zero_eq_constantCoeff_apply,map_pow,ha,zero_pow hj,smul_zero]

theorem close_comp {n : ℕ} {a b f g : PS R} (ha : Vanish a) (hb : Vanish b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  refine (close_iff ..).mpr fun i hi => ?_
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hb)]
  apply finsum_congr
  intro j
  rw [(close_iff ..).mp (close_pow ab j) i hi]
  by_cases e : j<n
  · rw [(close_iff ..).mp fg j e]
  have d : X^j ∣ b^j := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hb) _
  rw [X_pow_dvd_iff.mp d i (by omega),smul_zero,smul_zero]

end
end Conjectures.Reversion

/-!  Integral fixed point for the coupled reversion equations

Integrating the inverse relation replaces a division by each coefficient
index with a polynomial identity. The two resulting equations contract
simultaneously over any commutative coefficient ring.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pair (R : Type*) [CommRing R] := PS R × PS R
def Normal (p : Pair R) := Vanish p.1 ∧ Vanish p.2
def Near (n : ℕ) (p q : Pair R) := Close n p.1 q.1 ∧ Close n p.2 q.2

def step (k : ℕ) (p : Pair R) : Pair R :=
  let aa := subst p.1 p.1
  let ba := subst p.1 p.2
  (X+C ((k+1:ℕ):R)*(aa*ba^k), X^2-(p.1-X)^2+ba^(k+1))

theorem step_normal {p : Pair R} (h : Normal p) (k : ℕ) : Normal (step k p) := by
  obtain ⟨ha,hb⟩ := h
  simp [Normal,Vanish,step,comp_constant ha,ha,hb]

theorem step_near {p q : Pair R} (hp : Normal p) (hq : Normal q) {n : ℕ}
    (a : Near n p q) {k : ℕ} (hk : 0<k) : Near (n+1) (step k p) (step k q) := by
  obtain ⟨pa,pb⟩ := hp
  obtain ⟨qa,qb⟩ := hq
  obtain ⟨h₁,h₂⟩ := a
  have aa:=close_comp pa qa h₁ h₁
  have ba:=close_comp pa qa h₁ h₂
  have ca : Vanish (subst p.1 p.1) := (comp_constant pa _).trans pa
  have cb : Vanish (subst p.1 p.2) := (comp_constant pa _).trans pb
  have db : Vanish (subst q.1 q.2) := (comp_constant qa _).trans qb
  have sp : Vanish (p.1-X) := by simp [Vanish,pa]
  have sq : Vanish (q.1-X) := by simp [Vanish,qa]
  have s : Close n (p.1-X) (q.1-X) := by simpa [Close] using h₁
  constructor
  · simp only [Close,step,add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right (close_prod aa (close_pow ba k) ca (vanish_pow db hk)) _
  · have e := close_pow_succ s sp sq 1 (by decide)
    have t := close_pow_succ ba cb db k hk
    unfold Close at *
    dsimp only [step]
    convert dvd_sub t e using 1 <;> ring

def approximant (R : Type*) [CommRing R] (k : ℕ) : ℕ → Pair R
  | 0 => (0,0)
  | n+1 => step k (approximant R k n)

theorem approx_normal (k n : ℕ) : Normal (approximant R k n) := by
  induction n with
  | zero => simp [approximant,Normal,Vanish]
  | succ n ih => exact step_normal ih k

-- Any two approximants past a given index agree through that degree.
theorem stable {k : ℕ} (hk : 0<k) (n i j : ℕ) (a : n ≤ i) (b : n ≤ j) :
    Near n (approximant R k i) (approximant R k j) := by
  induction n generalizing i j with
  | zero => simp [Near,Close]
  | succ n h =>
    cases i <;> cases j <;> try omega
    exact step_near (approx_normal ..) (approx_normal ..) (h _ _ (by omega) (by omega)) hk

def canonical (R : Type*) [CommRing R] (k : ℕ) : Pair R :=
  (mk fun n => coeff n (approximant R k (n+1)).1,mk fun n => coeff n (approximant R k (n+1)).2)

theorem canonical_normal (k : ℕ) : Normal (canonical R k) := by
  have h:=approx_normal (R:=R) k 1
  simpa only [Normal,Vanish,canonical,← coeff_zero_eq_constantCoeff_apply,coeff_mk] using h

theorem approx_close {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (approximant R k n) (canonical R k) := by
  constructor <;> apply (close_iff ..).mpr <;> intro i hi <;> simp only [canonical,coeff_mk]
  · exact (close_iff ..).mp (stable hk (i+1) n (i+1) hi le_rfl).1 i (Nat.lt_succ_self i)
  · exact (close_iff ..).mp (stable hk (i+1) n (i+1) hi le_rfl).2 i (Nat.lt_succ_self i)

theorem canonical_fixed {k : ℕ} (hk : 0<k) : canonical R k=step k (canonical R k) := by
  apply Prod.ext <;> ext n
  · simp only [canonical,coeff_mk]
    exact (close_iff ..).mp (step_near (approx_normal k n) (canonical_normal k) (approx_close hk n) hk).1 n (by omega)
  · simp only [canonical,coeff_mk]
    exact (close_iff ..).mp (step_near (approx_normal k n) (canonical_normal k) (approx_close hk n) hk).2 n (by omega)

theorem fixed_unique {k : ℕ} (hk : 0<k) {p q : Pair R} (hp : Normal p) (hq : Normal q)
    (fp : p=step k p) (fq : q=step k q) : p=q := by
  have h (n : ℕ) : Near n p q := by
    induction n with
    | zero => simp [Near,Close]
    | succ n ih => simpa only [← fp,← fq] using step_near hp hq ih hk
  apply Prod.ext <;> ext n
  · exact (close_iff ..).mp (h (n+1)).1 n (by omega)
  · exact (close_iff ..).mp (h (n+1)).2 n (by omega)

def transfer (φ : R →+* S) (p : Pair R) : Pair S := (map φ p.1,map φ p.2)

theorem transfer_normal (φ : R →+* S) {p : Pair R} (hp : Normal p) : Normal (transfer φ p) := by
  obtain ⟨h₁,h₂⟩ := hp
  simp only [transfer,Normal,Vanish,← coeff_zero_eq_constantCoeff_apply,coeff_map]
  simp only [coeff_zero_eq_constantCoeff_apply,h₁,h₂,map_zero,and_self]

theorem transfer_step (φ : R →+* S) {p : Pair R} (hp : Normal p) (k : ℕ) :
    transfer φ (step k p)=step k (transfer φ p) := by
  have h:=HasSubst.of_constantCoeff_zero' hp.1
  have comp (f : PS R) : map φ (subst p.1 f)=subst (map φ p.1) (map φ f) := map_subst (h:=φ) h f
  apply Prod.ext <;> simp [transfer,step,comp]

theorem transfer_canonical (φ : R →+* S) {k : ℕ} (hk : 0<k) :
    transfer φ (canonical R k)=canonical S k := by
  apply fixed_unique hk (transfer_normal _ (canonical_normal k)) (canonical_normal k) _ (canonical_fixed hk)
  exact (congrArg (transfer φ) (canonical_fixed hk)).trans (transfer_step φ (canonical_normal k) k)

end
end Conjectures.Reversion

/-!  Recovering the derivative and both substitution inverses

The integrated equation is the formal identity
B = 2xA − A² + B(A)ᵖ. Differentiation forces B′ = 2A, since the error
is its own substitution times a factor of positive order. Conversely,
over the rationals equal derivatives and constant terms recover this
identity from the original equations.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def argument (k : ℕ) (a b : PS R) : PS R := X-C ((k+1:ℕ):R)*(a*b^k)

def Defines (k : ℕ) (p : Pair R) : Prop :=
  Normal p ∧ derivative R p.2=2*p.1 ∧
    subst p.1 (argument k p.1 p.2)=X ∧ subst (argument k p.1 p.2) p.1=X

theorem first_eq_iff {k : ℕ} {a b : PS R} (ha : Vanish a) :
    subst a (argument k a b)=X ↔ a=(step k (a,b)).1 := by
  have h := HasSubst.of_constantCoeff_zero' ha
  simp only [argument,step,subst_sub h,subst_mul h,subst_X h,subst_pow h,subst_C]
  change a-C ((k+1:ℕ):R)*(subst a a*subst a b^k)=X ↔ _
  exact sub_eq_iff_eq_add

theorem reverse_inverse {a u : PS R} (ha : Vanish a) (h₁ : coeff 1 a=1) (e : subst a u=X) :
    subst u a=X := by
  have unit : IsUnit (coeff 1 a) := h₁ ▸ isUnit_one
  let v := a.substInvOfIsUnit unit
  have hvs : HasSubst v := HasSubst.substInvOfIsUnit ..
  have hl : subst v a=X := subst_substInvOfIsUnit_right _ ha _
  have eq := congrArg (subst v) e
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ha) hvs,hl,X_subst,subst_X hvs] at eq
  rw [eq,hl]

theorem linear_coeff {k : ℕ} (hk : 0<k) {p : Pair R} (hn : Normal p) (f : p=step k p) :
    coeff 1 p.1=1 := by
  have e:=congrArg Prod.fst f
  change p.1=X+C ((k+1:ℕ):R)*(subst p.1 p.1*(subst p.1 p.2)^k) at e
  have ha := (comp_constant hn.1 p.1).trans hn.1
  have hb := vanish_pow ((comp_constant hn.1 p.2).trans hn.2) hk
  rw [e,map_add,coeff_C_mul,coeff_one_mul,ha,hb]
  simp

theorem error_zero {a w e : PS R} (ha : Vanish a) (hw : Vanish w)
    (eq : e=w*subst a e) : e=0 := by
  have small (n : ℕ) : Close n e 0 := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have sub := close_comp ha ha (close_refl n a) ih
      have zs : subst a (0:PS R)=0 := by
        rw [← coe_substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ha)]
        exact map_zero _
      rw [zs] at sub
      have p := close_prod (close_refl n w) sub hw (by simp [Vanish] : Vanish (0:PS R))
      simpa only [mul_zero,← eq] using p
  ext n
  exact (close_iff ..).mp (small (n+1)) n (by omega)

private theorem subst_two {a : PS R} (h : HasSubst a) : subst a (2:PS R)=2 :=
  by
    rw [← coe_substAlgHom (R:=R) h]
    exact map_ofNat _ 2

theorem derivative_fixed {k : ℕ} (hk : 0<k) {p : Pair R} (hn : Normal p) (f : p=step k p) :
    derivative R p.2=2*p.1 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := hn
  have fa:=congrArg Prod.fst f
  have fb:=congrArg Prod.snd f
  change a=X+C ((k+1:ℕ):R)*(subst a a*(subst a b)^k) at fa
  change b=X^2-(a-X)^2+(subst a b)^(k+1) at fb
  have h := HasSubst.of_constantCoeff_zero' ha
  have der := congrArg (derivative R) fb
  simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst h,Nat.add_sub_cancel,
    Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one] at der
  rw [show (C ((k+1:ℕ):R):PS R)=((k+1:ℕ):PS R) by simp] at fa
  apply sub_eq_zero.mp
  apply error_zero ha (w:=((k+1:ℕ):PS R)*(subst a b)^k*derivative R a)
  · simp only [Vanish,map_mul,map_pow,comp_constant ha,hb,zero_pow hk.ne',mul_zero,zero_mul]
  · rw [subst_sub h,subst_mul h,subst_two h]
    linear_combination der - 2*(derivative R a)*fa

theorem canonical_defines {k : ℕ} (hk : 0<k) : Defines k (canonical R k) := by
  let p := canonical R k
  have hn : Normal p := canonical_normal _
  have f : p=step k p := canonical_fixed hk
  have harg := (first_eq_iff hn.1).mpr (congrArg Prod.fst f)
  exact ⟨hn,derivative_fixed hk hn f,harg,reverse_inverse hn.1 (linear_coeff hk hn f) harg⟩

theorem original_fixed {k : ℕ} {p : Pair ℚ} (h : Defines k p) : p=step k p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨⟨ha,hb⟩,hd,hinv,_⟩ := h
  have fa := (first_eq_iff ha).mp hinv
  change a=X+C ((k+1:ℕ):ℚ)*(subst a a*(subst a b)^k) at fa
  apply Prod.ext fa
  refine derivative.ext ?_ ?_
  rotate_left
  · simp [step,comp_constant ha,ha,hb]
  · have hs:=HasSubst.of_constantCoeff_zero' ha
    change derivative ℚ b=derivative ℚ (X^2-(a-X)^2+(subst a b)^(k+1))
    change derivative ℚ b=2*a at hd
    simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst hs,hd,subst_mul hs,subst_two hs,
      Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    rw [show (C ((k+1:ℕ):ℚ):PS ℚ)=((k+1:ℕ):PS ℚ) by simp] at fa
    linear_combination 2*(derivative ℚ a)*fa

theorem integer_origin {k : ℕ} (hk : 0<k) {p : Pair ℚ} (h : Defines k p) :
    p=transfer (Int.castRingHom ℚ) (canonical ℤ k) := by
  rw [transfer_canonical _ hk]
  exact fixed_unique hk h.1 (canonical_normal _) (original_fixed h) (canonical_fixed hk)

end
end Conjectures.Reversion

/-!  Sparse exponents of the defining generating series -/

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def Supported (m : ℕ) (c : ZMod m) (f : PS R) : Prop :=
  ∀ n : ℕ,(n:ZMod m)≠c → coeff n f=0

theorem supported_zero (m : ℕ) (c : ZMod m) : Supported m c (0:PS R) := by intro n _; simp
theorem supported_X (m : ℕ) : Supported m 1 (X:PS R) := by
  intro n h; rw [coeff_X,if_neg (by rintro rfl; exact h (by simp))]
theorem supported_one (m : ℕ) : Supported m 0 (1:PS R) := by
  intro n h; rw [coeff_one,if_neg (by rintro rfl; exact h (by simp))]
theorem supported_add {m : ℕ} {c : ZMod m} {a b : PS R} (ha : Supported m c a) (hb : Supported m c b) :
    Supported m c (a+b) := by intro n h; simp [ha n h,hb n h]
theorem supported_sub {m : ℕ} {c : ZMod m} {a b : PS R} (ha : Supported m c a) (hb : Supported m c b) :
    Supported m c (a-b) := by intro n h; simp [ha n h,hb n h]
theorem supported_scale {m : ℕ} {c : ZMod m} {a : PS R} (r : R) (h : Supported m c a) :
    Supported m c (C r*a) := by intro n hn; rw [coeff_C_mul,h _ hn,mul_zero]

theorem supported_mul {m : ℕ} {c d : ZMod m} {a b : PS R} (h : Supported m c a) (g : Supported m d b) :
    Supported m (c+d) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have e : i+j=n := mem_antidiagonal.mp hij
  by_cases h₀ : (i:ZMod m)=c
  · have h₁ : (j:ZMod m)≠d := fun k => hn (by rw [← e,Nat.cast_add,h₀,k])
    simp [g j h₁]
  · simp [h i h₀]

theorem supported_pow {m : ℕ} {c : ZMod m} {a : PS R} (h : Supported m c a) (k : ℕ) :
    Supported m (c*k) (a^k) := by
  induction k with
  | zero => simpa using (supported_one (R:=R) m)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using supported_mul ih h

theorem supported_comp {m : ℕ} {c : ZMod m} {a f : PS R} (ha : Vanish a)
    (h : Supported m 1 a) (g : Supported m c f) : Supported m c (subst a f) := by
  intro n hn
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  rw [smul_eq_mul]
  by_cases hc : (j:ZMod m)=c
  · have hp : (n:ZMod m)≠1*j := by simpa [hc] using hn
    rw [supported_pow h j n hp,mul_zero]
  · rw [g j hc,zero_mul]

theorem canonical_support (k : ℕ) :
    Supported (2*k) 1 (canonical R k).1 ∧ Supported (2*k) 2 (canonical R k).2 := by
  let m:=2*k
  have factor : (2:ZMod m)*(k:ZMod m)=0 := by
    change (2:ZMod (2*k))*(k:ZMod (2*k))=0
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*k)
  have h (n : ℕ) : Supported m 1 (approximant R k n).1 ∧ Supported m 2 (approximant R k n).2 := by
    induction n with
    | zero => exact ⟨supported_zero _ _,supported_zero _ _⟩
    | succ n h =>
      obtain ⟨ha,hb⟩ := h
      have hz:=(approx_normal (R:=R) k n).1
      have ca:=supported_comp hz ha ha
      have cb:=supported_comp hz ha hb
      constructor
      · apply supported_add (supported_X _)
        apply supported_scale
        simpa only [factor,add_zero] using supported_mul ca (supported_pow cb k)
      · apply supported_add
        · apply supported_sub
          · simpa using supported_pow (supported_X (R:=R) m) 2
          · simpa using supported_pow (supported_sub ha (supported_X m)) 2
        · simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,factor,zero_add] using supported_pow cb (k+1)
  constructor
  · intro n hn; simp only [canonical,coeff_mk]; exact (h (n+1)).1 n hn
  · intro n hn; simp only [canonical,coeff_mk]; exact (h (n+1)).2 n hn

end
end Conjectures.Reversion

/-!  Divisibility in the binary and ternary reversion equations

The defining pair over the rationals comes from the canonical integral
pair. Differentiating its second component relates each coefficient of
the first series to the corresponding integer coefficient of the second.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem unique_rational (k : ℕ) (hk : 0<k) : ∃! p : Pair ℚ, Defines k p := by
  exact ⟨canonical ℚ k,canonical_defines hk,fun p h => (integer_origin hk h).trans (transfer_canonical _ hk)⟩

end
end Conjectures.Reversion

/-!  Residues at prime reversion parameters

At parameter p the correction to the first series vanishes modulo p.
The second then satisfies B = x²+Bᵖ. Its zero constant term and the
Frobenius map force a coefficient of one exactly at the exponents
2pʲ and zero everywhere else.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries Classical
noncomputable section

theorem frobenius_series (f : PS (ZMod 2)) :
    f^2=expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=f) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

theorem sparse {b : PS (ZMod 2)} (h : b=X^2+b^2) (n : ℕ) (hn : 0<n) :
    coeff (2*n) b=1 ↔ ∃ j : ℕ,n=2^j := by
  have c (k : ℕ) : coeff k b=(if k=2 then 1 else 0)+if 2 ∣ k then coeff (k/2) b else 0 := by
    simpa only [map_add,coeff_X_pow,frobenius_series b,coeff_expand] using congrArg (coeff k) h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases p : n=1
    · subst n
      have u : coeff 1 b=0 := by rw [c 1]; simp
      rw [c (2*1)]
      simp [u,show (∃ j : ℕ,1=2^j) from ⟨0,rfl⟩]
    rw [c (2*n),if_neg (by omega),zero_add,if_pos (dvd_mul_right 2 n),Nat.mul_div_cancel_left _ (by decide)]
    by_cases t : 2 ∣ n
    · obtain ⟨j,rfl⟩ := t
      refine (ih j (by omega) (by omega)).trans ?_
      constructor
      · rintro ⟨k,rfl⟩; exact ⟨k+1,pow_succ' _ _ |>.symm⟩
      rintro ⟨_|k,e⟩
      · exact (p e).elim
      rw [pow_succ'] at e; exact ⟨k,by omega⟩
    rw [c n,if_neg (by omega),if_neg t,zero_add]
    simp only [zero_ne_one,false_iff]
    rintro ⟨_|k,e⟩
    · exact p e
    rw [pow_succ'] at e; exact t ⟨_,e⟩

end
end Conjectures.Reversion
open Conjectures.Reversion PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a259271.main := by
  refine ⟨unique_rational 1 (by decide),?_⟩
  intro p hp
  have h:=integer_origin (by decide : 0<1) hp
  let g := canonical ℤ 1
  refine ⟨g.1,g.2,congrArg Prod.fst h,congrArg Prod.snd h,(canonical_support 1).1,(canonical_support 1).2,?_⟩
  intro n hn
  let b := canonical (ZMod 2) 1
  have f : b=step 1 b := canonical_fixed (by decide)
  have a : b.1=X := by
    simpa only [step,show ((1+1:ℕ):ZMod 2)=0 by decide,map_zero,zero_mul,add_zero] using congrArg Prod.fst f
  have e : b.2=X^2+b.2^2 := by
    simpa only [step,a,sub_self,zero_pow (by decide : 2≠0),sub_zero,X_subst] using congrArg Prod.snd f
  have t := transfer_canonical (Int.castRingHom (ZMod 2)) (by decide : 0<1)
  rw [show ((coeff (2*n) g.2:ℤ):ZMod 2) = coeff (2*n) b.2 from
    congrArg (fun v => coeff (2*n) v.2) t]
  exact sparse e n hn
