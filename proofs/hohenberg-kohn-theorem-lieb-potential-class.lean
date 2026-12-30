import OMAStatements.S_hohenberg_kohn_theorem_lieb_potential_class
import Mathlib

-- Problem: Does the Hohenberg-Kohn theorem hold for all potentials of Lieb's class?
-- Upstream: statements/hohenberg-kohn-theorem-lieb-potential-class.lean
-- Credit: @ywb10150011
/-!
# Hohenberg–Kohn uniqueness for the Lieb class

The problem is from arXiv:1912.10424. The formal statement is by @nlhoahiep.

The argument needs unique continuation only from cylinders. It singles out
one three-dimensional particle coordinate, retaining the other particles
in a positive shifted form. All spin components are treated before choosing
one nonzero real component. No simplicity of an eigenvalue is required.
-/

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

abbrev Conf (k : ℕ) := Fin k → E3
abbrev Spin (k : ℕ) := Fin k → Fin 2
abbrev State (k : ℕ) := Spin k → Conf k → ℂ
abbrev Grad (k : ℕ) := Spin k → Fin k → Fin 3 → Conf k → ℂ

def ins (x : E3) (Y : Conf n) : Conf (n+1) := Fin.cons x Y

@[simp] lemma ins0 (x : E3) (Y : Conf n) : ins x Y 0 = x := by simp [ins]

@[simp] lemma insS (x : E3) (Y : Conf n) (i : Fin n) : ins x Y i.succ = Y i := by
  simp [ins]

def splitE (n : ℕ) : E3 × Conf n ≃ᵐ Conf (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E3) 0).symm

lemma splitE_mp : MeasurePreserving (splitE n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) 0).symm _

@[simp] lemma splitE_apply (p : E3 × Conf n) : splitE n p = ins p.1 p.2 := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => E3) 0 p.1 p.2 = _
  rw [Fin.insertNth_zero]
  simp [ins]

def permE (σ : Equiv.Perm (Fin N)) : Conf N ≃ᵐ Conf N :=
  (MeasurableEquiv.piCongrLeft (fun _ => E3) σ).symm

lemma permE_mp (σ : Equiv.Perm (Fin N)) : MeasurePreserving (permE σ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => E3) σ).symm _

@[simp] lemma permE_apply (σ : Equiv.Perm (Fin N)) (x : Conf N) : permE σ x = x ∘ σ :=
  rfl

def permS (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Spin N) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

lemma permS_apply (σ : Equiv.Perm (Fin N)) (s : Spin N) : permS σ s = s ∘ σ := rfl

lemma splitInt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Conf (n+1) → G} (h : Integrable f) :
    (∫ p, f p) = ∫ x : E3, ∫ Y : Conf n, f (ins x Y) := by
  have ha : Integrable (fun z => f (splitE n z)) (volume.prod volume) :=
    (splitE_mp.integrable_comp h.aestronglyMeasurable).2 h
  rw [← splitE_mp.integral_comp' f, show (volume : Measure (E3 × Conf n)) =
    volume.prod volume from rfl, integral_prod _ ha]
  simp

lemma splitI {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Conf (n+1) → G} (h : Integrable f) :
    Integrable (fun x : E3 => ∫ Y : Conf n, f (ins x Y)) := by
  have ha : Integrable (fun z => f (splitE n z)) (volume.prod volume) :=
    (splitE_mp.integrable_comp h.aestronglyMeasurable).2 h
  simpa using ha.integral_prod_left

def pairV (X : Conf N) := ∑ i, ∑ j, if i < j then 1 / dist (X i) (X j) else 0

def extV (v : E3 → ℝ) (X : Conf N) := ∑ i, v (X i)

def pot (v : E3 → ℝ) (X : Conf N) := extV v X + pairV X

def obs (v : E3 → ℝ) (ψ : State N) (i : Fin N) : ℝ :=
  ∑ s, ∫ X, v (X i) * ‖ψ s X‖ ^ 2

def ObsOK (v : E3 → ℝ) (ψ : State N) : Prop :=
  ∀ s i, Integrable fun X => v (X i) * ‖ψ s X‖ ^ 2

def CoulOK (ψ : State N) : Prop :=
  ∀ s, Integrable (fun X => pairV X * ‖ψ s X‖ ^ 2)

theorem obs_perm {ψ : State N} (h : Admissible ψ) (v : E3 → ℝ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : obs v ψ (σ i) = obs v ψ i := by
  unfold obs
  rw [← Equiv.sum_comp (permS σ) (fun s => ∫ X, v (X i) * ‖ψ s X‖ ^ 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (permE_mp σ).integral_comp' (fun X => v (X i) * ‖ψ (permS σ s) X‖ ^ 2)]
  apply integral_congr_ae
  filter_upwards [h.2.2 σ s] with X hx
  rw [permE_apply, permS_apply, hx]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

lemma obs_eq {ψ : State N} (h : Admissible ψ) (v : E3 → ℝ)
    (i j : Fin N) : obs v ψ i = obs v ψ j := by
  simpa using obs_perm h v (Equiv.swap i j) j

lemma obs_density {ψ : State (n+1)} {v : E3 → ℝ} (hv : ObsOK v ψ) :
    (↑(n+1) : ℝ) * obs v ψ 0 = ∫ x, v x * density ψ x := by
  have hh (s : Spin (n+1)) : Integrable (fun x : E3 =>
      v x * ∫ Y : Conf n, ‖ψ s (ins x Y)‖^2) := by
    simpa only [ins0, integral_const_mul] using splitI (hv s 0)
  have he (s : Spin (n+1)) : (∫ X, v (X 0) * ‖ψ s X‖^2) =
      ∫ x : E3, v x * ∫ Y : Conf n, ‖ψ s (ins x Y)‖^2 := by
    rw [splitInt (hv s 0)]
    simp only [ins0, integral_const_mul]
  unfold obs
  simp_rw [he]
  rw [← integral_finsetSum _ (fun s _ => hh s), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.mul_sum]
  simp only [density, ins, Nat.cast_add, Nat.cast_one]
  ring

lemma energy_eq {ψ : State (n+1)} (h : Admissible ψ) {v : E3 → ℝ}
    (hv : ObsOK v ψ) (hc : CoulOK ψ) :
    energy v ψ = kinetic ψ + ((∫ x, v x * density ψ x) +
      ∑ s, ∫ X, pairV X * ‖ψ s X‖^2) := by
  have ha (s : Spin (n+1)) :
      (∫ X, pot v X * ‖ψ s X‖^2) =
      (∑ i, ∫ X, v (X i) * ‖ψ s X‖^2) + ∫ X, pairV X * ‖ψ s X‖^2 := by
    simp only [pot, extV, add_mul, Finset.sum_mul]
    rw [integral_add (integrable_finsetSum _ fun i _ => hv s i) (hc s),
        integral_finsetSum _ (fun i _ => hv s i)]
  change kinetic ψ + (∑ s, ∫ X, pot v X * ‖ψ s X‖^2) = _
  simp_rw [ha]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← obs_density hv]
  change kinetic ψ + ((∑ i, obs v ψ i) + _) = _
  have ha' (i : Fin (n+1)) : obs v ψ i = obs v ψ 0 := obs_eq h v i 0
  simp_rw [ha']
  simp

lemma ground_transfer {v v' : E3 → ℝ} {ψ ψ' : State (n+1)}
    (h : IsGroundState v ψ) (h' : IsGroundState v' ψ') (hd : density ψ =ᵐ[volume] density ψ')
    (ho : ObsOK v ψ) (ho' : ObsOK v ψ') (hp : ObsOK v' ψ) (hp' : ObsOK v' ψ')
    (hc : CoulOK ψ) (hc' : CoulOK ψ') :
    IsGroundState v' ψ := by
  have e (w : E3 → ℝ) : (∫ x, w x * density ψ x) = ∫ x, w x * density ψ' x :=
    integral_congr_ae (hd.mono fun x hx => by simp [hx])
  have hi := h.2 ψ' h'.1
  rw [energy_eq h.1 ho hc, energy_eq h'.1 ho' hc', e] at hi
  refine ⟨h.1, fun ζ hζ => le_trans ?_ (h'.2 ζ hζ)⟩
  rw [energy_eq h.1 hp hc, energy_eq h'.1 hp' hc', e]
  linarith

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

abbrev Wave (k : ℕ) := Conf k → ℂ
abbrev Field (k : ℕ) := Fin k → Fin 3 → Wave k

def D (f : Conf N → ℝ) (i : Fin N) (a : Fin 3) (X : Conf N) :=
  fderiv ℝ f X (dir i a)

def Weak (u : Wave N) (g : Field N) : Prop :=
  MemLp u 2 ∧ (∀ i a, MemLp (g i a) 2) ∧
    ∀ (f : Conf N → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ i a,
      ∫ X, u X * (D f i a X : ℂ) = -∫ X, g i a X * (f X : ℂ)

def HasG (ψ : State N) (g : Grad N) : Prop := ∀ s, Weak (ψ s) (g s)

lemma hasG_iff (ψ : State N) (g : Grad N) :
    HasG ψ g ↔ (∀ s, MemLp (ψ s) 2) ∧
    (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad ψ g := by
  constructor
  · exact fun h => ⟨fun s => (h s).1, fun s => (h s).2.1,
      fun f hf hf' s => (h s).2.2 f hf hf'⟩
  · exact fun ⟨h,i,j⟩ s => ⟨h s,i s,fun f hf hf' => j f hf hf' s⟩

lemma existsG {ψ : State N} (h : H1 ψ) : ∃ g, HasG ψ g := by
  obtain ⟨u,g,v,w⟩ := h
  exact ⟨g,(hasG_iff _ _).2 ⟨u,v,w⟩⟩

lemma Weak.unique {u : Wave N} {g g' : Field N} (h : Weak u g) (h' : Weak u g')
    (i : Fin N) (a : Fin 3) : g i a =ᵐ[volume] g' i a := by
  refine ae_eq_of_integral_contDiff_smul_eq ((h.2.1 i a).locallyIntegrable (by norm_num))
    ((h'.2.1 i a).locallyIntegrable (by norm_num)) ?_
  intro f hf hc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have he := neg_injective ((h.2.2 f hf1 hc i a).symm.trans (h'.2.2 f hf1 hc i a))
  simpa only [Complex.real_smul, mul_comm] using he

def kin (g : Grad N) : ℝ :=
  (1/2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ X, ‖g s i a X‖^2

lemma HasG.kinetic_eq {ψ : State N} {g : Grad N} (h : HasG ψ g) : kinetic ψ = kin g := by
  have hg := (hasG_iff _ _).1 h
  let T := {e | ∃ G : Grad N, (∀ s i a, MemLp (G s i a) 2) ∧ IsWeakGrad ψ G ∧ e = kin G}
  have he : T = {kin g} := by
    ext e
    constructor
    · rintro ⟨G,h1,h2,rfl⟩
      have hG := (hasG_iff _ _).2 ⟨hg.1,h1,h2⟩
      apply Set.mem_singleton_iff.mpr
      unfold kin
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
      filter_upwards [Weak.unique (hG s) (h s) i a] with x hx
      rw [hx]
    · intro he
      exact ⟨g,hg.2.1,hg.2.2,Set.mem_singleton_iff.mp he⟩
  change sInf T = _
  rw [he,csInf_singleton]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma memC {E : Type} [TopologicalSpace E] [MeasureSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f : E → ℝ} (h : Continuous f) (hc : HasCompactSupport f) :
    MemLp (fun x => (f x : ℂ)) 2 := by
  exact (Complex.continuous_ofReal.comp h).memLp_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero)

lemma dCont {f : Conf N → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin N) (a : Fin 3) :
    Continuous (D f i a) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := dir i a))

lemma dCpt {f : Conf N → ℝ} (hf : HasCompactSupport f) (i : Fin N) (a : Fin 3) :
    HasCompactSupport (D f i a) := hf.fderiv_apply ℝ _

lemma imulC {E : Type} [MeasureSpace E] {u v : E → ℂ}
    (hu : MemLp u 2) (hv : MemLp v 2) :
    Integrable (fun x => u x * v x) := hu.integrable_mul hv

lemma Weak.add {u v : Wave N} {g g' : Field N} (h : Weak u g) (h' : Weak v g') :
    Weak (u+v) (g+g') := by
  refine ⟨h.1.add h'.1, fun i a => (h.2.1 i a).add (h'.2.1 i a), ?_⟩
  intro f hf hc i a
  have mf := memC hf.continuous hc
  have md := memC (dCont hf i a) (dCpt hc i a)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (imulC h.1 md) (imulC h'.1 md),
      integral_add (imulC (h.2.1 i a) mf) (imulC (h'.2.1 i a) mf), h.2.2 f hf hc i a,
      h'.2.2 f hf hc i a]
  ring

lemma Weak.scale {u : Wave N} {g : Field N} (h : Weak u g) (z : ℂ) :
    Weak (z • u) (z • g) := by
  refine ⟨h.1.const_mul z,fun i a => (h.2.1 i a).const_mul z, ?_⟩
  intro f hf hc i a
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.2.2 f hf hc i a,
    mul_neg]

def Anti (u : State N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ X, u (s ∘ σ) (X ∘ σ) =
    (Equiv.Perm.sign σ : ℤ) * u s X

def Vec (u : State N) (g : Grad N) := HasG u g ∧ Anti u

lemma Vec.add {u v : State N} {g j : Grad N} (h : Vec u g) (h' : Vec v j) :
    Vec (u+v) (g+j) := by
  refine ⟨fun s => (h.1 s).add (h'.1 s),fun σ s => ?_⟩
  filter_upwards [h.2 σ s, h'.2 σ s] with X hx hx'
  simp only [Pi.add_apply, hx,hx',mul_add]

lemma Vec.scale {u : State N} {g : Grad N} (h : Vec u g) (z : ℂ) :
    Vec (z • u) (z • g) := by
  refine ⟨fun s => (h.1 s).scale z,fun σ s => ?_⟩
  filter_upwards [h.2 σ s] with X hx
  simp only [Pi.smul_apply,smul_eq_mul,hx]
  ring

lemma HasG.hone {u : State N} {g : Grad N} (h : HasG u g) : H1 u := by
  obtain ⟨a,b,c⟩ := (hasG_iff _ _).1 h
  exact ⟨a,g,b,c⟩

def mass (u : State N) := ∑ s, ∫ X, ‖u s X‖ ^ 2

lemma Vec.admis {u : State N} {g : Grad N} (h : Vec u g) (hm : mass u = 1) :
    Admissible u := ⟨h.1.hone,hm,h.2⟩

lemma mass_scale (u : State N) (z : ℂ) : mass (z • u) = ‖z‖^2 * mass u := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, integral_const_mul,
    Finset.mul_sum]

lemma Vec.energy_scale {u : State N} {g : Grad N} (h : Vec u g) (v : E3 → ℝ) (z : ℂ) :
    energy v (z • u) = ‖z‖^2 * energy v u := by
  have hs (X : Conf N) (s : Spin N) :
      pot v X * ‖(z • u) s X‖^2 = ‖z‖^2 * (pot v X * ‖u s X‖^2) := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
    ring
  change kinetic _ + (∑ s, ∫ X, pot v X * ‖(z • u) s X‖^2) =
    ‖z‖^2 * (kinetic u + (∑ s, ∫ X, pot v X * ‖u s X‖^2))
  rw [(h.scale z).1.kinetic_eq,h.1.kinetic_eq,mul_add]
  simp_rw [hs]
  simp only [kin,Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, integral_const_mul,
    ← Finset.mul_sum]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def diag (p : Conf N → ℝ) (u : Wave N) := fun X => p X * ‖u X‖^2
def dotC (z w : ℂ) := (z * conj w).re
def cross (p : Conf N → ℝ) (u v : Wave N) := fun X => p X * dotC (u X) (v X)
def row (p : Conf N → ℝ) (u v : Wave N) : ℝ := ∫ X, cross p u v X

lemma dotC_self (z : ℂ) : dotC z z = ‖z‖^2 := by
  simp [dotC, Complex.mul_conj,Complex.sq_norm]

lemma norm_sq_expand (z w : ℂ) (t : ℝ) :
    ‖z + ↑t*w‖^2 = ‖z‖^2 + 2*t * dotC z w + t^2*‖w‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.sq_norm, Complex.sq_norm]
  simp [dotC,Complex.mul_re,Complex.mul_im]
  ring

lemma cross_self (p : Conf N → ℝ) (u : Wave N) :
    cross p u u = diag p u := by funext X; simp [cross,diag,dotC_self]

lemma xint {p : Conf N → ℝ} {u v : Wave N}
    (hu : Integrable (diag p u)) (hv : Integrable (diag p v))
    (huv : Integrable (diag p (u+v))) :
    Integrable (cross p u v) := by
  apply (((huv.sub hu).sub hv).const_mul (1/2 : ℝ)).congr
  filter_upwards with X
  have hz := norm_sq_expand (u X) (v X) 1
  norm_num at hz
  simp only [Pi.sub_apply,diag,Pi.add_apply,cross,hz]
  ring

lemma diag_expand {p : Conf N → ℝ} {u v : Wave N}
    (hu : Integrable (diag p u)) (hv : Integrable (diag p v))
    (huv : Integrable (diag p (u+v))) (t : ℝ) :
    (∫ X, diag p (u + (t : ℂ) • v) X) =
      (∫ X, diag p u X) + 2*t * row p u v + t^2*(∫ X, diag p v X) := by
  have he : diag p (u + (t : ℂ) • v) =
      fun X => diag p u X + (2*t)*cross p u v X + t^2 * diag p v X := by
    funext X
    simp only [diag,Pi.add_apply,Pi.smul_apply,smul_eq_mul,norm_sq_expand,cross]
    ring
  have hc := (xint hu hv huv).const_mul (2*t)
  rw [he]
  have huc : Integrable (fun X => diag p u X + 2*t * cross p u v X) := hu.add hc
  simp only
  rw [integral_add huc (hv.const_mul (t^2)),integral_add hu hc]
  simp only [integral_const_mul,row]

lemma int_sq {E : Type} [MeasureSpace E] {u : E → ℂ} (h : MemLp u 2) :
    Integrable (fun x => ‖u x‖^2) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma unwt {u : Wave N} (h : MemLp u 2) : Integrable (diag 1 u) := by
  unfold diag
  simpa only [Pi.one_apply, one_mul] using int_sq h

lemma sq_expand {u v : Wave N} (hu : MemLp u 2) (hv : MemLp v 2) (t : ℝ) :
    (∫ X, ‖(u + (t : ℂ) • v) X‖^2) =
      (∫ X, ‖u X‖^2) + 2*t * row 1 u v + t^2*(∫ X, ‖v X‖^2) := by
  simpa only [diag,Pi.one_apply,one_mul] using
    diag_expand (unwt hu) (unwt hv) (unwt (hu.add hv)) t

def mix (u v : State N) := ∑ s, row 1 (u s) (v s)
def kross (g j : Grad N) :=
  (1/2 : ℝ) * ∑ s, ∑ i, ∑ a, row 1 (g s i a) (j s i a)
def eform (p : E3 → ℝ) (u v : State N) (g j : Grad N) :=
  kross g j + ∑ s, row (pot p) (u s) (v s)

def FinitePot (N : ℕ) (v : E3 → ℝ) : Prop :=
  ∀ {u : Wave N} {g : Field N}, Weak u g → Integrable (diag (pot v) u)

lemma mass_expand {u v : State N} {g j : Grad N} (h : HasG u g) (h' : HasG v j)
    (t : ℝ) : mass (u + (t : ℂ) • v) = mass u + 2*t*mix u v + t^2*mass v := by
  have he (s : Spin N) := sq_expand (h s).1 (h' s).1 t
  change (∑ s, ∫ X, ‖(u s + (t : ℂ) • v s) X‖^2) = _
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

lemma kin_expand {u v : State N} {g j : Grad N} (h : HasG u g) (h' : HasG v j)
    (t : ℝ) : kin (g + (t : ℂ) • j) = kin g + 2*t*kross g j + t^2*kin j := by
  have he (s : Spin N) (i : Fin N) (a : Fin 3) :=
    sq_expand ((h s).2.1 i a) ((h' s).2.1 i a) t
  change (1/2 : ℝ) * (∑ s, ∑ i, ∑ a, ∫ X, ‖(g s i a + (t : ℂ) • j s i a) X‖^2) = _
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold kin kross
  ring

lemma energy_expand {u v : State N} {g j : Grad N} (h : Vec u g) (h' : Vec v j)
    {p : E3 → ℝ} (fp : FinitePot N p) (t : ℝ) :
    energy p (u + (t : ℂ) • v) = energy p u + 2*t*eform p u v g j + t^2*energy p v := by
  have he (s : Spin N) := diag_expand (fp (h.1 s)) (fp (h'.1 s))
    (fp ((h.1 s).add (h'.1 s))) t
  unfold energy
  rw [(h.add (h'.scale t)).1.kinetic_eq,h.1.kinetic_eq,h'.1.kinetic_eq,kin_expand h.1 h'.1]
  change _ + (∑ s, ∫ X, diag (pot p) (u s + (t : ℂ) • v s) X) = _
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold eform diag
  simp only [pot,extV,pairV]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma Vec.energy_bound {v : E3 → ℝ} {ψ u : State N} {g : Grad N}
    (h : IsGroundState v ψ) (hu : Vec u g) (hm : 0 < mass u) :
    energy v ψ * mass u ≤ energy v u := by
  let z : ℂ := ((Real.sqrt (mass u))⁻¹ : ℝ)
  have hz : ‖z‖^2 * mass u = 1 := by
    simp only [z,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hm.le]
    exact inv_mul_cancel₀ hm.ne'
  have hn : mass (z • u) = 1 := (mass_scale u z).trans hz
  have hh := h.2 _ ((hu.scale z).admis hn)
  rw [hu.energy_scale] at hh
  calc
    energy v ψ * mass u ≤ ‖z‖^2 * energy v u * mass u := mul_le_mul_of_nonneg_right hh hm.le
    _ = energy v u := by rw [mul_right_comm, hz, one_mul]

lemma line_min {e a b c d : ℝ}
    (h : ∀ t : ℝ, 0 < 1 + 2*t*a + t^2*b →
      e*(1 + 2*t*a + t^2*b) ≤ e + 2*t*c + t^2*d) : c = e*a := by
  let F (t : ℝ) := t * (c-e*a) + t^2 * ((d-e*b)/2)
  have hm : IsLocalMin F 0 := by
    have hc : ContinuousAt (fun t : ℝ => 1 + 2*t*a + t^2*b) 0 := by fun_prop
    have hp := continuousAt_const.eventually_lt hc (show (0:ℝ) < 1+2*0*a+0^2*b by norm_num)
    filter_upwards [hp] with t ht
    unfold F
    linarith [h t ht]
  have hd := hm.hasDerivAt_eq_zero (((hasDerivAt_id' (0:ℝ)).mul_const (c-e*a)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const ((d-e*b)/2)))
  simpa [sub_eq_zero] using hd

theorem stationarity {v : E3 → ℝ} {ψ u : State N} {g j : Grad N}
    (h : IsGroundState v ψ) (hg : HasG ψ g) (hu : Vec u j) (fp : FinitePot N v) :
    eform v ψ u g j = energy v ψ * mix ψ u := by
  have hx : Vec ψ g := ⟨hg,h.1.2.2⟩
  have hm : mass ψ = 1 := h.1.2.1
  apply line_min (b := mass u) (d := energy v u)
  intro t ht
  have he := (hx.add (hu.scale t)).energy_bound h
  rw [mass_expand hg hu.1,hm, energy_expand hx hu fp] at he
  exact he ht

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

def changeX (σ : Perm N) : Conf N ≃L[ℝ] Conf N :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => E3) σ).symm

lemma changeX_apply (σ : Perm N) (X : Conf N) : changeX σ X = X ∘ σ := rfl

lemma changeX_dir (σ : Perm N) (i : Fin N) (a : Fin 3) :
    changeX σ (dir (σ i) a) = dir i a := by
  ext j k
  by_cases e : j = i
  · simp [e, changeX_apply, dir]
  · simp [changeX_apply,dir,Pi.single_eq_of_ne e,Pi.single_eq_of_ne (σ.injective.ne e)]

lemma dperm (σ : Perm N) {f : Conf N → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin N) (a : Fin 3) (X : Conf N) :
    D (f ∘ (changeX σ).symm) (σ.symm i) a (permE σ X) = D f i a X := by
  have he : (changeX σ).symm (dir (σ.symm i) a) = dir i a := by
    apply (changeX σ).symm_apply_eq.mpr
    simpa using (changeX_dir σ (σ.symm i) a).symm
  unfold D
  change fderiv ℝ _ (changeX σ X) _ = _
  rw [(((hf.differentiable one_ne_zero _).hasFDerivAt).comp (changeX σ X)
    (changeX σ).symm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,he,ContinuousLinearEquiv.symm_apply_apply]

lemma Weak.permute {u : Wave N} {g : Field N} (h : Weak u g) (σ : Perm N) :
    Weak (u ∘ permE σ) (fun i a => g (σ.symm i) a ∘ permE σ) := by
  refine ⟨h.1.comp_measurePreserving (permE_mp σ),
    fun i a => (h.2.1 _ _).comp_measurePreserving (permE_mp σ), ?_⟩
  intro f hf hc i a
  have hh := h.2.2 _ (hf.comp (changeX σ).symm.contDiff)
    (hc.comp_homeomorph (changeX σ).symm.toHomeomorph) (σ.symm i) a
  rw [← (permE_mp σ).integral_comp' (fun X =>
    u X * ↑(D (f ∘ (changeX σ).symm) (σ.symm i) a X)),
    ← (permE_mp σ).integral_comp' (fun X => g (σ.symm i) a X * ↑((f ∘ (changeX σ).symm) X))] at hh
  have he (X : Conf N) : (f ∘ (changeX σ).symm) (permE σ X) = f X := by
    change f ((changeX σ).symm (changeX σ X)) = _
    simp
  simp only [dperm σ hf, he] at hh
  exact hh

def sgn (σ : Perm N) : ℂ := (Equiv.Perm.sign σ : ℤ)

lemma sign_mul (σ τ : Perm N) : sgn (σ*τ) = sgn σ * sgn τ := by simp [sgn]

lemma sign_cases (σ : Perm N) : sgn σ = 1 ∨ sgn σ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sgn,h]

lemma sign_cancel (σ : Perm N) (z : ℂ) : sgn σ * (sgn σ * z) = z := by
  rcases sign_cases σ with h | h <;> simp [h]

def actU (σ : Perm N) (ψ : State N) : State N :=
  fun s X => sgn σ * ψ (permS σ s) (permE σ X)
def actG (σ : Perm N) (g : Grad N) : Grad N :=
  fun s i a X => sgn σ * g (permS σ s) (σ.symm i) a (permE σ X)

lemma HasG.act {ψ : State N} {g : Grad N} (h : HasG ψ g) (σ : Perm N) :
    HasG (actU σ ψ) (actG σ g) := fun s =>
  ((h (permS σ s)).permute σ).scale (sgn σ)

lemma Weak.congr {u v : Wave N} {g : Field N} (h : Weak u g)
    (e : u =ᵐ[volume] v) : Weak v g := by
  refine ⟨h.1.ae_eq e,h.2.1,?_⟩
  intro f hf hc i a
  rw [← h.2.2 f hf hc i a]
  apply integral_congr_ae
  filter_upwards [e] with X he
  rw [he]

lemma Vec.aeu {ψ : State N} {g : Grad N} (h : Vec ψ g) (σ : Perm N) (s : Spin N) :
    actU σ ψ s =ᵐ[volume] ψ s := by
  filter_upwards [h.2 σ s] with X hx
  rw [actU,permS_apply,permE_apply,hx]
  exact sign_cancel σ _

lemma Vec.aeg {ψ : State N} {g : Grad N} (h : Vec ψ g)
    (σ : Perm N) (s : Spin N) (i : Fin N) (a : Fin 3) :
    actG σ g s i a =ᵐ[volume] g s i a :=
  ((h.1.act σ s).congr (h.aeu σ s)).unique (h.1 s) i a

lemma pairV_sym (X : Conf N) :
    pairV X + pairV X = ∑ i, ∑ j, 1 / dist (X i) (X j) := by
  let c : Fin N → Fin N → ℝ := fun i j => if i < j then 1/dist (X i) (X j) else 0
  have he : pairV X = ∑ i, ∑ j, c j i := by rw [Finset.sum_comm]; rfl
  conv_lhs => rhs; rw [he]
  unfold pairV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | e | h
  · simp [c,h,not_lt_of_ge h.le]
  · simp [c,e]
  · simp [c,h,not_lt_of_ge h.le,dist_comm]

lemma pairV_perm (σ : Perm N) (X : Conf N) : pairV (permE σ X) = pairV X := by
  have e : (∑ i, ∑ j, 1 / dist (permE σ X i) (permE σ X j)) =
      ∑ i, ∑ j, 1 / dist (X i) (X j) := by
    have e1 (i : Fin N) := Equiv.sum_comp σ (fun j => 1 / dist (X (σ i)) (X j))
    simp only [permE_apply, Function.comp_apply, e1]
    exact Equiv.sum_comp σ (fun i => ∑ j, 1/dist (X i) (X j))
  rw [← pairV_sym, ← pairV_sym] at e
  linarith

lemma pot_perm (v : E3 → ℝ) (σ : Perm N) (X : Conf N) :
    pot v (permE σ X) = pot v X := by
  unfold pot extV
  rw [pairV_perm]
  exact congrArg (· + pairV X) (Equiv.sum_comp σ fun i => v (X i))

lemma row_sign {p : Conf N → ℝ} (σ : Perm N) (hp : ∀ X, p (permE σ X) = p X)
    (u w : Wave N) :
    row p (fun X => sgn σ * u (permE σ X)) (fun X => sgn σ * w (permE σ X)) =
    row p u w := by
  unfold row
  rw [← (permE_mp σ).integral_comp' (cross p u w)]
  congr 1
  funext X
  rcases sign_cases σ with e | e <;> simp only [cross,dotC,e,hp,map_neg,map_one,
    map_mul,one_mul,neg_one_mul,neg_mul_neg]

lemma row_ae {p : Conf N → ℝ} {u v : Wave N} (e : u =ᵐ[volume] v) (w : Wave N) :
    row p u w = row p v w := by
  apply integral_congr_ae
  filter_upwards [e] with X hx
  simp only [cross,hx]

lemma Vec.row_act {ψ : State N} {g : Grad N} (h : Vec ψ g) (σ : Perm N)
    {p : Conf N → ℝ} (hp : ∀ X, p (permE σ X) = p X) (u : State N) :
    (∑ s, row p (ψ s) (actU σ u s)) = ∑ s, row p (ψ s) (u s) := by
  rw [← Equiv.sum_comp (permS σ) (fun s => row p (ψ s) (u s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← row_ae (h.aeu σ s)]
  exact row_sign σ hp _ _

lemma Vec.kross_act {ψ : State N} {g : Grad N} (h : Vec ψ g) (σ : Perm N)
    (j : Grad N) : kross g (actG σ j) = kross g j := by
  unfold kross
  congr 1
  rw [← Equiv.sum_comp (permS σ) (fun s => ∑ i, ∑ a, row 1 (g s i a) (j s i a))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp σ.symm (fun i =>
    ∑ a, row 1 (g (permS σ s) i a) (j (permS σ s) i a))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← row_ae (h.aeg σ s i a)]
  exact row_sign (p := 1) σ (fun _ => rfl) _ _

lemma anti_sum (u : State N) : Anti (∑ σ : Perm N, actU σ u) := by
  intro τ s
  apply Eventually.of_forall
  intro X
  simp only [Finset.sum_apply]
  change _ = sgn τ * _
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => sgn τ * actU σ u s X)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulLeft,actU,permS_apply,permE_apply,sign_mul,← mul_assoc]
  have hs : (s ∘ τ) ∘ σ = s ∘ (τ*σ) := rfl
  have hX : (X ∘ τ) ∘ σ = X ∘ (τ*σ) := rfl
  rw [hs,hX]
  rcases sign_cases τ with e | e <;> simp [e]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma weak_zero : Weak (0 : Wave N) 0 := by
  refine ⟨MemLp.zero, fun i a => MemLp.zero, ?_⟩
  intros; simp

lemma hasG_sum {ι : Type} (S : Finset ι) {u : ι → State N} {j : ι → Grad N}
    (h : ∀ t, HasG (u t) (j t)) :
    HasG (∑ t ∈ S, u t) (∑ t ∈ S, j t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun s => weak_zero
  | @insert t S ht ih =>
    rw [Finset.sum_insert ht,Finset.sum_insert ht]
    exact fun s => (h t s).add (ih s)

lemma row_sum {ι : Type} [Fintype ι] {p : Conf N → ℝ} {u : Wave N} {w : ι → Wave N}
    (hi : ∀ t, Integrable (cross p u (w t))) :
    row p u (∑ t, w t) = ∑ t, row p u (w t) := by
  unfold row
  rw [← integral_finsetSum _ (fun t _ => hi t)]
  congr 1
  funext X
  simp only [cross,dotC,Finset.sum_apply,map_sum,Finset.mul_sum,Complex.re_sum]

lemma row_total {ι : Type} [Fintype ι] {p : Conf N → ℝ} {u : State N} {w : ι → State N}
    (hi : ∀ s t, Integrable (cross p (u s) (w t s))) :
    (∑ s, row p (u s) ((∑ t, w t) s)) = ∑ t, ∑ s, row p (u s) (w t s) := by
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun s _ => row_sum (hi s)

lemma kross_total {ι : Type} [Fintype ι] {u : State N} {w : ι → State N}
    {g : Grad N} {j : ι → Grad N} (h : HasG u g) (hh : ∀ t, HasG (w t) (j t)) :
    kross g (∑ t, j t) = ∑ t, kross g (j t) := by
  unfold kross
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply]
  apply row_sum
  intro t
  have e := (h s).2.1 i a
  have f := (hh t s).2.1 i a
  exact xint (unwt e) (unwt f) (unwt (e.add f))

theorem all_stationary {v : E3 → ℝ} {ψ u : State N} {g j : Grad N}
    (h : IsGroundState v ψ) (hg : HasG ψ g) (hu : HasG u j) (fp : FinitePot N v) :
    eform v ψ u g j = energy v ψ * mix ψ u := by
  have hx : Vec ψ g := ⟨hg,h.1.2.2⟩
  have ht := hasG_sum Finset.univ (fun σ => hu.act σ)
  have hs := stationarity h hg ⟨ht, anti_sum u⟩ fp
  have hf (s : Spin N) (σ : Perm N) := xint (fp (hg s)) (fp (hu.act σ s))
    (fp ((hg s).add (hu.act σ s)))
  have hm (s : Spin N) (σ : Perm N) := xint (unwt (hg s).1) (unwt (hu.act σ s).1)
    (unwt ((hg s).1.add (hu.act σ s).1))
  unfold eform mix at *
  rw [kross_total hg (fun σ => hu.act σ),row_total hf,row_total hm] at hs
  have hr (σ : Perm N) := hx.row_act σ (pot_perm v σ) u
  have ht' (σ : Perm N) := hx.row_act (p := 1) σ (fun _ => rfl) u
  simp only [hx.kross_act,hr,ht',Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hs
  have hp : (Fintype.card (Perm N) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  linarith only [hs]

lemma row_zero (p : Conf N → ℝ) (u : Wave N) : row p u 0 = 0 := by
  simp [row,cross,dotC]

theorem spin_stationary {v : E3 → ℝ} {ψ : State N} {g : Grad N} {u : Wave N} {j : Field N}
    (h : IsGroundState v ψ) (hg : HasG ψ g) (s : Spin N) (hu : Weak u j) (fp : FinitePot N v) :
    (1/2:ℝ) * (∑ i, ∑ a, row 1 (g s i a) (j i a)) + row (pot v) (ψ s) u =
      energy v ψ * row 1 (ψ s) u := by
  classical
  have hm : HasG (Pi.single s u) (Pi.single s j) := by
    intro t
    by_cases e : t = s
    · simpa only [e, Pi.single_eq_same] using hu
    · simp only [Pi.single_eq_of_ne e]
      exact weak_zero
  have ht := all_stationary h hg hm fp
  have he (p : Conf N → ℝ) :
      (∑ t, row p (ψ t) ((Pi.single s u : State N) t)) = row p (ψ s) u := by
    rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same]
    · intro b _ hbs; rw [Pi.single_eq_of_ne hbs, row_zero]
    · simp
  have hj : kross g (Pi.single s j) = (1/2:ℝ) * (∑ i, ∑ a, row 1 (g s i a) (j i a)) := by
    unfold kross
    rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same]
    · intro b _ hbs; simp only [Pi.single_eq_of_ne hbs,Pi.zero_apply,row_zero,Finset.sum_const_zero]
    · simp
  rwa [eform, mix, he, he, hj] at ht

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def dr (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

def RH (d : ι → E) (u : E → ℝ) (g : ι → E → ℝ) : Prop :=
  MemLp u 2 ∧ (∀ i, MemLp (g i) 2) ∧
    ∀ (f : E → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ i,
      ∫ X, u X * dr (d i) f X = -∫ X, g i X * f X

lemma dr_mem {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    MemLp (dr v f) 2 :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

lemma imul {α : Type} [MeasureSpace α] {u v : α → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    Integrable (fun x => u x * v x) := hu.integrable_mul hv

lemma rh_smooth (d : ι → E) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    RH d u (fun i => dr (d i) u) := by
  have hm : MemLp u 2 := hu.continuous.memLp_of_hasCompactSupport (p := 2) hc
  refine ⟨hm, fun i => dr_mem hu hc _,?_⟩
  intro f hf hfc i
  have hn : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := u) (g := f) (v := d i)
    (imul (dr_mem hu hc _) hn) (imul hm (dr_mem hf hfc _)) (imul hm hn)
    (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hf.differentiable one_ne_zero x)

lemma RH.unique {d : ι → E} {u : E → ℝ} {g g' : ι → E → ℝ}
    (h : RH d u g) (h' : RH d u g') (i : ι) : g i =ᵐ[volume] g' i := by
  refine ae_eq_of_integral_contDiff_smul_eq ((h.2.1 i).locallyIntegrable (by norm_num))
    ((h'.2.1 i).locallyIntegrable (by norm_num)) ?_
  intro f hf hc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have he := neg_injective ((h.2.2 f hf1 hc i).symm.trans (h'.2.2 f hf1 hc i))
  simpa only [smul_eq_mul, mul_comm] using he

abbrev Idx (k : ℕ) := Fin k × Fin 3
abbrev RF (k : ℕ) := Conf k → ℝ
abbrev RG (k : ℕ) := Idx k → RF k
def axes (N : ℕ) (i : Idx N) := dir i.1 i.2
def axis (a : Fin 3) : E3 := EuclideanSpace.single a 1
abbrev RW {k : ℕ} (u : RF k) (g : RG k) := RH (axes k) u g

def part (z : ℂ) (u : Wave N) : RF N := fun x => dotC (u x) z
def partG (z : ℂ) (g : Field N) : RG N := fun i => part z (g i.1 i.2)

lemma Weak.real {u : Wave N} {g : Field N} (h : Weak u g) :
    RW (fun x => (u x).re) (fun i x => (g i.1 i.2 x).re) := by
  refine ⟨h.1.re,fun i => (h.2.1 _ _).re,?_⟩
  intro f hf hc i
  have e := congrArg Complex.re (h.2.2 f hf hc i.1 i.2)
  have hs {F : Conf N → ℂ} (hi : Integrable F) :
      (∫ X, F X).re = ∫ X, (F X).re := (integral_re hi).symm
  rw [Complex.neg_re,hs (imulC h.1 (memC (dCont hf _ _) (dCpt hc _ _))),
    hs (imulC (h.2.1 _ _) (memC hf.continuous hc))] at e
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at e
  exact e

lemma Weak.part {u : Wave N} {g : Field N} (h : Weak u g) (z : ℂ) :
    RW (LiebHK.part z u) (partG z g) := by
  change RW (fun x => (u x * conj z).re) (fun i x => (g i.1 i.2 x * conj z).re)
  simpa only [dotC,Pi.smul_apply,smul_eq_mul,mul_comm] using (h.scale (conj z)).real

def liftF (u : RF N) : Wave N := fun X => u X
def liftG (g : RG N) : Field N := fun i a => liftF (g (i,a))

lemma lift_weak {u : RF N} {g : RG N} (h : RW u g) : Weak (liftF u) (liftG g) := by
  refine ⟨h.1.ofReal,fun i a => (h.2.1 (i,a)).ofReal, ?_⟩
  intro f hf hc i a
  simp only [liftF,liftG,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [show D f i a = dr (axes N (i,a)) f from rfl,h.2.2 _ hf hc,Complex.ofReal_neg]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def ip {α : Type} [MeasureSpace α] (f g : α → ℝ) := ∫ x, f x * g x
def gradForm (g j : RG N) := ∑ i, ip (g i) (j i)
def rpot (p : RF N) (u w : RF N) := ∫ x, p x * u x * w x

def Eqn (v : E3 → ℝ) (e : ℝ) (u : RF N) (g : RG N) : Prop :=
  RW u g ∧ ∀ (w : RF N) (j : RG N), RW w j →
    1/2 * gradForm g j + rpot (pot v) u w = e * ip u w

lemma dot_lift (z y : ℂ) (r : ℝ) : dotC y (z * ↑r) = dotC y z * r := by
  simp [dotC,← mul_assoc]

lemma row_lift (z : ℂ) (p : RF N) (u : Wave N) (w : RF N) :
    row p u (z • liftF w) = rpot p (part z u) w := by
  simp only [row,cross,Pi.smul_apply,smul_eq_mul,liftF,dot_lift,rpot,part,mul_assoc]

lemma row_lift_one (z : ℂ) (u : Wave N) (w : RF N) :
    row 1 u (z • liftF w) = ip (part z u) w := by
  simp only [row_lift,rpot, Pi.one_apply,one_mul,ip]

theorem part_eqn {v : E3 → ℝ} {ψ : State N} {g : Grad N}
    (h : IsGroundState v ψ) (hg : HasG ψ g) (s : Spin N) (z : ℂ) (fp : FinitePot N v) :
    Eqn v (energy v ψ) (part z (ψ s)) (partG z (g s)) := by
  refine ⟨(hg s).part z, ?_⟩
  intro w j hw
  have ht := spin_stationary h hg s ((lift_weak hw).scale z) fp
  have he (i : Fin N) (a : Fin 3) : (z • liftG j) i a = z • liftF (j (i,a)) := rfl
  rw [row_lift, row_lift_one] at ht
  simp only [he,row_lift_one] at ht
  rw [gradForm,Fintype.sum_prod_type]
  exact ht

lemma FinitePot.prod {v : E3 → ℝ} {u w : RF N} {g j : RG N}
    (fp : FinitePot N v) (h : RW u g) (hw : RW w j) :
    Integrable (fun X => pot v X * u X * w X) := by
  have ht := xint (fp (lift_weak h)) (fp (lift_weak hw)) (fp ((lift_weak h).add (lift_weak hw)))
  unfold cross at ht
  simpa only [cross,liftF,dotC,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]
    using ht

lemma nonzero_part {ψ : State N} (h : Admissible ψ) :
    ∃ s : Spin N, ∃ z : ℂ, ¬part z (ψ s) =ᵐ[volume] 0 := by
  by_contra! hh
  have hz (s : Spin N) : (∫ X, ‖ψ s X‖^2) = 0 := by
    rw [← integral_zero (μ := (volume : Measure (Conf N))) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [hh s 1, hh s Complex.I] with X hr hi
    simp [part,dotC] at hr hi
    simp [show ψ s X = 0 from Complex.ext hr hi]
  have hm := h.2.1
  simp [hz] at hm

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma cutoff_exists (x : E) :
    ∃ f : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f ∧
      range f ⊆ Icc 0 1 ∧ ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨f,_,hc,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := x)
    (s := Set.univ) univ_mem
  let g := fun r : ℝ => Real.smoothTransition (2*r)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)
  refine ⟨g ∘ f,hg.comp hd,hc.comp_left (by simp [g]),?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · have hp : 1/2 < f x := by rw [he]; norm_num
    filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact Real.smoothTransition.one_of_one_le (by change 1/2 < f y at hy; linarith)

lemma local_of_test {u : E → ℝ}
    (h : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun X => u X * f X)) : LocallyIntegrable u := by
  intro x
  obtain ⟨f,hf,hc,_,he⟩ := cutoff_exists x
  refine ⟨{y | f y = 1},he, (h _ (hf.of_le (by simp)) hc).integrableOn.congr_fun
    (fun y (hy : f y = 1) => by simp [hy]) ?_⟩
  exact isClosed_eq hf.continuous continuous_const |>.measurableSet

theorem diff_on_support {v w : E3 → ℝ} {u : RF N} {g : RG N} {e e' : ℝ}
    (hv : Eqn v e u g) (hw : Eqn w e' u g) (fv : FinitePot N v) (fw : FinitePot N w) :
    ∀ᵐ X, u X ≠ 0 → ∑ i, (v (X i) - w (X i)) = e-e' := by
  let F := fun X => pot v X * u X - pot w X * u X - (e-e')*u X
  have hi {f : RF N} {j : RG N} (h : RW f j) :
      Integrable (fun X => F X * f X) ∧ ∫ X, F X * f X = 0 := by
    have i1 := fv.prod hv.1 h
    have i2 := fw.prod hw.1 h
    have i3 := (imul hv.1.1 h.1).const_mul (e-e')
    have hx : (fun X => F X * f X) = fun X =>
        pot v X*u X*f X - pot w X*u X*f X - (e-e')*(u X*f X) := by
      funext X; unfold F; ring
    rw [hx]
    refine ⟨(i1.sub i2).sub i3, ?_⟩
    have i12 : Integrable (fun X => pot v X*u X*f X - pot w X*u X*f X) := i1.sub i2
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul]
    change rpot (pot v) u f - rpot (pot w) u f - (e-e')*ip u f = 0
    linarith only [hv.2 f j h,hw.2 f j h]
  have hl : LocallyIntegrable F := local_of_test fun f hf hc =>
    (hi (rh_smooth _ hf hc)).1
  have he := ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun f hf hc => by
    simpa only [smul_eq_mul,mul_comm] using
      (hi (rh_smooth (axes N) (hf.of_le (by simp)) hc)).2
  filter_upwards [he] with X hx h
  simp only [F,pot,extV] at hx
  rw [Finset.sum_sub_distrib]
  apply mul_right_cancel₀ h
  linarith only [hx]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

abbrev LTwo (α : Type) [MeasureSpace α] := Lp ℝ 2 (volume : Measure α)

lemma ip_lp {α : Type} [MeasureSpace α] (f g : LTwo α) :
    inner ℝ f g = ip (f : α → ℝ) (g : α → ℝ) := by
  simp only [L2.inner_def,Real.inner_apply,ip]

lemma ip_ae {α : Type} [MeasureSpace α] {f g u w : α → ℝ}
    (h : f =ᵐ[volume] u) (h' : g =ᵐ[volume] w) : ip f g = ip u w :=
  integral_congr_ae (h.mul h')

lemma ip_mem {α : Type} [MeasureSpace α] {f g : α → ℝ}
    (h : MemLp f 2) (h' : MemLp g 2) : inner ℝ (h.toLp f) (h'.toLp g) = ip f g :=
  (ip_lp _ _).trans (ip_ae h.coeFn_toLp h'.coeFn_toLp)

def corr (f g : E → ℝ) (z : E) := ∫ y, f (y+z)*g y

lemma corr_cont {f g : E → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Continuous (corr f g) := by
  let A : C(E, C(E,E)) := ContinuousMap.curry ⟨fun p => p.2 + p.1, continuous_snd.add continuous_fst⟩
  have mp (z : E) : MeasurePreserving (A z) volume volume := measurePreserving_add_right volume z
  let T (z : E) := Lp.compMeasurePreserving (A z) (mp z) (hf.toLp f)
  have ht : Continuous T := continuous_iff_continuousAt.mpr fun z =>
    (tendsto_const_nhds (x := hf.toLp f)).compMeasurePreservingLp
      (A.continuous.tendsto z) mp (mp z) (by norm_num)
  have hm : corr f g = fun z => inner ℝ (T z) (hg.toLp g) := by
    funext z
    rw [ip_lp]
    symm
    exact ip_ae ((Lp.coeFn_compMeasurePreserving _ (mp z)).trans
      ((mp z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)) hg.coeFn_toLp
  rw [hm]
  exact ht.inner continuous_const

lemma tri_int {f g η : E → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (he : Integrable η) :
    Integrable (fun p : E × E => f p.1 * g p.2 * η (p.1-p.2)) (volume.prod volume) := by
  have ha := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    (hf.integrable_sq.mul_prod he.norm.comp_neg)
  have hb := ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    (hg.integrable_sq.mul_prod he.norm)).swap
  have hc : AEStronglyMeasurable (fun p : E × E => η (p.1-p.2)) (volume.prod volume) :=
    he.aestronglyMeasurable.comp_snd.comp_quasiMeasurePreserving
      ((measurePreserving_prod_sub volume volume).comp (Measure.measurePreserving_swap)).quasiMeasurePreserving
  apply (ha.add hb).mono' ((hf.aestronglyMeasurable.comp_fst.mul
    hg.aestronglyMeasurable.comp_snd).mul hc)
  filter_upwards with p
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,abs_mul,neg_sub,Prod.fst_swap,Prod.snd_swap,norm_mul,
    Real.norm_eq_abs,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  nlinarith [sq_nonneg (|f p.1| - |g p.2|),sq_abs (f p.1),sq_abs (g p.2)]

lemma corr_fubini {f g η : E → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (he : Integrable η) :
    (∫ z, η z * corr f g z) = ∫ y, ∫ x, f x * g y * η (x-y) := by
  have ht := (measurePreserving_prod_add_right volume volume).integrable_comp_of_integrable
    (tri_int hf hg he).swap
  have ht' : Integrable (Function.uncurry fun y z => f (y+z) * g y * η z) (volume.prod volume) := by
    simpa only [Function.comp_def,Function.uncurry,Prod.fst_swap,Prod.snd_swap,
      add_sub_cancel_left,add_sub_cancel_right,add_comm] using! ht
  have h1 (y : E) := integral_add_right_eq_self (μ := volume)
    (fun x => f x * g y * η (x-y)) y
  simp only [add_sub_cancel_left,add_sub_cancel_right, add_comm] at h1
  rw [← show (∫ y, ∫ z, f (y+z) * g y * η z) = ∫ y, ∫ x, f x * g y * η (x-y) by
    exact integral_congr_ae (Eventually.of_forall fun y => by simpa only [add_comm] using h1 y)]
  rw [integral_integral_swap ht']
  simp only [corr, integral_mul_const,integral_const_mul,mul_comm]

def shift (y : E) (η : E → ℝ) := fun x => η (x-y)

lemma corr_ip {f g η : E → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (he : Integrable η) :
    Integrable (fun y => ip f (shift y η) * g y) ∧
    (∫ z, η z * corr f g z) = ∫ y, ip f (shift y η) * g y := by
  have heq (y : E) : (∫ x, f x * g y * η (x-y)) = ip f (shift y η) * g y := by
    rw [ip, ← integral_mul_const]; congr 1; funext x; simp [shift]; ring
  rw [corr_fubini hf hg he]
  have ht := (tri_int hf hg he).integral_prod_right
  simp only [heq] at ht ⊢
  exact ⟨ht,trivial⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma dr_shift {η : E → ℝ} (h : ContDiff ℝ 1 η) (v y : E) :
    dr v (shift y η) = shift y (dr v η) := by
  funext x
  change fderiv ℝ (η ∘ (fun z => id z-y)) x v = _
  rw [(((h.differentiable one_ne_zero (x-y)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).fderiv]
  rfl

lemma dr_subleft {η : E → ℝ} (h : ContDiff ℝ 1 η) (v x y : E) :
    dr v (fun z => η (x-z)) y = -dr v η (x-y) := by
  change fderiv ℝ (η ∘ (fun z => x-z)) y v = _
  rw [(((h.differentiable one_ne_zero (x-y)).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).fderiv]
  change fderiv ℝ η (x-y) (-v) = _
  rw [map_neg]; rfl

lemma corr_ibp {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ}
    (h : RH d u g) (i : ι) {f η : E → ℝ}
    (hf : MemLp f 2) (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    (∫ z, η z * corr f (g i) z) = ∫ z, dr (d i) η z * corr f u z := by
  have he' : Integrable η := he.continuous.integrable_of_hasCompactSupport hc
  have hd : Integrable (dr (d i) η) :=
    ((he.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := d i))).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  rw [corr_fubini hf (h.2.1 i) he',corr_fubini hf h.1 hd]
  have swap {a b : E → ℝ} (ha : MemLp a 2) (hb : Integrable b) :
      (∫ y, ∫ x, f x * a y * b (x-y)) = ∫ x, ∫ y, f x * a y * b (x-y) :=
    (integral_integral_swap (f := fun x y => f x*a y*b (x-y)) (tri_int hf ha hb)).symm
  rw [swap (h.2.1 i) he', swap h.1 hd]
  apply integral_congr_ae
  filter_upwards with x
  have hm := h.2.2 (fun y => η (x-y)) (he.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x)) i
  simp only [dr_subleft he,mul_neg,integral_neg,neg_inj] at hm
  simp only [mul_assoc,integral_const_mul,hm]

variable [Fintype ι]

def dual (f : E → ℝ) (F : ι → E → ℝ) (u : E → ℝ) (g : ι → E → ℝ) :=
  ip f u + ∑ i, ip (F i) (g i)

def distPair (d : ι → E) (f : E → ℝ) (F : ι → E → ℝ) (u : E → ℝ) :=
  dual f F u (fun i => dr (d i) u)

lemma dual_averaged {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ}
    (h : RH d u g) {f : E → ℝ} {F : ι → E → ℝ} (hf : MemLp f 2) (hF : ∀ i, MemLp (F i) 2)
    {η : E → ℝ} (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (ht : ∀ y : E, distPair d f F (shift y η) = 0) :
    ∫ z, η z * (corr f u z + ∑ i, corr (F i) (g i) z) = 0 := by
  have he' : Integrable η := he.continuous.integrable_of_hasCompactSupport hc
  have hi {a b : E → ℝ} (ha : MemLp a 2) (hb : MemLp b 2) :
      Integrable (fun z => η z * corr a b z) :=
    (he.continuous.mul (corr_cont ha hb)).integrable_of_hasCompactSupport
      (hc.mul_right)
  have hd (i : ι) : Integrable (dr (d i) η) :=
    ((he.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := d i))).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have hh (i : ι) := corr_ip (hF i) h.1 (hd i)
  have hi' (i : ι) := hi (hF i) (h.2.1 i)
  simp only [mul_add,Finset.mul_sum]
  rw [integral_add (hi hf h.1) (integrable_finsetSum _ (fun i _ => hi' i)),
    integral_finsetSum _ (fun i _ => hi' i), (corr_ip hf h.1 he').2]
  have hex (i : ι) := (corr_ibp h i (hF i) he hc).trans (hh i).2
  simp_rw [hex]
  rw [← integral_finsetSum _ (fun i _ => (hh i).1),← integral_add (corr_ip hf h.1 he').1
    (integrable_finsetSum _ (fun i _ => (hh i).1))]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  have hb := congrArg (· * u y) (ht y)
  simpa only [distPair,dual,dr_shift he,Pi.zero_apply,add_mul,Finset.sum_mul,zero_mul] using hb

def Detect (S : Set (E → ℝ)) : Prop :=
  ∀ r : E → ℝ, Continuous r → (∀ f ∈ S, ∫ x, f x * r x = 0) → r 0 = 0

def TestSet (S : Set (E → ℝ)) : Prop :=
  Detect S ∧ (∀ f ∈ S, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ ∀ y : E, shift y f ∈ S)

def test (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (E → ℝ) :=
  {f | ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f}

lemma testSet_test : TestSet (test E) := by
  constructor
  · intro r hr he
    have e : r =ᵐ[volume] 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero hr.locallyIntegrable
        (fun f hf hc => he f ⟨hf,hc⟩)
    rw [(Continuous.ae_eq_iff_eq volume hr continuous_const).mp e]
    rfl
  · rintro f ⟨hf,hc⟩
    refine ⟨hf.of_le (by simp),hc,fun y =>
      ⟨hf.comp (contDiff_id.sub contDiff_const),hc.comp_homeomorph (Homeomorph.subRight y)⟩⟩

lemma TestSet.transfer {S : Set (E → ℝ)} (hs : TestSet S)
    {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g)
    {f : E → ℝ} {F : ι → E → ℝ} (hf : MemLp f 2) (hF : ∀ i, MemLp (F i) 2)
    (ht : ∀ η ∈ S, distPair d f F η = 0) : dual f F u g = 0 := by
  have hh := hs.1 (fun z => corr f u z + ∑ i, corr (F i) (g i) z)
    ((corr_cont hf h.1).add (continuous_finsetSum _ (fun i _ => corr_cont (hF i) (h.2.1 i))))
    fun η hη => dual_averaged h hf hF (hs.2 η hη).1 (hs.2 η hη).2.1
      (fun y => ht _ ((hs.2 η hη).2.2 y))
  simpa only [corr,add_zero,dual,ip] using hh

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

open scoped RealInnerProductSpace
open scoped Classical

def ltwo {α : Type} [MeasureSpace α] (f : α → ℝ) : LTwo α :=
  if h : MemLp f 2 then h.toLp f else 0

lemma ltwo_ae {α : Type} [MeasureSpace α] {f : α → ℝ} (h : MemLp f 2) :
    (⇑(ltwo f)) =ᵐ[volume] f := by
  rw [ltwo,dif_pos h]
  exact h.coeFn_toLp

lemma ip_two {α : Type} [MeasureSpace α] {f g : α → ℝ}
    (h : MemLp f 2) (h' : MemLp g 2) : ⟪ltwo f, ltwo g⟫ = ip f g :=
  (ip_lp _ _).trans (ip_ae (ltwo_ae h) (ltwo_ae h'))

abbrev Jet (E ι : Type) [MeasureSpace E] := PiLp 2 (fun _ : Option ι => LTwo E)

def jet (u : E → ℝ) (g : ι → E → ℝ) : Jet E ι :=
  WithLp.toLp 2 (fun i => Option.elim i (ltwo u) (fun k => ltwo (g k)))

def tjet (d : ι → E) (u : E → ℝ) : Jet E ι := jet u (fun i => dr (d i) u)

def fstJ (x : Jet E ι) : E → ℝ := (x none : LTwo E)
def sndJ (x : Jet E ι) (i : ι) : E → ℝ := (x (some i) : LTwo E)

lemma jet_eta (x : Jet E ι) : jet (fstJ x) (sndJ x) = x := by
  ext1 i
  cases i with
  | none => exact Lp.ext (ltwo_ae (Lp.memLp (x none)))
  | some i => exact Lp.ext (ltwo_ae (Lp.memLp (x (some i))))

lemma RH.jet_fst {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    fstJ (jet u g) =ᵐ[volume] u := ltwo_ae h.1

lemma RH.jet_snd {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) (i : ι) :
    sndJ (jet u g) i =ᵐ[volume] g i := ltwo_ae (h.2.1 i)

lemma RH.congr {d : ι → E} {u w : E → ℝ} {g j : ι → E → ℝ} (h : RH d u g)
    (he : u =ᵐ[volume] w) (hg : ∀ i, g i =ᵐ[volume] j i) : RH d w j := by
  refine ⟨h.1.ae_eq he, fun i => (h.2.1 i).ae_eq (hg i),?_⟩
  intro f hf hc i
  refine (ip_ae he.symm (EventuallyEq.rfl (f := dr (d i) f))).trans ?_
  exact (h.2.2 _ hf hc i).trans (congrArg Neg.neg (ip_ae (hg i) EventuallyEq.rfl))

lemma jet_add {d : ι → E} {u w : E → ℝ} {g j : ι → E → ℝ} (h : RH d u g) (h' : RH d w j) :
    jet (u+w) (g+j) = jet u g + jet w j := by
  have e {a b : E → ℝ} (ha : MemLp a 2) (hb : MemLp b 2) :
      ltwo (a+b) = ltwo a + ltwo b := by
    simp only [ltwo,dif_pos (ha.add hb),dif_pos ha,dif_pos hb]
    exact ha.toLp_add hb
  ext1 i
  cases i with
  | none => exact e h.1 h'.1
  | some i => exact e (h.2.1 i) (h'.2.1 i)

variable [Fintype ι]

lemma inner_jet {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) (x : Jet E ι) :
    ⟪x, jet u g⟫ = dual (fstJ x) (sndJ x) u g := by
  rw [PiLp.inner_apply,Fintype.sum_option,dual]
  congr 1
  · exact (ip_lp _ _).trans (ip_ae EventuallyEq.rfl (ltwo_ae h.1))
  · exact Finset.sum_congr rfl fun i _ => (ip_lp _ _).trans
      (ip_ae EventuallyEq.rfl (ltwo_ae (h.2.1 i)))

lemma TestSet.dense {S : Set (E → ℝ)} (hs : TestSet S)
    {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    jet u g ∈ (Submodule.span ℝ (tjet d '' S)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro x hx
  rw [inner_jet h]
  refine hs.transfer h (Lp.memLp (x none)) (fun i => Lp.memLp (x (some i))) ?_
  intro η he
  have hp := (Submodule.mem_orthogonal _ _).mp hx (tjet d η)
    (Submodule.subset_span (Set.mem_image_of_mem (tjet d) he))
  rw [real_inner_comm, tjet,inner_jet (rh_smooth d (hs.2 η he).1 (hs.2 η he).2.1)] at hp
  exact hp

lemma ltwo_smul {α : Type} [MeasureSpace α] {f : α → ℝ}
    (h : MemLp f 2) (c : ℝ) : ltwo (c • f) = c • ltwo f := by
  simp only [ltwo,dif_pos h,dif_pos (h.const_smul c)]
  exact h.toLp_const_smul c

lemma jet_smul {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) (c : ℝ) :
    jet (c • u) (c • g) = c • jet u g := by
  ext1 i
  cases i with
  | none => exact ltwo_smul h.1 c
  | some i => exact ltwo_smul (h.2.1 i) c

lemma test_rh (d : ι → E) {u : E → ℝ} (h : u ∈ test E) :
    RH d u (fun i => dr (d i) u) := rh_smooth d (h.1.of_le (by simp)) h.2

lemma tjet_add (d : ι → E) {u w : E → ℝ} (h : u ∈ test E) (hw : w ∈ test E) :
    tjet d (u+w) = tjet d u + tjet d w := by
  have he : (fun i => dr (d i) (u+w)) = (fun i => dr (d i) u) + (fun i => dr (d i) w) := by
    funext i x
    unfold dr
    rw [(((h.1.differentiable (by simp) x).hasFDerivAt).add
      ((hw.1.differentiable (by simp) x).hasFDerivAt)).fderiv]
    rfl
  unfold tjet
  rw [he,jet_add (test_rh d h) (test_rh d hw)]

lemma tjet_smul (d : ι → E) {u : E → ℝ} (h : u ∈ test E) (c : ℝ) :
    tjet d (c • u) = c • tjet d u := by
  have he : (fun i => dr (d i) (c • u)) = c • (fun i => dr (d i) u) := by
    funext i x
    unfold dr
    rw [((h.1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv]
    rfl
  unfold tjet
  rw [he,jet_smul (test_rh d h)]

lemma test_zero : (0 : E → ℝ) ∈ test E := ⟨contDiff_const,by simp [HasCompactSupport]⟩

lemma tjet_zero (d : ι → E) : tjet d 0 = 0 := by
  simpa using (tjet_smul d (test_zero (E := E)) 0)

lemma test_span {d : ι → E} {x : Jet E ι}
    (h : x ∈ Submodule.span ℝ (tjet d '' test E)) : x ∈ tjet d '' test E := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0,test_zero,tjet_zero d⟩
  | add x y hx hy u w =>
    obtain ⟨u,hu,rfl⟩ := u
    obtain ⟨w,hw,rfl⟩ := w
    exact ⟨u+w,⟨hu.1.add hw.1,hu.2.add hw.2⟩,tjet_add d hu hw⟩
  | smul c x hx ih =>
    obtain ⟨u,hu,rfl⟩ := ih
    refine ⟨c • u,⟨contDiff_const.smul hu.1,?_⟩,tjet_smul d hu c⟩
    exact hu.2.comp_left (g := fun z => c • z) (smul_zero _)

lemma RH.approx {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    ∃ f : ℕ → E → ℝ, (∀ k, f k ∈ test E) ∧ Tendsto (fun k => tjet d (f k)) atTop (𝓝 (jet u g)) := by
  have ha : jet u g ∈ closure (↑(Submodule.span ℝ (tjet d '' test E)) : Set (Jet E ι)) :=
    testSet_test.dense h
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp ha
  choose f hf he using fun k => test_span (d := d) (x := x k) (hx k)
  exact ⟨f,hf,by simp_rw [he]; exact ht⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma int_limit_le {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u : α → ℝ} {S : ℕ → ℝ} {s : ℝ}
    (hi : ∀ k, Integrable (f k) μ) (hn : ∀ k, 0 ≤ᵐ[μ] f k)
    (hb : ∀ k, (∫ x, f k x ∂μ) ≤ S k)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (u x)))
    (hs : Tendsto S atTop (𝓝 s)) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ≤ s := by
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun k => (hi k).1) hu
  have hp : 0 ≤ᵐ[μ] u := by
    filter_upwards [hu,ae_all_iff.mpr hn] with x hx hx'
    exact ge_of_tendsto hx (Eventually.of_forall hx')
  have hsp : 0 ≤ s := ge_of_tendsto hs (Eventually.of_forall fun k =>
    (integral_nonneg_of_ae (hn k)).trans (hb k))
  have hh : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≤ ENNReal.ofReal s := by
    calc
      _ = ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hu] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop :=
        lintegral_liminf_le' (fun k => (hi k).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun k => ENNReal.ofReal (S k)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards with k
        rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (hn k)]
        exact ENNReal.ofReal_le_ofReal (hb k)
      _ = _ := (ENNReal.tendsto_ofReal hs).liminf_eq
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr (lt_of_le_of_lt hh ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm]
  simpa [hsp] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

variable [Fintype ι]

lemma ltwo_subseq {α : Type} [MeasureSpace α] {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2) (hu : MemLp u 2)
    (ht : Tendsto (fun k => ltwo (f k)) atTop (𝓝 (ltwo u))) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ x, Tendsto (fun k => f (n k) x) atTop (𝓝 (u x)) := by
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨n,hn,?_⟩
  filter_upwards [ha,ltwo_ae hu,ae_all_iff.mpr (fun k => ltwo_ae (hf k))] with x hx he he'
  simp only [he,he'] at hx
  exact hx

lemma RH.extend {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g)
    {G : E → ℝ → ℝ} {S : Jet E ι → ℝ} (hG : ∀ x, Continuous (G x)) (hS : Continuous S)
    (h0 : ∀ f ∈ test E, Integrable (fun x => G x (f x)) ∧ (∀ x, 0 ≤ G x (f x)) ∧
      (∫ x, G x (f x)) ≤ S (tjet d f)) :
    Integrable (fun x => G x (u x)) ∧ (∫ x, G x (u x)) ≤ S (jet u g) := by
  obtain ⟨f,hf,ht⟩ := h.approx
  obtain ⟨n,hn,ha⟩ := ltwo_subseq (fun k => (test_rh d (hf k)).1) h.1
    (((PiLp.continuous_apply 2 (fun _ : Option ι => LTwo E) none).tendsto _).comp ht)
  have hh (k : ℕ) := h0 _ (hf (n k))
  exact int_limit_le (f := fun k x => G x (f (n k) x))
    (fun k => (hh k).1) (fun k => Eventually.of_forall (hh k).2.1)
    (fun k => (hh k).2.2) (ha.mono fun x hx => (hG x).continuousAt.tendsto.comp hx)
    ((hS.tendsto _).comp (ht.comp hn.tendsto_atTop))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}
-- Credit: @derek1403
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Adapted to real functions and a center depending on the other coordinates.
namespace Hardy
lemma sum_coord (i : Fin N) (c : (Fin N → E3) → E3) (x : Fin N → E3) :
    ∑ a : Fin 3, (x i a - c x a) ^ 2 = ‖x i - c x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

variable {f : (Fin N → E3) → ℝ}

lemma grad_cont (hf : ContDiff ℝ 1 f) (v : Fin N → E3) : Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma int_sq (hf : Continuous f) (hc : HasCompactSupport f) : Integrable fun x => ‖f x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
  have h2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℝ => ‖z‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

lemma int_grad (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) :
    Integrable fun x => ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 :=
  integrable_finsetSum _ fun a _ => int_sq (grad_cont hf _) (hc.fderiv_apply (𝕜 := ℝ) _)

set_option maxHeartbeats 650000 in
lemma hardy_regular (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x)
    {d : ℝ} (hd : 0 < d) :
    ∫ x, ‖f x‖ ^ 2 * (‖x i - c x‖ ^ 2 + d)⁻¹ ≤ 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
  let ρ (x : Fin N → E3) : ℝ := (‖x i - c x‖ ^ 2 + d)⁻¹
  have qp (x : Fin N → E3) : 0 < ‖x i - c x‖ ^ 2 + d := by positivity
  have ρp x : 0 < ρ x := inv_pos.mpr (qp x)
  have wi : Continuous ρ := by
    refine Continuous.inv₀ (by fun_prop) fun x => (qp x).ne'
  have xc (a : Fin 3) : Continuous fun x : Fin N → E3 => x i a - c x a := by fun_prop
  have gc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  have gs : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℝ => ‖z‖ ^ 2) (by simp)
  let G (a : Fin 3) (x : Fin N → E3) : ℝ := (x i a - c x a) * ρ x
  let G' (a : Fin 3) (x : Fin N → E3) : ℝ := ρ x - 2 * (x i a - c x a) ^ 2 * ρ x ^ 2
  let g' (a : Fin 3) (x : Fin N → E3) : ℝ := 2 * inner ℝ (f x) (fderiv ℝ f x (dir i a))
  have Gc a : Continuous (G a) := (xc a).mul wi
  have Gc' a : Continuous (G' a) := wi.sub ((continuous_const.mul ((xc a).pow 2)).mul (wi.pow 2))
  have gc' a : Continuous (g' a) :=
    continuous_const.mul (hf.continuous.inner (grad_cont hf _))
  have gs' a : HasCompactSupport (g' a) := by
    refine hc.mono fun x hx h => hx ?_
    simp [g', h]
  have I1 a : Integrable fun x => G' a x * ‖f x‖ ^ 2 :=
    ((Gc' a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have I2 a : Integrable fun x => G a x * g' a x :=
    ((Gc a).mul (gc' a)).integrable_of_hasCompactSupport (gs' a).mul_left
  have I2n a : Integrable fun x => -(G a x * g' a x) := (I2 a).neg
  have I3 a : Integrable fun x => G a x * ‖f x‖ ^ 2 :=
    ((Gc a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have field (a : Fin 3) (x : Fin N → E3) : HasLineDerivAt ℝ (G a) (G' a x) x (dir i a) := by
    have line (t : ℝ) : ‖(x + t • dir i a) i - c (x + t • dir i a)‖ ^ 2 =
        ‖x i - c x‖ ^ 2 + (2 * (x i a - c x a) * t + t ^ 2) := by
      rw [ci,EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      fin_cases a <;> simp [dir, Fin.sum_univ_three] <;> ring
    have coord (t : ℝ) : (x + t • dir i a) i a - c (x + t • dir i a) a = (x i a - c x a) + t := by
      rw [ci]; simp [dir]; ring
    unfold HasLineDerivAt
    simp only [G, G', ρ, line, coord]
    have q0 := qp x
    set p := x i a - c x a
    set q := ‖x i - c x‖ ^ 2
    have h1 : HasDerivAt (fun t : ℝ => q + (2 * p * t + t ^ 2) + d) (2 * p) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * p)).add
        ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add q).add_const d
      refine h.congr_deriv ?_
      simp
    have h3 := h1.inv (by simpa using q0.ne')
    have h4 := ((hasDerivAt_id (0 : ℝ)).const_add p).mul h3
    refine h4.congr_deriv ?_
    simp only [Pi.inv_apply, id, mul_zero, zero_pow two_ne_zero, add_zero]
    field_simp
    ring
  have parts a : ∫ x, G a x * g' a x = -∫ x, G' a x * ‖f x‖ ^ 2 := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := dir i a)
      (B := ContinuousLinearMap.mul ℝ ℝ) (I1 a) (I2 a) (I3 a)
      (fun x _ => field a x) (fun x _ => ?_)
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.norm_sq).hasLineDerivAt (dir i a)
    convert h using 1
    simp [g']
  have Iw : Integrable fun x => ‖f x‖ ^ 2 * ρ x :=
    (gc.mul wi).integrable_of_hasCompactSupport gs.mul_right
  have sc (x : Fin N → E3) : ∑ a : Fin 3, (x i a - c x a) ^ 2 = ‖x i - c x‖ ^ 2 :=
    sum_coord i c x
  have qρ x : ‖x i - c x‖ ^ 2 * ρ x ^ 2 ≤ ρ x := by
    have : ‖x i - c x‖ ^ 2 * ρ x ≤ 1 := by
      simp only [ρ]
      rw [← div_eq_mul_inv, div_le_one (qp x)]
      linarith
    nlinarith [ρp x]
  have main : ∫ x, ‖f x‖ ^ 2 * ρ x ≤
      1 / 2 * (∫ x, ‖f x‖ ^ 2 * ρ x) + 2 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
    calc ∫ x, ‖f x‖ ^ 2 * ρ x ≤ ∫ x, ∑ a : Fin 3, G' a x * ‖f x‖ ^ 2 := by
          refine integral_mono Iw (integrable_finsetSum _ fun a _ => I1 a) fun x => ?_
          have key : ρ x ≤ ∑ a : Fin 3, G' a x := by
            simp only [G', Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sc]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have := qρ x
            linarith
          dsimp only
          rw [← Finset.sum_mul]
          linarith [mul_le_mul_of_nonneg_right key (sq_nonneg ‖f x‖)]
      _ = ∫ x, ∑ a : Fin 3, -(G a x * g' a x) := by
          rw [integral_finsetSum _ fun a _ => I1 a, integral_finsetSum _ fun a _ => I2n a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_neg, parts a, neg_neg]
      _ ≤ ∫ x, (1 / 2 * (‖f x‖ ^ 2 * ρ x) + 2 * ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) := by
          refine integral_mono (integrable_finsetSum _ fun a _ => I2n a)
            ((Iw.const_mul _).add ((int_grad hf hc i).const_mul 2)) fun x => ?_
          have each (a : Fin 3) : -(G a x * g' a x) ≤
              1 / 2 * ‖f x‖ ^ 2 * G a x ^ 2 + 2 * ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
            have cs := abs_real_inner_le_norm (f x) (fderiv ℝ f x (dir i a))
            set A := ‖f x‖
            set B := ‖fderiv ℝ f x (dir i a)‖
            have h1 : -(G a x * g' a x) ≤ 2 * (|G a x| * (A * B)) := by
              calc _ ≤ |G a x * g' a x| := neg_le_abs _
                _ = 2 * (|G a x| * |inner ℝ (f x) (fderiv ℝ f x (dir i a))|) := by
                  simp only [g', abs_mul, abs_two]; ring
                _ ≤ _ := by gcongr
            rw [← sq_abs (G a x)]
            nlinarith [sq_nonneg (|G a x| * A - 2 * B)]
          have total : ∑ a : Fin 3, G a x ^ 2 ≤ ρ x := by
            simp only [G, mul_pow, ← Finset.sum_mul, sc]
            exact qρ x
          calc _ ≤ ∑ a : Fin 3, (1 / 2 * ‖f x‖ ^ 2 * G a x ^ 2 + 2 * ‖fderiv ℝ f x (dir i a)‖ ^ 2) :=
                Finset.sum_le_sum fun a _ => each a
            _ = 1 / 2 * ‖f x‖ ^ 2 * (∑ a : Fin 3, G a x ^ 2) +
                2 * ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left total (show 0 ≤ 1 / 2 * ‖f x‖ ^ 2 by positivity)
              linarith
      _ = _ := by
          rw [integral_add (Iw.const_mul _) ((int_grad hf hc i).const_mul 2), integral_const_mul,
            integral_const_mul]
  change ∫ x, ‖f x‖ ^ 2 * ρ x ≤ _
  linarith

/-- Hardy's inequality. -/
lemma hardy (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) :
    (Integrable fun x => ‖f x‖ ^ 2 / dist (x i) (c x) ^ 2) ∧
    ∫ x, ‖f x‖ ^ 2 / dist (x i) (c x) ^ 2 ≤ 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
  set K := 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dp n : 0 < d n := by positivity
  let F (n : ℕ) (x : Fin N → E3) : ℝ := ‖f x‖ ^ 2 * (‖x i - c x‖ ^ 2 + d n)⁻¹
  let L (x : Fin N → E3) : ℝ := ‖f x‖ ^ 2 / dist (x i) (c x) ^ 2
  have qp n (x : Fin N → E3) : 0 < ‖x i - c x‖ ^ 2 + d n := by have := dp n; positivity
  have Fn n x : 0 ≤ F n x := by
    have := qp n x
    positivity
  have Ln x : 0 ≤ L x := by positivity
  have Fc n : Continuous (F n) := (hf.continuous.norm.pow 2).mul
    (Continuous.inv₀ (by fun_prop) fun x => (qp n x).ne')
  have Fi n : Integrable (F n) := (Fc n).integrable_of_hasCompactSupport
    (hc.mono fun x hx h => hx (by simp [F, h]))
  have K0 : 0 ≤ K := (integral_nonneg (Fn 0)).trans (hardy_regular hf hc i c cc ci (dp 0))
  have Lm : Measurable L := by
    have h1 : Measurable fun x => ‖f x‖ ^ 2 := (hf.continuous.norm.pow 2).measurable
    have h2 : Measurable fun x : Fin N → E3 => dist (x i) (c x) ^ 2 :=
      (((continuous_apply i).dist cc).pow 2).measurable
    exact h1.div h2
  have bound : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : dist (x i) (c x) = 0
          · simp [L, h0]
          · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
            have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => ‖x i - c x‖ ^ 2 + d n) atTop (𝓝 (dist (x i) (c x) ^ 2)) := by
              have h3 := h1.const_add (‖x i - c x‖ ^ 2)
              rw [add_zero, ← dist_eq_norm] at h3
              exact h3
            exact (h2.inv₀ (pow_ne_zero 2 h0)).const_mul _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le fun n => (Fc n).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal K) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (Fi n) (Eventually.of_forall (Fn n))]
          exact ENNReal.ofReal_le_ofReal (hardy_regular hf hc i c cc ci (dp n))
      _ = _ := liminf_const _
  have Li : Integrable L := ⟨Lm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall Ln)).mpr
      (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Li, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal Li (Eventually.of_forall Ln)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff K0).mp bound

end Hardy

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [Fintype ι]
open scoped RealInnerProductSpace

def sqI {α : Type} [MeasureSpace α] (u : α → ℝ) := ∫ x, u x ^ 2
def dirSum {α : Type} [MeasureSpace α] (g : ι → α → ℝ) := ∑ i, sqI (g i)
def massJ (x : Jet E ι) := ‖x none‖^2
def gradJ (x : Jet E ι) := ∑ i : ι, ‖x (some i)‖^2

lemma gradJ_cont : Continuous (gradJ (E := E) (ι := ι)) :=
  continuous_finsetSum _ fun i _ => ((PiLp.continuous_apply 2 _ (some i)).norm.pow 2)

lemma massJ_cont : Continuous (massJ (E := E) (ι := ι)) :=
  (PiLp.continuous_apply 2 _ none).norm.pow 2

lemma sqI_ip {α : Type} [MeasureSpace α] (f : α → ℝ) : sqI f = ip f f := by
  simp [ip,sqI,pow_two]
lemma sqI_nonneg {α : Type} [MeasureSpace α] (f : α → ℝ) : 0 ≤ sqI f :=
  integral_nonneg fun _ => sq_nonneg _
lemma dirSum_nonneg {α : Type} [MeasureSpace α] (g : ι → α → ℝ) :
    0 ≤ dirSum g := Finset.sum_nonneg fun _ _ => sqI_nonneg _

lemma ltwo_sq {α : Type} [MeasureSpace α] {u : α → ℝ} (h : MemLp u 2) :
    ‖ltwo u‖^2 = sqI u := by
  rw [← real_inner_self_eq_norm_sq, ip_two h h, sqI_ip]

lemma RH.gradJ {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    LiebHK.gradJ (jet u g) = dirSum g :=
  Finset.sum_congr rfl (fun i _ => ltwo_sq (h.2.1 i))

lemma RH.massJ {d : ι → E} {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    LiebHK.massJ (jet u g) = sqI u := ltwo_sq h.1

def dirI (i : Fin N) (g : RG N) := ∑ a, sqI (g (i,a))

lemma dirI_nonneg (i : Fin N) (g : RG N) : 0 ≤ dirI i g :=
  Finset.sum_nonneg fun _ _ => sqI_nonneg _

lemma total_per (g : RG N) : dirSum g = ∑ i, dirI i g := Fintype.sum_prod_type _

lemma dirI_le (i : Fin N) (g : RG N) : dirI i g ≤ dirSum g := by
  rw [total_per]; exact Finset.single_le_sum (fun j _ => dirI_nonneg j g) (Finset.mem_univ i)

lemma hardy_rh {u : RF N} {g : RG N} (h : RW u g) (i : Fin N) (c : Conf N → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) :
    Integrable (fun X => u X ^ 2 / dist (X i) (c X) ^ 2) ∧
    (∫ X, u X ^ 2 / dist (X i) (c X) ^ 2) ≤ 4 * dirI i g := by
  let S := fun x : Jet (Conf N) (Idx N) => 4 * ∑ a : Fin 3, ‖x (some (i,a))‖^2
  have hs : Continuous S := continuous_const.mul (continuous_finsetSum _ fun a _ =>
    (PiLp.continuous_apply 2 _ (some (i,a))).norm.pow 2)
  have he {w : RF N} {j : RG N} (hw : RW w j) : S (jet w j) = 4 * dirI i j :=
    congrArg ((4:ℝ) * ·) (Finset.sum_congr rfl fun a _ => ltwo_sq (hw.2.1 (i,a)))
  rw [← he h]
  apply h.extend (G := fun X r => r^2/dist (X i) (c X)^2) (fun x => by fun_prop) hs
  intro f hf
  have hd : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hh := Hardy.hardy hd hf.2 i c cc ci
  simp only [Real.norm_eq_abs,sq_abs] at hh
  refine ⟨hh.1,fun x => by positivity,?_⟩
  rw [tjet,he (test_rh (axes N) hf)]
  have hm (a : Fin 3) : Integrable (fun x => (fderiv ℝ f x (dir i a)) ^ 2) :=
    (dr_mem hd hf.2 (dir i a)).integrable_sq
  rw [integral_finsetSum _ (fun a _ => hm a)] at hh
  exact hh.2

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def inverseD (i : Fin N) (c : Conf N → E3) (X : Conf N) := 1/dist (X i) (c X)
def pair (i j : Fin N) : RF N := inverseD i (fun X => X j)

lemma inverseD_bound {u : RF N} {g : RG N} (h : RW u g) (i : Fin N) (c : Conf N → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) :
    MemLp (fun X => inverseD i c X * u X) 2 ∧
      sqI (fun X => inverseD i c X * u X) ≤ 4 * dirI i g := by
  have ht := hardy_rh h i c cc ci
  have hm : Measurable (inverseD i c) := measurable_const.div
    ((continuous_apply i).dist cc).measurable
  have he (X : Conf N) : (inverseD i c X * u X)^2 = u X^2 / dist (X i) (c X)^2 := by
    simp [inverseD,div_eq_mul_inv,mul_pow,inv_pow,mul_comm]
  erw [memLp_two_iff_integrable_sq (hm.aestronglyMeasurable.mul h.1.1)]
  change Integrable (fun X => (inverseD i c X * u X)^2) ∧
    (∫ X, (inverseD i c X * u X)^2) ≤ _
  simp only [he]
  exact ht

lemma pair_bound {u : RF N} {g : RG N} (h : RW u g) (i j : Fin N) :
    MemLp (fun X => pair i j X * u X) 2 ∧
      sqI (fun X => pair i j X * u X) ≤ 4 * dirI i g := by
  by_cases he : j = i
  · subst j
    simp [pair,inverseD,sqI,show 0 ≤ 4*dirI i g from mul_nonneg (by norm_num) (dirI_nonneg _ _)]
  exact inverseD_bound h i (fun X => X j) (continuous_apply j)
    (fun x a t => by simp [dir, Pi.single_eq_of_ne he])

lemma pairV_mem {u : RF N} {g : RG N} (h : RW u g) :
    MemLp (fun X => pairV X * u X) 2 := by
  simp only [pairV,Finset.sum_mul]
  refine memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => ?_))
  by_cases he : i < j
  · simp only [if_pos he]; exact (pair_bound h i j).1
  · simp [he]

lemma pairV_int {u : RF N} {g : RG N} (h : RW u g) :
    Integrable (fun X => pairV X * u X ^ 2) := by
  simpa only [pow_two,mul_assoc] using imul (pairV_mem h) h.1

lemma nonneg_pairV (X : Conf N) : 0 ≤ pairV X := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split <;> positivity

lemma complex_int {p : RF N} {u : Wave N} {g : Field N} (h : Weak u g)
    (hp : ∀ (w : RF N) (j : RG N), RW w j → Integrable (fun X => p X * w X ^ 2)) :
    Integrable (fun X => p X * ‖u X‖ ^ 2) := by
  apply ((hp _ _ h.real).add (hp _ _ (h.part Complex.I))).congr
  filter_upwards with X
  simp [part, dotC, Complex.sq_norm, Complex.normSq_apply]; ring

theorem CoulOK_of_h1 {ψ : State N} (h : H1 ψ) : CoulOK ψ := by
  obtain ⟨g,hg⟩ := existsG h
  exact fun s => complex_int (hg s) (fun _ _ hw => pairV_int hw)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {p q r : ℝ≥0∞}

def pn {F : Type} [NormedAddCommGroup F] (p : ℝ≥0∞) (f : α → F)
    (μ : Measure α := by volume_tac) : ℝ := (eLpNorm f p μ).toReal

lemma pn_nonneg {F : Type} [NormedAddCommGroup F] (f : α → F) :
    0 ≤ pn p f μ := ENNReal.toReal_nonneg

lemma pn_one {F : Type} [NormedAddCommGroup F] {f : α → F} (hf : Integrable f μ) :
    pn 1 f μ = ∫ x, ‖f x‖ ∂μ := by
  rw [pn,eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm hf,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]

lemma pn_one' {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    pn 1 f μ = ∫ x, f x ∂μ := by
  rw [pn_one hf]
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _)]

lemma pn_abs (p : ℝ≥0∞) (f : α → ℝ) (μ : Measure α) :
    pn p (fun x => |f x|) μ = pn p f μ := by
  simp only [← Real.norm_eq_abs,pn,eLpNorm_norm]

lemma pn_pow {F : Type} [NormedAddCommGroup F] {k : ℕ} (hk : 0 < k)
    (f : α → F) (h : p * k = q) :
    pn p (fun x => ‖f x‖ ^ k) μ = pn q f μ ^ k := by
  have h1 := eLpNorm_norm_rpow (p := p) (μ := μ) f (show 0 < (k:ℝ) by exact_mod_cast hk)
  simp only [ENNReal.ofReal_natCast,h,Real.rpow_natCast,ENNReal.rpow_natCast] at h1
  rw [pn,pn,h1,ENNReal.toReal_pow]

lemma pn_sq3 (f : α → ℝ) (μ : Measure α) :
    pn 3 (fun x => f x ^ 2) μ = pn 6 f μ ^ 2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (pn_pow (p := 3) (q := 6) (μ := μ) (k := 2) (by decide) f (by norm_num))

lemma pn_sq {F : Type} [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 μ) :
    pn 2 f μ ^ 2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← pn_pow (p := 1) (k := 2) (by decide) f (by norm_num)]
  exact pn_one' ((memLp_two_iff_integrable_sq_norm hf.1).1 hf) (fun x => sq_nonneg _)

lemma pn_two {f : α → ℝ} (hf : MemLp f 2 μ) : pn 2 f μ^2 = ∫ x, f x^2 ∂μ := by
  simp only [pn_sq hf,Real.norm_eq_abs,sq_abs]

lemma pn_mul [p.HolderTriple q r] {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    pn r (fun x => f x * g x) μ ≤ pn p f μ * pn q g μ := by
  rw [pn,pn,pn,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) (f := g) (φ := f) hg.1 hf.1)

lemma holder3 : (3/2 : ℝ≥0∞).HolderTriple 3 1 := by
  have hp : (3/2 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

lemma holder6 : (6 : ℝ≥0∞).HolderTriple 6 3 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

lemma mem_sq3 {f : α → ℝ} (hf : MemLp f 6 μ) : MemLp (fun x => f x ^ 2) 3 μ := by
  letI := holder6
  simpa only [sq] using (hf.mul' hf : MemLp (fun x => f x * f x) 3 μ)

lemma bound_mul [p.HolderTriple q 1] {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, |f x * g x| ∂μ) ≤ pn p f μ * pn q g μ := by
  have hi : Integrable (fun x => f x * g x) μ := memLp_one_iff_integrable.mp (hg.mul' hf)
  exact ⟨hi,by simpa only [pn_one hi,Real.norm_eq_abs] using (pn_mul (r := 1) hf hg)⟩

lemma pot_split {v : E3 → ℝ} (hv : LiebClass v) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b : E3 → ℝ, v = a+b ∧ MemLp a (3/2) ∧ MemLp b ⊤ ∧ pn (3/2) a ≤ δ := by
  obtain ⟨v₁,v₂,h₁,h₂,rfl⟩ := hv
  obtain ⟨f,hf,hb,hc,hm⟩ := h₁.exists_hasCompactSupport_eLpNorm_sub_le
    (by finiteness) (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨v₁-f, f+v₂, by abel,h₁.sub hm,(hc.memLp_of_hasCompactSupport hf).add h₂,?_⟩
  simpa [pn,ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

lemma bound_lieb {v : E3 → ℝ} (hv : LiebClass v) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E3 → ℝ, MemLp f 2 → MemLp f 6 →
      Integrable (fun x => v x * f x ^ 2) ∧
      (∫ x, |v x| * f x ^ 2) ≤ δ * pn 6 f ^ 2 + C * sqI f := by
  obtain ⟨a,b,rfl,ha,hb,hs⟩ := pot_split hv hd
  refine ⟨pn ⊤ b,pn_nonneg _,?_⟩
  intro f hf hf'
  letI := holder3
  obtain ⟨ia,ba⟩ := bound_mul ha (mem_sq3 hf')
  have hi := hf.integrable_sq
  obtain ⟨ib,bb⟩ := bound_mul hb (memLp_one_iff_integrable.mpr hi)
  have iv : Integrable (fun x => (a+b) x * f x ^ 2) := by
    simpa only [Pi.add_apply,add_mul] using! ia.add ib
  refine ⟨iv,?_⟩
  rw [pn_sq3] at ba
  rw [pn_one' hi (fun _ => sq_nonneg _)] at bb
  have he (x : E3) : |(a+b) x| * f x ^ 2 = |(a+b) x * f x ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (f x))]
  simp_rw [he]
  calc
    _ ≤ ∫ x, |a x * f x ^ 2| + |b x * f x ^ 2| := by
      apply integral_mono iv.abs (ia.abs.add ib.abs)
      intro x
      simp only [Pi.abs_apply,Pi.add_apply,add_mul]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [integral_add ia.abs ib.abs]
      exact add_le_add (ba.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))) bb

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma E3_norm (F : E3 →L[ℝ] ℝ) : ‖F‖^2 = ∑ a, F (axis a)^2 := by
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℝ E3).surjective F
  simp only [LinearIsometryEquiv.norm_map,axis,InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs]

def Sob : ℝ := ((eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2 : ℝ≥0) : ℝ)^2 + 1

lemma sob_pos : 0 < Sob := by unfold Sob; positivity

lemma sob_raw {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    pn 6 f ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2 : ℝ) * pn 2 (fderiv ℝ f) := by
  have hm : MemLp (fderiv ℝ f) 2 :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hf hc (p := 2) (p' := 6)
    (by norm_num) (by simp [E3]) (by norm_num [E3])
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at h
  let c := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2
  have ht : pn 6 f ≤ (c : ℝ) * pn 2 (fderiv ℝ f) := by
    have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c))
      hm.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at ha
    exact ha
  exact ht

lemma sob_grad {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    pn 2 (fderiv ℝ f)^2 = dirSum (fun i => dr (axis i) f) := by
  have hm : MemLp (fderiv ℝ f) 2 :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  rw [pn_sq hm]
  simp_rw [E3_norm]
  have hi (a : Fin 3) : Integrable (fun x => (fderiv ℝ f x (axis a))^2) :=
    (dr_mem hf hc (axis a)).integrable_sq
  exact integral_finsetSum _ (fun a _ => hi a)

lemma sob_power {s c t : ℝ} (hs : 0 ≤ s) (h : s ≤ c*t) :
    s^2 ≤ (c^2+1)*t^2 := by
  have ht := pow_le_pow_left₀ hs h 2
  rw [mul_pow] at ht; nlinarith

lemma sobolev_smooth {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    pn 6 f ^ 2 ≤ Sob * dirSum (fun i => dr (axis i) f) := by
  rw [← sob_grad hf hc]
  exact sob_power (pn_nonneg (p:=6) (μ:=volume) f) (sob_raw hf hc)

lemma smooth_form {v : E3 → ℝ} (hv : LiebClass v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun x => v x * f x ^ 2) ∧
      (∫ x, |v x| * f x ^ 2) ≤ ε * dirSum (fun i => dr (axis i) f) + C * sqI f := by
  obtain ⟨C,hC,h⟩ := bound_lieb hv (div_pos he sob_pos)
  refine ⟨C,hC,?_⟩
  intro f hf hc
  obtain ⟨hi,hb⟩ := h f (hf.continuous.memLp_of_hasCompactSupport hc)
    (hf.continuous.memLp_of_hasCompactSupport hc)
  refine ⟨hi,hb.trans (add_le_add_left ?_ _)⟩
  have hx := mul_le_mul_of_nonneg_left (sobolev_smooth hf hc) (div_pos he sob_pos).le
  rwa [← mul_assoc,div_mul_cancel₀ _ sob_pos.ne'] at hx

lemma mem_six {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 6 μ ↔ Integrable (fun x => ‖f x‖ ^ 6) μ := by
  rw [← memLp_norm_rpow_iff (p := 6) hf (q := 6) (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num),memLp_one_iff_integrable]
  norm_num

lemma pn_six {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f 6 μ) : (pn 6 f μ ^ 2)^3 = ∫ x, ‖f x‖^6 ∂μ := by
  rw [← pow_mul,show 2*3 = 6 by decide, ← pn_pow (p := 1) (k := 6) (by decide) f (by norm_num)]
  exact pn_one' ((mem_six h.1).mp h) (fun x => by positivity)

lemma sobolev {u : E3 → ℝ} {g : Fin 3 → E3 → ℝ} (h : RH axis u g) :
    MemLp u 6 ∧ pn 6 u ^ 2 ≤ Sob * dirSum g := by
  have hS : Continuous (fun x : Jet E3 (Fin 3) => (Sob * gradJ x)^3) :=
    (continuous_const.mul gradJ_cont).pow _
  have hb := h.extend (G := fun _ x => ‖x‖^6) (fun _ => by fun_prop) hS fun f hf => by
    have hm : MemLp f 6 := hf.1.continuous.memLp_of_hasCompactSupport hf.2
    refine ⟨(mem_six hm.1).mp hm, fun _ => by positivity, ?_⟩
    rw [← pn_six hm,tjet,(test_rh axis hf).gradJ]
    exact pow_le_pow_left₀ (sq_nonneg _) (sobolev_smooth (hf.1.of_le (by simp)) hf.2) 3
  have hm := (mem_six h.1.1).mpr hb.1
  refine ⟨hm,?_⟩
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg sob_pos.le (dirSum_nonneg _))
    (show (3:ℕ) ≠ 0 by decide)).mp
  rw [pn_six hm,← h.gradJ]
  exact hb.2

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {A B C : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
  [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]

def sectionF (T : A × B ≃ᵐ C) (f : C → ℝ) (x : A) := fun y : B => f (T (x,y))

lemma mp_int {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {f : C → ℝ} (h : Integrable f) :
    Integrable (fun p => f (T p)) (volume.prod volume) :=
  hT.integrable_comp_of_integrable h

lemma mp_mem {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {f : C → ℝ} (h : MemLp f 2) :
    ∀ᵐ x, MemLp (sectionF T f x) 2 := by
  have hm : AEStronglyMeasurable (fun p => f (T p)) (volume.prod volume) :=
    (h.comp_measurePreserving hT).1
  filter_upwards [hm.prodMk_left,(mp_int hT h.integrable_sq).prod_right_ae] with x hx hw
  exact (memLp_two_iff_integrable_sq hx).mpr hw

lemma mp_sqI {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {f : C → ℝ} (h : MemLp f 2) :
    Integrable (fun x => sqI (sectionF T f x)) ∧
      (∫ x, sqI (sectionF T f x)) = sqI f := by
  have hi := mp_int hT h.integrable_sq
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans
    (hT.integral_comp' (fun y => f y^2))⟩

lemma ltwo_diff {f g : C → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    sqI (f-g) = ‖ltwo f - ltwo g‖^2 := by
  have e : ltwo (f-g) = ltwo f - ltwo g := by
    simp only [ltwo,dif_pos hf,dif_pos hg,dif_pos (hf.sub hg)]
    exact hf.toLp_sub hg
  rw [← ltwo_sq (hf.sub hg),e]

lemma ae_subseq_zero {F : ℕ → A → ℝ} (hi : ∀ k, Integrable (F k))
    (hn : ∀ k, ∀ x, 0 ≤ F k x) (ht : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x, Tendsto (fun k => F (n k) x) atTop (𝓝 0) := by
  have hz : Tendsto (fun k => eLpNorm (F k - 0) 1 volume) atTop (𝓝 0) := by
    have he (k : ℕ) : eLpNorm (F k - 0) 1 volume = ENNReal.ofReal (∫ x, F k x) := by
      rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hi k)]
      simp only [Real.norm_eq_abs,abs_of_nonneg (hn k _)]
    simp_rw [he]; simpa using ENNReal.tendsto_ofReal ht
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => (hi k).1)
    aestronglyMeasurable_zero hz).exists_seq_tendsto_ae

lemma mp_subseq {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {u : ℕ → C → ℝ} {v : C → ℝ}
    (hu : ∀ k, MemLp (u k) 2) (hv : MemLp v 2)
    (ht : Tendsto (fun k => ltwo (u k)) atTop (𝓝 (ltwo v))) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x,
      Tendsto (fun k => ltwo (sectionF T (u (n k)) x)) atTop (𝓝 (ltwo (sectionF T v x))) := by
  have hm (k : ℕ) := mp_sqI hT ((hu k).sub hv)
  have hs : Tendsto (fun k => ∫ x, sqI (sectionF T (u k-v) x)) atTop (𝓝 0) := by
    simp_rw [fun k => (hm k).2,fun k => ltwo_diff (hu k) hv]
    simpa using (ht.sub (tendsto_const_nhds (x := ltwo v))).norm.pow 2
  obtain ⟨n,hn,ha⟩ := ae_subseq_zero (fun k => (hm k).1) (fun k _ => sqI_nonneg _) hs
  refine ⟨n,hn,?_⟩
  filter_upwards [ha,ae_all_iff.mpr (fun k => mp_mem hT (hu k)),mp_mem hT hv] with x hx h1 h2
  change Tendsto (fun k => sqI (sectionF T (u (n k)) x - sectionF T v x)) _ _ at hx
  simp_rw [fun k => ltwo_diff (h1 k) h2] at hx
  have hlim := hx.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {A B C ι κ : Type} [MeasureSpace A] [SigmaFinite (volume : Measure A)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [BorelSpace B] [FiniteDimensional ℝ B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
  [BorelSpace C] [FiniteDimensional ℝ C] [Measure.IsAddHaarMeasure (volume : Measure C)]
  [Fintype ι] [Fintype κ]
open scoped RealInnerProductSpace

lemma tendsto_ip {u : ℕ → C → ℝ} {v f : C → ℝ}
    (hu : ∀ k, MemLp (u k) 2) (hv : MemLp v 2) (hf : MemLp f 2)
    (ht : Tendsto (fun k => ltwo (u k)) atTop (𝓝 (ltwo v))) :
    Tendsto (fun k => ip (u k) f) atTop (𝓝 (ip v f)) := by
  simp_rw [← ip_two hv hf, fun k => (ip_two (hu k) hf).symm]
  exact ht.inner tendsto_const_nhds

lemma rh_slice {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {d : ι → C} (e : κ → B) (j : κ → ι)
    (hd : ∀ f ∈ test C, ∀ x, RH e (sectionF T f x)
      (fun i => sectionF T (dr (d (j i)) f) x))
    {u : C → ℝ} {g : ι → C → ℝ} (h : RH d u g) :
    ∀ᵐ x, RH e (sectionF T u x) (fun i => sectionF T (g (j i)) x) := by
  obtain ⟨f,hf,ht⟩ := h.approx
  have hproj (i : Option ι) :=
    ((PiLp.continuous_apply 2 (fun _ : Option ι => LTwo C) i).tendsto _).comp ht
  obtain ⟨n,hn,ha⟩ := mp_subseq hT (fun k => (test_rh d (hf k)).1) h.1 (hproj none)
  have hl (i : κ) : ∀ᵐ x, ∀ φ : B → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ip (sectionF T u x) (dr (e i) φ) = -ip (sectionF T (g (j i)) x) φ := by
    obtain ⟨m,hm,hb⟩ := mp_subseq hT
      (fun k => (test_rh d (hf (n k))).2.1 (j i)) (h.2.1 (j i))
      ((hproj (some (j i))).comp hn.tendsto_atTop)
    filter_upwards [ha,hb,mp_mem hT h.1,mp_mem hT (h.2.1 (j i))] with x hx hy hu hg
    intro φ hφ hc
    have hr (k : ℕ) := hd _ (hf (n (m k))) x
    have hx' := tendsto_ip (fun k => (hr k).1) hu (dr_mem hφ hc (e i)) (hx.comp hm.tendsto_atTop)
    have hy' := tendsto_ip (fun k => (hr k).2.1 i) hg
      (hφ.continuous.memLp_of_hasCompactSupport hc) hy
    exact tendsto_nhds_unique (hx'.congr' (Eventually.of_forall fun k =>
      (hr k).2.2 _ hφ hc i)) hy'.neg
  filter_upwards [mp_mem hT h.1,ae_all_iff.mpr (fun i => mp_mem hT (h.2.1 (j i))),
    ae_all_iff.mpr hl] with x hx hy hz
  exact ⟨hx,hy,fun φ hp hc i => hz i φ hp hc⟩

lemma rh_affine {d : ι → C} (e : κ → B) (j : κ → ι)
    {f : C → ℝ} (hf : f ∈ test C) (R : B → C) (L : B →L[ℝ] C)
    (ha : ∀ y, R y = L y + R 0) (hv : ∀ i, L (e i) = d (j i))
    (p : C → B) (hp : Continuous p) (hr : ∀ y, p (R y) = y) :
    RH e (f ∘ R) (fun i => dr (d (j i)) f ∘ R) := by
  have hR : R = (fun y => L y + R 0) := funext ha
  have h1 : ContDiff ℝ 1 R := by
    conv => arg 3; rw [hR]
    exact L.contDiff.add contDiff_const
  have h2 : ∀ y, HasFDerivAt R L y := by
    intro y
    rw [hR]
    exact L.hasFDerivAt.add_const _
  have h3 : HasCompactSupport (f ∘ R) := by
    apply HasCompactSupport.of_support_subset_isCompact ((show IsCompact (tsupport f) from hf.2).image hp)
    exact fun y hy => ⟨R y,subset_closure hy,hr y⟩
  have he : (fun i => dr (d (j i)) f ∘ R) = fun i => dr (e i) (f ∘ R) := by
    funext i y
    simp only [Function.comp_apply,dr,((hf.1.differentiable (by simp) (R y)).hasFDerivAt.comp y
      (h2 y)).fderiv,ContinuousLinearMap.comp_apply,hv]
  rw [he]
  exact rh_smooth e ((hf.1.of_le (by simp)).comp h1) h3

def weave (i : Fin (n+1)) : Conf n × E3 ≃ᵐ Conf (n+1) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => E3) i).symm

lemma weave_mp (i : Fin (n+1)) : MeasurePreserving (weave i) volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm _).comp
    Measure.measurePreserving_swap

@[simp] lemma weave_same (i : Fin (n+1)) (Y : Conf n) (x : E3) : weave i (Y,x) i = x :=
  Fin.insertNth_apply_same (α := fun _ => E3) i x Y

@[simp] lemma weave_other (i : Fin (n+1)) (Y : Conf n) (x : E3) (j : Fin n) :
    weave i (Y,x) (i.succAbove j) = Y j :=
  Fin.insertNth_apply_succAbove (α := fun _ => E3) i x Y j

lemma rw_fiber {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) (i : Fin (n+1)) :
    ∀ᵐ Y : Conf n, RH axis (sectionF (weave i) u Y) (fun a => sectionF (weave i) (g (i,a)) Y) := by
  refine rh_slice (weave_mp i) axis (fun a => (i,a)) ?_ h
  intro f hf Y
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i
  refine rh_affine (d := axes _) axis (fun a => (i,a)) hf (fun x => weave i (Y,x)) L ?_
    (fun _ => rfl) (fun X => X i) (continuous_apply i) (weave_same i Y)
  intro x
  change weave i (Y,x) = (Pi.single i x : Conf (n+1)) + weave i (Y,0)
  funext k
  by_cases he : k = i
  · simp [he]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp only [Pi.add_apply, weave_other, Pi.single_eq_of_ne he,zero_add]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def tail (n : ℕ) : Conf (n+1) →L[ℝ] Conf n :=
  ContinuousLinearMap.pi (fun i : Fin n => ContinuousLinearMap.proj (R:=ℝ)
    (φ := fun _ : Fin (n+1) => E3) i.succ)

def headX (n : ℕ) : Conf (n+1) →L[ℝ] E3 :=
  ContinuousLinearMap.proj (R:=ℝ) (φ := fun _ : Fin (n+1) => E3) 0

@[simp] lemma tail_apply (X : Conf (n+1)) (i : Fin n) : tail n X i = X i.succ := rfl
@[simp] lemma headX_apply (X : Conf (n+1)) : headX n X = X 0 := rfl

@[simp] lemma tail_ins (x : E3) (Y : Conf n) : tail n (ins x Y) = Y := by
  funext i; simp

lemma ins_eta (X : Conf (n+1)) : ins (X 0) (tail n X) = X := by
  funext i; cases i using Fin.cases <;> simp

@[simp] lemma ins_zero : ins (0 : E3) (0 : Conf n) = 0 := by
  funext i; cases i using Fin.cases <;> simp

def pad (n : ℕ) : Conf n →L[ℝ] Conf (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := ins 0
    map_add' := by
      intro a b
      funext i; cases i using Fin.cases <;> simp
    map_smul' := by
      intro a b
      funext i; cases i using Fin.cases <;> simp }

lemma pad_dir (j : Idx n) : pad n (axes n j) = axes (n+1) (j.1.succ,j.2) := by
  change ins 0 (dir j.1 j.2) = dir j.1.succ j.2
  funext i
  cases i using Fin.cases with
  | zero => simp [dir]
  | succ i =>
    by_cases he : i = j.1
    · simp [he,dir]
    · simp [dir, Pi.single_eq_of_ne he,Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne he)]

def ix (n : ℕ) (a : Fin 3) : Idx (n+1) := (0,a)
def iy {n : ℕ} (i : Idx n) : Idx (n+1) := (i.1.succ,i.2)
def xF (u : RF (n+1)) (Y : Conf n) (x : E3) := u (ins x Y)
def yF (u : RF (n+1)) (x : E3) (Y : Conf n) := u (ins x Y)
def xG (g : RG (n+1)) (Y : Conf n) (a : Fin 3) := xF (g (ix n a)) Y
def yG (g : RG (n+1)) (x : E3) (i : Idx n) := yF (g (iy i)) x

lemma rw_x {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) :
    ∀ᵐ Y, RH axis (xF u Y) (xG g Y) := by
  have he (f : RF (n+1)) (Y : Conf n) : sectionF (weave 0) f Y = xF f Y := by
    funext x
    exact congrArg f (splitE_apply (x,Y))
  have h1 (Y : Conf n) : (fun a => sectionF (weave 0) (g (0,a)) Y) = xG g Y :=
    funext fun a => he (g (0,a)) Y
  have hh := rw_fiber h 0
  simp only [h1,he] at hh
  exact hh

lemma rw_y {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) :
    ∀ᵐ x, RW (yF u x) (yG g x) := by
  have he (f : RF (n+1)) (x : E3) : sectionF (splitE n) f x = yF f x := by
    funext Y; exact congrArg f (splitE_apply (x,Y))
  have hh : ∀ᵐ x, RW (sectionF (splitE n) u x)
      (fun i => sectionF (splitE n) (g (iy i)) x) := by
    refine rh_slice splitE_mp (axes n) iy ?_ h
    intro f hf x
    simp_rw [he]
    refine rh_affine (d := axes (n+1)) (axes n) iy hf (ins x) (pad n) ?_ pad_dir
      (tail n) (tail n).continuous (tail_ins x)
    intro Y
    change ins x Y = ins 0 Y + ins x 0
    funext i; cases i using Fin.cases <;> simp
  simp_rw [he] at hh
  exact hh

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {A B C : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
  [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]

lemma mp_bound {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {f : C → ℝ} (hm : AEStronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    {u : A → ℝ} (hu : Integrable u)
    (ha : ∀ᵐ x, Integrable (sectionF T f x) ∧ (∫ y, sectionF T f x y) ≤ u x) :
    Integrable f ∧ (∫ z, f z) ≤ ∫ x, u x := by
  have ht : AEStronglyMeasurable (f ∘ T) (volume.prod volume) :=
    hm.comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  have hi := hu.mono' ht.integral_prod_right' (by
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y => hn _))]
    exact hx.2)
  have hi' : Integrable (f ∘ T) (volume.prod volume) := by
    rw [integrable_prod_iff ht]
    refine ⟨ha.mono (fun x hx => hx.1),?_⟩
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hn _)] using hi
  refine ⟨(hT.integrable_comp hm).mp hi',?_⟩
  rw [← hT.integral_comp' f]
  change (∫ z, (f ∘ T) z ∂volume.prod volume) ≤ _
  rw [integral_prod _ hi']
  exact integral_mono_ae hi hu (ha.mono fun x hx => hx.2)

lemma mp_dir {ι : Type} [Fintype ι] {T : A × B ≃ᵐ C} (hT : MeasurePreserving T volume volume)
    {g : ι → C → ℝ} (h : ∀ i, MemLp (g i) 2) :
    Integrable (fun x => dirSum (fun i => sectionF T (g i) x)) ∧
    (∫ x, dirSum (fun i => sectionF T (g i) x)) = dirSum g := by
  have hi := fun i => mp_sqI hT (h i)
  unfold dirSum
  refine ⟨integrable_finsetSum _ fun i _ => (hi i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (hi i).1]
  exact Finset.sum_congr rfl fun i _ => (hi i).2

lemma lieb_meas {v : E3 → ℝ} (hv : LiebClass v) : AEStronglyMeasurable v := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hv; exact hf.1.add hg.1

lemma eval_meas {v : E3 → ℝ} (hv : AEStronglyMeasurable v) (i : Fin N) :
    AEStronglyMeasurable (fun X : Conf N => v (X i)) :=
  hv.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin N => (volume : Measure E3)) i)

lemma one_form {v : E3 → ℝ} (hv : LiebClass v) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ), RH axis u g →
      Integrable (fun x => |v x| * u x ^ 2) ∧
      (∫ x, |v x| * u x ^ 2) ≤ δ * dirSum g + C * sqI u := by
  obtain ⟨C,hC,h⟩ := bound_lieb hv (div_pos hd sob_pos)
  refine ⟨C,hC,?_⟩
  intro u g hu
  obtain ⟨hm,hs⟩ := sobolev hu
  obtain ⟨hi,he⟩ := h u hu.1 hm
  have ha : Integrable (fun x => |v x| * u x ^ 2) := by
    simpa only [abs_mul,abs_of_nonneg (sq_nonneg (u _))] using! hi.abs
  refine ⟨ha,he.trans (add_le_add_left ?_ _)⟩
  have hx := mul_le_mul_of_nonneg_left hs (div_pos hd sob_pos).le
  rwa [← mul_assoc, div_mul_cancel₀ _ sob_pos.ne'] at hx

def ExternalEstimate (v : E3 → ℝ) (δ C : ℝ) : Prop :=
  ∀ {k : ℕ} {u : RF k} {g : RG k}, RW u g → ∀ i : Fin k,
    Integrable (fun X => |v (X i)| * u X ^ 2) ∧
    (∫ X, |v (X i)| * u X ^ 2) ≤ δ * dirI i g + C * sqI u

lemma ext_estimate {v : E3 → ℝ} (hv : LiebClass v) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ExternalEstimate v δ C := by
  obtain ⟨C,hC,h⟩ := one_form hv hd
  refine ⟨C,hC,?_⟩
  intro k u g hu i
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let t := weave i
    have ht := weave_mp i
    let F : RF (n+1) := fun X => |v (X i)| * u X ^ 2
    have hm : AEStronglyMeasurable F := (eval_meas (lieb_meas hv) i).norm.mul
      (hu.1.1.pow 2)
    let A := fun Y => dirSum (fun a => sectionF t (g (i,a)) Y)
    let B := fun Y => sqI (sectionF t u Y)
    have ha : Integrable A ∧ (∫ Y, A Y) = dirI i g :=
      mp_dir ht (g := fun a => g (i,a)) (fun a => hu.2.1 (i,a))
    have hb := mp_sqI ht hu.1
    have hx : Integrable F ∧ (∫ X, F X) ≤ (∫ Y, δ * A Y + C * B Y) := by
      refine mp_bound ht hm (fun X => by unfold F; positivity)
        ((ha.1.const_mul δ).add (hb.1.const_mul C)) ?_
      filter_upwards [rw_fiber hu i] with Y hY
      have hh := h _ _ hY
      have he : sectionF t F Y = fun x => |v x| * (sectionF t u Y x)^2 := by
        funext x; simp only [sectionF,t,F,weave_same]
      rw [he]
      exact hh
    unfold B at hx
    rw [integral_add (ha.1.const_mul δ) (hb.1.const_mul C),
      integral_const_mul,integral_const_mul,ha.2,hb.2] at hx
    exact hx

lemma ext_int {v : E3 → ℝ} (hv : LiebClass v) {u : RF N} {g : RG N} (h : RW u g)
    (i : Fin N) : Integrable (fun X => v (X i) * u X ^ 2) := by
  obtain ⟨_,_,hh⟩ := ext_estimate hv one_pos
  apply (hh h i).1.mono' ((eval_meas (lieb_meas hv) i).mul (h.1.1.pow 2))
  filter_upwards with X
  simp [abs_mul]

lemma ext_int_complex {v : E3 → ℝ} (hv : LiebClass v)
    {u : Wave N} {g : Field N} (h : Weak u g) (i : Fin N) :
    Integrable (fun X => v (X i) * ‖u X‖ ^ 2) :=
  complex_int h (fun _ _ hw => ext_int hv hw i)

theorem obs_ok {v : E3 → ℝ} (hv : LiebClass v) {ψ : State N} (h : H1 ψ) : ObsOK v ψ := by
  obtain ⟨g,hg⟩ := existsG h
  exact fun s => ext_int_complex hv (hg s)

theorem finitePot (N : ℕ) {v : E3 → ℝ} (hv : LiebClass v) : FinitePot N v := by
  intro u g h
  unfold diag pot extV
  simp only [add_mul,Finset.sum_mul]
  exact (integrable_finsetSum _ (fun i _ => ext_int_complex hv h i)).add
    (complex_int h (fun _ _ hw => pairV_int hw))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

theorem common_ground {v w : E3 → ℝ} {ψ ψ' : State (n+1)}
    (hv : LiebClass v) (hw : LiebClass w)
    (h : IsGroundState v ψ) (h' : IsGroundState w ψ')
    (hd : density ψ =ᵐ[volume] density ψ') : IsGroundState w ψ :=
  ground_transfer h h' hd (obs_ok hv h.1.1) (obs_ok hv h'.1.1) (obs_ok hw h.1.1)
    (obs_ok hw h'.1.1) (CoulOK_of_h1 h.1.1) (CoulOK_of_h1 h'.1.1)

def Supported (w : E3 → ℝ) (c : ℝ) (u : RF N) :=
  ∀ᵐ X, u X ≠ 0 → extV w X = c

theorem common_component {v w : E3 → ℝ} {ψ ψ' : State (n+1)}
    (hv : LiebClass v) (hw : LiebClass w)
    (h : IsGroundState v ψ) (h' : IsGroundState w ψ')
    (hd : density ψ =ᵐ[volume] density ψ') :
    ∃ u : RF (n+1), ∃ g : RG (n+1), ¬u =ᵐ[volume] 0 ∧ Eqn v (energy v ψ) u g ∧
       Eqn w (energy w ψ) u g ∧ Supported (v-w) (energy v ψ - energy w ψ) u := by
  obtain ⟨s,z,hh⟩ := nonzero_part h.1
  obtain ⟨g,hg⟩ := existsG h.1.1
  have h1 := part_eqn h hg s z (finitePot _ hv)
  have h2 := part_eqn (common_ground hv hw h h' hd) hg s z (finitePot _ hw)
  exact ⟨_,_,hh,h1,h2,diff_on_support h1 h2 (finitePot _ hv) (finitePot _ hw)⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

def H (d : ι → E) : Submodule ℝ (Jet E ι) where
  carrier := {x | ∀ (f : E → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ i,
    ⟪x none, ltwo (dr (d i) f)⟫ = -⟪x (some i),ltwo f⟫}
  zero_mem' := by intro f _ _ i; simp
  add_mem' := by
    intro x y hx hy f hf hc i
    simp only [PiLp.add_apply,inner_add_left,hx _ hf hc i,hy _ hf hc i,neg_add]
  smul_mem' := by
    intro c x hx f hf hc i
    simp only [PiLp.smul_apply,real_inner_smul_left,hx _ hf hc i,mul_neg]

lemma mem_H (x : Jet E ι) : x ∈ H d ↔ RH d (fstJ x) (sndJ x) := by
  have he {f : E → ℝ} (hf : MemLp f 2) (v : LTwo E) :
      ⟪v,ltwo f⟫ = ip v f := (ip_lp _ _).trans (ip_ae EventuallyEq.rfl (ltwo_ae hf))
  constructor
  · intro h
    refine ⟨Lp.memLp _,fun i => Lp.memLp _,fun f hf hc i => ?_⟩
    have e := h f hf hc i
    rw [he (dr_mem hf hc _),he (hf.continuous.memLp_of_hasCompactSupport hc)] at e
    exact e
  · intro h f hf hc i
    rw [he (dr_mem hf hc _),he (hf.continuous.memLp_of_hasCompactSupport hc)]
    exact h.2.2 f hf hc i

lemma closed_H (d : ι → E) : IsClosed (H d : Set (Jet E ι)) := by
  change IsClosed {x : Jet E ι | ∀ (f : E → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ i,
    ⟪x none, ltwo (dr (d i) f)⟫ = -⟪x (some i),ltwo f⟫}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact (PiLp.continuous_apply 2 _ _).inner continuous_const
  · exact ((PiLp.continuous_apply 2 _ _).inner continuous_const).neg

instance completeH (d : ι → E) : CompleteSpace (H d) :=
  (closed_H d).isComplete.completeSpace_coe

def pack {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) : H d :=
  ⟨jet u g,(mem_H _).mpr (h.congr h.jet_fst.symm (fun i => (h.jet_snd i).symm))⟩

def coord (d : ι → E) (i : Option ι) : H d →L[ℝ] LTwo E :=
  (PiLp.proj 2 (fun _ : Option ι => LTwo E) i).comp (H d).subtypeL

def valF (u : H d) : E → ℝ := fstJ u.1
def derF (u : H d) : ι → E → ℝ := sndJ u.1

lemma hasH (u : H d) : RH d (valF u) (derF u) := (mem_H _).mp u.2
lemma val_pack {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    valF (pack h) =ᵐ[volume] u := h.jet_fst
lemma der_pack {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) (i : ι) :
    derF (pack h) i =ᵐ[volume] g i := h.jet_snd i

lemma H_ext {u v : H d} (he : valF u =ᵐ[volume] valF v) : u = v := by
  have hg := ((hasH u).congr he (fun _ => EventuallyEq.rfl)).unique (hasH v)
  apply Subtype.ext
  ext1 i
  cases i with
  | none => exact Lp.ext he
  | some i => exact Lp.ext (hg i)

lemma val_add (u v : H d) : valF (u+v) =ᵐ[volume] valF u + valF v :=
  Lp.coeFn_add (coord d none u) (coord d none v)
lemma val_smul (c : ℝ) (u : H d) : valF (c • u) =ᵐ[volume] c • valF u :=
  Lp.coeFn_smul c (coord d none u)
lemma val_sub (u v : H d) : valF (u-v) =ᵐ[volume] valF u - valF v :=
  Lp.coeFn_sub (coord d none u) (coord d none v)
lemma val_zero (d : ι → E) : valF (0 : H d) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _

lemma der_add (u v : H d) (i : ι) : derF (u+v) i =ᵐ[volume] derF u i + derF v i :=
  Lp.coeFn_add (coord d (some i) u) (coord d (some i) v)
lemma der_smul (c : ℝ) (u : H d) (i : ι) : derF (c • u) i =ᵐ[volume] c • derF u i :=
  Lp.coeFn_smul c (coord d (some i) u)
lemma der_sub (u v : H d) (i : ι) : derF (u-v) i =ᵐ[volume] derF u i - derF v i :=
  Lp.coeFn_sub (coord d (some i) u) (coord d (some i) v)

lemma pack_eta (u : H d) : pack (hasH u) = u := Subtype.ext (jet_eta _)

lemma H_sq_pack {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    ‖pack h‖ ^ 2 = sqI u + dirSum g := by
  change ‖jet u g‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,← h.massJ,← h.gradJ]
  rfl
lemma H_sq (u : H d) : ‖u‖^2 = sqI (valF u) + dirSum (derF u) := by
  simpa only [pack_eta] using H_sq_pack (hasH u)
lemma val_cost (u : H d) : sqI (valF u) ≤ ‖u‖^2 := by
  rw [H_sq]; exact le_add_of_nonneg_right (dirSum_nonneg _)
lemma der_cost (u : H d) : dirSum (derF u) ≤ ‖u‖^2 := by
  rw [H_sq]; exact le_add_of_nonneg_left (sqI_nonneg _)

lemma coord_pack {u : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) :
    coord d none (pack h) = ltwo u := rfl
lemma coord_norm (u : H d) : ‖coord d none u‖ ≤ ‖u‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)).mp
  rw [← real_inner_self_eq_norm_sq,ip_lp]
  exact (sqI_ip (valF u)) ▸ val_cost u

lemma val_sum {J : Type} (s : Finset J) (x : J → H d) :
    valF (∑ i ∈ s, x i) =ᵐ[volume] ∑ i ∈ s, valF (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact val_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (val_add _ _).trans (EventuallyEq.rfl.add ih)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

lemma RH.add {u w : E → ℝ} {g j : ι → E → ℝ} (hu : RH d u g) (hw : RH d w j) :
    RH d (u+w) (g+j) := by
  refine ⟨hu.1.add hw.1,fun i => (hu.2.1 i).add (hw.2.1 i),?_⟩
  intro f hf hc i
  have hm : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hc
  have hn := dr_mem hf hc (d i)
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (imul hu.1 hn) (imul hw.1 hn),
    integral_add (imul (hu.2.1 i) hm) (imul (hw.2.1 i) hm),hu.2.2 f hf hc i,hw.2.2 f hf hc i]
  ring

lemma RH.smul {u : E → ℝ} {g : ι → E → ℝ} (hu : RH d u g) (c : ℝ) :
    RH d (c • u) (c • g) := by
  refine ⟨hu.1.const_smul c,fun i => (hu.2.1 i).const_smul c,?_⟩
  intro f hf hc i
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,hu.2.2 f hf hc i,mul_neg]

lemma rh_zero (d : ι → E) : RH d 0 0 := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_⟩
  intros; simp

lemma RH.sub {u w : E → ℝ} {g j : ι → E → ℝ} (hu : RH d u g) (hw : RH d w j) :
    RH d (u-w) (g-j) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hw.smul (-1))

def Fit (d : ι → E) (p : E → ℝ) :=
  ∀ {u : E → ℝ} {g : ι → E → ℝ}, RH d u g → Integrable (fun x => p x * u x ^ 2)

def pw (p u w : E → ℝ) := ∫ x, p x * u x * w x
def gw (g j : ι → E → ℝ) := ∑ i, ip (g i) (j i)
def fm (p u : E → ℝ) (g : ι → E → ℝ) (w : E → ℝ) (j : ι → E → ℝ) :=
  gw g j + pw p u w

lemma Fit.prod {p : E → ℝ} (hp : Fit d p) {u w : E → ℝ} {g j : ι → E → ℝ}
    (hu : RH d u g) (hw : RH d w j) : Integrable (fun x => p x * u x * w x) := by
  apply ((((hp (hu.add hw)).sub (hp hu)).sub (hp hw)).const_mul (1/2:ℝ)).congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

lemma ip_sym {α : Type} [MeasureSpace α] (u w : α → ℝ) : ip u w = ip w u := by
  simp only [ip,mul_comm]
lemma fm_sym (p u : E → ℝ) (g : ι → E → ℝ) (w : E → ℝ) (j : ι → E → ℝ) :
    fm p u g w j = fm p w j u g := by
  unfold fm gw pw
  congr 1
  · exact Finset.sum_congr rfl fun i _ => ip_sym _ _
  · congr 1; funext x; ring

lemma pw_self (p u : E → ℝ) : pw p u u = ∫ x, p x * u x^2 := by
  simp only [pw,sq,mul_assoc]

lemma fm_self (p u : E → ℝ) (g : ι → E → ℝ) :
    fm p u g u g = dirSum g + ∫ x, p x * u x^2 := by
  simp only [fm,pw_self,dirSum,sqI_ip,gw]

lemma pw_ae {u w v z : E → ℝ} (p : E → ℝ) (he : u =ᵐ[volume] v) (hf : w =ᵐ[volume] z) :
    pw p u w = pw p v z := integral_congr_ae ((EventuallyEq.rfl.mul he).mul hf)

lemma fm_ae (p : E → ℝ) {u w v z : E → ℝ} {g a j b : ι → E → ℝ}
    (hu : u =ᵐ[volume] v) (hg : ∀ i, g i =ᵐ[volume] a i)
    (hw : w =ᵐ[volume] z) (hj : ∀ i, j i =ᵐ[volume] b i) :
    fm p u g w j = fm p v a z b :=
  congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => ip_ae (hg i) (hj i))) (pw_ae p hu hw)

lemma fm_add {p : E → ℝ} (hp : Fit d p) {u v w : E → ℝ} {g k j : ι → E → ℝ}
    (hu : RH d u g) (hv : RH d v k) (hw : RH d w j) :
    fm p (u+v) (g+k) w j = fm p u g w j + fm p v k w j := by
  have he (i : ι) : ip (g i+k i) (j i) = ip (g i) (j i) + ip (k i) (j i) := by
    simp only [ip,Pi.add_apply,add_mul]
    rw [integral_add (imul (hu.2.1 i) (hw.2.1 i)) (imul (hv.2.1 i) (hw.2.1 i))]
  simp only [fm,gw,he,Finset.sum_add_distrib,pw,Pi.add_apply,mul_add,add_mul]
  rw [integral_add (hp.prod hu hw) (hp.prod hv hw)]
  ring

lemma fm_smul (p u : E → ℝ) (g : ι → E → ℝ) (w : E → ℝ) (j : ι → E → ℝ) (c : ℝ) :
    fm p (c • u) (c • g) w j = c * fm p u g w j := by
  unfold fm gw ip pw
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm _ c,integral_const_mul,
    ← Finset.mul_sum, mul_add]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

variable {p : E → ℝ}

def bil (p : E → ℝ) (u w : H d) := fm p (valF u) (derF u) (valF w) (derF w)

lemma bil_pack (p : E → ℝ) {u w : E → ℝ} {g j : ι → E → ℝ}
    (hu : RH d u g) (hw : RH d w j) :
    bil p (pack hu) (pack hw) = fm p u g w j :=
  fm_ae _ (val_pack hu) (der_pack hu) (val_pack hw) (der_pack hw)

lemma bil_sym (p : E → ℝ) (u w : H d) : bil p u w = bil p w u := fm_sym _ _ _ _ _

lemma bil_add (hp : Fit d p) (u v w : H d) :
    bil p (u+v) w = bil p u w + bil p v w :=
  (fm_ae p (val_add u v) (der_add u v) EventuallyEq.rfl (fun _ => EventuallyEq.rfl)).trans
    (fm_add hp (hasH u) (hasH v) (hasH w))

lemma bil_smul (p : E → ℝ) (c : ℝ) (u w : H d) : bil p (c • u) w = c * bil p u w :=
  (fm_ae p (val_smul c u) (der_smul c u) EventuallyEq.rfl (fun _ => EventuallyEq.rfl)).trans
    (fm_smul _ _ _ _ _ _)

def Fit.bilin (hp : Fit d p) : LinearMap.BilinForm ℝ (H d) :=
  LinearMap.mk₂ ℝ (bil p) (bil_add hp) (bil_smul p)
    (by intro u v w; rw [bil_sym,bil_add hp,bil_sym p v,bil_sym p w])
    (by intro c u w; rw [bil_sym,bil_smul,bil_sym p w]; rfl)

def Strong (d : ι → E) (p : E → ℝ) : Prop :=
  Fit d p ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ {u : E → ℝ} {g : ι → E → ℝ}, RH d u g →
    (sqI u + dirSum g)/2 ≤ fm p u g u g ∧ fm p u g u g ≤ K*(sqI u + dirSum g)

lemma Strong.bounds (hp : Strong d p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : H d, ‖u‖^2 / 2 ≤ bil p u u ∧ bil p u u ≤ K * ‖u‖^2 := by
  obtain ⟨K,hK,h⟩ := hp.2
  exact ⟨K,hK,fun u => by rw [H_sq]; exact h (hasH u)⟩

lemma Strong.lower (hp : Strong d p) (u : H d) : ‖u‖ ^ 2 / 2 ≤ bil p u u := by
  obtain ⟨_,_,hb⟩ := hp.bounds
  exact (hb u).1
lemma Strong.nn (hp : Strong d p) (u : H d) : 0 ≤ bil p u u :=
  le_trans (by positivity) (hp.lower u)

lemma discriminant {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ a+2*t*c+t^2*b) : c^2 ≤ a*b := by
  rcases hb.eq_or_lt with h0 | h0
  · subst b
    by_cases hc : c = 0
    · simp [hc]
    have hh := h (-(a+1)/c)
    rw [mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hc] at hh
    linarith
  · have hh := h (-c/b)
    field_simp at hh
    nlinarith

lemma Strong.cs (hp : Strong d p) (u w : H d) : bil p u w ^ 2 ≤ bil p u u * bil p w w := by
  apply discriminant (hp.nn _) (hp.nn _)
  intro t
  have hi := hp.nn (u + t • w)
  rw [bil_add hp.1,bil_smul,bil_sym p u,bil_sym p w,
    bil_add hp.1,bil_add hp.1,bil_smul,bil_smul,bil_sym p w u] at hi
  linarith

lemma Strong.bounded (hp : Strong d p) :
    ∃ K : ℝ, ∀ u w : H d, ‖bil p u w‖ ≤ K * ‖u‖ * ‖w‖ := by
  obtain ⟨K,hK,hh⟩ := hp.bounds
  have h0 : 0 ≤ K := by linarith
  refine ⟨K,fun u w => ?_⟩
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  rw [Real.norm_eq_abs,sq_abs]
  refine (hp.cs u w).trans ?_
  have he := mul_le_mul (hh u).2 (hh w).2 (hp.nn _) (mul_nonneg h0 (sq_nonneg _))
  exact he.trans_eq (by ring)

def Strong.clm (hp : Strong d p) : H d →L[ℝ] H d →L[ℝ] ℝ :=
  (Fit.bilin hp.1).mkContinuousOfExistsBound₂ hp.bounded

lemma Strong.clm_eq (hp : Strong d p) (u w : H d) : hp.clm u w = bil p u w := rfl

def embed (d : ι → E) := coord d none

lemma emb_ip (u w : H d) : ⟪embed d u,embed d w⟫ = ip (valF u) (valF w) := ip_lp _ _

lemma emb_injective (d : ι → E) : Function.Injective (embed d) := by
  intro u v h
  apply H_ext
  change (embed d u : E → ℝ) =ᵐ[volume] (embed d v : E → ℝ)
  rw [h]

lemma Strong.solve (hp : Strong d p) {a : ℝ} (ha : 0 ≤ a) (F : LTwo E) :
    ∃ u : H d, ∀ w : H d, bil p u w + a * ⟪embed d u,embed d w⟫ = ⟪F,embed d w⟫ := by
  let M : H d →L[ℝ] H d →L[ℝ] ℝ := (innerSL ℝ (E := LTwo E)).bilinearComp (embed d) (embed d)
  let B := hp.clm + a • M
  have he (u w : H d) : B u w = bil p u w + a * ⟪embed d u,embed d w⟫ := rfl
  have hc : IsCoercive B := by
    refine ⟨1/2,by norm_num,fun u => ?_⟩
    rw [he,real_inner_self_eq_norm_sq]
    nlinarith [hp.lower u,mul_nonneg ha (sq_nonneg ‖embed d u‖)]
  let r : StrongDual ℝ (H d) := (innerSL ℝ F).comp (embed d)
  obtain ⟨u,hu⟩ := hc.continuousLinearEquivOfBilin.surjective
    ((InnerProductSpace.toDual ℝ (H d)).symm r)
  refine ⟨u,fun w => ?_⟩
  rw [← he,← hc.continuousLinearEquivOfBilin_apply,hu,InnerProductSpace.toDual_symm_apply]
  rfl

lemma Strong.residual (hp : Strong d p) {a : ℝ} (ha : 0 ≤ a) {F : LTwo E}
    {u : H d} (h : ∀ w : H d, bil p u w + a * ⟪embed d u,embed d w⟫ = ⟪F,embed d w⟫) :
    ‖F - a • embed d u‖^2 ≤ ‖F‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  have he := h u
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [mul_nonneg ha (hp.nn u),congrArg (a * ·) he,sq_nonneg (a * ‖embed d u‖)]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

def twice (p : E → ℝ) (c : ℝ) := fun x => 2*p x+c

def Low (d : ι → E) (p : E → ℝ) :=
  Fit d p ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ {u : E → ℝ} {g : ι → E → ℝ}, RH d u g →
    -(dirSum g / 4 + K*sqI u) ≤ (∫ x, p x * u x ^ 2) ∧
      (∫ x, p x * u x ^ 2) ≤ K*(sqI u + dirSum g)

lemma Low.shift {p : E → ℝ} (h : Low d p) : ∃ c : ℝ, Strong d (twice p c) := by
  obtain ⟨hp,K,hK,hh⟩ := h
  let c := 2*K+1
  have he {u : E → ℝ} : (fun x => twice p c x * u x ^ 2) =
      (fun x => 2 * (p x * u x ^ 2) + c * u x^2) := by
    funext x; unfold twice; ring
  refine ⟨c,?_,4*K+2,by linarith,?_⟩
  · intro u g hu; rw [he]
    exact ((hp hu).const_mul 2).add (hu.1.integrable_sq.const_mul c)
  · intro u g hu
    rw [fm_self,he, integral_add ((hp hu).const_mul 2) (hu.1.integrable_sq.const_mul c),
      integral_const_mul,integral_const_mul]
    have hl := hh hu
    unfold sqI at *
    have hx := sqI_nonneg u
    have hg := dirSum_nonneg g
    have hk := mul_nonneg (show 0 ≤ K by linarith) hg
    unfold c
    unfold sqI at hx
    constructor <;> linarith

lemma signed_sq_bound {α : Type} [MeasureSpace α] {p u : α → ℝ}
    (h : Integrable (fun x => |p x| * u x^2)) (hi : Integrable (fun x => p x * u x^2))
    {R : ℝ} (hb : (∫ x, |p x| * u x^2) ≤ R) :
    |∫ x, p x * u x^2| ≤ R := by
  apply le_trans _ hb
  have hh := norm_integral_le_integral_norm (μ := volume) (fun x => p x * u x^2)
  simpa only [Real.norm_eq_abs,abs_mul, abs_of_nonneg (sq_nonneg (u _))] using hh

lemma low_of_abs {p : E → ℝ} (hp : Fit d p) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ {u : E → ℝ} {g : ι → E → ℝ}, RH d u g →
      |∫ x, p x * u x ^ 2| ≤ 1/4 * dirSum g + C * sqI u) : Low d p := by
  refine ⟨hp,C+1,by linarith,?_⟩
  intro u g hu
  have hh := abs_le.mp (hb hu)
  have h1 := sqI_nonneg u
  have h2 := dirSum_nonneg g
  constructor <;> linarith [mul_nonneg hc h2]

lemma low_one {v : E3 → ℝ} (hv : LiebClass v) : Low axis v := by
  obtain ⟨C,hC,h⟩ := one_form hv (δ := 1/4) (by norm_num)
  have hi : Fit axis v := by
    intro u g hu
    apply (h u g hu).1.mono' ((lieb_meas hv).mul (hu.1.1.pow 2))
    filter_upwards with x; simp [abs_mul]
  exact low_of_abs hi hC (fun hu => signed_sq_bound (h _ _ hu).1 (hi hu) (h _ _ hu).2)

lemma low_ext {v : E3 → ℝ} (hv : LiebClass v) (N : ℕ) : Low (axes N) (extV v) := by
  obtain ⟨C,hC,h⟩ := ext_estimate hv (δ := 1/4) (by norm_num)
  have he (u : RF N) : (fun X => extV v X * u X ^ 2) =
      (fun X => ∑ i, v (X i) * u X ^ 2) := by funext X; simp [extV,Finset.sum_mul]
  have hi : Fit (axes N) (extV v) := by
    intro u g hu; rw [he]
    exact integrable_finsetSum _ (fun i _ => ext_int hv hu i)
  refine low_of_abs hi (show 0 ≤ N*C by positivity) ?_
  intro u g hu
  rw [he, integral_finsetSum _ (fun i _ => ext_int hv hu i)]
  calc
    _ ≤ ∑ i, |∫ X : Conf N, v (X i) * u X ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1/4 * dirI i g + C * sqI u) :=
      Finset.sum_le_sum fun i _ => signed_sq_bound
        (p := fun X : Conf N => v (X i)) (h hu i).1 (ext_int hv hu i) (h hu i).2
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← total_per,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

lemma pair_term {u : RF N} {g : RG N} (h : RW u g) (i j : Fin N) :
    Integrable (fun X => pair i j X * u X^2) ∧
      (∫ X, pair i j X * u X^2) ≤ 4*(sqI u+dirSum g) := by
  have ha := pair_bound h i j
  have hi : Integrable (fun X => pair i j X * u X^2) := by
    simpa only [sq,mul_assoc] using imul ha.1 h.1
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ X, (pair i j X*u X)^2 + u X^2 := by
      apply integral_mono hi (ha.1.integrable_sq.add h.1.integrable_sq)
      intro X
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (pair i j X*u X-u X),sq_nonneg (pair i j X*u X),sq_nonneg (u X)]
    _ ≤ _ := by
      rw [integral_add ha.1.integrable_sq h.1.integrable_sq]
      change sqI (fun X => pair i j X * u X) + sqI u ≤ _
      linarith [ha.2,dirI_le i g,sqI_nonneg u]

lemma pair_cost {u : RF N} {g : RG N} (h : RW u g) :
    0 ≤ (∫ X, pairV X * u X^2) ∧
    (∫ X, pairV X * u X^2) ≤ (2*N^2)*(sqI u+dirSum g) := by
  refine ⟨integral_nonneg (fun X => mul_nonneg (nonneg_pairV X) (sq_nonneg _)),?_⟩
  have hi (i j : Fin N) := (pair_term h i j).1
  have he : (∫ X, pairV X * u X^2) + (∫ X, pairV X * u X^2) =
      ∑ i, ∑ j, ∫ X, pair i j X * u X^2 := by
    rw [← integral_add (pairV_int h) (pairV_int h)]
    simp only [← add_mul,pairV_sym,Finset.sum_mul]
    have hh (i : Fin N) : Integrable (fun X => ∑ j, pair i j X * u X^2) :=
      integrable_finsetSum _ fun j _ => hi i j
    change (∫ X, ∑ i, ∑ j, pair i j X * u X^2) = _
    rw [integral_finsetSum _ (fun i _ => hh i)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  have hb : (∑ i, ∑ j, ∫ X, pair i j X * u X^2) ≤
      ∑ _ : Fin N, ∑ _ : Fin N, 4*(sqI u+dirSum g) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (pair_term h i j).2
  rw [← he] at hb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  linarith

theorem low_many {v : E3 → ℝ} (hv : LiebClass v) (N : ℕ) : Low (axes N) (pot v) := by
  obtain ⟨hi,K,hK,h⟩ := low_ext hv N
  refine ⟨?_,K+2*N^2,by linarith [sq_nonneg (N:ℝ)],?_⟩
  · intro u g hu
    simp only [pot,add_mul]
    exact (hi hu).add (pairV_int hu)
  · intro u g hu
    have hh := h hu
    have hb := pair_cost hu
    simp only [pot,add_mul]
    rw [integral_add (hi hu) (pairV_int hu)]
    constructor <;> linarith [mul_nonneg (sq_nonneg (N:ℝ)) (sqI_nonneg u)]

lemma shift_lieb {v : E3 → ℝ} (hv : LiebClass v) (c : ℝ) : LiebClass (twice v c) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hv
  refine ⟨fun x => 2*a x, fun x => 2*b x+c, ha.const_mul 2,
    (hb.const_mul 2).add (memLp_top_const c), ?_⟩
  funext x
  simp only [twice,Pi.add_apply]; ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def xP (n : ℕ) (p : E3 → ℝ) : RF (n+1) := fun X => p (X 0)
def yP (q : RF n) : RF (n+1) := fun X => q (tail n X)
def both (p : E3 → ℝ) (q : RF n) := xP n p + yP q
def inter (n : ℕ) : RF (n+1) := fun X => 2 * ∑ i : Fin n, pair 0 i.succ X
def coul (x : E3) (Y : Conf n) := 2 * ∑ i, 1 / dist (Y i) x

lemma inter_ins (x : E3) (Y : Conf n) : inter n (ins x Y) = coul x Y := by
  simp only [inter,coul,pair,inverseD,ins0,insS,dist_comm]

lemma inter_nn (X : Conf (n+1)) : 0 ≤ inter n X := by
  unfold inter pair inverseD
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)

lemma inter_mem {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) :
    MemLp (fun X => inter n X * u X) 2 := by
  simp only [inter,mul_assoc,Finset.sum_mul]
  exact (memLp_finsetSum (Finset.univ : Finset (Fin n))
    (f := fun i X => pair 0 i.succ X * u X) (fun i _ => (pair_bound h 0 i.succ).1)).const_mul 2

lemma pairV_split (X : Conf (n+1)) :
    2*pairV X = 2*pairV (tail n X) + inter n X := by
  have H := pairV_sym X
  have G := pairV_sym (tail n X)
  rw [two_mul,H,two_mul,G, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,dist_self,div_zero,zero_add,Finset.sum_add_distrib,tail_apply,
    inter,pair,inverseD]
  have he : (∑ i : Fin n, 1 / dist (X i.succ) (X 0)) = ∑ i : Fin n, 1 / dist (X 0) (X i.succ) :=
    Finset.sum_congr rfl (fun i _ => by rw [dist_comm])
  linarith

lemma pot_split_eq (X : Conf (n+1)) (v : E3 → ℝ) :
    2*pot v X = 2*v (X 0) + 2*pot v (tail n X) + inter n X := by
  unfold pot
  have he : extV v X = v (X 0) + extV v (tail n X) :=
    Fin.sum_univ_succ _
  rw [he]; linarith only [pairV_split X]

lemma inter_sq {u : RF n} {g : RG n} (h : RW u g) (x : E3) :
    MemLp (fun Y => coul x Y * u Y) 2 ∧
    sqI (fun Y => coul x Y * u Y) ≤ 16*(n:ℝ)*dirSum g := by
  let f (i : Fin n) (Y : Conf n) := 1/dist (Y i) x * u Y
  have hb (i : Fin n) : MemLp (f i) 2 ∧ sqI (f i) ≤ 4 * dirI i g :=
    inverseD_bound h i (fun _ => x) continuous_const (by intros; rfl)
  have he : (fun Y => coul x Y * u Y) = fun Y => 2 * ∑ i, f i Y := by
    funext Y; simp only [f,coul,mul_assoc,Finset.sum_mul]
  rw [he]
  have hm : MemLp (fun Y => 2 * ∑ i, f i Y) 2 :=
    (memLp_finsetSum _ fun i _ => (hb i).1).const_mul _
  have hi (i : Fin n) := (hb i).1.integrable_sq
  have hj : Integrable (fun Y => ∑ i, f i Y ^ 2) := integrable_finsetSum _ fun i _ => hi i
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∫ Y, (4 * (n:ℝ)) * ∑ i, f i Y^2 := by
      apply integral_mono hm.integrable_sq (hj.const_mul _)
      intro Y
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => f i Y)
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one] at hh
      nlinarith
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
      have hh : (∑ i, sqI (f i)) ≤ ∑ i, 4*dirI i g :=
        Finset.sum_le_sum fun i _ => (hb i).2
      rw [← Finset.mul_sum, ← total_per] at hh
      exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(n:ℝ) by positivity)).trans_eq (by ring)

lemma fit_extX {v : E3 → ℝ} (hv : LiebClass v) (c : ℝ) (n : ℕ) :
    Fit (axes (n+1)) (xP n (twice v c)) := by
  intro u g hu
  apply (((ext_int hv hu 0).const_mul 2).add (hu.1.integrable_sq.const_mul c)).congr
  filter_upwards with X
  simp only [xP,twice,Pi.add_apply]; ring

lemma fit_both {v : E3 → ℝ} (hv : LiebClass v) (c b : ℝ) (n : ℕ) :
    Fit (axes (n+1)) (both (twice v c) (twice (pot v : RF n) b)) := by
  intro u g hu
  have hi := (low_many hv (n+1)).1 hu
  have hj := imul (inter_mem hu) hu.1
  apply (((hi.const_mul 2).add (hu.1.integrable_sq.const_mul (c+b))).sub hj).congr
  filter_upwards with X
  simp only [both,xP,yP,twice,Pi.add_apply,Pi.sub_apply]
  linarith only [congrArg (· * u X^2) (pot_split_eq X v)]

lemma fit_tail {v : E3 → ℝ} (hv : LiebClass v) (b : ℝ) (n : ℕ) :
    Fit (axes (n+1)) (yP (twice (pot v : RF n) b)) := by
  intro u g hu
  apply ((fit_both hv 0 b n hu).sub (fit_extX hv 0 n hu)).congr
  filter_upwards with X
  simp only [both,Pi.sub_apply,Pi.add_apply]; ring

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
lemma Fit.add {p q : E → ℝ} {d : ι → E} (hp : Fit d p) (hq : Fit d q) :
    Fit d (p+q) := by
  intro u g hu; simp only [Pi.add_apply,add_mul]
  exact (hp hu).add (hq hu)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {A B C : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
  [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]

def IntegralPair {α : Type} [MeasureSpace α] (u : α → ℝ) (b : ℝ) :=
  Integrable u ∧ ∫ x, u x = b

lemma IntegralPair.add {f g : A → ℝ} {a b : ℝ} (hf : IntegralPair f a)
    (hg : IntegralPair g b) : IntegralPair (fun x => f x + g x) (a+b) :=
  ⟨hf.1.add hg.1,(integral_add hf.1 hg.1).trans (congrArg₂ (·+·) hf.2 hg.2)⟩

lemma IntegralPair.sum {ι : Type} [Fintype ι] {f : ι → A → ℝ} {a : ι → ℝ}
    (h : ∀ i, IntegralPair (f i) (a i)) :
    IntegralPair (fun x => ∑ i, f i x) (∑ i, a i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    (integral_finsetSum _ (fun i _ => (h i).1)).trans
      (Finset.sum_congr rfl fun i _ => (h i).2)⟩

lemma IntegralPair.sub {f g : A → ℝ} {a b : ℝ} (hf : IntegralPair f a)
    (hg : IntegralPair g b) : IntegralPair (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1,(integral_sub hf.1 hg.1).trans (congrArg₂ (·-·) hf.2 hg.2)⟩

lemma IntegralPair.scale {f : A → ℝ} {a : ℝ} (hf : IntegralPair f a) (c : ℝ) :
    IntegralPair (fun x => c * f x) (c*a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul,hf.2]⟩

lemma IntegralPair.le {f g : A → ℝ} {a b : ℝ} (hf : IntegralPair f a) (hg : IntegralPair g b)
    (h : f ≤ᵐ[volume] g) : a ≤ b := by
  rw [← hf.2, ← hg.2]; exact integral_mono_ae hf.1 hg.1 h

lemma IntegralPair.congr {f g : A → ℝ} {a : ℝ} (hf : IntegralPair f a)
    (h : f =ᵐ[volume] g) : IntegralPair g a :=
  ⟨hf.1.congr h,(integral_congr_ae h).symm.trans hf.2⟩

lemma split_y {f : RF (n+1)} (hf : Integrable f) :
    IntegralPair (fun x => ∫ Y, f (ins x Y)) (∫ X, f X) :=
  ⟨splitI hf,(splitInt hf).symm⟩
lemma split_x {f : RF (n+1)} (hf : Integrable f) :
    IntegralPair (fun Y => ∫ x, f (ins x Y)) (∫ X, f X) := by
  have hi : Integrable (Function.uncurry (fun x Y => f (ins x Y))) (volume.prod volume) := by
    have hh := mp_int splitE_mp hf
    simpa only [splitE_apply] using! hh
  exact ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans (splitInt hf).symm⟩

def xfm (p : E3 → ℝ) (u : RF (n+1)) (g : RG (n+1)) (v : RF (n+1)) (j : RG (n+1)) :=
  gw (g ∘ ix n) (j ∘ ix n) + pw (xP n p) u v
def yfm (q : RF n) (u : RF (n+1)) (g : RG (n+1)) (v : RF (n+1)) (j : RG (n+1)) :=
  gw (g ∘ iy) (j ∘ iy) + pw (yP q) u v

lemma x_integral {p : E3 → ℝ} {u v : RF (n+1)} {g j : RG (n+1)}
    (hp : Fit (axes (n+1)) (xP n p)) (hu : RW u g) (hv : RW v j) :
    IntegralPair (fun Y => fm p (xF u Y) (xG g Y) (xF v Y) (xG j Y)) (xfm p u g v j) := by
  have hi (a : Fin 3) := split_x (imul (hu.2.1 (ix n a)) (hv.2.1 (ix n a)))
  have hj := split_x (hp.prod hu hv)
  simp only [xP,ins0] at hj
  exact (IntegralPair.sum hi).add hj

lemma y_integral {q : RF n} {u v : RF (n+1)} {g j : RG (n+1)}
    (hq : Fit (axes (n+1)) (yP q)) (hu : RW u g) (hv : RW v j) :
    IntegralPair (fun x => fm q (yF u x) (yG g x) (yF v x) (yG j x)) (yfm q u g v j) := by
  have hi (i : Idx n) := split_y (imul (hu.2.1 (iy i)) (hv.2.1 (iy i)))
  have hj := split_y (hq.prod hu hv)
  simp only [yP,tail_ins] at hj
  exact (IntegralPair.sum hi).add hj

lemma both_fm {p : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g j : RG (n+1)}
    (hp : Fit (axes (n+1)) (xP n p)) (hq : Fit (axes (n+1)) (yP q))
    (hu : RW u g) (hv : RW v j) :
    fm (both p q) u g v j = xfm p u g v j + yfm q u g v j := by
  have he : gw g j = gw (g ∘ ix n) (j ∘ ix n) + gw (g ∘ iy) (j ∘ iy) := by
    unfold gw
    rw [Fintype.sum_prod_type,Fin.sum_univ_succ,
      Fintype.sum_prod_type (f := fun i : Idx n => ip ((g ∘ iy) i) ((j ∘ iy) i))]
    rfl
  rw [fm,he,xfm,yfm]
  simp only [pw,both,Pi.add_apply,add_mul]
  rw [integral_add (hp.prod hu hv) (hq.prod hu hv)]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma xnorm_int {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) :
    IntegralPair (fun Y => sqI (xF u Y) + dirSum (xG g Y)) (sqI u + dirSum (g ∘ ix n)) :=
  (split_x h.1.integrable_sq).add (IntegralPair.sum (fun a : Fin 3 =>
    split_x (h.2.1 (ix n a)).integrable_sq))

lemma ynorm_int {u : RF (n+1)} {g : RG (n+1)} (h : RW u g) :
    IntegralPair (fun x => sqI (yF u x) + dirSum (yG g x)) (sqI u + dirSum (g ∘ iy)) :=
  (split_y h.1.integrable_sq).add (IntegralPair.sum (fun i : Idx n =>
    split_y (h.2.1 (iy i)).integrable_sq))

lemma dir_split (g : RG (n+1)) : dirSum g = dirSum (g ∘ ix n) + dirSum (g ∘ iy) := by
  unfold dirSum
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fintype.sum_prod_type (f := fun i : Idx n => sqI ((g ∘ iy) i))]
  rfl

structure Model (p : E3 → ℝ) (q : RF n) : Prop where
  lieb : LiebClass p
  x : Strong axis p
  y : Strong (axes n) q
  xl : Fit (axes (n+1)) (xP n p)
  yl : Fit (axes (n+1)) (yP q)

variable {p : E3 → ℝ} {q : RF n}

lemma Model.full (m : Model p q) : Strong (axes (n+1)) (both p q) := by
  obtain ⟨K,hK,hb⟩ := m.x.2
  obtain ⟨L,hL,hl⟩ := m.y.2
  refine ⟨Fit.add m.xl m.yl,2*(K+L),by linarith,?_⟩
  intro u g hu
  have i := x_integral m.xl hu hu
  have j := y_integral m.yl hu hu
  have ixn := xnorm_int hu
  have iyn := ynorm_int hu
  have ex := (ixn.scale (1/2)).le i ((rw_x hu).mono
    (fun Y hy => by simp only [one_div, inv_mul_eq_div]; exact (hb hy).1))
  have ey := (iyn.scale (1/2)).le j ((rw_y hu).mono
    (fun x hx => by simp only [one_div, inv_mul_eq_div]; exact (hl hx).1))
  have fx := i.le (ixn.scale K) ((rw_x hu).mono (fun Y hy => (hb hy).2))
  have fy := j.le (iyn.scale L) ((rw_y hu).mono (fun x hx => (hl hx).2))
  rw [both_fm m.xl m.yl hu hu,dir_split]
  have h1 := dirSum_nonneg (g ∘ ix n)
  have h2 := dirSum_nonneg (g ∘ iy)
  have h3 := sqI_nonneg u
  have hk : 0 ≤ K := by linarith
  have ho : 0 ≤ L := by linarith
  constructor
  · linarith only [ex,ey,h3]
  · linarith only [fx,fy,mul_nonneg hk h1,mul_nonneg hk h2,mul_nonneg ho h1,
      mul_nonneg ho h2,mul_nonneg hk h3,mul_nonneg ho h3]

theorem model_exists {v : E3 → ℝ} (hv : LiebClass v) (n : ℕ) :
    ∃ c b : ℝ, Model (twice v c) (twice (pot v : RF n) b) := by
  obtain ⟨c,hc⟩ := (low_one hv).shift
  obtain ⟨b,hb⟩ := (low_many hv n).shift
  exact ⟨c,b,shift_lieb hv _,hc,hb,fit_extX hv _ _,fit_tail hv _ _⟩

def source (e : ℝ) (u : RF (n+1)) : RF (n+1) := fun X => e*u X - inter n X*u X

lemma source_mem {u : RF (n+1)} {g : RG (n+1)} (hu : RW u g) (e : ℝ) :
    MemLp (source e u) 2 := (hu.1.const_mul e).sub (inter_mem hu)

def Sol (p : E3 → ℝ) (q : RF n) (e : ℝ) (u : RF (n+1)) (g : RG (n+1)) : Prop :=
  RW u g ∧ ∀ {w : RF (n+1)} {j : RG (n+1)}, RW w j →
    fm (both p q) u g w j = ip (source e u) w

lemma Eqn.sol {v : E3 → ℝ} {e : ℝ} {u : RF (n+1)} {g : RG (n+1)}
    (h : Eqn v e u g) (hv : LiebClass v) (c b : ℝ) :
    Sol (twice v c) (twice (pot v) b) (2*e+c+b) u g := by
  refine ⟨h.1,?_⟩
  intro w j hw
  have e1 := h.2 w j hw
  let P := both (twice v c) (twice (pot v : RF n) b)
  have he (X : Conf (n+1)) :
      P X * u X * w X = 2 * (pot v X * u X * w X) +
        (c+b)*(u X*w X) - inter n X * u X * w X := by
    simp only [P,both,Pi.add_apply,xP,yP,twice]
    linarith only [congrArg (fun z => z * u X * w X) (pot_split_eq X v)]
  have i1 := FinitePot.prod (finitePot _ hv) h.1 hw
  have i2 := imul h.1.1 hw.1
  have i3 := imul (inter_mem h.1) hw.1
  have i4 : Integrable (fun X => 2*(pot v X*u X*w X)+(c+b)*(u X*w X)) :=
    (i1.const_mul 2).add (i2.const_mul _)
  change gw g j + (∫ X, P X * u X * w X) = ∫ X, source (2*e+c+b) u X * w X
  simp_rw [he,source,sub_mul, mul_assoc (2*e+c+b)]
  rw [integral_sub i4 i3,integral_add (i1.const_mul 2) (i2.const_mul _),
    integral_sub (i2.const_mul _) i3]
  simp only [integral_const_mul]
  unfold gradForm rpot ip at e1
  unfold gw ip
  linarith only [e1]

lemma sol_nonneg_int {e : ℝ} {u : RF (n+1)} {g : RG (n+1)}
    (h : Sol p q e u g) :
    fm (both p q) u g u g ≤ e * sqI u := by
  have hi := imul (inter_mem h.1) h.1.1
  rw [h.2 h.1,ip]
  simp only [source,sub_mul,mul_assoc e,← sq]
  rw [integral_sub (h.1.1.integrable_sq.const_mul _) hi, integral_const_mul]
  exact sub_le_self _ (integral_nonneg fun X => by
    rw [mul_assoc, ← sq]; exact mul_nonneg (inter_nn _) (sq_nonneg _))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

lemma RH.ibp {u w : E → ℝ} {g j : ι → E → ℝ}
    (hu : RH d u g) (hw : RH d w j) (i : ι) :
    ip u (j i) = -ip (g i) w := by
  classical
  let F : ι → E → ℝ := Pi.single i u
  have hm (k : ι) : MemLp (F k) 2 := by
    by_cases hki : k = i
    · simpa [F,hki] using hu.1
    · simpa [F,Pi.single_eq_of_ne hki] using (MemLp.zero : MemLp (0 : E → ℝ) 2)
  have he (s : ι → E → ℝ) : (∑ k, ip (F k) (s k)) = ip u (s i) := by
    rw [Finset.sum_eq_single i]
    · simp [F]
    · intro k _ hki; simp [ip,F,Pi.single_eq_of_ne hki]
    · simp
  have hx := testSet_test.transfer hw (hu.2.1 i) hm (by
    intro f hf
    rw [distPair,dual,he]
    have hy := hu.2.2 f (hf.1.of_le (by simp)) hf.2 i
    unfold ip; rw [hy,add_neg_cancel])
  rw [dual,he] at hx
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)

lemma rw_glue {u : RF (n+1)} {g : RG (n+1)} (hu : MemLp u 2)
    (hg : ∀ i, MemLp (g i) 2)
    (hx : ∀ᵐ Y, RH axis (xF u Y) (xG g Y))
    (hy : ∀ᵐ x, RW (yF u x) (yG g x)) : RW u g := by
  refine ⟨hu,hg,?_⟩
  intro f hf hc i
  have ht := rh_smooth (axes (n+1)) hf hc
  have h1 := imul hu (ht.2.1 i)
  have h2 := imul (hg i) ht.1
  obtain ⟨i,a⟩ := i
  cases i using Fin.cases with
  | zero =>
    rw [← (split_x h1).2,← (split_x h2).2,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hx,rw_x ht] with Y h k
    exact h.ibp k a
  | succ i =>
    rw [← (split_y h1).2,← (split_y h2).2,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hy,rw_y ht] with x h k
    exact h.ibp k (i,a)

def tensorF (f : E3 → ℝ) (u : RF n) : RF (n+1) := fun X => f (X 0) * u (tail n X)
def tensorG (f : E3 → ℝ) (j : Fin 3 → E3 → ℝ) (u : RF n) (g : RG n) : RG (n+1) :=
  fun i => Fin.cases (tensorF (j i.2) u) (fun k => tensorF f (g (k,i.2))) i.1

@[simp] lemma tensor_ins (f : E3 → ℝ) (u : RF n) (x : E3) (Y : Conf n) :
    tensorF f u (ins x Y) = f x * u Y := by simp [tensorF]

lemma tensor_mem {f : E3 → ℝ} {u : RF n} (hf : MemLp f 2) (hu : MemLp u 2) :
    MemLp (tensorF f u) 2 := by
  have h1 : AEStronglyMeasurable (tensorF f u) := by
    have he : tensorF f u =
        (fun p : E3 × Conf n => f p.1 * u p.2) ∘ (splitE n).symm := by
      funext X
      obtain ⟨⟨x,Y⟩,rfl⟩ := (splitE n).surjective X
      rw [Function.comp_apply, MeasurableEquiv.symm_apply_apply,splitE_apply,tensor_ins]
    rw [he]
    exact (hf.1.comp_fst.mul hu.1.comp_snd).comp_quasiMeasurePreserving
      (splitE_mp.symm _).quasiMeasurePreserving
  apply (memLp_two_iff_integrable_sq h1).mpr
  rw [← splitE_mp.integrable_comp_emb (splitE n).measurableEmbedding]
  simp only [Function.comp_def,splitE_apply,tensor_ins,mul_pow]
  exact hf.integrable_sq.mul_prod hu.integrable_sq

lemma txF (f : E3 → ℝ) (u : RF n) (Y : Conf n) :
    xF (tensorF f u) Y = u Y • f := by
  funext x; simp [xF,mul_comm]

lemma tyF (f : E3 → ℝ) (u : RF n) (x : E3) :
    yF (tensorF f u) x = f x • u := by
  funext Y; simp [yF]

lemma txG (f : E3 → ℝ) (j : Fin 3 → E3 → ℝ) (u : RF n) (g : RG n) (Y : Conf n) :
    xG (tensorG f j u g) Y = u Y • j := by
  funext a; exact txF (j a) u Y

lemma tyG (f : E3 → ℝ) (j : Fin 3 → E3 → ℝ) (u : RF n) (g : RG n) (x : E3) :
    yG (tensorG f j u g) x = f x • g := by
  funext i; exact tyF f (g i) x

lemma tensor_rw {f : E3 → ℝ} {u : RF n} {j : Fin 3 → E3 → ℝ} {g : RG n}
    (hf : RH axis f j) (hu : RW u g) :
    RW (tensorF f u) (tensorG f j u g) := by
  refine rw_glue (tensor_mem hf.1 hu.1) ?_ ?_ ?_
  · rintro ⟨i,a⟩
    cases i using Fin.cases with
    | zero => exact tensor_mem (hf.2.1 a) hu.1
    | succ i => exact tensor_mem hf.1 (hu.2.1 (i,a))
  · simp only [txF,txG]
    exact Eventually.of_forall fun _ => hf.smul _
  · simp only [tyF,tyG]
    exact Eventually.of_forall fun _ => hu.smul _

abbrev XSpace := H axis
abbrev YSpace (n : ℕ) := H (axes n)

def ten (f : XSpace) (u : YSpace n) : YSpace (n+1) := pack (tensor_rw (hasH f) (hasH u))

lemma val_ten (f : XSpace) (u : YSpace n) :
    valF (ten f u) =ᵐ[volume] tensorF (valF f) (valF u) :=
  val_pack (tensor_rw (hasH f) (hasH u))

lemma der_ten (f : XSpace) (u : YSpace n) (i : Idx (n+1)) :
    derF (ten f u) i =ᵐ[volume] tensorG (valF f) (derF f) (valF u) (derF u) i :=
  der_pack (tensor_rw (hasH f) (hasH u)) i

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

lemma ins_cont : Continuous (fun z : E3 × Conf n => ins z.1 z.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [ins0]; exact continuous_fst
  | succ i => simp only [insS]; exact (continuous_apply i).comp continuous_snd

def simpleTest (n : ℕ) : Set (RF (n+1)) :=
  {w | ∃ f ∈ test E3, ∃ v ∈ test (Conf n), w = tensorF f v}

lemma tensor_test {f : E3 → ℝ} {v : RF n} (hf : f ∈ test E3) (hv : v ∈ test (Conf n)) :
    tensorF f v ∈ test (Conf (n+1)) := by
  refine ⟨(hf.1.comp (headX n).contDiff).mul (hv.1.comp (tail n).contDiff),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact ((IsCompact.prod hf.2 hv.2).image ins_cont)
  intro X hx
  have hn : f (X 0) * v (tail n X) ≠ 0 := hx
  exact ⟨(X 0,tail n X),⟨subset_closure (left_ne_zero_of_mul hn),
    subset_closure (right_ne_zero_of_mul hn)⟩,ins_eta X⟩

lemma tensor_detect : Detect (simpleTest n) := by
  intro r hr h
  have h1 : (fun Y : Conf n => r (ins 0 Y)) 0 = 0 := by
    apply testSet_test.1 _ (hr.comp (ins_cont.comp (continuous_const.prodMk continuous_id)))
    intro v hv
    let F : E3 → Conf n → ℝ := fun x Y => v Y * r (ins x Y)
    have hc : Continuous (Function.uncurry F) :=
      (hv.1.continuous.comp continuous_snd).mul (hr.comp ins_cont)
    have hi : Continuous (fun x => ∫ Y, F x Y) := by
      have he (x : E3) : (∫ Y in tsupport v, F x Y) = ∫ Y, F x Y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun Y hy => by
          simp [F,image_eq_zero_of_notMem_tsupport hy])
      have hh := continuous_parametric_integral_of_continuous (μ := volume) hc hv.2
      simp_rw [he] at hh; exact hh
    apply testSet_test.1 _ hi
    intro f hf
    have ht := tensor_test hf hv
    have hm : Integrable (fun X => tensorF f v X * r X) :=
      (ht.1.continuous.mul hr).integrable_of_hasCompactSupport ht.2.mul_right
    have he := h _ ⟨f,hf,v,hv,rfl⟩
    rw [splitInt hm] at he
    simpa only [F,tensor_ins,mul_assoc,integral_const_mul] using he
  simpa only [ins_zero] using h1

lemma testSet_tensor (n : ℕ) : TestSet (simpleTest n) := by
  refine ⟨tensor_detect,?_⟩
  rintro _ ⟨f,hf,v,hv,rfl⟩
  have ht := tensor_test hf hv
  refine ⟨ht.1.of_le (by simp),ht.2,fun Y => ⟨_,(testSet_test.2 _ hf).2.2 (Y 0),
    _,(testSet_test.2 _ hv).2.2 (tail n Y),?_⟩⟩
  funext X
  simp only [shift,tensorF,Pi.sub_apply,map_sub]

lemma ae_x {P : E3 → Prop} (n : ℕ) (h : ∀ᵐ x, P x) :
    ∀ᵐ X : Conf (n+1), P (X 0) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => (volume : Measure E3)) 0).ae h

lemma tail_qmp (n : ℕ) :
    Measure.QuasiMeasurePreserving (tail n) volume volume := by
  have he : ⇑(tail n) = Prod.snd ∘ (splitE n).symm := by
    funext X
    obtain ⟨⟨x,Y⟩,rfl⟩ := (splitE n).surjective X
    rw [Function.comp_apply,MeasurableEquiv.symm_apply_apply,splitE_apply,tail_ins]
  rw [he]
  exact Measure.quasiMeasurePreserving_snd.comp (splitE_mp.symm _).quasiMeasurePreserving

lemma ae_y {P : Conf n → Prop} (h : ∀ᵐ Y, P Y) :
    ∀ᵐ X : Conf (n+1), P (tail n X) := (tail_qmp n).ae h

lemma tensor_ae {f f' : E3 → ℝ} {u u' : RF n} (he : f =ᵐ[volume] f') (hu : u =ᵐ[volume] u') :
    tensorF f u =ᵐ[volume] tensorF f' u' := by
  filter_upwards [ae_x n he,ae_y hu] with X hx hy
  simp only [tensorF,hx,hy]

def tensors (n : ℕ) : Set (YSpace (n+1)) :=
  {w | ∃ f : XSpace, ∃ v : YSpace n, w = ten f v}

theorem dense_tensors (u : YSpace (n+1)) :
    u ∈ closure (↑(Submodule.span ℝ (tensors n)) : Set (YSpace (n+1))) := by
  let S := Submodule.span ℝ (tensors n)
  let I := (H (axes (n+1))).subtype
  have he : tjet (axes (n+1)) '' simpleTest n ⊆
      (S.map I : Set (Jet (Conf (n+1)) (Idx (n+1)))) := by
    rintro _ ⟨_,⟨f,hf,v,hv,rfl⟩,rfl⟩
    let w := pack (test_rh (axes _) (tensor_test hf hv))
    have hh : w = ten (pack (test_rh axis hf)) (pack (test_rh (axes n) hv)) := by
      apply H_ext
      refine (val_pack _).trans (EventuallyEq.trans ?_ (val_ten _ _).symm)
      have ha := (val_pack (test_rh axis hf)).symm
      have hb := (val_pack (test_rh (axes n) hv)).symm
      exact tensor_ae ha hb
    exact Submodule.mem_map.mpr ⟨w,Submodule.subset_span ⟨_,_,hh⟩,rfl⟩
  have hu : u.1 ∈ closure (S.map I : Set (Jet (Conf (n+1)) (Idx (n+1)))) := by
    have hd := (testSet_tensor n).dense (hasH u)
    rw [show jet (valF u) (derF u) = u.1 from jet_eta _] at hd
    exact (Submodule.topologicalClosure_mono (Submodule.span_le.mpr he)) hd
  rw [Metric.mem_closure_iff] at hu ⊢
  intro ε hε
  obtain ⟨x,hx,hb⟩ := hu ε hε
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hx
  exact ⟨w,hw,hb⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace
variable {m : ℕ}

structure Frame (q : RF n) (m : ℕ) where
  y : Fin m → YSpace n
  a : Fin m → ℝ
  nn : ∀ i, 0 ≤ a i
  onb : Orthonormal ℝ (fun i => embed (axes n) (y i))
  eig : ∀ i j, bil q (y i) (y j) = if i = j then a i else 0

lemma Frame.ip_eq {q : RF n} (b : Frame q m) (i j : Fin m) :
    ip (valF (b.y i)) (valF (b.y j)) = if i = j then 1 else 0 := by
  rw [← emb_ip]
  exact orthonormal_iff_ite.mp b.onb i j

lemma diag_space {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ u v, A u v = A v u) (hn : ∀ u, 0 ≤ A u u) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
    ∃ a : Fin (Module.finrank ℝ V) → ℝ, (∀ i, 0 ≤ a i) ∧
      ∀ i j, A (b i) (b j) = if i = j then a i else 0 := by
  let T : V →ₗ[ℝ] V :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ V).symm (A x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (x y : V) : ⟪T x,y⟫ = A x y := InnerProductSpace.toDual_symm_apply
  have ht : T.IsSymmetric := by
    intro x y; rw [he, real_inner_comm (T y),he, hs]
  let b := ht.eigenvectorBasis rfl
  let a := ht.eigenvalues rfl
  have h (i j) : A (b i) (b j) = if i = j then a i else 0 := by
    have hh : T (b i) = (a i) • b i := ht.apply_eigenvectorBasis rfl i
    rw [← he,hh,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
    split <;> simp
  exact ⟨b,a,fun i => by simpa only [h,if_true] using hn (b i),h⟩

set_option maxHeartbeats 450000 in
lemma frame_cover {q : RF n} (hq : Strong (axes n) q) {s : Set (YSpace n)} (hs : s.Finite) :
    ∃ m : ℕ, ∃ b : Frame q m, s ⊆ Submodule.span ℝ (range b.y) := by
  let I := embed (axes n)
  let W := Submodule.span ℝ (I '' s)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (hs.image I)
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective I.toLinearMap
    (LinearMap.ker_eq_bot.mpr (emb_injective _))
  have hl (w : YSpace n) : R (I w) = w := DFunLike.congr_fun hR w
  have hm : W ≤ LinearMap.range I.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩
  let J : W →L[ℝ] YSpace n := LinearMap.toContinuousLinearMap (R.comp W.subtype)
  have hi (u : W) : I (J u) = u.1 := by
    change I (R u.1) = _
    obtain ⟨v,hv⟩ := hm u.2
    change I v = u.1 at hv
    rw [← hv,hl]
  let A := hq.clm.bilinearComp J J
  obtain ⟨e,a,ha,he⟩ := diag_space A (fun x y => bil_sym q (J x) (J y)) (fun x => hq.nn (J x))
  let b : Frame q (Module.finrank ℝ W) := {
    y := fun i => J (e i)
    a := a
    nn := ha
    onb := by
      apply orthonormal_iff_ite.mpr
      intro i j
      change ⟪I (J (e i)),I (J (e j))⟫ = _
      exact (congrArg₂ (inner ℝ) (hi (e i)) (hi (e j))).trans
        (orthonormal_iff_ite.mp e.orthonormal i j)
    eig := he }
  refine ⟨_,b,?_⟩
  intro w hw
  let v : W := ⟨I w,Submodule.subset_span (mem_image_of_mem I hw)⟩
  have hv : J v = w := hl w
  rw [← hv,← e.sum_repr v,map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (f := b.y) i))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace

lemma cs_ip {α : Type} [MeasureSpace α] {u v : α → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    ip u v ^ 2 ≤ sqI u * sqI v := by
  rw [← ip_two hu hv,← ltwo_sq hu,← ltwo_sq hv,← mul_pow]
  have hh := abs_real_inner_le_norm (ltwo u) (ltwo v)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

lemma sqI_ae {α : Type} [MeasureSpace α] {u v : α → ℝ} (h : u =ᵐ[volume] v) :
    sqI u = sqI v := by rw [sqI_ip,sqI_ip,ip_ae h h]

lemma sqI_lp {α : Type} [MeasureSpace α] (u : LTwo α) : sqI (u : α → ℝ) = ‖u‖^2 := by
  rw [sqI_ip,← ip_lp,real_inner_self_eq_norm_sq]

def pc (u : RF (n+1)) (r : RF n) (x : E3) := ip (yF u x) r
def pcG (g : RG (n+1)) (r : RF n) (i : Fin 3) := pc (g (ix n i)) r

lemma almost_y {u : RF (n+1)} (hu : MemLp u 2) : ∀ᵐ x, MemLp (yF u x) 2 := by
  have ht := mp_mem splitE_mp hu
  have he (x : E3) : sectionF (splitE n) u x = yF u x :=
    funext fun Y => congrArg u (splitE_apply (x,Y))
  simpa only [he] using ht

lemma almost_x {u : RF (n+1)} (hu : MemLp u 2) : ∀ᵐ Y, MemLp (xF u Y) 2 := by
  have ht := mp_mem (weave_mp 0) hu
  have he (Y : Conf n) : sectionF (weave 0) u Y = xF u Y :=
    funext fun x => congrArg u (splitE_apply (x,Y))
  simpa only [he] using ht

lemma pc_mem {u : RF (n+1)} {r : RF n} (hu : MemLp u 2) (hr : MemLp r 2) :
    MemLp (pc u r) 2 ∧ sqI (pc u r) ≤ sqI u * sqI r := by
  have hm : AEStronglyMeasurable (pc u r) := by
    have ha : AEStronglyMeasurable (fun z : E3 × Conf n => u (ins z.1 z.2))
        (volume.prod volume) := by
      simp_rw [← splitE_apply]
      exact (hu.comp_measurePreserving splitE_mp).1
    exact (ha.mul hr.1.comp_snd).integral_prod_right'
  have ht : IntegralPair (fun x => sqI (yF u x)) (sqI u) := split_y hu.integrable_sq
  have hb : (fun x => pc u r x ^ 2) ≤ᵐ[volume] fun x => sqI (yF u x) * sqI r :=
    (almost_y hu).mono fun x hx => cs_ip hx hr
  have hi : Integrable (fun x => pc u r x ^ 2) :=
    (ht.1.mul_const (sqI r)).mono' (hm.pow 2)
      (hb.mono (fun x hx => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (pc u r x)),Pi.pow_apply] using hx))
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi,?_⟩
  have he := integral_mono_ae hi (ht.1.mul_const (sqI r)) hb
  rwa [integral_mul_const,ht.2] at he

lemma pc_ip {u : RF (n+1)} {f : E3 → ℝ} {r : RF n}
    (hu : MemLp u 2) (hr : MemLp r 2) (hf : MemLp f 2) :
    ip u (tensorF f r) = ip (pc u r) f := by
  unfold ip
  rw [splitInt (imul hu (tensor_mem hf hr))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [tensor_ins,pc,ip,yF,← integral_mul_const]
  congr 1; funext Y; ring

lemma pc_tensor (f : E3 → ℝ) (u r : RF n) : pc (tensorF f u) r = fun x => f x * ip u r := by
  funext x
  simp only [pc,ip,yF,tensor_ins,mul_assoc,integral_const_mul]

lemma x_pair {u : RF (n+1)} {f : E3 → ℝ} {r : RF n}
    (hu : MemLp u 2) (hr : MemLp r 2) (hf : MemLp f 2) :
    ip (pc u r) f = ∫ Y, ip (xF u Y) f * r Y := by
  rw [← pc_ip hu hr hf,ip,← (split_x (imul hu (tensor_mem hf hr))).2]
  simp only [tensor_ins,ip,xF,← integral_mul_const,mul_assoc]

lemma pc_rh {u : RF (n+1)} {g : RG (n+1)} {r : RF n} (h : RW u g) (hr : MemLp r 2) :
    RH axis (pc u r) (pcG g r) := by
  refine ⟨(pc_mem h.1 hr).1,fun i => (pc_mem (h.2.1 _) hr).1,?_⟩
  intro f hf hc i
  have ht := rh_smooth axis hf hc
  change ip (pc u r) _ = -ip (pc (g (ix n i)) r) _
  rw [x_pair h.1 hr (ht.2.1 i), x_pair (h.2.1 _) hr ht.1, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [rw_x h] with Y hh
  rw [hh.ibp ht i,neg_mul]; rfl

lemma ae_yF {P : Conf (n+1) → Prop} (h : ∀ᵐ X, P X) :
    ∀ᵐ x : E3, ∀ᵐ Y : Conf n, P (ins x Y) := by
  have ha : ∀ᵐ z : E3 × Conf n ∂volume.prod volume, P (splitE n z) :=
    splitE_mp.quasiMeasurePreserving.ae h
  simpa only [splitE_apply] using Measure.ae_ae_of_ae_prod ha

lemma ae_xF {P : Conf (n+1) → Prop} (h : ∀ᵐ X, P X) :
    ∀ᵐ Y : Conf n, ∀ᵐ x : E3, P (ins x Y) := by
  have ha : ∀ᵐ z : E3 × Conf n ∂volume.prod volume, P (splitE n z) :=
    splitE_mp.quasiMeasurePreserving.ae h
  simpa only [splitE_apply,Prod.fst_swap,Prod.snd_swap] using Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)

lemma pc_ae {u w : RF (n+1)} {r s : RF n} (he : u =ᵐ[volume] w) (hf : r =ᵐ[volume] s) :
    pc u r =ᵐ[volume] pc w s := (ae_yF he).mono fun _ hx => ip_ae hx hf

lemma pc_sub {u w : RF (n+1)} {r : RF n} (hu : MemLp u 2) (hw : MemLp w 2) (hr : MemLp r 2) :
    pc (u-w) r =ᵐ[volume] pc u r - pc w r := by
  filter_upwards [almost_y hu, almost_y hw] with x hx hx'
  simp only [pc,ip,yF,Pi.sub_apply,sub_mul]
  exact integral_sub (imul hx hr) (imul hx' hr)

def projX (u : YSpace (n+1)) (r : RF n) (hr : MemLp r 2) : XSpace :=
  pack (pc_rh (hasH u) hr)
end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace
variable {p : E3 → ℝ} {q : RF n}

lemma x_tensor (hp : Fit (axes (n+1)) (xP n p))
    {u : RF (n+1)} {g : RG (n+1)} (hu : RW u g)
    {f : E3 → ℝ} {j : Fin 3 → E3 → ℝ} (hf : RH axis f j)
    {r : RF n} {k : RG n} (hr : RW r k) :
    xfm p u g (tensorF f r) (tensorG f j r k) = fm p (pc u r) (pcG g r) f j := by
  unfold xfm fm gw
  congr 1
  · exact Finset.sum_congr rfl fun i _ => pc_ip (hu.2.1 (ix n i)) hr.1 (hf.2.1 i)
  · unfold pw
    rw [splitInt (hp.prod hu (tensor_rw hf hr))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [tensor_ins,xP,ins0,pc,ip,yF,← integral_const_mul,← integral_mul_const]
    congr 1; funext Y; ring

lemma y_tensor (hq : Fit (axes (n+1)) (yP q))
    {f f' : E3 → ℝ} {j j' : Fin 3 → E3 → ℝ} (hf : RH axis f j) (hf' : RH axis f' j')
    {r r' : RF n} {k k' : RG n} (hr : RW r k) (hr' : RW r' k') :
    yfm q (tensorF f r) (tensorG f j r k) (tensorF f' r') (tensorG f' j' r' k') =
      ip f f' * fm q r k r' k' := by
  rw [← (y_integral hq (tensor_rw hf hr) (tensor_rw hf' hr')).2,ip,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [tyF,tyG]
  rw [fm_smul,fm_sym,fm_smul,fm_sym]; ring

lemma tensor_bil (m : Model p q) (f f' : XSpace) (r r' : YSpace n) :
    bil (both p q) (ten f r) (ten f' r') =
      bil p f f' * ⟪embed (axes n) r,embed (axes n) r'⟫ +
        ⟪embed axis f,embed axis f'⟫ * bil q r r' := by
  have h1 := tensor_rw (hasH f) (hasH r)
  have h2 := tensor_rw (hasH f') (hasH r')
  refine (bil_pack _ h1 h2).trans ((both_fm m.xl m.yl h1 h2).trans (congrArg₂ (·+·) ?_ ?_))
  · refine (x_integral m.xl h1 h2).2.symm.trans ?_
    rw [emb_ip,ip,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with Y
    simp only [txF,txG]
    rw [fm_smul,fm_sym,fm_smul,fm_sym,bil]; ring
  · rw [emb_ip]
    exact y_tensor m.yl (hasH f) (hasH f') (hasH r) (hasH r')

lemma tensor_ip (u : YSpace (n+1)) (f : XSpace) (r : YSpace n) :
    ⟪embed (axes (n+1)) u,embed (axes (n+1)) (ten f r)⟫ =
      ip (pc (valF u) (valF r)) (valF f) := by
  rw [emb_ip,ip_ae EventuallyEq.rfl (val_ten f r)]
  exact pc_ip (hasH u).1 (hasH r).1 (hasH f).1

lemma load_ten {F : RF (n+1)} (hF : MemLp F 2) (f : XSpace) (r : YSpace n) :
    ⟪ltwo F,embed (axes (n+1)) (ten f r)⟫ =
      ⟪ltwo (pc F (valF r)),embed axis f⟫ := by
  rw [ip_lp,ip_lp]
  change ip (ltwo F) (valF (ten f r)) = ip (ltwo (pc F (valF r))) (valF f)
  rw [ip_ae (ltwo_ae hF) (val_ten f r),ip_ae
    (ltwo_ae (pc_mem hF (hasH r).1).1) EventuallyEq.rfl]
  exact pc_ip hF (hasH r).1 (hasH f).1

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def byY (s : Set (YSpace n)) : Submodule ℝ (YSpace (n+1)) :=
  Submodule.span ℝ {u | ∃ f : XSpace, ∃ y ∈ s, u = ten f y}

lemma byY_mono {s t : Set (YSpace n)} (h : s ⊆ t) : byY s ≤ byY t := by
  apply Submodule.span_mono
  rintro _ ⟨f,y,hy,rfl⟩
  exact ⟨f,y,h hy,rfl⟩

lemma ten_mem (s : Set (YSpace n)) (f : XSpace) {v : YSpace n} (hv : v ∈ s) :
    ten f v ∈ byY s := Submodule.subset_span ⟨f,v,hv,rfl⟩

lemma finiteY {u : YSpace (n+1)} (h : u ∈ Submodule.span ℝ (tensors n)) :
    ∃ s : Set (YSpace n), s.Finite ∧ u ∈ byY s := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,v,rfl⟩ := hx
    exact ⟨{v},finite_singleton _,ten_mem _ f (mem_singleton _)⟩
  | zero => exact ⟨∅,finite_empty,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    exact ⟨s ∪ t,hs.union ht,Submodule.add_mem _ ((byY_mono subset_union_left) hx)
      ((byY_mono subset_union_right) hy)⟩
  | smul c _ _ hx =>
    obtain ⟨s,hs,hx⟩ := hx
    exact ⟨s,hs,Submodule.smul_mem _ c hx⟩

lemma ten_add (f : XSpace) (u v : YSpace n) :
    ten f (u+v) = ten f u + ten f v := by
  apply H_ext
  refine (val_ten _ _).trans ((tensor_ae EventuallyEq.rfl (val_add u v)).trans ?_)
  refine EventuallyEq.trans ?_ ((val_add _ _).trans ((val_ten f u).add (val_ten f v))).symm
  filter_upwards with X; simp [tensorF,mul_add]

lemma ten_smul (f : XSpace) (c : ℝ) (u : YSpace n) :
    ten f (c • u) = c • ten f u := by
  apply H_ext
  refine (val_ten _ _).trans ((tensor_ae EventuallyEq.rfl (val_smul c u)).trans ?_)
  refine EventuallyEq.trans ?_ ((val_smul c _).trans ((val_ten f u).const_smul c)).symm
  filter_upwards with X; simp [tensorF]; ring

lemma byY_span {s t : Set (YSpace n)} (hs : s ⊆ Submodule.span ℝ t) : byY s ≤ byY t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,v,hv,rfl⟩
  let L : YSpace n →ₗ[ℝ] YSpace (n+1) :=
    { toFun := ten f
      map_add' := ten_add f
      map_smul' := ten_smul f }
  have he : Submodule.span ℝ t ≤ (byY t).comap L :=
    Submodule.span_le.mpr (fun _ hx => ten_mem _ f hx)
  exact he (hs hv)

lemma byY_approx {q : RF n} (hq : Strong (axes n) q) (u : YSpace (n+1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m : ℕ, ∃ b : Frame q m, ∃ v ∈ byY (range b.y), ‖u - v‖ < ε := by
  obtain ⟨v,hv,he⟩ := Metric.mem_closure_iff.mp (dense_tensors u) ε hε
  obtain ⟨s,hs,hh⟩ := finiteY hv
  obtain ⟨m,b,hb⟩ := frame_cover hq hs
  exact ⟨m,b,v,byY_span hb hh,by rwa [dist_eq_norm] at he⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace
variable {p : E3 → ℝ} {q : RF n} {m : ℕ} {F : RF (n+1)}
def Driven (p : E3 → ℝ) (q : RF n) (F : RF (n+1)) (u : YSpace (n+1)) : Prop :=
  ∀ w : YSpace (n+1), bil (both p q) u w = ⟪ltwo F, embed (axes (n+1)) w⟫

lemma Sol.driven {u : RF (n+1)} {g : RG (n+1)} {e : ℝ} (h : Sol p q e u g) :
    Driven p q (source e u) (pack h.1) := by
  intro w
  have hh := bil_pack (both p q) h.1 (hasH w)
  rw [pack_eta] at hh
  rw [hh, h.2 (hasH w),ip_lp]
  exact ip_ae (ltwo_ae (source_mem h.1 e)).symm EventuallyEq.rfl

def Scalar (p : E3 → ℝ) (a : ℝ) (f : E3 → ℝ) (u : XSpace) : Prop :=
  ∀ w : XSpace, bil p u w + a * ⟪embed axis u, embed axis w⟫ = ⟪ltwo f,embed axis w⟫

def expand (b : Frame q m) (w : Fin m → XSpace) := ∑ i, ten (w i) (b.y i)
def Modes (p : E3 → ℝ) (F : RF (n+1)) (b : Frame q m) (w : Fin m → XSpace) :=
  ∀ i, Scalar p (b.a i) (pc F (valF (b.y i))) (w i)

def Gal (p : E3 → ℝ) (q : RF n) (F : RF (n+1)) (v : YSpace (n+1)) :=
  ∃ m : ℕ, ∃ b : Frame q m, ∃ w : Fin m → XSpace, Modes p F b w ∧ v = expand b w

lemma bil_sum {E ι J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Fintype ι] [Fintype J] {d : ι → E} {r : E → ℝ} (hr : Strong d r)
    (x : J → H d) (w : H d) : bil r (∑ i, x i) w = ∑ i, bil r (x i) w := by
  simp_rw [← hr.clm_eq, map_sum,ContinuousLinearMap.sum_apply]

lemma Frame.eip (b : Frame q m) (i j : Fin m) :
    ⟪embed (axes n) (b.y i),embed (axes n) (b.y j)⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp b.onb i j

lemma Mode_eval (M : Model p q) (b : Frame q m) (w : Fin m → XSpace) (i : Fin m) (f : XSpace) :
    bil (both p q) (expand b w) (ten f (b.y i)) =
    bil p (w i) f + b.a i * ⟪embed axis (w i),embed axis f⟫ := by
  have hp := M.full
  rw [expand,bil_sum hp,Finset.sum_eq_single i]
  · simp only [tensor_bil M,b.eig,b.eip,if_true,mul_one,one_mul,mul_comm]
  · intro j _ hji
    simp only [tensor_bil M,b.eig,b.eip,if_neg hji,mul_zero,add_zero]
  · simp

lemma expand_mem (b : Frame q m) (w : Fin m → XSpace) :
    expand b w ∈ byY (range b.y) := Submodule.sum_mem _ (fun i _ => ten_mem _ _ (mem_range_self i))

lemma gal_ortho (M : Model p q) (hF : MemLp F 2) {u : YSpace (n+1)} (hu : Driven p q F u)
    {b : Frame q m} {w : Fin m → XSpace} (hw : Modes p F b w)
    {v : YSpace (n+1)} (hv : v ∈ byY (range b.y)) :
    bil (both p q) (u - expand b w) v = 0 := by
  let B := M.full.clm (u - expand b w)
  have he : byY (range b.y) ≤ LinearMap.ker B.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f,_,⟨i,rfl⟩,rfl⟩
    change M.full.clm (u-expand b w) (ten f (b.y i)) = 0
    rw [map_sub,ContinuousLinearMap.sub_apply,M.full.clm_eq,M.full.clm_eq,
      Mode_eval M,hu,load_ten hF,hw i,sub_self]
  exact he hv

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

lemma Strong.best {p : E → ℝ} (hp : Strong d p) (u v w : H d)
    (h : bil p (u-w) (w-v) = 0) :
    ‖u-w‖^2/2 ≤ bil p (u-v) (u-v) := by
  have he : u-v = (u-w)+(w-v) := by abel
  rw [he,bil_add hp.1,bil_sym p (u-w),bil_sym p (w-v),bil_add hp.1,bil_add hp.1,
    bil_sym p (w-v) (u-w),h]
  linarith only [hp.lower (u-w),hp.nn (w-v)]

lemma small_close {x y K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (he : x^2/2 ≤ K*y^2) (hy : 0 ≤ y) (hb : y < ε/(2*K)) : x < ε := by
  have hk : 0 < K := by linarith
  have hh := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hb
  have hp := mul_self_lt_mul_self (mul_nonneg hy (show 0 ≤ 2*K by positivity)) hh
  have hn := mul_nonneg (sq_nonneg y) (show 0 ≤ 4*K^2-2*K by nlinarith)
  nlinarith

lemma gal_seq {p : E3 → ℝ} {q : RF n} (M : Model p q) {F : RF (n+1)} (hF : MemLp F 2)
    {u : YSpace (n+1)} (hu : Driven p q F u) :
    ∃ W : ℕ → YSpace (n+1), (∀ k, Gal p q F (W k)) ∧ Tendsto W atTop (𝓝 u) := by
  apply (mem_closure_iff_seq_limit (s := {v | Gal p q F v})).mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K,hK,hb⟩ := M.full.bounds
  have hk : 0 < K := by linarith
  obtain ⟨m,b,v,hv,he⟩ := byY_approx M.y u (show 0 < ε/(2*K) by positivity)
  choose w hw using fun i => M.x.solve (b.nn i) (ltwo (pc F (valF (b.y i))))
  refine ⟨expand b w,⟨m,b,w,hw,rfl⟩,?_⟩
  have ho := gal_ortho M hF hu (b := b) (w := w) hw
    (Submodule.sub_mem _ (expand_mem b w) hv)
  rw [dist_eq_norm]
  exact small_close hK hε ((M.full.best u v (expand b w) ho).trans (hb (u-v)).2)
    (norm_nonneg _) he

lemma Frame.bessel {m : ℕ} {q : RF n} (b : Frame q m) {F : RF (n+1)} (hF : MemLp F 2) :
    (∑ i, sqI (pc F (valF (b.y i)))) ≤ sqI F := by
  have hi : Integrable (fun x => sqI (yF F x)) := (split_y hF.integrable_sq).1
  have hh (i : Fin m) := (pc_mem hF (hasH (b.y i)).1).1.integrable_sq
  unfold sqI
  rw [← integral_finsetSum _ (fun i _ => hh i),← (split_y hF.integrable_sq).2]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hh i)) hi ?_
  filter_upwards [almost_y hF] with x hx
  have hb := b.onb.sum_inner_products_le (s := Finset.univ) (ltwo (yF F x))
  change _ ≤ sqI (yF F x)
  rw [← ltwo_sq hx]
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,real_inner_comm,ip_lp,ip_ae (ltwo_ae hx) EventuallyEq.rfl]
  rfl

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace
variable {r : RF n}

lemma proj_val (u : YSpace (n+1)) (hr : MemLp r 2) :
    valF (projX u r hr) =ᵐ[volume] pc (valF u) r := val_pack _

lemma proj_bound (u : YSpace (n+1)) (hr : MemLp r 2) :
    ‖projX u r hr‖^2 ≤ ‖u‖^2 * sqI r := by
  have h := hasH u
  rw [projX,H_sq_pack,H_sq,dir_split,add_mul, add_mul]
  apply add_le_add (pc_mem h.1 hr).2
  unfold dirSum
  rw [Finset.sum_mul]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Finset.sum_nonneg
    fun _ _ => sqI_nonneg _) (sqI_nonneg _))
  exact Finset.sum_le_sum fun i _ => (pc_mem (h.2.1 (ix n i)) hr).2

lemma proj_add (u v : YSpace (n+1)) (hr : MemLp r 2) :
    projX (u+v) r hr = projX u r hr + projX v r hr := by
  apply H_ext
  refine (proj_val _ _).trans ((pc_ae (val_add u v) EventuallyEq.rfl).trans ?_)
  refine EventuallyEq.trans ?_ ((val_add _ _).trans ((proj_val u hr).add (proj_val v hr))).symm
  filter_upwards [almost_y (hasH u).1,almost_y (hasH v).1] with x hx hy
  simp only [pc,ip,yF,Pi.add_apply,add_mul]
  exact integral_add (imul hx hr) (imul hy hr)

lemma proj_smul (u : YSpace (n+1)) (hr : MemLp r 2) (c : ℝ) :
    projX (c • u) r hr = c • projX u r hr := by
  apply H_ext
  refine (proj_val _ _).trans ((pc_ae (val_smul c u) EventuallyEq.rfl).trans ?_)
  refine EventuallyEq.trans ?_ ((val_smul c _).trans ((proj_val u hr).const_smul c)).symm
  filter_upwards with x
  simp only [pc,ip,yF,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

def projMap (hr : MemLp r 2) : YSpace (n+1) →L[ℝ] XSpace :=
  LinearMap.mkContinuous
    ({ toFun := fun u => projX u r hr
       map_add' := fun u v => proj_add u v hr
       map_smul' := fun c u => proj_smul u hr c } : YSpace (n+1) →ₗ[ℝ] XSpace)
    (Real.sqrt (sqI r)) (by
      intro u
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
      rw [mul_pow, Real.sq_sqrt (sqI_nonneg r),mul_comm]
      exact proj_bound u hr)

lemma proj_ten (f : XSpace) (v : YSpace n) (hr : MemLp r 2) :
    projMap hr (ten f v) = ip (valF v) r • f := by
  apply H_ext
  refine (proj_val (ten f v) hr).trans ((pc_ae (val_ten f v) EventuallyEq.rfl).trans ?_)
  rw [pc_tensor]
  refine EventuallyEq.trans ?_ (val_smul _ _).symm
  filter_upwards with x; simp [mul_comm]

lemma frame_r {q : RF n} {m : ℕ} (b : Frame q m) (hr : MemLp r 2) :
    ∑ i, ip (valF (b.y i)) r ^ 2 ≤ sqI r := by
  have hb := b.onb.sum_inner_products_le (s := Finset.univ) (ltwo r)
  rw [← ltwo_sq hr]
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,ip_lp,ip_ae EventuallyEq.rfl (ltwo_ae hr)]
  rfl

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace

lemma represent {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (T : U →L[ℝ] V) (hT : Function.Injective T) (L : U →L[ℝ] ℝ)
    {K : ℝ} (h : ∀ u, L u ^ 2 ≤ K * ‖T u‖^2) :
    ∃ F : V, ∀ u, L u = ⟪F,T u⟫ := by
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective T.toLinearMap
    (LinearMap.ker_eq_bot.mpr hT)
  have hl (w : U) : R (T w) = w := DFunLike.congr_fun hR w
  let S := LinearMap.range T.toLinearMap
  let g := L.toLinearMap.comp (R.comp S.subtype)
  have hb (v : S) : ‖g v‖ ≤ Real.sqrt K * ‖v‖ := by
    change ‖L (R v.1)‖ ≤ _ * ‖v.1‖
    obtain ⟨u,hu⟩ := v.2
    change T u = v.1 at hu
    rw [← hu,hl,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    simpa only [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (h u)
  obtain ⟨f,hf,_⟩ := exists_extension_norm_eq S (g.mkContinuous _ hb)
  refine ⟨(InnerProductSpace.toDual ℝ V).symm f,fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hu := hf ⟨T u,⟨u,rfl⟩⟩
  change f (T u) = L (R (T u)) at hu
  rwa [hl,eq_comm] at hu

variable {p : E3 → ℝ} {q : RF n} {m : ℕ} {F : RF (n+1)}

lemma Modal_cost (M : Model p q) (hF : MemLp F 2)
    {b : Frame q m} {w : Fin m → XSpace} (hw : Modes p F b w) (f : XSpace) :
    ∑ i, (bil p (w i) f)^2 ≤ sqI F * ‖embed axis f‖^2 := by
  let G := fun i => ltwo (pc F (valF (b.y i)))
  let R := fun i => G i - b.a i • embed axis (w i)
  have he (i : Fin m) : bil p (w i) f = ⟪R i,embed axis f⟫ := by
    rw [show R i = G i - b.a i • embed axis (w i) from rfl,inner_sub_left,real_inner_smul_left]
    exact eq_sub_of_add_eq (hw i f)
  have hr (i : Fin m) : ‖R i‖^2 ≤ ‖G i‖^2 := M.x.residual (b.nn i) (hw i)
  calc
    _ ≤ ∑ i, (sqI (pc F (valF (b.y i))) * ‖embed axis f‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he,← ltwo_sq (pc_mem hF (hasH (b.y i)).1).1]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (R i) (embed axis f)) 2
      rw [sq_abs,mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (b.bessel hF) (sq_nonneg _)

lemma Gal.proj_est (M : Model p q) (hF : MemLp F 2) {v : YSpace (n+1)}
    (hv : Gal p q F v) {r : RF n} (hr : MemLp r 2) (f : XSpace) :
    bil p (projMap hr v) f ^ 2 ≤ sqI r * sqI F * ‖embed axis f‖^2 := by
  obtain ⟨m,b,w,hw,rfl⟩ := hv
  rw [expand,map_sum,bil_sum M.x]
  simp_rw [proj_ten, bil_smul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [mul_assoc]
  exact mul_le_mul (frame_r b hr) (Modal_cost M hF hw f)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sqI_nonneg _)

def WeakScalar (p : E3 → ℝ) (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (F : E3 → ℝ) :=
  RH axis u g ∧ MemLp F 2 ∧
    ∀ {f : E3 → ℝ} {j : Fin 3 → E3 → ℝ}, RH axis f j → fm p u g f j = ip F f

theorem projected (M : Model p q) {u : RF (n+1)} {g : RG (n+1)} {e : ℝ}
    (h : Sol p q e u g) {r : RF n} (hr : MemLp r 2) :
    ∃ F : E3 → ℝ, WeakScalar p (pc u r) (pcG g r) F := by
  have hF := source_mem h.1 e
  obtain ⟨W,hw,ht⟩ := gal_seq M hF h.driven
  let L := M.x.clm (projMap hr (pack h.1))
  have hb (f : XSpace) : L f ^ 2 ≤ (sqI r * sqI (source e u)) * ‖embed axis f‖^2 := by
    have hc : Continuous (fun v : YSpace (n+1) => (M.x.clm (projMap hr v) f)^2) :=
      (((M.x.clm.continuous.comp (projMap hr).continuous).clm_apply continuous_const).pow 2)
    exact le_of_tendsto ((hc.tendsto _).comp ht) (Eventually.of_forall fun k =>
      (hw k).proj_est M hF hr f)
  obtain ⟨G,hG⟩ := represent (embed axis) (emb_injective _) L hb
  refine ⟨G,pc_rh h.1 hr,Lp.memLp G,?_⟩
  intro f j hf
  have hi := hG (pack hf)
  have he : projMap hr (pack h.1) = pack (pc_rh h.1 hr) := by
    apply H_ext
    exact (proj_val (pack h.1) hr).trans ((pc_ae (val_pack h.1) EventuallyEq.rfl).trans
      (val_pack _).symm)
  change M.x.clm (projMap hr (pack h.1)) (pack hf) = _ at hi
  rw [M.x.clm_eq,he,bil_pack,ip_lp] at hi
  exact hi.trans (ip_ae EventuallyEq.rfl (val_pack hf))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def Binary {A : Type} [MeasureSpace A] (b : A → ℝ) :=
  AEStronglyMeasurable b ∧ ∀ x, b x = 0 ∨ b x = 1

lemma Binary.mul_mem {A : Type} [MeasureSpace A] {b u : A → ℝ} (hb : Binary b)
    (hu : MemLp u 2) : MemLp (b*u) 2 := by
  refine hu.mono (hb.1.mul hu.1) ?_
  filter_upwards with x
  rcases hb.2 x with h | h <;> simp [h]

lemma Binary.xp {a : E3 → ℝ} (ha : Binary a) (n : ℕ) : Binary (xP n a) :=
  ⟨eval_meas ha.1 _,fun X => ha.2 _⟩
lemma Binary.yp {b : RF n} (hb : Binary b) : Binary (yP b) :=
  ⟨hb.1.comp_quasiMeasurePreserving (tail_qmp n),fun X => hb.2 _⟩

def Cut (a : E3 → ℝ) (b : RF n) (u : RF (n+1)) :=
  Binary a ∧ Binary b ∧ xP n a * u =ᵐ[volume] yP b * u

def truncG (a : E3 → ℝ) (b : RF n) (g : RG (n+1)) : RG (n+1) :=
  fun i => if i.1 = 0 then yP b * g i else xP n a * g i

variable {a : E3 → ℝ} {b : RF n} {u : RF (n+1)} {g : RG (n+1)}

lemma cut_y (a : E3 → ℝ) (u : RF (n+1)) (x : E3) :
    yF (xP n a * u) x = (a x) • yF u x := by
  funext Y; simp [yF,xP]
lemma cut_yg (a : E3 → ℝ) (b : RF n) (g : RG (n+1)) (x : E3) :
    yG (truncG a b g) x = (a x) • yG g x := by
  funext i Y; simp [truncG,yG,iy,yF,xP]

lemma cut_x (b : RF n) (u : RF (n+1)) (Y : Conf n) :
    xF (yP b * u) Y = (b Y) • xF u Y := by
  funext x; simp [xF,yP]
lemma cut_xg (a : E3 → ℝ) (b : RF n) (g : RG (n+1)) (Y : Conf n) :
    xG (truncG a b g) Y = (b Y) • xG g Y := by
  funext i x; simp [truncG,xG,ix,xF,yP]

lemma Cut.rw (h : Cut a b u) (hu : RW u g) :
    RW (xP n a * u) (truncG a b g) := by
  have ha := h.1.xp n
  have hb := h.2.1.yp
  refine rw_glue (ha.mul_mem hu.1) (fun i => ?_) ?_ ?_
  · unfold truncG; split
    · exact hb.mul_mem (hu.2.1 i)
    · exact ha.mul_mem (hu.2.1 i)
  · filter_upwards [rw_x hu,ae_xF h.2.2] with Y hY he
    have h1 : xF (xP n a * u) Y =ᵐ[volume] xF (yP b * u) Y := he
    rw [cut_x] at h1
    rw [cut_xg]
    exact (hY.smul (b Y)).congr h1.symm (fun _ => EventuallyEq.rfl)
  · filter_upwards [rw_y hu] with x hx
    rw [cut_y,cut_yg]; exact hx.smul _

lemma pc_cut (b : RF n) (u : RF (n+1)) (r : RF n) :
    pc (yP b * u) r = pc u (b*r) := by
  funext x
  simp only [pc,ip,yF,yP,Pi.mul_apply,tail_ins]
  congr 1; funext Y; ring

lemma pc_cut_x (a : E3 → ℝ) (u : RF (n+1)) (r : RF n) :
    pc (xP n a * u) r = a * pc u r := by
  funext x
  simp only [pc,cut_y,Pi.smul_apply,smul_eq_mul,ip,mul_assoc,integral_const_mul,Pi.mul_apply]

lemma pc_cut_g (a : E3 → ℝ) (b : RF n) (g : RG (n+1)) (r : RF n) :
    pcG (truncG a b g) r = pcG g (b*r) := by
  funext i
  simp only [pcG,truncG,ix,if_true,pc_cut]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {p : E3 → ℝ} {q : RF n} {f w g v : E3 → ℝ}
  {j k : Fin 3 → E3 → ℝ}

def LocalLaw (p : E3 → ℝ) :=
  ∀ {u : E3 → ℝ} {j : Fin 3 → E3 → ℝ} {F : E3 → ℝ}, WeakScalar p u j F →
    ∀ᵐ x, u x = 0 → F x = 0

lemma WeakScalar.sub (hp : Fit axis p) (h : WeakScalar p f j g) (h' : WeakScalar p w k v) :
    WeakScalar p (f-w) (j-k) (g-v) := by
  refine ⟨h.1.sub h'.1,h.2.1.sub h'.2.1,?_⟩
  intro φ t ht
  have he := fm_add hp h.1 (h'.1.smul (-1)) ht
  rw [fm_smul, h.2.2 ht,h'.2.2 ht] at he
  simp only [neg_one_smul,← sub_eq_add_neg,neg_one_mul] at he
  rw [he]
  simp only [ip,Pi.sub_apply,sub_mul]
  rw [integral_sub (imul h.2.1 ht.1) (imul h'.2.1 ht.1)]

lemma LocalLaw.mul (hl : LocalLaw p) (hp : Fit axis p)
    (h : WeakScalar p f j g) (h' : WeakScalar p w k v)
    {a : E3 → ℝ} (ha : Binary a) (he : a*f =ᵐ[volume] w) :
    v =ᵐ[volume] a*g := by
  filter_upwards [hl h',hl (h.sub hp h'),he] with x hx hx' he'
  simp only [Pi.mul_apply, Pi.sub_apply] at *
  rcases ha.2 x with h0 | h1
  · simp [h0] at he' ⊢
    exact hx he'.symm
  · rw [h1,one_mul] at he' ⊢
    exact (sub_eq_zero.mp (hx' (sub_eq_zero.mpr he'))).symm

def yAction (q : RF n) (u : RF (n+1)) (g : RG (n+1)) (r : RF n) (l : RG n) (x : E3) :=
  fm q (yF u x) (yG g x) r l

lemma y_action_int {u : RF (n+1)} {g : RG (n+1)} {r : RF n} {l : RG n}
    (M : Model p q) (hu : RW u g) (hr : RW r l) (hf : RH axis f j) :
    IntegralPair (fun x => yAction q u g r l x * f x)
      (yfm q u g (tensorF f r) (tensorG f j r l)) := by
  refine (y_integral M.yl hu (tensor_rw hf hr)).congr ?_
  filter_upwards with x
  simp only [tyF,tyG]
  rw [fm_sym,fm_smul,fm_sym,yAction,mul_comm]

lemma y_action_eq {u : RF (n+1)} {g : RG (n+1)} {r : RF n} {l : RG n} {e : ℝ}
    (M : Model p q) (h : Sol p q e u g) (hr : RW r l)
    {G : E3 → ℝ} (hs : WeakScalar p (pc u r) (pcG g r) G) :
    yAction q u g r l =ᵐ[volume] (pc (source e u) r - G) := by
  have hF := source_mem h.1 e
  have hm := (pc_mem hF hr.1).1.sub hs.2.1
  refine ae_eq_of_integral_contDiff_smul_eq
    (local_of_test fun φ hf hc => (y_action_int M h.1 hr (rh_smooth axis hf hc)).1)
    (hm.locallyIntegrable (by norm_num)) ?_
  intro φ hf hc
  have ht := test_rh axis (u := φ) ⟨hf,hc⟩
  have hw := tensor_rw ht hr
  have he := h.2 hw
  rw [both_fm M.xl M.yl h.1 hw,x_tensor M.xl h.1 ht hr, hs.2.2 ht,
    pc_ip hF hr.1 ht.1] at he
  have hi := (y_action_int M h.1 hr ht).2
  simp only [smul_eq_mul,mul_comm (φ _),Pi.sub_apply,sub_mul]
  rw [hi,integral_sub (imul (pc_mem hF hr.1).1 ht.1) (imul hs.2.1 ht.1)]
  unfold ip at he
  linarith only [he]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped RealInnerProductSpace

variable {p : E3 → ℝ} {q : RF n} {u : RF (n+1)} {g : RG (n+1)}
  {a : E3 → ℝ} {b : RF n} {e : ℝ}

lemma sol_tensors (M : Model p q) (hu : RW u g)
    (hh : ∀ {f : E3 → ℝ} {j : Fin 3 → E3 → ℝ} {r : RF n} {l : RG n},
      RH axis f j → RW r l → fm (both p q) u g (tensorF f r) (tensorG f j r l) =
        ip (source e u) (tensorF f r)) : Sol p q e u g := by
  let L := M.full.clm (pack hu) - (innerSL ℝ (ltwo (source e u))).comp (embed (axes (n+1)))
  have he (w : YSpace (n+1)) : L w = bil (both p q) (pack hu) w -
      ⟪ltwo (source e u),embed (axes (n+1)) w⟫ := rfl
  have hp : Submodule.span ℝ (tensors n) ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f,v,rfl⟩
    change L (ten f v) = 0
    rw [he,sub_eq_zero]
    refine (bil_pack _ hu (tensor_rw (hasH f) (hasH v))).trans ?_
    rw [hh (hasH f) (hasH v),ip_lp]
    exact ip_ae (ltwo_ae (source_mem hu e)).symm (val_ten f v).symm
  refine ⟨hu,?_⟩
  intro w j hw
  have hz : L (pack hw) = 0 := closure_minimal hp L.isClosed_ker (dense_tensors (pack hw))
  rw [he,sub_eq_zero,bil_pack,ip_lp] at hz
  exact hz.trans (ip_ae (ltwo_ae (source_mem hu e)) (val_pack hw))

lemma source_cut (e : ℝ) (a : E3 → ℝ) (u : RF (n+1)) :
    source e (xP n a * u) = xP n a * source e u := by
  funext X; simp only [source,Pi.mul_apply]; ring

lemma Cut.sol (hc : Cut a b u) (M : Model p q) (hl : LocalLaw p)
    (h : Sol p q e u g) : Sol p q e (xP n a * u) (truncG a b g) := by
  have h1 := hc.rw h.1
  apply sol_tensors M h1
  intro f j r l hf hr
  obtain ⟨G,hG⟩ := projected M h hr.1
  obtain ⟨G',hG'⟩ := projected M h (hc.2.1.mul_mem hr.1)
  have hpc : a * pc u r =ᵐ[volume] pc u (b*r) := by
    rw [← pc_cut_x, ← pc_cut]
    exact pc_ae hc.2.2 EventuallyEq.rfl
  have he := hl.mul M.x.1 hG hG' hc.1 hpc
  have hv := y_action_eq M h hr hG
  have hy := y_action_int M h1 hr hf
  have hx : fm p (pc (xP n a * u) r) (pcG (truncG a b g) r) f j = ip G' f := by
    rw [pc_cut_x,pc_cut_g]
    exact (fm_ae p hpc (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
      (fun _ => EventuallyEq.rfl)).trans (hG'.2.2 hf)
  rw [both_fm M.xl M.yl h1 (tensor_rw hf hr), x_tensor M.xl h1 hf hr,hx,← hy.2,
    pc_ip (source_mem h1 e) hr.1 hf.1,source_cut,pc_cut_x,ip,ip,
    ← integral_add (imul hG'.2.1 hf.1) hy.1]
  apply integral_congr_ae
  filter_upwards [he,hv] with x he' hv'
  simp only [yAction,cut_y,cut_yg,fm_smul,he',Pi.mul_apply]
  unfold yAction at hv'
  rw [hv',Pi.sub_apply]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def Column (p : E3 → ℝ) (q : RF n) :=
  ∀ {e : ℝ} {u : RF (n+1)} {g : RG (n+1)}, Sol p q e u g → (¬u =ᵐ[volume] 0) →
    ∀ᵐ x, ¬ yF u x =ᵐ[volume] 0

variable {p : E3 → ℝ} {q : RF n} {u : RF (n+1)} {g : RG (n+1)}
  {a w : E3 → ℝ} {b : RF n} {e c : ℝ}

lemma ext_meas (hw : AEStronglyMeasurable w) (n : ℕ) :
    AEStronglyMeasurable (extV w : RF n) := by
  have ht := Finset.aestronglyMeasurable_sum Finset.univ
    (fun i : Fin n => fun _ => eval_meas hw i)
  have he : (extV w : RF n) = ∑ i : Fin n, (fun X : Conf n => w (X i)) := by
    funext X; simp only [extV,Finset.sum_apply]
  rwa [he]

lemma Supported.cut (h : Supported w c u) (hw : AEStronglyMeasurable w)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, f x = 0 ∨ f x = 1) :
    Cut (f ∘ w) (fun Y => f (c - extV w Y)) u := by
  refine ⟨⟨(hf.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable,fun x => hb _⟩,
    ⟨(hf.comp_aemeasurable (aemeasurable_const.sub (ext_meas hw n).aemeasurable)).aestronglyMeasurable,
      fun Y => hb _⟩,?_⟩
  filter_upwards [h] with X hx
  by_cases he : u X = 0
  · simp only [Pi.mul_apply,he,mul_zero]
  have ht : w (X 0) + extV w (tail n X) = c :=
    (Fin.sum_univ_succ _).symm.trans (hx he)
  simp only [Pi.mul_apply,xP,yP, Function.comp_apply,show c - extV w (tail n X) = w (X 0) by linarith]

lemma Cut.binary_const (h : Cut a b u) (M : Model p q) (hl : LocalLaw p)
    (hc : Column p q) (hs : Sol p q e u g) (hu : ¬u =ᵐ[volume] 0) :
    (∀ᵐ x, a x = 0) ∨ ∀ᵐ x, a x = 1 := by
  by_cases he : xP n a * u =ᵐ[volume] 0
  · left
    filter_upwards [hc hs hu,ae_yF he] with x hx h1
    by_contra hn
    apply hx
    filter_upwards [h1] with Y hy
    simp only [Pi.mul_apply,xP,ins0,Pi.zero_apply] at hy
    exact (mul_eq_zero.mp hy).resolve_left hn
  · right
    filter_upwards [hc (h.sol M hl hs) he] with x hx
    apply (h.1.2 x).resolve_left
    intro hz
    apply hx
    rw [cut_y,hz,zero_smul]

lemma rational_cuts (w : E3 → ℝ)
    (cut : ∀ d : ℚ, (∀ᵐ x, w x ≤ (d:ℝ)) ∨ (∀ᵐ x, (d:ℝ) < w x)) :
    ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  let good (x : E3) := ∀ d : ℚ, (w x ≤ (d:ℝ)) ↔ ∀ᵐ y, w y ≤ (d:ℝ)
  have hg : ∀ᵐ x, good x := by
    unfold good
    apply ae_all_iff.mpr
    intro d
    rcases cut d with h | h
    · filter_upwards [h] with x hx; exact iff_of_true hx h
    · filter_upwards [h] with x hx
      refine iff_of_false (not_le_of_gt hx) (fun h' => ?_)
      obtain ⟨y,hy⟩ := (h.and h').exists
      exact (not_le_of_gt hy.1) hy.2
  obtain ⟨x,hx⟩ := hg.exists
  refine ⟨w x, ?_⟩
  filter_upwards [hg] with y hy
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hd') ((hy d).mpr ((hx d).mp hd.le))
  · by_contra! hlt
    obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hd') ((hx d).mpr ((hy d).mp hd.le))

theorem from_analytic
    (L : ∀ p, LiebClass p → Strong axis p → LocalLaw p)
    (C : ∀ {k : ℕ} {p : E3 → ℝ} {q : RF k}, Model p q → Column p q)
    {n : ℕ} {v w : E3 → ℝ} (hv : LiebClass v) (hw : LiebClass w)
    {ψ ψ' : State (n+1)} (h : IsGroundState v ψ) (h' : IsGroundState w ψ')
    (hd : density ψ =ᵐ[volume] density ψ') :
    ∃ c : ℝ, (fun x => v x-w x) =ᵐ[volume] fun _ => c := by
  obtain ⟨u,g,hu,h1,_,ha⟩ := common_component hv hw h h' hd
  obtain ⟨c,b,M⟩ := model_exists hv n
  apply rational_cuts (v-w)
  intro d
  let f : ℝ → ℝ := fun x => if x ≤ (d:ℝ) then 1 else 0
  have hf : Measurable f := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hb (x : ℝ) : f x = 0 ∨ f x = 1 := by unfold f; split <;> simp
  have ht := ha.cut ((lieb_meas hv).sub (lieb_meas hw)) hf hb
  rcases ht.binary_const M (L _ M.lieb M.x) (C M) (h1.sol hv c b) hu with he | he
  · right
    filter_upwards [he] with x hx
    simpa [f,lt_sub_iff_add_lt] using hx
  · left
    filter_upwards [he] with x hx
    simpa [f] using hx

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [Fintype ι] {d : ι → E}
open scoped RealInnerProductSpace

def Multi (d : ι → E) (φ : E → ℝ) :=
  ContDiff ℝ 1 φ ∧ MemLp φ ⊤ ∧ ∀ i, MemLp (dr (d i) φ) ⊤

lemma dr_cont {φ : E → ℝ} (h : ContDiff ℝ 1 φ) (v : E) : Continuous (dr v φ) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dr_diff {φ : E → ℝ} {m : WithTop ℕ∞} (h : ContDiff ℝ (m+1) φ) (v : E) :
    ContDiff ℝ m (dr v φ) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

lemma dr_smooth {φ : E → ℝ} (h : φ ∈ test E) (v : E) : dr v φ ∈ test E :=
  ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const,h.2.fderiv_apply ℝ _⟩

lemma dr_product {φ η : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η)
    (v x : E) : dr v (φ * η) x = φ x * dr v η x + η x * dr v φ x := by
  simp only [dr,fderiv_mul (hφ.differentiable one_ne_zero x) (hη.differentiable one_ne_zero x),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

lemma test_multi (d : ι → E) {φ : E → ℝ} (h : φ ∈ test E) : Multi d φ :=
  ⟨h.1.of_le (by simp),h.1.continuous.memLp_of_hasCompactSupport h.2,
    fun i => (dr_smooth h _).1.continuous.memLp_of_hasCompactSupport (dr_smooth h _).2⟩

def prodG (d : ι → E) (φ u : E → ℝ) (g : ι → E → ℝ) : ι → E → ℝ :=
  fun i x => φ x * g i x + dr (d i) φ x * u x

lemma mmul {α : Type} [MeasureSpace α] {a f : α → ℝ} (ha : MemLp a ⊤) (hf : MemLp f 2) :
    MemLp (a*f) 2 := hf.mul' ha

lemma RH.mult {u φ : E → ℝ} {g : ι → E → ℝ} (h : RH d u g) (hφ : Multi d φ) :
    RH d (φ*u) (prodG d φ u g) := by
  refine ⟨mmul hφ.2.1 h.1,fun i => (mmul hφ.2.1 (h.2.1 i)).add (mmul (hφ.2.2 i) h.1),?_⟩
  intro f hf hc i
  have hh := h.2.2 (φ*f) (hφ.1.mul hf) hc.mul_left i
  have hf2 : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hc
  have hi := imul (mmul hφ.2.1 h.1) (dr_mem hf hc (d i))
  have hj := imul (mmul (hφ.2.2 i) h.1) hf2
  have hk := imul (mmul hφ.2.1 (h.2.1 i)) hf2
  have he : (fun x => u x * dr (d i) (φ*f) x) =
      (fun x => (φ*u) x * dr (d i) f x + (dr (d i) φ * u) x * f x) := by
    funext x; simp only [dr_product hφ.1 hf,Pi.mul_apply]; ring
  have he' : (fun x => g i x * (φ*f) x) = fun x => (φ*g i) x * f x := by
    funext x; simp only [Pi.mul_apply]; ring
  rw [he,he',integral_add hi hj] at hh
  change _ = -∫ x, ((φ*g i) x + (dr (d i) φ*u) x)*f x
  simp only [add_mul]
  rw [integral_add hk hj]
  linarith only [hh]

def dCost (d : ι → E) (φ u : E → ℝ) := dirSum (fun i => dr (d i) φ * u)

def qcut (d : ι → E) (p φ u : E → ℝ) (g : ι → E → ℝ) :=
  fm p (φ*u) (prodG d φ u g) (φ*u) (prodG d φ u g)

lemma ims {p φ u : E → ℝ} {g : ι → E → ℝ} (hp : Fit d p) (hφ : Multi d φ) (h : RH d u g) :
    qcut d p φ u g =
    fm p u g (φ*(φ*u)) (prodG d φ (φ*u) (prodG d φ u g)) + dCost d φ u := by
  let k := prodG d φ u g
  let j := prodG d φ (φ*u) k
  have hk := h.mult hφ
  have hj := hk.mult hφ
  have he (i : ι) : ip (k i) (k i) = ip (g i) (j i) + sqI (dr (d i) φ * u) := by
    rw [sqI_ip,ip,ip,ip]
    have hm := mmul (hφ.2.2 i) h.1
    rw [← integral_add (imul (h.2.1 i) (hj.2.1 i)) (imul hm hm)]
    congr 1; funext x; simp only [k,j,prodG,Pi.mul_apply]; ring
  have ha : pw p (φ*u) (φ*u) = pw p u (φ*(φ*u)) := by
    unfold pw; congr 1; funext x; simp only [Pi.mul_apply]; ring
  change gw k k + pw p (φ*u) (φ*u) = gw g j + pw p u (φ*(φ*u)) + _
  simp only [gw,he,Finset.sum_add_distrib,ha,dCost,dirSum]
  ring

lemma qcut_nonneg {p φ u : E → ℝ} {g : ι → E → ℝ} (hp : Strong d p)
    (hφ : Multi d φ) (h : RH d u g) : 0 ≤ qcut d p φ u g := by
  rw [qcut,← bil_pack (p := p) (h.mult hφ) (h.mult hφ)]
  exact hp.nn _

lemma qcut_lower {p φ u : E → ℝ} {g : ι → E → ℝ} (hp : Strong d p)
    (hφ : Multi d φ) (h : RH d u g) :
    sqI (φ*u) + dirSum (prodG d φ u g) ≤ 2 * qcut d p φ u g := by
  obtain ⟨_,_,he⟩ := hp.2
  unfold qcut
  linarith only [(he (h.mult hφ)).1]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def core : ContDiffBump (0 : E3) := ⟨1,3/2,by norm_num,by norm_num⟩
def rescale (c : E3) (r : ℝ) (x : E3) := r⁻¹ • (x-c)
def bump (c : E3) (r : ℝ) : E3 → ℝ := core ∘ rescale c r

variable {c x : E3} {r : ℝ}

lemma core_test : (⇑core) ∈ test E3 := ⟨core.contDiff,core.hasCompactSupport⟩

lemma scaled_dist (hr : 0 < r) : dist (rescale c r x) 0 = dist x c / r := by
  rw [dist_zero_right,rescale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_eq_norm]
  ring

lemma bump_test (c : E3) (hr : 0 < r) : bump c r ∈ test E3 := by
  refine ⟨core.contDiff.comp (by unfold rescale; fun_prop),?_⟩
  exact core.hasCompactSupport.comp_homeomorph ((Homeomorph.subRight c).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_pos.mpr hr).ne'))

lemma bump_nn (c : E3) (r : ℝ) (x : E3) : 0 ≤ bump c r x := core.nonneg
lemma bump_le (c : E3) (r : ℝ) (x : E3) : bump c r x ≤ 1 := core.le_one

lemma bump_one (hr : 0 < r) (hx : dist x c ≤ r) : bump c r x = 1 := by
  apply core.one_of_mem_closedBall
  rw [Metric.mem_closedBall,scaled_dist hr]
  exact (div_le_one hr).mpr hx

lemma bump_zero (hr : 0 < r) (hx : 3/2*r ≤ dist x c) : bump c r x = 0 := by
  apply core.zero_of_le_dist
  rw [scaled_dist hr]
  exact (le_div_iff₀ hr).mpr hx

lemma bump_inner (hr : 0 < r) (hx : dist x c < r) :
    bump c r =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hx)] with y hy
  exact bump_one hr (Metric.mem_ball.mp hy).le

lemma bump_outer (hr : 0 < r) (hx : 2*r ≤ dist x c) :
    bump c r =ᶠ[𝓝 x] fun _ => 0 := by
  have ht : 3/2*r < dist x c := by linarith
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds ht)] with y hy
  exact bump_zero hr (le_of_lt hy)

lemma dr_const_near {a : ℝ} {f : E3 → ℝ} (he : f =ᶠ[𝓝 x] fun _ => a) (v : E3) :
    dr v f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  have hh : f =ᶠ[𝓝 y] fun _ => a := hy
  rw [dr,hh.fderiv_eq,fderiv_const_apply]
  rfl

lemma dr_rescale {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (v : E3) (c : E3) (r : ℝ) :
    dr v (f ∘ rescale c r) = r⁻¹ • (dr v f ∘ rescale c r) := by
  funext y
  have hR : HasFDerivAt (rescale c r) (r⁻¹ • ContinuousLinearMap.id ℝ E3) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).const_smul r⁻¹
  rw [dr,((hf.differentiable one_ne_zero _).hasFDerivAt.comp y hR).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul]
  rfl

lemma dr_scale_const {φ : E3 → ℝ} (h : ContDiff ℝ 1 φ) (v : E3) (k : ℝ) :
    dr v (k • φ) = k • dr v φ := by
  funext y
  rw [dr,((h.differentiable one_ne_zero y).hasFDerivAt.const_smul k).fderiv]
  rfl

lemma test_bound {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A → ℝ}
    (hf : f ∈ test A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |f x| ≤ K := by
  obtain ⟨K,hK⟩ := ((hf.2.isCompact_range hf.1.continuous).image
    (continuous_abs (G := ℝ))).bddAbove
  refine ⟨K, (abs_nonneg (f 0)).trans (hK ?_),fun x => hK ?_⟩
  · exact ⟨_,mem_range_self 0,rfl⟩
  · exact ⟨_,mem_range_self x,rfl⟩

lemma core_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : Fin 3) (z : E3),
    |dr (axis i) core z| ≤ C ∧ |dr (axis i) (dr (axis i) core) z| ≤ C := by
  choose k hk he using fun i : Fin 3 => test_bound (dr_smooth core_test (axis i))
  choose l hl hm using fun i : Fin 3 => test_bound (dr_smooth (dr_smooth core_test (axis i)) (axis i))
  have a := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hk i)
  have b := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hl i)
  refine ⟨1 + (∑ i, k i) + ∑ i, l i,?_,fun i z => ?_⟩
  · linarith
  have h1 := Finset.single_le_sum (f := k) (fun j _ => hk j) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := l) (fun j _ => hl j) (Finset.mem_univ i)
  constructor <;> linarith [he i z, hm i z]

def D0 : ℝ := Classical.choose core_bound
lemma d0_ge : 1 ≤ D0 := (Classical.choose_spec core_bound).1
lemma d0_pos : 0 < D0 := lt_of_lt_of_le one_pos d0_ge

lemma bump_d (c x : E3) (hr : 0 < r) (i : Fin 3) :
    |dr (axis i) (bump c r) x| ≤ D0/r := by
  have h1 : ContDiff ℝ 1 (⇑core) := core_test.1.of_le (by simp)
  rw [bump,dr_rescale h1,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((Classical.choose_spec core_bound).2 i _).1 (by positivity)

lemma bump_dd (c x : E3) (hr : 0 < r) (i : Fin 3) :
    |dr (axis i) (dr (axis i) (bump c r)) x| ≤ D0/r^2 := by
  have h1 : ContDiff ℝ 1 (⇑core) := core_test.1.of_le (by simp)
  have h2 : ContDiff ℝ 1 (dr (axis i) core) := (dr_smooth core_test _).1.of_le (by simp)
  have h3 := h2.comp (show ContDiff ℝ 1 (rescale c r) by unfold rescale; fun_prop)
  rw [bump,dr_rescale h1,dr_scale_const h3,dr_rescale h2,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),← mul_assoc,
    ← sq,inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((Classical.choose_spec core_bound).2 i _).2 (by positivity)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
def vol3 : ℝ := volume.real (ball (0 : E3) 1)
lemma vol3_pos : 0 < vol3 := by
  unfold vol3
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma vol3_closed (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = r^3 * vol3 := by
  simp [Measure.addHaar_real_closedBall volume c hr,vol3,E3]

def area (f : E3 → ℝ) (c : E3) (r : ℝ) := ∫ x in closedBall c r, f x

lemma area_nn {f : E3 → ℝ} (h : ∀ x, 0 ≤ f x) (c : E3) (r : ℝ) :
    0 ≤ area f c r := integral_nonneg h

lemma diff_area {f : E3 → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun r => area (fun y => |f y-f x|) x r / r^3) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  have ht := hx (l := 𝓝[>] 0) (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [hr.le])
  have hp := vol3_pos
  refine (show Tendsto (fun r => (⨍ y in closedBall x r, ‖f y - f x‖) * vol3)
    (𝓝[>] 0) (𝓝 0) by simpa using ht.mul_const vol3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [setAverage_eq,vol3_closed x hr.le,smul_eq_mul,area]
  simp only [Real.norm_eq_abs]; field_simp

lemma diff_avg {f : E3 → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun r => area f x r / r^3) (𝓝[>] 0) (𝓝 (f x*vol3)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 1] with x hx
  have ht := hx (l := 𝓝[>] 0) (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [hr.le])
  have hp := vol3_pos
  refine (ht.mul_const vol3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [id,setAverage_eq,vol3_closed x hr.le,smul_eq_mul,area]
  field_simp

def ballCut (a : E3 → ℝ) (c : E3) (r : ℝ) := (closedBall c r).indicator a

lemma ballCut_bin {a : E3 → ℝ} (h : Binary a) (c : E3) (r : ℝ) : Binary (ballCut a c r) := by
  refine ⟨h.1.indicator measurableSet_closedBall,fun x => ?_⟩
  by_cases hx : x ∈ closedBall c r
  · simpa only [ballCut,indicator_of_mem hx] using h.2 x
  · simp [ballCut,hx]

lemma Binary.top {α : Type} [MeasureSpace α] {a : α → ℝ} (ha : Binary a) : MemLp a ⊤ := by
  apply memLp_top_of_bound ha.1 1
  filter_upwards with x
  rcases ha.2 x with hx|hx <;> simp [hx]

lemma Binary.nn {α : Type} [MeasureSpace α] {a : α → ℝ} (ha : Binary a) (x : α) : 0 ≤ a x :=
  (ha.2 x).elim (fun h => h.ge) fun h => h.ge.trans' zero_le_one

lemma ballCut_mem {a : E3 → ℝ} (h : Binary a) (c : E3) (r : ℝ) (p : ℝ≥0∞) :
    MemLp (ballCut a c r) p := by
  haveI : IsFiniteMeasure (volume.restrict (closedBall c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact (memLp_indicator_iff_restrict measurableSet_closedBall).mpr
    ((h.top.restrict _).mono_exponent le_top)

lemma ballCut_cube {a : E3 → ℝ} (h : Binary a) (c : E3) (r : ℝ) :
    pn (3/2) (ballCut a c r) ^ 3 = area a c r ^ 2 := by
  have he (x : E3) : ‖ballCut a c r x‖ ^ ((3/2 : ℝ≥0∞).toReal) = ballCut a c r x := by
    rcases (ballCut_bin h c r).2 x with hx|hx <;>
      norm_num [hx, ENNReal.toReal_div,Real.zero_rpow]
  have h1 : (3/2 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
  have ha : 0 ≤ area a c r := area_nn h.nn _ _
  rw [pn,(ballCut_mem h c r (3/2)).eLpNorm_eq_integral_rpow_norm h1 (by finiteness)]
  simp_rw [he,ballCut,integral_indicator measurableSet_closedBall]
  unfold area at *
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha]
  norm_num [ENNReal.toReal_div]

def Thin (a : E3 → ℝ) (c : E3) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), pn (3/2) (ballCut a c r) ≤ δ * r^2

lemma thin_ae {a : E3 → ℝ} (h : Binary a) :
    ∀ᵐ c, a c = 0 → Thin a c := by
  filter_upwards [diff_avg (h.top.locallyIntegrable le_top)] with c hc ha δ hd
  rw [ha,zero_mul] at hc
  have ht := (hc.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < δ^3 by
    rw [zero_pow two_ne_zero]; positivity))
  filter_upwards [self_mem_nhdsWithin,ht] with r (hr : 0 < r) (hh : (area a c r / r^3)^2 < δ^3)
  apply (pow_le_pow_iff_left₀ (pn_nonneg _) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [ballCut_cube h, mul_pow,← pow_mul]
  rw [div_pow, ← pow_mul] at hh
  exact ((div_lt_iff₀ (by positivity : 0 < r^(3*2))).mp hh).le

def flag {A : Type} (u : A → ℝ) (x : A) : ℝ := if u x = 0 then 0 else 1

lemma flag_binary {A : Type} [MeasureSpace A] {u : A → ℝ} (h : AEStronglyMeasurable u) :
    Binary (flag u) := by
  have hf : Measurable (fun y : ℝ => if y = 0 then (0:ℝ) else 1) :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  exact ⟨(hf.comp_aemeasurable h.aemeasurable).aestronglyMeasurable,fun x => by
    unfold flag; split <;> simp⟩

lemma ball_sob {u : E3 → ℝ} {j : Fin 3 → E3 → ℝ} (hu : RH axis u j)
    {a : E3 → ℝ} (ha : Binary a) (he : ∀ᵐ x, a x * u x = u x) (c : E3) (r : ℝ) :
    area (fun x => u x^2) c r ≤ pn (3/2) (ballCut a c r) * (Sob * dirSum j) := by
  letI := holder3
  obtain ⟨h6,hb⟩ := sobolev hu
  have hh := (bound_mul (ballCut_mem ha c r (3/2)) (mem_sq3 h6)).2
  rw [pn_sq3] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (mul_le_mul_of_nonneg_left hb (pn_nonneg _)))
  rw [area,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hz : x ∈ closedBall c r
  · rw [ballCut,indicator_of_mem hz, indicator_of_mem hz,sq,← mul_assoc,hx]
    exact (abs_of_nonneg (mul_self_nonneg _)).symm
  · simp [ballCut,hz]

lemma ball_sob_cut {u : E3 → ℝ} {j : Fin 3 → E3 → ℝ} (hu : RH axis u j)
    {a : E3 → ℝ} (ha : Binary a) (he : ∀ᵐ x, a x * u x = u x) (c : E3) {r : ℝ} (hr : 0 < r) :
    area (fun x => u x^2) c r ≤ pn (3/2) (ballCut a c r) *
      (Sob * dirSum (prodG axis (bump c r) u j)) := by
  have hm := hu.mult (test_multi axis (bump_test c hr))
  have hh := ball_sob hm ha (by
    filter_upwards [he] with x hx
    rw [Pi.mul_apply,mul_left_comm,hx]) c r
  refine le_trans (le_of_eq ?_) hh
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  simp only [Pi.mul_apply,bump_one hr (mem_closedBall.mp hx),one_mul]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def dy (k : ℕ) : ℝ := (1/2)^k

lemma dy_pos (k : ℕ) : 0 < dy k := by unfold dy; positivity
lemma dy_double (k : ℕ) : 2*dy (k+1) = dy k := by unfold dy; rw [pow_succ]; ring

lemma dy_zero : Tendsto dy atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma dy_right : Tendsto dy atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨dy_zero,Eventually.of_forall dy_pos⟩

lemma half_seq {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k)
    (hs : ∀ᶠ k in atTop, u (k+1) ≤ 1/2 * u k) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  have he (k : ℕ) : u (k+K) ≤ dy k * u K := by
    induction k with
    | zero => simp [dy]
    | succ k ih =>
      rw [Nat.succ_add]
      have hh := hK (k+K) (by omega)
      refine hh.trans ?_
      unfold dy at *
      rw [pow_succ]
      linarith
  have ht : Tendsto (fun k => dy k * u K) atTop (𝓝 0) := by
    simpa only [zero_mul] using dy_zero.mul_const (u K)
  exact (tendsto_add_atTop_iff_nat K).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun k => h0 _) he)

def Flat (M : ℝ → ℝ) := ∀ L : ℕ, Tendsto (fun k => M (dy k) / (dy k)^L) atTop (𝓝 0)

lemma flat_alg {s c r m : ℝ} (L : ℕ) (hs : 0 < s) (hc : 0 < c) (hr : 0 < r) :
    1/(4*s*c*2^L)*r^2 * (2*s * (c * m / r^2)) / r^L = 1/2 * (m/(2*r)^L) := by
  rw [mul_pow]
  field_simp
  <;> ring

lemma flat_of_step {M Q θ : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hM : ∀ r, 0 ≤ M r) (hθ : ∀ r, 0 ≤ θ r)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), θ r ≤ δ*r^2)
    (h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), M r ≤ θ r * (2*Sob * Q r))
    (h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r ≤ C * M (2*r) / r^2) : Flat M := by
  intro L
  refine half_seq (u := fun k => M (dy k) / (dy k)^L)
    (fun k => div_nonneg (hM _) (pow_nonneg (dy_pos k).le _)) ?_
  let δ : ℝ := 1/(4*Sob*C*2^L)
  have hp := sob_pos
  have hd : 0 < δ := by unfold δ; positivity
  have hh : ∀ᶠ k in atTop, θ (dy (k+1)) ≤ δ*(dy (k+1))^2 ∧
      M (dy (k+1)) ≤ θ (dy (k+1)) * (2*Sob * Q (dy (k+1))) ∧
      Q (dy (k+1)) ≤ C * M (2*dy (k+1)) / (dy (k+1))^2 :=
    (dy_right.comp (tendsto_add_atTop_nat 1)).eventually ((ht δ hd).and (h1.and h2))
  filter_upwards [hh] with k hk
  let r := dy (k+1)
  have hr : 0 < r := dy_pos _
  have he : M r ≤ δ*r^2 * (2*Sob * (C * M (2*r) / r^2)) := by
    refine hk.2.1.trans ?_
    have hv := hM (2*r)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk.2.2
      (by positivity : 0 ≤ 2*Sob)) (hθ r)).trans (mul_le_mul_of_nonneg_right hk.1 (by positivity))
  rw [← dy_double k]
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ r^L)).trans_eq
    (flat_alg L hp hC hr)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {c : E3} {r : ℝ} {f u : E3 → ℝ}

lemma area_global (c : E3) (r : ℝ) (hf : ∀ x, r ≤ dist x c → f x = 0) :
    area f c r = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    hf x (not_le.mp (mt mem_closedBall.mpr hx)).le)

lemma area_const (c : E3) (hr : 0 ≤ r) (z : ℝ) :
    area (fun _ => z) c r = r^3 * vol3 * z := by
  rw [area,setIntegral_const,vol3_closed c hr,smul_eq_mul]

lemma area_mono {g : E3 → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : IntegrableOn g (closedBall c r))
    (hle : ∀ x, f x ≤ g x) : area f c r ≤ area g c r :=
  integral_mono_of_nonneg (Eventually.of_forall hf) hg (Eventually.of_forall hle)

lemma area_mono_const (hf : ∀ x, 0 ≤ f x) (c : E3) (hr : 0 ≤ r) {z : ℝ}
    (hle : ∀ x, f x ≤ z) : area f c r ≤ r^3*vol3*z :=
  (area_mono hf (integrableOn_const measure_closedBall_lt_top.ne) hle).trans_eq (area_const c hr z)

def mBall (u : E3 → ℝ) := area (fun x => u x^2)

lemma mBall_nn (u : E3 → ℝ) (c : E3) (r : ℝ) : 0 ≤ mBall u c r :=
  area_nn (fun _ => sq_nonneg _) _ _

lemma mBall_cut (u : E3 → ℝ) (c : E3) (r : ℝ) :
    sqI (ballCut u c r) = mBall u c r := by
  rw [mBall,area,← integral_indicator measurableSet_closedBall,sqI]
  congr 1; funext x
  by_cases hx : x ∈ closedBall c r <;> simp [ballCut,hx]

lemma mBall_bound (hu : MemLp u 2) {D : ℝ} (hf : ∀ x, f x ^ 2 ≤ D)
    (hs : ∀ x, r ≤ dist x c → f x = 0) : sqI (f*u) ≤ D * mBall u c r := by
  rw [sqI,← area_global c r (by intro x hx; simp [hs x hx]),mBall,area,area,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun x => sq_nonneg _))
    ((hu.integrable_sq.const_mul _).integrableOn)
  filter_upwards with x
  rw [Pi.mul_apply,mul_pow]; exact mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)

lemma bump_sq (c x : E3) (r : ℝ) : bump c r x ^ 2 ≤ 1 :=
  pow_le_one₀ (bump_nn c r x) (bump_le c r x)

lemma db_zero (hr : 0 < r) {x : E3} (hx : 2*r ≤ dist x c) (i : Fin 3) :
    dr (axis i) (bump c r) x = 0 :=
  (dr_const_near (bump_outer hr hx) (axis i)).eq_of_nhds

lemma bump_sq_d (c x : E3) (hr : 0 < r) (i : Fin 3) :
    dr (axis i) (bump c r) x ^ 2 ≤ (D0/r)^2 :=
  sq_le_sq.mpr ((bump_d c x hr i).trans (le_abs_self _))

lemma cost_bound (hu : MemLp u 2) (c : E3) (hr : 0 < r) :
    dCost axis (bump c r) u ≤ 3 * D0^2 * mBall u c (2*r) / r^2 := by
  unfold dCost dirSum
  refine (Finset.sum_le_sum (fun i _ => mBall_bound hu (fun x => bump_sq_d c x hr i)
    (fun x hx => db_zero hr hx i))).trans_eq ?_
  simp [Finset.sum_const]
  <;> ring

lemma bump_norm (c : E3) (hr : 0 < r) (h1 : r ≤ 1) :
    sqI (bump c r) + dirSum (fun i => dr (axis i) (bump c r))
      ≤ 8 * vol3 * (1+3*D0^2)*r := by
  have h2 : 0 ≤ 2*r := by positivity
  have hi : sqI (bump c r) ≤ (2*r)^3*vol3*1 := by
    rw [sqI,← area_global c (2*r) (by intro x hx; simp [(bump_outer hr hx).eq_of_nhds])]
    exact area_mono_const (fun x => sq_nonneg _) _ h2 (fun x => bump_sq c x r)
  have hj (i : Fin 3) : sqI (dr (axis i) (bump c r)) ≤ (2*r)^3*vol3*(D0/r)^2 := by
    rw [sqI,← area_global c (2*r) (by intro x hx; simp [db_zero hr hx i])]
    exact area_mono_const (fun x => sq_nonneg _) _ h2 (fun x => bump_sq_d c x hr i)
  refine (add_le_add hi (Finset.sum_le_sum (fun i _ => hj i))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  calc
    _ = 8 * vol3 * (r^2+3*D0^2)*r := by field_simp; ring
    _ ≤ _ := by have hp := vol3_pos; gcongr; exact pow_le_one₀ hr.le h1

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {c : E3} {r : ℝ} {u F p : E3 → ℝ} {g : Fin 3 → E3 → ℝ}

lemma bump_integral_le (c : E3) (hr : 0 < r) :
    r^3 * vol3 ≤ ∫ x, bump c r x := by
  have hb := bump_test c hr
  have hi := hb.1.continuous.integrable_of_hasCompactSupport hb.2 (μ := volume)
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := closedBall c r) hi
    (Eventually.of_forall (bump_nn c r)))
  rw [← mul_one (r^3 * vol3),← area_const c hr.le 1]
  exact setIntegral_congr_fun measurableSet_closedBall (fun x hx => (bump_one hr (mem_closedBall.mp hx)).symm)

lemma probe_error (hF : MemLp F 2) (c : E3) (hr : 0 < r) :
    |F c| * (r/2)^3 * vol3 - |ip F (bump c (r/2))| ≤ area (fun y => |F y-F c|) c r := by
  have hr' : 0 < r/2 := by positivity
  let b := bump c (r/2)
  have hb := bump_test c hr'
  have hi : Integrable b := hb.1.continuous.integrable_of_hasCompactSupport hb.2
  have hk : MemLp b 2 := (test_rh axis hb).1
  have he := bump_integral_le c hr'
  have hn : 0 ≤ ∫ x, b x := integral_nonneg (bump_nn _ _)
  have hf : IntegrableOn (fun y => |F y-F c|) (closedBall c r) :=
    ((hF.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const (F c))).integrableOn_isCompact
      (isCompact_closedBall c r) |>.abs
  rw [mul_assoc]
  have ht := abs_sub_abs_le_abs_sub (F c * ∫ x, b x) (ip F b)
  have hu : |F c * (∫ x, b x) - ip F b| ≤ area (fun y => |F y-F c|) c r := by
    rw [ip,← integral_const_mul,← integral_sub (hi.const_mul _) (imul hF hk)]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← area_global c r (by
      intro x hx
      have hz : b x = 0 := (bump_outer hr' (by linarith : 2*(r/2) ≤ dist x c)).eq_of_nhds
      simp [hz])]
    refine area_mono (fun _ => abs_nonneg _) hf ?_
    intro x
    rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (show 0 ≤ b x from bump_nn _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (bump_le _ _ _)
  have hl := ht.trans hu
  rw [abs_mul,abs_of_nonneg hn] at hl
  exact (sub_le_sub (mul_le_mul_of_nonneg_left he (abs_nonneg _)) le_rfl).trans hl

lemma probe_fm (p : E3 → ℝ) (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (c : E3) (hr : 0 < r) :
    fm p (bump c r * u) (prodG axis (bump c r) u g) (bump c (r/2))
      (fun i => dr (axis i) (bump c (r/2))) =
    fm p u g (bump c (r/2)) (fun i => dr (axis i) (bump c (r/2))) := by
  have hr' : 0 < r/2 := by positivity
  unfold fm gw pw
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    unfold ip; congr 1; funext x
    rcases lt_or_ge (dist x c) r with hx|hx
    · simp only [prodG,(bump_inner hr hx).eq_of_nhds,
        (dr_const_near (bump_inner hr hx) (axis i)).eq_of_nhds,one_mul,zero_mul,add_zero]
    · simp [db_zero hr' (by linarith : 2*(r/2) ≤ dist x c) i]
  · congr 1; funext x
    rcases le_or_gt (dist x c) r with hx|hx
    · simp [bump_one hr hx]
    · simp [bump_zero hr' (by linarith : 3/2*(r/2) ≤ dist x c)]

def bQ (p u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (c : E3) (r : ℝ) :=
  qcut axis p (bump c r) u g

lemma probe_upper (hp : Strong axis p) (hw : WeakScalar p u g F) (c : E3) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ip F (bump c (r/2)) ^ 2 ≤ bQ p u g c r * (C*r) := by
  obtain ⟨K,hK,hk⟩ := hp.2
  have hv := vol3_pos
  have h0 : 0 < K := by linarith
  refine ⟨K*(4*vol3*(1+3*D0^2)),by positivity,fun r hr h1 => ?_⟩
  have ht := test_multi axis (bump_test c hr)
  have hr' : 0 < r/2 := by positivity
  have hf := test_rh axis (bump_test c hr')
  have hg := hw.1.mult ht
  have hb := hp.cs (pack hg) (pack hf)
  rw [bil_pack,bil_pack,bil_pack,probe_fm p u g c hr, hw.2.2 hf] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (qcut_nonneg hp ht hw.1))
  refine (hk hf).2.trans ((mul_le_mul_of_nonneg_left
    (bump_norm c hr' (by linarith)) h0.le).trans_eq ?_)
  ring

lemma probe_lower (hp : Strong axis p) (hw : WeakScalar p u g F)
    (hF : F c ≠ 0) (he : Tendsto (fun r => area (fun y => |F y-F c|) c r / r^3)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), b*r^5 ≤ bQ p u g c r := by
  obtain ⟨C,hC,hb⟩ := probe_upper hp hw c
  let a := |F c| * vol3/16
  have hv := vol3_pos
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2/C,by positivity,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds ha),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hh (hr : 0 < r) (h1 : r < 1)
  have hl : area (fun y => |F y-F c|) c r < a*r^3 :=
    (div_lt_iff₀ (by positivity : 0 < r^3)).mp hh
  have hm : a*r^3 ≤ |ip F (bump c (r/2))| := by
    unfold a at *
    linarith only [hl,probe_error hw.2.1 c hr]
  have hs : (a*r^3)^2 ≤ bQ p u g c r * (C*r) :=
    (sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < a*r^3)]; exact hm)).trans (hb r hr h1.le)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < C*r)).mp
  exact le_trans (le_of_eq (by field_simp)) hs

lemma force_ip (hF : MemLp F 2) (hu : MemLp u 2) (c : E3) (hr : 0 < r) :
    ip F (bump c r * (bump c r * u)) ^ 2 ≤ mBall F c (2*r) * mBall u c (2*r) := by
  let b := bump c r
  have hb := (test_multi axis (bump_test c hr)).2.1
  have hm := mmul hb (mmul hb hu)
  have hk : MemLp (ballCut F c (2*r)) 2 := hF.indicator measurableSet_closedBall
  have hi : ip F (b*(b*u)) = ip (ballCut F c (2*r)) (b*(b*u)) := by
    unfold ip; congr 1; funext x
    by_cases hx : x ∈ closedBall c (2*r)
    · rw [ballCut,indicator_of_mem hx]
    · have hz : b x = 0 := (bump_outer hr (not_le.mp (mt mem_closedBall.mpr hx)).le).eq_of_nhds
      simp [hz]
  rw [hi,← mBall_cut]
  refine (cs_ip hk hm).trans (mul_le_mul_of_nonneg_left ?_ (sqI_nonneg _))
  rw [← mul_assoc]
  refine (mBall_bound (D := 1) hu ?_ ?_).trans_eq (one_mul _)
  · intro x; rw [Pi.mul_apply,mul_pow]
    exact mul_le_one₀ (bump_sq c x r) (sq_nonneg _) (bump_sq c x r)
  · intro x hx; simp [(bump_outer hr hx).eq_of_nhds]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {c : E3} {r : ℝ} {u F p : E3 → ℝ} {g : Fin 3 → E3 → ℝ}

lemma ims_alg {a b C r M Q T : ℝ} (hm : 0 ≤ M) (hr : 0 < r) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < C) (hl : b*r^5 ≤ Q) (hu : Q ≤ T + C*M/r^2)
    (hs : T^2 ≤ a*r^3*M) : Q ≤ (2*C+4*a/b)*M/r^2 := by
  rw [add_mul,add_div]
  by_cases hx : Q ≤ 2*C*M/r^2
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hl
  have ht : Q ≤ 2*T := by
    rw [mul_assoc (2:ℝ),mul_div_assoc] at hx
    linarith
  have hi : b*r^5*Q ≤ 4*(a*r^3*M) :=
    calc
      _ ≤ Q^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hl hq.le
      _ ≤ (2*T)^2 := pow_le_pow_left₀ hq.le ht 2
      _ ≤ _ := by linarith
  refine le_add_of_nonneg_of_le (by positivity) ?_
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < b*r^5)).mp
  exact hi.trans_eq (by field_simp)

lemma tendsto_double : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (2:ℝ),?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact show 0 < 2*x by positivity

lemma upper_step (hp : Strong axis p) (hw : WeakScalar p u g F)
    {b : ℝ} (hb : 0 < b) (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), b*r^5 ≤ bQ p u g c r)
    (he : Tendsto (fun r => mBall F c r / r^3) (𝓝[>] 0) (𝓝 (F c^2*vol3))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), bQ p u g c r ≤ C * mBall u c (2*r) / r^2 := by
  have hv := vol3_pos
  have hd := d0_pos
  let A := F c^2 * vol3+1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2*(3 * D0^2)+4*(8*A)/b,by positivity,?_⟩
  have ht := (he.comp tendsto_double).eventually (gt_mem_nhds (show F c^2*vol3 < A by unfold A; linarith))
  filter_upwards [ht,hl,self_mem_nhdsWithin] with r ht' hl' (hr : 0 < r)
  have hf : mBall F c (2*r) ≤ 8*A*r^3 := by
    have hh : mBall F c (2*r)/(2*r)^3 < A := ht'
    exact ((div_lt_iff₀ (by positivity : 0 < (2*r)^3)).mp hh).le.trans_eq (by ring)
  have hm := mBall_nn u c (2*r)
  have hs := (force_ip hw.2.1 hw.1.1 c hr).trans (mul_le_mul_of_nonneg_right hf hm)
  refine ims_alg hm hr (by positivity) hb (by positivity) hl' ?_ hs
  have hφ := test_multi axis (bump_test c hr)
  rw [bQ,ims hp.1 hφ hw.1,hw.2.2 ((hw.1.mult hφ).mult hφ)]
  exact add_le_add le_rfl (cost_bound hw.1.1 c hr)

lemma flat_absurd {M Q : ℝ → ℝ} {C b : ℝ} (hb : 0 < b) (hc : 0 < C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), b*r^5 ≤ Q r)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), Q r ≤ C * M (2*r) / r^2)
    (hf : Flat M) : False := by
  have hs := (dy_right.comp (tendsto_add_atTop_nat 1)).eventually (hl.and hu)
  have he := (hf 7).eventually (gt_mem_nhds (by positivity : 0 < b/(128*C)))
  obtain ⟨k,hk,he'⟩ := (hs.and he).exists
  let r := dy (k+1)
  have hr : 0 < r := dy_pos _
  have h0 : b*r^5 ≤ C * M (2*r) / r^2 := hk.1.trans hk.2
  rw [le_div_iff₀ (by positivity : 0 < r^2)] at h0
  change M (dy k) / (dy k)^7 < b/(128*C) at he'
  rw [← dy_double k] at he'
  have h1 : M (2*r) / (2*r)^7 < b/(128*C) := he'
  field_simp at h1
  linarith only [h0,h1]

lemma sob_shift {A D Q s : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s) (hd : D ≤ 2 * Q) :
    A*(s*D) ≤ A*(2*s*Q) := by
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hd hs

def θBall (a : E3 → ℝ) (c : E3) (r : ℝ) := pn (3/2) (ballCut a c r)

lemma θnn (a : E3 → ℝ) (c : E3) (r : ℝ) : 0 ≤ θBall a c r := pn_nonneg _

lemma flat_sob {a : E3 → ℝ} {M Q : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hM : ∀ r, 0 ≤ M r)
    (hx : Thin a c) (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), Q r ≤ C * M (2*r)/r^2)
    (hs : ∀ r, 0 < r → M r ≤ θBall a c r * (2*Sob * Q r)) : Flat M := by
  refine flat_of_step hC hM (θnn a c) hx ?_ hh
  exact mem_of_superset self_mem_nhdsWithin (fun {r} hr => hs r hr)

lemma local_proof (p : E3 → ℝ) (_hl : LiebClass p) (hp : Strong axis p) : LocalLaw p := by
  intro u g F hw
  have ha := flag_binary hw.1.1.1
  filter_upwards [thin_ae ha,diff_avg hw.2.1.integrable_sq.locallyIntegrable,
    diff_area (hw.2.1.locallyIntegrable (by norm_num))] with c ht he hE hu
  by_contra hf
  obtain ⟨b,hb,hl⟩ := probe_lower hp hw hf hE
  obtain ⟨C,hc,hh⟩ := upper_step hp hw hb hl he
  have hx : Thin (flag u) c := ht (by simp [flag,hu])
  apply flat_absurd (M := mBall u c) (Q := bQ p u g c) hb hc hl hh
  refine flat_sob hc (mBall_nn u c) hx hh ?_
  intro r hr
  have hy : ∀ᵐ x, flag u x * u x = u x := by
    filter_upwards with x; unfold flag; split <;> simp [*]
  have hd := (le_add_of_nonneg_left (sqI_nonneg (bump c r * u))).trans
    (qcut_lower hp (test_multi axis (bump_test c hr)) hw.1)
  exact (ball_sob_cut hw.1 ha hy c hr).trans (sob_shift
    (θnn (flag u) c r) sob_pos.le hd)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}

lemma dr_xP (h : ContDiff ℝ 1 φ) (v : Conf (n+1)) (X : Conf (n+1)) :
    dr v (xP n φ) X = dr (v 0) φ (X 0) := by
  change fderiv ℝ (φ ∘ headX n) X v = _
  rw [fderiv_comp X (h.differentiable one_ne_zero _) ((headX n).differentiable _),
    ContinuousLinearMap.fderiv]
  rfl

lemma dr_xp_ix (h : ContDiff ℝ 1 φ) (n : ℕ) (a : Fin 3) :
    dr (axes (n+1) (ix n a)) (xP n φ) = xP n (dr (axis a) φ) := by
  funext X; rw [dr_xP h]; simp [ix,axes,dir,axis,xP]

lemma dr_xp_iy (h : ContDiff ℝ 1 φ) (i : Idx n) :
    dr (axes (n+1) (iy i)) (xP n φ) = 0 := by
  funext X; rw [dr_xP h]; simp [iy,axes,dir,dr]

lemma xp_top (h : φ ∈ test E3) (n : ℕ) : MemLp (xP n φ) ⊤ := by
  obtain ⟨K,_,hK⟩ := test_bound h
  apply memLp_top_of_bound (eval_meas h.1.continuous.aestronglyMeasurable 0) K
  exact Eventually.of_forall (fun X => by rw [Real.norm_eq_abs]; exact hK _)

lemma xp_multi (h : φ ∈ test E3) (n : ℕ) : Multi (axes (n+1)) (xP n φ) := by
  have hh := (test_multi axis h).1
  refine ⟨hh.comp (headX n).contDiff,xp_top h n,?_⟩
  rintro ⟨i,a⟩
  cases i using Fin.cases with
  | zero =>
    rw [show ((0:Fin (n+1)),a) = ix n a from rfl,dr_xp_ix hh]
    exact xp_top (dr_smooth h _) _
  | succ i =>
    rw [show (i.succ,a) = iy (i,a) from rfl,dr_xp_iy hh]; exact MemLp.zero

lemma xp_x (u : RF (n+1)) (φ : E3 → ℝ) (Y : Conf n) :
    xF (xP n φ * u) Y = φ * xF u Y := by
  funext x; simp [xF,xP]

lemma xp_xg (u : RF (n+1)) (g : RG (n+1)) (h : ContDiff ℝ 1 φ) (Y : Conf n) :
    xG (prodG (axes (n+1)) (xP n φ) u g) Y = prodG axis φ (xF u Y) (xG g Y) := by
  funext a x; simp only [xG,xF,prodG,dr_xp_ix h,xP,ins0]

lemma xp_yg (u : RF (n+1)) (g : RG (n+1)) (h : ContDiff ℝ 1 φ) (x : E3) :
    yG (prodG (axes (n+1)) (xP n φ) u g) x = φ x • yG g x := by
  funext i Y; simp [yG,yF,prodG,dr_xp_iy h,xP]

lemma sq_zero {A : Type} [MeasureSpace A] {f : A → ℝ} (h : MemLp f 2) :
    sqI f = 0 ↔ f =ᵐ[volume] 0 := by
  rw [sqI,integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) h.integrable_sq]
  simp only [EventuallyEq,Pi.zero_apply,sq_eq_zero_iff]

def ρ (u : RF (n+1)) (x : E3) := sqI (yF u x)

lemma ρ_pair (hu : MemLp u 2) : IntegralPair (ρ u) (sqI u) := split_y hu.integrable_sq

lemma ρ_mul (a : E3 → ℝ) (u : RF (n+1)) (x : E3) :
    ρ (xP n a * u) x = a x ^ 2 * ρ u x := by
  rw [ρ,ρ,cut_y,sqI,sqI]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

lemma ρ_flag (hu : MemLp u 2) : xP n (flag (ρ u)) * u =ᵐ[volume] u := by
  have ha := flag_binary (ρ_pair hu).1.1
  have ht := ((ha.xp n).mul_mem hu).sub hu
  suffices he : xP n (flag (ρ u)) * u - u =ᵐ[volume] 0 by
    filter_upwards [he] with X hx; exact sub_eq_zero.mp hx
  rw [← sq_zero ht,← (ρ_pair ht).2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have he : yF (xP n (flag (ρ u)) * u - u) x = flag (ρ u) x • yF u x - yF u x := by
    rw [← cut_y]; rfl
  rw [ρ,he,flag,Pi.zero_apply]
  split
  · rename_i hh
    simpa [ρ,sqI] using hh
  · simp [sqI]

def mCol (u : RF (n+1)) := area (ρ u)
lemma mCol_nn (u : RF (n+1)) (c : E3) (r : ℝ) : 0 ≤ mCol u c r :=
  area_nn (fun _ => sqI_nonneg _) _ _

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}

def disk (c : E3) (r : ℝ) := ballCut (fun _ => 1) c r
lemma disk_bin (c : E3) (r : ℝ) : Binary (disk c r) :=
  ballCut_bin ⟨aestronglyMeasurable_const,fun _ => Or.inr rfl⟩ _ _

lemma sq_x (hu : MemLp u 2) : IntegralPair (fun Y => sqI (xF u Y)) (sqI u) :=
  split_x hu.integrable_sq

lemma disk_mass (hu : MemLp u 2) (c : E3) (r : ℝ) :
    sqI (xP n (disk c r) * u) = mCol u c r := by
  rw [← (ρ_pair (((disk_bin c r).xp n).mul_mem hu)).2,mCol,area,
    ← integral_indicator measurableSet_closedBall]
  congr 1; funext x
  rw [ρ_mul]
  by_cases hx : x ∈ closedBall c r <;> simp [disk,ballCut,hx]

lemma mCol_pair (hu : MemLp u 2) (c : E3) (r : ℝ) :
    IntegralPair (fun Y => mBall (xF u Y) c r) (mCol u c r) := by
  rw [← disk_mass hu]
  apply (sq_x (((disk_bin c r).xp n).mul_mem hu)).congr
  filter_upwards with Y
  rw [xp_x,← mBall_cut]
  congr 1; funext x
  by_cases hx : x ∈ closedBall c r <;> simp [disk,ballCut,hx]

lemma mCol_bound (hφ : φ ∈ test E3) (hu : MemLp u 2) {D : ℝ}
    (hf : ∀ x, φ x^2 ≤ D) (hs : ∀ x, r ≤ dist x c → φ x = 0) :
    sqI (xP n φ * u) ≤ D*mCol u c r := by
  rw [← (ρ_pair (mmul (xp_top hφ n) hu)).2,mCol,area,← integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c r)
    (f := ρ (xP n φ * u)) (by
      intro x hx; rw [ρ_mul,hs _ (not_le.mp (mt mem_closedBall.mpr hx)).le]; simp)]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun x => sqI_nonneg _))
    ((ρ_pair hu).1.const_mul D).integrableOn ?_
  filter_upwards with x
  rw [ρ_mul]; exact mul_le_mul_of_nonneg_right (hf x) (sqI_nonneg _)

lemma xp_cost (hu : MemLp u 2) (c : E3) (hr : 0 < r) :
    dCost (axes (n+1)) (xP n (bump c r)) u ≤ 3*D0^2*mCol u c (2*r)/r^2 := by
  have ht := bump_test c hr
  have hφ := (test_multi axis ht).1
  rw [dCost,dir_split]
  have hz (i : Idx n) : sqI (dr (axes (n+1) (iy i)) (xP n (bump c r)) * u) = 0 := by
    rw [dr_xp_iy hφ,zero_mul]; simp [sqI]
  simp only [dirSum,Function.comp_apply,hz, Finset.sum_const_zero,add_zero,dr_xp_ix hφ]
  refine (Finset.sum_le_sum (fun i _ => mCol_bound (dr_smooth ht _) hu
    (fun x => bump_sq_d c x hr i) (fun x hx => db_zero hr hx i))).trans_eq ?_
  simp [Finset.sum_const]; ring

def gCol (g : RG (n+1)) (c : E3) (r : ℝ) := ∑ a, mCol (g (ix n a)) c r

lemma gCol_nn (g : RG (n+1)) (c : E3) (r : ℝ) : 0 ≤ gCol g c r :=
  Finset.sum_nonneg fun _ _ => mCol_nn _ _ _

lemma gCol_le (hu : RW u g) (c : E3) (hr : 0 < r) :
    gCol g c r ≤ dirSum (prodG (axes (n+1)) (xP n (bump c r)) u g ∘ ix n) := by
  have ht := bump_test c hr
  have hφ := (test_multi axis ht).1
  have hj := hu.mult (xp_multi ht n)
  apply Finset.sum_le_sum; intro i _
  rw [← disk_mass (hu.2.1 _)]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    ((hj.2.1 (ix n i)).integrable_sq)
  filter_upwards [((Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => (volume : Measure E3)) 0).ae
    (show ∀ᵐ x, dist x c ≠ r by
      exact ae_iff.mpr (by simpa [sphere] using (Measure.addHaar_sphere volume c r))))] with X hx
  by_cases hz : X 0 ∈ closedBall c r
  · have hb := bump_inner hr (lt_of_le_of_ne (mem_closedBall.mp hz) hx)
    simp only [Pi.mul_apply,Function.comp_apply,prodG,dr_xp_ix hφ,xP, disk,ballCut,
      indicator_of_mem hz,hb.eq_of_nhds,(dr_const_near hb (axis i)).eq_of_nhds,
      one_mul,zero_mul,add_zero,le_refl]
  · simp only [Pi.mul_apply,xP, disk,ballCut,indicator_of_notMem hz,zero_mul]
    exact (by norm_num : (0:ℝ)^2 ≤ 0).trans (sq_nonneg _)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}

def xQ (p : E3 → ℝ) (q : RF n) (u : RF (n+1)) (g : RG (n+1)) (c : E3) (r : ℝ) :=
  qcut (axes (n+1)) (both p q) (xP n (bump c r)) u g

lemma source_bound (h : RW u g) (e : ℝ) (hφ : φ ∈ test E3) :
    ip (source e u) (xP n φ * (xP n φ * u)) ≤ |e| * sqI (xP n φ * u) := by
  have ht := xp_top hφ n
  have hm := mmul ht h.1
  rw [ip,sqI,← integral_const_mul]
  apply integral_mono (imul (source_mem h e) (mmul ht hm)) (hm.integrable_sq.const_mul _)
  intro X
  simp only [source,Pi.mul_apply]
  calc
    _ = (e - inter n X) * (xP n φ X * u X)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sub_le_self _ (inter_nn X)).trans (le_abs_self _)) (sq_nonneg _)

lemma xQ_upper (M : Model p q) (h : Sol p q e u g) (c : E3) (hr : 0 < r) (h1 : r ≤ 1) :
    xQ p q u g c r ≤ (|e| + 3*D0^2) * mCol u c (2*r) / r^2 := by
  have ht := bump_test c hr
  have hφ := xp_multi ht n
  rw [xQ,ims M.full.1 hφ h.1,h.2 ((h.1.mult hφ).mult hφ),add_mul,add_div]
  refine add_le_add ((source_bound h.1 e ht).trans ?_) (xp_cost h.1.1 c hr)
  have hh := mCol_bound ht h.1.1 (fun x => bump_sq c x r)
    (fun x hx => (bump_outer hr (show 2*r ≤ dist x c from hx)).eq_of_nhds)
  rw [one_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg e)).trans ?_
  exact le_div_self (mul_nonneg (abs_nonneg _) (mCol_nn _ _ _)) (by positivity) (pow_le_one₀ hr.le h1)

lemma xQ_lower (M : Model p q) (h : RW u g) (c : E3) (hr : 0 < r) :
    dirSum (prodG (axes (n+1)) (xP n (bump c r)) u g ∘ ix n) ≤ 2*xQ p q u g c r := by
  have hh := qcut_lower M.full (xp_multi (bump_test c hr) n) h
  rw [dir_split] at hh
  exact (le_add_of_nonneg_right (dirSum_nonneg _)).trans ((le_add_of_nonneg_left
    (sqI_nonneg _)).trans hh)

lemma mCol_sob (M : Model p q) (h : RW u g) (c : E3) (hr : 0 < r) :
    mCol u c r ≤ θBall (flag (ρ u)) c r * (2*Sob*xQ p q u g c r) := by
  have ht := bump_test c hr
  have hk := h.mult (xp_multi ht n)
  have hx := (test_multi axis ht).1
  have hj := IntegralPair.sum (fun i : Fin 3 => sq_x (hk.2.1 (ix n i)))
  have hh : IntegralPair (fun Y => dirSum (xG (prodG (axes (n+1))
      (xP n (bump c r)) u g) Y)) (dirSum (prodG (axes (n+1)) (xP n (bump c r)) u g ∘ ix n)) := hj
  have hz := θnn (flag (ρ u)) c r
  refine le_trans ?_ (sob_shift hz sob_pos.le (xQ_lower M h c hr))
  apply (mCol_pair h.1 c r).le ((hh.scale Sob).scale (θBall (flag (ρ u)) c r))
  filter_upwards [rw_x h,ae_xF (ρ_flag h.1)] with Y hy he
  have he' : ∀ᵐ x, flag (ρ u) x * xF u Y x = xF u Y x := by
    simpa only [Pi.mul_apply,xP,ins0,xF] using he
  simp only [xp_xg u g hx]
  exact ball_sob_cut hy (flag_binary (ρ_pair h.1).1.1) he' c hr

lemma flat_column (M : Model p q) (h : Sol p q e u g) :
    ∀ᵐ c, yF u c =ᵐ[volume] 0 → Flat (mCol u c) := by
  filter_upwards [thin_ae (flag_binary (ρ_pair h.1.1).1.1),rw_y h.1] with c hc hy hz
  have he : ρ u c = 0 := (sq_zero hy.1).mpr hz
  have hD := d0_pos
  refine flat_sob (Q := xQ p q u g c) (C := |e| + 3*D0^2) (by positivity)
    (mCol_nn u c) (hc (by simp [flag,he])) ?_ (fun _ hr => mCol_sob M h.1 c hr)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with r (hr : 0 < r) (h1 : r < 1)
  exact xQ_upper M h c hr h1.le

lemma flat_shift {M : ℝ → ℝ} (h : Flat M) (L : ℕ) :
    Tendsto (fun k => M (2*dy k)/(dy k)^L) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hd : Tendsto (fun k => (2:ℝ)^L * (M (dy k)/(dy k)^L)) atTop (𝓝 0) := by
    simpa using (h L).const_mul ((2:ℝ)^L)
  refine hd.congr fun k => ?_
  rw [← dy_double k,mul_pow]
  field_simp

lemma g_flat (M : Model p q) (h : Sol p q e u g) (hf : Flat (mCol u c)) :
    Flat (gCol g c) := by
  intro L
  let C := |e| + 3*D0^2
  have hh : Tendsto (fun k => 2*C * (mCol u c (2*dy k)/(dy k)^(L+2))) atTop (𝓝 0) := by
    simpa using (flat_shift hf (L+2)).const_mul (2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun k => div_nonneg (gCol_nn _ _ _) (pow_nonneg (dy_pos k).le _)) ?_
  intro k
  have hr := dy_pos k
  have h1 : dy k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu := (gCol_le h.1 c hr).trans ((xQ_lower M h.1 c hr).trans
    (mul_le_mul_of_nonneg_left (xQ_upper M h c hr h1) (by norm_num : (0:ℝ) ≤ 2)))
  refine (div_le_div_of_nonneg_right hu (pow_nonneg hr.le L)).trans_eq ?_
  dsimp only [C]
  rw [pow_add]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

def ν (l : ℕ) : ℝ := l+1/2
lemma ν_pos (l : ℕ) : 0 < ν l := by unfold ν; positivity

def high : ℕ := 1000000000000000000
structure Scale where
  T : ℕ
  hi : high ≤ T
  a : ℝ
  pos : 0 ≤ a

namespace Scale
def τ (R : Scale) : ℝ := R.T
lemma large (R : Scale) : 1000000000000000000 ≤ R.τ := by
  unfold τ; exact_mod_cast R.hi
lemma one (R : Scale) : 1 ≤ R.τ := by linarith [R.large]
lemma big (R : Scale) : 0 < R.τ := lt_of_lt_of_le one_pos R.one
def rad (R : Scale) (t : ℝ) : ℝ := R.a * Real.exp (2*t)
lemma rad_nn (R : Scale) (t : ℝ) : 0 ≤ R.rad t :=
  mul_nonneg R.pos (Real.exp_pos _).le
end Scale

structure Mode where
  R : Scale
  l : ℕ

namespace Mode
variable (m : Mode) (t : ℝ)
def τ := m.R.τ
def q := Real.sqrt ((ν m.l)^2 + m.R.rad t)
def y := m.R.rad t / m.q t
def B := m.τ-m.q t
def D := m.τ+m.q t
def b := Real.sqrt (1+max (m.τ-ν m.l) 0)
def K := Real.sqrt (m.B t^2 + m.b^2)
def W := m.D t * m.K t
def s := m.B t / m.K t
def w := m.D t * m.s t

/-- The angular frequencies on the three-dimensional logarithmic cylinder are half integers. -/
theorem angular_gap (n l : ℕ) :
    (n : ℝ) + 1 / 2 ≤ (l : ℝ) + 1 / 2 ∨
      (l : ℝ) + 1 / 2 + 1 / 2 ≤ (n : ℝ) := by
  rcases le_or_gt n l with h | h
  · left
    exact add_le_add_left (by exact_mod_cast h) _
  · right
    have h' : (l : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith

/-- At a resonance the missing square comes from the increasing spectral potential.
Here b² = 1 + (τ-ν)₊, q = √(ν² + a exp(2t)), and y = dq/dt. -/
theorem near_resonance {τ ν q b y : ℝ}
    (gap : τ + 1 / 2 ≤ ν ∨ ν + 1 / 2 ≤ τ)
    (hq : ν ≤ q) (hb : 0 ≤ b) (hb2 : b^2 = 1 + max (τ-ν) 0)
    (hy : q-ν ≤ y) (h : 64 * (τ-q)^2 < b^2) :
    b^2 ≤ 6 * y := by
  have ha : b ≤ b^2 := by
    have h1 : 1 ≤ b^2 := by linarith [le_max_right (τ-ν) (0 : ℝ)]
    nlinarith [sq_nonneg (b-1)]
  have he : τ - q < b/8 := by
    by_contra! h'
    nlinarith
  rcases gap with hgap | hgap
  · rw [max_eq_right (by linarith : τ-ν ≤ 0)] at hb2
    nlinarith [show 1/2 ≤ q-τ by linarith]
  · rw [max_eq_left (by linarith : 0 ≤ τ-ν)] at hb2
    linarith

lemma t1 : 1 ≤ m.τ := m.R.one
lemma tp : 0 < m.τ := m.R.big
lemma qp : 0 < m.q t := by
  have h := m.R.rad_nn t
  have hv := ν_pos m.l
  unfold q; positivity
lemma q2 : m.q t^2 = ν m.l ^ 2 + m.R.rad t :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (m.R.rad_nn t))
lemma vq : ν m.l ≤ m.q t := by
  nlinarith only [m.qp t,m.q2 t,m.R.rad_nn t,sq_nonneg (m.q t-ν m.l)]
lemma Dp : 0 < m.D t := add_pos m.tp (m.qp t)
lemma ty : 0 ≤ m.y t := div_nonneg (m.R.rad_nn t) (m.qp t).le
lemma yq : m.y t ≤ m.q t := by
  rw [y,div_le_iff₀ (m.qp t)]
  nlinarith only [m.q2 t,sq_nonneg (ν m.l)]
lemma ylo : m.q t - ν m.l ≤ m.y t := by
  rw [y,le_div_iff₀ (m.qp t)]
  nlinarith only [m.q2 t,mul_le_mul_of_nonneg_right (m.vq t) (ν_pos m.l).le]
lemma yhi : m.y t ≤ 2*(m.q t-ν m.l) := by
  rw [y,div_le_iff₀ (m.qp t)]
  nlinarith only [m.q2 t,sq_nonneg (m.q t-ν m.l)]
lemma bp : 0 < m.b := by unfold b; positivity
lemma b2 : m.b^2 = 1+max (m.τ-ν m.l) 0 := Real.sq_sqrt (by positivity)
lemma b1 : 1 ≤ m.b^2 := by rw [b2]; linarith [le_max_right (m.τ-ν m.l) (0:ℝ)]
lemma bt : m.b^2 ≤ 2*m.τ := by
  have h : max (m.τ-ν m.l) 0 ≤ m.τ := max_le (by linarith [ν_pos m.l]) m.tp.le
  linarith [m.b2,m.t1]
lemma Kp : 0 < m.K t := by have h := m.bp; unfold K; positivity
lemma K2 : m.K t^2 = m.B t^2 + m.b^2 := Real.sq_sqrt (by positivity)
lemma K1 : 1 ≤ m.K t := by nlinarith [m.Kp t,m.K2 t,m.b1,sq_nonneg (m.B t)]
lemma Wp : 0 < m.W t := mul_pos (m.Dp t) (m.Kp t)
lemma DW : m.D t ≤ m.W t := le_mul_of_one_le_right (m.Dp t).le (m.K1 t)
lemma tD : m.τ ≤ m.D t := le_add_of_nonneg_right (m.qp t).le
lemma qD : m.q t ≤ m.D t := le_add_of_nonneg_left m.tp.le
lemma tW : m.τ ≤ m.W t := (m.tD t).trans (m.DW t)
lemma BK : |m.B t| ≤ m.K t := by
  rw [← sq_le_sq₀ (abs_nonneg _) (m.Kp t).le,sq_abs,m.K2]; exact le_add_of_nonneg_right (sq_nonneg _)
lemma BD : |m.B t| ≤ m.D t := by
  unfold B D; exact abs_le.mpr ⟨by linarith [m.tp],by linarith [m.qp t]⟩
lemma BKlo : m.q t-m.τ ≤ m.K t := by simpa [B,add_comm] using (abs_le.mp (m.BK t)).1
lemma KD : m.K t ≤ 2*m.D t := by
  have h := sq_le_sq₀ (abs_nonneg _) (m.Dp t).le |>.mpr (m.BD t)
  rw [sq_abs] at h
  nlinarith only [m.K2 t,m.bt,h,m.tD t,m.t1,m.Dp t]
lemma WD : m.W t ≤ 2*m.D t^2 := by
  unfold W
  linarith only [mul_le_mul_of_nonneg_left (m.KD t) (m.Dp t).le]
lemma D2W : m.D t^2 ≤ 3*m.τ*m.W t := by
  have h : m.D t ≤ 3*m.τ*m.K t := by
    unfold D
    nlinarith only [m.K1 t,m.t1,m.BKlo t]
  unfold W
  linarith only [mul_le_mul_of_nonneg_left h (m.Dp t).le]
lemma B2W : m.B t^2 ≤ m.W t := by
  have h := mul_le_mul (m.BD t) (m.BK t) (abs_nonneg _) (m.Dp t).le
  rwa [← sq,sq_abs] at h
lemma s1 : |m.s t| ≤ 1 := by
  rw [s,abs_div,abs_of_pos (m.Kp t),div_le_one (m.Kp t)]; exact m.BK t
lemma diff_W : |ν m.l ^ 2 + m.R.rad t - m.τ^2| ≤ m.W t := by
  rw [← m.q2,← abs_neg,show -(m.q t ^ 2 - m.τ ^ 2) = m.D t * m.B t by unfold B D; ring,
    abs_mul,abs_of_pos (m.Dp t)]
  exact mul_le_mul_of_nonneg_left (m.BK t) (m.Dp t).le
end Mode
end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

lemma yD : m.y t ≤ m.D t := (m.yq t).trans (m.qD t)

lemma yK : m.y t ≤ 4*m.K t^2 := by
  have h := m.yhi t
  rw [m.K2,m.b2,B]
  linarith only [h,le_max_left (m.τ-ν m.l) (0:ℝ),
    le_max_right (m.τ-ν m.l) (0:ℝ),sq_nonneg (m.τ-m.q t+1/4)]

lemma yK2 : (m.y t / m.K t)^2 ≤ 4*m.D t := by
  rw [div_pow,div_le_iff₀ (pow_pos (m.Kp t) 2)]
  linarith only [mul_le_mul (m.yD t) (m.yK t) (m.ty t) (m.Dp t).le]

lemma small : 100000000*m.y t ≤ m.W t := by
  have h : 1000000000000000000 ≤ m.D t := m.R.large.trans (m.tD t)
  have h1 : 100000000*(m.y t/m.K t) ≤ m.D t := by
    apply le_of_sq_le_sq _ (m.Dp t).le
    linarith only [m.yK2 t, mul_le_mul_of_nonneg_right h (m.Dp t).le,m.Dp t]
  rw [← mul_div_assoc,div_le_iff₀ (m.Kp t)] at h1
  exact h1

def s' := -(m.b^2*m.y t/m.K t^3)
def w' := m.y t*m.s t + m.D t*m.s' t
def W' := m.y t*m.K t - m.D t*m.s t*m.y t

lemma s'_le : |m.s' t| ≤ m.y t/m.K t := by
  have hk := m.Kp t
  have hy := m.ty t
  rw [s',abs_neg,abs_of_nonneg (by positivity : 0 ≤ m.b^2*m.y t/m.K t^3)]
  have hi : m.b^2 ≤ m.K t^2 := by linarith only [m.K2 t,sq_nonneg (m.B t)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hy) (pow_nonneg hk.le 3)).trans_eq ?_
  field_simp

lemma s'_2 : m.s' t ^ 2 ≤ 4*m.W t := by
  have h := m.s'_le t
  refine (sq_le_sq.mpr (h.trans (le_abs_self _))).trans ?_
  exact (m.yK2 t).trans (by gcongr; exact m.DW t)

lemma W'_bound : |m.W' t| ≤ 3*m.W t*Real.sqrt (m.W t) := by
  have hy := m.ty t
  have hd := m.Dp t
  have hk := m.Kp t
  have hw := m.Wp t
  have h1 : 1 ≤ Real.sqrt (m.W t) := Real.one_le_sqrt.mpr (m.t1.trans (m.tW t))
  have h2 : m.y t/m.K t ≤ 2*Real.sqrt (m.W t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hw.le]
    linarith only [m.yK2 t,m.DW t]
  have h3 : |m.D t*m.s t*m.y t| ≤ m.D t*m.y t := by
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg hy]
    gcongr
    exact mul_le_of_le_one_right hd.le (m.s1 t)
  have h4 : |m.y t*m.K t| ≤ m.W t := by
    rw [abs_of_nonneg (by positivity : 0 ≤ m.y t*m.K t)]
    exact mul_le_mul_of_nonneg_right (m.yD t) hk.le
  rw [div_le_iff₀ hk] at h2
  refine (abs_sub _ _).trans ((add_le_add h4 h3).trans ?_)
  have h5 := mul_le_mul_of_nonneg_left h1 hw.le
  have h6 := mul_le_mul_of_nonneg_left h2 hd.le
  unfold W at *
  linarith only [h5,h6]

lemma res : m.K t ≤ 65*(m.B t^2/m.K t + m.b^2*m.y t/(2*m.K t^3)) := by
  have hk := m.Kp t
  have hy := m.ty t
  have h0 : 0 ≤ m.b^2*m.y t/(2*m.K t^3) := by positivity
  by_cases h : 64*m.B t^2 < m.b^2
  · have h1 := near_resonance (τ := m.τ) (ν := ν m.l) (q := m.q t) (b := m.b)
      (angular_gap m.R.T m.l) (m.vq t) m.bp.le m.b2 (m.ylo t) h
    have h2 : m.K t^2 ≤ 2*m.b^2 := by linarith only [h,m.K2 t,sq_nonneg m.b]
    have h3 : m.K t^2 ≤ 12*m.y t := by linarith only [h1,h2]
    have hs := mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
    have hu : m.K t ≤ 65*(m.b^2*m.y t/(2*m.K t^3)) := by
      field_simp
      linarith only [hs,show 0 ≤ m.b^2*m.y t by positivity]
    linarith only [hu,show 0 ≤ m.B t^2/m.K t by positivity]
  · have hs : m.K t ≤ 65*(m.B t^2/m.K t) := by
      field_simp
      linarith only [h,m.K2 t]
    linarith only [hs,h0]

lemma W_coercive : m.W t ≤ 100*(m.B t*m.w t - m.w' t/2) := by
  have h := mul_le_mul_of_nonneg_left (m.res t) (m.Dp t).le
  have he : m.D t*(m.B t^2/m.K t + m.b^2*m.y t/(2*m.K t^3)) =
      m.B t*m.w t - m.w' t/2 + m.y t*m.s t/2 := by
    unfold w w' s' s; ring
  have hu := mul_le_of_le_one_right (m.ty t) ((le_abs_self _).trans (m.s1 t))
  have hs := m.small t
  have hy := m.ty t
  unfold W at *
  linarith only [h,he,hu,hs,hy]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff

lemma qsm : ContDiff ℝ ∞ m.q := by
  apply ContDiff.sqrt
  · unfold Scale.rad; fun_prop
  · intro x
    have h := m.R.rad_nn x
    have hv := ν_pos m.l
    positivity
lemma Bsm : ContDiff ℝ ∞ m.B := contDiff_const.sub m.qsm
lemma Dsm : ContDiff ℝ ∞ m.D := contDiff_const.add m.qsm
lemma Ksm : ContDiff ℝ ∞ m.K := by
  apply ContDiff.sqrt
  · exact (m.Bsm.pow 2).add contDiff_const
  · intro x; have h := m.bp; positivity
lemma ssm : ContDiff ℝ ∞ m.s := m.Bsm.div m.Ksm (fun t => (m.Kp t).ne')
lemma wsm : ContDiff ℝ ∞ m.w := m.Dsm.mul m.ssm
lemma Wsm : ContDiff ℝ ∞ m.W := m.Dsm.mul m.Ksm
lemma ysm : ContDiff ℝ ∞ m.y := by
  apply ContDiff.div _ m.qsm (fun t => (m.qp t).ne')
  unfold Scale.rad; fun_prop

lemma dq : HasDerivAt m.q (m.y t) t := by
  have hr : HasDerivAt m.R.rad (2*m.R.rad t) t := by
    convert (((hasDerivAt_id' t).const_mul 2).exp.const_mul m.R.a) using 1 <;> try rfl
    unfold Scale.rad; ring
  have hh := (hr.const_add ((ν m.l)^2)).sqrt (by
    change (ν m.l)^2 + m.R.rad t ≠ 0
    rw [← m.q2]; exact (pow_pos (m.qp t) 2).ne')
  have he : 2*m.R.rad t/(2*m.q t) = m.y t := by unfold y; ring
  rw [← he]; exact hh

lemma dB : HasDerivAt m.B (-m.y t) t := (m.dq t).const_sub m.τ
lemma dD : HasDerivAt m.D (m.y t) t := (m.dq t).const_add m.τ

lemma dK : HasDerivAt m.K (-(m.s t*m.y t)) t := by
  have hh := (((m.dB t).pow 2).add_const (m.b^2)).sqrt (by
    change m.B t^2 + m.b^2 ≠ 0
    rw [← m.K2]; exact (pow_pos (m.Kp t) 2).ne')
  convert hh using 1 <;> try rfl
  norm_num [K,s]
  <;> ring

lemma ds : HasDerivAt m.s (m.s' t) t := by
  have hk := m.Kp t
  have he : m.b^2 = m.K t^2 - m.B t^2 := by linarith only [m.K2 t]
  convert (m.dB t).fun_div (m.dK t) hk.ne' using 1 <;> try rfl
  rw [s',s,he]
  field_simp
  ring

lemma dw : HasDerivAt m.w (m.w' t) t := (m.dD t).fun_mul (m.ds t)
lemma dW : HasDerivAt m.W (m.W' t) t := by
  convert (m.dD t).fun_mul (m.dK t) using 1 <;> try rfl
  unfold W'; ring

lemma dRoot : HasDerivAt (fun x => Real.sqrt (m.W x)) (m.W' t/(2*Real.sqrt (m.W t))) t :=
  (m.dW t).sqrt (m.Wp t).ne'

lemma root_le : |m.W' t/(2*Real.sqrt (m.W t))| ≤ 2*m.W t := by
  have hp := m.Wp t
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (m.W t)),
    div_le_iff₀ (by positivity : 0 < 2*Real.sqrt (m.W t))]
  linarith only [m.W'_bound t,show 0 ≤ m.W t*Real.sqrt (m.W t) by positivity]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open scoped ContDiff
variable {f h z : ℝ → ℝ}

lemma t_d (hf : f ∈ test ℝ) : deriv f ∈ test ℝ :=
  ⟨(contDiff_infty_iff_deriv.mp hf.1).2,hf.2.deriv⟩

lemma t_has (hf : f ∈ test ℝ) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  ((contDiff_infty_iff_deriv.mp hf.1).1 t).hasDerivAt

lemma t_mul (hh : ContDiff ℝ ∞ h) (hf : f ∈ test ℝ) : h*f ∈ test ℝ :=
  ⟨hh.mul hf.1,hf.2.mul_left⟩

lemma t_add (hf : f ∈ test ℝ) (hh : h ∈ test ℝ) : f+h ∈ test ℝ :=
  ⟨hf.1.add hh.1,hf.2.add hh.2⟩

lemma t_sub (hf : f ∈ test ℝ) (hh : h ∈ test ℝ) : f-h ∈ test ℝ :=
  ⟨hf.1.sub hh.1,hf.2.sub hh.2⟩

lemma t_smul (c : ℝ) (hf : f ∈ test ℝ) : c • f ∈ test ℝ :=
  t_mul (contDiff_const (c := c)) hf

lemma t_mem (hf : f ∈ test ℝ) : MemLp f 2 := hf.1.continuous.memLp_of_hasCompactSupport hf.2

lemma t_int (hf : f ∈ test ℝ) : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2

lemma t_bound (hf : f ∈ test ℝ) : ∃ L : ℝ, 0 < L ∧ ∀ t, f t ≠ 0 → -L < t ∧ t < L := by
  obtain ⟨L,hL⟩ := (show IsCompact (tsupport f) from hf.2).isBounded.subset_ball 0
  refine ⟨|L|+1,by positivity,fun t ht => ?_⟩
  have he : dist t 0 < L := hL (subset_tsupport f (show t ∈ Function.support f from ht))
  rw [dist_zero_right,Real.norm_eq_abs] at he
  exact abs_lt.mp (he.trans (by linarith [le_abs_self L]))

lemma pair_d {g : ℝ → ℝ} (hf : f ∈ test ℝ) (hd : ∀ t, HasDerivAt f (g t) t) :
    IntegralPair g 0 := by
  have he : g = deriv f := funext fun t => (hd t).deriv.symm
  have hg : Integrable g := he.symm ▸ t_int (t_d hf)
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable (u := (1:ℝ → ℝ))
    (v := f) (u' := (0:ℝ → ℝ)) (v' := g) (fun x _ => hasDerivAt_const _ _)
    (fun x _ => hd x) (by simpa using hg) (by simp) (by simpa using t_int hf)
  exact ⟨hg,by simpa using hi⟩

lemma pair_sq {A : Type} [MeasureSpace A] {u : A → ℝ} (hu : MemLp u 2) :
    IntegralPair (fun x => u x^2) (sqI u) := ⟨hu.integrable_sq,rfl⟩
lemma pair_ip {A : Type} [MeasureSpace A] {u v : A → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    IntegralPair (fun x => u x*v x) (ip u v) := ⟨imul hu hv,rfl⟩

def primR (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

lemma dPrim (hf : Continuous f) (t : ℝ) : HasDerivAt (primR f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma prim_sm (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primR f) := by
  rw [contDiff_infty_iff_deriv,show deriv (primR f) = f from funext fun t => (dPrim hf.continuous t).deriv]
  exact ⟨fun t => (dPrim hf.continuous t).differentiableAt,hf⟩

lemma prim_zero {a b : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (hz : ∀ x, a ≤ x → x ≤ b → f x = 0) : primR f a = primR f b := by
  have he : (∫ x in a..b, f x) = 0 := by
    have hh : EqOn f (fun _ => 0) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact fun x hx => hz x hx.1 hx.2
    rw [intervalIntegral.integral_congr hh]; simp
  unfold primR
  simpa only [he,add_zero] using intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff
variable {f h z : ℝ → ℝ}

def μ (x : ℝ) := Real.exp (-primR m.D x)
lemma μp : 0 < m.μ t := Real.exp_pos _
lemma dμ : HasDerivAt m.μ (-(m.D t * m.μ t)) t :=
  ((dPrim m.Dsm.continuous t).neg.exp).congr_deriv (by unfold μ; simp only [Pi.neg_apply]; ring)

lemma μsm : ContDiff ℝ ∞ m.μ := (prim_sm m.Dsm).neg.exp

lemma μmono : Antitone m.μ := by
  apply antitone_of_deriv_nonpos (fun x => (m.dμ x).differentiableAt)
  intro x; rw [(m.dμ x).deriv]; exact neg_nonpos.mpr (mul_pos (m.Dp x) (m.μp x)).le

def adj (f : ℝ → ℝ) := m.D*f - deriv f
lemma adj_t (hf : f ∈ test ℝ) : m.adj f ∈ test ℝ :=
  t_sub (t_mul m.Dsm hf) (t_d hf)

def window (f : ℝ → ℝ) (L : ℝ) (t : ℝ) :=
  (primR (m.μ*f) (t+L)-primR (m.μ*f) t)/m.μ t

lemma window_t (hf : f ∈ test ℝ) {L : ℝ} (hp : 0 < L)
    (hL : ∀ t, f t ≠ 0 → -L < t ∧ t < L) : m.window f (2*L) ∈ test ℝ := by
  have hs := prim_sm (m.μsm.mul hf.1)
  refine ⟨ContDiff.div ((hs.comp (contDiff_id.add contDiff_const)).sub hs) m.μsm
    (fun t => (m.μp t).ne'),HasCompactSupport.intro (show IsCompact (Icc (-3*L) L) from isCompact_Icc) ?_⟩
  intro x hx
  have he : primR (m.μ*f) x = primR (m.μ*f) (x+2*L) := by
    apply prim_zero (m.μsm.mul hf.1).continuous (by linarith)
    intro y hy hy'
    have hz : f y = 0 := by
      by_contra hh
      obtain ⟨ha,hb⟩ := hL y hh
      exact hx ⟨by linarith,by linarith⟩
    simp [hz]
  simp only [window,he.symm,sub_self,zero_div]

lemma adj_window (hf : f ∈ test ℝ) (L : ℝ) :
    m.adj (m.window f L) t = f t - m.μ (t+L)/m.μ t*f (t+L) := by
  have hd := dPrim (m.μsm.mul hf.1).continuous
  have hh := (hd (t+L)).comp t ((hasDerivAt_id' t).add_const L)
  have ht : HasDerivAt (fun y => primR (m.μ*f) (y+L)) ((m.μ*f) (t+L)) t := by simpa only [mul_one] using! hh
  have he := ((ht.sub (hd t)).fun_div (m.dμ t) (m.μp t).ne').deriv
  have hp := m.μp t
  unfold adj
  rw [Pi.sub_apply,Pi.mul_apply]
  erw [he]
  simp only [Pi.sub_apply,Pi.mul_apply,window]
  change _ = f t - m.μ (t+L)/m.μ t*f (t+L)
  simp only [show (fun x => m.μ x * f x) = m.μ*f from rfl]
  field_simp; ring

lemma adj_exists (hf : f ∈ test ℝ) :
    ∃ h ∈ test ℝ, ip f (m.adj h) = sqI f ∧ sqI (m.adj h) ≤ 2*sqI f := by
  obtain ⟨L,hp,hL⟩ := t_bound hf
  let h := m.window f (2*L)
  have ht : h ∈ test ℝ := m.window_t hf hp hL
  have he (x : ℝ) (hx : f x ≠ 0) : f (x+2*L) = 0 := by
    by_contra hh
    linarith [(hL x hx).2,(hL x hx).1,(hL (x+2*L) hh).2]
  refine ⟨h,ht,?_,?_⟩
  · rw [ip,sqI]; congr 1; funext x
    by_cases hx : f x = 0
    · simp [hx]
    · simp [h,m.adj_window x hf,he x hx,sq]
  · have hj : IntegralPair (fun x => f (x+2*L)^2) (sqI f) := by
      refine ⟨(t_mem hf).integrable_sq.comp_add_right _, integral_add_right_eq_self (fun t => f t^2) _⟩
    rw [two_mul]
    refine (pair_sq (t_mem (m.adj_t ht))).le ((pair_sq (t_mem hf)).add hj) ?_
    filter_upwards with x
    change m.adj (m.window f (2*L)) x ^ 2 ≤ f x^2 + f (x+2*L)^2
    rw [adj_window m x hf]
    by_cases hx : f x = 0
    · rw [hx,zero_sub,neg_sq,mul_pow,zero_pow two_ne_zero,zero_add]
      have hh : m.μ (x+2*L)/m.μ x ≤ 1 :=
        (div_le_one (m.μp _)).mpr (m.μmono (by linarith))
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (div_nonneg (m.μp _).le (m.μp _).le) hh)
    · simp [he x hx]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff
variable {f h z : ℝ → ℝ}

def Y (z : ℝ → ℝ) := ∫ x, m.W x*z x^2
def X (z : ℝ → ℝ) := sqI (deriv z) + m.Y z
def P (z : ℝ → ℝ) := deriv z + m.B*z
def J (z h : ℝ → ℝ) := ip (m.P z) (m.adj h)
def Lstar (h : ℝ → ℝ) (t : ℝ) :=
  -deriv (deriv h) t + 2*m.τ*deriv h t + (ν m.l ^ 2 + m.R.rad t - m.τ^2)*h t

lemma Ynn (z : ℝ → ℝ) : 0 ≤ m.Y z :=
  integral_nonneg fun t => mul_nonneg (m.Wp _).le (sq_nonneg _)
lemma YX (z : ℝ → ℝ) : m.Y z ≤ m.X z := le_add_of_nonneg_left (sqI_nonneg _)
lemma Xnn (z : ℝ → ℝ) : 0 ≤ m.X z := (m.Ynn z).trans (m.YX z)
lemma TX (z : ℝ → ℝ) : sqI (deriv z) ≤ m.X z := le_add_of_nonneg_right (m.Ynn z)

lemma p_t (hz : z ∈ test ℝ) : m.P z ∈ test ℝ :=
  t_add (t_d hz) (t_mul m.Bsm hz)
lemma l_t (hz : z ∈ test ℝ) : m.Lstar z ∈ test ℝ := by
  have he : m.Lstar z = (fun _ => 2*m.τ)*deriv z - deriv (deriv z) +
      (fun t => (ν m.l ^ 2 + m.R.rad t - m.τ^2))*z := by
    funext x; simp only [Lstar,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]; ring
  rw [he]
  exact t_add (t_sub (t_mul contDiff_const (t_d hz)) (t_d (t_d hz)))
    (t_mul (by unfold Scale.rad; fun_prop) hz)

lemma Ypair (hz : z ∈ test ℝ) : IntegralPair (fun x => m.W x*z x^2) (m.Y z) := by
  have hi := t_int (t_mul m.Wsm (t_mul hz.1 hz))
  simp only [sq]
  exact ⟨hi,by simp [Y,sq]⟩
lemma Xpair (hz : z ∈ test ℝ) :
    IntegralPair (fun x => deriv z x^2 + m.W x*z x^2) (m.X z) :=
  (pair_sq (t_mem (t_d hz))).add (m.Ypair hz)

lemma Jpair (hz : z ∈ test ℝ) (hf : f ∈ test ℝ) :
    IntegralPair (fun x => m.P z x * m.adj f x) (m.J z f) :=
  pair_ip (t_mem (m.p_t hz)) (t_mem (m.adj_t hf))

lemma X_neg (z : ℝ → ℝ) : m.X (-z) = m.X z := by
  simp only [X,Y,sqI,deriv.neg,Pi.neg_apply,neg_sq,deriv_neg]

lemma J_neg (z h : ℝ → ℝ) : m.J z (-h) = -m.J z h := by
  have he : m.adj (-h) = -m.adj h := by
    funext x; simp only [adj,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,deriv.neg]; ring
  rw [J,he,J,ip,ip]; simp [integral_neg]

lemma Xadj (hf : f ∈ test ℝ) : m.X f ≤ 2*sqI (m.adj f) := by
  have hh := pair_d (t_mul m.Dsm (t_mul hf.1 hf))
    (fun x => (m.dD x).mul ((t_has hf x).mul (t_has hf x)))
  have hi := (pair_sq (t_mem (m.adj_t hf))).add hh
  rw [add_zero] at hi
  refine (m.Xpair hf).le (hi.scale 2) ?_
  filter_upwards with x
  simp only [adj,Pi.sub_apply,Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_right (m.WD x) (sq_nonneg (f x)),
    mul_nonneg (m.ty x) (sq_nonneg (f x)),sq_nonneg (deriv f x)]

lemma Xs (hf : f ∈ test ℝ) : m.X (m.s*f) ≤ 9*m.X f := by
  refine (m.Xpair (t_mul m.ssm hf)).le ((m.Xpair hf).scale 9) ?_
  filter_upwards with x
  simp only [((m.ds x).mul (t_has hf x)).deriv,Pi.mul_apply]
  have hs : m.s x^2 ≤ 1 := by
    simpa only [one_pow] using sq_le_sq.mpr ((m.s1 x).trans (le_abs_self _))
  have hi : (m.s x*f x)^2 ≤ f x^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hs
  linarith only [mul_le_mul_of_nonneg_right (m.s'_2 x) (sq_nonneg (f x)),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (deriv f x)),
    mul_le_mul_of_nonneg_left hi (m.Wp x).le,
    sq_nonneg (m.s' x*f x - m.s x * deriv f x),sq_nonneg (deriv f x)]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff
variable {f h z : ℝ → ℝ}

lemma J_L (hz : z ∈ test ℝ) (hh : h ∈ test ℝ) :
    m.J z h + ip z (m.Lstar h) = -ip (m.y*z) h := by
  have hj := m.adj_t hh
  have hd := pair_d (t_mul hz.1 hj)
    (fun x => (t_has hz x).mul (((m.dD x).mul (t_has hh x)).sub (t_has (t_d hh) x)))
  have hi := ((m.Jpair hz hh).add (pair_ip (t_mem hz) (t_mem (m.l_t hh)))).add
    (pair_ip (t_mem (t_mul m.ysm hz)) (t_mem hh))
  apply eq_neg_of_add_eq_zero_left
  refine hi.2.symm.trans ((integral_congr_ae ?_).trans hd.2)
  filter_upwards with x
  simp only [adj,P,Lstar,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,D,B,← m.q2]
  ring

lemma deriv_est (hz : z ∈ test ℝ) :
    sqI (deriv z) ≤ m.Y z + ip z (m.Lstar z) := by
  have hh := t_sub (t_d hz) (t_smul m.τ hz)
  have hd := pair_d (t_mul hz.1 hh)
    (fun x => (t_has hz x).mul ((t_has (t_d hz) x).sub ((t_has hz x).const_mul m.τ)))
  have hi := ((m.Ypair hz).add (pair_ip (t_mem hz) (t_mem (m.l_t hz)))).add hd
  rw [add_zero] at hi
  refine (pair_sq (t_mem (t_d hz))).le hi ?_
  filter_upwards with x
  simp only [Lstar,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (m.diff_W x)).1 (sq_nonneg (z x))]

lemma Y_est (hz : z ∈ test ℝ) :
    m.Y z ≤ 100*(m.J z (m.s*z) + ip (m.P z) (deriv (m.s*z))) := by
  have hs := t_mul m.ssm hz
  have hd := pair_d (t_mul m.wsm (t_mul hz.1 hz))
    (fun x => (m.dw x).mul ((t_has hz x).mul (t_has hz x)))
  have hi := ((m.Jpair hz hs).add (pair_ip (t_mem (m.p_t hz)) (t_mem (t_d hs)))).sub
    (hd.scale (1/2))
  rw [mul_zero,sub_zero] at hi
  refine (m.Ypair hz).le (hi.scale 100) ?_
  filter_upwards with x
  simp only [P,adj,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,w]
  have he := mul_le_mul_of_nonneg_right (m.W_coercive x) (sq_nonneg (z x))
  unfold w at he
  linarith only [he]

lemma mixed_est (hz : z ∈ test ℝ) :
    20000 * ip (m.P z) (deriv (m.s*z)) ≤ 100000000 * sqI (m.P z) + 9*m.X z := by
  have hp := t_mem (m.p_t hz)
  have hd := t_mem (t_d (t_mul m.ssm hz))
  refine le_trans ?_ (add_le_add le_rfl ((m.TX _).trans (m.Xs hz)))
  apply ((pair_ip hp hd).scale 20000).le (((pair_sq hp).scale 100000000).add (pair_sq hd))
  filter_upwards with x
  linarith only [sq_nonneg (10000*m.P z x-deriv (m.s*z) x)]

lemma y_est (hz : z ∈ test ℝ) (hh : h ∈ test ℝ) :
    100000000 * ip (m.y*z) h ≤ m.X z + m.X h := by
  refine le_trans ?_ (add_le_add (m.YX z) (m.YX h))
  apply ((pair_ip (t_mem (t_mul m.ysm hz)) (t_mem hh)).scale 100000000).le
    ((m.Ypair hz).add (m.Ypair hh))
  filter_upwards with x
  rw [Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_right (m.small x) (sq_nonneg (z x)),
    mul_le_mul_of_nonneg_right (m.small x) (sq_nonneg (h x)),
    mul_nonneg (m.ty x) (sq_nonneg (z x)),mul_nonneg (m.ty x) (sq_nonneg (h x)),
    mul_nonneg (m.ty x) (sq_nonneg (z x-h x))]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff
variable {f h z : ℝ → ℝ}

theorem witness (hz : z ∈ test ℝ) :
    ∃ h ∈ test ℝ, m.X z + m.X h ≤ 100000000 * ip z (m.Lstar h) := by
  by_contra! H
  have Jb (h : ℝ → ℝ) (hh : h ∈ test ℝ) :
      100000000*m.J z h ≤ 2*(m.X z+m.X h) := by
    have hn : -h ∈ test ℝ := ⟨hh.1.neg,hh.2.neg⟩
    have hi := H (-h) hn
    have hj := m.J_L hz hn
    have hy := m.y_est hz hn
    rw [X_neg] at hi hy
    rw [J_neg] at hj
    linarith only [hi,hj,hy]
  obtain ⟨k,hk,he,hs⟩ := m.adj_exists (m.p_t hz)
  have hk' := Jb k hk
  rw [J,he] at hk'
  have hg : 10000000*sqI (m.P z) ≤ m.X z := by
    linarith only [hk',m.Xadj hk,hs,sqI_nonneg (m.P z)]
  have hl := Jb _ (t_mul m.ssm hz)
  have heq : m.X z = sqI (deriv z) + m.Y z := rfl
  linarith only [m.deriv_est hz,H z hz,hg,hl,m.Xs hz,
    m.mixed_est hz,m.Y_est hz,m.Xnn z,heq]

lemma X_ctrl (hz : z ∈ test ℝ) :
    m.τ^2 * sqI z + (∫ t, m.R.rad t*z t^2) ≤ 4*m.τ*m.X z := by
  have hi := t_int (t_mul (h := m.R.rad) (by unfold Scale.rad; fun_prop) (t_mul hz.1 hz))
  have hj : Integrable (fun t => m.R.rad t*z t^2) := by simp only [sq]; exact hi
  refine (((pair_sq (t_mem hz)).scale (m.τ^2)).add (show IntegralPair _ _ from ⟨hj,rfl⟩)).le
    ((m.Xpair hz).scale (4*m.τ)) ?_
  filter_upwards with x
  have he : m.τ^2 + m.R.rad x ≤ 4*m.τ*m.W x := by
    have hs := pow_le_pow_left₀ (m.qp x).le (m.qD x) 2
    linarith only [hs,m.q2 x,m.D2W x,mul_le_mul_of_nonneg_left (m.tW x) m.tp.le,
      sq_nonneg (ν m.l)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (z x)),mul_nonneg m.tp.le (sq_nonneg (deriv z x))]

lemma X_plain (hz : z ∈ test ℝ) :
    sqI (deriv z) + (ν m.l)^2 * sqI z ≤ 3*m.τ*m.X z := by
  refine ((pair_sq (t_mem (t_d hz))).add ((pair_sq (t_mem hz)).scale _)).le
    ((m.Xpair hz).scale _) ?_
  filter_upwards with x
  have hh := (pow_le_pow_left₀ (ν_pos _).le ((m.vq x).trans (m.qD x)) 2).trans (m.D2W x)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (z x)),
    mul_le_mul_of_nonneg_right m.t1 (sq_nonneg (deriv z x)),sq_nonneg (deriv z x)]

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

namespace Mode
variable (m : Mode) (t : ℝ)

open scoped ContDiff
variable {f h z : ℝ → ℝ}

lemma X_trace (hz : z ∈ test ℝ) : Real.sqrt (m.W t) * z t^2 ≤ 3*m.X z := by
  obtain ⟨L,_,hL⟩ := t_bound hz
  by_cases ht : z t = 0
  · simpa [ht] using mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (m.Xnn z)
  have he : z (-L) = 0 := by by_contra hh; exact lt_irrefl _ (hL _ hh).1
  let F : ℝ → ℝ := fun x => Real.sqrt (m.W x)
  have hF : ContDiff ℝ ∞ F := m.Wsm.sqrt (fun x => (m.Wp x).ne')
  have h := t_mul hF (t_mul hz.1 hz)
  have hp := (m.Xpair hz).scale 3
  have hc : ∀ x, 0 ≤ 3*(deriv z x^2 + m.W x*z x^2) := fun x =>
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (mul_nonneg (m.Wp _).le (sq_nonneg _)))
  have hi := intervalIntegral.integral_deriv_eq_sub (a := -L) (b := t)
    (fun x _ => (t_has h x).differentiableAt) ((t_int (t_d h)).intervalIntegrable)
  rw [intervalIntegral.integral_of_le (hL _ ht).1.le] at hi
  simp only [Pi.mul_apply,he,mul_zero,sub_zero] at hi
  rw [← hp.2]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc (-L) t) hp.1 (Eventually.of_forall hc))
  change F t * z t ^ 2 ≤ _
  rw [sq]
  rw [← hi]
  apply integral_mono (t_int (t_d h)).integrableOn hp.1.integrableOn
  intro x
  have hx : HasDerivAt F (m.W' x/(2*Real.sqrt (m.W x))) x := m.dRoot x
  rw [(hx.mul ((t_has hz x).mul (t_has hz x))).deriv]
  simp only [F,Pi.mul_apply]
  have hu := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (m.root_le x)) (sq_nonneg (z x))
  have hv := sq_nonneg (deriv z x-Real.sqrt (m.W x)*z x)
  rw [sub_sq,mul_pow,Real.sq_sqrt (m.Wp x).le] at hv
  linarith only [hu,hv,sq_nonneg (deriv z x)]

lemma X_mass (hz : z ∈ test ℝ) : m.τ*sqI z ≤ m.X z := by
  refine le_trans ?_ (m.YX z)
  exact ((pair_sq (t_mem hz)).scale m.τ).le (m.Ypair hz)
    (Eventually.of_forall fun t => mul_le_mul_of_nonneg_right (m.tW t) (sq_nonneg _))

end Mode

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/statements/mo-183196.lean (via LTS Wiki)
/-- The round unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Basepoint `(1, 0, 0) ∈ S²`. -/
noncomputable def basePt : S2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp⟩

/-- Radial projection `ℝ³ → S²`, mapping `x ≠ 0` to `x / ‖x‖`. -/
noncomputable def radialProj (x : E3) : S2 :=
  if h : x = 0 then basePt
  else ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

abbrev sphereMeasure : Measure S2 := (volume : Measure E3).toSphere
abbrev L2S2 : Type := Lp ℝ 2 sphereMeasure

/-- Embed a function `g : S² → ℝ` into `L²(S²)` when it belongs to `L²(S²)` (and `0` otherwise). -/
noncomputable def mkL2 (g : S2 → ℝ) : L2S2 := by
  classical
  exact if h : MemLp g 2 sphereMeasure then h.toLp g else 0

/-- Homogeneous degree-`0` radial extension of a function on `S²` to `ℝ³` (`0` at the origin). -/
noncomputable def radialExt {E : Type*} [Zero E] (f : S2 → E) (x : E3) : E :=
  if x = 0 then 0 else f (radialProj x)

/-- Smoothness (`C^∞`) of a function on `S²` via its homogeneous degree-`0` radial extension. -/
def IsSmoothOnS2 (u : S2 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (radialExt u) {x : E3 | x ≠ 0}

/-- Classical directional derivative `D_X u` along a tangent vector field `X : S² → ℝ³`. -/
noncomputable def dirDeriv (X : S2 → E3) (u : S2 → ℝ) (p : S2) : ℝ :=
  fderiv ℝ (radialExt u) p.1 (X p)

/-- Classical Laplace–Beltrami operator `Δ_{S²} u` on the round unit sphere `S²`. -/
noncomputable def laplacianS2 (u : S2 → ℝ) (p : S2) : ℝ :=
  ∑ i : Fin 3,
    fderiv ℝ (fun x => fderiv ℝ (radialExt u) x (EuclideanSpace.single i 1))
      p.1 (EuclideanSpace.single i 1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma sphere_norm (p : S2) : ‖p.1‖ = 1 := by
  have h := p.2
  simp only [Metric.mem_sphere, dist_zero_right] at h
  exact h

lemma sphere_ne_zero (p : S2) : p.1 ≠ 0 := by
  intro h; have := sphere_norm p; simp [h] at this

lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma sphere_coord_sq (p : S2) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h := e3_norm_sq p.1
  rw [sphere_norm p, one_pow] at h
  linarith

lemma radialProj_of_ne_zero {x : E3} (hx : x ≠ 0) :
    (radialProj x).1 = ‖x‖⁻¹ • x := by
  simp [radialProj, hx]

lemma radialProj_sphere (p : S2) : radialProj p.1 = p := by
  ext1
  rw [radialProj_of_ne_zero (sphere_ne_zero p), sphere_norm p, inv_one, one_smul]

lemma radialProj_smul_pos {x : E3} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    radialProj (t • x) = radialProj x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  ext1
  rw [radialProj_of_ne_zero htx, radialProj_of_ne_zero hx, norm_smul, Real.norm_of_nonneg ht.le,
    smul_smul]
  congr 1
  field_simp [ht.ne', norm_ne_zero_iff.mpr hx]

lemma radialExt_eq_of_ne_zero {E : Type*} [Zero E] (f : S2 → E) {x : E3} (hx : x ≠ 0) :
    radialExt f x = f (radialProj x) := by
  simp [radialExt, hx]

lemma radialExt_sphere {E : Type*} [Zero E] (f : S2 → E) (p : S2) :
    radialExt f p.1 = f p := by
  rw [radialExt_eq_of_ne_zero f (sphere_ne_zero p), radialProj_sphere]

lemma radialExt_smul_pos {E : Type*} [Zero E] (f : S2 → E) {x : E3} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 < t) : radialExt f (t • x) = radialExt f x := by
  rw [radialExt_eq_of_ne_zero f (smul_ne_zero ht.ne' hx), radialExt_eq_of_ne_zero f hx,
    radialProj_smul_pos hx ht]

lemma continuousOn_radialProj : ContinuousOn radialProj {x : E3 | x ≠ 0} := by
  have hcont : ContinuousOn (fun x : E3 => (‖x‖⁻¹ • x : E3)) {x : E3 | x ≠ 0} :=
    (continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr hx).smul continuousOn_id
  have hval : ContinuousOn (fun x : E3 => (radialProj x).1) {x : E3 | x ≠ 0} :=
    hcont.congr fun x hx => radialProj_of_ne_zero hx
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hval) _)

lemma measurable_radialProj : Measurable radialProj := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : radialProj ⁻¹' U =
      (if basePt ∈ U then ({0} : Set E3) else ∅) ∪ ({x : E3 | x ≠ 0} ∩ radialProj ⁻¹' U) := by
    ext x
    by_cases hx : x = 0
    · subst hx
      by_cases hmem : basePt ∈ U <;> simp [radialProj, hmem]
    · simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_singleton 0
    · exact MeasurableSet.empty
  · exact (continuousOn_radialProj.isOpen_inter_preimage isOpen_ne hU).measurableSet

lemma sphereMeasure_univ_pos : 0 < sphereMeasure Set.univ := by
  have h := Measure.IsOpenPosMeasure.open_pos (μ := sphereMeasure) Set.univ isOpen_univ ⟨basePt, trivial⟩
  exact pos_iff_ne_zero.mpr h

def sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) (p : S2) : S2 :=
  ⟨R p.1, by rw [Metric.mem_sphere, dist_zero_right, R.norm_map, sphere_norm p]⟩

lemma continuous_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) : Continuous (sphereMap R) :=
  Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-391248.lean (via LTS Wiki)

open scoped Pointwise in
open Set in
lemma measurePreserving_sphereMap (U : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereMap U) sphereMeasure sphereMeasure := by
  have hm := (continuous_sphereMap U).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  congr 1
  let cone := fun t : Set (S2) => Ioo (0:ℝ) 1 • ((Subtype.val : S2 → E3) '' t)
  have he : cone (sphereMap U ⁻¹' s) = U ⁻¹' cone s := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨sphereMap U y,hy,rfl⟩,by simp [sphereMap]⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,heq⟩
      refine ⟨r,hr,_,⟨sphereMap U.symm y,?_,rfl⟩,?_⟩
      · change sphereMap U (sphereMap U.symm y) ∈ s
        simpa [sphereMap] using hy
      · apply U.injective
        simpa [sphereMap] using heq
  change volume (cone (sphereMap U ⁻¹' s)) = volume (cone s)
  rw [he]
  exact (U.toHomeomorph.measurableEmbedding.map_apply (μ:=volume) (cone s)).symm.trans
    (congrArg (fun m : Measure E3 => m (cone s)) U.measurePreserving.map_eq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma exists_bound_on_S2 {g : S2 → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ p : S2, ‖g p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun p => hC p (Set.mem_univ p)⟩

lemma memLp_of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    MemLp g 2 sphereMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_on_S2 hg
  have htop : MemLp g ⊤ sphereMeasure :=
    memLp_top_of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact htop.mono_exponent le_top

lemma mkL2_eq_toLp {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    mkL2 g = hg.toLp g := by
  unfold mkL2; exact dif_pos hg

lemma mkL2_coeFn_ae {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    (mkL2 g : S2 → ℝ) =ᵐ[sphereMeasure] g := by
  rw [mkL2_eq_toLp hg]; exact hg.coeFn_toLp

lemma inner_mkL2_eq_integral (u : L2S2) {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    @inner ℝ L2S2 _ u (mkL2 g) = ∫ p, u p * g p ∂sphereMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mkL2_coeFn_ae hg] with p hp
  simp [hp, mul_comm]

lemma inner_mkL2_mkL2 {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    @inner ℝ L2S2 _ (mkL2 f) (mkL2 g) = ∫ p, f p * g p ∂sphereMeasure := by
  rw [inner_mkL2_eq_integral _ hg]
  refine integral_congr_ae ?_
  filter_upwards [mkL2_coeFn_ae hf] with p hp
  rw [hp]

lemma mkL2_add {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    mkL2 (fun p => f p + g p) = mkL2 f + mkL2 g := by
  change mkL2 (f + g) = mkL2 f + mkL2 g
  rw [mkL2_eq_toLp (hf.add hg), mkL2_eq_toLp hf, mkL2_eq_toLp hg]
  exact MemLp.toLp_add hf hg

lemma mkL2_sub {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    mkL2 (fun p => f p - g p) = mkL2 f - mkL2 g := by
  change mkL2 (f - g) = mkL2 f - mkL2 g
  rw [mkL2_eq_toLp (hf.sub hg), mkL2_eq_toLp hf, mkL2_eq_toLp hg]
  exact MemLp.toLp_sub hf hg

lemma mkL2_smul (c : ℝ) {f : S2 → ℝ} (hf : MemLp f 2 sphereMeasure) :
    mkL2 (fun p => c * f p) = c • mkL2 f := by
  change mkL2 (c • f) = c • mkL2 f
  rw [mkL2_eq_toLp (hf.const_smul c), mkL2_eq_toLp hf]
  exact MemLp.toLp_const_smul c hf

lemma mkL2_zero : mkL2 (fun _ : S2 => (0 : ℝ)) = 0 := by
  have h0 : MemLp (0 : S2 → ℝ) 2 sphereMeasure := MemLp.zero
  change mkL2 (0 : S2 → ℝ) = 0
  rw [mkL2_eq_toLp h0]
  exact MemLp.toLp_zero h0

lemma continuous_eq_of_mkL2_eq {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : mkL2 f = mkL2 g) : f = g := by
  have hae : f =ᵐ[sphereMeasure] g := by
    have h1 := mkL2_coeFn_ae (memLp_of_continuous hf)
    have h2 := mkL2_coeFn_ae (memLp_of_continuous hg)
    rw [h] at h1
    exact h1.symm.trans h2
  ext p
  by_contra hne
  have hopen : IsOpen {q : S2 | f q ≠ g q} := isOpen_ne_fun hf hg
  have hpos : sphereMeasure {q : S2 | f q ≠ g q} ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ hopen ⟨p, hne⟩
  exact hpos (ae_iff.mp hae)

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
/-! Explicit rotation groups `rotMap k θ` and infinitesimal generators `rotVec k`, `rotDeriv k` -/

def e3Mk (a b c : ℝ) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => match i.1 with | 0 => a | 1 => b | _ => c)

lemma e3Mk_apply_zero (a b c : ℝ) : e3Mk a b c 0 = a := rfl
lemma e3Mk_apply_one (a b c : ℝ) : e3Mk a b c 1 = b := rfl
lemma e3Mk_apply_two (a b c : ℝ) : e3Mk a b c 2 = c := rfl

def rotVecLinear (k : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun x := match k.1 with
    | 0 => e3Mk 0 (-x 2) (x 1)
    | 1 => e3Mk (x 2) 0 (-x 0)
    | _ => e3Mk (-x 1) (x 0) 0
  map_add' x y := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring
  map_smul' c x := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk]

def rotVec (k : Fin 3) : E3 →L[ℝ] E3 :=
  (rotVecLinear k).toContinuousLinearMap

lemma rotVec_apply_0 (x : E3) : rotVec 0 x = e3Mk 0 (-x 2) (x 1) := rfl
lemma rotVec_apply_1 (x : E3) : rotVec 1 x = e3Mk (x 2) 0 (-x 0) := rfl
lemma rotVec_apply_2 (x : E3) : rotVec 2 x = e3Mk (-x 1) (x 0) 0 := rfl

lemma inner_self_rotVec (k : Fin 3) (x : E3) : @inner ℝ E3 _ x (rotVec k x) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases k <;> simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring

def rotLinear (k : Fin 3) (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := match k.1 with
    | 0 => e3Mk (x 0) (Real.cos θ * x 1 - Real.sin θ * x 2) (Real.sin θ * x 1 + Real.cos θ * x 2)
    | 1 => e3Mk (Real.cos θ * x 0 + Real.sin θ * x 2) (x 1) (-Real.sin θ * x 0 + Real.cos θ * x 2)
    | _ => e3Mk (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1) (x 2)
  map_add' x y := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring
  map_smul' c x := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring

lemma rotLinear_norm (k : Fin 3) (θ : ℝ) (x : E3) : ‖rotLinear k θ x‖ = ‖x‖ := by
  have hsq : ‖rotLinear k θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [e3_norm_sq, e3_norm_sq]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    fin_cases k
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 0 ^ 2 + x 2 ^ 2) * hsc
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsc
  nlinarith [norm_nonneg (rotLinear k θ x), norm_nonneg x]

lemma rotLinear_comp_neg (k : Fin 3) (θ : ℝ) (x : E3) :
    rotLinear k (-θ) (rotLinear k θ x) = x := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp only [h0, h1, h2, rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk, WithLp.ofLp_toLp,
      Fin.val_zero, Fin.val_one, Fin.val_two, Real.cos_neg, Real.sin_neg]
  · linear_combination x 1 * hsc
  · linear_combination x 2 * hsc
  · linear_combination x 0 * hsc
  · linear_combination x 2 * hsc
  · linear_combination x 0 * hsc
  · linear_combination x 1 * hsc

def rotMap (k : Fin 3) (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (rotLinear k θ) (rotLinear k (-θ))
      (by ext x : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]; simpa using rotLinear_comp_neg k (-θ) x)
      (by ext x : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]; exact rotLinear_comp_neg k θ x)
    norm_map' := rotLinear_norm k θ }

lemma rotMap_apply (k : Fin 3) (θ : ℝ) (x : E3) :
    rotMap k θ x = rotLinear k θ x := rfl

lemma rotMap_zero (k : Fin 3) (x : E3) : rotMap k 0 x = x := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [rotMap_apply, rotLinear, e3Mk]

lemma hasDerivAt_rotMap (k : Fin 3) (x : E3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => rotMap k t x) (rotVec k (rotMap k θ x)) θ := by
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => rotMap k t x i) (rotVec k (rotMap k θ x) i) θ := by
    intro i
    fin_cases k <;> fin_cases i <;>
      simp only [h0, h1, h2, rotMap_apply, rotLinear, rotVec, rotVecLinear,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        e3Mk, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, Fin.val_two]
    · exact hasDerivAt_const θ (x 0)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin θ).mul_const (x 1)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 0)).add
        ((Real.hasDerivAt_sin θ).mul_const (x 2))).congr_deriv (by ring)
    · exact hasDerivAt_const θ (x 1)
    · exact ((((Real.hasDerivAt_sin θ).neg).mul_const (x 0)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin θ).mul_const (x 1))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin θ).mul_const (x 0)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 1))).congr_deriv (by ring)
    · exact hasDerivAt_const θ (x 2)
  have hpi : HasDerivAt (fun t : ℝ => (WithLp.ofLp (rotMap k t x) : Fin 3 → ℝ))
      (WithLp.ofLp (rotVec k (rotMap k θ x))) θ :=
    hasDerivAt_pi.mpr hcoord
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi)

/-- The angular momentum derivative `L_k u(p) = D_{e_k × p} u(p)` on `S²`. -/
def rotDeriv (k : Fin 3) (u : S2 → ℝ) (p : S2) : ℝ :=
  fderiv ℝ (radialExt u) p.1 (rotVec k p.1)

lemma hasDerivAt_comp_rotMap {u : S2 → ℝ} (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    (k : Fin 3) (p : S2) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => u (sphereMap (rotMap k t) p))
      (rotDeriv k u (sphereMap (rotMap k θ) p)) θ := by
  have hfun : (fun t : ℝ => u (sphereMap (rotMap k t) p)) =
      fun t : ℝ => radialExt u (rotMap k t p.1) := by
    ext t; exact (radialExt_sphere u (sphereMap (rotMap k t) p)).symm
  rw [hfun]
  have hne : rotMap k θ p.1 ≠ 0 := sphere_ne_zero (sphereMap (rotMap k θ) p)
  have hdiff : DifferentiableAt ℝ (radialExt u) (rotMap k θ p.1) :=
    (hu.contDiffAt (isOpen_ne.mem_nhds hne)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotMap k p.1 θ)

lemma continuous_of_contDiffOn_radialExt {u : S2 → ℝ} {m : WithTop ℕ∞}
    (hu : ContDiffOn ℝ m (radialExt u) {x : E3 | x ≠ 0}) : Continuous u := by
  have hfun : u = fun p : S2 => radialExt u p.1 := by ext p; exact (radialExt_sphere u p).symm
  rw [hfun]
  exact hu.continuousOn.comp_continuous continuous_subtype_val (fun p => sphere_ne_zero p)

lemma radialExt_rotDeriv_eq {u : S2 → ℝ}
    (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0}) (k : Fin 3) {x : E3} (hx : x ≠ 0) :
    radialExt (rotDeriv k u) x = fderiv ℝ (radialExt u) x (rotVec k x) := by
  rw [radialExt_eq_of_ne_zero _ hx, rotDeriv]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set p : S2 := radialProj x
  have hpx : p.1 = ‖x‖⁻¹ • x := radialProj_of_ne_zero hx
  have hev : (fun y : E3 => radialExt u (‖x‖⁻¹ • y)) =ᶠ[𝓝 x] radialExt u := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact radialExt_smul_pos u hy (inv_pos.mpr hnx)
  have hdiff_p : DifferentiableAt ℝ (radialExt u) p.1 :=
    (hu.contDiffAt (isOpen_ne.mem_nhds (sphere_ne_zero p))).differentiableAt (by norm_num)
  have hdiff_p' : HasFDerivAt (radialExt u) (fderiv ℝ (radialExt u) p.1) (‖x‖⁻¹ • x) :=
    hpx ▸ hdiff_p.hasFDerivAt
  have hsmul : HasFDerivAt (fun y : E3 => ‖x‖⁻¹ • y)
      ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul ‖x‖⁻¹
  have hcomp : HasFDerivAt (fun y : E3 => radialExt u (‖x‖⁻¹ • y))
      ((fderiv ℝ (radialExt u) p.1).comp ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E3)) x :=
    hdiff_p'.comp x hsmul
  have hfderiv_eq := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  have hlin := congrArg (fun L : E3 →L[ℝ] ℝ => L (rotVec k x)) hfderiv_eq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at hlin
  rw [hlin, ← map_smul, ← hpx]

lemma contDiffOn_rotDeriv {u : S2 → ℝ} {m : ℕ}
    (hu : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (radialExt u) {x : E3 | x ≠ 0}) (k : Fin 3) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (radialExt (rotDeriv k u)) {x : E3 | x ≠ 0} := by
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0} :=
    hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have heq : Set.EqOn (radialExt (rotDeriv k u))
      (fun x : E3 => fderiv ℝ (radialExt u) x (rotVec k x)) {x : E3 | x ≠ 0} :=
    fun _ hx => radialExt_rotDeriv_eq hu1 k hx
  refine ContDiffOn.congr ?_ heq
  have hfderiv : ContDiffOn ℝ (m : WithTop ℕ∞) (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by simp)
  exact hfderiv.clm_apply (rotVec k).contDiff.contDiffOn

lemma rotDeriv_isSmoothOnS2 {u : S2 → ℝ} (hu : IsSmoothOnS2 u) (k : Fin 3) :
    IsSmoothOnS2 (rotDeriv k u) := by
  rw [IsSmoothOnS2, contDiffOn_infty]
  intro m
  exact contDiffOn_rotDeriv (hu.of_le (by exact_mod_cast le_top)) k

/-- Skew-adjointness of `L_k = rotDeriv k` on `S²`. -/
lemma integral_rotDeriv_mul {u v : S2 → ℝ}
    (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    (hv : ContDiffOn ℝ 1 (radialExt v) {x : E3 | x ≠ 0}) (k : Fin 3) :
    ∫ p, rotDeriv k u p * v p ∂sphereMeasure =
      - ∫ p, u p * rotDeriv k v p ∂sphereMeasure := by
  let F : ℝ → S2 → ℝ := fun θ p => u (sphereMap (rotMap k θ) p) * v (sphereMap (rotMap k θ) p)
  let F' : ℝ → S2 → ℝ := fun θ p =>
    rotDeriv k u (sphereMap (rotMap k θ) p) * v (sphereMap (rotMap k θ) p) +
    u (sphereMap (rotMap k θ) p) * rotDeriv k v (sphereMap (rotMap k θ) p)
  have hconst : ∀ θ : ℝ, ∫ p, F θ p ∂sphereMeasure = ∫ p, F 0 p ∂sphereMeasure := by
    intro θ
    have hmp := measurePreserving_sphereMap (rotMap k θ)
    have h0 : ∀ p, F 0 p = u p * v p := fun p => by
      simp [F, sphereMap, rotMap_zero]
    simp_rw [h0]
    let hme : MeasurableEquiv S2 S2 :=
      (Homeomorph.mk
        { toFun := sphereMap (rotMap k θ)
          invFun := sphereMap (rotMap k (-θ))
          left_inv := fun p => by
            ext1; change rotLinear k (-θ) (rotLinear k θ p.1) = p.1
            exact rotLinear_comp_neg k θ p.1
          right_inv := fun p => by
            ext1; change rotLinear k θ (rotLinear k (-θ) p.1) = p.1
            simpa using rotLinear_comp_neg k (-θ) p.1 }
        (continuous_sphereMap _) (continuous_sphereMap _)).toMeasurableEquiv
    have hmp_me : MeasurePreserving hme sphereMeasure sphereMeasure := hmp
    exact hmp_me.integral_comp' (g := fun p => u p * v p)
  have hu_cont : Continuous u := continuous_of_contDiffOn_radialExt hu
  have hv_cont : Continuous v := continuous_of_contDiffOn_radialExt hv
  have hdu_cont : Continuous (rotDeriv k u) :=
    continuous_of_contDiffOn_radialExt (contDiffOn_rotDeriv (m := 0) (by simpa using hu) k)
  have hdv_cont : Continuous (rotDeriv k v) :=
    continuous_of_contDiffOn_radialExt (contDiffOn_rotDeriv (m := 0) (by simpa using hv) k)
  obtain ⟨Mu, hMu⟩ := exists_bound_on_S2 hu_cont
  obtain ⟨Mv, hMv⟩ := exists_bound_on_S2 hv_cont
  obtain ⟨Mdu, hMdu⟩ := exists_bound_on_S2 hdu_cont
  obtain ⟨Mdv, hMdv⟩ := exists_bound_on_S2 hdv_cont
  let B : ℝ := max Mdu 0 * max Mv 0 + max Mu 0 * max Mdv 0
  have hF'_bound : ∀ θ p, ‖F' θ p‖ ≤ B := by
    intro θ p
    set q := sphereMap (rotMap k θ) p
    have h1 : ‖rotDeriv k u q * v q‖ ≤ max Mdu 0 * max Mv 0 := by
      rw [norm_mul]
      exact mul_le_mul ((hMdu q).trans (le_max_left _ _))
        ((hMv q).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have h2 : ‖u q * rotDeriv k v q‖ ≤ max Mu 0 * max Mdv 0 := by
      rw [norm_mul]
      exact mul_le_mul ((hMu q).trans (le_max_left _ _))
        ((hMdv q).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hderiv : HasDerivAt (fun θ => ∫ p, F θ p ∂sphereMeasure) (∫ p, F' 0 p ∂sphereMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      (bound := fun _ : S2 => B) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun θ =>
        ((hu_cont.comp (continuous_sphereMap (rotMap k θ))).mul
          (hv_cont.comp (continuous_sphereMap (rotMap k θ)))).aestronglyMeasurable
    · exact ((hu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
        (hv_cont.comp (continuous_sphereMap (rotMap k 0)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · exact (((hdu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
          (hv_cont.comp (continuous_sphereMap (rotMap k 0)))).add
        ((hu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
          (hdv_cont.comp (continuous_sphereMap (rotMap k 0))))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p θ _ => hF'_bound θ p
    · exact integrable_const B
    · exact Filter.Eventually.of_forall fun p θ _ =>
        (hasDerivAt_comp_rotMap hu k p θ).mul (hasDerivAt_comp_rotMap hv k p θ)
  have hderiv0 : HasDerivAt (fun θ => ∫ p, F θ p ∂sphereMeasure) 0 0 := by
    have hfun : (fun θ => ∫ p, F θ p ∂sphereMeasure) = fun _ => ∫ p, F 0 p ∂sphereMeasure :=
      funext hconst
    rw [hfun]
    exact hasDerivAt_const 0 _
  have hzero : ∫ p, F' 0 p ∂sphereMeasure = 0 := hderiv.unique hderiv0
  have hF'0 : ∀ p, F' 0 p = rotDeriv k u p * v p + u p * rotDeriv k v p := fun p => by
    simp [F', sphereMap, rotMap_zero]
  simp_rw [hF'0] at hzero
  have hint1 : Integrable (fun p => rotDeriv k u p * v p) sphereMeasure :=
    (hdu_cont.mul hv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p => u p * rotDeriv k v p) sphereMeasure :=
    (hu_cont.mul hdv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2] at hzero
  linarith

/-! Euler degree-0 identities and Casimir identity `Δ_{S²} u = L₀² u + L₁² u + L₂² u` -/

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma euler_deg0_first {u : S2 → ℝ} (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    {x : E3} (hx : x ≠ 0) : fderiv ℝ (radialExt u) x x = 0 := by
  have hev : (fun t : ℝ => radialExt u (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => radialExt u x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact radialExt_smul_pos u hx ht
  have hdiff : DifferentiableAt ℝ (radialExt u) x :=
    (hu.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by norm_num)
  have hdiff' : HasFDerivAt (radialExt u) (fderiv ℝ (radialExt u) x) ((1 : ℝ) • x) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hd1 : HasDerivAt (fun t : ℝ => radialExt u (t • x)) (fderiv ℝ (radialExt u) x x) 1 := by
    simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 1 hsmul
  have hd2 : HasDerivAt (fun t : ℝ => radialExt u (t • x)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (radialExt u x)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

lemma euler_deg0_second {u : S2 → ℝ} (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0})
    {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x x = 0 := by
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {y : E3 | y ≠ 0} := hu.of_le (by norm_num)
  have hev : (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x) =ᶠ[𝓝 (1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have htpos : 0 < t := ht
    have h := euler_deg0_first hu1 (smul_ne_zero htpos.ne' hx)
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left htpos.ne'
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {y : E3 | y ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ (radialExt u) y x) x :=
    ((hfderiv_c1.clm_apply contDiffOn_const).contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hdiff' : HasFDerivAt (fun y => fderiv ℝ (radialExt u) y x)
      (fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x) ((1 : ℝ) • x) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x)
      (fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x x) 1 := by
    simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 1 hsmul
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

lemma e3_eq_sum_single (v : E3) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Fin.sum_univ_three]
  fin_cases j <;> simp

lemma casimir_identity {u : S2 → ℝ} (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0})
    (p : S2) :
    laplacianS2 u p = ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p := by
  have hp0 : p.1 ≠ 0 := sphere_ne_zero p
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0} := hu.of_le (by norm_num)
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (radialExt u)) p.1 :=
    (hfderiv_c1.contDiffAt (isOpen_ne.mem_nhds hp0)).differentiableAt (by norm_num)
  set H : E3 →L[ℝ] E3 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (radialExt u)) p.1
  have hH_apply : ∀ v w : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt u) x v) p.1 w = H w v := by
    intro v w
    have h := (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v p.1)).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L w) h
    simpa [H] using h'
  have hrot_term : ∀ k : Fin 3,
      rotDeriv k (rotDeriv k u) p =
        H (rotVec k p.1) (rotVec k p.1) + fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) := by
    intro k
    have hev : radialExt (rotDeriv k u) =ᶠ[𝓝 p.1]
        fun x : E3 => fderiv ℝ (radialExt u) x (rotVec k x) := by
      filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
      exact radialExt_rotDeriv_eq hu1 k hx
    rw [rotDeriv, hev.fderiv_eq]
    have hprod := hfderiv_diff.hasFDerivAt.clm_apply (rotVec k).hasFDerivAt
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L (rotVec k p.1)) hprod.fderiv
    have h'' : fderiv ℝ (fun y => fderiv ℝ (radialExt u) y (rotVec k y)) p.1 (rotVec k p.1) =
        fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) +
          H (rotVec k p.1) (rotVec k p.1) := by simpa [H] using h'
    linarith
  simp_rw [hrot_term]
  rw [Finset.sum_add_distrib]
  have hsum2 : ∑ k : Fin 3, fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) = 0 := by
    rw [← map_sum]
    have hvec : ∑ k : Fin 3, rotVec k (rotVec k p.1) = (-2 : ℝ) • p.1 := by
      ext i
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring
    rw [hvec, map_smul, euler_deg0_first hu1 hp0, smul_zero]
  rw [hsum2, add_zero]
  have hbilin : ∀ v w : E3,
      H v w = ∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro v w
    conv_lhs => rw [e3_eq_sum_single v, e3_eq_sum_single w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have heuler2 : H p.1 p.1 = 0 := by
    rw [← hH_apply p.1 p.1]
    exact euler_deg0_second hu hp0
  have hlap : laplacianS2 u p = ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    unfold laplacianS2
    refine Finset.sum_congr rfl fun i _ => hH_apply _ _
  rw [hlap]
  have hcoord_id : ∀ i j : Fin 3,
      ∑ k : Fin 3, rotVec k p.1 i * rotVec k p.1 j = (if i = j then 1 else 0) - p.1 i * p.1 j := by
    intro i j
    have hsq := sphere_coord_sq p
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> linarith
  have hdiag_sum : ∑ i : Fin 3, ∑ j : Fin 3,
      (if i = j then (1 : ℝ) else 0) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji.symm, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, one_mul]
  have hp_sum : ∑ i : Fin 3, ∑ j : Fin 3,
      (p.1 i * p.1 j) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
    rw [← hbilin p.1 p.1, heuler2]
  calc ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      = ∑ i : Fin 3, ∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) - p.1 i * p.1 j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            rw [hdiag_sum, hp_sum, sub_zero]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, rotVec k p.1 i * rotVec k p.1 j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp_rw [hcoord_id]
    _ = ∑ k : Fin 3, H (rotVec k p.1) (rotVec k p.1) := by
            have hstep : ∑ k : Fin 3, H (rotVec k p.1) (rotVec k p.1) =
                ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                  (rotVec k p.1 i * rotVec k p.1 j) *
                    H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
              Finset.sum_congr rfl fun k _ => hbilin _ _
            rw [hstep]
            simp_rw [Finset.sum_mul]
            calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
                = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
                    Finset.sum_comm

lemma laplacianS2_isSmoothOnS2 {u : S2 → ℝ} (hu : IsSmoothOnS2 u) :
    IsSmoothOnS2 (laplacianS2 u) := by
  have hfun : laplacianS2 u = fun p => ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p := by
    ext p; exact casimir_identity (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p
  rw [hfun]
  have heq : Set.EqOn (radialExt (fun p => ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p))
      (fun x => ∑ k : Fin 3, radialExt (rotDeriv k (rotDeriv k u)) x) {x : E3 | x ≠ 0} := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [radialExt, hx']
  refine ContDiffOn.congr ?_ heq
  exact ContDiffOn.sum fun k _ => rotDeriv_isSmoothOnS2 (rotDeriv_isSmoothOnS2 hu k) k

lemma integral_laplacianS2_mul {u v : S2 → ℝ} (hu : IsSmoothOnS2 u) (hv : IsSmoothOnS2 v) :
    ∫ p, laplacianS2 u p * v p ∂sphereMeasure =
      - ∑ k : Fin 3, ∫ p, rotDeriv k u p * rotDeriv k v p ∂sphereMeasure := by
  have hfun : ∀ p, laplacianS2 u p * v p = ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p * v p := by
    intro p; rw [casimir_identity (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p, Finset.sum_mul]
  simp_rw [hfun]
  rw [integral_finsetSum]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_rotDeriv_mul ((rotDeriv_isSmoothOnS2 hu k).of_le (by exact_mod_cast le_top))
      (hv.of_le (by exact_mod_cast le_top)) k
  · intro k _
    exact ((continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (rotDeriv_isSmoothOnS2 hu k) k)).mul
      (continuous_of_contDiffOn_radialExt hv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

lemma integral_laplacianS2_symm {u v : S2 → ℝ} (hu : IsSmoothOnS2 u) (hv : IsSmoothOnS2 v) :
    ∫ p, laplacianS2 u p * v p ∂sphereMeasure = ∫ p, u p * laplacianS2 v p ∂sphereMeasure := by
  rw [integral_laplacianS2_mul hu hv]
  have h2 := integral_laplacianS2_mul hv hu
  have hswap : ∫ p, laplacianS2 v p * u p ∂sphereMeasure = ∫ p, u p * laplacianS2 v p ∂sphereMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)
  rw [hswap] at h2
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)
lemma poly_eval_contDiff (R : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => MvPolynomial.eval x R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    have hfun : (fun x : E3 => MvPolynomial.eval x (p + q)) =
        fun x : E3 => MvPolynomial.eval x p + MvPolynomial.eval x q := by ext x; simp
    rw [hfun]; exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun x : E3 => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x : E3 => MvPolynomial.eval x p * EuclideanSpace.proj i x := by ext x; simp
    rw [hfun]
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
    exact hp.mul hproj

lemma poly_isSmoothOnS2 (R : MvPolynomial (Fin 3) ℝ) :
    IsSmoothOnS2 (fun p : S2 => MvPolynomial.eval p.1 R) := by
  have heq : Set.EqOn (radialExt (fun p : S2 => MvPolynomial.eval p.1 R))
      (fun x : E3 => MvPolynomial.eval (‖x‖⁻¹ • x) R) {x : E3 | x ≠ 0} := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [radialExt, hx', radialProj_of_ne_zero hx']
  refine ContDiffOn.congr ?_ heq
  have hnorm_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => ‖x‖) {x : E3 | x ≠ 0} :=
    contDiffOn_id.norm ℝ fun x hx => hx
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => ‖x‖⁻¹ • x) {x : E3 | x ≠ 0} :=
    (hnorm_c.inv fun x hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  exact (poly_eval_contDiff R).contDiffOn.comp hnorm (Set.mapsTo_univ _ _)

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
abbrev P3 : Type := MvPolynomial (Fin 3) ℝ

def evalS2 (P : P3) (p : S2) : ℝ := MvPolynomial.eval p.1 P

def evalL2 (P : P3) : L2S2 := mkL2 (evalS2 P)

lemma evalS2_continuous (P : P3) : Continuous (evalS2 P) :=
  continuous_of_contDiffOn_radialExt (poly_isSmoothOnS2 P)

lemma evalS2_memLp (P : P3) : MemLp (evalS2 P) 2 sphereMeasure :=
  memLp_of_continuous (evalS2_continuous P)

def evalL2Lin : P3 →ₗ[ℝ] L2S2 where
  toFun := evalL2
  map_add' P Q := by
    have hfun : evalS2 (P + Q) = fun p => evalS2 P p + evalS2 Q p := by
      ext p; simp [evalS2]
    rw [evalL2, hfun, mkL2_add (evalS2_memLp P) (evalS2_memLp Q)]; rfl
  map_smul' c P := by
    have hfun : evalS2 (c • P) = fun p => c * evalS2 P p := by
      ext p; simp [evalS2]
    rw [evalL2, hfun, mkL2_smul c (evalS2_memLp P)]; rfl

def rSqPoly : P3 :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

lemma evalS2_rSqPoly (p : S2) : evalS2 rSqPoly p = 1 := by
  simp only [evalS2, rSqPoly, map_add, map_pow, MvPolynomial.eval_X]
  exact sphere_coord_sq p

lemma evalS2_rSqPoly_mul (P : P3) (p : S2) : evalS2 (rSqPoly * P) p = evalS2 P p := by
  simp only [evalS2, map_mul]
  change evalS2 rSqPoly p * evalS2 P p = evalS2 P p
  rw [evalS2_rSqPoly p, one_mul]

def polyLap : P3 →ₗ[ℝ] P3 :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 0).toLinearMap +
  (MvPolynomial.pderiv 1).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap +
  (MvPolynomial.pderiv 2).toLinearMap.comp (MvPolynomial.pderiv 2).toLinearMap

def polyRot (k : Fin 3) : P3 →ₗ[ℝ] P3 :=
  match k.1 with
  | 0 => (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 2).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 1).toLinearMap
  | 1 => (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 0).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 2).toLinearMap
  | _ => (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 1).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 0).toLinearMap

def eulerOp : P3 →ₗ[ℝ] P3 :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 0).toLinearMap +
  (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 1).toLinearMap +
  (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 2).toLinearMap

lemma polyLap_apply (P : P3) :
    polyLap P = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) +
      MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 P) := rfl

lemma polyRot_apply_0 (P : P3) :
    polyRot 0 P = MvPolynomial.X 1 * MvPolynomial.pderiv 2 P - MvPolynomial.X 2 * MvPolynomial.pderiv 1 P := rfl
lemma polyRot_apply_1 (P : P3) :
    polyRot 1 P = MvPolynomial.X 2 * MvPolynomial.pderiv 0 P - MvPolynomial.X 0 * MvPolynomial.pderiv 2 P := rfl
lemma polyRot_apply_2 (P : P3) :
    polyRot 2 P = MvPolynomial.X 0 * MvPolynomial.pderiv 1 P - MvPolynomial.X 1 * MvPolynomial.pderiv 0 P := rfl

lemma eulerOp_apply (P : P3) :
    eulerOp P = MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 P +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 P := rfl

lemma fderiv_eval_poly (P : P3) (x v : E3) :
    fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) x v =
      ∑ i : Fin 3, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (MvPolynomial.C a : P3)) = fun _ => a := by
      ext y; simp
    rw [hfun]
    simp
  | add p q hp hq =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (p + q)) =
        (fun y : E3 => MvPolynomial.eval y p) + (fun y : E3 => MvPolynomial.eval y q) := by
      ext y; simp
    have hdp : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y p) x :=
      (poly_eval_contDiff p).contDiffAt.differentiableAt (by simp)
    have hdq : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y q) x :=
      (poly_eval_contDiff q).contDiffAt.differentiableAt (by simp)
    rw [hfun, (hdp.hasFDerivAt.add hdq.hasFDerivAt).fderiv]
    simp only [add_apply, hp, hq, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (p * MvPolynomial.X j)) =
        (fun y : E3 => MvPolynomial.eval y p) * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) := by
      ext y; simp
    have hdp : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y p) x :=
      (poly_eval_contDiff p).contDiffAt.differentiableAt (by simp)
    have hdj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt
    rw [hfun, (hdp.hasFDerivAt.mul hdj).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp, Fin.sum_univ_three,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X]
    fin_cases j <;> simp <;> ring

lemma rotDeriv_evalS2 (k : Fin 3) (P : P3) (p : S2) :
    rotDeriv k (evalS2 P) p = evalS2 (polyRot k P) p := by
  have hd1 := hasDerivAt_comp_rotMap ((poly_isSmoothOnS2 P).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) k p 0
  have hfun : (fun t : ℝ => evalS2 P (sphereMap (rotMap k t) p)) =
      fun t : ℝ => MvPolynomial.eval (rotMap k t p.1) P := by
    ext t; rfl
  have hdiff : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 :=
    (poly_eval_contDiff P).contDiffAt.differentiableAt (by simp)
  have hrot0 : HasDerivAt (fun t : ℝ => rotMap k t p.1) (rotVec k p.1) 0 := by
    simpa [rotMap_zero] using hasDerivAt_rotMap k p.1 0
  have hdiff' : HasFDerivAt (fun y : E3 => MvPolynomial.eval y P)
      (fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1) (rotMap k 0 p.1) := by
    simpa [rotMap_zero] using hdiff.hasFDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => evalS2 P (sphereMap (rotMap k t) p))
      (fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 (rotVec k p.1)) 0 := by
    rw [hfun]
    exact hdiff'.comp_hasDerivAt 0 hrot0
  have heq : rotDeriv k (evalS2 P) (sphereMap (rotMap k 0) p) =
      fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 (rotVec k p.1) := hd1.unique hd2
  have hsp0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
  rw [hsp0, fderiv_eval_poly, Fin.sum_univ_three] at heq
  rw [heq]
  fin_cases k <;>
    simp [evalS2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
      rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring

lemma polyRot_mul_X (k j : Fin 3) (P : P3) :
    polyRot k (P * MvPolynomial.X j) = polyRot k P * MvPolynomial.X j + P * polyRot k (MvPolynomial.X j) := by
  fin_cases k <;> fin_cases j <;>
    simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, MvPolynomial.pderiv_X] <;> ring

lemma eulerOp_mul_X (j : Fin 3) (P : P3) :
    eulerOp (P * MvPolynomial.X j) = eulerOp P * MvPolynomial.X j + P * MvPolynomial.X j := by
  fin_cases j <;> simp [eulerOp_apply, MvPolynomial.pderiv_X] <;> ring

lemma polyLap_mul_X (j : Fin 3) (P : P3) :
    polyLap (P * MvPolynomial.X j) = polyLap P * MvPolynomial.X j + 2 * MvPolynomial.pderiv j P := by
  fin_cases j <;>
    simp [polyLap_apply, MvPolynomial.pderiv_X] <;> ring

lemma pderiv_comm_P3 (i j : Fin 3) (P : P3) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  ext d
  simp only [MvPolynomial.coeff_pderiv, add_right_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]; ring

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma polyRot_comm_polyLap (k : Fin 3) (P : P3) :
    polyLap (polyRot k P) = polyRot k (polyLap P) := by
  have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  induction P using MvPolynomial.induction_on with
  | C a =>
    fin_cases k <;> simp [hk0, hk1, hk2, polyLap_apply, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j ih =>
    have h01 := pderiv_comm_P3 0 1 p
    have h02 := pderiv_comm_P3 0 2 p
    have h12 := pderiv_comm_P3 1 2 p
    have h010 := pderiv_comm_P3 0 1 (MvPolynomial.pderiv 0 p)
    have h020 := pderiv_comm_P3 0 2 (MvPolynomial.pderiv 0 p)
    have h121 := pderiv_comm_P3 1 2 (MvPolynomial.pderiv 1 p)
    have h011 := pderiv_comm_P3 0 1 (MvPolynomial.pderiv 1 p)
    have h022 := pderiv_comm_P3 0 2 (MvPolynomial.pderiv 2 p)
    have h122 := pderiv_comm_P3 1 2 (MvPolynomial.pderiv 2 p)
    have hp2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : P3) = 0 := fun i => by
      rw [show (2 : P3) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
      exact MvPolynomial.pderiv_C
    rw [polyRot_mul_X, map_add, polyLap_mul_X, polyLap_mul_X, map_add, polyRot_mul_X, ih]
    fin_cases k <;> fin_cases j <;>
      simp [hk0, hk1, hk2, hp2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
        polyLap_apply, MvPolynomial.pderiv_X,
        h01, h02, h12, h011, h022, h122] <;>
      ring

lemma poly_casimir (P : P3) :
    ∑ k : Fin 3, polyRot k (polyRot k P) = rSqPoly * polyLap P - eulerOp (eulerOp P) - eulerOp P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [Fin.sum_univ_three]
    simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, polyLap_apply, eulerOp_apply]
  | add p q hp hq =>
    simp only [map_add, Finset.sum_add_distrib, hp, hq, mul_add]
    ring
  | mul_X p j ih =>
    have hstep_rot : ∀ k : Fin 3,
        polyRot k (polyRot k (p * MvPolynomial.X j)) =
          polyRot k (polyRot k p) * MvPolynomial.X j +
          2 * polyRot k p * polyRot k (MvPolynomial.X j) +
          p * polyRot k (polyRot k (MvPolynomial.X j)) := by
      intro k
      have h1 := polyRot_mul_X k j p
      rw [h1, map_add, polyRot_mul_X]
      have hleib : ∀ a b : P3, polyRot k (a * b) = polyRot k a * b + a * polyRot k b := by
        intro a b
        fin_cases k <;> simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2] <;> ring
      rw [hleib p (polyRot k (MvPolynomial.X j))]
      ring
    simp_rw [hstep_rot, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [ih, polyLap_mul_X, eulerOp_mul_X, map_add, eulerOp_mul_X, eulerOp_mul_X]
    have hrem : (∑ k : Fin 3, 2 * polyRot k p * polyRot k (MvPolynomial.X j)) +
        p * (∑ k : Fin 3, polyRot k (polyRot k (MvPolynomial.X j))) =
        2 * rSqPoly * MvPolynomial.pderiv j p - 2 * eulerOp p * MvPolynomial.X j - 2 * p * MvPolynomial.X j := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases j <;>
        simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, rSqPoly, eulerOp_apply,
          MvPolynomial.pderiv_X] <;> ring
    linear_combination hrem

lemma eulerOp_of_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    eulerOp P = (ℓ : ℝ) • P := by
  have hmon : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 = ℓ →
      eulerOp (MvPolynomial.monomial d (1 : ℝ)) = (ℓ : ℝ) • MvPolynomial.monomial d (1 : ℝ) := by
    intro d hd
    have hpd : ∀ i : Fin 3,
        MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (1 : ℝ)) =
          (d i : ℝ) • MvPolynomial.monomial d (1 : ℝ) := by
      intro i
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
          ext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        rw [hadd, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
    rw [eulerOp_apply, hpd 0, hpd 1, hpd 2, ← add_smul, ← add_smul]
    congr 1; exact_mod_cast hd
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = ℓ := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    simpa using h1
  have hsm : MvPolynomial.monomial d (P.coeff d) = P.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, hmon d hdeg, smul_comm]

lemma pderiv_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) (i : Fin 3) :
    (MvPolynomial.pderiv i P).IsHomogeneous (ℓ - 1) := by
  intro d hd
  have hcoeff : (MvPolynomial.pderiv i P).coeff d = P.coeff (d + Finsupp.single i 1) * ((d i + 1 : ℕ) : ℝ) := by
    rw [MvPolynomial.coeff_pderiv]; push_cast; ring
  rw [hcoeff] at hd
  have hPne : P.coeff (d + Finsupp.single i 1) ≠ 0 := fun h => hd (by simp [h])
  have h1 := hP hPne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1 ⊢
  fin_cases i <;> simp at h1 ⊢ <;> omega

lemma polyRot_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) (k : Fin 3) :
    (polyRot k P).IsHomogeneous ℓ := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have h0 : ∀ i : Fin 3, MvPolynomial.pderiv i P = 0 := by
      intro i; ext d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have hne : P.coeff (d + Finsupp.single i 1) = 0 := by
        by_contra h
        have h1 := hP h
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
        fin_cases i <;> simp at h1
      simp [hne]
    have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases k <;> simp only [hk0, hk1, hk2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
      h0, mul_zero, sub_self] <;> exact MvPolynomial.isHomogeneous_zero (Fin 3) ℝ 0
  · have hX : ∀ i : Fin 3, (MvPolynomial.X i : P3).IsHomogeneous 1 := fun i =>
      MvPolynomial.isHomogeneous_X ℝ i
    have hadd : 1 + (ℓ - 1) = ℓ := by omega
    have hterm : ∀ i j : Fin 3, (MvPolynomial.X i * MvPolynomial.pderiv j P).IsHomogeneous ℓ :=
      fun i j => hadd ▸ (hX i).mul (pderiv_isHomogeneous hP j)
    fin_cases k
    · exact (hterm 1 2).sub (hterm 2 1)
    · exact (hterm 2 0).sub (hterm 0 2)
    · exact (hterm 0 1).sub (hterm 1 0)

lemma polyLap_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    (polyLap P).IsHomogeneous (ℓ - 2) := by
  rw [polyLap_apply]
  have hsub : ∀ i : Fin 3, (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)).IsHomogeneous (ℓ - 2) := by
    intro i
    have h1 := pderiv_isHomogeneous (pderiv_isHomogeneous hP i) i
    simpa [Nat.sub_sub] using h1
  exact ((hsub 0).add (hsub 1)).add (hsub 2)

lemma polyLap_eq_zero_of_lt_two {ℓ : ℕ} (hℓ : ℓ < 2) {P : P3} (hP : P.IsHomogeneous ℓ) :
    polyLap P = 0 := by
  rw [polyLap_apply]
  have h0 : ∀ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0 := by
    intro i; ext d
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    have hne : P.coeff (d + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
      by_contra h
      have h1 := hP h
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      fin_cases i <;> simp at h1 <;> omega
    simp [hne]
  simp [h0]

lemma rSqPoly_isHomogeneous : rSqPoly.IsHomogeneous 2 := by
  unfold rSqPoly
  have h : ∀ i : Fin 3, (MvPolynomial.X i ^ 2 : P3).IsHomogeneous 2 := fun i => by
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
  exact ((h 0).add (h 1)).add (h 2)

lemma rSqPoly_ne_zero : rSqPoly ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) h
  simp [rSqPoly] at this
  norm_num at this

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
/-! Fischer inner product and harmonic decomposition `V_ℓ = H_ℓ ⊕ r² V_{ℓ - 2}` -/

def factProd (d : Fin 3 →₀ ℕ) : ℝ :=
  ((Nat.factorial (d 0) * Nat.factorial (d 1) * Nat.factorial (d 2) : ℕ) : ℝ)

lemma factProd_pos (d : Fin 3 →₀ ℕ) : 0 < factProd d := by
  unfold factProd
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)

def fischer (P Q : P3) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * Q.coeff d * factProd d

lemma fischer_eq_sum_of_subset (P Q : P3) {s : Finset (Fin 3 →₀ ℕ)}
    (hs : P.support ⊆ s) :
    fischer P Q = ∑ d ∈ s, P.coeff d * Q.coeff d * factProd d := by
  unfold fischer
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, zero_mul]

lemma fischer_symm (P Q : P3) : fischer P Q = fischer Q P := by
  rw [fischer_eq_sum_of_subset P Q Finset.subset_union_left,
    fischer_eq_sum_of_subset Q P Finset.subset_union_right]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma fischer_add_left (P₁ P₂ Q : P3) :
    fischer (P₁ + P₂) Q = fischer P₁ Q + fischer P₂ Q := by
  let s := P₁.support ∪ P₂.support
  have h12 : (P₁ + P₂).support ⊆ s := MvPolynomial.support_add
  rw [fischer_eq_sum_of_subset (P₁ + P₂) Q h12,
    fischer_eq_sum_of_subset P₁ Q Finset.subset_union_left,
    fischer_eq_sum_of_subset P₂ Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by simp only [MvPolynomial.coeff_add]; ring

lemma fischer_add_right (P Q₁ Q₂ : P3) :
    fischer P (Q₁ + Q₂) = fischer P Q₁ + fischer P Q₂ := by
  rw [fischer_symm, fischer_add_left, fischer_symm Q₁ P, fischer_symm Q₂ P]

lemma fischer_smul_left (c : ℝ) (P Q : P3) :
    fischer (c • P) Q = c * fischer P Q := by
  rw [fischer_eq_sum_of_subset (c • P) Q MvPolynomial.support_smul, fischer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by simp only [MvPolynomial.coeff_smul, smul_eq_mul]; ring

lemma fischer_smul_right (c : ℝ) (P Q : P3) :
    fischer P (c • Q) = c * fischer P Q := by
  rw [fischer_symm, fischer_smul_left, fischer_symm]

lemma fischer_zero_left (Q : P3) : fischer 0 Q = 0 := by simp [fischer]
lemma fischer_zero_right (P : P3) : fischer P 0 = 0 := by rw [fischer_symm, fischer_zero_left]

lemma fischer_self_eq_zero {P : P3} (h : fischer P P = 0) : P = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hd : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hnn : ∀ e ∈ P.support, 0 ≤ P.coeff e * P.coeff e * factProd e := fun e _ =>
    mul_nonneg (mul_self_nonneg _) (factProd_pos e).le
  have hle : P.coeff d * P.coeff d * factProd d ≤ fischer P P :=
    Finset.single_le_sum hnn hd
  have hpos : 0 < P.coeff d * P.coeff d * factProd d :=
    mul_pos (mul_self_pos.mpr hne) (factProd_pos d)
  linarith

lemma fischer_monomial_monomial (d e : Fin 3 →₀ ℕ) :
    fischer (MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.monomial e (1 : ℝ)) =
      if d = e then factProd d else 0 := by
  rw [fischer, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_mul, MvPolynomial.coeff_monomial]
  by_cases h : e = d
  · subst h; simp
  · simp [h, Ne.symm h]

lemma fischer_X_mul (i : Fin 3) (P Q : P3) :
    fischer (MvPolynomial.X i * P) Q = fischer P (MvPolynomial.pderiv i Q) := by
  have hmon : ∀ d e : Fin 3 →₀ ℕ,
      fischer (MvPolynomial.X i * MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.monomial e (1 : ℝ)) =
        fischer (MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.pderiv i (MvPolynomial.monomial e (1 : ℝ))) := by
    intro d e
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, fischer_monomial_monomial,
      MvPolynomial.pderiv_monomial, one_mul]
    have hsm : MvPolynomial.monomial (e - Finsupp.single i 1) ((e i : ℕ) : ℝ) =
        ((e i : ℕ) : ℝ) • MvPolynomial.monomial (e - Finsupp.single i 1) (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, fischer_smul_right, fischer_monomial_monomial]
    by_cases hei : e i = 0
    · have hne : Finsupp.single i 1 + d ≠ e := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h; simp [hei] at this
      simp [hei, hne]
    · have hiff : Finsupp.single i 1 + d = e ↔ d = e - Finsupp.single i 1 := by
        constructor
        · intro h; subst h; ext j; by_cases hji : j = i
          · subst hji; simp
          · simp
        · intro h; subst h; ext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
      by_cases h : Finsupp.single i 1 + d = e
      · rw [if_pos h, if_pos (hiff.mp h), ← h]
        unfold factProd
        have hfac : ∀ n : ℕ, (1 + n).factorial = (n + 1) * n.factorial := fun n => by
          rw [add_comm]; exact Nat.factorial_succ n
        fin_cases i <;>
          simp [Finsupp.add_apply, hfac] <;>
          ring
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero]
  have hsum_left : ∀ (f : P3 → ℝ), (∀ a b, f (a + b) = f a + f b) → (∀ c a, f (c • a) = c * f a) →
      f 0 = 0 → ∀ R : P3, f R = ∑ d ∈ R.support, R.coeff d * f (MvPolynomial.monomial d 1) := by
    intro f hadd hsmul h0 R
    conv_lhs => rw [R.as_sum]
    have hsum : ∀ s : Finset (Fin 3 →₀ ℕ), ∀ g : (Fin 3 →₀ ℕ) → P3,
        f (∑ d ∈ s, g d) = ∑ d ∈ s, f (g d) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : MvPolynomial.monomial d (R.coeff d) = R.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, hsmul]
  rw [hsum_left (fun R => fischer (MvPolynomial.X i * R) Q)
        (fun a b => by rw [mul_add, fischer_add_left])
        (fun c a => by rw [mul_smul_comm, fischer_smul_left])
        (by rw [mul_zero, fischer_zero_left]) P,
      hsum_left (fun R => fischer R (MvPolynomial.pderiv i Q))
        (fun a b => fischer_add_left a b _)
        (fun c a => fischer_smul_left c a _)
        (fischer_zero_left _) P]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [hsum_left (fun S => fischer (MvPolynomial.X i * MvPolynomial.monomial d 1) S)
        (fun a b => fischer_add_right _ a b)
        (fun c a => fischer_smul_right c _ a)
        (fischer_zero_right _) Q,
      hsum_left (fun S => fischer (MvPolynomial.monomial d 1) (MvPolynomial.pderiv i S))
        (fun a b => by rw [map_add, fischer_add_right])
        (fun c a => by rw [Derivation.map_smul, fischer_smul_right])
        (by rw [map_zero, fischer_zero_right]) Q]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hmon d e]

lemma fischer_rSqPoly_mul (P Q : P3) :
    fischer (rSqPoly * P) Q = fischer P (polyLap Q) := by
  have hsq : ∀ i : Fin 3,
      fischer (MvPolynomial.X i ^ 2 * P) Q = fischer P (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) := by
    intro i
    rw [sq, mul_assoc, fischer_X_mul, fischer_X_mul]
  rw [rSqPoly, add_mul, add_mul, fischer_add_left, fischer_add_left, hsq 0, hsq 1, hsq 2,
    polyLap_apply, fischer_add_right, fischer_add_right]

/-- Homogeneous degree-`ℓ` polynomials in `ℝ[x, y, z]`. -/
abbrev HomSub (ℓ : ℕ) : Submodule ℝ P3 :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℝ ℓ

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

lemma hom_finite (l : ℕ) : FiniteDimensional ℝ (HomSub l) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)

lemma hom_rank (l : ℕ) : Module.finrank ℝ (HomSub l) = (l+2)*(l+1)/2 := by
  classical
  let S := {d : Fin 3 →₀ ℕ | Finsupp.degree d = l}
  let e : Sym (Fin 3) l ≃ S := (Sym.equivNatSum (Fin 3) l).trans
    (Equiv.subtypeEquivRight (fun p => by simp [S,Finsupp.degree_apply,Finsupp.sum]))
  letI := Fintype.ofEquiv _ e
  unfold HomSub
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hf := (AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ) S).finrank_eq
  refine hf.trans ?_
  rw [Module.finrank_finsupp,Module.finrank_self,mul_one,← Fintype.card_congr e,
    Sym.card_sym_eq_choose,Fintype.card_fin,show 3+l-1 = l+2 by omega,Nat.choose_symm_add,
    Nat.choose_two_right]
  simp

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma exists_harm_decomp (ℓ : ℕ) (P : P3) (hP : P.IsHomogeneous ℓ) :
    ∃ H : P3, H.IsHomogeneous ℓ ∧ polyLap H = 0 ∧
      (2 ≤ ℓ → ∃ Q : P3, Q.IsHomogeneous (ℓ - 2) ∧ P = H + rSqPoly * Q) := by
  by_cases hℓ : 2 ≤ ℓ
  · have : FiniteDimensional ℝ (HomSub (ℓ - 2)) := hom_finite _
    let T : HomSub (ℓ - 2) →ₗ[ℝ] HomSub (ℓ - 2) := {
      toFun := fun Q => ⟨polyLap (rSqPoly * Q.1), by
        have h1 : (rSqPoly * Q.1).IsHomogeneous (2 + (ℓ - 2)) :=
          rSqPoly_isHomogeneous.mul Q.2
        have h2 := polyLap_isHomogeneous h1
        have heq : 2 + (ℓ - 2) - 2 = ℓ - 2 := by omega
        exact show (polyLap (rSqPoly * Q.1)).IsHomogeneous (ℓ - 2) by rwa [heq] at h2⟩
      map_add' := fun a b => by ext1; simp [mul_add, map_add]
      map_smul' := fun c a => by ext1; simp [map_smul] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨Q, hQ⟩ hTQ
      have h0 : polyLap (rSqPoly * Q) = 0 := congrArg Subtype.val hTQ
      have hf : fischer (rSqPoly * Q) (rSqPoly * Q) = 0 := by
        rw [fischer_rSqPoly_mul, h0, fischer_zero_right]
      have hmul0 : rSqPoly * Q = 0 := fischer_self_eq_zero hf
      have hQ0 : Q = 0 := (mul_eq_zero.mp hmul0).resolve_left rSqPoly_ne_zero
      ext1; exact hQ0
    have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
    obtain ⟨⟨Q, hQ⟩, hTQ⟩ := hT_surj ⟨polyLap P, polyLap_isHomogeneous hP⟩
    have hlapQ : polyLap (rSqPoly * Q) = polyLap P := congrArg Subtype.val hTQ
    refine ⟨P - rSqPoly * Q, ?_, ?_, fun _ => ⟨Q, hQ, by ring⟩⟩
    · have h2 : (rSqPoly * Q).IsHomogeneous ℓ := by
        have h := rSqPoly_isHomogeneous.mul hQ
        have heq : 2 + (ℓ - 2) = ℓ := by omega
        exact heq ▸ h
      exact hP.sub h2
    · rw [map_sub, hlapQ, sub_self]
  · refine ⟨P, hP, polyLap_eq_zero_of_lt_two (by omega) hP, fun h => absurd h hℓ⟩

/-- Space of homogeneous harmonic polynomials of degree `ℓ`. -/
def HarmPolySub (ℓ : ℕ) : Submodule ℝ P3 :=
  (HomSub ℓ) ⊓ LinearMap.ker polyLap

/-- Space of degree-`ℓ` spherical harmonics as a finite-dimensional subspace of `L²(S²)`. -/
def harmSub (ℓ : ℕ) : Submodule ℝ L2S2 :=
  Submodule.map evalL2Lin (HarmPolySub ℓ)

lemma harm_finite (l : ℕ) : FiniteDimensional ℝ (HarmPolySub l) := by
  letI := hom_finite l
  have h : HarmPolySub l ≤ HomSub l := inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma harm_rank_aux (l : ℕ) :
    Module.finrank ℝ (HarmPolySub (l+2)) + Module.finrank ℝ (HomSub l) ≤
    Module.finrank ℝ (HomSub (l+2)) := by
  letI := hom_finite l
  letI := hom_finite (l+2)
  letI := harm_finite (l+2)
  let A : (HarmPolySub (l+2) × HomSub l) →ₗ[ℝ] HomSub (l+2) := {
    toFun := fun p => ⟨p.1.1 + rSqPoly * p.2.1, by
      apply Submodule.add_mem _ p.1.2.1
      have h0 : (rSqPoly * p.2.1).IsHomogeneous (2+l) := rSqPoly_isHomogeneous.mul p.2.2
      rw [Nat.add_comm 2 l] at h0
      exact h0⟩
    map_add' := by intro x y; ext1; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]; abel
    map_smul' := by intro c x; ext1; simp [smul_add] }
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨H,hH⟩,⟨P,hP⟩⟩ hp
    have hz : H + rSqPoly * P = 0 := congrArg Subtype.val hp
    have h0 : polyLap H = 0 := hH.2
    have he : polyLap (rSqPoly * P) = 0 := by simpa [h0] using congrArg polyLap hz
    have hf : fischer (rSqPoly * P) (rSqPoly * P) = 0 := by
      rw [fischer_rSqPoly_mul,he,fischer_zero_right]
    have h1 : P = 0 := (mul_eq_zero.mp (fischer_self_eq_zero hf)).resolve_left rSqPoly_ne_zero
    have h2 : H = 0 := by simpa [h1] using hz
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

lemma harm_rank (l : ℕ) : Module.finrank ℝ (HarmPolySub l) ≤ 2*l+1 := by
  have : FiniteDimensional ℝ (HomSub l) := hom_finite l
  have h := Submodule.finrank_mono (show HarmPolySub l ≤ HomSub l from inf_le_left)
  rw [hom_rank] at h
  match l with
  | 0 => omega
  | 1 => omega
  | l+2 =>
    have hi := harm_rank_aux l
    rw [hom_rank, hom_rank,show (l+2+2)*(l+2+1) = (l+2)*(l+1) + 2*(2*(l+2)+1) by ring] at hi
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma finiteDimensional_harmSub (ℓ : ℕ) :
    FiniteDimensional ℝ (harmSub ℓ) ∧ Module.finrank ℝ (harmSub ℓ) ≤ 2*ℓ+1 := by
  have : FiniteDimensional ℝ (HomSub ℓ) := hom_finite _
  have hle : HarmPolySub ℓ ≤ HomSub ℓ := inf_le_left
  have : FiniteDimensional ℝ (HarmPolySub ℓ) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hrank_H : Module.finrank ℝ (HarmPolySub ℓ) ≤ 2*ℓ+1 :=
    harm_rank ℓ
  have hrange : harmSub ℓ = LinearMap.range (evalL2Lin.comp (HarmPolySub ℓ).subtype) := by
    ext x; simp [harmSub]
  have hmap : FiniteDimensional ℝ (harmSub ℓ) := by
    rw [hrange]; exact Module.Finite.range _
  have hrank_map : Module.finrank ℝ (harmSub ℓ) ≤ Module.finrank ℝ (HarmPolySub ℓ) := by
    rw [hrange]
    exact LinearMap.finrank_range_le _
  exact ⟨hmap, hrank_map.trans hrank_H⟩

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
lemma mem_biSup_harmSub {s : Finset ℕ} {m : ℕ} (hm : m ∈ s) {u : L2S2} (hu : u ∈ harmSub m) :
    u ∈ ⨆ k ∈ s, harmSub k :=
  (le_iSup₂ (f := fun k (_ : k ∈ s) => harmSub k) m hm) hu

lemma biSup_harmSub_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    (⨆ m ∈ s, harmSub m) ≤ ⨆ m ∈ t, harmSub m :=
  iSup₂_le fun m hm => le_iSup₂ (f := fun k (_ : k ∈ t) => harmSub k) m (hst hm)

lemma evalL2_mem_iSup_harmSub_of_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    evalL2 P ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m := by
  induction ℓ using Nat.strong_induction_on generalizing P with
  | h ℓ ih =>
    by_cases h2 : 2 ≤ ℓ
    · obtain ⟨H, hH, hHlap, hQex⟩ := exists_harm_decomp ℓ P hP
      have hHmem : evalL2 H ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m :=
        mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) ⟨H, ⟨hH, hHlap⟩, rfl⟩
      obtain ⟨Q, hQ, rfl⟩ := hQex h2
      have hQmem : evalL2 Q ∈ ⨆ m ∈ Finset.range (ℓ - 2 + 1), harmSub m :=
        ih (ℓ - 2) (by omega) hQ
      have hQmem' : evalL2 Q ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m :=
        biSup_harmSub_mono (Finset.range_mono (by omega)) hQmem
      have heq : evalL2 (H + rSqPoly * Q) = evalL2 H + evalL2 Q := by
        rw [show evalL2 (H + rSqPoly * Q) = evalL2Lin (H + rSqPoly * Q) from rfl, map_add]
        congr 1
        unfold evalL2Lin; dsimp [evalL2]
        have hfun : evalS2 (rSqPoly * Q) = evalS2 Q := funext (evalS2_rSqPoly_mul Q)
        rw [hfun]
      rw [heq]
      exact Submodule.add_mem _ hHmem hQmem'
    · exact mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
        ⟨P, ⟨hP, polyLap_eq_zero_of_lt_two (by omega) hP⟩, rfl⟩

lemma evalL2_mem_iSup_harmSub_of_totalDegree_le {d : ℕ} {P : P3} (hP : P.totalDegree ≤ d) :
    evalL2 P ∈ ⨆ m ∈ Finset.range (d + 1), harmSub m := by
  have hsum : P = ∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ := by
    have h0 : ∑ ℓ ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent ℓ = P :=
      MvPolynomial.sum_homogeneousComponent P
    exact h0.symm.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP)) fun ℓ _ hℓ =>
      MvPolynomial.homogeneousComponent_eq_zero ℓ P (by simp only [Finset.mem_range, not_lt] at hℓ; omega))
  rw [hsum, show evalL2 (∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ) =
      evalL2Lin (∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ) from rfl, map_sum]
  refine Submodule.sum_mem _ fun ℓ hℓ => ?_
  have hmem := evalL2_mem_iSup_harmSub_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous ℓ P)
  exact biSup_harmSub_mono (Finset.range_mono (by simp only [Finset.mem_range] at hℓ; omega)) hmem

/-- Eigenvalue equation `Δ_{S²} (evalS2 H) = -ℓ(ℓ + 1) * evalS2 H` for `H ∈ HarmPolySub ℓ`. -/
lemma laplacianS2_harmPoly {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) (p : S2) :
    laplacianS2 (evalS2 H) p = -((ℓ * (ℓ + 1) : ℕ) : ℝ) * evalS2 H p := by
  have hhom : H.IsHomogeneous ℓ := hH.1
  have hlap : polyLap H = 0 := hH.2
  have hsm : IsSmoothOnS2 (evalS2 H) := poly_isSmoothOnS2 H
  rw [casimir_identity (hsm.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p]
  have hrot2 : ∀ k : Fin 3, rotDeriv k (rotDeriv k (evalS2 H)) p = evalS2 (polyRot k (polyRot k H)) p := by
    intro k
    have h1 : rotDeriv k (evalS2 H) = evalS2 (polyRot k H) := funext (rotDeriv_evalS2 k H)
    rw [h1, rotDeriv_evalS2]
  simp_rw [hrot2]
  have hsum : ∑ k : Fin 3, evalS2 (polyRot k (polyRot k H)) p =
      evalS2 (∑ k : Fin 3, polyRot k (polyRot k H)) p := by
    simp only [evalS2, map_sum]
  rw [hsum, poly_casimir, hlap, mul_zero, zero_sub, eulerOp_of_isHomogeneous hhom,
    map_smul, eulerOp_of_isHomogeneous hhom]
  have heval_smul : ∀ (c : ℝ) (Q : P3), evalS2 (c • Q) p = c * evalS2 Q p := fun c Q => by
    simp [evalS2, MvPolynomial.smul_eq_C_mul]
  simp only [evalS2, map_sub, map_neg]
  change -(evalS2 ((ℓ : ℝ) • (ℓ : ℝ) • H) p) - evalS2 ((ℓ : ℝ) • H) p = -((ℓ * (ℓ + 1) : ℕ) : ℝ) * evalS2 H p
  rw [heval_smul, heval_smul]
  push_cast
  ring

/-- Distinct spherical harmonic eigenspaces are orthogonal in `L²(S²)`. -/
lemma harmSub_orthogonal {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    ∀ u ∈ harmSub ℓ₁, ∀ v ∈ harmSub ℓ₂, @inner ℝ L2S2 _ u v = 0 := by
  rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩
  change @inner ℝ L2S2 _ (evalL2 H₁) (evalL2 H₂) = 0
  rw [evalL2, evalL2, inner_mkL2_mkL2 (evalS2_memLp H₁) (evalS2_memLp H₂)]
  have hsymm : ∫ p, laplacianS2 (evalS2 H₁) p * evalS2 H₂ p ∂sphereMeasure =
      ∫ p, evalS2 H₁ p * laplacianS2 (evalS2 H₂) p ∂sphereMeasure :=
    integral_laplacianS2_symm (poly_isSmoothOnS2 H₁) (poly_isSmoothOnS2 H₂)
  simp_rw [laplacianS2_harmPoly hH₁, laplacianS2_harmPoly hH₂] at hsymm
  have h1 : (fun p => -((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) * evalS2 H₁ p * evalS2 H₂ p) =
      fun p => -((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) * (evalS2 H₁ p * evalS2 H₂ p) := by ext p; ring
  have h2 : (fun p => evalS2 H₁ p * (-((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) * evalS2 H₂ p)) =
      fun p => -((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) * (evalS2 H₁ p * evalS2 H₂ p) := by ext p; ring
  rw [h1, h2, integral_const_mul, integral_const_mul] at hsymm
  have hlam_ne : ((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) ≠ ((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) := by
    intro heq
    have hnat : ℓ₁ * (ℓ₁ + 1) = ℓ₂ * (ℓ₂ + 1) := Nat.cast_injective heq
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · have : ℓ₁ * (ℓ₁ + 1) < ℓ₂ * (ℓ₂ + 1) := by nlinarith
      omega
    · exact hne rfl
    · have : ℓ₂ * (ℓ₂ + 1) < ℓ₁ * (ℓ₁ + 1) := by nlinarith
      omega
  have hdiff : (((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) - ((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ)) *
      (∫ p, evalS2 H₁ p * evalS2 H₂ p ∂sphereMeasure) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne.symm)

/-- Stone–Weierstrass + `C(S²) ⊂ L²(S²)` density: `⨆ ℓ, harmSub ℓ` is dense in `L²(S²)`. -/
lemma dense_iSup_harmSub : (⨆ ℓ : ℕ, harmSub ℓ).topologicalClosure = ⊤ := by
  -- Step 1: Polynomial restrictions form a dense subalgebra of `C(S², ℝ)` by Stone–Weierstrass.
  let polyAlg : Subalgebra ℝ C(S2, ℝ) := {
    carrier := {f : C(S2, ℝ) | ∃ P : P3, ∀ p : S2, f p = evalS2 P p}
    mul_mem' := by
      rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
      exact ⟨P * Q, fun p => by simp [evalS2, hP p, hQ p]⟩
    one_mem' := ⟨1, fun p => by simp [evalS2]⟩
    add_mem' := by
      rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
      exact ⟨P + Q, fun p => by simp [evalS2, hP p, hQ p]⟩
    zero_mem' := ⟨0, fun p => by simp [evalS2]⟩
    algebraMap_mem' := fun c => ⟨MvPolynomial.C c, fun p => by simp [evalS2]⟩ }
  have hsep : polyAlg.SeparatesPoints := by
    intro p q hpq
    have hne : ∃ i : Fin 3, p.1 i ≠ q.1 i := by
      by_contra hall
      apply hpq; ext1; ext i
      by_contra h; exact hall ⟨i, h⟩
    obtain ⟨i, hi⟩ := hne
    refine ⟨evalS2 (MvPolynomial.X i), ⟨⟨evalS2 (MvPolynomial.X i), evalS2_continuous _⟩,
      ⟨MvPolynomial.X i, fun _ => rfl⟩, rfl⟩, ?_⟩
    simpa [evalS2] using hi
  have hSW : polyAlg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hsep
  -- Step 2: `ContinuousMap.toLp 2 sphereMeasure ℝ` has dense range in `L²(S²)`.
  have htoLp_dense : DenseRange (ContinuousMap.toLp 2 sphereMeasure ℝ : C(S2, ℝ) →L[ℝ] L2S2) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sphereMeasure) (𝕜 := ℝ) (by norm_num)
  have hpoly_in : ∀ f ∈ polyAlg, ContinuousMap.toLp 2 sphereMeasure ℝ f ∈ ⨆ ℓ : ℕ, harmSub ℓ := by
    rintro f ⟨P, hP⟩
    have heq : ContinuousMap.toLp 2 sphereMeasure ℝ f = evalL2 P := by
      rw [evalL2, mkL2_eq_toLp (evalS2_memLp P)]
      apply Lp.ext
      have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℝ) f
      have h2 := (evalS2_memLp P).coeFn_toLp
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2, hP p]
    rw [heq]
    have hmem := evalL2_mem_iSup_harmSub_of_totalDegree_le (le_refl P.totalDegree)
    exact (iSup₂_le fun m _ => le_iSup harmSub m) hmem
  rw [eq_top_iff]
  intro u _
  change u ∈ closure ((⨆ ℓ : ℕ, harmSub ℓ : Submodule ℝ L2S2) : Set L2S2)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (htoLp_dense u) (ε / 2) (half_pos hε)
  let T : C(S2, ℝ) →L[ℝ] L2S2 := ContinuousMap.toLp 2 sphereMeasure ℝ
  have hT_cont : Continuous T := T.continuous
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp (hT_cont.continuousAt (x := g)) (ε / 2) (half_pos hε)
  have hg_cl : g ∈ (polyAlg.topologicalClosure : Set C(S2, ℝ)) := by rw [hSW]; trivial
  obtain ⟨f, hf_poly, hfg⟩ := Metric.mem_closure_iff.mp hg_cl δ hδ
  refine ⟨T f, hpoly_in f hf_poly, ?_⟩
  have h1 : dist (T g) (T f) < ε / 2 := by
    rw [dist_comm]
    exact hδ_map (by rwa [dist_comm])
  have h2 : dist u (T g) < ε / 2 := by simpa [T] using hg
  calc dist u (T f) ≤ dist u (T g) + dist (T g) (T f) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-! Orthogonal projections `projH ℓ : L²(S²) →L[ℝ] L²(S²)` and Parseval expansion -/

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
def projH (ℓ : ℕ) : L2S2 →L[ℝ] L2S2 := by
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  exact (harmSub ℓ).subtypeL.comp (harmSub ℓ).orthogonalProjectionOnto

lemma projH_mem (ℓ : ℕ) (u : L2S2) : projH ℓ u ∈ harmSub ℓ := by
  unfold projH; exact Submodule.coe_mem _

lemma projH_eq_self_of_mem {ℓ : ℕ} {u : L2S2} (hu : u ∈ harmSub ℓ) : projH ℓ u = u := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩]

lemma projH_sub_mem_orthogonal (ℓ : ℕ) (u : L2S2) : u - projH ℓ u ∈ (harmSub ℓ)ᗮ := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  exact Submodule.sub_starProjection_mem_orthogonal u

lemma inner_projH_eq (ℓ : ℕ) (u : L2S2) {v : L2S2} (hv : v ∈ harmSub ℓ) :
    @inner ℝ L2S2 _ (projH ℓ u) v = @inner ℝ L2S2 _ u v := by
  have h := (Submodule.mem_orthogonal (harmSub ℓ) (u - projH ℓ u)).mp (projH_sub_mem_orthogonal ℓ u) v hv
  rw [real_inner_comm, inner_sub_left] at h
  linarith

lemma inner_projH_comm (ℓ : ℕ) (u v : L2S2) :
    @inner ℝ L2S2 _ (projH ℓ u) v = @inner ℝ L2S2 _ u (projH ℓ v) := by
  have h1 := inner_projH_eq ℓ u (projH_mem ℓ v)
  have h2 := inner_projH_eq ℓ v (projH_mem ℓ u)
  rw [real_inner_comm (projH ℓ u) (projH ℓ v), real_inner_comm (projH ℓ u) v] at h2
  rw [← h2, h1]

lemma projH_projH_eq_zero {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) (u : L2S2) :
    projH ℓ₁ (projH ℓ₂ u) = 0 := by
  have hmem := projH_mem ℓ₁ (projH ℓ₂ u)
  have hself : @inner ℝ L2S2 _ (projH ℓ₁ (projH ℓ₂ u)) (projH ℓ₁ (projH ℓ₂ u)) = 0 := by
    rw [inner_projH_eq ℓ₁ (projH ℓ₂ u) hmem]
    exact harmSub_orthogonal hne.symm (projH ℓ₂ u) (projH_mem ℓ₂ u) _ hmem
  exact inner_self_eq_zero.mp hself

lemma norm_projH_le (ℓ : ℕ) (u : L2S2) : ‖projH ℓ u‖ ≤ ‖u‖ := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  simpa using Submodule.norm_starProjection_apply_le (harmSub ℓ) u

lemma pythagoras_harm (s : Finset ℕ) (a : ℕ → L2S2) (ha : ∀ ℓ ∈ s, a ℓ ∈ harmSub ℓ) :
    ‖∑ ℓ ∈ s, a ℓ‖ ^ 2 = ∑ ℓ ∈ s, ‖a ℓ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [inner_sum, Finset.sum_eq_single ℓ]
  · exact real_inner_self_eq_norm_sq (a ℓ)
  · intro m hm hml
    exact harmSub_orthogonal hml.symm (a ℓ) (ha ℓ hℓ) (a m) (ha m hm)
  · intro h; exact absurd hℓ h

lemma norm_sub_sum_projH_le (N : ℕ) (u w : L2S2)
    (hw : w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ) :
    ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ≤ ‖u - w‖ := by
  let K : Submodule ℝ L2S2 := {
    carrier := {z | @inner ℝ L2S2 _ (u - ∑ ℓ ∈ Finset.range N, projH ℓ u) z = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [inner_add_right, hx, hy, add_zero]
    smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inner_smul_right, hx, mul_zero] }
  have horth : (⨆ ℓ ∈ Finset.range N, harmSub ℓ) ≤ K := by
    refine iSup₂_le fun ℓ hℓ z hz => ?_
    change @inner ℝ L2S2 _ (u - ∑ m ∈ Finset.range N, projH m u) z = 0
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single ℓ]
    · rw [inner_projH_eq ℓ u hz, sub_self]
    · intro m _ hm; exact harmSub_orthogonal hm (projH m u) (projH_mem m u) z hz
    · intro h; exact absurd hℓ h
  have hsum_mem : ∑ ℓ ∈ Finset.range N, projH ℓ u ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    Submodule.sum_mem _ fun ℓ hℓ => mem_biSup_harmSub hℓ (projH_mem ℓ u)
  have hdiff_mem : (∑ ℓ ∈ Finset.range N, projH ℓ u) - w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    Submodule.sub_mem _ hsum_mem hw
  have hsq : ‖u - w‖ ^ 2 = ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ^ 2 +
      ‖(∑ ℓ ∈ Finset.range N, projH ℓ u) - w‖ ^ 2 := by
    have hsplit : u - w = (u - ∑ ℓ ∈ Finset.range N, projH ℓ u) +
        ((∑ ℓ ∈ Finset.range N, projH ℓ u) - w) := by abel
    have hz : @inner ℝ L2S2 _ (u - ∑ ℓ ∈ Finset.range N, projH ℓ u)
        ((∑ ℓ ∈ Finset.range N, projH ℓ u) - w) = 0 := horth hdiff_mem
    rw [hsplit, norm_add_sq_real, hz]
    ring
  have hle : ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    linarith [sq_nonneg ‖(∑ ℓ ∈ Finset.range N, projH ℓ u) - w‖]
  nlinarith [norm_nonneg (u - ∑ ℓ ∈ Finset.range N, projH ℓ u), norm_nonneg (u - w)]

lemma tendsto_sum_projH (u : L2S2) :
    Filter.Tendsto (fun N : ℕ => ∑ ℓ ∈ Finset.range N, projH ℓ u) Filter.atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu_cl : u ∈ (⨆ ℓ : ℕ, harmSub ℓ).topologicalClosure := by
    rw [dense_iSup_harmSub]; trivial
  obtain ⟨w, hw, huw⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
  let D : Submodule ℝ L2S2 := {
    carrier := {x | ∃ N : ℕ, x ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ}
    zero_mem' := ⟨0, Submodule.zero_mem _⟩
    add_mem' := by
      rintro x y ⟨N₁, hx⟩ ⟨N₂, hy⟩
      exact ⟨max N₁ N₂, Submodule.add_mem _
        (biSup_harmSub_mono (Finset.range_mono (le_max_left _ _)) hx)
        (biSup_harmSub_mono (Finset.range_mono (le_max_right _ _)) hy)⟩
    smul_mem' := by
      rintro c x ⟨N, hx⟩
      exact ⟨N, Submodule.smul_mem _ c hx⟩ }
  have hleD : (⨆ ℓ : ℕ, harmSub ℓ) ≤ D :=
    iSup_le fun ℓ x hx => ⟨ℓ + 1, mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) hx⟩
  obtain ⟨N₀, hN₀⟩ := hleD hw
  refine ⟨N₀, fun N hN => ?_⟩
  have hwN : w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    biSup_harmSub_mono (Finset.range_mono hN) hN₀
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ≤ ‖u - w‖ := norm_sub_sum_projH_le N u w hwN
    _ = dist u w := (dist_eq_norm u w).symm
    _ < ε := huw

lemma hasSum_norm_sq_projH (u : L2S2) :
    HasSum (fun ℓ : ℕ => ‖projH ℓ u‖ ^ 2) (‖u‖ ^ 2) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun ℓ => sq_nonneg _) _ |>.mpr ?_
  have h1 := ((tendsto_sum_projH u).norm).pow 2
  refine h1.congr fun N => ?_
  exact pythagoras_harm (Finset.range N) (fun ℓ => projH ℓ u) (fun ℓ _ => projH_mem ℓ u)

lemma summable_norm_sq_projH (u : L2S2) : Summable (fun ℓ : ℕ => ‖projH ℓ u‖ ^ 2) :=
  (hasSum_norm_sq_projH u).summable

lemma tsum_norm_sq_projH (u : L2S2) : ∑' ℓ : ℕ, ‖projH ℓ u‖ ^ 2 = ‖u‖ ^ 2 :=
  (hasSum_norm_sq_projH u).tsum_eq

lemma eq_zero_of_projH_eq_zero {u : L2S2} (h : ∀ ℓ : ℕ, projH ℓ u = 0) : u = 0 := by
  have hsq : ‖u‖ ^ 2 = 0 := by
    rw [← tsum_norm_sq_projH u]
    simp [h]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

def lam (ℓ : ℕ) : ℝ := ((ℓ * (ℓ + 1) : ℕ) : ℝ)

lemma evalL2_mem_harmSub {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) :
    evalL2 H ∈ harmSub ℓ := ⟨H, hH, rfl⟩

/-- Canonical smooth harmonic polynomial representative of an element of `harmSub ℓ`. -/
def harmPolyRep (ℓ : ℕ) (u : L2S2) : P3 := by
  classical
  exact if h : u ∈ harmSub ℓ then Classical.choose h else 0

lemma harmPolyRep_mem (ℓ : ℕ) {u : L2S2} (hu : u ∈ harmSub ℓ) :
    harmPolyRep ℓ u ∈ HarmPolySub ℓ := by
  classical
  unfold harmPolyRep
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1

lemma evalL2_harmPolyRep (ℓ : ℕ) {u : L2S2} (hu : u ∈ harmSub ℓ) :
    evalL2 (harmPolyRep ℓ u) = u := by
  classical
  unfold harmPolyRep
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).2

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)
/-! Explicit orthogonal reflections and `O(3)`-invariance of `laplacianS2` and `harmSub ℓ` -/

def reflectLinear (w : E3) : E3 →ₗ[ℝ] E3 where
  toFun x := x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w
  map_add' x y := by rw [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_left]; simp only [conj_trivial, RingHom.id_apply]
    rw [show 2 * (c * @inner ℝ E3 _ x w) / ‖w‖ ^ 2 = c * (2 * @inner ℝ E3 _ x w / ‖w‖ ^ 2) by ring,
      mul_smul, ← smul_sub]

lemma reflectLinear_involutive {w : E3} (hw : w ≠ 0) (x : E3) :
    reflectLinear w (reflectLinear w x) = x := by
  have hs : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  change (x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w) -
      ((2 * @inner ℝ E3 _ (x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w) w) / ‖w‖ ^ 2) • w = x
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  set a : ℝ := @inner ℝ E3 _ x w
  set s : ℝ := ‖w‖ ^ 2
  have hcoeff : 2 * (a - 2 * a / s * s) / s = -(2 * a / s) := by field_simp [hs]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma reflectLinear_norm {w : E3} (hw : w ≠ 0) (x : E3) :
    ‖reflectLinear w x‖ = ‖x‖ := by
  have hs : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  set c : ℝ := (2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2
  have h1 : ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (c * @inner ℝ E3 _ x w) + c ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : 2 * (c * @inner ℝ E3 _ x w) = c ^ 2 * ‖w‖ ^ 2 := by
    dsimp [c]; field_simp [hs]
  have hsq : ‖reflectLinear w x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2
    linarith
  nlinarith [norm_nonneg (reflectLinear w x), norm_nonneg x]

def reflectMap (p q : S2) : E3 ≃ₗᵢ[ℝ] E3 := by
  classical
  by_cases hpq : p = q
  · exact LinearIsometryEquiv.refl ℝ E3
  · have hw0 : p.1 - q.1 ≠ 0 := fun h => hpq (Subtype.ext (sub_eq_zero.mp h))
    exact
      { toLinearEquiv := LinearEquiv.ofLinearMap (reflectLinear (p.1 - q.1)) (reflectLinear (p.1 - q.1))
          (LinearMap.ext (reflectLinear_involutive hw0)) (LinearMap.ext (reflectLinear_involutive hw0))
        norm_map' := reflectLinear_norm hw0 }

lemma sphereMap_reflectMap (p q : S2) : sphereMap (reflectMap p q) p = q := by
  classical
  ext1
  change reflectMap p q p.1 = q.1
  unfold reflectMap
  split_ifs with hpq
  · subst hpq; rfl
  · change reflectLinear (p.1 - q.1) p.1 = q.1
    change p.1 - ((2 * @inner ℝ E3 _ p.1 (p.1 - q.1)) / ‖p.1 - q.1‖ ^ 2) • (p.1 - q.1) = q.1
    have hp1 : ‖p.1‖ ^ 2 = 1 := by rw [sphere_norm p]; norm_num
    have hq1 : ‖q.1‖ ^ 2 = 1 := by rw [sphere_norm q]; norm_num
    have hw_sq : ‖p.1 - q.1‖ ^ 2 = 2 * @inner ℝ E3 _ p.1 (p.1 - q.1) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hp1, hq1]; ring
    have hw0 : ‖p.1 - q.1‖ ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h; exact hpq (Subtype.ext h)
    rw [← hw_sq, div_self hw0, one_smul, sub_sub_cancel]

lemma radialExt_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) (u : S2 → ℝ) {x : E3} (hx : x ≠ 0) :
    radialExt (fun p => u (sphereMap R p)) x = radialExt u (R x) := by
  have hRx : R x ≠ 0 := fun h => hx (R.injective (by simpa using h))
  rw [radialExt_eq_of_ne_zero _ hx, radialExt_eq_of_ne_zero _ hRx]
  congr 1
  ext1
  change R (radialProj x).1 = (radialProj (R x)).1
  rw [radialProj_of_ne_zero hx, radialProj_of_ne_zero hRx, R.norm_map, map_smul]

lemma isSmoothOnS2_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) {u : S2 → ℝ} (hu : IsSmoothOnS2 u) :
    IsSmoothOnS2 (fun p => u (sphereMap R p)) := by
  have heq : Set.EqOn (radialExt (fun p => u (sphereMap R p))) (fun x => radialExt u (R x))
      {x : E3 | x ≠ 0} := fun _ hx => radialExt_comp_sphereMap R u hx
  refine ContDiffOn.congr ?_ heq
  refine hu.comp R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn ?_
  intro x hx
  show R x ≠ 0
  intro h; exact hx (R.injective (by simpa using h))

lemma laplacianS2_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) {u : S2 → ℝ}
    (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0}) (p : S2) :
    laplacianS2 (fun q => u (sphereMap R q)) p = laplacianS2 u (sphereMap R p) := by
  have hp0 : p.1 ≠ 0 := sphere_ne_zero p
  have hRp0 : R p.1 ≠ 0 := sphere_ne_zero (sphereMap R p)
  set Rc : E3 →L[ℝ] E3 := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hRc_apply : ∀ v, Rc v = R v := fun _ => rfl
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (radialExt u)) (R p.1) :=
    (hfderiv_c1.contDiffAt (isOpen_ne.mem_nhds hRp0)).differentiableAt (by norm_num)
  set H : E3 →L[ℝ] E3 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (radialExt u)) (R p.1)
  have hH_apply : ∀ v w : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt u) x v) (R p.1) w = H w v := by
    intro v w
    have h := (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v (R p.1))).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L w) h
    simpa [H] using h'
  have hcomp_deriv : ∀ v : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt (fun q => u (sphereMap R q))) x v) p.1 v =
        H (R v) (R v) := by
    intro v
    have hev1 : (fun x => fderiv ℝ (radialExt (fun q => u (sphereMap R q))) x v) =ᶠ[𝓝 p.1]
        fun x => fderiv ℝ (radialExt u) (Rc x) (Rc v) := by
      filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
      have hev0 : radialExt (fun q => u (sphereMap R q)) =ᶠ[𝓝 x] fun y => radialExt u (Rc y) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact radialExt_comp_sphereMap R u hy
      rw [hev0.fderiv_eq]
      have hRx : Rc x ≠ 0 := fun h => hx (R.injective (by simpa [Rc] using h))
      have hd_u : DifferentiableAt ℝ (radialExt u) (Rc x) :=
        ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (isOpen_ne.mem_nhds hRx)).differentiableAt (by norm_num)
      have hc := (hd_u.hasFDerivAt.comp x Rc.hasFDerivAt).fderiv
      have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hc
      simp only [ContinuousLinearMap.comp_apply] at h'
      exact h'
    rw [hev1.fderiv_eq]
    have hd_g : HasFDerivAt (fun z => fderiv ℝ (radialExt u) z (Rc v))
        (fderiv ℝ (fun z => fderiv ℝ (radialExt u) z (Rc v)) (Rc p.1)) (Rc p.1) :=
      (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Rc v) (Rc p.1))).differentiableAt.hasFDerivAt
    have hc := (hd_g.comp p.1 Rc.hasFDerivAt).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hc
    simp only [ContinuousLinearMap.comp_apply, hRc_apply] at h'
    change fderiv ℝ ((fun z => fderiv ℝ (radialExt u) z (R v)) ∘ Rc) p.1 v = H (R v) (R v)
    rw [h', hH_apply]
  unfold laplacianS2
  simp_rw [hcomp_deriv]
  have hbilin : ∀ v w : E3,
      H v w = ∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro v w
    conv_lhs => rw [e3_eq_sum_single v, e3_eq_sum_single w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have horth : ∀ i j : Fin 3,
      ∑ k : Fin 3, R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j =
        if i = j then 1 else 0 := by
    intro i j
    have hcoord : ∀ k a : Fin 3,
        R (EuclideanSpace.single k 1) a = R.symm (EuclideanSpace.single a 1) k := by
      intro k a
      have h1 : R (EuclideanSpace.single k 1) a =
          @inner ℝ E3 _ (R (EuclideanSpace.single k 1)) (EuclideanSpace.single a 1) := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : @inner ℝ E3 _ (R (EuclideanSpace.single k 1)) (EuclideanSpace.single a 1) =
          @inner ℝ E3 _ (EuclideanSpace.single k 1) (R.symm (EuclideanSpace.single a 1)) := by
        have := R.inner_map_map (EuclideanSpace.single k 1) (R.symm (EuclideanSpace.single a 1))
        simpa using this
      rw [h1, h2, EuclideanSpace.inner_single_left]; simp
    simp_rw [hcoord]
    have hdot : ∑ k : Fin 3, R.symm (EuclideanSpace.single i 1) k * R.symm (EuclideanSpace.single j 1) k =
        @inner ℝ E3 _ (R.symm (EuclideanSpace.single i 1)) (R.symm (EuclideanSpace.single j 1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
    rw [hdot, R.symm.inner_map_map, EuclideanSpace.inner_single_right]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hstep : ∑ k : Fin 3, H (R (EuclideanSpace.single k 1)) (R (EuclideanSpace.single k 1)) =
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Finset.sum_congr rfl fun k _ => hbilin _ _
  rw [hstep]
  calc ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ k : Fin 3, R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (1 : ℝ) else 0) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          simp_rw [horth]
    _ = ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji.symm, zero_mul])
            (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, one_mul]
    _ = ∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ (radialExt u) x (EuclideanSpace.single i 1))
          (sphereMap R p).1 (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ => (hH_apply _ _).symm

lemma mkL2_comp_sphereMap_mem_harmSub (R : E3 ≃ₗᵢ[ℝ] E3) {ℓ : ℕ} {H : P3}
    (hH : H ∈ HarmPolySub ℓ) :
    mkL2 (fun p => evalS2 H (sphereMap R p)) ∈ harmSub ℓ := by
  let f : S2 → ℝ := fun p => evalS2 H (sphereMap R p)
  have hf_smooth : IsSmoothOnS2 f := isSmoothOnS2_comp_sphereMap R (poly_isSmoothOnS2 H)
  have hf_mem : MemLp f 2 sphereMeasure :=
    memLp_of_continuous (continuous_of_contDiffOn_radialExt hf_smooth)
  have hf_eig : ∀ p : S2, laplacianS2 f p = (-lam ℓ) * f p := fun p => by
    have hH_c2 : ContDiffOn ℝ 2 (radialExt (evalS2 H)) {x : E3 | x ≠ 0} :=
      (poly_isSmoothOnS2 H).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change laplacianS2 (fun q => evalS2 H (sphereMap R q)) p = (-lam ℓ) * evalS2 H (sphereMap R p)
    rw [laplacianS2_comp_sphereMap R hH_c2 p, laplacianS2_harmPoly hH (sphereMap R p)]
    unfold lam; ring
  have hproj_zero : ∀ m : ℕ, m ≠ ℓ → projH m (mkL2 f) = 0 := by
    intro m hne
    set Hm := harmPolyRep m (projH m (mkL2 f))
    have hHm : Hm ∈ HarmPolySub m := harmPolyRep_mem m (projH_mem m (mkL2 f))
    have hHm_eq : evalL2 Hm = projH m (mkL2 f) := evalL2_harmPolyRep m (projH_mem m (mkL2 f))
    have hself : @inner ℝ L2S2 _ (projH m (mkL2 f)) (projH m (mkL2 f)) = 0 := by
      rw [inner_projH_eq m (mkL2 f) (projH_mem m (mkL2 f)), ← hHm_eq, evalL2,
        inner_mkL2_mkL2 hf_mem (evalS2_memLp Hm)]
      have hsym := integral_laplacianS2_symm hf_smooth (poly_isSmoothOnS2 Hm)
      change ∫ p, laplacianS2 f p * evalS2 Hm p ∂sphereMeasure =
          ∫ p, f p * laplacianS2 (evalS2 Hm) p ∂sphereMeasure at hsym
      have h1 : (fun p => laplacianS2 f p * evalS2 Hm p) = fun p => (-lam ℓ) * (f p * evalS2 Hm p) := by
        ext p; rw [hf_eig p]; ring
      have h2 : (fun p => f p * laplacianS2 (evalS2 Hm) p) = fun p => (-lam m) * (f p * evalS2 Hm p) := by
        ext p; rw [laplacianS2_harmPoly hHm p]; unfold lam; ring
      rw [h1, h2, integral_const_mul, integral_const_mul] at hsym
      have hlam_ne : lam ℓ ≠ lam m := by
        unfold lam
        intro heq
        have hnat : ℓ * (ℓ + 1) = m * (m + 1) := Nat.cast_injective heq
        rcases lt_trichotomy ℓ m with hlt | rfl | hgt
        · have : ℓ * (ℓ + 1) < m * (m + 1) := by nlinarith
          omega
        · exact hne rfl
        · have : m * (m + 1) < ℓ * (ℓ + 1) := by nlinarith
          omega
      have hdiff : (lam m - lam ℓ) * (∫ p, f p * evalS2 Hm p ∂sphereMeasure) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
    exact inner_self_eq_zero.mp hself
  have heq : mkL2 f - projH ℓ (mkL2 f) = 0 := by
    refine eq_zero_of_projH_eq_zero fun m => ?_
    rw [map_sub]
    by_cases hm : m = ℓ
    · subst hm; rw [projH_eq_self_of_mem (projH_mem m _), sub_self]
    · rw [hproj_zero m hm, projH_projH_eq_zero hm, sub_self]
  rw [sub_eq_zero.mp heq]
  exact projH_mem ℓ (mkL2 f)

lemma mat_mul_eq_one_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    simp [Matrix.det_mul, h0] at h1
  have hA : IsUnit A.det := IsUnit.mk0 A.det hdet
  have hB : A⁻¹ = B := by
    rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  rw [← hB]
  exact Matrix.nonsing_inv_mul A hA

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph
abbrev dim (l : ℕ) := Module.finrank ℝ (harmSub l)
abbrev Harm := Σ l : ℕ, Fin (dim l)

instance hdf (l : ℕ) : FiniteDimensional ℝ (harmSub l) := (finiteDimensional_harmSub l).1
def basis (l : ℕ) : OrthonormalBasis (Fin (dim l)) ℝ (harmSub l) := stdOrthonormalBasis ℝ _
def harmP (i : Harm) := harmPolyRep i.1 (basis i.1 i.2).1
def Y (i : Harm) := evalS2 (harmP i)
def Yv (i : Harm) : L2S2 := (basis i.1 i.2).1

lemma Y_cont (i : Harm) : Continuous (Y i) := evalS2_continuous _
lemma Y_mem (i : Harm) : MemLp (Y i) 2 sphereMeasure := evalS2_memLp _
lemma Y_rep (i : Harm) : harmP i ∈ HarmPolySub i.1 := harmPolyRep_mem _ (basis i.1 i.2).2
lemma Y_eq (i : Harm) : mkL2 (Y i) = Yv i := evalL2_harmPolyRep _ (basis i.1 i.2).2

def V₀ := (sphereMeasure Set.univ).toReal
lemma V₀_pos : 0 < V₀ :=
  ENNReal.toReal_pos sphereMeasure_univ_pos.ne' (measure_ne_top sphereMeasure Set.univ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-183196.lean (via LTS Wiki)

lemma trace_sphere (ℓ : ℕ) (p : S2) :
    (∑ i : Fin (dim ℓ), Y ⟨ℓ,i⟩ p ^ 2) * V₀ = (dim ℓ : ℝ) := by
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  let d : ℕ := Module.finrank ℝ (harmSub ℓ)
  let e : OrthonormalBasis (Fin d) ℝ (harmSub ℓ) := stdOrthonormalBasis ℝ (harmSub ℓ)
  let f : Fin d → S2 → ℝ := fun i => evalS2 (harmPolyRep ℓ (e i).1)
  have hf_eq : ∀ i : Fin d, mkL2 (f i) = (e i).1 := fun i =>
    evalL2_harmPolyRep ℓ (e i).2
  have hf_cont : ∀ i : Fin d, Continuous (f i) := fun i => evalS2_continuous _
  have hf_mem : ∀ i : Fin d, MemLp (f i) 2 sphereMeasure := fun i => evalS2_memLp _
  -- Step 1: `S(q) = ∑ i, (f i q)^2` is constant on `S²` by reflection invariance.
  have hS_const : ∀ q : S2, ∑ i : Fin d, (f i q) ^ 2 = ∑ i : Fin d, (f i p) ^ 2 := by
    intro q
    let R : E3 ≃ₗᵢ[ℝ] E3 := reflectMap p q
    have hRp : sphereMap R p = q := sphereMap_reflectMap p q
    let g : Fin d → S2 → ℝ := fun i r => f i (sphereMap R r)
    have hg_cont : ∀ i, Continuous (g i) := fun i => (hf_cont i).comp (continuous_sphereMap R)
    have hg_mem : ∀ i, MemLp (g i) 2 sphereMeasure := fun i => memLp_of_continuous (hg_cont i)
    have hg_sub : ∀ i, mkL2 (g i) ∈ harmSub ℓ := fun i =>
      mkL2_comp_sphereMap_mem_harmSub R (harmPolyRep_mem ℓ (e i).2)
    have hg_inner : ∀ i₁ i₂ : Fin d,
        @inner ℝ L2S2 _ (mkL2 (g i₁)) (mkL2 (g i₂)) = if i₁ = i₂ then 1 else 0 := by
      intro i₁ i₂
      rw [inner_mkL2_mkL2 (hg_mem i₁) (hg_mem i₂)]
      let hme : MeasurableEquiv S2 S2 :=
        (Homeomorph.mk
          { toFun := sphereMap R
            invFun := sphereMap R.symm
            left_inv := fun r => by ext1; exact R.symm_apply_apply r.1
            right_inv := fun r => by ext1; exact R.apply_symm_apply r.1 }
          (continuous_sphereMap R) (continuous_sphereMap R.symm)).toMeasurableEquiv
      have hmp : MeasurePreserving hme sphereMeasure sphereMeasure := measurePreserving_sphereMap R
      have hint : ∫ r, g i₁ r * g i₂ r ∂sphereMeasure = ∫ r, f i₁ r * f i₂ r ∂sphereMeasure :=
        hmp.integral_comp' (g := fun r => f i₁ r * f i₂ r)
      rw [hint, ← inner_mkL2_mkL2 (hf_mem i₁) (hf_mem i₂), hf_eq i₁, hf_eq i₂]
      change @inner ℝ (harmSub ℓ) _ (e i₁) (e i₂) = _
      by_cases h12 : i₁ = i₂
      · subst h12; rw [if_pos rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 i₁, one_pow]
      · rw [if_neg h12]; exact e.orthonormal.2 h12
    -- Expand `g i` in the orthonormal basis `e`:
    let M : Matrix (Fin d) (Fin d) ℝ := fun i j => @inner ℝ L2S2 _ (e j).1 (mkL2 (g i))
    have hg_expand_L2 : ∀ i : Fin d, mkL2 (g i) = ∑ j : Fin d, M i j • (e j).1 := by
      intro i
      have hrep := e.sum_repr ⟨mkL2 (g i), hg_sub i⟩
      have hval := congrArg Subtype.val hrep
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.repr_apply_apply]
      rfl
    have hg_expand_pt : ∀ i : Fin d, ∀ r : S2, g i r = ∑ j : Fin d, M i j * f j r := by
      intro i r
      have hmk : mkL2 (fun s => ∑ j : Fin d, M i j * f j s) = ∑ j : Fin d, M i j • (e j).1 := by
        have hstep : ∀ s : Finset (Fin d),
            mkL2 (fun x => ∑ j ∈ s, M i j * f j x) = ∑ j ∈ s, M i j • (e j).1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mkL2_zero]
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have h1 : MemLp (fun x => M i a * f a x) 2 sphereMeasure :=
              (hf_mem a).const_smul (M i a)
            have h2 : MemLp (fun x => ∑ j ∈ s, M i j * f j x) 2 sphereMeasure :=
              memLp_of_continuous (continuous_finsetSum _ fun j _ => continuous_const.mul (hf_cont j))
            rw [mkL2_add h1 h2, mkL2_smul (M i a) (hf_mem a), hf_eq a, ih]
        exact hstep Finset.univ
      have hcont_rhs : Continuous (fun s => ∑ j : Fin d, M i j * f j s) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (hf_cont j)
      have heq := continuous_eq_of_mkL2_eq (hg_cont i) hcont_rhs (by rw [hg_expand_L2 i, hmk])
      exact congrFun heq r
    have hMMt : M * M.transpose = 1 := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hin := hg_inner i₁ i₂
      rw [hg_expand_L2 i₁, hg_expand_L2 i₂, sum_inner] at hin
      have hsimp : ∑ j₁ : Fin d, @inner ℝ L2S2 _ (M i₁ j₁ • (e j₁).1) (∑ j₂ : Fin d, M i₂ j₂ • (e j₂).1) =
          ∑ j : Fin d, M i₁ j * M.transpose j i₂ := by
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [inner_sum, Finset.sum_eq_single j₁]
        · rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
          have h1 : @inner ℝ L2S2 _ (e j₁).1 (e j₁).1 = 1 := by
            change @inner ℝ (harmSub ℓ) _ (e j₁) (e j₁) = 1
            rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j₁, one_pow]
          rw [h1, mul_one, Matrix.transpose_apply]
        · intro j₂ _ hj
          rw [inner_smul_left, inner_smul_right]
          have h0 : @inner ℝ L2S2 _ (e j₁).1 (e j₂).1 = 0 := e.orthonormal.2 hj.symm
          rw [h0, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      rw [← hsimp, hin]
    have hMtM : M.transpose * M = 1 := mat_mul_eq_one_comm hMMt
    have hcol : ∀ j₁ j₂ : Fin d, ∑ i : Fin d, M i j₁ * M i j₂ = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      have h := congrFun (congrFun hMtM j₁) j₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    calc ∑ i : Fin d, (f i q) ^ 2
        = ∑ i : Fin d, (g i p) ^ 2 := by simp_rw [g, hRp]
      _ = ∑ i : Fin d, (∑ j : Fin d, M i j * f j p) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hg_expand_pt i p]
      _ = ∑ i : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, (M i j₁ * M i j₂) * (f j₁ p * f j₂ p) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ j₁ : Fin d, ∑ j₂ : Fin d, (∑ i : Fin d, M i j₁ * M i j₂) * (f j₁ p * f j₂ p) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j₁ : Fin d, ∑ j₂ : Fin d, (if j₁ = j₂ then (1 : ℝ) else 0) * (f j₁ p * f j₂ p) := by
            simp_rw [hcol]
      _ = ∑ j : Fin d, (f j p) ^ 2 := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_eq_single j₁ (fun j₂ _ h21 => by rw [if_neg h21.symm, zero_mul])
              (fun h => absurd (Finset.mem_univ j₁) h), if_pos rfl, one_mul, sq]
  let V₀ : ℝ := (sphereMeasure Set.univ).toReal
  have hS_val : (∑ i : Fin d, (f i p) ^ 2) * V₀ = (d : ℝ) := by
    have h1 : ∫ q, (∑ i : Fin d, (f i q) ^ 2) ∂sphereMeasure = (∑ i : Fin d, (f i p) ^ 2) * V₀ := by
      simp_rw [hS_const]
      rw [integral_const, smul_eq_mul, mul_comm]
      simp [V₀, Measure.real]
    have h2 : ∫ q, (∑ i : Fin d, (f i q) ^ 2) ∂sphereMeasure = (d : ℝ) := by
      rw [integral_finsetSum]
      · have hterm : ∀ i : Fin d, ∫ q, (f i q) ^ 2 ∂sphereMeasure = 1 := fun i => by
          have hsq : (fun q => (f i q) ^ 2) = fun q => f i q * f i q := by ext q; rw [sq]
          rw [hsq, ← inner_mkL2_mkL2 (hf_mem i) (hf_mem i), hf_eq i]
          change @inner ℝ (harmSub ℓ) _ (e i) (e i) = 1
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
        simp [hterm]
      · intro i _
        exact ((hf_cont i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    linarith
  exact hS_val

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Finset
def mode (R : Scale) (i : Harm) : Mode := ⟨R,i.1⟩
def wt (R : Scale) (t : ℝ) (i : Harm) := (mode R i).W t
lemma wt_pos (R : Scale) (t : ℝ) (i : Harm) : 0 < wt R t i := (mode R i).Wp t

def cap (p : S2) (i : Harm) := Y i p ^ 2 * V₀
lemma cap_nn (p : S2) (i : Harm) : 0 ≤ cap p i := mul_nonneg (sq_nonneg _) V₀_pos.le
lemma cap_eq (l : ℕ) (p : S2) : ∑ i : Fin (dim l), cap p ⟨l,i⟩ = dim l := by
  simp only [cap,← Finset.sum_mul,trace_sphere]

lemma count_Ico (p : S2) (s : Finset Harm) {a b : ℕ} (hab : a ≤ b)
    (he : ∀ i ∈ s, a ≤ i.1 ∧ i.1 < b) :
    ∑ i ∈ s, cap p i ≤ (b:ℝ)^2-(a:ℝ)^2 := by
  have hs : s ⊆ (Finset.Ico a b).sigma (fun j => (Finset.univ : Finset (Fin (dim j)))) := fun i hi =>
    mem_sigma.mpr ⟨Finset.mem_Ico.mpr (he i hi),Finset.mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => cap_nn p i)).trans ?_
  rw [sum_sigma,← sum_Ico_sub (fun k => (k:ℝ)^2) hab]
  apply sum_le_sum; intro j _
  rw [cap_eq, Nat.cast_add, Nat.cast_one]
  have hh : (dim j:ℝ) ≤ 2*j+1 := by exact_mod_cast (finiteDimensional_harmSub j).2
  linarith only [hh]

lemma count_W (R : Scale) (p : S2) (t : ℝ) (s : Finset Harm) {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ i ∈ s, wt R t i ≤ A) : ∑ i ∈ s, cap p i ≤ 4*A := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  obtain ⟨a,h1,hmin⟩ := exists_min_image s (fun i => i.1) h
  obtain ⟨b,h2,hmax⟩ := exists_max_image s (fun i => i.1) h
  refine (count_Ico p s (a := a.1) (b := b.1+1) (Nat.le_succ_of_le (hmin b h2))
    (fun i hi => ⟨hmin i hi,Nat.lt_succ_of_le (hmax i hi)⟩)).trans ?_
  have hν (i : Harm) (hi : i ∈ s) : ν i.1 ≤ A :=
    ((mode R i).vq t).trans (((mode R i).qD t).trans (((mode R i).DW t).trans (hs i hi)))
  have hw (i : Harm) (hi : i ∈ s) : |ν i.1 ^ 2 + R.rad t - R.τ^2| ≤ A :=
    ((mode R i).diff_W t).trans (hs i hi)
  have hu := hν a h1
  have hv := hν b h2
  have hl := (abs_le.mp (hw a h1)).1
  have hh := (abs_le.mp (hw b h2)).2
  unfold ν at *
  push_cast
  linarith only [hu,hv,hl,hh]

lemma root_step {a b W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < W) (he : a+b ≤ 4*W) :
    a / Real.sqrt W + 4*Real.sqrt b ≤ 4*Real.sqrt (a+b) := by
  have hu : Real.sqrt b ≤ Real.sqrt (a+b) := Real.sqrt_le_sqrt (by linarith)
  have hh : Real.sqrt (a+b) ≤ 2*Real.sqrt W := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hw.le,show (2:ℝ)^2 = 4 by norm_num]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < Real.sqrt W)]
  have hs : Real.sqrt (a+b) + Real.sqrt b ≤ 4*Real.sqrt W := by linarith
  have hi := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)
  linarith only [hi,Real.sq_sqrt hb,Real.sq_sqrt (add_nonneg ha hb)]

lemma weighted_count (R : Scale) (p : S2) (t : ℝ) (s : Finset Harm) :
    ∑ i ∈ s, cap p i / Real.sqrt (wt R t i) ≤ 4*Real.sqrt (∑ i ∈ s, cap p i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hm⟩ := s.exists_max_image (wt R t) h
    have ha := count_W R p t s (wt_pos R t i).le hm
    have hx := ih (s.erase i) (erase_ssubset hi)
    rw [← add_sum_erase _ _ hi] at ha
    rw [← add_sum_erase _ _ hi,← add_sum_erase s (cap p) hi]
    exact (add_le_add le_rfl hx).trans (root_step (cap_nn _ _)
      (sum_nonneg fun j _ => cap_nn p j) (wt_pos _ _ _) ha)

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Finset
lemma Y_ortho : Orthonormal ℝ Yv := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨l,i⟩ ⟨k,j⟩
  by_cases he : l = k
  · subst k
    change inner ℝ (basis l i) (basis l j) = _
    simpa using (orthonormal_iff_ite.mp (basis l).orthonormal i j)
  · rw [if_neg (by intro h; exact he (congrArg Sigma.fst h))]
    exact harmSub_orthogonal he _ (basis l i).2 _ (basis k j).2

lemma Y_ip (i j : Harm) :
    ∫ p, Y i p * Y j p ∂sphereMeasure = if i = j then 1 else 0 := by
  rw [← inner_mkL2_mkL2 (Y_mem _) (Y_mem _),Y_eq,Y_eq,orthonormal_iff_ite.mp Y_ortho]

def wave (s : Finset Harm) (z : Harm → ℝ) (p : S2) := ∑ i ∈ s, z i * Y i p

lemma wave_cont (s : Finset Harm) (z : Harm → ℝ) : Continuous (wave s z) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (Y_cont i)

lemma cont_int {f : S2 → ℝ} (h : Continuous f) : Integrable f sphereMeasure :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma wave_ip (s : Finset Harm) (z h : Harm → ℝ) :
    ∫ p, wave s z p * wave s h p ∂sphereMeasure = ∑ i ∈ s, z i*h i := by
  have he (i : Harm) (hi : i ∈ s) : ∫ p, Y i p * wave s h p ∂sphereMeasure = h i := by
    simp only [wave,Finset.mul_sum]
    rw [integral_finsetSum]
    rotate_left
    · exact fun j _ => cont_int ((Y_cont i).mul (continuous_const.mul (Y_cont j)))
    simp_rw [mul_left_comm (Y i _) (h _) (Y _ _),integral_const_mul,Y_ip]
    simp [hi]
  conv_lhs => enter [2,p,1]; unfold wave
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  rotate_left
  · exact fun i _ => cont_int ((continuous_const.mul (Y_cont i)).mul (wave_cont s h))
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc,integral_const_mul,he i hi]

lemma wave_sq (s : Finset Harm) (z : Harm → ℝ) :
    ∫ p, wave s z p ^ 2 ∂sphereMeasure = ∑ i ∈ s, z i^2 := by
  simp only [sq,wave_ip]

lemma low_CS (R : Scale) (s : Finset Harm) (z : Harm → ℝ) (p : S2) (t : ℝ) :
    wave s z p ^ 2 * V₀ ≤ (∑ i ∈ s, Real.sqrt (wt R t i)*z i^2) *
      ∑ i ∈ s, cap p i / Real.sqrt (wt R t i) := by
  let u := fun i => Real.sqrt (Real.sqrt (wt R t i))
  have hu (i : Harm) : 0 < u i := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (wt_pos _ _ _))
  have he (i : Harm) : u i ^ 2 = Real.sqrt (wt R t i) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => u i*z i) (fun i => Y i p/u i)
  have ha (i : Harm) : u i*z i*(Y i p/u i) = z i*Y i p := by have h := hu i; field_simp
  simp only [ha,mul_pow,div_pow,he] at hc
  refine (mul_le_mul_of_nonneg_right hc V₀_pos.le).trans_eq ?_
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold cap; ring

lemma low_wave (R : Scale) (s : Finset Harm) (z : Harm → ℝ) (p : S2) (t A : ℝ)
    (hA : 0 ≤ A) (hs : ∀ i ∈ s, wt R t i ≤ A) :
    wave s z p ^2 ≤ (8/V₀)*(∑ i ∈ s, Real.sqrt (wt R t i)*z i^2) * Real.sqrt A := by
  have he : Real.sqrt (∑ i ∈ s, cap p i) ≤ 2*Real.sqrt A := by
    refine (Real.sqrt_le_sqrt (count_W R p t s hA hs)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  rw [← mul_le_mul_iff_left₀ V₀_pos]
  refine (low_CS R s z p t).trans ?_
  have hg := (weighted_count R p t s).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  refine (mul_le_mul_of_nonneg_left hg (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _)
    (sq_nonneg (z i)))).trans_eq ?_
  have hv := V₀_pos
  field_simp
  <;> ring

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Finset Set
variable (R : Scale) (s : Finset Harm) (z : Harm → ℝ) (t : ℝ)

def tailZ (A : ℝ) (i : Harm) := (Icc (0:ℝ) (wt R t i)).indicator (fun _ => z i) A

lemma tail_mem (i : Harm) : MemLp (fun A => tailZ R z t A i) 2 :=
  memLp_indicator_const _ measurableSet_Icc _ (Or.inr (by rw [Real.volume_Icc]; finiteness))

lemma tail_int (i : Harm) : IntegralPair (fun A => tailZ R z t A i ^ 2) (wt R t i*z i^2) := by
  refine ⟨(tail_mem R z t i).integrable_sq,?_⟩
  have he : (fun A => tailZ R z t A i ^ 2) =
      (Icc (0:ℝ) (wt R t i)).indicator (fun _ => z i^2) := by
    funext A
    by_cases ha : A ∈ Icc (0:ℝ) (wt R t i) <;> simp [tailZ,ha]
  rw [he,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,sub_zero,
    max_eq_left (wt_pos _ _ _).le,smul_eq_mul]

def tailSq (A : ℝ) (p : S2) := wave s (tailZ R z t A) p ^ 2

lemma tail_integrable :
    Integrable (Function.uncurry (tailSq R s z t)) (volume.prod sphereMeasure) := by
  have hi (i : Harm) : MemLp (fun x : ℝ × S2 => tailZ R z t x.1 i * Y i x.2)
      2 (volume.prod sphereMeasure) := by
    apply (memLp_two_iff_integrable_sq
      ((tail_mem R z t i).1.comp_fst.mul (Y_mem i).1.comp_snd)).mpr
    change Integrable (fun x : ℝ × S2 => (tailZ R z t x.1 i * Y i x.2)^2) (volume.prod sphereMeasure)
    simp only [mul_pow]
    exact (tail_int R z t i).1.mul_prod (Y_mem i).integrable_sq
  exact (memLp_finsetSum s fun i _ => hi i).integrable_sq

lemma tail_total : (∫ p, ∫ A, tailSq R s z t A p ∂volume ∂sphereMeasure) =
    ∑ i ∈ s, wt R t i * z i^2 := by
  rw [← integral_integral_swap (tail_integrable R s z t)]
  simp only [tailSq,wave_sq]
  rw [integral_finsetSum _ (fun i _ => (tail_int R z t i).1)]
  exact sum_congr rfl fun i _ => (tail_int R z t i).2

lemma tail_low (A : ℝ) (p : S2) (ha : 0 ≤ A) :
    wave s z p - wave s (tailZ R z t A) p = wave (s.filter (fun i => wt R t i < A)) z p := by
  simp only [wave,← Finset.sum_sub_distrib,Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : wt R t i < A
  · simp [tailZ,he,not_le.mpr he]
  · have hh : A ∈ Icc 0 (wt R t i) := ⟨ha,le_of_not_gt he⟩
    simp [tailZ,hh,he]

lemma tail_bound (A : ℝ) (p : S2) (ha : 0 ≤ A) :
    wave s z p ^ 2 ≤ 2*((8/V₀)*(∑ i ∈ s, Real.sqrt (wt R t i)*z i^2)*Real.sqrt A) +
      2*tailSq R s z t A p := by
  let d := s.filter fun i => wt R t i < A
  have hh := low_wave R d z p t A ha (fun i h => (mem_filter.mp h).2.le)
  have hv := V₀_pos
  have hm : (∑ i ∈ d, Real.sqrt (wt R t i)*z i^2) ≤ ∑ i ∈ s, Real.sqrt (wt R t i)*z i^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
  have hl := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 8/V₀)) (Real.sqrt_nonneg A))
  unfold d at hl
  rw [← tail_low R s z t A p ha] at hl
  unfold tailSq
  linarith only [hl,sq_nonneg (wave s z p - 2*wave s (tailZ R z t A) p)]

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Finset Set
lemma layer_aux {u D : ℝ} {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ x, 0 ≤ g x)
    (hD : 0 < D) (hu : ∀ A : ℝ, 0 ≤ A → u^2 ≤ 2*(D*Real.sqrt A) + 2*g A) :
    u^6 ≤ 64*D^2*(∫ x, g x) := by
  let L := (u^2/(4*D))^2
  have hL : 0 ≤ L := sq_nonneg _
  have hx : (∫ x in Icc (0:ℝ) L, u^2/4) ≤ ∫ x, g x := by
    refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc 0 L) hg (Filter.Eventually.of_forall hn))
    refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; finiteness))
      hg.integrableOn measurableSet_Icc ?_
    intro x h
    have ha : Real.sqrt x ≤ u^2/(4*D) :=
      (Real.sqrt_le_sqrt h.2).trans_eq (Real.sqrt_sq (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < 4*D)] at ha
    linarith only [ha,hu x h.1]
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hL,smul_eq_mul] at hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 64*D^2))
  unfold L; field_simp
  <;> ring

lemma layer_bound {u D : ℝ} {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ x, 0 ≤ g x)
    (hD : 0 ≤ D) (hu : ∀ A : ℝ, 0 ≤ A → u^2 ≤ 2*(D*Real.sqrt A) + 2*g A) :
    u^6 ≤ 64*D^2*(∫ x, g x) := by
  have hd : Filter.Tendsto (fun k => D+dy k) Filter.atTop (𝓝 D) := by
    simpa using dy_zero.const_add D
  exact ge_of_tendsto (((hd.pow 2).const_mul 64).mul_const (∫ x, g x))
    (Filter.Eventually.of_forall fun k =>
      layer_aux hg hn (add_pos_of_nonneg_of_pos hD (dy_pos k)) fun A ha =>
        (hu A ha).trans (by gcongr; exact le_add_of_nonneg_right (dy_pos k).le))

variable (R : Scale) (s : Finset Harm)
def CX (z : Harm → ℝ → ℝ) := ∑ i ∈ s, (mode R i).X (z i)
def packet (z : Harm → ℝ → ℝ) (t : ℝ) := wave s (fun i => z i t)
def CY (z : Harm → ℝ → ℝ) (t : ℝ) := ∑ i ∈ s, wt R t i * z i t ^ 2

def L6C := 64*(24/V₀)^2
lemma L6C_pos : 0 < L6C := by have hv := V₀_pos; unfold L6C; positivity

variable {z : Harm → ℝ → ℝ}

lemma CX_nn (z : Harm → ℝ → ℝ) : 0 ≤ CX R s z :=
  sum_nonneg fun i _ => (mode R i).Xnn _

lemma CY_nn (z : Harm → ℝ → ℝ) (t : ℝ) : 0 ≤ CY R s z t :=
  sum_nonneg fun i _ => mul_nonneg (wt_pos _ _ _).le (sq_nonneg _)

lemma wave_L6 (hz : ∀ i, z i ∈ test ℝ) (t : ℝ) :
    ∫ p, packet s z t p ^ 6 ∂sphereMeasure ≤ L6C * CX R s z ^2 * CY R s z t := by
  let h : Harm → ℝ := fun i => z i t
  let D := (24/V₀)*CX R s z
  have hv := V₀_pos
  have hx := CX_nn R s z
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 : (8/V₀)*(∑ i ∈ s, Real.sqrt (wt R t i)*h i^2) ≤ D := by
    have hh : ∑ i ∈ s, Real.sqrt (wt R t i)*h i^2 ≤ 3*CX R s z := by
      rw [CX,Finset.mul_sum]
      exact sum_le_sum fun i _ => (mode R i).X_trace t (hz i)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8/V₀)).trans_eq ?_
    unfold D; ring
  have hi := tail_integrable R s h t
  have he : L6C * CX R s z ^2 * CY R s z t =
      ∫ p, 64*D^2*(∫ A, tailSq R s h t A p) ∂sphereMeasure := by
    rw [integral_const_mul,tail_total]; unfold L6C CY D h; ring
  rw [he]
  refine integral_mono_ae (cont_int ((wave_cont s h).pow 6))
    (hi.integral_prod_right.const_mul _) ?_
  filter_upwards [hi.prod_left_ae] with p hp
  exact layer_bound hp (fun _ => sq_nonneg _) hd fun A ha =>
    (tail_bound R s h t A p ha).trans (by gcongr)

lemma packet_L6 (hz : ∀ i, z i ∈ test ℝ) :
    ∫ t, ∫ p, packet s z t p ^ 6 ∂sphereMeasure ∂volume ≤ L6C * CX R s z ^3 := by
  have hj (i : Harm) := (mode R i).Ypair (hz i)
  have hi : IntegralPair (CY R s z) (∑ i ∈ s, (mode R i).Y (z i)) :=
    ⟨integrable_finsetSum s (fun i _ => (hj i).1), (integral_finsetSum s (fun i _ => (hj i).1)).trans
      (sum_congr rfl fun i _ => (hj i).2)⟩
  have he := hi.scale (L6C * CX R s z ^2)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t =>
    integral_nonneg (fun p => by dsimp; positivity))) he.1 (Filter.Eventually.of_forall
    (wave_L6 R s hz))).trans (he.2.le.trans ?_)
  have hh : (∑ i ∈ s, (mode R i).Y (z i)) ≤ CX R s z := sum_le_sum fun i _ => (mode R i).YX _
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg L6C_pos.le (sq_nonneg _))).trans_eq ?_
  ring

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Filter
def band (n : ℕ) : Finset Harm := (Finset.range n).sigma (fun l => Finset.univ)
def cf (f : S2 → ℝ) (i : Harm) := ∫ p, f p * Y i p ∂sphereMeasure

lemma cf_ip {f : S2 → ℝ} (hf : Continuous f) (i : Harm) :
    cf f i = inner ℝ (mkL2 f) (Yv i) := by
  rw [← Y_eq,inner_mkL2_mkL2 (memLp_of_continuous hf) (Y_mem i),cf]

lemma wave_L2 (s : Finset Harm) (z : Harm → ℝ) :
    mkL2 (wave s z) = ∑ i ∈ s, z i • Yv i := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold wave; simp [mkL2_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih,← Y_eq i,← mkL2_smul _ (Y_mem _),
      ← mkL2_add ((Y_mem _).const_mul _) (memLp_of_continuous (wave_cont _ _))]
    unfold wave; simp only [Finset.sum_insert hi]

lemma proj_exp (u : L2S2) (l : ℕ) :
    ∑ j : Fin (dim l), inner ℝ u (Yv ⟨l,j⟩) • Yv ⟨l,j⟩ = projH l u := by
  let v : harmSub l := ⟨projH l u,projH_mem _ _⟩
  have h := congrArg Subtype.val ((basis l).sum_repr v)
  simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,OrthonormalBasis.repr_apply_apply] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl; intro i _
  erw [← inner_projH_eq l u (basis l i).2,real_inner_comm]
  rfl

lemma wave_limit {f : S2 → ℝ} (hf : Continuous f) :
    Tendsto (fun n => mkL2 (wave (band n) (cf f))) atTop (𝓝 (mkL2 f)) := by
  refine (tendsto_sum_projH (mkL2 f)).congr fun n => ?_
  simp only [wave_L2,cf_ip hf,band,Finset.sum_sigma,proj_exp]

lemma wave_error {f : S2 → ℝ} (hf : Continuous f) (s : Finset Harm) :
    ∫ p, (wave s (cf f) p - f p)^2 ∂sphereMeasure =
      (∫ p, f p^2 ∂sphereMeasure) - ∑ i ∈ s, cf f i ^ 2 := by
  have hc : ∫ p, f p * wave s (cf f) p ∂sphereMeasure = ∑ i ∈ s, cf f i ^2 := by
    rw [← inner_mkL2_mkL2 (memLp_of_continuous hf) (memLp_of_continuous (wave_cont _ _)),
      wave_L2,inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right,← cf_ip hf,sq]
  have hw := wave_cont s (cf f)
  have he : (fun p => (wave s (cf f) p - f p)^2) = fun p =>
      wave s (cf f) p ^2 + f p ^ 2 - 2*(f p*wave s (cf f) p) := by funext p; ring
  erw [he,integral_sub (cont_int ((hw.pow 2).add (hf.pow 2))) (cont_int (continuous_const.mul (hf.mul hw))),
    integral_add (cont_int (hw.pow 2)) (cont_int (hf.pow 2)),integral_const_mul,hc,wave_sq]
  simp only [Pi.pow_apply]
  ring

lemma wave_error_zero {f : S2 → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ p, (wave (band n) (cf f) p-f p)^2 ∂sphereMeasure) atTop (𝓝 0) := by
  have ht := ((wave_limit hf).sub_const (mkL2 f)).norm.pow 2
  simp only [sub_self,norm_zero,zero_pow two_ne_zero] at ht
  refine ht.congr fun n => ?_
  have hi := memLp_of_continuous (wave_cont (band n) (cf f))
  erw [← real_inner_self_eq_norm_sq,← mkL2_sub hi (memLp_of_continuous hf),
    inner_mkL2_mkL2 (hi.sub (memLp_of_continuous hf)) (hi.sub (memLp_of_continuous hf))]
  simp only [Pi.sub_apply,sq]

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Set Real
lemma radial_log (f : ℝ → ℝ) :
    (∫ r : Ioi (0:ℝ), f r ∂Measure.volumeIoiPow 2) = ∫ t, exp (3*t)*f (exp t) := by
  calc
    _ = ∫ r in Ioi (0:ℝ), r^2 * f r := by
      unfold Measure.volumeIoiPow
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_subtype_coe.pow_const _ |>.ennreal_ofReal)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
      exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r^2 * f r)
    _ = _ := by
      have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
        (fun r : ℝ => r^2*f r)
      rw [image_univ,range_exp,setIntegral_univ] at he
      refine he.trans ?_
      congr 1; funext x
      rw [abs_of_pos (exp_pos _),smul_eq_mul,show exp (3*x) = exp x ^ 3 by
        simpa using exp_nat_mul x 3]
      ring

def pt (c : E3) (t : ℝ) (p : S2) := c + exp t • p.1

lemma polar {f : E3 → ℝ} (hf : Integrable f) (c : E3) :
    (∫ x, f x) = ∫ t, exp (3*t)*(∫ p, f (pt c t p) ∂sphereMeasure) := by
  let g := fun x : E3 => f (c+x)
  let e := homeomorphUnitSphereProd E3
  have hm : MeasurePreserving e.symm (sphereMeasure.prod (Measure.volumeIoiPow 2))
      ((volume : Measure E3).comap (Subtype.val : ({0}ᶜ : Set E3) → E3)) := by
    have hh := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
    have h3 : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
    rw [h3] at hh
    exact hh.symm e.toMeasurableEquiv
  have hi : Integrable (g ∘ Subtype.val) ((volume : Measure E3).comap
      (Subtype.val : ({0}ᶜ : Set E3) → E3)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp (hf.comp_add_left c).integrableOn
  calc
    _ = ∫ x, g x := (integral_add_left_eq_self f c).symm
    _ = ∫ x : ({0}ᶜ : Set E3), g x.1 ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl g,restrict_compl_singleton]
    _ = ∫ y, g (e.symm y).1 ∂sphereMeasure.prod (Measure.volumeIoiPow 2) :=
      (hm.integral_comp e.symm.measurableEmbedding (g ∘ Subtype.val)).symm
    _ = ∫ r : Ioi (0:ℝ), ∫ p : S2, g (r.1 • p.1) ∂sphereMeasure ∂Measure.volumeIoiPow 2 :=
      integral_prod_symm _ ((hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi)
    _ = _ := radial_log (fun r => ∫ p : S2, g (r • p.1) ∂sphereMeasure)

lemma pt_ne (c : E3) (t : ℝ) (p : S2) : pt c t p ≠ c :=
  (add_ne_left.mpr (smul_ne_zero (exp_pos t).ne' (sphere_ne_zero p)))

@[simp] lemma pt_sub (c : E3) (t : ℝ) (p : S2) : pt c t p-c = exp t • p.1 := by
  rw [pt,add_sub_cancel_left]
@[simp] lemma pt_norm (c : E3) (t : ℝ) (p : S2) : ‖pt c t p-c‖ = exp t := by
  rw [pt_sub,norm_smul,Real.norm_of_nonneg (exp_pos t).le,sphere_norm,mul_one]
@[simp] lemma pt_dist (c : E3) (t : ℝ) (p : S2) : dist (pt c t p) c = exp t := by
  rw [dist_eq_norm,pt_norm]
@[simp] lemma pt_proj (c : E3) (t : ℝ) (p : S2) : radialProj (pt c t p-c) = p := by
  rw [pt_sub,radialProj_smul_pos (sphere_ne_zero p) (exp_pos t),radialProj_sphere]

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Real Metric Sph
open scoped ContDiff
variable {c x : E3} {φ ψ : E3 → ℝ}

def logR (c x : E3) := log ‖x-c‖
def powR (c : E3) (a : ℝ) (x : E3) := exp (a*logR c x)

lemma powR_pos (c : E3) (a : ℝ) (x : E3) : 0 < powR c a x := exp_pos _
lemma powR_add (c : E3) (a b : ℝ) (x : E3) : powR c (a+b) x = powR c a x * powR c b x := by
  rw [powR,add_mul,exp_add]; rfl
lemma powR_neg (c : E3) (a : ℝ) (x : E3) : powR c (-a) x = (powR c a x)⁻¹ := by
  rw [powR,neg_mul,exp_neg]; rfl
lemma powR_zero (c x : E3) : powR c 0 x = 1 := by simp [powR]
lemma powR_one (hx : x ≠ c) : powR c 1 x = ‖x-c‖ := by
  rw [powR,one_mul,logR,exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
lemma logR_pt (c : E3) (t : ℝ) (p : S2) : logR c (pt c t p) = t := by
  rw [logR,pt_norm,log_exp]
lemma powR_pt (c : E3) (a t : ℝ) (p : S2) : powR c a (pt c t p) = exp (a*t) := by
  rw [powR,logR_pt]

lemma logR_sm (hx : x ≠ c) : ContDiffAt ℝ ∞ (logR c) x :=
  ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)).log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
lemma powR_sm (a : ℝ) (hx : x ≠ c) : ContDiffAt ℝ ∞ (powR c a) x :=
  (contDiffAt_const.mul (logR_sm hx)).exp

def Ann (c : E3) (φ : E3 → ℝ) := φ ∈ test E3 ∧ φ =ᶠ[𝓝 c] fun _ => 0

lemma Ann.zero (h : Ann c φ) : φ c = 0 := h.2.eq_of_nhds
lemma Ann.mul (h : Ann c φ) (hf : ∀ x, x ≠ c → ContDiffAt ℝ ∞ ψ x) :
    Ann c (ψ*φ) := by
  have he : ψ*φ =ᶠ[𝓝 c] fun _ => 0 := by
    filter_upwards [h.2] with y hy; rw [Pi.mul_apply,hy,mul_zero]
  refine ⟨⟨contDiff_iff_contDiffAt.mpr fun x => ?_,h.1.2.mul_left⟩,he⟩
  by_cases hx : x = c
  · subst x; exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (hf x hx).mul h.1.1.contDiffAt

lemma Ann.pow (h : Ann c φ) (a : ℝ) : Ann c (powR c a*φ) := h.mul fun _ hx => powR_sm _ hx
lemma Ann.dr (h : Ann c φ) (v : E3) : Ann c (dr v φ) :=
  ⟨dr_smooth h.1 v,dr_const_near h.2 v⟩

lemma Ann.add (h : Ann c φ) (hk : Ann c ψ) : Ann c (φ+ψ) := by
  refine ⟨⟨h.1.1.add hk.1.1,h.1.2.add hk.1.2⟩,?_⟩
  filter_upwards [h.2,hk.2] with y hy hz; simp [hy,hz]

lemma Ann.sum {ι : Type} {f : ι → E3 → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Ann c (f i)) : Ann c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; exact ⟨⟨contDiff_const,HasCompactSupport.zero⟩,Filter.EventuallyEq.rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Ann.band (h : Ann c φ) : ∃ a b : ℝ, ∀ x, φ x ≠ 0 → a ≤ logR c x ∧ logR c x ≤ b := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h.2
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport φ) from h.1.2).isBounded.subset_ball c
  refine ⟨log r,log R,fun x hx => ?_⟩
  have h1 : r ≤ dist x c := le_of_not_gt (fun h0 => hx (he h0))
  have h2 : dist x c < R := hR (subset_tsupport φ (show x ∈ Function.support φ from hx))
  rw [logR,← dist_eq_norm]
  exact ⟨Real.log_le_log hr h1,Real.log_le_log (hr.trans_le h1) h2.le⟩

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

def si (F : ℝ × E3 → ℝ) (t : ℝ) := ∫ p : S2, F (t,p.1) ∂sphereMeasure

lemma si_deriv {F : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ F) (t : ℝ) :
    HasDerivAt (si F) (si (dr (1,0) F) t) t := by
  let G := dr (1,0) F
  have hc : Continuous G := (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (u : ℝ) : Continuous (fun p : S2 => F (u,p.1)) :=
    h.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hj (u : ℝ) : Continuous (fun p : S2 => G (u,p.1)) :=
    hc.comp (continuous_const.prodMk continuous_subtype_val)
  have hK := (isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_sphere (0:E3) 1)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x (p : S2) => F (x,p.1)) (F' := fun x (p : S2) => G (x,p.1))
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (cont_int (hi t))
    (hj t).aestronglyMeasurable (Eventually.of_forall (fun p x hx => hC _ ⟨hx,p.2⟩))
    (integrable_const C) ?_).2
  filter_upwards with p x hx
  have hh := (hasDerivAt_id' x).prodMk (hasDerivAt_const x p.1)
  exact ((h.differentiable (by simp) (x,p.1)).hasFDerivAt).comp_hasDerivAt x hh

lemma si_smooth {F : ℝ × E3 → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (si F) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (si_deriv h t).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (si_deriv h t).differentiableAt, by simp,?_⟩
    rw [show deriv (si F) = si (dr (1,0) F) from funext fun t => (si_deriv h t).deriv]
    exact ih ((h.fderiv_right (by simp)).clm_apply contDiff_const)

def cyl (c : E3) (f : E3 → ℝ) (t : ℝ) (p : S2) := exp (t/2)*f (pt c t p)
def profile (c : E3) (f : E3 → ℝ) (i : Harm) (t : ℝ) := cf (cyl c f t) i

lemma cyl_cont (c : E3) (hf : Continuous f) (t : ℝ) : Continuous (cyl c f t) := by
  unfold cyl pt; fun_prop

lemma profile_smooth (c : E3) (hf : f ∈ test E3) (i : Harm) :
    ContDiff ℝ ∞ (profile c f i) := by
  let F : ℝ × E3 → ℝ := fun x => exp (x.1/2)*f (c+exp x.1 • x.2) *
    MvPolynomial.eval x.2 (harmP i)
  have hh : ContDiff ℝ ∞ F :=
    ((by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × E3 => exp (x.1/2))).mul
      (hf.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ × E3 => c+exp x.1 • x.2)))).mul
      ((poly_eval_contDiff (harmP i)).comp contDiff_snd)
  exact si_smooth hh

lemma profile_test (hf : Ann c f) (i : Harm) : profile c f i ∈ test ℝ := by
  obtain ⟨a,b,hab⟩ := hf.band
  refine ⟨profile_smooth c hf.1 i, HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) ?_⟩
  intro t ht
  apply integral_eq_zero_of_ae
  filter_upwards with p
  have hh : f (pt c t p) = 0 := by
    by_contra h
    apply ht
    simpa only [logR_pt,mem_Icc] using hab _ h
  simp [cyl,hh]

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

open MvPolynomial

def poly (P : P3) (c x : E3) := eval (x-c) P
lemma poly_sm (P : P3) (c : E3) : ContDiff ℝ ∞ (poly P c) :=
  (poly_eval_contDiff P).comp (contDiff_id.sub contDiff_const)
lemma hom_scale {P : P3} {l : ℕ} (h : P.IsHomogeneous l) (r : ℝ) (x : E3) :
    eval (r • x : E3) P = r^l * eval x P := by
  rw [eval_eq,eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he : (∑ i ∈ d.support, d i) = l := by
    have hh := h (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply,Finsupp.sum] using hh
  simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  ring

lemma poly_ray (i : Harm) (c : E3) (t : ℝ) (p : S2) :
    poly (harmP i) c (pt c t p) = exp ((i.1:ℝ)*t) * Y i p := by
  have h : (harmP i).IsHomogeneous i.1 := (Y_rep i).1
  rw [poly,pt_sub,hom_scale h,exp_nat_mul]; rfl

lemma d_poly (P : P3) (c x : E3) (j : Fin 3) :
    dr (axis j) (poly P c) x = poly (pderiv j P) c x := by
  have hf := ((poly_eval_contDiff P).differentiable (by simp) (x-c)).hasFDerivAt
  have hg := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have hd : HasFDerivAt (poly P c) (fderiv ℝ (fun y : E3 => eval y P) (x-c)) x := by
    have hi := hf.comp x hg; rw [ContinuousLinearMap.comp_id] at hi; exact hi
  rw [dr,hd.fderiv,fderiv_eval_poly]
  simp [axis,EuclideanSpace.single_apply,poly]

lemma euler (i : Harm) (c x : E3) :
    (∑ j : Fin 3, (x-c) j*poly (pderiv j (harmP i)) c x) = (i.1:ℝ)*poly (harmP i) c x := by
  have hh : (harmP i).IsHomogeneous i.1 := (Y_rep i).1
  have he := congrArg (eval (x-c)) (eulerOp_of_isHomogeneous hh)
  rw [eulerOp_apply] at he
  simp [poly,Fin.sum_univ_three] at he ⊢
  exact he

lemma poly_lap (i : Harm) (c x : E3) :
    (∑ j : Fin 3, poly (pderiv j (pderiv j (harmP i))) c x) = 0 := by
  have hh : polyLap (harmP i) = 0 := (Y_rep i).2
  rw [polyLap_apply] at hh
  simpa [poly,Fin.sum_univ_three] using congrArg (eval (x-c)) hh

def coord (c : E3) (j : Fin 3) (x : E3) : ℝ := (x-c) j
lemma coord_sm (c : E3) (j : Fin 3) : ContDiff ℝ ∞ (coord c j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_id.sub contDiff_const)
lemma d_coord (c x : E3) (j : Fin 3) : dr (axis j) (coord c j) x = 1 := by
  have he : HasFDerivAt (coord c j) (EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c)
    rw [ContinuousLinearMap.comp_id] at hi; exact hi
  rw [dr,he.fderiv]
  simp [axis]

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {x : E3} {h : ℝ → ℝ}
open MvPolynomial

def raw (c : E3) (P : P3) (b : ℝ) (h : ℝ → ℝ) (x : E3) :=
  if x = c then 0 else powR c b x * h (logR c x) * poly P c x
lemma raw_ann (c : E3) (P : P3) (b : ℝ) (hh : h ∈ test ℝ) : Ann c (raw c P b h) := by
  obtain ⟨L,hL,he⟩ := t_bound hh
  have h1 : raw c P b h =ᶠ[𝓝 c] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds c (exp_pos (-L))] with y hy
    by_cases hx : y = c
    · subst y
      simp [raw]
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hz : h (logR c y) = 0 := by
      by_contra h0
      have hl := (he _ h0).1
      rw [logR,lt_log_iff_exp_lt hr] at hl
      rw [Metric.mem_ball,dist_eq_norm] at hy
      exact lt_asymm hl hy
    simp [raw,hz]
  refine ⟨⟨contDiff_iff_contDiffAt.mpr fun y => ?_,HasCompactSupport.intro
    (isCompact_closedBall c (exp L)) ?_⟩,h1⟩
  · by_cases hx : y = c
    · subst y; exact contDiffAt_const.congr_of_eventuallyEq h1
    · refine (((powR_sm b hx).mul (hh.1.contDiffAt.comp y (logR_sm hx))).mul
        (poly_sm P c).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with z hz
      exact if_neg hz
  · intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm,not_le] at hy
    have hz : h (logR c y) = 0 := by
      by_contra h0
      have hl := (he _ h0).2
      rw [logR,log_lt_iff_lt_exp ((exp_pos L).trans hy)] at hl
      exact lt_asymm hl hy
    simp [raw,hz]

lemma d_logR (hx : x ≠ c) (j : Fin 3) :
    dr (axis j) (logR c) x = powR c (-2) x * coord c j x := by
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq
  have hu : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := (Real.hasDerivAt_log (pow_pos hu 2).ne').comp_hasFDerivAt x hs
  have he : logR c = (1/2:ℝ) • (log ∘ fun z => ‖id z-c‖^2) := by
    funext y; simp only [logR,Pi.smul_apply,smul_eq_mul,Function.comp_apply,id,log_pow]
    norm_num; ring
  have he' : powR c (-2) x = (‖x-c‖^2)⁻¹ := by
    rw [powR,logR,neg_mul,exp_neg]
    congr 1
    rw [show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul,exp_log hu]
  rw [dr,he,(hd.const_smul (1/2 : ℝ)).fderiv,he']
  simp [axis,coord,ContinuousLinearMap.smul_apply,EuclideanSpace.inner_single_right]
  <;> ring

def sh (b : ℝ) (h : ℝ → ℝ) := deriv h + b • h
lemma sh_t (b : ℝ) (hh : h ∈ test ℝ) : sh b h ∈ test ℝ :=
  t_add (t_d hh) (t_smul b hh)

lemma d_raw (P : P3) (b : ℝ) (j : Fin 3) (hh : h ∈ test ℝ) (hx : x ≠ c) :
    dr (axis j) (raw c P b h) x = coord c j x * raw c P (b-2) (sh b h) x +
      raw c (pderiv j P) b h x := by
  let H : ℝ → ℝ := fun t => exp (b*t)*h t
  have hs (t : ℝ) : HasDerivAt H (exp (b*t)*sh b h t) t :=
    ((((hasDerivAt_id' t).const_mul b).exp).fun_mul (t_has hh t)).congr_deriv
      (by simp only [sh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
  have ht := (hs (logR c x)).comp_hasFDerivAt x ((logR_sm hx).differentiableAt (by simp)).hasFDerivAt
  have hp := ((poly_sm P c).differentiable (by simp) x).hasFDerivAt
  have he : raw c P b h =ᶠ[𝓝 x] (H ∘ logR c)*poly P c := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz; exact if_neg hz
  have hv : powR c (b-2) x = powR c b x * powR c (-2) x := powR_add c b (-2) x
  rw [dr,he.fderiv_eq,(ht.mul hp).fderiv]
  have hl := d_logR hx j
  have hj := d_poly P c x j
  unfold dr at hl hj
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    hj,hl,raw,if_neg hx,hv,H,Function.comp_apply]
  unfold powR
  ring

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Real Metric Sph
open scoped ContDiff
variable {c x : E3} {φ ψ : E3 → ℝ}

def grad3 (φ : E3 → ℝ) (j : Fin 3) := dr (axis j) φ
def lap (φ : E3 → ℝ) (x : E3) := ∑ j : Fin 3, dr (axis j) (grad3 φ j) x
lemma dr_add {φ ψ : E3 → ℝ} (h : φ ∈ test E3) (k : ψ ∈ test E3) (v x : E3) :
    dr v (φ+ψ) x = dr v φ x + dr v ψ x := by
  rw [dr,fderiv_add (h.1.differentiable (by simp) x) (k.1.differentiable (by simp) x)]
  rfl
lemma dr_sum {ι : Type} {F : ι → E3 → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F i ∈ test E3) (v : E3) :
    dr v (∑ i ∈ s, F i) = ∑ i ∈ s, dr v (F i) := by
  funext x
  rw [dr,fderiv_sum (fun i hi => (h i hi).1.differentiable (by simp) x),
    ContinuousLinearMap.sum_apply,Finset.sum_apply]; rfl
lemma lap_sum {ι : Type} {F : ι → E3 → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F i ∈ test E3) (x : E3) :
    lap (∑ i ∈ s, F i) x = ∑ i ∈ s, lap (F i) x := by
  unfold lap grad3
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl; intro j _
  rw [dr_sum h,dr_sum (fun i hi => dr_smooth (h i hi) (axis j)),Finset.sum_apply]

lemma Ann.lap (h : Ann c φ) : Ann c (lap φ) := by
  have hh := Ann.sum (c := c) (f := fun j => LiebHK.dr (axis j) (LiebHK.dr (axis j) φ)) Finset.univ
    (fun j _ => (h.dr (axis j)).dr (axis j))
  have he : LiebHK.lap φ = ∑ j, LiebHK.dr (axis j) (LiebHK.dr (axis j) φ) := by
    funext y; rw [Finset.sum_apply]; rfl
  rw [he]; exact hh

namespace Sph
open MvPolynomial
variable {h : ℝ → ℝ}

lemma d_raw_eq (c : E3) (P : P3) (b : ℝ) (j : Fin 3) (hh : h ∈ test ℝ) :
    dr (axis j) (raw c P b h) =
      coord c j * raw c P (b-2) (sh b h) + raw c (pderiv j P) b h := by
  funext y
  by_cases hx : y = c
  · subst y; rw [((raw_ann c P b hh).dr _).zero]; simp [raw]
  exact d_raw _ _ _ hh hx

lemma dd_raw (P : P3) (b : ℝ) (j : Fin 3) (hh : h ∈ test ℝ) (hx : x ≠ c) :
    dr (axis j) (dr (axis j) (raw c P b h)) x =
      coord c j x ^ 2 * raw c P (b-2-2) (sh (b-2) (sh b h)) x +
      raw c P (b-2) (sh b h) x +
      2*coord c j x * raw c (pderiv j P) (b-2) (sh b h) x +
      raw c (pderiv j (pderiv j P)) b h x := by
  have hk := raw_ann c P (b-2) (sh_t b hh)
  have hj := hk.mul (ψ := coord c j) (fun _ _ => (coord_sm c j).contDiffAt)
  rw [d_raw_eq c P b j hh,dr_add hj.1 (raw_ann c (pderiv j P) b hh).1,
    dr_product ((coord_sm c j).of_le (by simp)) (hk.1.1.of_le (by simp)),
    d_coord,d_raw _ _ _ (sh_t _ hh) hx,d_raw _ _ _ hh hx]
  ring

lemma coord_sq (c x : E3) : ∑ j : Fin 3, coord c j x ^ 2 = ‖x-c‖ ^ 2 := by
  rw [Fin.sum_univ_three,e3_norm_sq]; rfl

lemma lap_raw (i : Harm) (b : ℝ) (hh : h ∈ test ℝ) (hx : x ≠ c) :
    lap (raw c (harmP i) b h) x =
      ‖x-c‖ ^ 2 * raw c (harmP i) (b-2-2) (sh (b-2) (sh b h)) x +
      (3+2*(i.1:ℝ))*raw c (harmP i) (b-2) (sh b h) x := by
  unfold lap grad3
  simp_rw [dd_raw _ _ _ hh hx,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,coord_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he (j : Fin 3) : 2 * coord c j x * raw c (pderiv j (harmP i)) (b-2) (sh b h) x =
      (2*powR c (b-2) x*sh b h (logR c x))*((x-c) j*poly (pderiv j (harmP i)) c x) := by
    rw [raw,if_neg hx,coord]; ring
  simp_rw [he]
  rw [← Finset.mul_sum,euler]
  have hl : ∑ j, raw c (pderiv j (pderiv j (harmP i))) b h x = 0 := by
    simp only [raw,if_neg hx,← Finset.mul_sum,poly_lap,mul_zero]
  rw [hl,add_zero]
  simp only [raw,if_neg hx,Nat.cast_ofNat]
  ring
end Sph

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {x : E3} {h : ℝ → ℝ}
open MvPolynomial

def piece (c : E3) (i : Harm) (d : ℝ) (h : ℝ → ℝ) :=
  raw c (harmP i) (-d-ν i.1) h
def Lrad (i : Harm) (d a : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  -deriv (deriv h) t + 2*d*deriv h t + (ν i.1 ^ 2 + a*exp (2*t) - d^2)*h t
lemma Lrad_eq (R : Scale) (i : Harm) (h : ℝ → ℝ) :
    Lrad i R.τ R.a h = (mode R i).Lstar h := rfl

lemma piece_ann (c : E3) (i : Harm) (d : ℝ) (hh : h ∈ test ℝ) :
    Ann c (piece c i d h) := raw_ann _ _ _ hh

lemma raw_ray (c : E3) (i : Harm) (b : ℝ) (h : ℝ → ℝ) (t : ℝ) (p : S2) :
    raw c (harmP i) b h (pt c t p) = exp ((b+i.1)*t)*h t*Y i p := by
  rw [raw,if_neg (pt_ne c t p),poly_ray,powR_pt,logR_pt,add_mul,exp_add]; ring

lemma piece_ray (c : E3) (i : Harm) (d : ℝ) (h : ℝ → ℝ) (t : ℝ) (p : S2) :
    piece c i d h (pt c t p) = exp ((-d-1/2)*t)*h t*Y i p := by
  rw [piece,raw_ray,ν,show -d-((i.1:ℝ)+1/2)+i.1 = -d-1/2 by ring]

lemma piece_mul (c : E3) (i : Harm) (d : ℝ) (h : ℝ → ℝ) :
    powR c (-d) * piece c i 0 h = piece c i d h := by
  funext y
  by_cases hy : y = c
  · simp [piece,raw,hy]
  simp only [piece,raw,if_neg hy,Pi.mul_apply,neg_zero,zero_sub,sub_eq_add_neg,powR_add,powR_zero]
  ring

lemma sh2 (b t : ℝ) (hh : h ∈ test ℝ) :
    sh (b-2) (sh b h) t =
      deriv (deriv h) t + b*deriv h t + (b-2)*(deriv h t + b*h t) := by
  have he := ((t_has (t_d hh) t).add ((t_has hh t).const_mul b)).deriv
  change deriv (sh b h) t = _ at he
  change deriv (sh b h) t + (b-2)*sh b h t = _
  rw [he]; rfl

lemma op_piece (c : E3) (i : Harm) (d a : ℝ) (hh : h ∈ test ℝ) (t : ℝ) (p : S2) :
    -lap (piece c i d h) (pt c t p) + a * piece c i d h (pt c t p) =
    exp ((-d-5/2)*t)*Lrad i d a h t*Y i p := by
  rw [piece_ray,piece,lap_raw i _ hh (pt_ne c t p),pt_norm,raw_ray,raw_ray,sh2 _ _ hh]
  rw [show (-d-ν i.1-2-2+i.1)*t = (-d-5/2)*t-2*t by unfold ν; ring,
    show (-d-ν i.1-2+i.1)*t = (-d-5/2)*t by unfold ν; ring,
    show (-d-1/2)*t = (-d-5/2)*t+2*t by ring,
    exp_sub,exp_add,show exp (2*t) = (exp t)^2 by simpa using exp_nat_mul t 2]
  simp only [Lrad,sh,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ν,
    show exp (2*t) = (exp t)^2 by simpa using exp_nat_mul t 2]
  have hp := exp_pos t
  field_simp
  <;> ring

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {z : Harm → ℝ → ℝ} {s : Finset Harm}

def syn (c : E3) (s : Finset Harm) (z : Harm → ℝ → ℝ) := ∑ i ∈ s, piece c i 0 (z i)
lemma syn_ann (c : E3) (s : Finset Harm) (hz : ∀ i, z i ∈ test ℝ) :
    Ann c (syn c s z) := Ann.sum _ fun i _ => piece_ann c i 0 (hz i)

lemma syn_mul (c : E3) (s : Finset Harm) (z : Harm → ℝ → ℝ) (d : ℝ) :
    powR c (-d) * syn c s z = ∑ i ∈ s, piece c i d (z i) := by
  rw [syn,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => piece_mul _ _ _ _

lemma syn_ray (c : E3) (s : Finset Harm) (z : Harm → ℝ → ℝ) (t : ℝ) (p : S2) :
    syn c s z (pt c t p) = exp (-(t/2))*packet s z t p := by
  rw [syn,Finset.sum_apply,packet,wave,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece_ray,show (-(0:ℝ)-1/2)*t = -(t/2) by ring,mul_assoc]
lemma cyl_syn (c : E3) (s : Finset Harm) (z : Harm → ℝ → ℝ) (t : ℝ) :
    cyl c (syn c s z) t = packet s z t := by
  funext p; rw [cyl,syn_ray,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

def op (a : ℝ) (φ : E3 → ℝ) (x : E3) := -lap φ x + a*φ x

lemma op_ann (a : ℝ) (hf : Ann c f) : Ann c (op a f) :=
  Ann.add ⟨⟨hf.lap.1.1.neg,hf.lap.1.2.neg⟩,by
    filter_upwards [hf.lap.2] with x hx; simp [hx]⟩
    (hf.mul (ψ := fun _ => a) fun _ _ => contDiffAt_const)

lemma op_syn (c : E3) (s : Finset Harm) (d a : ℝ) (hz : ∀ i, z i ∈ test ℝ)
    (t : ℝ) (p : S2) :
    op a (powR c (-d) * syn c s z) (pt c t p) =
      exp ((-d-5/2)*t) * packet s (fun i => Lrad i d a (z i)) t p := by
  rw [op,syn_mul,lap_sum (fun i _ => (piece_ann c i d (hz i)).1),
    Finset.sum_apply,← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib,
    packet,wave,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [op_piece _ _ _ _ (hz i),mul_assoc]

lemma ann_mem (hf : Ann c f) : MemLp f 2 := (test_rh axis hf.1).1

lemma op_ip (hf : Ann c f) (s : Finset Harm) (d a : ℝ) (hz : ∀ i, z i ∈ test ℝ)
    (hl : ∀ i, Lrad i d a (z i) ∈ test ℝ) :
    ip (powR c d * f) (op a (powR c (-d) * syn c s z)) =
      ∑ i ∈ s, ip (profile c f i) (Lrad i d a (z i)) := by
  rw [ip,polar (imul (ann_mem (hf.pow d)) (ann_mem (op_ann a ((syn_ann c s hz).pow (-d))))) c]
  have he (t : ℝ) : exp (3*t)*(∫ p, (powR c d * f) (pt c t p) *
      op a (powR c (-d) * syn c s z) (pt c t p) ∂sphereMeasure) =
      ∑ i ∈ s, profile c f i t * Lrad i d a (z i) t := by
    rw [← integral_const_mul,show (fun p => exp (3*t)*((powR c d * f) (pt c t p) *
        op a (powR c (-d)*syn c s z) (pt c t p))) =
        fun p => ∑ i ∈ s, (cyl c f t p*Y i p)*Lrad i d a (z i) t by
      funext p
      rw [Pi.mul_apply,powR_pt,op_syn c s d a hz,packet,wave,Finset.mul_sum,
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [cyl,show t/2 = (3*t+d*t)+(-d-5/2)*t by ring,exp_add,exp_add]
      ring]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const]; rfl
    · exact fun i _ => cont_int (((cyl_cont _ hf.1.1.continuous _).mul (Y_cont _)).mul continuous_const)
  simp_rw [he]
  exact integral_finsetSum _ fun i _ => imul (t_mem (profile_test hf i)) (t_mem (hl i))

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {z : Harm → ℝ → ℝ} {s : Finset Harm}

lemma cf_wave (s : Finset Harm) (a : Harm → ℝ) (i : Harm) (hi : i ∈ s) :
    cf (wave s a) i = a i := by
  rw [cf_ip (wave_cont _ _),wave_L2,sum_inner]
  simp [real_inner_smul_left,orthonormal_iff_ite.mp Y_ortho,hi]

lemma prof_syn (s : Finset Harm) (z : Harm → ℝ → ℝ) (c : E3) (i : Harm) (hi : i ∈ s) :
    profile c (syn c s z) i = z i := by
  funext t; rw [profile,cyl_syn]; exact cf_wave _ _ i hi

lemma ip_neg_lap {u φ : E3 → ℝ} {g : Fin 3 → E3 → ℝ} (hu : RH axis u g) (hφ : φ ∈ test E3) :
    ip u (lap φ) = -gw g (grad3 φ) := by
  have h (j : Fin 3) := test_rh axis (dr_smooth hφ (axis j))
  unfold ip lap
  simp only [Finset.mul_sum]
  rw [integral_finsetSum,gw,← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun j _ => hu.ibp (h j) j
  · exact fun j _ => imul hu.1 ((h j).2.1 j)

lemma grad_pair (hf : f ∈ test E3) : ip f (op 0 f) = dirSum (grad3 f) := by
  have he : ip f (lap f) = -gw (grad3 f) (grad3 f) := ip_neg_lap (test_rh axis hf) hf
  have hh : ip f (op 0 f) = -ip f (lap f) := by simp [op,ip,integral_neg]
  rw [hh,he,neg_neg,gw,dirSum]
  exact Finset.sum_congr rfl fun j _ => (sqI_ip _).symm

lemma Lzero_t (i : Harm) {h : ℝ → ℝ} (hh : h ∈ test ℝ) : Lrad i 0 0 h ∈ test ℝ := by
  have he : Lrad i 0 0 h = (ν i.1)^2 • h - deriv (deriv h) := by
    funext t; simp [Lrad]; ring
  rw [he]; exact t_sub (t_smul _ hh) (t_d (t_d hh))

lemma Lzero_ip (i : Harm) {h : ℝ → ℝ} (hh : h ∈ test ℝ) :
    ip h (Lrad i 0 0 h) = sqI (deriv h) + (ν i.1)^2 * sqI h := by
  have hd := pair_d (t_mul hh.1 (t_d hh))
    (fun t => (t_has hh t).mul (t_has (t_d hh) t))
  have hh' := ((pair_sq (t_mem (t_d hh))).add
    ((pair_sq (t_mem hh)).scale ((ν i.1)^2))).sub hd
  rw [sub_zero] at hh'
  refine Eq.trans ?_ hh'.2
  unfold ip; congr 1; funext t
  unfold Lrad; ring

lemma grad_syn (R : Scale) (s : Finset Harm) (c : E3) (hz : ∀ i, z i ∈ test ℝ) :
    dirSum (grad3 (syn c s z)) ≤ 3*R.τ * CX R s z := by
  have hi := op_ip (syn_ann c s hz) s 0 0 hz (fun i => Lzero_t i (hz i))
  simp only [neg_zero,show powR c 0 = 1 from funext fun x => powR_zero c x,one_mul] at hi
  rw [← grad_pair (syn_ann c s hz).1,hi,CX,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i hi
  rw [prof_syn s z c i hi,Lzero_ip i (hz i)]
  exact (mode R i).X_plain (hz i)

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {z : Harm → ℝ → ℝ} {s : Finset Harm}

lemma ann_pow_integrable (hf : Ann c f) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun x => f x^n) := by
  refine (hf.1.1.continuous.pow n).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.intro (show IsCompact (tsupport f) from hf.1.2) fun x hx =>
    by rw [Pi.pow_apply,image_eq_zero_of_notMem_tsupport hx,zero_pow hn]

lemma syn_L6 (s : Finset Harm) (c : E3) (R : Scale) (hz : ∀ i, z i ∈ test ℝ) :
    ∫ x, syn c s z x ^ 6 ≤ L6C*CX R s z^3 := by
  rw [polar (ann_pow_integrable (n := 6) (syn_ann c s hz) (by decide)) c]
  refine le_trans (le_of_eq ?_) (packet_L6 R s hz)
  congr 1; funext t
  rw [← integral_const_mul]
  congr 1; funext p
  rw [syn_ray,mul_pow,← mul_assoc,← Real.exp_nat_mul,← exp_add]
  norm_num
  <;> ring_nf
  <;> simp

lemma syn_sq (s : Finset Harm) (c : E3) (hz : ∀ i, z i ∈ test ℝ) (d : ℝ) :
    sqI (powR c d * syn c s z) =
      ∫ t, exp ((2+2*d)*t)*(∑ i ∈ s, z i t ^ 2) := by
  rw [sqI,polar (ann_mem ((syn_ann c s hz).pow d)).integrable_sq c]
  congr 1; funext t
  rw [← wave_sq s (fun i => z i t),← integral_const_mul,← integral_const_mul]
  congr 1; funext p
  rw [Pi.mul_apply,powR_pt,syn_ray,packet,← mul_assoc (exp _),mul_pow,← mul_assoc,
    ← exp_add,← exp_nat_mul,← exp_add]
  congr 2
  push_cast
  <;> ring

lemma syn_mass (s : Finset Harm) (c : E3) (hz : ∀ i, z i ∈ test ℝ) :
    sqI (powR c (-1)*syn c s z) = ∑ i ∈ s, sqI (z i) := by
  rw [syn_sq s c hz]
  simp only [show 2+2*(-1:ℝ) = 0 by norm_num,zero_mul,exp_zero,one_mul]
  exact integral_finsetSum _ fun i _ => (t_mem (hz i)).integrable_sq

lemma syn_mass_le (s : Finset Harm) (c : E3) (R : Scale) (hz : ∀ i, z i ∈ test ℝ) :
    R.τ * sqI (powR c (-1)*syn c s z) ≤ CX R s z := by
  rw [syn_mass s c hz,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mode R i).X_mass (hz i)

lemma syn_control (s : Finset Harm) (c : E3) (R : Scale) (hz : ∀ i, z i ∈ test ℝ) :
    R.τ^2*sqI (powR c (-1)*syn c s z) + R.a*sqI (syn c s z) ≤ 4*R.τ*CX R s z := by
  have hh := syn_sq s c hz 0
  simp only [show powR c 0 = 1 from funext fun y => powR_zero c y,one_mul,mul_zero,add_zero] at hh
  have ht : R.a*sqI (syn c s z) = ∑ i ∈ s, (∫ t, R.rad t*z i t^2) := by
    rw [hh,← integral_const_mul]
    simp only [Finset.mul_sum,Scale.rad,← mul_assoc]
    refine integral_finsetSum _ ?_
    intro i _
    have hi := t_int (t_mul (h := R.rad) (by unfold Scale.rad; fun_prop) (t_mul (hz i).1 (hz i)))
    simp only [sq]; exact hi
  rw [ht,syn_mass s c hz,CX,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (mode R i).X_ctrl (hz i)

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {z : Harm → ℝ → ℝ} {s : Finset Harm}

def ang2 (c : E3) (f : E3 → ℝ) (t : ℝ) :=
  exp (3*t) * ∫ p, f (pt c t p)^2 ∂sphereMeasure

lemma ang2_int (hf : Ann c f) : Integrable (ang2 c f) := by
  obtain ⟨a,b,hh⟩ := hf.band
  have hi : HasCompactSupport (ang2 c f) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) ?_
    intro t ht
    have he (p : S2) : f (pt c t p) = 0 := by
      by_contra h
      apply ht; simpa only [mem_Icc,logR_pt] using hh _ h
    simp [ang2,he]
  apply Continuous.integrable_of_hasCompactSupport _ hi
  have hj := continuous_parametric_integral_of_continuous (μ := sphereMeasure)
    (f := fun t p => f (pt c t p)^2)
    (by unfold Function.uncurry pt; have h := hf.1.1.continuous; fun_prop) isCompact_univ
  simp only [setIntegral_univ] at hj
  exact (by fun_prop : Continuous (fun t : ℝ => exp (3*t))).mul hj

def recn (c : E3) (f : E3 → ℝ) (n : ℕ) := syn c (band n) (profile c f)
lemma recn_ann (hf : Ann c f) (n : ℕ) : Ann c (recn c f n) :=
  syn_ann _ _ (profile_test hf)

lemma recn_error (hf : Ann c f) (n : ℕ) : Ann c (recn c f n - f) := by
  rw [sub_eq_add_neg]
  exact (recn_ann hf _).add ⟨⟨hf.1.1.neg,hf.1.2.neg⟩,by
    filter_upwards [hf.2] with x hx; simp [hx]⟩

lemma ang2_cyl (c : E3) (f : E3 → ℝ) (t : ℝ) :
    ang2 c f t = exp (2*t) * ∫ p, cyl c f t p^2 ∂sphereMeasure := by
  rw [ang2,← integral_const_mul,← integral_const_mul]
  congr 1; funext p
  rw [cyl,mul_pow,← mul_assoc,← exp_nat_mul,← exp_add]
  push_cast; ring_nf

lemma ang2_err (c : E3) (f : E3 → ℝ) (n : ℕ) (t : ℝ) :
    ang2 c (recn c f n - f) t = exp (2*t) *
      ∫ p, (wave (band n) (cf (cyl c f t)) p - cyl c f t p)^2 ∂sphereMeasure := by
  have he : cyl c (recn c f n - f) t = fun p =>
      wave (band n) (cf (cyl c f t)) p - cyl c f t p := by
    funext p
    rw [show cyl c (recn c f n-f) t p = cyl c (recn c f n) t p - cyl c f t p by
      simp [cyl,mul_sub],recn,cyl_syn]; rfl
  rw [ang2_cyl,he]

lemma recn_l2 (hf : Ann c f) :
    Tendsto (fun n => sqI (recn c f n-f)) atTop (𝓝 0) := by
  have hi (n : ℕ) : sqI (recn c f n-f) = ∫ t, ang2 c (recn c f n-f) t :=
    polar (ann_mem (recn_error hf n)).integrable_sq c
  simp_rw [hi]
  have hh (t : ℝ) := cyl_cont c hf.1.1.continuous t
  have ht : Tendsto (fun n => ∫ t, ang2 c (recn c f n-f) t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (ang2 c f)
      (fun n => (ang2_int (recn_error hf n)).1) (ang2_int hf) ?_ ?_
    · intro n; filter_upwards with t
      have hp : 0 ≤ ang2 c (recn c f n-f) t :=
        mul_nonneg (exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)
      rw [Real.norm_eq_abs,abs_of_nonneg hp,ang2_err,ang2_cyl,wave_error (hh t)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (exp_pos _).le
    · filter_upwards with t
      simp only [ang2_err]
      simpa using (wave_error_zero (hh t)).const_mul (exp (2*t))
  simpa using ht

lemma recn_ae (hf : Ann c f) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x, Tendsto (fun n => recn c f (k n) x) atTop (𝓝 (f x)) := by
  obtain ⟨k,hk,he⟩ := ae_subseq_zero (F := fun n x => (recn c f n x-f x)^2)
    (fun n => (ann_mem (recn_error hf n)).integrable_sq) (fun _ _ => sq_nonneg _) (recn_l2 hf)
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with x hx
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Real.dist_eq,sqrt_zero] using hx.sqrt

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory
open scoped Topology
noncomputable section
namespace LiebHK.Sph

open Real Filter Set
open scoped ContDiff
variable {c : E3} {f : E3 → ℝ}

variable {z : Harm → ℝ → ℝ} {s : Finset Harm}

variable {R : Scale} {u φ : E3 → ℝ} {A : ℝ}

def dual (c : E3) (R : Scale) (u : E3 → ℝ) (A : ℝ) :=
  ∀ (s : Finset Harm) (z : Harm → ℝ → ℝ), (∀ i, z i ∈ test ℝ) →
    ip u (op R.a (powR c (-R.τ) * syn c s z)) ^ 2 ≤ A * CX R s z

def amp : ℝ := 100000000^2
lemma amp_pos : 0 < amp := by unfold amp; positivity

lemma dual_X (hf : Ann c f) (hA : 0 ≤ A) (hu : dual c R (powR c R.τ*f) A) (s : Finset Harm) :
    CX R s (profile c f) ≤ amp*A := by
  choose z hz he using fun i => (mode R i).witness (profile_test hf i)
  have hi := hu s z hz
  rw [op_ip hf s R.τ R.a hz (fun i => (mode R i).l_t (hz i))] at hi
  let b := ∑ i ∈ s, ip (profile c f i) (Lrad i R.τ R.a (z i))
  have hl : CX R s (profile c f) + CX R s z ≤ 100000000*b := by
    unfold b CX; rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => he i
  have hx := CX_nn R s (profile c f)
  have hy := CX_nn R s z
  have hj := pow_le_pow_left₀ (add_nonneg hx hy) hl 2
  have hh : b^2 ≤ A*CX R s z := hi
  unfold amp
  by_cases ho : CX R s z = 0
  · have hb : b = 0 := by
      rw [ho,mul_zero] at hh; exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    linarith only [hl,hb,ho,hA]
  have hm := lt_of_le_of_ne hy (Ne.symm ho)
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hj,hh,sq_nonneg (CX R s (profile c f)),sq_nonneg (CX R s z),
    mul_nonneg hx hy]

def budget (c : E3) (R : Scale) (f : E3 → ℝ) :=
  R.τ^2*sqI (powR c (-1)*f) + R.a * sqI f
def contract (c : E3) (R : Scale) (f : E3 → ℝ) (A : ℝ) :=
  budget c R f ≤ 4*R.τ*A ∧ (∫ x, f x^6) ≤ L6C*A^3

lemma budget_pair (hf : MemLp f 2) (hi : MemLp (powR c (-1)*f) 2) (R : Scale) :
    IntegralPair (fun x => R.τ^2*((powR c (-1)*f) x)^2 + R.a*f x^2) (budget c R f) :=
  ((pair_sq hi).scale _).add ((pair_sq hf).scale _)

lemma contract_limit {F : ℕ → E3 → ℝ} {B : ℕ → ℝ} (hi : ∀ n, Ann c (F n))
    (hf : MemLp f 2) (hj : MemLp (powR c (-1)*f) 2)
    (h : ∀ n, contract c R (F n) (B n)) (he : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (ht : Tendsto B atTop (𝓝 A)) : contract c R f A := by
  have hb (n : ℕ) := budget_pair (ann_mem (hi n)) (ann_mem ((hi n).pow (-1))) R
  constructor
  · rw [← (budget_pair hf hj R).2]
    refine (int_limit_le (f := fun n x => R.τ^2*((powR c (-1)*F n) x)^2 + R.a*F n x^2)
      (fun n => (hb n).1) ?_ (fun n => (hb n).2.le.trans (h n).1) ?_ (ht.const_mul (4*R.τ))).2
    · intro n; filter_upwards with x
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg R.pos (sq_nonneg _))
    · filter_upwards [he] with x hx
      exact (((hx.const_mul _).pow 2).const_mul _).add ((hx.pow 2).const_mul _)
  · exact (int_limit_le (f := fun n x => F n x^6)
      (fun n => ann_pow_integrable (hi n) (by decide))
      (fun n => Eventually.of_forall fun x => by dsimp; positivity)
      (fun n => (h n).2) (he.mono fun x hx => hx.pow 6)
      ((ht.pow 3).const_mul L6C)).2

lemma dual_smooth (hf : Ann c f) (hA : 0 ≤ A) (hu : dual c R (powR c R.τ*f) A) :
    contract c R f (amp*A) := by
  obtain ⟨k,_,he⟩ := recn_ae hf
  refine contract_limit (F := fun n => recn c f (k n)) (fun _ => recn_ann hf _)
    (ann_mem hf) (ann_mem (hf.pow (-1))) ?_ he tendsto_const_nhds
  intro n
  have hh := dual_X hf hA hu (band (k n))
  have ht := R.big
  have hp := L6C_pos
  exact ⟨(syn_control _ _ _ (profile_test hf)).trans (by gcongr),
    (syn_L6 _ _ _ (profile_test hf)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (CX_nn _ _ _) hh 3) hp.le)⟩

end LiebHK.Sph
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

variable {A I : Type} [MeasureSpace A] {f q u v : A → ℝ} {p : A → ℝ} {c : ℝ}
lemma ip_add (hf : MemLp f 2) (hu : MemLp u 2) (hv : MemLp v 2) :
    ip (u+v) f = ip u f + ip v f := by
  simp only [ip,Pi.add_apply,add_mul]
  rw [integral_add (imul hu hf) (imul hv hf)]
lemma ip_sub (hf : MemLp f 2) (hu : MemLp u 2) (hv : MemLp v 2) :
    ip (u-v) f = ip u f - ip v f := by
  simp only [ip,Pi.sub_apply,sub_mul]
  rw [integral_sub (imul hu hf) (imul hv hf)]
lemma ip_smul (c : ℝ) (u v : A → ℝ) :
    ip (c • u) v = c * ip u v := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
lemma ip_sum {U : I → A → ℝ} {s : Finset I} (hf : MemLp f 2)
    (hu : ∀ i ∈ s, MemLp (U i) 2) :
    ip (∑ i ∈ s, U i) f = ∑ i ∈ s, ip (U i) f := by
  unfold ip
  simp only [Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum s fun i hi => imul (hu i hi) hf
lemma ip_shift (p u v : A → ℝ) : ip (p*u) v = ip u (p*v) := by
  unfold ip; congr 1; funext x; simp only [Pi.mul_apply]; ring
lemma ip_shift' (p u v : A → ℝ) : ip u (p*v) = ip (p*u) v := (ip_shift _ _ _).symm

lemma sqI_smul (c : ℝ) (u : A → ℝ) : sqI (c • u) = c^2*sqI u := by
  simp only [sqI,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]
lemma sqI_add (hu : MemLp u 2) (hv : MemLp v 2) :
    sqI (u+v) ≤ 2*(sqI u+sqI v) := by
  rw [sqI,sqI,sqI,← integral_add hu.integrable_sq hv.integrable_sq,← integral_const_mul]
  apply integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.add hv.integrable_sq).const_mul _)
  intro x; simp only [Pi.add_apply]; linarith only [sq_nonneg (u x-v x)]

lemma sqI_bounded (hu : MemLp u 2) {K : ℝ} (h : ∀ᵐ x, p x^2 ≤ K) :
    sqI (p*u) ≤ K*sqI u := by
  rw [sqI,sqI,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hu.integrable_sq.const_mul K) ?_
  filter_upwards [h] with x hx
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

lemma sum_3_sq (a : Fin 3 → ℝ) : (∑ i, a i)^2 ≤ 3 * ∑ i, a i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) a

lemma term_dir [Fintype I] (g : I → A → ℝ) (i : I) : sqI (g i) ≤ dirSum g :=
  Finset.single_le_sum (f := fun j => sqI (g j)) (fun j _ => sqI_nonneg _) (Finset.mem_univ i)

lemma sqadd {x y : ℝ} : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
lemma sqsub {x y : ℝ} : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x+y)]

lemma gw_cs {g k : Fin 3 → A → ℝ} (hg : ∀ i, MemLp (g i) 2) (hk : ∀ i, MemLp (k i) 2) :
    gw g k ^2 ≤ 3*(dirSum g * dirSum k) := by
  refine (sum_3_sq _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [dirSum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (cs_ip (hg i) (hk i)).trans (mul_le_mul_of_nonneg_left (term_dir k i) (sqI_nonneg _))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}

lemma comm_one (hu : RH axis u g) (hφ : φ ∈ test E3) (hη : η ∈ test E3) (j : Fin 3) :
    ip (prodG axis φ u g j) (grad3 η j) =
      ip (g j) (grad3 (φ*η) j) - ip (dr (axis j) (grad3 φ j)*u) η -
        2*ip (grad3 φ j*g j) η := by
  have ht := test_multi axis hφ
  have hk := dr_smooth hφ (axis j)
  have hg := test_multi axis hk
  have he := test_multi axis hη
  have hj := mmul (ht.2.2 j) hu.1
  have hd := (test_rh axis hη).2.1 j
  have hi := (test_rh axis hη).1
  have h1 : grad3 (φ*η) j = φ*grad3 η j + grad3 φ j*η := by
    funext x
    rw [grad3,dr_product ht.1 he.1]
    simp only [Pi.add_apply,Pi.mul_apply,grad3,mul_comm (η x)]
  have h2 : grad3 (grad3 φ j*η) j = grad3 φ j*grad3 η j + dr (axis j) (grad3 φ j)*η := by
    funext x
    erw [grad3,dr_product hg.1 he.1]
    simp only [Pi.add_apply,Pi.mul_apply,grad3,mul_comm (η x)]
  have hi' : ip u (grad3 (grad3 φ j*η) j) = -ip (g j) (grad3 φ j*η) :=
    hu.ibp (test_rh axis ⟨hk.1.mul hη.1,hk.2.mul_right⟩) j
  erw [h2,ip_sym u,ip_add hu.1 (mmul (ht.2.2 j) hd) (mmul (hg.2.2 j) hi),
    ip_sym _ u,ip_sym _ u] at hi'
  have h3 : prodG axis φ u g j = φ*g j + grad3 φ j*u := rfl
  erw [h3,ip_add hd (mmul ht.2.1 (hu.2.1 j)) hj,h1,ip_sym (g j),
    ip_add (hu.2.1 j) (mmul ht.2.1 hd) (mmul (ht.2.2 j) hi),
    ip_sym _ (g j),ip_sym _ (g j),ip_shift,ip_shift,ip_shift,ip_shift]
  simp only [grad3] at hi' ⊢
  linarith only [hi']

lemma comm_ip (hu : RH axis u g) (hφ : Ann c φ) (hη : Ann c η) (a : ℝ) :
    ip (φ*u) (op a η) = gw g (grad3 (φ*η)) + a*ip u (φ*η)
      - ip (lap φ*u) η - 2*(∑ i, ip (grad3 φ i*g i) η) := by
  have he := hu.mult (test_multi axis hφ.1)
  have hl := ip_neg_lap he hη.1
  have hop : op a η = a • η - lap η := by funext x; simp [op,sub_eq_add_neg,add_comm]
  rw [hop,ip_sym,ip_sub he.1 ((ann_mem hη).const_smul a) (ann_mem hη.lap),
    ip_smul,ip_sym η,ip_sym (lap η),hl,ip_shift]
  have hsum : lap φ*u = ∑ i, dr (axis i) (grad3 φ i)*u := by
    funext x; simp only [Finset.sum_apply,Pi.mul_apply,lap,Finset.sum_mul]
  have hi (i : Fin 3) : MemLp (dr (axis i) (grad3 φ i)*u) 2 :=
    mmul (test_multi axis ((hφ.dr (axis i)).dr (axis i)).1).2.1 hu.1
  rw [hsum,ip_sum (ann_mem hη) (fun i _ => hi i)]
  simp only [gw,comm_one hu hφ.1 hη.1,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

def weight (c : E3) (T : ℝ) (φ : E3 → ℝ) := powR c (1-T)*φ
def testL (c : E3) (R : Scale) (s : Finset Harm) (z : Harm → ℝ → ℝ) :=
  powR c (-R.τ)*syn c s z

lemma testL_ann (c : E3) (R : Scale) (s : Finset Harm) (hz : ∀ i, z i ∈ test ℝ) :
    Ann c (testL c R s z) := (syn_ann c s hz).pow _

lemma weight_mem (hφ : Ann c φ) (T : ℝ) (hu : MemLp u 2) :
    MemLp (weight c T φ * u) 2 :=
  mmul (test_multi axis (hφ.pow (1-T)).1).2.1 hu

lemma wt_pair (c : E3) (R : Scale) (s : Finset Harm) (z : Harm → ℝ → ℝ) (u φ : E3 → ℝ) :
    ip (φ*u) (testL c R s z) =
      ip (weight c R.τ φ*u) (powR c (-1)*syn c s z) := by
  unfold ip
  congr 1; funext x
  have he : powR c (-R.τ) x = powR c (1-R.τ) x * powR c (-1) x := by
    rw [← powR_add,show 1-R.τ+ -1 = -R.τ by ring]
  simp only [testL,weight,Pi.mul_apply,he]; ring

lemma wt_cs (hφ : Ann c φ) (hu : MemLp u 2) (R : Scale) (s : Finset Harm)
    (hz : ∀ i, z i ∈ test ℝ) :
    R.τ * ip (φ*u) (testL c R s z) ^ 2 ≤ sqI (weight c R.τ φ*u) * CX R s z := by
  rw [wt_pair]
  refine (mul_le_mul_of_nonneg_left (cs_ip (weight_mem hφ _ hu)
    (ann_mem ((syn_ann c s hz).pow (-1)))) R.big.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (syn_mass_le _ _ _ hz) (sqI_nonneg _)

def loss (c : E3) (T : ℝ) (φ u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) :=
  sqI (weight c T (lap φ)*u) + ∑ i, sqI (weight c T (grad3 φ i)*g i)
def errorT (φ u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (η : E3 → ℝ) :=
  ip (lap φ*u) η + 2*(∑ i, ip (grad3 φ i*g i) η)
lemma loss_nn (c : E3) (T : ℝ) (φ u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) :
    0 ≤ loss c T φ u g :=
  add_nonneg (sqI_nonneg _) (Finset.sum_nonneg fun _ _ => sqI_nonneg _)

lemma error_cs (hφ : Ann c φ) (hu : RH axis u g) (R : Scale)
    (s : Finset Harm) (hz : ∀ i, z i ∈ test ℝ) :
    R.τ * errorT φ u g (testL c R s z)^2 ≤ 24 * loss c R.τ φ u g * CX R s z := by
  let η := testL c R s z
  have h1 := wt_cs hφ.lap hu.1 R s hz
  have h2 : R.τ * (∑ i, ip (grad3 φ i*g i) η)^2 ≤
      3*(∑ i, sqI (weight c R.τ (grad3 φ i)*g i))*CX R s z := by
    refine (mul_le_mul_of_nonneg_left (sum_3_sq _) R.big.le).trans ?_
    rw [mul_left_comm,Finset.mul_sum,mul_assoc,Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      wt_cs (hφ.dr (axis i)) (hu.2.1 i) R s hz) (by norm_num)
  unfold errorT loss
  refine (mul_le_mul_of_nonneg_left sqadd R.big.le).trans ?_
  dsimp only [η] at *
  linarith only [h1,h2,mul_nonneg (sqI_nonneg (weight c R.τ (lap φ)*u)) (CX_nn R s z)]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

def en (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) := sqI u + dirSum g
lemma en_nn (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) : 0 ≤ en u g :=
  add_nonneg (sqI_nonneg _) (dirSum_nonneg _)

lemma fixed_mult (hφ : Ann c φ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u : E3 → ℝ}, MemLp u 2 → sqI (φ*u) ≤ C * sqI u := by
  obtain ⟨K,_,hk⟩ := test_bound hφ.1
  exact ⟨K^2,sq_nonneg _,fun hu => sqI_bounded hu (Eventually.of_forall
    (fun x => sq_le_sq.mpr ((hk x).trans (le_abs_self _))))⟩

lemma loss_bound (hφ : Ann c φ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E3 → ℝ} {g : Fin 3 → E3 → ℝ},
      RH axis u g → loss c T φ u g ≤ C*en u g := by
  obtain ⟨C,hc,he⟩ := fixed_mult (hφ.lap.pow (1-T))
  choose D hd hf using fun j => fixed_mult ((hφ.dr (axis j)).pow (1-T))
  let d := ∑ j, D j
  have hn : 0 ≤ d := Finset.sum_nonneg (fun i _ => hd i)
  refine ⟨C+d,add_nonneg hc hn,?_⟩
  intro u g hu
  rw [loss,add_mul]
  have hm : dirSum g ≤ en u g := le_add_of_nonneg_left (sqI_nonneg _)
  refine add_le_add ((he hu.1).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (dirSum_nonneg _)) hc)) ?_
  unfold d
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (hf j (hu.2.1 j)).trans
    (mul_le_mul_of_nonneg_left ((term_dir g j).trans hm) (hd j))

lemma grad_mult (hφ : Ann c φ) (R : Scale) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset Harm) (z : Harm → ℝ → ℝ), (∀ i, z i ∈ test ℝ) →
      dirSum (grad3 (φ * testL c R s z)) ≤ C * CX R s z := by
  let P := powR c (-R.τ)*φ
  have hp : Ann c P := hφ.pow _
  obtain ⟨K,hk,hk'⟩ := fixed_mult hp
  choose D hd hf using fun j => fixed_mult ((hp.dr (axis j)).pow 1)
  have ht := R.big
  have hn : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hd j
  refine ⟨2*(K*(3*R.τ)+∑ j, D j),by positivity,fun s z hz => ?_⟩
  let ψ := syn c s z
  have hψ : Ann c ψ := syn_ann c s hz
  have h1 : sqI (powR c (-1)*ψ) ≤ CX R s z :=
    (le_mul_of_one_le_left (sqI_nonneg _) R.one).trans (syn_mass_le _ _ _ hz)
  have h2 : dirSum (grad3 ψ) ≤ 3*R.τ*CX R s z := grad_syn R _ _ hz
  have hm : φ * testL c R s z = P * ψ := by unfold testL P ψ; ring
  rw [hm,mul_assoc (2:ℝ),add_mul,mul_assoc K]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h2 hk) le_rfl) (by norm_num : (0:ℝ) ≤ 2))
  unfold dirSum
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hp1 := test_multi axis hp.1
  have he : grad3 (P*ψ) i = P*grad3 ψ i + dr (axis i) P*ψ := by
    funext x
    rw [grad3,dr_product hp1.1 (test_multi axis hψ.1).1]
    simp [grad3,mul_comm (ψ x)]
  have hu := ann_mem (hψ.dr (axis i))
  rw [he]
  refine (sqI_add (mmul hp1.2.1 hu) (mmul (hp1.2.2 i) (ann_mem hψ))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hk' hu) ?_) (by norm_num))
  have h3 : dr (axis i) P*ψ = (powR c 1 * dr (axis i) P)*(powR c (-1)*ψ) := by
    funext x
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm,← powR_add,add_neg_cancel,powR_zero,one_mul]
  rw [h3]
  exact (hf i (ann_mem (hψ.pow (-1)))).trans (mul_le_mul_of_nonneg_left h1 (hd i))

lemma dual_en (hφ : Ann c φ) (R : Scale) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {v : E3 → ℝ} {j : Fin 3 → E3 → ℝ}, RH axis v j →
      Sph.dual c R (φ*v) (K*en v j) := by
  obtain ⟨C,hc,hC⟩ := grad_mult hφ R
  obtain ⟨L,hl,hL⟩ := loss_bound hφ R.τ
  obtain ⟨M,hm,hM⟩ := fixed_mult (hφ.pow (1-R.τ))
  refine ⟨4*(3*C+R.a^2*M+24*L),by positivity,?_⟩
  intro v j hv s z hz
  let η := testL c R s z
  have hη : Ann c η := testL_ann c R s hz
  have hn := CX_nn R s z
  have hj := en_nn v j
  have ha : Ann c (φ*η) := hη.mul fun _ _ => hφ.1.1.contDiffAt
  have h1 : gw j (grad3 (φ*η))^2 ≤ 3*(en v j * (C*CX R s z)) :=
    (gw_cs hv.2.1 (test_rh axis ha.1).2.1).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_left (sqI_nonneg v)) (hC _ _ hz) (dirSum_nonneg _) hj) (by norm_num))
  have h2 : ip v (φ*η) ^ 2 ≤ M * en v j * CX R s z := by
    rw [ip_shift']
    refine (le_mul_of_one_le_left (sq_nonneg _) R.one).trans
      ((wt_cs hφ hv.1 R s hz).trans (mul_le_mul_of_nonneg_right ?_ hn))
    exact (hM hv.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dirSum_nonneg _)) hm)
  have h3 : errorT φ v j η ^ 2 ≤ 24 * (L*en v j) * CX R s z :=
    (le_mul_of_one_le_left (sq_nonneg _) R.one).trans ((error_cs hφ hv R s hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL hv) (by norm_num)) hn))
  have he : ip (φ*v) (op R.a η) =
      gw j (grad3 (φ*η)) + R.a * ip v (φ*η) - errorT φ v j η := by
    rw [comm_ip hv hφ hη]; unfold errorT; ring
  change ip (φ*v) (op R.a η) ^2 ≤ _
  rw [he]
  refine sqsub.trans ?_
  have hs := @sqadd (gw j (grad3 (φ*η))) (R.a * ip v (φ*η))
  linarith only [hs,h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg R.a),h3,sq_nonneg (errorT φ v j η)]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

lemma en_diff {v : E3 → ℝ} {j : Fin 3 → E3 → ℝ} (hv : RH axis v j) (hu : RH axis u g) :
    en (v-u) (j-g) = ‖jet v j - jet u g‖ ^ 2 := by
  have hh : jet (v-u) (j-g) = jet v j - jet u g := by
    have he := jet_add hv (hu.smul (-1)); rw [jet_smul hu] at he
    simpa only [neg_one_smul,← sub_eq_add_neg] using he
  rw [← hh]
  exact (H_sq_pack (hv.sub hu)).symm

lemma powR_cancel (c : E3) (t : ℝ) (u : E3 → ℝ) : powR c t * (powR c (-t)*u) = u := by
  funext x
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,← powR_add,add_neg_cancel,powR_zero,one_mul]

lemma dual_plus {w v : E3 → ℝ} {A B : ℝ} (hw : MemLp w 2) (hv : MemLp v 2)
    (hh : Sph.dual c R w A) (hd : Sph.dual c R (v-w) B) : Sph.dual c R v (2*(A+B)) := by
  intro s z hz
  have h := hd s z hz
  erw [ip_sub (ann_mem (op_ann R.a (testL_ann c R s hz))) hv hw] at h
  unfold testL at h
  have hi := hh s z hz
  have h0 := sq_nonneg (ip v (op R.a (testL c R s z)) - 2*ip w (op R.a (testL c R s z)))
  unfold testL at h0
  linarith only [h,hi,h0]

lemma dual_weak {A : ℝ} (hφ : Ann c φ) (hu : RH axis u g)
    (hA : 0 ≤ A) (h : Sph.dual c R (φ*u) A) :
    contract c R (powR c (-R.τ)*(φ*u)) (amp*(2*A)) := by
  obtain ⟨K,hk,hK⟩ := dual_en hφ R
  obtain ⟨v,hv,ht⟩ := hu.approx
  have hf (n : ℕ) := test_rh axis (hv n)
  obtain ⟨m,hm,he⟩ := ltwo_subseq (fun n => (hf n).1) hu.1
    (((PiLp.continuous_apply 2 (fun _ : Option (Fin 3) => LTwo E3) none).tendsto _).comp ht)
  let B := fun n => K * en (v (m n)-u) (grad3 (v (m n))-g)
  have hb : Tendsto B atTop (𝓝 0) := by
    have hh := ((((ht.comp hm.tendsto_atTop).sub_const (jet u g)).norm.pow 2).const_mul K)
    simp only [sub_self,norm_zero,zero_pow two_ne_zero,mul_zero] at hh
    refine hh.congr fun n => ?_
    have hr : RH axis (v (m n)) (grad3 (v (m n))) := hf _
    exact congrArg (K*·) (en_diff hr hu).symm
  let f := fun n => powR c (-R.τ)*(φ*v (m n))
  have ha (n : ℕ) : Ann c (f n) := by
    have hi := hφ.mul (ψ := v (m n)) (fun _ _ => (hv _).1.contDiffAt)
    rw [mul_comm] at hi
    exact hi.pow _
  have hw : MemLp (powR c (-R.τ)*(φ*u)) 2 := by
    rw [← mul_assoc]; exact mmul (test_multi axis (hφ.pow _).1).2.1 hu.1
  have hj : MemLp (powR c (-1)*(powR c (-R.τ)*(φ*u))) 2 := by
    rw [← mul_assoc _ φ u,← mul_assoc]
    exact mmul (test_multi axis ((hφ.pow _).pow _).1).2.1 hu.1
  refine contract_limit (B := fun n => amp*(2*(A+B n))) ha hw hj ?_ ?_ ?_
  · intro n
    have hi := test_multi axis hφ.1
    have hl : Sph.dual c R ((φ*v (m n))-(φ*u)) (B n) := by
      rw [← mul_sub]
      exact hK ((hf _).sub hu)
    have hh := dual_plus (mmul hi.2.1 hu.1) (mmul hi.2.1 (hf _).1) h hl
    have h0 : 0 ≤ B n := mul_nonneg hk (en_nn _ _)
    apply dual_smooth (ha n) (by positivity)
    unfold f
    rw [powR_cancel]; exact hh
  · filter_upwards [he] with x hx
    exact (hx.const_mul (φ x)).const_mul (powR c (-R.τ) x)
  · simpa using (((hb.const_add A).const_mul 2).const_mul amp)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

def cSix := L6C+1
lemma cSix_one : 1 ≤ cSix := le_add_of_nonneg_left L6C_pos.le
lemma cSix_pos : 0 < cSix := one_pos.trans_le cSix_one

lemma pn6_bound (hu : MemLp u 6) {A : ℝ} (ha : 0 ≤ A)
    (he : (∫ x, u x ^ 6) ≤ L6C*A^3) : pn 6 u ^ 2 ≤ cSix*A := by
  have hp := cSix_pos
  have hc : L6C ≤ cSix^3 := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ cSix_one (by decide : (3:ℕ) ≠ 0))
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg hp.le ha) (by decide : (3:ℕ) ≠ 0)).mp
  rw [pn_six hu,mul_pow]
  have h6 (x : E3) : ‖u x‖^6 = u x^6 := by rw [Real.norm_eq_abs,Even.pow_abs (by decide : Even 6)]
  simp_rw [h6]; exact he.trans (mul_le_mul_of_nonneg_right hc (by positivity))

lemma cut_six (hu : RH axis u g) (hφ : Ann c φ) (t : ℝ) :
    MemLp (powR c t*(φ*u)) 6 := by
  rw [← mul_assoc]
  exact (sobolev (hu.mult (test_multi axis (hφ.pow t).1))).1

lemma top_sq {A : Type} [MeasureSpace A] {b u : A → ℝ} (hb : MemLp b ⊤) (hu : MemLp u 2) :
    sqI (b*u) ≤ pn ⊤ b ^2*sqI u := by
  have he : pn 2 (b*u) ≤ pn ⊤ b * pn 2 u := pn_mul hb hu
  have hh := pow_le_pow_left₀ (pn_nonneg _) he 2
  rw [pn_two (mmul hb hu),mul_pow,pn_two hu] at hh
  exact hh

lemma pw_lieb {a : E3 → ℝ} (ha : MemLp a (3/2)) (hu : MemLp u 6) (hψ : MemLp ψ 6) :
    Integrable (fun x => a x*u x*ψ x) ∧
    |pw a u ψ| ≤ pn (3/2) a * (pn 6 u * pn 6 ψ) := by
  letI := holder6
  letI := holder3
  have hm : MemLp (fun x => u x*ψ x) 3 := hψ.mul' hu
  obtain ⟨hi,hb⟩ := bound_mul ha hm
  simp only [pw,mul_assoc]
  exact ⟨hi,abs_integral_le_integral_abs.trans
    (hb.trans (mul_le_mul_of_nonneg_left (pn_mul hu hψ) (pn_nonneg _)))⟩

lemma pw_scale {a : E3 → ℝ} (ha : MemLp a (3/2)) (hu : RH axis u g) (hφ : Ann c φ)
    (R : Scale) (s : Finset Harm) (hz : ∀ i, z i ∈ test ℝ) :
    pw a u (φ*testL c R s z) ^ 2 ≤ pn (3/2) a ^ 2 * cSix *
      pn 6 (powR c (-R.τ)*(φ*u)) ^ 2 * CX R s z := by
  let f := powR c (-R.τ)*(φ*u)
  let ψ := syn c s z
  have he : pw a u (φ*testL c R s z) = pw a f ψ := by
    unfold pw; congr 1; funext x; simp only [f,ψ,testL,Pi.mul_apply]; ring
  have hψ := (sobolev (test_rh axis (syn_ann c s hz).1)).1
  have hh := (pw_lieb ha (cut_six hu hφ (-R.τ)) hψ).2
  have hs := pn6_bound hψ (CX_nn R s z) (syn_L6 s c R hz)
  rw [he]
  refine (sq_le_sq.mpr (hh.trans (le_abs_self _))).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  ring

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

variable {a b : E3 → ℝ} {w : XSpace}

lemma Scalar.test_eq {d : ℝ} (h : Scalar p d F w) (hF : MemLp F 2)
    (hψ : ψ ∈ test E3) :
    gw (derF w) (grad3 ψ) + pw p (valF w) ψ + d*ip (valF w) ψ = ip F ψ := by
  have ht := test_rh axis hψ
  have he := h (pack ht)
  have hf := bil_pack p (hasH w) ht
  rw [pack_eta] at hf
  erw [hf,emb_ip,ip_ae (EventuallyEq.refl _ _) (val_pack ht),ip_lp,
    ip_ae (ltwo_ae hF) (val_pack ht)] at he
  exact he

lemma Scalar.with_cut {d : ℝ} (h : Scalar (a+b) d F w) (hF : MemLp F 2)
    (ha : MemLp a (3/2)) (hb : MemLp b ⊤) (hφ : Ann c φ) (hη : Ann c η) :
    ip (φ*valF w) (op d η) =
      ip (φ*F) η - ip (φ*(b*valF w)) η - pw a (valF w) (φ*η) -
      errorT φ (valF w) (derF w) η := by
  have hψ : Ann c (φ*η) := hη.mul (fun _ _ => hφ.1.1.contDiffAt)
  have he := h.test_eq hF hψ.1
  have hu := hasH w
  have hi := (pw_lieb ha (sobolev hu).1 (sobolev (test_rh axis hψ.1)).1).1
  have hh : pw (a+b) (valF w) (φ*η) =
      pw a (valF w) (φ*η) + ip (b*valF w) (φ*η) := by
    unfold pw ip
    simp only [Pi.add_apply,Pi.mul_apply,add_mul]
    exact integral_add hi (imul (mmul hb hu.1) (ann_mem hψ))
  rw [hh] at he
  rw [comm_ip hu hφ hη,ip_shift φ F,ip_shift φ (b*valF w),errorT]
  linarith only [he]

def bill3 (c : E3) (T : ℝ) (φ F u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) :=
  sqI (weight c T φ * F) + sqI (weight c T φ * u) + loss c T φ u g

lemma bill3_nn (c : E3) (T : ℝ) (φ F u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) :
    0 ≤ bill3 c T φ F u g :=
  add_nonneg (add_nonneg (sqI_nonneg _) (sqI_nonneg _)) (loss_nn _ _ _ _ _)

lemma bill3_le (c : E3) (T : ℝ) (φ F u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (D : ℝ) :
    sqI (weight c T φ * F) + D^2*sqI (weight c T φ * u) + 24*loss c T φ u g ≤
      (25+D^2) * bill3 c T φ F u g := by
  unfold bill3
  linarith only [sqI_nonneg (weight c T φ * F),sqI_nonneg (weight c T φ*u),loss_nn c T φ u g,
    mul_nonneg (sq_nonneg D) (loss_nn c T φ u g),mul_nonneg (sq_nonneg D) (sqI_nonneg (weight c T φ*F))]

lemma four_terms {X Y Z V : ℝ} :
    (X-Y-Z-V)^2 ≤ 4*(X^2+Y^2+V^2+Z^2) := by
  rw [show X-Y-Z-V = (X-Y)-(Z+V) by ring]
  linarith only [@sqsub (X-Y) (Z+V),@sqadd Z V,@sqsub X Y]

lemma Scalar.dual_calc (h : Scalar (a+b) R.a F w) (hF : MemLp F 2)
    (ha : MemLp a (3/2)) (hb : MemLp b ⊤) (hφ : Ann c φ) :
    Sph.dual c R (φ*valF w)
      (4*((25+pn ⊤ b ^ 2)*bill3 c R.τ φ F (valF w) (derF w)/R.τ +
        pn (3/2) a ^ 2*cSix*pn 6 (powR c (-R.τ)*(φ*valF w))^2)) := by
  intro s z hz
  let η := testL c R s z
  have ht : Ann c η := testL_ann _ _ _ hz
  have hu := hasH w
  have h1 := wt_cs hφ hF R s hz
  have h2 := wt_cs hφ (mmul hb hu.1) R s hz
  have h3 := error_cs hφ hu R s hz
  have h4 := pw_scale ha hu hφ R s hz
  have hn := CX_nn R s z
  have ht' := top_sq hb (weight_mem hφ R.τ hu.1)
  rw [mul_left_comm b] at ht'
  have hi := mul_le_mul_of_nonneg_right ht' hn
  have he := mul_le_mul_of_nonneg_right (bill3_le c R.τ φ F (valF w) (derF w) (pn ⊤ b)) hn
  change ip (φ*valF w) (op R.a η) ^2 ≤ _
  rw [h.with_cut hF ha hb hφ ht,mul_assoc (4:ℝ),add_mul]
  refine four_terms.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ h4) (by norm_num))
  rw [div_mul_eq_mul_div,le_div_iff₀ R.big]
  unfold η
  linarith only [h1,h2,h3,hi,he]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Sph
variable {u F φ η ψ p : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {c : E3}
  {R : Scale} {z : Harm → ℝ → ℝ} {s : Finset Harm}

lemma scale_absorb {T D A z b : ℝ} (ht : 0 < T) (hd : 0 ≤ D) (hz : 0 ≤ z)
    (hs : 16*amp*cSix^2*b^2 ≤ 1)
    (hA : A = 4*(D/T + b^2*cSix*z))
    (hb : z ≤ cSix*(amp*(2*A))) : 4*T*(amp*(2*A)) ≤ 64*amp*D := by
  have ha := amp_pos
  have hc := cSix_pos
  have h0 : 0 ≤ A := hA.symm ▸ (by positivity : 0 ≤ 4*(D/T + b^2*cSix*z))
  have h1 : A ≤ 8*(D/T) := by
    linarith only [hA,mul_le_mul_of_nonneg_right hs h0,
      mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg b) hc.le)]
  rw [← mul_div_assoc,le_div_iff₀ ht] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 ha.le]

lemma small_lieb (hp : LiebClass p) :
    ∃ a b : E3 → ℝ, p = a+b ∧ MemLp a (3/2) ∧ MemLp b ⊤ ∧
      16*amp*cSix^2*pn (3/2) a^2 ≤ 1 := by
  have h1 := amp_pos
  have h2 := cSix_pos
  let D := 16*amp*cSix^2
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨a,b,he,ha,hb,hh⟩ := pot_split hp (show 0 < min 1 (1/D) by positivity)
  refine ⟨a,b,he,ha,hb,?_⟩
  have hl := (le_min_iff.mp hh).1
  have hs := (le_div_iff₀ hd).mp (le_min_iff.mp hh).2
  change D * _ ≤ _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sq_le (pn_nonneg _) hl) hd.le).trans hs

def Carle (p : E3 → ℝ) (K : ℝ) :=
  ∀ (R : Scale) {F : E3 → ℝ} {w : XSpace}, Scalar p R.a F w → MemLp F 2 →
    ∀ {c : E3} {φ : E3 → ℝ}, Ann c φ →
      R.τ^2 * sqI ((powR c (-1-R.τ)*φ)*valF w) +
        R.a * sqI ((powR c (-R.τ)*φ)*valF w) ≤ K * bill3 c R.τ φ F (valF w) (derF w)

lemma mul_powR (c : E3) (t d : ℝ) (φ u : E3 → ℝ) :
    powR c t * (powR c d*(φ*u)) = (powR c (t+d)*φ)*u := by
  funext x; simp only [Pi.mul_apply,powR_add]; ring

lemma close_db {z d S T b B : ℝ} (hs : 16*amp*cSix^2*b^2 ≤ 1) (ht : 0 < T) (hB : 0 < B)
    (hS : 0 ≤ S) (hz : 0 ≤ z)
    (hb : z ≤ cSix*(amp*(2*(4*(B*S/T + b^2*cSix*z)))))
    (hl : d ≤ 4*T*(amp*(2*(4*(B*S/T + b^2*cSix*z))))) : d ≤ (1+64*amp*B)*S := by
  have h0 := scale_absorb (b := b) (T := T) (D := B*S) (A := 4*(B*S/T + b^2*cSix*z)) (z := z)
    ht (mul_nonneg hB.le hS) hz hs rfl hb
  exact hl.trans (h0.trans (by linarith only [hS]))

theorem carleman (hp : LiebClass p) : ∃ K : ℝ, 1 ≤ K ∧ Carle p K := by
  obtain ⟨a,b,rfl,ha,hb,hs⟩ := small_lieb hp
  let B := 25+pn ⊤ b^2
  have hB : 0 < B := by unfold B; positivity
  have ha' := amp_pos
  have hc := cSix_pos
  refine ⟨1+64*amp*B,le_add_of_nonneg_right (by positivity),?_⟩
  intro R F w hw hF c φ hφ
  let u := valF w
  let S := bill3 c R.τ φ F u (derF w)
  let f := powR c (-R.τ)*(φ*u)
  let A := 4*(B*S/R.τ + pn (3/2) a^2*cSix*pn 6 f^2)
  have hS : 0 ≤ S := bill3_nn _ _ _ _ _ _
  have ht := R.big
  have hA : 0 ≤ A := by unfold A; positivity
  have hq := dual_weak hφ (hasH w) hA (hw.dual_calc hF ha hb hφ)
  have hz := pn6_bound (cut_six (hasH w) hφ (-R.τ)) (show 0 ≤ amp*(2*A) by positivity) hq.2
  have hl := hq.1
  rw [budget,mul_powR,← mul_assoc (powR c (-R.τ))] at hl
  rw [sub_eq_add_neg (-1:ℝ)]
  dsimp only [A,f,u] at hz hl
  exact close_db (T := R.τ) (S := S) (B := B) (b := pn (3/2) a volume)
    (z := (pn 6 (powR c (-R.τ)*(φ*valF w)) volume)^2) hs ht hB hS
    (sq_nonneg _) hz hl

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
open scoped RealInnerProductSpace
variable {m : ℕ} {F : RF (n+1)} {b : Frame q m} {w : Fin m → XSpace}

def combo (b : Frame q m) (d : Fin m → ℝ) : YSpace n := ∑ i, d i • b.y i

lemma combo_sq (b : Frame q m) (d : Fin m → ℝ) :
    sqI (valF (combo b d)) = ∑ i, d i^2 := by
  rw [sqI_ip,← emb_ip,combo,map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i]
  · simp only [map_smul,real_inner_smul_left,real_inner_smul_right,b.eip,if_true,mul_one,sq]
  · intro j _ hji
    simp [real_inner_smul_left,real_inner_smul_right,b.eip,Ne.symm hji]
  · simp

lemma combo_bil (hq : Strong (axes n) q) (b : Frame q m) (d : Fin m → ℝ) :
    bil q (combo b d) (combo b d) = ∑ i, b.a i * d i^2 := by
  rw [combo,bil_sum hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hq.clm_eq,map_sum,Finset.sum_eq_single i]
  · simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hq.clm_eq,b.eig,if_true]
    ring
  · intro j _ hji
    simp [hq.clm_eq,b.eig,Ne.symm hji]
  · simp

lemma sqI_sub {A : Type} [MeasureSpace A] {u v : A → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    sqI (u-v) ≤ 2*(sqI u + sqI v) := by
  unfold sqI
  rw [← integral_add hu.integrable_sq hv.integrable_sq,← integral_const_mul]
  exact integral_mono (hu.sub hv).integrable_sq
    ((hu.integrable_sq.add hv.integrable_sq).const_mul _) (fun _ => sqsub)

def srcK (n : ℕ) (e : ℝ) := 2*(1+2*e^2+32*(n:ℝ))

lemma srcK_ge (n : ℕ) (e : ℝ) : 1 ≤ srcK n e := by
  unfold srcK
  linarith [sq_nonneg e, Nat.cast_nonneg (α := ℝ) n]

def localSrc (e : ℝ) (x : E3) (v : RF n) : RF n :=
  e • v - fun Y => coul x Y * v Y

lemma local_cost (hq : Strong (axes n) q) (e : ℝ) (x : E3) (v : YSpace n) :
    sqI (valF v) + sqI (localSrc e x (valF v)) ≤ srcK n e * bil q v v := by
  obtain ⟨hi,hb⟩ := inter_sq (hasH v) x
  have h := sqI_sub ((hasH v).1.const_smul e) hi
  rw [sqI_smul] at h
  have ht : ‖v‖ ^ 2 ≤ 2*bil q v v := by linarith only [hq.lower v]
  have h₁ := (val_cost v).trans ht
  have h₂ := (der_cost v).trans ht
  unfold localSrc srcK
  linarith only [h,hb,h₁,mul_le_mul_of_nonneg_left h₁ (sq_nonneg e),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
open scoped RealInnerProductSpace
variable {m : ℕ} {F : RF (n+1)} {b : Frame q m} {w : Fin m → XSpace}

lemma der_sum (s : Finset (Fin m)) (w : Fin m → YSpace (n+1)) (a : Idx (n+1)) :
    derF (∑ i ∈ s, w i) a =ᵐ[volume] ∑ i ∈ s, derF (w i) a := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (der_add _ _ _).trans (EventuallyEq.rfl.add ih)

def InFrame (b : Frame q m) (f : Fin m → E3 → ℝ) (u : RF (n+1)) :=
  ∀ᵐ x, yF u x =ᵐ[volume] valF (combo b (fun i => f i x))

lemma in_frame {f : Fin m → E3 → ℝ} {U : Fin m → RF (n+1)}
    (hs : u =ᵐ[volume] ∑ i, U i) (ht : ∀ i, U i =ᵐ[volume] tensorF (f i) (valF (b.y i))) :
    InFrame b f u := by
  have he : ∀ᵐ X, ∀ i, U i X = tensorF (f i) (valF (b.y i)) X := ae_all_iff.mpr ht
  filter_upwards [ae_yF hs,ae_yF he] with x h h'
  have hsm : ∀ᵐ Y, ∀ i, valF (f i x • b.y i) Y = (f i x • valF (b.y i)) Y :=
    ae_all_iff.mpr fun i => val_smul _ _
  filter_upwards [h,h',hsm,val_sum Finset.univ (fun i => f i x • b.y i)] with Y hy hy' hy'' hm
  unfold yF combo
  rw [hy,hm]
  simp only [Finset.sum_apply,hy',hy'',tensor_ins,Pi.smul_apply,smul_eq_mul]

lemma frame_val (b : Frame q m) (w : Fin m → XSpace) :
    InFrame b (fun i => valF (w i)) (valF (expand b w)) :=
  in_frame (val_sum _ _) (fun i => val_ten (w i) (b.y i))

lemma frame_der (b : Frame q m) (w : Fin m → XSpace) (j : Fin 3) :
    InFrame b (fun i => derF (w i) j) (derF (expand b w) (ix n j)) :=
  in_frame (der_sum _ _ _) (fun i => der_ten (w i) (b.y i) (ix n j))

lemma InFrame.sq {f : Fin m → E3 → ℝ} (hi : InFrame b f u)
    (hu : MemLp u 2) (hf : ∀ i, MemLp (f i) 2) (ht : φ ∈ test E3) :
    sqI (xP n φ * u) = ∑ i, sqI (φ * f i) := by
  have hp := ρ_pair (mmul (xp_top ht n) hu)
  have h := IntegralPair.sum (fun i => pair_sq (mmul (test_multi axis ht).2.1 (hf i)))
  refine hp.2.symm.trans ((h.congr ?_).2)
  filter_upwards [hi] with x hx
  rw [ρ_mul,ρ,sqI_ae hx,combo_sq,Finset.mul_sum]
  simp only [Pi.mul_apply,mul_pow]

lemma src_y {v : RF n} {x : E3} (h : yF u x =ᵐ[volume] v) (e : ℝ) :
    yF (source e u) x =ᵐ[volume] localSrc e x v := by
  filter_upwards [h] with Y hy
  simp only [yF,source,inter_ins,localSrc,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [← hy]; rfl

lemma frame_src (hq : Strong (axes n) q) (e : ℝ) (b : Frame q m) (w : Fin m → XSpace)
    (ht : φ ∈ test E3) :
    sqI (xP n φ * valF (expand b w)) + sqI (xP n φ * source e (valF (expand b w))) ≤
      srcK n e * ∑ i, b.a i * sqI (φ * valF (w i)) := by
  have hp := hasH (expand b w)
  have h := IntegralPair.sum (fun i => (pair_sq
    (mmul (test_multi axis ht).2.1 (hasH (w i)).1)).scale (b.a i))
  have hφ := xp_top ht n
  refine ((ρ_pair (mmul hφ hp.1)).add (ρ_pair (mmul hφ (source_mem hp e)))).le
    (h.scale (srcK n e)) ?_
  filter_upwards [frame_val b w] with x hx
  rw [ρ_mul,ρ_mul,ρ,ρ,sqI_ae hx,sqI_ae (src_y hx e),← mul_add]
  refine (mul_le_mul_of_nonneg_left (local_cost hq e x _) (sq_nonneg _)).trans ?_
  rw [combo_bil hq,mul_left_comm,Finset.mul_sum _ _ (φ x ^ 2)]
  exact le_of_eq (congrArg _ (Finset.sum_congr rfl (fun i _ => by
    simp only [Pi.mul_apply,mul_pow]; ring)))

lemma frame_force (b : Frame q m) (hF : MemLp F 2) (ht : φ ∈ test E3) :
    ∑ i, sqI (φ * pc F (valF (b.y i))) ≤ sqI (xP n φ * F) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (b.bessel (mmul (xp_top ht n) hF))
  apply congrArg sqI
  funext x
  simp only [Pi.mul_apply,pc,cut_y,ip,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
open scoped RealInnerProductSpace
variable {m : ℕ} {F : RF (n+1)} {b : Frame q m} {w : Fin m → XSpace}

def wxSq (φ : E3 → ℝ) (u : RF (n+1)) := sqI (xP n φ * u)

def lost (c : E3) (t : ℝ) (φ : E3 → ℝ) (u : RF (n+1)) (g : RG (n+1)) :=
  wxSq (weight c t (lap φ)) u + ∑ j, wxSq (weight c t (grad3 φ j)) (g (ix n j))

def bill (c : E3) (t : ℝ) (φ : E3 → ℝ) (F u : RF (n+1)) (g : RG (n+1)) :=
  wxSq (weight c t φ) F + wxSq (weight c t φ) u + lost c t φ u g

lemma frame_v (b : Frame q m) (w : Fin m → XSpace) (ht : φ ∈ test E3) :
    wxSq φ (valF (expand b w)) = ∑ i, sqI (φ*valF (w i)) :=
  (frame_val b w).sq (hasH _).1 (fun i => (hasH (w i)).1) ht

lemma frame_g (b : Frame q m) (w : Fin m → XSpace) (j : Fin 3) (ht : φ ∈ test E3) :
    wxSq φ (derF (expand b w) (ix n j)) = ∑ i, sqI (φ*derF (w i) j) :=
  (frame_der b w j).sq ((hasH _).2.1 _) (fun i => (hasH (w i)).2.1 j) ht

lemma frame_loss (b : Frame q m) (w : Fin m → XSpace) (t : ℝ) (ht : Ann c φ) :
    ∑ i, loss c t φ (valF (w i)) (derF (w i)) =
      lost c t φ (valF (expand b w)) (derF (expand b w)) := by
  unfold loss lost weight
  rw [Finset.sum_add_distrib,frame_v b w (ht.lap.pow (1-t)).1,Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun j _ =>
    (frame_g b w j ((ht.dr (axis j)).pow (1-t)).1).symm)

lemma frame_bill (b : Frame q m) (w : Fin m → XSpace) (t : ℝ) (ht : Ann c φ)
    (hF : MemLp F 2) :
    ∑ i, bill3 c t φ (pc F (valF (b.y i))) (valF (w i)) (derF (w i)) ≤
      bill c t φ F (valF (expand b w)) (derF (expand b w)) := by
  unfold bill3 bill weight
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,frame_loss b w t ht,
    frame_v b w (ht.pow (1-t)).1]
  exact add_le_add_left (add_le_add_left (frame_force b hF (ht.pow (1-t)).1) _) _

lemma carle_sum {K : ℝ} (hk : 1 ≤ K) (hc : Carle p K)
    {T : ℕ} (hT : high ≤ T) (ht : Ann c φ) (hF : MemLp F 2) (hw : Modes p F b w) :
    wxSq (powR c (-1-(T:ℝ))*φ) (valF (expand b w)) +
      (∑ i, b.a i * sqI ((powR c (-(T:ℝ))*φ)*valF (w i))) ≤
      K * bill c T φ F (valF (expand b w)) (derF (expand b w)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_bill b w T ht hF)
    (zero_le_one.trans hk))
  rw [frame_v b w (ht.pow _).1,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let R : Scale := ⟨T,hT,b.a i,b.nn i⟩
  refine le_trans (add_le_add_left ?_ _) (hc R (hw i) (pc_mem hF (hasH (b.y i)).1).1 ht)
  exact le_mul_of_one_le_left (sqI_nonneg _) (one_le_pow₀ R.one)

lemma charge {A B C D L K : ℝ} (hk : 1 ≤ L) (ha : 0 ≤ A) (hh : A + B ≤ K*D)
    (hc : C ≤ L * B) : A + C ≤ (L*K)*D := by
  linarith only [hc, mul_le_mul_of_nonneg_left hh (zero_le_one.trans hk),
    mul_le_mul_of_nonneg_right hk ha]

lemma gal_carle (M : Model p q) {K : ℝ} (hk : 1 ≤ K) (hc : Carle p K)
    {T : ℕ} (hT : high ≤ T) (ht : Ann c φ) (hF : MemLp F 2) (e : ℝ) {W : YSpace (n+1)}
    (hw : Gal p q F W) :
    wxSq (powR c (-1-(T:ℝ))*φ) (valF W) + (wxSq (powR c (-(T:ℝ))*φ) (valF W) +
      wxSq (powR c (-(T:ℝ))*φ) (source e (valF W))) ≤
      (srcK n e*K) * bill c T φ F (valF W) (derF W) := by
  obtain ⟨m,b,w,hw,rfl⟩ := hw
  exact charge (srcK_ge n e) (sqI_nonneg _) (carle_sum hk hc hT ht hF hw)
    (frame_src M.y e b w (ht.pow _).1)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
open scoped RealInnerProductSpace
variable {m : ℕ} {F : RF (n+1)} {b : Frame q m} {w : Fin m → XSpace}

lemma wt_conv {A : Type} [MeasureSpace A] {a v : A → ℝ}
    {f : ℕ → A → ℝ} (ha : MemLp a ⊤) (hf : ∀ k, MemLp (f k) 2) (hv : MemLp v 2)
    (ht : Tendsto (fun k => ltwo (f k)) atTop (𝓝 (ltwo v))) :
    Tendsto (fun k => sqI (a * f k)) atTop (𝓝 (sqI (a*v))) := by
  have hn : Tendsto (fun k => pn ⊤ a volume ^ 2 * sqI (f k - v)) atTop (𝓝 0) := by
    simp_rw [fun k => ltwo_diff (hf k) hv]
    have h0 : Tendsto (fun k => ‖ltwo (f k) - ltwo v‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (ht.sub (tendsto_const_nhds (x := ltwo v))).norm.pow 2
    have h1 := h0.const_mul (pn ⊤ a volume ^ 2)
    rw [mul_zero] at h1
    exact h1
  have hs : Tendsto (fun k => sqI (a * f k - a * v)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn (fun _ => sqI_nonneg _)
    intro k; dsimp only; rw [← mul_sub]
    exact top_sq ha ((hf k).sub hv)
  simp_rw [fun k => ltwo_diff (mmul ha (hf k)) (mmul ha hv)] at hs
  have hlim := hs.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hlim
  simp_rw [← ltwo_sq (mmul ha hv),fun k => (ltwo_sq (mmul ha (hf k))).symm]
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr hlim).norm.pow 2

variable {W : ℕ → YSpace (n+1)}

lemma val_tend {g : RG (n+1)} (h : RW u g)
    (hw : Tendsto W atTop (𝓝 (pack h))) :
    Tendsto (fun k => ltwo (valF (W k))) atTop (𝓝 (ltwo u)) := by
  have he (v : YSpace (n+1)) : ltwo (valF v) = coord (axes _) none v :=
    Lp.ext (ltwo_ae (hasH v).1)
  simp_rw [he]
  exact ((coord (axes _) none).continuous.tendsto _).comp hw

lemma der_tend (h : RW u g) (hw : Tendsto W atTop (𝓝 (pack h))) (i : Idx (n+1)) :
    Tendsto (fun k => ltwo (derF (W k) i)) atTop (𝓝 (ltwo (g i))) := by
  have he (v : YSpace (n+1)) : ltwo (derF v i) = coord (axes _) (some i) v :=
    Lp.ext (ltwo_ae ((hasH v).2.1 i))
  simp_rw [he]
  exact ((coord (axes _) (some i)).continuous.tendsto _).comp hw

lemma wx_tend (h : RW u g) (hw : Tendsto W atTop (𝓝 (pack h))) (ht : φ ∈ test E3) :
    Tendsto (fun k => wxSq φ (valF (W k))) atTop (𝓝 (wxSq φ u)) :=
  wt_conv (xp_top ht n) (fun k => (hasH (W k)).1) h.1 (val_tend h hw)

lemma bill_tend (h : RW u g) (hw : Tendsto W atTop (𝓝 (pack h)))
    (ht : Ann c φ) (t : ℝ) (F : RF (n+1)) :
    Tendsto (fun k => bill c t φ F (valF (W k)) (derF (W k))) atTop
      (𝓝 (bill c t φ F u g)) := by
  refine (tendsto_const_nhds.add (wx_tend h hw (ht.pow (1-t)).1)).add
    ((wx_tend h hw (ht.lap.pow (1-t)).1).add (tendsto_finsetSum Finset.univ ?_))
  intro j _
  exact wt_conv (xp_top ((ht.dr (axis j)).pow (1-t)).1 n)
    (fun k => (hasH (W k)).2.1 (ix n j)) (h.2.1 _) (der_tend h hw _)

lemma src_limit (h : RW u g) (hw : Tendsto W atTop (𝓝 (pack h))) (ht : φ ∈ test E3)
    {S : ℕ → ℝ} {s : ℝ} (hs : Tendsto S atTop (𝓝 s))
    (hb : ∀ k, wxSq φ (source e (valF (W k))) ≤ S k) :
    wxSq φ (source e u) ≤ s := by
  obtain ⟨l,hl,ha⟩ := ltwo_subseq (fun k => (hasH (W k)).1) h.1 (val_tend h hw)
  refine (int_limit_le (f := fun k X => ((xP n φ * source e (valF (W (l k)))) X)^2)
    (u := fun X => ((xP n φ * source e u) X)^2)
    (fun k => (mmul (xp_top ht n) (source_mem (hasH (W (l k))) e)).integrable_sq)
    (fun _ => Eventually.of_forall fun _ => sq_nonneg _)
    (fun k => hb (l k)) ?_ (hs.comp hl.tendsto_atTop)).2
  filter_upwards [ha] with X hx
  exact (((hx.const_mul e).sub (hx.const_mul (inter n X))).const_mul (xP n φ X)).pow 2

lemma through_gal (M : Model p q) (h : Sol p q e u g) {K : ℝ} (hk : 1 ≤ K)
    (hc : Carle p K) {T : ℕ} (hT : high ≤ T) (ht : Ann c φ) :
    wxSq (powR c (-1-(T:ℝ))*φ) u + (wxSq (powR c (-(T:ℝ))*φ) u +
      wxSq (powR c (-(T:ℝ))*φ) (source e u)) ≤
      (srcK n e*K) * bill c T φ (source e u) u g := by
  have hf := source_mem h.1 e
  obtain ⟨W,hw,hw'⟩ := gal_seq M hf h.driven
  rw [add_comm,← le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply src_limit h.1 hw' (ht.pow (-(T:ℝ))).1
    ((((bill_tend h.1 hw' ht T (source e u)).const_mul (srcK n e*K)).sub
      (wx_tend h.1 hw' (ht.pow (-1-(T:ℝ))).1)).sub (wx_tend h.1 hw' (ht.pow (-(T:ℝ))).1))
  intro k
  rw [le_sub_iff_add_le,add_comm,le_sub_iff_add_le,add_comm]
  exact gal_carle M hk hc hT ht hf e (hw k)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}

lemma weight_dist (ht : Ann c φ) (t : ℝ) (x : E3) :
    weight c t φ x = dist x c * (powR c (-t)*φ) x := by
  by_cases hx : x = c
  · simp [hx,weight,ht.zero]
  simp only [weight,Pi.mul_apply,sub_eq_add_neg,powR_add,powR_one hx,
    dist_eq_norm,mul_assoc]

lemma wx_compare {r : ℝ} (hu : MemLp u 2) (ht : Ann c φ) (t : ℝ)
    (hs : ∀ x, 2*r ≤ dist x c → φ x = 0) :
    wxSq (weight c t φ) u ≤ (2*r)^2 * wxSq (powR c (-t)*φ) u := by
  refine (ρ_pair (mmul (xp_top (ht.pow (1-t)).1 n) hu)).le
    ((ρ_pair (mmul (xp_top (ht.pow (-t)).1 n) hu)).scale ((2*r)^2)) ?_
  filter_upwards with x
  change ρ (xP n (weight c t φ) * u) x ≤ _
  rw [ρ_mul,ρ_mul,weight_dist ht,mul_pow,mul_assoc]
  by_cases hx : 2*r ≤ dist x c
  · simp only [Pi.mul_apply,hs x hx,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ dist_nonneg
      (dist_nonneg.trans (le_of_not_ge hx))).mpr (le_of_not_ge hx))
      (mul_nonneg (sq_nonneg _) (sqI_nonneg _))

lemma absorb_two {A B C D F L K R : ℝ} (hk : 0 ≤ K) (hh : K*R ≤ 1)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : D ≤ R*B) (hf : F ≤ R*C)
    (h : A + (B + C) ≤ K*(F + D + L)) : A ≤ K*L := by
  linarith only [h,mul_le_mul_of_nonneg_right hh hb,mul_le_mul_of_nonneg_right hh hc,
    mul_le_mul_of_nonneg_left hd hk,mul_le_mul_of_nonneg_left hf hk]

def LocalCarle (u : RF (n+1)) (g : RG (n+1)) (R K : ℝ) :=
  ∀ {c : E3} {φ : E3 → ℝ} {T : ℕ}, high ≤ T → Ann c φ →
    (∀ x, 2*R ≤ dist x c → φ x = 0) →
    wxSq (powR c (-1-(T:ℝ))*φ) u ≤ K * lost c T φ u g

lemma local_carle (M : Model p q) (h : Sol p q e u g) :
    ∃ R K : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < K ∧ LocalCarle u g R K := by
  obtain ⟨A,ha,hc⟩ := carleman M.lieb
  let K := srcK n e*A
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (srcK_ge n e) ha
  have hkp := zero_lt_one.trans_le hk
  let R := 1/(2*K)
  have hr : 0 < R := by unfold R; positivity
  have hs : R ≤ 1 := by unfold R; rw [div_le_iff₀ (by positivity)]; linarith
  have hh : K*(2*R)^2 ≤ 1 := by unfold R; field_simp; linarith
  refine ⟨R,K,hr,hs,hkp,?_⟩
  intro c φ T hT ht hb
  exact absorb_two hkp.le hh (sqI_nonneg _) (sqI_nonneg _) (wx_compare h.1.1 ht T hb)
    (wx_compare (source_mem h.1 e) ht T hb) (through_gal M h ha hc hT ht)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
variable {R K : ℝ} {T : ℕ} {x : E3} {ψ : E3 → ℝ}

lemma grad3_sub (h : φ ∈ test E3) (k : ψ ∈ test E3) (i : Fin 3) :
    grad3 (φ-ψ) i = grad3 φ i - grad3 ψ i := by
  funext x
  rw [grad3,dr,fderiv_sub (h.1.differentiable (by simp) x) (k.1.differentiable (by simp) x)]
  rfl

lemma lap_sub (h : φ ∈ test E3) (k : ψ ∈ test E3) :
    lap (φ-ψ) = lap φ - lap ψ := by
  funext x
  rw [lap,Pi.sub_apply,lap,lap,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grad3_sub h k]
  exact congrFun (grad3_sub (dr_smooth h (axis i)) (dr_smooth k (axis i)) i) x

def Edge (c : E3) (r : ℝ) (φ : E3 → ℝ) :=
  Ann c φ ∧ (∀ x, dist x c < r → φ x = 0) ∧
    (∀ x, 2*r ≤ dist x c → φ x = 0) ∧ (∀ x, |φ x| ≤ 3*D0/r^2)

lemma on_edge (c : E3) (hr : 0 < r) {P : (E3 → ℝ) → E3 → ℝ}
    (ht : ∀ φ ∈ test E3, P φ ∈ test E3)
    (hz : ∀ {φ : E3 → ℝ} {x : E3} {a : ℝ}, φ =ᶠ[𝓝 x] (fun _ => a) → P φ x = 0)
    (hb : ∀ x, |P (bump c r) x| ≤ 3*D0/r^2) :
    Edge c r (P (bump c r)) := by
  have hi : ∀ x, dist x c < r → P (bump c r) x = 0 := fun _ hx => hz (bump_inner hr hx)
  exact ⟨⟨ht _ (bump_test c hr),Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {x} => hi x⟩⟩,
    hi,fun _ hx => hz (bump_outer hr hx),hb⟩

lemma grad_edge (c : E3) (hr : 0 < r) (hs : r ≤ 1) (i : Fin 3) :
    Edge c r (grad3 (bump c r) i) := by
  refine on_edge (P := fun f => grad3 f i) c hr (fun _ hf => dr_smooth hf (axis i))
    (fun he => (dr_const_near he (axis i)).eq_of_nhds) ?_
  intro x
  refine (bump_d c x hr i).trans ?_
  have hd := d0_pos
  field_simp
  linarith

lemma lap_edge (c : E3) (hr : 0 < r) :
    Edge c r (lap (bump c r)) := by
  apply on_edge (P := lap) c hr
  · intro f hf
    have he : lap f = ∑ i, dr (axis i) (grad3 f i) := by
      funext x; simp only [Finset.sum_apply,lap]
    rw [he,Fin.sum_univ_three]
    have h (i : Fin 3) := dr_smooth (dr_smooth hf (axis i)) (axis i)
    exact ⟨((h 0).1.add (h 1).1).add (h 2).1,((h 0).2.add (h 1).2).add (h 2).2⟩
  · intro f x a he
    exact Finset.sum_eq_zero (fun i _ =>
      (dr_const_near (dr_const_near he (axis i)) (axis i)).eq_of_nhds)
  · intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => bump_dd c x hr i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

lemma powR_nat (T : ℕ) (hx : x ≠ c) : powR c T x = dist x c ^ T := by
  rw [powR,Real.exp_nat_mul,logR,← dist_eq_norm,Real.exp_log (dist_pos.mpr hx)]

lemma edge_size (hr : 0 < r) (hs : r ≤ 1) (he : Edge c r φ) (T : ℕ) (x : E3) :
    |weight c T φ x| ≤ (6*D0)/(r^T*r^2) := by
  have hd := d0_pos
  by_cases h : φ x = 0
  · rw [weight,Pi.mul_apply,h,mul_zero,abs_zero]; positivity
  have hi := le_of_not_gt (mt (he.2.1 x) h)
  have ho := lt_of_not_ge (mt (he.2.2.1 x) h)
  have hx := hr.trans_le hi
  rw [weight_dist he.1,Pi.mul_apply,powR_neg,powR_nat T (dist_pos.mp hx),
    abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (by positivity : 0 < (dist x c ^ T)⁻¹)]
  have hp := one_div_le_one_div_of_le (pow_pos hr T) (pow_le_pow_left₀ hr.le hi T)
  rw [one_div,one_div] at hp
  refine (mul_le_mul (ho.le.trans (by linarith : 2*r ≤ 2))
    (mul_le_mul hp (he.2.2.2 x) (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

lemma edge_est (hr : 0 < r) (hs : r ≤ 1) (he : Edge c r φ) (T : ℕ)
    (hu : MemLp u 2) :
    wxSq (weight c T φ) u ≤ ((6*D0)^2 / r^(T*2+4))*mCol u c (2*r) := by
  apply mCol_bound (he.1.pow _).1 hu
  · intro x
    rw [← sq_abs]
    refine ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans
      (edge_size hr hs he T x))).mpr (edge_size hr hs he T x)).trans ?_
    rw [div_pow,mul_pow (r^T),← pow_mul,← pow_mul,← pow_add]
  · intro x hx
    rw [Pi.mul_apply,he.2.2.1 x hx,mul_zero]

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
variable {R K : ℝ} {T : ℕ} {x : E3} {ψ : E3 → ℝ}

lemma lost_bump (hu : RW u g) (hr : 0 < r) (hs : r ≤ 1) (c : E3) (T : ℕ) :
    lost c T (bump c r) u g ≤
      (6*D0)^2*((mCol u c (2*r)+gCol g c (2*r))/r^(T*2+4)) := by
  rw [← mul_div_assoc,mul_comm _ (mCol _ _ _ + _),mul_div_assoc,mul_comm,
    mul_add,gCol,Finset.mul_sum]
  exact add_le_add (edge_est hr hs (lap_edge c hr) T hu.1)
    (Finset.sum_le_sum fun i _ => edge_est hr hs (grad_edge c hr hs i) T (hu.2.1 _))

lemma wx_diff (h : MemLp u 2) (hφ : Ann c φ) (hψ : Ann c ψ) (t : ℝ) :
    wxSq (weight c t (φ-ψ)) u ≤ 2*(wxSq (weight c t φ) u + wxSq (weight c t ψ) u) := by
  have he : xP n (weight c t (φ-ψ))*u =
      xP n (weight c t φ)*u - xP n (weight c t ψ)*u := by
    funext X; simp only [xP,weight,Pi.mul_apply,Pi.sub_apply,mul_sub,sub_mul]
  unfold wxSq
  rw [he]
  exact sqI_sub (mmul (xp_top (hφ.pow (1-t)).1 n) h) (mmul (xp_top (hψ.pow (1-t)).1 n) h)

lemma lost_diff (h : RW u g) (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 < R) (hR' : R ≤ 1)
    (c : E3) (t : ℝ) :
    lost c t (bump c R - bump c r) u g ≤
      2*(lost c t (bump c R) u g + lost c t (bump c r) u g) := by
  have h₁ := bump_test c hR
  have h₂ := bump_test c hr
  unfold lost
  rw [lap_sub h₁ h₂,add_add_add_comm,mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
  refine add_le_add (wx_diff h.1 (lap_edge c hR).1 (lap_edge c hr).1 t)
    (Finset.sum_le_sum fun i _ => ?_)
  rw [grad3_sub h₁ h₂]
  exact wx_diff (h.2.1 _) (grad_edge c hR hR' i).1 (grad_edge c hr hr' i).1 t

lemma ann_diff (c : E3) (hr : 0 < r) (hR : 0 < R) : Ann c (bump c R - bump c r) := by
  refine ⟨⟨(bump_test c hR).1.sub (bump_test c hr).1,(bump_test c hR).2.sub (bump_test c hr).2⟩,?_⟩
  filter_upwards [bump_inner hR (show dist c c < R by simpa),bump_inner hr
    (show dist c c < r by simpa)] with y hy hy'
  rw [Pi.sub_apply,hy,hy',sub_self]

lemma disk_lower (T : ℕ) (hR : 0 < R) (hR' : R ≤ 1) (hr : 0 < r)
    (h₁ : 2*r < dist x c) (h₂ : dist x c ≤ R/2) :
    (2/R)^T ≤ (powR c (-1-(T:ℝ))*(bump c R - bump c r)) x := by
  have hd := (by linarith : 0 < dist x c)
  have hx := dist_pos.mp hd
  rw [Pi.mul_apply,Pi.sub_apply,bump_one hR (by linarith : dist x c ≤ R),
    (bump_outer hr h₁.le).eq_of_nhds,sub_zero,mul_one,sub_eq_add_neg,
    powR_add,powR_neg,powR_one hx,← dist_eq_norm,powR_neg,powR_nat T hx,← inv_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ T) (le_mul_of_one_le_left
    (by positivity) ((one_le_inv₀ hd).mpr (by linarith)))
  rw [← one_div,div_le_div_iff₀ hR hd]; linarith

lemma disk_ineq (T : ℕ) (hR : 0 < R) (hR' : R ≤ 1) (hr : 0 < r) (c x : E3) :
    ((2/R)^T)^2 * disk c (R/2) x ^2 ≤
    ((powR c (-1-(T:ℝ))*(bump c R - bump c r)) x)^2 + ((2/R)^T)^2 * disk c (2*r) x ^2 := by
  by_cases hx : x ∈ closedBall c (R/2)
  · have he : disk c (R/2) x = 1 := by simp [disk,ballCut,hx]
    rw [he,one_pow,mul_one]
    by_cases hy : x ∈ closedBall c (2*r)
    · have he' : disk c (2*r) x = 1 := by simp [disk,ballCut,hy]
      rw [he',one_pow,mul_one]; exact le_add_of_nonneg_left (sq_nonneg _)
    · have hb := disk_lower T hR hR' hr (lt_of_not_ge (mt mem_closedBall.mpr hy))
        (mem_closedBall.mp hx)
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)
  · have he : disk c (R/2) x = 0 := by simp [disk,ballCut,hx]
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; positivity

lemma disk_est (hu : MemLp u 2) (T : ℕ) (hR : 0 < R) (hR' : R ≤ 1) (hr : 0 < r) (c : E3) :
    ((2/R)^T)^2 * mCol u c (R/2) ≤
    wxSq (powR c (-1-(T:ℝ))*(bump c R - bump c r)) u + ((2/R)^T)^2 * mCol u c (2*r) := by
  have hp (s : ℝ) := (ρ_pair (((disk_bin c s).xp n).mul_mem hu)).scale (((2/R)^T)^2)
  rw [← disk_mass hu,← disk_mass hu]
  refine (hp _).le ((ρ_pair (mmul (xp_top ((ann_diff c hr hR).pow _).1 n) hu)).add (hp _)) ?_
  filter_upwards with x
  rw [ρ_mul,ρ_mul,ρ_mul,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (disk_ineq T hR hR' hr c x) (sqI_nonneg _)

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
variable {R K : ℝ} {T : ℕ} {x : E3} {ψ : E3 → ℝ}

lemma lost_zero (h : RW u g) (hf : Flat (mCol u c)) (hg : Flat (gCol g c)) (T : ℕ) :
    Tendsto (fun k => lost c T (bump c (dy k)) u g) atTop (𝓝 0) := by
  have ht := ((flat_shift hf (T*2+4)).add
    (flat_shift hg (T*2+4))).const_mul ((6*D0)^2)
  simp only [← add_div,add_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun k => add_nonneg (sqI_nonneg _)
      (Finset.sum_nonneg (fun _ _ => sqI_nonneg _))) ?_
  filter_upwards [dy_zero.eventually (ge_mem_nhds one_pos)] with k hk
  exact lost_bump h (dy_pos k) hk c T

lemma shrink (h : RW u g) (hf : Flat (mCol u c)) (hg : Flat (gCol g c))
    (hR : 0 < R) (hR' : R ≤ 1) (hk : 0 < K) (hl : LocalCarle u g R K)
    (hT : high ≤ T) : ((2/R)^T)^2 * mCol u c (R/2) ≤
      K*(2*lost c T (bump c R) u g) := by
  have h₁ : Tendsto (fun k => mCol u c (2*dy k)) atTop (𝓝 0) := by
    simpa only [pow_zero,div_one] using flat_shift hf 0
  have h₂ := lost_zero h hf hg T
  have ht := (((tendsto_const_nhds (x := lost c T (bump c R) u g)).add h₂).const_mul
    2).const_mul K
  have ht' := ht.add (h₁.const_mul (((2/R)^T)^2))
  simp only [add_zero,mul_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [dy_zero.eventually (ge_mem_nhds hR)] with k hk'
  have hr := dy_pos k
  have hφ := ann_diff c hr hR
  have hout : ∀ x, 2*R ≤ dist x c → (bump c R - bump c (dy k)) x = 0 := by
    intro x hx
    rw [Pi.sub_apply,(bump_outer hR hx).eq_of_nhds,(bump_outer hr
      (by linarith : 2*dy k ≤ dist x c)).eq_of_nhds,sub_zero]
  exact (disk_est h.1 T hR hR' hr c).trans (add_le_add_left ((hl hT hφ hout).trans
    (mul_le_mul_of_nonneg_left (lost_diff h hr (hk'.trans hR') hR hR' c T) hk.le)) _)

lemma cancel_radius {z H : ℝ} (hR : 0 < R)
    (h : ((2/R)^T)^2 * z ≤ K*(2*((6*D0)^2*(H/R^(T*2+4)))) ) :
    (4:ℝ)^T * z ≤ K*(2*((6*D0)^2*(H/R^4))) := by
  rw [← pow_mul,div_pow,pow_add] at h
  have he : (4:ℝ)^T = 2^(T*2) := by rw [mul_comm T,pow_mul]; norm_num
  rw [he]
  field_simp at h ⊢
  exact h

lemma geom_zero {z A : ℝ} (hz : 0 ≤ z) (h : ∀ T : ℕ, high ≤ T → 4^T*z ≤ A) : z = 0 := by
  by_contra h0
  have hp := lt_of_le_of_ne hz (Ne.symm h0)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 4 by norm_num)
  obtain ⟨T,hT,he⟩ := ((eventually_ge_atTop high).and
    (ht.eventually (eventually_gt_atTop (A/z)))).exists
  exact (not_lt.mpr (h T hT)) ((div_lt_iff₀ hp).mp he)

theorem vanish (h : RW u g) (hf : Flat (mCol u c)) (hg : Flat (gCol g c))
    (hR : 0 < R) (hR' : R ≤ 1) (hk : 0 < K) (hl : LocalCarle u g R K) :
    mCol u c (R/2) = 0 := by
  refine geom_zero (mCol_nn u c (R/2)) (A := K*(2*((6*D0)^2*
    ((mCol u c (2*R)+gCol g c (2*R))/R^4)))) fun T hT => ?_
  exact cancel_radius hR ((shrink h hf hg hR hR' hk hl hT).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lost_bump h hR hR' c T)
      (by norm_num)) hk.le))

end LiebHK
end
end

section
open OMA.S_hohenberg_kohn_theorem_lieb_potential_class
open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal ComplexConjugate
noncomputable section
namespace LiebHK
variable {N n : ℕ}

open Metric
variable {p φ : E3 → ℝ} {q : RF n} {u v : RF (n+1)} {g : RG (n+1)}
  {e r : ℝ} {c : E3}
variable {R K : ℝ} {T : ℕ} {x : E3} {ψ : E3 → ℝ}

lemma next_flat (hu : MemLp u 2) (hz : mCol u c R = 0) (hx : dist x c < R) :
    Flat (mCol u x) := by
  intro L
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [dy_zero.eventually (ge_mem_nhds (sub_pos.mpr hx))] with k hk
  have he : mCol u x (dy k) = 0 := by
    refine le_antisymm (le_trans ?_ hz.le) (mCol_nn _ _ _)
    apply setIntegral_mono_set (ρ_pair hu).1.integrableOn
      (Eventually.of_forall fun _ => sqI_nonneg _)
    exact Eventually.of_forall (fun _ hy => closedBall_subset_closedBall'
      ((le_sub_iff_add_le).mp hk) hy)
  rw [he,zero_div]

lemma spread {s : Set E3} (hr : 0 < r) (h : ∀ c ∈ s, ball c r ⊆ s) (hs : s.Nonempty) :
    s = univ := by
  have ho : IsOpen s := Metric.isOpen_iff.mpr fun c hc => ⟨r,hr,h c hc⟩
  have hc : IsOpen sᶜ := by
    refine Metric.isOpen_iff.mpr fun x hx => ⟨r,hr,?_⟩
    intro y hy hys
    exact hx (h y hys (mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)))
  exact IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ hs

lemma all_flat (hu : MemLp u 2) (hf : ∀ x, Flat (mCol u x)) : u =ᵐ[volume] 0 := by
  have ha : ρ u =ᵐ[volume] 0 := by
    filter_upwards [diff_avg (ρ_pair hu).1.locallyIntegrable] with x hx
    have he : ρ u x * vol3 = 0 := tendsto_nhds_unique (hx.comp dy_right) (hf x 3)
    exact (mul_eq_zero.mp he).resolve_right vol3_pos.ne'
  exact (sq_zero hu).mp ((ρ_pair hu).2.symm.trans (integral_eq_zero_of_ae ha))

theorem column_proof (M : Model p q) : Column p q := by
  intro e u g h hn
  obtain ⟨R,K,hR,hR',hk,hl⟩ := local_carle M h
  filter_upwards [flat_column M h] with c hc
  intro hz
  let s := {x : E3 | Flat (mCol u x)}
  have hall : s = univ := by
    refine spread (s := s) (half_pos hR) ?_ ⟨c,hc hz⟩
    intro y hy x hx
    have he := vanish h.1 hy (g_flat M h hy) hR hR' hk hl
    exact next_flat h.1.1 he (mem_ball.mp hx)
  apply hn
  exact all_flat h.1.1 (fun x => (show x ∈ s from hall.symm ▸ mem_univ x))

end LiebHK
end
end

section
theorem OMA.solution : type_of% @OMA.S_hohenberg_kohn_theorem_lieb_potential_class.main := by
  intro n _ v w hv hw ψ ψ' h h' hd
  exact LiebHK.from_analytic LiebHK.local_proof LiebHK.column_proof hv hw h h' hd
end
