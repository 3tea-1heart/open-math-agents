import OMAStatements.S_mo_247154
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Nakayama
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.LinearCombination

-- Problem: G-equivariant coherent sheaves and their quotients
-- Upstream: formal-conjectures statements/mo-247154.lean:0 (declaration OMA.S_mo_247154.main)

open OMA.S_mo_247154 TensorProduct
open scoped BigOperators Pointwise
namespace OMADescent
section
variable {G A M : Type} [Group G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup M] [Module A M] [DistribMulAction G M]
abbrev R (G A : Type) [Group G] [CommRing A] [MulSemiringAction G A] := ↥(invSubring G A)
variable {N : Type} [AddCommGroup N] [Module (R G A) N]

def la (g : G) : A →ₗ[R G A] A where
  toFun a := g • a
  map_add' := smul_add g
  map_smul' r a := by
    change g • ((r : A) * a) = (r : A) * (g • a)
    rw [smul_mul', show g • (r : A) = (r : A) from r.property g]

def ta (g : G) : A ⊗[R G A] N →ₗ[R G A] A ⊗[R G A] N :=
  TensorProduct.map (la g) LinearMap.id

@[simp] lemma ta_pure (g : G) (a : A) (n : N) :
    ta g (a ⊗ₜ[R G A] n) = (g • a) ⊗ₜ[R G A] n := rfl

lemma ta_mul (g h : G) (z : A ⊗[R G A] N) : ta (g * h) z = ta g (ta h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp [mul_smul]
  | add x y hx hy => simp [hx, hy]

lemma ta_scalar (g : G) (a : A) (z : A ⊗[R G A] N) : ta g (a • z) = (g • a) • ta g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b n => simp [TensorProduct.smul_tmul', smul_mul']
  | add x y hx hy => simp [smul_add, hx, hy]

lemma act_sum {T : Type} [AddCommMonoid T] [DistribMulAction G T] {ι : Type}
    (g : G) (s : Finset ι) (f : ι → T) : g • (∑ h ∈ s, f h) = ∑ h ∈ s, g • f h :=
  map_sum (DistribSMul.toAddMonoidHom T g) f s

lemma smul_mem_i {I : Ideal A} {a : A} (ha : a ∈ I) (x : M) : a • x ∈ idealSmul I :=
  Submodule.subset_span ⟨a, ha, x, rfl⟩
lemma i_eq (I : Ideal A) : (idealSmul I : Submodule A M) = I • ⊤ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · exact Submodule.smul_le.mpr (fun a ha x _ => smul_mem_i ha x)

lemma nec (h : Descends G A M) (I : Ideal A) (g : G)
    (hg : ∀ a : A, g • a - a ∈ I) (x : M) : g • x - x ∈ idealSmul I := by
  obtain ⟨N, _, _, e, he⟩ := h
  have hx (z) : g • e z - e z ∈ idealSmul I := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      rw [← he, ← map_sub, ← sub_tmul]
      rw [show (g • a - a) ⊗ₜ[R G A] n = (g • a - a) • ((1 : A) ⊗ₜ[R G A] n) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      exact smul_mem_i (hg a) _
    | add x y hx hy =>
      simp only [map_add, smul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
  simpa using hx (e.symm x)

variable (eqv : IsEquivariant G A M)
@[simp] lemma d_pure (a : A) (n : invSubmodule G A M eqv) :
    descentMap G A M eqv (a ⊗ₜ[R G A] n) = a • (n : M) := rfl

lemma d_equiv (g : G) (z : A ⊗[R G A] ↥(invSubmodule G A M eqv)) :
    descentMap G A M eqv (ta g z) = g • descentMap G A M eqv z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => rw [ta_pure, d_pure, d_pure, eqv g a (n : M), n.property g]
  | add x y hx hy => simp [hx, hy, smul_add]

lemma from_bij (h : Function.Bijective (descentMap G A M eqv)) : Descends G A M := by
  refine ⟨↥(invSubmodule G A M eqv), inferInstance, inferInstance,
    LinearEquiv.ofBijective _ h, ?_⟩
  intro g a n
  exact d_equiv eqv g (a ⊗ₜ[R G A] n)

variable [Fintype G]
lemma sum_translate (g : G) {T : Type} [AddCommMonoid T] (f : G → T) :
    (∑ h : G, f (g * h)) = ∑ h : G, f h := Equiv.sum_comp (Equiv.mulLeft g) f

lemma trace_fixed {T : Type} [AddCommMonoid T] [DistribMulAction G T] (a : T) (g : G) :
    g • (∑ h : G, h • a) = ∑ h : G, h • a := by
  simp only [act_sum, ← mul_smul]
  exact sum_translate g (fun h => h • a)

lemma sum_norm (hu : IsUnit (Fintype.card G : A)) :
    ∃ c : R G A, (∑ _g : G, (c : A)) = 1 := by
  obtain ⟨u, hu⟩ := hu
  have hg (g : G) : g • (↑u⁻¹ : A) = ↑u⁻¹ := by
    have h1 : g • (↑u : A) = ↑u := by rw [hu]; exact map_natCast (MulSemiringAction.toRingHom G A g) _
    calc
      g • (↑u⁻¹ : A) = (g • (↑u⁻¹ : A)) * ((↑u : A) * ↑u⁻¹) := by simp
      _ = (g • (↑u : A)) * (g • (↑u⁻¹ : A)) * ↑u⁻¹ := by rw [h1]; ring
      _ = ↑u⁻¹ := by rw [← smul_mul']; simp
  refine ⟨⟨↑u⁻¹, hg⟩, ?_⟩
  change (∑ _g : G, (↑u⁻¹ : A)) = 1
  simp [nsmul_eq_mul, ← hu]

lemma fixed_tensor (c : R G A) (hc : (∑ _g : G, (c : A)) = 1)
    (z : A ⊗[R G A] N) (hz : ∀ g : G, ta g z = z) :
    ∃ n : N, (1 : A) ⊗ₜ[R G A] n = z := by
  let w := fun z : A ⊗[R G A] N => ∑ g : G, (c : A) • ta g z
  have hw (t : A ⊗[R G A] N) : ∃ n : N, (1 : A) ⊗ₜ[R G A] n = w t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp [w]⟩
    | tmul a n =>
      let r : R G A := ⟨∑ g : G, g • ((c : A) * a), trace_fixed _⟩
      have hr : (r : A) = ∑ g : G, (c : A) * (g • a) := by
        change (∑ g : G, g • ((c : A) * a)) = _
        simp only [smul_mul', show ∀ g : G, g • (c : A) = (c : A) from c.property]
      refine ⟨r • n, ?_⟩
      rw [← smul_tmul]
      change ((r : A) * 1) ⊗ₜ[R G A] n = _
      simp only [mul_one, hr, sum_tmul, w, ta_pure, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by simp [tmul_add, hu, hv, w, smul_add, Finset.sum_add_distrib]⟩
  obtain ⟨n, hn⟩ := hw z
  refine ⟨n, hn.trans ?_⟩
  simp only [w, hz, ← Finset.sum_smul, hc, one_smul]

lemma criterion (hu : IsUnit (Fintype.card G : A)) :
    Descends G A M ↔ Function.Bijective (descentMap G A M eqv) := by
  refine ⟨?_, from_bij eqv⟩
  rintro ⟨N, _, _, e, he⟩
  obtain ⟨c, hc⟩ := sum_norm hu
  have ht (g : G) (z : A ⊗[R G A] N) : e (ta g z) = g • e z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => exact he g a n
    | add x y hx hy => simp [hx, hy, smul_add]
  let p : N →ₗ[R G A] ↥(invSubmodule G A M eqv) :=
    ((e.toLinearMap.restrictScalars (R G A)).comp (TensorProduct.mk _ _ _ 1)).codRestrict _
      (fun n g => by
        change g • e ((1 : A) ⊗ₜ[R G A] n) = e ((1 : A) ⊗ₜ[R G A] n)
        rw [← ht, ta_pure, smul_one])
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨n, hn⟩ := fixed_tensor c hc (e.symm (x : M)) (fun g => e.injective (by rw [ht, e.apply_symm_apply, x.property g]))
    exact ⟨n, Subtype.ext (by change e ((1 : A) ⊗ₜ[R G A] n) = _; rw [hn, e.apply_symm_apply])⟩
  let T : A ⊗[R G A] N →ₗ[R G A] A ⊗[R G A] ↥(invSubmodule G A M eqv) :=
    TensorProduct.map LinearMap.id p
  have hT : Function.Surjective T := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero T⟩
    | tmul a n => obtain ⟨b, rfl⟩ := hp n; exact ⟨a ⊗ₜ[R G A] b, rfl⟩
    | add x y hx hy => obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add T u v⟩
  have hcomp (z) : descentMap G A M eqv (T z) = e z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      change a • e ((1 : A) ⊗ₜ[R G A] n) = _
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => simp [hx, hy]
  constructor
  · intro x y h
    obtain ⟨u, rfl⟩ := hT x
    obtain ⟨v, rfl⟩ := hT y
    rw [hcomp, hcomp] at h
    rw [e.injective h]
  · intro x
    exact ⟨T (e.symm x), (hcomp _).trans (e.apply_symm_apply x)⟩

def ev (g : G) : A ⊗[R G A] A →ₐ[A] A :=
  Algebra.TensorProduct.lift (Algebra.ofId A A)
    ({ MulSemiringAction.toRingHom G A g with commutes' := fun r => r.property g } : A →ₐ[R G A] A)
    (fun _ _ => Commute.all ..)

@[simp] lemma ev_pure (g : G) (a b : A) : ev g (a ⊗ₜ[R G A] b) = a * (g • b) := by
  simp [ev]
  rfl

lemma delta (h : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    ∃ z : A ⊗[R G A] A, ev (1 : G) z = 1 ∧ ∀ g : G, g ≠ 1 → ev g z = 0 := by
  classical
  have hx (g : G) (hg : g ≠ 1) : ∃ z : A ⊗[R G A] A, ev g z = 1 ∧ ev (1 : G) z = 0 := by
    let L : A ⊗[R G A] A →ₗ[A] A := (ev g).toLinearMap
    let K : Submodule A (A ⊗[R G A] A) := (ev (1 : G)).toLinearMap.ker
    have hle : Ideal.span {a : A | ∃ b : A, a = g • b - b} ≤ K.map L := by
      apply Submodule.span_le.mpr
      rintro a ⟨b, rfl⟩
      let t := (1 : A) ⊗ₜ[R G A] b - b ⊗ₜ[R G A] (1 : A)
      exact ⟨t, show ev (1 : G) t = 0 by simp [t], show ev g t = g • b - b by simp [t]⟩
    have hm : (1 : A) ∈ K.map L := hle (by rw [h g hg]; trivial)
    obtain ⟨z, h1, h2⟩ := hm
    exact ⟨z, h2, h1⟩
  have hex (g : G) : ∃ z : A ⊗[R G A] A, ev (1 : G) z = 1 ∧ (g ≠ 1 → ev g z = 0) := by
    by_cases hg : g = 1
    · exact ⟨1, map_one _, fun hn => (hn hg).elim⟩
    · obtain ⟨z, hz, hz'⟩ := hx g hg
      exact ⟨1 - z, by simp [hz'], fun _ => by simp [hz]⟩
  choose z hz using hex
  refine ⟨∏ g : G, z g, ?_, ?_⟩
  · rw [map_prod]; simp [fun i => (hz i).1]
  · intro g hg
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) ((hz g).2 hg)

set_option maxHeartbeats 1000000 in
lemma free_bij (h : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    Function.Bijective (descentMap G A M eqv) := by
  classical
  let V := ↥(invSubmodule G A M eqv)
  let D := descentMap G A M eqv
  let T : M →+ V :=
    { toFun := fun x => ⟨∑ g : G, g • x, trace_fixed x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        change (∑ g : G, g • (x+y)) = (∑ g : G, g • x) + ∑ g : G, g • y
        simp only [smul_add, Finset.sum_add_distrib]) }
  have ht (x : M) : (T x : M) = ∑ g : G, g • x := rfl
  have E (g : G) (a : A) (x : M) : g • (a • x) = (g • a) • (g • x) := eqv g a x
  have H (z : A ⊗[R G A] A) : ∃ f : M →+ A ⊗[R G A] V,
      (∀ x, D (f x) = ∑ g : G, ev g z • (g • x)) ∧
      (∀ (a : A) (n : V), f (a • (n : M)) = (∑ g : G, ev g z * (g • a)) ⊗ₜ[R G A] n) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | tmul p q =>
      let f : M →+ A ⊗[R G A] V := ((TensorProduct.mk _ _ _ p).toAddMonoidHom.comp T).comp (DistribSMul.toAddMonoidHom M q)
      refine ⟨f, ?_, ?_⟩
      · intro x
        change D (p ⊗ₜ[R G A] T (q • x)) = _
        simp only [D, d_pure, ht, E, Finset.smul_sum, smul_smul, ev_pure]
      · intro a n
        change p ⊗ₜ[R G A] T (q • a • (n : M)) = _
        let r : R G A := ⟨∑ g : G, g • (q * a), trace_fixed _⟩
        have hr : T (q • a • (n : M)) = r • n := by
          apply Subtype.ext
          change (T (q • a • (n : M)) : M) = (r : A) • (n : M)
          have hn (g : G) : g • (n : M) = (n : M) := n.property g
          rw [ht, smul_smul]
          simp only [E, hn, r, Finset.sum_smul]
        rw [hr, ← smul_tmul]
        change ((r : A) * p) ⊗ₜ[R G A] n = _
        congr 1
        simp only [r, Finset.sum_mul, ev_pure, smul_mul']
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    | add x y hx hy =>
      obtain ⟨f, hf, hf'⟩ := hx
      obtain ⟨j, hj, hj'⟩ := hy
      refine ⟨f + j, ?_, ?_⟩
      · intro m
        simp only [AddMonoidHom.add_apply, map_add, hf, hj, add_smul, Finset.sum_add_distrib]
      · intro a n
        simp only [AddMonoidHom.add_apply, hf', hj', map_add, add_mul, Finset.sum_add_distrib, add_tmul]
  obtain ⟨z, hz, hz'⟩ := delta h
  obtain ⟨f, hf, hf'⟩ := H z
  have hsur : Function.RightInverse f D := by
    intro x
    rw [hf, Finset.sum_eq_single (1 : G)]
    · simp [hz]
    · intro g _ hg; simp [hz' g hg]
    · simp
  have hinj : Function.LeftInverse f D := by
    intro z'
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      change f (a • (n : M)) = _
      rw [hf', Finset.sum_eq_single (1 : G)]
      · simp [hz]
      · intro g _ hg; simp [hz' g hg]
      · simp
    | add x y hx hy => simp [hx, hy]
  exact ⟨hinj.injective, hsur.surjective⟩

def stab (m : Ideal A) : Subgroup G where
  carrier := {g : G | ∀ a : A, a ∈ m ↔ g • a ∈ m}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh a
    exact (hh a).trans ((hg (h • a)).trans (by rw [mul_smul]))
  inv_mem' := by
    intro g hg a
    simpa only [smul_inv_smul] using (hg (g⁻¹ • a)).symm

lemma bump (m : Ideal A) (hm : m.IsMaximal) :
    ∃ b : A, b - 1 ∈ m ∧ ∀ g : G, g ∉ (stab m : Subgroup G) → g • b ∈ m := by
  classical
  have h (g : G) : ∃ b : A, b - 1 ∈ m ∧ (g ∉ (stab m : Subgroup G) → g • b ∈ m) := by
    by_cases hg : g ∈ (stab m : Subgroup G)
    · exact ⟨1, by simp, fun p => (p hg).elim⟩
    let f := MulSemiringAction.toRingHom G A g
    let m' := m.comap f
    have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective f (fun a => ⟨g⁻¹ • a, smul_inv_smul g a⟩)
    have hne : m' ≠ m := by
      intro he
      exact hg (fun a => by change a ∈ m ↔ a ∈ m'; rw [he])
    have hs : m ⊔ m' = ⊤ := hm.coprime_of_ne hm' hne.symm
    have h1 : (1 : A) ∈ (m ⊔ m' : Ideal A) := by rw [hs]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    refine ⟨v, ?_, fun _ => hv⟩
    rw [← huv, show v - (u+v) = -u by abel]
    exact m.neg_mem hu
  choose b hb using h
  refine ⟨∏ g : G, b g, ?_, ?_⟩
  · apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have h1 (g : G) : Ideal.Quotient.mk m (b g) = 1 := by
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hb g).1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    simp [h1]
  · intro g hg
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change Ideal.Quotient.mk m (MulSemiringAction.toRingHom G A g (∏ h : G, b h)) = 0
    rw [map_prod, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) ((Ideal.Quotient.eq_zero_iff_mem).mpr ((hb g).2 hg))

set_option maxHeartbeats 1000000 in
lemma locally_gen (hu : IsUnit (Fintype.card G : A)) (m : Ideal A) (hm : m.IsMaximal)
    (hh : ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) → ∀ x : M, g • x - x ∈ idealSmul m)
    (x : M) : ∃ n : invSubmodule G A M eqv, (n : M) - x ∈ idealSmul m := by
  classical
  obtain ⟨b, hb, hb'⟩ := bump (G := G) m hm
  let H : Subgroup G := stab m
  have hd : Fintype.card H ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have hu' : IsUnit (Fintype.card H : A) := by
    obtain ⟨d, hd⟩ := hd
    exact isUnit_of_dvd_unit ⟨(d : A), by rw [← Nat.cast_mul, hd]⟩ hu
  obtain ⟨u, hu⟩ := hu'
  let y := (↑u⁻¹ : A) • x
  let n : invSubmodule G A M eqv := ⟨∑ g : G, g • (b • y), trace_fixed (b • y)⟩
  let Q := (idealSmul m : Submodule A M).mkQ
  have hz (z : M) : Q z = 0 ↔ z ∈ idealSmul m := Submodule.Quotient.mk_eq_zero _
  have hQ (g : G) : Q (g • (b • y)) = if g ∈ H then Q y else 0 := by
    rw [eqv g b y]
    split_ifs with h
    · have h1 : g • b - 1 ∈ m := by
        have h' := (show ∀ a : A, a ∈ m ↔ g • a ∈ m from h) (b - 1)
        simpa only [smul_sub, smul_one] using h'.mp hb
      have ha := (hz _).mpr (smul_mem_i h1 (g • y))
      have hy := (hz _).mpr (hh g h y)
      rw [sub_smul, one_smul, map_sub, sub_eq_zero] at ha
      rw [map_sub, sub_eq_zero] at hy
      exact ha.trans hy
    · exact (hz _).mpr (smul_mem_i (hb' g h) _)
  refine ⟨n, (hz _).mp ?_⟩
  rw [map_sub, sub_eq_zero]
  change Q (∑ g : G, g • (b • y)) = Q x
  simp only [map_sum, hQ, ← Finset.sum_filter, Finset.sum_const]
  have hc : (Finset.univ.filter (fun g : G => g ∈ H)).card = Fintype.card H := by
    exact (Fintype.card_of_subtype _ (fun g => Finset.mem_filter_univ g)).symm
  rw [hc, ← map_nsmul, ← Nat.cast_smul_eq_nsmul A, ← hu]
  simp [y, smul_smul]

lemma global_gen (K : Submodule A M) (fg : (⊤ : Submodule A M).FG)
    (h : ∀ m : Ideal A, m.IsMaximal → (⊤ : Submodule A M) ≤ K ⊔ m • ⊤) : K = ⊤ := by
  suffices hI : Module.annihilator A (M ⧸ K) = ⊤ by
    apply top_unique
    intro x _
    have h1 : (1 : A) ∈ Module.annihilator A (M ⧸ K) := by rw [hI]; trivial
    have hx := (Module.mem_annihilator.mp h1) (K.mkQ x)
    rw [one_smul] at hx
    exact (Submodule.Quotient.mk_eq_zero K).mp hx
  by_contra hn
  obtain ⟨m, hm, hi⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl (h m hm)
  have hrI : r ∈ Module.annihilator A (M ⧸ K) := by
    apply Module.mem_annihilator.mpr
    intro x
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    exact hr' (Submodule.smul_mem_pointwise_smul y r ⊤ Submodule.mem_top)
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.sub_mem (hi hrI) hr) isUnit_one)

lemma proj_split (ex : IsEquivariant G A M) [Module.Projective A M] (c : R G A)
    (hc : (∑ _g : G, (c : A)) = 1) (D : A ⊗[R G A] N →ₗ[A] M)
    (hD : ∀ (g : G) z, D (ta g z) = g • D z) (hs : Function.Surjective D) :
    ∃ s : M →ₗ[A] A ⊗[R G A] N, Function.RightInverse s D ∧ ∀ (g : G) x, ta g (s x) = s (g • x) := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property D LinearMap.id hs
  have ht' (x) : D (t x) = x := LinearMap.congr_fun ht x
  let F (g : G) (x : M) := (c : A) • ta g (t (g⁻¹ • x))
  let s : M →ₗ[A] A ⊗[R G A] N :=
    { toFun := fun x => ∑ g : G, F g x
      map_add' := fun x y => by simp only [F, smul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [F, RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [ex g⁻¹ a x, map_smul, ta_scalar, smul_inv_smul, smul_comm (c : A) a] }
  refine ⟨s, ?_, ?_⟩
  · intro x
    change D (∑ g : G, F g x) = x
    simp only [F, map_sum, map_smul, hD, ht', smul_inv_smul, ← Finset.sum_smul, hc, one_smul]
  · intro h x
    change ta h (∑ g : G, F g x) = ∑ g : G, F g (h • x)
    rw [map_sum, ← sum_translate h (fun g => F g (h • x))]
    apply Finset.sum_congr rfl
    intro g _
    simp only [F, ta_scalar, c.property h, ← ta_mul, mul_inv_rev, mul_smul, inv_smul_smul]

lemma kempf [Module.Projective A M] (hu : IsUnit (Fintype.card G : A)) (fg : (⊤ : Submodule A M).FG)
    (h : ∀ (m : Ideal A), m.IsMaximal → ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) →
      ∀ x : M, g • x - x ∈ idealSmul m) : Function.Bijective (descentMap G A M eqv) := by
  let D := descentMap G A M eqv
  have hsur : Function.Surjective D := LinearMap.range_eq_top.mp (global_gen D.range fg (by
    intro m hm x _
    obtain ⟨n, hn⟩ := locally_gen eqv hu m hm (h m hm) x
    apply Submodule.mem_sup.mpr
    refine ⟨(n : M), ⟨(1 : A) ⊗ₜ[R G A] n, by simp [D]⟩, x - (n : M), ?_, by abel⟩
    rw [← i_eq, ← neg_sub]
    exact Submodule.neg_mem _ hn))
  obtain ⟨c, hc⟩ := sum_norm hu
  obtain ⟨s, hs, he⟩ := proj_split eqv c hc D (d_equiv eqv) hsur
  have hinj : Function.LeftInverse s D := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      have hsn : ∀ g : G, ta g (s (n : M)) = s (n : M) := fun g => (he g _).trans (congrArg s (n.property g))
      obtain ⟨n', hn'⟩ := fixed_tensor c hc _ hsn
      have hnn : n' = n := by
        apply Subtype.ext
        have hh := congrArg D hn'
        change D ((1 : A) ⊗ₜ[R G A] n') = D (s (n : M)) at hh
        rw [show D (s (n : M)) = (n : M) from hs _] at hh
        simpa [D] using hh
      change s (a • (n : M)) = _
      rw [map_smul, ← hn', hnn, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => simp [hx, hy]
  exact ⟨hinj.injective, hsur⟩
end

open Polynomial
abbrev Two := Multiplicative (Fin 2)
def flip : Two := Multiplicative.ofAdd 1
lemma cases_two (g : Two) : g = 1 ∨ g = flip := by
  change g.toAdd = 0 ∨ g.toAdd = 1
  omega
lemma flip_ne : flip ≠ 1 := by decide
lemma flip_sq : flip * flip = 1 := rfl
lemma card_two : Fintype.card Two = 2 := (Fintype.card_multiplicative _).trans (Fintype.card_fin 2)
abbrev maTwo {T : Type} (f : T → T) (hf : Function.Involutive f) : MulAction Two T where
  smul g x := if g = 1 then x else f x
  one_smul x := by change (if (1 : Two) = 1 then x else f x) = x; simp
  mul_smul g h x := by
    change (if g * h = 1 then x else f x) = (if g = 1 then (if h = 1 then x else f x) else f (if h = 1 then x else f x))
    rcases cases_two g with rfl | rfl <;> rcases cases_two h with rfl | rfl <;> simp [flip_ne, flip_sq, hf x]
section
variable {k : Type} [Field k]
noncomputable def negX : Polynomial k →+* Polynomial k := compRingHom (-X)
lemma negX_sq (p : Polynomial k) : negX (negX p) = p := by
  change (p.comp (-X)).comp (-X) = p
  rw [comp_assoc]
  simp
noncomputable instance pAct : MulSemiringAction Two (Polynomial k) where
  toMulAction := maTwo negX negX_sq
  smul_zero g := by change (if g = 1 then _ else _) = _; split <;> simp
  smul_add g a b := by
    change (if g = 1 then a + b else negX (a+b)) = (if g = 1 then a else negX a) + (if g = 1 then b else negX b)
    split <;> simp [*]
  smul_one g := by change (if g = 1 then _ else _) = _; split <;> simp
  smul_mul g a b := by
    change (if g = 1 then a * b else negX (a*b)) = (if g = 1 then a else negX a) * (if g = 1 then b else negX b)
    split <;> simp [*]
lemma flip_p (p : Polynomial k) : flip • p = negX p := if_neg flip_ne
noncomputable abbrev lAct : DistribMulAction Two (Polynomial k) where
  toMulAction := maTwo (fun x => -negX x) (fun x => by
    change -negX (-negX x) = x
    rw [map_neg, neg_neg, negX_sq])
  smul_zero g := by
    change (if g = 1 then 0 else -negX (0 : Polynomial k)) = 0
    split <;> simp
  smul_add g x y := by
    change (if g = 1 then x+y else -negX (x+y)) =
      (if g = 1 then x else -negX x) + (if g = 1 then y else -negX y)
    split <;> simp [*, add_comm]
lemma negX_zero (p : Polynomial k) : (negX p).eval 0 = p.eval 0 := by
  change (p.comp (-X)).eval 0 = p.eval 0
  simp [eval_comp]
lemma negX_coeff (p : Polynomial k) : (negX p).coeff 1 = -p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, neg_add]
  | monomial n a =>
    change ((monomial n a).comp (-X)).coeff 1 = -(monomial n a).coeff 1
    have hpow : (-1 : Polynomial k)^n = C ((-1 : k)^n) := by simp
    rw [monomial_comp, neg_pow, ← mul_assoc, hpow, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = 1
    · subst n; simp
    · simp [h, Ne.symm h]
lemma eval_mem (p : Polynomial k) : p ∈ Ideal.span ({X} : Set (Polynomial k)) ↔ p.eval 0 = 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
lemma l_eqv : @IsEquivariant Two (Polynomial k) (Polynomial k) _ _ pAct _ _ lAct := by
  intro g p x
  change (if g = 1 then p*x else -negX (p*x)) = (if g = 1 then p else negX p) * (if g = 1 then x else -negX x)
  split <;> simp [*]
lemma l_fg : ∃ s : Finset (Polynomial k), Submodule.span (Polynomial k) (s : Set (Polynomial k)) = ⊤ := by
  classical
  refine ⟨{1}, ?_⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro x _
  exact Submodule.mem_span_singleton.mpr ⟨x, mul_one x⟩
lemma l_bad (hk : (2 : k) ≠ 0) :
    (∀ a : Polynomial k, a ∈ Ideal.span ({X} : Set (Polynomial k)) ↔ flip • a ∈ Ideal.span ({X} : Set (Polynomial k))) ∧
    (@SMul.smul Two (Polynomial k) lAct.toSMul flip 1 - 1) ∉ idealSmul (Ideal.span ({X} : Set (Polynomial k))) := by
  constructor
  · intro a
    simp only [eval_mem, flip_p, negX_zero]
  · let P : Ideal (Polynomial k) := Ideal.span ({X} : Set (Polynomial k))
    have hle : idealSmul (Ideal.span ({X} : Set (Polynomial k))) ≤ (P : Submodule (Polynomial k) (Polynomial k)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, x, rfl⟩
      rw [smul_eq_mul, mul_comm]
      exact P.mul_mem_left x ha
    intro h
    have h' := (eval_mem _).mp (hle h)
    change ((if flip = 1 then (1 : Polynomial k) else -negX 1) - 1).eval 0 = 0 at h'
    rw [if_neg flip_ne] at h'
    simp only [map_one, eval_sub, eval_neg, eval_one] at h'
    apply hk
    linear_combination -h'

noncomputable instance kMod : Module (Polynomial k) (ULift.{0} k) := Module.compHom (ULift.{0} k) (evalRingHom 0)
instance kAct : DistribMulAction Two (ULift.{0} k) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
lemma k_eqv : IsEquivariant Two (Polynomial k) (ULift.{0} k) := by
  intro g p x
  apply ULift.ext
  change p.eval 0 * x.down = (if g = 1 then p else negX p).eval 0 * x.down
  split <;> simp [negX_zero]
lemma k_fg : ∃ s : Finset (ULift.{0} k), Submodule.span (Polynomial k) (s : Set (ULift.{0} k)) = ⊤ := by
  classical
  refine ⟨{ULift.up 1}, ?_⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro x _
  refine Submodule.mem_span_singleton.mpr ⟨C x.down, ?_⟩
  apply ULift.ext
  change (C x.down).eval 0 * 1 = x.down
  simp

set_option maxHeartbeats 2000000 in
lemma k_not_inj (hk : (2 : k) ≠ 0) : ¬ Function.Injective (descentMap Two (Polynomial k) (ULift.{0} k) k_eqv) := by
  let V := ↥(invSubmodule Two (Polynomial k) (ULift.{0} k) k_eqv)
  let n : V := ⟨ULift.up 1, fun _ => rfl⟩
  let S := R Two (Polynomial k)
  have hr (r : S) : (r : Polynomial k).coeff 1 = 0 := by
    have h := congrArg (fun p : Polynomial k => p.coeff 1) (r.property flip)
    change (flip • (r : Polynomial k)).coeff 1 = (r : Polynomial k).coeff 1 at h
    rw [flip_p, negX_coeff] at h
    have hz : (2 : k) * (r : Polynomial k).coeff 1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hz).resolve_left hk
  let B : Polynomial k →ₗ[S] V →ₗ[S] ULift.{0} k :=
    LinearMap.mk₂ S (fun p v => ULift.up (p.coeff 1 * (v : ULift.{0} k).down))
      (fun p q v => by apply ULift.ext; change (p+q).coeff 1 * (v : ULift.{0} k).down = _; rw [coeff_add, add_mul]; try rfl)
      (fun r p v => by
        apply ULift.ext
        change (((r : Polynomial k) * p).coeff 1) * (v : ULift.{0} k).down = (r : Polynomial k).eval 0 * (p.coeff 1 * (v : ULift.{0} k).down)
        rw [mul_coeff_one, hr, coeff_zero_eq_eval_zero]; simp [mul_assoc])
      (fun p u v => by
        apply ULift.ext
        change p.coeff 1 * ((u : ULift.{0} k).down + (v : ULift.{0} k).down) = _
        rw [mul_add]; try rfl)
      (fun r p v => by
        apply ULift.ext
        change p.coeff 1 * ((r : Polynomial k).eval 0 * (v : ULift.{0} k).down) = (r : Polynomial k).eval 0 * (p.coeff 1 * (v : ULift.{0} k).down)
        ring)
  let F := TensorProduct.lift B
  let D := descentMap Two (Polynomial k) (ULift.{0} k) k_eqv
  intro hi
  have hD : D ((X : Polynomial k) ⊗ₜ[S] n) = D 0 := by
    rw [map_zero]
    apply ULift.ext
    change (X : Polynomial k).eval 0 * (1 : k) = 0
    simp
  have he := hi hD
  have hF : (F ((X : Polynomial k) ⊗ₜ[S] n)).down = 1 := by
    change (X : Polynomial k).coeff 1 * 1 = 1
    simp
  rw [he, map_zero] at hF
  exact zero_ne_one hF
end
end OMADescent

open OMADescent Polynomial

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_247154.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; exact criterion ‹_› ‹_›
  · intro G A M _ _ _ _ _ _ _ eqv h
    exact ⟨free_bij eqv h, from_bij eqv (free_bij eqv h)⟩
  · intro G A M _ _ _ _ _ _ _ eqv hu fg hp
    refine ⟨nec, ?_, ?_⟩
    · intro h; exact ⟨kempf eqv hu fg h, from_bij eqv (kempf eqv hu fg h)⟩
    · intro hr
      refine ⟨fun hd m hm g hg => nec hd m g (hr m hm g hg),
        fun h => from_bij eqv (kempf eqv hu fg h)⟩
  · intro k _ hk
    refine ⟨Two, inferInstance, inferInstance, pAct, card_two, ?_, ?_, ?_, ?_⟩
    · intro g c
      rcases cases_two g with rfl | rfl
      · exact one_smul _ _
      · rw [flip_p]; exact C_comp
    · intro g hg
      have he := (cases_two g).resolve_left hg
      rw [he, flip_p]
      exact X_comp
    · refine ⟨Polynomial k, inferInstance, inferInstance, lAct, l_eqv, l_fg, inferInstance, ?_, ?_⟩
      · intro h
        have hs (a : Polynomial k) : OMADescent.flip • a - a ∈ Ideal.span ({X} : Set (Polynomial k)) := by
          rw [eval_mem, eval_sub, flip_p, negX_zero, sub_self]
        exact (l_bad hk).2 (@nec Two (Polynomial k) (Polynomial k) _ _ pAct _ _ lAct h _ OMADescent.flip hs 1)
      · exact ⟨OMADescent.flip, 1, (l_bad hk).1, (l_bad hk).2⟩
    · refine ⟨ULift.{0} k, inferInstance, kMod, kAct, k_eqv, k_fg, ?_, ?_⟩
      · intro m _ g _ x
        change x - x ∈ idealSmul m
        rw [sub_self]
        exact Submodule.zero_mem _
      · intro h
        have hu : IsUnit (Fintype.card Two : Polynomial k) := by
          rw [card_two]
          change IsUnit (2 : Polynomial k)
          simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hk).map (C : k →+* Polynomial k)
        exact k_not_inj hk ((criterion k_eqv hu).mp h).1