import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

section
-- direct limit
open IsLocalRing Polynomial MvPolynomial

universe u v w

namespace DirectSummand

section DirectLimitFlat

variable {R : Type u} [CommRing R]
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]

noncomputable abbrev ringDirectLimitAlgebra :
    Algebra R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) :=
  ((Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) (Classical.arbitrary ι)).comp
    (algebraMap R (G (Classical.arbitrary ι)))).toAlgebra

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_algebraMap (i : ι) (r : R) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r) =
      algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := by
  let _ := ringDirectLimitAlgebra G f
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  calc Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)
      = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i k hik) (algebraMap R (G i) r)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hik _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k (algebraMap R (G k) r) := by
        rw [(f i k hik).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i₀ k hi₀k) (algebraMap R (G i₀) r)) := by
        rw [(f i₀ k hi₀k).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i₀ (algebraMap R (G i₀) r) :=
        Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hi₀k _
    _ = algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := rfl

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_smul (i : ι) (r : R) (x : G i) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (r • x) =
      r • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i x := by
  let _ := ringDirectLimitAlgebra G f
  dsimp only
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringDirectLimit_of_algebraMap G f i r]

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in

lemma ringDirectLimit_exists_common_stage :
    ∀ {l : ℕ} (x : Fin l → Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)),
      ∃ (i : ι) (y : Fin l → G i),
        ∀ a : Fin l, Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) = x a
  | 0, _ => ⟨Classical.arbitrary ι, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, x => by
    obtain ⟨i₁, y₁, hy₁⟩ :=
      ringDirectLimit_exists_common_stage (fun a : Fin l ↦ x a.castSucc)
    obtain ⟨i₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (x (Fin.last l))
    obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, Fin.snoc (fun a ↦ f i₁ k h₁k (y₁ a)) (f i₂ k h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom)
        h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) h₁k
        (y₁ b)).trans (hy₁ b)

theorem flat_ringDirectLimit [∀ i, Module.Flat R (G i)] :
    let _ := ringDirectLimitAlgebra G f
    Module.Flat R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) := by
  let _ := ringDirectLimitAlgebra G f
  refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
  obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f x
  have hzero : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
      (∑ a : Fin l, r a • y a) = 0 := by
    rw [map_sum]
    simpa only [ringDirectLimit_of_smul G f i, hy] using hrx
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hj' : ∑ a : Fin l, r a • (f i j hij (y a)) = 0 := by
    have hj1 : f i j hij (∑ a : Fin l, r a • y a) = 0 := hj
    simpa only [map_sum, map_smul] using hj1
  obtain ⟨m, c, z, hz, hrc⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R (G j)) hj'
  refine ⟨m, c, fun b ↦ Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b),
    fun a ↦ ?_, hrc⟩
  calc x a = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) := (hy a).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (f i j hij (y a)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (∑ b, c a b • z b) := by
        rw [show f i j hij (y a) = ∑ b, c a b • z b from hz a]
    _ = ∑ b, c a b • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ringDirectLimit_of_smul G f j (c a b) (z b)

end DirectLimitFlat

end DirectSummand
end

section
-- PrismLimit
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand

section PrismLimitAndPerfection

variable {p : ℕ} [Fact p.Prime] {S₀ : Type u} [CommRing S₀]
noncomputable def frobTrans {B : Type u} [CommRing B] [CharP B p] (i j : ℕ) (_ : i ≤ j) :
    B →+* B :=
  (frobenius B p).comp^[j - i] (RingHom.id B)

lemma frobTrans_apply {B : Type u} [CommRing B] [CharP B p] {i j : ℕ} (h : i ≤ j) (b : B) :
    frobTrans (p := p) i j h b = b ^ (p ^ (j - i)) := by
  have hgen : ∀ (k : ℕ) (x : B), ((frobenius B p).comp^[k] (RingHom.id B)) x = x ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', RingHom.comp_apply, ih, frobenius_def, pow_succ, pow_mul]
  exact hgen (j - i) b

instance instDirectedSystemFrobTrans {B : Type u} [CommRing B] [CharP B p] :
    DirectedSystem (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) where
  map_self i x := by rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
  map_map i j k hij hjk x := by
    rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
      Nat.sub_add_sub_cancel hjk hij]

section
variable (p)

abbrev ColimPerf (B : Type u) [CommRing B] [CharP B p] : Type u :=
  Ring.DirectLimit (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h)

end

noncomputable def colimPerfOf {B : Type u} [CommRing B] [CharP B p] (n : ℕ) :
    B →+* ColimPerf p B :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) n

lemma colimPerf_perfectRing {B : Type u} [CommRing B] [CharP B p] [Nontrivial (ColimPerf p B)] :
    CharP (ColimPerf p B) p ∧ PerfectRing (ColimPerf p B) p := by
  have hchar : CharP (ColimPerf p B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (colimPerfOf (p := p) (B := B) 0), CharP.cast_eq_zero B p, map_zero])
  refine ⟨hchar, ?_⟩
  have hbi : Function.Bijective (frobenius (ColimPerf p B) p) := by
    constructor
    · intro x y hxy
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      obtain ⟨m, b, rfl⟩ := Ring.DirectLimit.exists_of y
      let k := max n m
      have ha : colimPerfOf (p := p) n a =
          colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left _ _) a) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_left n m) a).symm
      have hb : colimPerfOf (p := p) m b =
          colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right _ _) b) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_right n m) b).symm
      change colimPerfOf (p := p) n a = colimPerfOf (p := p) m b
      rw [ha, hb]
      have hxy' : frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left n m) a)) =
          frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right n m) b)) := by
        rw [← ha, ← hb]; exact hxy
      set a' := frobTrans (p := p) n k (le_max_left n m) a
      set b' := frobTrans (p := p) m k (le_max_right n m) b
      have h0 : colimPerfOf (p := p) k ((a' - b') ^ p) = 0 := by
        rw [sub_pow_char, map_sub, map_pow, map_pow]
        exact sub_eq_zero.mpr hxy'
      obtain ⟨l, hkl, hl⟩ := Ring.DirectLimit.of.zero_exact h0
      rw [frobTrans_apply] at hl
      have hl' : frobTrans (p := p) k (l + 1) (by omega) (a' - b') = 0 := by
        rw [frobTrans_apply, show l + 1 - k = 1 + (l - k) by omega, pow_add, pow_one, pow_mul]
        exact hl
      have hsub : colimPerfOf (p := p) k (a' - b') = 0 := by
        change Ring.DirectLimit.of (fun _ : ℕ ↦ B)
          (fun i j h ↦ frobTrans (p := p) i j h) k (a' - b') = 0
        rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (show k ≤ l + 1 by omega) (a' - b'),
          hl', map_zero]
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    · intro x
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      refine ⟨colimPerfOf (p := p) (n + 1) a, ?_⟩
      rw [frobenius_def, ← map_pow]
      have hstep : a ^ p = frobTrans (p := p) n (n + 1) (Nat.le_succ n) a := by
        rw [frobTrans_apply, Nat.add_sub_cancel_left, pow_one]
      rw [hstep]
      exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
        (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.le_succ n) a
  exact ⟨hbi⟩

lemma colimPerf_regular {B : Type u} [CommRing B] [CharP B p] {t : B} (ht : IsSMulRegular B t) :
    IsSMulRegular (ColimPerf p B) (colimPerfOf (p := p) 0 t) := by
  intro x y hxy
  have h0 : colimPerfOf (p := p) 0 t * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  obtain ⟨n, b, hb⟩ := Ring.DirectLimit.exists_of (x - y)
  rw [← hb] at h0 ⊢
  have ht_n : colimPerfOf (p := p) 0 t = colimPerfOf (p := p) n (t ^ (p ^ n)) := by
    have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
      (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.zero_le n) t
    rw [frobTrans_apply, Nat.sub_zero] at this
    exact this.symm
  rw [ht_n] at h0
  change colimPerfOf (p := p) n (t ^ (p ^ n)) * colimPerfOf (p := p) n b = 0 at h0
  rw [← map_mul] at h0
  obtain ⟨m, hnm, hm⟩ := Ring.DirectLimit.of.zero_exact h0
  rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hnm] at hm
  have hbm : b ^ (p ^ (m - n)) = 0 :=
    (ht.pow (p ^ m)) (by simpa only [smul_eq_mul, mul_zero] using hm)
  rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
    (f := fun i j h ↦ frobTrans (p := p) i j h) hnm b, frobTrans_apply, hbm, map_zero]

noncomputable def principalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    Subring (∀ k : ℕ, S₁ ⧸ Ideal.span {t ^ k}) where
  carrier := { x | ∀ k : ℕ, Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))) (x (k + 1)) = x k }
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

noncomputable def toPrincipalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    S₁ →+* principalCompletion t where
  toFun s := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) s, fun _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)

noncomputable def principalCompletionProj {S₁ : Type u} [CommRing S₁] (t : S₁) (k : ℕ) :
    principalCompletion t →+* S₁ ⧸ Ideal.span {t ^ k} :=
  (Pi.evalRingHom (fun k ↦ S₁ ⧸ Ideal.span {t ^ k}) k).comp (principalCompletion t).subtype

lemma principalCompletion_properties {S₁ : Type u} [CommRing S₁] [CharP S₁ p] [PerfectRing S₁ p]
    {t : S₁} (ht : IsSMulRegular S₁ t) [Nontrivial (S₁ ⧸ Ideal.span {t})] :
    let S := principalCompletion t
    let tS : S := toPrincipalCompletion t t
    Nontrivial S ∧ CharP S p ∧ PerfectRing S p ∧ IsSMulRegular S tS ∧
    IsAdicComplete (Ideal.span {tS}) S ∧
    (∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k}) := by
  dsimp only
  let S := principalCompletion t
  let tS : S := toPrincipalCompletion t t
  let fac {m n : ℕ} (h : m ≤ n) : (S₁ ⧸ Ideal.span {t ^ n}) →+* (S₁ ⧸ Ideal.span {t ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h))
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : S), fac h (x.1 n) = x.1 m := by
    intro m n h x
    induction h with
    | refl =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 m)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← x.2 n]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 (n + 1))
      rw [← hs]; rfl

  have hproj : ∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k} := by
    intro k
    constructor
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨toPrincipalCompletion t s, rfl⟩
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        have hdiv : ∀ n : ℕ, ∃ s : S₁,
            Ideal.Quotient.mk (Ideal.span {t ^ (n + k)}) (t ^ k * s) = x.1 (n + k) := by
          intro n
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (n + k))
          have h0 : fac (Nat.le_add_left k n) (x.1 (n + k)) = 0 := by
            rw [hcompat_le (Nat.le_add_left k n) x]; exact hx
          rw [← ha] at h0
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ha]⟩
        let y : S := ⟨fun n ↦ Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n)),
          fun n ↦ by
            change Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
            have hstep := hcompat_le (show n + k ≤ (n + 1) + k by omega) x
            rw [← Classical.choose_spec (hdiv (n + 1)), ← Classical.choose_spec (hdiv n)] at hstep
            change Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv n)) at hstep
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hstep ⊢
            obtain ⟨c, hc⟩ := hstep
            refine ⟨c, ?_⟩
            have hc' : t ^ k * (Classical.choose (hdiv (n + 1)) - Classical.choose (hdiv n)) =
                t ^ k * (t ^ n * c) := by
              rw [mul_sub, hc, ← mul_assoc, ← pow_add, add_comm]
            exact ht.pow k (by simpa only [smul_eq_mul] using hc')⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
        rw [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
        change x.1 n = Ideal.Quotient.mk (Ideal.span {t ^ n}) t ^ k *
            Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
        rw [← map_pow, ← map_mul]
        have hstep := hcompat_le (Nat.le_add_right n k) x
        rw [← Classical.choose_spec (hdiv n)] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) t ^ k = 0
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

  have hnt : Nontrivial S := by
    have hsurj1 := (hproj 1).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t})
    have heq1 : Ideal.span {t ^ 1} = Ideal.span {t} := by rw [pow_one]
    obtain ⟨x, hx⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm a)
    obtain ⟨y, hy⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm b)
    exact ⟨⟨x, y, fun hxy ↦
      hab ((Ideal.quotEquivOfEq heq1.symm).injective (by rw [← hx, ← hy, hxy]))⟩⟩
  have hchar : CharP S p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (toPrincipalCompletion t), CharP.cast_eq_zero S₁ p, map_zero])

  have hreg : IsSMulRegular S tS := by
    intro x y hxy
    have h0 : tS * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (k + 1))
    have h1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t * a) = 0 := by
      rw [map_mul, ha]
      exact congrArg (fun z : S ↦ z.1 (k + 1)) h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have ha_dvd : t ^ k ∣ a := ⟨c, ht (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using hc)⟩
    rw [← (x - y).2 k, ← ha]
    change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)

  have hperf : PerfectRing S p := by
    have hdvd_pow_p : ∀ (k : ℕ) (a : S₁), t ^ (p * k) ∣ a ^ p → t ^ k ∣ a := by
      intro k a ha
      obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := surjective_frobenius S₁ p b
      rw [frobenius_def] at hc
      refine ⟨c, injective_frobenius S₁ p ?_⟩
      rw [frobenius_def, frobenius_def, mul_pow, ← pow_mul, mul_comm k p, hc, hb]
    have hbi : Function.Bijective (frobenius S p) := by
      constructor
      · intro x y hxy
        have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char]; exact sub_eq_zero.mpr hxy
        suffices x - y = 0 from sub_eq_zero.mp this
        refine Subtype.ext (funext fun k ↦ ?_)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (p * k))
        have hap : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (a ^ p) = 0 := by
          rw [map_pow, ha]
          exact congrArg (fun z : S ↦ z.1 (p * k)) h0
        have ha_dvd : t ^ k ∣ a :=
          hdvd_pow_p k a (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hap))
        rw [← hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) (x - y), ← ha]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)
      · intro x
        let yk (k : ℕ) : S₁ := Classical.choose (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        have hyk (k : ℕ) : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) = x.1 (p * k) :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        let zk (k : ℕ) : S₁ := (_root_.frobeniusEquiv S₁ p).symm (yk k)
        have hzk_p (k : ℕ) : (zk k) ^ p = yk k := frobeniusEquiv_symm_pow_p S₁ p (yk k)
        let z : S := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k), fun k ↦ by
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k)
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine hdvd_pow_p k (zk (k + 1) - zk k) ?_
          rw [sub_pow_char, hzk_p, hzk_p]
          have hstep := hcompat_le (Nat.mul_le_mul_left p (Nat.le_succ k)) x
          rw [← hyk (k + 1), ← hyk k] at hstep
          change Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep
          exact hstep⟩
        refine ⟨z, Subtype.ext (funext fun k ↦ ?_)⟩
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k) ^ p = x.1 k
        rw [← map_pow, hzk_p]
        have hstep := hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) x
        rw [← hyk k] at hstep
        exact hstep
    exact ⟨hbi⟩

  have hcomp : IsAdicComplete (Ideal.span {tS}) S := by
    have : IsHausdorff (Ideal.span {tS}) S := ⟨fun x hx ↦ by
      refine Subtype.ext (funext fun k ↦ ?_)
      have hk := hx k
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow] at hk
      rw [← (hproj k).2] at hk
      exact hk⟩
    have : IsPrecomplete (Ideal.span {tS}) S := ⟨fun f hf ↦ by
      let L : S := ⟨fun k ↦ (f k).1 k, fun k ↦ by
        have hfk := hf (Nat.le_succ k)
        rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero] at hfk
        rw [(f (k + 1)).2 k]
        exact hfk.symm⟩
      refine ⟨L, fun k ↦ ?_⟩
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero]
      rfl⟩
    exact {}
  exact ⟨hnt, hchar, hperf, hreg, hcomp, hproj⟩

end PrismLimitAndPerfection

section LiftFaithfullyFlat

variable {p : ℕ} [Fact p.Prime]

private lemma tensorQuotMod_bijective {R R' T T' : Type u}
    [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    [Algebra R R'] [Algebra R T] [Algebra T T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] [IsScalarTower R T T']
    (hqR : Function.Surjective (algebraMap R R'))
    (hqT : Function.Surjective (algebraMap T T'))
    (hkerT : RingHom.ker (algebraMap T T') = (RingHom.ker (algebraMap R R')).map (algebraMap R T))
    (M : Type u) [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M] :
    let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                dsimp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    Function.Bijective fwd := by
  dsimp only
  let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
            map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun r t ↦ by
              dsimp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            TensorProduct.smul_tmul'] }

  let instModR' : Module R' (M ⊗[R] T) := TensorProduct.leftModule
  have hkill : ∀ (m : M) (x : T), x ∈ RingHom.ker (algebraMap T T') →
      ∀ y : T, m ⊗ₜ[R] (y * x) = 0 := by
    intro m x hx
    rw [hkerT] at hx
    refine Submodule.span_induction (p := fun z _ ↦ ∀ y : T, m ⊗ₜ[R] (y * z) = 0)
      ?_ (fun y ↦ by rw [mul_zero, TensorProduct.tmul_zero])
      (fun a b _ _ ha hb y ↦ by rw [mul_add, TensorProduct.tmul_add, ha y, hb y, add_zero])
      (fun a b _ hb y ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hb (y * a)) hx
    rintro _ ⟨r, hr, rfl⟩ y
    change algebraMap R R' r = 0 at hr
    rw [mul_comm y (algebraMap R T r), ← Algebra.smul_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← IsScalarTower.algebraMap_smul R' r m, hr, zero_smul,
      TensorProduct.zero_tmul]
  have hwell : ∀ (m : M) (t₁ t₂ : T), algebraMap T T' t₁ = algebraMap T T' t₂ →
      m ⊗ₜ[R] t₁ = m ⊗ₜ[R] t₂ := by
    intro m t₁ t₂ h12
    have hdiff : t₁ - t₂ ∈ RingHom.ker (algebraMap T T') := by
      rw [RingHom.mem_ker, map_sub, h12, sub_self]
    have h0 := hkill m (t₁ - t₂) hdiff 1
    rw [one_mul, TensorProduct.tmul_sub, sub_eq_zero] at h0
    exact h0
  let liftT (t' : T') : T := Classical.choose (hqT t')
  have hliftT (t' : T') : algebraMap T T' (liftT t') = t' := Classical.choose_spec (hqT t')
  let bwd : M ⊗[R'] T' →ₗ[R'] M ⊗[R] T :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t' ↦ m ⊗ₜ[R] liftT t'
            map_add' := fun t₁' t₂' ↦ by
              rw [← TensorProduct.tmul_add]
              exact hwell m _ _ (by rw [map_add, hliftT, hliftT, hliftT])
            map_smul' := fun r' t' ↦ by
              obtain ⟨r, rfl⟩ := hqR r'
              have h1 : m ⊗ₜ[R] liftT (algebraMap R R' r • t') = m ⊗ₜ[R] (r • liftT t') :=
                hwell m _ _ (by
                  rw [hliftT, Algebra.smul_def, Algebra.smul_def, map_mul,
                    ← IsScalarTower.algebraMap_apply R T T',
                    IsScalarTower.algebraMap_apply R R' T', hliftT])
              rw [h1, TensorProduct.tmul_smul]
              change (r • m) ⊗ₜ[R] liftT t' = (algebraMap R R' r • m) ⊗ₜ[R] liftT t'
              rw [IsScalarTower.algebraMap_smul] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t' ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r' m ↦ LinearMap.ext fun t' ↦ by
          change (r' • m) ⊗ₜ[R] liftT t' = r' • (m ⊗ₜ[R] liftT t')
          rfl }
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t =>
      change m ⊗ₜ[R] liftT (algebraMap T T' t) = m ⊗ₜ[R] t
      exact hwell m _ _ (hliftT _)
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t' =>
      change m ⊗ₜ[R'] algebraMap T T' (liftT t') = m ⊗ₜ[R'] t'
      rw [hliftT]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

lemma flat_mod_pow_of_flat_mod_one {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hflat1 : Module.Flat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.Flat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  induction N with
  | zero =>
    have h1 : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by
      rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr h1
    exact Module.Flat.iff_rTensor_injective'.mpr fun I ↦
      have : Subsingleton (I ⊗[A ⧸ Ideal.span {t ^ 0}]
          (A' ⧸ (Ideal.span {t ^ 0}).map (algebraMap A A'))) :=
        Module.subsingleton (A ⧸ Ideal.span {t ^ 0}) _
      Function.injective_of_subsingleton _
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      exact hflat1

    let R := A ⧸ Ideal.span {t ^ (k + 1)}
    let R' := A ⧸ Ideal.span {t ^ k}
    let R₀ := A ⧸ Ideal.span {t}
    let T := A' ⧸ (Ideal.span {t ^ (k + 1)}).map (algebraMap A A')
    let T' := A' ⧸ (Ideal.span {t ^ k}).map (algebraMap A A')
    let T₀ := A' ⧸ (Ideal.span {t}).map (algebraMap A A')
    have hmap_span (m : ℕ) : (Ideal.span {t ^ m}).map (algebraMap A A') =
        Ideal.span {algebraMap A A' t ^ m} := by
      rw [Ideal.map_span, Set.image_singleton, map_pow]
    have hmap_span1 : (Ideal.span {t}).map (algebraMap A A') = Ideal.span {algebraMap A A' t} := by
      rw [Ideal.map_span, Set.image_singleton]
    let qR : R →+* R' := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k)))
    let qR₀ : R →+* R₀ := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k)))
    let qT : T →+* T' := Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))))
    let qT₀ : T →+* T₀ := Ideal.Quotient.factor
      (Ideal.map_mono
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k))))
    let _ : Algebra R R' := qR.toAlgebra
    let _ : Algebra R R₀ := qR₀.toAlgebra
    let _ : Algebra T T' := qT.toAlgebra
    let _ : Algebra T T₀ := qT₀.toAlgebra
    let _ : Algebra R T' := (qT.comp (algebraMap R T)).toAlgebra
    let _ : Algebra R T₀ := (qT₀.comp (algebraMap R T)).toAlgebra
    have _ : IsScalarTower R R' T' := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R R₀ T₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower R T T₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

    let mR : R₀ →ₗ[R] R :=
      { toFun := Quotient.lift
          (fun a : A ↦ Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {t} := (Ideal.span {t}).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (t ^ k * a) + Ideal.Quotient.mk _ (t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (t ^ k * (c * a)) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmR_inj : Function.Injective mR := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a) =
        Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = t * c := hAt.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hab⟩)
    let mT : T₀ →ₗ[R] T :=
      { toFun := Quotient.lift (fun a : A' ↦ Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {algebraMap A A' t} := by
              rw [← hmap_span1]
              exact ((Ideal.span {t}).map (algebraMap A A')).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [hmap_span, ← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) +
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          dsimp only [RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' c * a)) =
            Ideal.Quotient.mk _ (algebraMap A A' c) *
              Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmT_inj : Function.Injective mT := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) =
        Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem, hmap_span,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = algebraMap A A' t * c := hA't.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (by rw [hmap_span1]; exact Ideal.mem_span_singleton.mpr ⟨c, hab⟩)

    have hker_qT : RingHom.ker (algebraMap T T') =
        (RingHom.ker (algebraMap R R')).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have htk : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k) ∈
            RingHom.ker (algebraMap R R') := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) htk
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ (t ^ k)) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' (t ^ k))
          rw [map_pow, ← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T',
          IsScalarTower.algebraMap_apply R R' T', RingHom.mem_ker.mp hr, map_zero]
    have hker_qT₀ : RingHom.ker (algebraMap T T₀) =
        (RingHom.ker (algebraMap R R₀)).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span1, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have ht1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) t ∈
            RingHom.ker (algebraMap R R₀) := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) ht1
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ t) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' t)
          rw [← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T₀,
          IsScalarTower.algebraMap_apply R R₀ T₀, RingHom.mem_ker.mp hr, map_zero]
    have hqR_surj : Function.Surjective (algebraMap R R') := Ideal.Quotient.factor_surjective _
    have hqR₀_surj : Function.Surjective (algebraMap R R₀) := Ideal.Quotient.factor_surjective _
    have hqT_surj : Function.Surjective (algebraMap T T') := Ideal.Quotient.factor_surjective _
    have hqT₀_surj : Function.Surjective (algebraMap T T₀) := Ideal.Quotient.factor_surjective _

    refine Module.Flat.iff_rTensor_injective'.mpr fun I ↦ ?_

    let I' : Ideal R' := I.map qR
    let J : Ideal R₀ :=
      { carrier := { a : R₀ | mR a ∈ I }
        add_mem' := fun ha hb ↦ by change mR _ ∈ I; rw [map_add]; exact I.add_mem ha hb
        zero_mem' := by change mR 0 ∈ I; rw [map_zero]; exact I.zero_mem
        smul_mem' := fun r₀ a ha ↦ by
          obtain ⟨r, rfl⟩ := hqR₀_surj r₀
          change mR _ ∈ I
          rw [IsScalarTower.algebraMap_smul, map_smul]
          exact I.smul_mem r ha }
    let f : J →ₗ[R] I :=
      { toFun := fun a ↦ ⟨mR a.1, a.2⟩
        map_add' := fun a b ↦ Subtype.ext (map_add mR a.1 b.1)
        map_smul' := fun r a ↦ Subtype.ext (map_smul mR r a.1) }
    let g : I →ₗ[R] I' :=
      { toFun := fun x ↦ ⟨qR x.1, Ideal.mem_map_of_mem qR x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add qR x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          change qR (r * x.1) = qR r * qR x.1; rw [map_mul]) }
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective qR hqR_surj).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hfg_exact : Function.Exact f g := by
      intro ⟨x, hx⟩
      constructor
      · intro hgx
        have hq0 : qR x = 0 := congrArg Subtype.val hgx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at hq0
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
        exact ⟨⟨Ideal.Quotient.mk (Ideal.span {t}) b, hx⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨a, ha⟩, heq⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hx_eq : x = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) :=
          (congrArg Subtype.val heq).symm
        apply Subtype.ext
        change qR x = 0
        rw [hx_eq]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (t ^ k * b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
    have htexact : Function.Exact (f.rTensor T) (g.rTensor T) :=
      rTensor_exact T hfg_exact hg_surj

    let φ : I ⊗[R] T →ₗ[R] T := (TensorProduct.lid R T).toLinearMap.comp (I.subtype.rTensor T)
    let ψJ : J ⊗[R] T →ₗ[R] J ⊗[R₀] T₀ :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R₀] algebraMap T T₀ t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T₀,
                  IsScalarTower.algebraMap_apply R R₀ T₀, ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let ψI' : I' ⊗[R] T →ₗ[R] I' ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let α : J ⊗[R] T →ₗ[R] T₀ :=
      (((TensorProduct.lid R₀ T₀).toLinearMap.comp (J.subtype.rTensor T₀)).restrictScalars R).comp
        ψJ
    let β : I' ⊗[R] T →ₗ[R] T' :=
      (((TensorProduct.lid R' T').toLinearMap.comp (I'.subtype.rTensor T')).restrictScalars R).comp
        ψI'
    have hα_inj : Function.Injective α := by
      have hψJ := (tensorQuotMod_bijective hqR₀_surj hqT₀_surj hker_qT₀ J).1
      have hflat0 := (Module.Flat.iff_rTensor_injective'.mp hflat1) J
      exact ((TensorProduct.lid R₀ T₀).injective.comp hflat0).comp hψJ
    have hβ_inj : Function.Injective β := by
      have hψI' := (tensorQuotMod_bijective hqR_surj hqT_surj hker_qT I').1
      have hflatk := (Module.Flat.iff_rTensor_injective'.mp ih) I'
      exact ((TensorProduct.lid R' T').injective.comp hflatk).comp hψI'

    have hsq1 : ∀ y : J ⊗[R] T, mT (α y) = φ (f.rTensor T y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t}) b := hb.symm
        change mT (a.1 • algebraMap T T₀ (Ideal.Quotient.mk _ c)) =
          mR a.1 • Ideal.Quotient.mk _ c
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' b * c)) =
          Ideal.Quotient.mk _ (algebraMap A A' (t ^ k * b)) * Ideal.Quotient.mk _ c
        rw [← map_mul]
        congr 1
        rw [map_mul, map_pow, mul_assoc]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    have hsq2 : ∀ z : I ⊗[R] T, qT (φ z) = β (g.rTensor T z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) b := hb.symm
        change qT (a.1 • Ideal.Quotient.mk _ c) =
          qR a.1 • qT (Ideal.Quotient.mk _ c)
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c) =
          Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c
        rw [map_mul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hβ0 : β (g.rTensor T z) = 0 := by rw [← hsq2, hz, map_zero]
      have hg0 : g.rTensor T z = 0 := hβ_inj (hβ0.trans (map_zero β).symm)
      obtain ⟨y, rfl⟩ := (htexact z).mp hg0
      have hm0 : mT (α y) = 0 := by rw [hsq1, hz]
      have hα0 : α y = 0 := hmT_inj (hm0.trans (map_zero mT).symm)
      have hy0 : y = 0 := hα_inj (hα0.trans (map_zero α).symm)
      rw [hy0, map_zero]
    exact fun x₁ x₂ h ↦
      hφ_inj (by dsimp only [φ]; rw [LinearMap.comp_apply, LinearMap.comp_apply, h])

theorem faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  have hflat := flat_mod_pow_of_flat_mod_one hAt hA't hff1.toFlat N
  rcases eq_or_ne N 0 with rfl | hN0
  · have htop : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr htop
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI ↦ ?_⟩
    exact (hI (Subsingleton.elim I ⊤)).elim
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI

  have ht_mem : Ideal.Quotient.mk (Ideal.span {t ^ N}) t ∈ m := by
    apply hm_max.isPrime.mem_of_pow_mem N
    rw [← map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span {t ^ N}) (t ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]
    exact m.zero_mem
  let qR : (A ⧸ Ideal.span {t ^ N}) →+* (A ⧸ Ideal.span {t}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0))
  let qT : (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) →+*
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A')) :=
    Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0)))
  let m₀ : Ideal (A ⧸ Ideal.span {t}) := m.map qR
  have hm₀_ne_top : m₀ ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective qR
      (Ideal.Quotient.factor_surjective _)] at htop
    obtain ⟨x, hxm, hx1⟩ := htop
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {t}) a = 1 at hx1
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {t})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have h1 : (1 : A ⧸ Ideal.span {t ^ N}) =
        Ideal.Quotient.mk (Ideal.span {t ^ N}) a -
        Ideal.Quotient.mk (Ideal.span {t ^ N}) c * Ideal.Quotient.mk (Ideal.span {t ^ N}) t := by
      rw [← map_mul, ← map_sub, ← map_one (Ideal.Quotient.mk (Ideal.span {t ^ N}))]
      congr 1; linear_combination -hc
    have h1m : (1 : A ⧸ Ideal.span {t ^ N}) ∈ m := by
      rw [h1]; exact m.sub_mem hxm (m.mul_mem_left _ ht_mem)
    exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

  have h1_mem : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      I • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) := by rw [hIT]; trivial
  have h1_m : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      m • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) :=
    Submodule.smul_mono_left hIm h1_mem
  have hm₀_top : m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hqT_1 : qT 1 ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      refine Submodule.smul_induction_on
        (p := fun z ↦ qT z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))))
        h1_m (fun r hr z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm : qT (r • z) = qR r • qT z := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b) =
          Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b
        rw [map_mul]; rfl
      rw [hcomm]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem qR hr) trivial
    rw [map_one] at hqT_1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmul_mem : ∀ z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))),
        Ideal.Quotient.mk _ b * z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      intro z hz
      refine Submodule.smul_induction_on hz
        (fun r₀ hr₀ w _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r₀ w, mul_left_comm, ← Algebra.smul_def r₀ (Ideal.Quotient.mk _ b * w)]
      exact Submodule.smul_mem_smul hr₀ trivial
    simpa only [mul_one] using hmul_mem 1 hqT_1
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mp hff1).2 m₀ hm₀_ne_top hm₀_top

end LiftFaithfullyFlat

end DirectSummand
end

section
-- perfect complete
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]
lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT

lemma faithfullyFlat_of_free_nonempty {R S : Type u} {ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Nonempty ι] (e : (ι →₀ R) ≃ₗ[R] S) :
    Module.FaithfullyFlat R S := by
  have hfree : Module.Free R S := Module.Free.of_equiv e
  have hflat : Module.Flat R S := inferInstance
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  have hcoord : ∀ c ∈ I • (⊤ : Submodule R (ι →₀ R)), ∀ i : ι, c i ∈ I := by
    intro c hc
    refine Submodule.smul_induction_on hc (fun r hr z _ i ↦ ?_)
      (fun c₁ c₂ h₁ h₂ i ↦ I.add_mem (h₁ i) (h₂ i))
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  have hfree_top : I • (⊤ : Submodule R (ι →₀ R)) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hec : e c ∈ I • (⊤ : Submodule R S) := by rw [hIT]; trivial
    have hmap : e.symm (e c) ∈ I • (⊤ : Submodule R (ι →₀ R)) :=
      Submodule.smul_induction_on
        (p := fun y ↦ e.symm y ∈ I • (⊤ : Submodule R (ι →₀ R))) hec
        (fun r hr z _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hr trivial)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    simpa only [LinearEquiv.symm_apply_apply] using hmap
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h1I : (1 : R) ∈ I := by
    have hs : Finsupp.single i0 (1 : R) ∈ I • (⊤ : Submodule R (ι →₀ R)) := by
      rw [hfree_top]; trivial
    simpa only [Finsupp.single_eq_same] using hcoord _ hs i0
  exact hI ((Ideal.eq_top_iff_one I).mpr h1I)

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_perfect_complete_of_prismBase {S₀ B : Type u} [CommRing S₀] [CharP S₀ p]
    [PerfectRing S₀ p] [CommRing B] [CharP B p] [Algebra S₀ B] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (hξ₀_reg : IsSMulRegular S₀ ξ₀)
    (hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀))
    (hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Nontrivial S) (_ : CharP S p) (_ : PerfectRing S p)
      (toS : B →+* S),
      let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
      let _ : Algebra S₀ S := ι_S.toAlgebra
      IsSMulRegular S (ι_S ξ₀) ∧
      IsAdicComplete (Ideal.span {ι_S ξ₀}) S ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
  let ι_B : S₀ →+* B := algebraMap S₀ B
  have hB_ff_all : ∀ N : ℕ, Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀ ^ N})
      (B ⧸ (Ideal.span {ξ₀ ^ N}).map ι_B) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hξ₀_reg hB_reg hB_ff1
  let S₁ := ColimPerf p B
  let t₁ : S₁ := colimPerfOf (p := p) 0 (ι_B ξ₀)
  have hS₁_reg : IsSMulRegular S₁ t₁ := colimPerf_regular (p := p) hB_reg
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  let G (n : ℕ) := B ⧸ Ideal.span {ι_B ξ₀ ^ (p ^ n)}
  let frobS₀Pow (n : ℕ) : S₀ ≃+* S₀ :=
    (_root_.frobeniusEquiv S₀ p).trans^[n] (RingEquiv.refl S₀)
  have hfrobS₀Pow_apply : ∀ (n : ℕ) (s : S₀), frobS₀Pow n s = s ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro s; simp [frobS₀Pow]
    | succ n ih =>
      intro s
      have hstep : frobS₀Pow (n + 1) s = frobS₀Pow n (s ^ p) := by
        simp [frobS₀Pow, Function.iterate_succ_apply', frobenius_def]
      rw [hstep, ih, ← pow_mul, mul_comm, ← pow_succ]
  let algR₀G (n : ℕ) : Algebra R₀ (G n) :=
    (Ideal.Quotient.lift (Ideal.span {ξ₀})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})).comp
        (ι_B.comp (frobS₀Pow n).toRingHom))
      fun s hs ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
          (ι_B (frobS₀Pow n (ξ₀ * c))) = 0
        rw [hfrobS₀Pow_apply, mul_pow, map_mul, map_pow, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
            ι_B ξ₀ ^ p ^ n ∈ Ideal.span {ι_B ξ₀ ^ p ^ n}), zero_mul]).toAlgebra
  have hG_trans_well (i j : ℕ) (hij : i ≤ j) :
      ∀ b ∈ Ideal.span {ι_B ξ₀ ^ (p ^ i)},
        Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
          (frobTrans (p := p) i j hij b) = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let fG (i j : ℕ) (hij : i ≤ j) : G i →ₐ[R₀] G j :=
    let _ := algR₀G i; let _ := algR₀G j
    AlgHom.mk' (Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})).comp (frobTrans (p := p) i j hij))
      (hG_trans_well i j hij)) fun r₀ x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (frobTrans (p := p) i j hij (ι_B (frobS₀Pow i s) * b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (ι_B (frobS₀Pow j s)) *
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)}) (frobTrans (p := p) i j hij b)
        rw [map_mul, map_mul, frobTrans_apply, hfrobS₀Pow_apply, hfrobS₀Pow_apply]
        have hs : ι_B (s ^ p ^ i) ^ p ^ (j - i) = ι_B (s ^ p ^ j) := by
          rw [← map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
        rw [hs]
  have hDirG : DirectedSystem G (fun i j h ↦ fG i j h) :=
    { map_self := fun i x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
            (frobTrans (p := p) i i le_rfl b) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b
        rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
      map_map := fun k j i hij hjk x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) j k hjk (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) i k (hij.trans hjk) b)
        rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
          Nat.sub_add_sub_cancel hjk hij] }
  have hG_ff (n : ℕ) : let _ := algR₀G n; Module.FaithfullyFlat R₀ (G n) := by
    let _ := algR₀G n
    let eR : (S₀ ⧸ Ideal.span {ξ₀ ^ (p ^ n)}) ≃+* R₀ :=
      (Ideal.quotientEquiv (Ideal.span {ξ₀}) (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n) (by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {ξ₀ ^ (p ^ n)} = Ideal.span {frobS₀Pow n ξ₀}
        rw [hfrobS₀Pow_apply])).symm
    let eS : (B ⧸ (Ideal.span {ξ₀ ^ (p ^ n)}).map ι_B) ≃+* G n :=
      Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, map_pow])
    refine faithfullyFlat_of_ringEquiv eR eS (fun r ↦ ?_) (hB_ff_all (p ^ n))
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := (frobS₀Pow n).surjective s'
    have heR : eR (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n s)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) s := by
      apply eR.symm.injective
      rw [eR.symm_apply_apply]
      rfl
    rw [heR]
    rfl
  have hG_flat (n : ℕ) : let _ := algR₀G n; Module.Flat R₀ (G n) := (hG_ff n).toFlat
  let D := Ring.DirectLimit G (fun i j h ↦ (fG i j h).toRingHom)
  let _ : Algebra R₀ D := ringDirectLimitAlgebra G fG
  have hD_flat : Module.Flat R₀ D := flat_ringDirectLimit G fG
  have hD_ff : Module.FaithfullyFlat R₀ D := by
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mpr
      ⟨hD_flat, fun I hI hIT ↦ ?_⟩
    have h1 : (1 : D) ∈ I • (⊤ : Submodule R₀ D) := by rw [hIT]; trivial
    have hex : ∃ (l : ℕ) (r : Fin l → R₀) (x : Fin l → D),
        (∀ a, r a ∈ I) ∧ (1 : D) = ∑ a : Fin l, r a • x a := by
      refine Submodule.smul_induction_on h1 ?_ ?_
      · intro r hr x _
        exact ⟨1, fun _ ↦ r, fun _ ↦ x, fun _ ↦ hr, by simp⟩
      · rintro _ _ ⟨l₁, r₁, x₁, hr₁, h₁⟩ ⟨l₂, r₂, x₂, hr₂, h₂⟩
        refine ⟨l₁ + l₂, Fin.append r₁ r₂, Fin.append x₁ x₂, fun a ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
          · simpa using hr₁ i
          · simpa using hr₂ j
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, ← h₁, ← h₂]
    obtain ⟨l, r, x, hr, h1_eq⟩ := hex
    obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G fG x
    have hzero : Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
        (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := by
      rw [map_sub, map_one, map_sum]
      simp_rw [ringDirectLimit_of_smul G fG i, hy, ← h1_eq, sub_self]
    obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
    let _ := algR₀G j
    have h1_Gj : (1 : G j) ∈ I • (⊤ : Submodule R₀ (G j)) := by
      have hj' : (1 : G j) = ∑ a : Fin l, r a • fG i j hij (y a) := by
        have : fG i j hij (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := hj
        rw [map_sub, map_one, map_sum] at this
        simp_rw [map_smul] at this
        exact sub_eq_zero.mp this
      rw [hj']
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem_smul (hr a) trivial
    have hGj_top : I • (⊤ : Submodule R₀ (G j)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hmul_mem : ∀ w ∈ I • (⊤ : Submodule R₀ (G j)),
          z * w ∈ I • (⊤ : Submodule R₀ (G j)) := by
        intro w hw
        refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
          (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (z * u)]
        exact Submodule.smul_mem_smul hr trivial
      simpa only [mul_one] using hmul_mem 1 h1_Gj
    exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ (G j)).mp (hG_ff j)).2 I hI hGj_top

  let S₁ToD : S₁ →+* D :=
    Ring.DirectLimit.lift (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) D
      (fun n ↦ (Ring.DirectLimit.of G (fun i j h ↦ (fG i j h).toRingHom) n).comp
        (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})))
      fun i j hij b ↦ by
        change Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) j
            ((fG i j hij) (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)) =
          Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)
        exact Ring.DirectLimit.of_f (G := G) (f := fun a b h ↦ (fG a b h).toRingHom) hij _
  let qS₁ToD : S₁ ⧸ Ideal.span {t₁} →+* D :=
    Ideal.Quotient.lift (Ideal.span {t₁}) S₁ToD fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul]
      have ht0 : S₁ToD t₁ = 0 := by
        have h1 : S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
              (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀)) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        have hmk0 : Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (by rw [pow_zero, pow_one]; exact Ideal.subset_span rfl)
        change S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) = 0
        rw [h1, hmk0, map_zero]
      rw [ht0, zero_mul]
  let DToqS₁ : D →+* S₁ ⧸ Ideal.span {t₁} :=
    Ring.DirectLimit.lift G (fun i j h ↦ (fG i j h).toRingHom) (S₁ ⧸ Ideal.span {t₁})
      (fun n ↦ Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
        ((Ideal.Quotient.mk (Ideal.span {t₁})).comp (colimPerfOf (p := p) n))
        fun b hb ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [RingHom.comp_apply, map_mul, map_mul]
          have ht_n : colimPerfOf (p := p) n (ι_B ξ₀ ^ (p ^ n)) = t₁ := by
            have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
              (f := fun a b h ↦ frobTrans (p := p) a b h) (Nat.zero_le n) (ι_B ξ₀)
            rw [frobTrans_apply, Nat.sub_zero] at this
            exact this
          rw [ht_n, Ideal.Quotient.mk_singleton_self, zero_mul])
      fun i j hij x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) j
            (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) i b)
        congr 1
        exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun a b h ↦ frobTrans (p := p) a b h) hij b
  let eS₁D : S₁ ⧸ Ideal.span {t₁} ≃+* D :=
    RingEquiv.ofRingHom qS₁ToD DToqS₁
      (RingHom.ext fun x ↦ by
        obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change qS₁ToD (DToqS₁ (Ring.DirectLimit.of G _ n (Ideal.Quotient.mk _ b))) = _
        have h1 : DToqS₁ (Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)}) b)) =
            Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) n b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        change S₁ToD (colimPerfOf (p := p) n b) = _
        exact Ring.DirectLimit.lift_of _ _ _ _ _)
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
        obtain ⟨n, b, rfl⟩ := Ring.DirectLimit.exists_of x
        change DToqS₁ (S₁ToD (colimPerfOf (p := p) n b)) = _
        have h1 : S₁ToD (colimPerfOf (p := p) n b) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n (Ideal.Quotient.mk _ b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        exact Ring.DirectLimit.lift_of _ _ _ _ _))
  have hD_nt : Nontrivial D := by
    rcases subsingleton_or_nontrivial D with hsub | hnt
    · exfalso
      have hne :=
        ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mp hD_ff).2 ⊥ bot_ne_top
      exact hne (Subsingleton.elim _ _)
    · exact hnt
  have hS₁_mod_nt : Nontrivial (S₁ ⧸ Ideal.span {t₁}) := eS₁D.toEquiv.nontrivial
  have hS₁_nt : Nontrivial S₁ := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t₁})
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  obtain ⟨hS₁_charP, hS₁_perf⟩ := colimPerf_perfectRing (p := p) (B := B)

  let S := principalCompletion t₁
  let tS : S := toPrincipalCompletion t₁ t₁
  let toS : B →+* S := (toPrincipalCompletion t₁).comp (colimPerfOf (p := p) 0)
  let _ : Algebra S₀ S := (toS.comp ι_B).toAlgebra
  have hι_S_ξ₀ : algebraMap S₀ S ξ₀ = tS := rfl
  obtain ⟨hS_nt, hS_charP, hS_perf, hS_reg, hS_comp, hS_proj⟩ :=
    principalCompletion_properties (p := p) hS₁_reg
  have heq1 : Ideal.span {t₁ ^ 1} = Ideal.span {t₁} := by rw [pow_one]
  have heqS1 : Ideal.span {tS ^ 1} = (Ideal.span {ξ₀}).map (algebraMap S₀ S) := by
    rw [pow_one, Ideal.map_span, Set.image_singleton, hι_S_ξ₀]
  let eSD : (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) ≃+* D :=
    ((Ideal.quotEquivOfEq heqS1.symm).trans
      ((Ideal.quotEquivOfEq (hS_proj 1).2.symm).trans
        (RingHom.quotientKerEquivOfSurjective (hS_proj 1).1))).trans
      ((Ideal.quotEquivOfEq heq1).trans eS₁D)
  have hS_ff : Module.FaithfullyFlat R₀ (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
    refine faithfullyFlat_of_ringEquiv (RingEquiv.refl R₀) eSD.symm (fun r₀ ↦ ?_) hD_ff
    apply eSD.injective
    rw [eSD.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
    change algebraMap R₀ D (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) =
      eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S)) (algebraMap S₀ S s))
    have hR : eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S))
        (algebraMap S₀ S s)) =
        Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
          (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B s)) := by
      change eS₁D (Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) 0 (ι_B s))) = _
      change S₁ToD (colimPerfOf (p := p) 0 (ι_B s)) = _
      exact Ring.DirectLimit.lift_of _ _ _ _ _
    rw [hR]
    exact (ringDirectLimit_of_algebraMap G fG 0 (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)).symm
  exact ⟨S, inferInstance, hS_nt, hS_charP, hS_perf, toS, hS_reg, hS_comp, hS_ff⟩

end AndreLemmaMain
end DirectSummand
end

theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1.H2 := fun p _ ↦ DirectSummand.exists_perfect_complete_of_prismBase (p := p)
