import OMAStatements.S_mo_472392
import Mathlib

/-!
Proof of `mo-472392`: Priddy's even-cell killing, AHSS parity collapse,
non-associative/non-commutative even-graded unital `ℤ`-algebra, and homology detection.
-/

namespace OMA.P_mo_472392

open OMA.S_mo_472392
open scoped TensorProduct

/-- Extra free `R`-module placed in degree `k`, represented as `n = k → R` (subsingleton for `n ≠ k`, zero casts). -/
private abbrev Extra (R : Type) (k n : ℕ) : Type := PLift (n = k) → R

/-- Part (1): attaching a free `(2m+2)`-cell along an odd cycle `z ∈ Z_{2m+1}(C)`. -/
private lemma part1 (R : Type) [CommRing R] (C : ConnectiveComplex R) (m : ℕ)
    (z : C.obj (2 * m + 1))
    (hz : letI := C.addCommGroup; letI := C.module; C.d (2 * m) z = 0) :
    letI := C.addCommGroup
    letI := C.module
    ∃ (C' : ConnectiveComplex R),
      letI := C'.addCommGroup
      letI := C'.module
      (∀ n : ℕ, n ≠ 2 * m + 1 → n ≠ 2 * m + 2 →
        Nonempty (Homology C n ≃ₗ[R] Homology C' n)) ∧
      (∃ (q : Homology C (2 * m + 1) →ₗ[R] Homology C' (2 * m + 1)),
        Function.Surjective q ∧
        LinearMap.ker q =
          Submodule.span R ({Submodule.Quotient.mk (⟨z, hz⟩ : cycles C (2 * m + 1))} :
            Set (Homology C (2 * m + 1)))) := by
  letI : ∀ n, AddCommGroup (C.obj n) := C.addCommGroup
  letI : ∀ n, Module R (C.obj n) := C.module
  set k := 2 * m + 2 with hk_def
  let obj' : ℕ → Type := fun n => C.obj n × Extra R k n
  let acg' : ∀ n, AddCommGroup (obj' n) := fun n =>
    @Prod.instAddCommGroup (C.obj n) (Extra R k n) (C.addCommGroup n) inferInstance
  let mod' : ∀ n, @Module R (obj' n) _ (acg' n).toAddCommMonoid := fun n =>
    @Prod.instModule R (C.obj n) (Extra R k n) _ (C.addCommGroup n).toAddCommMonoid
      inferInstance (C.module n) inferInstance
  letI : ∀ n, AddCommGroup (obj' n) := acg'
  letI : ∀ n, Module R (obj' n) := mod'
  let d' : ∀ n, obj' (n + 1) →ₗ[R] obj' n := fun n =>
    if h : n = 2 * m + 1 then
      { toFun := fun p =>
          (C.d n p.1 + (p.2 ⟨by omega⟩) • (h ▸ z), 0)
        map_add' := fun p q => by
          apply Prod.ext
          · change C.d n (p.1 + q.1) + (p.2 _ + q.2 _) • (h ▸ z) =
              (C.d n p.1 + p.2 _ • (h ▸ z)) + (C.d n q.1 + q.2 _ • (h ▸ z))
            rw [map_add, add_smul]; abel
          · exact (add_zero _).symm
        map_smul' := fun r p => by
          apply Prod.ext
          · change C.d n (r • p.1) + (r * p.2 _) • (h ▸ z) =
              r • (C.d n p.1 + p.2 _ • (h ▸ z))
            rw [map_smul, smul_add, mul_smul]
          · exact (smul_zero _).symm }
    else
      { toFun := fun p => (C.d n p.1, 0)
        map_add' := fun p q => Prod.ext (map_add (C.d n) p.1 q.1) (add_zero _).symm
        map_smul' := fun r p => Prod.ext (map_smul (C.d n) r p.1) (smul_zero _).symm }
  let C' : ConnectiveComplex R := {
    obj := obj'
    addCommGroup := acg'
    module := mod'
    d := d'
    d_comp_d := fun n p => by
      show d' n (d' (n + 1) p) = (0, 0)
      by_cases h1 : n = 2 * m + 1
      · have h2 : 2 * m + 1 + 1 ≠ 2 * m + 1 := by omega
        simp only [d', h1, ↓reduceDIte, h2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          zero_smul, add_zero]
        apply Prod.ext
        · exact C.d_comp_d _ p.1
        · rfl
      · by_cases h2 : n + 1 = 2 * m + 1
        · have hnm : n = 2 * m := by omega
          simp only [d', h1, ↓reduceDIte, h2, LinearMap.coe_mk, AddHom.coe_mk]
          apply Prod.ext
          · change C.d n (C.d (n + 1) p.1 + p.2 _ • (h2 ▸ z)) = 0
            rw [map_add, C.d_comp_d]
            change (0 : C.obj n) + C.d n (p.2 _ • (h2 ▸ z)) = 0
            rw [zero_add, map_smul]
            have hdz : C.d n (h2 ▸ z) = 0 := by
              have hz' : C.d (2 * m) z = 0 := hz
              subst hnm; exact hz'
            rw [hdz, smul_zero]
          · rfl
        · simp only [d', h1, ↓reduceDIte, h2, LinearMap.coe_mk, AddHom.coe_mk]
          apply Prod.ext
          · exact C.d_comp_d n p.1
          · rfl
  }
  have hsub_extra : ∀ n : ℕ, n ≠ k → Subsingleton (Extra R k n) :=
    fun n hn => ⟨fun f g => funext fun h => absurd h.down hn⟩
  refine ⟨C', ?_, ?_⟩
  · intro n hn1 hn2
    haveI : Subsingleton (Extra R k n) := hsub_extra n hn2
    have hsub_eq : ∀ x : obj' n, x = (x.1, 0) := fun x => Prod.ext rfl (Subsingleton.elim _ _)
    have hcyc_iff : ∀ x : C.obj n, (x, (0 : Extra R k n)) ∈ cycles C' n ↔ x ∈ cycles C n := by
      intro x
      cases n with
      | zero => simp [cycles]
      | succ j =>
        have hj : j ≠ 2 * m + 1 := by omega
        change d' j (x, 0) = (0, 0) ↔ C.d j x = 0
        simp only [d', hj, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    let toCyc : cycles C n →ₗ[R] cycles C' n := {
      toFun := fun x => ⟨(x.1, 0), (hcyc_iff x.1).mpr x.2⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
    }
    let invCyc : cycles C' n →ₗ[R] cycles C n := {
      toFun := fun x => ⟨x.1.1, (hcyc_iff x.1.1).mp (by rw [← hsub_eq x.1]; exact x.2)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
    }
    let eCyc : cycles C n ≃ₗ[R] cycles C' n := LinearEquiv.ofLinear toCyc invCyc
      (LinearMap.ext fun x => Subtype.ext (hsub_eq x.1).symm)
      (LinearMap.ext fun _ => Subtype.ext rfl)
    have hbd_iff : ∀ x : cycles C n, eCyc x ∈ boundaries C' n ↔ x ∈ boundaries C n := by
      intro x
      simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      constructor
      · rintro ⟨p, hp⟩
        have h1 := congrArg Prod.fst hp
        change (d' n p).1 = x.1 at h1
        simp only [d', hn1, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk] at h1
        exact ⟨p.1, h1⟩
      · rintro ⟨y, hy⟩
        refine ⟨(y, 0), ?_⟩
        change d' n (y, 0) = (x.1, 0)
        simp only [d', hn1, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        exact Prod.ext hy rfl
    let toH : Homology C n →ₗ[R] Homology C' n :=
      Submodule.liftQ (boundaries C n)
        ((Submodule.mkQ (boundaries C' n)).comp eCyc.toLinearMap)
        (fun x hx => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact (hbd_iff x).mpr hx)
    let invH : Homology C' n →ₗ[R] Homology C n :=
      Submodule.liftQ (boundaries C' n)
        ((Submodule.mkQ (boundaries C n)).comp eCyc.symm.toLinearMap)
        (fun x hx => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact (hbd_iff (eCyc.symm x)).mp (by simpa using hx))
    exact ⟨LinearEquiv.ofLinear toH invH
      (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
        simp [toH, invH, Submodule.liftQ_apply, Submodule.mkQ_apply]))
      (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
        simp [toH, invH, Submodule.liftQ_apply, Submodule.mkQ_apply]))⟩
  · set n := 2 * m + 1 with hn_def
    have hnk : n ≠ k := by omega
    haveI : Subsingleton (Extra R k n) := hsub_extra n hnk
    have hsub_eq : ∀ x : obj' n, x = (x.1, 0) := fun x => Prod.ext rfl (Subsingleton.elim _ _)
    have hcyc_iff : ∀ x : C.obj n, (x, (0 : Extra R k n)) ∈ cycles C' n ↔ x ∈ cycles C n := by
      intro x
      have h2m : 2 * m ≠ 2 * m + 1 := by omega
      change d' (2 * m) (x, 0) = (0, 0) ↔ C.d (2 * m) x = 0
      simp only [d', h2m, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    let toCyc : cycles C n →ₗ[R] cycles C' n := {
      toFun := fun x => ⟨(x.1, 0), (hcyc_iff x.1).mpr x.2⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
    }
    let q : Homology C n →ₗ[R] Homology C' n :=
      Submodule.liftQ (boundaries C n)
        ((Submodule.mkQ (boundaries C' n)).comp toCyc)
        (fun x hx => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hx ⊢
          obtain ⟨y, hy⟩ := hx
          refine ⟨(y, 0), ?_⟩
          change d' (2 * m + 1) (y, 0) = (x.1, 0)
          simp only [d', ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul, add_zero]
          exact Prod.ext hy rfl)
    refine ⟨q, ?_, ?_⟩
    · intro y'
      induction y' using Submodule.Quotient.induction_on with
      | _ c' =>
        let c : cycles C n := ⟨c'.1.1, (hcyc_iff c'.1.1).mp (by rw [← hsub_eq c'.1]; exact c'.2)⟩
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        rw [show q (Submodule.Quotient.mk c) = Submodule.Quotient.mk (toCyc c) from
          Submodule.liftQ_apply _ _ _]
        congr 1; exact Subtype.ext (hsub_eq c'.1).symm
    · ext y
      induction y using Submodule.Quotient.induction_on with
      | _ c =>
        constructor
        · intro hy
          rw [LinearMap.mem_ker, show q (Submodule.Quotient.mk c) = Submodule.Quotient.mk (toCyc c) from
            Submodule.liftQ_apply _ _ _, Submodule.Quotient.mk_eq_zero] at hy
          simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hy
          obtain ⟨p, hp⟩ := hy
          have h1 := congrArg Prod.fst hp
          change (d' (2 * m + 1) p).1 = c.1 at h1
          simp only [d', ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk] at h1
          let r : R := p.2 ⟨rfl⟩
          have hsub_b : c - r • (⟨_, hz⟩ : cycles C (2 * m + 1)) ∈ boundaries C n := by
            simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
            exact ⟨p.1, eq_sub_of_add_eq h1⟩
          have hmk_eq : (Submodule.Quotient.mk c : Homology C n) =
              r • (Submodule.Quotient.mk (⟨_, hz⟩ : cycles C (2 * m + 1)) : Homology C n) := by
            rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
              Submodule.Quotient.mk_eq_zero]
            exact hsub_b
          rw [hmk_eq]
          exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
        · intro hy
          rw [Submodule.mem_span_singleton] at hy
          obtain ⟨r, hr⟩ := hy
          rw [LinearMap.mem_ker, ← hr, map_smul]
          suffices q (Submodule.Quotient.mk (⟨_, hz⟩ : cycles C (2 * m + 1))) = 0 by rw [this, smul_zero]
          rw [show q (Submodule.Quotient.mk (⟨_, hz⟩ : cycles C (2 * m + 1))) =
            Submodule.Quotient.mk (toCyc ⟨_, hz⟩) from Submodule.liftQ_apply _ _ _,
            Submodule.Quotient.mk_eq_zero]
          simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
          refine ⟨(0, fun _ => 1), ?_⟩
          change d' (2 * m + 1) (0, fun _ => 1) = (_, 0)
          simp only [d', ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, one_smul]

/-- Part (2): parity preservation and AHSS differential collapse. -/
private lemma part2 (R : Type) [CommRing R] (H π : ℕ → Type)
    [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
    [∀ n, AddCommGroup (π n)] [∀ n, Module R (π n)]
    (hH : EvenConcentrated H) (hπ : EvenConcentrated π) :
    (EvenConcentrated (fun n => ∀ p : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, H p.1.1 ⊗[R] π p.1.2)) ∧
    (∀ t : ℕ, Subsingleton (H (t + 1) →ₗ[R] π t)) ∧
    (∀ s t r : ℕ, 2 ≤ r → Even s → Even t → Odd (s + r) ∨ Odd (t + r - 1)) ∧
    (∀ s t r : ℕ, 2 ≤ r → ∀ (dr : (H s →ₗ[R] π t) →ₗ[R] (H (s + r) →ₗ[R] π (t + r - 1))), dr = 0) := by
  have hhom_sub : ∀ a b : ℕ, Odd a ∨ Odd b → Subsingleton (H a →ₗ[R] π b) := by
    rintro a b (ha | hb)
    · haveI := hH a ha
      refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · haveI := hπ b hb
      exact ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have hterm : ∀ p : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, Subsingleton (H p.1.1 ⊗[R] π p.1.2) := by
      intro ⟨⟨a, b⟩, hab⟩
      have hor : Odd a ∨ Odd b := by
        obtain ⟨k, hk⟩ := hn
        rcases Nat.even_or_odd a with ⟨a', ha'⟩ | ha
        · right; refine ⟨k - a', ?_⟩; omega
        · left; exact ha
      have hzero : ∀ x : H a ⊗[R] π b, x = 0 := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => rfl
        | tmul u v =>
          rcases hor with ha | hb
          · haveI := hH a ha; rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]
          · haveI := hπ b hb; rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
        | add u v hu hv => rw [hu, hv, add_zero]
      exact ⟨fun x y => by rw [hzero x, hzero y]⟩
    exact ⟨fun f g => funext fun p => @Subsingleton.elim _ (hterm p) _ _⟩
  · intro t
    apply hhom_sub
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ht
    · left; exact ⟨k, by omega⟩
    · right; exact ht
  · intro s t r hr ⟨s', hs'⟩ ⟨t', ht'⟩
    rcases Nat.even_or_odd r with ⟨r', hr'⟩ | ⟨r', hr'⟩
    · right; exact ⟨t' + r' - 1, by omega⟩
    · left; exact ⟨s' + r', by omega⟩
  · intro s t r hr dr
    apply LinearMap.ext; intro f
    by_cases hdom : Odd s ∨ Odd t
    · haveI := hhom_sub s t hdom
      rw [Subsingleton.elim f 0, map_zero]; rfl
    · push Not at hdom
      have hs : Even s := Nat.not_odd_iff_even.mp hdom.1
      have ht : Even t := Nat.not_odd_iff_even.mp hdom.2
      have hcod : Odd (s + r) ∨ Odd (t + r - 1) := by
        obtain ⟨s', hs'⟩ := hs
        obtain ⟨t', ht'⟩ := ht
        rcases Nat.even_or_odd r with ⟨r', hr'⟩ | ⟨r', hr'⟩
        · right; exact ⟨t' + r' - 1, by omega⟩
        · left; exact ⟨s' + r', by omega⟩
      haveI := hhom_sub (s + r) (t + r - 1) hcod
      exact Subsingleton.elim _ _

/-- Even-concentrated unital graded `ℤ`-algebra supported in degrees `0, 2, 4, 6`,
    neither commutative nor associative. -/
private def BadM : ℕ → Type
  | 0 => ℤ
  | 2 => ℤ × ℤ
  | 4 => ℤ
  | 6 => ℤ
  | _ => PUnit

private instance badM_acg : ∀ n, AddCommGroup (BadM n)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | 2 => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | 3 => inferInstanceAs (AddCommGroup PUnit)
  | 4 => inferInstanceAs (AddCommGroup ℤ)
  | 5 => inferInstanceAs (AddCommGroup PUnit)
  | 6 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 7 => inferInstanceAs (AddCommGroup PUnit)

private def badSmul : ∀ n, ℤ →+ BadM n →+ BadM n
  | 0 => { toFun := fun a => { toFun := fun (x : ℤ) => a * x, map_zero' := mul_zero a, map_add' := mul_add a }
           map_zero' := AddMonoidHom.ext fun (x : ℤ) => zero_mul x
           map_add' := fun a b => AddMonoidHom.ext fun (x : ℤ) => add_mul a b x }
  | 1 => 0
  | 2 => { toFun := fun a => { toFun := fun (x : ℤ × ℤ) => (a * x.1, a * x.2)
                               map_zero' := Prod.ext (mul_zero a) (mul_zero a)
                               map_add' := fun x y => Prod.ext (mul_add a x.1 y.1) (mul_add a x.2 y.2) }
           map_zero' := AddMonoidHom.ext fun (x : ℤ × ℤ) => Prod.ext (zero_mul x.1) (zero_mul x.2)
           map_add' := fun a b => AddMonoidHom.ext fun (x : ℤ × ℤ) => Prod.ext (add_mul a b x.1) (add_mul a b x.2) }
  | 3 => 0
  | 4 => { toFun := fun a => { toFun := fun (x : ℤ) => a * x, map_zero' := mul_zero a, map_add' := mul_add a }
           map_zero' := AddMonoidHom.ext fun (x : ℤ) => zero_mul x
           map_add' := fun a b => AddMonoidHom.ext fun (x : ℤ) => add_mul a b x }
  | 5 => 0
  | 6 => { toFun := fun a => { toFun := fun (x : ℤ) => a * x, map_zero' := mul_zero a, map_add' := mul_add a }
           map_zero' := AddMonoidHom.ext fun (x : ℤ) => zero_mul x
           map_add' := fun a b => AddMonoidHom.ext fun (x : ℤ) => add_mul a b x }
  | _ + 7 => 0

private lemma rec_zero {u v : ℕ} (e : v = u) : e.symm ▸ (0 : BadM u) = (0 : BadM v) := by
  cases e; rfl

private lemma rec_add {u v : ℕ} (e : v = u) (p q : BadM u) :
    e.symm ▸ (p + q) = (e.symm ▸ p) + (e.symm ▸ q) := by
  cases e; rfl

private def badSmulL (j : ℕ) : ℤ →+ BadM j →+ BadM (0 + j) :=
  { toFun := fun a =>
      { toFun := fun x => (Nat.zero_add j).symm ▸ (badSmul j a x)
        map_zero' := by
          have h : badSmul j a 0 = 0 := map_zero (badSmul j a)
          rw [h]; exact rec_zero (Nat.zero_add j)
        map_add' := fun x y => by
          rw [map_add]; exact rec_add (Nat.zero_add j) _ _ }
    map_zero' := by
      ext x
      have h : badSmul j 0 x = 0 := DFunLike.congr_fun (map_zero (badSmul j)) x
      change (Nat.zero_add j).symm ▸ badSmul j 0 x = (0 : BadM (0 + j))
      rw [h]; exact rec_zero (Nat.zero_add j)
    map_add' := fun a b => by
      ext x
      have h : badSmul j (a + b) x = badSmul j a x + badSmul j b x :=
        DFunLike.congr_fun (map_add (badSmul j) a b) x
      change (Nat.zero_add j).symm ▸ badSmul j (a + b) x =
        ((Nat.zero_add j).symm ▸ badSmul j a x) + ((Nat.zero_add j).symm ▸ badSmul j b x)
      rw [h]; exact rec_add (Nat.zero_add j) _ _ }

private def badMul : ∀ i j, BadM i →+ BadM j →+ BadM (i + j)
  | 0, j => badSmulL j
  | i + 1, 0 =>
    { toFun := fun x =>
        { toFun := fun (a : ℤ) => badSmul (i + 1) a x
          map_zero' := DFunLike.congr_fun (map_zero (badSmul (i + 1))) x
          map_add' := fun (a : ℤ) (b : ℤ) => DFunLike.congr_fun (map_add (badSmul (i + 1)) a b) x }
      map_zero' := AddMonoidHom.ext fun (a : ℤ) => map_zero (badSmul (i + 1) a)
      map_add' := fun x y => AddMonoidHom.ext fun (a : ℤ) => map_add (badSmul (i + 1) a) x y }
  | 2, 2 =>
    { toFun := fun (x : ℤ × ℤ) =>
        { toFun := fun (y : ℤ × ℤ) => Int.mul x.1 y.2
          map_zero' := Int.mul_zero x.1
          map_add' := fun y₁ y₂ => Int.mul_add x.1 y₁.2 y₂.2 }
      map_zero' := AddMonoidHom.ext fun (y : ℤ × ℤ) => Int.zero_mul y.2
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun (y : ℤ × ℤ) => Int.add_mul x₁.1 x₂.1 y.2 }
  | 4, 2 =>
    { toFun := fun (x : ℤ) =>
        { toFun := fun (y : ℤ × ℤ) => Int.mul x y.1
          map_zero' := Int.mul_zero x
          map_add' := fun y₁ y₂ => Int.mul_add x y₁.1 y₂.1 }
      map_zero' := AddMonoidHom.ext fun (y : ℤ × ℤ) => Int.zero_mul y.1
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun (y : ℤ × ℤ) => Int.add_mul x₁ x₂ y.1 }
  | 2, 4 =>
    { toFun := fun (x : ℤ × ℤ) =>
        { toFun := fun (y : ℤ) => Int.mul x.1 y
          map_zero' := Int.mul_zero x.1
          map_add' := fun y₁ y₂ => Int.mul_add x.1 y₁ y₂ }
      map_zero' := AddMonoidHom.ext fun (y : ℤ) => Int.zero_mul y
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun (y : ℤ) => Int.add_mul x₁.1 x₂.1 y }
  | _ + 1, _ + 1 => 0

private lemma badSmul_one : ∀ n (x : BadM n), badSmul n 1 x = x
  | 0, (x : ℤ) => Int.one_mul x
  | 1, _ => rfl
  | 2, (x : ℤ × ℤ) => Prod.ext (Int.one_mul x.1) (Int.one_mul x.2)
  | 3, _ => rfl
  | 4, (x : ℤ) => Int.one_mul x
  | 5, _ => rfl
  | 6, (x : ℤ) => Int.one_mul x
  | _ + 7, _ => rfl

private lemma part3 :
    Nontrivial (ℤ →ₗ[ℤ] ℤ) ∧
    ∃ (M : ℕ → Type) (_ : ∀ n, AddCommGroup (M n))
      (e : M 0)
      (μ : ∀ i j, M i →+ M j →+ M (i + j)),
      EvenConcentrated M ∧
      (∀ n (x : M n), (Nat.zero_add n) ▸ (μ 0 n e x) = x) ∧
      (∀ n (x : M n), μ n 0 x e = x) ∧
      (∃ (x y : M 2), μ 2 2 x y ≠ μ 2 2 y x) ∧
      (∃ (x y z : M 2), μ 4 2 (μ 2 2 x y) z ≠ μ 2 4 x (μ 2 2 y z)) := by
  refine ⟨⟨LinearMap.id, 0, fun h => by
      have := LinearMap.congr_fun h 1; simp at this⟩,
    BadM, badM_acg, (1 : ℤ), badMul, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    match n with
    | 0 => exact absurd hn (by decide)
    | 1 => exact inferInstanceAs (Subsingleton PUnit)
    | 2 => exact absurd hn (by decide)
    | 3 => exact inferInstanceAs (Subsingleton PUnit)
    | 4 => exact absurd hn (by decide)
    | 5 => exact inferInstanceAs (Subsingleton PUnit)
    | 6 => exact absurd hn (by decide)
    | _ + 7 => exact inferInstanceAs (Subsingleton PUnit)
  · intro n x
    have hrec : ∀ {u v : ℕ} (e : v = u) (y : BadM u), e ▸ (e.symm ▸ y) = y := by
      intro u v e y; cases e; rfl
    change (Nat.zero_add n) ▸ ((Nat.zero_add n).symm ▸ badSmul n 1 x) = x
    rw [hrec (Nat.zero_add n), badSmul_one]
  · intro n x
    cases n with
    | zero => exact Int.mul_one (x : ℤ)
    | succ k => exact badSmul_one (k + 1) x
  · refine ⟨((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)), ?_⟩
    change (1 : ℤ) ≠ 0; decide
  · refine ⟨((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ)), ?_⟩
    change (1 : ℤ) ≠ 0; decide

end OMA.P_mo_472392

theorem OMA.solution : type_of% @OMA.S_mo_472392.main := by
  refine ⟨OMA.P_mo_472392.part1, OMA.P_mo_472392.part2, OMA.P_mo_472392.part3, ?_⟩
  intro H2 H3 A _ twist assocL assocR hur2 hur3 hur2_inj hur3_inj htwist hassocL hassocR μ hμ
  constructor
  · apply hur2_inj; funext ⟨a, b⟩
    rw [htwist, hμ, hμ, mul_comm]
  · apply hur3_inj; funext ⟨a, b, c⟩
    rw [hassocL, hassocR, hμ, hμ, hμ, hμ, mul_assoc]
