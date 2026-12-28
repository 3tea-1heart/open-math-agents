import OMAStatements.S_mo_472392
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

namespace OMA.S_mo_472392.Proof

open scoped TensorProduct

-- Part 1: Attaching an even `(2m+2)`-cell along an odd cycle `z ∈ Z_{2m+1}(C)` without casts.
section CellAttachment

variable {R : Type} [CommRing R]

private abbrev ExtraCell (R : Type) (k n : ℕ) : Type :=
  PLift (n = k) → R

private abbrev extraAdd (k n : ℕ) : AddCommGroup (ExtraCell R k n) :=
  inferInstance

private abbrev extraMod (k n : ℕ) :
    @Module R (ExtraCell R k n) _ (extraAdd (R := R) k n).toAddCommMonoid :=
  inferInstance

private def extraToR (k n : ℕ) (e : ExtraCell R k n) : R :=
  if h : n = k then e ⟨h⟩ else 0

private lemma extraToR_add (k n : ℕ) (a b : ExtraCell R k n) :
    extraToR k n (a + b) = extraToR k n a + extraToR k n b := by
  by_cases h : n = k <;> simp [extraToR, h]

private lemma extraToR_smul (k n : ℕ) (r : R) (a : ExtraCell R k n) :
    extraToR k n (r • a) = r * extraToR k n a := by
  by_cases h : n = k <;> simp [extraToR, h]

private lemma extraToR_zero (k n : ℕ) :
    extraToR k n (0 : ExtraCell R k n) = 0 := by
  by_cases h : n = k <;> simp [extraToR, h]

private lemma extra_subsingleton_of_ne {k n : ℕ} (h : n ≠ k) :
    Subsingleton (ExtraCell R k n) :=
  ⟨fun _ _ => funext fun h' => absurd h'.down h⟩

private def extraOfR (k : ℕ) (r : R) : ExtraCell R k k :=
  fun _ => r

private lemma extraToR_ofR (k : ℕ) (r : R) : extraToR k k (extraOfR k r) = r := by
  simp [extraToR, extraOfR]

variable (C : ConnectiveComplex R) (m : ℕ)

private abbrev cellObj (n : ℕ) : Type :=
  C.obj n × ExtraCell R (2 * m + 2) n

private abbrev cellAdd (n : ℕ) : AddCommGroup (cellObj C m n) :=
  letI := C.addCommGroup n
  letI := extraAdd (R := R) (2 * m + 2) n
  inferInstance

private abbrev cellMod (n : ℕ) :
    @Module R (cellObj C m n) _ (cellAdd C m n).toAddCommMonoid :=
  letI := C.addCommGroup n
  letI := C.module n
  letI := extraAdd (R := R) (2 * m + 2) n
  letI := extraMod (R := R) (2 * m + 2) n
  inferInstance

private def cellDiff (z : C.obj (2 * m + 1)) (n : ℕ) :
    @LinearMap R R _ _ (RingHom.id R) (cellObj C m (n + 1)) (cellObj C m n)
      (cellAdd C m (n + 1)).toAddCommMonoid (cellAdd C m n).toAddCommMonoid
      (cellMod C m (n + 1)) (cellMod C m n) :=
  letI := C.addCommGroup
  letI := C.module
  letI := extraAdd (R := R) (2 * m + 2)
  letI := extraMod (R := R) (2 * m + 2)
  { toFun := fun p =>
      if h : n = 2 * m + 1 then
        (C.d n p.1 + extraToR (2 * m + 2) (n + 1) p.2 • (h ▸ z), 0)
      else
        (C.d n p.1, 0)
    map_add' := fun p q => by
      split_ifs with h
      · refine Prod.ext ?_ ?_
        · change C.d n (p.1 + q.1) + extraToR (2 * m + 2) (n + 1) (p.2 + q.2) • (h ▸ z) =
            (C.d n p.1 + extraToR (2 * m + 2) (n + 1) p.2 • (h ▸ z)) +
            (C.d n q.1 + extraToR (2 * m + 2) (n + 1) q.2 • (h ▸ z))
          rw [map_add, extraToR_add (R := R), add_smul]
          abel
        · change (0 : ExtraCell R (2 * m + 2) n) = 0 + 0
          rw [add_zero]
      · refine Prod.ext ?_ ?_
        · exact map_add (C.d n) p.1 q.1
        · change (0 : ExtraCell R (2 * m + 2) n) = 0 + 0
          rw [add_zero]
    map_smul' := fun r p => by
      split_ifs with h
      · refine Prod.ext ?_ ?_
        · change C.d n (r • p.1) + extraToR (2 * m + 2) (n + 1) (r • p.2) • (h ▸ z) =
            r • (C.d n p.1 + extraToR (2 * m + 2) (n + 1) p.2 • (h ▸ z))
          rw [map_smul, extraToR_smul (R := R), smul_add, mul_smul]
        · change (0 : ExtraCell R (2 * m + 2) n) = r • 0
          rw [smul_zero]
      · refine Prod.ext ?_ ?_
        · exact map_smul (C.d n) r p.1
        · change (0 : ExtraCell R (2 * m + 2) n) = r • 0
          rw [smul_zero] }

private def attachEvenCell (z : C.obj (2 * m + 1))
    (hz : letI := C.addCommGroup; C.d (2 * m) z = 0) : ConnectiveComplex R where
  obj := cellObj C m
  addCommGroup := cellAdd C m
  module := cellMod C m
  d := cellDiff C m z
  d_comp_d := by
    let := C.addCommGroup
    let := C.module
    let := extraAdd (R := R) (2 * m + 2)
    let := extraMod (R := R) (2 * m + 2)
    intro n p
    change (cellDiff C m z n) ((cellDiff C m z (n + 1)) p) = (0, 0)
    unfold cellDiff
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : n + 1 = 2 * m + 1
    · have h0 : n = 2 * m := by omega
      have h0ne : n ≠ 2 * m + 1 := by omega
      rw [dif_pos h1, dif_neg h0ne]
      refine Prod.ext ?_ rfl
      subst h0
      dsimp only
      rw [map_add, map_smul, C.d_comp_d, hz, smul_zero, add_zero]
      rfl
    · rw [dif_neg h1]
      by_cases h0 : n = 2 * m + 1
      · rw [dif_pos h0]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [C.d_comp_d, extraToR_zero (R := R), zero_smul, add_zero]
        rfl
      · rw [dif_neg h0]
        refine Prod.ext ?_ rfl
        exact C.d_comp_d n p.1

lemma attach_even_cell_homology (z : C.obj (2 * m + 1))
    (hz : letI := C.addCommGroup; C.d (2 * m) z = 0) :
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
  let := C.addCommGroup
  let := C.module
  let := extraAdd (R := R) (2 * m + 2)
  let := extraMod (R := R) (2 * m + 2)
  let C' := attachEvenCell C m z hz
  let := C'.addCommGroup
  let := C'.module
  -- Helper: for any `n ≠ 2 * m + 2`, `cycles C n` and `cycles C' n` are linearly equivalent via `x ↦ (x, 0)`.
  have hcyc_equiv : ∀ (n : ℕ), n ≠ 2 * m + 2 →
      ∃ e : cycles C n ≃ₗ[R] cycles C' n,
        ∀ x : cycles C n, (e x).1 = (x.1, 0) := by
    intro n hn2
    have hsub : Subsingleton (ExtraCell R (2 * m + 2) n) := extra_subsingleton_of_ne hn2
    have hmem_iff : ∀ (x : C.obj n),
        x ∈ cycles C n ↔ ((x, 0) : cellObj C m n) ∈ cycles C' n := by
      intro x
      cases n with
      | zero =>
        exact ⟨fun _ => trivial, fun _ => trivial⟩
      | succ k =>
        simp only [cycles, LinearMap.mem_ker]
        change C.d k x = 0 ↔ cellDiff C m z k (x, 0) = (0, 0)
        unfold cellDiff
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hk : k = 2 * m + 1
        · omega
        · rw [dif_neg hk]
          simp [Prod.ext_iff]
    let e : cycles C n ≃ₗ[R] cycles C' n :=
      { toFun := fun x => ⟨(x.1, 0), (hmem_iff x.1).mp x.2⟩
        invFun := fun y => ⟨y.1.1, (hmem_iff y.1.1).mpr (by
          have hy : y.1 = (y.1.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
          rw [← hy]; exact y.2)⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
        map_add' := fun x y => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
        map_smul' := fun r x => Subtype.ext (Prod.ext (by
          change r • x.1 = (r • (x.1, (0 : ExtraCell R (2 * m + 2) n))).1
          rfl) (Subsingleton.elim _ _)) }
    exact ⟨e, fun _ => rfl⟩
  refine ⟨C', ?_, ?_⟩
  · -- Part 1a: `Homology C n ≃ₗ[R] Homology C' n` for `n ≠ 2*m+1, 2*m+2`.
    intro n hn1 hn2
    obtain ⟨e, he⟩ := hcyc_equiv n hn2
    have hsub : Subsingleton (ExtraCell R (2 * m + 2) n) := extra_subsingleton_of_ne hn2
    have hbnd : ∀ x : cycles C n, x ∈ boundaries C n ↔ e x ∈ boundaries C' n := by
      intro x
      change (∃ y : C.obj (n + 1), C.d n y = x.1) ↔
        ∃ p : cellObj C m (n + 1), cellDiff C m z n p = (e x).1
      rw [he x]
      unfold cellDiff
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [dif_neg hn1]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨(y, 0), Prod.ext hy rfl⟩
      · rintro ⟨p, hp⟩
        exact ⟨p.1, congrArg Prod.fst hp⟩
    have hmap : Submodule.map e.toLinearMap (boundaries C n) = boundaries C' n := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hbnd x).mp hx
      · intro hy
        refine ⟨e.symm y, (hbnd (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩
    exact ⟨Submodule.Quotient.equiv (boundaries C n) (boundaries C' n) e hmap⟩
  · -- Part 1b: surjection `Homology C (2*m+1) →ₗ[R] Homology C' (2*m+1)` with kernel `R ∙ [z]`.
    have hn2 : 2 * m + 1 ≠ 2 * m + 2 := by omega
    obtain ⟨e, he⟩ := hcyc_equiv (2 * m + 1) hn2
    have hle : boundaries C (2 * m + 1) ≤ Submodule.comap e.toLinearMap (boundaries C' (2 * m + 1)) := by
      intro x hx
      rcases hx with ⟨y, hy⟩
      refine ⟨(y, 0), ?_⟩
      change cellDiff C m z (2 * m + 1) (y, 0) = (e x).1
      rw [he x]
      unfold cellDiff
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos rfl, extraToR_zero (R := R), zero_smul, add_zero]
      exact Prod.ext hy rfl
    let q : Homology C (2 * m + 1) →ₗ[R] Homology C' (2 * m + 1) :=
      Submodule.mapQ (boundaries C (2 * m + 1)) (boundaries C' (2 * m + 1)) e.toLinearMap hle
    refine ⟨q, ?_, ?_⟩
    · -- Surjectivity of q
      intro y
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨Submodule.Quotient.mk (e.symm y'), ?_⟩
      change Submodule.Quotient.mk (e (e.symm y')) = Submodule.Quotient.mk y'
      rw [e.apply_symm_apply]
    · -- Kernel of q = span R {[z]}
      ext u
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (e x) = (0 : Homology C' (2 * m + 1)) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      change (∃ p : cellObj C m (2 * m + 2), cellDiff C m z (2 * m + 1) p = (e x).1) ↔ _
      rw [he x]
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨p, hp⟩
        unfold cellDiff at hp
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hp
        rw [dif_pos rfl] at hp
        have hf : C.d (2 * m + 1) p.1 + extraToR (2 * m + 2) (2 * m + 2) p.2 • z = x.1 :=
          congrArg Prod.fst hp
        refine ⟨extraToR (2 * m + 2) (2 * m + 2) p.2, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        change ∃ y : C.obj (2 * m + 2), C.d (2 * m + 1) y =
          (extraToR (2 * m + 2) (2 * m + 2) p.2 • z - x.1)
        refine ⟨-p.1, ?_⟩
        rw [map_neg, ← hf]
        abel
      · rintro ⟨r, hr⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hr
        rcases hr with ⟨y, hy⟩
        change C.d (2 * m + 1) y = r • z - x.1 at hy
        refine ⟨(-y, extraOfR (2 * m + 2) r), ?_⟩
        unfold cellDiff
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_pos rfl]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [map_neg, hy, extraToR_ofR]
        abel

end CellAttachment

-- Part 2: Even-degree concentration, Künneth tensor parity preservation, and AHSS collapse.
lemma even_concentrated_ahss
    (R : Type) [CommRing R] (H π : ℕ → Type)
    [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
    [∀ n, AddCommGroup (π n)] [∀ n, Module R (π n)]
    (hH : EvenConcentrated H) (hπ : EvenConcentrated π) :
    (EvenConcentrated (fun n => ∀ p : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, H p.1.1 ⊗[R] π p.1.2)) ∧
    (∀ t : ℕ, Subsingleton (H (t + 1) →ₗ[R] π t)) ∧
    (∀ s t r : ℕ, 2 ≤ r → Even s → Even t → Odd (s + r) ∨ Odd (t + r - 1)) ∧
    (∀ s t r : ℕ, 2 ≤ r →
      ∀ (dr : (H s →ₗ[R] π t) →ₗ[R] (H (s + r) →ₗ[R] π (t + r - 1))), dr = 0) := by
  have hparity : ∀ s t r : ℕ, 2 ≤ r → Even s → Even t → Odd (s + r) ∨ Odd (t + r - 1) := by
    rintro s t r hr ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases Nat.even_or_odd r with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · right
      refine ⟨b + c - 1, ?_⟩
      omega
    · left
      refine ⟨a + c, ?_⟩
      omega
  refine ⟨?_, ?_, hparity, ?_⟩
  · -- Künneth tensor parity preservation
    intro n hn
    refine ⟨fun f g => funext fun p => ?_⟩
    have hodd_or : Odd p.1.1 ∨ Odd p.1.2 := by
      rcases Nat.even_or_odd p.1.1 with ha | ha
      · rcases Nat.even_or_odd p.1.2 with hb | hb
        · exfalso
          rcases ha with ⟨a, ha⟩
          rcases hb with ⟨b, hb⟩
          rcases hn with ⟨k, hk⟩
          have hab := p.2
          omega
        · exact Or.inr hb
      · exact Or.inl ha
    have hsub_t : Subsingleton (H p.1.1 ⊗[R] π p.1.2) := by
      refine ⟨fun x y => ?_⟩
      have hzero : ∀ z : H p.1.1 ⊗[R] π p.1.2, z = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => rfl
        | tmul u v =>
          rcases hodd_or with ha | hb
          · have := hH p.1.1 ha
            rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]
          · have := hπ p.1.2 hb
            rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
        | add u v hu hv => rw [hu, hv, add_zero]
      rw [hzero x, hzero y]
    exact hsub_t.elim _ _
  · -- Vanishing of existence obstructions Hom(H_{t+1}, π_t)
    intro t
    rcases Nat.even_or_odd t with ht | ht
    · have hodd : Odd (t + 1) := by rcases ht with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      have := hH (t + 1) hodd
      constructor
      intro f g
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · have := hπ t ht
      constructor
      intro f g
      ext x
      exact Subsingleton.elim _ _
  · -- Vanishing of all AHSS differentials d_r (r ≥ 2)
    intro s t r hr dr
    rcases Nat.even_or_odd s with hs | hs
    · rcases Nat.even_or_odd t with ht | ht
      · rcases hparity s t r hr hs ht with hsr | htr
        · have := hH (s + r) hsr
          ext f x
          rw [Subsingleton.elim x 0, map_zero, map_zero]
        · have := hπ (t + r - 1) htr
          ext f x
          exact Subsingleton.elim _ _
      · have := hπ t ht
        have : Subsingleton (H s →ₗ[R] π t) :=
          ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
        ext f x
        rw [Subsingleton.elim f 0, map_zero]; rfl
    · have := hH s hs
      have : Subsingleton (H s →ₗ[R] π t) :=
        ⟨fun f g => by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      ext f x
      rw [Subsingleton.elim f 0, map_zero]; rfl

-- Part 3: Nontrivial uniqueness obstruction + even-concentrated unital graded algebra over ℤ
-- that is neither associative nor commutative.
section Counterexample

def CounterM : ℕ → Type
  | 0 => ℤ
  | 2 => ℤ × ℤ
  | 4 => ℤ
  | 6 => ℤ
  | _ => PUnit

def counterAdd : ∀ n, AddCommGroup (CounterM n)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 2 => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | 4 => inferInstanceAs (AddCommGroup ℤ)
  | 6 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | 3 => inferInstanceAs (AddCommGroup PUnit)
  | 5 => inferInstanceAs (AddCommGroup PUnit)
  | _ + 7 => inferInstanceAs (AddCommGroup PUnit)

local instance : ∀ n, AddCommGroup (CounterM n) := counterAdd

private lemma cm_cast_zero {j m : ℕ} (h : j = m) :
    h ▸ (0 : CounterM j) = (0 : CounterM m) := by subst h; rfl

private lemma cm_cast_add {j m : ℕ} (h : j = m) (u v : CounterM j) :
    h ▸ (u + v) = (h ▸ u) + (h ▸ v) := by subst h; rfl

private lemma cm_cast_symm {m j : ℕ} (h : m = j) (u : CounterM j) :
    h ▸ (h.symm ▸ u) = u := by subst h; rfl

def counterMul0 (j : ℕ) : ℤ →+ CounterM j →+ CounterM (0 + j) :=
  { toFun := fun a =>
      { toFun := fun x => (Nat.zero_add j).symm ▸ (a • x)
        map_zero' := by rw [smul_zero, cm_cast_zero]
        map_add' := fun x y => by rw [smul_add, cm_cast_add] }
    map_zero' := AddMonoidHom.ext fun x => by
      change (Nat.zero_add j).symm ▸ ((0 : ℤ) • x) = 0
      rw [zero_zsmul, cm_cast_zero]
    map_add' := fun a b => AddMonoidHom.ext fun x => by
      change (Nat.zero_add j).symm ▸ ((a + b) • x) =
        ((Nat.zero_add j).symm ▸ (a • x)) + ((Nat.zero_add j).symm ▸ (b • x))
      rw [add_zsmul, cm_cast_add] }

def counterMulR (i : ℕ) : CounterM (i + 1) →+ ℤ →+ CounterM (i + 1 + 0) :=
  { toFun := fun x =>
      { toFun := fun b => b • x
        map_zero' := zero_zsmul x
        map_add' := fun a b => add_zsmul x a b }
    map_zero' := AddMonoidHom.ext fun b => smul_zero b
    map_add' := fun x y => AddMonoidHom.ext fun b => smul_add b x y }

def counterMul22 : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
  { toFun := fun x =>
      { toFun := fun y => x.1 * y.2
        map_zero' := mul_zero x.1
        map_add' := fun y₁ y₂ => mul_add x.1 y₁.2 y₂.2 }
    map_zero' := AddMonoidHom.ext fun y => zero_mul y.2
    map_add' := fun x₁ x₂ => AddMonoidHom.ext fun y => add_mul x₁.1 x₂.1 y.2 }

def counterMul42 : ℤ →+ (ℤ × ℤ) →+ ℤ :=
  { toFun := fun z =>
      { toFun := fun y => z * y.1
        map_zero' := mul_zero z
        map_add' := fun y₁ y₂ => mul_add z y₁.1 y₂.1 }
    map_zero' := AddMonoidHom.ext fun y => zero_mul y.1
    map_add' := fun z₁ z₂ => AddMonoidHom.ext fun y => add_mul z₁ z₂ y.1 }

def counterMul24 : (ℤ × ℤ) →+ ℤ →+ ℤ :=
  { toFun := fun x =>
      { toFun := fun z => x.1 * z
        map_zero' := mul_zero x.1
        map_add' := fun z₁ z₂ => mul_add x.1 z₁ z₂ }
    map_zero' := AddMonoidHom.ext fun z => zero_mul z
    map_add' := fun x₁ x₂ => AddMonoidHom.ext fun z => add_mul x₁.1 x₂.1 z }

def counterMul : ∀ i j, CounterM i →+ CounterM j →+ CounterM (i + j)
  | 0, j => counterMul0 j
  | i + 1, 0 => counterMulR i
  | 2, 2 => counterMul22
  | 4, 2 => counterMul42
  | 2, 4 => counterMul24
  | _ + 1, _ + 1 => 0

lemma counterexample_nonassoc_noncomm :
    Nontrivial (ℤ →ₗ[ℤ] ℤ) ∧
    ∃ (M : ℕ → Type) (_ : ∀ n, AddCommGroup (M n))
      (e : M 0)
      (μ : ∀ i j, M i →+ M j →+ M (i + j)),
      EvenConcentrated M ∧
      (∀ n (x : M n), (Nat.zero_add n) ▸ (μ 0 n e x) = x) ∧
      (∀ n (x : M n), μ n 0 x e = x) ∧
      (∃ (x y : M 2), μ 2 2 x y ≠ μ 2 2 y x) ∧
      (∃ (x y z : M 2), μ 4 2 (μ 2 2 x y) z ≠ μ 2 4 x (μ 2 2 y z)) := by
  refine ⟨⟨⟨LinearMap.id, 0, fun h => by
    have h1 := LinearMap.congr_fun h (1 : ℤ)
    simp at h1⟩⟩, ?_⟩
  refine ⟨CounterM, counterAdd, (1 : ℤ), counterMul, ?_, ?_, ?_, ?_, ?_⟩
  · -- EvenConcentrated CounterM
    intro n hn
    match n with
    | 0 => rcases hn with ⟨k, hk⟩; omega
    | 2 => rcases hn with ⟨k, hk⟩; omega
    | 4 => rcases hn with ⟨k, hk⟩; omega
    | 6 => rcases hn with ⟨k, hk⟩; omega
    | 1 => exact inferInstanceAs (Subsingleton PUnit)
    | 3 => exact inferInstanceAs (Subsingleton PUnit)
    | 5 => exact inferInstanceAs (Subsingleton PUnit)
    | _ + 7 => exact inferInstanceAs (Subsingleton PUnit)
  · -- Left unit
    intro n x
    show (Nat.zero_add n) ▸ (counterMul0 n 1 x) = x
    dsimp only [counterMul0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [one_zsmul, cm_cast_symm]
  · -- Right unit
    intro n x
    cases n with
    | zero =>
      let x' : ℤ := x
      show counterMul0 0 x' (1 : ℤ) = x'
      dsimp only [counterMul0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change x' • (1 : ℤ) = x'
      simp
    | succ k =>
      show counterMulR k x (1 : ℤ) = x
      dsimp only [counterMulR, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact one_zsmul x
  · -- Non-commutative: (1, 0) * (0, 1) = 1 ≠ 0 = (0, 1) * (1, 0)
    refine ⟨((1, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ), ?_⟩
    show counterMul22 (1, 0) (0, 1) ≠ counterMul22 (0, 1) (1, 0)
    dsimp only [counterMul22, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    decide
  · -- Non-associative: ((1, 0) * (0, 1)) * (1, 0) = 1 ≠ 0 = (1, 0) * ((0, 1) * (1, 0))
    refine ⟨((1, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ), ((1, 0) : ℤ × ℤ), ?_⟩
    show counterMul42 (counterMul22 (1, 0) (0, 1)) (1, 0) ≠
      counterMul24 (1, 0) (counterMul22 (0, 1) (1, 0))
    dsimp only [counterMul42, counterMul22, counterMul24, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    decide

end Counterexample

-- Part 4: Homology detection rescue.
lemma homology_detection_rescue
    (H2 H3 A : Type) [CommMonoid A]
    (twist : H2 → H2) (assocL assocR : H2 → H3)
    (hur2 : H2 → (A × A → A)) (hur3 : H3 → (A × A × A → A))
    (h2 : Function.Injective hur2) (h3 : Function.Injective hur3)
    (htwist : ∀ f a b, hur2 (twist f) (a, b) = hur2 f (b, a))
    (hL : ∀ f a b c, hur3 (assocL f) (a, b, c) = hur2 f (hur2 f (a, b), c))
    (hR : ∀ f a b c, hur3 (assocR f) (a, b, c) = hur2 f (a, hur2 f (b, c)))
    (μ : H2) (hμ : ∀ a b, hur2 μ (a, b) = a * b) :
    twist μ = μ ∧ assocL μ = assocR μ := by
  constructor
  · apply h2
    funext ⟨a, b⟩
    rw [htwist, hμ, hμ, mul_comm]
  · apply h3
    funext ⟨a, b, c⟩
    rw [hL, hR, hμ, hμ, hμ, hμ, mul_assoc]

end OMA.S_mo_472392.Proof

theorem OMA.solution : type_of% @OMA.S_mo_472392.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ C m z hz
    exact OMA.S_mo_472392.Proof.attach_even_cell_homology C m z hz
  · intro R _ H π _ _ _ _ hH hπ
    exact OMA.S_mo_472392.Proof.even_concentrated_ahss R H π hH hπ
  · exact OMA.S_mo_472392.Proof.counterexample_nonassoc_noncomm
  · intro H2 H3 A _ twist assocL assocR hur2 hur3 h2 h3 htwist hL hR μ hμ
    exact OMA.S_mo_472392.Proof.homology_detection_rescue H2 H3 A twist assocL assocR
      hur2 hur3 h2 h3 htwist hL hR μ hμ
