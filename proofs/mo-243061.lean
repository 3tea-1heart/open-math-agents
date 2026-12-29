import OMAStatements.S_mo_243061
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_243061

universe u

variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

def dd (n : ℕ) (f : (Fin n → G) → A) : (Fin (n+1) → G) → A := fun g =>
  g 0 • f (fun i => g i.succ) +
    ∑ j : Fin (n+1), ((-1:ℤ)^((j:ℕ)+1)) • f (Fin.contractNth j (· * ·) g)

theorem prod_contract {n : ℕ} (j : Fin n) (g : Fin (n+1) → G) :
    (List.ofFn (Fin.contractNth j.castSucc (· * ·) g)).prod = (List.ofFn g).prod := by
  have h := congrFun (Fin.partialProd_contractNth g j.castSucc) (Fin.last n)
  rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ j.2, Fin.succ_last] at h
  simpa [Fin.partialProd, List.take_of_length_le] using h

theorem leibniz (p q : ℕ) (f : (Fin p → G) → A) (h : (Fin q → G) → A) (g : Fin (p+q+1) → G) :
    dd (p+q) (cupCochain f h) g =
      cupCochain (dd p f) h (fun i => g (Fin.cast (by omega) i)) +
        ((-1:ℤ)^p) • cupCochain (p := p) (q := q+1) f (dd q h) g := by
  let F (k : Fin (p+1)) := g (Fin.cast (by omega : p+1+q = p+q+1) (Fin.castAdd q k))
  let F' (i : Fin p) := g (Fin.castAdd (q+1) i)
  let B (j : Fin (q+1)) := g (Fin.natAdd p j :)
  change _ = dd p f F * ((List.ofFn F).prod •
      h (fun j => g (Fin.cast (by omega : p+1+q = p+q+1) (Fin.natAdd (p+1) j)))) +
    (-1:ℤ)^p • (f F' * ((List.ofFn F').prod • dd q h B))
  have hc : (fun j => g (Fin.cast (by omega : p+1+q = p+q+1) (Fin.natAdd (p+1) j))) =
      fun j => B j.succ := funext fun j => congrArg g (Fin.ext (Nat.succ_add_eq_add_succ p j))
  have h0 : g 0 • cupCochain f h (fun i => g i.succ) =
      F 0 • f (fun i => F i.succ) * ((List.ofFn F).prod • h (fun j => B j.succ)) := by
    rw [List.ofFn_succ, List.prod_cons, mul_smul]
    exact smul_mul' ..
  have hl (i : Fin p) : cupCochain f h (Fin.contractNth (Fin.castAdd (q+1) i) (· * ·) g) =
      f (Fin.contractNth i.castSucc (· * ·) F) * ((List.ofFn F).prod • h (fun j => B j.succ)) := by
    rw [← prod_contract i F]
    exact congrArg (fun z => _ * (_ • h z)) (funext fun j =>
      Fin.contractNth_apply_of_gt _ _ _ _ (Nat.lt_add_right _ i.2))
  have hr (k : Fin (q+1)) : cupCochain f h (Fin.contractNth (Fin.natAdd p k :) (· * ·) g) =
      f F' * ((List.ofFn F').prod • h (Fin.contractNth k (· * ·) B)) := by
    have a : (fun i => Fin.contractNth (Fin.natAdd p k :) (· * ·) g (Fin.castAdd q i)) = F' :=
      funext fun i => Fin.contractNth_apply_of_lt _ _ _ _ (Nat.lt_add_right _ i.2)
    have b : (fun j => Fin.contractNth (Fin.natAdd p k :) (· * ·) g (Fin.natAdd p j)) =
        Fin.contractNth k (· * ·) B := by
      funext j
      simp [Fin.contractNth]
      rfl
    simp only [cupCochain, a, b]
  have e (x : A) : (List.ofFn F').prod • B 0 • x = (List.ofFn F).prod • x := by
    rw [List.ofFn_succ', List.prod_concat, mul_smul]
    rfl
  have e' : Fin.contractNth (Fin.last p) (· * ·) F = F' :=
    funext fun i => Fin.contractNth_apply_of_lt _ _ _ _ i.2
  rw [hc]
  simp only [dd]
  erw [Fin.sum_univ_add (a := p) (b := q+1)]
  rw [Fin.sum_univ_castSucc (n := p)]
  simp only [h0, hl, hr, e', Fin.val_castAdd, Fin.val_natAdd, Fin.val_last, Fin.val_castSucc,
    smul_add, e, Finset.smul_sum, smul_comm (_ : G) (_ : ℤ), mul_add, Finset.mul_sum,
    mul_smul_comm, add_mul, Finset.sum_mul, smul_mul_assoc, pow_add, pow_succ, mul_smul,
    neg_smul, one_smul, smul_neg, neg_mul, mul_neg]
  abel

open CategoryTheory groupCohomology

theorem iCoc_inj (n : ℕ) : Function.Injective (iCocycles (coefficientRep G A) n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem pi_surj (n : ℕ) : Function.Surjective (π (coefficientRep G A) n) :=
  fun c => groupCohomology_induction_on c fun x => ⟨x, rfl⟩

theorem cyc_d (n : ℕ) (z : cocycles (coefficientRep G A) n) :
    dd n (iCocycles (coefficientRep G A) n z) = 0 := by
  have h := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains (coefficientRep G A)) n (n+1)) z)
  rwa [inhomogeneousCochains.d_def] at h

theorem iCoc_to (m : ℕ) (F : (Fin m → G) → A) : iCocycles (coefficientRep G A) (m+1)
    (toCocycles (coefficientRep G A) m (m+1) F) = dd m F := by
  have h := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains (coefficientRep G A)) m (m+1)) F)
  rwa [inhomogeneousCochains.d_def] at h

theorem ker_exact (i n : ℕ) (hi : (ComplexShape.up ℕ).prev n = i)
    (z : cocycles (coefficientRep G A) n) (hz : π (coefficientRep G A) n z = 0) :
    ∃ F, toCocycles (coefficientRep G A) i n F = z :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (.mk _ _ (HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains (coefficientRep G A)) i n))
    (HomologicalComplex.homologyIsCokernel _ i n hi)) z hz

theorem pi_zero_of {n m : ℕ} (hn : m+1 = n) (z : cocycles (coefficientRep G A) n)
    (F : (Fin m → G) → A)
    (hz : ∀ g, iCocycles (coefficientRep G A) n z g = dd m F (fun i => g (Fin.cast hn i))) :
    π (coefficientRep G A) n z = 0 := by
  subst hn
  rw [iCoc_inj _ ((funext hz).trans (iCoc_to m F).symm)]
  exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains (coefficientRep G A)) m _) F)

noncomputable def cup0 {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : cocycles (coefficientRep G A) (p+q) :=
  cocyclesMk (cupCochain (iCocycles _ p x) (iCocycles _ q y)) <| funext fun g => by
    show dd _ _ g = 0
    rw [leibniz, cyc_d, cyc_d]
    simp [cupCochain]

theorem iCoc_cupZ {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : iCocycles (coefficientRep G A) (p+q) (cup0 x y) =
      cupCochain (iCocycles (coefficientRep G A) p x) (iCocycles (coefficientRep G A) q y) := by
  rw [cup0, iCocycles_mk]

noncomputable def cupZ {p q : ℕ} : cocycles (coefficientRep G A) p →+
    cocycles (coefficientRep G A) q →+ cocycles (coefficientRep G A) (p+q) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (cup0 x) fun y y' => iCoc_inj _ <| by
      rw [map_add, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ, map_add]
      funext g
      simp [cupCochain, mul_add])
    fun x x' => AddMonoidHom.ext fun y => iCoc_inj _ <| by
      show iCocycles _ _ (cup0 _ _) = iCocycles _ _ (cup0 _ _ + cup0 _ _)
      rw [map_add, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ, map_add]
      funext g
      simp [cupCochain, add_mul]

theorem lemA {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (hx : π (coefficientRep G A) p x = 0) :
    π (coefficientRep G A) (p+q) (cupZ x y) = 0 := by
  rcases p with _ | m
  · obtain ⟨F, rfl⟩ := ker_exact 0 0 (by simp) x hx
    simp [HomologicalComplex.toCycles_eq_zero]
  · obtain ⟨F, rfl⟩ := ker_exact m (m+1) (by simp) x hx
    refine pi_zero_of (m := m+q) (by omega) _ (cupCochain F (iCocycles _ q y)) fun g => ?_
    erw [iCoc_cupZ]
    rw [leibniz, cyc_d, iCoc_to]
    simp [cupCochain]

theorem lemB {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (hy : π (coefficientRep G A) q y = 0) :
    π (coefficientRep G A) (p+q) (cupZ x y) = 0 := by
  rcases q with _ | m
  · obtain ⟨F, rfl⟩ := ker_exact 0 0 (by simp) y hy
    simp [HomologicalComplex.toCycles_eq_zero]
  · obtain ⟨F, rfl⟩ := ker_exact m (m+1) (by simp) y hy
    refine pi_zero_of (n := p+(m+1)) (m := p+m) rfl _ (((-1:ℤ)^p) • cupCochain (iCocycles _ p x) F) fun g => ?_
    have s : dd (p+m) (((-1:ℤ)^p) • cupCochain (iCocycles _ p x) F) =
        ((-1:ℤ)^p) • dd (p+m) (cupCochain (iCocycles (coefficientRep G A) p x) F) :=
      map_zsmul (inhomogeneousCochains.d (coefficientRep G A) (p+m)).hom _ _
    erw [iCoc_cupZ]
    rw [iCoc_to, s, Pi.smul_apply, leibniz, cyc_d]
    simp [cupCochain, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]

abbrev HC (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] (n : ℕ) : Type u :=
  groupCohomology (coefficientRep G A) n

noncomputable def mulH {p q : ℕ} : HC G A p →+ HC G A q →+ HC G A (p+q) :=
  (π _ p).hom.toAddMonoidHom.liftOfSurjective (pi_surj p)
    ⟨((π _ q).hom.toAddMonoidHom.liftOfSurjective (pi_surj q)
      ⟨(cupZ.compr₂ (π (coefficientRep G A) (p+q)).hom.toAddMonoidHom).flip,
        fun y hy => AddMonoidHom.ext fun x => lemB x y hy⟩).flip,
      fun x hx => AddMonoidHom.ext fun d => by
        obtain ⟨y, rfl⟩ := pi_surj q d
        rw [AddMonoidHom.flip_apply]
        erw [AddMonoidHom.liftOfRightInverse_comp_apply]
        exact lemA x y hx⟩

theorem mulH_pi {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    mulH (π (coefficientRep G A) p x) (π (coefficientRep G A) q y) =
      π (coefficientRep G A) (p+q) (cupZ x y) := by
  erw [mulH, AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.flip_apply,
    AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

noncomputable def oneZ : cocycles (coefficientRep G A) 0 :=
  cocyclesMk (fun _ => (1 : A)) <| funext fun g => show dd 0 (fun _ => (1 : A)) g = 0 by
    simp [dd, smul_one]

theorem iCoc_oneZ : iCocycles (coefficientRep G A) 0 oneZ = fun _ => (1 : A) := by
  rw [oneZ, iCocycles_mk]

theorem sigma_eq {n m : ℕ} (h : n = m) (z : cocycles (coefficientRep G A) n)
    (z' : cocycles (coefficientRep G A) m) {c : HC G A n} {d : HC G A m}
    (hc : c = π (coefficientRep G A) n z) (hd : d = π (coefficientRep G A) m z')
    (H : ∀ g : Fin m → G, iCocycles (coefficientRep G A) n z (fun i => g (Fin.cast h i)) =
      iCocycles (coefficientRep G A) m z' g) :
    (⟨n, c⟩ : GradedMonoid (HC G A)) = ⟨m, d⟩ := by
  subst h hc hd
  rw [iCoc_inj _ (a₁ := z) (a₂ := z') (funext H)]

noncomputable def theRing : DirectSum.GRing (HC G A) :=
  letI i : GradedMonoid.GOne (HC G A) := ⟨π (coefficientRep G A) 0 oneZ⟩
  letI j : GradedMonoid.GMul (HC G A) := ⟨fun a b => mulH a b⟩
  { i, j with
    one_mul := by
      rintro ⟨n, c⟩
      obtain ⟨x, rfl⟩ := pi_surj n c
      refine sigma_eq (zero_add n) (cupZ oneZ x) x (mulH_pi _ _) rfl fun g => ?_
      erw [iCoc_cupZ, iCoc_oneZ]
      simp [cupCochain]
    mul_one := by
      rintro ⟨n, c⟩
      obtain ⟨x, rfl⟩ := pi_surj n c
      refine sigma_eq (add_zero n) (cupZ x oneZ) x (mulH_pi _ _) rfl fun g => ?_
      erw [iCoc_cupZ, iCoc_oneZ]
      simp [cupCochain, smul_one]
    mul_assoc := by
      rintro ⟨a, c1⟩ ⟨b, c2⟩ ⟨c, c3⟩
      obtain ⟨x, rfl⟩ := pi_surj a c1
      obtain ⟨y, rfl⟩ := pi_surj b c2
      obtain ⟨z, rfl⟩ := pi_surj c c3
      refine sigma_eq (add_assoc a b c) (cupZ (cupZ x y) z) (cupZ x (cupZ y z))
        ((congrArg (mulH · _) (mulH_pi x y)).trans (mulH_pi _ _))
        ((congrArg (mulH _) (mulH_pi y z)).trans (mulH_pi _ _)) fun g => ?_
      erw [iCoc_cupZ, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ]
      simp [cupCochain, List.ofFn_add (n := a), smul_mul', mul_smul, mul_assoc,
        Fin.natAdd_natAdd]
      rfl
    mul_zero := fun a => map_zero (mulH a)
    zero_mul := fun b => DFunLike.congr_fun (map_zero mulH) b
    mul_add := fun a => map_add (mulH a)
    add_mul := fun a b c => DFunLike.congr_fun (map_add mulH a b) c
    natCast := fun n => n • i.one
    natCast_zero := zero_smul _ _
    natCast_succ := fun n => succ_nsmul _ n
    intCast := fun n => n • i.one
    intCast_ofNat := fun n => natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n }

theorem cupRingThm (G A : Type u) [Group G] [Finite G] [Ring A] [MulSemiringAction G A] :
    ∃ S : DirectSum.GRing (HC G A), (∃ z : cocycles (coefficientRep G A) 0,
      (∀ g, iCocycles _ 0 z g = (1 : A)) ∧ π _ 0 z = GradedMonoid.GOne.one (A := HC G A)) ∧
    ∀ (p q) (x : cocycles (coefficientRep G A) p) (y : cocycles (coefficientRep G A) q),
      ∃ z : cocycles (coefficientRep G A) (p+q),
        (∀ g, iCocycles _ (p+q) z g = cupCochain (iCocycles _ p x) (iCocycles _ q y) g) ∧
        π _ (p+q) z = GradedMonoid.GMul.mul (A := HC G A) (π _ p x) (π _ q y) :=
  ⟨theRing, ⟨oneZ, congrFun iCoc_oneZ, rfl⟩,
    fun _ _ x y => ⟨cupZ x y, congrFun (iCoc_cupZ x y), (mulH_pi x y).symm⟩⟩

end OMA.S_mo_243061

theorem OMA.solution : type_of% @OMA.S_mo_243061.main := OMA.S_mo_243061.cupRingThm
