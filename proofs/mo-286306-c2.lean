import OMAStatements.S_mo_286306_c2

namespace OMA.P_mo_286306_c2
open OMA.S_mo_286306_c2
open CategoryTheory MonoidalCategory TensorProduct

section elem
variable {M : Type*} [AddCommGroup M]

lemma exists_rep_aux (q : ℕ) (x : M ⊗[ℤ] ZMod q) : ∃ c : M, c ⊗ₜ[ℤ] (1 : ZMod q) = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c a =>
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨k • c, ?_⟩
    rw [TensorProduct.smul_tmul]
    simp
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, TensorProduct.add_tmul _ _ _⟩

lemma exists_div_aux (q : ℕ) (c : M) (h : c ⊗ₜ[ℤ] (1 : ZMod q) = 0) : ∃ b : M, (q : ℤ) • b = c := by
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (q : ℤ)
  let g : ℤ →ₗ[ℤ] ZMod q := (Int.castAddHom (ZMod q)).toIntLinearMap
  have hfg : Function.Exact f g := by
    intro x
    simp only [f, g, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Set.mem_range, LinearMap.lsmul_apply, smul_eq_mul]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  have hg : Function.Surjective g := ZMod.intCast_surjective
  have := lTensor_exact M hfg hg
  obtain ⟨y, hy⟩ := (this (c ⊗ₜ[ℤ] (1 : ℤ))).1 (by
    rw [LinearMap.lTensor_tmul]
    simpa [g] using h)
  refine ⟨TensorProduct.rid ℤ M y, ?_⟩
  have h2 : ∀ y : M ⊗[ℤ] ℤ, TensorProduct.rid ℤ M (LinearMap.lTensor M f y)
      = (q : ℤ) • TensorProduct.rid ℤ M y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a k => simp [f, mul_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
  rw [← h2, hy]
  simp

lemma exists_rep [inst : Module ℤ M] (q : ℕ) (x : M ⊗[ℤ] ZMod q) :
    ∃ c : M, c ⊗ₜ[ℤ] (1 : ZMod q) = x := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact exists_rep_aux q x

lemma exists_div [inst : Module ℤ M] (q : ℕ) (c : M) (h : c ⊗ₜ[ℤ] (1 : ZMod q) = 0) :
    ∃ b : M, (q : ℤ) • b = c := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact exists_div_aux q c h

lemma smul_tens [inst : Module ℤ M] (m : ℕ) (q : ℤ) (b : M) (a : ZMod m)
    (ha : a = q • (1 : ZMod m)) : b ⊗ₜ[ℤ] a = (q • b) ⊗ₜ[ℤ] (1 : ZMod m) := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  rw [ha]
  exact (TensorProduct.smul_tmul q b 1).symm

lemma inj_smul [inst : Module ℤ M] [Module.Free ℤ M] (k : ℤ) (hk : k ≠ 0) (a b : M)
    (h : k • a = k • b) : a = b := by
  have h2 : k • (a - b) = 0 := by rw [zsmul_sub, h, sub_self]
  have h3 := (int_smul_eq_zsmul inst k (a - b)).trans h2
  have : Module.IsTorsionFree ℤ M := inferInstance
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hk)

end elem

instance chains_free (X : TopCat.{0}) (n : ℕ) : Module.Free ℤ ((chains X).X n) := by
  classical
  let I := (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))
  let e : (chains X).X n ≅ ModuleCat.of ℤ (DirectSum I fun _ => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ)) :=
    ModuleCat.coprodIsoDirectSum (fun _ : I => ModuleCat.of ℤ ℤ)
  have : Module.Free ℤ (DirectSum I fun _ => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ)) :=
    inferInstanceAs (Module.Free ℤ (Π₀ _ : I, ℤ))
  exact Module.Free.of_equiv e.toLinearEquiv.symm

lemma mulMap_intCast (q : ℕ) (k : ℤ) : mulMap q (k : ZMod q) = (q : ZMod (q ^ 2)) * k := by
  simp [mulMap]

lemma redMap_intCast (q : ℕ) (k : ℤ) : redMap q (k : ZMod (q ^ 2)) = k := by
  simp [redMap]

lemma mulMap_inj (q : ℕ) (hq : q ≠ 0) : Function.Injective (mulMap q) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [mulMap_intCast] at ha
  have : (((q : ℤ) * k : ℤ) : ZMod (q ^ 2)) = 0 := by push_cast; exact ha
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this ⊢
  push_cast at this
  rw [pow_two] at this
  exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hq) this

lemma redMap_surj (q : ℕ) : Function.Surjective (redMap q) := by
  intro a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨k, redMap_intCast q k⟩

lemma exact_maps (q : ℕ) : Function.Exact (mulMap q) (redMap q) := by
  intro a
  constructor
  · intro ha
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [redMap_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    obtain ⟨m, rfl⟩ := ha
    exact ⟨m, by rw [mulMap_intCast]; push_cast; rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b
    have : (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) = (((q : ℤ) * k : ℤ) : ZMod (q ^ 2)) := by
      push_cast; rfl
    rw [mulMap_intCast, this, redMap_intCast]
    simp

lemma shortExact (X : TopCat.{0}) (q : ℕ) (hq : q ≠ 0) : (bocksteinSeq X q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact Module.Flat.lTensor_exact (R := ℤ) ((chains X).X n)
      (f := (mulMap q).toIntLinearMap) (g := (redMap q).toIntLinearMap) (exact_maps q)
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.lTensor_preserves_injective_linearMap (R := ℤ) (M := (chains X).X n)
      (mulMap q).toIntLinearMap (mulMap_inj q hq)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.lTensor_surjective (R := ℤ) ((chains X).X n)
      (g := (redMap q).toIntLinearMap) (redMap_surj q)

lemma d_tensorOne (X : TopCat.{0}) (m i j : ℕ) (c : (chains X).X i) :
    (chainsMod X m).d i j (tensorOne m c) = tensorOne m ((chains X).d i j c) := rfl

lemma f_tensorOne (X : TopCat.{0}) (q n : ℕ) (b : (chains X).X n) :
    (bocksteinSeq X q).f.f n (tensorOne q b) = tensorOne (q ^ 2) ((q : ℤ) • b) := by
  change b ⊗ₜ[ℤ] (mulMap q 1) = ((q : ℤ) • b) ⊗ₜ[ℤ] (1 : ZMod (q ^ 2))
  have h1 : mulMap q 1 = (q : ℤ) • (1 : ZMod (q ^ 2)) := by
    simpa using mulMap_intCast q 1
  exact smul_tens (M := (chains X).X n) (q ^ 2) q b _ h1

lemma g_tensorOne (X : TopCat.{0}) (q n : ℕ) (c : (chains X).X n) :
    (bocksteinSeq X q).g.f n (tensorOne (q ^ 2) c) = tensorOne q c := by
  change c ⊗ₜ[ℤ] (redMap q 1) = c ⊗ₜ[ℤ] (1 : ZMod q)
  have := redMap_intCast q 1
  congr 1
  simpa using this

lemma key (X : TopCat.{0}) (q : ℕ) (hS : (bocksteinSeq X q).ShortExact) (n : ℕ)
    (h : (chainsMod X q).homology (n + 1)) (c : (chains X).X (n + 1)) (b : (chains X).X n)
    (hc : IsClassOf h (tensorOne q c)) (hb : (q : ℤ) • b = (chains X).d (n + 1) n c) :
    IsClassOf (K := chainsMod X q) (hS.δ (n + 1) n (by simp) h) (tensorOne q b) := by
  obtain ⟨z, hz, rfl⟩ := hc
  have hcyc : (bocksteinSeq X q).X₃.d (n + 1) n (tensorOne q c) = 0 := by
    change (chainsMod X q).d (n + 1) n (tensorOne q c) = 0
    rw [← hz, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  have h1 : (bocksteinSeq X q).f.f n (tensorOne q b)
      = (bocksteinSeq X q).X₂.d (n + 1) n (tensorOne (q ^ 2) c) := by
    rw [f_tensorOne, hb]
    rfl
  have hδ := hS.δ_apply (n + 1) n (by simp) (tensorOne q c) hcyc (tensorOne (q ^ 2) c)
    (g_tensorOne X q (n + 1) c) (tensorOne q b) h1 _ rfl
  have hz' : (bocksteinSeq X q).X₃.cyclesMk (i := n + 1) (tensorOne q c) n
      ((ComplexShape.down ℕ).next_eq' (by simp)) hcyc = z := by
    apply (ModuleCat.mono_iff_injective ((chainsMod X q).iCycles (n + 1))).1 inferInstance
    rw [hz]
    exact HomologicalComplex.i_cyclesMk (K := chainsMod X q) _ _ _ _
  rw [hz'] at hδ
  exact ⟨_, HomologicalComplex.i_cyclesMk (K := chainsMod X q) _ _ _ _, hδ.symm⟩

end OMA.P_mo_286306_c2

open OMA.S_mo_286306_c2 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_286306_c2.main := by
  intro X p r hp hr
  have hq : p ^ r ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨OMA.P_mo_286306_c2.shortExact X _ hq, fun n h => ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((chainsMod X (p ^ r)).homologyπ (n + 1))).1 inferInstance h
    obtain ⟨c, hc⟩ := OMA.P_mo_286306_c2.exists_rep (M := ((chains X).X (n + 1) : Type)) (p ^ r)
      (show TensorProduct ℤ ((chains X).X (n + 1)) (ZMod (p ^ r)) from (chainsMod X (p ^ r)).iCycles (n + 1) z)
    exact ⟨c, z, hc.symm, rfl⟩
  · intro c hc
    have hd : tensorOne (p ^ r) ((chains X).d (n + 1) n c) = 0 := by
      obtain ⟨z, hz, -⟩ := hc
      rw [← OMA.P_mo_286306_c2.d_tensorOne, ← hz, ← ConcreteCategory.comp_apply,
        HomologicalComplex.iCycles_d]
      rfl
    obtain ⟨b, hb⟩ := OMA.P_mo_286306_c2.exists_div (M := (chains X).X n) (p ^ r)
      ((chains X).d (n + 1) n c) hd
    have hb' := hb
    push_cast at hb'
    refine ⟨b, hb', fun b' h' => ?_, OMA.P_mo_286306_c2.key X _ _ n h c b hc hb⟩
    rw [← hb'] at h'
    have hp0 : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (by exact_mod_cast hp.ne_zero)
    exact OMA.P_mo_286306_c2.inj_smul _ hp0 _ _ h'
