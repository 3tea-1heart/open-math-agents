import OMAStatements.S_mo_212332

open OMA.S_mo_212332
open scoped Pointwise

lemma oma_fix_range {G X T : Type*} [Group G] [MulAction G X] (B : T → X) (g : G)
    (h : ∀ t, g • B t = B t) : g • Set.range B = Set.range B := by
  change (fun x => g • x) '' Set.range B = Set.range B
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨B t, ⟨t, rfl⟩, h t⟩

lemma oma_inc {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    autotopismGroup L ≤ autoparatopismGroup L := by
  intro g hg
  unfold autotopismGroup at hg
  unfold autoparatopismGroup
  change (_ ∧ _) at hg ⊢
  refine ⟨?_, hg.2⟩
  change g • Set.range (@blk r s n) = Set.range (@blk r s n)
  apply oma_fix_range
  intro t
  exact (Subgroup.mem_iInf.mp hg.1) t

lemma oma_conj {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))
    {g a : Equiv.Perm (Idx r s n)} (hg : g ∈ autoparatopismGroup L)
    (ha : a ∈ autotopismGroup L) : g * a * g⁻¹ ∈ autotopismGroup L := by
  have hc := (autoparatopismGroup L).mul_mem
    ((autoparatopismGroup L).mul_mem hg (oma_inc L ha)) ((autoparatopismGroup L).inv_mem hg)
  unfold autotopismGroup at ha ⊢
  unfold autoparatopismGroup at hg hc
  change (_ ∧ _) at ha hg hc ⊢
  refine ⟨Subgroup.mem_iInf.mpr (fun t => ?_), hc.2⟩
  have hi := (MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blocks r s n)).inv_mem hg.1
  change g⁻¹ • Set.range (@blk r s n) = Set.range (@blk r s n) at hi
  have ht : g⁻¹ • (@blk r s n t) ∈ Set.range (@blk r s n) := by
    rw [← hi]
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  obtain ⟨u, hu⟩ := ht
  have hu' : a • (@blk r s n u) = @blk r s n u := (Subgroup.mem_iInf.mp ha.1) u
  change (g * a * g⁻¹) • (@blk r s n t) = @blk r s n t
  rw [mul_smul, mul_smul, ← hu, hu', hu, ← mul_smul, mul_inv_cancel, one_smul]

lemma oma_center : ∀ a : Equiv.Perm (Fin 3), a ≠ 1 → ∃ b : Equiv.Perm (Fin 3), b * a ≠ a * b := by
  decide

lemma oma_two : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, ⟨⟨r, s, n, L, hp, ⟨e⟩, ⟨f⟩, hw⟩, hl⟩⟩
  let i := Subgroup.inclusion (oma_inc L)
  let a := e.symm (Multiplicative.ofAdd 1)
  have ha : a ≠ 1 := by
    intro h
    have ho : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    exact ho (by simpa [a] using congrArg e h)
  let p := f (i a)
  have hp' : p ≠ 1 := by
    intro h
    apply ha
    apply Subtype.ext
    have h' : i a = 1 := f.injective (by simpa [p] using h)
    exact congrArg (fun x : autoparatopismGroup L => (x : Equiv.Perm (Idx r s n))) h'
  obtain ⟨b, hb⟩ := oma_center p hp'
  obtain ⟨g, hg⟩ := f.surjective b
  let c : autotopismGroup L := ⟨↑g * ↑a * (g : Equiv.Perm (Idx r s n))⁻¹,
    oma_conj L g.property a.property⟩
  have hc : c ≠ 1 := by
    intro h
    apply ha
    apply Subtype.ext
    have hh : (g : Equiv.Perm (Idx r s n)) * ↑a * (g : Equiv.Perm (Idx r s n))⁻¹ = 1 :=
      congrArg Subtype.val h
    simpa [mul_assoc] using congrArg
      (fun x : Equiv.Perm (Idx r s n) => (g : Equiv.Perm (Idx r s n))⁻¹ * x * ↑g) hh
  have hca : c = a := by
    rcases oma_two (e c) with h | h
    · exact (hc (e.injective (by simpa using h))).elim
    · apply e.injective
      simpa [a] using h
  have hback : (g : Equiv.Perm (Idx r s n)) * ↑a * (g : Equiv.Perm (Idx r s n))⁻¹ = ↑a :=
    congrArg Subtype.val hca
  have hcomm : g * i a = i a * g := by
    apply Subtype.ext
    change (g : Equiv.Perm (Idx r s n)) * ↑a = ↑a * (g : Equiv.Perm (Idx r s n))
    simpa [mul_assoc] using congrArg (fun x : Equiv.Perm (Idx r s n) => x * ↑g) hback
  apply hb
  simpa only [map_mul, hg, p] using congrArg f hcomm
