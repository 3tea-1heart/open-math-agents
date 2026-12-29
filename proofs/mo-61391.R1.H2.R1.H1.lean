import OMAReductions.R_mo_61391_R1_H2_R1

open OMA.S_mo_61391 Finset

/-- Transport the regular action of a finite model to a numbered set. -/
private lemma sofic_of_models {Γ : Type} [Group Γ]
    (models : ∀ F : Finset Γ, ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (q : Γ → Q),
      (∀ g ∈ F, ∀ h ∈ F, q (g*h) = q g * q h) ∧ (∀ g ∈ F, g ≠ 1 → q g ≠ 1)) :
    IsSofic Γ := by
  classical
  intro F ε he
  obtain ⟨Q,inst,fin,q,prod,sep⟩ := models F
  let e := Fintype.equivFin Q
  let φ := fun g => e.symm.trans ((Equiv.mulLeft (q g)).trans e)
  have act (g) (i : Fin (Fintype.card Q)) : φ g i = e (q g * e.symm i) := rfl
  refine ⟨Fintype.card Q,φ,?_,?_⟩
  · intro g hg h hh
    have eq : φ (g*h) = (φ g : Equiv.Perm _) * φ h := by
      ext i
      rw [Equiv.Perm.mul_apply, act, act, act, prod g hg h hh, e.symm_apply_apply, mul_assoc]
    rw [eq]
    simpa [permDist] using he
  · intro g hg ne
    have free (i : Fin (Fintype.card Q)) : φ g i ≠ (1 : Equiv.Perm (Fin (Fintype.card Q))) i := by
      change φ g i ≠ i
      intro fix
      apply sep g hg ne
      apply mul_right_cancel (b := e.symm i)
      rw [one_mul]
      apply e.injective
      rw [← act,fix,e.apply_symm_apply]
    have hn : (Fintype.card Q : ℝ) ≠ 0 := by positivity
    have dist : permDist (φ g) 1 = 1 := by
      unfold permDist
      rw [filter_true_of_mem (fun i _ => free i),card_univ,Fintype.card_fin,div_self hn]
    rw [dist]
    linarith

/-- A finite test set lies in a finitely generated abelian subgroup. Keep
the torsion coordinates and reduce the free ones modulo a single large integer. -/
theorem OMA.solution : OMA.R_mo_61391_R1_H2_R1.H1 := by
  classical
  intro Γ inst comm _ _
  let _ : CommGroup Γ := { inst with mul_comm := comm }
  apply sofic_of_models
  intro F
  let H := Subgroup.closure (F : Set Γ)
  let _ : Group.FG H := Group.closure_finset_fg F
  let lift := fun g : Γ => if h : g ∈ H then (⟨g,h⟩ : H) else 1
  have val (g) (h : g ∈ H) : (lift g).val = g := by simp [lift,h]
  have inside (g) (hg : g ∈ F) : g ∈ H := Subgroup.subset_closure hg
  obtain ⟨I,J,fI,fJ,p,hp,k,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  let _ : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let d : (↥F × J) → ℕ := fun a => ((E (lift a.1.val)).1 a.2).toAdd.natAbs
  let N := univ.sup d + 1
  let _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let Q := (J → Multiplicative (ZMod N)) × ((i : I) → Multiplicative (ZMod (p i ^ k i)))
  let r : H → Q := fun x =>
    (fun j => Multiplicative.ofAdd (((E x).1 j).toAdd : ZMod N), (E x).2)
  refine ⟨Q,inferInstance,inferInstance,fun g => r (lift g),?_,?_⟩
  · intro g hg h hh
    have eq : lift (g*h) = lift g * lift h := by
      apply Subtype.ext
      change (lift (g*h)).val = (lift g).val * (lift h).val
      rw [val _ (H.mul_mem (inside g hg) (inside h hh)), val _ (inside g hg), val _ (inside h hh)]
    change r (lift (g*h)) = r (lift g) * r (lift h)
    rw [eq]
    apply Prod.ext
    · funext j
      simp [r]
      rfl
    · simp [r]
      rfl
  · intro g hg ne eq
    have trivial : E (lift g) = 1 := by
      apply Prod.ext
      · funext j
        have coord := congrArg (fun a : Q => (a.1 j).toAdd) eq
        change (((E (lift g)).1 j).toAdd : ZMod N) = 0 at coord
        have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp coord
        have sm : ((E (lift g)).1 j).toAdd.natAbs < N :=
          Nat.lt_succ_of_le (Finset.le_sup (f := d) (mem_univ (⟨g,hg⟩,j)))
        have z : ((E (lift g)).1 j).toAdd = 0 := by
          by_contra nz
          exact (not_le.mpr sm) (by simpa using Int.natAbs_le_of_dvd_ne_zero dvd nz)
        exact Multiplicative.toAdd.injective z
      · exact congrArg (fun a : Q => a.2) eq
    have e : lift g = 1 := E.injective (trivial.trans (map_one E).symm)
    apply ne
    rw [← val g (inside g hg),e]
    rfl
