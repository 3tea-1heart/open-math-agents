import OMAStatements.S_mo_336616
-- Everything is tested on generalized eigenvectors: such an x lies in W n exactly when its weight is at most n (theorem A).
open OMA.S_mo_336616 TensorProduct Submodule
section
variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  {P : ℤ → Set K} {F : Module.End K V} {G : Module.End K U} {W : ℤ → Submodule K V} {μ ν : K} {x : V} {y : U}

theorem I (h : x ∈ F.maxGenEigenspace μ) (Q : V → Prop) (z : Q 0) (s : ∀ z, Q (F z - μ • z) → Q z) : Q x := by
  rw [F.mem_maxGenEigenspace] at h
  obtain ⟨k, h⟩ := h
  induction k generalizing x with
  | zero => simp_all
  | succ k i => exact s x (i (by simpa [pow_succ] using h))

theorem J (h : F x - μ • x ∈ F.maxGenEigenspace μ) : x ∈ F.maxGenEigenspace μ := by
  have ⟨k, h⟩ := (F.mem_maxGenEigenspace μ _).1 h
  exact (F.mem_maxGenEigenspace μ x).2 ⟨k + 1, by simpa [pow_succ] using h⟩

theorem T (h : x ∈ F.maxGenEigenspace μ) (k : y ∈ G.maxGenEigenspace ν) :
    x ⊗ₜ y ∈ Module.End.maxGenEigenspace (TensorProduct.map F G) (μ * ν) :=
  I h (fun v => ∀ z ∈ G.maxGenEigenspace ν, v ⊗ₜ z ∈ _) (by simp) (fun v i z h => (I h (fun w => w ∈ G.maxGenEigenspace ν ∧ v ⊗ₜ w ∈ _) (by simp) fun w j => ⟨J j.1, J (by
    convert add_mem (add_mem (i _ j.1) (smul_mem _ ν (i _ (J j.1)))) (smul_mem _ μ j.2) using 1
    simp [sub_tmul, tmul_sub, ← smul_tmul']
    module)⟩).2) y k

theorem N (f : V →ₗ[K] U) (e : ∀ x, f (F x) = G (f x)) (h : x ∈ F.maxGenEigenspace μ) : f x ∈ G.maxGenEigenspace μ :=
  I h (f · ∈ G.maxGenEigenspace μ) (by simp) fun y i => J (by simpa [e] using i)

theorem A (h : HasPureGraded P F W) (k : x ∈ F.maxGenEigenspace μ) : x = 0 ∨ ∃ i, μ ∈ P i ∧ ∀ n, x ∈ W n ↔ i ≤ n := by
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨m, ⟨a, r⟩, ⟨b, t⟩, s, p⟩ := h
  have ⟨i, u, v⟩ := Int.exists_least_of_bdd (P := (x ∈ W ·)) ⟨a, fun z h => not_lt.1 fun l => n (by simpa [r] using m l.le h)⟩ ⟨b, by simp [t]⟩
  refine ⟨i, by_contra fun c => ?_, fun n => ⟨v n, (m · u)⟩⟩
  have := v _ (I k (fun y => y ∈ W i → y ∈ W (i - 1)) (by simp) (fun y h k => by_contra fun l => c (p i μ y k l (h (sub_mem (s i y k) (smul_mem _ _ k))))) u)
  omega

theorem D [IsAlgClosed K] [FiniteDimensional K V] {A B : Submodule K V} (h : ∀ x ∈ A, F x ∈ A) (k : ∀ μ, ∀ x ∈ A, x ∈ F.maxGenEigenspace μ → x ∈ B) : A ≤ B :=
  (eq_iSup_inf_genEigenspace ⊤ h F.iSup_maxGenEigenspace_eq_top).le.trans (iSup_le fun μ x h => k μ x h.1 h.2)

variable (s : ∀ i j μ, μ ∈ P i → μ ∈ P j → i = j)
include s

theorem R : iSupIndep (weightSpace P F) := fun i =>
  (F.independent_maxGenEigenspace.disjoint_biSup_biSup (disjoint_compl_right (a := P i))).mono_right (iSup₂_le fun j h => biSup_mono fun μ k l => h (s j i μ k l))

theorem S [IsAlgClosed K] [FiniteDimensional K V] (h : HasPureGraded P F W) (n : ℤ) : W n = ⨆ i ≤ n, weightSpace P F i := by
  refine le_antisymm (D (h.2.2.2.1 n) fun μ x k l => ?_) (iSup₂_le fun i k => iSup₂_le fun μ m x l => ?_) <;>
    obtain rfl | ⟨j, u, v⟩ := A h l
  · simp
  · exact mem_iSup_of_mem j (mem_iSup_of_mem ((v n).1 k) (mem_iSup_of_mem μ (mem_iSup_of_mem u l)))
  · simp
  · exact (v n).2 (s j i μ u m ▸ k)

theorem Z [IsAlgClosed K] [FiniteDimensional K V] (h : HasPureGraded P F W) : ⨆ i, weightSpace P F i = ⊤ := by
  have ⟨b, k⟩ := h.2.2.1
  exact top_unique (k ▸ S s h b ▸ iSup₂_le fun i _ => le_iSup _ i)

end

theorem OMA.solution : type_of% @OMA.S_mo_336616.main := fun K _ _ P s m V _ _ _ F W h => by
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R s) (Z s h), S s h, fun U _ _ _ G L k => ?_⟩
  have g : weightSpace P (TensorProduct.map F G) = fun n => ⨆ i, map₂ (mk K V U) (weightSpace P F i) (weightSpace P G (n - i)) := by
    refine (((R s).le_iff_eq_of_iSup_eq_top ?_).1 fun k => ?_).symm
    · rw [eq_top_iff, ← map₂_mk_top_top_eq_top, ← Z s h, ← Z s k]
      simp only [map₂_iSup_left, map₂_iSup_right, iSup_le_iff]
      exact fun i j => le_iSup_of_le (j + i) (le_iSup_of_le j (by simp))
    · simp only [weightSpace, map₂_iSup_left, map₂_iSup_right, iSup_le_iff, map₂_le]
      intro i ν b μ a x hx y hy
      exact mem_iSup_of_mem (μ * ν) (mem_iSup_of_mem (by simpa using m _ _ _ _ a b) (T hx hy))
  refine ⟨fun f e n => ⟨map_le_iff_le_comap.2 (iSup₂_le fun μ m x h => mem_iSup_of_mem μ (mem_iSup_of_mem m (N f e h))), ?_⟩, congrFun g, fun n => ?_⟩
  · have c {μ x} (l : x ∈ F.maxGenEigenspace μ) : f x = 0 ∨ (x ∈ W n ↔ f x ∈ L n) := by
      obtain rfl | ⟨i, u, v⟩ := A h l
      · simp
      obtain h | ⟨j, w, l⟩ := A k (N f e l)
      · exact .inl h
      · simp [v, l, s i j _ u w]
    apply le_antisymm
    · refine le_inf (map_le_iff_le_comap.2 (D (h.2.2.2.1 n) fun μ x a l => ?_)) LinearMap.map_le_range
      obtain h | h := c l <;> simp_all
    · rintro _ ⟨a, x, rfl⟩
      refine D (A := (L n).comap f) (B := ((W n).map f).comap f) (F := F) (fun x h => by simpa [e] using k.2.2.2.1 n _ h) (fun μ x a l => ?_) a
      obtain h | h := c l
      · simp [h]
      · exact ⟨x, h.2 a, rfl⟩
  · simp only [S s h, S s k, g, map₂_iSup_left, map₂_iSup_right]
    apply le_antisymm <;> simp only [iSup_le_iff]
    · intro i b hb a ha
      exact le_iSup₂_of_le (a + b) (by omega) (le_iSup_of_le a (by simp))
    · exact fun k h a => le_iSup_of_le a (le_iSup₂_of_le (k - a) (by omega) (le_iSup₂_of_le a le_rfl le_rfl))
