import OMAStatements.S_mo_396680

/-!
We prove injectivity by eliminating one generator at a time. For a chosen generator e,
the iterated brackets ad(e)^n(y) with y different from e serve as replacement generators.
In the associative algebra, represent e by the derivation shifting n, and each y by
left multiplication by the generator indexed by (0,y). Acting on 1 recovers the
associative expression on the replacement generators. On the Lie side, a bracket tree
containing e becomes a combination of trees with fewer leaves, plus a scalar multiple of e.
The induction is on the number of leaves and then on a finite set of trees spanning the element:
setting e to zero discards one tree, and what remains of the element involves e in every tree.
-/

noncomputable section

namespace OMA.S_mo_396680

local instance {A : Type*} [Ring A] : LieRing A :=
  .ofAssociativeRing

variable (R : Type*) [CommRing R] {X Y : Type*}

/-- The square-zero extension records each generator and its derivative. -/
def lifted : FreeAlgebra R (ℕ × Y) →ₐ[R]
    TrivSqZeroExt (FreeAlgebra R (ℕ × Y)) (FreeAlgebra R (ℕ × Y)) :=
  FreeAlgebra.lift R fun x => .inl (FreeAlgebra.ι R x) + .inr (FreeAlgebra.ι R (x.1 + 1, x.2))

def shift : Module.End R (FreeAlgebra R (ℕ × Y)) :=
  (TrivSqZeroExt.sndHom _ _).restrictScalars R ∘ₗ (lifted R).toLinearMap

theorem shift_bracket (x : ℕ × Y) :
    ⁅shift R (Y := Y), Algebra.lmul R _ (FreeAlgebra.ι R x)⁆ = Algebra.lmul R _ (FreeAlgebra.ι R (x.1 + 1, x.2)) := by
  have h (a) : (lifted R (Y := Y) a).fst = a := by
    induction a using FreeAlgebra.induction <;> simp_all [lifted] <;> rfl
  refine LinearMap.ext fun b => ?_
  change (lifted R (_ * b)).snd - _ * (lifted R b).snd = _ * b
  simp_all [lifted]

def replace (e : X) : FreeLieAlgebra R (ℕ × {x // x ≠ e}) →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R fun x => (LieAlgebra.ad R _ (FreeLieAlgebra.of R e) ^ x.1) (FreeLieAlgebra.of R x.2.1)

theorem rho_replace (e : X) (c : R) (w : FreeLieAlgebra R (ℕ × {x // x ≠ e}))
    (h : rho R X (c • FreeLieAlgebra.of R e + replace R e w) = 0) : rho R _ w = 0 := by
  classical
  let φ := (FreeAlgebra.lift R fun x : X => if h : x = e then shift R (Y := {x // x ≠ e}) else
    Algebra.lmul R _ (FreeAlgebra.ι R (0, ⟨x, h⟩))).toLieHom.comp (rho R X)
  have hr : φ.comp (replace R e) = (Algebra.lmul R _).toLieHom.comp (rho R _) := by
    refine FreeLieAlgebra.hom_ext fun ⟨n, y⟩ => ?_
    induction n with
    | zero => simp [φ, rho, replace, y.2]
    | succ n ih =>
      simp [replace, pow_succ'] at ih ⊢
      rw [ih]
      simpa [φ, rho] using shift_bracket R (n, y)
  have := congr($(show φ (c • FreeLieAlgebra.of R e + replace R e w) = 0 by simp [φ, h]) 1)
  rw [map_add, map_smul, ← LieHom.comp_apply φ, hr] at this
  simpa [φ, rho, shift] using this

def labels : FreeMagma X → List X
  | .of x => [x]
  | .mul a b => labels a ++ labels b

def tree : FreeMagma X → FreeLieAlgebra R X
  | .of x => FreeLieAlgebra.of R x
  | .mul a b => ⁅tree a, tree b⁆

def bounded (X : Type*) (n : ℕ) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R (tree R '' {t | (labels t).length ≤ n})

theorem mem_bounded (t : FreeMagma X) {n : ℕ} (h : (labels t).length ≤ n) :
    tree R t ∈ bounded R X n :=
  Submodule.subset_span ⟨t, h, rfl⟩

theorem bounded_mono {n m : ℕ} (h : n ≤ m) : bounded R X n ≤ bounded R X m :=
  Submodule.span_mono <| Set.image_mono fun _ ht => le_trans ht h

theorem bracket_mem {n m : ℕ} {a b : FreeLieAlgebra R X} (ha : a ∈ bounded R X n)
    (hb : b ∈ bounded R X m) : ⁅a, b⁆ ∈ bounded R X (n + m) := by
  have := Submodule.apply_mem_map₂ (LieAlgebra.ad R (FreeLieAlgebra R X)).toLinearMap ha hb
  rw [bounded, bounded, Submodule.map₂_span_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact mem_bounded R (.mul s t) (by simpa [labels] using Nat.add_le_add hs ht)

theorem shift_mem (e : X) {n : ℕ} {z} (hz : z ∈ bounded R (ℕ × {x // x ≠ e}) n) :
    ⁅FreeLieAlgebra.of R e, replace R e z⁆ ∈ (bounded R _ n).map (replace R e).toLinearMap := by
  refine (Submodule.map_span_le (LieAlgebra.ad R _ (FreeLieAlgebra.of R e) ∘ₗ (replace R e).toLinearMap) _ _).2
    ?_ (Submodule.mem_map_of_mem hz)
  rintro _ ⟨t, ht, rfl⟩
  refine Submodule.map_mono (bounded_mono R ht) ?_
  change ⁅FreeLieAlgebra.of R e, replace R e (tree R t)⁆ ∈ (bounded R _ (labels t).length).map (replace R e).toLinearMap
  clear ht
  induction t using FreeMagma.rec with
  | of x => exact ⟨tree R (.of (x.1 + 1, x.2)), mem_bounded R _ le_rfl, by simp [tree, replace, pow_succ']⟩
  | mul a b ha hb =>
    obtain ⟨wa, hwa, ea : replace R e wa = _⟩ := ha
    obtain ⟨wb, hwb, eb : replace R e wb = _⟩ := hb
    refine ⟨⁅wa, tree R b⁆ + ⁅tree R a, wb⁆, ?_, ?_⟩
    · rw [labels, List.length_append]
      exact add_mem (bracket_mem R hwa (mem_bounded R b le_rfl)) (bracket_mem R (mem_bounded R a le_rfl) hwb)
    · simp only [tree, LieHom.coe_toLinearMap, map_add, LieHom.map_lie, ea, eb]
      exact (leibniz_lie _ _ _).symm

theorem split [DecidableEq X] (e : X) (t : FreeMagma X) :
    ∃ c : R, ∃ w ∈ bounded R (ℕ × {x // x ≠ e}) ((labels t).countP (· ≠ e)),
      tree R t = c • FreeLieAlgebra.of R e + replace R e w := by
  induction t using FreeMagma.rec with
  | of x =>
    by_cases h : x = e
    · exact ⟨1, 0, zero_mem _, by simp [tree, h]⟩
    · exact ⟨0, tree R (.of (0, ⟨x, h⟩)), mem_bounded R _ (by simp [labels, h]), by simp [tree, replace]⟩
  | mul a b ha hb =>
    obtain ⟨c, wa, hwa, ea⟩ := ha
    obtain ⟨d, wb, hwb, eb⟩ := hb
    obtain ⟨sa, hsa, da : replace R e sa = _⟩ := shift_mem R e hwa
    obtain ⟨sb, hsb, db : replace R e sb = _⟩ := shift_mem R e hwb
    refine ⟨0, c • sb - d • sa + ⁅wa, wb⁆, ?_, ?_⟩
    · rw [labels, List.countP_append]
      exact add_mem (sub_mem (Submodule.smul_mem _ c (bounded_mono R (Nat.le_add_left _ _) hsb))
        (Submodule.smul_mem _ d (bounded_mono R (Nat.le_add_right _ _) hsa))) (bracket_mem R hwa hwb)
    · simp only [tree, ea, eb, map_add, map_sub, map_smul, LieHom.map_lie, da, db, add_lie, lie_add,
        smul_lie, lie_smul, lie_self, smul_zero, zero_smul, ← lie_skew (replace R e wa) (FreeLieAlgebra.of R e)]
      module

def kill [DecidableEq X] (e : X) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R fun x => if x = e then 0 else FreeLieAlgebra.of R x

theorem kill_tree [DecidableEq X] (e : X) (t : FreeMagma X) :
    kill R e (tree R t) = if e ∈ labels t then 0 else tree R t := by
  induction t using FreeMagma.rec with
  | of x => simp [tree, kill, labels, eq_comm]
  | mul a b ha hb => by_cases h : e ∈ labels a <;> by_cases h' : e ∈ labels b <;> simp [tree, labels, *]

theorem ker (n : ℕ) (X : Type*) (T : Finset (FreeMagma X)) (z : FreeLieAlgebra R X)
    (hT : ∀ t ∈ T, (labels t).length ≤ n) (hz : z ∈ Submodule.span R (tree R '' T))
    (h : rho R X z = 0) : z = 0 := by
  classical
  obtain rfl | ⟨t, ht⟩ := T.eq_empty_or_nonempty
  · simpa using hz
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (labels t)
    (by clear ht; induction t using FreeMagma.rec <;> simp [labels, *])
  have := (List.length_pos_of_mem he).trans_le (hT t ht)
  have := Finset.card_erase_lt_of_mem ht
  have h0 : kill R e z = 0 := by
    refine ker n X (T.erase t) _ (fun s hs => hT s (Finset.mem_of_mem_erase hs)) ?_ ?_
    · refine (Submodule.map_span_le (kill R e).toLinearMap _ _).2 ?_ (Submodule.mem_map_of_mem hz)
      rintro _ ⟨s, hs, rfl⟩
      change kill R e (tree R s) ∈ Submodule.span R _
      rw [kill_tree]
      split_ifs with hs'
      · exact zero_mem _
      · exact Submodule.subset_span ⟨s, Finset.mem_erase.2 ⟨fun h => hs' (h ▸ he), hs⟩, rfl⟩
    · have : (rho R X).comp (kill R e) =
          (FreeAlgebra.lift R fun x => if x = e then 0 else FreeAlgebra.ι R x).toLieHom.comp (rho R X) :=
        FreeLieAlgebra.hom_ext fun x => by by_cases hx : x = e <;> simp [kill, rho, hx]
      exact (DFunLike.congr_fun this z).trans (by simp [h])
  have h1 : z - kill R e z ∈ Submodule.span R {FreeLieAlgebra.of R e} ⊔ (bounded R _ (n - 1)).map (replace R e).toLinearMap := by
    refine (Submodule.map_span_le (LinearMap.id - (kill R e).toLinearMap) _ _).2 ?_ (Submodule.mem_map_of_mem hz)
    rintro _ ⟨s, hs, rfl⟩
    change tree R s - kill R e (tree R s) ∈ _
    rw [kill_tree]
    split_ifs with hs'
    · obtain ⟨c, w, hw, eq⟩ := split R e s
      rw [sub_zero, eq]
      have : (labels s).countP (· ≠ e) < (labels s).length := List.countP_lt_length_iff.2 ⟨e, hs', by simp⟩
      have := hT s hs
      exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
        ⟨w, bounded_mono R (by omega) hw, rfl⟩
    · rw [sub_self]; exact zero_mem _
  rw [h0, sub_zero] at h1
  obtain ⟨_, ha, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain rfl : w = 0 := by
    obtain ⟨S, hS, hw'⟩ := Submodule.mem_span_finite_of_mem_span hw
    obtain ⟨U, hU, rfl⟩ := Finset.subset_set_image_iff.1 hS
    rw [Finset.coe_image] at hw'
    exact ker (n - 1) _ U w (fun _ h => hU h) hw' (rho_replace R e c w h)
  have hc : c = 0 := by simpa [rho] using congr(FreeAlgebra.lift R (fun _ : X => (1 : R)) $h)
  simp [hc]
termination_by (n, T.card)

theorem rho_injective (X : Type*) : Function.Injective (rho R X) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ : ∃ w, FreeLieAlgebra.mk R w = z := Quot.mk_surjective z
  have mk_single (t : FreeMagma X) : FreeLieAlgebra.mk R (.single t 1) = tree R t := by
    induction t using FreeMagma.rec with
    | of x => rfl
    | mul a b ha hb => rw [tree, ← ha, ← hb]; exact (congrArg _ (by simp)).trans (map_mul _ _ _)
  refine ker R _ X w.coeff.support _ (fun t ht => Finset.le_sup (f := fun s => (labels s).length) ht) ?_ hz
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    (LinearMapClass.linearMap (FreeLieAlgebra.mk R))
    (((MonoidAlgebra.basis (FreeMagma X) R).mem_span_image (m := w)).2 subset_rfl))
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨t, ht, (mk_single t).symm⟩

end OMA.S_mo_396680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396680.main) := by
  rintro ⟨R, X, ring, h⟩
  exact h.2 (@OMA.S_mo_396680.rho_injective R ring X)
