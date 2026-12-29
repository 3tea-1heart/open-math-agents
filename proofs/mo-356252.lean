import OMAStatements.S_mo_356252

namespace OMA.ConeProof

open CategoryTheory S_mo_356252
open scoped unitInterval

def ray (X : TopCat) : C(I × X, coneFunctor.obj X) :=
  ⟨fun p => Quot.mk _ (.inr (.inl (⟨⟩, p))), by exact continuous_quot_mk.comp (by fun_prop)⟩

def algAction (A : coneMonad.Algebra) : PointedIntervalAction A.A where
  x₀ := A.a (Quot.mk _ (.inl ⟨⟩))
  act := A.a.hom.comp (ray A.A)
  act_one x := (congr_arg A.a (Quot.sound (.rel _ _ (.right _ x)))).trans congr($(A.unit) x)
  act_zero x := (congr_arg A.a (Quot.sound (.rel _ _ (.left _ x)))).symm
  act_mul s t x := congr($(A.assoc) (ray _ (s, ray _ (t, x)))).symm

theorem act_base {X : TopCat} (P : PointedIntervalAction X) (s : I) : P.act (s, P.x₀) = P.x₀ := by
  rw [← P.act_zero P.x₀, P.act_mul, mul_zero]

def actionAlg (P : PointedIntervalActionSpace) : coneMonad.Algebra where
  A := P.carrier
  a := TopCat.ofHom ⟨Quot.lift (Sum.elim (fun _ => P.str.x₀) (Sum.elim (fun p => P.str.act p.2) id))
      fun _ _ h => congr_arg (Quot.lift _ fun _ _ h => by
        cases h
        exacts [(P.str.act_zero _).symm, P.str.act_one _]) (Quot.eqvGen_sound h),
    continuous_quot_lift _ (by fun_prop)⟩
  assoc := by
    ext ⟨x | ⟨x, s, ⟨y | ⟨y, t, v⟩ | v⟩⟩ | w⟩
    exacts [rfl, (act_base _ _).symm, (P.str.act_mul _ _ _).symm, rfl, rfl]

def toAct : coneMonad.Algebra ⥤ PointedIntervalActionSpace where
  obj A := ⟨A.A, algAction A⟩
  map f := ⟨f.f, congr($(f.h) _).symm, fun _ _ => congr($(f.h) _).symm⟩

instance : toAct.IsEquivalence where
  faithful := ⟨fun h => Monad.Algebra.Hom.ext (congr_arg PointedIntervalActionHom.toHom h)⟩
  full := ⟨fun {A B} g => ⟨⟨g.toHom, by
    ext ⟨x | ⟨x, t, y⟩ | y⟩
    exacts [g.map_base.symm, (g.map_act t y).symm,
      congr($(B.unit) _).trans (congr_arg g.toHom congr($(A.unit) y)).symm]⟩, rfl⟩⟩
  essSurj := ⟨fun P => ⟨actionAlg P, ⟨Iso.refl P⟩⟩⟩

def flip {X : TopCat} (f : C(I × X, X)) : C(I × X, X) := ⟨fun p => f (σ p.1, p.2), by fun_prop⟩

def actLine {X : TopCat} (P : PointedIntervalAction X) : StraightLineHomotopy X where
  x₀ := P.x₀
  h := flip P.act
  h_zero x := by simp [flip, P.act_one]
  h_one x := by simp [flip, P.act_zero]
  h_assoc s t x := (P.act_mul _ _ x).trans <| congr_arg (P.act ⟨·, x⟩) <| Subtype.ext <| by simp; ring

def lineAct {X : TopCat} (P : StraightLineHomotopy X) : PointedIntervalAction X where
  x₀ := P.x₀
  act := flip P.h
  act_zero x := by simp [flip, P.h_one]
  act_one x := by simp [flip, P.h_zero]
  act_mul s t x := (P.h_assoc _ _ x).trans <| congr_arg (P.h ⟨·, x⟩) <| Subtype.ext <| by simp; ring

def toLine : PointedIntervalActionSpace ⥤ StraightLineSpace where
  obj P := ⟨P.carrier, actLine P.str⟩
  map f := ⟨f.toHom, f.map_base, fun s x => f.map_act (σ s) x⟩

instance : toLine.IsEquivalence where
  faithful := ⟨@fun _ _ ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl⟩
  full := ⟨fun g => ⟨⟨g.toHom, g.map_base, fun s x => unitInterval.symm_symm s ▸ g.map_h (σ s) x⟩, rfl⟩⟩
  essSurj := ⟨fun ⟨X, b, h, h₀, h₁, ha⟩ =>
    ⟨⟨X, lineAct ⟨b, h, h₀, h₁, ha⟩⟩, ⟨eqToIso (by simp [toLine, actLine, lineAct, flip]; rfl)⟩⟩⟩

theorem contracts {X : Type*} [TopologicalSpace X] (b : X) (H : C(I × X, X)) (h₀ : ∀ x, H (0, x) = b)
    (h₁ : ∀ x, H (1, x) = x) : ContractibleSpace X :=
  (contractible_iff_id_nullhomotopic X).2 ⟨b, .symm ⟨⟨H, h₀, h₁⟩⟩⟩

theorem localAct {X : TopCat} (P : PointedIntervalAction X) (U : Set X) (hU : IsOpen U) (hb : P.x₀ ∈ U) :
    ∃ W : Set X, IsOpen W ∧ P.x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W ∧ Nonempty (ContractibleSpace W) := by
  let W : Set X := {x | ∀ t, P.act (t, x) ∈ U}
  have hW : IsOpen W := by
    convert (isClosedMap_snd_of_compactSpace _ (hU.preimage P.act.continuous).isClosed_compl).isOpen_compl
    ext
    simp [W]
  have hx : P.x₀ ∈ W := fun t => (act_base P t).symm ▸ hb
  have : ContractibleSpace W := contracts ⟨_, hx⟩
    ⟨fun p => ⟨P.act (p.1, p.2), fun t => by rw [P.act_mul]; exact p.2.2 _⟩, by fun_prop⟩
    (fun x => Subtype.ext (P.act_zero x)) fun x => Subtype.ext (P.act_one x)
  exact ⟨W, hW, hx, fun x h => P.act_one x ▸ h 1, isPathConnected_iff_pathConnectedSpace.2 inferInstance, ⟨this⟩⟩

abbrev Comb := {p : ℝ × ℝ // p.2 = 0 ∨ p.1 ∈ Set.range ((↑) : ℚ → ℝ)}

abbrev Bad := {x : ℕ → Comb // ∃ᶠ n in .atTop, (x n).1.2 ≠ 0}

def tooth : Comb := ⟨(0, 1), .inr ⟨0, Rat.cast_zero⟩⟩

def badPoint : Bad := ⟨fun _ => tooth, .of_forall fun _ => one_ne_zero⟩

def c (a : ℝ) : ℝ := max 0 (min 1 a)

theorem c0 {a : ℝ} (h : a ≤ 0) : c a = 0 := max_eq_left (min_le_of_right_le h)

theorem c1 {a : ℝ} (h : 1 ≤ a) : c a = 1 := by simp [c, h]

def combH : C(ℝ × Comb, Comb) :=
  ⟨fun p => ⟨(c (3 * p.1 - 1) * p.2.1.1, c (3 * p.1 - 2) * p.2.1.2 + c (1 - 3 * p.1)), by
    rcases le_total p.1 (1/3) with h | h
    · exact .inr ⟨0, by rw [c0]; norm_num; linarith⟩
    rcases le_total p.1 (2/3) with h' | h'
    · exact .inl (by dsimp; rw [c0, c0] <;> linarith)
    exact p.2.2.imp (fun e => by dsimp; rw [e, mul_zero, zero_add, c0]; linarith) fun hx => by
      rwa [c1, one_mul]; linarith⟩, by unfold c; fun_prop⟩

theorem badContractible : ContractibleSpace Bad := by
  have h1 (s : ℝ) (hs : 1 ≤ s) x : combH (s, x) = x := Subtype.ext (by
    dsimp [combH]; rw [c1, c1, c0] <;> norm_num <;> linarith)
  have h0 x : combH (0, x) = tooth := Subtype.ext (by norm_num [combH, tooth, c])
  have h2 m : Continuous fun p : I × Bad => p.2.1 m := (continuous_apply m).comp continuous_snd.subtype_val
  refine contracts badPoint ⟨fun p => ⟨fun m => combH ((m + 1) * p.1, p.2.1 m), ?_⟩,
    continuous_induced_rng.2 <| continuous_pi fun m => combH.continuous.comp (by fun_prop)⟩
    (fun x => ?_) fun x => ?_
  · rcases eq_or_ne p.1 0 with h | h
    · exact .of_forall fun m => by simp [h, h0, tooth]
    exact (p.2.2.and_eventually <| (tendsto_natCast_atTop_atTop.atTop_mul_const <|
      p.1.2.1.lt_of_ne' <| Subtype.coe_ne_coe.2 h).eventually_ge_atTop 1).mono fun m hm => by
      dsimp only
      rw [h1 _ (by linarith [p.1.2.1, hm.2])]
      exact hm.1
  all_goals exact Subtype.ext <| funext fun m => by simp [h0, h1, badPoint]

theorem noBadAction : IsEmpty (PointedIntervalAction (TopCat.of Bad)) := by
  refine ⟨fun P => ?_⟩
  let x : Bad := P.x₀
  obtain ⟨n, hn⟩ := x.2.exists
  have c : Continuous fun y : Bad => (y.1 n).1 := ((continuous_apply n).comp continuous_subtype_val).subtype_val
  obtain ⟨W, hW, hx, hWU, hconn, -⟩ := localAct P _ (isOpen_ne_fun (continuous_snd.comp c) continuous_const) hn
  obtain ⟨q, hq⟩ := (x.1 n).2.resolve_left hn
  let f (r : ℚ) : Bad := ⟨Function.update x.1 n ⟨(r, (x.1 n).1.2), .inr ⟨r, rfl⟩⟩,
    (x.2.and_eventually (Filter.eventually_ne_atTop n)).mono fun m h => by
      simpa [Function.update_of_ne h.2] using h.1⟩
  have hf : f q = x := Subtype.ext <| by simp [f, hq]
  obtain ⟨r, hr, hqr⟩ := mem_closure_iff.1 ((closure_Ioi q).ge Set.self_mem_Ici) _
    (hW.preimage (by unfold f; fun_prop : Continuous f)) (show f q ∈ W from hf ▸ hx)
  obtain ⟨z, hz, h1, h2⟩ := exists_irrational_btwn (Rat.cast_lt.2 hqr : (q : ℝ) < r)
  obtain ⟨y, hy, rfl⟩ := (hconn.isConnected.isPreconnected.image _
    (continuous_fst.comp c).continuousOn).ordConnected.out
    ⟨x, hx, hq.symm⟩ ⟨_, hr, by simp [f]⟩ ⟨h1.le, h2.le⟩
  exact hz ((y.1 n).2.resolve_left (hWU hy))

def transportAction {X Y : TopCat} (e : X ≅ Y) (P : PointedIntervalAction X) : PointedIntervalAction Y where
  x₀ := e.hom P.x₀
  act := ⟨fun p => e.hom (P.act (p.1, e.inv p.2)), by fun_prop⟩
  act_one x := by simp [P.act_one]
  act_zero x := by simp [P.act_zero]
  act_mul s t x := by simp [P.act_mul]

end OMA.ConeProof

open OMA.ConeProof in
theorem OMA.solution : type_of% @OMA.S_mo_356252.main := by
  let e := toAct.asEquivalence
  refine ⟨⟨e.trans toLine.asEquivalence⟩, ⟨e⟩, fun A => ?_, .of Bad, ⟨badPoint⟩, inferInstance,
    badContractible, ⟨fun h => noBadAction.false (lineAct h)⟩, noBadAction,
    fun ⟨A, ⟨i⟩⟩ => noBadAction.false (transportAction i (algAction A))⟩
  exact ⟨⟨(algAction A).x₀⟩, contracts _ _ (algAction A).act_zero (algAction A).act_one, _, localAct (algAction A)⟩
