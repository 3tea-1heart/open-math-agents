import OMAStatements.S_mo_422502

namespace OMA.P_mo_422502

open OMA.S_mo_422502

/-! ### Squares up to transport: `castSq` disappears under `HEq` -/

private theorem cs {D : PseudoDoubleCat} {A B C E : D.Obj}
    {f f' : D.HMor A B} {g g' : D.HMor C E} {u : D.VMor A C} {v : D.VMor B E}
    (a : f = f') (b : g = g') (α : D.Square f g u v) : HEq (castSq a b α) α := by
  subst a b; rfl

private theorem ha {D : PseudoDoubleCat} {A B C E A' B' C' E' : D.Obj}
    {f₁ : D.HMor A B} {f₂ : D.HMor B C} {f₃ : D.HMor C E}
    {g₁ : D.HMor A' B'} {g₂ : D.HMor B' C'} {g₃ : D.HMor C' E'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'} {x : D.VMor E E'}
    (α : D.Square f₁ g₁ u v) (β : D.Square f₂ g₂ v w) (γ : D.Square f₃ g₃ w x) :
    HEq (D.hcompSq α (D.hcompSq β γ)) (D.hcompSq (D.hcompSq α β) γ) :=
  (cs (D.hassoc f₃ f₂ f₁) (D.hassoc g₃ g₂ g₁) _).symm.trans (heq_of_eq (D.hcompSq_assoc α β γ))

private theorem hc {D : PseudoDoubleCat} {A B C : D.Obj}
    {f f' : D.HMor A B} {g g' : D.HMor B C} {u : D.VMor A A} {v : D.VMor B B} {w : D.VMor C C}
    {α : D.Square f f u v} {α' : D.Square f' f' u v} {β : D.Square g g v w} {β' : D.Square g' g' v w}
    (a : f = f') (b : g = g') (x : HEq α α') (y : HEq β β') :
    HEq (D.hcompSq α β) (D.hcompSq α' β') := by
  subst a b; cases x; cases y; rfl

/-- Slide `vidSq f` through a unitor and a vertical composite. -/
private theorem slide {D : PseudoDoubleCat} {A B : D.Obj} (f : D.HMor A B) {g : D.HMor A B}
    (h : D.hcomp (D.hid B) f = g) {P Q : D.VMor B B}
    {u : D.Square (D.hid B) (D.hid B) (D.vid B) P} {v : D.Square (D.hid B) (D.hid B) (D.vid B) Q}
    {α : D.Square g g (D.vid A) P} {β : D.Square g g (D.vid A) Q}
    (x : HEq (D.hcompSq (D.vidSq f) u) α) (y : HEq (D.hcompSq (D.vidSq f) v) β) :
    HEq (D.hcompSq (D.vidSq f) (D.hcompSq (D.vunitInv B) (D.vcompSq u v)))
      (D.hcompSq (D.vunitInv A) (D.vcompSq α β)) := by
  subst h; cases x; cases y
  rw [D.interchange]
  have k := (D.hid_comp f).trans (D.hcomp_id f).symm
  have n : HEq (D.hcompSq (D.vidSq f) (D.vunitInv B))
      (D.hcompSq (D.vunitInv A) (D.vcompSq (D.vidSq f) (D.vidSq f))) :=
    (cs k k _).symm.trans (heq_of_eq (D.vunitInv_nat f))
  exact (ha _ _ _).trans ((hc k rfl n .rfl).trans (ha _ _ _).symm)

/-! ### The `DoubleNNO` laws in `HEq` form -/

section
variable {D : PseudoDoubleCat} {one N : D.Obj} {z : D.HMor one N} {s : D.HMor N N}
  (NNO : DoubleNNO D one N z s) {P : D.VMor N N} (β : D.Square z z (D.vid one) P)
  (σ : D.Square s s P P)

private theorem bz : HEq (D.hcompSq (D.vidSq z) (NNO.indSq β σ)) β :=
  (cs _ _ _).symm.trans (heq_of_eq (NNO.beta_zero β σ))

private theorem bs : HEq (D.hcompSq (D.vidSq s) (NNO.indSq β σ)) (D.hcompSq (NNO.indSq β σ) σ) :=
  (cs (D.hid_comp s) (D.hid_comp s) _).symm.trans ((heq_of_eq (NNO.beta_succ β σ)).trans (cs _ _ _))

private theorem etaH {f : D.HMor N N} {X : D.Square f f (D.vid N) P} (a : f = D.hid N)
    (h0 : HEq (D.hcompSq (D.vidSq z) X) β) (h1 : HEq (D.hcompSq (D.vidSq s) X) (D.hcompSq X σ)) :
    castSq a a X = NNO.indSq β σ := by
  subst a
  exact NNO.eta β σ X (eq_of_heq ((cs _ _ _).trans h0))
    (eq_of_heq ((cs _ _ _).trans (h1.trans (cs _ _ _).symm)))

end

private theorem spanSquare_ext {A B C D : Type} {f : A → B} {g : C → D}
    {u : Span A C} {v : Span B D} {α β : SpanSquare f g u v}
    (h : ∀ x, α.map x = β.map x) : α = β := by
  cases α; cases β; congr; exact funext h

end OMA.P_mo_422502

/-! ### Final Theorem Binding (`OMA.solution`) -/

section
open OMA.S_mo_422502 OMA.P_mo_422502

theorem OMA.solution : type_of% @OMA.S_mo_422502.main :=
  by
  -- three derived laws, then the `Rel` witness, then the `Span(Set)` witness (`indSq` is `Nat.rec`)
  -- with: distinct values, parity, a square with β₀ but not β_S, and one with β_S but not β₀
  refine ⟨?_, ?_, ?_, ⟨⟨fun β σ => ⟨fun a _ h => h ▸ Nat.rec (β.down () () rfl) (fun n => σ.down n n) a⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩,
    ⟨fun β σ => ⟨fun n => Nat.rec (β.map ()) (fun _ => σ.map) n,
      Nat.rec (β.comm_left ()) fun _ h => (σ.comm_left _).trans (congrArg Nat.succ h),
      Nat.rec (β.comm_right ()) fun _ h => (σ.comm_right _).trans (congrArg Nat.succ h)⟩,
    fun _ _ => spanSquare_ext fun _ => rfl, fun _ _ => spanSquare_ext fun _ => rfl,
    fun _ σ _ h0 hs => spanSquare_ext fun n : Nat => by
      exact Nat.rec (congrFun (congrArg SpanSquare.map h0) ())
        (fun k h => (congrFun (congrArg SpanSquare.map hs) k).trans (congrArg σ.map h)) n⟩,
    fun h => (nomatch congrArg Prod.snd (congrFun (congrArg SpanSquare.map h) (0 : Nat))), rfl, rfl,
    ⟨⟨fun n : Nat => (n, n != 0), fun _ => rfl, fun _ => rfl⟩, spanSquare_ext fun _ => rfl,
      fun h => nomatch congrArg Prod.snd (congrFun (congrArg SpanSquare.map h) (0 : Nat))⟩,
    ⟨⟨fun n : Nat => (n, true), fun _ => rfl, fun _ => rfl⟩, spanSquare_ext fun _ => rfl,
      fun h => nomatch congrArg Prod.snd (congrFun (congrArg SpanSquare.map h) ())⟩⟩
  -- identity law
  · intro D _ _ z s NNO
    symm
    apply NNO.eta <;> rw [D.vidSq_hid]
    · exact D.hcompSq_hid_right (D.vidSq z)
    · exact (D.hcompSq_hid_right (D.vidSq s)).trans (D.hcompSq_hid_left (D.vidSq s)).symm
  -- vertical composition law
  · intro D _ _ z s NNO _ _ _ _ _ _
    symm
    apply etaH
    · exact (slide z (D.hid_comp z) (bz ..) (bz ..)).trans (cs _ _ _).symm
    · refine (slide s ((D.hid_comp s).trans (D.hcomp_id s).symm) (bs ..) (bs ..)).trans ?_
      rw [D.interchange]
      exact ha _ _ _
  -- horizontal fusion law
  · intro D _ _ z s NNO _ _ _ _ _ _ _ hβ hσ
    subst hβ
    have e := (D.hid_comp s).trans (D.hcomp_id s).symm
    apply etaH
    · exact (ha _ _ _).trans ((hc (D.hid_comp z) rfl (bz ..) .rfl).trans (cs _ _ _).symm)
    · exact (ha _ _ _).trans ((hc e rfl (bs ..) .rfl).trans ((ha _ _ _).symm.trans
        ((hc rfl e .rfl ((cs _ _ _).symm.trans ((heq_of_eq hσ).trans (cs _ _ _)))).trans
          (ha _ _ _))))

end
