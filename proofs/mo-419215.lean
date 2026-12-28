import OMAStatements.S_mo_419215
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_419215

variable {C D : SmallCat} {s t u : Sketch}

theorem w97_ext {F G : Functor C D} (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; cases hobj; congr; funext X Y f; exact eq_of_heq (hmap f)

theorem w97_hext {F G : SketchHom s t} (h : F.functor = G.functor) : F = G := by
  cases F; cases G; congr

theorem w97_nat {A A' B B' : SketchHom t u} {α : (homSketchCat t u).Hom A B}
    {β : (homSketchCat t u).Hom A' B'} (h : A = A') (k : B = B') (e : HEq α.app β.app) : HEq α β := by
  subst h k; cases α; cases β; cases e; rfl

def w97UF (G : SketchHom s (homSketch t u)) : Functor (prodCat s.cat t.cat) u.cat where
  obj p := (G.functor.obj p.1).functor.obj p.2
  map {p q} f := u.cat.comp ((G.functor.map f.1).app p.2) ((G.functor.obj q.1).functor.map f.2)
  map_id p := by simp [prodCat, G.functor.map_id, Functor.map_id, u.cat.comp_id]; rfl
  map_comp {p q _} f g := by
    have n := (G.functor.map g.1).naturality f.2
    simp only [prodCat, G.functor.map_comp, Functor.map_comp, homSketch, homSketchCat, natTransComp, u.cat.comp_assoc]
    rw [← u.cat.comp_assoc _ ((G.functor.map g.1).app q.2), n, u.cat.comp_assoc]

theorem w97_L (G : SketchHom s (homSketch t u)) (a : s.cat.Obj) :
    functorComp (leftSlice s.cat t.cat a) (w97UF G) = (G.functor.obj a).functor :=
  w97_ext rfl fun _ => heq_of_eq <|
    (congrArg (u.cat.comp · _) (congrArg (NatTrans.app · _) (G.functor.map_id a))).trans (u.cat.id_comp _)

theorem w97_R (G : SketchHom s (homSketch t u)) (b : t.cat.Obj) :
    functorComp (rightSlice s.cat t.cat b) (w97UF G) = functorComp G.functor (evalFunctor t u b) :=
  w97_ext rfl fun _ => heq_of_eq <|
    (congrArg (u.cat.comp _) ((G.functor.obj _).functor.map_id b)).trans (u.cat.comp_id _)

def w97U (G : SketchHom s (homSketch t u)) : SketchHom (tensorSketch s t) u := by
  refine ⟨w97UF G, ?_, ?_⟩ <;> rintro J _ (⟨a, c, h, rfl⟩ | ⟨b, c, h, rfl⟩)
  exacts [(w97_L G a ▸ (G.functor.obj a).pres_cones c h :),
    (congrArg (u.cones J <| mapCone · c) (w97_R G b)).mpr (G.pres_cones c h b),
    (w97_L G a ▸ (G.functor.obj a).pres_cocones c h :),
    (congrArg (u.cocones J <| mapCocone · c) (w97_R G b)).mpr (G.pres_cocones c h b)]

theorem w97_li (F : SketchHom (tensorSketch s t) u) : w97U (sketchCurry s t u F) = F :=
  w97_hext <| w97_ext rfl fun _ => heq_of_eq <|
    (F.functor.map_comp _ _).symm.trans <|
      congrArg _ <| Prod.ext (s.cat.comp_id _) (t.cat.id_comp _)

theorem w97_ri (G : SketchHom s (homSketch t u)) : sketchCurry s t u (w97U G) = G :=
  w97_hext <| w97_ext (funext fun a => w97_hext (w97_L G a)) fun f =>
    w97_nat (w97_hext (w97_L G _)) (w97_hext (w97_L G _)) <| heq_of_eq <| funext fun b => eq_of_heq <| congr_arg_heq (fun F => F.map f) (w97_R G b)

end OMA.S_mo_419215

open OMA.S_mo_419215 in
theorem OMA.solution : type_of% @OMA.S_mo_419215.main := by
  refine ⟨fun _ _ _ => Function.bijective_iff_has_inverse.2 ⟨w97U, w97_li, w97_ri⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ G _ h => ⟨fun J _ c => h.1 J _ (G.pres_cones _ c), fun J _ c => h.2 J _ (G.pres_cocones _ c)⟩,
    fun _ _ _ => ⟨fun h => ⟨fun a => ⟨fun J c hc => h.1 J _ (.inl ⟨a, c, hc, rfl⟩), fun J c hc => h.2 J _ (.inl ⟨a, c, hc, rfl⟩)⟩,
      fun b => ⟨fun J c hc => h.1 J _ (.inr ⟨b, c, hc, rfl⟩), fun J c hc => h.2 J _ (.inr ⟨b, c, hc, rfl⟩)⟩⟩, fun ⟨l, r⟩ => ?_⟩,
    ⟨⟨?_, ?_⟩, ?_, fun h =>
      have ⟨_, g, _⟩ := h.2 _ pcsCoprodCocone ⟨rfl, rfl⟩ Bool (fun j _ => j) fun ⟨e⟩ _ => e.symm
      (nomatch (g false false).symm.trans (g true (0:ℕ))), ?_, fun h =>
      have ⟨_, g, _⟩ := h.1 _ pcsProdCone ⟨rfl, rfl⟩ Bool (fun j w => j.rec w (0:ℕ)) fun ⟨rfl⟩ _ => rfl
      nomatch g false true⟩⟩
  · constructor <;> rintro J _ (⟨a, c, h, rfl⟩ | ⟨b, c, h, rfl⟩)
    exacts [(l a).1 J c h, (r b).1 J c h, (l a).2 J c h, (r b).2 J c h]
  all_goals
    rintro _ _ ⟨rfl, rfl⟩ W p _
    first
    | exact ⟨fun w => (p false w, p true w), fun j w => by cases j <;> rfl,
        fun _ h => funext fun w => Prod.ext (h false w) (h true w)⟩
    | exact ⟨Sum.elim (p false) (p true), fun j x => by cases j <;> rfl,
        fun _ h => funext (Sum.forall.2 ⟨h false, h true⟩)⟩
