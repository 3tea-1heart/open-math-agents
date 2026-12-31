import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Subdivide one long edge at a time. The new vertex is assigned the
conjugate of the old source by the first letter, giving a retraction
of the group map at each subdivision. -/

namespace TubeSubdivision

variable {V E G : Type} [Group G]

private def rels (p q : E → V) (w : E → List (V × Bool)) :=
  Set.range (fun i => FreeGroup.of (p i) * FreeGroup.mk (w i) *
    (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹)

private abbrev P (p q : E → V) (w : E → List (V × Bool)) := PresentedGroup (rels p q w)

private def word (f : V → G) (l : List (V × Bool)) := FreeGroup.lift f (FreeGroup.mk l)

private def Model (p q : E → V) (w : E → List (V × Bool)) (f : V → G) : Prop :=
  ∀ i, f (p i) * word f (w i) = word f (w i) * f (q i)

private theorem induces {p q : E → V} {w : E → List (V × Bool)} (f : V → G)
    (h : Model p q w f) : ∃ F : P p q w →* G, ∀ v, F (PresentedGroup.of v) = f v := by
  have ok : ∀ z ∈ rels p q w, FreeGroup.lift f z = 1 := by
    rintro _ ⟨i,rfl⟩
    rw [map_mul,map_inv,map_mul,map_mul,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (h i)
  exact ⟨PresentedGroup.toGroup ok, fun _ => PresentedGroup.toGroup.of ok⟩

private theorem base (p q : E → V) (w : E → List (V × Bool)) :
    Model p q w (PresentedGroup.of (rels := rels p q w)) := by
  have he : FreeGroup.lift (PresentedGroup.of (rels := rels p q w)) =
      PresentedGroup.mk (rels p q w) := by
    apply FreeGroup.ext_hom
    intro x
    rw [FreeGroup.lift_apply_of]
    rfl
  intro i
  unfold word
  rw [he]
  have hr := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels p q w)
    (x := FreeGroup.of (p i) * FreeGroup.mk (w i))
    (y := FreeGroup.mk (w i) * FreeGroup.of (q i)) ⟨i,rfl⟩
  rw [map_mul,map_mul] at hr
  exact hr

private def up (l : List (V × Bool)) : List (Option V × Bool) :=
  l.map fun t => (some t.1,t.2)

private theorem up_word (f : Option V → G) (l : List (V × Bool)) :
    word f (up l) = word (fun v => f (some v)) l := by
  simp [word, up, FreeGroup.lift_mk, Function.comp_def]

private theorem cons_word (f : V → G) (a : V × Bool) (l : List (V × Bool)) :
    word f (a :: l) = word f [a] * word f l := by
  simp [word, FreeGroup.lift_mk]

variable [DecidableEq E]

private def src (p : E → V) (i : E) : Option E → Option V
  | none => some (p i)
  | some j => if j = i then none else some (p j)

private def tgt (q : E → V) : Option E → Option V
  | none => none
  | some j => some (q j)

private def lab (w : E → List (V × Bool)) (i : E) (a : V × Bool) (l : List (V × Bool)) :
    Option E → List (Option V × Bool)
  | none => up [a]
  | some j => up (if j = i then l else w j)

private theorem splitMap (p q : E → V) (w : E → List (V × Bool)) (i : E)
    (a : V × Bool) (l : List (V × Bool)) (hi : w i = a :: l) :
    ∃ F : P p q w →* P (src p i) (tgt q) (lab w i a l), Function.Injective F := by
  let x : V → P p q w := PresentedGroup.of
  let y : Option V → P (src p i) (tgt q) (lab w i a l) := PresentedGroup.of
  have hx : Model p q w x := base _ _ _
  have hy : Model (src p i) (tgt q) (lab w i a l) y := base _ _ _
  let f := fun v => y (some v)
  have hf : Model p q w f := by
    intro j
    have h := hy (some j)
    by_cases e : j = i
    · subst j
      have g := hy none
      simp only [src,tgt,lab,if_true,up_word] at h g
      rw [hi,cons_word,← mul_assoc,show f (p i) * word f [a] = word f [a] * y none from g,
        mul_assoc,show y none * word f l = word f l * f (q i) from h,mul_assoc]
    · simpa only [src,tgt,lab,if_neg e,up_word] using h
  -- Send the inserted generator back to its forced value.
  let g : Option V → P p q w := fun v => Option.elim v ((word x [a])⁻¹ * (x (p i) * word x [a])) x
  have gs : (fun v => g (some v)) = x := rfl
  have gn : x (p i) * word x [a] = word x [a] * g none := by
    change _ = word x [a] * ((word x [a])⁻¹ * _)
    rw [mul_inv_cancel_left]
  have hg : Model (src p i) (tgt q) (lab w i a l) g := by
    intro j
    cases j with
    | none => simp only [src,tgt,lab,up_word,gs]; exact gn
    | some j =>
      by_cases e : j = i
      · subst j
        simp only [src,tgt,lab,if_true,up_word,gs]
        apply mul_left_cancel (a := word x [a])
        rw [← mul_assoc,← gn,mul_assoc,← cons_word,← hi,hx,hi,cons_word,mul_assoc]
        rfl
      · simp only [src,tgt,lab,if_neg e,up_word,gs]
        exact hx j
  obtain ⟨F,hF⟩ := induces f hf
  obtain ⟨R,hR⟩ := induces g hg
  have cancel : R.comp F = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    rw [MonoidHom.comp_apply,hF]
    exact hR (some v)
  exact ⟨F, Function.LeftInverse.injective (g := R) fun z => DFunLike.congr_fun cancel z⟩

private def linked (p q : E → V) :=
  Relation.EqvGen (fun u v => ∃ j, p j = u ∧ q j = v)

private theorem conn (p q : E → V) (i : E) (r : V) (h : ∀ v, linked p q r v) :
    ∀ t, linked (src p i) (tgt q) (some r) t := by
  have first : linked (src p i) (tgt q) (some (p i)) none :=
    .rel _ _ ⟨none,rfl,rfl⟩
  have path (u v : V) (huv : linked p q u v) :
      linked (src p i) (tgt q) (some u) (some v) := by
    induction huv with
    | rel u v edge =>
      obtain ⟨j,rfl,rfl⟩ := edge
      by_cases e : j = i
      · subst j
        exact .trans _ _ _ first (.rel _ _ ⟨some i,by simp [src],rfl⟩)
      exact .rel _ _ ⟨some j,by simp [src,e],rfl⟩
    | refl u => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  rintro (_ | v)
  · exact .trans _ _ _ (path _ _ (h (p i))) first
  exact path _ _ (h v)

private def cost [Fintype E] (w : E → List (V × Bool)) :=
  ∑ j, ((w j).length - 1)

private theorem decrease [Fintype E] (w : E → List (V × Bool)) (i : E)
    (a : V × Bool) (l : List (V × Bool)) (hi : w i = a :: l) (long : 1 < (w i).length) :
    cost (lab w i a l) < cost w := by
  unfold cost
  rw [Fintype.sum_option]
  simp only [lab,up,List.length_map,List.length_cons,List.length_nil,Nat.sub_self,zero_add]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j
      simp only [if_true,hi,List.length_cons]
      omega
    simp [e]
  · refine ⟨i,Finset.mem_univ _,?_⟩
    simp only [hi, List.length_cons, if_true] at long ⊢
    omega

private def Target (p q : E → V) (w : E → List (V × Bool)) :=
  ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E')
    (p' q' : E' → V') (w' : E' → List (V' × Bool)) (r' : V'),
    Fintype.card V' = Fintype.card E' + 1 ∧ (∀ v, linked p' q' r' v) ∧
    (∀ j, (w' j).length ≤ 1) ∧ ∃ F : P p q w →* P p' q' w', Function.Injective F

private theorem shorten (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [Fintype E] (p q : E → V) (w : E → List (V × Bool)) (r : V),
    Fintype.card V = Fintype.card E + 1 → (∀ v, linked p q r v) →
    cost w ≤ n → Target p q w := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ p q w r card connected bound
    by_cases ok : ∀ i, (w i).length ≤ 1
    · exact ⟨V,E,inferInstance,inferInstance,p,q,w,r,card,connected,ok,MonoidHom.id _,fun _ _ e => e⟩
    push Not at ok
    obtain ⟨i,long⟩ := ok
    cases eq : w i with
    | nil => simp [eq] at long
    | cons a l =>
      have less := lt_of_lt_of_le (decrease w i a l eq long) bound
      obtain ⟨F,hF⟩ := splitMap p q w i a l eq
      obtain ⟨V',E',u,t,p',q',w',r',hc,hr,hw,H,hH⟩ :=
        ih _ less (src p i) (tgt q) (lab w i a l) (some r)
          (by simp [card]) (conn p q i r connected) le_rfl
      exact ⟨V',E',u,t,p',q',w',r',hc,hr,hw,H.comp F,hH.comp hF⟩

end TubeSubdivision

theorem OMA.solution : OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1.H1 := by
  intro V E _ _ p q w r card connected
  exact TubeSubdivision.shorten _ p q w r card connected le_rfl
