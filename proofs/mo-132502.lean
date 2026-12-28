import OMAStatements.S_mo_132502
import Mathlib

-- Problem: mo-132502
-- Upstream: https://mathoverflow.net/questions/132502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_132502
open OMA.S_mo_132502
noncomputable scoped instance fld (K : BaseField) : Field K.carrier := by
  classical
  exact @Field.ofMinimalAxioms K.carrier ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩
    ⟨fun x => if x = K.zero then K.zero else K.inv x⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul
    (fun x h => (congrArg (K.mul x) (if_neg h)).trans (K.mul_inv_cancel x h))
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩

variable {K : BaseField} {X : Type} {B C : X → K.carrier}
theorem normOps (K : BaseField) :
    K.zero = 0 ∧ K.one = 1 ∧ K.mul = (· * ·) ∧ K.add = (· + ·) ∧
    K.neg = (- ·) ∧ sub K = (· - ·) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem transfer {p q : HomPair K} (h : ProjEq K p q) {a b : K.carrier}
    (e : p.s0 * a = p.s1 * b) : q.s0 * a = q.s1 * b := by
  change p.s0 * q.s1 = p.s1 * q.s0 at h
  rcases p.nonzero with hp|hp <;> apply mul_left_cancel₀ hp
  · linear_combination q.s0 * e - b * h
  · linear_combination q.s1 * e - a * h

abbrev mk (p : HomPair K) : Proj1 K := Quot.mk _ p

theorem rel {p : HomPair K} {a b : K.carrier} :
    projRel K (mk p) a b ↔ p.s0 * a = p.s1 * b :=
  ⟨fun ⟨_,h,e⟩ => (congrArg (Quot.lift (fun q : HomPair K => q.s0 * a = q.s1 * b)
    fun q r h => propext ⟨transfer h, transfer (p := r) (q := q)
      ((mul_comm ..).trans ((Eq.symm h).trans (mul_comm ..)))⟩) h).mp e,
    fun h => ⟨p,rfl,h⟩⟩

theorem ex {p q : HomPair K} (h : mk p = mk q) : p.s0 * q.s1 = p.s1 * q.s0 :=
  rel.mp ⟨q,h.symm,mul_comm ..⟩

theorem unique {r s : Proj1 K} {a b : K.carrier}
    (h : a ≠ 0 ∨ b ≠ 0) (u : projRel K r a b) (v : projRel K s a b) : r = s := by
  let p : HomPair K := ⟨b,a,h.symm⟩
  obtain ⟨q,rfl,e⟩ := u
  obtain ⟨z,rfl,f⟩ := v
  exact (Quot.sound (r := ProjEq K) (b := p) e).trans (Quot.sound (r := ProjEq K) (b := p) f).symm

theorem bij {A D : Type} (f : A → D) (h : ∀ d, ∃! a, f a = d) : IsBijection A D := by
  choose g hg using fun d => (h d).exists
  exact ⟨f,g,fun a => (h _).unique (hg _) rfl,hg⟩

theorem te {q z : TotalPt K B C} (a : q.base = z.base) (b : q.t = z.t)
    (c : q.w = z.w) : q = z := by cases q; cases z; congr

theorem se {q z : SmallResPt K B C} (a : q.pt = z.pt) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem fe {q z : FlopResPt K B C} (a : q.pt = z.pt) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem be {q z : BlowUpPt K B C} (a : q.base = z.base) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem factor (w t b c : K.carrier) :
    w*w = t*b - c*c ↔ (w + K.im*c)*(w - K.im*c) = t*b := by
  have h : K.im*K.im = -1 := K.im_sq
  have e : (w + K.im*c)*(w - K.im*c) = w*w + c*c := by
    linear_combination -c^2 * h
  rw [e, eq_sub_iff_add_eq]

theorem cov (q : TotalPt K B C) :
    (q.w + K.im*C q.base)*(q.w - K.im*C q.base) = q.t*B q.base :=
  (factor ..).mp q.eq_cover

theorem nz (K : BaseField) : (1+1 : K.carrier)*K.im ≠ 0 :=
  mul_ne_zero K.two_ne_zero fun h => by simpa [h,normOps] using K.im_sq

theorem both {w c : K.carrier} (a : w + K.im*c = 0) (b : w - K.im*c = 0) : c = 0 :=
  (mul_eq_zero.mp (show (1+1)*K.im*c = 0 by linear_combination a - b)).resolve_left (nz K)

noncomputable def scale (d : K.carrier) (hd : d ≠ 0) : Proj1 K → Proj1 K :=
  Quot.map (fun p => ⟨p.s0,p.s1*d,p.nonzero.imp_right fun h => mul_ne_zero h hd⟩)
    fun p q (h : p.s0*q.s1 = p.s1*q.s0) => show p.s0*(q.s1*d) = p.s1*d*q.s0 by linear_combination d*h

theorem scaleRel (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) (a b : K.carrier) :
    projRel K (scale d hd r) a b ↔ projRel K r a (d*b) := by
  induction r using Quot.ind with
  | _ p => exact rel.trans ((Eq.congr_right (mul_assoc ..)).trans (rel (p := p)).symm)

theorem undo (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) :
    scale d⁻¹ (inv_ne_zero hd) (scale d hd r) = r := by
  induction r using Quot.ind with
  | _ p =>
    apply Quot.sound
    change p.s0*p.s1 = p.s1*d*d⁻¹*p.s0
    rw [mul_assoc p.s1, mul_inv_cancel₀ hd,mul_one,mul_comm]

theorem onto (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) :
    scale d hd (scale d⁻¹ (inv_ne_zero hd) r) = r := by
  simpa using undo d⁻¹ (inv_ne_zero hd) r

theorem liftPt (q : TotalPt K B C)
    (h : q.t ≠ 0 ∨ B q.base ≠ 0 ∨ C q.base ≠ 0) :
    ∃ r : SmallResPt K B C, r.pt = q ∧ ∀ s : SmallResPt K B C, s.pt = q → s = r := by
  by_cases a : q.w + K.im*C q.base ≠ 0 ∨ q.t ≠ 0
  · let p : HomPair K := ⟨q.t,q.w + K.im*C q.base,a.symm⟩
    have e : projRel K (mk p) (q.w + K.im*C q.base) q.t := rel.mpr (mul_comm ..)
    refine ⟨⟨q,mk p,e,rel.mpr (cov q).symm⟩,rfl,?_⟩
    rintro ⟨s,r,u,_⟩ rfl
    exact se rfl (unique a u e)
  · push Not at a
    have b : B q.base ≠ 0 ∨ q.w - K.im*C q.base ≠ 0 := by
      by_contra! hb
      simp [a.2,hb.1,both a.1 hb.2] at h
    let p : HomPair K := ⟨q.w - K.im*C q.base,B q.base,b.symm⟩
    have e : projRel K (mk p) (B q.base) (q.w - K.im*C q.base) := rel.mpr (mul_comm ..)
    refine ⟨⟨q,mk p,rel.mpr (by simp [normOps,a.1,a.2]),e⟩,rfl,?_⟩
    rintro ⟨s,r,_,u⟩ rfl
    exact se rfl (unique b u e)

theorem trivialRel (r : Proj1 K) : projRel K r 0 0 :=
  Quot.inductionOn r fun p => ⟨p,rfl,(mul_zero _).trans (mul_zero _).symm⟩

noncomputable abbrev infP (K : BaseField) : HomPair K := ⟨0,1,Or.inr one_ne_zero⟩
theorem infRel (K : BaseField) : projRel K (mk (infP K)) 1 0 :=
  rel.mpr (by simp)

theorem atInf {r : Proj1 K} (h : projRel K r 1 0) : r = mk (infP K) :=
  unique (Or.inl one_ne_zero) h (infRel K)

theorem infZero {r : Proj1 K} {a b : K.carrier} (h : projRel K r 1 0)
    (e : projRel K r a b) : b = 0 := by
  rw [atInf h,rel] at e
  simpa [infP] using e.symm

theorem splitRel {r : Proj1 K} {a : K.carrier} (h : projRel K r a 0) :
    projRel K r 1 0 ∨ a = 0 := by
  obtain ⟨p,rfl,e⟩ := h
  exact (mul_eq_zero.mp (e.trans (mul_zero _))).imp_left fun hp => ⟨p,rfl,by simp [normOps,hp]⟩

end OMA.Aux_mo_132502

section
open OMA.S_mo_132502 OMA.Aux_mo_132502

theorem OMA.solution : type_of% @OMA.S_mo_132502.main := by
  intro K
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · intro x y t w
    simp only [normOps,neg_eq_zero,mul_eq_zero,show (1+1 : K.carrier) ≠ 0 from K.two_ne_zero]
    tauto
  · intro r
    obtain ⟨p,h⟩ := Quot.exists_rep r.proj
    exact p.nonzero.imp (⟨p,h,·⟩) (⟨p,h,·⟩)
  · refine bij (fun r => (r.2.choose.s1/r.2.choose.s0,r.1.pt.base.2,r.1.pt.t)) fun ⟨z,y,t⟩ => ?_
    have h : ∃ p : HomPair K, mk p = mk ⟨1,z,Or.inl one_ne_zero⟩ ∧ p.s0 ≠ K.zero := ⟨_,rfl,one_ne_zero⟩
    refine ⟨⟨⟨⟨(z*(z*t - K.im*y - K.im*y),y),t,z*t - K.im*y,(factor ..).mpr (by dsimp; ring)⟩,
      mk ⟨1,z,Or.inl one_ne_zero⟩,rel.mpr (by simp [normOps]),rel.mpr (by simp [normOps])⟩,
      h⟩,Prod.ext ?_ rfl,?_⟩
    · exact (div_eq_iff h.choose_spec.2).mpr
        (by simpa [mul_comm] using (ex h.choose_spec.1).symm : h.choose.s1 = z*h.choose.s0)
    · rintro ⟨⟨⟨⟨x,_⟩,_,w,_⟩,j,e,f⟩,h⟩ hf
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz,rfl,rfl⟩ := hf
      have E : mk ⟨1,z,Or.inl one_ne_zero⟩ = j := Eq.trans (Quot.sound (b := h.choose)
        ((one_mul _).trans ((div_eq_iff h.choose_spec.2).mp hz))) h.choose_spec.1
      rw [← E,rel] at e f
      simp [normOps] at e f
      obtain rfl := eq_sub_of_add_eq e
      subst x
      exact Subtype.ext (se rfl E.symm)
  · refine bij (fun r => (r.2.choose.s0/r.2.choose.s1,r.1.pt.base.2,r.1.pt.base.1)) fun ⟨z,y,x⟩ => ?_
    have h : ∃ p : HomPair K, mk p = mk ⟨z,1,Or.inr one_ne_zero⟩ ∧ p.s1 ≠ K.zero := ⟨_,rfl,one_ne_zero⟩
    refine ⟨⟨⟨⟨(x,y),z*(z*x + K.im*y + K.im*y),z*x + K.im*y,(factor ..).mpr (by dsimp; ring)⟩,
      mk ⟨z,1,Or.inr one_ne_zero⟩,rel.mpr (by simp [normOps]),rel.mpr (by simp [normOps])⟩,
      h⟩,Prod.ext ?_ rfl,?_⟩
    · exact (div_eq_iff h.choose_spec.2).mpr
        (by simpa [mul_comm] using ex h.choose_spec.1 : h.choose.s0 = z*h.choose.s1)
    · rintro ⟨⟨⟨_,_,w,_⟩,j,e,f⟩,h⟩ hf
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz,rfl,rfl⟩ := hf
      have E : mk ⟨z,1,Or.inr one_ne_zero⟩ = j := Eq.trans (Quot.sound (b := h.choose)
        (((div_eq_iff h.choose_spec.2).mp hz).symm.trans (one_mul _).symm)) h.choose_spec.1
      rw [← E,rel] at e f
      simp [normOps] at e f
      obtain rfl := eq_add_of_sub_eq f.symm
      subst e
      exact Subtype.ext (se rfl E.symm)
  intro X B C
  simp only [normOps]
  refine ⟨⟨fun q h => ?_,?_,?_,?_⟩,⟨liftPt,fun q t b c => ?_⟩,
    ⟨fun r t => splitRel (t ▸ r.rel1),?_,?_,?_⟩,⟨fun r t => splitRel (t ▸ r.rel1),?_,?_,?_⟩⟩
  · exact mul_eq_zero.mp ((cov q).trans (by rw [h,zero_mul]))
  · refine bij (fun q => q.1.base) fun x => ⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,rfl,by simp⟩,rfl,?_⟩
    rintro ⟨q,t,e⟩ rfl
    exact Subtype.ext (te rfl t (eq_neg_of_add_eq_zero_left e))
  · refine bij (fun q => q.1.base) fun x => ⟨⟨⟨x,0,K.im*C x,(factor ..).mpr (by simp)⟩,rfl,by simp⟩,rfl,?_⟩
    rintro ⟨q,t,e⟩ rfl
    exact Subtype.ext (te rfl t (sub_eq_zero.mp e))
  · refine bij (fun q => ⟨q.1.base,both q.2.2.1 q.2.2.2⟩) fun ⟨x,h⟩ =>
      ⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,rfl,by simp [h],by simp [h]⟩,rfl,?_⟩
    rintro ⟨q,t,e,_⟩ ⟨⟩
    exact Subtype.ext (te rfl t (by simpa [h] using e))
  · have w := cov q
    simp [t,c] at w
    refine bij (fun r => r.1.proj) fun p => ⟨⟨⟨q,p,?_,?_⟩,rfl⟩,rfl,fun r h => Subtype.ext (se r.2 h)⟩
    all_goals simpa [normOps,w,c,t,b] using trivialRel p
  · refine bij (fun r => r.1.pt.base) fun x => ⟨⟨⟨⟨x,0,K.im*C x,(factor ..).mpr (by simp)⟩,mk (infP K),
      rel.mpr (by simp [normOps]),rel.mpr (by simp [normOps])⟩,rfl,infRel K⟩,rfl,?_⟩
    rintro ⟨⟨q,j,_,f⟩,t,e⟩ rfl
    exact Subtype.ext (se (te rfl t (sub_eq_zero.mp (infZero e f))) (atInf e))
  · have hd : -((1+1)*K.im) ≠ 0 := neg_ne_zero.mpr (nz K)
    have ar (c : K.carrier) : -((1+1)*K.im)*c = -(K.im*c) - K.im*c := by ring
    refine bij (fun r => ⟨r.1.pt.base,scale _ hd r.1.proj,(scaleRel ..).mpr ?_⟩) fun ⟨x,p,h⟩ => ?_
    · rw [ar,← eq_neg_of_add_eq_zero_left r.2.2]
      exact r.1.rel2
    have h' := h
    rw [← onto _ hd p,scaleRel,ar] at h'
    refine ⟨⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,_,by simpa [normOps] using trivialRel _,h'⟩,
      rfl,by simp⟩,be rfl (onto _ hd p),?_⟩
    rintro ⟨⟨q,j,_,_⟩,t,e⟩ ⟨⟩
    exact Subtype.ext (se (te rfl t (eq_neg_of_add_eq_zero_left e)) (undo ..).symm)
  · refine bij (fun r => ⟨r.1.pt.base,both r.2.2.2 (infZero r.2.2.1 r.1.rel2)⟩) fun ⟨x,h⟩ =>
      ⟨⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,mk (infP K),rel.mpr (by simp [normOps]),
        rel.mpr (by simp [normOps,h])⟩,rfl,infRel K,by simp [h]⟩,rfl,?_⟩
    rintro ⟨⟨q,j,_,_⟩,t,e,u⟩ ⟨⟩
    exact Subtype.ext (se (te rfl t (by simpa [h] using u)) (atInf e))
  · refine bij (fun r => r.1.pt.base) fun x => ⟨⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,mk (infP K),
      rel.mpr (by simp [normOps]),rel.mpr (by simp [normOps])⟩,rfl,infRel K⟩,rfl,?_⟩
    rintro ⟨⟨q,j,_,f⟩,t,e⟩ rfl
    exact Subtype.ext (fe (te rfl t (eq_neg_of_add_eq_zero_left (infZero e f))) (atInf e))
  · have hd := nz K
    have ar (c : K.carrier) : (1+1)*K.im*c = K.im*c + K.im*c := by ring
    refine bij (fun r => ⟨r.1.pt.base,scale _ hd r.1.proj,(scaleRel ..).mpr ?_⟩) fun ⟨x,p,h⟩ => ?_
    · rw [ar]
      nth_rw 1 [← sub_eq_zero.mp r.2.2]
      exact r.1.rel2
    have h' := h
    rw [← onto _ hd p,scaleRel,ar] at h'
    refine ⟨⟨⟨⟨x,0,K.im*C x,(factor ..).mpr (by simp)⟩,_,by simpa [normOps] using trivialRel _,h'⟩,
      rfl,by simp⟩,be rfl (onto _ hd p),?_⟩
    rintro ⟨⟨q,j,_,_⟩,t,e⟩ ⟨⟩
    exact Subtype.ext (fe (te rfl t (sub_eq_zero.mp e)) (undo ..).symm)
  · refine bij (fun r => ⟨r.1.pt.base,both (infZero r.2.2.1 r.1.rel2) r.2.2.2⟩) fun ⟨x,h⟩ =>
      ⟨⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,mk (infP K),rel.mpr (by simp [normOps]),
        rel.mpr (by simp [normOps,h])⟩,rfl,infRel K,by simp [h]⟩,rfl,?_⟩
    rintro ⟨⟨q,j,_,_⟩,t,e,u⟩ ⟨⟩
    exact Subtype.ext (fe (te rfl t (by simpa [h] using u)) (atInf e))
end
