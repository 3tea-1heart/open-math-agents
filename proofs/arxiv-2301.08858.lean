import OMAStatements.S_arxiv_2301_08858

open OMA.S_arxiv_2301_08858

variable {n : ℕ} {I : Type} {f g : Map n}

/-- The affine map of an interval as a bijection: shrink L f is the conjugate of f by it. -/
noncomputable def aff (L : Interval) : ℝ × Disc n ≃ ℝ × Disc n where
  toFun p := (L.r * p.1 + L.c, p.2)
  invFun p := ((p.1 - L.c) / L.r, p.2)
  left_inv p := by simp [L.pos.ne']
  right_inv p := by simp [mul_div_cancel₀ _ L.pos.ne']

lemma fix (L : Interval) (hf : IsFramedLongKnot f) {p : ℝ × Disc n} (h : p.1 ≤ L.c - L.r ∨ L.c + L.r ≤ p.1) : shrink L f p = p := by
  refine (congrArg (aff L) (hf.2.2 _ _ ?_)).trans ((aff L).apply_symm_apply p)
  rw [le_abs, le_div_iff₀ L.pos, ← neg_div, le_div_iff₀ L.pos]
  grind

lemma cont {Z : Type} [TopologicalSpace Z] {L : Z → Interval} {f : Z → Map n}
    (hr : Continuous fun z => (L z).r) (hc : Continuous fun z => (L z).c)
    (hf : Continuous fun q : Z × (ℝ × Disc n) => f q.1 q.2) :
    Continuous fun q : Z × (ℝ × Disc n) => shrink (L q.1) (f q.1) q.2 := by
  have r := hr.comp (continuous_fst (Y := ℝ × Disc n))
  have c := hc.comp (continuous_fst (Y := ℝ × Disc n))
  have := hf.comp (continuous_fst.prodMk (((continuous_snd.fst.sub c).div r fun q => (L q.1).pos.ne').prodMk continuous_snd.snd))
  exact ((r.mul this.fst).add c).prodMk this.snd

lemma knot (L : Interval) (hf : IsFramedLongKnot f) : IsFramedLongKnot (shrink L f) :=
  ⟨(cont (L := fun _ : Unit => L) (f := fun _ => f) continuous_const continuous_const (hf.1.comp continuous_snd)).comp (.prodMk_right ()),
    (aff L).injective.comp (hf.2.1.comp (aff L).symm.injective),
    fun t x h => fix L hf (by have := L.lo; have := L.hi; grind)⟩

lemma knot_comp (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) : IsFramedLongKnot (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, fun t x h => by simp [hg.2.2 t x h, hf.2.2 t x h]⟩

/-- Injective maps with disjoint supports commute. -/
lemma cm {L M : Interval} (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) (h : L.Disj M) :
    shrink L f ∘ shrink M g = shrink M g ∘ shrink L f := by
  have k p : shrink L f p = p ∨ shrink M g p = p := by
    have := @fix n _ L hf p
    have := @fix n _ M hg p
    rcases h with h | h <;> grind
  funext p
  have := k p
  have := k (shrink L f p)
  have := k (shrink M g p)
  have := @(knot L hf).2.1 (shrink L f p) p
  have := @(knot M hg).2.1 (shrink M g p) p
  grind

lemma shrink_one (f : Map n) : shrink .one f = f := by
  funext p
  simp [shrink, Interval.one]

lemma front (L : I → Interval) (f : I → Map n) (hf : ∀ i, IsFramedLongKnot (f i)) (a t) :
    ∀ s : List I, (∀ b ∈ s, (L b).Disj (L a)) → kappa L (s ++ a :: t) f = shrink (L a) (f a) ∘ kappa L (s ++ t) f
  | [], _ => rfl
  | b :: s, h => (congrArg _ (front L f hf a t s fun c hc => h c (.tail _ hc))).trans
      (congrArg (· ∘ kappa L (s ++ t) f) (cm (hf b) (hf a) (h b (.head _))))

lemma cls (L : I → Interval) (f : I → Map n) (hf : ∀ i, IsFramedLongKnot (f i)) : ∀ o o' : List I, o.Nodup → o'.Perm o →
    (∀ i j, i ≠ j → ¬ (L i).Disj (L j) → [i, j].Sublist o' → [i, j].Sublist o) → kappa L o f = kappa L o' f
  | [], _, _, p, _ => by rw [p.eq_nil]
  | a :: t, o', hn, p, h => by
    obtain ⟨s, s', rfl⟩ := List.append_of_mem (p.mem_iff.2 (.head _))
    have q := (List.perm_middle.symm.trans p).cons_inv
    have ha := (List.nodup_cons.1 hn).1
    rw [front L f hf a s' s]
    · refine congrArg _ (cls L f hf t _ hn.of_cons q fun i j hi hd k => ?_)
      cases h i j hi hd (k.trans ((List.Sublist.refl s).append (List.sublist_cons_self a s')))
      · assumption
      · exact absurd (q.subset (k.subset (.head _))) ha
    · intro b hb
      by_contra hd
      have e : b ≠ a := fun e => ha (q.subset (e ▸ List.mem_append_left _ hb))
      cases h b a e hd ((List.singleton_sublist.2 hb).append (List.singleton_sublist.2 (.head _)))
      · exact ha (List.Sublist.subset ‹_› (by simp))
      · exact e rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08858.main := by
  intro n
  refine ⟨fun I L o f hf => ?_, fun I L o o' f hf ho ho' hs => cls L f hf o o' ho.1
      ((List.perm_ext_iff_of_nodup ho'.1 ho.1).2 fun i => by simp [ho.2 i, ho'.2 i]) fun i j e d => (hs i j e d).2,
    shrink_one, fun I J e L o f => by simp [kappa, Function.comp_def], fun I J L M o u f => ?_,
    fun Z _ I L o f hr hc hf => ?_, fun f g hf hg => ?_⟩
  · induction o with
    | nil => exact ⟨continuous_id, Function.injective_id, fun _ _ _ => rfl⟩
    | cons a t ih => exact (knot_comp (knot (L a) (hf a)) ih :)
  · induction o with
    | nil => rfl
    | cons a t ih =>
      refine Eq.trans ?_ (congrArg (shrink (L a) _ ∘ ·) ih)
      rw [List.flatMap_cons]
      change _ = shrink _ (kappa _ (u a) _) ∘ _
      induction u a with
      | nil => exact congrArg (· ∘ _) (funext (aff (L a)).apply_symm_apply).symm
      | cons b v ih =>
        refine (congrArg _ ih).trans (funext fun p => ?_)
        have := (L a).pos.ne'
        simp [kappa, shrink, Interval.comp, ← mul_sub, mul_div_mul_left, this]
        ring
  · induction o with
    | nil => exact continuous_snd
    | cons a t ih => exact (cont (L := (L · a)) (f := (f · a)) (hr a) (hc a) (hf a)).comp (continuous_fst.prodMk ih)
  · let r (s : unitInterval) : ℝ := max s (1 - s)
    have h s : 0 < r s ∧ r s ≤ 1 := by have := s.2.1; have := s.2.2; grind
    have c : Continuous r := by fun_prop
    let A s : Interval := ⟨r s, r s - 1, (h s).1, by grind, by grind⟩
    let B s : Interval := ⟨r s, 1 - r s, (h s).1, by grind, by grind⟩
    have a := cont (L := A) (f := fun _ => f) c (c.sub continuous_const) (hf.1.comp continuous_snd)
    have b := cont (L := B) (f := fun _ => g) c (continuous_const.sub c) (hg.1.comp continuous_snd)
    refine ⟨fun s p => if (s : ℝ) ≤ 1 / 2 then shrink (A s) f (shrink (B s) g p) else shrink (B s) g (shrink (A s) f p),
      .if_le (a.comp (continuous_fst.prodMk b)) (b.comp (continuous_fst.prodMk a)) (by fun_prop) continuous_const fun q hq =>
        congrFun (cm hf hg (.inl ?_)) q.2, fun s => ?_, ?_, ?_⟩
    · simp [A, B, r, hq]; norm_num
    · dsimp only
      split_ifs
      exacts [knot_comp (knot _ hf) (knot _ hg), knot_comp (knot _ hg) (knot _ hf)]
    all_goals
      have e : A 0 = .one ∧ B 0 = .one ∧ A 1 = .one ∧ B 1 = .one := by simp [A, B, r, Interval.one]
      funext p
      norm_num [e, shrink_one]
