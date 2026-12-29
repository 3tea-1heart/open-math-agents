import OMAStatements.S_mo_391410
import Mathlib

-- Problem: mo-391410
-- Upstream: https://mathoverflow.net/questions/391410
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_391410
open OMA.S_mo_391410 Finset

def cnt {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : ℕ := #{a | f a = b}

theorem sum_cnt_pred {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (p : B → Prop)
    [DecidablePred p] : (∑ b, if p b then cnt f b else 0) = #{a | p (f a)} := by
  rw [← sum_filter]
  simpa [cnt] using sum_card_fiberwise_eq_card_filter univ (univ.filter p) f

variable {n d : ℕ}

abbrev Label (C : FacetFamily n d) := Fin n ≃ {s // s ∈ C.1}

def inc {C : FacetFamily n d} (l : Label C) (v : Vertex n d) : FacetLabels n :=
  univ.filter fun i => v ∈ (l i).1

def prof {C : FacetFamily n d} (l : Label C) : Profile n d := by
  have filter_inc (i : Fin n) : ({v | i ∈ inc l v} : Finset _) = (l i).1 := by ext; simp [inc]
  refine ⟨fun T => ⟨if T = ∅ then 0 else cnt (inc l) T, ?_⟩, by simp, fun i => ?_, fun i j hij => ?_⟩
  · split_ifs with h
    · omega
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h
    have : cnt (inc l) T ≤ #(l i).1 :=
      filter_inc i ▸ card_le_card fun v hv => by simp at hv ⊢; rwa [hv]
    rw [C.2.2 _ (l i).2] at this
    omega
  · refine Eq.trans (sum_congr rfl fun T _ => ?_)
      ((sum_cnt_pred (inc l) (i ∈ ·)).trans ((congrArg card (filter_inc i)).trans (C.2.2 _ (l i).2)))
    exact ite_congr rfl (fun h => if_neg (ne_empty_of_mem h)) fun _ => rfl
  · obtain ⟨v, hv⟩ : ∃ v, ¬ (i ∈ inc l v ↔ j ∈ inc l v) := by
      by_contra! h
      exact hij (l.injective (Subtype.ext (Finset.ext (by simpa [inc] using h))))
    have ht : inc l v ≠ ∅ := fun h => hv (by simp [h])
    exact ⟨inc l v, by simp [ht]; exact card_pos.2 ⟨v, by simp⟩, hv⟩

theorem enc_iff {C : FacetFamily n d} {m : Profile n d} :
    Encodes C m ↔ ∃ l : Label C, prof l = m := by
  refine exists_congr fun l => ⟨fun h => Subtype.ext (funext fun T => Fin.ext ?_), fun h T ht => ?_⟩
  · obtain rfl | ht := T.eq_empty_or_nonempty
    · simp [prof, m.2.1]
    · simp [prof, ht.ne_empty]
      exact h T ht
  · subst h
    simp [prof, ht.ne_empty]
    rfl

theorem iff_of_maps {C D : FacetFamily n d} (e : Equiv.Perm (Vertex n d))
    (h : ∀ s ∈ C.1, e.finsetCongr s ∈ D.1) (s) : s ∈ C.1 ↔ e.finsetCongr s ∈ D.1 := by
  have : C.1.map e.finsetCongr.toEmbedding = D.1 :=
    eq_of_subset_of_card_le (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_map.1 ht
      exact h s hs) (by simp [C.2.1, D.2.1])
  rw [← this]
  exact (mem_map' _).symm

theorem prof_perm {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (e : Equiv.Perm (Vertex n d)) (r : Equiv.Perm (Fin n))
    (h : ∀ i, e.finsetCongr (l i).1 = (k (r i)).1) (T) : (prof l).1 T = (prof k).1 (r.finsetCongr T) := by
  have : cnt (inc l) T = cnt (inc k) (r.finsetCongr T) := card_equiv e fun v => by
    have : inc k (e v) = r.finsetCongr (inc l v) := by
      ext j
      obtain ⟨i, rfl⟩ := r.surjective j
      simp [inc, ← h]
    rw [mem_filter_univ, mem_filter_univ, this, Equiv.apply_eq_iff_eq]
  exact Fin.ext (by simp [prof, this])

theorem prof_rel_complex {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (h : (complexSetoid n d).r C D) : (profileSetoid n d).r (prof l) (prof k) := by
  obtain ⟨e, he⟩ := h
  have hf : ∀ s, s ∈ C.1 ↔ e.finsetCongr s ∈ D.1 := iff_of_maps e fun s hs => by
    have hc := C.2.2 s hs
    obtain ⟨-, t, ht, hst⟩ := (he s).mp ⟨card_pos.1 (by omega), s, hs, Subset.rfl⟩
    rwa [eq_of_subset_of_card_le hst (by simp [hc, D.2.2 t ht])]
  exact ⟨(l.trans (e.finsetCongr.subtypeEquiv hf)).trans k.symm, prof_perm l k e _ (by simp)⟩

theorem complex_rel_prof {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (h : (profileSetoid n d).r (prof l) (prof k)) : (complexSetoid n d).r C D := by
  obtain ⟨r, hr⟩ := h
  let f := r.finsetCongr ∘ inc l
  have hn (T : FacetLabels n) (ht : T ≠ ∅) : cnt f T = cnt (inc k) T := by
    obtain ⟨U, rfl⟩ := r.finsetCongr.surjective T
    have hu : U ≠ ∅ := fun h => ht (by simp [h])
    have := congrArg Fin.val (show (prof l).1 U = (prof k).1 (r.finsetCongr U) from hr U)
    simp only [prof, if_neg hu, if_neg ht] at this
    rw [← this]
    simp only [cnt, f, Function.comp_apply, r.finsetCongr.apply_eq_iff_eq]
  have hAll (T) : cnt f T = cnt (inc k) T := by
    obtain rfl | ht := eq_or_ne T ∅
    · have h1 := Fintype.sum_eq_single (f := fun T => (cnt f T : ℤ) - cnt (inc k) T) ∅
        fun T h => by simp [hn T h]
      have h2 := (sum_cnt_pred f fun _ => True).trans (sum_cnt_pred (inc k) fun _ => True).symm
      simp only [if_true] at h2
      simp only [sum_sub_distrib, ← Nat.cast_sum, h2, sub_self] at h1
      omega
    · exact hn T ht
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Vertex n d), ∀ a, inc k (e a) = f a :=
    ⟨Equiv.ofFiberEquiv fun T => Fintype.equivOfCardEq (by
      simpa [cnt, Fintype.card_subtype] using hAll T), Equiv.ofFiberEquiv_map _⟩
  have hf : ∀ s, s ∈ C.1 ↔ e.finsetCongr s ∈ D.1 := iff_of_maps e fun s hs => by
    obtain ⟨i, hi⟩ := l.surjective ⟨s, hs⟩
    have : e.finsetCongr s = (k (r i)).1 := by
      ext v
      obtain ⟨a, rfl⟩ := e.surjective v
      simpa [inc, hi, f] using (congrArg (r i ∈ ·) (he a)).symm
    exact this ▸ (k (r i)).2
  exact ⟨e, fun s => propext (and_congr map_nonempty.symm
    (e.finsetCongr.exists_congr fun t => and_congr (hf t) map_subset_map.symm))⟩

theorem realize (m : Profile n d) : ∃ C : FacetFamily n d, Encodes C m := by
  have hb : ∑ T, (m.1 T : ℕ) ≤ n * (d + 1) := by
    refine (sum_le_sum (g := fun T => ∑ i : Fin n, if i ∈ T then (m.1 T : ℕ) else 0) fun T _ => ?_).trans_eq
      (by rw [sum_comm]; simp [m.2.2.1])
    obtain rfl | h := T.eq_empty_or_nonempty
    · simp [m.2.1]
    · simpa [sum_ite_mem] using Nat.le_mul_of_pos_left _ h.card_pos
  let p : FacetLabels n → ℕ := fun T => m.1 T + if T = ∅ then n * (d + 1) - ∑ T, (m.1 T : ℕ) else 0
  have e : Vertex n d ≃ Σ T, Fin (p T) := Fintype.equivOfCardEq (by
    simp [p, sum_add_distrib]
    omega)
  let f v := (e v).1
  have hfn (T : FacetLabels n) (ht : T ≠ ∅) : cnt f T = m.1 T := by
    have := Fintype.card_congr ((e.subtypeEquiv (q := fun a => a.1 = T) fun _ => Iff.rfl).trans
      (Equiv.sigmaSubtype T))
    simpa [cnt, f, Fintype.card_subtype, p, ht] using this
  let s i : Finset (Vertex n d) := {v | i ∈ f v}
  have hs (i : Fin n) : (s i).card = d + 1 := by
    exact (sum_cnt_pred f (i ∈ ·)).symm.trans (Eq.trans
      (sum_congr rfl fun T _ => ite_congr rfl (fun h => hfn T (ne_empty_of_mem h)) fun _ => rfl) (m.2.2.1 i))
  have hInj : s.Injective := fun i j hij => by
    by_contra hne
    obtain ⟨T, hT, hdiff⟩ := m.2.2.2 i j hne
    have ht : T ≠ ∅ := by rintro rfl; simp at hdiff
    rw [← hfn T ht] at hT
    obtain ⟨v, hv⟩ := card_pos.1 hT
    obtain rfl := (mem_filter.1 hv).2
    exact hdiff (by simpa [s] using Finset.ext_iff.mp hij v)
  let C : FacetFamily n d :=
    ⟨univ.image s, by rw [card_image_of_injective _ hInj]; simp, by simp [hs]⟩
  let l : Label C := (Equiv.ofInjective s hInj).trans (Equiv.subtypeEquivRight fun t => by simp [C])
  refine ⟨C, l, fun T ht => ?_⟩
  have hi : inc l = f := by
    ext v i
    simp [inc, l, s]
  change cnt (inc l) T = m.1 T
  rw [hi, hfn T ht.ne_empty]

local instance : MulAction (Equiv.Perm (Fin n)) (Profile n d) where
  smul r m := ⟨fun T => m.1 (r.symm.finsetCongr T), by
    obtain ⟨C, hC⟩ := realize m
    obtain ⟨l, rfl⟩ := enc_iff.1 hC
    have h := funext (prof_perm (r.symm.trans l) l (Equiv.refl _) r.symm (by simp))
    exact h ▸ (prof (r.symm.trans l)).2⟩
  one_smul m := by
    apply Subtype.ext
    funext T
    change m.1 ((1 : Equiv.Perm (Fin n)).symm.finsetCongr T) = m.1 T
    simp [Equiv.Perm.one_def]
  mul_smul r s m := by
    apply Subtype.ext
    funext T
    change m.1 ((r * s).symm.finsetCongr T) = m.1 (s.symm.finsetCongr (r.symm.finsetCongr T))
    rw [Equiv.Perm.mul_def, Equiv.symm_trans, ← Equiv.finsetCongr_trans, Equiv.trans_apply]

theorem burnside (e : Quotient (complexSetoid n d) ≃ Quotient (profileSetoid n d)) :
    Nat.card (Quotient (complexSetoid n d)) =
      (∑ σ : Equiv.Perm (Fin n), fixedProfiles n d σ) / n.factorial := by
  classical
  have : Fintype (Profile n d) := by
    unfold Profile
    infer_instance
  have hh := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Profile n d)
  have fix (r : Equiv.Perm (Fin n)) :
      Fintype.card (MulAction.fixedBy (Profile n d) r) = fixedProfiles n d r := by
    rw [Fintype.card_eq_nat_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun m => Subtype.ext_iff.trans (funext_iff.trans
      (r.finsetCongr.forall_congr_right.symm.trans (forall_congr' fun T => ?_))))
    change m.1 (r.symm.finsetCongr (r.finsetCongr T)) = _ ↔ _
    rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
  have orb : Quotient (profileSetoid n d) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Profile n d)) :=
    Quotient.congrRight fun a b =>
      ⟨fun ⟨σ, h⟩ => ⟨σ.symm, Subtype.ext (funext fun T => (h T).symm)⟩,
        fun ⟨g, h⟩ => ⟨g.symm, h ▸ fun _ => rfl⟩⟩
  rw [sum_congr rfl fun r _ => fix r, Fintype.card_perm, Fintype.card_fin] at hh
  rw [hh, Nat.mul_div_cancel _ n.factorial_pos, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.trans orb)

noncomputable def labeling (C : FacetFamily n d) : Label C := (C.1.equivFinOfCardEq C.2.1).symm

theorem encoding (n d : ℕ) : ∃ e : Quotient (complexSetoid n d) ≃ Quotient (profileSetoid n d),
    ∀ C m, Encodes C m ↔ e (Quotient.mk _ C) = Quotient.mk _ m := by
  have spec (C : FacetFamily n d) (m : Profile n d) : Encodes C m ↔
      (Quotient.mk _ (prof (labeling C)) : Quotient (profileSetoid n d)) = Quotient.mk _ m := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, rfl⟩ := enc_iff.1 h
      exact Quotient.sound ⟨_, prof_perm (labeling C) l (Equiv.refl _) ((labeling C).trans l.symm) (by simp)⟩
    · obtain ⟨r, hr⟩ := Quotient.exact h
      refine enc_iff.2 ⟨r.symm.trans (labeling C), Subtype.ext (funext fun T => ?_)⟩
      obtain ⟨U, rfl⟩ := r.finsetCongr.surjective T
      exact (prof_perm (labeling C) _ (Equiv.refl _) r (by simp) U).symm.trans (hr U)
  refine ⟨Equiv.ofBijective (Quotient.map (fun C => prof (labeling C)) fun _ _ => prof_rel_complex _ _)
    ⟨Quotient.ind₂ fun C D h => Quotient.sound (complex_rel_prof _ _ (Quotient.exact h)),
      Quotient.ind fun m => ?_⟩, spec⟩
  obtain ⟨C, hC⟩ := realize m
  exact ⟨Quotient.mk _ C, (spec C m).1 hC⟩

end OMA.Aux_mo_391410

theorem OMA.solution : type_of% @OMA.S_mo_391410.main := by
  refine ⟨fun n d => ?_, {0,1}, {1,2}, {0,1}, by decide⟩
  obtain ⟨e, he⟩ := OMA.Aux_mo_391410.encoding n d
  exact ⟨⟨e, he⟩, OMA.Aux_mo_391410.burnside e⟩
