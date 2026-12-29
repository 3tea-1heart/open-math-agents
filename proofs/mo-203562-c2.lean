import OMAStatements.S_mo_203562_c2

namespace OMA.P_mo_203562_c2
open OMA.S_mo_203562_c2

/-- Telescoping along a trail. -/
lemma tele {V E : Type} (src tgt : E → V) (l : List E) : ∀ a : E,
    (a :: l).IsChain (Follows src tgt) →
    (src a :: (a :: l).map tgt).Perm
      (tgt ((a :: l).getLast (List.cons_ne_nil _ _)) :: (a :: l).map src) := by
  induction l with
  | nil => intro a _; simpa using List.Perm.swap _ _ _
  | cons b l ih =>
    intro a h
    rw [List.isChain_cons_cons] at h
    have h1 := ih b h.2
    have h2 : tgt a = src b := h.1
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.map_cons, List.map_cons (f := src), h2]
    exact (h1.cons (src a)).trans (List.Perm.swap _ _ _)

lemma closed (V E : Type) [Finite E] (src tgt : E → V) (hb : Balanced src tgt)
    (p : List E) (hp : IsHamPath (Follows src tgt) p) : IsHamCycle (Follows src tgt) p := by
  classical
  obtain ⟨hn, hm, hc⟩ := hp
  refine ⟨hn, hm, ?_⟩
  cases p with
  | nil => simp
  | cons a l =>
    have key : ((a :: l).map src).Perm ((a :: l).map tgt) := by
      rw [List.perm_iff_count]
      intro x
      have aux : ∀ f : E → V, ((a :: l).map f).count x = Nat.card {e : E // f e = x} := by
        intro f
        rw [List.count, List.countP_map, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (hn.filter _), Nat.subtype_card]
        intro e
        have := hm e
        simp only [List.mem_toFinset, List.mem_filter, this, true_and, Function.comp, beq_iff_eq]
      rw [aux, aux, hb x]
    have h1 := (tele src tgt l a hc).trans (key.cons _)
    have h2 : src a = tgt ((a :: l).getLast (List.cons_ne_nil _ _)) := by
      have := (List.perm_iff_count.1 h1) (src a)
      by_contra hne
      rw [List.count_cons_self, List.count_cons_of_ne (Ne.symm hne)] at this
      omega
    rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
    refine ⟨hc, by simp, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    exact h2.symm

lemma exPat {n : ℕ} (f : Fin n → Fin (n + 1)) (hf : Function.Injective f) :
    ∃ s : Equiv.Perm (Fin n), ∀ i j, s i < s j ↔ f i < f j := by
  refine ⟨(Tuple.sort f)⁻¹, fun i j => ?_⟩
  have hs : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  rw [← hs.lt_iff_lt]
  simp

lemma uniqPat {n : ℕ} (s t : Equiv.Perm (Fin n)) (h : ∀ i j, s i < s j ↔ t i < t j) : s = t := by
  have hm : StrictMono (fun i => t (s⁻¹ i)) := by
    intro i j hij
    rw [← h]; simpa using hij
  let e : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective _ hm (t.surjective.comp (s⁻¹).surjective)
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  have := congrArg (fun g : Fin n ≃o Fin n => g (s i)) he
  have h3 : t (s⁻¹ (s i)) = s i := this
  simp at h3
  rw [h3]

lemma line (n : ℕ) : ∃ src tgt : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin n),
      Balanced src tgt ∧ ∀ v w, Arrow v w ↔ Follows src tgt v w := by
  choose src hs using fun v : Equiv.Perm (Fin (n + 1)) =>
    exPat (fun i => v i.castSucc) (v.injective.comp (Fin.castSucc_injective n))
  choose tgt ht using fun v : Equiv.Perm (Fin (n + 1)) =>
    exPat (fun i => v i.succ) (v.injective.comp (Fin.succ_injective n))
  refine ⟨src, tgt, fun x => ?_, fun v w => ⟨fun h => uniqPat _ _ fun i j => ?_, fun h i j => ?_⟩⟩
  · have hr : ∀ w, src (w * finRotate (n + 1)) = tgt w := by
      intro w
      apply uniqPat
      intro i j
      rw [hs, ht]
      simp [Equiv.Perm.mul_apply]
    symm
    refine Nat.card_congr ((Equiv.mulRight (finRotate (n + 1))).subtypeEquiv fun w => ?_)
    simp [hr]
  · rw [ht, hs]; exact h i j
  · rw [← ht, ← hs, show tgt v = src w from h]

end OMA.P_mo_203562_c2

open OMA.S_mo_203562_c2 OMA.P_mo_203562_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_203562_c2.main := by
  refine ⟨fun V E _ src tgt hb p hp => closed V E src tgt hb p hp, line, fun n p hp => ?_⟩
  obtain ⟨src, tgt, hb, h⟩ := line n
  have hr : (Arrow : Equiv.Perm (Fin (n + 1)) → _ → Prop) = Follows src tgt := by
    funext v w; exact propext (h v w)
  rw [hr] at hp ⊢
  exact closed _ _ src tgt hb p hp
