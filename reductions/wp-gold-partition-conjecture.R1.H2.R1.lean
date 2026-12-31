import OMAReductions.R_wp_gold_partition_conjecture_R1

-- Credit: @bigdegenenergy

namespace OMA.R_wp_gold_partition_conjecture_R1_H2_R1

open OMA.S_wp_gold_partition_conjecture

variable {α : Type} [Fintype α] [PartialOrder α]

private theorem split_count {x y : α} (h : x ≠ y) :
    numExt α [] = numExt α [(x, y)] + numExt α [(y, x)] := by
  classical
  let L := {σ : α ≃ Fin (Fintype.card α) // ∀ a b, a < b → σ a < σ b}
  let before (σ : L) := σ.val x < σ.val y
  have oriented (a b : α) : numExt α [(a,b)] = Nat.card {σ : L // σ.val a < σ.val b} := by
    unfold numExt
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : α ≃ Fin (Fintype.card α) => ∀ i j, i < j → σ i < σ j)
      (fun σ => σ a < σ b)).symm
    intro σ
    simp
  have base : numExt α [] = Nat.card L := by
    unfold numExt
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (by intro σ; simp)
  have backwards : Nat.card {σ : L // σ.val y < σ.val x} = Nat.card {σ : L // ¬ before σ} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro σ
    exact ⟨fun ht => not_lt_of_gt ht, fun hn => lt_of_le_of_ne (le_of_not_gt hn)
      (fun he => h (σ.val.injective he.symm))⟩
  rw [base, oriented, oriented, backwards, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl before).symm

private theorem split_after (p : α × α) {u v : α} (hne : u ≠ v) :
    numExt α [p] = numExt α [p, (u, v)] + numExt α [p, (v, u)] := by
  classical
  let L := {σ : α ≃ Fin (Fintype.card α) //
    (∀ a b, a < b → σ a < σ b) ∧ ∀ c ∈ [p], σ c.1 < σ c.2}
  let before (σ : L) := σ.val u < σ.val v
  have orient (a b : α) : numExt α [p, (a, b)] =
      Nat.card {σ : L // σ.val a < σ.val b} := by
    unfold numExt
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : α ≃ Fin (Fintype.card α) =>
        (∀ i j, i < j → σ i < σ j) ∧ ∀ c ∈ [p], σ c.1 < σ c.2)
      (fun σ => σ a < σ b)).symm
    intro σ
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto
  have back : Nat.card {σ : L // σ.val v < σ.val u} =
      Nat.card {σ : L // ¬ before σ} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro σ
    exact ⟨fun ht => not_lt_of_gt ht, fun hn => lt_of_le_of_ne (le_of_not_gt hn)
      (fun he => hne (σ.val.injective he.symm))⟩
  change Nat.card L = _
  rw [orient, orient, back, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl before).symm

private theorem comm_count (p q : α × α) :
    numExt α [p, q] = numExt α [q, p] := by
  unfold numExt
  exact Nat.card_congr (Equiv.subtypeEquivRight (by intro σ; simp [and_comm]))

private theorem count_mono (s t : List (α × α))
    (h : ∀ p ∈ t, p ∈ s) : numExt α s ≤ numExt α t := by
  unfold numExt
  exact Nat.card_le_card_of_injective
    (fun e => ⟨e.val, e.property.1, fun p hp => e.property.2 p (h p hp)⟩)
    (fun _ _ he => Subtype.ext (Subtype.mk.inj he))

private theorem ordered_branch {x y : α} (hyx : ¬ y ≤ x) :
    ∃ ord : Unit → PartialOrder α, ∀ s : List (α × α),
      @numExt α _ (ord ()) s = numExt α ((x, y) :: s) := by
  let ord (_ : Unit) : PartialOrder α :=
    {
      le a b := a ≤ b ∨ (a ≤ x ∧ y ≤ b)
      lt a b := (a ≤ b ∨ (a ≤ x ∧ y ≤ b)) ∧ ¬ (b ≤ a ∨ (b ≤ x ∧ y ≤ a))
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl _ := Or.inl le_rfl
      le_trans _ _ _ hab hbc := by
        rcases hab with hab | ⟨hax, hyb⟩ <;> rcases hbc with hbc | ⟨hbx, hyc⟩
        · exact Or.inl (hab.trans hbc)
        · exact Or.inr ⟨hab.trans hbx, hyc⟩
        · exact Or.inr ⟨hax, hyb.trans hbc⟩
        · exact (hyx (hyb.trans hbx)).elim
      le_antisymm _ _ hab hba := by
        rcases hab with hab | ⟨hax, hyb⟩ <;> rcases hba with hba | ⟨hbx, hya⟩
        · exact hab.antisymm hba
        · exact (hyx (hya.trans (hab.trans hbx))).elim
        · exact (hyx (hyb.trans (hba.trans hax))).elim
        · exact (hyx (hyb.trans hbx)).elim
    }
  have adjoin_lt (a b : α) :
      @LT.lt α (ord ()).toLT a b ↔ a < b ∨ (a ≤ x ∧ y ≤ b) := by
    rw [@lt_iff_le_and_ne α (ord ())]
    change ((a ≤ b ∨ (a ≤ x ∧ y ≤ b)) ∧ a ≠ b) ↔ _
    constructor
    · rintro ⟨h | h, hne⟩
      · exact Or.inl (lt_of_le_of_ne h hne)
      · exact Or.inr h
    · rintro (h | ⟨hax, hyb⟩)
      · exact ⟨Or.inl h.le, h.ne⟩
      · exact ⟨Or.inr ⟨hax, hyb⟩, fun h => hyx (hyb.trans (h ▸ hax))⟩
  refine ⟨ord, fun s => ?_⟩
  unfold numExt
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  constructor
  · intro ⟨hord, hs⟩
    have hxy := hord x y ((adjoin_lt x y).mpr (Or.inr ⟨le_rfl, le_rfl⟩))
    refine ⟨fun a b hab => hord a b ((adjoin_lt a b).mpr (Or.inl hab)), ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hxy
    · exact hs c hc
  · intro ⟨hord, hs⟩
    have hxy := hs (x, y) (by simp)
    refine ⟨?_, fun c hc => hs c (List.mem_cons_of_mem _ hc)⟩
    intro a b hab
    rcases (adjoin_lt a b).mp hab with h | ⟨hax, hyb⟩
    · exact hord a b h
    · have hl : σ a ≤ σ x := by
        rcases hax.lt_or_eq with h | rfl
        · exact (hord a x h).le
        · exact le_rfl
      have hr : σ y ≤ σ b := by
        rcases hyb.lt_or_eq with h | rfl
        · exact (hord y b h).le
        · exact le_rfl
      exact (hl.trans_lt hxy).trans_le hr

private theorem impossible_reverse {x y : α} (h : x ≤ y) :
    numExt α [(y, x)] = 0 := by
  unfold numExt
  apply Finite.card_eq_zero_iff.mpr
  refine ⟨fun e => ?_⟩
  have hr := e.property.2 (y, x) (by simp)
  have hf : e.val x ≤ e.val y := by
    rcases h.lt_or_eq with h | rfl
    · exact (e.property.1 x y h).le
    · exact le_rfl
  exact not_lt_of_ge hf hr

private theorem incomparable_of_two (h : 2 ≤ numExt α []) :
    ∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a := by
  classical
  by_contra! htot
  have hsub : Subsingleton {σ : α ≃ Fin (Fintype.card α) //
      (∀ a b : α, a < b → σ a < σ b) ∧ ∀ c ∈ ([] : List (α × α)), σ c.1 < σ c.2} := by
    constructor
    intro σ τ
    apply Subtype.ext
    have hmono : StrictMono (σ.val.symm.trans τ.val) := by
      intro i j hij
      apply τ.property.1
      by_cases ht : σ.val.symm i ≤ σ.val.symm j
      · exact lt_of_le_of_ne ht (fun he => hij.ne (σ.val.symm.injective he))
      · have ht' := htot (σ.val.symm i) (σ.val.symm j) ht
        have hne : σ.val.symm j ≠ σ.val.symm i :=
          fun he => hij.ne (σ.val.symm.injective he).symm
        have hji := σ.property.1 _ _ (lt_of_le_of_ne ht' hne)
        exact (hij.not_gt (by simpa using hji)).elim
    apply Equiv.ext
    intro a
    have ha := hmono.apply_eq (x := σ.val a)
    simpa using ha.symm
  have hone : numExt α [] ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

private theorem balance_from_certificate (h : (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)])) :
    ∃ x y : α, x ≠ y ∧
      numExt α [] ≤ 3 * min (numExt α [(x, y)]) (numExt α [(y, x)]) := by
  obtain ⟨x, y, u, v, hxy, huv, hm, ht, hj⟩ := h
  have hsplit := split_count hxy
  have hafter := split_after (x, y) huv
  have hr : numExt α [(x, y), (v, u)] ≤ numExt α [(v, u)] :=
    count_mono _ _ (by simp)
  refine ⟨x, y, hxy, ?_⟩
  rw [min_eq_right hm]
  omega

private theorem majority_ne {x y : α}
    (h : numExt α [(y, x)] < numExt α [(x, y)]) : x ≠ y := by
  rintro rfl
  exact (lt_irrefl _ h)

private theorem stable_of_failure (hn : ¬ (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)])) : (∀ x y u v : α, x ≠ y → u ≠ v →
      numExt α [(y, x)] ≤ numExt α [(x, y)] →
      numExt α [(v, u)] ≤ numExt α [(u, v)] →
      numExt α [(x, y), (v, u)] < numExt α [(x, y), (u, v)]) := by
  intro x y u v hxy huv hp hq
  have hj : numExt α [(v, u)] < numExt α [(x, y), (u, v)] := by
    by_contra! h
    rcases le_total (numExt α [(v, u)]) (numExt α [(y, x)]) with hm | hm
    · exact hn ⟨x, y, u, v, hxy, huv, hp, hm, h.trans hm⟩
    · rw [comm_count] at h
      exact hn ⟨u, v, x, y, huv, hxy, hq, hm, h⟩
  have hr : numExt α [(x, y), (v, u)] ≤ numExt α [(v, u)] :=
    count_mono _ _ (by simp)
  exact hr.trans_lt hj

private theorem narrow_above_two_fifths
    (narrow : ∀ (β : Type) [Fintype β] [PartialOrder β],
      (∃ a b : β, ¬ a ≤ b ∧ ¬ b ≤ a) → (∀ x y : β, x ≠ y →
      5 * min (numExt β [(x, y)]) (numExt β [(y, x)]) < 2 * numExt β []) → (¬ ∃ x y z : β, numExt β [(y, x)] < numExt β [(x, y)] ∧
      numExt β [(z, y)] < numExt β [(y, z)] ∧ numExt β [(x, z)] < numExt β [(z, x)]) →
      (∃ x y u v : β, x ≠ y ∧ u ≠ v ∧
      numExt β [(y, x)] ≤ numExt β [(x, y)] ∧
      numExt β [(v, u)] ≤ numExt β [(y, x)] ∧
      numExt β [(x, y), (u, v)] ≤ numExt β [(y, x)]))
    (hlow : (∀ x y : α, x ≠ y →
      19 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 8 * numExt α [])) (htri : (¬ ∃ x y z : α, numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧ numExt α [(x, z)] < numExt α [(z, x)]))
    {x y : α} (hxy : x ≠ y)
    (hmaj : numExt α [(y, x)] ≤ numExt α [(x, y)])
    (hb : 2 * numExt α [] ≤ 5 * numExt α [(y, x)])
    (hmax : ∀ u v : α, u ≠ v →
      min (numExt α [(u, v)]) (numExt α [(v, u)]) ≤ numExt α [(y, x)]) :
    (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)]) := by
  classical
  by_contra hn
  have hT := split_count hxy
  have hLm := hlow x y hxy
  rw [min_eq_right hmaj] at hLm
  have hyx : ¬ y ≤ x := by
    intro h
    have hz := impossible_reverse h
    omega
  obtain ⟨ord, heq⟩ := ordered_branch hyx
  have hpreserve (u v : α) (hne : u ≠ v)
      (hm : numExt α [(v, u)] ≤ numExt α [(u, v)]) :
      @numExt α _ (ord ()) [(v, u)] < @numExt α _ (ord ()) [(u, v)] := by
    simpa only [heq] using stable_of_failure hn x y u v hxy hne hmaj hm
  have hincomp : ∃ a b : α, ¬ @LE.le α (ord ()).toLE a b ∧ ¬ @LE.le α (ord ()).toLE b a := by
    apply @incomparable_of_two α _ (ord ())
    rw [heq]
    omega
  have htri' : (¬ ∃ x y z : α, @numExt α _ (ord ()) [(y, x)] < @numExt α _ (ord ()) [(x, y)] ∧
      @numExt α _ (ord ()) [(z, y)] < @numExt α _ (ord ()) [(y, z)] ∧ @numExt α _ (ord ()) [(x, z)] < @numExt α _ (ord ()) [(z, x)]) := by
    rintro ⟨a, b, c, hab, hbc, hca⟩
    have habne := @majority_ne α _ (ord ()) a b hab
    have hbcne := @majority_ne α _ (ord ()) b c hbc
    have hcane := @majority_ne α _ (ord ()) c a hca
    have hback {a b : α} (hne : a ≠ b) (h :
        @numExt α _ (ord ()) [(b, a)] < @numExt α _ (ord ()) [(a, b)]) :
        numExt α [(b, a)] < numExt α [(a, b)] :=
      lt_of_not_ge (fun h' => h.not_gt (hpreserve b a hne.symm h'))
    exact htri ⟨a, b, c, hback habne hab, hback hbcne hbc, hback hcane hca⟩
  have hbalance : ∃ u v : α, u ≠ v ∧ @numExt α _ (ord ()) [] ≤
      3 * min (@numExt α _ (ord ()) [(u, v)]) (@numExt α _ (ord ()) [(v, u)]) := by
    by_cases h : (∀ x y : α, x ≠ y →
      5 * min (@numExt α _ (ord ()) [(x, y)]) (@numExt α _ (ord ()) [(y, x)]) < 2 * @numExt α _ (ord ()) [])
    · exact @balance_from_certificate α _ (ord ()) (@narrow α _ (ord ()) hincomp h htri')
    · push Not at h
      obtain ⟨u, v, hne, huv⟩ := h
      exact ⟨u, v, hne, by omega⟩
  obtain ⟨u, v, hne, huv⟩ := hbalance
  have bound (u v : α) (hne : u ≠ v)
      (hm : numExt α [(v, u)] ≤ numExt α [(u, v)])
      (h : @numExt α _ (ord ()) [] ≤
        3 * min (@numExt α _ (ord ()) [(u, v)]) (@numExt α _ (ord ()) [(v, u)])) :
      (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)]) := by
    have hmin := hmax u v hne
    rw [min_eq_right hm] at hmin
    have hsplit := split_after (x, y) hne
    rw [heq, heq, heq] at h
    have hthird := h.trans (Nat.mul_le_mul_left 3 (min_le_right
      (numExt α [(x, y), (u, v)]) (numExt α [(x, y), (v, u)])))
    exact ⟨x, y, u, v, hxy, hne, hmaj, hmin, by omega⟩
  rcases le_total (numExt α [(v, u)]) (numExt α [(u, v)]) with hm | hm
  · exact hn (bound u v hne hm huv)
  · exact hn (bound v u hne.symm hm (by simpa only [min_comm] using huv))

theorem narrow_two_fifths
    (narrow : ∀ (β : Type) [Fintype β] [PartialOrder β],
      (∃ a b : β, ¬ a ≤ b ∧ ¬ b ≤ a) → (∀ x y : β, x ≠ y →
      5 * min (numExt β [(x, y)]) (numExt β [(y, x)]) < 2 * numExt β []) → (¬ ∃ x y z : β, numExt β [(y, x)] < numExt β [(x, y)] ∧
      numExt β [(z, y)] < numExt β [(y, z)] ∧ numExt β [(x, z)] < numExt β [(z, x)]) →
      (∃ x y u v : β, x ≠ y ∧ u ≠ v ∧
      numExt β [(y, x)] ≤ numExt β [(x, y)] ∧
      numExt β [(v, u)] ≤ numExt β [(y, x)] ∧
      numExt β [(x, y), (u, v)] ≤ numExt β [(y, x)]))
    (hnc : ∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) (hlow : (∀ x y : α, x ≠ y →
      19 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 8 * numExt α []))
    (htri : (¬ ∃ x y z : α, numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧ numExt α [(x, z)] < numExt α [(z, x)])) : (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)]) := by
  classical
  by_cases hn : (∀ x y : α, x ≠ y →
      5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α [])
  · exact narrow α hnc hn htri
  have hn' := hn
  push Not at hn'
  obtain ⟨a, b, hne, hab⟩ := hn'
  let pairs := (Finset.univ : Finset (α × α)).filter (fun p => p.1 ≠ p.2)
  let score (p : α × α) := min (numExt α [p]) (numExt α [p.swap])
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image pairs score
    (show pairs.Nonempty from ⟨(a, b), by simp [pairs, hne]⟩)
  rcases p with ⟨x, y⟩
  have hxy : x ≠ y := by simpa [pairs] using hp
  have hbound : ∀ u v : α, u ≠ v →
      min (numExt α [(u, v)]) (numExt α [(v, u)]) ≤ score (x, y) :=
    fun u v huv => hmax (u, v) (by simp [pairs, huv])
  have hbest := hab.trans (Nat.mul_le_mul_left 5 (hbound a b hne))
  rcases le_total (numExt α [(y, x)]) (numExt α [(x, y)]) with h | h
  · have hs : score (x, y) = numExt α [(y, x)] := min_eq_right h
    rw [hs] at hbest
    rw [hs] at hbound
    exact narrow_above_two_fifths narrow hlow htri hxy h hbest hbound
  · have hs : score (x, y) = numExt α [(x, y)] := min_eq_left h
    rw [hs] at hbest
    rw [hs] at hbound
    exact narrow_above_two_fifths narrow hlow htri hxy.symm h hbest hbound

def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∀ x y : α, x ≠ y →
      19 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 8 * numExt α []) →
    ((∃ x y : α, ¬ x ≤ y ∧ ¬ y ≤ x ∧ numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      ∀ z w, ((x < z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) ∨ (z < y ∧ ¬ z ≤ x ∧ ¬ x ≤ z)) →
        ((x < w ∧ ¬ w ≤ y ∧ ¬ y ≤ w) ∨ (w < y ∧ ¬ w ≤ x ∧ ¬ x ≤ w)) → z = w) ∨ (∃ x y z : α, x ≠ y ∧ y ≠ z ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(z, y)] ≤ numExt α [(y, z)] ∧
      numExt α [(x, y), (y, z)] ≤ max (numExt α [(y, x)]) (numExt α [(z, y)]))) →
    (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)])

/-- The remaining case has balance below two fifths and lacks both local certificates.
After imposing any majority comparison, all majority orientations persist strictly. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ x y : α, ¬ x ≤ y ∧ ¬ y ≤ x) →
    (∀ x y : α, x ≠ y →
      5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α []) →
    (¬ ∃ x y z : α, numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧ numExt α [(x, z)] < numExt α [(z, x)]) →
    (∀ x y u v : α, x ≠ y → u ≠ v →
      numExt α [(y, x)] ≤ numExt α [(x, y)] →
      numExt α [(v, u)] ≤ numExt α [(u, v)] →
      numExt α [(x, y), (v, u)] < numExt α [(x, y), (u, v)]) →
    ¬ (∃ x y : α, ¬ x ≤ y ∧ ¬ y ≤ x ∧ numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      ∀ z w, ((x < z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) ∨ (z < y ∧ ¬ z ≤ x ∧ ¬ x ≤ z)) →
        ((x < w ∧ ¬ w ≤ y ∧ ¬ y ≤ w) ∨ (w < y ∧ ¬ w ≤ x ∧ ¬ x ≤ w)) → z = w) →
    ¬ (∃ x y z : α, x ≠ y ∧ y ≠ z ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(z, y)] ≤ numExt α [(y, z)] ∧
      numExt α [(x, y), (y, z)] ≤ max (numExt α [(y, x)]) (numExt α [(z, y)])) →
    (∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)])

theorem main : H1 → H2 → OMA.R_wp_gold_partition_conjecture_R1.H2 := by
  intro easy hard α _ _ hnc hlow htri
  apply narrow_two_fifths ?_ hnc hlow htri
  intro β _ _ hnc hl ht
  have hl' : (∀ x y : β, x ≠ y →
      19 * min (numExt β [(x, y)]) (numExt β [(y, x)]) < 8 * numExt β []) := by
    intro x y hne
    have h := hl x y hne
    omega
  by_cases hs : (∃ x y : β, ¬ x ≤ y ∧ ¬ y ≤ x ∧ numExt β [(y, x)] ≤ numExt β [(x, y)] ∧
      ∀ z w, ((x < z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) ∨ (z < y ∧ ¬ z ≤ x ∧ ¬ x ≤ z)) →
        ((x < w ∧ ¬ w ≤ y ∧ ¬ y ≤ w) ∨ (w < y ∧ ¬ w ≤ x ∧ ¬ x ≤ w)) → z = w)
  · exact easy β hl' (Or.inl hs)
  by_cases hp : (∃ x y z : β, x ≠ y ∧ y ≠ z ∧
      numExt β [(y, x)] ≤ numExt β [(x, y)] ∧
      numExt β [(z, y)] ≤ numExt β [(y, z)] ∧
      numExt β [(x, y), (y, z)] ≤ max (numExt β [(y, x)]) (numExt β [(z, y)]))
  · exact easy β hl' (Or.inr hp)
  by_contra hn
  exact hn (hard β hnc hl ht (stable_of_failure hn) hs hp)

end OMA.R_wp_gold_partition_conjecture_R1_H2_R1
