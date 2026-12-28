import OMAReductions.R_wp_gold_partition_conjecture_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1

open OMA.S_wp_gold_partition_conjecture OMA.R_wp_gold_partition_conjecture_R1_H2_R1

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

private theorem transport_count (p : Equiv.Perm α) {s t : List (α × α)}
    (h : ∀ σ : α ≃ Fin (Fintype.card α),
      (∀ a b, a < b → σ a < σ b) →
      (∀ c ∈ s, σ c.1 < σ c.2) →
      (∀ a b, a < b → σ (p a) < σ (p b)) ∧
      (∀ c ∈ t, σ (p c.1) < σ (p c.2))) :
    numExt α s ≤ numExt α t := by
  unfold numExt
  apply Nat.card_le_card_of_injective
    (fun e => ⟨p.trans e.val, h e.val e.property.1 e.property.2⟩)
  intro e f hef
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have heq := congrArg (fun e : α ≃ Fin (Fintype.card α) => e (p.symm a))
    (congrArg Subtype.val hef)
  simpa using heq

private theorem upper_slave_counts {x y z : α}
    (hxy : x ≠ y) (hyx : ¬ y < x) (hxz : x < z) (hyz : y ≠ z)
    (hp : ∀ a, a < y → a < x)
    (hs : ∀ b, x < b → b = z ∨ y < b) :
    numExt α [(z, y)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (y, z)] ≤ numExt α [(y, x)] := by
  classical
  have hxzne : x ≠ z := hxz.ne
  constructor
  · let p : Equiv.Perm α := (Equiv.swap x y).trans (Equiv.swap y z)
    have px : p x = z := by simp [p]
    have py : p y = x := by simp [p, Equiv.swap_apply_def, hxy, hxzne]
    have pz : p z = y := by simp [p, Equiv.swap_apply_def, hxzne.symm, hyz.symm]
    have po (w : α) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) : p w = w := by
      simp [p, Equiv.swap_apply_def, wx, wy, wz]
    apply transport_count p
    intro σ hσ hc
    have hzy : σ z < σ y := hc (z, y) (by simp)
    have hxz' := hσ x z hxz
    have hp' (a : α) (ha : a < y) := hσ a x (hp a ha)
    have hs' (b : α) (hb : x < b) (hbz : b ≠ z) :=
      hσ y b ((hs b hb).resolve_left hbz)
    constructor
    · intro a b hab
      by_cases ax : a = x
      · subst a
        by_cases bz : b = z
        · subst b
          simpa [px, pz] using hzy
        have by' : b ≠ y := fun h => (lt_irrefl x) (hp x (h ▸ hab))
        have bx : b ≠ x := hab.ne.symm
        rw [px, po b bx by' bz]
        exact hzy.trans (hs' b hab bz)
      by_cases ay : a = y
      · subst a
        by_cases bz : b = z
        · subst b
          simpa [py, pz] using hxz'.trans hzy
        have by' : b ≠ y := hab.ne.symm
        have bx : b ≠ x := fun h => hyx (h ▸ hab)
        rw [py, po b bx by' bz]
        exact (hxz'.trans hzy).trans (hσ y b hab)
      by_cases az : a = z
      · subst a
        have bz : b ≠ z := hab.ne.symm
        have bx : b ≠ x := fun h => (lt_irrefl x) (hxz.trans (h ▸ hab))
        have by' : b ≠ y := fun h => (lt_irrefl x) (hxz.trans (hp z (h ▸ hab)))
        rw [pz, po b bx by' bz]
        exact hs' b (hxz.trans hab) bz
      rw [po a ax ay az]
      by_cases bx : b = x
      · subst b
        rw [px]
        exact (hσ a x hab).trans hxz'
      by_cases by' : b = y
      · subst b
        rw [py]
        exact hp' a hab
      by_cases bz : b = z
      · subst b
        rw [pz]
        exact (hσ a z hab).trans hzy
      rw [po b bx by' bz]
      exact hσ a b hab
    · intro c hc
      have he : c = (y, x) := by simpa using hc
      subst c
      simpa [py, px] using hxz'
  · let p : Equiv.Perm α := Equiv.swap x y
    have px : p x = y := by simp [p]
    have py : p y = x := by simp [p]
    have po (w : α) (wx : w ≠ x) (wy : w ≠ y) : p w = w := by simp [p, Equiv.swap_apply_def, wx, wy]
    apply transport_count p
    intro σ hσ hc
    have hxy' : σ x < σ y := hc (x, y) (by simp)
    have hyz' : σ y < σ z := hc (y, z) (by simp)
    constructor
    · intro a b hab
      by_cases ax : a = x
      · subst a
        have bx : b ≠ x := hab.ne.symm
        have by' : b ≠ y := fun h => (lt_irrefl x) (hp x (h ▸ hab))
        rw [px, po b bx by']
        rcases hs b hab with rfl | hb
        · exact hyz'
        · exact hσ y b hb
      by_cases ay : a = y
      · subst a
        have by' : b ≠ y := hab.ne.symm
        have bx : b ≠ x := by
          intro h
          subst b
          exact (lt_irrefl _ (hxy'.trans (hσ _ _ hab)))
        rw [py, po b bx by']
        exact hxy'.trans (hσ y b hab)
      rw [po a ax ay]
      by_cases bx : b = x
      · subst b
        rw [px]
        exact (hσ a x hab).trans hxy'
      by_cases by' : b = y
      · subst b
        rw [py]
        exact hσ a x (hp a hab)
      rw [po b bx by']
      exact hσ a b hab
    · intro c hc
      have he : c = (y, x) := by simpa using hc
      subst c
      simpa [py, px] using hxy'


theorem upper_slave_certificate {x y z : α}
    (hxy : x ≠ y) (hyx : ¬ y < x) (hxz : x < z) (hyz : y ≠ z)
    (hp : ∀ a, a < y → a < x)
    (hs : ∀ b, x < b → b = z ∨ y < b)
    (hm : numExt α [(y, x)] ≤ numExt α [(x, y)]) :
    ∃ a b u v : α, a ≠ b ∧ u ≠ v ∧
      numExt α [(b, a)] ≤ numExt α [(a, b)] ∧
      numExt α [(v, u)] ≤ numExt α [(b, a)] ∧
      numExt α [(a, b), (u, v)] ≤ numExt α [(b, a)] := by
  obtain ⟨hq, hj⟩ := upper_slave_counts hxy hyx hxz hyz hp hs
  exact ⟨x, y, y, z, hxy, hyz, hm, hq, hj⟩


private theorem numExt_dual (s : List (α × α)) :
    numExt αᵒᵈ (s.map Prod.swap) = numExt α s := by
  unfold numExt
  apply Nat.card_congr
  refine
    { toFun := fun e => ⟨e.val.trans Fin.revPerm, ?_, ?_⟩
      invFun := fun e => ⟨e.val.trans Fin.revPerm, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a b hab
    change (e.val a).rev < (e.val b).rev
    exact Fin.rev_lt_rev.mpr (e.property.1 b a hab)
  · intro c hc
    change (e.val c.1).rev < (e.val c.2).rev
    exact Fin.rev_lt_rev.mpr
      (e.property.2 c.swap (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro a b hab
    change (e.val a).rev < (e.val b).rev
    exact Fin.rev_lt_rev.mpr (e.property.1 b a hab)
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    change (e.val p.2).rev < (e.val p.1).rev
    exact Fin.rev_lt_rev.mpr (e.property.2 p hp)
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact Fin.rev_rev _
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact Fin.rev_rev _

theorem lower_slave_certificate {x y z : α}
    (hxy : x ≠ y) (hyx : ¬ y < x) (hzy : z < y) (hxz : x ≠ z)
    (hp : ∀ a, a < y → a = z ∨ a < x)
    (hs : ∀ b, x < b → y < b)
    (hm : numExt α [(y, x)] ≤ numExt α [(x, y)]) :
    ∃ a b u v : α, a ≠ b ∧ u ≠ v ∧
      numExt α [(b, a)] ≤ numExt α [(a, b)] ∧
      numExt α [(v, u)] ≤ numExt α [(b, a)] ∧
      numExt α [(a, b), (u, v)] ≤ numExt α [(b, a)] := by
  have h1 : numExt αᵒᵈ [(x, y)] = numExt α [(y, x)] :=
    numExt_dual [(y, x)]
  have h2 : numExt αᵒᵈ [(z, x)] = numExt α [(x, z)] :=
    numExt_dual [(x, z)]
  have h3 : numExt αᵒᵈ [(y, x), (x, z)] = numExt α [(x, y), (z, x)] :=
    numExt_dual [(x, y), (z, x)]
  have ⟨hq, hj⟩ := upper_slave_counts (α := αᵒᵈ) (x := y) (y := x) (z := z)
    hxy.symm hyx hzy hxz hs hp
  exact ⟨x, y, z, x, hxy, hxz.symm, hm, by simpa only [h1, h2] using hq,
    by simpa only [h1, h3] using hj⟩


private theorem no_slave_bound {x y : α}
    (hyx : ¬ y < x)
    (hp : ∀ a, a < y → a < x)
    (hs : ∀ b, x < b → y < b) :
    numExt α [(x, y)] ≤ numExt α [(y, x)] := by
  classical
  apply transport_count (Equiv.swap x y)
  intro σ hσ hc
  have hxy' : σ x < σ y := hc (x, y) (by simp)
  have px : Equiv.swap x y x = y := Equiv.swap_apply_left x y
  have py : Equiv.swap x y y = x := Equiv.swap_apply_right x y
  have po (w : α) (wx : w ≠ x) (wy : w ≠ y) : Equiv.swap x y w = w :=
    Equiv.swap_apply_of_ne_of_ne wx wy
  constructor
  · intro a b hab
    by_cases ax : a = x
    · subst a
      have bx : b ≠ x := hab.ne.symm
      have by' : b ≠ y := fun h => (lt_irrefl x) (hp x (h ▸ hab))
      rw [px, po b bx by']
      exact hσ y b (hs b hab)
    by_cases ay : a = y
    · subst a
      have bx : b ≠ x := fun h => hyx (h ▸ hab)
      rw [py, po b bx hab.ne.symm]
      exact hxy'.trans (hσ y b hab)
    rw [po a ax ay]
    by_cases bx : b = x
    · subst b
      rw [px]
      exact (hσ a x hab).trans hxy'
    by_cases by' : b = y
    · subst b
      rw [py]
      exact hσ a x (hp a hab)
    rw [po b bx by']
    exact hσ a b hab
  · intro c hc
    have he : c = (y, x) := by simpa using hc
    subst c
    simpa [px, py] using hxy'

theorem low_slave_certificate {x y : α}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hmajor : numExt α [(y, x)] ≤ numExt α [(x, y)])
    (hlow : 19 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 8 * numExt α [])
    (hunique : ∀ z w, ((x < z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) ∨ (z < y ∧ ¬ z ≤ x ∧ ¬ x ≤ z)) → ((x < w ∧ ¬ w ≤ y ∧ ¬ y ≤ w) ∨ (w < y ∧ ¬ w ≤ x ∧ ¬ x ≤ w)) → z = w) :
    ∃ a b u v : α, a ≠ b ∧ u ≠ v ∧
      numExt α [(b, a)] ≤ numExt α [(a, b)] ∧
      numExt α [(v, u)] ≤ numExt α [(b, a)] ∧
      numExt α [(a, b), (u, v)] ≤ numExt α [(b, a)] := by
  classical
  have hne : x ≠ y := fun h => hxy h.le
  have hp (a : α) (ha : a < y) : ((x < a ∧ ¬ a ≤ y ∧ ¬ y ≤ a) ∨ (a < y ∧ ¬ a ≤ x ∧ ¬ x ≤ a)) ∨ a < x := by
    by_cases hax : a < x
    · exact Or.inr hax
    have hxa : ¬ x ≤ a := fun h => hxy (h.trans ha.le)
    have ha' : ¬ a ≤ x := fun h => hax (lt_of_le_of_ne h (fun he => hxa he.ge))
    exact Or.inl (Or.inr ⟨ha, ha', hxa⟩)
  have hs (b : α) (hb : x < b) : ((x < b ∧ ¬ b ≤ y ∧ ¬ y ≤ b) ∨ (b < y ∧ ¬ b ≤ x ∧ ¬ x ≤ b)) ∨ y < b := by
    by_cases hyb : y < b
    · exact Or.inr hyb
    have hby : ¬ b ≤ y := fun h => hxy (hb.le.trans h)
    have hb' : ¬ y ≤ b := fun h => hyb (lt_of_le_of_ne h (fun he => hby he.ge))
    exact Or.inl (Or.inl ⟨hb, hby, hb'⟩)
  by_cases hex : ∃ z, ((x < z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) ∨ (z < y ∧ ¬ z ≤ x ∧ ¬ x ≤ z))
  · obtain ⟨z, hz⟩ := hex
    have hp' (a : α) (ha : a < y) : a = z ∨ a < x :=
      (hp a ha).imp (fun h => hunique a z h hz) id
    have hs' (b : α) (hb : x < b) : b = z ∨ y < b :=
      (hs b hb).imp (fun h => hunique b z h hz) id
    rcases hz with hz | hz
    · have hall (a : α) (ha : a < y) : a < x := by
        rcases hp' a ha with rfl | h
        · exact (hz.2.1 ha.le).elim
        · exact h
      exact upper_slave_certificate hne (fun h => hyx h.le) hz.1
        (fun h => hz.2.2 h.le) hall hs' hmajor
    · have hall (b : α) (hb : x < b) : y < b := by
        rcases hs' b hb with rfl | h
        · exact (hz.2.2 hb.le).elim
        · exact h
      exact lower_slave_certificate hne (fun h => hyx h.le) hz.1
        (fun h => hz.2.2 h.le) hp' hall hmajor
  · have hrev := no_slave_bound (x := x) (y := y) (fun h => hyx h.le)
      (fun a ha => (hp a ha).resolve_left (fun h => hex ⟨a, h⟩))
      (fun b hb => (hs b hb).resolve_left (fun h => hex ⟨b, h⟩))
    have hsplit := split_count hne
    rw [min_eq_right hmajor] at hlow
    omega

private theorem comm_count (p q : α × α) :
    numExt α [p, q] = numExt α [q, p] := by
  unfold numExt
  exact Nat.card_congr (Equiv.subtypeEquivRight (by intro σ; simp [and_comm]))

theorem close : H1 := by
  intro α _ _ hl h
  rcases h with ⟨x, y, hxy, hyx, hm, hslave⟩ | ⟨x, y, z, hxy, hyz, hp, hq, hj⟩
  · exact low_slave_certificate hxy hyx hm (hl x y (fun he => hxy he.le)) hslave
  · rcases le_total (numExt α [(z, y)]) (numExt α [(y, x)]) with hm | hm
    · exact ⟨x, y, y, z, hxy, hyz, hp, hm, by simpa only [max_eq_left hm] using hj⟩
    · rw [max_eq_right hm, comm_count] at hj
      exact ⟨y, z, x, y, hyz, hxy, hq, hm, hj⟩

end OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_gold_partition_conjecture_R1_H2_R1.H1 :=
  OMA.P_wp_gold_partition_conjecture_R1_H2_R1_H1.close
