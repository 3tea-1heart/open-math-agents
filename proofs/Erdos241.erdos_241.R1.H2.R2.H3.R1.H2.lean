import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset Filter OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

private def Distinct3 (A : Finset ℕ) : Prop :=
  ∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v

private def grid (A : Finset ℕ) (q j k : ℕ) : ℕ :=
  (A.filter fun a => q * a ≤ j * k ^ 3).card

private lemma reverse_sum (m : ℕ) (u : Multiset ℕ) (hu : ∀ x ∈ u, x ≤ m) :
    (u.map (fun x => m - x)).sum + u.sum = u.card * m := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    have hx := hu x (by simp)
    have ht := ih (fun y hy => hu y (by simp [hy]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

private lemma reverse_unique (m : ℕ) (A : Finset ℕ) (ha : ∀ x ∈ A, x ≤ m)
    (hd : Distinct3 A) : Distinct3 (A.image (fun x => m - x)) := by
  let f := fun x : ℕ => m - x
  intro u v hu hv fu fv h
  have back (y : ℕ) (hy : y ∈ A.image f) : f y ∈ A ∧ y ≤ m := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxx : f (f x) = x := by have := ha x hx; unfold f; omega
    exact ⟨hxx.symm ▸ hx, Nat.sub_le _ _⟩
  have lift (w : Multiset ℕ) (hw : ∀ x ∈ w, x ∈ A.image f) :
      (∀ x ∈ w.map f, x ∈ A) ∧ (w.map f).map f = w ∧
      (w.map f).sum + w.sum = w.card * m := by
    refine ⟨?_, ?_, reverse_sum m w (fun x hx => (back x (hw x hx)).2)⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact (back y (hw y hy)).1
    · rw [Multiset.map_map]
      calc
        _ = w.map id := Multiset.map_congr rfl (by
          intro x hx
          have := (back x (hw x hx)).2
          change m - (m - x) = x
          omega)
        _ = w := Multiset.map_id _
  obtain ⟨au, bu, su⟩ := lift u fu
  obtain ⟨av, bv, sv⟩ := lift v fv
  rw [hu, h] at su
  rw [hv] at sv
  have he := hd _ _ (by simpa using hu : (u.map f).card = 3)
    (by simpa using hv : (v.map f).card = 3) au av (by omega)
  exact bu.symm.trans ((congrArg (Multiset.map f) he).trans bv)

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1.H2 := by
  intro k q hk hq hgrid A N hN ha hcard hd
  have cap (B : Finset ℕ) (hb : B ⊆ Icc 1 (k^3)) (hc : B.card = k)
      (hd' : Distinct3 B) (t : ℕ) (ht : t ≤ k^3) :
      q * k^2 * (B.filter fun x => x ≤ t).card ≤ q * t + 2*k^3 := by
    rcases ht.eq_or_lt with rfl | ht'
    · have hh := (card_filter_le B (fun x => x ≤ k^3)).trans hc.le
      exact (Nat.mul_le_mul_left (q*k^2) hh).trans (by nlinarith)
    let j := q*t / k^3 + 1
    have hpos : 0 < k^3 := by positivity
    have hj : j ≤ q := (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_lt_mul_of_pos_left ht' hq)
    have hjt : q*t ≤ j*k^3 := by
      unfold j
      rw [Nat.succ_mul, Nat.mul_comm (q*t / k^3)]
      have := Nat.mod_add_div (q*t) (k^3)
      have := Nat.mod_lt (q*t) hpos
      omega
    have hf : (B.filter fun x => x ≤ t).card ≤ grid B q j k := by
      apply card_le_card
      intro x hx
      obtain ⟨hxb, hxt⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxb, (Nat.mul_le_mul_left q hxt).trans hjt⟩
    have he := Nat.mul_le_mul_right (k^2)
      ((Nat.mul_le_mul_left q hf).trans (hgrid B hb hc hd' j hj))
    have hu : j*k^3 ≤ q*t + k^3 := by
      unfold j
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    linarith only [he, hu]
  have has : A ⊆ Icc 1 (k^3) := ha.trans (Icc_subset_Icc le_rfl hN)
  let f := fun x : ℕ => k^3 + 1 - x
  have bounds (x : ℕ) (hx : x ∈ A) := mem_Icc.mp (has hx)
  have inj : Set.InjOn f A := by
    intro x hx y hy he
    have := bounds x hx
    have := bounds y hy
    unfold f at he
    omega
  have hs : A.image f ⊆ Icc 1 (k^3) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := bounds y hy
    apply mem_Icc.mpr
    unfold f
    omega
  have hu := reverse_unique (k^3+1) A (fun x hx => (bounds x hx).2.trans (Nat.le_succ _)) hd
  intro a b hab hb
  have hpre := cap A has hcard hd b (hb.trans hN)
  have hsuf := cap (A.image f) hs ((card_image_of_injOn inj).trans hcard) hu
    (k^3-a) (Nat.sub_le _ _)
  let S := A.filter fun x => a < x
  let T := A.filter fun x => x ≤ b
  have hsr : S.card ≤ ((A.image f).filter fun x => x ≤ k^3-a).card := by
    have hi : Set.InjOn f S := inj.mono (show S ⊆ A from filter_subset _ _)
    rw [← card_image_of_injOn hi]
    apply card_le_card
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hy, hay⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem f hy, by unfold f; omega⟩
  have he := (Nat.mul_le_mul_left (q*k^2) hsr).trans hsuf
  have hu' : S ∪ T = A := by ext x; simp [S,T]; grind
  have hi' : S ∩ T = A.filter (fun x => a < x ∧ x ≤ b) := by ext x; simp [S,T]; tauto
  have hct := card_union_add_card_inter S T
  rw [hu', hi', hcard] at hct
  change q*k^2*T.card ≤ _ at hpre
  have ha' : a ≤ k^3 := hab.trans (hb.trans hN)
  have hb' := Nat.sub_add_cancel hab
  have hk' := Nat.sub_add_cancel ha'
  linarith only [he, hpre, congrArg (fun z => q*k^2*z) hct,
    congrArg (fun z => q*z) hb', congrArg (fun z => q*z) hk']
