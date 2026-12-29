import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263230
-- Source: proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @denstu473 for the incidence model and third-point lemma; OpenResearch for the InteriorCover framework.

namespace InteriorCover

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim


private abbrev Pt := Fin 19
private abbrev Row := Pt × Pt × Pt
private def support (t : Row) : Finset Pt := {t.1, t.2.1, t.2.2}
private def actual (M : Model) (b : Fin 37) : Finset Pt :=
  univ.filter (fun p => T M b (.inl p) = true)
private def Realized (M : Model) (r : Row) : Prop := ∃ b, actual M b = support r
private def compatible (s t : Row) : Bool :=
  decide (support s = support t ∨ (support s ∩ support t).card ≤ 1)

private theorem realized_compatible {M : Model} (base : Base M) {s t : Row}
    (hs : Realized M s) (ht : Realized M t) : compatible s t = true := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := ht
  apply decide_eq_true
  by_cases eq : b = c
  · subst c
    exact Or.inl (hb.symm.trans hc)
  right
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra ne
  rcases Finset.mem_inter.mp hp with ⟨hpb, hpc⟩
  rcases Finset.mem_inter.mp hq with ⟨hqb, hqc⟩
  rw [← hb] at hpb hqb
  rw [← hc] at hpc hqc
  have he := join_eq base (fun h => ne (Sum.inl.inj h))
    (Finset.mem_filter.mp hpb).2 (Finset.mem_filter.mp hqb).2
    (Finset.mem_filter.mp hpc).2 (Finset.mem_filter.mp hqc).2
  exact eq (Sum.inl.inj (Sum.inr.inj he))

private theorem realized_of_triple {M : Model} (base : Base M) {p q r : Pt} {t : Row}
    (hh : Triple M p q r) (ht : support t = {p,q,r}) (sz : (support t).card = 3) :
    Realized M t := by
  obtain ⟨b, hp, hq, hr⟩ := hh
  refine ⟨b, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · rw [ht]
    have hit (x : Pt) (hx : T M b (.inl x) = true) : x ∈ actual M b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact Finset.insert_subset (hit p hp) (Finset.insert_subset (hit q hq)
      (Finset.singleton_subset_iff.mpr (hit r hr)))
  · change (univ.filter (fun x : Pt => T M b (.inl x) = true)).card ≤ _
    rw [base.2.2.2.2.1 b, sz]

private abbrev Edge := Fin 111

-- The two finite tables below list all disjoint heavy-support pairs, and the
-- increasing triples through each pair whose three heavy supports are disjoint.
private def edge (i : Edge) : Pt × Pt :=
  (#[(0,17),(0,18),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,5),(2,7),(2,8),(2,9),(2,10),(2,13),(2,14),(2,15),(2,16),(2,18),(3,4),(3,6),(3,8),(3,9),(3,10),(3,13),(3,14),(3,15),(3,16),(3,17),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,15),(4,16),(4,18),(5,6),(5,8),(5,9),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,18),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,17),(8,11),(8,12),(8,13),(8,14),(8,15),(8,16),(8,17),(8,18),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(12,13),(12,14),(12,15),(12,16),(12,17),(12,18),(13,15),(13,16),(13,17),(13,18),(14,15),(14,16),(14,17),(14,18),(15,17),(15,18),(16,17),(16,18),(17,18)] : Array (Pt × Pt))[i.val]?.getD (0,0)

private def candidates (i : Edge) : List Row :=
  (#[[(0,17,18)],[(0,17,18)],[(1,11,13),(1,11,14),(1,11,15),(1,11,16)],[(1,12,13),(1,12,14),(1,12,15),(1,12,16)],[(1,11,13),(1,12,13),(1,13,15),(1,13,16)],[(1,11,14),(1,12,14),(1,14,15),(1,14,16)],[(1,11,15),(1,12,15),(1,13,15),(1,14,15)],[(1,11,16),(1,12,16),(1,13,16),(1,14,16)],[(2,5,8),(2,5,9),(2,5,10),(2,5,15),(2,5,16)],[(2,7,8),(2,7,9),(2,7,10),(2,7,13),(2,7,14)],[(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)],[(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)],[(2,5,10),(2,7,10),(2,10,13),(2,10,14),(2,10,15),(2,10,16),(2,10,18)],[(2,7,13),(2,8,13),(2,9,13),(2,10,13),(2,13,15),(2,13,16),(2,13,18)],[(2,7,14),(2,8,14),(2,9,14),(2,10,14),(2,14,15),(2,14,16),(2,14,18)],[(2,5,15),(2,8,15),(2,9,15),(2,10,15),(2,13,15),(2,14,15),(2,15,18)],[(2,5,16),(2,8,16),(2,9,16),(2,10,16),(2,13,16),(2,14,16),(2,16,18)],[(2,8,18),(2,9,18),(2,10,18),(2,13,18),(2,14,18),(2,15,18),(2,16,18)],[(3,4,8),(3,4,9),(3,4,10),(3,4,15),(3,4,16)],[(3,6,8),(3,6,9),(3,6,10),(3,6,13),(3,6,14)],[(3,4,8),(3,6,8),(3,8,13),(3,8,14),(3,8,15),(3,8,16),(3,8,17)],[(3,4,9),(3,6,9),(3,9,13),(3,9,14),(3,9,15),(3,9,16),(3,9,17)],[(3,4,10),(3,6,10),(3,10,13),(3,10,14),(3,10,15),(3,10,16),(3,10,17)],[(3,6,13),(3,8,13),(3,9,13),(3,10,13),(3,13,15),(3,13,16),(3,13,17)],[(3,6,14),(3,8,14),(3,9,14),(3,10,14),(3,14,15),(3,14,16),(3,14,17)],[(3,4,15),(3,8,15),(3,9,15),(3,10,15),(3,13,15),(3,14,15),(3,15,17)],[(3,4,16),(3,8,16),(3,9,16),(3,10,16),(3,13,16),(3,14,16),(3,16,17)],[(3,8,17),(3,9,17),(3,10,17),(3,13,17),(3,14,17),(3,15,17),(3,16,17)],[(4,7,8),(4,7,9),(4,7,10),(4,7,11),(4,7,12)],[(3,4,8),(4,7,8),(4,8,11),(4,8,12),(4,8,15),(4,8,16),(4,8,18)],[(3,4,9),(4,7,9),(4,9,11),(4,9,12),(4,9,15),(4,9,16),(4,9,18)],[(3,4,10),(4,7,10),(4,10,11),(4,10,12),(4,10,15),(4,10,16),(4,10,18)],[(4,7,11),(4,8,11),(4,9,11),(4,10,11),(4,11,15),(4,11,16),(4,11,18)],[(4,7,12),(4,8,12),(4,9,12),(4,10,12),(4,12,15),(4,12,16),(4,12,18)],[(3,4,15),(4,8,15),(4,9,15),(4,10,15),(4,11,15),(4,12,15),(4,15,18)],[(3,4,16),(4,8,16),(4,9,16),(4,10,16),(4,11,16),(4,12,16),(4,16,18)],[(4,8,18),(4,9,18),(4,10,18),(4,11,18),(4,12,18),(4,15,18),(4,16,18)],[(5,6,8),(5,6,9),(5,6,10),(5,6,11),(5,6,12)],[(2,5,8),(5,6,8),(5,8,11),(5,8,12),(5,8,15),(5,8,16),(5,8,17)],[(2,5,9),(5,6,9),(5,9,11),(5,9,12),(5,9,15),(5,9,16),(5,9,17)],[(2,5,10),(5,6,10),(5,10,11),(5,10,12),(5,10,15),(5,10,16),(5,10,17)],[(5,6,11),(5,8,11),(5,9,11),(5,10,11),(5,11,15),(5,11,16),(5,11,17)],[(5,6,12),(5,8,12),(5,9,12),(5,10,12),(5,12,15),(5,12,16),(5,12,17)],[(2,5,15),(5,8,15),(5,9,15),(5,10,15),(5,11,15),(5,12,15),(5,15,17)],[(2,5,16),(5,8,16),(5,9,16),(5,10,16),(5,11,16),(5,12,16),(5,16,17)],[(5,8,17),(5,9,17),(5,10,17),(5,11,17),(5,12,17),(5,15,17),(5,16,17)],[(3,6,8),(5,6,8),(6,8,11),(6,8,12),(6,8,13),(6,8,14),(6,8,18)],[(3,6,9),(5,6,9),(6,9,11),(6,9,12),(6,9,13),(6,9,14),(6,9,18)],[(3,6,10),(5,6,10),(6,10,11),(6,10,12),(6,10,13),(6,10,14),(6,10,18)],[(5,6,11),(6,8,11),(6,9,11),(6,10,11),(6,11,13),(6,11,14),(6,11,18)],[(5,6,12),(6,8,12),(6,9,12),(6,10,12),(6,12,13),(6,12,14),(6,12,18)],[(3,6,13),(6,8,13),(6,9,13),(6,10,13),(6,11,13),(6,12,13),(6,13,18)],[(3,6,14),(6,8,14),(6,9,14),(6,10,14),(6,11,14),(6,12,14),(6,14,18)],[(6,8,18),(6,9,18),(6,10,18),(6,11,18),(6,12,18),(6,13,18),(6,14,18)],[(2,7,8),(4,7,8),(7,8,11),(7,8,12),(7,8,13),(7,8,14),(7,8,17)],[(2,7,9),(4,7,9),(7,9,11),(7,9,12),(7,9,13),(7,9,14),(7,9,17)],[(2,7,10),(4,7,10),(7,10,11),(7,10,12),(7,10,13),(7,10,14),(7,10,17)],[(4,7,11),(7,8,11),(7,9,11),(7,10,11),(7,11,13),(7,11,14),(7,11,17)],[(4,7,12),(7,8,12),(7,9,12),(7,10,12),(7,12,13),(7,12,14),(7,12,17)],[(2,7,13),(7,8,13),(7,9,13),(7,10,13),(7,11,13),(7,12,13),(7,13,17)],[(2,7,14),(7,8,14),(7,9,14),(7,10,14),(7,11,14),(7,12,14),(7,14,17)],[(7,8,17),(7,9,17),(7,10,17),(7,11,17),(7,12,17),(7,13,17),(7,14,17)],[(4,8,11),(5,8,11),(6,8,11),(7,8,11),(8,11,13),(8,11,14),(8,11,15),(8,11,16),(8,11,17),(8,11,18)],[(4,8,12),(5,8,12),(6,8,12),(7,8,12),(8,12,13),(8,12,14),(8,12,15),(8,12,16),(8,12,17),(8,12,18)],[(2,8,13),(3,8,13),(6,8,13),(7,8,13),(8,11,13),(8,12,13),(8,13,15),(8,13,16),(8,13,17),(8,13,18)],[(2,8,14),(3,8,14),(6,8,14),(7,8,14),(8,11,14),(8,12,14),(8,14,15),(8,14,16),(8,14,17),(8,14,18)],[(2,8,15),(3,8,15),(4,8,15),(5,8,15),(8,11,15),(8,12,15),(8,13,15),(8,14,15),(8,15,17),(8,15,18)],[(2,8,16),(3,8,16),(4,8,16),(5,8,16),(8,11,16),(8,12,16),(8,13,16),(8,14,16),(8,16,17),(8,16,18)],[(3,8,17),(5,8,17),(7,8,17),(8,11,17),(8,12,17),(8,13,17),(8,14,17),(8,15,17),(8,16,17),(8,17,18)],[(2,8,18),(4,8,18),(6,8,18),(8,11,18),(8,12,18),(8,13,18),(8,14,18),(8,15,18),(8,16,18),(8,17,18)],[(4,9,11),(5,9,11),(6,9,11),(7,9,11),(9,11,13),(9,11,14),(9,11,15),(9,11,16),(9,11,17),(9,11,18)],[(4,9,12),(5,9,12),(6,9,12),(7,9,12),(9,12,13),(9,12,14),(9,12,15),(9,12,16),(9,12,17),(9,12,18)],[(2,9,13),(3,9,13),(6,9,13),(7,9,13),(9,11,13),(9,12,13),(9,13,15),(9,13,16),(9,13,17),(9,13,18)],[(2,9,14),(3,9,14),(6,9,14),(7,9,14),(9,11,14),(9,12,14),(9,14,15),(9,14,16),(9,14,17),(9,14,18)],[(2,9,15),(3,9,15),(4,9,15),(5,9,15),(9,11,15),(9,12,15),(9,13,15),(9,14,15),(9,15,17),(9,15,18)],[(2,9,16),(3,9,16),(4,9,16),(5,9,16),(9,11,16),(9,12,16),(9,13,16),(9,14,16),(9,16,17),(9,16,18)],[(3,9,17),(5,9,17),(7,9,17),(9,11,17),(9,12,17),(9,13,17),(9,14,17),(9,15,17),(9,16,17),(9,17,18)],[(2,9,18),(4,9,18),(6,9,18),(9,11,18),(9,12,18),(9,13,18),(9,14,18),(9,15,18),(9,16,18),(9,17,18)],[(4,10,11),(5,10,11),(6,10,11),(7,10,11),(10,11,13),(10,11,14),(10,11,15),(10,11,16),(10,11,17),(10,11,18)],[(4,10,12),(5,10,12),(6,10,12),(7,10,12),(10,12,13),(10,12,14),(10,12,15),(10,12,16),(10,12,17),(10,12,18)],[(2,10,13),(3,10,13),(6,10,13),(7,10,13),(10,11,13),(10,12,13),(10,13,15),(10,13,16),(10,13,17),(10,13,18)],[(2,10,14),(3,10,14),(6,10,14),(7,10,14),(10,11,14),(10,12,14),(10,14,15),(10,14,16),(10,14,17),(10,14,18)],[(2,10,15),(3,10,15),(4,10,15),(5,10,15),(10,11,15),(10,12,15),(10,13,15),(10,14,15),(10,15,17),(10,15,18)],[(2,10,16),(3,10,16),(4,10,16),(5,10,16),(10,11,16),(10,12,16),(10,13,16),(10,14,16),(10,16,17),(10,16,18)],[(3,10,17),(5,10,17),(7,10,17),(10,11,17),(10,12,17),(10,13,17),(10,14,17),(10,15,17),(10,16,17),(10,17,18)],[(2,10,18),(4,10,18),(6,10,18),(10,11,18),(10,12,18),(10,13,18),(10,14,18),(10,15,18),(10,16,18),(10,17,18)],[(1,11,13),(6,11,13),(7,11,13),(8,11,13),(9,11,13),(10,11,13),(11,13,15),(11,13,16),(11,13,17),(11,13,18)],[(1,11,14),(6,11,14),(7,11,14),(8,11,14),(9,11,14),(10,11,14),(11,14,15),(11,14,16),(11,14,17),(11,14,18)],[(1,11,15),(4,11,15),(5,11,15),(8,11,15),(9,11,15),(10,11,15),(11,13,15),(11,14,15),(11,15,17),(11,15,18)],[(1,11,16),(4,11,16),(5,11,16),(8,11,16),(9,11,16),(10,11,16),(11,13,16),(11,14,16),(11,16,17),(11,16,18)],[(5,11,17),(7,11,17),(8,11,17),(9,11,17),(10,11,17),(11,13,17),(11,14,17),(11,15,17),(11,16,17),(11,17,18)],[(4,11,18),(6,11,18),(8,11,18),(9,11,18),(10,11,18),(11,13,18),(11,14,18),(11,15,18),(11,16,18),(11,17,18)],[(1,12,13),(6,12,13),(7,12,13),(8,12,13),(9,12,13),(10,12,13),(12,13,15),(12,13,16),(12,13,17),(12,13,18)],[(1,12,14),(6,12,14),(7,12,14),(8,12,14),(9,12,14),(10,12,14),(12,14,15),(12,14,16),(12,14,17),(12,14,18)],[(1,12,15),(4,12,15),(5,12,15),(8,12,15),(9,12,15),(10,12,15),(12,13,15),(12,14,15),(12,15,17),(12,15,18)],[(1,12,16),(4,12,16),(5,12,16),(8,12,16),(9,12,16),(10,12,16),(12,13,16),(12,14,16),(12,16,17),(12,16,18)],[(5,12,17),(7,12,17),(8,12,17),(9,12,17),(10,12,17),(12,13,17),(12,14,17),(12,15,17),(12,16,17),(12,17,18)],[(4,12,18),(6,12,18),(8,12,18),(9,12,18),(10,12,18),(12,13,18),(12,14,18),(12,15,18),(12,16,18),(12,17,18)],[(1,13,15),(2,13,15),(3,13,15),(8,13,15),(9,13,15),(10,13,15),(11,13,15),(12,13,15),(13,15,17),(13,15,18)],[(1,13,16),(2,13,16),(3,13,16),(8,13,16),(9,13,16),(10,13,16),(11,13,16),(12,13,16),(13,16,17),(13,16,18)],[(3,13,17),(7,13,17),(8,13,17),(9,13,17),(10,13,17),(11,13,17),(12,13,17),(13,15,17),(13,16,17),(13,17,18)],[(2,13,18),(6,13,18),(8,13,18),(9,13,18),(10,13,18),(11,13,18),(12,13,18),(13,15,18),(13,16,18),(13,17,18)],[(1,14,15),(2,14,15),(3,14,15),(8,14,15),(9,14,15),(10,14,15),(11,14,15),(12,14,15),(14,15,17),(14,15,18)],[(1,14,16),(2,14,16),(3,14,16),(8,14,16),(9,14,16),(10,14,16),(11,14,16),(12,14,16),(14,16,17),(14,16,18)],[(3,14,17),(7,14,17),(8,14,17),(9,14,17),(10,14,17),(11,14,17),(12,14,17),(14,15,17),(14,16,17),(14,17,18)],[(2,14,18),(6,14,18),(8,14,18),(9,14,18),(10,14,18),(11,14,18),(12,14,18),(14,15,18),(14,16,18),(14,17,18)],[(3,15,17),(5,15,17),(8,15,17),(9,15,17),(10,15,17),(11,15,17),(12,15,17),(13,15,17),(14,15,17),(15,17,18)],[(2,15,18),(4,15,18),(8,15,18),(9,15,18),(10,15,18),(11,15,18),(12,15,18),(13,15,18),(14,15,18),(15,17,18)],[(3,16,17),(5,16,17),(8,16,17),(9,16,17),(10,16,17),(11,16,17),(12,16,17),(13,16,17),(14,16,17),(16,17,18)],[(2,16,18),(4,16,18),(8,16,18),(9,16,18),(10,16,18),(11,16,18),(12,16,18),(13,16,18),(14,16,18),(16,17,18)],[(0,17,18),(8,17,18),(9,17,18),(10,17,18),(11,17,18),(12,17,18),(13,17,18),(14,17,18),(15,17,18),(16,17,18)]] : Array (List Row))[i.val]?.getD []


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem covers_correct : ∀ i : Edge, let p := (edge i).1; let q := (edge i).2
    p ≠ q ∧ Disjoint (D p) (D q) ∧ ∀ r : Pt, r ≠ p → r ≠ q →
    Disjoint (D r) (D p) → Disjoint (D r) (D q) →
    (candidates i).any (fun t => decide (support t = {p,q,r} ∧ (support t).card = 3)) = true := by
  decide +kernel

private theorem realized_cover {M : Model} (base : Base M) (i : Edge) :
    ∃ t ∈ candidates i, Realized M t := by
  obtain ⟨hpq, hd, rest⟩ := covers_correct i
  obtain ⟨r, hrp, hrq, hrd, hre, tr⟩ := third_point base hpq hd
  obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp (rest r hrp hrq hrd hre)
  obtain ⟨he, sz⟩ := of_decide_eq_true heq
  exact ⟨t, ht, realized_of_triple base tr he sz⟩

private abbrev Node := Edge × Array Nat

-- Zero is an invalid branch. Each positive node selects a mandatory pair.
-- For each third point, a branch either conflicts with a previous row or
-- continues at the corresponding child. Fuel makes termination unconditional.
private def closed (nodes : Array Node) : Nat → Nat → List Row → Bool
  | 0, _, _ => false
  | n+1, k, fixed =>
      if k = 0 then false else
      let nd := nodes[k]?.getD (0, #[])
      (candidates nd.1).zipIdx.all fun (t,j) =>
        !(fixed.all (compatible t)) || closed nodes n (nd.2[j]?.getD 0) (t :: fixed)

private theorem closed_sound {M : Model} (base : Base M) (tab : Array Node)
    (n k : Nat) (fixed : List Row) (hf : ∀ s ∈ fixed, Realized M s)
    (cert : closed tab n k fixed = true) : False := by
  induction n generalizing k fixed with
  | zero => simp [closed] at cert
  | succ n ih =>
    by_cases hz : k = 0
    · simp [closed, hz] at cert
    let nd := tab[k]?.getD (0, #[])
    obtain ⟨t, ht, real⟩ := realized_cover base nd.1
    have hzipped : ∃ j, (t,j) ∈ (candidates nd.1).zipIdx := by
      have hh : t ∈ (candidates nd.1).zipIdx.map Prod.fst := by simpa using ht
      rcases List.mem_map.mp hh with ⟨⟨s,j⟩, hs, rfl⟩
      exact ⟨j, hs⟩
    obtain ⟨j, hj⟩ := hzipped
    have ok : fixed.all (compatible t) = true :=
      List.all_eq_true.mpr (fun s hs => realized_compatible base real (hf s hs))
    rw [closed, if_neg hz] at cert
    have step := List.all_eq_true.mp cert (t,j) hj
    apply ih (nd.2[j]?.getD 0) (t :: fixed)
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | tail
      · exact real
      · exact hf s tail
    · simpa [ok] using step

private theorem splitRows {M : Model} (base : Base M) (i : Edge) (fixed : List Row)
    (hf : ∀ s ∈ fixed, Realized M s)
    (kill : ∀ t ∈ candidates i, fixed.all (compatible t) = true →
      (∀ s ∈ t :: fixed, Realized M s) → False) : False := by
  obtain ⟨t, ht, h⟩ := realized_cover base i
  apply kill t ht (List.all_eq_true.mpr (fun z hz => realized_compatible base h (hf z hz)))
  intro z hz
  rcases List.mem_cons.mp hz with rfl | tail
  · exact h
  · exact hf z tail


private def pinsc15 : List Row := [(0,17,18),(1,11,13),(1,12,15),(1,14,16),(2,5,15),(2,7,13),(5,6,11),(4,7,11),(3,6,13),(3,4,15)]

private def fc15_3 : List Row := (2,8,14) :: pinsc15

private def tabc15_3 : Array Node :=
  #[(0,#[]),(11,#[0,0,0,0,0,2,32]),(12,#[0,0,0,0,0,0,3]),(20,#[0,0,0,0,0,4,24]),(21,#[0,0,0,5,0,0,17]),(22,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7,0,0,12]),(30,#[0,0,0,0,0,0,8]),(31,#[0,0,0,0,0,9]),(38,#[0,0,0,0,0,0,10]),(39,#[0,0,0,11]),(40,#[]),(30,#[0,0,0,13]),(31,#[0,0,0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(38,#[0,0,0,16]),(40,#[]),(22,#[0,0,0,18]),(39,#[0,0,0,19]),(30,#[0,0,0,0,0,0,20]),(29,#[0,0,0,21]),(31,#[0,0,0,0,0,22]),(38,#[0,0,0,0,0,0,23]),(40,#[]),(21,#[0,0,0,25]),(22,#[0,0,0,0,0,26]),(31,#[0,0,0,27]),(30,#[0,0,0,0,0,0,28]),(29,#[0,0,0,0,0,29]),(38,#[0,0,0,30]),(39,#[0,0,0,0,0,0,31]),(40,#[]),(12,#[0,0,0,0,0,33]),(20,#[0,0,0,0,0,34,54]),(21,#[0,0,0,35,0,0,42]),(22,#[0,0,0,0,0,0,36]),(40,#[0,0,0,37]),(31,#[0,0,0,0,0,0,38]),(29,#[0,0,0,39]),(30,#[0,0,0,0,0,40]),(38,#[0,0,0,0,0,0,41]),(39,#[]),(22,#[0,0,0,43]),(29,#[0,0,0,44,0,0,49]),(30,#[0,0,0,0,0,45]),(31,#[0,0,0,0,0,0,46]),(38,#[0,0,0,0,0,0,47]),(39,#[0,0,0,48]),(40,#[]),(31,#[0,0,0,50]),(30,#[0,0,0,0,0,51]),(39,#[0,0,0,52]),(38,#[0,0,0,0,0,0,53]),(40,#[]),(22,#[0,0,0,55]),(21,#[0,0,0,0,0,56]),(30,#[0,0,0,57]),(31,#[0,0,0,0,0,0,58]),(29,#[0,0,0,0,0,59]),(38,#[0,0,0,60]),(39,#[0,0,0,0,0,0,61]),(40,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc15_3 : closed tabc15_3 12 1 fc15_3 = true := by decide +kernel

private theorem kc15_3 {M : Model} (base : Base M) (hf : ∀ s ∈ fc15_3, Realized M s) : False :=
  closed_sound base tabc15_3 12 1 fc15_3 hf vc15_3

private def fc15_5 : List Row := (2,8,16) :: pinsc15

private def tabc15_5 : Array Node :=
  #[(0,#[]),(11,#[0,0,0,2,0,0,32]),(12,#[0,0,0,0,0,0,3]),(20,#[0,0,0,4,0,0,24]),(21,#[0,0,0,0,0,5,17]),(22,#[0,0,0,0,0,0,6]),(29,#[0,0,0,7,0,0,12]),(30,#[0,0,0,0,0,0,8]),(31,#[0,0,0,0,0,9]),(38,#[0,0,0,0,0,0,10]),(39,#[0,0,0,11]),(40,#[]),(30,#[0,0,0,13]),(31,#[0,0,0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(38,#[0,0,0,16]),(40,#[]),(22,#[0,0,0,0,0,18]),(31,#[0,0,0,19]),(29,#[0,0,0,0,0,0,20]),(30,#[0,0,0,0,0,21]),(39,#[0,0,0,22]),(38,#[0,0,0,0,0,0,23]),(40,#[]),(21,#[0,0,0,0,0,25]),(22,#[0,0,0,26]),(38,#[0,0,0,27]),(29,#[0,0,0,0,0,0,28]),(30,#[0,0,0,29]),(31,#[0,0,0,0,0,30]),(39,#[0,0,0,0,0,0,31]),(40,#[]),(12,#[0,0,0,33]),(20,#[0,0,0,34,0,0,54]),(21,#[0,0,0,0,0,35,42]),(22,#[0,0,0,0,0,0,36]),(30,#[0,0,0,37]),(29,#[0,0,0,0,0,0,38]),(31,#[0,0,0,0,0,39]),(39,#[0,0,0,0,0,0,40]),(38,#[0,0,0,41]),(40,#[]),(22,#[0,0,0,0,0,43]),(29,#[0,0,0,44,0,0,49]),(30,#[0,0,0,0,0,45]),(31,#[0,0,0,0,0,0,46]),(38,#[0,0,0,0,0,0,47]),(39,#[0,0,0,48]),(40,#[]),(31,#[0,0,0,50]),(30,#[0,0,0,0,0,51]),(39,#[0,0,0,52]),(38,#[0,0,0,0,0,0,53]),(40,#[]),(22,#[0,0,0,0,0,55]),(21,#[0,0,0,56]),(38,#[0,0,0,57]),(29,#[0,0,0,0,0,0,58]),(31,#[0,0,0,59]),(30,#[0,0,0,0,0,60]),(39,#[0,0,0,0,0,0,61]),(40,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc15_5 : closed tabc15_5 12 1 fc15_5 = true := by decide +kernel

private theorem kc15_5 {M : Model} (base : Base M) (hf : ∀ s ∈ fc15_5, Realized M s) : False :=
  closed_sound base tabc15_5 12 1 fc15_5 hf vc15_5

private def fc15_6 : List Row := (2,8,18) :: pinsc15

private def tabc15_6 : Array Node :=
  #[(0,#[]),(11,#[0,0,0,2,0,27]),(12,#[0,0,0,0,0,3]),(21,#[0,0,0,0,0,4,19]),(20,#[0,0,0,5,0,0,12]),(22,#[0,0,0,0,0,0,6]),(40,#[0,0,0,7]),(31,#[0,0,0,0,0,0,8]),(30,#[0,0,0,9]),(29,#[0,0,0,0,0,10]),(38,#[0,0,0,0,0,0,11]),(39,#[]),(22,#[0,0,0,13]),(29,#[0,0,0,14,0,16]),(30,#[0,0,0,0,0,0,15]),(31,#[]),(38,#[0,0,0,17]),(39,#[0,0,0,0,0,0,18]),(40,#[]),(22,#[0,0,0,20]),(20,#[0,0,0,0,0,21]),(29,#[0,0,0,22]),(31,#[0,0,0,0,0,0,23]),(30,#[0,0,0,0,0,24]),(38,#[0,0,0,0,0,0,25]),(39,#[0,0,0,26]),(40,#[]),(12,#[0,0,0,28]),(21,#[0,0,0,29,0,0,44]),(20,#[0,0,0,0,0,30,37]),(22,#[0,0,0,0,0,0,31]),(29,#[0,0,0,32]),(30,#[0,0,0,0,0,0,33]),(31,#[0,0,0,0,0,34]),(38,#[0,0,0,0,0,0,35]),(39,#[0,0,0,36]),(40,#[]),(22,#[0,0,0,0,0,38]),(29,#[0,0,0,39,0,41]),(30,#[0,0,0,0,0,0,40]),(31,#[]),(38,#[0,0,0,42]),(39,#[0,0,0,0,0,0,43]),(40,#[]),(22,#[0,0,0,0,0,45]),(20,#[0,0,0,46]),(39,#[0,0,0,47]),(30,#[0,0,0,0,0,0,48]),(31,#[0,0,0,49]),(29,#[0,0,0,0,0,50]),(38,#[0,0,0,0,0,0,51]),(40,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc15_6 : closed tabc15_6 12 1 fc15_6 = true := by decide +kernel

private theorem kc15_6 {M : Model} (base : Base M) (hf : ∀ s ∈ fc15_6, Realized M s) : False :=
  closed_sound base tabc15_6 12 1 fc15_6 hf vc15_6

private theorem kc15 {M : Model} (base : Base M) (hf : ∀ s ∈ pinsc15, Realized M s) : False := by
  apply splitRows base 10 pinsc15 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : pinsc15.all (compatible (2,5,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pinsc15.all (compatible (2,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pinsc15.all (compatible (2,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc15_3 base hreal
  · have hbad : pinsc15.all (compatible (2,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc15_5 base hreal
  · exact kc15_6 base hreal


private def pinsc16 : List Row := [(0,17,18),(1,11,13),(1,12,15),(1,14,16),(2,5,15),(2,7,13),(5,6,11),(4,7,11),(3,6,13),(3,4,16)]

private def fc16_3 : List Row := (2,8,14) :: pinsc16

private def fc16_3_5 : List Row := (2,9,16) :: fc16_3

private def tabc16_3_5 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,0,2]),(20,#[0,0,0,0,3,0,38]),(21,#[0,0,0,4,0,0,26]),(22,#[0,0,0,0,0,0,5]),(29,#[0,0,0,6,0,0,16]),(31,#[0,0,0,0,7]),(30,#[0,0,0,0,0,0,8]),(46,#[0,0,0,0,0,0,9]),(47,#[0,0,0,10]),(39,#[0,0,0,0,0,0,11]),(38,#[0,0,0,0,0,12]),(40,#[0,0,0,13]),(48,#[0,0,0,0,0,14]),(54,#[0,0,0,0,0,0,15]),(55,#[]),(46,#[0,0,0,17]),(47,#[0,0,0,0,0,0,18]),(48,#[0,0,0,0,0,19]),(54,#[0,0,0,0,0,0,20]),(38,#[0,0,0,0,0,21]),(40,#[0,0,0,22]),(31,#[0,0,0,0,23]),(30,#[0,0,0,24]),(39,#[0,0,0,0,0,0,25]),(55,#[]),(22,#[0,0,0,27]),(39,#[0,0,0,28]),(48,#[0,0,0,29]),(31,#[0,0,0,0,30]),(30,#[0,0,0,0,0,0,31]),(29,#[0,0,0,32]),(46,#[0,0,0,0,0,0,33]),(47,#[0,0,0,0,0,34]),(54,#[0,0,0,0,0,0,35]),(38,#[0,0,0,0,0,36]),(40,#[0,0,0,0,0,0,37]),(55,#[]),(54,#[0,0,0,39]),(38,#[0,0,0,0,0,40]),(46,#[0,0,0,0,0,0,41]),(29,#[0,0,0,0,42]),(31,#[0,0,0,43]),(30,#[0,0,0,0,0,0,44]),(40,#[0,0,0,0,0,0,45]),(39,#[0,0,0,46]),(47,#[0,0,0,0,0,47]),(21,#[0,0,0,0,48]),(22,#[0,0,0,49]),(48,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_3_5 : closed tabc16_3_5 16 1 fc16_3_5 = true := by decide +kernel

private theorem kc16_3_5 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_3_5, Realized M s) : False :=
  closed_sound base tabc16_3_5 16 1 fc16_3_5 hf vc16_3_5

private def fc16_3_6 : List Row := (2,9,18) :: fc16_3

private def tabc16_3_6 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,2]),(20,#[0,0,0,0,3,0,38]),(21,#[0,0,0,4,0,0,16]),(22,#[0,0,0,0,0,0,5]),(40,#[0,0,0,6]),(47,#[0,0,0,7]),(30,#[0,0,0,0,8]),(31,#[0,0,0,0,0,0,9]),(29,#[0,0,0,10]),(46,#[0,0,0,0,0,0,11]),(48,#[0,0,0,0,0,12]),(54,#[0,0,0,0,0,0,13]),(38,#[0,0,0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(55,#[]),(22,#[0,0,0,17]),(29,#[0,0,0,18,0,0,28]),(30,#[0,0,0,0,19]),(31,#[0,0,0,0,0,0,20]),(46,#[0,0,0,0,0,0,21]),(48,#[0,0,0,22]),(40,#[0,0,0,0,0,0,23]),(38,#[0,0,0,0,0,24]),(39,#[0,0,0,25]),(47,#[0,0,0,0,0,26]),(54,#[0,0,0,0,0,0,27]),(55,#[]),(46,#[0,0,0,29]),(47,#[0,0,0,0,0,30]),(48,#[0,0,0,0,0,0,31]),(54,#[0,0,0,0,0,0,32]),(38,#[0,0,0,0,0,33]),(39,#[0,0,0,34]),(30,#[0,0,0,0,35]),(31,#[0,0,0,36]),(40,#[0,0,0,0,0,0,37]),(55,#[]),(54,#[0,0,0,39]),(38,#[0,0,0,0,0,40]),(46,#[0,0,0,0,0,0,41]),(29,#[0,0,0,0,42]),(30,#[0,0,0,43]),(31,#[0,0,0,0,0,0,44]),(39,#[0,0,0,0,0,0,45]),(40,#[0,0,0,46]),(47,#[0,0,0,0,0,47]),(21,#[0,0,0,0,48]),(22,#[0,0,0,49]),(48,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_3_6 : closed tabc16_3_6 16 1 fc16_3_6 = true := by decide +kernel

private theorem kc16_3_6 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_3_6, Realized M s) : False :=
  closed_sound base tabc16_3_6 16 1 fc16_3_6 hf vc16_3_6

private theorem kc16_3 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_3, Realized M s) : False := by
  apply splitRows base 11 fc16_3 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : fc16_3.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_3.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_3.all (compatible (2,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_3.all (compatible (2,9,14)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_3.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_3_5 base hreal
  · exact kc16_3_6 base hreal

private def fc16_5 : List Row := (2,8,16) :: pinsc16

private def fc16_5_3 : List Row := (2,9,14) :: fc16_5

private def tabc16_5_3 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,0,2]),(21,#[0,0,0,0,3,0,34]),(20,#[0,0,0,4,0,0,25]),(22,#[0,0,0,0,0,0,5]),(30,#[0,0,0,6,0,0,15]),(31,#[0,0,0,0,7]),(29,#[0,0,0,0,0,0,8]),(46,#[0,0,0,9]),(38,#[0,0,0,0,0,0,10]),(39,#[0,0,0,0,0,11]),(40,#[0,0,0,12]),(47,#[0,0,0,0,0,0,13]),(48,#[0,0,0,0,0,14]),(54,#[]),(47,#[0,0,0,16]),(46,#[0,0,0,0,0,0,17]),(48,#[0,0,0,0,0,18]),(55,#[0,0,0,0,0,0,19]),(39,#[0,0,0,0,0,20]),(40,#[0,0,0,21]),(31,#[0,0,0,0,22]),(29,#[0,0,0,23]),(38,#[0,0,0,0,0,0,24]),(54,#[]),(22,#[0,0,0,26]),(38,#[0,0,0,27]),(48,#[0,0,0,28]),(31,#[0,0,0,0,29]),(29,#[0,0,0,0,0,0,30]),(30,#[0,0,0,31]),(46,#[0,0,0,0,0,32]),(47,#[0,0,0,0,0,0,33]),(54,#[]),(55,#[0,0,0,35]),(39,#[0,0,0,0,0,36]),(47,#[0,0,0,0,0,0,37]),(30,#[0,0,0,0,38]),(31,#[0,0,0,39]),(29,#[0,0,0,0,0,0,40]),(40,#[0,0,0,0,0,0,41]),(38,#[0,0,0,42]),(46,#[0,0,0,0,0,43]),(20,#[0,0,0,0,44]),(22,#[0,0,0,45]),(48,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_5_3 : closed tabc16_5_3 16 1 fc16_5_3 = true := by decide +kernel

private theorem kc16_5_3 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_5_3, Realized M s) : False :=
  closed_sound base tabc16_5_3 16 1 fc16_5_3 hf vc16_5_3

private def fc16_5_6 : List Row := (2,9,18) :: fc16_5

private def tabc16_5_6 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,2]),(22,#[0,0,0,0,3,0,42]),(20,#[0,0,0,4,0,0,33]),(21,#[0,0,0,0,0,0,5]),(30,#[0,0,0,6,16]),(31,#[0,0,0,0,0,0,7]),(29,#[0,0,0,0,8]),(39,#[0,0,0,0,0,9]),(47,#[0,0,0,0,0,10]),(48,#[0,0,0,11]),(40,#[0,0,0,0,0,0,12]),(38,#[0,0,0,13]),(46,#[0,0,0,0,0,0,14]),(54,#[0,0,0,0,0,0,15]),(55,#[]),(29,#[0,0,0,17,0,0,25]),(31,#[0,0,0,0,0,0,18]),(38,#[0,0,0,0,0,0,19]),(46,#[0,0,0,0,0,0,20]),(48,#[0,0,0,21]),(40,#[0,0,0,0,0,22]),(39,#[0,0,0,23]),(47,#[0,0,0,0,0,24]),(54,#[]),(31,#[0,0,0,26]),(46,#[0,0,0,27]),(38,#[0,0,0,0,0,0,28]),(40,#[0,0,0,0,0,29]),(39,#[0,0,0,30]),(47,#[0,0,0,0,0,31]),(48,#[0,0,0,0,0,0,32]),(54,#[]),(21,#[0,0,0,34]),(38,#[0,0,0,35]),(47,#[0,0,0,36]),(30,#[0,0,0,0,37]),(29,#[0,0,0,0,0,0,38]),(31,#[0,0,0,39]),(46,#[0,0,0,0,0,40]),(48,#[0,0,0,0,0,0,41]),(54,#[]),(56,#[0,0,0,43]),(40,#[0,0,0,0,0,44]),(48,#[0,0,0,0,0,0,45]),(31,#[0,0,0,0,46]),(30,#[0,0,0,47]),(29,#[0,0,0,0,0,0,48]),(39,#[0,0,0,0,0,0,49]),(38,#[0,0,0,50]),(46,#[0,0,0,0,0,51]),(20,#[0,0,0,0,52]),(21,#[0,0,0,53]),(47,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_5_6 : closed tabc16_5_6 16 1 fc16_5_6 = true := by decide +kernel

private theorem kc16_5_6 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_5_6, Realized M s) : False :=
  closed_sound base tabc16_5_6 16 1 fc16_5_6 hf vc16_5_6

private theorem kc16_5 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_5, Realized M s) : False := by
  apply splitRows base 11 fc16_5 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : fc16_5.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_5.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_5.all (compatible (2,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_5_3 base hreal
  · have hbad : fc16_5.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_5.all (compatible (2,9,16)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_5_6 base hreal

private def fc16_6 : List Row := (2,8,18) :: pinsc16

private def fc16_6_3 : List Row := (2,9,14) :: fc16_6

private def tabc16_6_3 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,0,0,2]),(21,#[0,0,0,0,3,0,44]),(20,#[0,0,0,4,0,0,16]),(22,#[0,0,0,0,0,0,5]),(40,#[0,0,0,6]),(46,#[0,0,0,7]),(29,#[0,0,0,0,8]),(31,#[0,0,0,0,0,0,9]),(30,#[0,0,0,10]),(47,#[0,0,0,0,0,0,11]),(48,#[0,0,0,0,0,12]),(54,#[0,0,0,0,0,0,13]),(38,#[0,0,0,0,0,14]),(39,#[0,0,0,0,0,0,15]),(55,#[]),(22,#[0,0,0,17]),(29,#[0,0,0,18,27]),(30,#[0,0,0,0,0,0,19]),(31,#[0,0,0,0,20]),(38,#[0,0,0,0,0,21]),(46,#[0,0,0,0,0,22]),(47,#[0,0,0,23]),(39,#[0,0,0,0,0,0,24]),(40,#[0,0,0,25]),(48,#[0,0,0,0,0,0,26]),(54,#[]),(30,#[0,0,0,28,0,0,36]),(31,#[0,0,0,0,0,0,29]),(47,#[0,0,0,0,0,0,30]),(48,#[0,0,0,31]),(40,#[0,0,0,0,0,0,32]),(39,#[0,0,0,0,0,33]),(38,#[0,0,0,34]),(46,#[0,0,0,0,0,35]),(54,#[]),(31,#[0,0,0,37]),(40,#[0,0,0,0,0,0,38]),(47,#[0,0,0,39]),(39,#[0,0,0,0,0,40]),(38,#[0,0,0,41]),(46,#[0,0,0,0,0,42]),(48,#[0,0,0,0,0,0,43]),(54,#[]),(55,#[0,0,0,45]),(39,#[0,0,0,0,0,46]),(47,#[0,0,0,0,0,0,47]),(30,#[0,0,0,0,48]),(29,#[0,0,0,49]),(31,#[0,0,0,0,0,0,50]),(38,#[0,0,0,0,0,0,51]),(40,#[0,0,0,52]),(46,#[0,0,0,0,0,53]),(20,#[0,0,0,0,54]),(22,#[0,0,0,55]),(48,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_6_3 : closed tabc16_6_3 16 1 fc16_6_3 = true := by decide +kernel

private theorem kc16_6_3 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_6_3, Realized M s) : False :=
  closed_sound base tabc16_6_3 16 1 fc16_6_3 hf vc16_6_3

private def fc16_6_5 : List Row := (2,9,16) :: fc16_6

private def tabc16_6_5 : Array Node :=
  #[(0,#[]),(12,#[0,0,0,2]),(22,#[0,0,0,0,3,0,44]),(20,#[0,0,0,4,0,0,16]),(21,#[0,0,0,0,0,0,5]),(39,#[0,0,0,6]),(46,#[0,0,0,7]),(29,#[0,0,0,0,8]),(30,#[0,0,0,0,0,0,9]),(31,#[0,0,0,10]),(47,#[0,0,0,0,0,11]),(48,#[0,0,0,0,0,0,12]),(54,#[0,0,0,0,0,0,13]),(38,#[0,0,0,0,0,14]),(40,#[0,0,0,0,0,0,15]),(55,#[]),(21,#[0,0,0,17]),(29,#[0,0,0,18,27]),(31,#[0,0,0,0,0,0,19]),(30,#[0,0,0,0,20]),(38,#[0,0,0,0,0,21]),(46,#[0,0,0,0,0,22]),(48,#[0,0,0,23]),(40,#[0,0,0,0,0,0,24]),(39,#[0,0,0,25]),(47,#[0,0,0,0,0,0,26]),(54,#[]),(30,#[0,0,0,28,0,0,36]),(31,#[0,0,0,0,0,0,29]),(39,#[0,0,0,0,0,0,30]),(47,#[0,0,0,0,0,0,31]),(48,#[0,0,0,32]),(40,#[0,0,0,0,0,33]),(38,#[0,0,0,34]),(46,#[0,0,0,0,0,35]),(54,#[]),(31,#[0,0,0,37]),(47,#[0,0,0,38]),(39,#[0,0,0,0,0,0,39]),(40,#[0,0,0,0,0,40]),(38,#[0,0,0,41]),(46,#[0,0,0,0,0,42]),(48,#[0,0,0,0,0,0,43]),(54,#[]),(56,#[0,0,0,45]),(40,#[0,0,0,0,0,46]),(48,#[0,0,0,0,0,0,47]),(31,#[0,0,0,0,48]),(29,#[0,0,0,49]),(30,#[0,0,0,0,0,0,50]),(38,#[0,0,0,0,0,0,51]),(39,#[0,0,0,52]),(46,#[0,0,0,0,0,53]),(20,#[0,0,0,0,54]),(21,#[0,0,0,55]),(47,#[])]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem vc16_6_5 : closed tabc16_6_5 16 1 fc16_6_5 = true := by decide +kernel

private theorem kc16_6_5 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_6_5, Realized M s) : False :=
  closed_sound base tabc16_6_5 16 1 fc16_6_5 hf vc16_6_5

private theorem kc16_6 {M : Model} (base : Base M) (hf : ∀ s ∈ fc16_6, Realized M s) : False := by
  apply splitRows base 11 fc16_6 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,9),(2,7,9),(2,9,13),(2,9,14),(2,9,15),(2,9,16),(2,9,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : fc16_6.all (compatible (2,5,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_6.all (compatible (2,7,9)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : fc16_6.all (compatible (2,9,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_6_3 base hreal
  · have hbad : fc16_6.all (compatible (2,9,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_6_5 base hreal
  · have hbad : fc16_6.all (compatible (2,9,18)) = false := by decide
    rw [hbad] at hok
    contradiction

private theorem kc16 {M : Model} (base : Base M) (hf : ∀ s ∈ pinsc16, Realized M s) : False := by
  apply splitRows base 10 pinsc16 hf
  intro t ht hok hreal
  change t ∈ ([(2,5,8),(2,7,8),(2,8,13),(2,8,14),(2,8,15),(2,8,16),(2,8,18)] : List Row) at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hbad : pinsc16.all (compatible (2,5,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pinsc16.all (compatible (2,7,8)) = false := by decide
    rw [hbad] at hok
    contradiction
  · have hbad : pinsc16.all (compatible (2,8,13)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_3 base hreal
  · have hbad : pinsc16.all (compatible (2,8,15)) = false := by decide
    rw [hbad] at hok
    contradiction
  · exact kc16_5 base hreal
  · exact kc16_6 base hreal


end InteriorCover

open InteriorCover in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2.H1 := by
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧ Triple M 4 7 11 ∧ Triple M 3 6 13 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)
  rintro ⟨M, base, leaf, _, ha, hb, hc, hd, he⟩
  have fix0 : Triple M 0 17 18 := ⟨0, (base.2.2.2.2.2.2.2.2.2.2.1 0).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.1 17).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.1 18).trans (by decide)⟩
  have fix1 : Triple M 1 11 13 := ⟨1, (base.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.1 11).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.1 13).trans (by decide)⟩
  have fix2 : Triple M 1 12 15 := ⟨2, (base.2.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.1 12).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.1 15).trans (by decide)⟩
  have fix3 : Triple M 1 14 16 := ⟨3, (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 14).trans (by decide), (base.2.2.2.2.2.2.2.2.2.2.2.2.2.1 16).trans (by decide)⟩
  have fix4 : Triple M 2 5 15 := ⟨4, (leaf.1 2).trans (by decide), (leaf.1 5).trans (by decide), (leaf.1 15).trans (by decide)⟩
  rcases he with he | he
  · apply kc15 base
    intro s hs
    simp only [pinsc15, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realized_of_triple base fix0 rfl (by decide)
    · exact realized_of_triple base fix1 rfl (by decide)
    · exact realized_of_triple base fix2 rfl (by decide)
    · exact realized_of_triple base fix3 rfl (by decide)
    · exact realized_of_triple base fix4 rfl (by decide)
    · exact realized_of_triple base ha rfl (by decide)
    · exact realized_of_triple base hb rfl (by decide)
    · exact realized_of_triple base hc rfl (by decide)
    · exact realized_of_triple base hd rfl (by decide)
    · exact realized_of_triple base he rfl (by decide)
  · apply kc16 base
    intro s hs
    simp only [pinsc16, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realized_of_triple base fix0 rfl (by decide)
    · exact realized_of_triple base fix1 rfl (by decide)
    · exact realized_of_triple base fix2 rfl (by decide)
    · exact realized_of_triple base fix3 rfl (by decide)
    · exact realized_of_triple base fix4 rfl (by decide)
    · exact realized_of_triple base ha rfl (by decide)
    · exact realized_of_triple base hb rfl (by decide)
    · exact realized_of_triple base hc rfl (by decide)
    · exact realized_of_triple base hd rfl (by decide)
    · exact realized_of_triple base he rfl (by decide)
