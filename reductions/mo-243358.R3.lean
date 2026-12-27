import OMAStatements.S_mo_243358
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
Private columns and the rectangle condition. Based on the saved array
and neighborhood pullback arguments for Qwert-ly. The two-cross test
uses the endpoint argument of @Deldor14.

A row set distinguishes a cell when its column is the unique column
private to its row within that set. One source of row sets is the
preimage of a row neighborhood along a perfect near matching through
the cell. The counting problem allows arbitrary row sets and a new host.
-/

namespace OMA.R_mo_243358_R3

open OMA.S_mo_243358

/-- Realize a three-corner-free array with disjoint axes and refine
its possibly unused labels to exactly the prescribed palette. -/
def H1 : Prop :=
  ∀ (n : ℕ) (E : Type) [Fintype E] (x y z : E → Fin n),
    n ≤ Fintype.card E → (∀ i j, x i ≠ y j) →
    (∀ i j k, z i = z j → x i = x k → y j = y k → i = j ∧ i = k) →
    ∃ G : SimpleGraph (Fin n), HasMatchingPartition G 0 ∧
      Nat.card G.edgeSet = Fintype.card E

/-- Open comparison of two finite array counts. The input forbids
equal labels on a diagonal of a full rectangle. In the output count
each distinguished cell once, even if several row sets witness it. -/
def H2 : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    ∀ (E : Type) [Fintype E] (x y z : E → Fin n),
    (∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l) →
    ∃ (A : Fin n → Fin n → Prop) (D : Fin n → Fin n → Prop),
      (∀ a b c d, A a b → A c d → a ≠ d) ∧
      let uniqueAt := fun t a b =>
        D t a ∧ A a b ∧ ∀ u, D t u → A u b → u = a
      let cells := {p : Fin n × Fin n // ∃ t, uniqueAt t p.1 p.2 ∧
        ∀ v, uniqueAt t p.1 v → v = p.2}
      n ≤ Nat.card cells ∧ Fintype.card E ≤ C * Nat.card cells

private theorem refine_labels {n : ℕ} {E Z : Type} [Fintype E] [Fintype Z]
    (z : E → Z) (small : Fintype.card Z ≤ n) (large : n ≤ Fintype.card E) :
    ∃ c : E → Fin n, Function.Surjective c ∧ ∀ i j, c i = c j → z i = z j := by
  classical
  let pick (v : Set.range z) : E := Classical.choose v.property
  have pick_eq (v : Set.range z) : z (pick v) = v.val :=
    Classical.choose_spec v.property
  let s := Finset.univ.image pick
  have hs : s.card ≤ n := by
    calc
      s.card ≤ (Finset.univ : Finset (Set.range z)).card := Finset.card_image_le
      _ = Fintype.card (Set.range z) := Finset.card_univ
      _ ≤ Fintype.card Z := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ ≤ n := small
  obtain ⟨t, sub, eq⟩ := Finset.exists_superset_card_eq hs large
  let idx : (↥t) ≃ Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans eq)
  let old (i : E) : Set.range z := ⟨z i, i, rfl⟩
  have rep (i : E) : pick (old i) ∈ t :=
    sub (Finset.mem_image.mpr ⟨old i, Finset.mem_univ _, rfl⟩)
  let f (i : E) : ↥t := if hi : i ∈ t then ⟨i, hi⟩ else ⟨pick (old i), rep i⟩
  have hf (i : E) : z (f i).val = z i := by
    by_cases hi : i ∈ t
    · simp [f, hi]
    · simpa only [f, dif_neg hi] using pick_eq (old i)
  refine ⟨fun i => idx (f i), ?_, ?_⟩
  · intro k
    obtain ⟨⟨i, hi⟩, rfl⟩ := idx.surjective k
    exact ⟨i, congrArg idx (by simp [f, hi])⟩
  · intro i j e
    have e' : f i = f j := idx.injective e
    exact (hf i).symm.trans ((congrArg (fun a : ↥t => z a.val) e').trans (hf j))

lemma realization : H1 := by
  classical
  intro n E _ x y old size disjoint rule
  obtain ⟨z, onto, finer⟩ := refine_labels old (Fintype.card_fin n).le size
  have one (i j k : E) (eq : z i = z j) := rule i j k (finer i j eq)
  let rel (a b : Fin n) := ∃ i, a = x i ∧ b = y i
  let G := SimpleGraph.fromRel rel
  have adj (i : E) : G.Adj (x i) (y i) :=
    ⟨disjoint i i, Or.inl ⟨i, rfl, rfl⟩⟩
  have forward {i j : E} (a : G.Adj (x i) (y j)) : ∃ k, x i = x k ∧ y j = y k := by
    rcases a.2 with good | ⟨k, _, eq⟩
    · exact good
    · exact (disjoint i k eq).elim
  have xx (i j : E) : ¬ G.Adj (x i) (x j) := by
    intro a
    rcases a.2 with ⟨k, _, r⟩ | ⟨k, _, r⟩
    · exact disjoint j k r
    · exact disjoint i k r
  have yy (i j : E) : ¬ G.Adj (y i) (y j) := by
    intro a
    rcases a.2 with ⟨k, r, _⟩ | ⟨k, r, _⟩
    · exact disjoint k i r.symm
    · exact disjoint k j r.symm
  let edge (i : E) : G.edgeSet := ⟨s(x i, y i), adj i⟩
  have bij : Function.Bijective edge := by
    constructor
    · intro i j eq
      have same : s(x i, y i) = s(x j, y j) := congrArg Subtype.val eq
      rcases Sym2.eq_iff.mp same with ⟨a, b⟩ | ⟨a, _⟩
      · exact (one i i j rfl a b).2
      · exact (disjoint i j a).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        change G.Adj a b at he
        rcases he.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact ⟨i, rfl⟩
        · exact ⟨i, Subtype.ext Sym2.eq_swap⟩
  let u := Equiv.ofBijective edge bij
  let col : G.EdgeLabeling (Fin n) := fun e => z (u.symm e)
  have name (i : E) : col (edge i) = z i := congrArg z (u.symm_apply_apply i)
  refine ⟨G, ⟨col, ?_, ?_⟩, (Nat.card_congr u.symm).trans Nat.card_eq_fintype_card⟩
  · intro c
    obtain ⟨i, hi⟩ := onto c
    exact ⟨edge i, (name i).trans hi⟩
  intro e f ne eq
  obtain ⟨i, rfl⟩ := bij.2 e
  obtain ⟨j, rfl⟩ := bij.2 f
  rw [name, name] at eq
  have diff : i ≠ j := fun r => ne (congrArg edge r)
  have nx : x i ≠ x j := by
    intro a
    exact diff (one i j j eq a rfl).1
  have ny : y i ≠ y j := by
    intro b
    exact diff (one i j i eq rfl b.symm).1

  have absent (i j : E) (neq : i ≠ j) (same : z i = z j) : ¬ G.Adj (x i) (y j) := by
    intro a
    obtain ⟨k, ik, jk⟩ := forward a
    exact neq (one i j k same ik jk).1
  constructor
  · intro v av bv
    rcases Sym2.mem_iff.mp av with a | a <;> rcases Sym2.mem_iff.mp bv with b | b
    · exact nx (a.symm.trans b)
    · exact disjoint i j (a.symm.trans b)
    · exact disjoint j i (b.symm.trans a)
    · exact ny (a.symm.trans b)
  · have empty : IsEmpty {p : Fin n × Fin n //
        p.1 ∈ (edge i).val ∧ p.2 ∈ (edge j).val ∧ G.Adj p.1 p.2} := by
      constructor
      rintro ⟨p, a, b, c⟩
      rcases Sym2.mem_iff.mp a with r | r <;> rcases Sym2.mem_iff.mp b with s | s <;>
        rw [r, s] at c
      · exact xx i j c
      · exact absent i j diff eq c
      · exact absent j i diff.symm eq.symm c.symm
      · exact yy i j c
    rw [Nat.card_of_isEmpty]

theorem main : H1 → H2 → type_of% @OMA.S_mo_243358.main := by
  classical
  rintro realize ⟨C, N, pos, bound⟩
  refine ⟨C, N, pos, ?_⟩
  rintro n hn G ⟨z, _, near⟩
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have parts : ∀ i : G.edgeSet, ∃ a b : Fin n, i.val = s(a,b) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  choose x y rep using parts
  have adj (i : G.edgeSet) : G.Adj (x i) (y i) :=
    show s(x i, y i) ∈ G.edgeSet from by rw [← rep i]; exact i.property
  have rect : ∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l := by
    intro i j k l eq a b c d
    have ij : i = j := by
      by_contra ne
      let T := {p : Fin n × Fin n // p.1 ∈ i.val ∧ p.2 ∈ j.val ∧ G.Adj p.1 p.2}
      have small : Fintype.card T ≤ 1 := by
        simpa only [Nat.card_eq_fintype_card] using (near i j ne eq).2
      let u : T := ⟨(x i, y j), by rw [rep i]; exact Sym2.mem_mk_left _ _,
        by rw [rep j]; exact Sym2.mem_mk_right _ _, by change G.Adj (x i) (y j); rw [a,b]; exact adj k⟩
      let v : T := ⟨(y i, x j), by rw [rep i]; exact Sym2.mem_mk_right _ _,
        by rw [rep j]; exact Sym2.mem_mk_left _ _, by change G.Adj (y i) (x j); rw [c,d]; exact (adj l).symm⟩
      exact (adj i).ne (congrArg (fun t : T => t.val.1)
        ((Fintype.card_le_one_iff_subsingleton.mp small).elim u v))
    subst j
    exact ⟨rfl, Subtype.ext (by rw [rep i, rep k, a, b]), Subtype.ext (by rw [rep i, rep l, c, d])⟩
  obtain ⟨A, D, sep, size, count⟩ := bound n hn G.edgeSet x y z rect
  let U := fun t a b => D t a ∧ A a b ∧ ∀ u, D t u → A u b → u = a
  let F := {p : Fin n × Fin n // ∃ t, U t p.1 p.2 ∧ ∀ v, U t p.1 v → v = p.2}
  let r (i : F) := i.val.1
  let s (i : F) := i.val.2
  have witnesses (i : F) : ∃ t, U t (r i) (s i) ∧ ∀ v, U t (r i) v → v = s i := i.property
  choose t ht using witnesses
  have occ (i : F) : A (r i) (s i) := (ht i).1.2.1
  have strong : ∀ i j k, t i = t j → r i = r k → s j = s k → i = j ∧ i = k := by
    intro i j k eq ik jk
    have ij : r i = r j := (ht j).1.2.2 _ (eq ▸ (ht i).1.1) (by rw [ik,jk]; exact occ k)
    have yji : s j = s i := (ht i).2 _ (by rw [eq, ij]; exact (ht j).1)
    exact ⟨Subtype.ext (Prod.ext ij yji.symm), Subtype.ext (Prod.ext ik (yji.symm.trans jk))⟩
  change n ≤ Nat.card F at size
  change Fintype.card G.edgeSet ≤ C * Nat.card F at count
  rw [Nat.card_eq_fintype_card] at size count
  obtain ⟨H, good, card⟩ := realize n F r s t size (fun i j => sep _ _ _ _ (occ i) (occ j)) strong
  exact ⟨H, good, by rw [card, Nat.card_eq_fintype_card]; exact count⟩

end OMA.R_mo_243358_R3
