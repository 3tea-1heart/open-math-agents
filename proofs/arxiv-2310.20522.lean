import OMAStatements.S_arxiv_2310_20522
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_arxiv_2310_20522

/-
The proof has two stages.

1. Linear neighbourhood complexity. Patterns and Core compare labelled counts
   with the number of extensions of a fixed induced graph. Packing supplies a
   weighted close pair from linear complexity. The counting argument for the
   linear bound uses separated samples, incidence sets with a distinguished
   profile, and the action of the symmetries of a coloured induced graph.
   See also https://arxiv.org/html/2409.04821 and
   https://arxiv.org/html/2611.15299 for the neighbourhood complexity bounds.

2. A logarithmic labelling theorem for linear neighbourhood complexity.
   Ladder.chain_exists constructs nested tests by a simultaneous maximality
   argument. A row that is poorly predicted two levels ahead can be added
   to the current tests. These additions are separated even on the eventual
   larger sample. Ladder.build_lists uses just the exceptional children of
   each default prediction. The number of children itself is unrestricted.
   Names.key uses the better of two rankings to name a child. Ladder.list_total
   charges these names to the drop in size of the encoding vertex's own
   class and to a potential that telescopes. Wire and Ladder.walk implement
   the common binary code and the two-label decoding relation.
-/

namespace OMA.LogTree

inductive Row where
  | tip (answer : Bool)
  | fork (left right : Row)

def Row.run : Row → List Bool → Bool
  | .tip b, _ => b
  | .fork _ _, [] => false
  | .fork l r, b :: bs => if b then r.run bs else l.run bs

def Row.cost : Row → ℕ
  | .tip _ => 0
  | .fork l r => l.cost + r.cost + 1

def Row.bits : Row → List Bool
  | .tip b => [false, b]
  | .fork l r => true :: (l.bits ++ r.bits)

theorem Row.bits_length (t : Row) : t.bits.length = 3 * t.cost + 2 := by
  induction t with
  | tip b => simp [Row.cost, Row.bits]
  | fork l r hl hr => simp [Row.bits, Row.cost, hl, hr]; omega

theorem Row.read_unique (t u : Row) (x y : List Bool)
    (he : t.bits ++ x = u.bits ++ y) : t = u ∧ x = y := by
  induction t generalizing u x y with
  | tip b =>
    cases u with
    | tip c => simpa [Row.bits] using he
    | fork l r => simp [Row.bits] at he
  | fork l r hl hr =>
    cases u with
    | tip b => simp [Row.bits] at he
    | fork a b =>
      simp only [Row.bits, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at he
      obtain ⟨rfl, he'⟩ := hl a _ _ he
      obtain ⟨rfl, rfl⟩ := hr b _ _ he'
      exact ⟨rfl, rfl⟩

def TreeBound (C : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
    ∃ (addr : Fin n → List Bool) (row : Fin n → Row),
      (∀ v, (addr v).length + (row v).cost ≤ k * (1 + Nat.log 2 n)) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ (row u).run (addr v) = true)

def Encoding (C : GraphClass) (budget : ℕ → ℕ) : Prop :=
  ∃ dec : List Bool → List Bool → Bool,
    ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ budget n) ∧
        (∀ u v, u ≠ v → (G.Adj u v ↔ dec (label u) (label v) = true))

theorem encode_trees {C : GraphClass} {budget : ℕ → ℕ}
    (hk : ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
      ∃ (addr : Fin n → List Bool) (row : Fin n → Row),
        (∀ v, (addr v).length + (row v).cost ≤ budget n) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (row u).run (addr v) = true)) :
    Encoding C (fun n => 3 * budget n + 2) := by
  classical
  let dec := fun (a b : List Bool) => decide (∃ (l r : Row) (x y : List Bool),
    l.bits ++ x = a ∧ r.bits ++ y = b ∧ l.run y = true)
  refine ⟨dec, ?_⟩
  intro n G hG
  obtain ⟨addr, row, hs, hh⟩ := hk n G hG
  refine ⟨fun u => (row u).bits ++ addr u, ?_, ?_⟩
  · intro v
    simp only [List.length_append, Row.bits_length]
    have := hs v
    omega
  · intro u v huv
    rw [hh u v huv]
    simp only [dec, decide_eq_true_eq]
    constructor
    · exact fun he => ⟨row u, row v, addr u, addr v, rfl, rfl, he⟩
    · rintro ⟨l, r, x, y, e₁, e₂, hxy⟩
      obtain ⟨rfl, rfl⟩ := Row.read_unique _ _ _ _ e₁.symm
      obtain ⟨rfl, rfl⟩ := Row.read_unique _ _ _ _ e₂.symm
      exact hxy

theorem labels_of_tree (C : GraphClass) (h : TreeBound C) : HasLogarithmicLabels C := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨dec,hdec⟩ := encode_trees (C := C) (budget := fun n => k * (1 + Nat.log 2 n)) hk
  refine ⟨3 * k + 2, dec, ?_⟩
  intro n G hG
  obtain ⟨label,hlen,hcorrect⟩ := hdec n G hG
  refine ⟨label, ?_, hcorrect⟩
  intro v
  have h : (label v).length ≤ 3 * (k * (1 + Nat.log 2 n)) + 2 := hlen v
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end OMA.LogTree

namespace OMA.Patterns

open scoped Classical

def outside {n : ℕ} (G : SimpleGraph (Fin n)) (A : Set (Fin n)) : Set (Set A) :=
  {S | ∃ y : Fin n, y ∉ A ∧ (∀ x : A, x ∈ S ↔ G.Adj x.val y)}

theorem distinct_extensions {C : GraphClass} (hh : IsHereditary C)
    {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ C n)
    (A : Set (Fin n)) (k : ℕ) :
    (outside G A).ncard.descFactorial k ≤ (C (A.ncard + k)).ncard := by
  classical
  let B := outside G A
  have hex : ∀ s : B, ∃ y, y ∉ A ∧ ∀ x : A, x ∈ s.val ↔ G.Adj x.val y :=
    fun s => s.property
  choose rep hrep htrace using hex
  have hi : Function.Injective rep := by
    intro s t h
    apply Subtype.ext
    ext x
    rw [htrace s x, htrace t x, h]
  let e : A ≃ Fin A.ncard := Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard _)
  let f (p : Fin k ↪ B) : (A ⊕ Fin k) ↪ Fin n :=
    ⟨Sum.elim Subtype.val (fun i => rep (p i)), by
      intro i j h
      cases i with
      | inl x =>
        cases j with
        | inl y => exact congrArg Sum.inl (Subtype.ext h)
        | inr j =>
          change x.val = rep (p j) at h
          exact (hrep (p j) (h ▸ x.property)).elim
      | inr i =>
        cases j with
        | inl y =>
          change rep (p i) = y.val at h
          exact (hrep (p i) (h.symm ▸ y.property)).elim
        | inr j => exact congrArg Sum.inr (p.injective (hi h))⟩
  let u : (A ⊕ Fin k) ≃ Fin (A.ncard + k) :=
    (Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv
  let g (p : Fin k ↪ B) := u.symm.toEmbedding.trans (f p)
  let out (p : Fin k ↪ B) : C (A.ncard + k) :=
    ⟨G.comap (g p), hh _ _ (g p) G hG⟩
  have hinj : Function.Injective out := by
    intro p q h
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    ext x
    rw [htrace (p i) x, htrace (q i) x]
    have he := congrArg (fun H : C (A.ncard + k) =>
      H.val.Adj (u (Sum.inl x)) (u (Sum.inr i))) h
    simp [out, SimpleGraph.comap, g] at he
    exact he
  have hcard := Fintype.card_le_of_injective out hinj
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Set.fintypeCard_eq_ncard,
    Set.fintypeCard_eq_ncard] at hcard
  exact hcard

theorem small_nat {C : GraphClass} (hs : IsSmall C) :
    ∃ c : ℕ, 0 < c ∧ ∀ n, (C n).ncard ≤ n.factorial * c ^ n := by
  obtain ⟨x, hx, h⟩ := hs
  obtain ⟨c, hc⟩ := exists_nat_gt x
  refine ⟨c, by exact_mod_cast (hx.trans hc), fun n => ?_⟩
  have h' : ((C n).ncard : ℝ) ≤ (n.factorial : ℝ) * (c : ℝ) ^ n :=
    (h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hc.le _) (by positivity))
  exact_mod_cast h'

end OMA.Patterns

namespace OMA.Patterns

theorem count_estimate {c m b : ℕ} (hc : 0 < c) (hm : 0 < m)
    (h : ∀ k : ℕ, b.descFactorial k ≤ (m+k).factorial * c ^ (m+k)) :
    b ≤ (8 * c ^ 2 + 1) * (m * (1 + Nat.log 2 m)) := by
  let l := 1 + Nat.log 2 m
  let k := m * l
  have hl : 0 < l := by unfold l; omega
  have hk : 0 < k := Nat.mul_pos hm hl
  have hmk : m ≤ k := Nat.le_mul_of_pos_right m hl
  have he : m + k ≤ 4 ^ l := by
    have hm' : m ≤ 2 ^ l := by
      unfold l
      rw [Nat.add_comm 1]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    have hl' : 1 + l ≤ 2 ^ l := by have : l < 2 ^ l := Nat.lt_two_pow_self; omega
    calc
      m + k = m * (1 + l) := by simp [k, Nat.mul_add]
      _ ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul hm' hl'
      _ = 4 ^ l := by rw [← mul_pow]; rfl
  have he' : (m + k) ^ m ≤ 4 ^ k := by
    calc
      (m+k) ^ m ≤ (4 ^ l) ^ m := Nat.pow_le_pow_left he m
      _ = 4 ^ k := by rw [← pow_mul, Nat.mul_comm l]
  have hf : c ^ (m+k) ≤ (c ^ 2) ^ k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hc (by omega)
  have hbase : b + 1 - k ≤ 8 * c ^ 2 * k := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    calc
      (b + 1 - k) ^ k ≤ b.descFactorial k := Nat.pow_sub_le_descFactorial b k
      _ ≤ (m+k).factorial * c ^ (m+k) := h k
      _ ≤ (m+k) ^ (m+k) * (c ^ 2) ^ k := Nat.mul_le_mul (Nat.factorial_le_pow _) hf
      _ = ((m+k) ^ m * (m+k) ^ k) * (c ^ 2) ^ k := by rw [pow_add]
      _ ≤ (4 ^ k * (2*k) ^ k) * (c ^ 2) ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul he' (Nat.pow_le_pow_left (by omega) _))
      _ = (8 * c ^ 2 * k) ^ k := by rw [← mul_pow, ← mul_pow]; congr 1; ring
  change b ≤ (8 * c ^ 2 + 1) * k
  rw [add_mul, one_mul]
  omega

def TraceBound (C : GraphClass) : Prop :=
  ∃ d : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
    ∀ A : Set (Fin n), 0 < A.ncard →
      (outside G A).ncard ≤ d * (A.ncard * (1 + Nat.log 2 A.ncard))

theorem trace_of_count (C : GraphClass) (hh : IsHereditary C) (hs : IsSmall C) :
    TraceBound C := by
  obtain ⟨c, hc, h⟩ := small_nat hs
  refine ⟨8 * c ^ 2 + 1, ?_⟩
  intro n G hG A hA
  exact count_estimate hc hA fun k => (distinct_extensions hh hG A k).trans (h _)

end OMA.Patterns

namespace OMA.LogTree

def Splits (R : List Bool → Bool → Prop) (p : List Bool) : Prop :=
  ∃ a b, R (p ++ a) true ∧ R (p ++ b) false

theorem compress (d : ℕ) (R : List Bool → Bool → Prop)
    (hw : ∀ x b, R x b → x.length = d)
    (hf : ∀ x, R x true → R x false → False)
    (S : Finset (List Bool)) (hS : ∀ p, Splits R p → p ∈ S) :
    ∃ t : Row, t.cost ≤ S.card ∧ ∀ x b, R x b → t.run x = b := by
  classical
  induction d generalizing R S with
  | zero =>
    by_cases h : R [] true
    · refine ⟨.tip true, Nat.zero_le _, ?_⟩
      intro x b hx
      have ex := List.length_eq_zero_iff.mp (hw x b hx)
      subst x
      cases b with
      | false => exact (hf [] h hx).elim
      | true => rfl
    · refine ⟨.tip false, Nat.zero_le _, ?_⟩
      intro x b hx
      have ex := List.length_eq_zero_iff.mp (hw x b hx)
      subst x
      cases b with
      | false => rfl
      | true => exact (h hx).elim
  | succ d ih =>
    by_cases h : Splits R []
    · let F (i : Bool) := S.filter (fun p => p.head? = some i)
      let T (i : Bool) := (F i).image List.tail
      have hcap : (T false).card + (T true).card + 1 ≤ S.card := by
        have hd : Disjoint (F false) (F true) := by
          rw [Finset.disjoint_left]
          intro p h₁ h₂
          have h₃ := (Finset.mem_filter.mp h₁).2
          have h₄ := (Finset.mem_filter.mp h₂).2
          rw [h₃] at h₄; contradiction
        have hs : F false ∪ F true ⊆ S.erase [] := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hm⟩
          · obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hm⟩
        have h₁ := Finset.card_le_card hs
        rw [Finset.card_union_of_disjoint hd] at h₁
        have h₂ : (T false).card ≤ (F false).card := Finset.card_image_le
        have h₃ : (T true).card ≤ (F true).card := Finset.card_image_le
        have h₄ := Finset.card_erase_add_one (hS _ h)
        omega
      have branch (i : Bool) : ∃ t : Row, t.cost ≤ (T i).card ∧
          ∀ x b, R (i :: x) b → t.run x = b := by
        refine ih (fun x b => R (i :: x) b) (fun _ _ hx => Nat.succ.inj (hw _ _ hx)) (fun x => hf (i :: x)) (T i) ?_
        · rintro p ⟨a, b, ha, hb⟩
          exact Finset.mem_image.mpr ⟨i :: p, Finset.mem_filter.mpr
            ⟨hS (i :: p) ⟨a, b, ha, hb⟩, rfl⟩, rfl⟩
      obtain ⟨l, hl, hl'⟩ := branch false
      obtain ⟨r, hr, hr'⟩ := branch true
      refine ⟨.fork l r, ?_, ?_⟩
      · simp only [Row.cost]; omega
      · intro x b hx
        cases x with
        | nil => have he := hw [] b hx; simp at he
        | cons i xs =>
          cases i with
          | false => exact hl' xs b hx
          | true => exact hr' xs b hx
    · by_cases hy : ∃ x, R x true
      · obtain ⟨x, hx⟩ := hy
        refine ⟨.tip true, Nat.zero_le _, ?_⟩
        rintro y (_ | _) hyy
        · exact (h ⟨x, y, hx, hyy⟩).elim
        · rfl
      · refine ⟨.tip false, Nat.zero_le _, ?_⟩
        rintro y (_ | _) hyy
        · rfl
        · exact (hy ⟨y, hyy⟩).elim

end OMA.LogTree

namespace OMA.LogTree

def Mixed {n : ℕ} (G : SimpleGraph (Fin n)) (addr : Fin n → List Bool)
    (u : Fin n) (p : List Bool) : Prop :=
  ∃ v w : Fin n, u ≠ v ∧ u ≠ w ∧ G.Adj u v ∧ ¬ G.Adj u w ∧
    p <+: addr v ∧ p <+: addr w

def ShortOrder (C : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
    ∃ (d : ℕ) (addr : Fin n → List Bool), Function.Injective addr ∧
      (∀ v, (addr v).length = d) ∧
      ∀ u, ∃ S : Finset (List Bool), d + S.card ≤ k * (1 + Nat.log 2 n) ∧
        ∀ p, Mixed G addr u p → p ∈ S

theorem tree_of_short_order {C : GraphClass} (ho : ShortOrder C) : TreeBound C := by
  classical
  obtain ⟨k, hk⟩ := ho
  refine ⟨k, ?_⟩
  intro n G hG
  obtain ⟨d, addr, ha, hd, hmix⟩ := hk n G hG
  have one (u : Fin n) : ∃ t : Row,
      (addr u).length + t.cost ≤ k * (1 + Nat.log 2 n) ∧
      ∀ v, u ≠ v → (G.Adj u v ↔ t.run (addr v) = true) := by
    obtain ⟨S, hsize, hS⟩ := hmix u
    let R : List Bool → Bool → Prop := fun x b =>
      ∃ v, u ≠ v ∧ addr v = x ∧ decide (G.Adj u v) = b
    have hw : ∀ x b, R x b → x.length = d := by
      rintro _ _ ⟨v, _, rfl, _⟩
      exact hd v
    have hf : ∀ x, R x true → R x false → False := by
      rintro _ ⟨v, _, rfl, hv⟩ ⟨w, _, eq, hw'⟩
      obtain rfl := ha eq
      rw [hv] at hw'
      contradiction
    have hs : ∀ p, Splits R p → p ∈ S := by
      rintro p ⟨a, b, ⟨v, hv, ev, h₁⟩, ⟨w, hw', ew, h₂⟩⟩
      apply hS
      exact ⟨v, w, hv, hw', of_decide_eq_true h₁, of_decide_eq_false h₂,
        ⟨a, ev.symm⟩, ⟨b, ew.symm⟩⟩
    obtain ⟨t, ht, hr⟩ := compress d R hw hf S hs
    refine ⟨t, ?_, ?_⟩
    · rw [hd]
      omega
    · intro v huv
      rw [hr _ (decide (G.Adj u v)) ⟨v, huv, rfl, rfl⟩]
      simp
  choose t ht hcorrect using one
  exact ⟨addr, t, ht, hcorrect⟩

theorem labels_of_short_order {C : GraphClass} (ho : ShortOrder C) :
    HasLogarithmicLabels C :=
  labels_of_tree C (tree_of_short_order ho)

end OMA.LogTree

namespace OMA.Crossing

open Finset
open scoped Classical

variable {V E : Type} [Fintype V]

def weight (w : V → ℕ) : ℕ := ∑ i, w i

noncomputable def price (w : V → ℕ) (sep : V → E → Prop) (e : E) : ℕ :=
  ∑ i, if sep i e then w i else 0

theorem covering_step (w : V → ℕ) (sep : V → E → Prop) (T : Finset E)
    (hne : T.Nonempty) (q : ℕ) (h : ∀ e ∈ T, weight w < q * price w sep e) :
    ∃ i, T.card < q * (T.filter (sep i)).card := by
  classical
  by_contra! hbad
  have hs : (∑ e ∈ T, weight w) < ∑ e ∈ T, q * price w sep e :=
    sum_lt_sum_of_nonempty hne h
  apply (not_le_of_gt hs)
  simp only [price, weight, ← mul_sum]
  rw [sum_comm (s := T)]
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro i _
  calc
    (∑ e ∈ T, q * (if sep i e then w i else 0)) =
        (q * (T.filter (sep i)).card) * w i := by
      rw [← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_assoc]
    _ ≤ T.card * w i := Nat.mul_le_mul_right _ (hbad i)
    _ = ∑ _e ∈ T, w i := by rw [sum_const, smul_eq_mul]

noncomputable def unseen (sep : V → E → Prop) (T : Finset E) (A : Finset V) : Finset E :=
  T.filter (fun e => ∀ i ∈ A, ¬sep i e)

theorem unseen_sub (sep : V → E → Prop) (T : Finset E) (A : Finset V) :
    unseen sep T A ⊆ T := filter_subset _ _

theorem unseen_join (sep : V → E → Prop) (T : Finset E) (A B : Finset V) :
    unseen sep T (A ∪ B) = unseen sep (unseen sep T A) B := by
  ext e
  simp [unseen, or_imp, forall_and, and_assoc]

theorem half_aux (w : V → ℕ) (sep : V → E → Prop) (T : Finset E)
    (q : ℕ) (h : ∀ e ∈ T, weight w < q * price w sep e) (s : ℕ) :
    ∃ A : Finset V, A.card ≤ s ∧
      (2 * (unseen sep T A).card ≤ T.card ∨
        s * T.card + 2 * q * (unseen sep T A).card ≤ 2 * q * T.card) := by
  classical
  induction s with
  | zero => exact ⟨∅, le_rfl, Or.inr (by simp [unseen])⟩
  | succ s ih =>
    obtain ⟨A, ha, hA⟩ := ih
    let U := unseen sep T A
    by_cases hu : 2 * U.card ≤ T.card
    · exact ⟨A, by omega, Or.inl hu⟩
    have hprev := hA.resolve_left hu
    have hne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := covering_step w sep U hne q
      (fun e he => h e (unseen_sub _ _ _ he))
    have hi' : unseen sep T (insert i A) = U.filter (fun e => ¬ sep i e) := by
      ext e
      simp [U, unseen, and_comm, and_left_comm]
    have he := card_filter_add_card_filter_not (s := U) (sep i)
    have hmul := congrArg (fun k => 2 * q * k) he
    simp only [mul_add] at hmul
    refine ⟨insert i A, le_trans (card_insert_le _ _) (Nat.succ_le_succ ha), Or.inr ?_⟩
    rw [hi', Nat.succ_mul]
    rw [mul_assoc 2 q] at hprev
    simp only [mul_assoc] at hmul ⊢
    change s * T.card + 2 * (q * U.card) ≤ 2 * q * T.card at hprev
    rw [mul_assoc 2 q T.card] at hprev
    omega

theorem half (w : V → ℕ) (sep : V → E → Prop) (T : Finset E)
    {q : ℕ} (hq : 0 < q) (h : ∀ e ∈ T, weight w < q * price w sep e) :
    ∃ A : Finset V, A.card ≤ q ∧ 2 * (unseen sep T A).card ≤ T.card := by
  obtain ⟨A, ha, hu⟩ := half_aux w sep T q h q
  refine ⟨A, ha, hu.elim id ?_⟩
  intro h'
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [← mul_assoc, Nat.mul_comm q 2]
  rw [mul_assoc 2 q T.card] at h'
  omega

theorem samples (w : V → ℕ) (sep : V → E → Prop) (T : Finset E)
    {q : ℕ} (hq : 0 < q) (h : ∀ e ∈ T, weight w < q * price w sep e) (s : ℕ) :
    ∃ A : Finset V, A.card ≤ s * q ∧ 2 ^ s * (unseen sep T A).card ≤ T.card := by
  induction s with
  | zero => exact ⟨∅, by simp, by simp [unseen]⟩
  | succ s ih =>
    obtain ⟨A, ha, hu⟩ := ih
    obtain ⟨B, hb, hv⟩ := half w sep (unseen sep T A) hq
      (fun e he => h e (unseen_sub _ _ _ he))
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add ha hb)
    · rw [unseen_join, pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hv).trans hu

end OMA.Crossing

namespace OMA.Crossing

open Finset OMA.Patterns
open scoped Classical

variable {n : ℕ}

def height (n : ℕ) := 1 + Nat.log 2 n

theorem height_pos (n : ℕ) : 0 < height n := by unfold height; omega

theorem card_height (n : ℕ) : n < 2 ^ height n := by
  unfold height
  rw [Nat.add_comm 1]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

def splits (G : SimpleGraph (Fin n)) (i : Fin n) (e : Fin n × Fin n) : Prop :=
  ¬(G.Adj i e.1 ↔ G.Adj i e.2)

def TestBound (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ S A : Finset (Fin n), 1 < S.card →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ A, splits G i (x,y)) →
    S.card ≤ r * A.card

theorem test_of_traces {G : SimpleGraph (Fin n)} {d : ℕ}
    (htr : ∀ A : Set (Fin n), 0 < A.ncard →
      (outside G A).ncard ≤ d * (A.ncard * (1 + Nat.log 2 A.ncard))) :
    TestBound G ((d+1) * height n) := by
  classical
  intro S A hs ht
  have hA : A.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
    obtain ⟨i, hi, _⟩ := ht x hx y hy hxy
    exact ⟨i, hi⟩
  let U : Set (Fin n) := A
  have hu : U.ncard = A.card := Set.ncard_coe_finset _
  let f : ↥(S \ A) → outside G U := fun x =>
    ⟨{i : U | G.Adj i.val x.val}, x.val, (mem_sdiff.mp x.property).2, fun _ => Iff.rfl⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    obtain ⟨i, hi, hi'⟩ := ht x.val (mem_sdiff.mp x.property).1
      y.val (mem_sdiff.mp y.property).1 hne
    apply hi'
    change ((⟨i, hi⟩ : U) ∈ (f x).val ↔ (⟨i, hi⟩ : U) ∈ (f y).val)
    rw [he]
  have hcount := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Set.fintypeCard_eq_ncard] at hcount
  have hl : 1 + Nat.log 2 U.ncard ≤ height n := by
    rw [hu]
    exact Nat.add_le_add_left (Nat.log_mono_right (by simpa using A.card_le_univ)) _
  have hk := hcount.trans (htr U (by rw [hu]; exact card_pos.mpr hA))
  have hsize : S.card ≤ (S \ A).card + A.card := by
    have := card_le_card (show S ⊆ (S \ A) ∪ A by
      intro x hx
      by_cases hh : x ∈ A
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hh⟩))
    exact this.trans (card_union_le _ _)
  calc
    S.card ≤ (S \ A).card + A.card := hsize
    _ ≤ d * (U.ncard * height n) + A.card * height n :=
      Nat.add_le_add (hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)))
        (Nat.le_mul_of_pos_right _ (height_pos n))
    _ = (d+1) * height n * A.card := by rw [hu]; ring

def Cheap (G : SimpleGraph (Fin n)) (D : ℕ) : Prop :=
  ∀ S : Finset (Fin n), 1 < S.card → ∀ w : Fin n → ℕ,
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ S.card * price w (splits G) (x,y) ≤ D * weight w

theorem cheap_of_test {G : SimpleGraph (Fin n)} {r : ℕ} (hr : 0 < r)
    (ht : TestBound G r) : Cheap G (4 * r * height n) := by
  classical
  intro S hs w
  let D := 4 * r * height n
  have hd : 0 < D := Nat.mul_pos (by omega) (height_pos n)
  by_cases hsmall : S.card ≤ D
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
    refine ⟨x, hx, y, hy, hxy, Nat.mul_le_mul hsmall ?_⟩
    exact sum_le_sum (fun i _ => by split <;> simp)
  let q := S.card / D + 1
  have hq : 0 < q := Nat.succ_pos _
  have hm : S.card ≤ D * q := by
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    have hmod := Nat.mod_lt S.card hd
    have hdiv := Nat.mod_add_div S.card D
    omega
  have hq' : D * q ≤ 2 * S.card := by
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mod_add_div S.card D
    omega
  let T := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  by_contra! hn
  have hp : ∀ e ∈ T, weight w < q * price w (splits G) e := by
    rintro ⟨x, y⟩ he
    obtain ⟨hmem, hxy⟩ := mem_filter.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    by_contra! hbad
    apply (hn x hx y hy hxy).not_ge
    exact (Nat.mul_le_mul_right _ hm).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbad)
  obtain ⟨A, ha, hseen⟩ := samples w (splits G) T hq hp (2 * height n)
  have htcard : T.card < 2 ^ (2 * height n) := by
    have he : S.card < 2 ^ height n :=
      lt_of_le_of_lt (by simpa using S.card_le_univ) (card_height n)
    calc
      T.card ≤ (S ×ˢ S).card := card_filter_le _ _
      _ = S.card * S.card := card_product _ _
      _ < 2 ^ height n * 2 ^ height n := Nat.mul_lt_mul_of_lt_of_lt he he
      _ = 2 ^ (2 * height n) := by rw [two_mul, pow_add]
  have hempty : unseen (splits G) T A = ∅ := by
    by_contra hne
    have hu := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    exact (not_le_of_gt htcard) ((Nat.le_mul_of_pos_right _ hu).trans hseen)
  have hb : S.card ≤ r * A.card := by
    apply ht S A hs
    intro x hx y hy hxy
    by_contra! hbad
    have he : (x,y) ∈ unseen (splits G) T A := by
      simp only [unseen, T, mem_filter, mem_product]
      exact ⟨⟨⟨hx,hy⟩,hxy⟩,hbad⟩
    rw [hempty] at he
    contradiction
  have hsmall' : 2 * S.card ≤ D * q := by
    calc
      2 * S.card ≤ 2 * (r * ((2 * height n) * q)) :=
        Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ ha))
      _ = D * q := by unfold D; ring
  have hdiv := Nat.mod_add_div S.card D
  unfold q at hsmall'
  rw [Nat.mul_add, Nat.mul_one] at hsmall'
  omega

end OMA.Crossing

namespace OMA.Crossing

open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def diff (i x y : Fin n) : ℕ :=
  if splits G i (x,y) then 1 else 0

theorem diff_symm (i x y : Fin n) : diff G i x y = diff G i y x := by
  have h : splits G i (x,y) ↔ splits G i (y,x) := not_congr iff_comm
  simp only [diff, h]

noncomputable def changes (i : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: L => diff G i x y + changes i (y :: L)

theorem changes_insert (i x y : Fin n) (a b : List (Fin n)) :
    changes G i (a ++ y :: x :: y :: b) =
      changes G i (a ++ y :: b) + 2 * diff G i x y := by
  induction a with
  | nil =>
    simp only [List.nil_append, changes, diff_symm G i y x]
    omega
  | cons z a ih =>
    cases a with
    | nil =>
      change diff G i z y + changes G i (y :: x :: y :: b) =
        diff G i z y + changes G i (y :: b) + 2 * diff G i x y
      rw [show changes G i (y :: x :: y :: b) =
        changes G i (y :: b) + 2 * diff G i x y from ih, add_assoc]
    | cons u a =>
      simp only [List.cons_append, changes] at ih ⊢
      omega

theorem changes_append (i : Fin n) (a b : List (Fin n)) :
    changes G i a + changes G i b ≤ changes G i (a ++ b) := by
  induction a with
  | nil => simp [changes]
  | cons x a ih =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [changes]
      | cons y b => simp [changes]
    | cons y a =>
      simp only [List.cons_append, changes] at ih ⊢
      omega

theorem constant_changes (i : Fin n) (L : List (Fin n)) (h : changes G i L = 0) :
    ∃ b : Bool, ∀ x ∈ L, decide (G.Adj i x) = b := by
  induction L with
  | nil => exact ⟨false, by simp⟩
  | cons x a ih =>
    cases a with
    | nil => exact ⟨decide (G.Adj i x), by simp⟩
    | cons y a =>
      rw [changes, Nat.add_eq_zero_iff] at h
      obtain ⟨b, hb⟩ := ih h.2
      have hxy : G.Adj i x ↔ G.Adj i y := by
        by_contra hh
        have h' : diff G i x y = 1 := if_pos hh
        exact Nat.zero_ne_one (h.1.symm.trans h')
      refine ⟨b, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa only [hxy] using hb y (by simp)
      · exact hb z hz

theorem telescoping {a b m D : ℕ} (hm : 0 < m) (h : m * b ≤ m * a + D * a) :
    m ^ D * b ≤ (m+1) ^ D * a := by
  cases D with
  | zero =>
    simp only [zero_mul, add_zero] at h
    simpa using Nat.le_of_mul_le_mul_left h hm
  | succ D =>
    have ha : m ^ D * (m + (D+1)) ≤ (m+1) ^ (D+1) := by
      clear h
      induction D with
      | zero => simp
      | succ d ih =>
        calc
          m ^ (d+1) * (m+(d+1+1)) ≤
              m ^ d * (m+(d+1)) * (m+1) := by
                rw [pow_succ]
                nlinarith [Nat.zero_le (m ^ d * (d+1))]
          _ ≤ (m+1) ^ (d+1) * (m+1) := Nat.mul_le_mul_right _ ih
          _ = _ := by rw [pow_succ (m+1) (d+1)]
    calc
      m ^ (D+1) * b = m ^ D * (m * b) := by rw [pow_succ, mul_assoc]
      _ ≤ m ^ D * (m * a + (D+1) * a) := Nat.mul_le_mul_left _ h
      _ = (m ^ D * (m+(D+1))) * a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha

end OMA.Crossing

namespace OMA.Crossing

open Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem tour_aux {D : ℕ} (hc : Cheap G D) (S : Finset (Fin n)) (w : Fin n → ℕ) :
    ∃ L : List (Fin n), (∀ x ∈ S, x ∈ L) ∧ L.length ≤ 2 * S.card ∧
      ∀ i, 2 ^ changes G i L * w i ≤ (S.card+1) ^ (3*D) * weight w := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    have hw (i : Fin n) : w i ≤ (S.card+1) ^ (3*D) * weight w := by
      have hwi : w i ≤ weight w := single_le_sum (f := w) (fun j _ => Nat.zero_le _) (mem_univ i)
      exact hwi.trans (Nat.le_mul_of_pos_left _ (by positivity))
    by_cases hs : 1 < S.card
    · obtain ⟨x,hx,y,hy,hxy,hcheap⟩ := hc S hs w
      let w' (i : Fin n) := 2 ^ (2 * diff G i x y) * w i
      have hw' : weight w' = weight w + 3 * price w (splits G) (x,y) := by
        unfold weight price
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [w', diff]
        split <;> ring
      have hstep : S.card ^ (3*D) * weight w' ≤ (S.card+1) ^ (3*D) * weight w := by
        apply telescoping (by omega)
        rw [hw']
        calc
          S.card * (weight w + 3 * price w (splits G) (x,y)) =
              S.card * weight w + 3 * (S.card * price w (splits G) (x,y)) := by ring
          _ ≤ S.card * weight w + 3 * (D * weight w) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hcheap) _
          _ = _ := by ring
      obtain ⟨L, hL, hl, hcost⟩ := ih (S.erase x) (erase_ssubset hx) w'
      obtain ⟨a,b,rfl⟩ := List.append_of_mem (hL y (mem_erase.mpr ⟨hxy.symm, hy⟩))
      have hcard := card_erase_add_one hx
      refine ⟨a ++ y :: x :: y :: b, ?_, ?_, ?_⟩
      · intro z hz
        by_cases he : z = x
        · simp [he]
        · have hm := hL z (mem_erase.mpr ⟨he,hz⟩)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          tauto
      · simp only [List.length_append, List.length_cons] at hl ⊢
        omega
      · intro i
        rw [changes_insert, pow_add, mul_assoc]
        have h' := hcost i
        rw [hcard] at h'
        exact h'.trans hstep
    · by_cases he : S = ∅
      · exact ⟨[], by simp [he], by simp, by simpa [changes] using hw⟩
      · obtain ⟨x, hxe⟩ := card_eq_one.mp
          (show S.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
        exact ⟨[x], by simp [hxe], by simp [hxe], by simpa [changes] using hw⟩

theorem tour {D : ℕ} (hc : Cheap G D) :
    ∃ L : List (Fin n), (∀ x, x ∈ L) ∧ L.length ≤ 2 * n ∧
      ∀ i, changes G i L ≤ height n * (3*D+1) := by
  obtain ⟨L, hL, hl, hcost⟩ := tour_aux hc univ (fun _ => 1)
  have hsize : (univ : Finset (Fin n)).card = n := by simp
  refine ⟨L, fun x => hL x (mem_univ x), by rwa [hsize] at hl, ?_⟩
  intro i
  have h' := hcost i
  simp only [weight, sum_const, smul_eq_mul, hsize, mul_one] at h'
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have hn := card_height n
  calc
    2 ^ changes G i L ≤ (n + 1) ^ (3*D) * n := h'
    _ ≤ (2 ^ height n) ^ (3*D) * 2 ^ height n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hn _) hn.le
    _ = 2 ^ (height n * (3 * D + 1)) := by rw [← pow_succ, pow_mul]

end OMA.Crossing

namespace OMA.Crossing

open OMA.LogTree
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem from_list (d : ℕ) (L : List (Fin n)) (hl : L.length ≤ 2 ^ d) :
    ∃ (addr : Fin n → List Bool) (row : Fin n → Row),
      (∀ x ∈ L, (addr x).length = d) ∧
      (∀ i, (row i).cost ≤ d * changes G i L) ∧
      ∀ i, ∀ x ∈ L, (row i).run (addr x) = decide (G.Adj i x) := by
  classical
  induction d generalizing L with
  | zero =>
    have hc (i : Fin n) : changes G i L = 0 := by
      match L with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => simp at hl
    choose b hb using fun i => constant_changes G i L (hc i)
    exact ⟨fun _ => [], fun i => .tip (b i), fun _ _ => rfl, fun _ => Nat.zero_le _,
      fun i x hx => (hb i x hx).symm⟩
  | succ d ih =>
    let a := L.take (2 ^ d)
    let b := L.drop (2 ^ d)
    have he : a ++ b = L := List.take_append_drop _ _
    have ha : a.length ≤ 2 ^ d := by simp [a]
    have hb : b.length ≤ 2 ^ d := by
      rw [pow_succ] at hl
      rw [show b = L.drop (2 ^ d) from rfl, List.length_drop]
      omega
    obtain ⟨al, tl, hal, htl, hcl⟩ := ih a ha
    obtain ⟨ar, tr, har, htr, hcr⟩ := ih b hb
    let addr (x : Fin n) := if x ∈ a then false :: al x else true :: ar x
    have hm (x : Fin n) (hx : x ∈ L) : x ∈ a ∨ x ∈ b := List.mem_append.mp (he.symm ▸ hx)
    have one (i : Fin n) : ∃ t : Row,
        t.cost ≤ (d+1) * changes G i L ∧
        ∀ x ∈ L, t.run (addr x) = decide (G.Adj i x) := by
      by_cases hz : changes G i L = 0
      · obtain ⟨v,hv⟩ := constant_changes G i L hz
        exact ⟨.tip v, Nat.zero_le _, fun x hx => (hv x hx).symm⟩
      · refine ⟨.fork (tl i) (tr i), ?_, ?_⟩
        · have hle := changes_append G i a b
          rw [he] at hle
          have hle' := Nat.mul_le_mul_left d hle
          rw [Nat.mul_add] at hle'
          rw [Row.cost, Nat.succ_mul]
          have h₁ := htl i
          have h₂ := htr i
          omega
        · intro x hx
          by_cases hxa : x ∈ a
          · simp [addr, hxa, Row.run, hcl i x hxa]
          · have hxb := (hm x hx).resolve_left hxa
            simp [addr, hxa, Row.run, hcr i x hxb]
    choose row hs hc using one
    refine ⟨addr, row, ?_, hs, hc⟩
    intro x hx
    by_cases hxa : x ∈ a
    · simp [addr, hxa, hal x hxa]
    · simp [addr, hxa, har x ((hm x hx).resolve_left hxa)]

theorem trees_of_cheap {D : ℕ} (hc : Cheap G D) :
    ∃ (addr : Fin n → List Bool) (row : Fin n → Row),
      (∀ v, (addr v).length + (row v).cost ≤
        (height n + 1) * (1 + height n * (3 * D + 1))) ∧
      (∀ u v, u ≠ v → (G.Adj u v ↔ (row u).run (addr v) = true)) := by
  obtain ⟨L, hL, hl, hchanges⟩ := tour hc
  have hsize : L.length ≤ 2 ^ (height n + 1) := by
    rw [pow_succ]
    have := card_height n
    omega
  obtain ⟨addr,row,ha,hr,h⟩ := from_list G _ L hsize
  refine ⟨addr, row, ?_, ?_⟩
  · intro v
    rw [ha v (hL v), Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left ((hr v).trans (Nat.mul_le_mul_left _ (hchanges v))) _
  · intro u v _
    rw [h u v (hL v)]
    simp

end OMA.Crossing

namespace OMA.Crossing

open OMA.LogTree OMA.Patterns

theorem explicit_bound {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C) :
    ∃ d : ℕ, Encoding C (fun n => 3 * ((height n + 1) *
        (1 + height n * (3 * (4 * ((d+1)*height n) * height n) + 1))) + 2) := by
  obtain ⟨d,htr⟩ := trace_of_count C hh hs
  refine ⟨d, encode_trees ?_⟩
  intro n G hG
  have ht := test_of_traces (htr n G hG)
  have hc := cheap_of_test (Nat.mul_pos (Nat.succ_pos _) (height_pos n)) ht
  exact trees_of_cheap G hc

theorem fourth_power {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C) :
    ∃ k : ℕ, Encoding C (fun n => k * (1 + Nat.log 2 n) ^ 4) := by
  obtain ⟨d,dec,h⟩ := explicit_bound hh hs
  refine ⟨6 * (12 * (d+1) + 2) + 2, dec, ?_⟩
  intro n G hG
  obtain ⟨label, hlabel, hdec⟩ := h n G hG
  refine ⟨label, ?_, hdec⟩
  intro v
  apply (hlabel v).trans
  let x := height n
  have hx : 1 ≤ x := height_pos n
  have hx3 : x ≤ x ^ 3 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 3)
  have hx4 : 1 ≤ x ^ 4 := Nat.pow_pos (height_pos n)
  have h₁ : x+1 ≤ 2*x := by omega
  have h₂ : 1 + x * (3 * (4 * ((d+1)*x) * x) + 1) ≤ (12 * (d+1) + 2) * x^3 := by
    nlinarith
  calc
    _ ≤ 3 * (2 * x * ((12 * (d+1) + 2) * x^3)) + 2 * x^4 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)) (by omega)
    _ = (6 * (12 * (d+1) + 2) + 2) * x^4 := by ring

end OMA.Crossing
namespace OMA.Packing

open Finset
open scoped Classical

variable {I : Type} [DecidableEq I]

def edges (F : Finset (Finset I)) (i : I) : ℕ :=
  (F.memberSubfamily i ∩ F.nonMemberSubfamily i).card

theorem edges_erase (F : Finset (Finset I)) (i : I) :
    edges F i + (F.image (fun s => s.erase i)).card = F.card := by
  unfold edges
  rw [← memberSubfamily_union_nonMemberSubfamily, add_comm, card_union_add_card_inter,
    card_memberSubfamily_add_card_nonMemberSubfamily]

theorem erase_compression (F : Finset (Finset I)) (a i : I) :
    ((Down.compression a F).image (fun s => s.erase i)).card ≤
      (F.image (fun s => s.erase i)).card := by
  by_cases hai : a = i
  · subst i
    apply card_le_card
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    rcases Down.mem_compression.mp ht with ⟨ht,_⟩ | ⟨ht, ht'⟩
    · exact mem_image_of_mem _ ht
    · exact mem_image.mpr ⟨insert a t, ht', by simp⟩
  rw [← Down.card_compression a (F.image _)]
  apply card_le_card
  intro s hs
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  rw [Down.mem_compression]
  rcases Down.mem_compression.mp ht with ⟨ht, he⟩ | ⟨ht, ht'⟩
  · exact Or.inl ⟨mem_image_of_mem _ ht, mem_image.mpr ⟨_, he, erase_right_comm⟩⟩
  · have hn : a ∉ t := fun h => ht ((insert_eq_of_mem h) ▸ ht')
    by_cases h : t.erase i ∈ F.image (fun s => s.erase i)
    · exact Or.inl ⟨h, by rw [erase_eq_of_notMem (by simp [hn])]; exact h⟩
    · exact Or.inr ⟨h, mem_image.mpr ⟨_, ht', by rw [erase_insert_of_ne hai]⟩⟩

theorem edges_mono (F : Finset (Finset I)) (a i : I) :
    edges F i ≤ edges (Down.compression a F) i := by
  have h := edges_erase F i
  have h' := edges_erase (Down.compression a F) i
  rw [Down.card_compression] at h'
  have := erase_compression F a i
  omega

theorem preserves_closed {F : Finset (Finset I)} {i : I}
    (h : ∀ s ∈ F, s.erase i ∈ F) (a : I) :
    ∀ s ∈ Down.compression a F, s.erase i ∈ Down.compression a F := by
  intro s hs
  by_cases hai : i = a
  · subst i
    exact Down.erase_mem_compression_of_mem_compression hs
  rcases Down.mem_compression.mp hs with ⟨hm,he⟩ | ⟨hn,hi⟩
  · exact Down.mem_compression.mpr (Or.inl
      ⟨h s hm, by rw [erase_right_comm]; exact h _ he⟩)
  · have ha : a ∉ s := fun h' => hn ((insert_eq_of_mem h') ▸ hi)
    have h' := h _ hi
    rw [erase_insert_of_ne (Ne.symm hai)] at h'
    by_cases he : s.erase i ∈ F
    · exact Down.mem_compression.mpr (Or.inl ⟨he, by
        rw [erase_eq_of_notMem (by simp [ha])]; exact he⟩)
    · exact Down.mem_compression.mpr (Or.inr ⟨he,h'⟩)

theorem down_all (A : Finset I) (F : Finset (Finset I)) :
    ∃ B : Finset (Finset I), B.card = F.card ∧ B.vcDim ≤ F.vcDim ∧
      (∀ i, edges F i ≤ edges B i) ∧ ∀ i ∈ A, ∀ s ∈ B, s.erase i ∈ B := by
  induction A using Finset.induction_on with
  | empty => exact ⟨F,rfl,le_rfl,fun _ => le_rfl, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨B, hB, hvc, he, hc⟩ := ih
    refine ⟨Down.compression a B, (Down.card_compression _ _).trans hB,
      (vcDim_compress_le _ _).trans hvc, fun i => (he i).trans (edges_mono B a i), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact fun _ hs => Down.erase_mem_compression_of_mem_compression hs
    · exact preserves_closed (hc i hi) a

theorem edge_sum [Fintype I] (F : Finset (Finset I)) :
    (∑ i, edges F i) ≤ F.card * F.vcDim := by
  obtain ⟨B,hB,hvc,he,hc⟩ := down_all univ F
  have hsub (s : Finset I) (hs : s ∈ B) (t : Finset I) (ht : t ⊆ s) : t ∈ B := by
    have h : ∀ U : Finset I, s \ U ∈ B := by
      intro U
      induction U using Finset.induction_on with
      | empty => simpa using hs
      | @insert i U hi ih =>
        rw [show s \ insert i U = (s \ U).erase i by ext; simp; tauto]
        exact hc i (mem_univ _) _ ih
    simpa only [Finset.sdiff_sdiff_eq_self ht] using h (s \ t)
  have hc' (s : Finset I) (hs : s ∈ B) : s.card ≤ F.vcDim :=
    (shatters_of_forall_subset (hsub s hs)).card_le_vcDim.trans hvc
  calc
    (∑ i, edges F i) ≤ ∑ i, edges B i := sum_le_sum fun i _ => he i
    _ ≤ ∑ i, ∑ s ∈ B, if i ∈ s then 1 else 0 := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      unfold edges memberSubfamily
      exact (card_le_card inter_subset_left).trans card_image_le
    _ = ∑ s ∈ B, s.card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _s ∈ B, F.vcDim := sum_le_sum hc'
    _ = F.card * F.vcDim := by simp [hB]

end OMA.Packing

namespace OMA.Packing

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I]
  (S : Finset V) (f : V → Finset I)

def bucket (p : Finset I) := S.filter (fun x => f x = p)

def ambiguity (i : I) : ℕ := ∑ p : Finset I,
  if i ∈ p then 0 else min (bucket S f p).card (bucket S f (insert i p)).card

def layer (k : ℕ) : Finset (Finset I) :=
  univ.filter fun p => k < (bucket S f p).card

theorem card_count (N m : ℕ) (h : m ≤ N) :
    (∑ j ∈ range N, if j < m then (1 : ℕ) else 0) = m := by
  have he : (range N).filter (fun j => j < m) = range m := by
    ext j
    simp
    omega
  rw [← sum_filter, he]
  simp

theorem layer_sub (k : ℕ) : layer S f k ⊆ S.image f := by
  intro p hp
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hp).2)
  exact mem_image.mpr ⟨x, mem_filter.mp hx⟩

theorem sum_layer :
    (∑ k ∈ range S.card, (layer S f k).card) = S.card := by
  have hh : ∀ k, (layer S f k).card =
      ∑ p : Finset I, if k < (bucket S f p).card then 1 else 0 := by
    intro k
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rfl
  simp_rw [hh]
  rw [sum_comm]
  have h : ∀ p, (∑ k ∈ range S.card, if k < (bucket S f p).card then (1 : ℕ) else 0) =
      (bucket S f p).card := fun p => card_count _ _ (card_filter_le _ _)
  simp_rw [h]
  exact (card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ)
    (fun _ _ => mem_univ _)).symm

theorem ambiguity_eq (i : I) :
    ambiguity S f i = ∑ k ∈ range S.card, edges (layer S f k) i := by
  have hh (k : ℕ) : edges (layer S f k) i =
      ∑ p : Finset I, if i ∈ p then 0 else
        if k < min (bucket S f p).card (bucket S f (insert i p)).card then 1 else 0 := by
    unfold edges
    have area (F : Finset (Finset I)) : F.card = ∑ p : Finset I, if p ∈ F then 1 else 0 := by simp
    rw [area]
    apply sum_congr rfl
    intro p _
    by_cases hi : i ∈ p
    · simp [hi]
    · simp [hi, layer, and_comm]
  simp_rw [hh]
  rw [sum_comm]
  unfold ambiguity
  apply sum_congr rfl
  intro p _
  by_cases hi : i ∈ p
  · simp [hi]
  · simp only [if_neg hi]
    exact (card_count _ _ ((min_le_left _ _).trans (card_filter_le _ _))).symm

theorem ambiguity_sum :
    (∑ i, ambiguity S f i) ≤ S.card * (S.image f).vcDim := by
  simp_rw [ambiguity_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ range S.card, (layer S f k).card * (S.image f).vcDim := by
      apply sum_le_sum
      intro k _
      exact (edge_sum _).trans (Nat.mul_le_mul_left _ (vcDim_mono (layer_sub _ _ _)))
    _ = _ := by rw [← sum_mul, sum_layer]

end OMA.Packing

namespace OMA.Packing

open Finset
open scoped Classical

variable {T V : Type} [Fintype T] (obs : T → V → Prop)

noncomputable def loss (A : Finset V) (t : T) : ℕ :=
  min (A.filter (obs t)).card (A.filter (fun x => ¬ obs t x)).card

noncomputable def hit (x y : V) (t : T) : ℕ :=
  if obs t x ↔ obs t y then 0 else 1

omit [Fintype T] in
theorem loss_pair (A : Finset V) (x y : V) (hne : x ≠ y)
    (hx : x ∉ A) (hy : y ∉ A) (t : T) :
    loss obs A t + hit obs x y t ≤ loss obs (insert x (insert y A)) t := by
  classical
  have hxy : x ∉ insert y A := by simp [hne,hx]
  have hcount (p : V → Prop) [DecidablePred p] :
      ((insert x (insert y A)).filter p).card =
      (A.filter p).card + (if p y then 1 else 0) + (if p x then 1 else 0) := by
    have h₁ : x ∉ (insert y A).filter p := fun h => hxy (mem_filter.mp h).1
    have h₂ : y ∉ A.filter p := fun h => hy (mem_filter.mp h).1
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem h₁, filter_insert]
      split <;> simp [h₂]
    · rw [filter_insert]
      split <;> simp [h₂]
  unfold loss hit
  rw [hcount, hcount (fun a => ¬ obs t a)]
  by_cases h₁ : obs t x <;> by_cases h₂ : obs t y <;> simp [h₁,h₂] <;> omega

theorem loss_lower (A : Finset V) (q : ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Fintype.card T < q * ∑ t, hit obs x y t) :
    A.card * Fintype.card T ≤ Fintype.card T + 2 * q * ∑ t, loss obs A t := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : 1 < A.card
    · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
      let B := (A.erase x).erase y
      have hsub : B ⊂ A := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      have he : insert x (insert y B) = A := by
        rw [show insert y B = A.erase x from insert_erase (mem_erase.mpr ⟨hxy.symm, hy⟩),
          insert_erase hx]
      have hcard : A.card = B.card + 2 := by
        have h₁ := card_erase_add_one hx
        have h₂ := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hy⟩ : y ∈ A.erase x)
        unfold B
        omega
      have hrec := ih B hsub (fun u hu v hv => h u (hsub.1 hu) v (hsub.1 hv))
      have hm : (∑ t, loss obs B t) + (∑ t, hit obs x y t) ≤ ∑ t, loss obs A t := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro t _
        have he' := loss_pair obs B x y hxy (by simp [B]) (by simp [B]) t
        rwa [he] at he'
      have hq := Nat.mul_le_mul_left (2*q) hm
      rw [Nat.mul_add, Nat.mul_assoc 2 q (∑ t, hit obs x y t)] at hq
      have hh := h x hx y hy hxy
      rw [hcard, Nat.add_mul]
      omega
    · exact (Nat.mul_le_mul_right _ (le_of_not_gt ha)).trans (by simp)

end OMA.Packing
namespace OMA.Packing

open Finset
open scoped Classical

variable {T V I : Type} [Fintype T] [Fintype I] [DecidableEq I]
  (obs : T → V → Prop) (S : Finset V)

noncomputable def patterns (g : I → T) (x : V) : Finset I :=
  univ.filter (fun i => obs (g i) x)

omit [Fintype T] [DecidableEq I] in
theorem mem_patterns (g : I → T) (x : V) (i : I) :
    i ∈ patterns obs g x ↔ obs (g i) x := by simp [patterns]

noncomputable def dropped (g : I → T) (i : I) (x : V) : Finset I :=
  (patterns obs g x).erase i

omit [Fintype T] in
theorem branch (g : I → T) (i : I) (p : Finset I) (t : T) :
    loss obs (bucket S (dropped obs g i) p) t =
      if i ∈ p then 0 else
        min (bucket S (patterns obs (Function.update g i t)) p).card
          (bucket S (patterns obs (Function.update g i t)) (insert i p)).card := by
  classical
  by_cases hp : i ∈ p
  · have he : bucket S (dropped obs g i) p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hu : (patterns obs g x).erase i = p := (mem_filter.mp hx).2
      exact notMem_erase _ _ (hu.symm ▸ hp)
    simp [he,hp,loss]
  · let f := patterns obs (Function.update g i t)
    have hdel (x : V) : (f x).erase i = dropped obs g i x := by
      ext j
      by_cases he : j = i
      · simp [he, dropped]
      · simp [f, dropped, mem_patterns, he]
    have hit' (x : V) : i ∈ f x ↔ obs t x := by simp [f, mem_patterns]
    have h₁ : (bucket S (dropped obs g i) p).filter (obs t) =
        bucket S f (insert i p) := by
      ext x
      simp only [bucket, mem_filter, ← hdel, ← hit']
      constructor
      · rintro ⟨⟨h,e⟩,hx⟩
        exact ⟨h, by rw [← e, insert_erase hx]⟩
      · rintro ⟨h,e⟩
        exact ⟨⟨h, by rw [e,erase_insert hp]⟩, by rw [e]; simp⟩
    have h₂ : (bucket S (dropped obs g i) p).filter (fun x => ¬ obs t x) = bucket S f p := by
      ext x
      simp only [bucket, mem_filter, ← hdel, ← hit']
      constructor
      · rintro ⟨⟨h,e⟩,hx⟩
        exact ⟨h, by rwa [erase_eq_of_notMem hx] at e⟩
      · rintro ⟨h,e⟩
        exact ⟨⟨h, by rw [e,erase_eq_of_notMem hp]⟩, by rwa [e]⟩
    rw [if_neg hp, loss, h₁, h₂, min_comm]

theorem lower_for_coordinate (g : I → T) (i : I) (q : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Fintype.card T < q * ∑ t, hit obs x y t)
    (hsize : 2 * (S.image (dropped obs g i)).card ≤ S.card) :
    S.card * Fintype.card T ≤ 4 * q * ∑ t,
      ambiguity S (patterns obs (Function.update g i t)) i := by
  classical
  let f := dropped obs g i
  let A := S.image f
  have ha : S.card = ∑ p ∈ A, (bucket S f p).card :=
    card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem _)
  have hb : S.card * Fintype.card T ≤ A.card * Fintype.card T +
      2 * q * ∑ t, ambiguity S (patterns obs (Function.update g i t)) i := by
    calc
      S.card * Fintype.card T = ∑ p ∈ A, (bucket S f p).card * Fintype.card T := by
        rw [← sum_mul, ← ha]
      _ ≤ ∑ p ∈ A, (Fintype.card T + 2*q * ∑ t, loss obs (bucket S f p) t) := by
        apply sum_le_sum
        intro p _
        apply loss_lower
        intro x hx y hy
        exact h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      _ = A.card * Fintype.card T + 2*q * ∑ t, ∑ p ∈ A, loss obs (bucket S f p) t := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_comm]
      _ ≤ _ := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro t _
        unfold f
        simp_rw [branch]
        exact sum_le_sum_of_subset (subset_univ _)
  have hsmall : 2 * (A.card * Fintype.card T) ≤ S.card * Fintype.card T := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize
  simp only [mul_assoc] at hb ⊢
  omega

end OMA.Packing

namespace OMA.Packing

open Finset
open scoped Classical

variable {I V T : Type} [Fintype I] [DecidableEq I] [Fintype T]

def switch (i : I) : ((I → T) × T) ≃ ((I → T) × T) :=
  let swap := fun p : (I → T) × T => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨g,t⟩
    simp [swap]
  ⟨swap,swap,inv,inv⟩

theorem update_sum (i : I) (a : (I → T) → ℕ) :
    (∑ g : I → T, ∑ t, a (Function.update g i t)) = Fintype.card T * ∑ g, a g := by
  calc
    _ = ∑ p : (I → T) × T, a ((switch i p).1) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ p : (I → T) × T, a p.1 := Equiv.sum_comp (switch i) (fun p => a p.1)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_sum]

theorem pack_inequality [Nonempty T] (obs : T → V → Prop) (S : Finset V)
    (hs : 0 < S.card) (q d : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Fintype.card T < q * ∑ t, hit obs x y t)
    (hsize : ∀ g : I → T, ∀ i : I, 2 * (S.image (dropped obs g i)).card ≤ S.card)
    (hvc : ∀ g : I → T, (S.image (patterns obs g)).vcDim ≤ d) :
    Fintype.card I ≤ 4 * q * d := by
  classical
  let M := Fintype.card (I → T)
  let W := Fintype.card T
  have hcoord (i : I) :
      M * (S.card * W) ≤ 4 * q * (W * ∑ g : I → T, ambiguity S (patterns obs g) i) := by
    have hsum := sum_le_sum (s := (univ : Finset (I → T)))
      (fun g _ => lower_for_coordinate obs S g i q h (hsize g i))
    rw [sum_const, card_univ, smul_eq_mul, ← mul_sum,
      update_sum i (fun g => ambiguity S (patterns obs g) i)] at hsum
    exact hsum
  have htot : Fintype.card I * (M * (S.card * W)) ≤
      4 * q * (W * (M * (S.card * d))) := by
    calc
      _ = ∑ _i : I, M * (S.card * W) := by simp
      _ ≤ ∑ i : I, 4*q * (W * ∑ g : I → T, ambiguity S (patterns obs g) i) :=
        sum_le_sum fun i _ => hcoord i
      _ = 4*q * (W * ∑ g : I → T, ∑ i, ambiguity S (patterns obs g) i) := by
        rw [← mul_sum, ← mul_sum, sum_comm]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        have hsum := sum_le_sum (s := (univ : Finset (I → T))) (fun g _ =>
          (ambiguity_sum S (patterns obs g)).trans (Nat.mul_le_mul_left _ (hvc g)))
        rw [sum_const, card_univ, smul_eq_mul] at hsum
        exact hsum
  have hw : 0 < W := Fintype.card_pos
  have hm : 0 < M := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hm (Nat.mul_pos hs hw))
  exact htot.trans_eq (by ring)

end OMA.Packing

namespace OMA.Packing

open OMA.Patterns OMA.Crossing Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ}

def Profile (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ A : Set (Fin n), 0 < A.ncard →
    (outside G A).ncard ≤ d * (A.ncard * (1 + Nat.log 2 A.ncard))

theorem height_mono {x y : ℕ} (h : x ≤ y) : height x ≤ height y :=
  Nat.add_le_add_left (Nat.log_mono_right h) _

theorem image_plain {α : Type} [DecidableEq α] (S A : Finset (Fin n))
    (f : Fin n → α) 
    (hf : ∀ x y, (∀ i ∈ A, G.Adj i x ↔ G.Adj i y) → f x = f y) :
    (S.image f).card ≤ A.card + (outside G (A : Set (Fin n))).ncard := by
  classical
  let U : Set (Fin n) := A
  let B := outside G U
  have hex : ∀ s : B, ∃ y : Fin n, y ∉ U ∧ ∀ x : U, x ∈ s.val ↔ G.Adj x.val y :=
    fun s => s.property
  choose rep _ htr using hex
  have hsub : S.image f ⊆ (A.image f) ∪ (univ.image (fun s : B => f (rep s))) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    by_cases h : x ∈ A
    · exact mem_union_left _ (mem_image_of_mem f h)
    let s : B := ⟨{i | G.Adj i.val x}, x, h, fun _ => Iff.rfl⟩
    refine mem_union_right _ (mem_image.mpr ⟨s, mem_univ s, hf _ _ ?_⟩)
    intro i hi
    exact (htr s ⟨i,hi⟩).symm
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ (A.image f).card + (univ.image (fun s : B => f (rep s))).card := card_union_le _ _
    _ ≤ A.card + (univ : Finset B).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by rw [card_univ,Set.fintypeCard_eq_ncard]

theorem image_test {α : Type} [DecidableEq α] (hp : Profile G d) (S A : Finset (Fin n))
    (f : Fin n → α) (hA : A.Nonempty)
    (hf : ∀ x y, (∀ i ∈ A, G.Adj i x ↔ G.Adj i y) → f x = f y) :
    (S.image f).card ≤ (d+1) * height A.card * A.card := by
  have hu : (A : Set (Fin n)).ncard = A.card := Set.ncard_coe_finset _
  have hb := hp A (by rw [hu]; exact card_pos.mpr hA)
  rw [hu] at hb
  calc
    _ ≤ _ := image_plain S A f hf
    _ ≤ A.card * height A.card + d * (A.card * height A.card) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (height_pos _)) hb
    _ = _ := by ring

theorem vc_estimate (a m : ℕ) (ha : 0 < a)
    (h : 2 ^ m ≤ a * height m * m) : m ≤ 48 * a := by
  by_cases hm : m < 4
  · omega
  have hp : 0 < m := by omega
  have hl : height m ≤ m := by
    have := Nat.log_lt_self 2 hp.ne'
    unfold height
    omega
  have h' : m ^ 3 ≤ 48 * a * m ^ 2 := by
    calc
      m ^ 3 ≤ (2 * (m + 1 - 3)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * (m + 1 - 3) ^ 3 := by rw [mul_pow]; rfl
      _ ≤ 8 * m.descFactorial 3 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ = 48 * m.choose 3 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num; ring
      _ ≤ 48 * (2 ^ m) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ ≤ 48 * (a * m * m) :=
        Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)))
      _ = _ := by ring
  rw [show m ^ 3 = m * m ^ 2 by ring] at h'
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

variable {I T : Type} [Fintype I] [DecidableEq I] (test : T → Fin n)

noncomputable def observe (G : SimpleGraph (Fin n)) (t : T) (x : Fin n) :=
  G.Adj (test t) x

theorem vc_profile (hp : Profile G d) (S : Finset (Fin n)) (g : I → T) :
    (S.image (patterns (observe test G) g)).vcDim ≤ 48 * (d+1) := by
  classical
  unfold Finset.vcDim
  apply Finset.sup_le
  intro U hu
  rw [mem_shatterer, shatters_iff, image_image] at hu
  by_cases hem : U.Nonempty
  · let A := U.image (fun i => test (g i))
    have hA : A.Nonempty := hem.image _
    have hle : A.card ≤ U.card := card_image_le
    let f := fun x => U ∩ patterns (observe test G) g x
    have hf : ∀ x y, (∀ i ∈ A, G.Adj i x ↔ G.Adj i y) → f x = f y := by
      intro x y he
      ext i
      by_cases hi : i ∈ U
      · simp only [f, mem_inter, hi, true_and, mem_patterns, observe]
        exact he _ (mem_image_of_mem _ hi)
      · simp [f, hi]
    have hcard := image_test hp S A f hA hf
    have hu' : S.image f = U.powerset := hu
    rw [hu',card_powerset] at hcard
    apply vc_estimate _ _ (Nat.succ_pos _)
    exact hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (height_mono hle)) hle)
  · rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    exact Nat.zero_le _

end OMA.Packing

namespace OMA.Packing

open OMA.Crossing Finset
open scoped Classical

variable {n d : ℕ} {G : SimpleGraph (Fin n)}

def Scale (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty →
    A.card + (OMA.Patterns.outside G (A : Set (Fin n))).ncard ≤ r * A.card

theorem bound_dropped {r : ℕ} {T I : Type} [Fintype I] [DecidableEq I]
    (test : T → Fin n) (hp : Scale G r) (S : Finset (Fin n)) (g : I → T) (i : I) :
    (S.image (dropped (observe test G) g i)).card ≤ r * Fintype.card I := by
  let A := univ.image (fun j => test (g j))
  have ha : A.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ i)⟩
  have hi : A.card ≤ Fintype.card I := (card_image_le.trans_eq (card_univ))
  have hf : ∀ x y, (∀ j ∈ A, G.Adj j x ↔ G.Adj j y) →
      dropped (observe test G) g i x = dropped (observe test G) g i y := by
    intro x y hxy
    unfold dropped
    congr 1
    ext j
    rw [mem_patterns, mem_patterns]
    exact hxy _ (mem_image_of_mem _ (mem_univ j))
  exact (image_plain S A _ hf).trans ((hp A ha).trans (Nat.mul_le_mul_left r hi))

theorem pack_weight {r : ℕ} (hr : Scale G r) {S : Finset (Fin n)} (hp : Profile G d) (hs : 1 < S.card)
    (w : Fin n → ℕ) {q : ℕ} (_hq : 0 < q)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → weight w < q * price w (splits G) (x,y)) :
    S.card < 2 * (r *
      (4 * q * (48 * (d+1)) + 1)) := by
  classical
  let T := Σ i : Fin n, Fin (w i)
  let test : T → Fin n := fun t => t.1
  have hcard : Fintype.card T = weight w := by
    simp [T, Fintype.card_sigma, weight]
  have hw : 0 < weight w := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
    have he : price w (splits G) (x,y) ≤ weight w :=
      sum_le_sum fun j _ => by split <;> simp
    by_contra! hbad
    have hp' : price w (splits G) (x,y) = 0 := by omega
    have hf := hsep x hx y hy hxy
    rw [hp', Nat.mul_zero] at hf
    omega
  let _ : Nonempty T := Fintype.card_pos_iff.mp (hcard.symm ▸ hw)
  have hhit (x y : Fin n) :
      (∑ t : T, hit (observe test G) x y t) = price w (splits G) (x,y) := by
    rw [Fintype.sum_sigma]
    unfold price
    apply sum_congr rfl
    intro j _
    by_cases hh : G.Adj j x ↔ G.Adj j y
    · have hn : ¬ splits G j (x,y) := fun h => h hh
      simp [hit, observe, test, hh, hn]
    · have hn : splits G j (x,y) := hh
      simp [hit, observe, test, hh, hn]
  let m := 4 * q * (48 * (d+1)) + 1
  by_contra! hbad
  have hobs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Fintype.card T < q * ∑ t, hit (observe test G) x y t := by
    intro x hx y hy hxy
    rw [hhit, hcard]
    exact hsep x hx y hy hxy
  have hsize : ∀ g : Fin m → T, ∀ i : Fin m,
      2 * (S.image (dropped (observe test G) g i)).card ≤ S.card := by
    intro g i
    have h := bound_dropped test hr S g i
    rw [Fintype.card_fin] at h
    exact (Nat.mul_le_mul_left 2 h).trans hbad
  have hvc := fun g : Fin m → T => vc_profile test hp S g
  have hcontra := pack_inequality (observe test G) S (by omega) q _ hobs hsize hvc
  rw [Fintype.card_fin] at hcontra
  exact Nat.not_succ_le_self _ hcontra

theorem pack_cheap_general {r : ℕ} (hr : 0 < r) (hscale : Scale G r) (hp : Profile G d) :
    Cheap G (4 * r * (4 * (48 * (d+1)) + 1)) := by
  classical
  intro S hs w
  let a := 48 * (d+1)
  let D := 4 * r * (4 * a + 1)
  have hd : 0 < D := by unfold D; positivity
  by_cases hsmall : S.card ≤ D
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
    refine ⟨x, hx, y, hy, hxy, Nat.mul_le_mul hsmall ?_⟩
    exact sum_le_sum (fun i _ => by split <;> simp)
  let q := S.card / D + 1
  have hq : 0 < q := Nat.succ_pos _
  have hm : S.card ≤ D * q := by
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    have hmod := Nat.mod_lt S.card hd
    have hdiv := Nat.mod_add_div S.card D
    omega
  have hq' : D * q ≤ 2 * S.card := by
    unfold q
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mod_add_div S.card D
    omega
  by_contra! hn
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → weight w < q * price w (splits G) (x,y) := by
    intro x hx y hy hxy
    by_contra! hbad
    apply (hn x hx y hy hxy).not_ge
    exact (Nat.mul_le_mul_right _ hm).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbad)
  have h := pack_weight hscale hp hs w hq hsep
  have hm' : 2 * S.card < D * q := by
    calc
      2 * S.card < 2 * (2 * (r * (4*q*a + 1))) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ ≤ 2 * (2 * (r * (4*q*a + q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hq _)))
      _ = D * q := by unfold D; ring
  exact hm'.not_ge hq'

theorem pack_cheap (hp : Profile G d) :
    Cheap G (4 * ((d+1) * height n) * (4 * (48 * (d+1)) + 1)) := by
  refine pack_cheap_general (Nat.mul_pos (Nat.succ_pos _) (height_pos n)) ?_ hp
  intro A ha
  have hu : (A : Set (Fin n)).ncard = A.card := Set.ncard_coe_finset _
  have hb := hp A (by rw [hu]; exact card_pos.mpr ha)
  rw [hu] at hb
  have hl : 1 + Nat.log 2 A.card ≤ height n :=
    height_mono (by simpa using A.card_le_univ)
  calc
    _ ≤ A.card * height n + d * (A.card * height n) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (height_pos _))
        (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)))
    _ = _ := by ring

end OMA.Packing

namespace OMA.Packing

open OMA.LogTree OMA.Patterns OMA.Crossing

theorem cubic {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C) :
    ∃ k : ℕ, Encoding C (fun n => k * (1 + Nat.log 2 n) ^ 3) := by
  obtain ⟨d,htr⟩ := trace_of_count C hh hs
  let c := 4 * (d+1) * (4 * (48 * (d+1)) + 1)
  let f (n : ℕ) := (height n + 1) * (1 + height n * (3 * (c * height n) + 1))
  have he : Encoding C (fun n => 3 * f n + 2) := by
    apply encode_trees
    intro n G hG
    have hcheap : Cheap G (c * height n) := by
      rw [show c * height n = 4 * ((d+1) * height n) * (4 * (48 * (d+1)) + 1) by unfold c; ring]
      exact pack_cheap (G := G) (d := d) (htr n G hG)
    exact trees_of_cheap G hcheap
  obtain ⟨dec,h⟩ := he
  refine ⟨6 * (3*c + 2) + 2, dec, ?_⟩
  intro n G hG
  obtain ⟨label,hlen,hdec⟩ := h n G hG
  refine ⟨label, ?_, hdec⟩
  intro v
  apply (hlen v).trans
  let x := height n
  have hx : 1 ≤ x := height_pos n
  have hx2 : x ≤ x ^ 2 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 2)
  have hx3 : 1 ≤ x ^ 3 := Nat.pow_pos (height_pos n)
  have h₁ : x+1 ≤ 2*x := by omega
  have h₂ : 1 + x * (3 * (c * x) + 1) ≤ (3*c + 2) * x^2 := by nlinarith
  calc
    _ ≤ 3 * (2 * x * ((3*c + 2) * x^2)) + 2 * x^3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)) (by omega)
    _ = (6 * (3*c + 2) + 2) * x^3 := by ring

end OMA.Packing

namespace OMA.Patterns

open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Set (Fin n))

def copies : Set (SimpleGraph A) :=
  Set.range fun e : Equiv.Perm A => G.comap (fun i : A => (e i).val)

theorem many_extensions {C : GraphClass} (hh : IsHereditary C)
    (hG : G ∈ C n) (k : ℕ) :
    (copies G A).ncard * (outside G A).ncard.descFactorial k ≤
      (C (A.ncard + k)).ncard := by
  classical
  let B := outside G A
  have hex : ∀ s : B, ∃ y, y ∉ A ∧ ∀ x : A, x ∈ s.val ↔ G.Adj x.val y :=
    fun s => s.property
  choose rep hrep htrace using hex
  have hi : Function.Injective rep := by
    intro s t h
    apply Subtype.ext
    ext x
    rw [htrace s x, htrace t x, h]
  let D := copies G A
  have hperm : ∀ H : D, ∃ e : Equiv.Perm A,
      G.comap (fun i : A => (e i).val) = H.val := fun H => H.property
  choose perm hperm' using hperm
  let e : A ≃ Fin A.ncard := Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard _)
  let f (p : D × (Fin k ↪ B)) : (A ⊕ Fin k) ↪ Fin n :=
    ⟨Sum.elim (fun x : A => (perm p.1 x).val) (fun i => rep (p.2 i)), by
      intro i j h
      cases i with
      | inl x =>
        cases j with
        | inl y => exact congrArg Sum.inl ((perm p.1).injective (Subtype.ext h))
        | inr j =>
          change (perm p.1 x).val = rep (p.2 j) at h
          exact (hrep (p.2 j) (h ▸ (perm p.1 x).property)).elim
      | inr i =>
        cases j with
        | inl y =>
          change rep (p.2 i) = (perm p.1 y).val at h
          exact (hrep (p.2 i) (h.symm ▸ (perm p.1 y).property)).elim
        | inr j => exact congrArg Sum.inr (p.2.injective (hi h))⟩
  let u : (A ⊕ Fin k) ≃ Fin (A.ncard + k) :=
    (Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv
  let g (p : D × (Fin k ↪ B)) := u.symm.toEmbedding.trans (f p)
  let out (p : D × (Fin k ↪ B)) : C (A.ncard + k) :=
    ⟨G.comap (g p), hh _ _ (g p) G hG⟩
  have hinj : Function.Injective out := by
    rintro ⟨H,p⟩ ⟨J,q⟩ h
    have hh' : H = J := by
      apply Subtype.ext
      rw [← hperm' H, ← hperm' J]
      ext x y
      have he := congrArg (fun K : C (A.ncard + k) =>
        K.val.Adj (u (Sum.inl x)) (u (Sum.inl y))) h
      simp [out, SimpleGraph.comap, g] at he
      exact he
    subst J
    apply congrArg (Prod.mk H)
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    ext x
    obtain ⟨z,rfl⟩ := (perm H).surjective x
    change perm H z ∈ (p i).val ↔ perm H z ∈ (q i).val
    rw [htrace (p i), htrace (q i)]
    have he := congrArg (fun K : C (A.ncard + k) =>
      K.val.Adj (u (Sum.inl z)) (u (Sum.inr i))) h
    simp [out, SimpleGraph.comap, g] at he
    exact he
  have hcard := Fintype.card_le_of_injective out hinj
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
    Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at hcard
  exact hcard

theorem count_core {c a b r k q : ℕ}
    (hc : 0 < c) (hk : 0 < k) (hak : a ≤ k)
    (hbase : a.factorial ≤ r * q ^ k)
    (h : r * b.descFactorial k ≤ (a+k).factorial * c ^ (a+k)) :
    b ≤ (2 * q * c^2 + 1) * k := by
  have hdiv : b + 1 - k ≤ 2 * q * c ^ 2 * k := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
    calc
      a.factorial * (b + 1 - k) ^ k ≤ r * q ^ k * b.descFactorial k :=
        Nat.mul_le_mul hbase (Nat.pow_sub_le_descFactorial b k)
      _ = r * b.descFactorial k * q ^ k := by ring
      _ ≤ (a+k).factorial * c ^ (a+k) * q ^ k := Nat.mul_le_mul_right _ h
      _ = a.factorial * (a+1).ascFactorial k * c ^ (a+k) * q ^ k := by
        rw [Nat.factorial_mul_ascFactorial]
      _ ≤ a.factorial * (2*k) ^ k * (c ^ 2) ^ k * q ^ k := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _
            ((Nat.ascFactorial_le_pow_add a k).trans (Nat.pow_le_pow_left (by omega) _))
        · rw [← pow_mul]
          exact Nat.pow_le_pow_right hc (by omega)
      _ = a.factorial * (2 * q * c ^ 2 * k) ^ k := by
        rw [mul_assoc _ _ (q ^ k), mul_assoc a.factorial, ← mul_pow, ← mul_pow]
        congr 2
        ring
  rw [add_mul, one_mul]
  omega

theorem core_bound {C : GraphClass} (hh : IsHereditary C) (hG : G ∈ C n)
    {c : ℕ} (hc : 0 < c) (hsmall : ∀ m, (C m).ncard ≤ m.factorial * c ^ m)
    {q k : ℕ} (hk : 0 < k) (hak : A.ncard ≤ k)
    (hbase : A.ncard.factorial ≤ (copies G A).ncard * q ^ k) :
    (outside G A).ncard ≤ (2 * q * c^2 + 1) * k :=
  count_core hc hk hak hbase ((many_extensions G A hh hG k).trans (hsmall _))

end OMA.Patterns

namespace OMA.Patterns

open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Set (Fin n))

def symmetries : Set (Equiv.Perm A) :=
  {p | ∀ x y : A, G.Adj (p x).val (p y).val ↔ G.Adj x.val y.val}

theorem orbit_ineq :
    A.ncard.factorial ≤ (copies G A).ncard * (symmetries G A).ncard := by
  classical
  let D := copies G A
  let graph (p : Equiv.Perm A) := G.comap (fun i : A => (p i).val)
  let form (p : Equiv.Perm A) : D := ⟨graph p, p, rfl⟩
  have hchoice : ∀ H : D, ∃ p, graph p = H.val := fun H => H.property
  choose rep hr using hchoice
  let aut (p : Equiv.Perm A) := (rep (form p)).symm.trans p
  have ha (p : Equiv.Perm A) : aut p ∈ symmetries G A := by
    intro x y
    have hp : graph (rep (form p)) = graph p := hr _
    have he := congrArg (fun H : SimpleGraph A =>
      H.Adj ((rep (form p)).symm x) ((rep (form p)).symm y)) hp.symm
    simp [graph,SimpleGraph.comap] at he
    exact he
  let f : Equiv.Perm A → D × (symmetries G A) :=
    fun p => (form p, ⟨aut p,ha p⟩)
  have hi : Function.Injective f := by
    intro p q h
    have he : form p = form q := congrArg Prod.fst h
    have he' : aut p = aut q := congrArg (fun z : D × (symmetries G A) => z.2.val) h
    apply Equiv.ext
    intro x
    have hx := DFunLike.congr_fun he' (rep (form q) x)
    simp [aut,he] at hx
    exact hx
  have hcard := Fintype.card_le_of_injective f hi
  rw [Fintype.card_perm, Fintype.card_prod, Set.fintypeCard_eq_ncard,
    Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at hcard
  exact hcard

def LinearProfile (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ A : Set (Fin n), 0 < A.ncard → (outside G A).ncard ≤ d * A.ncard

def HasCores (C : GraphClass) : Prop :=
  ∃ K q : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n →
    ∀ A : Set (Fin n), 0 < A.ncard →
      ∃ (U : Set (Fin n)) (k : ℕ), 0 < k ∧ U.ncard ≤ k ∧
        (symmetries G U).ncard ≤ q ^ k ∧
        (outside G A).ncard * k ≤ K * A.ncard * ((outside G U).ncard + k)

theorem linear_of_cores {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C)
    (hcore : HasCores C) : ∃ d : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n → LinearProfile G d := by
  obtain ⟨c,hc,hsmall⟩ := small_nat hs
  obtain ⟨K,q,h⟩ := hcore
  refine ⟨K * (2*q*c^2+2), ?_⟩
  intro n G hG A hA
  obtain ⟨U,k,hk,hu,hq,hsize⟩ := h n G hG A hA
  have hbound := core_bound G U hh hG hc hsmall hk hu
    ((orbit_ineq G U).trans (Nat.mul_le_mul_left _ hq))
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ ≤ _ := hsize
    _ ≤ K * A.ncard * ((2*q*c^2+1) * k + k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hbound _)
    _ = _ := by ring

end OMA.Patterns

namespace OMA.Packing

open OMA.Patterns OMA.Crossing OMA.LogTree

theorem cheap_of_linear {d n : ℕ} {G : SimpleGraph (Fin n)} (h : LinearProfile G d) :
    Cheap G (4 * (d+1) * (4 * (48 * (d+1)) + 1)) := by
  have hp : Profile G d := by
    intro A ha
    exact (h A ha).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
      (height_pos A.ncard)))
  refine pack_cheap_general (Nat.succ_pos d) ?_ hp
  intro A ha
  have hu : (A : Set (Fin n)).ncard = A.card := Set.ncard_coe_finset _
  have hb := h A (by rw [hu]; exact Finset.card_pos.mpr ha)
  rw [hu] at hb
  rw [add_mul,one_mul]
  omega

theorem quadratic_of_linear {C : GraphClass} {d : ℕ}
    (h : ∀ n (G : SimpleGraph (Fin n)), G ∈ C n → LinearProfile G d) :
    ∃ k : ℕ, Encoding C (fun n => k * (1 + Nat.log 2 n) ^ 2) := by
  let c := 4 * (d+1) * (4 * (48 * (d+1)) + 1)
  let f (n : ℕ) := (height n + 1) * (1 + height n * (3 * c + 1))
  have he : Encoding C (fun n => 3 * f n + 2) :=
    encode_trees (budget := f) (fun n G hG => trees_of_cheap G (cheap_of_linear (h n G hG)))
  obtain ⟨dec,he'⟩ := he
  refine ⟨6 * (3*c + 2) + 2, dec, ?_⟩
  intro n G hG
  obtain ⟨label,hlen,hdec⟩ := he' n G hG
  refine ⟨label, ?_, hdec⟩
  intro v
  apply (hlen v).trans
  let x := height n
  have hx : 1 ≤ x := height_pos n
  have hx2 : 1 ≤ x ^ 2 := Nat.pow_pos (height_pos n)
  have h₁ : x+1 ≤ 2*x := by omega
  have h₂ : 1 + x * (3 * c + 1) ≤ (3*c + 2) * x := by nlinarith
  calc
    _ ≤ 3 * (2 * x * ((3*c + 2) * x)) + 2 * x^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)) (by omega)
    _ = (6 * (3*c + 2) + 2) * x^2 := by ring

theorem quadratic_of_cores {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C)
    (hcore : HasCores C) :
    ∃ k : ℕ, Encoding C (fun n => k * (1 + Nat.log 2 n) ^ 2) := by
  obtain ⟨_,h⟩ := linear_of_cores hh hs hcore
  exact quadratic_of_linear h

end OMA.Packing

namespace OMA.Core

open Finset
open scoped Classical

variable {X V : Type} [DecidableEq X] [DecidableEq V]

def marks (E : Finset V) (f : V → Finset X) (Y : Finset X) :=
  (E.image (fun e => f e ∩ Y)).erase ∅

omit [DecidableEq V] in
theorem mark_minimal (E : Finset V) (f : V → Finset X) (A : Finset X)
    (M : ℕ) (ha : A.Nonempty) (hd : M * A.card ≤ (marks E f A).card) :
    ∃ U ⊆ A, U.Nonempty ∧ M * U.card ≤ (marks E f U).card ∧
      ∀ W, W ⊂ U → W.Nonempty → (marks E f W).card < M * W.card := by
  let s := A.powerset.filter fun W => W.Nonempty ∧ M * W.card ≤ (marks E f W).card
  have h : s.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset_self _, ha, hd⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image s Finset.card h
  obtain ⟨hu, hu', hle⟩ := mem_filter.mp hU
  refine ⟨U, mem_powerset.mp hu, hu', hle, ?_⟩
  intro W hw hne
  by_contra! hh
  exact (card_lt_card hw).not_ge (hmin W (mem_filter.mpr ⟨mem_powerset.mpr
    (hw.1.trans (mem_powerset.mp hu)), hne, hh⟩))

theorem choose_edges (E : Finset V) (f : V → Finset X) (U : Finset X) (M : ℕ)
    (h : M * U.card ≤ (marks E f U).card) :
    ∃ B ⊆ E, B.card = M * U.card ∧
      (∀ e ∈ B, (f e ∩ U).Nonempty) ∧ Set.InjOn (fun e => f e ∩ U) (↑B : Set V) := by
  classical
  obtain ⟨W,hw,hcard⟩ := exists_subset_card_eq h
  have hc : ∀ w : W, ∃ e ∈ E, f e ∩ U = w.val := by
    intro w
    exact mem_image.mp (mem_erase.mp (hw w.property)).2
  choose r hr hr' using hc
  have rinj : Function.Injective r := by
    intro i j he
    apply Subtype.ext
    rw [← hr' i, ← hr' j, he]
  refine ⟨univ.image r, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hr i
  · rw [card_image_of_injective _ rinj, card_univ, Fintype.card_coe, hcard]
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    rw [hr']
    exact nonempty_iff_ne_empty.mpr (mem_erase.mp (hw i.property)).1
  · intro e he e' he' h
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he'
    change f (r i) ∩ U = f (r j) ∩ U at h
    rw [hr', hr'] at h
    exact congrArg r (Subtype.ext h)

omit [DecidableEq V] in
theorem orient (E : Finset V) (f : V → Finset X) (U : Finset X) (M : ℕ)
    (hmin : ∀ W, W ⊂ U → W.Nonempty → (marks E f W).card < M * W.card)
    (B : Finset V) (hB : B ⊆ E) (hb : B.card = M * U.card)
    (hne : ∀ e ∈ B, (f e ∩ U).Nonempty)
    (hinj : Set.InjOn (fun e => f e ∩ U) (↑B : Set V)) :
    ∃ g : B → X × Fin M, Function.Injective g ∧
      (∀ e, (g e).1 ∈ f e.val ∩ U) ∧
      ∀ W, W ⊂ U → W.Nonempty →
        ∃ e : B, (g e).1 ∈ W ∧ ¬ (f e.val ∩ U ⊆ W) := by
  classical
  let H (e : B) := f e.val ∩ U
  let slots (e : B) := H e ×ˢ (univ : Finset (Fin M))
  have hall_aux (T : Finset ↥B) (W : Finset X) (hw : W ⊆ U)
      (he : ∀ e ∈ T, H e ⊆ W) : T.card ≤ (marks E f W).card := by
    have hi : Function.Injective H := fun x y h => Subtype.ext (hinj x.property y.property h)
    rw [← card_image_of_injective T hi]
    apply card_le_card
    intro a ha
    obtain ⟨e,h₁,rfl⟩ := mem_image.mp ha
    apply mem_erase.mpr
    refine ⟨(hne _ e.property).ne_empty, mem_image.mpr ⟨e.val,hB e.property,?_⟩⟩
    exact Subset.antisymm (inter_subset_inter Subset.rfl hw)
      (subset_inter inter_subset_left (he _ h₁))
  have hall : ∀ T : Finset ↥B, T.card ≤ (T.biUnion slots).card := by
    intro T
    by_cases hT : T.Nonempty
    · let W := T.biUnion H
      have hw : W ⊆ U := biUnion_subset.mpr (fun _ _ => inter_subset_right)
      have he : ∀ e ∈ T, H e ⊆ W := fun e h => subset_biUnion_of_mem H h
      have hwne : W.Nonempty := by
        obtain ⟨e,he'⟩ := hT
        exact (hne e e.property).mono (he _ he')
      have heq : T.biUnion slots = W ×ˢ (univ : Finset (Fin M)) := by
        ext p
        simp [slots,W]
      rw [heq, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
      rcases eq_or_ssubset_of_subset hw with heq' | hw'
      · rw [heq', ← hb, ← Fintype.card_coe B]
        exact card_le_univ T
      · exact (hall_aux T W hw he).trans (hmin W hw' hwne).le
    · simp [not_nonempty_iff_eq_empty.mp hT]
  obtain ⟨g,hgi,hgs⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp hall
  have hg (e : B) : (g e).1 ∈ H e := (mem_product.mp (hgs e)).1
  refine ⟨g,hgi,hg,?_⟩
  intro W hw hwne
  by_contra! hbad
  let T := univ.filter fun e : B => (g e).1 ∈ W
  have hle := (hall_aux T W hw.1 (fun e he => hbad e (mem_filter.mp he).2)).trans_lt
    (hmin W hw hwne)
  let R := U ×ˢ (univ : Finset (Fin M))
  have heq : univ.image g = R := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp (hg e)).2, mem_univ _⟩
    · simp [R,card_image_of_injective _ hgi,hb,Nat.mul_comm]
  have hsub : W ×ˢ (univ : Finset (Fin M)) ⊆ T.image g := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_product.mp hp
    have hmem : p ∈ univ.image g := heq.symm ▸ mem_product.mpr ⟨hw.1 hp,hp'⟩
    obtain ⟨e,h₁,rfl⟩ := mem_image.mp hmem
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨h₁,hp⟩,rfl⟩
  have hlo := (card_le_card hsub).trans card_image_le
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at hlo
  exact hle.not_ge hlo

end OMA.Core

namespace OMA.Core

open Finset
open scoped Classical

variable {X V : Type} [DecidableEq X] [DecidableEq V]

def Reaches (U : Finset X) (r : X) (g : V → X) (P : Finset (V × X)) : Prop :=
  ∀ Q : X → Prop, Q r → (∀ p ∈ P, Q (g p.1) → Q p.2) → ∀ x ∈ U, Q x

theorem reaching (U : Finset X) (r : X) (hr : r ∈ U) (g : V → X)
    (H : V → Finset X)
    (h : ∀ W, W ⊂ U → W.Nonempty → ∃ e, g e ∈ W ∧ ¬ (H e ⊆ W))
    (hh : ∀ e, H e ⊆ U) :
    ∃ P : Finset (V × X), P.card < U.card ∧
      (∀ p ∈ P, p.2 ∈ H p.1) ∧ Reaches U r g P := by
  classical
  suffices aux : ∀ (s : ℕ) (W : Finset X), r ∈ W → W ⊆ U → U.card ≤ W.card + s →
      ∀ P : Finset (V × X), P.card < W.card →
      (∀ p ∈ P, p.2 ∈ H p.1) → Reaches W r g P →
      ∃ P : Finset (V × X), P.card < U.card ∧
        (∀ p ∈ P, p.2 ∈ H p.1) ∧ Reaches U r g P by
    refine aux U.card {r} (by simp) (singleton_subset_iff.mpr hr)
      (by simp) ∅ (by simp) (by simp) ?_
    intro Q hQ _ x hx
    exact (mem_singleton.mp hx).symm ▸ hQ
  intro s
  induction s with
  | zero =>
    intro W _ hw hc P hp hp' hP
    have he := eq_of_subset_of_card_le hw (by simpa using hc)
    subst W
    exact ⟨P,hp,hp',hP⟩
  | succ s ih =>
    intro W hr' hw hc P hp hp' hP
    rcases eq_or_ssubset_of_subset hw with he|hw'
    · subst W; exact ⟨P,hp,hp',hP⟩
    obtain ⟨e,he,he'⟩ := h W hw' ⟨r,hr'⟩
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he'
    have hc' := card_insert_of_notMem hx'
    refine ih (insert x W) (mem_insert_of_mem hr') (insert_subset (hh e hx) hw)
      (by omega) (insert (e,x) P) (by have := card_insert_le (e,x) P; omega) ?_ ?_
    · intro p hpp
      rcases mem_insert.mp hpp with rfl | hm
      · exact hx
      · exact hp' _ hm
    · intro Q hQ hstep y hy
      have ha := hP Q hQ (fun p hm => hstep p (mem_insert_of_mem hm))
      rcases mem_insert.mp hy with rfl|hm
      · exact hstep (e,y) (mem_insert_self _ _) (ha _ he)
      · exact ha _ hm

theorem selected (E : Finset V) (f : V → Finset X) (A : Finset X)
    (M : ℕ) (ha : A.Nonempty) (hd : M * A.card ≤ (marks E f A).card) :
    ∃ U ⊆ A, U.Nonempty ∧ ∃ B ⊆ E, B.card = M * U.card ∧
      Set.InjOn (fun e => f e ∩ U) (↑B : Set V) ∧
      ∃ (r : X) (g : B → X × Fin M) (P : Finset (↥B × X)),
        r ∈ U ∧ Function.Injective g ∧ (∀ e, (g e).1 ∈ f e.val ∩ U) ∧
        P.card < U.card ∧ (∀ p ∈ P, p.2 ∈ f p.1.val ∩ U) ∧
        Reaches U r (fun e => (g e).1) P := by
  obtain ⟨U,hu,hne,hc,hmin⟩ := mark_minimal E f A M ha hd
  obtain ⟨B,hb,hcb,heb,hi⟩ := choose_edges E f U M hc
  obtain ⟨g,hg,hg',hw⟩ := orient E f U M hmin B hb hcb heb hi
  obtain ⟨r,hr⟩ := hne
  obtain ⟨P,hp,hp',hP⟩ := reaching U r hr (fun e => (g e).1)
    (fun e => f e.val ∩ U) hw (fun _ => inter_subset_right)
  exact ⟨U,hu,⟨r,hr⟩,B,hb,hcb,hi,r,g,P,hr,hg,hg',hp,hp',hP⟩

end OMA.Core

namespace OMA.Core

open Finset
open scoped Classical

variable {X V T : Type} [DecidableEq X] [DecidableEq V]

theorem incidence_count [Fintype T] (U : Finset X) (r : X) (hr : r ∈ U)
    {D M : ℕ} (g : V → X × Fin M) (hg : Function.Injective g)
    (H : V → Finset X) (hD : ∀ e, (H e).card ≤ D)
    (hanchor : ∀ e, (g e).1 ∈ H e)
    (P : Finset (V × X)) (hp : ∀ p ∈ P, p.2 ∈ H p.1)
    (hP : Reaches U r (fun e => (g e).1) P)
    (L : Finset V) (hL : ∀ p ∈ P, p.1 ∈ L)
    (col : T → X → X) (row : T → Equiv.Perm L)
    (hcol : ∀ t, ∀ x ∈ U, col t x ∈ U)
    (hci : ∀ t, Set.InjOn (col t) (↑U : Set X))
    (hU : ∀ e, H e ⊆ U)
    (hh : ∀ t (e : L), ∀ x ∈ H e.val, col t x ∈ H (row t e).val)
    (hi : ∀ s t, (∀ x ∈ U, col s x = col t x) → row s = row t → s = t) :
    Fintype.card T ≤ U.card * ((D * M)^L.card * D^P.card) := by
  classical
  let idx (e : V) : ↥(H e) ↪ Fin D :=
    (Fintype.equivFin (H e)).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hD e))
  have extract (e j : V) (x y : X) (hx : x ∈ H e) (hy : y ∈ H j)
      (he : e = j) (heq : idx e ⟨x,hx⟩ = idx j ⟨y,hy⟩) : x = y := by
    subst j
    exact congrArg Subtype.val ((idx _).injective heq)
  let a (e : L) := (g e.val).1
  let d (t : T) (e : L) : Fin D × Fin M :=
    (idx (row t e).val ⟨col t (a e), hh t e _ (hanchor e.val)⟩, (g e.val).2)
  let back (t : T) (e : L) := d t ((row t).symm e)
  let edge (p : P) : L := ⟨p.val.1, hL _ p.property⟩
  let dest (t : T) (p : P) : Fin D :=
    idx (row t (edge p)).val ⟨col t p.val.2, hh t (edge p) _ (hp _ p.property)⟩
  let enc (t : T) : ↥U × (↥L → Fin D × Fin M) × (↥P → Fin D) :=
    (⟨col t r, hcol t r hr⟩, back t, dest t)
  have he : Function.Injective enc := by
    intro s t heq
    have eqs : col s r = col t r := congrArg (fun z => z.1.val) heq
    have eqb : back s = back t := congrArg (fun z => z.2.1) heq
    have eqd : dest s = dest t := congrArg (fun z => z.2.2) heq
    have aux (e j : L) (he : row s e = row t j) :
        col s (a e) = col t (a j) ∧ (g e.val).2 = (g j.val).2 := by
      have eq : d s e = d t j := by
        have h₁ : back s (row s e) = back t (row t j) := by rw [eqb,he]
        simpa [back] using h₁
      refine ⟨?_, congrArg (fun z : Fin D × Fin M => z.2) eq⟩
      exact extract _ _ _ _ (hh s e _ (hanchor e.val)) (hh t j _ (hanchor j.val))
        (congrArg Subtype.val he) (congrArg Prod.fst eq)
    have next (e : L) (he : col s (a e) = col t (a e)) : row s e = row t e := by
      let j := (row t).symm (row s e)
      have hj : row s e = row t j := ((row t).apply_symm_apply _).symm
      obtain ⟨h₁,h₂⟩ := aux e j hj
      have h₃ : (g e.val).1 = (g j.val).1 :=
        hci t (hU _ (hanchor e.val)) (hU _ (hanchor j.val)) (he.symm.trans h₁)
      have h₄ : e = j := Subtype.ext (hg (Prod.ext h₃ h₂))
      exact hj.trans (congrArg (row t) h₄.symm)
    have finish : (∀ x ∈ U, col s x = col t x) → s = t := by
      intro hx
      apply hi s t hx
      exact Equiv.ext (fun e => next e (hx _ (hU _ (hanchor e.val))))
    apply finish
    refine hP (fun x => col s x = col t x) eqs ?_
    intro p hp' ha
    let i : P := ⟨p,hp'⟩
    have he' := next (edge i) ha
    have eq := congrFun eqd i
    exact extract _ _ _ _ (hh s (edge i) _ (hp _ i.property))
      (hh t (edge i) _ (hp _ i.property)) (congrArg Subtype.val he') eq
  have hc := Fintype.card_le_of_injective enc he
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hc

end OMA.Core

namespace OMA.Core

open Finset
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def Separates (P : Finset X) (Q : Finset Y) (R : X → Y → Prop) : Prop :=
  ∀ x ∈ P, ∀ z ∈ P, (∀ y ∈ Q, R x y ↔ R z y) → x = z

omit [DecidableEq X] in
theorem reduce_tests (P : Finset X) (Q : Finset Y) (R : X → Y → Prop)
    (h : Separates P Q R) :
    ∃ U ⊆ Q, U.card ≤ P.card ∧ Separates P U R ∧ Separates U P (flip R) := by
  classical
  let f (U : Finset Y) (x : X) := U.filter (R x)
  let t (U : Finset Y) := (P.image (f U)).card
  let D := Q.powerset.filter fun W => W.card ≤ t W ∧ Separates W P (flip R)
  have hd : D.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp, by simp [Separates]⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image D Finset.card hd
  obtain ⟨hu',hc,hs⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hu'
  refine ⟨U,hsub,hc.trans card_image_le,?_,hs⟩
  intro x hx z hz heq
  apply h x hx z hz
  intro y hy
  by_contra hne
  have hy' : y ∉ U := fun h' => hne (heq y h')
  let B := insert y U
  let m (S : Finset Y) := S.erase y
  have hfm (v : X) : m (f B v) = f U v := by
    ext i
    by_cases hiy : i = y
    · subst i; simp [m,f,hy']
    · simp [m,f,B,hiy]
  have ht : t U < t B := by
    have hi : (P.image (f B)).image m = P.image (f U) := by
      rw [image_image]
      exact image_congr fun i _ => hfm i
    unfold t
    rw [← hi]
    by_contra! hbad
    have hin := card_image_iff.mp (Nat.le_antisymm card_image_le hbad)
    have he : f B x = f B z := by
      apply hin (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)
      rw [hfm,hfm]
      ext i
      by_cases h₁ : i ∈ U
      · simp [f,h₁,heq i h₁]
      · simp [f,h₁]
    apply hne
    have h₁ := congrArg (fun T => y ∈ T) he
    simpa [f,B] using h₁
  have hnew : Separates B P (flip R) := by
    have hbad (a : Y) (ha : a ∈ U) (hh : ∀ v ∈ P, R v y ↔ R v a) : False :=
      hne ((hh x hx).trans ((heq a ha).trans (hh z hz).symm))
    intro a ha b hb hh
    rcases mem_insert.mp ha with ea|ha
    · subst a
      rcases mem_insert.mp hb with eb|hb
      · exact eb.symm
      · exact (hbad b hb hh).elim
    rcases mem_insert.mp hb with eb|hb
    · subst b
      exact (hbad a ha (fun v hv => (hh v hv).symm)).elim
    · exact hs a ha b hb hh
  have hsize : B.card = U.card + 1 := card_insert_of_notMem hy'
  have := hm B (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hsub), by omega, hnew⟩)
  omega

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem colors_bound {κ : Type} [Fintype κ] (Z : Finset (Fin n)) (c : Fin n → κ) (N : ℕ)
    (h : ∀ (T : Type) [Fintype T] (p : T → Fin n → Fin n),
      (∀ t, Set.InjOn (p t) (↑Z : Set (Fin n))) →
      (∀ t, ∀ x ∈ Z, p t x ∈ Z) →
      (∀ t, ∀ x ∈ Z, c (p t x) = c x) →
      (∀ t, ∀ x ∈ Z, ∀ y ∈ Z, G.Adj (p t x) (p t y) ↔ G.Adj x y) →
      (∀ s t, (∀ x ∈ Z, p s x = p t x) → s = t) → Fintype.card T ≤ N) :
    (symmetries G (↑Z : Set (Fin n))).ncard ≤ Fintype.card κ ^ Z.card * N := by
  classical
  let S := symmetries G (↑Z : Set (Fin n))
  let K := {p : S | ∀ x : Z, c (p.val x).val = c x.val}
  let p (t : K) (x : Fin n) := if hx : x ∈ Z then (t.val.val ⟨x,hx⟩).val else x
  have hp (t : K) (x : Fin n) (hx : x ∈ Z) : p t x = (t.val.val ⟨x,hx⟩).val :=
    dif_pos hx
  have hb : Fintype.card K ≤ N := by
    apply h K p
    · intro t x hx y hy he
      rw [hp t x hx,hp t y hy] at he
      exact congrArg Subtype.val (t.val.val.injective (Subtype.ext he))
    · intro t x hx
      rw [hp t x hx]
      exact (t.val.val ⟨x,hx⟩).property
    · intro t x hx
      rw [hp t x hx]
      exact t.property ⟨x,hx⟩
    · intro t x hx y hy
      rw [hp t x hx, hp t y hy]
      exact t.val.property _ _
    · intro s t he
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply Subtype.ext
      exact (hp s _ x.property).symm.trans ((he _ x.property).trans (hp t _ x.property))
  let form (s : S) (x : Z) := c (s.val.symm x).val
  let D := Set.range form
  have hf : ∀ y : D, ∃ s : S, form s = y.val := fun y => y.property
  choose rep hr using hf
  let tag (s : S) : D := ⟨form s,s,rfl⟩
  let q (s : S) := s.val.trans (rep (tag s)).val.symm
  have hq (s : S) : q s ∈ S := by
    intro x y
    have h₁ := (rep (tag s)).property (q s x) (q s y)
    have h₂ : (rep (tag s)).val (q s x) = s.val x := Equiv.apply_symm_apply _ _
    have h₃ : (rep (tag s)).val (q s y) = s.val y := Equiv.apply_symm_apply _ _
    rw [h₂,h₃] at h₁
    exact h₁.symm.trans (s.property x y)
  have hk (s : S) : (⟨q s,hq s⟩ : S) ∈ K := by
    intro x
    have he : form (rep (tag s)) = form s := hr _
    have hc := congrFun he (s.val x)
    simpa [form,q] using hc
  let f (s : S) : (↥Z → κ) × ↥K := (form s, ⟨⟨q s,hq s⟩,hk s⟩)
  have hi : Function.Injective f := by
    intro s t he
    have h₁ : tag s = tag t := Subtype.ext (congrArg Prod.fst he)
    have h₂ : q s = q t := congrArg (fun z => z.2.val.val) he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e := DFunLike.congr_fun h₂ x
    simp only [q,Equiv.trans_apply,h₁] at e
    exact (rep (tag t)).val.symm.injective e
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Set.fintypeCard_eq_ncard] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hb)

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns OMA.Packing
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n)) (rep : Fin n → Fin n)

noncomputable def pat (b : Fin n) := Q.filter (fun a => G.Adj a b)

noncomputable def dif (b : Fin n) := A.filter (fun a => ¬ (G.Adj a b ↔ G.Adj (rep a) b))

abbrev Key (n : ℕ) := Finset (Fin n) ⊕ Fin n

noncomputable def entry (b : Fin n) : Finset (Key n) :=
  ({pat G Q b} : Finset (Finset (Fin n))).disjSum (dif G A rep b)

theorem all_used {X V : Type} [DecidableEq X] [DecidableEq V] [Nonempty V]
    (U : Finset X) (r : X) (g : V → X)
    (H : V → Finset X) (ha : ∀ e, g e ∈ H e) (hu : ∀ e, H e ⊆ U)
    (P : Finset (V × X)) (hp : ∀ p ∈ P, p.2 ∈ H p.1)
    (hP : Reaches U r g P) :
    ∃ L : Finset V, L.card ≤ P.card+1 ∧ (∀ p ∈ P, p.1 ∈ L) ∧
      ∀ x ∈ U, ∃ e ∈ L, x ∈ H e := by
  classical
  have hr : ∃ e, g e = r := by
    by_contra! hbad
    let e : V := Classical.arbitrary V
    exact hbad e (hP (· = r) rfl (fun p _ h => (hbad p.1 h).elim) _ (hu e (ha e)))
  obtain ⟨e,he⟩ := hr
  let L := insert e (P.image Prod.fst)
  have hl : ∀ p ∈ P, p.1 ∈ L := fun p h => mem_insert_of_mem (mem_image_of_mem _ h)
  refine ⟨L, (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le), hl, ?_⟩
  refine hP (fun x => ∃ e ∈ L, x ∈ H e) ⟨e,mem_insert_self _ _,he ▸ ha e⟩ ?_
  exact fun p h _ => ⟨_,hl p h,hp p h⟩

theorem covering_markers (U : Finset (Key n)) (B : Finset (Fin n))
    (L : Finset ↥B) (h : ∀ x ∈ U, ∃ e ∈ L, x ∈ entry G A Q rep e.val ∩ U) :
    ∀ s ∈ U.toLeft, ∃ e ∈ L, pat G Q e.val = s := by
  intro s hs
  obtain ⟨e,he,hmem⟩ := h _ (mem_toLeft.mp hs)
  exact ⟨_,he,(mem_singleton.mp (inl_mem_disjSum.mp (mem_inter.mp hmem).1)).symm⟩

theorem subtests (P : Finset (Finset (Fin n))) (hp : ∀ s ∈ P, s ⊆ Q) :
    ∃ J ⊆ Q, J.card ≤ P.card ∧ Separates P J (fun s a => a ∈ s) ∧
      Separates J P (fun a s => a ∈ s) := by
  apply reduce_tests P Q (fun s a => a ∈ s)
  intro s hs t ht he
  ext a
  by_cases ha : a ∈ Q
  · exact he _ ha
  · exact iff_of_false (fun h => ha (hp _ hs h)) (fun h => ha (hp _ ht h))

theorem image_onto {Z S : Finset (Fin n)} (hs : S ⊆ Z) {p : Fin n → Fin n}
    (hi : Set.InjOn p (↑Z : Set (Fin n))) (hp : ∀ x ∈ S, p x ∈ S) :
    ∀ x ∈ S, ∃ y ∈ S, p y = x := by
  have he : S.image p = S := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hp
    · rw [card_image_iff.mpr (hi.mono (show (↑S : Set (Fin n)) ⊆ ↑Z from hs))]
  intro x hx
  exact mem_image.mp (he.symm ▸ hx : x ∈ S.image p)

theorem extensions_bound (U : Finset (Key n)) (B Z J : Finset (Fin n))
    (hi : Set.InjOn (fun e => entry G A Q rep e ∩ U) (↑B : Set (Fin n)))
    (hJ : J ⊆ Q) (hsep : Separates U.toLeft J (fun s a => a ∈ s))
    (hz : U.toRight ⊆ Z) (hr : U.toRight.image rep ⊆ Z) (hj : J ⊆ Z) :
    B.card ≤ 2 * (Z.card + (outside G (↑Z : Set (Fin n))).ncard) := by
  classical
  let f (e : Fin n) := (decide (pat G Q e ∈ U.toLeft), pat G Z e)
  have hin : Set.InjOn f (↑B : Set (Fin n)) := by
    intro b hb e he h₁
    have h₂ : pat G Q b ∈ U.toLeft ↔ pat G Q e ∈ U.toLeft := by
      simpa [f] using congrArg Prod.fst h₁
    have h₃ : pat G Z b = pat G Z e := congrArg (fun z : Bool × Finset (Fin n) => z.2) h₁
    have ht (a : Fin n) (ha : a ∈ Z) : G.Adj a b ↔ G.Adj a e := by
      have ht := congrArg (fun W => a ∈ W) h₃
      simpa [pat,ha] using ht
    apply hi hb he
    ext x
    cases x with
    | inl s =>
      simp only [entry,mem_inter,toLeft_disjSum,mem_singleton,← mem_toLeft]
      by_cases h : pat G Q b ∈ U.toLeft
      · have ee : pat G Q b = pat G Q e := by
          apply hsep _ h _ (h₂.mp h)
          intro a ha
          simp [pat,hJ ha,ht _ (hj ha)]
        rw [ee]
      · constructor
        · rintro ⟨rfl,hm⟩; exact (h hm).elim
        · rintro ⟨rfl,hm⟩; exact (h (h₂.mpr hm)).elim
    | inr a =>
      by_cases ha : a ∈ U.toRight
      · simp [entry,dif,ht a (hz ha),ht (rep a) (hr (mem_image_of_mem _ ha))]
      · simp [mem_toRight.not.mp ha]
  have hc := card_image_iff.mpr hin
  have hsub : B.image f ⊆ (univ : Finset Bool) ×ˢ B.image (pat G Z) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ he⟩
  have hle := card_le_card hsub
  rw [hc,card_product,card_univ,Fintype.card_bool] at hle
  refine hle.trans (Nat.mul_le_mul_left _ (image_plain B Z _ ?_))
  intro e b h
  exact filter_congr (fun _ ha => h _ ha)

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n)) (rep : Fin n → Fin n)

set_option maxHeartbeats 1600000 in
theorem structural_count (U : Finset (Key n)) (B : Finset (Fin n))
    (hA : U.toRight ⊆ A) (r : Key n) (hr : r ∈ U)
    {D M : ℕ} (g : B → Key n × Fin M) (hg : Function.Injective g)
    (hD : ∀ e : B, (entry G A Q rep e.val ∩ U).card ≤ D)
    (hanchor : ∀ e, (g e).1 ∈ entry G A Q rep e.val ∩ U)
    (P : Finset (↥B × Key n)) (hp : ∀ p ∈ P, p.2 ∈ entry G A Q rep p.1.val ∩ U)
    (hP : Reaches U r (fun e => (g e).1) P)
    (L : Finset ↥B) (hL : ∀ p ∈ P, p.1 ∈ L)
    (hc : ∀ s ∈ U.toLeft, ∃ e ∈ L, pat G Q e.val = s)
    (J W : Finset (Fin n)) (hJ : J ⊆ Q)
    (hsep : Separates U.toLeft J (fun s a => a ∈ s))
    (hsep' : Separates J U.toLeft (fun a s => a ∈ s))
    (I : Finset (Fin n)) (hi : I = U.toRight.image rep ∪ J)
    (his : Separates I W G.Adj) (hws : Separates W I (flip G.Adj))
    (hrep : ∀ a ∈ U.toRight, ∀ w ∈ W, G.Adj a w ↔ G.Adj (rep a) w)
    (E : Finset (Fin n)) (he : E = L.image Subtype.val)
    (Z : Finset (Fin n)) (hz : Z = U.toRight ∪ I ∪ W ∪ E) :
    (symmetries G (↑Z : Set (Fin n))).ncard ≤
      64 ^ Z.card * (U.card * ((D*M)^L.card * D^P.card)) := by
  classical
  let c (x : Fin n) := (decide (x ∈ U.toRight), decide (x ∈ I), decide (x ∈ J),
    decide (x ∈ W), decide (x ∈ E), decide (pat G Q x ∈ U.toLeft))
  let κ := Bool × Bool × Bool × Bool × Bool × Bool
  have ck : Fintype.card κ = 64 := by norm_num [κ,Fintype.card_prod]
  rw [← ck]
  apply colors_bound Z c
  intro T inst p pinj _ pcol padj pext
  have hzi : I ⊆ Z := by rw [hz]; exact (subset_union_right.trans subset_union_left).trans subset_union_left
  have hzj : J ⊆ Z := (show J ⊆ I by rw [hi]; exact subset_union_right).trans hzi
  have hzw : W ⊆ Z := by rw [hz]; exact subset_union_right.trans subset_union_left
  have hze : E ⊆ Z := by rw [hz]; exact subset_union_right
  have hza : U.toRight ⊆ Z := by rw [hz]; exact (subset_union_left.trans subset_union_left).trans subset_union_left
  have hri (a : Fin n) (ha : a ∈ U.toRight) : rep a ∈ I := by
    rw [hi]; exact mem_union_left _ (mem_image_of_mem _ ha)
  have hpc (t : T) (x : Fin n) (hx : x ∈ Z) :
      (p t x ∈ U.toRight ↔ x ∈ U.toRight) ∧ (p t x ∈ I ↔ x ∈ I) ∧
      (p t x ∈ J ↔ x ∈ J) ∧ (p t x ∈ W ↔ x ∈ W) ∧
      (p t x ∈ E ↔ x ∈ E) ∧ (pat G Q (p t x) ∈ U.toLeft ↔ pat G Q x ∈ U.toLeft) := by
    simpa [c] using pcol t x hx
  have pa (t : T) (x : Fin n) (hx : x ∈ U.toRight) := (hpc t x (hza hx)).1.mpr hx
  have pi' (t : T) (x : Fin n) (hx : x ∈ I) := (hpc t x (hzi hx)).2.1.mpr hx
  have pj (t : T) (x : Fin n) (hx : x ∈ J) := (hpc t x (hzj hx)).2.2.1.mpr hx
  have pw (t : T) (x : Fin n) (hx : x ∈ W) := (hpc t x (hzw hx)).2.2.2.1.mpr hx
  have pe (t : T) (x : Fin n) (hx : x ∈ E) := (hpc t x (hze hx)).2.2.2.2.1.mpr hx
  have ps (t : T) (x : Fin n) (hx : x ∈ E) := (hpc t x (hze hx)).2.2.2.2.2
  have prep (t : T) (a : Fin n) (ha : a ∈ U.toRight) : p t (rep a) = rep (p t a) := by
    apply his _ (pi' t _ (hri a ha)) _ (hri _ (pa t a ha))
    intro w hw
    obtain ⟨v,hv,rfl⟩ := image_onto hzw (pinj t) (pw t) w hw
    rw [← hrep _ (pa t a ha) _ (pw t v hv),padj t _ (hzi (hri _ ha)) _ (hzw hv),
      padj t _ (hza ha) _ (hzw hv)]
    exact (hrep a ha v hv).symm
  have hleft : ∀ s ∈ U.toLeft, ∃ e ∈ E, pat G Q e = s := by
    intro s hs
    obtain ⟨e,he',heq⟩ := hc s hs
    exact ⟨e.val,he.symm ▸ mem_image_of_mem Subtype.val he',heq⟩
  have act : ∀ (t : T) (s : Finset (Fin n)), ∃ u : Finset (Fin n),
      s ∈ U.toLeft → u ∈ U.toLeft ∧ ∀ a ∈ J, p t a ∈ u ↔ a ∈ s := by
    intro t s
    by_cases h : s ∈ U.toLeft
    · obtain ⟨e,he',rfl⟩ := hleft s h
      refine ⟨pat G Q (p t e),fun _ => ⟨(ps t e he').mpr h,?_⟩⟩
      intro a ha
      simp [pat,hJ ha,hJ (pj t a ha),padj t a (hzj ha) e (hze he')]
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose u hu using act
  let col (t : T) : Key n → Key n := Sum.map (u t) (p t)
  have hcol (t : T) (x : Key n) (hx : x ∈ U) : col t x ∈ U := by
    cases x with
    | inl s => exact mem_toLeft.mp (hu t s (mem_toLeft.mpr hx)).1
    | inr a => exact mem_toRight.mp (pa t a (mem_toRight.mpr hx))
  have hci (t : T) : Set.InjOn (col t) (↑U : Set (Key n)) := by
    intro x hx y hy hxy
    cases x with
    | inl s =>
      cases y with
      | inl z =>
        have heq : u t s = u t z := Sum.inl.inj hxy
        have hs := mem_toLeft.mpr hx
        have hz' := mem_toLeft.mpr hy
        apply congrArg Sum.inl
        apply hsep s hs z hz'
        intro a ha
        change a ∈ s ↔ a ∈ z
        rw [← (hu t s hs).2 _ ha, ← (hu t z hz').2 _ ha, heq]
      | inr b => simp [col] at hxy
    | inr a =>
      cases y with
      | inl s => simp [col] at hxy
      | inr b => exact congrArg Sum.inr (pinj t (hza (mem_toRight.mpr hx))
          (hza (mem_toRight.mpr hy)) (Sum.inr.inj hxy))
  have hle (e : L) : e.val.val ∈ E := by
    rw [he]; exact mem_image_of_mem _ e.property
  have hrow (t : T) (e : L) : ∃ j : L, j.val.val = p t e.val.val := by
    have h' := pe t _ (hle e)
    rw [he] at h'
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h'
    exact ⟨⟨j,hj⟩,hj'⟩
  choose f hf using hrow
  have hfinj (t : T) : Function.Injective (f t) := by
    intro e j eq
    apply Subtype.ext
    apply Subtype.ext
    apply pinj t (hze (hle e)) (hze (hle j))
    rw [← hf, ← hf,eq]
  let row (t : T) := Equiv.ofBijective (f t) (Finite.injective_iff_bijective.mp (hfinj t))
  have rh (t : T) (e : L) : (row t e).val.val = p t e.val.val := hf t e
  let H (e : B) := entry G A Q rep e.val ∩ U
  refine incidence_count U r hr g hg H hD hanchor P hp hP L hL col row hcol hci
    (fun _ => inter_subset_right) ?_ ?_
  · intro t e x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_,hcol t x hx₂⟩
    rw [rh]
    cases x with
    | inl s =>
      have heq : s = pat G Q e.val.val := mem_singleton.mp (inl_mem_disjSum.mp hx₁)
      have hs := mem_toLeft.mpr hx₂
      apply inl_mem_disjSum.mpr
      apply mem_singleton.mpr
      apply hsep _ (hu t s hs).1 _ ((ps t _ (hle e)).mpr (heq ▸ hs))
      intro a ha
      obtain ⟨v,hv,rfl⟩ := image_onto hzj (pinj t) (pj t) a ha
      change p t v ∈ u t s ↔ p t v ∈ pat G Q (p t e.val.val)
      rw [(hu t s hs).2 _ hv,heq]
      simp [pat,hJ hv,hJ (pj t v hv),padj t _ (hzj hv) _ (hze (hle e))]
    | inr a =>
      have ha := mem_toRight.mpr hx₂
      have hm := mem_filter.mp (inr_mem_disjSum.mp hx₁)
      refine inr_mem_disjSum.mpr (mem_filter.mpr ⟨hA (pa t _ ha),?_⟩)
      rw [← prep _ _ ha,padj t _ (hza ha) _ (hze (hle e)),
        padj t _ (hzi (hri _ ha)) _ (hze (hle e))]
      exact hm.2
  · intro s t heq her
    have h₁ (a : Fin n) (ha : a ∈ U.toRight) : p s a = p t a :=
      Sum.inr.inj (heq _ (mem_toRight.mp ha))
    have h₂ (e : Fin n) (hee : e ∈ E) : p s e = p t e := by
      rw [he] at hee
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hee
      exact (rh s ⟨j,hj⟩).symm.trans (by rw [her]; exact rh t ⟨j,hj⟩)
    have h₃ (a : Fin n) (ha : a ∈ J) : p s a = p t a := by
      apply hsep' _ (pj s _ ha) _ (pj t _ ha)
      intro z hz'
      obtain ⟨e,hee,rfl⟩ := hleft z hz'
      obtain ⟨j,hj,rfl⟩ := image_onto hze (pinj s) (pe s) e hee
      simp only [pat,mem_filter,hJ (pj s _ ha),hJ (pj t _ ha),true_and]
      rw [padj s _ (hzj ha) _ (hze hj),h₂ _ hj,padj t _ (hzj ha) _ (hze hj)]
    have h₄ (a : Fin n) (ha : a ∈ I) : p s a = p t a := by
      rw [hi] at ha
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        rw [prep _ _ hb,prep _ _ hb,h₁ _ hb]
      · exact h₃ a ha
    have h₅ (w : Fin n) (hw : w ∈ W) : p s w = p t w := by
      apply hws _ (pw s _ hw) _ (pw t _ hw)
      intro a ha
      obtain ⟨b,hb,rfl⟩ := image_onto hzi (pinj s) (pi' s) a ha
      change G.Adj (p s b) (p s w) ↔ G.Adj (p s b) (p t w)
      rw [padj s _ (hzi hb) _ (hzw hw),h₄ _ hb,padj t _ (hzi hb) _ (hzw hw)]
    apply pext s t
    intro x hx
    rw [hz] at hx
    simp only [mem_union] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact h₁ _ hx
    · exact h₄ _ hx
    · exact h₅ _ hx
    · exact h₂ _ hx

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (A Q : Finset (Fin n)) (rep : Fin n → Fin n)

theorem extract_core (R E : Finset (Fin n)) (M D : ℕ) (hm : 0 < M)
    (ha : A.Nonempty) (ht : Separates Q R G.Adj)
    (hrep : ∀ a ∈ A, rep a ∈ Q ∧ ∀ w ∈ R, G.Adj a w ↔ G.Adj (rep a) w)
    (hed : (E.image (pat G Q)).card ≤ 2*A.card)
    (hne : M * (3 * A.card) ≤ E.card)
    (hD : ∀ e ∈ E, (entry G A Q rep e).card ≤ D)
    (hin : Set.InjOn (pat G A) (↑E : Set (Fin n))) :
    ∃ (Z : Finset (Fin n)) (m : ℕ), 0 < m ∧ Z.card ≤ 4*m ∧
      M*m ≤ 2 * (Z.card + (outside G (↑Z : Set (Fin n))).ncard) ∧
      (symmetries G (↑Z : Set (Fin n))).ncard ≤
        64 ^ Z.card * (m * ((D*M)^m * D^m)) := by
  classical
  let X := (E.image (pat G Q)).disjSum A
  let f := entry G A Q rep
  have hsub (e : Fin n) (he : e ∈ E) : f e ⊆ X := by
    intro x hx
    cases x with
    | inl s =>
      have h : s = pat G Q e := mem_singleton.mp (inl_mem_disjSum.mp hx)
      exact inl_mem_disjSum.mpr (h.symm ▸ mem_image_of_mem _ he)
    | inr a => exact inr_mem_disjSum.mpr (mem_filter.mp (inr_mem_disjSum.mp hx)).1
  have hfull (e : Fin n) (he : e ∈ E) : f e ∩ X = f e := inter_eq_left.mpr (hsub e he)
  have hi : Set.InjOn (fun e => f e ∩ X) (↑E : Set (Fin n)) := by
    intro e he b hb heq
    change f e ∩ X = f b ∩ X at heq
    rw [hfull e he,hfull b hb] at heq
    have h₁ : pat G Q e = pat G Q b := by
      simpa [f,entry] using congrArg Finset.toLeft heq
    have h₂ : dif G A rep e = dif G A rep b := by
      simpa [f,entry] using congrArg Finset.toRight heq
    apply hin he hb
    ext a
    by_cases ha' : a ∈ A
    · have h₃ : G.Adj (rep a) e ↔ G.Adj (rep a) b := by
        simpa [pat,(hrep a ha').1] using congrArg (fun s => rep a ∈ s) h₁
      have h₄ := congrArg (fun s => a ∈ s) h₂
      simp [pat,dif,ha',h₃] at h₄ ⊢
      tauto
    · simp [pat,ha']
  have hmk : (marks E f X).card = E.card := by
    unfold marks
    rw [erase_eq_of_notMem _,card_image_iff.mpr hi]
    intro h
    obtain ⟨e,he,he'⟩ := mem_image.mp h
    rw [hfull _ he] at he'
    have hmem : Sum.inl (pat G Q e) ∈ f e := inl_mem_disjSum.mpr (mem_singleton_self _)
    rw [he'] at hmem
    exact notMem_empty _ hmem
  have hx : X.Nonempty := by
    obtain ⟨a,ha'⟩ := ha
    exact ⟨Sum.inr a,inr_mem_disjSum.mpr ha'⟩
  have hx' : X.card ≤ 3*A.card := by unfold X; rw [card_disjSum]; omega
  obtain ⟨U,hu,hun,B,hb,bc,hbi,r,g,P,hr,hg,hg',hpc,hp,hP⟩ :=
    selected E f X M hx ((Nat.mul_le_mul_left M hx').trans (hne.trans_eq hmk.symm))
  have hA : U.toRight ⊆ A := (subset_disjSum.mp hu).2
  have huc := card_pos.mpr hun
  have hbc : 0 < B.card := bc.symm ▸ Nat.mul_pos hm huc
  let _ : Nonempty ↥B := (card_pos.mp hbc).to_subtype
  obtain ⟨L,hl,hL,hl'⟩ := all_used U r (fun e => (g e).1) (fun e => f e.val ∩ U)
    hg' (fun _ => inter_subset_right) P hp hP
  have hle : L.card ≤ U.card := by omega
  have hc := covering_markers G A Q rep U B L hl'
  have hleft : ∀ s ∈ U.toLeft, s ⊆ Q := by
    intro s hs
    obtain ⟨e,_,rfl⟩ := hc _ hs
    exact filter_subset _ _
  obtain ⟨J,hJ,hJc,hsep,hsep'⟩ := subtests Q _ hleft
  let I := U.toRight.image rep ∪ J
  have hiq : I ⊆ Q := union_subset (image_subset_iff.mpr (fun a h => (hrep a (hA h)).1)) hJ
  have htest : Separates I R G.Adj :=
    fun a h b k => ht _ (hiq h) _ (hiq k)
  obtain ⟨W,hw,hwc,hws,hws'⟩ := reduce_tests I R G.Adj htest
  let F := L.image Subtype.val
  let Z := U.toRight ∪ I ∪ W ∪ F
  have hic : I.card ≤ U.card := by
    have h := (card_union_le (U.toRight.image rep) J).trans (Nat.add_le_add card_image_le hJc)
    have he : U.toLeft.card + U.toRight.card = U.card := card_toLeft_add_card_toRight
    unfold I
    omega
  have hfc : F.card ≤ U.card := card_image_le.trans hle
  have hzc : Z.card ≤ 4*U.card := by
    have h₁ := card_union_le U.toRight I
    have h₂ := card_union_le (U.toRight ∪ I) W
    have h₃ := card_union_le (U.toRight ∪ I ∪ W) F
    have h₄ : U.toRight.card ≤ U.card := card_toRight_le
    unfold Z
    omega
  refine ⟨Z,U.card,huc,hzc,?_,?_⟩
  · rw [← bc]
    have hiz : I ⊆ Z := (subset_union_right.trans subset_union_left).trans subset_union_left
    exact extensions_bound G A Q rep U B Z J hbi hJ hsep
      ((subset_union_left.trans subset_union_left).trans subset_union_left)
      (subset_union_left.trans hiz) (subset_union_right.trans hiz)
  · have hds (e : B) : (f e.val ∩ U).card ≤ D :=
      card_le_card inter_subset_left |>.trans (hD _ (hb e.property))
    have hdp : 0 < D := by
      let e := Classical.arbitrary ↥B
      exact lt_of_lt_of_le (card_pos.mpr ⟨_,hg' e⟩) (hds e)
    have hbound := structural_count G A Q rep U B hA r hr g hg hds hg' P hp hP
      L hL hc J W hJ hsep hsep' I rfl hws hws'
      (fun a ha w h => (hrep a (hA ha)).2 w (hw h)) F rfl Z rfl
    exact hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.mul_pos hdp hm) hle) (Nat.pow_le_pow_right hdp hpc.le))))

theorem contradiction_core {C : GraphClass} (hh : IsHereditary C) (hG : G ∈ C n)
    {c q D m : ℕ} (hc : 0 < c) (hsmall : ∀ x, (C x).ncard ≤ x.factorial * c ^ x)
    (hq : 1024 * (c^2 + 1) ≤ q) (hd : D ≤ q^16) (Z : Finset (Fin n))
    (hm : 0 < m) (hz : Z.card ≤ 4*m)
    (hb : q^2*m ≤ 2 * (Z.card + (outside G (↑Z : Set (Fin n))).ncard))
    (ha : (symmetries G (↑Z : Set (Fin n))).ncard ≤
        64 ^ Z.card * (m * ((D*q^2)^m * D^m))) : False := by
  have hq' : 64 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have h1 : m ≤ q^m := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  have hsym : (symmetries G (↑Z : Set (Fin n))).ncard ≤ q ^ (64*m) := by
    refine ha.trans ?_
    calc
      _ ≤ q ^ (4*m) * (q^m * ((q^16*q^2)^m * (q^16)^m)) :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hq' _).trans (Nat.pow_le_pow_right hq0 hz))
          (Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hd) _)
            (Nat.pow_le_pow_left hd _)))
      _ ≤ _ := by
        rw [← pow_add,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right hq0 (by omega)
  have hk : 0 < 64*m := by omega
  have hk' : (↑Z : Set (Fin n)).ncard ≤ 64*m := by rw [Set.ncard_coe_finset]; omega
  have hx := core_bound G _ hh hG hc hsmall hk hk'
    ((orbit_ineq G _).trans (Nat.mul_le_mul_left _ hsym))
  have hle : q^2 ≤ 2 * (4 + (2*q*c^2+1)*64) := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ ≤ _ := hb
      _ ≤ 2 * (4*m + (2*q*c^2+1)*(64*m)) := Nat.mul_le_mul_left _ (Nat.add_le_add hz hx)
      _ = _ := by ring
  nlinarith [Nat.mul_le_mul_right q hq]

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns OMA.Packing
open scoped Classical

variable {n d K : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))

def SmallTests (G : SimpleGraph (Fin n)) (m K : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → U.card < m →
    U.card + (outside G (↑U : Set (Fin n))).ncard ≤ K * U.card

noncomputable def dist (x y : Fin n) : ℕ := ∑ a ∈ A, hit G.Adj x y a

theorem net_size (hp : Profile G d) (hmin : SmallTests G A.card K)
    (hk : 1 < K) (T : ℕ) (hT : T = 4 * K^3 * (4 * (48 * (d+1)) + 1))
    (hbig : T < A.card) (R : Finset (Fin n))
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → T < dist G A x y) :
    K^2 * R.card ≤ A.card := by
  classical
  by_cases he : R.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  have hk' : 0 < K := by omega
  have ht : 0 < T := by rw [hT]; positivity
  let q := A.card / T + 1
  let a := 48 * (d+1)
  let m := 4 * q * a + 1
  have hlow : A.card < q * T := by
    unfold q
    rw [Nat.mul_comm, Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt A.card ht
    have := Nat.mod_add_div A.card T
    omega
  have hhigh : q * T ≤ 2 * A.card := by
    unfold q
    rw [Nat.mul_comm, Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div A.card T
    omega
  have hq : 1 ≤ q := Nat.succ_pos _
  have hm : K^2 * (2 * (K*m)) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    refine le_trans ?_ hhigh
    rw [hT]
    have hm' : m ≤ (4 * a + 1) * q := by unfold m; nlinarith
    calc
      _ ≤ 2 * (K^2 * (2 * (K * ((4*a+1)*q)))) := by gcongr
      _ = _ := by unfold a; ring
  have hlt : m < A.card := by
    have h₁ : m ≤ K*m := Nat.le_mul_of_pos_left _ hk'
    have h₂ : 2*(K*m) ≤ K^2*(2*(K*m)) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  let test : ↥A → Fin n := Subtype.val
  have ht' : A.Nonempty := card_pos.mp (by omega)
  let _ : Nonempty ↥A := ht'.to_subtype
  have hobs : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Fintype.card ↥A < q * ∑ t, hit (observe test G) x y t := by
    intro x hx y hy hxy
    have heq : (∑ t : A, hit (observe test G) x y t) = dist G A x y := by
      change (∑ t ∈ A.attach, hit G.Adj x y t.val) = _
      exact sum_attach A (hit G.Adj x y)
    rw [heq,Fintype.card_coe]
    exact hlow.trans_le (Nat.mul_le_mul_left _ (hsep x hx y hy hxy).le)
  by_contra! hbad
  have hR : 2 * (K*m) ≤ R.card := by
    by_contra! h
    exact hbad.not_ge ((Nat.mul_le_mul_left _ h.le).trans hm)
  have hs (g : Fin m → ↥A) (i : Fin m) :
      2 * (R.image (dropped (observe test G) g i)).card ≤ R.card := by
    let U := univ.image (fun j => test (g j))
    have hu : U.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ i)⟩
    have huc : U.card ≤ m := card_image_le.trans (by simp)
    have hf : ∀ x y, (∀ j ∈ U, G.Adj j x ↔ G.Adj j y) →
        dropped (observe test G) g i x = dropped (observe test G) g i y := by
      intro x y hxy
      unfold dropped
      congr 1
      ext j
      rw [mem_patterns,mem_patterns]
      exact hxy _ (mem_image_of_mem _ (mem_univ j))
    exact (Nat.mul_le_mul_left _ ((image_plain R U _ hf).trans
      ((hmin U hu (lt_of_le_of_lt huc hlt)).trans (Nat.mul_le_mul_left K huc)))).trans hR
  have h := pack_inequality (observe test G) R (card_pos.mpr he) q _ hobs hs
    (fun g => vc_profile test hp R g)
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

noncomputable def err (base : Fin n → Fin n → Prop) (a b : Fin n) : ℕ :=
  if G.Adj a b ↔ base a b then 0 else 1

theorem approximate (hp : Profile G d) (hmin : SmallTests G A.card K)
    (hk : 1 < K) (T : ℕ) (hT : T = 4 * K^3 * (4 * (48 * (d+1)) + 1)) :
    ∃ (R : Finset (Fin n)) (base : Fin n → Fin n → Prop), K^2 * R.card ≤ A.card ∧
      (∀ b ∈ B, (∑ a ∈ A, err G base a b) ≤ T) ∧
      ∀ a a', pat G R a = pat G R a' → ∀ b ∈ B, base a b ↔ base a' b := by
  classical
  by_cases hs : A.card ≤ T
  · refine ⟨∅, fun _ _ => False, by simp, ?_, by simp⟩
    intro b _
    calc
      _ ≤ ∑ _a ∈ A, 1 := sum_le_sum (fun _ _ => by unfold err; split <;> simp)
      _ ≤ T := by simpa using hs
  let S := B.powerset.filter (fun R =>
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y → T < dist G A x y)
  have hS : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨R,hR,hm⟩ := exists_max_image S Finset.card hS
  obtain ⟨hr,hr'⟩ := mem_filter.mp hR
  have hd : ∀ x y, dist G A x y = dist G A y x := by
    intro x y
    apply sum_congr rfl
    intro a _
    simp only [hit,iff_comm (a := G.Adj a x)]
  have hc (b : Fin n) : ∃ r : Fin n, b ∈ B → r ∈ R ∧ dist G A b r ≤ T := by
    by_cases hb : b ∈ B
    · suffices ∃ r ∈ R, dist G A b r ≤ T by
        obtain ⟨r,hr₁,hr₂⟩ := this
        exact ⟨r,fun _ => ⟨hr₁,hr₂⟩⟩
      by_contra! hn
      have hb' : b ∉ R := by
        intro h
        have h' := hn b h
        simp [dist,hit] at h'
      have hh : insert b R ∈ S := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb (mem_powerset.mp hr)),?_⟩
        intro x hx y hy hne
        rcases mem_insert.mp hx with ex|hx
        · subst x
          exact hn y ((mem_insert.mp hy).resolve_left (Ne.symm hne))
        rcases mem_insert.mp hy with ey|hy
        · subst y; rw [hd]; exact hn x hx
        · exact hr' x hx y hy hne
      have := hm _ hh
      rw [card_insert_of_notMem hb'] at this
      omega
    · exact ⟨b,fun h => (hb h).elim⟩
  choose w hw using hc
  refine ⟨R,fun a b => G.Adj a (w b),net_size G A hp hmin hk T hT (lt_of_not_ge hs) R hr',?_,?_⟩
  · intro b hb
    exact (hw b hb).2
  · intro a a' ha b hb
    have hmem := (hw b hb).1
    have heq : G.Adj (w b) a ↔ G.Adj (w b) a' := by
      simpa [pat,hmem] using congrArg (fun s => w b ∈ s) ha
    exact ⟨fun h => (heq.mp h.symm).symm,fun h => (heq.mpr h.symm).symm⟩

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns OMA.Packing
open scoped Classical

variable {n K : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))

theorem representatives (R : Finset (Fin n)) (cost : Fin n → ℕ) :
    ∃ rep : Fin n → Fin n,
      (∀ a ∈ A, rep a ∈ A ∧ pat G R a = pat G R (rep a) ∧ cost (rep a) ≤ cost a) ∧
      (∀ a ∈ A, ∀ b ∈ A, pat G R a = pat G R b → rep a = rep b) := by
  classical
  let X := A.image (pat G R)
  have h (s : X) : ∃ x ∈ A, pat G R x = s.val ∧
      ∀ a ∈ A, pat G R a = s.val → cost x ≤ cost a := by
    let U := A.filter (fun a => pat G R a = s.val)
    have hu : U.Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_image.mp s.property
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image U cost hu
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    exact ⟨x,hx',hx'', fun a ha he => hmin _ (mem_filter.mpr ⟨ha,he⟩)⟩
  choose f hf he hm using h
  let key (a : Fin n) (ha : a ∈ A) : X := ⟨pat G R a,mem_image_of_mem _ ha⟩
  let rep (a : Fin n) := if ha : a ∈ A then f (key a ha) else a
  refine ⟨rep,?_,?_⟩
  · intro a ha
    unfold rep
    rw [dif_pos ha]
    exact ⟨hf _, (he (key a ha)).symm,hm (key a ha) _ ha rfl⟩
  · intro a ha b hb heq
    unfold rep
    rw [dif_pos ha,dif_pos hb]
    exact congrArg f (Subtype.ext heq)

theorem few_markers (ha : A.Nonempty) (hk : 1 < K) (hmin : SmallTests G A.card K)
    (R Q : Finset (Fin n)) (hr : K^2 * R.card ≤ A.card)
    (hs : Separates Q R G.Adj) : (B.image (pat G Q)).card ≤ 2*A.card := by
  classical
  have ha' := card_pos.mpr ha
  have hki : 0 < K := by omega
  have hf (S : Finset (Fin n)) : ∀ x y, (∀ i ∈ S, G.Adj i x ↔ G.Adj i y) →
      pat G S x = pat G S y := fun _ _ h => filter_congr h
  have hsub (S T : Finset (Fin n)) : (S.image (pat G T)).card ≤ 2 ^ T.card := by
    rw [← card_powerset]
    apply card_le_card
    intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact mem_powerset.mpr (filter_subset _ _)
  have hq : (Q.image (pat G R)).card = Q.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    apply hs _ ha _ hb
    intro j hj
    have h : G.Adj j a ↔ G.Adj j b := by
      simpa [pat,hj] using congrArg (fun s => j ∈ s) he
    exact ⟨fun hh => (h.mp hh.symm).symm,fun hh => (h.mpr hh.symm).symm⟩
  by_cases hR : R.Nonempty
  · have hrc : R.card < A.card := by
      have hr' := card_pos.mpr hR
      have h₁ : 2 ≤ K^2 := by nlinarith
      have h₂ := Nat.mul_le_mul_right R.card h₁
      omega
    have h₁ := (image_plain Q R _ (hf R)).trans (hmin R hR hrc)
    rw [hq] at h₁
    have h₂ : K*Q.card ≤ A.card := by
      simpa [pow_two,mul_assoc] using (Nat.mul_le_mul_left K h₁).trans (by
        rw [← mul_assoc,← pow_two]; exact hr)
    by_cases hQ : Q.Nonempty
    · have hQC : Q.card < A.card := by
        have h₁' := Nat.mul_le_mul_right Q.card hk
        have := card_pos.mpr hQ
        omega
      exact ((image_plain B Q _ (hf Q)).trans (hmin Q hQ hQC)).trans (by omega)
    · have h3 := hsub B Q
      rw [not_nonempty_iff_eq_empty.mp hQ,card_empty,pow_zero] at h3
      rw [not_nonempty_iff_eq_empty.mp hQ]
      omega
  · have h3 := hsub Q R
    rw [hq,not_nonempty_iff_eq_empty.mp hR,card_empty,pow_zero] at h3
    exact (hsub B Q).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h3).trans (by omega))

theorem good_rows {T : ℕ} (ht : 0 < T) (R : Finset (Fin n))
    (base : Fin n → Fin n → Prop)
    (hcost : ∀ b ∈ B, (∑ a ∈ A, err G base a b) ≤ T)
    (hb : ∀ a a', pat G R a = pat G R a' → ∀ b ∈ B, base a b ↔ base a' b) :
    ∃ (rep : Fin n → Fin n) (Q E : Finset (Fin n)),
      Separates Q R G.Adj ∧
      (∀ a ∈ A, rep a ∈ Q ∧ ∀ w ∈ R, G.Adj a w ↔ G.Adj (rep a) w) ∧
      E ⊆ B ∧ B.card ≤ 2*E.card ∧ ∀ e ∈ E, (entry G A Q rep e).card ≤ 4*T + 1 := by
  classical
  let cost (a : Fin n) := ∑ b ∈ B, err G base a b
  obtain ⟨rep,hr,hr'⟩ := representatives G A R cost
  let Q := A.image rep
  have hrep : ∀ a ∈ A, rep a ∈ Q ∧ ∀ w ∈ R, G.Adj a w ↔ G.Adj (rep a) w := by
    intro a ha
    refine ⟨mem_image_of_mem _ ha,?_⟩
    intro w hw
    have h : G.Adj w a ↔ G.Adj w (rep a) := by
      simpa [pat,hw] using congrArg (fun s => w ∈ s) (hr a ha).2.1
    exact ⟨fun hh => (h.mp hh.symm).symm,fun hh => (h.mpr hh.symm).symm⟩
  have hsep : Separates Q R G.Adj := by
    intro a ha b hbb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hbb
    apply hr' x hx y hy
    rw [(hr x hx).2.1,(hr y hy).2.1]
    apply filter_congr
    intro w hw
    exact ⟨fun hh => ((he w hw).mp hh.symm).symm,fun hh => ((he w hw).mpr hh.symm).symm⟩
  let D (b : Fin n) := (dif G A rep b).card
  have sumd : (∑ b ∈ B, D b) ≤ 2 * (B.card * T) := by
    have bound : (∑ a ∈ A, cost a) ≤ B.card * T := by
      unfold cost
      rw [sum_comm]
      simpa using (sum_le_sum hcost)
    have point (a : Fin n) (ha : a ∈ A) (b : Fin n) (hb' : b ∈ B) :
        (if ¬(G.Adj a b ↔ G.Adj (rep a) b) then 1 else 0) ≤
          err G base a b + err G base (rep a) b := by
      have he := hb a (rep a) (hr a ha).2.1 b hb'
      unfold err
      split_ifs <;> first | omega | tauto
    calc
      _ ≤ ∑ b ∈ B, ∑ a ∈ A, (err G base a b + err G base (rep a) b) := by
        apply sum_le_sum
        intro b h
        have heq : D b = ∑ a ∈ A, if ¬(G.Adj a b ↔ G.Adj (rep a) b) then 1 else 0 := by
          rw [← sum_filter, sum_const, smul_eq_mul,mul_one]
          rfl
        rw [heq]
        exact sum_le_sum fun a ha => point _ ha _ h
      _ = ∑ a ∈ A, (cost a + cost (rep a)) := by
        rw [sum_comm]; simp only [sum_add_distrib,cost]
      _ ≤ ∑ a ∈ A, (cost a + cost a) := sum_le_sum (fun a ha =>
        Nat.add_le_add_left (hr a ha).2.2 _)
      _ ≤ _ := by rw [sum_add_distrib]; omega
  let E := B.filter fun b => D b ≤ 4*T
  refine ⟨rep,Q,E,hsep,hrep,filter_subset _ _,?_,?_⟩
  · have hlow : (B \ E).card * (4*T) ≤ 2 * (B.card*T) := by
      calc
        _ = ∑ _b ∈ B \ E, 4*T := by simp
        _ ≤ ∑ b ∈ B \ E, D b := by
          apply sum_le_sum
          intro b h
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
          exact (lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))).le
        _ ≤ _ := (sum_le_sum_of_subset sdiff_subset).trans sumd
    rw [← mul_assoc, ← mul_assoc] at hlow
    have h := Nat.le_of_mul_le_mul_right hlow ht
    have ht' := card_sdiff_add_card_eq_card (show E ⊆ B from filter_subset _ _)
    omega
  · intro e he
    have hx := (mem_filter.mp he).2
    rw [entry,card_disjSum,card_singleton,add_comm]
    exact Nat.succ_le_succ hx

end OMA.Core

namespace OMA.Core

open Finset OMA.Patterns OMA.Packing OMA.LogTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem large_set {k : ℕ} (h : ¬ LinearProfile G k) :
    ∃ A B : Finset (Fin n), A.Nonempty ∧ k*A.card < B.card ∧
      Set.InjOn (pat G A) (↑B : Set (Fin n)) ∧ SmallTests G A.card (k+1) := by
  classical
  let s := (univ : Finset (Finset (Fin n))).filter (fun A : Finset (Fin n) =>
    A.Nonempty ∧ k*A.card < (outside G (↑A : Set (Fin n))).ncard)
  have hs : s.Nonempty := by
    unfold LinearProfile at h
    push Not at h
    obtain ⟨A,hA,h⟩ := h
    have he : (↑A.toFinset : Set (Fin n)) = A := by ext x; simp
    have hca : A.toFinset.card = A.ncard := by rw [← Set.ncard_coe_finset,he]
    refine ⟨A.toFinset,mem_filter.mpr ⟨mem_univ _,card_pos.mp ?_,?_⟩⟩
    · rw [hca]; exact hA
    · rw [hca,he]; exact h
  obtain ⟨A,ha,hmin⟩ := exists_min_image s Finset.card hs
  obtain ⟨_,hne,hc⟩ := mem_filter.mp ha
  let U : Set (Fin n) := A
  let Y := outside G U
  have hex : ∀ s : Y, ∃ y, y ∉ U ∧ ∀ x : U, x ∈ s.val ↔ G.Adj x.val y :=
    fun s => s.property
  choose b _ hb using hex
  have hi : Function.Injective (fun s => pat G A (b s)) := by
    intro s t he
    apply Subtype.ext
    ext x
    rw [hb s x,hb t x]
    have hx : x.val ∈ A := x.property
    simpa [pat,hx] using congrArg (fun S => x.val ∈ S) he
  have hi' : Function.Injective b := fun s t he => hi (congrArg (pat G A) he)
  refine ⟨A,univ.image b,hne,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi',card_univ,Set.fintypeCard_eq_ncard]
    exact hc
  · intro x hx y hy he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact congrArg b (hi he)
  · intro V hv hv'
    rw [add_mul,one_mul]
    by_contra! hf
    exact hv'.not_ge (hmin V (mem_filter.mpr ⟨mem_univ _,hv,by omega⟩))

theorem degree_calc (q d : ℕ) (hq : 64 ≤ q) (hd : 4*(48*(d+1))+1 ≤ q) :
    4 * (4 * (8*q^2+1)^3 * (4 * (48*(d+1))+1)) + 1 ≤ q^16 := by
  have hq' : 0 < q := by omega
  have h₁ : 8*q^2 + 1 ≤ q^3 := by
    have := Nat.mul_le_mul_right (q^2) hq
    nlinarith [show 0 < q^2 by positivity]
  have h₂ : 0 < q^10 := by positivity
  calc
    _ ≤ 4 * (4 * (q^3)^3 * q) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)) hd)) _
    _ = 16 * q^10 + 1 := by ring
    _ ≤ q*q^10 := by nlinarith [Nat.mul_le_mul_right (q^10) hq]
    _ = q^11 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hq' (by decide)

theorem linear_profile {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C) :
    ∃ k : ℕ, ∀ n (G : SimpleGraph (Fin n)), G ∈ C n → LinearProfile G k := by
  obtain ⟨c,hc,hsmall⟩ := small_nat hs
  obtain ⟨d,htr⟩ := trace_of_count C hh hs
  let q := 1024 * (c^2+1) + (4*(48*(d+1))+1)
  let K := 8*q^2+1
  let T := 4 * K^3 * (4 * (48*(d+1))+1)
  have hq : 1024 * (c^2+1) ≤ q := Nat.le_add_right _ _
  have hq' : 64 ≤ q := by omega
  have hk : 1 < K := by unfold K; nlinarith
  have ht : 0 < T := by unfold T; positivity
  have hm : 0 < q^2 := by positivity
  have hd : 4*T+1 ≤ q^16 := degree_calc q d hq' (Nat.le_add_left _ _)
  refine ⟨8*q^2,?_⟩
  intro n G hG
  by_contra hfalse
  obtain ⟨A,B,ha,hb,hi,hmin⟩ := large_set hfalse
  obtain ⟨R,base,hr,hcost,hbase⟩ := approximate G A B (htr n G hG) hmin hk T rfl
  obtain ⟨rep,Q,E,hsep,hrep,he,hec,hD⟩ := good_rows G A B ht R base hcost hbase
  have hmark := few_markers G A E ha hk hmin R Q hr hsep
  have hE : q^2 * (3*A.card) ≤ E.card := by
    rw [mul_assoc 8] at hb
    rw [mul_left_comm]
    omega
  obtain ⟨Z,m,hmp,hz,hb',ha'⟩ := extract_core G A Q rep R E (q^2) (4*T+1) hm ha
    hsep hrep hmark hE hD (hi.mono (show (↑E : Set (Fin n)) ⊆ ↑B from he))
  exact contradiction_core G hh hG hc hsmall hq hd Z hmp hz hb' ha'

theorem quadratic {C : GraphClass} (hh : IsHereditary C) (hs : IsSmall C) :
    ∃ k : ℕ, Encoding C (fun n => k * (1 + Nat.log 2 n) ^ 2) := by
  obtain ⟨_,h⟩ := linear_profile hh hs
  exact quadratic_of_linear h

end OMA.Core

namespace OMA.Stable

open Finset OMA.Core OMA.Patterns OMA.Packing
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def classes (A : Finset (Fin n)) := univ.image (pat G A)

def Divides (A : Finset (Fin n)) (i : Fin n) (s : Finset (Fin n)) : Prop :=
  (∃ x, pat G A x = s ∧ G.Adj i x) ∧ (∃ y, pat G A y = s ∧ ¬ G.Adj i y)

theorem split_count (A : Finset (Fin n)) (i : Fin n) :
    (classes G A).card + ((classes G A).filter (Divides G A i)).card ≤
      (classes G (insert i A)).card := by
  classical
  let B := insert i A
  let lift := fun s : Finset (Fin n) => s ∩ A
  let J := classes G B
  let F := fun s => J.filter (fun p => lift p = s)
  have heq (x : Fin n) : lift (pat G B x) = pat G A x := by
    ext a
    by_cases ha : a ∈ A <;> simp [lift,B,pat,ha]
  have ht (s : Finset (Fin n)) (hs : s ∈ classes G A) :
      1 + (if Divides G A i s then 1 else 0) ≤ (F s).card := by
    have he (x : Fin n) (hx : pat G A x = s) : pat G B x ∈ F s :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),(heq x).trans hx⟩
    split
    · rename_i h
      obtain ⟨⟨x,hx,hix⟩,y,hy,hiy⟩ := h
      have hne : pat G B x ≠ pat G B y := by
        intro h'
        have hc := congrArg (fun T => i ∈ T) h'
        simp [pat,B,hix,hiy] at hc
      exact one_lt_card.mpr ⟨_,he x hx,_,he y hy,hne⟩
    · obtain ⟨x,_,hx⟩ := mem_image.mp hs
      exact card_pos.mpr ⟨_,he _ hx⟩
  have hh : ∀ x ∈ J, lift x ∈ classes G A := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    rw [heq]
    exact mem_image_of_mem _ (mem_univ _)
  have he : J.card = ∑ s ∈ classes G A, (F s).card := card_eq_sum_card_fiberwise hh
  have hi := sum_le_sum ht
  rw [sum_add_distrib, ← sum_filter,sum_const,sum_const] at hi
  simpa [smul_eq_mul] using hi.trans_eq he.symm

end OMA.Stable

namespace OMA.LogTree

/-- Self-delimiting code of a bit string, as a comb. -/
def ofList : List Bool → Row
  | [] => .tip true
  | b :: bs => .fork (.tip b) (ofList bs)

theorem ofList_cost (l : List Bool) : (ofList l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ofList, Row.cost, ih]

theorem ofList_inj : Function.Injective ofList := by
  intro l
  induction l with
  | nil => intro m h; cases m with
    | nil => rfl
    | cons b bs => simp [ofList] at h
  | cons b bs ih => intro m h; cases m with
    | nil => simp [ofList] at h
    | cons c cs =>
      simp only [ofList, Row.fork.injEq, Row.tip.injEq] at h
      rw [h.1, ih h.2]

theorem bits_inj : Function.Injective Nat.bits := by
  intro a b h
  apply Nat.digits_inj_iff.mp (show Nat.digits 2 a = Nat.digits 2 b from ?_)
  rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]

end OMA.LogTree
namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

abbrev Part (n : ℕ) := Finset (Fin n)

theorem pat_sub {A B : Part n} (h : A ⊆ B) (x : Fin n) :
    pat G B x ∩ A = pat G A x := by
  ext i
  simp only [pat, mem_inter, mem_filter]
  exact ⟨fun p => ⟨p.2,p.1.2⟩, fun p => ⟨⟨h p.1,p.2⟩,p.1⟩⟩

theorem see {A : Part n} {x z : Fin n} (h : pat G A x = pat G A z)
    {y : Fin n} (hy : y ∈ A) : G.Adj x y ↔ G.Adj z y := by
  have ht : y ∈ pat G A x ↔ y ∈ pat G A z := by rw [h]
  simpa [pat,hy,G.adj_comm y x,G.adj_comm y z] using ht

noncomputable def errors (A B : Part n) (x : Fin n) (f : Part n → Bool) :=
  B.filter (fun y => ¬ (G.Adj x y ↔ f (pat G A y) = true))

def Fits (A B : Part n) (D : ℕ) (x : Fin n) : Prop :=
  ∃ f : Part n → Bool, (errors G A B x f).card ≤ D

/-- Tests at level t induce the partition by equal traces. The next tests
meet each part, and the ones two steps ahead test the default predictions. -/
structure Chain (S : ℕ → Part n) (L C D : ℕ) : Prop where
  start : S 0 = ∅
  stop : ∀ t, L ≤ t → S t = univ
  mono : ∀ t, S t ⊆ S (t+1)
  reps : ∀ t (y : Fin n), ∃ z ∈ S (t+1), pat G (S t) z = pat G (S t) y
  few : ∀ t (x : Fin n), ((classes G (S t)).filter (Divides G (S t) x)).card ≤ C
  fit : ∀ t, t < L → ∀ x, Fits G (S t) (S (t+2)) D x


theorem image_mono {A B U V : Part n} (ha : A ⊆ B) (hu : U ⊆ V) :
    (U.image (pat G A)).card ≤ (V.image (pat G B)).card := by
  have h : U.image (pat G A) ⊆ (V.image (pat G B)).image (fun p => p ∩ A) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (hu hx),pat_sub G ha x⟩
  exact (card_le_card h).trans card_image_le

def Limit (k : ℕ) : Prop :=
  ∀ A : Part n, A.Nonempty → (classes G A).card ≤ k * A.card

theorem limit_aux {k : ℕ} (hl : Limit G k) (A : Part n) :
    (classes G A).card ≤ k * A.card + 1 := by
  by_cases h : A.Nonempty
  · exact (hl A h).trans (by omega)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_add]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    simp [pat]

noncomputable def apart (W : Part n) (x y : Fin n) :=
  (W.filter (fun j => splits G j (x,y))).card

def Spread (W R : Part n) (D : ℕ) : Prop :=
  (∀ x ∈ R, D < W.card) ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → D < apart G W x y

theorem spread_mono {W V R : Part n} {D : ℕ} (h : Spread G W R D) (hle : W ⊆ V) :
    Spread G V R D := by
  refine ⟨fun x hx => (h.1 x hx).trans_le (card_le_card hle),?_⟩
  intro x hx y hy hxy
  exact (h.2 x hx y hy hxy).trans_le (card_le_card (filter_subset_filter _ hle))

theorem spread_add {W A R : Part n} {D : ℕ} {x : Fin n}
    (h : Spread G W R D) (hs : R ⊆ A) (hx : ¬ Fits G A W D x) :
    Spread G W (insert x R) D := by
  have hw : D < W.card := by
    by_contra! h'
    exact hx ⟨fun _ => false, (card_filter_le _ _).trans h'⟩
  have hr (y : Fin n) (hy : y ∈ R) : D < apart G W x y := by
    by_contra! he
    refine hx ⟨fun s => decide (y ∈ s), le_trans (card_le_card ?_) he⟩
    intro j hj
    refine mem_filter.mpr ⟨(mem_filter.mp hj).1,?_⟩
    have hbad := (mem_filter.mp hj).2
    simpa [splits,pat,hs hy,G.adj_comm x j,G.adj_comm y j] using hbad
  refine ⟨fun _ _ => hw,?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|hA
  · exact hr b ((mem_insert.mp hb).resolve_left (Ne.symm hab))
  rcases mem_insert.mp hb with rfl|hB
  · have he : apart G W b a = apart G W a b := by
      unfold apart
      exact congrArg Finset.card (filter_congr (fun _ _ => not_congr iff_comm))
    exact (hr a hA).trans_eq he
  · exact h.2 a hA b hB hab

theorem spread_size {W R : Part n} {D c : ℕ} (h : Spread G W R D)
    (hc : Cheap G c) : D * R.card ≤ (c+1)*W.card := by
  classical
  by_cases hr : 1 < R.card
  · let w (i : Fin n) := if i ∈ W then 1 else 0
    obtain ⟨x,hx,y,hy,hxy,hs⟩ := hc R hr w
    have hw : weight w = W.card := by simp [weight,w]
    have hp : price w (splits G) (x,y) = apart G W x y := by
      calc
        _ = ∑ j : Fin n, if j ∈ W then (if splits G j (x,y) then 1 else 0) else 0 := by
          apply sum_congr rfl
          intro j _
          unfold w
          split_ifs <;> rfl
        _ = _ := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_filter, sum_const,
            smul_eq_mul, mul_one]
          rfl
    rw [hw,hp] at hs
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (h.2 x hx y hy hxy).le).trans
      (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)))
  · by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      exact (show D * R.card ≤ D by simpa using Nat.mul_le_mul_left D (show R.card ≤ 1 by omega)).trans
        ((h.1 x hx).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    · simp [not_nonempty_iff_eq_empty.mp he]

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def score (S : ℕ → Part n) : ℕ → ℕ
  | 0 => 0
  | t+1 => (S t ∩ S (t+1)).card + ((S (t+1)).image (pat G (S t))).card

theorem score_mono {S T : ℕ → Part n} (h : ∀ t, S t ⊆ T t) (t : ℕ) :
    score G S t ≤ score G T t := by
  cases t with
  | zero => exact le_rfl
  | succ i =>
    exact Nat.add_le_add (card_le_card (inter_subset_inter (h i) (h (i+1))))
      (image_mono G (h i) (h (i+1)))

/-- Each test is paid for by the previous level, by a separated
family R, or by an increase in the number of distinct traces. -/
def Paid (k D : ℕ) (S : ℕ → Part n) (t : ℕ) : Prop :=
  ∃ R ⊆ S t, Spread G (S (t+2)) R D ∧
    2*k * (S t).card ≤ 2*k * (score G S t + R.card) + (classes G (S t)).card

theorem paid_mono {S T : ℕ → Part n} {k D t : ℕ}
    (h : ∀ i, S i ⊆ T i) (ht : T t = S t) (hp : Paid G k D S t) : Paid G k D T t := by
  obtain ⟨R,hr,hd,hc⟩ := hp
  refine ⟨R,hr.trans (h t),spread_mono G hd (h _),?_⟩
  rw [ht]
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (score_mono G h t) _)) _)

theorem paid_add {S T : ℕ → Part n} {k D t : ℕ} {x : Fin n}
    (h : ∀ i, S i ⊆ T i) (ht : T t = insert x (S t))
    (hx : x ∉ S t) (hp : Paid G k D S t)
    (hw : score G S t < score G T t ∨
      2*k < ((classes G (S t)).filter (Divides G (S t) x)).card ∨
      ¬ Fits G (S t) (S (t+2)) D x) : Paid G k D T t := by
  obtain ⟨R,hr,hd,hc⟩ := hp
  have hs := score_mono G h t
  have hsc := Nat.mul_le_mul_left (2*k) hs
  have ht' := split_count G (S t) x
  rw [← ht] at ht'
  have hsize : (T t).card = (S t).card + 1 := ht ▸ card_insert_of_notMem hx
  rw [mul_add] at hc
  by_cases he : Fits G (S t) (S (t+2)) D x
  · refine ⟨R,hr.trans (h t),spread_mono G hd (h _),?_⟩
    rw [hsize, mul_add, mul_one, mul_add]
    rcases hw with hw|hw|hw
    · have hbig := Nat.mul_le_mul_left (2*k) (show score G S t + 1 ≤ score G T t from hw)
      rw [mul_add,mul_one] at hbig
      omega
    · omega
    · contradiction
  · have hi : insert x R ⊆ T t := by rw [ht]; exact insert_subset_insert x hr
    refine ⟨_,hi,spread_mono G (spread_add G hd hr he) (h _),?_⟩
    rw [card_insert_of_notMem (fun h => hx (hr h)),hsize, mul_add, mul_one, mul_add, mul_add, mul_one]
    omega

theorem paid_size {S : ℕ → Part n} {k c D B t : ℕ} (hk : 0 < k)
    (hl : Limit G k) (hc : Cheap G c) (hB : B = 8*(k+1)) (hD : D = 4*(c+1)*B^2)
    (hw : (S (t+2)).card ≤ B^(t+2))
    (hu : ∀ i, t = i+1 → (S i).card ≤ B^i)
    (hp : Paid G k D S t) :
    (S t).card ≤ B^t ∧ (t = 0 → S t = ∅) := by
  obtain ⟨R,hr,hs,hp⟩ := hp
  have hB' : 0 < B := by rw [hB]; positivity
  have hr' : 4*R.card ≤ B^t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (c+1)*B^2 by positivity)
    calc
      _ = D * R.card := by rw [hD]; ring
      _ ≤ (c+1)*(S (t+2)).card := spread_size G hs hc
      _ ≤ (c+1)*B^(t+2) := Nat.mul_le_mul_left _ hw
      _ = _ := by rw [pow_add]; ring
  by_cases he : (S t).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he]
    simp
  have hs' : (S t).card ≤ 2 * (score G S t + R.card) := by
    have hh := hl (S t) he
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← mul_assoc k 2,mul_comm k 2]
    rw [mul_assoc 2 k, mul_assoc 2 k] at hp
    rw [mul_assoc 2 k]
    omega
  cases t with
  | zero =>
    rw [pow_zero] at hr'
    rw [score] at hs'
    have := card_pos.mpr he
    omega
  | succ i =>
    have h₁ := hu i rfl
    have h₂ := limit_aux G hl (S i)
    have h₃ : (S i ∩ S (i+1)).card ≤ (S i).card := card_le_card inter_subset_left
    have h₄ := image_mono G (Subset.refl (S i)) (subset_univ (S (i+1)))
    have h₅ : score G S (i+1) ≤ 2*(k+1)*B^i := by
      change _ ≤ (classes G (S i)).card at h₄
      rw [score]
      have h₆ := Nat.mul_le_mul_left k h₁
      have h₇ : 0 < B^i := by positivity
      rw [mul_assoc,add_mul,one_mul]
      omega
    have h₆ : 4*(2*(k+1)*B^i) = B^(i+1) := by rw [pow_succ,hB]; ring
    exact ⟨by omega,by simp⟩

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

structure Feasible (k D B L : ℕ) (S : ℕ → Part n) : Prop where
  bound : ∀ t, (S t).card ≤ B^t
  paid : ∀ t, t < L → Paid G k D S t
  stop : ∀ t, L ≤ t → S t = univ

theorem maximize (P : (ℕ → Part n) → Prop) (L : ℕ) (hp : ∃ S, P S) :
    ∃ S, P S ∧ ∀ T, P T → (∀ i, S i ⊆ T i) → ∀ t, t < L → T t ⊆ S t := by
  classical
  let size (S : ℕ → Part n) := ∑ t ∈ range L, (S t).card
  let F := (range (L*n+1)).filter (fun i => ∃ S, P S ∧ size S = i)
  have hmem (S) (h : P S) : size S ∈ F := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),S,h,rfl⟩
    calc
      _ ≤ ∑ _t ∈ range L, n := sum_le_sum fun t _ => by simpa using (S t).card_le_univ
      _ = _ := by simp
  obtain ⟨A,ha⟩ := hp
  obtain ⟨i,hi,hmax⟩ := exists_max_image F id ⟨_,hmem A ha⟩
  obtain ⟨S,hs,rfl⟩ := (mem_filter.mp hi).2
  refine ⟨S,hs,?_⟩
  intro T ht hst t hlt
  by_contra hbad
  have hh : size S < size T := sum_lt_sum (fun j _ => card_le_card (hst j))
    ⟨t,mem_range.mpr hlt,card_lt_card ⟨hst t,hbad⟩⟩
  exact hh.not_ge (hmax _ (hmem T ht))

/-- Maximize the total size of the tests under the payment and size
bounds. A violation of any required property would pay for a new test. -/
theorem chain_exists {k c B D L : ℕ} (hk : 0 < k) (hl : Limit G k) (hc : Cheap G c)
    (hB : B = 8*(k+1)) (hD : D = 4*(c+1)*B^2) (hL : 0 < L) (hn : n ≤ B^L) :
    ∃ S, Chain G S L (2*k) D := by
  classical
  have hB' : 0 < B := by rw [hB]; positivity
  let A (t : ℕ) : Part n := if t < L then ∅ else univ
  have ha : Feasible G k D B L A := by
    refine ⟨?_,?_,fun t ht => if_neg ht.not_gt⟩
    · intro t
      unfold A
      split
      · simp
      · rename_i h
        rw [card_univ,Fintype.card_fin]
        exact hn.trans (Nat.pow_le_pow_right hB' (by omega))
    · intro t ht
      refine ⟨∅,empty_subset _,⟨by simp, by simp⟩,?_⟩
      rw [show A t = ∅ from if_pos ht,card_empty,mul_zero]
      exact Nat.zero_le _
  obtain ⟨S,hS,hmax⟩ := maximize (Feasible G k D B L) L ⟨A,ha⟩
  have fixpt (t : ℕ) (ht : t < L) (x : Fin n) (hx : x ∉ S t)
      (T : ℕ → Part n) (he : T t = insert x (S t)) (he' : ∀ i, i ≠ t → T i = S i) :
      score G T t ≤ score G S t ∧
      ((classes G (S t)).filter (Divides G (S t) x)).card ≤ 2*k ∧
      Fits G (S t) (S (t+2)) D x := by
    have hst (i : ℕ) : S i ⊆ T i := by
      by_cases hi : i = t
      · rw [hi,he]; exact subset_insert _ _
      · rw [he' i hi]
    by_contra! hw
    have hw' : score G S t < score G T t ∨
        2*k < ((classes G (S t)).filter (Divides G (S t) x)).card ∨
        ¬ Fits G (S t) (S (t+2)) D x := by
      by_cases h₁ : score G T t ≤ score G S t
      · by_cases h₂ : ((classes G (S t)).filter (Divides G (S t) x)).card ≤ 2*k
        · exact Or.inr (Or.inr (hw h₁ h₂))
        · exact Or.inr (Or.inl (not_le.mp h₂))
      · exact Or.inl (not_le.mp h₁)
    have hp := paid_add G hst he hx (hS.paid t ht) hw'
    have hT : Feasible G k D B L T := by
      refine ⟨?_,?_,fun i hi => (he' i (by omega)).trans (hS.stop i hi)⟩
      · intro i
        by_cases hit : i = t
        · subst i
          exact (paid_size G hk hl hc hB hD (by rw [he' (t+2) (by omega)]; exact hS.bound _)
            (fun j hj => by rw [he' j (by omega)]; exact hS.bound _) hp).1
        · rw [he' i hit]
          exact hS.bound _
      · intro i hi
        by_cases hit : i = t
        · exact hit.symm ▸ hp
        · exact paid_mono G hst (he' i hit) (hS.paid i hi)
    exact hx (hmax T hT hst t ht (by rw [he]; exact mem_insert_self _ _))
  have prev (t : ℕ) (x : Fin n) (hx : x ∉ S (t+1)) :
      x ∉ S t ∧ pat G (S t) x ∈ (S (t+1)).image (pat G (S t)) := by
    have ht : t+1 < L := by
      by_contra! hh
      exact hx (by rw [hS.stop _ hh]; exact mem_univ _)
    let T := Function.update S (t+1) (insert x (S (t+1)))
    have he : T (t+1) = insert x (S (t+1)) := Function.update_self _ _ _
    have he' (i) (h : i ≠ t+1) : T i = S i := Function.update_of_ne h _ _
    have hf := (fixpt _ ht x hx T he he').1
    rw [score,score,he' t (by omega),he,image_insert] at hf
    have h₁ := card_le_card (inter_subset_inter (Subset.refl (S t))
      (subset_insert x (S (t+1))))
    have h₂ := card_le_card (subset_insert (pat G (S t) x) ((S (t+1)).image (pat G (S t))))
    constructor
    · intro hh
      have hs : S t ∩ S (t+1) ⊂ S t ∩ insert x (S (t+1)) := by
        refine ⟨inter_subset_inter (Subset.refl _) (subset_insert _ _),?_⟩
        intro hr
        exact hx (mem_inter.mp (hr (mem_inter.mpr ⟨hh,mem_insert_self _ _⟩))).2
      have := card_lt_card hs
      omega
    · by_contra hm
      rw [card_insert_of_notMem hm] at hf
      omega
  have data (t : ℕ) (x : Fin n) :
      ((classes G (S t)).filter (Divides G (S t) x)).card ≤ 2*k ∧
      Fits G (S t) (S (t+2)) D x := by
    by_cases hx : x ∈ S t
    · constructor
      · have h := split_count G (S t) x
        rw [insert_eq_of_mem hx] at h
        omega
      · refine ⟨fun s => decide (x ∈ s),?_⟩
        simp [errors,pat,hx]
    · have ht : t < L := by
        by_contra! hh
        exact hx (by rw [hS.stop _ hh]; exact mem_univ _)
      exact (fixpt t ht x hx (Function.update S t (insert x (S t)))
        (Function.update_self _ _ _) (fun _ hi => Function.update_of_ne hi _ _)).2
  refine ⟨S,?_,hS.stop,?_,?_,fun t x => (data t x).1,fun t _ x => (data t x).2⟩
  · exact (paid_size G hk hl hc hB hD (hS.bound 2)
      (fun i _ => hS.bound i) (hS.paid 0 hL)).2 rfl
  · intro t x hx
    by_contra he
    exact (prev t x he).1 hx
  · intro t y
    by_cases h : y ∈ S (t+1)
    · exact ⟨y,h,rfl⟩
    · exact mem_image.mp (prev t y h).2

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n L C D : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)

abbrev Answers (n : ℕ) := ℕ → Fin n → Part n → Bool

structure Predicts (f : Answers n) (D : ℕ) : Prop where
  same : ∀ t x z, pat G (S (t+2)) x = pat G (S (t+2)) z → f t x = f t z
  sample : ∀ t x y, ∃ z ∈ S (t+2), pat G (S t) z = pat G (S t) y ∧
    (G.Adj x z ↔ f t x (pat G (S t) y) = true)
  cost : ∀ t x, (errors G (S t) (S (t+2)) x (f t x)).card ≤ D

theorem predictions (h : Chain G S L C D) :
    ∃ f : Answers n, Predicts G S f D := by
  classical
  have fit (t : ℕ) (x : Fin n) : Fits G (S t) (S (t+2)) D x := by
    by_cases ht : t < L
    · exact h.fit t ht x
    · have hx : x ∈ S t := by rw [h.stop t (by omega)]; exact mem_univ _
      refine ⟨fun s => decide (x ∈ s),?_⟩
      simp [errors,pat,hx]
  let good (t : ℕ) (p : Part n) (f : Part n → Bool) :=
    ((S (t+2)).filter (fun y => ¬(y ∈ p ↔ f (pat G (S t) y) = true))).card ≤ D
  let g (t : ℕ) (p : Part n) := Classical.epsilon (good t p)
  have eg (t : ℕ) (x : Fin n) (f : Part n → Bool) :
      good t (pat G (S (t+2)) x) f ↔ (errors G (S t) (S (t+2)) x f).card ≤ D := by
    unfold good errors
    have he (y : Fin n) (hy : y ∈ S (t+2)) : y ∈ pat G (S (t+2)) x ↔ G.Adj x y := by
      simp [pat,hy,G.adj_comm]
    rw [filter_congr (s := S (t+2))
      (show ∀ y ∈ S (t+2), (¬(y ∈ pat G (S (t+2)) x ↔ f (pat G (S t) y) = true)) ↔
        (¬(G.Adj x y ↔ f (pat G (S t) y) = true)) from fun y hy => by rw [he y hy])]
  have gc (t : ℕ) (x : Fin n) :
      (errors G (S t) (S (t+2)) x (g t (pat G (S (t+2)) x))).card ≤ D := by
    apply (eg t x _).mp
    apply Classical.epsilon_spec
    obtain ⟨f,hf⟩ := fit t x
    exact ⟨f,(eg t x f).mpr hf⟩
  let ok (t : ℕ) (p b : Part n) :=
    ∃ y ∈ S (t+2), pat G (S t) y = b ∧ (y ∈ p ↔ g t p b = true)
  let fix (t : ℕ) (p b : Part n) := if ok t p b then g t p b else !(g t p b)
  let f : Answers n := fun t x => fix t (pat G (S (t+2)) x)
  have me (t : ℕ) (x y : Fin n) (hy : y ∈ S (t+2)) :
      y ∈ pat G (S (t+2)) x ↔ G.Adj x y := by simp [pat,hy,G.adj_comm]
  refine ⟨f,fun t x z he => congrArg (fix t) he,?_,?_⟩
  · intro t x y
    let p := pat G (S (t+2)) x
    let b := pat G (S t) y
    change ∃ z ∈ S (t+2), pat G (S t) z = b ∧ (G.Adj x z ↔ fix t p b = true)
    unfold fix
    split
    · rename_i ho
      obtain ⟨z,hz,he,he'⟩ := ho
      exact ⟨z,hz,he,(me t x z hz).symm.trans he'⟩
    · rename_i ho
      obtain ⟨z,hz,he⟩ := h.reps t y
      have hz' := h.mono (t+1) hz
      refine ⟨z,hz',he,?_⟩
      have hn : ¬(G.Adj x z ↔ g t p b = true) :=
        fun he' => ho ⟨z,hz',he,(me t x z hz').trans he'⟩
      cases hv : g t p b <;> simp [hv] at hn ⊢ <;> tauto
  · intro t x
    refine (card_le_card ?_).trans (gc t x)
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy,fun he' => he ?_⟩
    have ho : ok t (pat G (S (t+2)) x) (pat G (S t) y) :=
      ⟨y,hy,rfl,(me t x y hy).trans he'⟩
    simpa only [f,fix,if_pos ho] using he'

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n L M C D : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)

abbrev Lists (n : ℕ) := ℕ → Fin n → Finset (Part n)

def up (t : ℕ) (b : Part n) := b ∩ S t

noncomputable def cell (t : ℕ) (x : Fin n) := pat G (S t) x

structure Atlas (f : Answers n) (N : Lists n) (L M : ℕ) : Prop where
  mono : ∀ t, S t ⊆ S (t+1)
  stable : S (L+1) = S L
  root : ∀ x y, cell G S 0 y ∈ N 0 x
  one : ∀ x, N 0 x = {∅}
  width : ∀ t x, (N t x).card ≤ M
  real : ∀ t x, N t x ⊆ classes G (S t)
  above : ∀ t x, (N (t+1) x).image (up S t) ⊆ N t x
  leaf : ∀ t x b, b ∈ N t x → b ∉ (N (t+1) x).image (up S t) →
    ∀ z, cell G S (t+1) z = cell G S (t+1) x → b ∈ N t z
  correct : ∀ t x y, cell G S (t+1) y ∉ N (t+1) x →
    (G.Adj x y ↔ f t x (cell G S t y) = true)
  bottom : ∀ x y, G.Adj x y ↔ f L x (cell G S L y) = true

theorem up_cell {f : Answers n} {N : Lists n} (h : Atlas G S f N L M)
    (t : ℕ) (x : Fin n) : up S t (cell G S (t+1) x) = cell G S t x :=
  pat_sub G (h.mono t) x

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing
open scoped Classical

variable {n L C D : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)

/-- List a child precisely when its parent's default fails somewhere
on it. A listed child that is constant has a sample witnessing this failure. -/
theorem build_lists (h : Chain G S L C D) {f : Answers n} (hf : Predicts G S f D) :
    ∃ N : Lists n, Atlas G S f N L (C+D+1) := by
  classical
  let N : Lists n := fun t x => match t with
    | 0 => {∅}
    | j+1 => (errors G (S j) univ x (f j x)).image (cell G S (j+1))
  let bad (t : ℕ) (x y : Fin n) := ¬ (G.Adj x y ↔ f t x (cell G S t y) = true)
  have next (t : ℕ) (x : Fin n) (b : Part n) :
      b ∈ N (t+1) x ↔ ∃ y, cell G S (t+1) y = b ∧ bad t x y := by
    change b ∈ (errors G (S t) univ x (f t x)).image (cell G S (t+1)) ↔ _
    simp only [mem_image, errors, mem_filter, mem_univ, true_and, bad,cell,and_comm]
  have hu (t : ℕ) (y : Fin n) : up S t (cell G S (t+1) y) = cell G S t y :=
    pat_sub G (h.mono t) y
  have agree (t : ℕ) (x y z : Fin n) (he : cell G S t z = cell G S t y)
      (hn : ¬ Divides G (S t) x (cell G S t y)) : G.Adj x z ↔ G.Adj x y :=
    ⟨fun hz => Classical.byContradiction fun hy => hn ⟨⟨z,he,hz⟩,y,rfl,hy⟩,
      fun hy => Classical.byContradiction fun hz => hn ⟨⟨y,rfl,hy⟩,z,he,hz⟩⟩
  have divided (t : ℕ) (x : Fin n) (b : Part n) :
      b ∈ (N (t+1) x).image (up S t) ↔ Divides G (S t) x b := by
    constructor
    · intro hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨y,rfl,hy⟩ := (next t x c).mp hc
      rw [hu]
      by_contra hn
      obtain ⟨z,_,hz,hz'⟩ := hf.sample t x y
      exact hy ((agree t x y z hz hn).symm.trans hz')
    · rintro ⟨⟨y,hy,hxy⟩,z,hz,hxz⟩
      have add (u : Fin n) (he : cell G S t u = b) (hb : bad t x u) :
          b ∈ (N (t+1) x).image (up S t) :=
        mem_image.mpr ⟨_,(next t x _).mpr ⟨u,rfl,hb⟩,(hu t u).trans he⟩
      by_cases hb : bad t x y
      · exact add y hy hb
      · apply add z hz
        intro he
        apply hb
        intro hyes
        change G.Adj x y ↔ f t x (pat G (S t) y) = true at hyes
        change G.Adj x z ↔ f t x (pat G (S t) z) = true at he
        rw [hy,← hz,← he] at hyes
        exact hxz (hyes.mp hxy)
  have uniform (t : ℕ) (x : Fin n) (b : Part n) (hb : b ∉ N t x) :
      ¬ Divides G (S t) x b := by
    rintro ⟨⟨y,hy,hxy⟩,z,hz,hxz⟩
    change cell G S t y = b at hy
    change cell G S t z = b at hz
    cases t with
    | zero =>
      apply hb
      rw [← hy,cell,h.start]
      simp [N,pat]
    | succ t =>
      have val (u : Fin n) (he : cell G S (t+1) u = b) :
          G.Adj x u ↔ f t x (up S t b) = true := by
        rw [← he,hu]
        exact of_not_not fun hd => hb ((next t x _).mpr ⟨u,he,hd⟩)
      exact hxz ((val z hz).mpr ((val y hy).mp hxy))
  have sample_error (t : ℕ) (x : Fin n) (b : Part n) (hb : b ∈ N (t+1) x)
      (hn : ¬ Divides G (S (t+1)) x b) :
      ∃ y ∈ S (t+2), cell G S (t+1) y = b ∧ bad t x y := by
    obtain ⟨z,rfl,hz⟩ := (next t x b).mp hb
    obtain ⟨y,hy,he⟩ := h.reps (t+1) z
    have hp : cell G S t y = cell G S t z :=
      (hu t y).symm.trans ((congrArg (up S t) he).trans (hu t z))
    refine ⟨y,hy,he,?_⟩
    unfold bad
    rwa [hp,agree (t+1) x z y he hn]
  refine ⟨N,h.mono,(h.stop _ (by omega)).trans (h.stop L le_rfl).symm,
    ?_,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    rw [cell,h.start]
    simp [N,pat]
  · intro t x
    cases t with
    | zero => simp [N]
    | succ t =>
      let E := errors G (S t) (S (t+2)) x (f t x)
      let F := (classes G (S (t+1))).filter (Divides G (S (t+1)) x)
      have hs : N (t+1) x ⊆ F ∪ E.image (cell G S (t+1)) := by
        intro b hb
        by_cases hd : Divides G (S (t+1)) x b
        · obtain ⟨y,hy,_⟩ := (next t x b).mp hb
          exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨y,mem_univ _,hy⟩,hd⟩)
        · obtain ⟨y,hy,he,hb'⟩ := sample_error t x b hb hd
          exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hb'⟩,he⟩)
      have ha := (card_le_card hs).trans (card_union_le _ _)
      exact ha.trans ((Nat.add_le_add (h.few _ x)
        (card_image_le.trans (hf.cost t x))).trans (Nat.le_succ _))
  · intro t x b hb
    cases t with
    | zero =>
      have he : b = ∅ := mem_singleton.mp hb
      exact mem_image.mpr ⟨x,mem_univ _,by simp [h.start,pat,he]⟩
    | succ t =>
      obtain ⟨y,hy,_⟩ := (next t x b).mp hb
      exact mem_image.mpr ⟨y,mem_univ _,hy⟩
  · intro t x b hb
    exact of_not_not fun hn => uniform t x b hn ((divided t x b).mp hb)
  · intro t x b hb hn z hz
    cases t with
    | zero => exact hb
    | succ t =>
      obtain ⟨y,hy,he,he'⟩ := sample_error t x b hb (fun hh => hn ((divided _ _ _).mpr hh))
      refine (next t z b).mpr ⟨y,he,?_⟩
      unfold bad
      rwa [hf.same t z x hz, see G hz hy]
  · intro t x y hn
    exact of_not_not fun he => hn ((next t x _).mpr ⟨y,rfl,he⟩)
  · intro x y
    obtain ⟨z,_,he,ha⟩ := hf.sample L x y
    have hx : x ∈ S L := by rw [h.stop L le_rfl]; exact mem_univ _
    exact (G.adj_comm x y).trans ((see G he hx).symm.trans ((G.adj_comm z x).trans ha))

end OMA.Ladder

namespace OMA.Names

open Finset
open scoped Classical

variable {α : Type} [Fintype α]

noncomputable def index (x : α) := (Fintype.equivFin α x).val

def precedes (w : α → ℕ) (x y : α) :=
  w y < w x ∨ w y = w x ∧ index x ≤ index y

noncomputable def first (A : Finset α) (w : α → ℕ) (y : α) :=
  A.filter (fun x => precedes w x y)

noncomputable def rank (A : Finset α) (w : α → ℕ) (y : α) :=
  (first A w y).card

theorem self_first {A : Finset α} (w : α → ℕ) {y : α} (h : y ∈ A) : y ∈ first A w y :=
  mem_filter.mpr ⟨h,Or.inr ⟨rfl,le_rfl⟩⟩

theorem rank_pos {A : Finset α} (w : α → ℕ) {y : α} (h : y ∈ A) : 0 < rank A w y :=
  card_pos.mpr ⟨_,self_first w h⟩

theorem rank_le (A : Finset α) (w : α → ℕ) (y : α) : rank A w y ≤ A.card :=
  card_filter_le _ _

theorem rank_inj {A : Finset α} (w : α → ℕ) {y z : α} (hy : y ∈ A) (hz : z ∈ A)
    (he : rank A w y = rank A w z) : y = z := by
  have aux {u v : α} (hu : u ∈ A) (h : rank A w u = rank A w v) :
      precedes w u v := by
    by_contra hn
    have hs : first A w v ⊂ first A w u := by
      refine ⟨?_,fun hs => hn (mem_filter.mp (hs (self_first w hu))).2⟩
      intro a ha
      obtain ⟨ha,hav⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨ha,?_⟩
      unfold precedes at *
      omega
    exact (card_lt_card hs).ne h.symm
  have h₁ := aux hy he
  have h₂ := aux hz he.symm
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  change index y = index z
  unfold precedes at h₁ h₂
  omega

theorem rank_cost (A : Finset α) (w : α → ℕ) (y : α) :
    rank A w y * w y ≤ ∑ z ∈ A, w z := by
  calc
    _ = ∑ _z ∈ first A w y, w y := by simp [rank]
    _ ≤ ∑ z ∈ first A w y, w z := by
      apply sum_le_sum
      intro z hz
      rcases (mem_filter.mp hz).2 with h|h
      · exact h.le
      · exact h.1.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

abbrev Key := Bool × ℕ

/-- The bit selects which of the two rankings furnished the shorter name. -/
noncomputable def key (A : Finset α) (w v : α → ℕ) (y : α) : Key :=
  if rank A w y ≤ rank A v y then (false,rank A w y) else (true,rank A v y)

theorem key_pos {A : Finset α} (w v : α → ℕ) {y : α} (hy : y ∈ A) : 0 < (key A w v y).2 := by
  unfold key
  split
  · exact rank_pos w hy
  · exact rank_pos v hy

theorem key_cost (A : Finset α) (w v : α → ℕ) (y : α) :
    (key A w v y).2 * w y ≤ ∑ z ∈ A, w z ∧
    (key A w v y).2 * v y ≤ ∑ z ∈ A, v z := by
  have h : (key A w v y).2 = min (rank A w y) (rank A v y) := by
    unfold key
    split <;> simp only <;> omega
  rw [h]
  exact ⟨(Nat.mul_le_mul_right _ (min_le_left _ _)).trans (rank_cost A w y),
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (rank_cost A v y)⟩

theorem key_inj {A : Finset α} (w v : α → ℕ) {y z : α} (hy : y ∈ A) (hz : z ∈ A)
    (he : key A w v y = key A w v z) : y = z := by
  unfold key at he
  split_ifs at he <;> simp at he
  · exact rank_inj w hy hz he
  · exact rank_inj v hy hz he

end OMA.Names

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Names
open scoped Classical

variable {n L M : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)
  (N : Lists n) {f : Answers n}

noncomputable def bag (t : ℕ) (b : Part n) :=
  univ.filter (fun x => cell G S t x = b)

noncomputable def own (t : ℕ) (x : Fin n) := bag G S t (cell G S t x)

theorem mem_own (t : ℕ) (x : Fin n) : x ∈ own G S t x := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem own_sub (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    own G S (t+1) x ⊆ own G S t x := by
  intro z hz
  have he := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _, (up_cell G S h t z).symm.trans
    ((congrArg (up S t) he).trans (up_cell G S h t x))⟩

noncomputable def mass (A : Part n) (t : ℕ) (b : Part n) :=
  (A.filter (fun z => b ∈ N t z)).card

theorem mass_le (A : Part n) (t : ℕ) (b : Part n) : mass N A t b ≤ A.card :=
  card_filter_le _ _

theorem mass_mono {A B : Part n} (h : A ⊆ B) (t : ℕ) (b : Part n) :
    mass N A t b ≤ mass N B t b :=
  card_le_card (filter_subset_filter _ h)

noncomputable def children (t : ℕ) (b : Part n) :=
  (classes G (S (t+1))).filter (fun c => up S t c = b)

theorem child_cell (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    cell G S (t+1) x ∈ children G S t (cell G S t x) :=
  mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), up_cell G S h t x⟩

theorem child_list (h : Atlas G S f N L M) {t : ℕ} {x : Fin n} {c : Part n}
    (hc : c ∈ N (t+1) x) : c ∈ children G S t (up S t c) :=
  mem_filter.mpr ⟨h.real _ _ hc,rfl⟩

theorem size_total (h : Atlas G S f N L M) (t : ℕ) (b : Part n) :
    ∑ c ∈ children G S t b, (bag G S (t+1) c).card ≤ (bag G S t b).card := by
  have eq (x : Fin n) (hx : x ∈ bag G S t b) :
      cell G S (t+1) x ∈ children G S t b := by
    rw [← (mem_filter.mp hx).2]
    exact child_cell G S N h t x
  have hb (c : Part n) (hc : c ∈ children G S t b) :
      bag G S (t+1) c ⊆ (bag G S t b).filter (fun x => cell G S (t+1) x = c) := by
    intro x hx
    have he := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    exact (up_cell G S h t x).symm.trans ((congrArg (up S t) he).trans (mem_filter.mp hc).2)
  exact (sum_le_sum (fun c hc => card_le_card (hb c hc))).trans_eq
    (card_eq_sum_card_fiberwise eq).symm

theorem mass_total (h : Atlas G S f N L M) (A : Part n) (t : ℕ) (b : Part n) :
    ∑ c ∈ children G S t b, mass N A (t+1) c ≤ M * mass N A t b := by
  let J := children G S t b
  have hb (z : Fin n) :
      (J.filter (fun c => c ∈ N (t+1) z)).card ≤ (if b ∈ N t z then M else 0) := by
    split
    · exact (card_le_card (show J.filter (fun c => c ∈ N (t+1) z) ⊆ N (t+1) z from
        fun _ hc => (mem_filter.mp hc).2)).trans (h.width _ _)
    · rename_i hn
      apply le_of_eq
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hc,hc'⟩ := mem_filter.mp hc
      exact hn (h.above t z (mem_image.mpr ⟨c,hc',(mem_filter.mp hc).2⟩))
  calc
    _ = ∑ c ∈ J, ∑ z ∈ A, if c ∈ N (t+1) z then 1 else 0 := by
      simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,J,mass]
    _ = ∑ z ∈ A, ∑ c ∈ J, if c ∈ N (t+1) z then 1 else 0 := sum_comm
    _ ≤ ∑ z ∈ A, if b ∈ N t z then M else 0 := by
      apply sum_le_sum
      intro z _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact hb z
    _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl

noncomputable def name (t : ℕ) (a b c : Part n) : OMA.Names.Key :=
  key (children G S t b) (fun d => (bag G S (t+1) d).card)
    (mass N (bag G S t a) (t+1)) c

theorem name_inj {t : ℕ} {a b c d : Part n}
    (hc : c ∈ children G S t b) (hd : d ∈ children G S t b)
    (he : name G S N t a b c = name G S N t a b d) : c = d :=
  key_inj _ _ hc hd he

noncomputable def selfName (t : ℕ) (x : Fin n) (b : Part n) :=
  name G S N t b (cell G S t x) (cell G S (t+1) x)

noncomputable def listName (t : ℕ) (x : Fin n) (c : Part n) :=
  name G S N t (cell G S t x) (up S t c) c

theorem self_bound (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (b : Part n) :
    (selfName G S N t x b).2 * (own G S (t+1) x).card ≤ (own G S t x).card :=
  (key_cost _ _ _ _).1.trans (size_total G S N h t (cell G S t x))

theorem list_bound (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (c : Part n) :
    (listName G S N t x c).2 * mass N (own G S (t+1) x) (t+1) c ≤
      M * mass N (own G S t x) t (up S t c) :=
  (Nat.mul_le_mul_left _ (mass_mono N (own_sub G S N h t x) _ _)).trans
    ((key_cost _ _ _ _).2.trans (mass_total G S N h (own G S t x) t (up S t c)))

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Names
open scoped Classical

variable {n L M : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)
  (N : Lists n) {f : Answers n}

theorem log_rank {r p q m : ℕ} (hr : 0 < r) (hp : 0 < p) (h : r*p ≤ m*q) :
    Nat.log 2 r + Nat.log 2 p ≤ m+1 + Nat.log 2 q := by
  have h₁ : 2^(Nat.log 2 r + Nat.log 2 p) ≤ r*p := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ hr.ne') (Nat.pow_log_le_self _ hp.ne')
  have h₂ : m*q < 2^((Nat.log 2 m + 1) + (Nat.log 2 q + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have h₃ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (h₁.trans h) h₂)
  have := Nat.log_le_self 2 m
  omega

noncomputable def level (t : ℕ) (x : Fin n) := Nat.log 2 (own G S t x).card

noncomputable def dropSize (t : ℕ) (x : Fin n) := level G S t x - level G S (t+1) x

/-- Logarithmic cost of singling out the rows of the current class
that list b. If b has no listed children, the next test trace pays this cost. -/
noncomputable def charge (t : ℕ) (x : Fin n) (b : Part n) :=
  level G S t x - Nat.log 2 (mass N (own G S t x) t b)

noncomputable def potential (t : ℕ) (x : Fin n) :=
  ∑ b ∈ N t x, charge G S N t x b

theorem level_sub (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    dropSize G S t x + level G S (t+1) x = level G S t x :=
  Nat.sub_add_cancel (Nat.log_mono_right (card_le_card (own_sub G S N h t x)))

theorem level_cap (t : ℕ) (x : Fin n) : level G S t x ≤ Nat.log 2 n :=
  Nat.log_mono_right (by simpa using (own G S t x).card_le_univ)

theorem self_log (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (b : Part n) :
    Nat.log 2 (selfName G S N t x b).2 ≤ 2 + dropSize G S t x := by
  have hp : 0 < (selfName G S N t x b).2 :=
    key_pos _ _ (child_cell G S N h t x)
  have hle := self_bound G S N h t x b
  have hl := log_rank hp (card_pos.mpr ⟨_,mem_own G S _ x⟩)
    (m := 1) (q := (own G S t x).card) (by simpa using hle)
  unfold dropSize level
  omega

theorem list_log (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (c : Part n)
    (hc : c ∈ N (t+1) x) :
    Nat.log 2 (listName G S N t x c).2 + charge G S N t x (up S t c) ≤
      (M+1 + dropSize G S t x) + charge G S N (t+1) x c := by
  have hp : 0 < (listName G S N t x c).2 := key_pos _ _ (child_list G S N h hc)
  have hm : 0 < mass N (own G S (t+1) x) (t+1) c :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_own G S _ _, hc⟩⟩
  have hl := log_rank hp hm (list_bound G S N h t x c)
  have hb := Nat.log_mono_right (b := 2) (mass_le N (own G S t x) t (up S t c))
  unfold charge dropSize level
  omega

theorem end_charge (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (b : Part n)
    (hb : b ∈ N t x) (hn : b ∉ (N (t+1) x).image (up S t)) :
    charge G S N t x b ≤ dropSize G S t x := by
  have hs : own G S (t+1) x ⊆ (own G S t x).filter (fun z => b ∈ N t z) := by
    intro z hz
    exact mem_filter.mpr ⟨own_sub G S N h t x hz,h.leaf t x b hb hn z (mem_filter.mp hz).2⟩
  exact Nat.sub_le_sub_left (Nat.log_mono_right (card_le_card hs)) _

theorem potential_cap (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    potential G S N t x ≤ M * level G S t x := by
  calc
    _ ≤ ∑ _b ∈ N t x, level G S t x :=
      sum_le_sum fun _ _ => Nat.sub_le _ _
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (h.width _ _)

theorem parents_charge (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    potential G S N t x ≤ (∑ c ∈ N (t+1) x, charge G S N t x (up S t c)) +
      M * dropSize G S t x := by
  let P := (N (t+1) x).image (up S t)
  let d := charge G S N t x
  have hp : P ⊆ N t x := h.above _ _
  have h₁ : (∑ b ∈ P, d b) ≤ ∑ c ∈ N (t+1) x, d (up S t c) :=
    sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h₂ : (∑ b ∈ N t x \ P, d b) ≤ M * dropSize G S t x := by
    calc
      _ ≤ ∑ _b ∈ N t x \ P, dropSize G S t x :=
        sum_le_sum fun b hb => end_charge G S N h t x b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (h.width _ _))
  exact (sum_sdiff hp (f := d)).symm.le.trans ((Nat.add_le_add h₂ h₁).trans_eq (add_comm _ _))

theorem list_total (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    (∑ c ∈ N (t+1) x, Nat.log 2 (listName G S N t x c).2) + potential G S N t x ≤
      M*(M+1+dropSize G S t x) + potential G S N (t+1) x + M*dropSize G S t x := by
  have h₁ := sum_le_sum (s := N (t+1) x) (fun c hc => list_log G S N h t x c hc)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h₁
  have h₂ := parents_charge G S N h t x
  have h₃ := Nat.mul_le_mul_right (M+1+dropSize G S t x) (h.width (t+1) x)
  unfold potential at *
  omega

end OMA.Ladder

namespace OMA.Wire

open OMA.LogTree
open scoped Classical

structure Code (α : Type) where
  write : α → List Bool
  unique : ∀ a b u v, write a ++ u = write b ++ v → a = b ∧ u = v

variable {α β : Type}

theorem Code.inj (w : Code α) : Function.Injective w.write := by
  intro a b h
  exact (w.unique a b [] [] (by rw [h])).1

def bit : Code Bool where
  write b := [b]
  unique a b u v h := by simpa using h

def num : Code ℕ where
  write a := (ofList a.bits).bits
  unique a b u v h := by
    obtain ⟨he,e⟩ := Row.read_unique _ _ _ _ h
    exact ⟨bits_inj (ofList_inj he),e⟩

theorem num_size (a : ℕ) : (num.write a).length ≤ 3 * Nat.log 2 a + 5 := by
  have h : a.bits.length ≤ 1 + Nat.log 2 a := by
    rw [Nat.size_eq_bits_len,Nat.size_le,add_comm]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  change (ofList a.bits).bits.length ≤ _
  rw [Row.bits_length,ofList_cost]
  omega

def pair (p : Code α) (q : Code β) : Code (α × β) where
  write a := p.write a.1 ++ q.write a.2
  unique := by
    rintro ⟨a,b⟩ ⟨c,d⟩ u v h
    change (p.write a ++ q.write b) ++ u = (p.write c ++ q.write d) ++ v at h
    rw [List.append_assoc,List.append_assoc] at h
    obtain ⟨rfl,h₁⟩ := p.unique _ _ _ _ h
    obtain ⟨rfl,h₂⟩ := q.unique _ _ _ _ h₁
    exact ⟨rfl,h₂⟩

def writeList (p : Code α) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (p.write a ++ writeList p l)

def seq (p : Code α) : Code (List α) where
  write := writeList p
  unique := by
    intro a b u v h
    induction a generalizing b u v with
    | nil => cases b <;> simp [writeList] at h ⊢; exact h
    | cons x xs ih =>
      cases b with
      | nil => simp [writeList] at h
      | cons y ys =>
        simp only [writeList,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
        obtain ⟨rfl,h₁⟩ := p.unique _ _ _ _ h
        obtain ⟨rfl,h₂⟩ := ih _ _ _ h₁
        exact ⟨rfl,h₂⟩

theorem pair_length (p : Code α) (q : Code β) (a : α) (b : β) :
    ((pair p q).write (a,b)).length = (p.write a).length + (q.write b).length :=
  List.length_append

theorem seq_length (p : Code α) (l : List α) :
    ((seq p).write l).length = 1 + (l.map (fun a => (p.write a).length + 1)).sum := by
  change (writeList p l).length = _
  induction l with
  | nil => rfl
  | cons a l ih => simp [writeList,ih]; omega

theorem enum_length (p : Code α) (s : Finset β) (f : β → α) :
    ((seq p).write (s.toList.map f)).length =
      1 + ∑ x ∈ s, ((p.write (f x)).length + 1) := by
  rw [seq_length,List.map_map,Finset.sum_map_toList]
  rfl

end OMA.Wire

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Names
open scoped Classical

abbrev Header := ℕ × Bool × OMA.Names.Key
abbrev Link := ℕ × ℕ × OMA.Names.Key
abbrev Frame := List Header × List Link

def headers : Wire.Code Header :=
  Wire.pair Wire.num (Wire.pair Wire.bit (Wire.pair Wire.bit Wire.num))

def links : Wire.Code Link :=
  Wire.pair Wire.num (Wire.pair Wire.num (Wire.pair Wire.bit Wire.num))

def frameCode : Wire.Code Frame := Wire.pair (Wire.seq headers) (Wire.seq links)
def messageCode := Wire.seq frameCode

variable {n L M : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)
  (N : Lists n) (f : Answers n)

noncomputable def slot (t : ℕ) (x : Fin n) (b : Part n) :=
  rank (N t x) (fun _ => 0) b

theorem slot_inj {t : ℕ} {x : Fin n} {a b : Part n} (ha : a ∈ N t x) (hb : b ∈ N t x)
    (he : slot N t x a = slot N t x b) : a = b :=
  rank_inj _ ha hb he

theorem slot_le (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (b : Part n) :
    slot N t x b ≤ M :=
  (rank_le _ _ _).trans (h.width t x)

theorem slot_one (h : Atlas G S f N L M) (x y : Fin n) : slot N 0 x (cell G S 0 y) = 1 := by
  have hp : 0 < slot N 0 x (cell G S 0 y) := rank_pos _ (h.root x y)
  have hl : slot N 0 x (cell G S 0 y) ≤ (N 0 x).card := rank_le _ _ _
  rw [h.one,card_singleton] at hl
  omega

noncomputable def headAt (t : ℕ) (x : Fin n) (b : Part n) : Header :=
  (slot N t x b,f t x b,selfName G S N t x b)

noncomputable def edgeAt (t : ℕ) (x : Fin n) (c : Part n) : Link :=
  (slot N t x (up S t c),slot N (t+1) x c,listName G S N t x c)

noncomputable def frame (t : ℕ) (x : Fin n) : Frame :=
  ((N t x).toList.map (headAt G S N f t x),
   (N (t+1) x).toList.map (edgeAt G S N t x))

noncomputable def message (x : Fin n) (t : ℕ) : ℕ → List Frame
  | 0 => []
  | k+1 => frame G S N f t x :: message x (t+1) k

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Names
open scoped Classical

/-- At a linked pair of slots compare each listed child name to the
other label's own name. On a miss the corresponding default is correct.
When both match, continue with the two new slots. -/
def walk : List Frame → List Frame → ℕ → ℕ → Prop
  | a :: as, b :: bs, i, j =>
    ∃ p, (i,p) ∈ a.1 ∧ ∃ q, (j,q) ∈ b.1 ∧
      (if as = [] then p.1 = true else
        ((¬ ∃ k, (i,k,q.2) ∈ a.2) ∧ p.1 = true) ∨
        ((¬ ∃ l, (j,l,p.2) ∈ b.2) ∧ q.1 = true) ∨
        (∃ k, (i,k,q.2) ∈ a.2 ∧ ∃ l, (j,l,p.2) ∈ b.2 ∧ walk as bs k l))
  | _, _, _, _ => False

variable {n L M : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)
  (N : Lists n) (f : Answers n)

theorem head_iff {t : ℕ} {x : Fin n} {b : Part n} (hb : b ∈ N t x)
    (p : Bool × OMA.Names.Key) :
    (slot N t x b,p) ∈ (frame G S N f t x).1 ↔ p = (f t x b,selfName G S N t x b) := by
  change _ ∈ (N t x).toList.map (headAt G S N f t x) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,he⟩
    have hs : slot N t x c = slot N t x b := congrArg Prod.fst he
    obtain rfl := slot_inj N (mem_toList.mp hc) hb hs
    exact (congrArg Prod.snd he).symm
  · rintro rfl
    exact ⟨b,mem_toList.mpr hb,rfl⟩

theorem edge_iff (h : Atlas G S f N L M) {t : ℕ} {x y : Fin n}
    (hb : cell G S t y ∈ N t x) (k : ℕ) :
    (slot N t x (cell G S t y), k, selfName G S N t y (cell G S t x)) ∈
      (frame G S N f t x).2 ↔
    cell G S (t+1) y ∈ N (t+1) x ∧ slot N (t+1) x (cell G S (t+1) y) = k := by
  change _ ∈ (N (t+1) x).toList.map (edgeAt G S N t x) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,he⟩
    have hc' := mem_toList.mp hc
    have hp : up S t c ∈ N t x := h.above t x (mem_image_of_mem _ hc')
    have hs : slot N t x (up S t c) = slot N t x (cell G S t y) := congrArg Prod.fst he
    have hu := slot_inj N hp hb hs
    have hn : name G S N t (cell G S t x) (up S t c) c =
        name G S N t (cell G S t x) (cell G S t y) (cell G S (t+1) y) :=
      congrArg (fun p : Link => p.2.2) he
    rw [hu] at hn
    have hm := child_list G S N h hc'
    rw [hu] at hm
    have heq := name_inj G S N hm (child_cell G S N h t y) hn
    subst c
    exact ⟨hc',congrArg (fun p : Link => p.2.1) he⟩
  · rintro ⟨hc,rfl⟩
    exact ⟨_,mem_toList.mpr hc,by simp only [edgeAt,up_cell G S h,listName,selfName]⟩

theorem walk_right (h : Atlas G S f N L M) (x y : Fin n) (t r : ℕ)
    (ht : t+r = L) (hx : cell G S t y ∈ N t x) (hy : cell G S t x ∈ N t y) :
    walk (message G S N f x t (r+1)) (message G S N f y t (r+1))
      (slot N t x (cell G S t y)) (slot N t y (cell G S t x)) ↔ G.Adj x y := by
  induction r generalizing t with
  | zero =>
    simp only [message,walk,head_iff G S N f hx,head_iff G S N f hy,exists_eq_left,if_true]
    rw [Nat.add_zero] at ht
    subst t
    exact (h.bottom x y).symm
  | succ r ih =>
    change walk (frame G S N f t x :: message G S N f x (t+1) (r+1))
      (frame G S N f t y :: message G S N f y (t+1) (r+1))
      (slot N t x (cell G S t y)) (slot N t y (cell G S t x)) ↔ G.Adj x y
    rw [walk]
    simp only [head_iff G S N f hx,head_iff G S N f hy,exists_eq_left]
    rw [if_neg (show message G S N f x (t+1) (r+1) ≠ [] by rw [message]; simp)]
    simp only [edge_iff G S N f h hx,edge_iff G S N f h hy]
    by_cases hx' : cell G S (t+1) y ∈ N (t+1) x
    · by_cases hy' : cell G S (t+1) x ∈ N (t+1) y
      · simpa [hx',hy'] using ih (t+1) (by omega) hx' hy'
      · simp [hx',hy',← h.correct t y x hy',G.adj_comm x y]
    · by_cases hy' : cell G S (t+1) x ∈ N (t+1) y
      · simp [hx',hy',← h.correct t x y hx']
      · simp [hx',hy',← h.correct t x y hx',← h.correct t y x hy',G.adj_comm x y]

noncomputable def read (a b : List Bool) : Bool :=
  decide (∃ v, messageCode.write v = a ∧ ∃ w, messageCode.write w = b ∧ walk v w 1 1)

theorem read_right (h : Atlas G S f N L M) (x y : Fin n) :
    G.Adj x y ↔ read (messageCode.write (message G S N f x 0 (L+1)))
      (messageCode.write (message G S N f y 0 (L+1))) = true := by
  have ha := walk_right G S N f h x y 0 L (zero_add L) (h.root x y) (h.root y x)
  rw [slot_one G S N f h,slot_one G S N f h] at ha
  simp only [read,decide_eq_true_eq,messageCode.inj.eq_iff,exists_eq_left]
  exact ha.symm

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Names OMA.Wire
open scoped Classical

variable {n L M : ℕ} (G : SimpleGraph (Fin n)) (S : ℕ → Part n)
  (N : Lists n) (f : Answers n)

theorem small_number {a M : ℕ} (h : a ≤ M) : (num.write a).length ≤ 3*M + 5 := by
  have := num_size a
  have := Nat.log_le_self 2 a
  omega

theorem header_cost (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (b : Part n) :
    (headers.write (headAt G S N f t x b)).length + 1 ≤
      8*M + 24 + 3*dropSize G S t x := by
  have h₁ := small_number (slot_le G S N f h t x b)
  have h₂ := num_size (selfName G S N t x b).2
  have h₃ := self_log G S N h t x b
  change ((num.write (slot N t x b)) ++
    ([f t x b] ++ ([(selfName G S N t x b).1] ++ num.write (selfName G S N t x b).2))).length
      + 1 ≤ _
  simp only [List.length_append, List.length_cons,List.length_nil]
  omega

theorem link_cost (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) (c : Part n) :
    (links.write (edgeAt G S N t x c)).length + 1 ≤
      8*M + 24 + 3*Nat.log 2 (listName G S N t x c).2 := by
  have h₁ := small_number (slot_le G S N f h t x (up S t c))
  have h₂ := small_number (slot_le G S N f h (t+1) x c)
  have h₃ := num_size (listName G S N t x c).2
  change ((num.write (slot N t x (up S t c))) ++
    ((num.write (slot N (t+1) x c)) ++
      ([(listName G S N t x c).1] ++ num.write (listName G S N t x c).2))).length + 1 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

def overhead (M : ℕ) := 3 + M*(19*M+51)

theorem frame_budget (h : Atlas G S f N L M) (t : ℕ) (x : Fin n) :
    (frameCode.write (frame G S N f t x)).length + 1 + 3*potential G S N t x ≤
      overhead M + 9*M*dropSize G S t x + 3*potential G S N (t+1) x := by
  have h₁ := sum_le_sum (s := N t x) (fun b _ => header_cost G S N f h t x b)
  rw [sum_const,smul_eq_mul] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_right _ (h.width t x))
  have h₃ := sum_le_sum (s := N (t+1) x) (fun c _ => link_cost G S N f h t x c)
  conv_rhs at h₃ => rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
  have h₄ := h₃.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (8*M+24) (h.width (t+1) x)) _)
  have h₅ := list_total G S N h t x
  unfold frameCode frame overhead
  rw [pair_length,enum_length,enum_length]
  nlinarith only [h₂,h₄,h₅]

theorem message_budget (h : Atlas G S f N L M) (x : Fin n) (t r : ℕ) :
    (messageCode.write (message G S N f x t r)).length + 3*potential G S N t x ≤
      1 + overhead M * r + 9*M*level G S t x := by
  induction r generalizing t with
  | zero =>
    have h₀ : (messageCode.write (message G S N f x t 0)).length = 1 := rfl
    rw [h₀,mul_zero]
    have hp := potential_cap G S N h t x
    rw [mul_assoc 9]
    omega
  | succ r ih =>
    have hs : (messageCode.write (message G S N f x t (r+1))).length =
        (frameCode.write (frame G S N f t x)).length + 1 +
         (messageCode.write (message G S N f x (t+1) r)).length := by
      rw [message,messageCode,seq_length,seq_length]
      simp only [List.map_cons,List.sum_cons]
      omega
    rw [hs,mul_add,mul_one,← level_sub G S N h t x,mul_add]
    have hb := frame_budget G S N f h t x
    have hq := ih (t+1)
    omega

def factor (M : ℕ) := 1+2*overhead M+9*M

theorem budget (h : Atlas G S f N (height n) M) (x : Fin n) :
    (messageCode.write (message G S N f x 0 (height n + 1))).length ≤
      factor M * height n := by
  have hs := message_budget G S N f h x 0 (height n + 1)
  have h₁ : height n + 1 ≤ 2 * height n := by have := height_pos n; omega
  have h₂ := Nat.mul_le_mul_left (overhead M) h₁
  have h₃ := Nat.mul_le_mul_left (9*M)
    ((level_cap G S 0 x).trans (show Nat.log 2 n ≤ height n by unfold height; omega))
  unfold factor
  nlinarith only [hs,h₂,h₃,height_pos n, Nat.zero_le (potential G S N 0 x)]

end OMA.Ladder

namespace OMA.Ladder

open Finset OMA.Core OMA.Stable OMA.Crossing OMA.Packing OMA.Patterns
open scoped Classical

theorem limit_of_linear {n d : ℕ} {G : SimpleGraph (Fin n)} (h : LinearProfile G d) :
    Limit G (d+1) := by
  intro A ha
  have hu : (A : Set (Fin n)).ncard = A.card := Set.ncard_coe_finset _
  have hv := h A (by rw [hu]; exact card_pos.mpr ha)
  rw [hu] at hv
  have hf : ∀ x y, (∀ i ∈ A, G.Adj i x ↔ G.Adj i y) → pat G A x = pat G A y :=
    fun _ _ h => filter_congr h
  exact (image_plain univ A _ hf).trans (by rw [add_mul,one_mul]; omega)

theorem labels_of_linear {C : GraphClass} {d : ℕ}
    (hl : ∀ n (G : SimpleGraph (Fin n)), G ∈ C n → LinearProfile G d) :
    HasLogarithmicLabels C := by
  let k := d+1
  let c := 4 * (d+1) * (4 * (48 * (d+1)) + 1)
  let B := 8 * (k+1)
  let D := 4 * (c+1) * B^2
  let M := 2*k+D+1
  refine ⟨factor M, OMA.Ladder.read, ?_⟩
  intro n G hG
  have hp := hl n G hG
  have h₁ : Limit G k := limit_of_linear hp
  have h₂ : Cheap G c := cheap_of_linear hp
  have hn : n ≤ B^height n :=
    (card_height n).le.trans (Nat.pow_le_pow_left (show 2 ≤ B by unfold B; omega) _)
  obtain ⟨S,hs⟩ := chain_exists G (Nat.succ_pos d) h₁ h₂ rfl rfl (height_pos n) hn
  obtain ⟨f,hf⟩ := predictions G S hs
  obtain ⟨N,hN⟩ := build_lists G S hs hf
  have ha : Atlas G S f N (height n) M := hN
  refine ⟨fun x => messageCode.write (message G S N f x 0 (height n+1)),?_,?_⟩
  · exact budget G S N f ha
  · exact fun x y _ => read_right G S N f ha x y

end OMA.Ladder

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20522.main := by
  intro C hh hs
  obtain ⟨d,hl⟩ := OMA.Core.linear_profile hh hs
  exact OMA.Ladder.labels_of_linear hl

