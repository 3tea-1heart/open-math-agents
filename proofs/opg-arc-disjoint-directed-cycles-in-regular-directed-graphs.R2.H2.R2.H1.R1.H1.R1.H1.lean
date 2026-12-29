import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @aasper03

/-!
After removing the unique digon, the digraph is balanced and oriented, with two
vertices of degree two and all others of degree three. A shortest directed cycle
leaves at least three degree-three vertices outside it. The proof counts cross
arcs using the fact that any two-step path through an exterior vertex can only
advance by one or two positions along a shortest cycle. After removing that
cycle, there are at most two degree-one vertices. A degree-three vertex can
therefore be preserved through the removal of one more cycle, after which three
more cycles can be peeled.
-/

open Finset

namespace OMA.P_cubic_one_digon

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

private lemma finRotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  rcases m with _ | _ | m
  · omega
  · omega
  simp only [finRotate_apply]
  by_cases hi : i.val + 1 < m + 2
  · rw [if_pos hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, Nat.mod_eq_of_lt hi]
  · rw [if_neg hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, show i.val + 1 = m + 2 by omega, Nat.mod_self]

private theorem cycle_of_sequence {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (f : ℕ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1))) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle G c := by
  classical
  have hdup : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f a = f (a + d) := by
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => f i.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by rwa [show i.val + (j.val - i.val) = j.val by omega]⟩
    · exact ⟨i.val - j.val, by omega, j.val, by
        rw [show j.val + (i.val - j.val) = i.val by omega]; exact heq.symm⟩
  let d := Nat.find hdup
  obtain ⟨hd, a, ha⟩ := Nat.find_spec hdup
  have hd' : 2 ≤ d := by
    by_contra h
    have hOne : Nat.find hdup = 1 := by change ¬ 2 ≤ Nat.find hdup at h; omega
    rw [hOne] at ha
    exact hloop _ (ha ▸ hf a)
  refine ⟨d, fun i => f (a + i.val), hd', ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply Nat.find_min hdup (show j.val - i.val < d by omega)
      refine ⟨by omega, a + i.val, ?_⟩
      rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]
    · apply Nat.find_min hdup (show i.val - j.val < d by omega)
      refine ⟨by omega, a + j.val, ?_⟩
      rw [show a + j.val + (i.val - j.val) = a + i.val by omega]
      exact hij.symm
  · intro i
    change G.Adj (f (a + i.val)) (f (a + (finRotate d i).val))
    rw [finRotate_val hd' i]
    split_ifs with hi
    · rw [← Nat.add_assoc]
      exact hf (a + i.val)
    · have hLast : a + Nat.find hdup = (a + i.val) + 1 := by change a + d = _; omega
      rw [add_zero, ha, hLast]
      exact hf (a + i.val)

private theorem cycle_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj]
    (hloop : ∀ v, ¬ A.Adj v v)
    (hbal : ∀ v, (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card)
    (hne : ∃ a b, A.Adj a b) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c := by
  have step (v : V) (hv : (univ.filter fun w => A.Adj v w).Nonempty) :
      ∃ w, A.Adj v w ∧ (univ.filter fun u => A.Adj w u).Nonempty := by
    obtain ⟨w, hw⟩ := hv
    have hav : A.Adj v w := (mem_filter.mp hw).2
    have hinc : (univ.filter fun u => A.Adj u w).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hav⟩⟩
    exact ⟨w, hav, card_pos.mp (by rw [hbal w]; exact card_pos.mpr hinc)⟩
  obtain ⟨a, b, hab⟩ := hne
  have ha : (univ.filter fun w => A.Adj a w).Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, hab⟩⟩
  let seq : ℕ → { v : V // (univ.filter fun w => A.Adj v w).Nonempty } :=
    Nat.rec ⟨a, ha⟩ (fun _ cur =>
      ⟨(step cur.1 cur.2).choose, (step cur.1 cur.2).choose_spec.2⟩)
  exact cycle_of_sequence A hloop (fun n => (seq n).1)
    (fun n => (step (seq n).1 (seq n).2).choose_spec.1)

private lemma isDirectedCycle_cast {V : Type} {G : Digraph V} {a b : ℕ} (h : a = b)
    (f : Fin a → V) (hf : IsDirectedCycle G f) :
    IsDirectedCycle G (cast (by rw [h]) f : Fin b → V) := by
  subst h; exact hf

private lemma arcSet_cast {V : Type} {a b : ℕ} (h : a = b) (f : Fin a → V) :
    arcSet (cast (by rw [h]) f : Fin b → V) = arcSet f := by
  subst h; rfl

private theorem append_cycle {V : Type} {G : Digraph V} {m : ℕ}
    (len : Fin m → ℕ) (cyc : ∀ j, Fin (len j) → V)
    (hc : ∀ j, IsDirectedCycle G (cyc j))
    (hd : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)))
    {d : ℕ} (c : Fin d → V) (hcd : IsDirectedCycle G c)
    (hdc : ∀ j, Disjoint (arcSet (cyc j)) (arcSet c)) :
    ∃ (len' : Fin (m + 1) → ℕ) (cyc' : ∀ j, Fin (len' j) → V),
      (∀ j, IsDirectedCycle G (cyc' j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc' i)) (arcSet (cyc' j)) := by
  let len' : Fin (m + 1) → ℕ := Fin.lastCases d len
  let cyc' : ∀ j : Fin (m + 1), Fin (len' j) → V :=
    Fin.lastCases (motive := fun j => Fin (len' j) → V)
      (cast (by simp [len']) c)
      (fun i => cast (by simp [len']) (cyc i))
  refine ⟨len', cyc', ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cyc', Fin.lastCases_last]
      exact isDirectedCycle_cast (by simp [len']) c hcd
    · simp only [cyc', Fin.lastCases_castSucc]
      exact isDirectedCycle_cast (by simp [len']) (cyc i) (hc i)
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simp only [cyc', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) c, arcSet_cast (by simp [len']) (cyc j')]
        exact (hdc j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [cyc', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) (cyc i'), arcSet_cast (by simp [len']) c]
        exact hdc i'
      · intro h
        have hij' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc', Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) (cyc i'), arcSet_cast (by simp [len']) (cyc j')]
        exact hd i' j' hij'

private theorem peel_cycles {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (A : Digraph V) [DecidableRel A.Adj],
      (∀ v, ¬ A.Adj v v) →
      (∀ v, (univ.filter fun y => A.Adj v y).card = (univ.filter fun y => A.Adj y v).card) →
      (∃ w : V, r ≤ (univ.filter fun y => A.Adj w y).card) →
      ∃ (len : Fin r → ℕ) (cyc : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle A (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))
  | 0, _, _, _, _, _ =>
    ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | r + 1, A, _, hloop, hbal, ⟨w, hw⟩ => by
    classical
    have hA_ne : ∃ a b, A.Adj a b := by
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (univ.filter fun y => A.Adj w y).card)
      exact ⟨w, b, (mem_filter.mp hb).2⟩
    obtain ⟨d1, c1, hc1⟩ := cycle_of_balanced A hloop hbal hA_ne
    let A' : Digraph V := { Adj := fun x y => A.Adj x y ∧ (x, y) ∉ arcSet c1 }
    have hA'_loop : ∀ x, ¬ A'.Adj x x := fun x h => hloop x h.1
    have hA'_out_card : ∀ x,
        (univ.filter fun y => A'.Adj x y).card + (if x ∈ Set.range c1 then 1 else 0) =
          (univ.filter fun y => A.Adj x y).card := by
      intro x
      by_cases hx : x ∈ Set.range c1
      · rw [if_pos hx]
        obtain ⟨i, rfl⟩ := hx
        have hmem : c1 (finRotate d1 i) ∈ univ.filter fun y => A.Adj (c1 i) y :=
          mem_filter.mpr ⟨mem_univ _, hc1.2.2 i⟩
        have hset : (univ.filter fun y => A'.Adj (c1 i) y) =
            (univ.filter fun y => A.Adj (c1 i) y).erase (c1 (finRotate d1 i)) := by
          ext y
          simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range,
            Prod.mk.injEq, not_exists, not_and]
          constructor
          · rintro ⟨hay, hnot⟩
            exact ⟨fun heq => hnot i rfl heq.symm, hay⟩
          · rintro ⟨hne, hay⟩
            refine ⟨hay, ?_⟩
            intro j hj hyeq
            have : j = i := hc1.2.1 hj
            subst this
            exact hne hyeq.symm
        rw [hset, card_erase_add_one hmem]
      · rw [if_neg hx, add_zero]
        have hset : (univ.filter fun y => A'.Adj x y) = univ.filter fun y => A.Adj x y := by
          ext y
          simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq,
            not_exists, not_and, and_iff_left_iff_imp]
          intro _ j hj _
          exact hx ⟨j, hj⟩
        rw [hset]
    have hA'_in_card : ∀ x,
        (univ.filter fun y => A'.Adj y x).card + (if x ∈ Set.range c1 then 1 else 0) =
          (univ.filter fun y => A.Adj y x).card := by
      intro x
      by_cases hx : x ∈ Set.range c1
      · rw [if_pos hx]
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨i0, hi0⟩ := (finRotate d1).surjective i
        have hmem : c1 i0 ∈ univ.filter fun y => A.Adj y (c1 i) :=
          mem_filter.mpr ⟨mem_univ _, hi0 ▸ hc1.2.2 i0⟩
        have hset : (univ.filter fun y => A'.Adj y (c1 i)) =
            (univ.filter fun y => A.Adj y (c1 i)).erase (c1 i0) := by
          ext y
          simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range,
            Prod.mk.injEq, not_exists, not_and]
          constructor
          · rintro ⟨hay, hnot⟩
            exact ⟨fun heq => hnot i0 heq.symm (by rw [hi0]), hay⟩
          · rintro ⟨hne, hay⟩
            refine ⟨hay, ?_⟩
            intro j hyeq hj
            have hrot : finRotate d1 j = finRotate d1 i0 := hc1.2.1 (by rw [hi0]; exact hj)
            have hji : j = i0 := (finRotate d1).injective hrot
            subst hji
            exact hne hyeq.symm
        rw [hset, card_erase_add_one hmem]
      · rw [if_neg hx, add_zero]
        have hset : (univ.filter fun y => A'.Adj y x) = univ.filter fun y => A.Adj y x := by
          ext y
          simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq,
            not_exists, not_and, and_iff_left_iff_imp]
          intro _ j _ hj
          exact hx ⟨finRotate d1 j, hj⟩
        rw [hset]
    have hA'_bal : ∀ x, (univ.filter fun y => A'.Adj x y).card = (univ.filter fun y => A'.Adj y x).card := by
      intro x
      have ho := hA'_out_card x
      have hi := hA'_in_card x
      have hb := hbal x
      omega
    have hw' : r ≤ (univ.filter fun y => A'.Adj w y).card := by
      have ho := hA'_out_card w
      split_ifs at ho <;> omega
    obtain ⟨len, cyc, hc, hdis⟩ := peel_cycles r A' hA'_loop hA'_bal ⟨w, hw'⟩
    have hc_A : ∀ j, IsDirectedCycle A (cyc j) := fun j =>
      ⟨(hc j).1, (hc j).2.1, fun i => ((hc j).2.2 i).1⟩
    have hdis_c1 : ∀ j, Disjoint (arcSet (cyc j)) (arcSet c1) := by
      intro j
      rw [Set.disjoint_left]
      rintro p ⟨i, hi⟩ hp1
      have hnot : p ∉ arcSet c1 := by
        have := ((hc j).2.2 i).2
        dsimp only at hi
        rwa [hi] at this
      exact hnot hp1
    exact append_cycle len cyc hc_A hdis c1 hc1 hdis_c1

private theorem closed_path {V : Type} (A : Digraph V) (n : ℕ) (hn : 1 ≤ n)
    (p : Fin (n + 1) → V) (hinj : Function.Injective p)
    (hnext : ∀ i : Fin n, A.Adj (p i.castSucc) (p i.succ))
    (hlast : A.Adj (p (Fin.last n)) (p 0)) : IsDirectedCycle A p := by
  refine ⟨by omega, hinj, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [finRotate_last] using hlast
  · have he : finRotate (n + 1) j.castSucc = j.succ := by
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add]
      simp
    rw [he]
    exact hnext j

private theorem path_on_cycle {V : Type} (A : Digraph V) {m : ℕ}
    (c : Fin m → V) (hc : IsDirectedCycle A c) (a b : Fin m) [NeZero m] :
    let t := (a - b).val
    ∃ p : Fin (t + 1) → V, Function.Injective p ∧
      (∀ i : Fin (t + 1), p i ∈ Set.range c) ∧
      p 0 = c b ∧ p (Fin.last t) = c a ∧
      ∀ i : Fin t, A.Adj (p i.castSucc) (p i.succ) := by
  dsimp only
  let t := (a - b).val
  have hle : t + 1 ≤ m := (a - b).isLt
  let idx (i : Fin (t + 1)) := Fin.castLE hle i + b
  let p (i : Fin (t + 1)) := c (idx i)
  refine ⟨p, ?_, fun i => ⟨idx i, rfl⟩, ?_, ?_, ?_⟩
  · intro i j h
    have hh : Fin.castLE hle i + b = Fin.castLE hle j + b := hc.2.1 h
    exact Fin.castLE_injective _ (add_right_cancel hh)
  · change c (Fin.castLE hle 0 + b) = c b
    congr 1
    have hz : Fin.castLE hle (0 : Fin (t + 1)) = 0 := rfl
    rw [hz, zero_add]
  · change c (Fin.castLE hle (Fin.last t) + b) = c a
    congr 1
    have hz : Fin.castLE hle (Fin.last t) = a - b := rfl
    rw [hz, sub_add_cancel]
  · intro i
    have hi : Fin.castLE hle i.castSucc + (1 : Fin m) = Fin.castLE hle i.succ := by
      apply Fin.ext
      rw [Fin.val_add]
      have h1 : (1 : Fin m).val = 1 := by
        have hm := hc.1
        change 1 % m = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt ((Fin.castLE hle i.succ).isLt)
    have hrot : finRotate m (idx i.castSucc) = idx i.succ := by
      rw [finRotate_apply]
      change Fin.castLE hle i.castSucc + b + 1 = Fin.castLE hle i.succ + b
      rw [add_right_comm, hi]
    change A.Adj (c (idx i.castSucc)) (c (idx i.succ))
    rw [← hrot]
    exact hc.2.2 _

private theorem snoc_injective {V : Type} {n : ℕ} (p : Fin (n + 1) → V) (x : V)
    (h : Function.Injective p) (hx : x ∉ Set.range p) : Function.Injective (Fin.snoc p x) := by
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _; rfl
    · intro he
      exact (hx ⟨b, by simpa using he.symm⟩).elim
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro he
      exact (hx ⟨a, by simpa using he⟩).elim
    · intro he
      exact congrArg Fin.castSucc (h (by simpa using he))

private theorem shortcut {V : Type} (A : Digraph V) {m : ℕ}
    (c : Fin m → V) (hc : IsDirectedCycle A c) (a b : Fin m)
    (hshort : ∀ (n : ℕ) (p : Fin n → V), IsDirectedCycle A p → m ≤ n)
    (hloop : ∀ v, ¬ A.Adj v v) (hab : A.Adj (c a) (c b)) :
    b = finRotate m a := by
  let _ := a.neZero
  let t := (a - b).val
  have ht : 0 < t := by
    by_contra! h
    have hd : a - b = 0 := Fin.ext (by change t = 0; omega)
    exact hloop _ ((sub_eq_zero.mp hd) ▸ hab)
  obtain ⟨p, hp, _, hb, ha, hs⟩ := path_on_cycle A c hc a b
  have ht' : m ≤ t + 1 := hshort _ p (closed_path A t ht p hp hs (by rwa [ha, hb]))
  have hval : (a - b).val + 1 = m := by have := (a - b).isLt; change m ≤ (a-b).val + 1 at ht'; omega
  have ht1 : (a - b) + (1 : Fin m) = 0 := by
    apply Fin.ext
    rw [Fin.val_add]
    have h1 : (1 : Fin m).val = 1 := by
      change 1 % m = 1
      exact Nat.mod_eq_of_lt (by have := hc.1; omega)
    rw [h1, hval, Nat.mod_self]
    rfl
  rw [finRotate_apply]
  calc b = b + ((a - b) + 1) := by rw [ht1, add_zero]
       _ = a + 1 := by rw [← add_assoc, add_sub_cancel]

private theorem shortcut_outside {V : Type} (A : Digraph V) {m : ℕ}
    (c : Fin m → V) (hc : IsDirectedCycle A c) (hm : 3 ≤ m) (a b : Fin m) (x : V)
    (hshort : ∀ (n : ℕ) (p : Fin n → V), IsDirectedCycle A p → m ≤ n)
    (hx : x ∉ Set.range c) (hax : A.Adj (c a) x) (hxb : A.Adj x (c b)) :
    b = finRotate m a ∨ b = finRotate m (finRotate m a) := by
  let _ := a.neZero
  let t := (a - b).val
  obtain ⟨p, hp, hrange, hb, ha, hs⟩ := path_on_cycle A c hc a b
  let q : Fin (t + 2) → V := @Fin.snoc _ (fun _ => V) p x
  have hqx : x ∉ Set.range p := fun ⟨i, he⟩ => hx (he ▸ hrange i)
  have hqj : Function.Injective q := snoc_injective p x hp hqx
  have hqNext (i : Fin (t + 1)) : A.Adj (q i.castSucc) (q i.succ) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he : (Fin.last t).succ = Fin.last (t + 1) := rfl
      rw [he]
      simp only [q, Fin.snoc_castSucc, Fin.snoc_last]
      rwa [ha]
    · have he : j.castSucc.succ = j.succ.castSucc := rfl
      simpa only [q, Fin.snoc_castSucc, he] using hs j
  have hqLast : A.Adj (q (Fin.last (t + 1))) (q 0) := by
    change A.Adj (q (Fin.last (t + 1))) (q ((0 : Fin (t + 1)).castSucc))
    simpa only [q, Fin.snoc_last, Fin.snoc_castSucc, hb] using hxb
  have hbig : m ≤ t + 2 := hshort _ q (closed_path A (t + 1) (by omega) q hqj hqNext hqLast)
  have ht : t < m := (a - b).isLt
  have hrot (s : Fin m) (hval : (a - b).val + s.val = m) : b = a + s := by
    have he : (a - b) + s = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hval, Nat.mod_self]
      rfl
    calc b = b + ((a - b) + s) := by rw [he, add_zero]
         _ = a + s := by rw [← add_assoc, add_sub_cancel]
  by_cases hOne : t + 1 = m
  · left
    rw [finRotate_apply]
    apply hrot
    have h1 : (1 : Fin m).val = 1 := by
      change 1 % m = 1
      exact Nat.mod_eq_of_lt (by omega)
    rwa [h1]
  · right
    rw [finRotate_apply, finRotate_apply, add_assoc]
    apply hrot
    have h2 : ((1 : Fin m) + 1).val = 2 := by
      rw [Fin.val_add]
      have h1 : (1 : Fin m).val = 1 := by
        change 1 % m = 1
        exact Nat.mod_eq_of_lt (show (1 : ℕ) < m by omega)
      simp only [h1]
      exact Nat.mod_eq_of_lt (show (1 : ℕ) + 1 < m by omega)
    rw [h2]
    change t + 2 = m
    omega

private theorem rotate_twice_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m (finRotate m i) ≠ i := by
  let _ := i.neZero
  intro he
  rw [finRotate_apply, finRotate_apply, add_assoc] at he
  have ht : (1 : Fin m) + 1 = 0 := add_left_cancel (he.trans (add_zero i).symm)
  have ht' := congrArg Fin.val ht
  rw [Fin.val_add] at ht'
  have h1 : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (show (1 : ℕ) < m by omega)
  simp only [h1, Fin.val_zero, Nat.mod_eq_of_lt (show (1 : ℕ) + 1 < m by omega)] at ht'
  omega

private theorem rotate_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  intro hi
  exact rotate_twice_ne hm i (by rw [hi, hi])

private theorem exterior_cross_le_three {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc : IsDirectedCycle A c)
    (hshort : ∀ n (p : Fin n → V), IsDirectedCycle A p → m ≤ n)
    (hout : ∀ v, (Finset.univ.filter (A.Adj v)).card ≤ 3)
    (hin : ∀ v, (Finset.univ.filter (fun u => A.Adj u v)).card ≤ 3)
    (x : V) (hx : x ∉ Set.range c) :
    (Finset.univ.filter (fun i => A.Adj (c i) x)).card +
      (Finset.univ.filter (fun i => A.Adj x (c i))).card ≤ 3 := by
  classical
  let I := Finset.univ.filter fun i => A.Adj (c i) x
  let O := Finset.univ.filter fun i => A.Adj x (c i)
  change I.card + O.card ≤ 3
  let e : Fin m ↪ V := ⟨c, hc.2.1⟩
  have hi3 : I.card ≤ 3 := by
    rw [← Finset.card_map e]
    exact (Finset.card_le_card (show I.map e ⊆ Finset.univ.filter (fun u => A.Adj u x) from by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)).trans (hin x)
  have ho3 : O.card ≤ 3 := by
    rw [← Finset.card_map e]
    exact (Finset.card_le_card (show O.map e ⊆ Finset.univ.filter (A.Adj x) from by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)).trans (hout x)
  by_cases hIp : I.Nonempty
  · by_cases hOp : O.Nonempty
    · obtain ⟨a, ha⟩ := hIp
      obtain ⟨b, hb⟩ := hOp
      let R := finRotate m
      have near (i j : Fin m) (hi : i ∈ I) (hj : j ∈ O) :
          j = R i ∨ j = R (R i) :=
        shortcut_outside A c hc hm i j x hshort hx (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have oSub (i : Fin m) (hi : i ∈ I) : O ⊆ ({R i, R (R i)} : Finset (Fin m)) := by
        intro j hj
        simpa using near i j hi hj
      have iSub : I ⊆ ({R.symm b, R.symm (R.symm b)} : Finset (Fin m)) := by
        intro i hi
        have he := near i b hi hb
        rcases he with he | he
        · exact Finset.mem_insert.mpr (Or.inl (by rw [he, R.symm_apply_apply]))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
            rw [he, R.symm_apply_apply, R.symm_apply_apply])))
      have hi2 : I.card ≤ 2 := (Finset.card_le_card iSub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
      have ho2 : O.card ≤ 2 := (Finset.card_le_card (oSub a ha)).trans (Finset.card_insert_le _ _ |>.trans (by simp))
      by_contra! hfail
      have hop : O.card = 2 := by omega
      obtain ⟨a', a'', ha', ha'', hne⟩ := Finset.one_lt_card_iff.mp (show 1 < I.card by omega)
      have pairEq (i : Fin m) (hi : i ∈ I) : O = {R i, R (R i)} :=
        Finset.eq_of_subset_of_card_le (oSub i hi) (by
          rw [hop]
          exact Finset.card_insert_le _ _ |>.trans (by simp))
      have hp := (pairEq a' ha').symm.trans (pairEq a'' ha'')
      have h1 : R a' = R (R a'') := by
        have hm' : R a' ∈ ({R a'', R (R a'')} : Finset (Fin m)) := hp ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm').resolve_left (fun he => hne (R.injective he)) |> Finset.mem_singleton.mp
      have h2 : R (R a') = R a'' := by
        have hm' : R (R a') ∈ ({R a'', R (R a'')} : Finset (Fin m)) := hp ▸ by simp
        exact (Finset.mem_insert.mp hm').resolve_right (fun he =>
          hne (R.injective (R.injective (Finset.mem_singleton.mp he))))
      exact rotate_twice_ne hm a'' ((congrArg R (R.injective h1)).symm.trans (R.injective h2))
    · have hzero : O.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hOp)
      omega
  · have hzero : I.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hIp)
    omega
private theorem cross_count {V W : Type} (s : Finset V) (t : Finset W)
    (P : V → W → Prop) [DecidableRel P] :
    (∑ v ∈ s, (t.filter (P v)).card) = ∑ w ∈ t, (s.filter (fun v => P v w)).card := by
  have countCards {U : Type} (u : Finset U) (Q : U → Prop) [DecidablePred Q] :
      (u.filter Q).card = ∑ x ∈ u, if Q x then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [countCards]
  exact Finset.sum_comm

private theorem many_exterior_high {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc : IsDirectedCycle A c) (hloop : ∀ v, ¬ A.Adj v v)
    (hshort : ∀ n (p : Fin n → V), IsDirectedCycle A p → m ≤ n)
    (d : V → ℕ) (hout : ∀ v, (univ.filter (A.Adj v)).card = d v)
    (hin : ∀ v, (univ.filter (fun u => A.Adj u v)).card = d v)
    (hdeg : ∀ v, d v = 2 ∨ d v = 3)
    (hLow : (univ.filter (fun v => d v = 2)).card = 2)
    (horder : 8 ≤ Fintype.card V) :
    3 ≤ (univ.filter (fun v => v ∉ Set.range c ∧ d v = 3)).card := by
  classical
  let e : Fin m ↪ V := ⟨c, hc.2.1⟩
  let S := (univ : Finset (Fin m)).map e
  let T := (univ : Finset V) \ S
  have hS (x : V) : x ∈ S ↔ x ∈ Set.range c := by
    simp [S, e, Set.mem_range]
  have hT (x : V) : x ∈ T ↔ x ∉ Set.range c := by simp [T, hS]
  have hST : S.card + T.card = Fintype.card V := by
    have he := card_sdiff_add_card_inter (univ : Finset V) S
    simpa only [T, univ_inter, card_univ, add_comm] using he
  have hSm : S.card = m := by simp [S]
  let R := finRotate m
  let O i := T.filter (A.Adj (c i))
  let I i := T.filter fun u => A.Adj u (c i)
  have hOc (i : Fin m) : (O i).card + 1 = d (c i) := by
    have he : univ.filter (A.Adj (c i)) = insert (c (R i)) (O i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, O, hT]
      constructor
      · intro hx
        by_cases hxr : x ∈ Set.range c
        · obtain ⟨j, rfl⟩ := hxr
          exact Or.inl (congrArg c (shortcut A c hc i j hshort hloop hx))
        · exact Or.inr ⟨hxr, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · exact hc.2.2 i
        · exact hx
    have hno : c (R i) ∉ O i := fun h => (hT _).mp (mem_filter.mp h).1 ⟨_, rfl⟩
    rw [← hout (c i), he, card_insert_of_notMem hno]
  have hIc (i : Fin m) : (I i).card + 1 = d (c i) := by
    have he : univ.filter (fun u => A.Adj u (c i)) = insert (c (R.symm i)) (I i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, I, hT]
      constructor
      · intro hx
        by_cases hxr : x ∈ Set.range c
        · obtain ⟨j, rfl⟩ := hxr
          have he := shortcut A c hc j i hshort hloop hx
          exact Or.inl (congrArg c (((R.symm_apply_eq).mpr he).symm))
        · exact Or.inr ⟨hxr, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · simpa only [show finRotate m (R.symm i) = i from R.apply_symm_apply i] using hc.2.2 (R.symm i)
        · exact hx
    have hno : c (R.symm i) ∉ I i := fun h => (hT _).mp (mem_filter.mp h).1 ⟨_, rfl⟩
    rw [← hin (c i), he, card_insert_of_notMem hno]
  let L := univ.filter (fun i : Fin m => d (c i) = 2)
  let lowS := S.filter (fun v => d v = 2)
  let lowT := T.filter (fun v => d v = 2)
  let highT := T.filter (fun v => d v = 3)
  have hLS : L.card = lowS.card := by
    rw [← card_map e]
    have he : L.map e = lowS := by
      ext x
      simp only [mem_map, L, lowS, mem_filter, mem_univ, true_and, hS]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
    rw [he]
  have hSplitLow : lowS.card + lowT.card = 2 := by
    have he : lowS ∪ lowT = univ.filter (fun v => d v = 2) := by
      ext x
      simp only [mem_union, lowS, lowT, mem_filter, mem_univ, true_and, hS, hT]
      tauto
    have hd : Disjoint lowS lowT := by
      rw [Finset.disjoint_left]
      exact fun x hx hy => (hT x).mp (mem_filter.mp hy).1 ((hS x).mp (mem_filter.mp hx).1)
    rw [← card_union_of_disjoint hd, he, hLow]
  have hSplitT : lowT.card + highT.card = T.card := by
    have he : lowT ∪ highT = T := by
      ext x
      simp only [mem_union, lowT, highT, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun ht => (hdeg x).imp (And.intro ht) (And.intro ht)⟩
    have hd : Disjoint lowT highT := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hl := (mem_filter.mp hx).2
      have hh := (mem_filter.mp hy).2
      omega
    rw [← card_union_of_disjoint hd, he]
  have hcounts : (∑ i : Fin m, ((O i).card + (I i).card)) + 2 * lowS.card = 4 * m := by
    have per (i : Fin m) : (O i).card + (I i).card + (if d (c i) = 2 then 2 else 0) = 4 := by
      have ho := hOc i
      have hi := hIc i
      rcases hdeg (c i) with hd | hd <;> simp [hd] <;> omega
    have hs := Finset.sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun i _ => per i)
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hs
    have hl : (∑ i : Fin m, if d (c i) = 2 then 2 else 0) = 2 * lowS.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, ← hLS, mul_comm]
    rw [hl] at hs
    omega
  have hcap : (∑ i : Fin m, ((O i).card + (I i).card)) ≤ 3 * T.card := by
    rw [sum_add_distrib]
    change (∑ i : Fin m, (T.filter (fun x => A.Adj (c i) x)).card) +
      (∑ i : Fin m, (T.filter (fun x => A.Adj x (c i))).card) ≤ _
    rw [cross_count univ T (fun i x => A.Adj (c i) x),
      cross_count univ T (fun i x => A.Adj x (c i)), ← sum_add_distrib]
    have hv : ∀ x ∈ T, (univ.filter (fun i => A.Adj (c i) x)).card +
        (univ.filter (fun i => A.Adj x (c i))).card ≤ 3 := by
      intro x hx
      exact exterior_cross_le_three A hm c hc hshort
        (fun v => by rw [hout]; exact (hdeg v).elim (by omega) (by omega))
        (fun v => by rw [hin]; exact (hdeg v).elim (by omega) (by omega))
        x ((hT x).mp hx)
    have hle := sum_le_sum hv
    rw [sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have ht : 3 ≤ highT.card := by omega
  have he : highT = univ.filter (fun v => v ∉ Set.range c ∧ d v = 3) := by
    ext x
    simp [highT, hT]
  rwa [he] at ht

private theorem erase_degrees {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj] {d1 : ℕ} (c1 : Fin d1 → V) (hc1 : IsDirectedCycle A c1)
    [DecidablePred (· ∈ Set.range c1)]
    (A' : Digraph V) [DecidableRel A'.Adj]
    (hsub : ∀ x y, A'.Adj x y ↔ A.Adj x y ∧ (x,y) ∉ arcSet c1) :
    ∀ x, ((univ.filter (A'.Adj x)).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter (A.Adj x)).card) ∧
      ((univ.filter (fun y => A'.Adj y x)).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter (fun y => A.Adj y x)).card) := by
  classical
  have hA'_out_card : ∀ x,
      (univ.filter fun y => A'.Adj x y).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter fun y => A.Adj x y).card := by
    intro x
    by_cases hx : x ∈ Set.range c1
    · rw [if_pos hx]
      obtain ⟨i, rfl⟩ := hx
      have hmem : c1 (finRotate d1 i) ∈ univ.filter fun y => A.Adj (c1 i) y :=
        mem_filter.mpr ⟨mem_univ _, hc1.2.2 i⟩
      have hset : (univ.filter fun y => A'.Adj (c1 i) y) =
          (univ.filter fun y => A.Adj (c1 i) y).erase (c1 (finRotate d1 i)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_erase, hsub, arcSet, Set.mem_range,
          Prod.mk.injEq, not_exists, not_and]
        constructor
        · rintro ⟨hay, hnot⟩
          exact ⟨fun heq => hnot i rfl heq.symm, hay⟩
        · rintro ⟨hne, hay⟩
          refine ⟨hay, ?_⟩
          intro j hj hyeq
          have : j = i := hc1.2.1 hj
          subst this
          exact hne hyeq.symm
      rw [hset, card_erase_add_one hmem]
    · rw [if_neg hx, add_zero]
      have hset : (univ.filter fun y => A'.Adj x y) = univ.filter fun y => A.Adj x y := by
        ext y
        simp only [mem_filter, mem_univ, true_and, hsub, arcSet, Set.mem_range, Prod.mk.injEq,
          not_exists, not_and, and_iff_left_iff_imp]
        intro _ j hj _
        exact hx ⟨j, hj⟩
      rw [hset]
  have hA'_in_card : ∀ x,
      (univ.filter fun y => A'.Adj y x).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter fun y => A.Adj y x).card := by
    intro x
    by_cases hx : x ∈ Set.range c1
    · rw [if_pos hx]
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨i0, hi0⟩ := (finRotate d1).surjective i
      have hmem : c1 i0 ∈ univ.filter fun y => A.Adj y (c1 i) :=
        mem_filter.mpr ⟨mem_univ _, hi0 ▸ hc1.2.2 i0⟩
      have hset : (univ.filter fun y => A'.Adj y (c1 i)) =
          (univ.filter fun y => A.Adj y (c1 i)).erase (c1 i0) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_erase, hsub, arcSet, Set.mem_range,
          Prod.mk.injEq, not_exists, not_and]
        constructor
        · rintro ⟨hay, hnot⟩
          exact ⟨fun heq => hnot i0 heq.symm (by rw [hi0]), hay⟩
        · rintro ⟨hne, hay⟩
          refine ⟨hay, ?_⟩
          intro j hyeq hj
          have hrot : finRotate d1 j = finRotate d1 i0 := hc1.2.1 (by rw [hi0]; exact hj)
          have hji : j = i0 := (finRotate d1).injective hrot
          subst hji
          exact hne hyeq.symm
      rw [hset, card_erase_add_one hmem]
    · rw [if_neg hx, add_zero]
      have hset : (univ.filter fun y => A'.Adj y x) = univ.filter fun y => A.Adj y x := by
        ext y
        simp only [mem_filter, mem_univ, true_and, hsub, arcSet, Set.mem_range, Prod.mk.injEq,
          not_exists, not_and, and_iff_left_iff_imp]
        intro _ j _ hj
        exact hx ⟨finRotate d1 j, hj⟩
      rw [hset]
  exact fun x => ⟨hA'_out_card x, hA'_in_card x⟩

private theorem add_erased_cycle {V : Type} {d1 m : ℕ} (A : Digraph V)
    (c1 : Fin d1 → V) (hc1 : IsDirectedCycle A c1) (B : Digraph V)
    (hsub : ∀ x y, B.Adj x y → A.Adj x y ∧ (x,y) ∉ arcSet c1)
    (plen : Fin m → ℕ) (pcyc : ∀ j, Fin (plen j) → V)
    (hpc : ∀ j, IsDirectedCycle B (pcyc j))
    (hpdis : ∀ i j, i ≠ j → Disjoint (arcSet (pcyc i)) (arcSet (pcyc j))) :
    ∃ (len : Fin (m + 1) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle A (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  have hpc_A (j : Fin m) : IsDirectedCycle A (pcyc j) :=
    ⟨(hpc j).1, (hpc j).2.1, fun i => (hsub _ _ ((hpc j).2.2 i)).1⟩
  have hdis (j : Fin m) : Disjoint (arcSet (pcyc j)) (arcSet c1) := by
    rw [Set.disjoint_left]
    rintro p ⟨i, rfl⟩ hp
    exact (hsub _ _ ((hpc j).2.2 i)).2 hp
  exact append_cycle plen pcyc hpc_A hpdis c1 hc1 hdis

private theorem pack_four {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj] (hA_loop : ∀ v, ¬ A.Adj v v)
    (hA_bal : ∀ v, (univ.filter (A.Adj v)).card = (univ.filter (fun u => A.Adj u v)).card)
    (hcounts : (univ.filter (fun v : V => (univ.filter (A.Adj v)).card = 1)).card <
      (univ.filter (fun v : V => (univ.filter (A.Adj v)).card = 3)).card) :
    ∃ (len : Fin 4 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle A (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let deg (v : V) := (univ.filter (A.Adj v)).card
  let low := univ.filter (fun v : V => deg v = 1)
  let high := univ.filter (fun v : V => deg v = 3)
  change low.card < high.card at hcounts
  have hw : ∃ w ∈ high, ∀ v ∈ low, ¬ A.Adj v w := by
    by_contra! h
    have hmap (w : V) (hw : w ∈ high) : ∃ v, v ∈ low ∧ A.Adj v w := h w hw
    let f (w : V) := if hw : w ∈ high then (hmap w hw).choose else w
    have hspec (w : V) (hw : w ∈ high) : f w ∈ low ∧ A.Adj (f w) w := by
      simpa only [f, dif_pos hw] using (hmap w hw).choose_spec
    have hle : high.card ≤ low.card := Finset.card_le_card_of_injOn f
      (fun w hw => (hspec w hw).1) (by
        intro x hx y hy hxy
        by_contra hne
        have hy' : A.Adj (f x) y := hxy.symm ▸ (hspec y hy).2
        have hsub : ({x, y} : Finset V) ⊆ univ.filter (A.Adj (f x)) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hzx | hzy
          · exact mem_filter.mpr ⟨mem_univ _, hzx.symm ▸ (hspec x hx).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hzy.symm ▸ hy'⟩
        have hc := card_le_card hsub
        have hf : deg (f x) = 1 := (mem_filter.mp (hspec x hx).1).2
        change ({x, y} : Finset V).card ≤ deg (f x) at hc
        rw [card_insert_of_notMem (by simpa using hne), card_singleton, hf] at hc
        omega)
    omega
  obtain ⟨w, hw, hwGood⟩ := hw
  have hwThree : deg w = 3 := (mem_filter.mp hw).2
  have forward (v : V) (hv : 0 < deg v) : ∃ z, z ≠ w ∧ 0 < deg z ∧ A.Adj v z := by
    have hx : ∃ z, z ≠ w ∧ A.Adj v z := by
      by_contra! hn
      have hs : univ.filter (A.Adj v) ⊆ {w} := by
        intro u hu
        exact mem_singleton.mpr (by_contra fun hne => hn u hne (mem_filter.mp hu).2)
      have hle : deg v ≤ 1 := by simpa [deg] using card_le_card hs
      have hlow : v ∈ low := mem_filter.mpr ⟨mem_univ _, by omega⟩
      obtain ⟨u, hu⟩ := card_pos.mp hv
      have hau := (mem_filter.mp hu).2
      have huw : u = w := by_contra fun hne => hn u hne hau
      exact hwGood v hlow (huw ▸ hau)
    obtain ⟨z, hzw, hvz⟩ := hx
    refine ⟨z, hzw, ?_, hvz⟩
    change 0 < (univ.filter (A.Adj z)).card
    rw [hA_bal]
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvz⟩⟩
  let U := {v : V // v ≠ w ∧ 0 < deg v}
  have hu : Nonempty U := by
    obtain ⟨z, hzw, hz, _⟩ := forward w (by omega)
    exact ⟨⟨z, hzw, hz⟩⟩
  have cycleFrom (B : Digraph U) (hBloop : ∀ v, ¬ B.Adj v v)
      (hB : ∀ v, ∃ u, B.Adj v u) : ∃ d : ℕ, ∃ c : Fin d → U, IsDirectedCycle B c := by
    let step : U → U := fun v => (hB v).choose
    let start : U := Classical.choice hu
    let path := fun n : ℕ => step^[n] start
    apply cycle_of_sequence B hBloop path
    intro n
    change B.Adj (step^[n] start) (step^[n + 1] start)
    rw [Function.iterate_succ_apply']
    exact (hB (path n)).choose_spec
  have hcycle : ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c ∧ w ∉ Set.range c := by
    let B : Digraph U := ⟨fun x y => A.Adj x.1 y.1⟩
    obtain ⟨d, c, hc⟩ := cycleFrom B (fun v => hA_loop v.1) (fun v => by
      obtain ⟨u, hu, hpos, ha⟩ := forward v.1 v.2.2
      exact ⟨⟨u, hu, hpos⟩, ha⟩)
    refine ⟨d, fun i => (c i).1, ⟨hc.1, ?_, hc.2.2⟩, ?_⟩
    · intro i j h
      exact hc.2.1 (Subtype.ext h)
    · rintro ⟨i, hi⟩
      exact (c i).2.1 hi
  obtain ⟨d1, c1, hc1, hw_not⟩ := hcycle
  let B : Digraph V := ⟨fun x y => A.Adj x y ∧ (x,y) ∉ arcSet c1⟩
  have hB_loop (x : V) : ¬ B.Adj x x := fun h => hA_loop x h.1
  have hcards := erase_degrees A c1 hc1 B (fun _ _ => Iff.rfl)
  have hB_bal (v : V) : (univ.filter (B.Adj v)).card = (univ.filter (fun u => B.Adj u v)).card := by
    have ho := (hcards v).1
    have hi := (hcards v).2
    have hb := hA_bal v
    omega
  have hw_deg : 3 ≤ (univ.filter (B.Adj w)).card := by
    have he := (hcards w).1
    rw [if_neg hw_not, add_zero] at he
    exact le_of_eq (he.trans hwThree).symm
  obtain ⟨len, cyc, hc, hd⟩ := peel_cycles 3 B hB_loop hB_bal ⟨w, hw_deg⟩
  exact add_erased_cycle A c1 hc1 B (fun _ _ h => h) len cyc hc hd

private theorem oriented_cycle_length {V : Type} (A : Digraph V) {m : ℕ}
    (c : Fin m → V) (hc : IsDirectedCycle A c)
    (ha : ∀ u v, A.Adj u v → ¬ A.Adj v u) : 3 ≤ m := by
  have hm2 := hc.1
  by_contra! hm3
  obtain rfl : m = 2 := by omega
  have e1 : A.Adj (c 0) (c 1) := hc.2.2 0
  have e2 : A.Adj (c 1) (c 0) := hc.2.2 1
  exact ha _ _ e1 e2

theorem main : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro V _ _ _ G _ hloop hout hin horder hone
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  obtain ⟨edge, hR⟩ := Set.ncard_eq_one.mp (show R.ncard = 1 from hone)
  have hedge : edge ∈ R := by rw [hR]; exact Set.mem_singleton edge
  obtain ⟨a, b, he, hab, hba⟩ := hedge
  have hab_ne : a ≠ b := fun h => hloop a (h.symm ▸ hab)
  have endpoints {u v : V} (h₁ : G.Adj u v) (h₂ : G.Adj v u) :
      (u = a ∨ u = b) ∧ (v = a ∨ v = b) := by
    have hh : s(u, v) ∈ R := ⟨u, v, rfl, h₁, h₂⟩
    rw [hR, Set.mem_singleton_iff, he] at hh
    exact ⟨Sym2.mem_iff.mp (hh ▸ Sym2.mem_iff.mpr (Or.inl rfl)),
      Sym2.mem_iff.mp (hh ▸ Sym2.mem_iff.mpr (Or.inr rfl))⟩
  let A : Digraph V := { Adj := fun x y => G.Adj x y ∧ ¬ G.Adj y x }
  let Rv (v : V) := univ.filter fun u => G.Adj v u ∧ G.Adj u v
  let recDeg (v : V) := (Rv v).card
  have hA_loop : ∀ x, ¬ A.Adj x x := fun x h => hloop x h.1
  have hA_out (v : V) : (univ.filter (A.Adj v)).card + recDeg v = 3 := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have ho : (univ.filter fun w => A.Adj v w) = O \ I := by ext w; simp [A, O, I]
    have hinter : O ∩ I = Rv v := by ext w; simp [O, I, Rv]
    rw [ho, ← show (Rv v).card = recDeg v from rfl, ← hinter, card_sdiff_add_card_inter]
    exact hout v
  have hA_in (v : V) : (univ.filter fun w => A.Adj w v).card + recDeg v = 3 := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have hi : (univ.filter fun w => A.Adj w v) = I \ O := by ext w; simp [A, O, I]
    have hinter : I ∩ O = Rv v := by ext w; simp [O, I, Rv, and_comm]
    rw [hi, ← show (Rv v).card = recDeg v from rfl, ← hinter, card_sdiff_add_card_inter]
    exact hin v
  have hA_bal (v : V) :
      (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card := by
    change (univ.filter (A.Adj v)).card = (univ.filter fun w => A.Adj w v).card
    have ho := hA_out v
    have hi := hA_in v
    omega
  have hrecA : Rv a = {b} := by
    ext x
    simp only [Rv, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      exact (endpoints hx.1 hx.2).2.resolve_left (fun h => hloop a (h ▸ hx.1))
    · rintro rfl
      exact ⟨hab, hba⟩
  have hrecB : Rv b = {a} := by
    ext x
    simp only [Rv, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      exact (endpoints hx.1 hx.2).2.resolve_right (fun h => hloop b (h ▸ hx.1))
    · rintro rfl
      exact ⟨hba, hab⟩
  have hrecOther (v : V) (ha : v ≠ a) (hb : v ≠ b) : Rv v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_, hv, hv'⟩ := mem_filter.mp hx
    exact (endpoints hv hv').1.elim ha hb
  let deg (v : V) := (univ.filter (A.Adj v)).card
  have hdegA : deg a = 2 := by
    have hs := hA_out a
    change deg a + (Rv a).card = 3 at hs
    rw [hrecA, card_singleton] at hs
    omega
  have hdegB : deg b = 2 := by
    have hs := hA_out b
    change deg b + (Rv b).card = 3 at hs
    rw [hrecB, card_singleton] at hs
    omega
  have hdegOther (v : V) (ha : v ≠ a) (hb : v ≠ b) : deg v = 3 := by
    have hs := hA_out v
    change deg v + (Rv v).card = 3 at hs
    rw [hrecOther v ha hb, card_empty, add_zero] at hs
    exact hs
  have hdeg (v : V) : deg v = 2 ∨ deg v = 3 := by
    by_cases hv : v = a
    · exact Or.inl (hv.symm ▸ hdegA)
    by_cases hv' : v = b
    · exact Or.inl (hv'.symm ▸ hdegB)
    exact Or.inr (hdegOther v hv hv')
  have lowSet : univ.filter (fun v => deg v = 2) = {a, b} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hv
      by_contra! h
      have hv' := hdegOther v h.1 h.2
      omega
    · rintro (he | he)
      · exact he.symm ▸ hdegA
      · exact he.symm ▸ hdegB
  have lowCard : (univ.filter (fun v => deg v = 2)).card = 2 := by
    rw [lowSet, card_insert_of_notMem (by simpa using hab_ne), card_singleton]
  have hseed : ∃ u v, A.Adj u v := by
    have hpos : 0 < (univ.filter (A.Adj a)).card := by change 0 < deg a; rw [hdegA]; decide
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    exact ⟨a, u, (mem_filter.mp hu).2⟩
  have hex : ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle A c :=
    cycle_of_balanced A hA_loop hA_bal hseed
  let m := Nat.find hex
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hshort (l : ℕ) (p : Fin l → V) (hp : IsDirectedCycle A p) : m ≤ l :=
    Nat.find_min' hex ⟨p, hp⟩
  have hm : 3 ≤ m := oriented_cycle_length A c hc (fun _ _ e f => e.2 f.1)
  have hmany := many_exterior_high A hm c hc hA_loop hshort deg (fun _ => rfl)
    (fun v => (hA_bal v).symm) hdeg lowCard horder
  let B : Digraph V := ⟨fun x y => A.Adj x y ∧ (x,y) ∉ arcSet c⟩
  have hB_loop (x : V) : ¬ B.Adj x x := fun h => hA_loop x h.1
  have hB_cards := erase_degrees A c hc B (fun _ _ => Iff.rfl)
  have hB_bal (v : V) : (univ.filter (B.Adj v)).card = (univ.filter (fun u => B.Adj u v)).card := by
    have ho := (hB_cards v).1
    have hi := (hB_cards v).2
    have hab := hA_bal v
    change (univ.filter (A.Adj v)).card = _ at hab
    omega
  let degB (v : V) := (univ.filter (B.Adj v)).card
  have hcounts : (univ.filter (fun v => degB v = 1)).card <
      (univ.filter (fun v => degB v = 3)).card := by
    have hlo : univ.filter (fun v => degB v = 1) ⊆ univ.filter (fun v => deg v = 2) := by
      intro v hv
      have hv' := (mem_filter.mp hv).2
      have ho := (hB_cards v).1
      change degB v + _ = deg v at ho
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hdv := hdeg v
      split_ifs at ho <;> omega
    have hhi : univ.filter (fun v => v ∉ Set.range c ∧ deg v = 3) ⊆
        univ.filter (fun v => degB v = 3) := by
      intro v hv
      obtain ⟨hvc, hvd⟩ := (mem_filter.mp hv).2
      have ho := (hB_cards v).1
      change degB v + _ = deg v at ho
      rw [if_neg hvc, add_zero, hvd] at ho
      exact mem_filter.mpr ⟨mem_univ _, ho⟩
    have hl := card_le_card hlo
    have hh := card_le_card hhi
    omega
  obtain ⟨l4, p4, hp4, hd4⟩ := pack_four B hB_loop hB_bal hcounts
  obtain ⟨l5, p5, hp5, hd5⟩ := add_erased_cycle A c hc B (fun _ _ h => h) l4 p4 hp4 hd4
  let digon : Fin 2 → V := ![a, b]
  have hdigon : IsDirectedCycle G digon := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [digon] at hij ⊢
      · exact (hab_ne hij).elim
      · exact (hab_ne hij.symm).elim
    · intro i
      fin_cases i
      · exact hab
      · exact hba
  have hpG : ∀ j, IsDirectedCycle G (p5 j) :=
    fun j => ⟨(hp5 j).1, (hp5 j).2.1, fun i => ((hp5 j).2.2 i).1⟩
  have hdis : ∀ j, Disjoint (arcSet (p5 j)) (arcSet digon) := by
    intro j
    rw [Set.disjoint_left]
    rintro p ⟨u, hu⟩ ⟨v, hv⟩
    have ha : A.Adj p.1 p.2 := by rw [← hu]; exact (hp5 j).2.2 u
    have hrev : G.Adj p.2 p.1 := by
      rw [← hv]
      fin_cases v
      · exact hba
      · exact hab
    exact ha.2 hrev
  exact append_cycle l5 p5 hpG hd5 digon hdigon hdis

end OMA.P_cubic_one_digon

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H1_R1.H1 := OMA.P_cubic_one_digon.main
