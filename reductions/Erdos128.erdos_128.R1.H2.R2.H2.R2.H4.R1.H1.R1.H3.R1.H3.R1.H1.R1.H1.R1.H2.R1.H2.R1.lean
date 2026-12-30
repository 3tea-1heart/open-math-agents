import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
Credit @bigdegenenergy.
Split the non-bipartite remainder by the existence of a five-cycle.
The five-cycle gives two bounds on sums of degrees. If there is no five-cycle,
a shortest odd cycle gives an adjacent pair with small remainder-degree sum.
Both cases retain the endpoint edge floor and every split-color cut.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

private lemma not_adj_of_cliqueFree3 {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    ¬ G.Adj a c := by
  classical
  intro hac
  exact hTF {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma r_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) [DecidablePred (· ∈ R)] (x : V) :
    (G.neighborSet x ∩ R).ncard = #(R.toFinset.filter (G.Adj x)) := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborSet, and_comm]

private lemma fin5_no_adj_count {P : Fin 5 → Prop} [DecidablePred P]
    (h : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1))) :
    #(Finset.univ.filter P) ≤ 2 := by
  have hb : ∀ b0 b1 b2 b3 b4 : Bool,
      (!(b0 && b1) && !(b1 && b2) && !(b2 && b3) && !(b3 && b4) && !(b4 && b0)) = true →
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 2 := by
    decide
  have hcond : (!(decide (P 0) && decide (P 1)) && !(decide (P 1) && decide (P 2)) &&
      !(decide (P 2) && decide (P 3)) && !(decide (P 3) && decide (P 4)) &&
      !(decide (P 4) && decide (P 0))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, ← not_and_or]
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩
  have hsum := hb (decide (P 0)) (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) hcond
  have hcard : #(Finset.univ.filter P) =
      (if decide (P 0) then 1 else 0) + (if decide (P 1) then 1 else 0) +
      (if decide (P 2) then 1 else 0) + (if decide (P 3) then 1 else 0) +
      (if decide (P 4) then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp [Nat.add_assoc]
  omega

private lemma c5_properties {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (R : Set V) (q : Fin 5 → V)
    (hq : ∀ i : Fin 5, q i ∈ R ∧ G.Adj (q i) (q (i + 1))) :
    (∀ i : Fin 5, q i ∈ R ∧ G.Adj (q i) (q (i + 1)) ∧ ¬ G.Adj (q i) (q (i + 2))) ∧
    Function.Injective q ∧
    (∑ i : Fin 5, (G.neighborSet (q i)).ncard) ≤ 2 * Fintype.card V ∧
    (∑ i : Fin 5, (G.neighborSet (q i) ∩ R).ncard) ≤ 2 * R.ncard := by
  classical
  have hno2 : ∀ i : Fin 5, ¬ G.Adj (q i) (q (i + 2)) := by
    intro i hadj
    have h1 := (hq i).2
    have h2 := (hq (i + 1)).2
    rw [add_assoc, show (1 + 1 : Fin 5) = 2 from rfl] at h2
    exact not_adj_of_cliqueFree3 hTF h1 h2 hadj
  have hinj : Function.Injective q := by
    intro i j hij
    have hstep : ∀ k : Fin 5, q k ≠ q (k + 1) ∧ q k ≠ q (k + 2) := by
      intro k
      refine ⟨fun heq => G.ne_of_adj (hq k).2 heq, fun heq => ?_⟩
      have h1 := (hq (k + 2)).2
      have h2 := (hq (k + 3)).2
      have h3 := (hq (k + 4)).2
      rw [add_assoc, show (2 + 1 : Fin 5) = 3 from rfl] at h1
      rw [add_assoc, show (3 + 1 : Fin 5) = 4 from rfl] at h2
      rw [add_assoc, show (4 + 1 : Fin 5) = 0 from rfl, add_zero, heq] at h3
      exact not_adj_of_cliqueFree3 hTF h1 h2 h3.symm
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq]
    all_goals first
      | rfl
      | exact absurd hij (hstep _).1
      | exact absurd hij.symm (hstep _).1
      | exact absurd hij (hstep _).2
      | exact absurd hij.symm (hstep _).2
  have hpt : ∀ x : V, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) ≤ 2 := by
    intro x
    refine fin5_no_adj_count fun i ⟨h0, h1⟩ => ?_
    exact not_adj_of_cliqueFree3 hTF h0 (hq i).2 h1
  have hd_sum : (∑ i : Fin 5, (G.neighborSet (q i)).ncard) ≤ 2 * Fintype.card V := by
    have hrewrite : ∀ i : Fin 5,
        (G.neighborSet (q i)).ncard = ∑ x : V, if G.Adj x (q i) then 1 else 0 := by
      intro i
      rw [Set.ncard_eq_toFinset_card']
      have hsf : (G.neighborSet (q i)).toFinset = Finset.univ.filter (fun x => G.Adj x (q i)) := by
        ext x
        simp [SimpleGraph.mem_neighborSet, G.adj_comm]
      rw [hsf, Finset.card_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc ∑ x : V, ∑ i : Fin 5, (if G.Adj x (q i) then 1 else 0)
        = ∑ x : V, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hr_sum : (∑ i : Fin 5, (G.neighborSet (q i) ∩ R).ncard) ≤ 2 * R.ncard := by
    have hrewrite : ∀ i : Fin 5,
        (G.neighborSet (q i) ∩ R).ncard = ∑ x ∈ R.toFinset, if G.Adj x (q i) then 1 else 0 := by
      intro i
      rw [r_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [G.adj_comm]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc ∑ x ∈ R.toFinset, ∑ i : Fin 5, (if G.Adj x (q i) then 1 else 0)
        = ∑ x ∈ R.toFinset, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x ∈ R.toFinset, 2 := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * R.ncard := by simp [Set.ncard_eq_toFinset_card', mul_comm]
  exact ⟨fun i => ⟨(hq i).1, (hq i).2, hno2 i⟩, hinj, hd_sum, hr_sum⟩

private lemma walk_not_nodup_split {W : Type} {H : SimpleGraph W} :
    ∀ {a b : W} (w : H.Walk a b), ¬ w.support.Nodup →
      ∃ x : W, ∃ w₁ : H.Walk a x, ∃ c : H.Walk x x, ∃ w₂ : H.Walk x b,
        1 ≤ c.length ∧ w₁.length + c.length + w₂.length = w.length := by
  classical
  intro a b w hnd
  induction w with
  | nil => exact absurd (List.nodup_singleton _) hnd
  | @cons a u b h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    by_cases ha : a ∈ q.support
    · refine ⟨a, .nil, .cons h (q.takeUntil a ha), q.dropUntil a ha, ?_, ?_⟩
      · simp
      · have hlen := congrArg SimpleGraph.Walk.length (q.take_spec ha)
        rw [SimpleGraph.Walk.length_append] at hlen
        simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
        omega
    · have hnd' : ¬ q.support.Nodup := fun hq => hnd ⟨ha, hq⟩
      obtain ⟨x, w₁, c, w₂, hc, hlen⟩ := ih hnd'
      exact ⟨x, .cons h w₁, c, w₂, hc, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma walk_min_edge {W : Type} {H : SimpleGraph W} (f : W → ℕ) :
    ∀ {a b : W} (w : H.Walk a b), 0 < w.length →
      ∃ x y : W, H.Adj x y ∧
        w.length * (f x + f y) + f a + f b ≤ 2 * (w.support.map f).sum := by
  intro a b w hw
  induction w with
  | nil => simp at hw
  | @cons a c b hadj q ih =>
    cases q with
    | nil =>
      refine ⟨a, c, hadj, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add, one_mul,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      omega
    | @cons c d b' hadj' q' =>
      set q2 := SimpleGraph.Walk.cons hadj' q'
      have hqpos : 0 < q2.length := by simp [q2]
      obtain ⟨x', y', hxy', hle⟩ := ih hqpos
      by_cases hcmp : f a + f c ≤ f x' + f y'
      · refine ⟨a, c, hadj, ?_⟩
        have hm : q2.length * (f a + f c) ≤ q2.length * (f x' + f y') :=
          Nat.mul_le_mul_left _ hcmp
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          List.map_cons, List.sum_cons]
        rw [add_mul, one_mul]
        omega
      · refine ⟨x', y', hxy', ?_⟩
        have hlt : f x' + f y' ≤ f a + f c := by omega
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          List.map_cons, List.sum_cons]
        rw [add_mul, one_mul]
        omega

private lemma three_part_min_odd_walk {W : Type} {H : SimpleGraph W}
    (m : ℕ) (hm_odd : Odd m)
    (hmin : ∀ u' : W, ∀ p' : H.Walk u' u', Odd p'.length → m ≤ p'.length)
    (hTF : ∀ {x y z : W}, H.Adj x y → H.Adj y z → ¬ H.Adj x z)
    {x a b c : W} (hxa : H.Adj x a) (hxb : H.Adj x b) (hxc : H.Adj x c)
    (w1 : H.Walk a b) (w2 : H.Walk b c) (w3 : H.Walk c a)
    (hw1 : 1 ≤ w1.length) (hw2 : 1 ≤ w2.length) (hw3 : 1 ≤ w3.length)
    (hsum : w1.length + w2.length + w3.length = m) : False := by
  have hge2 : ∀ {u v : W} (w : H.Walk u v),
      H.Adj x u → H.Adj x v → 1 ≤ w.length → 2 ≤ w.length := by
    intro u v w hxu hxv hw1'
    by_contra! hlt
    have hlen1 : w.length = 1 := by omega
    cases w with
    | nil => simp at hw1'
    | @cons u v' v huv q =>
      cases q with
      | nil => exact hTF hxu huv hxv
      | cons _ _ => simp at hlen1
  have d1 : 2 ≤ w1.length := hge2 w1 hxa hxb hw1
  have d2 : 2 ≤ w2.length := hge2 w2 hxb hxc hw2
  have d3 : 2 ≤ w3.length := hge2 w3 hxc hxa hw3
  have check_branch : ∀ {u v : W} (w : H.Walk u v),
      H.Adj x u → H.Adj x v → Odd w.length → w.length + 4 ≤ m → False := by
    intro u v w hxu hxv hw_odd hbound
    let cyc : H.Walk x x := (SimpleGraph.Walk.cons hxu w).concat hxv.symm
    have hcyc_len : cyc.length = w.length + 2 := by
      simp [cyc, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
    have hcyc_odd : Odd cyc.length := by
      rw [hcyc_len]
      exact hw_odd.add_even (by decide)
    have hle := hmin x cyc hcyc_odd
    omega
  by_cases o1 : Odd w1.length
  · exact check_branch w1 hxa hxb o1 (by omega)
  · by_cases o2 : Odd w2.length
    · exact check_branch w2 hxb hxc o2 (by omega)
    · have o3 : Odd w3.length := by
        rw [Nat.odd_iff] at hm_odd ⊢
        have e1 : w1.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp o1; omega
        have e2 : w2.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp o2; omega
        omega
      exact check_branch w3 hxc hxa o3 (by omega)

private lemma odd_girth_ge7_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (R : Set V)
    (hnb : ¬ (G.induce R).Colorable 2)
    (hnoC5 : ¬ ∃ q : Fin 5 → V, ∀ i, q i ∈ R ∧ G.Adj (q i) (q (i + 1))) :
    ∃ z ∈ R, ∃ t ∈ R, G.Adj z t ∧
      7 * ((G.neighborSet z ∩ R).ncard + (G.neighborSet t ∩ R).ncard) ≤ 4 * R.ncard := by
  classical
  let H := G.induce R
  have hex : ∃ m : ℕ, Odd m ∧ ∃ u : R, ∃ p : H.Walk u u, p.length = m := by
    by_contra! hall
    apply hnb
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    rw [← Nat.not_odd_iff_even]
    intro ho
    exact hall w.length ho u w rfl
  set m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_odd : Odd m := hm_spec.1
  obtain ⟨u, p, hp_len⟩ := hm_spec.2
  change p.length = m at hp_len
  have hmin : ∀ u' : R, ∀ p' : H.Walk u' u', Odd p'.length → m ≤ p'.length := by
    intro u' p' hp'
    exact Nat.find_min' hex ⟨hp', u', p', rfl⟩
  have hm_ge7 : 7 ≤ m := by
    by_contra! hlt
    have hm1 : m ≠ 1 := by
      intro h1
      rw [h1] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v _ huv q =>
        cases q with
        | nil => exact H.loopless.irrefl u huv
        | cons _ _ => simp at hp_len
    have hm3 : m ≠ 3 := by
      intro h3
      rw [h3] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v1 _ h01 q1 =>
        cases q1 with
        | nil => simp at hp_len
        | @cons _ v2 _ h12 q2 =>
          cases q2 with
          | nil => simp at hp_len
          | @cons _ u' _ h20 q3 =>
            cases q3 with
            | nil => exact not_adj_of_cliqueFree3 hTF h01 h12 h20.symm
            | cons _ _ => simp at hp_len
    have hm5 : m ≠ 5 := by
      intro h5
      rw [h5] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v1 _ h01 p1 =>
        cases p1 with
        | nil => simp at hp_len
        | @cons _ v2 _ h12 p2 =>
          cases p2 with
          | nil => simp at hp_len
          | @cons _ v3 _ h23 p3 =>
            cases p3 with
            | nil => simp at hp_len
            | @cons _ v4 _ h34 p4 =>
              cases p4 with
              | nil => simp at hp_len
              | @cons _ u' _ h40 p5 =>
                cases p5 with
                | cons _ _ => simp at hp_len
                | nil =>
                  apply hnoC5
                  refine ⟨![u.1, v1.1, v2.1, v3.1, v4.1], fun i => ?_⟩
                  fin_cases i
                  · exact ⟨u.2, h01⟩
                  · exact ⟨v1.2, h12⟩
                  · exact ⟨v2.2, h23⟩
                  · exact ⟨v3.2, h34⟩
                  · exact ⟨v4.2, h40⟩
    have hparity := hm_odd
    rw [Nat.odd_iff] at hparity
    omega
  have hp_ne_nil : ¬ p.Nil := by
    intro hnil
    rw [hnil.length_eq_zero] at hp_len
    omega
  have hp_tail_nodup : p.support.tail.Nodup := by
    by_contra hnd
    rcases p with _ | ⟨hadj, q⟩
    · simp at hp_len; omega
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      obtain ⟨x, w₁, c, w₂, hc1, hlen⟩ := walk_not_nodup_split q hnd
      let p' : H.Walk u u := (SimpleGraph.Walk.cons hadj w₁).append w₂
      have hp'len : p'.length + c.length = m := by
        simp only [p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        rw [SimpleGraph.Walk.length_cons] at hp_len
        omega
      have hp'pos : 1 ≤ p'.length := by simp [p']
      have hc_lt : c.length < m := by omega
      have hp'_lt : p'.length < m := by omega
      by_cases hc_odd : Odd c.length
      · exact absurd (hmin x c hc_odd) (not_le.mpr hc_lt)
      · have hp'_odd : Odd p'.length := by
          rw [Nat.odd_iff] at hm_odd ⊢
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hc_odd
          omega
        exact absurd (hmin u p' hp'_odd) (not_le.mpr hp'_lt)
  let C : Finset R := p.support.tail.toFinset
  have hH_TF : ∀ {x y z : R}, H.Adj x y → H.Adj y z → ¬ H.Adj x z :=
    fun hxy hyz hxz => not_adj_of_cliqueFree3 hTF hxy hyz hxz
  have hlen_pos_of_ne : ∀ {a b : R} (w : H.Walk a b), a ≠ b → 1 ≤ w.length := by
    intro a b w hab
    cases w with
    | nil => exact absurd rfl hab
    | cons _ _ => simp
  have hC_nbr : ∀ x : R, #(C.filter (H.Adj x)) ≤ 2 := by
    intro x
    by_contra! h3
    let Sx := C.filter (H.Adj x)
    have hSx_card : 2 < Sx.card := h3
    have hpos1 : Sx.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hpos1
    have hca := Finset.card_erase_of_mem ha
    have hpos2 : (Sx.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb'⟩ := hpos2
    have hcb := Finset.card_erase_of_mem hb'
    have hpos3 : ((Sx.erase a).erase b).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc'⟩ := hpos3
    have hab : a ≠ b := (Finset.mem_erase.mp hb').1.symm
    have hbc : b ≠ c := (Finset.mem_erase.mp hc').1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm
    have hb := (Finset.mem_erase.mp hb').2
    have hc := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
    obtain ⟨haC, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbC, hxb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcC, hxc⟩ := Finset.mem_filter.mp hc
    have ha_sup : a ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp haC)
    have hb_sup : b ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hbC)
    have hc_sup : c ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hcC)
    let p1 := p.rotate a ha_sup
    have hp1_len : p1.length = m := by simp [p1, hp_len]
    have hb1 : b ∈ p1.support := (SimpleGraph.Walk.mem_support_rotate_iff p a ha_sup).mpr hb_sup
    have hc1 : c ∈ p1.support := (SimpleGraph.Walk.mem_support_rotate_iff p a ha_sup).mpr hc_sup
    let w0 := p1.takeUntil b hb1
    let p2 := p1.dropUntil b hb1
    have hspec : w0.append p2 = p1 := p1.take_spec hb1
    have hsum12 : w0.length + p2.length = m := by
      rw [← hp1_len, ← hspec, SimpleGraph.Walk.length_append]
    have hc_mem : c ∈ w0.support ∨ c ∈ p2.support := by
      rw [← SimpleGraph.Walk.mem_support_append_iff, hspec]
      exact hc1
    rcases hc_mem with hcw0 | hcp2
    · let w1 := w0.takeUntil c hcw0
      let w2 := w0.dropUntil c hcw0
      have hspec0 : w1.append w2 = w0 := w0.take_spec hcw0
      have hlen0 : w1.length + w2.length = w0.length := by
        rw [← hspec0, SimpleGraph.Walk.length_append]
      exact three_part_min_odd_walk m hm_odd hmin hH_TF hxa hxc hxb w1 w2 p2
        (hlen_pos_of_ne w1 hac) (hlen_pos_of_ne w2 hbc.symm) (hlen_pos_of_ne p2 hab.symm)
        (by omega)
    · let w2 := p2.takeUntil c hcp2
      let w3 := p2.dropUntil c hcp2
      have hspec2 : w2.append w3 = p2 := p2.take_spec hcp2
      have hlen2 : w2.length + w3.length = p2.length := by
        rw [← hspec2, SimpleGraph.Walk.length_append]
      exact three_part_min_odd_walk m hm_odd hmin hH_TF hxa hxb hxc w0 w2 w3
        (hlen_pos_of_ne w0 hab) (hlen_pos_of_ne w2 hbc) (hlen_pos_of_ne w3 hac.symm)
        (by omega)
  have hsumC : ∑ v ∈ C, H.degree v ≤ 2 * R.ncard := by
    have hdeg_sum : ∀ v ∈ C, H.degree v = ∑ x : R, if H.Adj x v then 1 else 0 := by
      intro v _
      rw [SimpleGraph.degree, ← Finset.card_filter]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
    rw [Finset.sum_congr rfl hdeg_sum, Finset.sum_comm]
    calc ∑ x : R, ∑ v ∈ C, (if H.Adj x v then 1 else 0)
        = ∑ x : R, #(C.filter (H.Adj x)) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : R, 2 := Finset.sum_le_sum fun x _ => hC_nbr x
      _ = 2 * Fintype.card R := by simp [mul_comm]
      _ = 2 * R.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hdeg_r : ∀ v : R, H.degree v = (G.neighborSet v.1 ∩ R).ncard := by
    intro v
    rw [r_eq_card_filter, SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ R))]
    congr 1
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset,
      Function.Embedding.coe_subtype, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, hadj⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  obtain ⟨z0, t0, hzt0, hmin_edge⟩ := walk_min_edge (fun v => H.degree v) p (by omega)
  have hsup_eq : p.support = u :: p.support.tail := by
    cases p with
    | nil => simp at hp_ne_nil
    | cons _ _ => rfl
  have hmap_sum : (p.support.map (fun v => H.degree v)).sum = H.degree u + ∑ v ∈ C, H.degree v := by
    rw [hsup_eq, List.map_cons, List.sum_cons, ← List.sum_toFinset _ hp_tail_nodup]
  rw [hmap_sum, hp_len] at hmin_edge
  have h7 : 7 * (H.degree z0 + H.degree t0) ≤ 4 * R.ncard := by
    have hmul : 7 * (H.degree z0 + H.degree t0) ≤ m * (H.degree z0 + H.degree t0) :=
      Nat.mul_le_mul_right _ hm_ge7
    omega
  rw [hdeg_r z0, hdeg_r t0] at h7
  exact ⟨z0.1, z0.2, t0.1, t0.2, hzt0, h7⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj v x ↔ q x = q u) → (∀ x, G.Adj u x → q x = q v) →
    (∀ i, i ≠ q u → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs u (q u, false) (q v, true) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i, c i ∈ R ∧ G.Adj (c i) (c (i + 1)) ∧ ¬ G.Adj (c i) (c (i + 2))) ∧
      (∑ i, d (c i)) ≤ 2 * n ∧ (∑ i, (N (c i) ∩ R).ncard) ≤ 2 * R.ncard) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (q : V → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let Fs := fun z i => Finset.univ.filter (fun x => (q x, decide (G.Adj z x)) = i)
    let bEs := fun z i j => ∑ x ∈ Fs z i, ((Fs z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x, G.Adj v x ↔ q x = q u) → (∀ x, G.Adj u x → q x = q v) →
    (∀ i, i ≠ q u → ∃ x ∈ R, q x = i) →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ (z : V) (w : Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (Fs z i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bEs z i j * w i * w j) →
    n ^ 2 < 75 * bEs u (q u, false) (q v, true) →
    (¬ ∃ c : Fin 5 → V, ∀ i, c i ∈ R ∧ G.Adj (c i) (c (i + 1))) →
    (∃ z ∈ R, ∃ t ∈ R, G.Adj z t ∧
      7 * ((N z ∩ R).ncard + (N t ∩ R).ncard) ≤ 4 * R.ncard) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h5 h7 V _ _ G _ u v q n e N d E R Fs bEs
    hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum huv hduv h41 h4e hmax
    hsumR hR2 hER50 hR59 hER47 hRnb hv hu hpal hq hsplit hAB
  classical
  by_cases hc : ∃ c : Fin 5 → V, ∀ i, c i ∈ R ∧ G.Adj (c i) (c (i + 1))
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨hcycle, hinj, hd, hr⟩ := c5_properties G hTF R c hc
    exact h5 V G u v q hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum huv hduv
      h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hv hu hpal hq hsplit hAB
      ⟨c, hinj, hcycle, hd, hr⟩
  · exact h7 V G u v q hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum huv hduv
      h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hv hu hpal hq hsplit hAB
      hc (odd_girth_ge7_edge G hTF R hRnb hc)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
