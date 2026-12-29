import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Split at whether the first anchor neighborhood and some right color class reach
the integer half-order. In each branch, record the right-side degree bound.
For every anchor and right class that reach the half-order, take the full right
class and the other anchor first, then fill the remaining mass from the
anchor neighborhood. The other anchor has no edges to the right class.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C i := Finset.univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    24 ≤ n → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+R.ncard=n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → n/2 ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(n/2-((C i).card+1))*m x y i) →
    (∃ i, n/2 ≤ d u+(C i).card) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
    let d x := (N x).ncard; let D := ∑ x, d x^2
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C i := Finset.univ.filter (p · = .inr i)
    let m x y i := ∑ z ∈ insert y (C i), (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card
    24 ≤ n → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    10*n*e < 6*D+n^3 → 3*n*D+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
    4*e ≤ n*(d u+d v) → (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+R.ncard=n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x=.inl 0 ↔ G.Adj u x) ∧ (p x=.inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x≠p y) →
    (∃ a b c d, a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard < R.ncard) →
    (∀ x y i, (x=u ∧ y=v ∨ x=v ∧ y=u) → n/2 ≤ d x+(C i).card →
      n^2*(d x-1) < 50*(n/2-((C i).card+1))*m x y i) →
    (∀ i, d u+(C i).card < n/2) →
    (∀ z t (w : V → ℚ), (∀ x y, x∉({u,v} : Set V) → y∉({u,v} : Set V) → p x=p y →
      (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x=w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

section Helpers

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hsumR : (G.neighborSet u).ncard + (G.neighborSet v).ncard +
      (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard = Fintype.card V)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hsumR' : A.ncard + B.ncard + R.ncard = Fintype.card V := hsumR
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    exact not_adj_of_cliqueFree_three ht huv hzB hzA
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have ha : 2 * (X ∪ A).ncard < Fintype.card V := hp x u hxu
  have hb : 2 * (X ∪ B).ncard < Fintype.card V := hp x v hxv
  rw [← Set.ncard_sdiff_add_ncard X A (Set.toFinite X) (Set.toFinite A)] at ha
  rw [← Set.ncard_sdiff_add_ncard X B (Set.toFinite X) (Set.toFinite B)] at hb
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega

private lemma cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ y ∈ B, #(A.filter (G.Adj y)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma cross_indep_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA x hx y hy hxy

private lemma weight_rect {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (α β : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then α else 0) * (if y ∈ B then β else 0) else 0) =
    ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * α * β := by
  have step (x y : V) :
      (if G.Adj x y then (if x ∈ A then α else 0) * (if y ∈ B then β else 0) else 0) =
      (if x ∈ A then if y ∈ B then if G.Adj x y then α * β else 0 else 0 else 0) := by
    split_ifs <;> simp_all
  calc
    _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then α * β else 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [step]
      by_cases hx : x ∈ A
      · simp only [hx, if_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then α * β else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      simp only [Nat.cast_sum, Finset.sum_mul, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finset.sum_ite]

private lemma two_set_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hBpos : 0 < #B) (hAle : #A ≤ Fintype.card V / 2)
    (hABge : Fintype.card V / 2 ≤ #A + #B)
    (hw_ok : ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, ((if x ∈ A then 1 else 0) + (if x ∈ B then r else 0)) →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then
        ((if x ∈ A then 1 else 0) + (if x ∈ B then r else 0)) *
        ((if y ∈ A then 1 else 0) + (if y ∈ B then r else 0)) else 0) :
    (Fintype.card V : ℚ)^2 * #B <
      50 * (((Fintype.card V / 2 : ℕ) : ℚ) - #A) * (∑ x ∈ A, #(B.filter (G.Adj x))) := by
  let n : ℚ := (Fintype.card V / 2 : ℕ)
  let r : ℚ := (n - #A) / #B
  have hBq : (0 : ℚ) < #B := by exact_mod_cast hBpos
  have hAq : (#A : ℚ) ≤ n := by dsimp [n]; exact_mod_cast hAle
  have hABq : n ≤ (#A : ℚ) + #B := by dsimp [n]; exact_mod_cast hABge
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hBq.le
  have hr1 : r ≤ 1 := (div_le_one hBq).mpr (by linarith)
  have hrB : r * #B = n - #A := div_mul_cancel₀ _ hBq.ne'
  let w : V → ℚ := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then r else 0)
  have hmass : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hsum : ∑ x, w x = #A + r * #B := by
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm (#B : ℚ) r]
    rw [hsum, hrB]
    linarith
  have hlt := hw_ok r hr0 hr1 hmass
  have hquad : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      2 * r * (∑ x ∈ A, #(B.filter (G.Adj x))) := by
    have hterm (x y : V) :
        (if G.Adj x y then w x * w y else 0) =
        (if G.Adj x y then (if x ∈ A then (1 : ℚ) else 0) * (if y ∈ A then 1 else 0) else 0) +
        (if G.Adj x y then (if x ∈ A then (1 : ℚ) else 0) * (if y ∈ B then r else 0) else 0) +
        (if G.Adj x y then (if x ∈ B then r else 0) * (if y ∈ A then 1 else 0) else 0) +
        (if G.Adj x y then (if x ∈ B then r else 0) * (if y ∈ B then r else 0) else 0) := by
      by_cases h : G.Adj x y
      · simp only [h, if_true, w]; ring
      · simp only [h, if_false, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, weight_rect]
    have hAA : (∑ x ∈ A, #(A.filter (G.Adj x))) = 0 := cross_indep_zero G A hA
    have hBB : (∑ x ∈ B, #(B.filter (G.Adj x))) = 0 := cross_indep_zero G B hB
    have hBA : (∑ x ∈ B, #(A.filter (G.Adj x))) = ∑ x ∈ A, #(B.filter (G.Adj x)) :=
      cross_comm G B A
    rw [hAA, hBB, hBA]
    push_cast
    ring
  rw [hquad] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt hBq
  have hs : 25 * (2 * r * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ)) * #B =
      50 * (((Fintype.card V / 2 : ℕ) : ℚ) - #A) * (∑ x ∈ A, #(B.filter (G.Adj x))) := by
    dsimp [n] at hrB
    linear_combination 50 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * hrB
  rwa [hs] at hmul

private lemma anchor_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V)
    (p : V → Fin 2 ⊕ Fin 2) (i : Fin 2)
    (hxy : G.Adj x y) (ht : G.CliqueFree 3)
    (hproper : ∀ a b, G.Adj a b → p a ≠ p b)
    (hanchor : x = u ∧ y = v ∨ x = v ∧ y = u)
    (havoid : ∀ z, p z = .inr i → ¬G.Adj x z ∧ ¬G.Adj y z)
    (hcut : ∀ z t (w : V → ℚ),
      (∀ a b, a ∉ ({u,v} : Set V) → b ∉ ({u,v} : Set V) → p a = p b →
        (G.Adj z a ↔ G.Adj z b) → (G.Adj t a ↔ G.Adj t b) → w a = w b) →
      (∀ a, 0 ≤ w a ∧ w a ≤ 1) → ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ a, w a →
      (Fintype.card V : ℚ)^2 < 25 * ∑ a, ∑ b, if G.Adj a b then w a*w b else 0)
    (hd : 1 < (G.neighborSet x).ncard)
    (hC : 8 * (Finset.univ.filter (p · = .inr i)).card < 3 * Fintype.card V)
    (hn : 24 ≤ Fintype.card V)
    (hreach : Fintype.card V/2 ≤
      (G.neighborSet x).ncard + (Finset.univ.filter (p · = .inr i)).card) :
    let C := Finset.univ.filter (p · = .inr i)
    Fintype.card V^2 * ((G.neighborSet x).ncard-1) <
      50*(Fintype.card V/2-(C.card+1)) *
        ∑ z ∈ insert y C, (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card := by
  let C := Finset.univ.filter (p · = .inr i)
  let A := insert y C
  let B := (Finset.univ.filter (G.Adj x)).erase y
  have memC (z : V) : z ∈ C ↔ p z = .inr i := by simp [C]
  have memB (z : V) : z ∈ B ↔ z ≠ y ∧ G.Adj x z := by simp [B]
  have hyC : y ∉ C := fun hy => (havoid y ((memC y).mp hy)).1 hxy
  have hAc : A.card = C.card + 1 := Finset.card_insert_of_notMem hyC
  have hBc : B.card = (G.neighborSet x).ncard - 1 := by
    rw [ncard_neighborSet_eq_card_filter]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  have hdAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hz hzB => ?_
    rcases Finset.mem_insert.mp hz with heq | hz
    · exact ((memB z).mp hzB).1 heq
    · exact (havoid z ((memC z).mp hz)).1 ((memB z).mp hzB).2
  have hAi : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hay | haC <;>
      rcases Finset.mem_insert.mp hb with hby | hbC
    · rw [hay, hby] at hab
      exact G.irrefl hab
    · exact (havoid b ((memC b).mp hbC)).2 (hay ▸ hab)
    · exact (havoid a ((memC a).mp haC)).2 (hby ▸ hab.symm)
    · exact hproper a b hab (((memC a).mp haC).trans ((memC b).mp hbC).symm)
  have hBi : ∀ a ∈ B, ∀ b ∈ B, ¬G.Adj a b := by
    intro a ha b hb hab
    exact not_adj_of_cliqueFree_three ht hab ((memB b).mp hb).2.symm ((memB a).mp ha).2.symm
  have hAle : A.card ≤ Fintype.card V/2 := by
    rw [hAc]
    change 8*C.card < 3*Fintype.card V at hC
    omega
  have hAB : Fintype.card V/2 ≤ A.card + B.card := by
    change Fintype.card V/2 ≤ (G.neighborSet x).ncard + C.card at hreach
    omega
  have hpos : 0 < B.card := by omega
  have hfloor := two_set_floor G hAi hBi hpos hAle hAB (by
    intro r hr0 hr1 hmass
    refine hcut x x _ (fun a b ha hb hp hab _ => ?_) (fun a => ?_) hmass
    · have hy (a : V) (ha : a ∉ ({u,v} : Set V)) : a ≠ y := by
        have h : a ≠ u ∧ a ≠ v := by simpa using ha
        rcases hanchor with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact h.2
        · exact h.1
      have haA : a ∈ A ↔ p a = .inr i := by simp [A, hy a ha, memC]
      have hbA : b ∈ A ↔ p b = .inr i := by simp [A, hy b hb, memC]
      have haB := (memB a).trans (and_iff_right (hy a ha))
      have hbB := (memB b).trans (and_iff_right (hy b hb))
      simp only [haA, hbA, haB, hbB, hp, hab]
    · by_cases ha : a ∈ A
      · have hb : a ∉ B := fun hb => Finset.disjoint_left.mp hdAB ha hb
        simp [ha, hb]
      · by_cases hb : a ∈ B <;> simp [ha, hb, hr0, hr1])
  have hsub : ((Fintype.card V/2 : ℕ) : ℚ) - A.card =
      ((Fintype.card V/2-A.card : ℕ) : ℚ) := (Nat.cast_sub hAle).symm
  rw [hsub] at hfloor
  have hnat : Fintype.card V^2 * B.card <
      50*(Fintype.card V/2-A.card)*∑ z ∈ A, (B.filter (G.Adj z)).card := by
    exact_mod_cast hfloor
  rwa [hAc, hBc] at hnat

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro reaches short V _ _ G _ u v p
  dsimp only
  intro hn ht h3 he9 he8 hD hmom hind h5 hpair htriple _ hquad hcub hcomp
    hdeg _ huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hcut
  let C (i : Fin 2) := Finset.univ.filter (p · = .inr i)
  have hCr (i : Fin 2) : 8 * (C i).card < 3 * Fintype.card V := by
    rw [← Set.ncard_coe_finset]
    apply hind
    intro a ha b hb _
    exact fun hab => hproper a b hab
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have havoid (i : Fin 2) (z : V) (hz : p z = .inr i) : ¬G.Adj u z ∧ ¬G.Adj v z := by
    constructor
    · intro h
      have := (hp z).1.mpr h
      rw [hz] at this
      cases this
    · intro h
      have := (hp z).2.mpr h
      rw [hz] at this
      cases this
  have hfloor (x y : V) (i : Fin 2) (hxy : x=u ∧ y=v ∨ x=v ∧ y=u)
      (hreach : Fintype.card V/2 ≤ (G.neighborSet x).ncard + (C i).card) :
      Fintype.card V^2 * ((G.neighborSet x).ncard-1) <
        50*(Fintype.card V/2-((C i).card+1)) *
          ∑ z ∈ insert y (C i), (((Finset.univ.filter (G.Adj x)).erase y).filter (G.Adj z)).card := by
    have hu : 1 < (G.neighborSet u).ncard := by omega
    rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · subst x
      subst y
      exact anchor_floor G u v u v p i huv ht hproper (Or.inl ⟨rfl,rfl⟩)
        (havoid i) hcut hu (hCr i) hn hreach
    · subst x
      subst y
      exact anchor_floor G u v v u p i huv.symm ht hproper (Or.inr ⟨rfl,rfl⟩)
        (fun z hz => (havoid i z hz).symm) hcut (by omega) (hCr i) hn hreach
  have hrem := remainder_bound G u v ht huv hR hpair
  by_cases hs : ∃ i, Fintype.card V/2 ≤ (G.neighborSet u).ncard + (C i).card
  · exact reaches V G u v p hn ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor hs hcut
  · exact short V G u v p hn ht h3 he9 he8 hD hmom hind h5 hpair htriple hquad hcub hcomp
      hdeg huv hord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 hrem hfloor
      (fun i => Nat.lt_of_not_ge fun hi => hs ⟨i, hi⟩) hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
