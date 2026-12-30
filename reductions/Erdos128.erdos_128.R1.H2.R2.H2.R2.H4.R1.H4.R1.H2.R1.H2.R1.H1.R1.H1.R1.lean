import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
Keep the five-cycle as five ordered roots. A vertex has at most two
neighbors on the cycle. At least one vertex has fewer, since otherwise
the two-neighbor profiles give a homomorphism to the cycle.
Split on whether a cycle edge has degree sum less than half the order.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma triangle {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  classical
  exact ht {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

private lemma cycle_adj {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {g : Fin 5 → V} (hedge : ∀ a, G.Adj (g a) (g (a + 1))) (a b : Fin 5) :
    G.Adj (g a) (g b) ↔ a + 1 = b ∨ b + 1 = a := by
  have adj (s t : Fin 5) (h : s + 1 = t ∨ t + 1 = s) : G.Adj (g s) (g t) := by
    rcases h with h | h
    · rw [← h]
      exact hedge s
    · rw [← h]
      exact (hedge t).symm
  refine ⟨?_, adj a b⟩
  intro hab
  by_contra h
  by_cases he : a = b
  · exact G.irrefl (he ▸ hab)
  have common : ∀ a b : Fin 5, a ≠ b → ¬ (a + 1 = b ∨ b + 1 = a) →
      ∃ r, (a + 1 = r ∨ r + 1 = a) ∧ (b + 1 = r ∨ r + 1 = b) := by decide
  obtain ⟨r, har, hbr⟩ := common a b he h
  exact triangle ht hab (adj a r har) (adj b r hbr)

private lemma make_profile {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : G.Coloring (Fin 4)} {j k : Fin 4} {x : V}
    (ht : G.CliqueFree 3)
    (h5 : ¬ ∃ f : V → Fin 5, ∀ a b, G.Adj a b → f a + 1 = f b ∨ f b + 1 = f a)
    {a : {y | y = x ∨ c y = j ∨ c y = k}}
    (w : (G.induce {y | y = x ∨ c y = j ∨ c y = k}).Walk a a)
    (hw : w.IsCycle) (hlen : w.length = 5) :
    ∃ g : Fin 5 → V, (∀ a, g a = x ∨ c (g a) = j ∨ c (g a) = k) ∧
      Function.Injective g ∧ (∀ a b, G.Adj (g a) (g b) ↔ a + 1 = b ∨ b + 1 = a) ∧
      (∀ y, (Finset.univ.filter fun a => G.Adj y (g a)).card ≤ 2) ∧
      (∃ y, (Finset.univ.filter fun a => G.Adj y (g a)).card < 2) ∧
      (∑ a, (G.neighborSet (g a)).ncard) < 2 * Fintype.card V := by
  classical
  let g (r : Fin 5) : V := (w.getVert (r.val + 1)).val
  have hstep (r : Fin 5) : G.Adj (g r) (g (r + 1)) := by
    let K := G.induce {y | y = x ∨ c y = j ∨ c y = k}
    change K.Adj (w.getVert (r.val + 1)) (w.getVert ((r + 1).val + 1))
    by_cases hr : r.val + 1 < 5
    · have hr' : (r + 1).val = r.val + 1 := Nat.mod_eq_of_lt hr
      rw [hr']
      exact w.adj_getVert_succ (by omega)
    · have hr' : r.val + 1 = w.length := by omega
      have hs : (r + 1).val = 0 := by
        change (r.val + 1) % 5 = 0
        rw [hr', hlen]
      rw [hr', w.getVert_length, hs]
      simpa only [Nat.zero_add, SimpleGraph.Walk.getVert_zero] using
        w.adj_getVert_succ (i := 0) (by omega)
  have hadj := cycle_adj ht hstep
  let roots (y : V) := Finset.univ.filter fun r => G.Adj y (g r)
  have his (y : V) : ∀ r ∈ roots y, r + 1 ∉ roots y := by
    intro r hr hs
    exact triangle ht (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2 (hstep r)
  have hbound (y : V) : (roots y).card ≤ 2 :=
    (by decide : ∀ s : Finset (Fin 5), (∀ r ∈ s, r + 1 ∉ s) → s.card ≤ 2) _ (his y)
  have hdouble (y : V) (hy : (roots y).card = 2) :
      ∃ r, G.Adj y (g (r - 1)) ∧ G.Adj y (g (r + 1)) := by
    have rule : ∀ s : Finset (Fin 5), (∀ r ∈ s, r + 1 ∉ s) → s.card = 2 →
        ∃ r : Fin 5, r - 1 ∈ s ∧ r + 1 ∈ s := by decide
    obtain ⟨r, hl, hr⟩ := rule _ (his y) hy
    exact ⟨r, (Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hr).2⟩
  have hdef : ∃ y, (roots y).card < 2 := by
    by_contra! hall
    have hh (y : V) := hdouble y (Nat.le_antisymm (hbound y) (hall y))
    choose f hf using hh
    apply h5
    refine ⟨f, fun y z hyz => ?_⟩
    by_contra h
    have rule : ∀ s t : Fin 5, ¬ (s + 1 = t ∨ t + 1 = s) →
        ∃ r, (r = s - 1 ∨ r = s + 1) ∧ (r = t - 1 ∨ r = t + 1) := by decide
    obtain ⟨r, hys, hzs⟩ := rule _ _ h
    have hy : G.Adj y (g r) := hys.elim (fun hr => hr.symm ▸ (hf y).1)
      (fun hr => hr.symm ▸ (hf y).2)
    have hz : G.Adj z (g r) := hzs.elim (fun hr => hr.symm ▸ (hf z).1)
      (fun hr => hr.symm ▸ (hf z).2)
    exact triangle ht hyz hy hz
  have hid : Function.Injective g := by
    intro r s h
    apply Fin.ext
    have he := hw.getVert_injOn
      (show 1 ≤ r.val + 1 ∧ r.val + 1 ≤ w.length by omega)
      (show 1 ≤ s.val + 1 ∧ s.val + 1 ≤ w.length by omega) (Subtype.ext h)
    omega
  refine ⟨g, fun r => (w.getVert (r.val + 1)).property, hid, hadj,
    hbound, hdef, ?_⟩
  have degree (r : Fin 5) : (G.neighborSet (g r)).ncard =
      ∑ y : V, if G.Adj y (g r) then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def,
      SimpleGraph.neighborFinset_eq_filter]
    simp only [Finset.card_filter, G.adj_comm]
  simp_rw [degree]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (roots y).card := by simp only [roots, Finset.card_filter]
    _ < ∑ _y : V, (2 : ℕ) := by
      obtain ⟨y, hy⟩ := hdef
      exact Finset.sum_lt_sum (fun z _ => hbound z) ⟨y, Finset.mem_univ y, hy⟩
    _ = _ := by simp [Nat.mul_comm]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
  (c : G.Coloring (Fin 4)) (i j k : Fin 4) (x : V) (g : Fin 5 → V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let A := G.Adj
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let C j := (c.colorClass j).ncard
  let B y := (Finset.univ.filter fun a => A y (g a)).card
  G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
  11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, A x y → f x+1 = f y ∨ f y+1 = f x) →
  (∀ x y, ¬A x y → 2*(N x∪N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2)+n^3 →
  3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∃ x, 4*d x < n) →
  (∀ x y, A x y → 125*(d x+d y) < 89*n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
  (let q := E (N u∪N v)
   n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  A s t → 2*(d s+d t) < n →
  (∀ x y, A x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x∪N y))) →
  (∃ x y z, ¬A x y ∧ ¬A x z ∧ ¬A y z ∧ n ≤ 2*(N x∪N y ∪ N z).ncard) →
  (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ A a b ∧ A b p ∧ A p q ∧ A q a) →
  (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
  (∀ x, c x = i → ∀ j ≠ i, ∃ y, A x y ∧ c y = j) →
  8*C i ≤ n →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  (∀ w : V → ℚ, (∀ x, w x∈Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
    c x=i → j≠i → k≠i → j≠k → (∃ a, g a=x) → (∀ a, g a=x ∨ c (g a)=j ∨ c (g a)=k) →
    Function.Injective g → (∀ a b, A (g a) (g b) ↔ a+1=b ∨ b+1=a) →
    (∀ y, B y≤2) → (∃ y, B y<2) → (∑ a, d (g a)) < 2*n →
  (∃ a, 2*(d (g a)+d (g (a+1))) < n ∧ n^2 < 50*E (Set.univ \ (N (g a) ∪ N (g (a+1))))) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
  (c : G.Coloring (Fin 4)) (i j k : Fin 4) (x : V) (g : Fin 5 → V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let A := G.Adj
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let C j := (c.colorClass j).ncard
  let B y := (Finset.univ.filter fun a => A y (g a)).card
  G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
  11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, A x y → f x+1 = f y ∨ f y+1 = f x) →
  (∀ x y, ¬A x y → 2*(N x∪N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2)+n^3 →
  3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∃ x, 4*d x < n) →
  (∀ x y, A x y → 125*(d x+d y) < 89*n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
  (let q := E (N u∪N v)
   n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  A s t → 2*(d s+d t) < n →
  (∀ x y, A x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x∪N y))) →
  (∃ x y z, ¬A x y ∧ ¬A x z ∧ ¬A y z ∧ n ≤ 2*(N x∪N y ∪ N z).ncard) →
  (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ A a b ∧ A b p ∧ A p q ∧ A q a) →
  (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
  (∀ x, c x = i → ∀ j ≠ i, ∃ y, A x y ∧ c y = j) →
  8*C i ≤ n →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  (∀ w : V → ℚ, (∀ x, w x∈Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
    c x=i → j≠i → k≠i → j≠k → (∃ a, g a=x) → (∀ a, g a=x ∨ c (g a)=j ∨ c (g a)=k) →
    Function.Injective g → (∀ a b, A (g a) (g b) ↔ a+1=b ∨ b+1=a) →
    (∀ y, B y≤2) → (∃ y, B y<2) → (∑ a, d (g a)) < 2*n →
  (∀ a, n ≤ 2*(d (g a)+d (g (a+1)))) → 5*n ≤ 4*(∑ a, d (g a)) → False

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G _ u v s t c i
  dsimp only
  intro hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
    huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw hshort
  obtain ⟨x, j, k, hx, hj, hk, hjk, a, w, hwc, hw5⟩ := hshort
  obtain ⟨g, hsupp, hinj, hadj, hbound, hdef, hdegree⟩ := make_profile hTF h5 w hwc hw5
  have hroot : ∃ a, g a = x := by
    by_contra! hnone
    have hcol (a : Fin 5) := (hsupp a).resolve_left (hnone a)
    have hsame : ∀ b : Fin 5 → Bool, ∃ a, b a = b (a+1) := by decide
    obtain ⟨a, he⟩ := hsame (fun a => decide (c (g a) = j))
    apply c.valid ((hadj a (a+1)).mpr (Or.inl rfl))
    rcases hcol a with hja | hka <;> rcases hcol (a+1) with hjb | hkb
    · exact hja.trans hjb.symm
    · simp [hja, hkb, hjk.symm] at he
    · simp [hka, hjb, hjk.symm] at he
    · exact hka.trans hkb.symm
  let d (y : V) := (G.neighborSet y).ncard
  by_cases hl : ∃ a, 2 * (d (g a) + d (g (a + 1))) < Fintype.card V
  · obtain ⟨a, ha'⟩ := hl
    have hed := (hadj a (a+1)).mpr (Or.inl rfl)
    exact h1 V G u v s t c i j k x g hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw hx hj hk hjk hroot hsupp hinj hadj hbound hdef hdegree
      ⟨a, ha', hlightR _ _ hed ha'⟩
  · push Not at hl
    have hshift : (∑ a : Fin 5, d (g (a + 1))) = ∑ a : Fin 5, d (g a) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun a => d (g a))
    have hsum : 5 * Fintype.card V ≤ 4 * (∑ a, d (g a)) := by
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun a _ => hl a)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, hshift] at hh
      omega
    exact h2 V G u v s t c i j k x g hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw hx hj hk hjk hroot hsupp hinj hadj hbound hdef hdegree hl hsum

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
