import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
The largest color class and the neighborhood of the color-zero endpoint
together contain more than half the vertices. Start with that color
class and fill to half size from the residual vertex's neighbors first.
If they do not suffice, fill from the remaining endpoint neighbors.
Each case records the resulting weighted edge bound.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private lemma ordered_count {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (∑ x : V, ∑ y : V, if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then (1 : ℚ) else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℚ) := by
  classical
  let F := S.toFinset
  have hF : (F : Set V) = S := Set.coe_toFinset S
  rw [← hF]
  have hrow (x : V) : (∑ y : V, if x ∈ F ∧ (y ∈ F ∧ G.Adj x y) then (1 : ℚ) else 0) =
      if x ∈ F then ((F.filter (G.Adj x)).card : ℚ) else 0 := by
    by_cases hx : x ∈ F
    · simp only [hx, true_and, if_true]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y => y ∈ F ∧ G.Adj x y) = F.filter (G.Adj x) := by
        ext y
        simp
      rw [hf]
      simp
    · simp [hx]
  simp_rw [Finset.mem_coe, hrow]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast (two_mul_induce_edgeSet_ncard G F).symm

private lemma extend_half {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Set V)
    (hd : Disjoint S T) (hT : G.IsIndepSet T)
    (hS : S.ncard ≤ Fintype.card V / 2)
    (hST : Fintype.card V / 2 ≤ S.ncard + T.ncard)
    (hpos : 0 < T.ncard)
    (hwcut : let n := Fintype.card V
      ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) :
    let n := Fintype.card V
    let k := n / 2
    let E U := (G.induce U).edgeSet.ncard
    n^2*T.ncard < 50*((S.ncard+T.ncard-k)*E S + (k-S.ncard)*E (S∪T)) := by
  classical
  dsimp only
  let n := Fintype.card V
  let k := n / 2
  let a := S.ncard
  let b := T.ncard
  let E U := (G.induce U).edgeSet.ncard
  let t : ℚ := ((k-a : ℕ) : ℚ)/b
  have hb : (0 : ℚ) < b := by exact_mod_cast hpos
  have ht₀ : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hb.le
  have ht₁ : t ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast (show k-a ≤ b by omega))
  have htb : t * (b : ℚ) = ((k-a : ℕ) : ℚ) := div_mul_cancel₀ _ hb.ne'
  let w (x : V) : ℚ := if x ∈ S then 1 else if x ∈ T then t else 0
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    split_ifs <;> constructor <;> linarith
  have hmass : (k : ℚ) ≤ ∑ x, w x := by
    have hsplit (x : V) : w x = (if x ∈ S then 1 else 0) + (if x ∈ T then t else 0) := by
      by_cases hx : x ∈ S
      · have hxt := (Set.disjoint_left.mp hd hx : x ∉ T)
        simp [w, hx, hxt]
      · simp [w, hx]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [← Set.toFinset_ofPred, Set.ofPred_mem_eq, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← Set.ncard_eq_toFinset_card' S, ← Set.ncard_eq_toFinset_card' T]
    change (k : ℚ) ≤ a + b*t
    rw [mul_comm (b : ℚ), htb]
    exact_mod_cast (show k ≤ a+(k-a) by omega)
  have hterm (x y : V) :
      (if G.Adj x y then w x*w y else 0) =
        (1-t)*(if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then 1 else 0) +
        t*(if x ∈ S∪T ∧ (y ∈ S∪T ∧ G.Adj x y) then 1 else 0) := by
    by_cases hxy : G.Adj x y
    · have hnot : ¬ (x ∈ T ∧ y ∈ T) := fun h => hT h.1 h.2 hxy.ne hxy
      by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;>
        by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T <;>
        simp_all [w]
    · simp [hxy]
  have hcost : (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0) :=
    hwcut w hbox hmass
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hcost
  rw [ordered_count G S] at hcost
  have hUnion := ordered_count G (S ∪ T)
  simp only [Set.mem_union] at hUnion hcost
  rw [hUnion] at hcost
  have hdiff : (1-t)*(b : ℚ) = ((a+b-k : ℕ) : ℚ) := by
    have hcalc : (a+b-k : ℕ) + (k-a) = b := by omega
    have hcast : ((a+b-k : ℕ) : ℚ) + ((k-a : ℕ) : ℚ) = b := by exact_mod_cast hcalc
    linarith
  have hh := mul_lt_mul_of_pos_right hcost hb
  have heq : 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) =
      50*(((a+b-k : ℕ) : ℚ)*E S + ((k-a : ℕ) : ℚ)*E (S∪T)) := by
    rw [← hdiff, ← htb]
    ring
  change (n : ℚ)^2*b < 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) at hh
  rw [heq] at hh
  exact_mod_cast hh

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let k := n/2
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 0 →
    (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
        k ≤ a 0+d x → n^2*d x < 50*(k-a 0)*E (C 0∪N x) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let k := n/2
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 0 →
    (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
    let b := d u-d x
    k > a 0+d x →
    n^2*b < 50*((a 0+d u-k)*E (C 0∪N x)+(k-a 0-d x)*E (C 0∪N u)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v x n N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hlight htriple hC4 hrem hdeg hwcut hb hR hexpand hx hsub hsmall hcut hmass hcx
  by_contra hnHalf
  let k := n/2
  have hdense (S : Set V) (hS : k ≤ S.ncard) : n^2 < 50*E S := by
    apply lt_of_not_ge
    intro h
    exact hnHalf ⟨S, by omega, h⟩
  have hclass (p : V) (hp : c p = 0) : Disjoint (C 0) (N p) :=
    Set.disjoint_left.mpr fun y hy hyN => hc p y hyN (hp.trans hy.symm)
  have hinde (p : V) : G.IsIndepSet (N p) := by
    intro y hy z hz _ hyz
    exact not_adj_of_cliqueFree_three hTF (show G.Adj p y from hy).symm
      (show G.Adj p z from hz) hyz
  have htot : a 0+a 1+a 2 = n := by
    let Q : Fin 3 → Finset V := fun i => Finset.univ.filter (fun y => c y = i)
    have hQ (i : Fin 3) : a i = (Q i).card := by
      have he : C i = (Q i : Set V) := by ext y; simp [C, Q]
      change (C i).ncard = _
      rw [he, Set.ncard_coe_finset]
    simp only [hQ]
    have hsumQ := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset V) (Finset.univ : Finset (Fin 3)) c
    simpa [Q, Fin.sum_univ_three, n] using hsumQ
  have hleft : a 0 < k := by omega
  have hcover : k ≤ a 0+d u := by omega
  by_cases hk : k ≤ a 0+d x
  · have hpos : 0 < d x := by omega
    have hzero : E (C 0) = 0 := by
      have hG : G.induce (C 0) = ⊥ := by
        ext y z
        simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
        exact fun h => hc y z h (y.property.trans z.property.symm)
      change (G.induce (C 0)).edgeSet.ncard = 0
      simp [hG]
    have h := extend_half G (C 0) (N x) (hclass x hcx) (hinde x) hleft.le hk hpos hwcut
    change n^2*d x < 50*((a 0+d x-k)*E (C 0)+(k-a 0)*E (C 0∪N x)) at h
    rw [hzero, mul_zero, zero_add] at h
    exact h1 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx hdense hk
      (by simpa only [Nat.mul_assoc] using h)
  · let S := C 0∪N x
    let T := N u \ N x
    have hS : S.ncard = a 0+d x := Set.ncard_union_eq (hclass x hcx)
    have hT : T.ncard = d u-d x := Set.ncard_sdiff hsub
    have hdx : d x ≤ d u := Set.ncard_le_ncard hsub
    have hST : S∪T = C 0∪N u := by
      ext y
      constructor
      · rintro ((hy | hy) | hy)
        · exact Or.inl hy
        · exact Or.inr (hsub hy)
        · exact Or.inr hy.1
      · rintro (hy | hy)
        · exact Or.inl (Or.inl hy)
        · by_cases hyx : y ∈ N x
          · exact Or.inl (Or.inr hyx)
          · exact Or.inr ⟨hy, hyx⟩
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun y hy hyT =>
      hy.elim (fun hyC => Set.disjoint_left.mp (hclass u hu) hyC hyT.1) hyT.2
    have h := extend_half G S T hdisj ((hinde u).mono Set.sdiff_subset)
      (by omega) (by omega) (by omega) hwcut
    change n^2*T.ncard < 50*((S.ncard+T.ncard-k)*E S+(k-S.ncard)*E (S∪T)) at h
    rw [hST, hS, hT, show a 0+d x+(d u-d x)-k = a 0+d u-k by omega,
      show k-(a 0+d x) = k-a 0-d x by omega] at h
    exact h2 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx hdense (lt_of_not_ge hk) h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
