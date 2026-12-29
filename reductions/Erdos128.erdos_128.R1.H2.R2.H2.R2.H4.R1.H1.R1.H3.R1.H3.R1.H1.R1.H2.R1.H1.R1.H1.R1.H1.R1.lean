import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Pad the union of the largest color class and a neighborhood to half the
vertex mass. The weighted edge sum uses the degree sum of the union, so
larger unions give a stronger edge lower bound with less padding.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

private lemma padded_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t : ℚ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hmass : (Fintype.card V : ℚ) / 2 ≤ #S + ((Fintype.card V : ℚ) - #S) * t)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    (Fintype.card V : ℚ)^2 <
      50 * (t^2 * (G.edgeSet.ncard : ℚ) + t * (1-t) *
        (∑ x ∈ S, ((G.neighborSet x).ncard : ℚ)) +
        (1-t)^2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) := by
  let w : V → ℚ := fun x => if x ∈ S then 1 else t
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [w, hx, ht, ht1]
  have hsum : ∑ x, w x = (#S : ℚ) + ((Fintype.card V : ℚ) - #S) * t := by
    have hw' (x : V) : w x = t + (if x ∈ S then 1 - t else 0) := by
      by_cases hx : x ∈ S <;> simp [w, hx]
    simp_rw [hw', sum_add_distrib, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_univ]
    ring
  have hhalf : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ Fintype.card V := by
    exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
  have hf := hfloor w hw (by rw [hsum]; linarith)
  let g : V → V → ℚ := fun x y => if G.Adj x y then 1 else 0
  let i : V → V → ℚ := fun x y => if x ∈ S then g x y else 0
  let f : V → V → ℚ := fun x y => if x ∈ S ∧ y ∈ S ∧ G.Adj x y then 1 else 0
  have hexpand (x y : V) :
      (if G.Adj x y then w x * w y else 0) =
        t^2 * g x y + t * (1-t) * i x y + t * (1-t) * i y x + (1-t)^2 * f x y := by
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [w, g, i, f, hxy, hxy.symm, hx, hy] <;> ring
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [g, i, f, hxy, hyx]
  have hrow (x : V) : ∑ y, g x y = ((G.neighborSet x).ncard : ℚ) := by
    simp [g, ncard_neighborSet_eq_card_filter]
  have hsumg : ∑ x, ∑ y, g x y = 2 * (G.edgeSet.ncard : ℚ) := by
    simp_rw [hrow]
    exact_mod_cast (two_mul_edgeSet_ncard G).symm
  have hsumi : ∑ x, ∑ y, i x y = ∑ x ∈ S, ((G.neighborSet x).ncard : ℚ) := by
    have h (x : V) : ∑ y, i x y = if x ∈ S then ((G.neighborSet x).ncard : ℚ) else 0 := by
      by_cases hx : x ∈ S <;> simp [i, hx, hrow]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsumit : ∑ x, ∑ y, i y x = ∑ x ∈ S, ((G.neighborSet x).ncard : ℚ) := by
    rw [sum_comm, hsumi]
  have hsumf : ∑ x, ∑ y, f x y = 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    have h (x : V) : ∑ y, f x y = if x ∈ S then (#(S.filter (G.Adj x)) : ℚ) else 0 := by
      by_cases hx : x ∈ S
      · simp only [f, hx, true_and, if_true, ← mem_filter, ← sum_filter,
          filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      · simp [f, hx]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact_mod_cast (two_mul_induce_edgeSet_ncard G S).symm
  simp_rw [hexpand, sum_add_distrib, ← mul_sum] at hf
  rw [hsumg, hsumi, hsumit, hsumf] at hf
  convert hf using 1; ring

private lemma union_degree_bound {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (m k L : ℚ) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hmin : m/4 ≤ (#A : ℚ)) (hB : (#B : ℚ) ≤ L*m)
    (hAdeg : ∀ x ∈ A, ((G.neighborSet x).ncard : ℚ) ≤ 99*m/200 - #A)
    (hBdeg : ∀ x ∈ B, ((G.neighborSet x).ncard : ℚ) ≤ k*m)
    (hdisj : Disjoint A B) :
    ∑ x ∈ A ∪ B, ((G.neighborSet x).ncard : ℚ) ≤ (49/800 + L*k)*m^2 := by
  have hA : ∑ x ∈ A, ((G.neighborSet x).ncard : ℚ) ≤ (#A : ℚ)*(99*m/200 - #A) := by
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hAdeg)
  have hB' : ∑ x ∈ B, ((G.neighborSet x).ncard : ℚ) ≤ (#B : ℚ)*(k*m) := by
    simpa [nsmul_eq_mul] using (sum_le_sum hBdeg)
  have hB'' := mul_le_mul_of_nonneg_right hB (mul_nonneg hk hm)
  have hA' : (#A : ℚ)*(99*m/200 - #A) ≤ 49/800*m^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hmin)
      (show 0 ≤ (#A : ℚ) - 49*m/200 by linarith)
    nlinarith only [hp]
  rw [sum_union hdisj]
  nlinarith only [hA, hA', hB', hB'']

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)) (z : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  n ≤ 4 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  400 * a 0 < 103 * n →
  (∀ x ∈ C 0, 400 * (a 0 + d x) < 197 * n) →
  z ∈ C 0 → 49 * n < 100 * (a 0 + d z) →
  180 * n^2 < 10000 * (G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard →
  False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)) (z : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  n ≤ 4 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  400 * a 0 < 103 * n →
  (∀ x ∈ C 0, 200 * (a 0 + d x) ≤ 99 * n) →
  z ∈ C 0 → 197 * n ≤ 400 * (a 0 + d z) →
  185 * n^2 < 10000 * (G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard →
  False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi V _ _ G _ u v p c n e N d R r C a b
    hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor
    h32 h21 h10 hmid h2 hquarter ha3 hpair hsmall _hhalf hcap hwitness
  let m : ℚ := n
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hminA : m/4 ≤ (#(C 0) : ℚ) := by
    have hq : m ≤ 4 * (a 0 : ℚ) := by dsimp only [m]; exact_mod_cast hquarter
    change m/4 ≤ (a 0 : ℚ)
    linarith
  have hdega (x : V) (hx : x ∈ C 0) : (d x : ℚ) ≤ 99*m/200 - #(C 0) := by
    have hx' : (200 : ℚ)*((a 0 : ℚ) + d x) ≤ 99*m := by dsimp only [m]; exact_mod_cast hcap x hx
    change (d x : ℚ) ≤ 99*m/200 - (a 0 : ℚ)
    linarith
  have hdegall (x : V) : (d x : ℚ) ≤ (39/125)*m := by
    have hx : (1000 : ℚ)*(d x : ℚ) < 312*m := by dsimp only [m]; exact_mod_cast hdeg x
    linarith
  have he : (e : ℚ) ≤ m^2/8 := by
    have he' : (8 : ℚ)*(e : ℚ) ≤ m^2 := by dsimp only [m]; exact_mod_cast he8
    linarith
  have hdisj (z : V) (hz : z ∈ C 0) : Disjoint (C 0) (univ.filter (G.Adj z)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hzx
    exact c.valid (mem_filter.mp hzx).2 ((mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm)
  have hcard (z : V) (hz : z ∈ C 0) : #(C 0 ∪ univ.filter (G.Adj z)) = a 0 + d z := by
    rw [card_union_of_disjoint (hdisj z hz), ← ncard_neighborSet_eq_card_filter]
  have hbound (z : V) (hz : z ∈ C 0) (L : ℚ) (hL : (d z : ℚ) ≤ L*m) :
      ∑ x ∈ C 0 ∪ univ.filter (G.Adj z), ((N x).ncard : ℚ) ≤
        (49/800 + L*(39/125))*m^2 := by
    apply union_degree_bound G (C 0) _ m (39/125) L hm (by norm_num) hminA _ hdega
      (fun x _ => hdegall x) (hdisj z hz)
    rwa [← ncard_neighborSet_eq_card_filter]
  by_cases hlarge : ∃ z ∈ C 0, 197*n ≤ 400*(a 0 + d z)
  · obtain ⟨z, hz, hsize⟩ := hlarge
    have hs : (197/400 : ℚ)*m ≤ (#(C 0 ∪ univ.filter (G.Adj z)) : ℚ) := by
      have hz' : (197 : ℚ)*m ≤ 400*((a 0 : ℚ) + d z) := by dsimp only [m]; exact_mod_cast hsize
      rw [hcard z hz, Nat.cast_add]
      linarith
    have hmass : m/2 ≤ (#(C 0 ∪ univ.filter (G.Adj z)) : ℚ) +
        (m - #(C 0 ∪ univ.filter (G.Adj z))) * (3/203) := by linarith
    have hd := hbound z hz (49/200) (by linarith [hdega z hz])
    have hpad := padded_edges G (C 0 ∪ univ.filter (G.Adj z)) (3/203)
      (by norm_num) (by norm_num) hmass hfloor
    have hE : (185 : ℚ)*m^2 <
        10000*((G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard : ℚ) := by
      change m^2 < _ at hpad
      nlinarith only [hpad, hd, he, sq_nonneg m]
    exact hhi V G u v p c z hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
      hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor h32 h21 h10 hmid h2
      hquarter ha3 hpair hsmall hcap hz hsize (by dsimp only [m] at hE; exact_mod_cast hE)
  · push Not at hlarge
    obtain ⟨z, hz, hsize, _⟩ := hwitness
    have hs : (49/100 : ℚ)*m ≤ (#(C 0 ∪ univ.filter (G.Adj z)) : ℚ) := by
      have hz' : (49 : ℚ)*m < 100*((a 0 : ℚ) + d z) := by dsimp only [m]; exact_mod_cast hsize
      rw [hcard z hz, Nat.cast_add]
      linarith
    have hmass : m/2 ≤ (#(C 0 ∪ univ.filter (G.Adj z)) : ℚ) +
        (m - #(C 0 ∪ univ.filter (G.Adj z))) * (1/51) := by linarith
    have hz' : (400 : ℚ)*((a 0 : ℚ) + d z) < 197*m := by dsimp only [m]; exact_mod_cast hlarge z hz
    have hd := hbound z hz (97/400) (by linarith)
    have hpad := padded_edges G (C 0 ∪ univ.filter (G.Adj z)) (1/51)
      (by norm_num) (by norm_num) hmass hfloor
    have hE : (180 : ℚ)*m^2 <
        10000*((G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard : ℚ) := by
      change m^2 < _ at hpad
      nlinarith only [hpad, hd, he, sq_nonneg m]
    exact hlo V G u v p c z hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
      hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor h32 h21 h10 hmid h2
      hquarter ha3 hpair hsmall hlarge hz hsize (by dsimp only [m] at hE; exact_mod_cast hE)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
