import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-!
Fix an independent triple and use its largest pair neighborhood union in a
half-set. Count the edges between the two exclusive neighborhoods and bound
the edges to the third neighborhood from both sides.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

private theorem triple_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (x y w : V) (k : ℕ) :
    let n := Fintype.card V
    let N := G.neighborSet
    let C := fun p q => (N p ∩ N q).ncard
    let U := N x ∪ N y
    let u := U.ncard
    let t := n / 2 - u
    let M := min ((N x).ncard - C x y) ((N y).ncard - C x y)
    (∀ p q, p ≠ q → C p q ≤ k) →
    ¬ G.Adj x y → ¬ G.Adj x w → ¬ G.Adj y w →
    2 * u < n → n ≤ 2 * (U ∪ N w).ncard →
    (∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ v, f v →
      (n : ℚ) ^ 2 < 25 * (∑ p, ∑ q, if G.Adj p q then f p * f q else 0)) →
    2 * M ≤ u ∧ n ^ 2 < 50 * k * (M + min u (2 * t)) := by
  classical
  dsimp only
  intro hC hxy hxw hyw hsmall hlarge hHalf
  let n := Fintype.card V
  let X := (G.neighborSet x).toFinset
  let Y := (G.neighborSet y).toFinset
  let W := (G.neighborSet w).toFinset
  let K := X ∪ Y
  let A := X \ Y
  let B := Y \ X
  have hK : K.card = (G.neighborSet x ∪ G.neighborSet y).ncard := by
    simp only [K, X, Y, Set.ncard_eq_toFinset_card', Set.toFinset_union]
  have hA : A.card = (G.neighborSet x).ncard - (G.neighborSet x ∩ G.neighborSet y).ncard := by
    change (X \ Y).card = _
    simp only [card_sdiff, Set.ncard_eq_toFinset_card', Set.toFinset_inter, X, Y, inter_comm]
  have hB : B.card = (G.neighborSet y).ncard - (G.neighborSet x ∩ G.neighborSet y).ncard := by
    change (Y \ X).card = _
    simp only [card_sdiff, Set.ncard_eq_toFinset_card', Set.toFinset_inter, X, Y]
  rw [← hA, ← hB, ← hK]
  have hAXB : Disjoint A B := by
    exact disjoint_left.mpr (fun v ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  have hABK : A ∪ B ⊆ K := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact mem_union_left _ (mem_sdiff.mp hv).1
    · exact mem_union_right _ (mem_sdiff.mp hv).1
  have hcardAB := card_le_card hABK
  rw [card_union_of_disjoint hAXB] at hcardAB
  refine ⟨by have := min_le_left A.card B.card; have := min_le_right A.card B.card; omega, ?_⟩
  have hlarge' : n ≤ 2 * (K ∪ W).card := by
    change n ≤ 2 * ((X ∪ Y) ∪ W).card
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_union] using hlarge
  have hsmall' : K.card ≤ n / 2 := by omega
  have hWdiff : (W \ K).card + K.card = (K ∪ W).card := by
    have hd : Disjoint K (W \ K) :=
      disjoint_left.mpr (fun v hv hs => (mem_sdiff.mp hs).2 hv)
    rw [add_comm, ← card_union_of_disjoint hd]
    congr 1
    ext p
    simp
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := W \ K)
    (n := n / 2 - K.card) (by omega)
  have hKT : Disjoint K T :=
    disjoint_left.mpr (fun v hv hvt => (mem_sdiff.mp (hT hvt)).2 hv)
  let S := K ∪ T
  have hS : S.card = n / 2 := by
    rw [card_union_of_disjoint hKT, ht, Nat.add_sub_of_le hsmall']
  let Q : Finset V → Finset V → ℕ :=
    fun P R => ∑ p ∈ P, ∑ q ∈ R, if G.Adj p q then 1 else 0
  have comm (P R : Finset V) : Q P R = Q R P := by
    dsimp [Q]
    rw [sum_comm]
    simp only [G.adj_comm]
  have add_left {P R L : Finset V} (h : Disjoint P R) :
      Q (P ∪ R) L = Q P L + Q R L := by
    exact sum_union h
  have split {P R : Finset V} (h : Disjoint P R) :
      Q (P ∪ R) (P ∪ R) = Q P P + 2 * Q P R + Q R R := by
    rw [add_left h, comm P (P ∪ R), comm R (P ∪ R),
      add_left h, add_left h, comm R P]
    omega
  have inX {p : V} : p ∈ X ↔ G.Adj x p := Set.mem_toFinset
  have inY {p : V} : p ∈ Y ↔ G.Adj y p := Set.mem_toFinset
  have inW {p : V} : p ∈ W ↔ G.Adj w p := Set.mem_toFinset
  have noAdj {r p q : V} (hp : G.Adj r p) (hq : G.Adj r q) : ¬ G.Adj p q :=
    not_adj_of_cliqueFree_three hTF hp.symm hq
  have row {P : Finset V} {p r : V} (hp : p ≠ r)
      (hs : ∀ q ∈ P, G.Adj r q) : (∑ q ∈ P, if G.Adj p q then 1 else 0) ≤ k := by
    calc
      _ = (P.filter (G.Adj p)).card := by rw [card_filter]
      _ ≤ ((G.neighborSet p ∩ G.neighborSet r).toFinset).card := by
        apply card_le_card
        intro q hq
        have hq' := mem_filter.mp hq
        exact Set.mem_toFinset.mpr ⟨hq'.2, hs q hq'.1⟩
      _ ≤ k := by simpa only [Set.ncard_eq_toFinset_card'] using hC p r hp
  have zero {P : Finset V} {r : V} (hs : ∀ p ∈ P, G.Adj r p) : Q P P = 0 := by
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    exact if_neg (noAdj (hs p hp) (hs q hq))
  have hXB : Disjoint X B := by
    exact disjoint_left.mpr (fun p hp hb => (mem_sdiff.mp hb).2 hp)
  have hKXB : K = X ∪ B := by
    change X ∪ Y = X ∪ (Y \ X)
    ext p
    simp
  have hXBA : Q X B = Q A B := by
    have hs : X = A ∪ (X ∩ Y) := by
      ext p
      simp [A]
      tauto
    conv_lhs => rw [hs]
    rw [add_left (disjoint_left.mpr (fun p ha hi => (mem_sdiff.mp ha).2 (mem_inter.mp hi).2))]
    have hz : Q (X ∩ Y) B = 0 := by
      apply sum_eq_zero
      intro p hp
      apply sum_eq_zero
      intro q hq
      exact if_neg (noAdj (inY.mp (mem_inter.mp hp).2) (inY.mp (mem_sdiff.mp hq).1))
    rw [hz, add_zero]
  have hKK : Q K K = 2 * Q A B := by
    rw [hKXB, split hXB, hXBA, zero (fun p hp => inX.mp hp),
      zero (fun p h => inY.mp (mem_sdiff.mp h).1), zero_add, add_zero]
  have hAB : Q A B ≤ k * min A.card B.card := by
    have forward (P R : Finset V) (r : V) (hP : ∀ p ∈ P, p ≠ r)
        (hR : ∀ q ∈ R, G.Adj r q) : Q P R ≤ k * P.card := by
      simpa [mul_comm] using
        (calc Q P R ≤ ∑ _p ∈ P, k := sum_le_sum (fun p hp => row (hP p hp) hR)
              _ = k * P.card := by simp [mul_comm])
    have h1 := forward A B y
      (fun p hp he => hxy (he ▸ inX.mp (mem_sdiff.mp hp).1))
      (fun q hq => inY.mp (mem_sdiff.mp hq).1)
    have h2 := forward B A x
      (fun p hp he => hxy (he ▸ (inY.mp (mem_sdiff.mp hp).1).symm))
      (fun q hq => inX.mp (mem_sdiff.mp hq).1)
    rw [comm B A] at h2
    rcases le_total A.card B.card with h | h
    · simpa [min_eq_left h] using h1
    · simpa [min_eq_right h] using h2
  have hTW {p : V} (hp : p ∈ T) : G.Adj w p := inW.mp (mem_sdiff.mp (hT hp)).1
  have hKT1 : Q K T ≤ k * K.card := by
    calc
      _ ≤ ∑ _p ∈ K, k := by
        apply sum_le_sum
        intro p hp
        apply row _ (fun q hq => hTW hq)
        intro he
        rcases mem_union.mp hp with hp | hp
        · exact hxw (he ▸ inX.mp hp)
        · exact hyw (he ▸ inY.mp hp)
      _ = _ := by simp [mul_comm]
  have hKT2 : Q K T ≤ k * (2 * T.card) := by
    rw [comm K T, hKXB]
    calc
      _ ≤ ∑ _p ∈ T, 2 * k := by
        apply sum_le_sum
        intro p hp
        have hpw := hTW hp
        have hpx : p ≠ x := fun he => hxw (he ▸ hpw.symm)
        have hpy : p ≠ y := fun he => hyw (he ▸ hpw.symm)
        have h1 := row (P := X) hpx (fun q hq => inX.mp hq)
        have h2 := row (P := B) hpy (fun q hq => inY.mp (mem_sdiff.mp hq).1)
        rw [sum_union hXB]
        omega
      _ = _ := by simp; ring
  have hcut : Q S S ≤ 2 * k * (min A.card B.card + min K.card (2 * T.card)) := by
    rw [split hKT, hKK, zero (fun p hp => hTW hp), add_zero]
    have hKT' : Q K T ≤ k * min K.card (2 * T.card) := by
      rcases le_total K.card (2 * T.card) with h | h
      · simpa [min_eq_left h] using hKT1
      · simpa [min_eq_right h] using hKT2
    calc
      _ ≤ 2 * (k * min A.card B.card) + 2 * (k * min K.card (2 * T.card)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hAB) (Nat.mul_le_mul_left 2 hKT')
      _ = _ := by ring
  let f : V → ℚ := fun p => if p ∈ S then 1 else 0
  have hf (p : V) : 0 ≤ f p ∧ f p ≤ 1 := by dsimp [f]; split <;> norm_num
  have hmass : (∑ p, f p) = (S.card : ℚ) := by
    simp [f]
  have hq : (∑ p, ∑ q, if G.Adj p q then f p * f q else 0) = (Q S S : ℚ) := by
    have hfilter : univ.filter (fun p => p ∈ S) = S := by ext p; simp
    have hrow (p : V) : (∑ q, if G.Adj p q then f p * f q else 0) =
        if p ∈ S then ∑ q ∈ S, (if G.Adj p q then (1 : ℚ) else 0) else 0 := by
      by_cases hp : p ∈ S
      · rw [if_pos hp, ← hfilter, sum_filter]
        apply sum_congr rfl
        intro q _
        by_cases hq : q ∈ S <;> by_cases ha : G.Adj p q <;> simp [f, hp, hq, ha]
      · simp [f, hp]
    simp_rw [hrow]
    rw [← sum_filter, hfilter]
    simp only [Q, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hh := hHalf f hf (by rw [hmass, hS])
  rw [hq] at hh
  have hh' : n ^ 2 < 25 * Q S S := by exact_mod_cast hh
  rw [← ht]
  calc
    _ < 25 * Q S S := hh'
    _ ≤ 25 * (2 * k * (min A.card B.card + min K.card (2 * T.card))) :=
      Nat.mul_le_mul_left 25 hcut
    _ = _ := by ring

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (a b c z x y w : V),
  let n := Fintype.card V
  let N := G.neighborSet
  let d := fun v => (N v).ncard
  let C := fun x y => (N x ∩ N y).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let e := G.edgeSet.ncard
  let U := fun x y => N x ∪ N y
  let R := fun x y => Set.univ \ U x y
  let u := (U x y).ncard
  let t := n/2 - u
  let M := min (d x - C x y) (d y - C x y)
  let D := ∑ v, d v^2
  G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 4 →
  934*n^2 < 10000*e → 8*e ≤ n^2 →
  2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n ∧
  2*n*(n - I.ncard)^2 < 25*(n - 2*I.ncard)*e) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
  (∀ x y, ¬ G.Adj x y → 2*(U x y).ncard < n) →
  x ≠ y → x ≠ w → y ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → ¬ G.Adj y w →
  n ≤ 2*(U x y ∪ N w).ncard →
  (U y w).ncard ≤ u → (U w x).ncard ≤ u →
  10*n*e < 6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ v, d v^3) →
  (∀ v, 4*E (Set.univ \ N v) < (n - 1 - d v)*(n - 2*d v)) →
  (∀ v, 16*d v < 5*n) → (∃ v, 4*d v ≤ n) →
  (∀ x y, G.Adj x y → 2*(d x+d y) ≤ n) →
  (∀ S : Set V, n ≤ 2*S.ncard → 2*S.ncard^2 < 25*E S) →
  (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
  (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41*n < 250*d u ∧ 4*e ≤ n*(d u+d v) ∧
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 625*(R u v).ncard < 392*n ∧
  1000*E (R u v) < 47*n^2 ∧ 3*n^2 < 400*E (U u v) ∧ 250*E (U u v) < 11*n^2) →
  (∀ x y, x ≠ y → C x y ≤ C a c) →
  (a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
  Disjoint (U a c) (U b z) ∧ 2*(R a c).ncard^2 < 25*E (R a c) ∧
  2*(R b z).ncard^2 < 25*E (R b z)) →
  n < 25*C a c → 10*C a c < n → 5*u ≤ 2*n →
  n^2 < 50*C a c*(M+min u (2*t)) →
  (∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ v, f v →
  (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f x*f y else 0)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (a b c z x y w : V),
  let n := Fintype.card V
  let N := G.neighborSet
  let d := fun v => (N v).ncard
  let C := fun x y => (N x ∩ N y).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let e := G.edgeSet.ncard
  let U := fun x y => N x ∪ N y
  let R := fun x y => Set.univ \ U x y
  let u := (U x y).ncard
  let t := n/2 - u
  let M := min (d x - C x y) (d y - C x y)
  let D := ∑ v, d v^2
  G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 4 →
  934*n^2 < 10000*e → 8*e ≤ n^2 →
  2*D ≤ n*e → 11240*D+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n ∧
  2*n*(n - I.ncard)^2 < 25*(n - 2*I.ncard)*e) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
  (∀ x y, ¬ G.Adj x y → 2*(U x y).ncard < n) →
  x ≠ y → x ≠ w → y ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → ¬ G.Adj y w →
  n ≤ 2*(U x y ∪ N w).ncard →
  (U y w).ncard ≤ u → (U w x).ncard ≤ u →
  10*n*e < 6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ v, d v^3) →
  (∀ v, 4*E (Set.univ \ N v) < (n - 1 - d v)*(n - 2*d v)) →
  (∀ v, 16*d v < 5*n) → (∃ v, 4*d v ≤ n) →
  (∀ x y, G.Adj x y → 2*(d x+d y) ≤ n) →
  (∀ S : Set V, n ≤ 2*S.ncard → 2*S.ncard^2 < 25*E S) →
  (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
  (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41*n < 250*d u ∧ 4*e ≤ n*(d u+d v) ∧
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 625*(R u v).ncard < 392*n ∧
  1000*E (R u v) < 47*n^2 ∧ 3*n^2 < 400*E (U u v) ∧ 250*E (U u v) < 11*n^2) →
  (∀ x y, x ≠ y → C x y ≤ C a c) →
  (a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
  Disjoint (U a c) (U b z) ∧ 2*(R a c).ncard^2 < 25*E (R a c) ∧
  2*(R b z).ncard^2 < 25*E (R b z)) →
  n < 20*C a c → 10*C a c < n → 2*n < 5*u →
  n^2 < 50*C a c*(M+min u (2*t)) →
  (∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ v, f v →
  (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f x*f y else 0)) → False


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 V _ G _ a b c z
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCodegree hC4 hLow hHalf
  let n := Fintype.card V
  let N := G.neighborSet
  let C := fun p q => (N p ∩ N q).ncard
  let U := fun p q => N p ∪ N q
  have htwo : 1 < C a c := by
    apply (Set.one_lt_ncard_iff (s := N a ∩ N c)).mpr
    exact ⟨b, z, ⟨hC4.2.2.1, hC4.2.2.2.1.symm⟩,
      ⟨hC4.2.2.2.2.2.1.symm, hC4.2.2.2.2.1⟩, hC4.2.1⟩
  change 10 * C a c < n at hLow
  have hn' : 21 ≤ n := by omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hnPQ, hnPR, hnQR, hcover⟩ := hTriple
  have cover_rot (i j l : V) (h : n ≤ 2 * (U i j ∪ N l).ncard) :
      n ≤ 2 * (U j l ∪ N i).ncard := by
    simpa [U, Set.union_comm, Set.union_left_comm, Set.union_assoc] using h
  obtain ⟨x, y, w, hxy, hxw, hyw, hnXY, hnXW, hnYW, hcov, hywle, hwxle⟩ :
      ∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ ¬ G.Adj x y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧
        n ≤ 2 * (U x y ∪ N w).ncard ∧ (U y w).ncard ≤ (U x y).ncard ∧
          (U w x).ncard ≤ (U x y).ncard := by
    have hcov' := cover_rot p q r hcover
    have hcov'' := cover_rot q r p hcov'
    have flip {i j : V} (h : ¬ G.Adj i j) : ¬ G.Adj j i := fun hh => h hh.symm
    rcases le_total (U q r).ncard (U p q).ncard with h | h
    · rcases le_total (U r p).ncard (U p q).ncard with hh | hh
      · exact ⟨p, q, r, hpq, hpr, hqr, hnPQ, hnPR, hnQR, hcover, h, hh⟩
      · exact ⟨r, p, q, hpr.symm, hqr.symm, hpq, flip hnPR, flip hnQR, hnPQ,
          hcov'', hh, h.trans hh⟩
    · rcases le_total (U r p).ncard (U q r).ncard with hh | hh
      · exact ⟨q, r, p, hqr, hpq.symm, hpr.symm, hnQR, flip hnPQ, flip hnPR,
          hcov', hh, h⟩
      · exact ⟨r, p, q, hpr.symm, hqr.symm, hpq, flip hnPR, flip hnQR, hnPQ,
          hcov'', h.trans hh, hh⟩
  let u := (U x y).ncard
  let t := n / 2 - u
  let M := min ((N x).ncard - C x y) ((N y).ncard - C x y)
  let l := M + min u (2 * t)
  have hsmall : 2 * u < n := hUnion x y hnXY
  have hcut : 2 * M ≤ u ∧ n ^ 2 < 50 * C a c * l :=
    triple_cut G hTF x y w (C a c) hCodegree hnXY hnXW hnYW hsmall hcov hHalf
  have hu : u ≤ n / 2 := by omega
  have hleft : l ≤ M + u := Nat.add_le_add_left (min_le_left _ _) _
  have hright : l ≤ M + 2 * t := Nat.add_le_add_left (min_le_right _ _) _
  have hN (f : ℕ) (hb : 50 * l ≤ f * n) : n < f * C a c := by
    have hm := Nat.mul_le_mul_left (C a c) hb
    have hc := hcut.2
    have ha : n ^ 2 < (f * C a c) * n := by nlinarith only [hm, hc]
    exact Nat.lt_of_mul_lt_mul_right (by simpa [pow_two] using ha)
  by_cases hs : 5 * u ≤ 2 * n
  · have ht : t = n / 2 - u := rfl
    have hM := hcut.1
    have h25 : n < 25 * C a c := hN 25 (by omega)
    exact h1 V G a b c z x y w hTF hn' hNot4 heLow heHigh hMoment hMomentSharp
      hIndep hNotC5 hUnion hxy hxw hyw hnXY hnXW hnYW hcov hywle hwxle hWalk hCubic
      hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCodegree hC4 h25 hLow hs
      hcut.2 hHalf
  · have ht : t = n / 2 - u := rfl
    have hM := hcut.1
    have h20 : n < 20 * C a c := hN 20 (by omega)
    exact h2 V G a b c z x y w hTF hn' hNot4 heLow heHigh hMoment hMomentSharp
      hIndep hNotC5 hUnion hxy hxw hyw hnXY hnXW hnYW hcov hywle hwxle hWalk hCubic
      hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCodegree hC4 h20 hLow
      (Nat.lt_of_not_ge hs) hcut.2 hHalf

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
