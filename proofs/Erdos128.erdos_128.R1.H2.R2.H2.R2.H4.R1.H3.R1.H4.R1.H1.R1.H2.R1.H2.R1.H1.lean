import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-! Select the vertices with least degree into the first independent set. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hfail I J hI hJ
  let Z : Set V := {v | G.neighborSet v = ∅}
  let A := I \ Z
  let B := J \ (I ∪ Z)
  change Fintype.card V / 2 ≤ A.ncard + Z.ncard + B.ncard → _
  intro hsize
  let P := A.toFinset
  let Q := B.toFinset
  let R := Z.toFinset
  have hP : (P : Set V) = A := Set.coe_toFinset A
  have hQ : (Q : Set V) = B := Set.coe_toFinset B
  have hR : (R : Set V) = Z := Set.coe_toFinset Z
  have hp : P.card = A.ncard := by rw [← hP, Set.ncard_coe_finset]
  have hq : Q.card = B.ncard := by rw [← hQ, Set.ncard_coe_finset]
  have hr : R.card = Z.ncard := by rw [← hR, Set.ncard_coe_finset]
  have hpMem {v : V} (hv : v ∈ P) : v ∈ I ∧ v ∉ Z := by
    change v ∈ (P : Set V) at hv
    rwa [hP] at hv
  have hqMem {v : V} (hv : v ∈ Q) : v ∈ J ∧ v ∉ I ∪ Z := by
    change v ∈ (Q : Set V) at hv
    rwa [hQ] at hv
  have hrMem {v : V} (hv : v ∈ R) : v ∈ Z := by
    change v ∈ (R : Set V) at hv
    rwa [hR] at hv
  have hPR : Disjoint P R := Finset.disjoint_left.mpr fun _ hu hv => (hpMem hu).2 (hrMem hv)
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun _ hu hv =>
    (hqMem hv).2 (Or.inl (hpMem hu).1)
  have hRQ : Disjoint R Q := Finset.disjoint_left.mpr fun _ hu hv =>
    (hqMem hv).2 (Or.inr (hrMem hu))
  have hPD {u v : V} (hu : u ∈ P) (hv : v ∈ P) : ¬ G.Adj u v :=
    fun hadj => hI (hpMem hu).1 (hpMem hv).1 hadj.ne hadj
  have hQD {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) : ¬ G.Adj u v :=
    fun hadj => hJ (hqMem hu).1 (hqMem hv).1 hadj.ne hadj
  have hRD {u v : V} (hu : u ∈ R) : ¬ G.Adj u v := by
    intro hadj
    have hv : v ∈ G.neighborSet u := hadj
    have hz : G.neighborSet u = ∅ := hrMem hu
    rw [hz] at hv
    exact hv
  let d (v : V) := ∑ u ∈ P, if G.Adj v u then (1 : ℕ) else 0
  have hcount (T U : Finset V) (hT : T ⊆ Q) (hU : U ⊆ R) :
      (G.induce ((P ∪ U ∪ T : Finset V) : Set V)).edgeSet.ncard = ∑ v ∈ T, d v := by
    have hPU : Disjoint P U := hPR.mono_right hU
    have hPT : Disjoint (P ∪ U) T :=
      Finset.disjoint_union_left.mpr ⟨hPQ.mono_right hT, hRQ.mono hU hT⟩
    have h := two_mul_induce_edgeSet_ncard G (P ∪ U ∪ T)
    simp only [Finset.card_filter, Finset.sum_union hPT, Finset.sum_union hPU,
      Finset.sum_add_distrib] at h
    have hPP : (∑ u ∈ P, ∑ v ∈ P, if G.Adj u v then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ hu => Finset.sum_eq_zero fun _ hv => if_neg (hPD hu hv)
    have hUU (W : Finset V) : (∑ u ∈ U, ∑ v ∈ W, if G.Adj u v then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ hu => Finset.sum_eq_zero fun _ _ => if_neg (hRD (hU hu))
    have hWU (W : Finset V) : (∑ u ∈ W, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hv =>
        if_neg (fun hadj => hRD (hU hv) hadj.symm)
    have hTT : (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ hu => Finset.sum_eq_zero fun _ hv => if_neg (hQD (hT hu) (hT hv))
    have hcross : (∑ u ∈ P, ∑ v ∈ T, if G.Adj u v then (1 : ℕ) else 0) = ∑ v ∈ T, d v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [G.adj_comm]
    rw [hcross] at h
    simp only [hPP, hUU, hWU, hTT, zero_add, add_zero, d] at h ⊢
    omega
  let n := Fintype.card V
  let k := n / 2
  have hsmall : P.card + R.card < k := by
    by_contra! h
    have hzero := hcount ∅ R (Finset.empty_subset Q) (Finset.Subset.rfl)
    have hzero' : (G.induce ((P ∪ R : Finset V) : Set V)).edgeSet.ncard = 0 := by
      have heq : (P ∪ R ∪ (∅ : Finset V) : Finset V) = P ∪ R := Finset.union_empty _
      rw [heq] at hzero
      exact hzero
    have hcard := Finset.card_union_of_disjoint hPR
    have hhalf : n ≤ 2 * ((P ∪ R : Finset V) : Set V).ncard + 1 := by
      rw [Set.ncard_coe_finset, hcard]
      dsimp only [k] at h
      omega
    have hbad := hfail _ hhalf
    rw [hzero', mul_zero] at hbad
    exact (Nat.not_lt_zero _) hbad
  let m := k - (P.card + R.card)
  have hm : m ≤ Q.card := by
    rw [← hp, ← hq, ← hr] at hsize
    dsimp only [m, k, n]
    omega
  have average (s : Finset V) (j : ℕ) (hj : j ≤ s.card) :
      ∃ T ⊆ s, T.card = j ∧ s.card * (∑ v ∈ T, d v) ≤ j * ∑ v ∈ s, d v := by
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases heq : j = s.card
      · exact ⟨s, Finset.Subset.rfl, heq.symm, by rw [heq]⟩
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s d hne
      let t := s.erase x
      have ht : t ⊂ s := Finset.erase_ssubset hx
      have hcard : t.card + 1 = s.card := Finset.card_erase_add_one hx
      obtain ⟨T, hT, hTc, hAvg⟩ := ih t ht (by omega)
      have hsum : (∑ v ∈ t, d v) + d x = ∑ v ∈ s, d v :=
        Finset.sum_erase_add s d hx
      have hmaxSum : (∑ v ∈ t, d v) ≤ t.card * d x := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum fun v hv => hmax v (Finset.mem_of_mem_erase hv) :
            (∑ v ∈ t, d v) ≤ ∑ _ ∈ t, d x)
      have hAvgX : (∑ v ∈ T, d v) ≤ j * d x := by
        by_cases h0 : t.card = 0
        · have hj0 : j = 0 := by omega
          have hT0 : T = ∅ := Finset.card_eq_zero.mp (hTc.trans hj0)
          simp [hT0]
        · have hle := Nat.mul_le_mul_left j hmaxSum
          have hchain : t.card * (∑ v ∈ T, d v) ≤ t.card * (j * d x) := by
            calc
              _ ≤ j * (∑ v ∈ t, d v) := hAvg
              _ ≤ j * (t.card * d x) := hle
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_left hchain (by omega)
      refine ⟨T, hT.trans (Finset.erase_subset _ _), hTc, ?_⟩
      rw [← hcard, ← hsum, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      exact Nat.add_le_add hAvg hAvgX
  obtain ⟨T, hT, hTc, hAvg⟩ := average Q m hm
  have hPT : Disjoint (P ∪ R) T :=
    Finset.disjoint_union_left.mpr ⟨hPQ.mono_right hT, hRQ.mono_right hT⟩
  have hTs : ((P ∪ R ∪ T : Finset V) : Set V).ncard = k := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hPT,
      Finset.card_union_of_disjoint hPR, hTc]
    dsimp only [m]
    omega
  have hbad := hfail ((P ∪ R ∪ T : Finset V) : Set V) (by rw [hTs]; dsimp [n, k]; omega)
  rw [hcount T R hT (Finset.Subset.rfl)] at hbad
  have hround : n ^ 2 / 50 + 1 ≤ ∑ v ∈ T, d v := by
    change n ^ 2 < 50 * (∑ v ∈ T, d v) at hbad
    omega
  have htotal := hcount Q ∅ (Finset.Subset.rfl) (Finset.empty_subset R)
  have htotal' : (G.induce (A ∪ B)).edgeSet.ncard = ∑ v ∈ Q, d v := by
    rw [show P ∪ (∅ : Finset V) = P from Finset.union_empty P,
      Finset.coe_union, hP, hQ] at htotal
    exact htotal
  change (n ^ 2 / 50 + 1) * B.ncard ≤ (G.induce (A ∪ B)).edgeSet.ncard *
    (k - (A.ncard + Z.ncard))
  rw [← hp, ← hq, ← hr, htotal', mul_comm (n ^ 2 / 50 + 1), mul_comm _ m]
  exact (Nat.mul_le_mul_left Q.card hround).trans hAvg
