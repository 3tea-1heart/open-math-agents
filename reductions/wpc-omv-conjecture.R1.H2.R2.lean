import OMAReductions.R_wpc_omv_conjecture_R1

-- Reduction wpc-omv-conjecture.R1.H2.R2 of step wpc-omv-conjecture.R1.H2
-- Credit: @MonMothma1ABY

/-!
A one-query distributional criterion for the online lower bound.

H1 concerns one machine phase and accounts for persistent storage.
H2 concerns a single deterministic query from an advice state with that
storage bound. It has no online recursion or success probability over tapes.

Write B for the allowed integer budget and D = B+1. Each still-correct
tape has potential b+D, where b is its remaining budget. Either the average
cost is at least 2D/n or the tape fails on at least 2/n of the labels.
In both cases its expected potential drops by at least 2D/n. Summing
before selecting a label makes the adversary independent of the actual
tape. After n rounds the initial bound B+D < 2D gives strict failure of
the two-thirds success threshold, with no rounding losses.
-/

open OMA.S_wpc_omv_conjecture Finset
open scoped Classical

namespace OMA.R_wpc_omv_conjecture_R1_H2_R2

/-- A single phase can add at most one used memory address per charged step.
    The set U is an upper bound on the support, so repeated stores cost no extra space. -/
def H1 : Prop :=
  ∀ (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (v : Option (Fin n → Bool)) (r : ℕ → Bool) (b : ℕ) (s : State a.numRegs) (U : Finset ℕ),
    (∀ i, s.reg i < 2^w) → (∀ x, s.mem x < 2^w) → (∀ x ∉ U, s.mem x = 0) →
    let z := runPhase a w n M v r b s
    z.2 ≤ b ∧ (∀ i, z.1.reg i < 2^w) ∧ (∀ x, z.1.mem x < 2^w) ∧
      ∃ V : Finset ℕ, V.card + z.2 ≤ U.card + b ∧ ∀ x ∉ V, z.1.mem x = 0

/-- A deterministic single query with a bounded advice state.
    Repeated labels allow any rational distribution on queries. A fixed stream
    supplies no fresh randomness. A predictor with error below 2/n must
    spend at least 2(B+1)/n steps on average, including its incorrect runs. -/
def H2 : Prop :=
  ∀ (k : ℕ) (a : OnlineWordRAM) (N : ℕ),
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
    ∃ (M : Matrix (Fin n) (Fin n) Bool) (m : ℕ) (v : Fin m → Fin n → Bool), 0 < m ∧
    let B := ⌊(n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))⌋₊
    let w := a.wordMult * (Nat.log2 n + 1)
    ∀ (s : State a.numRegs) (b : ℕ) (r : ℕ → Bool),
      (∀ i, s.reg i < 2^w) → (∀ x, s.mem x < 2^w) →
      (∃ U : Finset ℕ, U.card + b ≤ B ∧ ∀ x ∉ U, s.mem x = 0) →
      let z := fun j => runPhase a w n M (some (v j)) r b
        { s with pc := a.roundEntry, halted := false }
      let ok := fun j => (z j).1.halted &&
        decide ((fun i : Fin n => (z j).1.outBuf i.val) = boolMatVec M (v j))
      n * (univ.filter fun j => ¬ ok j = true).card < 2 * m →
        2 * (B+1) * m ≤ n * ∑ j, (b - (z j).2)


theorem charge {m n b D : ℕ} (ok : Fin m → Bool) (rem : Fin m → ℕ)
    (hb : ∀ j, rem j ≤ b)
    (hard : n * (univ.filter fun j => ¬ ok j = true).card < 2 * m →
      2 * D * m ≤ n * ∑ j, (b - rem j)) :
    n * (∑ j, if ok j = true then rem j + D else 0) + 2 * D * m ≤
      m * (n * (b + D)) := by
  by_cases h : n * (univ.filter fun j => ¬ ok j = true).card < 2 * m
  · have he : (∑ j, if ok j = true then rem j + D else 0) +
        (∑ j, (b - rem j)) ≤ m * (b + D) := by
      rw [← sum_add_distrib]
      simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
        (sum_le_card_nsmul univ (fun j => (if ok j = true then rem j + D else 0) +
          (b - rem j)) (b+D) (by intro j _; have := hb j; split <;> omega))
    exact le_trans (Nat.add_le_add_left (hard h) _) (by
      simpa only [Nat.mul_add, Nat.mul_left_comm n m] using Nat.mul_le_mul_left n he)
  · have he : (∑ j, if ok j = true then rem j + D else 0) +
        (univ.filter fun j => ¬ ok j = true).card * D ≤ m * (b + D) := by
      have eq : (univ.filter fun j => ¬ ok j = true).card * D =
          ∑ j, if ¬ ok j = true then D else 0 := by
        rw [← sum_filter, sum_const, smul_eq_mul]
      rw [eq, ← sum_add_distrib]
      simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
        (sum_le_card_nsmul univ (fun j => (if ok j = true then rem j + D else 0) +
          (if ¬ ok j = true then D else 0)) (b+D)
          (by intro j _; have := hb j; by_cases hj : ok j = true <;> simp [hj]; omega))
    have hf := Nat.mul_le_mul_right D (le_of_not_gt h)
    rw [Nat.mul_assoc n, show 2*m*D = 2*D*m by ring] at hf
    exact le_trans (Nat.add_le_add_left hf _) (by
      simpa only [Nat.mul_add, Nat.mul_left_comm n m] using Nat.mul_le_mul_left n he)


/-- Choose the same query for all surviving tapes, by interchanging two finite sums. -/
private theorem shared_query {α : Type} {m n D : ℕ} (hm : 0 < m)
    (s : Finset α) (ok : α → Fin m → Bool) (rem : α → Fin m → ℕ) (b : α → ℕ)
    (h : ∀ i ∈ s, n * (∑ j, if ok i j = true then rem i j + D else 0) +
      2 * D * m ≤ m * (n * (b i + D))) :
    ∃ j : Fin m, n * (∑ i ∈ s with ok i j = true, (rem i j + D)) +
      2 * D * s.card ≤ n * ∑ i ∈ s, (b i + D) := by
  have aux : (∑ j, (n * (∑ i ∈ s with ok i j = true, (rem i j + D)) +
      2 * D * s.card)) ≤ ∑ _j : Fin m, (n * ∑ i ∈ s, (b i + D)) := by
    have hs := sum_le_sum h
    simp only [sum_filter]
    rw [sum_add_distrib, ← mul_sum, sum_const, ← mul_sum, ← mul_sum, sum_comm] at hs
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const]
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hs ⊢
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hs
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le (univ_nonempty_iff.mpr ⟨⟨0,hm⟩⟩) aux
  exact ⟨j,hj⟩


/-- Against a common continuation of length l, each surviving tape carries
    weight b + D. A failed tape is removed permanently. The continuation is
    chosen without knowing which tape is the real one. -/
private theorem continuation (hmem : H1) (a : OnlineWordRAM) {w n m B : ℕ}
    (M : Matrix (Fin n) (Fin n) Bool) (v : Fin m → Fin n → Bool) (hm : 0 < m)
    (hard : ∀ (t : State a.numRegs) (b : ℕ) (r : ℕ → Bool),
      (∀ i, t.reg i < 2^w) → (∀ x, t.mem x < 2^w) →
      (∃ U : Finset ℕ, U.card + b ≤ B ∧ ∀ x ∉ U, t.mem x = 0) →
      let z := fun j => runPhase a w n M (some (v j)) r b
        { t with pc := a.roundEntry, halted := false }
      let ok := fun j => (z j).1.halted &&
        decide ((fun i : Fin n => (z j).1.outBuf i.val) = boolMatVec M (v j))
      n * (univ.filter fun j => ¬ ok j = true).card < 2 * m →
        2 * (B+1) * m ≤ n * ∑ j, (b - (z j).2))
    {α : Type} (r : α → ℕ → Bool) (l : ℕ) (hl : l ≤ n)
    (s : Finset α) (t : α → State a.numRegs) (b : α → ℕ)
    (safe : ∀ i ∈ s, (∀ j, (t i).reg j < 2^w) ∧ (∀ x, (t i).mem x < 2^w) ∧
      ∃ U : Finset ℕ, U.card + b i ≤ B ∧ ∀ x ∉ U, (t i).mem x = 0)
    (prefixV : Fin n → Fin n → Bool) :
    ∃ vs : Fin n → Fin n → Bool, (∀ i : Fin n, i.val < n-l → vs i = prefixV i) ∧
      (n+2*l) * (B+1) *
        (s.filter fun i => runRounds a w n M vs (r i) l hl (t i) (b i) = true).card ≤
      n * ∑ i ∈ s, (b i + (B+1)) := by
  induction l generalizing s t b prefixV with
  | zero =>
    refine ⟨prefixV, fun _ _ => rfl, ?_⟩
    simp only [runRounds, filter_true, mul_zero, add_zero]
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => Nat.le_add_left _ _
  | succ l ih =>
    let z := fun i j => runPhase a w n M (some (v j)) (r i) (b i)
      { (t i) with pc := a.roundEntry, halted := false }
    let ok := fun i j => (z i j).1.halted &&
      decide ((fun u : Fin n => (z i j).1.outBuf u.val) = boolMatVec M (v j))
    have nextSafe (i) (hi : i ∈ s) (j) :
        (z i j).2 ≤ b i ∧ (∀ u, (z i j).1.reg u < 2^w) ∧
        (∀ x, (z i j).1.mem x < 2^w) ∧
        ∃ V : Finset ℕ, V.card + (z i j).2 ≤ B ∧ ∀ x ∉ V, (z i j).1.mem x = 0 := by
      obtain ⟨hr,hv,U,hU,hu⟩ := safe i hi
      obtain ⟨hb,hreg,hmem',V,hV,hv'⟩ := hmem a w n M (some (v j)) (r i) (b i)
        { (t i) with pc := a.roundEntry, halted := false } U hr hv hu
      exact ⟨hb,hreg,hmem',V,hV.trans hU,hv'⟩
    obtain ⟨j,hj⟩ := shared_query (n := n) (D := B+1) hm s ok
      (fun i u => (z i u).2) b (by
        intro i hi
        obtain ⟨hr,hv,hu⟩ := safe i hi
        exact charge (ok i) (fun u => (z i u).2) (fun u => (nextSafe i hi u).1)
          (hard (t i) (b i) (r i) hr hv hu))
    let s' := s.filter fun i => ok i j = true
    let d : Fin n := ⟨n-(l+1),by omega⟩
    obtain ⟨vs, hvs, hv⟩ := ih (by omega) s' (fun i => (z i j).1)
      (fun i => (z i j).2) (fun i hi => (nextSafe i (mem_filter.mp hi).1 j).2)
      (fun i => if i.val < n-(l+1) then prefixV i else v j)
    have hw : vs d = v j := by
      have hd : d.val = n-(l+1) := rfl
      rw [hvs d (by omega), if_neg (by omega)]
    refine ⟨vs, fun i hi => (hvs i (by omega)).trans (if_pos hi), ?_⟩
    let good := s'.filter fun i =>
      runRounds a w n M vs (r i) l (by omega) (z i j).1 (z i j).2 = true
    have eq : (s.filter fun i =>
        runRounds a w n M vs (r i) (l+1) hl (t i) (b i) = true) = good := by
      ext i
      simp only [mem_filter, runRounds, Bool.and_eq_true]
      dsimp only [d] at hw
      simp only [hw, good, s', mem_filter, ok, z, Bool.and_eq_true, and_assoc]
    rw [eq]
    have small : good.card ≤ s.card :=
      card_le_card ((filter_subset _ s').trans (filter_subset _ s))
    calc
      _ = (n+2*l) * (B+1) * good.card + 2*(B+1)*good.card := by ring
      _ ≤ _ := le_trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ small)) hj


theorem main : H1 → H2 → OMA.R_wpc_omv_conjecture_R1.H2 := by
  intro hmem hquery k
  rintro ⟨a,T,N,hT,hsol⟩
  obtain ⟨n,hn,hn',M,m,v,hm,hard⟩ := hquery k a N
  let B := ⌊(n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))⌋₊
  let w := a.wordMult * (Nat.log2 n + 1)
  have ht : T n ≤ B := Nat.le_floor (hT n hn)
  let r := fun (u : Fin (T n) → Bool) (x : ℕ) => if hx : x < T n then u ⟨x,hx⟩ else false
  let p := fun u => runPhase a w n M none (r u) (T n) (initState a w n)
  let s := univ.filter fun u => (p u).1.halted = true
  have hpre (u : Fin (T n) → Bool) :
      (p u).2 ≤ B ∧ (∀ i, (p u).1.reg i < 2^w) ∧ (∀ x, (p u).1.mem x < 2^w) ∧
      ∃ U : Finset ℕ, U.card + (p u).2 ≤ B ∧ ∀ x ∉ U, (p u).1.mem x = 0 := by
    have hp : 0 < 2^w := by positivity
    have hr : ∀ i, (initState a w n).reg i < 2^w := by
      intro i
      simp only [initState, Function.update_apply]
      split
      · exact Nat.mod_lt _ hp
      · exact hp
    obtain ⟨hb,hreg,hv,U,hU,hu⟩ := hmem a w n M none (r u) (T n) (initState a w n)
      ∅ hr (fun _ => hp) (fun _ _ => rfl)
    exact ⟨hb.trans ht,hreg,hv,U,hU.trans (by simpa using ht),hu⟩
  obtain ⟨vs,_,hc⟩ := continuation (w := w) (B := B) hmem a M v hm hard r n
    le_rfl s (fun u => (p u).1) (fun u => (p u).2) (fun u _ => (hpre u).2)
    (fun _ _ => false)
  let good := univ.filter fun u => succeeds a M vs (T n) u = true
  have hg : (s.filter fun u =>
      runRounds a w n M vs (r u) n le_rfl (p u).1 (p u).2 = true) = good := by
    ext u
    simp only [good, s, mem_filter, mem_univ, true_and]
    unfold OMA.S_wpc_omv_conjecture.succeeds
    rw [Bool.and_eq_true]
  rw [hg] at hc
  have hs : s.card ≤ 2 ^ T n := by
    simpa [Fintype.card_fun] using (card_filter_le (s := univ)
      (fun u => (p u).1.halted = true))
  have hu : (∑ u ∈ s, ((p u).2 + (B+1))) ≤ 2 ^ T n * (B+(B+1)) := by
    refine le_trans (sum_le_card_nsmul s _ (B+(B+1)) ?_) ?_
    · exact fun u _ => Nat.add_le_add_right (hpre u).1 (B+1)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hs
  have hsuc : 2 * 2 ^ T n ≤ 3 * good.card := hsol n hn' M vs
  have hbad : n * (2 ^ T n * (B+(B+1))) < n * (2 ^ T n * (B+1+(B+1))) := by
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega)
      (by positivity)) hn'
  apply (not_le_of_gt hbad)
  calc
    _ = n * (B+1) * (2 * 2 ^ T n) := by ring
    _ ≤ n * (B+1) * (3 * good.card) := Nat.mul_le_mul_left _ hsuc
    _ = (n + 2*n) * (B+1) * good.card := by ring
    _ ≤ _ := hc.trans (Nat.mul_le_mul_left n hu)

end OMA.R_wpc_omv_conjecture_R1_H2_R2

