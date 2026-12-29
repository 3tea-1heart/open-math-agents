import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-! Fractional half-sets supported on two colors and the isolated vertices. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hn hfail col
  let Z : Set V := {v | G.neighborSet v = ∅}
  let n : ℚ := Fintype.card V
  let z : ℚ := Z.ncard
  have hnq : 0 < n := by
    dsimp [n]
    exact_mod_cast hn
  let c : V → Fin 4 := fun v => if v ∈ Z then 3 else (col v).castSucc
  let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  let a : Fin 4 → ℚ := fun i => (C i).card
  let E : Fin 4 → Fin 4 → ℚ := fun i j =>
    ∑ u ∈ C i, ∑ v ∈ C j, if G.Adj u v then 1 else 0
  have hfiber (f : V → ℚ) : ∑ u, f u = ∑ i : Fin 4, ∑ u ∈ C i, f u := by
    exact (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) _).symm
  have hc (i : Fin 4) {u : V} (hu : u ∈ C i) : c u = i := (Finset.mem_filter.mp hu).2
  have hc3 (u : V) : c u = 3 ↔ u ∈ Z := by
    by_cases h : u ∈ Z
    · simp [c, h]
    · simp only [c, h, if_false, iff_false]
      exact ne_of_lt (show (col u).castSucc < (3 : Fin 4) from (col u).isLt)
  have ha3 : a 3 = z := by
    have heq : (C 3 : Set V) = Z := by
      ext u
      simp [C, hc3]
    have hcard := congrArg Set.ncard heq
    rw [Set.ncard_coe_finset] at hcard
    dsimp only [a, z]
    exact_mod_cast hcard
  have hmass (w : Fin 4 → ℚ) : (∑ u, w (c u)) = ∑ i, w i * a i := by
    rw [hfiber]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => congrArg w (hc i hu))]
    simp [a, mul_comm]
  have hsum : a 0 + a 1 + a 2 + z = n := by
    have h := hmass (fun _ => 1)
    simpa [Fin.sum_univ_four, ha3, n] using h.symm
  have hquad (w : Fin 4 → ℚ) :
      (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * E i j := by
    rw [hfiber]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hfiber (fun v => if G.Adj _ v then w (c _) * w (c v) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [hc i hu, hc j hv]
    split_ifs <;> simp
  have hzAdj {u v : V} (h : u ∈ Z) : ¬ G.Adj u v := by
    intro huv
    have hv : v ∈ G.neighborSet u := huv
    change G.neighborSet u = ∅ at h
    rw [h] at hv
    exact hv
  have hE3 (j : Fin 4) : E 3 j = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
    simp [hzAdj ((hc3 u).mp (hc 3 hu))]
  have hEs (i j : Fin 4) : E i j = E j i := by
    dsimp [E]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [G.adj_comm]
  have hE3' (i : Fin 4) : E i 3 = 0 := (hEs i 3).trans (hE3 i)
  have hEd (i : Fin 4) : E i i = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    suffices ¬ G.Adj u v by simp [this]
    intro huv
    have huZ : u ∉ Z := fun h => hzAdj h huv
    have hvZ : v ∉ Z := fun h => hzAdj h huv.symm
    have heq := (hc i hu).trans (hc i hv).symm
    exact col.valid huv (Fin.castSucc_injective _ (by simpa only [c, huZ, hvZ, if_false] using heq))
  let k : ℚ := (Fintype.card V / 2 : ℕ)
  have hcut (w : Fin 4 → ℚ) (hb : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hm : k ≤ ∑ i : Fin 4, w i * a i) :
      n ^ 2 < 25 * ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * E i j := by
    by_contra! he
    obtain ⟨S, hS, hle⟩ := fractional_sparse_half G (fun v => w (c v))
      (fun v => hb (c v)) (by rw [hmass]; exact hm) (by rw [hquad]; exact he)
    exact (not_lt_of_ge hle) (hfail S hS)
  let t := k - z
  let x (i : Fin 4) := t - a i
  have hx (i : Fin 4) (hi : i ≠ 3) : 0 < x i := by
    by_contra! h
    let w (j : Fin 4) : ℚ := if j = i ∨ j = 3 then 1 else 0
    have hw (j : Fin 4) : w j = (if j = i then 1 else 0) + (if j = 3 then 1 else 0) := by
      by_cases hj : j = i
      · subst j; simp [w, hi]
      · simp [w, hj]
    have hm : (∑ j : Fin 4, w j * a j) = a i + z := by
      simp only [hw, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ha3]
    have hq : (∑ j : Fin 4, ∑ k : Fin 4, w j * w k * E j k) = 0 := by
      simp only [hw, add_mul, mul_add, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hE3, hE3', hEd, add_zero]
    have hgt := hcut w (fun j => by dsimp [w]; split_ifs <;> norm_num)
      (by rw [hm]; dsimp [x, t] at h; linarith)
    rw [hq] at hgt
    nlinarith
  let A : Fin 3 → Set V := fun i => {v | col v = i} \ Z
  have hA (i : Fin 3) : (C i.castSucc : Set V) = A i := by
    ext u
    by_cases hu : u ∈ Z
    · simp [C, c, A, hu, (show i.castSucc ≠ (3 : Fin 4) from ne_of_lt i.isLt).symm]
    · simp [C, c, A, hu]
  have ha (i : Fin 3) : a i.castSucc = (A i).ncard := by
    rw [← hA, Set.ncard_coe_finset]
  intro i j hij
  let p := i.castSucc
  let q := j.castSucc
  have hp3 : p ≠ 3 := ne_of_lt i.isLt
  have hq3 : q ≠ 3 := ne_of_lt j.isLt
  have hpq : p ≠ q := fun h => hij (Fin.castSucc_injective _ h)
  have hk : 2 * k ≤ n := by
    dsimp [k, n]
    exact_mod_cast Nat.mul_div_le (Fintype.card V) 2
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hfill (l m : Fin 3) (hlm : l ≠ m) : x l.castSucc ≤ a m.castSucc := by
    have h0 := hx 0 (by decide)
    have h1 := hx 1 (by decide)
    have h2 := hx 2 (by decide)
    dsimp only [x, t] at h0 h1 h2 ⊢
    fin_cases l <;> fin_cases m <;> try exact (hlm rfl).elim
    all_goals
      first
      | change k - z - a 0 ≤ a 1
      | change k - z - a 0 ≤ a 2
      | change k - z - a 1 ≤ a 0
      | change k - z - a 1 ≤ a 2
      | change k - z - a 2 ≤ a 0
      | change k - z - a 2 ≤ a 1
      linarith only [hsum, hk, hz0, h0, h1, h2]
  have hle : x p ≤ a q := hfill i j hij
  have hp := hx p hp3
  have hq : 0 < a q := hp.trans_le hle
  let r := x p / a q
  have hr0 : 0 ≤ r := div_nonneg hp.le hq.le
  have hr1 : r ≤ 1 := (div_le_one hq).mpr hle
  let w (l : Fin 4) : ℚ := (if l = p then 1 else 0) +
    (if l = q then r else 0) + (if l = 3 then 1 else 0)
  have hb (l : Fin 4) : 0 ≤ w l ∧ w l ≤ 1 := by
    by_cases hl : l = p
    · subst l; simp [w, hpq, hp3]
    by_cases hl' : l = q
    · subst l; simpa [w, hl, hq3] using And.intro hr0 hr1
    · simp only [w, hl, hl', if_false, zero_add]; split_ifs <;> norm_num
  have hm : (∑ l : Fin 4, w l * a l) = a p + r * a q + z := by
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ha3]
  have hw : (∑ l : Fin 4, ∑ m : Fin 4, w l * w m * E l m) = 2 * r * E p q := by
    simp only [w, add_mul, mul_add, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hE3, hE3', hEd,
      add_zero, zero_add, hEs q p]
    ring
  have hsumw : k ≤ ∑ l : Fin 4, w l * a l := by
    rw [hm, div_mul_cancel₀ _ hq.ne']
    dsimp [x, t]
    linarith
  have hgt := hcut w hb hsumw
  rw [hw] at hgt
  let S := C p ∪ C q
  have hdis : Disjoint (C p) (C q) := Finset.disjoint_left.mpr fun u hu hv =>
    hpq ((hc p hu).symm.trans (hc q hv))
  have hS : (S : Set V) = A i ∪ A j := by
    simp only [S, Finset.coe_union]
    exact congrArg₂ (· ∪ ·) (hA i) (hA j)
  let Gs := G.induce (S : Set V)
  have hcountNat : 2 * Gs.edgeSet.ncard =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℕ) else 0 := by
    rw [two_mul_edgeSet_ncard, ← Finset.sum_coe_sort S
      (fun u => ∑ v ∈ S, if G.Adj u v then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro u _
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter,
      ← Finset.sum_coe_sort S (fun v => if G.Adj u v then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj (u : V) (v : V)
    · have hs : Gs.Adj u v := h
      rw [if_pos hs, if_pos h]
    · have hs : ¬ Gs.Adj u v := h
      rw [if_neg hs, if_neg h]
  have hcount : (2 : ℚ) * Gs.edgeSet.ncard =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℚ) else 0 := by
    exact_mod_cast hcountNat
  have hE : (Gs.edgeSet.ncard : ℚ) = E p q := by
    simp only [S, Finset.sum_union hdis, Finset.sum_add_distrib] at hcount
    change (2 : ℚ) * Gs.edgeSet.ncard = E p p + E p q + (E q p + E q q) at hcount
    rw [hEd, hEd, hEs q p] at hcount
    linarith only [hcount]
  have hineq : n ^ 2 * a q < 50 * E p q * x p := by
    have h := (lt_div_iff₀ hq).mp (show n ^ 2 < (50 * E p q * x p) / a q by
      rw [mul_div_assoc]
      change n ^ 2 < 50 * E p q * r
      linarith only [hgt])
    exact h
  have hfinal : n ^ 2 * a q + (50 * E p q) * (a p + z) < (50 * E p q) * k := by
    dsimp only [x, t] at hineq
    linarith only [hineq]
  rw [ha i, ha j, ← hE] at hfinal
  dsimp only [Gs] at hfinal
  rw [hS] at hfinal
  dsimp only [n, z, k] at hfinal
  exact_mod_cast hfinal
