import OMAStatements.S_mo_103196_c2

/-!
# Proof of `mo-103196-c2`: finite test for binary polynomial tuples and GSM generator check

Source: https://mathoverflow.net/questions/103196 (Alexander Chervov)

- Clause 1 (`good f ↔ passes f`): factor out trailing powers of `X` (preserving Hamming weight)
  so `p.coeff 0 = 1`. For `d = max_i natDegree (f i)` and `p.natDegree ≥ 2^d`, two sliding
  `d`-bit input windows coincide by pigeonhole (`a < b`). Excising the input slice `[a, b)`
  gives a strictly lower-degree polynomial `p'` with `p'.coeff 0 = 1` whose output coefficients
  agree with those of `p` shifted by `b - a` at positions `≥ a`, so weight can only decrease.
- Clause 2 (`good ![G4, G7, G5]`): verified via the exact 64-state Dijkstra shortest-path
  potential `pot : Fin 64 → ℕ` starting from state `1` (cost `3`) to state `0` (cost `14`),
  matching `weight G4 + weight G7 + weight G5 = 5 + 5 + 4 = 14`.
-/

namespace ProofMo103196c2

open Polynomial
open OMA.S_mo_103196_c2

private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma weight_X_mul (q : (ZMod 2)[X]) : weight (X * q) = weight q := by
  unfold weight
  have hsup : (X * q).support = q.support.image Nat.succ := by
    ext n
    cases n with
    | zero =>
      simp [mem_support_iff]
    | succ k =>
      simp [mem_support_iff, coeff_X_mul]
  rw [hsup, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma weight_mul_X_pow (q : (ZMod 2)[X]) (k : ℕ) :
    weight (q * X ^ k) = weight q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : q * X ^ (k + 1) = X * (q * X ^ k) := by ring
    rw [h, weight_X_mul, ih]

private lemma exists_mul_X_pow_coeff_zero_one (p : (ZMod 2)[X]) (hp : p ≠ 0) :
    ∃ (k : ℕ) (q : (ZMod 2)[X]), p = q * X ^ k ∧ q.coeff 0 = 1 := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h0 : p.coeff 0 = 0
    · have hX : p = X * p.divX := by
        have := X_mul_divX_add p
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have hdiv_ne : p.divX ≠ 0 := by
        intro hzero
        apply hp
        rw [hX, hzero, mul_zero]
      have hlt : p.divX.natDegree < n := by
        have hd := natDegree_X_mul hdiv_ne
        rw [← hX] at hd
        omega
      obtain ⟨k, q, hq, hq0⟩ := ih p.divX.natDegree hlt p.divX hdiv_ne rfl
      refine ⟨k + 1, q, ?_, hq0⟩
      rw [hX, hq]
      ring
    · exact ⟨0, p, by simp, zmod2_eq_one_of_ne_zero _ h0⟩

private lemma coeff_mul_eq_sum_range {d : ℕ} (g p : (ZMod 2)[X])
    (hg : g.natDegree ≤ d) (k : ℕ) :
    (g * p).coeff k =
      ∑ r ∈ Finset.range (d + 1),
        if r ≤ k then g.coeff r * p.coeff (k - r) else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => g.coeff r * p.coeff s)]
  have hL :
      ∑ r ∈ Finset.range (k + 1), g.coeff r * p.coeff (k - r) =
      ∑ r ∈ Finset.range (max k d + 1),
        if r ≤ k then g.coeff r * p.coeff (k - r) else 0 := by
    symm
    calc
      ∑ r ∈ Finset.range (max k d + 1),
          (if r ≤ k then g.coeff r * p.coeff (k - r) else 0)
        = ∑ r ∈ Finset.range (k + 1),
            (if r ≤ k then g.coeff r * p.coeff (k - r) else 0) := by
          symm
          apply Finset.sum_subset
          · intro r hr
            simp only [Finset.mem_range] at hr ⊢
            omega
          · intro r _ hnr
            simp only [Finset.mem_range, not_lt] at hnr
            have : ¬ r ≤ k := by omega
            simp [this]
      _ = ∑ r ∈ Finset.range (k + 1), g.coeff r * p.coeff (k - r) := by
          apply Finset.sum_congr rfl
          intro r hr
          simp only [Finset.mem_range] at hr
          have : r ≤ k := by omega
          simp [this]
  have hR :
      ∑ r ∈ Finset.range (d + 1),
        (if r ≤ k then g.coeff r * p.coeff (k - r) else 0) =
      ∑ r ∈ Finset.range (max k d + 1),
        (if r ≤ k then g.coeff r * p.coeff (k - r) else 0) := by
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_range] at hr ⊢
      omega
    · intro r _ hnr
      simp only [Finset.mem_range, not_lt] at hnr
      have hgt : g.natDegree < r := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  rw [hL, hR]

theorem good_iff_passes {m : ℕ} (f : Fin m → (ZMod 2)[X]) :
    good f ↔ passes f := by
  constructor
  · intro h p hp0 _
    apply h
    intro hp
    rw [hp, coeff_zero] at hp0
    exact zero_ne_one hp0
  · intro hpass
    set d := Finset.univ.sup fun i => (f i).natDegree with hd_def
    have hdeg_le : ∀ i : Fin m, (f i).natDegree ≤ d := fun i =>
      Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
    have hmain : ∀ p : (ZMod 2)[X], p.coeff 0 = 1 →
        (∑ i, weight (f i)) ≤ ∑ i, weight (f i * p) := by
      intro p hp0
      induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        by_cases hlt : n < 2 ^ d
        · exact hpass p hp0 (by rw [hn]; exact hlt)
        · push Not at hlt
          by_cases hd0 : d = 0
          · apply Finset.sum_le_sum
            intro i _
            have hi0 : (f i).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hdeg_le i)
            have hfi : f i = C ((f i).coeff 0) := eq_C_of_natDegree_eq_zero hi0
            by_cases hc : (f i).coeff 0 = 0
            · rw [hfi, hc, map_zero, zero_mul]
            · have hcard_fi : weight (f i) = 1 := by
                rw [hfi]
                have hsup : (C ((f i).coeff 0)).support = {0} := by
                  ext k
                  cases k with
                  | zero => simp [hc]
                  | succ k => simp [mem_support_iff]
                simp [weight, hsup]
              have hmem0 : 0 ∈ (f i * p).support := by
                rw [mem_support_iff, mul_coeff_zero, hp0, mul_one]
                exact hc
              rw [hcard_fi]
              exact Finset.one_le_card.mpr ⟨0, hmem0⟩
          · let state : Fin (n + 1) → (Fin d → ZMod 2) :=
              fun t j => if j.val < t.val + 1 then p.coeff (t.val - j.val) else 0
            have hcard : Fintype.card (Fin d → ZMod 2) < Fintype.card (Fin (n + 1)) := by
              simp [ZMod.card]
              omega
            obtain ⟨u, v, huv, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
            have hex : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n + 1 ∧
                ∀ r : ℕ, 1 ≤ r → r ≤ d →
                  (if r ≤ a then p.coeff (a - r) else 0) =
                  (if r ≤ b then p.coeff (b - r) else 0) := by
              have hfrom : ∀ u' v' : Fin (n + 1), u'.val < v'.val → state u' = state v' →
                  ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n + 1 ∧
                    ∀ r : ℕ, 1 ≤ r → r ≤ d →
                      (if r ≤ a then p.coeff (a - r) else 0) =
                      (if r ≤ b then p.coeff (b - r) else 0) := by
                intro u' v' hlt' hst'
                refine ⟨u'.val + 1, v'.val + 1, by omega, by omega, by omega, ?_⟩
                intro r hr1 hrd
                have h := congrFun hst' ⟨r - 1, by omega⟩
                simp only [state] at h
                have e1 : u'.val - (r - 1) = u'.val + 1 - r := by omega
                have e2 : v'.val - (r - 1) = v'.val + 1 - r := by omega
                rw [e1, e2] at h
                by_cases ha : r ≤ u'.val + 1
                · have ha' : r - 1 < u'.val + 1 := by omega
                  have hb' : r - 1 < v'.val + 1 := by omega
                  have hb : r ≤ v'.val + 1 := by omega
                  simpa [ha, hb, ha', hb'] using h
                · have ha' : ¬ r - 1 < u'.val + 1 := by omega
                  by_cases hb : r ≤ v'.val + 1
                  · have hb' : r - 1 < v'.val + 1 := by omega
                    simpa [ha, hb, ha', hb'] using h
                  · simp [ha, hb]
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt' | hgt'
              · exact hfrom u v hlt' hst
              · exact hfrom v u hgt' hst.symm
            obtain ⟨a, b, ha1, hab, hbn, hmatch⟩ := hex
            let p' : (ZMod 2)[X] :=
              ∑ t ∈ Finset.range n,
                C (if t < a then p.coeff t else p.coeff (t + (b - a))) * X ^ t
            have hp'_coeff : ∀ t : ℕ,
                p'.coeff t = if t < a then p.coeff t else p.coeff (t + (b - a)) := by
              intro t
              by_cases ht : t < n
              · simp [p', coeff_C_mul, coeff_X_pow, ht]
              · have hnotlt : ¬ t < a := by omega
                have hgt_deg : p.natDegree < t + (b - a) := by omega
                simp [p', coeff_C_mul, coeff_X_pow, ht, hnotlt,
                  coeff_eq_zero_of_natDegree_lt hgt_deg]
            have hp'0 : p'.coeff 0 = 1 := by
              rw [hp'_coeff 0]
              have : 0 < a := by omega
              simp [this, hp0]
            have hp'_ne : p' ≠ 0 := by
              intro hzero
              rw [hzero, coeff_zero] at hp'0
              exact zero_ne_one hp'0
            have hp'_deg_lt : p'.natDegree < n := by
              by_contra hge
              push Not at hge
              have hc := coeff_natDegree (p := p')
              have hnz : p'.coeff p'.natDegree ≠ 0 := by
                rw [hc]
                exact leadingCoeff_ne_zero.mpr hp'_ne
              rw [hp'_coeff] at hnz
              have h1 : ¬ p'.natDegree < a := by omega
              have h2 : p.natDegree < p'.natDegree + (b - a) := by omega
              simp [h1, coeff_eq_zero_of_natDegree_lt h2] at hnz
            let φ : ℕ → ℕ := fun k => if k < a then k else k + (b - a)
            have hφ_inj : Function.Injective φ := by
              intro x y hxy
              simp only [φ] at hxy
              split_ifs at hxy <;> omega
            have hcoeff_shift : ∀ (i : Fin m) (k : ℕ),
                (f i * p').coeff k = (f i * p).coeff (φ k) := by
              intro i k
              rw [coeff_mul_eq_sum_range (f i) p' (hdeg_le i) k,
                  coeff_mul_eq_sum_range (f i) p (hdeg_le i) (φ k)]
              apply Finset.sum_congr rfl
              intro r hr
              have hrd : r ≤ d := by simp only [Finset.mem_range] at hr; omega
              by_cases hk : k < a
              · simp only [φ, hk, ↓reduceIte]
                by_cases hrk : r ≤ k
                · have hkr : k - r < a := by omega
                  simp [hrk, hp'_coeff, hkr]
                · simp [hrk]
              · simp only [φ, hk, ↓reduceIte]
                by_cases hr0 : r = 0
                · subst hr0
                  simp [hp'_coeff, hk]
                · by_cases hrk : r ≤ k
                  · have hrkb : r ≤ k + (b - a) := by omega
                    simp only [hrk, hrkb, ↓reduceIte]
                    by_cases hkr : k - r < a
                    · rw [hp'_coeff, if_pos hkr]
                      let r' := r + a - k
                      have h := hmatch r' (by omega) (by omega)
                      have h1 : r' ≤ a := by omega
                      have h2 : r' ≤ b := by omega
                      simp only [h1, h2, ↓reduceIte] at h
                      have e1 : a - r' = k - r := by omega
                      have e2 : b - r' = k + (b - a) - r := by omega
                      rw [e1, e2] at h
                      rw [h]
                    · rw [hp'_coeff, if_neg hkr]
                      have heq : k - r + (b - a) = k + (b - a) - r := by omega
                      rw [heq]
                  · simp only [hrk, ↓reduceIte]
                    by_cases hrkb : r ≤ k + (b - a)
                    · simp only [hrkb, ↓reduceIte]
                      let r' := r + a - k
                      have h := hmatch r' (by omega) (by omega)
                      have h1 : ¬ r' ≤ a := by omega
                      have h2 : r' ≤ b := by omega
                      simp only [h1, h2, ↓reduceIte] at h
                      have e2 : b - r' = k + (b - a) - r := by omega
                      rw [e2] at h
                      rw [← h, mul_zero]
                    · simp [hrkb]
            have hwt_le : ∀ i : Fin m, weight (f i * p') ≤ weight (f i * p) := by
              intro i
              unfold weight
              calc
                (f i * p').support.card
                  = ((f i * p').support.image φ).card :=
                    (Finset.card_image_of_injective _ hφ_inj).symm
                _ ≤ (f i * p).support.card := by
                    apply Finset.card_le_card
                    intro y hy
                    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
                    rw [mem_support_iff] at hk ⊢
                    rwa [← hcoeff_shift i k]
            calc
              ∑ i, weight (f i) ≤ ∑ i, weight (f i * p') :=
                ih p'.natDegree hp'_deg_lt p' hp'0 rfl
              _ ≤ ∑ i, weight (f i * p) :=
                Finset.sum_le_sum fun i _ => hwt_le i
    intro p hp
    obtain ⟨k, q, rfl, hq0⟩ := exists_mul_X_pow_coeff_zero_one p hp
    have hsum : (∑ i, weight (f i * (q * X ^ k))) = ∑ i, weight (f i * q) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, weight_mul_X_pow]
    rw [hsum]
    exact hmain q hq0

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma b2z_xor (x y : Bool) : b2z (xor x y) = b2z x + b2z y := by
  cases x <;> cases y <;> decide

private lemma b2z_decide_ne_zero (x : ZMod 2) : b2z (decide (x ≠ 0)) = x := by
  fin_cases x
  · change (if decide ((0 : ZMod 2) ≠ 0) = true then (1 : ZMod 2) else 0) = 0; simp
  · change (if decide ((1 : ZMod 2) ≠ 0) = true then (1 : ZMod 2) else 0) = 1; simp

private lemma b2z_ne_zero_iff (b : Bool) : b2z b ≠ 0 ↔ b = true := by
  cases b <;> decide

private def bitAt (s : Fin 64) (j : ℕ) : Bool := (s.val / 2 ^ j) % 2 == 1

private def step (s : Fin 64) (b : Bool) : Fin 64 :=
  ⟨(2 * s.val + if b then 1 else 0) % 64, Nat.mod_lt _ (by omega)⟩

private def o4 (s : Fin 64) (b : Bool) : Bool :=
  xor b (xor (bitAt s 1) (xor (bitAt s 2) (xor (bitAt s 4) (bitAt s 5))))

private def o7 (s : Fin 64) (b : Bool) : Bool :=
  xor b (xor (bitAt s 0) (xor (bitAt s 1) (xor (bitAt s 2) (bitAt s 5))))

private def o5 (s : Fin 64) (b : Bool) : Bool :=
  xor b (xor (bitAt s 0) (xor (bitAt s 3) (bitAt s 5)))

private def outW (s : Fin 64) (b : Bool) : ℕ :=
  (if o4 s b then 1 else 0) + (if o7 s b then 1 else 0) + (if o5 s b then 1 else 0)

private def pot (s : Fin 64) : ℕ :=
  [14, 3, 5, 4, 7, 6, 6, 5, 9, 8, 8, 7, 6, 9, 7, 6,
   10, 11, 9, 10, 9, 8, 8, 9, 9, 6, 10, 11, 8, 9, 7, 8,
   11, 12, 10, 11, 10, 9, 9, 8, 10, 11, 9, 10, 9, 10, 8, 9,
   11, 10, 8, 7, 10, 11, 11, 8, 10, 9, 9, 8, 9, 8, 10, 9].getD s.val 0

private lemma pot_step (s : Fin 64) (b : Bool) :
    pot (step s b) ≤ pot s + outW s b := by
  revert s b
  decide

private lemma bitAt_step_zero (s : Fin 64) (b : Bool) :
    bitAt (step s b) 0 = b := by
  revert s b
  decide

private lemma bitAt_step_succ (s : Fin 64) (b : Bool) (j : ℕ) (hj : j < 5) :
    bitAt (step s b) (j + 1) = bitAt s j := by
  revert s b j hj
  decide

private lemma fin64_eq_of_bitAt (s t : Fin 64) (h : ∀ j : Fin 6, bitAt s j.val = bitAt t j.val) :
    s = t := by
  revert s t
  decide

private noncomputable def seqState (p : (ZMod 2)[X]) : ℕ → Fin 64
  | 0 => ⟨0, by omega⟩
  | t + 1 => step (seqState p t) (decide (p.coeff t ≠ 0))

private lemma bitAt_seqState (p : (ZMod 2)[X]) :
    ∀ (t j : ℕ), j < 6 →
      bitAt (seqState p t) j =
        if j < t then decide (p.coeff (t - 1 - j) ≠ 0) else false := by
  intro t
  induction t with
  | zero =>
    intro j _
    simp [seqState, bitAt]
  | succ t ih =>
    intro j hj
    cases j with
    | zero =>
      simp [seqState, bitAt_step_zero]
    | succ j' =>
      rw [seqState, bitAt_step_succ _ _ j' (by omega), ih j' (by omega)]
      by_cases hjt : j' < t
      · have h1 : j' + 1 < t + 1 := by omega
        have heq : t - 1 - j' = t + 1 - 1 - (j' + 1) := by omega
        simp [hjt, h1, heq]
      · have h1 : ¬ j' + 1 < t + 1 := by omega
        simp [hjt, h1]

private lemma weight_G4 : weight G4 = 5 := by
  unfold weight
  have hsup : G4.support = {0, 2, 3, 5, 6} := by
    ext k
    simp only [mem_support_iff, G4, coeff_add, coeff_one, coeff_X_pow,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : k = 0; · subst h0; decide
    by_cases h2 : k = 2; · subst h2; decide
    by_cases h3 : k = 3; · subst h3; decide
    by_cases h5 : k = 5; · subst h5; decide
    by_cases h6 : k = 6; · subst h6; decide
    simp [h0, h2, h3, h5, h6]
  rw [hsup]
  decide

private lemma weight_G7 : weight G7 = 5 := by
  unfold weight
  have hsup : G7.support = {0, 1, 2, 3, 6} := by
    ext k
    simp only [mem_support_iff, G7, coeff_add, coeff_one, coeff_X_pow, coeff_X,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : k = 0; · subst h0; decide
    by_cases h1 : k = 1; · subst h1; decide
    by_cases h2 : k = 2; · subst h2; decide
    by_cases h3 : k = 3; · subst h3; decide
    by_cases h6 : k = 6; · subst h6; decide
    simp [h0, h1, h2, h3, h6, Ne.symm h1]
  rw [hsup]
  decide

private lemma weight_G5 : weight G5 = 4 := by
  unfold weight
  have hsup : G5.support = {0, 1, 4, 6} := by
    ext k
    simp only [mem_support_iff, G5, coeff_add, coeff_one, coeff_X_pow, coeff_X,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : k = 0; · subst h0; decide
    by_cases h1 : k = 1; · subst h1; decide
    by_cases h4 : k = 4; · subst h4; decide
    by_cases h6 : k = 6; · subst h6; decide
    simp [h0, h1, h4, h6, Ne.symm h1]
  rw [hsup]
  decide

private lemma natDegree_G4_le : G4.natDegree ≤ 6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h5 : n ≠ 5 := by omega
  have h6 : n ≠ 6 := by omega
  simp [G4, coeff_X_pow, coeff_one, h0, h2, h3, h5, h6]

private lemma natDegree_G7_le : G7.natDegree ≤ 6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h6 : n ≠ 6 := by omega
  simp [G7, coeff_X_pow, coeff_one, coeff_X, h0, h2, h3, h6, Ne.symm (by omega : n ≠ 1)]

private lemma natDegree_G5_le : G5.natDegree ≤ 6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h4 : n ≠ 4 := by omega
  have h6 : n ≠ 6 := by omega
  simp [G5, coeff_X_pow, coeff_one, coeff_X, h0, h4, h6, Ne.symm (by omega : n ≠ 1)]

private lemma coeff_G_mul_term (p : (ZMod 2)[X]) (t r : ℕ) (h : r ≤ 6) :
    (if r ≤ t then p.coeff (t - r) else 0) =
      b2z (if r = 0 then decide (p.coeff t ≠ 0) else bitAt (seqState p t) (r - 1)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact (b2z_decide_ne_zero (p.coeff t)).symm
  · simp only [hr0, ↓reduceIte]
    rw [bitAt_seqState p t (r - 1) (by omega)]
    by_cases hrt : r ≤ t
    · have h1 : r - 1 < t := by omega
      have h2 : t - 1 - (r - 1) = t - r := by omega
      simp only [hrt, h1, h2, ↓reduceIte]
      exact (b2z_decide_ne_zero (p.coeff (t - r))).symm
    · have h1 : ¬ r - 1 < t := by omega
      simp [hrt, h1, b2z]

private lemma coeff_G4_mul (p : (ZMod 2)[X]) (t : ℕ) :
    (G4 * p).coeff t = b2z (o4 (seqState p t) (decide (p.coeff t ≠ 0))) := by
  rw [coeff_mul_eq_sum_range G4 p natDegree_G4_le t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : G4.coeff 0 = 1 := by simp [G4, coeff_X_pow, coeff_one]
  have hc1 : G4.coeff 1 = 0 := by simp [G4, coeff_X_pow, coeff_one]
  have hc2 : G4.coeff 2 = 1 := by simp [G4, coeff_X_pow, coeff_one]
  have hc3 : G4.coeff 3 = 1 := by simp [G4, coeff_X_pow, coeff_one]
  have hc4 : G4.coeff 4 = 0 := by simp [G4, coeff_X_pow, coeff_one]
  have hc5 : G4.coeff 5 = 1 := by simp [G4, coeff_X_pow, coeff_one]
  have hc6 : G4.coeff 6 = 1 := by simp [G4, coeff_X_pow, coeff_one]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, one_mul, zero_mul, ite_self, add_zero]
  simp only [o4, b2z_xor]
  have e0 := coeff_G_mul_term p t 0 (by omega)
  have e2 := coeff_G_mul_term p t 2 (by omega)
  have e3 := coeff_G_mul_term p t 3 (by omega)
  have e5 := coeff_G_mul_term p t 5 (by omega)
  have e6 := coeff_G_mul_term p t 6 (by omega)
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, Nat.add_one_sub_one] at e0 e2 e3 e5 e6
  rw [e0, e2, e3, e5, e6]
  ring

private lemma coeff_G7_mul (p : (ZMod 2)[X]) (t : ℕ) :
    (G7 * p).coeff t = b2z (o7 (seqState p t) (decide (p.coeff t ≠ 0))) := by
  rw [coeff_mul_eq_sum_range G7 p natDegree_G7_le t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : G7.coeff 0 = 1 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc1 : G7.coeff 1 = 1 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc2 : G7.coeff 2 = 1 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc3 : G7.coeff 3 = 1 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc4 : G7.coeff 4 = 0 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc5 : G7.coeff 5 = 0 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  have hc6 : G7.coeff 6 = 1 := by simp [G7, coeff_X_pow, coeff_one, coeff_X]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, one_mul, zero_mul, ite_self, add_zero]
  simp only [o7, b2z_xor]
  have e0 := coeff_G_mul_term p t 0 (by omega)
  have e1 := coeff_G_mul_term p t 1 (by omega)
  have e2 := coeff_G_mul_term p t 2 (by omega)
  have e3 := coeff_G_mul_term p t 3 (by omega)
  have e6 := coeff_G_mul_term p t 6 (by omega)
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.sub_self, Nat.add_one_sub_one] at e0 e1 e2 e3 e6
  rw [e0, e1, e2, e3, e6]
  ring

private lemma coeff_G5_mul (p : (ZMod 2)[X]) (t : ℕ) :
    (G5 * p).coeff t = b2z (o5 (seqState p t) (decide (p.coeff t ≠ 0))) := by
  rw [coeff_mul_eq_sum_range G5 p natDegree_G5_le t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : G5.coeff 0 = 1 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc1 : G5.coeff 1 = 1 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc2 : G5.coeff 2 = 0 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc3 : G5.coeff 3 = 0 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc4 : G5.coeff 4 = 1 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc5 : G5.coeff 5 = 0 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  have hc6 : G5.coeff 6 = 1 := by simp [G5, coeff_X_pow, coeff_one, coeff_X]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, one_mul, zero_mul, ite_self, add_zero]
  simp only [o5, b2z_xor]
  have e0 := coeff_G_mul_term p t 0 (by omega)
  have e1 := coeff_G_mul_term p t 1 (by omega)
  have e4 := coeff_G_mul_term p t 4 (by omega)
  have e6 := coeff_G_mul_term p t 6 (by omega)
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.sub_self, Nat.add_one_sub_one] at e0 e1 e4 e6
  rw [e0, e1, e4, e6]
  ring

private lemma weight_eq_sum_range (g p : (ZMod 2)[X]) (hg : g.natDegree ≤ 6) :
    weight (g * p) =
      ∑ t ∈ Finset.range (p.natDegree + 7), if (g * p).coeff t ≠ 0 then 1 else 0 := by
  unfold weight
  rw [← Finset.card_filter]
  congr 1
  ext t
  simp only [mem_support_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ht
    refine ⟨?_, ht⟩
    by_contra hge
    push Not at hge
    have hgt : (g * p).natDegree < t := by
      have := natDegree_mul_le (p := g) (q := p)
      omega
    exact ht (coeff_eq_zero_of_natDegree_lt hgt)
  · exact And.right

private lemma pot_telescope (p : (ZMod 2)[X]) (n : ℕ) :
    pot (seqState p (n + 1)) ≤
      pot (seqState p 1) +
        ∑ t ∈ Finset.range n, outW (seqState p (t + 1)) (decide (p.coeff (t + 1) ≠ 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep := pot_step (seqState p (n + 1)) (decide (p.coeff (n + 1) ≠ 0))
    change pot (seqState p (n + 1 + 1)) ≤
      pot (seqState p (n + 1)) + outW (seqState p (n + 1)) (decide (p.coeff (n + 1) ≠ 0)) at hstep
    omega

theorem good_gsm : good ![G4, G7, G5] := by
  intro p hp
  obtain ⟨k, q, rfl, hq0⟩ := exists_mul_X_pow_coeff_zero_one p hp
  have hsum_eq :
      (∑ i : Fin 3, weight (![G4, G7, G5] i * (q * X ^ k))) =
      ∑ i : Fin 3, weight (![G4, G7, G5] i * q) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, weight_mul_X_pow]
  rw [hsum_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [weight_G4, weight_G7, weight_G5]
  rw [weight_eq_sum_range G4 q natDegree_G4_le,
      weight_eq_sum_range G7 q natDegree_G7_le,
      weight_eq_sum_range G5 q natDegree_G5_le]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hout :
      (∑ t ∈ Finset.range (q.natDegree + 7),
        ((if (G4 * q).coeff t ≠ 0 then 1 else 0) +
         (if (G7 * q).coeff t ≠ 0 then 1 else 0) +
         (if (G5 * q).coeff t ≠ 0 then 1 else 0))) =
      ∑ t ∈ Finset.range (q.natDegree + 7),
        outW (seqState q t) (decide (q.coeff t ≠ 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [coeff_G4_mul, coeff_G7_mul, coeff_G5_mul]
    simp only [outW, b2z_ne_zero_iff]
  rw [hout, Finset.sum_range_succ']
  have hq0_ne : decide (q.coeff 0 ≠ 0) = true := by
    simp [hq0]
  have hstart : outW (seqState q 0) (decide (q.coeff 0 ≠ 0)) = 3 := by
    rw [hq0_ne]
    simp [seqState, outW, o4, o7, o5, bitAt]
  have hs1 : seqState q 1 = ⟨1, by omega⟩ := by
    simp [seqState, hq0_ne, step]
  have hsend : seqState q (q.natDegree + 7) = ⟨0, by omega⟩ := by
    apply fin64_eq_of_bitAt
    intro j
    rw [bitAt_seqState q (q.natDegree + 7) j.val j.isLt]
    have hlt : j.val < q.natDegree + 7 := by omega
    have hgt : q.natDegree < q.natDegree + 6 - j.val := by omega
    have hzero : q.coeff (q.natDegree + 6 - j.val) = 0 := coeff_eq_zero_of_natDegree_lt hgt
    simp [hlt, hzero, bitAt]
  have htel := pot_telescope q (q.natDegree + 6)
  rw [show q.natDegree + 6 + 1 = q.natDegree + 7 by omega, hsend, hs1] at htel
  have hp0 : pot ⟨0, by omega⟩ = 14 := rfl
  have hp1 : pot ⟨1, by omega⟩ = 3 := rfl
  omega

end ProofMo103196c2

theorem OMA.solution : type_of% @OMA.S_mo_103196_c2.main :=
  ⟨fun _ f => ProofMo103196c2.good_iff_passes f, ProofMo103196c2.good_gsm⟩
