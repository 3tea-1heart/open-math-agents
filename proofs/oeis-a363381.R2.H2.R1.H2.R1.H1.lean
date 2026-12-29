import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1

-- Step oeis-a363381.R2.H2.R1.H2.R1.H1
-- Credit: @jaltez

open OMA.S_oeis_a363381 Finset

private def motionMul (h g : Motion) : Motion :=
  ⟨h.swap.xor g.swap,
   h.negx.xor (if h.swap then g.negy else g.negx),
   h.negy.xor (if h.swap then g.negx else g.negy)⟩

private def motionInv (m : Motion) : Motion :=
  if m.swap then ⟨true, m.negy, m.negx⟩ else ⟨false, m.negx, m.negy⟩

private def motionParity (m : Motion) : Bool :=
  (m.swap.xor m.negx).xor m.negy

private lemma motionMul_move (h g : Motion) (c : Cell) :
    (motionMul h g).move c = h.move (g.move c) := by
  rcases h with ⟨hs, hx, hy⟩
  rcases g with ⟨gs, gx, gy⟩
  rcases c with ⟨x, y⟩
  cases hs <;> cases hx <;> cases hy <;> cases gs <;> cases gx <;> cases gy <;>
    simp [motionMul, Motion.move]

private lemma motion_move_add (h : Motion) (u v : Cell) :
    h.move (u + v) = h.move u + h.move v := by
  rcases h with ⟨hs, hx, hy⟩
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  cases hs <;> cases hx <;> cases hy <;> ext <;> simp [Motion.move] <;> ring

private lemma motionMul_inv_self (m : Motion) :
    motionMul (motionInv m) m = ⟨false, false, false⟩ := by
  rcases m with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

private lemma motionMul_self_inv (m : Motion) :
    motionMul m (motionInv m) = ⟨false, false, false⟩ := by
  rcases m with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

private lemma motion_move_id (c : Cell) :
    (Motion.mk false false false).move c = c := by
  rcases c with ⟨x, y⟩; rfl

private lemma motionParity_mul (h g : Motion) :
    motionParity (motionMul h g) = (motionParity h).xor (motionParity g) := by
  rcases h with ⟨hs, hx, hy⟩
  rcases g with ⟨gs, gx, gy⟩
  cases hs <;> cases hx <;> cases hy <;> cases gs <;> cases gx <;> cases gy <;> rfl

private def boardShift (p : ℕ) (τ : Motion) : Cell :=
  (if τ.negx then (p : ℤ) - 1 else 0, if τ.negy then (p : ℤ) - 1 else 0)

private def boardSym (p : ℕ) (τ : Motion) (c : Cell) : Cell :=
  τ.move c + boardShift p τ

private lemma mem_board_iff (p : ℕ) (c : Cell) :
    c ∈ board p ↔ 0 ≤ c.1 ∧ c.1 < (p : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (p : ℤ) := by
  unfold board
  change c ∈ ((Finset.range p ×ˢ Finset.range p).image (fun q : ℕ × ℕ => ((q.1 : ℤ), (q.2 : ℤ)))) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨Int.natCast_nonneg a, Int.ofNat_lt.mpr ha, Int.natCast_nonneg b, Int.ofNat_lt.mpr hb⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨c.1.toNat, c.2.toNat, ⟨by omega, by omega⟩, ?_⟩
    ext <;> dsimp <;> omega

private lemma boardSym_mem (p : ℕ) (τ : Motion) {c : Cell} (hc : c ∈ board p) :
    boardSym p τ c ∈ board p := by
  rw [mem_board_iff] at hc ⊢
  rcases τ with ⟨s, x, y⟩
  rcases c with ⟨cx, cy⟩
  cases s <;> cases x <;> cases y <;>
    simp only [boardSym, Motion.move, boardShift, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk] at hc ⊢ <;>
    omega

private lemma boardSym_inv (p : ℕ) (τ : Motion) (c : Cell) :
    boardSym p τ (boardSym p (motionInv τ) c) = c := by
  rcases τ with ⟨s, x, y⟩
  rcases c with ⟨cx, cy⟩
  cases s <;> cases x <;> cases y <;>
    simp only [boardSym, motionInv, Motion.move, boardShift, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk] <;>
    ext <;> dsimp <;> ring

private lemma boardSym_injective (p : ℕ) (τ : Motion) : Function.Injective (boardSym p τ) := by
  intro a b h
  have h1 := congrArg (boardSym p (motionInv τ)) h
  have hinv : ∀ z, boardSym p (motionInv τ) (boardSym p τ z) = z := by
    intro z
    have := boardSym_inv p (motionInv τ) z
    have hinv2 : motionInv (motionInv τ) = τ := by
      rcases τ with ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> rfl
    rwa [hinv2] at this
  rwa [hinv, hinv] at h1

private lemma copy_image_boardSym (p : ℕ) (τ : Motion) (P : Finset Cell) (m : Motion) (v : Cell) :
    (copy P m v).image (boardSym p τ) = copy P (motionMul τ m) (boardSym p τ v) := by
  ext z
  simp only [copy, Finset.mem_image, boardSym]
  constructor
  · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    rw [motionMul_move, motion_move_add, add_assoc]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨m.move c + v, ⟨c, hc, rfl⟩, ?_⟩
    rw [motionMul_move, motion_move_add, add_assoc]

private lemma det_circ4 (a0 a1 a2 a3 : ℤ) :
    Matrix.det !![a0, a1, a2, a3; a3, a0, a1, a2; a2, a3, a0, a1; a1, a2, a3, a0] =
      (a0 + a1 + a2 + a3) * (a0 - a1 + a2 - a3) * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  ring

private lemma det_circ2 (a0 a1 : ℤ) :
    Matrix.det !![a0, a1; a1, a0] = (a0 + a1) * (a0 - a1) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma dvd_sq_add_sq_of_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℤ} (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hxy0 : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have hz : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz
    exact hz
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    let z : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
    have hz2 : z ^ 2 = -1 := by
      have h1 : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hxy0
      dsimp only [z]
      rw [mul_pow, h1, inv_pow, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hy)]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by decide)] at hz2
      have hneg1 : (-1 : ZMod p) ≠ 0 := by
        intro h
        have h1 : (1 : ZMod p) = 0 := neg_eq_zero.mp h
        exact one_ne_zero h1
      exact hneg1 hz2.symm
    have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne
    have hp_eq : p - 1 = 2 * ((p - 1) / 2) := by omega
    have hodd_half : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hpow : z ^ (p - 1) = -1 := by
      rw [hp_eq, pow_mul, hz2, hodd_half.neg_one_pow]
    rw [hflt] at hpow
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [← hpow]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow (by decide), add_zero] at hxy0
    exact sq_eq_zero_iff.mp hxy0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩

private def rot4 : Multiplicative (ZMod 4) → Motion := fun g =>
  match (Multiplicative.toAdd g).val with
  | 0 => ⟨false, false, false⟩
  | 1 => ⟨true, true, false⟩
  | 2 => ⟨false, true, true⟩
  | _ => ⟨true, false, true⟩

private lemma rot4_one : rot4 1 = ⟨false, false, false⟩ := rfl

private lemma rot4_mul (h g : Multiplicative (ZMod 4)) :
    rot4 (h * g) = motionMul (rot4 h) (rot4 g) := by
  rcases h with h
  rcases g with g
  fin_cases h <;> fin_cases g <;> rfl

private def rot2 : Multiplicative (ZMod 2) → Motion := fun g =>
  match (Multiplicative.toAdd g).val with
  | 0 => ⟨false, false, false⟩
  | _ => ⟨false, true, true⟩

private lemma rot2_one : rot2 1 = ⟨false, false, false⟩ := rfl

private lemma rot2_mul (h g : Multiplicative (ZMod 2)) :
    rot2 (h * g) = motionMul (rot2 h) (rot2 g) := by
  rcases h with h
  rcases g with g
  fin_cases h <;> fin_cases g <;> rfl

private def liftRot4 (m : Motion) : Multiplicative (ZMod 4) :=
  match m.swap, m.negx, m.negy with
  | false, false, false => Multiplicative.ofAdd (0 : ZMod 4)
  | true, true, false => Multiplicative.ofAdd (1 : ZMod 4)
  | false, true, true => Multiplicative.ofAdd (2 : ZMod 4)
  | _, _, _ => Multiplicative.ofAdd (3 : ZMod 4)

private lemma rot4_liftRot4 (m : Motion) (hp : motionParity m = false) :
    rot4 (liftRot4 m) = m := by
  rcases m with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> simp [motionParity] at hp <;> rfl

private def e4 : Multiplicative (ZMod 4) ≃ Fin 4 where
  toFun g := ⟨(Multiplicative.toAdd g).val, (Multiplicative.toAdd g).val_lt⟩
  invFun i := Multiplicative.ofAdd (i.val : ZMod 4)
  left_inv g := by rcases g with g; fin_cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def e2 : Multiplicative (ZMod 2) ≃ Fin 2 where
  toFun g := ⟨(Multiplicative.toAdd g).val, (Multiplicative.toAdd g).val_lt⟩
  invFun i := Multiplicative.ofAdd (i.val : ZMod 2)
  left_inv g := by rcases g with g; fin_cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1.H1 := by
  intro p hp hp2 hp4 P hdet m v hsub hdisj hcov hpar
  let i0 : Fin p := ⟨0, hp.pos⟩
  let τ : Motion := motionInv (m i0)
  let m' : Fin p → Motion := fun i => motionMul τ (m i)
  let v' : Fin p → Cell := fun i => boardSym p τ (v i)
  have hsub' : ∀ i, copy P (m' i) (v' i) ⊆ board p := by
    intro i z hz
    rw [← copy_image_boardSym p τ P (m i) (v i)] at hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact boardSym_mem p τ (hsub i hw)
  have hdisj' : ∀ i j, i ≠ j → copy P (m' i) (v' i) ∩ copy P (m' j) (v' j) = ∅ := by
    intro i j hij
    rw [← copy_image_boardSym p τ P (m i) (v i), ← copy_image_boardSym p τ P (m j) (v j)]
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and, not_exists]
    rintro ⟨w1, hw1, rfl⟩ w2 hw2 hEq
    have hw := boardSym_injective p τ hEq
    subst hw
    have hinter : w2 ∈ copy P (m i) (v i) ∩ copy P (m j) (v j) := Finset.mem_inter.mpr ⟨hw1, hw2⟩
    rw [hdisj i j hij] at hinter
    exact Finset.notMem_empty _ hinter
  have hcov' : ∀ z, z ∈ board p → ∃ i, z ∈ copy P (m' i) (v' i) := by
    intro z hz
    have hpre : boardSym p (motionInv τ) z ∈ board p := boardSym_mem p (motionInv τ) hz
    obtain ⟨i, hi⟩ := hcov _ hpre
    refine ⟨i, ?_⟩
    rw [← copy_image_boardSym p τ P (m i) (v i)]
    exact Finset.mem_image.mpr ⟨boardSym p (motionInv τ) z, hi, boardSym_inv p τ z⟩
  have hm'0 : m' i0 = ⟨false, false, false⟩ := motionMul_inv_self (m i0)
  have hpar' : ∀ i, motionParity (m' i) = false := by
    intro i
    have h0 : motionParity (m' i0) = false := by rw [hm'0]; rfl
    have hmul : motionParity (m' i) = (motionParity τ).xor (motionParity (m i)) := motionParity_mul τ (m i)
    have hmul0 : motionParity (m' i0) = (motionParity τ).xor (motionParity (m i0)) := motionParity_mul τ (m i0)
    have heq : motionParity (m i) = motionParity (m i0) := hpar i i0
    rw [hmul, heq, ← hmul0, h0]
  -- Lift to Multiplicative (ZMod 4)
  let mg : Fin p → Multiplicative (ZMod 4) := fun i => liftRot4 (m' i)
  have hmg_spec : ∀ i, rot4 (mg i) = m' i := fun i => rot4_liftRot4 (m' i) (hpar' i)
  have hdet4 := hdet (Multiplicative (ZMod 4)) rot4 rot4_one rot4_mul mg v'
    (fun i => by simpa [hmg_spec] using hsub' i)
    (fun i j hij => by simpa [hmg_spec] using hdisj' i j hij)
    (fun z hz => by simpa [hmg_spec] using hcov' z hz)
  -- Counts a0, a1, a2, a3
  let c4 (k : ZMod 4) : ℕ := (univ.filter (fun i : Fin p => mg i = Multiplicative.ofAdd k)).card
  let a0 : ℤ := (c4 0 : ℤ)
  let a1 : ℤ := (c4 1 : ℤ)
  let a2 : ℤ := (c4 2 : ℤ)
  let a3 : ℤ := (c4 3 : ℤ)
  have hsum_nat : c4 0 + c4 1 + c4 2 + c4 3 = p := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin p)))
      (t := (univ : Finset (ZMod 4))) (g := fun i => Multiplicative.toAdd (mg i))
    have h1 : (∑ k : ZMod 4, c4 k) = p := by
      have hcongr : ∑ k : ZMod 4, c4 k =
          ∑ k : ZMod 4, (univ.filter (fun i : Fin p => Multiplicative.toAdd (mg i) = k)).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl
      rw [hcongr, hfib]
      simp
    have h4 : (∑ k : ZMod 4, c4 k) = c4 0 + c4 1 + c4 2 + c4 3 := by
      change (∑ k : Fin 4, c4 (k : Fin 4)) = _
      rw [Fin.sum_univ_four]
      rfl
    omega
  have hsum : a0 + a1 + a2 + a3 = (p : ℤ) := by
    dsimp only [a0, a1, a2, a3]
    exact_mod_cast hsum_nat
  have ha0_pos : 1 ≤ a0 := by
    have hi0_mem : i0 ∈ univ.filter (fun i : Fin p => mg i = Multiplicative.ofAdd (0 : ZMod 4)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [mg, hm'0]
      rfl
    have hpos : 0 < c4 0 := Finset.card_pos.mpr ⟨i0, hi0_mem⟩
    dsimp only [a0]
    exact_mod_cast hpos
  have ha1_nn : 0 ≤ a1 := Int.natCast_nonneg _
  have ha2_nn : 0 ≤ a2 := Int.natCast_nonneg _
  have ha3_nn : 0 ≤ a3 := Int.natCast_nonneg _
  -- Rewrite the 4x4 determinant
  have hM4_eq : Matrix.det (fun h j : Multiplicative (ZMod 4) =>
      ((univ.filter (fun i : Fin p => h * mg i = j)).card : ℤ)) =
      Matrix.det !![a0, a1, a2, a3; a3, a0, a1, a2; a2, a3, a0, a1; a1, a2, a3, a0] := by
    let M4 : Matrix (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ℤ :=
      fun h j => ((univ.filter (fun i : Fin p => h * mg i = j)).card : ℤ)
    change M4.det = _
    rw [← Matrix.det_reindex_self e4 M4]
    congr 1
    ext r c
    have hfilt : ∀ (h j : Multiplicative (ZMod 4)),
        (univ.filter (fun i : Fin p => h * mg i = j)).card =
        c4 (Multiplicative.toAdd j - Multiplicative.toAdd h) := by
      intro h j
      dsimp only [c4]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hij
        have := congrArg Multiplicative.toAdd hij
        simp only [toAdd_mul] at this
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        exact eq_sub_of_add_eq' this
      · intro hij
        have := congrArg Multiplicative.toAdd hij
        simp only [toAdd_ofAdd] at this
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, this, add_sub_cancel]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    dsimp only [M4]
    rw [hfilt]
    fin_cases r <;> fin_cases c <;> rfl
  rw [hM4_eq, det_circ4, hsum] at hdet4
  have hp_dvd_prod : (p : ℤ) ∣ (a0 - a1 + a2 - a3) * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) := by
    rcases hdet4 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h1 : (p : ℤ) * ((a0 - a1 + a2 - a3) * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2)) = (p : ℤ) * ((p : ℤ) * k) := by
      linarith [show (p : ℤ) * (a0 - a1 + a2 - a3) * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) =
        (p : ℤ) * ((a0 - a1 + a2 - a3) * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2)) by ring,
        show (p : ℤ) ^ 2 * k = (p : ℤ) * ((p : ℤ) * k) by ring]
    exact mul_left_cancel₀ hpz h1
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha0_eq_p : a0 = (p : ℤ) := by
    rcases hp_prime_int.dvd_or_dvd hp_dvd_prod with hlin | hsq
    · -- Case A: p | a0 - a1 + a2 - a3
      have h13_zero : a1 = 0 ∧ a3 = 0 := by
        rcases hlin with ⟨t, ht⟩
        have hlt1 : -(p : ℤ) < a0 - a1 + a2 - a3 := by linarith
        have hle2 : a0 - a1 + a2 - a3 ≤ (p : ℤ) := by linarith
        have ht_ge : 0 ≤ t := by nlinarith
        have ht_le : t ≤ 1 := by nlinarith
        have ht_cases : t = 0 ∨ t = 1 := by omega
        rcases ht_cases with rfl | rfl
        · omega
        · constructor <;> linarith
      have hc1 : c4 1 = 0 := by
        have h : (c4 1 : ℤ) = 0 := h13_zero.1
        exact_mod_cast h
      have hc3 : c4 3 = 0 := by
        have h : (c4 3 : ℤ) = 0 := h13_zero.2
        exact_mod_cast h
      -- Apply hypothesis with G = Multiplicative (ZMod 2)
      let mg2 : Fin p → Multiplicative (ZMod 2) := fun i =>
        if (Multiplicative.toAdd (mg i)).val = 0 then Multiplicative.ofAdd (0 : ZMod 2)
        else Multiplicative.ofAdd (1 : ZMod 2)
      have hmg_only02 : ∀ i, mg i = Multiplicative.ofAdd (0 : ZMod 4) ∨ mg i = Multiplicative.ofAdd (2 : ZMod 4) := by
        intro i
        have hne1 : mg i ≠ Multiplicative.ofAdd (1 : ZMod 4) := by
          intro h
          have : i ∈ univ.filter (fun j : Fin p => mg j = Multiplicative.ofAdd (1 : ZMod 4)) := by simp [h]
          have hpos : 0 < c4 1 := Finset.card_pos.mpr ⟨i, this⟩
          omega
        have hne3 : mg i ≠ Multiplicative.ofAdd (3 : ZMod 4) := by
          intro h
          have : i ∈ univ.filter (fun j : Fin p => mg j = Multiplicative.ofAdd (3 : ZMod 4)) := by simp [h]
          have hpos : 0 < c4 3 := Finset.card_pos.mpr ⟨i, this⟩
          omega
        rcases h : mg i with val
        fin_cases val
        · left; rfl
        · exact absurd h hne1
        · right; rfl
        · exact absurd h hne3
      have hmg2_spec : ∀ i, rot2 (mg2 i) = m' i := by
        intro i
        rw [← hmg_spec i]
        rcases hmg_only02 i with h0 | h2
        · dsimp only [mg2]; rw [h0]; rfl
        · dsimp only [mg2]; rw [h2]; rfl
      have hdet2 := hdet (Multiplicative (ZMod 2)) rot2 rot2_one rot2_mul mg2 v'
        (fun i => by simpa [hmg2_spec] using hsub' i)
        (fun i j hij => by simpa [hmg2_spec] using hdisj' i j hij)
        (fun z hz => by simpa [hmg2_spec] using hcov' z hz)
      have hM2_eq : Matrix.det (fun h j : Multiplicative (ZMod 2) =>
          ((univ.filter (fun i : Fin p => h * mg2 i = j)).card : ℤ)) =
          Matrix.det !![a0, a2; a2, a0] := by
        let M2 : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℤ :=
          fun h j => ((univ.filter (fun i : Fin p => h * mg2 i = j)).card : ℤ)
        change M2.det = _
        rw [← Matrix.det_reindex_self e2 M2]
        congr 1
        ext r c
        have h0_eq : (univ.filter (fun i : Fin p => mg2 i = Multiplicative.ofAdd (0 : ZMod 2))).card = c4 0 := by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hmg_only02 i with h0 | h2
          · dsimp only [mg2]; rw [h0]; decide
          · dsimp only [mg2]; rw [h2]; decide
        have h1_eq : (univ.filter (fun i : Fin p => mg2 i = Multiplicative.ofAdd (1 : ZMod 2))).card = c4 2 := by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hmg_only02 i with h0 | h2
          · dsimp only [mg2]; rw [h0]; decide
          · dsimp only [mg2]; rw [h2]; decide
        have hfilt2 : ∀ (h j : Multiplicative (ZMod 2)),
            (univ.filter (fun i : Fin p => h * mg2 i = j)).card =
            (univ.filter (fun i : Fin p => mg2 i = Multiplicative.ofAdd (Multiplicative.toAdd j - Multiplicative.toAdd h))).card := by
          intro h j
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hij
            have := congrArg Multiplicative.toAdd hij
            simp only [toAdd_mul] at this
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd]
            exact eq_sub_of_add_eq' this
          · intro hij
            have := congrArg Multiplicative.toAdd hij
            simp only [toAdd_ofAdd] at this
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, this, add_sub_cancel]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply]
        dsimp only [M2]
        rw [hfilt2]
        fin_cases r <;> fin_cases c
        · exact congrArg (Nat.cast : ℕ → ℤ) h0_eq
        · exact congrArg (Nat.cast : ℕ → ℤ) h1_eq
        · exact congrArg (Nat.cast : ℕ → ℤ) h1_eq
        · exact congrArg (Nat.cast : ℕ → ℤ) h0_eq
      rw [hM2_eq, det_circ2] at hdet2
      have ha02_sum : a0 + a2 = (p : ℤ) := by linarith [h13_zero.1, h13_zero.2]
      rw [ha02_sum] at hdet2
      have hp_dvd_sub : (p : ℤ) ∣ a0 - a2 := by
        rcases hdet2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have h1 : (p : ℤ) * (a0 - a2) = (p : ℤ) * ((p : ℤ) * k) := by
          linarith [show (p : ℤ) ^ 2 * k = (p : ℤ) * ((p : ℤ) * k) by ring]
        exact mul_left_cancel₀ hpz h1
      rcases hp_dvd_sub with ⟨t, ht⟩
      have hlt1 : -(p : ℤ) < a0 - a2 := by linarith
      have hle2 : a0 - a2 ≤ (p : ℤ) := by linarith
      have ht_ge : 0 ≤ t := by nlinarith
      have ht_le : t ≤ 1 := by nlinarith
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl
      · omega
      · linarith
    · -- Case B: p | (a0 - a2)^2 + (a1 - a3)^2
      obtain ⟨hd02, hd13⟩ := dvd_sq_add_sq_of_mod_four hp hp4 hsq
      have h13_eq : a1 = a3 := by
        rcases hd13 with ⟨t, ht⟩
        have hlt1 : -(p : ℤ) < a1 - a3 := by linarith
        have hlt2 : a1 - a3 < (p : ℤ) := by linarith
        have ht0 : t = 0 := by nlinarith
        subst ht0
        linarith
      rcases hd02 with ⟨t, ht⟩
      have hlt1 : -(p : ℤ) < a0 - a2 := by linarith
      have hle2 : a0 - a2 ≤ (p : ℤ) := by linarith
      have ht_ge : 0 ≤ t := by nlinarith
      have ht_le : t ≤ 1 := by nlinarith
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl
      · omega
      · linarith
  -- Now a0 = p, so all m' i = ⟨false, false, false⟩
  have hall_id : ∀ i : Fin p, m' i = ⟨false, false, false⟩ := by
    have hc0 : c4 0 = p := by
      have h : (c4 0 : ℤ) = (p : ℤ) := ha0_eq_p
      exact_mod_cast h
    have hfilt_univ : univ.filter (fun i : Fin p => mg i = Multiplicative.ofAdd (0 : ZMod 4)) = univ := by
      apply Finset.eq_univ_of_card
      simpa [c4] using hc0
    intro i
    have hi : i ∈ univ.filter (fun j : Fin p => mg j = Multiplicative.ofAdd (0 : ZMod 4)) := by
      rw [hfilt_univ]; exact Finset.mem_univ i
    have hmg_i : mg i = Multiplicative.ofAdd (0 : ZMod 4) := (Finset.mem_filter.mp hi).2
    rw [← hmg_spec i, hmg_i]
    rfl
  -- Apply hypothesis with G = Unit
  have hdet1 := hdet Unit (fun _ => ⟨false, false, false⟩) rfl (fun _ _ => rfl)
    (fun _ => ()) v'
    (fun i => by simpa [hall_id i] using hsub' i)
    (fun i j hij => by simpa [hall_id i, hall_id j] using hdisj' i j hij)
    (fun z hz => by
      obtain ⟨i, hi⟩ := hcov' z hz
      exact ⟨i, by simpa [hall_id i] using hi⟩)
  let M1 : Matrix Unit Unit ℤ := fun h j => ((univ.filter (fun i : Fin p => h * () = j)).card : ℤ)
  change (p : ℤ) ^ 2 ∣ M1.det at hdet1
  rw [Matrix.det_unique] at hdet1
  dsimp only [M1] at hdet1
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hdet1
  have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by exact_mod_cast hp.pos) hdet1
  nlinarith

