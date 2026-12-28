import OMAReductions.R_oeis_a131627_R1

-- Reduction oeis-a131627.R1.H2.R2
-- Credit: @kumagi
-- Source: https://oeis.org/A131627

/-!
# A growing suffix test for powers of three

For P = 500·10^m, the numbers 3^k on any P consecutive exponents
have an exact product distribution on decimal positions 4 through m+3,
independent of the low four positions. Position zero is the units place.
Theorem `digit_sieve` allows a different set of digits at each position and counts
leading zeros when padding a suffix.

The special case `exact_count` leaves exactly 307·9^m candidates for
avoiding one. This gives the unconditional interval estimate `sparse`
for the full decimal expansion, with exponent 21/22.

For exponents in (P,10P], two additional estimates would suffice.
The first asks for a lower bound on the aggregate number of ones,
capped at two per candidate to prevent concentration. It implies
halving at each test until fewer than 32 candidates remain.
The second excludes long gaps between eliminations for a small set.
Theorem `witness` gives a logarithmic bound conditional on these estimates.
Both estimates are open.
-/

namespace OMA.R_oeis_a131627_R1_H2_R2

open Finset

private theorem linear (b n t : ℕ) (h : n ∣ b*b) :
    (1+b)^t ≡ 1+b*t [MOD n] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul_right (1+b)).trans
    rw [show (1+b*t)*(1+b) = 1+b*(t+1)+b*b*t by ring]
    have hv : b*b*t ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)
    simpa using hv.add_left (1+b*(t+1))

private theorem lift_ten (x D : ℕ) (hD : 100 ∣ D) (hd : 1 < D)
    (h : x ≡ 1+D [MOD D*10]) : x^10 ≡ 1+D*10 [MOD D*10*10] := by
  have hr : x % (D*10) = 1+D := by
    exact (show x % (D*10) = (1+D) % (D*10) from h).trans (Nat.mod_eq_of_lt (by omega))
  let y := 1+10*(x/(D*10))
  have hx : x = 1 + D*y := by
    have hh := Nat.mod_add_div x (D*10)
    rw [hr] at hh
    unfold y
    linear_combination -hh
  calc
    x^10 = (1+D*y)^10 := congrArg (· ^ 10) hx
    _ ≡ 1+D*y*10 [MOD D*10*10] := by
      apply linear
      obtain ⟨u,hu⟩ := hD
      refine ⟨u*y*y, ?_⟩
      rw [hu]; ring
    _ ≡ 1+D*10 [MOD D*10*10] := by
      have he : 1+D*y*10 = 1+D*10 + D*10*10*(x/(D*10)) := by unfold y; ring
      rw [he]
      simp [Nat.ModEq]

-- Multiplying the shift by ten promotes the first differing place by one.
theorem shift (m : ℕ) :
    3^(500*10^m) ≡ 1+10^(m+4) [MOD 10^(m+4)*10] := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have h : 100 ∣ 10^(m+4) :=
      pow_dvd_pow 10 (show 2 ≤ m+4 by omega)
    have hh := lift_ten _ _ h (by norm_num) ih
    rw [pow_succ (10:ℕ) m, ← mul_assoc, pow_mul (3:ℕ) (500*10^m) 10, show m+1+4 = m+4+1 by omega, pow_succ (10:ℕ) (m+4)]
    exact hh

-- As j goes from 0 to 9 the next digit runs through all residues because
-- the coefficient 3^k is coprime to ten. The lower digits stay fixed.
theorem next_digit (m k j : ℕ) :
    3^(k + 500*10^m*j) / 10^(m+4) % 10 = (3^k / 10^(m+4) + 3^k*j) % 10 := by
  let D := 10^(m+4)
  have hd : 10 ∣ D := dvd_pow_self 10 (by omega)
  have ht : 3^(k + 500*10^m*j) ≡ 3^k + D*(3^k*j) [MOD D*10] := by
    rw [pow_add, pow_mul (3:ℕ) (500*10^m) j]
    have h := ((shift m).pow j).trans (linear D (D*10) j (Nat.mul_dvd_mul_left _ hd))
    rw [show 3^k + D*(3^k*j) = 3^k*(1+D*j) by ring]
    exact h.mul_left _
  have hh := congrArg (fun a => a / D) (show _ % (D*10) = _ % (D*10) from ht)
  simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (by unfold D; positivity : 0 < D)] at hh
  exact hh

private theorem low_digit (m k j i : ℕ) (hi : i < m+4) :
    3^(k+500*10^m*j) / 10^i % 10 = 3^k / 10^i % 10 := by
  have hd : 10^i*10 ∣ 10^(m+4) := by
    rw [← pow_succ]; exact pow_dvd_pow _ hi
  have h : 3^(500*10^m) ≡ 1 [MOD 10^(m+4)] := by
    have hv := (shift m).of_dvd (dvd_mul_right (10^(m+4)) 10)
    simpa [Nat.ModEq] using hv
  have hh : 3^(k+500*10^m*j) ≡ 3^k [MOD 10^i*10] := by
    rw [pow_add, pow_mul (3:ℕ) (500*10^m) j]
    simpa using ((h.pow j).mul_left (3^k)).of_dvd hd
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (3^k)]
  exact congrArg (fun a => a / 10^i) hh

private theorem ten_sum (a k : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range 10, f ((a+3^k*j) % 10)) = ∑ j ∈ range 10, f j := by
  let g (j : ℕ) := (a+3^k*j)%10
  have hm : ∀ j ∈ range 10, g j ∈ range 10 :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  have hin : Set.InjOn g (range 10) := by
    intro x hx y hy he
    have h : x ≡ y [MOD 10] :=
      Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 10 3 by decide).pow_right k)
        (Nat.ModEq.add_left_cancel' a he)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx),
      Nat.mod_eq_of_lt (mem_range.mp hy)] using h
  have hr : (range 10).image g = range 10 := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hm
    · exact (card_image_of_injOn hin).ge
  calc
    _ = ∑ j ∈ (range 10).image g, f j := (sum_image hin).symm
    _ = _ := by rw [hr]

private theorem children (Q : ℕ → ℕ → Prop) [DecidableRel Q] (m k : ℕ) :
    (∑ j ∈ range 10, if ∀ i ∈ range (m+4+1), Q i (3^(k+500*10^m*j) / 10^i % 10)
        then 1 else 0 : ℕ) =
      ((range 10).filter (Q (m+4))).card *
        (if ∀ i ∈ range (m+4), Q i (3^k / 10^i % 10) then 1 else 0) := by
  have he (j : ℕ) :
      (∀ i ∈ range (m+4+1), Q i (3^(k+500*10^m*j) / 10^i % 10)) ↔
      Q (m+4) ((3^k / 10^(m+4) + 3^k*j) % 10) ∧
        (∀ i ∈ range (m+4), Q i (3^k / 10^i % 10)) := by
    rw [range_add_one, forall_mem_insert, next_digit]
    apply and_congr_right
    intro _
    exact forall_congr' fun i => forall_congr' fun hi => by rw [low_digit m k j i (mem_range.mp hi)]
  split_ifs with h
  · rw [mul_one, card_filter]
    refine Eq.trans ?_ (ten_sum (3^k / 10^(m+4)) k
      (fun x => if Q (m+4) x then 1 else 0))
    apply sum_congr rfl
    intro j _
    exact if_congr ((he j).trans (and_iff_left h)) rfl rfl
  · rw [mul_zero]
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h' => h ((he j).mp h').2)

private theorem blocks (f : ℕ → ℕ) (a n b : ℕ) :
    (∑ k ∈ range (n*b), f (a+k)) = ∑ i ∈ range n, ∑ j ∈ range b, f (a+i+n*j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [show a+(n*b+i) = a+i+n*b by omega])

private theorem base (Q : ℕ → ℕ → Prop) [DecidableRel Q] (a : ℕ) :
    ((range 500).filter fun k => ∀ i ∈ range 4, Q i (3^(a+k) / 10^i % 10)).card =
    ((range 500).filter fun k => ∀ i ∈ range 4, Q i (3^k / 10^i % 10)).card := by
  induction a with
  | zero => simp only [zero_add]
  | succ a ih =>
    let f (k : ℕ) : ℕ := if ∀ i ∈ range 4, Q i (3^k / 10^i % 10) then 1 else 0
    have he : f (a+500) = f a := by
      apply if_congr _ rfl rfl
      exact forall_congr' fun i => forall_congr' fun hi => by
        rw [show 3^(a+500) / 10^i % 10 = 3^a / 10^i % 10 from
          low_digit 0 a 1 i (mem_range.mp hi)]
    simp only [card_filter] at ih ⊢
    have h := sum_range_add (fun k => f (a+k)) 1 500
    rw [add_comm 1 500, sum_range_succ, sum_range_one, add_zero, he] at h
    change (∑ k ∈ range 500, f (a+k)) = ∑ k ∈ range 500, f k at ih
    rw [ih] at h
    simp only [← add_assoc] at h
    change (∑ k ∈ range 500, f (a+1+k)) = ∑ k ∈ range 500, f k
    omega

/-- Exact distribution for arbitrary position-dependent restrictions on the
padded decimal suffix. Positions 4 through m+3 are independent uniform digits,
also independent of the low four digits. The latter have a period of 500. -/
theorem digit_sieve (Q : ℕ → ℕ → Prop) [DecidableRel Q] (a m : ℕ) :
    ((range (500*10^m)).filter fun k =>
      ∀ i ∈ range (m+4), Q i (3^(a+k) / 10^i % 10)).card =
    ((range 500).filter fun k => ∀ i ∈ range 4, Q i (3^k / 10^i % 10)).card *
      ∏ j ∈ range m, ((range 10).filter (Q (j+4))).card := by
  induction m with
  | zero => simpa only [pow_zero, mul_one, zero_add, range_zero, prod_empty] using base Q a
  | succ m ih =>
    rw [card_filter] at ih ⊢
    rw [pow_succ (10:ℕ), ← mul_assoc, show m+1+4 = m+4+1 by omega]
    rw [blocks (fun k => if ∀ i ∈ range (m+4+1), Q i (3^k / 10^i % 10) then 1 else 0) a
      (500*10^m) 10]
    simp_rw [children]
    rw [← mul_sum, ih, prod_range_succ]
    ring

set_option maxHeartbeats 1000000 in
private theorem initial :
    ((range 500).filter fun k => ∀ i ∈ range 4, 3^k / 10^i % 10 ≠ 1).card = 307 := by
  decide +kernel

/-- Exact count on every translated interval, with a growing suffix. -/
theorem exact_count (a m : ℕ) :
    ((range (500*10^m)).filter fun k =>
      ∀ i ∈ range (m+4), 3^(a+k) / 10^i % 10 ≠ 1).card = 307*9^m := by
  have hc : ((range 10).filter fun x => x ≠ 1).card = 9 := by decide
  simpa only [initial, hc, prod_const, card_range] using digit_sieve (fun _ x => x ≠ 1) a m

private theorem hit {k i : ℕ} (h : 3^k / 10^i % 10 = 1) :
    1 ∈ Nat.digits 10 (3^k) := by
  rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD] at h
  cases he : (Nat.digits 10 (3^k))[i]? with
  | none => rw [he] at h; contradiction
  | some x =>
    have hx : x = 1 := by rw [he] at h; exact h
    exact List.mem_of_getElem? (he.trans (congrArg some hx))

/-- Unconditional uniform power saving for the full exceptional set, in any
interval of length n at least 500. Here 9^22 < 10^21. -/
theorem sparse (a n : ℕ) (hn : 500 ≤ n) :
    ((range n).filter fun k => 1 ∉ Nat.digits 10 (3^(a+k))).card ^ 22 ≤
    2763^22 * (n/500)^21 := by
  let m := Nat.log 10 (n/500)
  have hl : 10^m ≤ n/500 := Nat.pow_log_le_self 10 (by omega)
  have hu : n/500 < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hsub : ((range n).filter fun k => 1 ∉ Nat.digits 10 (3^(a+k))) ⊆
      ((range (500*10^(m+1))).filter fun k =>
        ∀ i ∈ range (m+1+4), 3^(a+k) / 10^i % 10 ≠ 1) := by
    intro k hk
    obtain ⟨hk, hh⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr ?_, fun i _ hi => hh (hit hi)⟩
    have := mem_range.mp hk
    omega
  have hc := card_le_card hsub
  rw [exact_count, pow_succ, show 307*(9^m*9) = 2763*9^m by ring] at hc
  refine (Nat.pow_le_pow_left hc 22).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  calc
    _ = (9^22)^m := by rw [← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ (10^21)^m := Nat.pow_le_pow_left (by decide) m
    _ = (10^m)^21 := by rw [← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ _ := Nat.pow_le_pow_left hl 21

private theorem decade (m : ℕ) :
    ((range (500*10^m*9)).filter fun k =>
      ∀ i ∈ range (m+4), 3^(500*10^m+1+k) / 10^i % 10 ≠ 1).card = 307*9^(m+1) := by
  rw [card_filter]
  let f (k : ℕ) := if ∀ i ∈ range (m+4), 3^k / 10^i % 10 ≠ 1 then 1 else 0
  have h (j : ℕ) : (∑ k ∈ range (500*10^m), f (500*10^m+1+k+500*10^m*j)) = 307*9^m := by
    have hh := exact_count (500*10^m+1+500*10^m*j) m
    rw [card_filter] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro k _
    rw [show 500*10^m+1+k+500*10^m*j = 500*10^m+1+500*10^m*j+k by omega]
  rw [blocks f (500*10^m+1) _ _, sum_comm]
  simp_rw [h]
  rw [sum_const, card_range, smul_eq_mul, pow_succ]
  ring

-- The decade is (P,10P] with P = 500*10^m. The indices k start at zero
-- and stand for exponents P+1+k. At depth d, S retains the indices whose
-- first d digits, starting at the units place, have avoided the digit one.

/-- While the population is large, ask for an average of at least one hit
in the next 32 positions, crediting at most two hits per exponent. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let P := 500*10^m
    ∀ j : ℕ, j < 4*m+7 →
      let d := m+4+32*j
      let S := (range (P*9)).filter fun k =>
        ∀ i ∈ range d, 3^(P+1+k) / 10^i % 10 ≠ 1
      32 ≤ S.card →
        S.card ≤ ∑ k ∈ S, min 2 (((Ico d (d+32)).filter fun i =>
          3^(P+1+k) / 10^i % 10 = 1).card)

/-- Once fewer than 32 candidates remain, ask for one hit anywhere
among them in the next 8(m+1) positions, whenever the set is nonempty. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let P := 500*10^m
    ∀ d : ℕ, m+4 ≤ d → d < m+4+32*(4*m+7)+31*(8*(m+1)) →
      let S := (range (P*9)).filter fun k =>
        ∀ i ∈ range d, 3^(P+1+k) / 10^i % 10 ≠ 1
      S.Nonempty → S.card < 32 →
        ∃ k ∈ S, ∃ i ∈ Ico d (d+8*(m+1)), 3^(P+1+k) / 10^i % 10 = 1

private theorem halve (S T : Finset ℕ) (w : ℕ → ℕ) (hst : T ⊆ S)
    (hw : ∀ k, w k ≤ 2) (hz : ∀ k ∈ T, w k = 0) (h : S.card ≤ ∑ k ∈ S, w k) :
    2*T.card ≤ S.card := by
  have ha : (∑ k ∈ S \ T, w k) ≤ (S.card-T.card)*2 := by
    calc
      _ ≤ ∑ _k ∈ S \ T, 2 := sum_le_sum fun k _ => hw k
      _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hst]
  rw [← sum_sdiff hst, sum_eq_zero hz] at h
  have := card_le_card hst
  omega

-- If every stage halved a population of 307·9^(m+1), fewer than 32
-- would remain by the end of 4m+7 stages.
private theorem limit (m : ℕ) : 307*9^(m+1) < 32*2^(4*m+7) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 4*(m+1)+7 = 4*m+7+4 by omega, pow_add 2 (4*m+7) 4, pow_succ 9 (m+1)]
    omega

private theorem thin (m : ℕ) (b : ℕ → ℕ) (b0 : b 0 = 307*9^(m+1))
    (drop : ∀ j < 4*m+7, 32 ≤ b j → 2*b (j+1) ≤ b j) :
    ∃ j ≤ 4*m+7, b j < 32 := by
  by_contra! hh
  have hb (j) (hj : j ≤ 4*m+7) : 2^j*b j ≤ 307*9^(m+1) := by
    induction j with
    | zero => simp [b0]
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (drop j hj (hh j (by omega)))).trans (ih (by omega))
  exact (limit m).not_ge ((Nat.mul_le_mul_right _ (hh _ le_rfl)).trans
    (by rw [mul_comm]; exact hb _ le_rfl))

/-- A conditional logarithmic bound on the position of a witness.
Neither estimate requires specifying a witness for a prescribed exponent. -/
theorem witness (bulk : H1) (tail : H2) (m : ℕ) (hm : 2 ≤ m)
    (k : ℕ) (hk : k < 500*10^m*9) :
    ∃ i < 377*m+476, 3^(500*10^m+1+k) / 10^i % 10 = 1 := by
  let P := 500*10^m
  let S (d : ℕ) := (range (P*9)).filter fun x =>
    ∀ i ∈ range d, 3^(P+1+x) / 10^i % 10 ≠ 1
  have mono {d e : ℕ} (h : d ≤ e) : S e ⊆ S d := by
    intro x hx
    obtain ⟨hx, hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, fun i hi => hf i (mem_range.mpr ((mem_range.mp hi).trans_le h))⟩
  have drop (j : ℕ) (hj : j < 4*m+7) (hs : 32 ≤ (S (m+4+32*j)).card) :
      2*(S (m+4+32*(j+1))).card ≤ (S (m+4+32*j)).card := by
    let d := m+4+32*j
    let w (x : ℕ) := min 2 (((Ico d (d+32)).filter fun i =>
      3^(P+1+x) / 10^i % 10 = 1).card)
    refine halve _ _ w (mono (by omega)) (fun _ => min_le_left _ _) ?_ (bulk m hm j hj hs)
    intro x hx
    have he : ((Ico d (d+32)).filter fun i => 3^(P+1+x) / 10^i % 10 = 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      have hu := (mem_Ico.mp hi).2
      exact (mem_filter.mp hx).2 i (mem_range.mpr (by unfold d at hu; omega)) he
    unfold w
    rw [he]; simp
  obtain ⟨r, hr, hs⟩ := thin m (fun j => (S (m+4+32*j)).card)
    (by simpa [S,P] using decade m) drop
  let b := m+4+32*r
  let L := 8*(m+1)
  by_contra! hbad
  have survive (d : ℕ) (hd : d ≤ 377*m+476) : k ∈ S d :=
    mem_filter.mpr ⟨mem_range.mpr hk, fun i hi => hbad i ((mem_range.mp hi).trans_le hd)⟩
  have dec (j : ℕ) (hj : j < 31) :
      (S (b+L*(j+1))).card < (S (b+L*j)).card := by
    let d := b+L*j
    have h1 : m+4 ≤ d := by dsimp [d,b]; omega
    have h2 : d < m+4+32*(4*m+7)+31*(8*(m+1)) := by
      have hmul := Nat.mul_lt_mul_of_pos_left hj (show 0 < L by unfold L; omega)
      rw [mul_comm L 31] at hmul
      dsimp [d,b,L] at *
      omega
    have h3 : (S d).card < 32 := lt_of_le_of_lt (card_le_card (mono
      (show m+4+32*r ≤ d by unfold d b; omega))) hs
    obtain ⟨x,hx,i,hi,he⟩ := tail m hm d h1 h2 ⟨k,survive d (by omega)⟩ h3
    rw [Nat.mul_succ, ← add_assoc]
    refine card_lt_card ⟨mono (by omega), fun h => ?_⟩
    exact (mem_filter.mp (h hx)).2 i (mem_range.mpr (mem_Ico.mp hi).2) he
  have bound (j : ℕ) (hj : j ≤ 31) : (S (b+L*j)).card+j ≤ 31 := by
    induction j with
    | zero =>
      rw [mul_zero, add_zero, add_zero]
      exact Nat.le_of_lt_succ hs
    | succ j ih =>
      have := dec j hj
      have := ih (by omega)
      omega
  have hp := card_pos.mpr (show (S (b+L*31)).Nonempty from
    ⟨k,survive _ (by unfold b L; omega)⟩)
  have hn := bound 31 le_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a131627_R1.H2 := by
  intro bulk tail n hn
  let m := Nat.log 10 ((n-1)/500)
  have hm : 2 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 10) (by omega)
  have hl : 10^m ≤ (n-1)/500 := Nat.pow_log_le_self 10 (by omega)
  have hu : (n-1)/500 < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  let k := n-(500*10^m+1)
  have hk : k < 500*10^m*9 := by unfold k; omega
  obtain ⟨i,_,he⟩ := witness bulk tail m hm k hk
  rw [show 500*10^m+1+k = n by unfold k; omega] at he
  exact hit he

end OMA.R_oeis_a131627_R1_H2_R2
