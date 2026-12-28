import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1

-- Reduction Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H1.R1.H1.R1 of step Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1_H1_R1

open OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1 (cut_shape reciprocal_data price_mono)

/- Give each visible gap one unit per whole multiple of its short edge.
A side strip with integer aspect w below 48 needs 48-w more units.
Measure entry into visibility using an integer bin j of width 1/8.
For e ≥ 10 a single upper endpoint covers each doubling. Starting with
the endpoint 786432 count every positive strip of low aspect on entry,
with no condition on when its short edge becomes visible. -/
def H1 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d : ℕ → ℚ := fun i => (cut i).1 - p i
    let w : ℕ → ℕ := fun i => ⌊max (d i) (p (i+1)) / min (d i) (p (i+1))⌋₊
    let j : ℕ → ℕ := fun i => ⌊8*p (i+1)/d i⌋₊
    let debit := fun m i : ℕ =>
      if 0 < d i ∧ (786432 ≤ m ∨ j i*(i+2) ≤ 8*(m+1)) then 48-w i else 0
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e → (10 ≤ e → r = 48) →
    let m := r * 2^e
    let h := if e < 10 then m else 2*m
    10880 < m → (∑ i ∈ Finset.range h, debit h i) ≤ m/2 + 4000

/- Elongated strips give extra units. A strip at least 63 times the
incoming height contributes its whole aspect. For e ≥ 12 use only
six lower endpoints per doubling, allowing for seven more samples. -/
def H2 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d : ℕ → ℚ := fun i => (cut i).1 - p i
    let w : ℕ → ℕ := fun i => ⌊max (d i) (p (i+1)) / min (d i) (p (i+1))⌋₊
    let j : ℕ → ℕ := fun i => ⌊8*p (i+1)/d i⌋₊
    let excess := fun m i : ℕ =>
      if 63*p (i+1) ≤ d i then w i else
      if 0 < d i ∧ (j i+1)*(i+2) ≤ 8*(m+1) then w i-48 else 0
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e → (12 ≤ e → r % 8 = 0) →
    let l := r * 2^e
    let b := (if e < 12 then r else r+7) * 2^e
    10880 < l → b/2 + (b-196608)/32 ≤
      (∑ i ∈ Finset.range l, excess l i) + min 1280 (512+l/24) + 3681

/- Compare the final supply of units with those gained by turning
the main remainder. This estimate does not classify side strips. -/
def H3 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e →
    let n := r * 2^e
    10880 < n →
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let turn : ℕ → ℕ := fun i =>
      if p n ≤ u i ∧ u i < (cut i).1 then ⌊(cut i).1 / u i⌋₊ else 0
    let value : ℚ × ℚ → ℕ := fun z => if p n ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
    let total : ℕ → ℕ := fun k => ((Multiset.ofList (gaps k)).map value).sum
    total n + min 1280 (512+n/24) ≤ (∑ i ∈ Finset.range n, turn i) + (n-196608)/32

/-- At width t, turning the main rectangle starts a new contribution.
Without a turn the old integer aspect can fall by at most one. -/
lemma turn_bound (a b y t : ℚ) (ht : 0 < t) (hy : t ≤ y) (ha : y ≤ a) :
    let u := b-y
    let value : ℚ × ℚ → ℕ := fun z => if t ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
    let turn := if t ≤ u ∧ u < a then ⌊a / u⌋₊ else 0
    value (a,b) + turn ≤ 1 + value (min a u,max a u) := by
  intro u value turn
  have at' : t ≤ a := hy.trans ha
  have ap : 0 < a := ht.trans_le at'
  have E : b = u + y := by unfold u; ring
  dsimp only [value, turn]
  rw [if_pos at']
  by_cases hu : u < a
  · have low : ⌊b/a⌋₊ ≤ 1 := by
      by_cases h : 0 ≤ b/a
      · have cmp : ⌊b/a⌋₊ < 2 := by
          rw [Nat.floor_lt h, div_lt_iff₀ ap]
          norm_num
          linarith
        omega
      · rw [Nat.floor_of_nonpos (le_of_not_ge h)]
        omega
    rw [min_eq_right hu.le, max_eq_left hu.le]
    simp only [hu, and_true]
    omega
  · have le := le_of_not_gt hu
    have nneg : 0 ≤ u/a := div_nonneg (ap.le.trans le) ap.le
    have cmp : b/a ≤ u/a+1 := by
      rw [E, add_div]
      exact add_le_add_right ((div_le_one ap).mpr ha) _
    have h := Nat.floor_mono cmp
    rw [Nat.floor_add_one nneg] at h
    rw [min_eq_left le, max_eq_right le, if_pos at', if_neg (fun c => hu c.2)]
    omega

lemma two_children (a b x y t : ℚ) (ht : 0 < t) (hy : t ≤ y) (ha : y ≤ a) :
    let u := b-y
    let value : ℚ × ℚ → ℕ := fun z => if t ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
    let side := if t ≤ x then ⌊max x y / min x y⌋₊ else 0
    let turn := if t ≤ u ∧ u < a then ⌊a / u⌋₊ else 0
    value (a,b) + (side + turn) ≤ 1 + value (min a u,max a u) + value (min x y,max x y) := by
  intro u value side turn
  have h : value (a,b) + turn ≤ 1 + value (min a u,max a u) := turn_bound a b y t ht hy ha
  have e : side = value (min x y,max x y) := by simp [side,value,hy]
  omega


lemma work_bound (n k : ℕ) (hk : k ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d : ℕ → ℚ := fun i => (cut i).1 - p i
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let side : ℕ → ℕ := fun i =>
      if p n ≤ d i then ⌊max (d i) (p (i+1)) / min (d i) (p (i+1))⌋₊ else 0
    let turn : ℕ → ℕ := fun i =>
      if p n ≤ u i ∧ u i < (cut i).1 then ⌊(cut i).1 / u i⌋₊ else 0
    let value : ℚ × ℚ → ℕ := fun z => if p n ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
    let total : ℕ → ℕ := fun k => ((Multiset.ofList (gaps k)).map value).sum
    1 + (∑ i ∈ Finset.range k, (side i + turn i)) ≤ k + total k := by
  intro p box best gaps cut d u side turn value total
  have ht : 0 < p n := by unfold p; positivity
  induction k with
  | zero =>
    have e : p n ≤ 1 := by unfold p; exact (div_le_one (by positivity)).mpr (by simp)
    have init : total 0 = 1 := by
      change value (1,1) + 0 = 1
      simp [value,e]
    simp [init]
  | succ k ih =>
    have prev := ih (by omega)
    rw [Finset.sum_range_succ]
    obtain ⟨_,_,hcase⟩ := cut_shape k
    rcases hcase with ⟨h0,h1,hg⟩|⟨_,ha,L,hl,hr⟩
    · change d k = 0 at h0
      change u k = 0 at h1
      change gaps (k+1) = gaps k at hg
      have eq : total (k+1) = total k := by unfold total; rw [hg]
      have ds : side k = 0 := by simp only [side,h0,if_neg (not_le.mpr ht)]
      have dt : turn k = 0 := by simp [turn,h1,not_le.mpr ht]
      omega
    · change Multiset.ofList (gaps k) = cut k ::ₘ L at hl
      change Multiset.ofList (gaps (k+1)) =
        box (cut k).1 (u k) ::ₘ box (d k) (p (k+1)) ::ₘ L at hr
      have hy : p n ≤ p (k+1) := price_mono hk
      have ya : p (k+1) ≤ (cut k).1 := (price_mono (Nat.le_succ k)).trans ha
      have unit : value (cut k) + (side k + turn k) ≤ 1 +
          value (box (cut k).1 (u k)) + value (box (d k) (p (k+1))) :=
        two_children (cut k).1 (cut k).2 (d k) (p (k+1)) (p n) ht hy ya
      have htick : total k + (side k + turn k) ≤ 1 + total (k+1) := by
        unfold total
        rw [hl,hr]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        omega
      omega

/-- Entry into the visible range is bracketed using the eighths of the
ratio of the short edge of the incoming rectangle to the strip width. -/
lemma entry_bracket {i n : ℕ} {d : ℚ} (hd : 0 < d) :
    let p : ℕ → ℚ := fun k => 1 / ((k:ℚ)+1)
    let j := ⌊8*p (i+1)/d⌋₊
    (p n ≤ d → j*(i+2) ≤ 8*(n+1)) ∧
    ((j+1)*(i+2) ≤ 8*(n+1) → p n ≤ d) := by
  intro p j
  have lo : (j : ℚ) ≤ 8*p (i+1)/d :=
    Nat.floor_le (by unfold p; positivity)
  have hi : 8*p (i+1)/d < (j:ℚ)+1 := Nat.lt_floor_add_one _
  have eq : p n ≤ d ↔ 8*p (i+1)/d * ((i:ℚ)+2) ≤ 8*((n:ℚ)+1) := by
    unfold p
    push_cast
    rw [show (i:ℚ)+1+1=(i:ℚ)+2 by ring]
    field_simp
  constructor
  · intro small
    have z := (mul_le_mul_of_nonneg_right lo (show 0 ≤ (i:ℚ)+2 by positivity)).trans (eq.mp small)
    exact_mod_cast z
  · intro h
    have z : ((j:ℚ)+1)*((i:ℚ)+2) ≤ 8*((n:ℚ)+1) := by exact_mod_cast h
    exact eq.mpr ((mul_le_mul_of_nonneg_right hi.le (by positivity)).trans z)

lemma charge_step {i n : ℕ} (lt : i < n) (d : ℚ) :
    let p : ℕ → ℚ := fun k => 1 / ((k:ℚ)+1)
    let y := p (i+1)
    let w := ⌊max d y / min d y⌋₊
    let j := ⌊8*y/d⌋₊
    let debit := if 0 < d ∧ (786432 ≤ n ∨ j*(i+2) ≤ 8*(n+1)) then 48-w else 0
    let excess := if 63*y ≤ d then w else
      if 0 < d ∧ (j+1)*(i+2) ≤ 8*(n+1) then w-48 else 0
    (if p n ≤ d ∧ d < 63*y then 48 else 0) + excess ≤
      (if p n ≤ d then w else 0) + debit := by
  intro p y w j debit excess
  have ht : 0 < p n := by dsimp [p]; positivity
  have hy : p n ≤ y := price_mono lt
  dsimp only [debit, excess]
  by_cases big : 63*y ≤ d
  · rw [if_pos big, if_neg (fun h => h.2.not_ge big), if_pos (by linarith : p n ≤ d)]
    omega
  rw [if_neg big]
  by_cases h : p n ≤ d
  · have hd := ht.trans_le h
    have he : j*(i+2) ≤ 8*(n+1) := (entry_bracket (i:=i) (n:=n) hd).1 h
    rw [if_pos h, if_pos (And.intro hd (Or.inr he)), if_pos (And.intro h (lt_of_not_ge big))]
    split <;> omega
  · have miss : ¬ (0 < d ∧ (j+1)*(i+2) ≤ 8*(n+1)) :=
      fun a => h ((entry_bracket (i:=i) (n:=n) a.1).2 a.2)
    rw [if_neg h, if_neg miss, if_neg (fun c => h c.1)]
    omega


/-- At an intermediate width, the two ends of a time interval
suffice for the two sums. -/
lemma account (n l h : ℕ) (hl : l ≤ n) (hh : n ≤ h) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d : ℕ → ℚ := fun i => (cut i).1 - p i
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let turn : ℕ → ℕ := fun i =>
      if p n ≤ u i ∧ u i < (cut i).1 then ⌊(cut i).1 / u i⌋₊ else 0
    let value : ℚ × ℚ → ℕ := fun z => if p n ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
    let total : ℕ → ℕ := fun k => ((Multiset.ofList (gaps k)).map value).sum
    let w : ℕ → ℕ := fun i => ⌊max (d i) (p (i+1)) / min (d i) (p (i+1))⌋₊
    let j : ℕ → ℕ := fun i => ⌊8*p (i+1)/d i⌋₊
    let debit := fun m i : ℕ =>
      if 0 < d i ∧ (786432 ≤ m ∨ j i*(i+2) ≤ 8*(m+1)) then 48-w i else 0
    let excess := fun m i : ℕ =>
      if 63*p (i+1) ≤ d i then w i else
      if 0 < d i ∧ (j i+1)*(i+2) ≤ 8*(m+1) then w i-48 else 0
    let middle := fun i : ℕ => p n ≤ d i ∧ d i < 63*p (i+1)
    1 + 48*((Finset.range n).filter (fun i => middle i)).card + (∑ i ∈ Finset.range l, excess l i) +
      (∑ i ∈ Finset.range n, turn i) ≤ n + total n + ∑ i ∈ Finset.range h, debit h i := by
  intro p box best gaps cut d u turn value total w j debit excess middle
  let side : ℕ → ℕ := fun i => if p n ≤ d i then w i else 0
  have hcost : 1 + (∑ i ∈ Finset.range n, (side i + turn i)) ≤ n + total n :=
    work_bound n n le_rfl
  rw [Finset.sum_add_distrib] at hcost
  have hweights : (∑ i ∈ Finset.range n, ((if middle i then 48 else 0) + excess n i)) ≤
      ∑ i ∈ Finset.range n, (side i + debit n i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact charge_step (Finset.mem_range.mp hi) (d i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_comm] at hweights
  have hp : (∑ i ∈ Finset.range n, debit n i) ≤ ∑ i ∈ Finset.range h, debit h i := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hh) (f := debit h))
    apply Finset.sum_le_sum
    intro i _
    dsimp only [debit]
    split
    · next hc =>
        have hch : 786432 ≤ h ∨ j i*(i+2) ≤ 8*(h+1) := by
          rcases hc.2 with v|v <;> omega
        rw [if_pos (And.intro hc.1 hch)]
    · exact Nat.zero_le _
  have hs : (∑ i ∈ Finset.range l, excess l i) ≤ ∑ i ∈ Finset.range n, excess n i := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hl) (f := excess n))
    apply Finset.sum_le_sum
    intro i _
    dsimp only [excess]
    split
    · exact le_rfl
    · split
      · next hc => rw [if_pos (And.intro hc.1 (hc.2.trans (by omega)))]
      · exact Nat.zero_le _
  omega
/-- At large scales the upper cost is needed at just one right endpoint
per doubling. The lower contribution is needed at six left endpoints. -/
lemma high_sample (P : ℕ → ℕ)
    (A : ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e → (10 ≤ e → r = 48) →
      let m := r * 2^e
      10880 < m → P (if e < 10 then m else 2*m) ≤ m/2 + 4000)
    (r e : ℕ) (hr : 48 ≤ r) (hr' : r < 96) (he : 5 ≤ e)
    (hn : 10880 < r*2^e) :
    ∃ h : ℕ, r*2^e ≤ h ∧ P h ≤ (r*2^e)/2 + 4000 := by
  by_cases h : e < 10
  · have t := A r e hr hr' he (by omega) hn
    rw [if_pos h] at t
    exact ⟨_,le_rfl,t⟩
  · have hb : 2^10 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 10880 < 48*2^e := by omega
    have t := A 48 e (by decide) (by decide) he (fun _ => rfl) hm
    rw [if_neg h] at t
    have low := Nat.mul_le_mul_right (2^e) hr
    have high := Nat.mul_le_mul_right (2^e) hr'.le
    exact ⟨2*(48*2^e),by omega,by omega⟩

lemma low_sample (S : ℕ → ℕ)
    (B : ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e → (12 ≤ e → r % 8 = 0) →
      let l := r * 2^e
      let b := (if e < 12 then r else r+7) * 2^e
      10880 < l → b/2 + (b-196608)/32 ≤ S l + min 1280 (512+l/24) + 3681)
    (r e : ℕ) (hr : 48 ≤ r) (hr' : r < 96) (he : 5 ≤ e)
    (hn : 10880 < r*2^e) :
    let n := r*2^e
    ∃ l : ℕ, l ≤ n ∧ n/2 + (n-196608)/32 ≤ S l + min 1280 (512+n/24) + 3681 := by
  intro n
  by_cases h : e < 12
  · have t := B r e hr hr' he (by omega) hn
    rw [if_pos h] at t
    exact ⟨n,le_rfl,t⟩
  · let q := r / 8 * 8
    have hq : 48 ≤ q := by unfold q; omega
    have hqr : q ≤ r := by unfold q; omega
    have hrq : r ≤ q+7 := by unfold q; omega
    have hb : 2^12 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) (by omega)
    have h48 := Nat.mul_le_mul_right (2^e) hq
    have hl : 10880 < q*2^e := by omega
    have t := B q e hq (hqr.trans_lt hr') he (by unfold q; omega) hl
    rw [if_neg h] at t
    have low : q*2^e ≤ n := Nat.mul_le_mul_right _ hqr
    have high : n ≤ (q+7)*2^e := Nat.mul_le_mul_right _ hrq
    exact ⟨q*2^e,low,by omega⟩
theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1.H1 := by
  intro A B C
  unfold OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1.H1
  intro p box best gaps cut r e hr hr' he n hn
  let d : ℕ → ℚ := fun i => (cut i).1 - p i
  let w : ℕ → ℕ := fun i => ⌊max (d i) (p (i+1)) / min (d i) (p (i+1))⌋₊
  let j : ℕ → ℕ := fun i => ⌊8*p (i+1)/d i⌋₊
  let debit := fun m i : ℕ =>
    if 0 < d i ∧ (786432 ≤ m ∨ j i*(i+2) ≤ 8*(m+1)) then 48-w i else 0
  let excess := fun m i : ℕ =>
    if 63*p (i+1) ≤ d i then w i else
    if 0 < d i ∧ (j i+1)*(i+2) ≤ 8*(m+1) then w i-48 else 0
  let middle := fun i : ℕ => p n ≤ d i ∧ d i < 63*p (i+1)
  let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
  let turn : ℕ → ℕ := fun i =>
    if p n ≤ u i ∧ u i < (cut i).1 then ⌊(cut i).1 / u i⌋₊ else 0
  let value : ℚ × ℚ → ℕ := fun z => if p n ≤ z.1 then ⌊z.2 / z.1⌋₊ else 0
  let total : ℕ → ℕ := fun k => ((Multiset.ofList (gaps k)).map value).sum
  let P := fun m : ℕ => ∑ i ∈ Finset.range m, debit m i
  let S := fun m : ℕ => ∑ i ∈ Finset.range m, excess m i
  obtain ⟨h,hh,hP⟩ := high_sample P A r e hr hr' he hn
  obtain ⟨l,hl,hS⟩ := low_sample S B r e hr hr' he hn
  have hQ : total n + min 1280 (512+n/24) ≤
      (∑ i ∈ Finset.range n, turn i) + (n-196608)/32 := C r e hr hr' he hn
  let c := ((Finset.range n).filter (fun i => middle i)).card
  have bound : 1 + 48*c + S l + (∑ i ∈ Finset.range n, turn i) ≤
      n + total n + P h := account n l h hl hh
  change P h ≤ n/2 + 4000 at hP
  change n/2 + (n-196608)/32 ≤ S l + min 1280 (512+n/24) + 3681 at hS
  change c ≤ n/48 + 160
  omega

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1_H1_R1
