import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1

-- Reduction Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H1.R1 of step Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1

/- Count side strips at width p n. Write d for the short side left over and u
for the long side left over. H1 counts the cases with p n ≤ d < 63 p (i+1).
H2 samples the excess of new strips over gaps still present at that scale,
at eight lengths per factor of two. Both estimates use only short sides. -/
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
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e →
    let n := r * 2^e
    10880 < n →
      ((Finset.range n).filter (fun i =>
        p n ≤ (cut i).1 - p i ∧ (cut i).1 - p i < 63*p (i+1))).card ≤ n/48 + 160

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
    let born := fun n k : ℕ => ((Finset.range k).filter (fun i => p n ≤ (cut i).1 - p i)).card
    let live := fun n k : ℕ => ((gaps k).filter (fun z => decide (p n ≤ z.1))).length
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 5 ≤ e →
    let n := r * 2^e
    ∀ j t : ℕ, 8 < j → j ≤ 16 →
    let k := j*2^t
    10880 < k → k ≤ n →
      18*(n+1)*born n k ≤ (k+1)^2 + 18*(n+1)*live n k

/- Geometry of one step. The default choice records no change and zero
residuals. For a real cut, the narrow residual d never exceeds u. -/
lemma reciprocal_data (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    0 < p (i+1) ∧ p (i+1) < p i ∧ p i - p (i+1) = p i*p (i+1) := by
  intro p
  dsimp only [p]
  push_cast
  refine ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith), ?_⟩
  field_simp
  ring

lemma gap_order (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    ∀ z ∈ gaps i, z.1 ≤ z.2 := by
  intro p box best gaps
  induction i with
  | zero =>
    intro z hz
    change z ∈ ([(1,1)] : List (ℚ × ℚ)) at hz
    obtain rfl := List.mem_singleton.mp hz
    exact le_rfl
  | succ i ih =>
    intro z hz
    have step : gaps (i+1) = (best i (gaps i)).elim (gaps i) (fun v =>
        box v.1 (v.2 - p (i+1)) :: box (v.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq (gaps i) v) := rfl
    rw [step] at hz
    cases hb : best i (gaps i) with
    | none =>
      rw [hb] at hz
      exact ih z hz
    | some v =>
      rw [hb] at hz
      simp only [Option.elim_some, List.mem_cons] at hz
      rcases hz with rfl|rfl|hz
      · exact min_le_max
      · exact min_le_max
      · apply ih
        have ht := @List.mem_of_mem_erase _ instBEqOfDecidableEq _ _ _ hz
        exact ht

lemma cut_shape (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d := (cut i).1 - p i
    let u := (cut i).2 - p (i+1)
    0 ≤ d ∧ d ≤ u ∧
      ((d = 0 ∧ u = 0 ∧ gaps (i+1) = gaps i) ∨
        (p i*p (i+1) ≤ u ∧ p i ≤ (cut i).1 ∧
         ∃ L : Multiset (ℚ × ℚ),
           Multiset.ofList (gaps i) = cut i ::ₘ L ∧
           Multiset.ofList (gaps (i+1)) =
             box (cut i).1 u ::ₘ box d (p (i+1)) ::ₘ L)) := by
  intro p box best gaps cut d u
  have step : gaps (i+1) = (best i (gaps i)).elim (gaps i) (fun v =>
      box v.1 (v.2 - p (i+1)) :: box (v.1 - p i) (p (i+1)) ::
      @List.erase _ instBEqOfDecidableEq (gaps i) v) := rfl
  cases hb : best i (gaps i) with
  | none =>
    have hc : cut i = (p i,p (i+1)) := by unfold cut; rw [hb]; rfl
    rw [hb] at step
    dsimp only [d,u]
    simp [hc, step, Option.elim_none]
  | some z =>
    have hc : cut i = z := by unfold cut; rw [hb]; rfl
    have hz := (List.argmin_eq_some_iff.mp hb).1
    obtain ⟨hz,hfit⟩ := List.mem_filter.mp hz
    have hx : p i ≤ z.1 := of_decide_eq_true hfit
    have hle : z.1 ≤ z.2 := gap_order i z hz
    obtain ⟨_,hy,hdiff⟩ := reciprocal_data i
    change p (i+1) < p i at hy
    change p i - p (i+1) = p i*p (i+1) at hdiff
    dsimp only [d,u]
    rw [hc]
    refine ⟨sub_nonneg.mpr hx, sub_le_sub hle hy.le, .inr ⟨by linarith,hx,?_⟩⟩
    refine ⟨Multiset.ofList (@List.erase _ instBEqOfDecidableEq (gaps i) z),?_,?_⟩
    · rw [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hz)]
    · rw [step, hb]
      rfl

/- A cut with 0 < u < p n loses the selected gap at this scale. A function
constant above the threshold can be evaluated on either new short side
without explicitly computing the minimum. -/
lemma price_mono {m n : ℕ} (h : m ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    p n ≤ p m := by
  intro p
  exact one_div_le_one_div_of_le (by positivity : 0 < (m : ℚ) + 1)
    (add_le_add_left (by exact_mod_cast h) 1)

lemma band_support (n i : ℕ) (hi : i < n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d := (cut i).1 - p i
    let u := (cut i).2 - p (i+1)
    0 < u → u < p n →
      n+1 < (i+1)*(i+2) ∧
      (box (cut i).1 u).1 < p n ∧ (box d (p (i+1))).1 < p n ∧
      p n ≤ p (i+1) := by
  intro p box best gaps cut d u hl hu
  obtain ⟨_,hdu,h⟩ := cut_shape i
  change d ≤ u at hdu
  refine ⟨?_,(min_le_right _ u).trans_lt hu,
    (min_le_left d _).trans_lt (hdu.trans_lt hu),price_mono hi⟩
  rcases h with ⟨_,hz,_⟩|⟨hmin,_⟩
  · exact (hl.ne' hz).elim
  · have ht : p i * p (i+1) < p n := hmin.trans_lt hu
    unfold p at ht
    rw [one_div_mul_one_div] at ht
    have he := (one_div_lt_one_div (by positivity) (by positivity)).mp ht
    push_cast at he
    rw [show (i:ℚ)+1+1 = i+2 by ring] at he
    exact_mod_cast he

lemma inventory (n k : ℕ) (hk : k ≤ n) (F : ℚ → ℚ) (c : ℚ) :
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
    let mass := fun j : ℕ =>
      ((Multiset.ofList (gaps j)).map (fun z => F z.1)).sum
    (∀ x, p n ≤ x → F x = c) →
    mass k = c + ∑ i ∈ Finset.range k, (if 0 < u i then F (d i) + F (u i) - c else 0) := by
  intro p box best gaps cut d u mass hf
  have clip (x y : ℚ) (hx : p n ≤ x) : F (min x y) = F y := by
    rcases le_total y x with h|h
    · rw [min_eq_right h]
    · rw [min_eq_left h, hf x hx, hf y (hx.trans h)]
  induction k with
  | zero =>
    have h1 : F 1 = c := hf 1 (by unfold p; exact (div_le_one (by positivity)).mpr (by simp))
    change F 1 + 0 = _
    simp [h1]
  | succ k ih =>
    have ha : p n ≤ p (k+1) := price_mono hk
    have hb : p n ≤ p k := price_mono (by omega : k ≤ n)
    have hm := ih (by omega)
    rw [Finset.sum_range_succ, ← add_assoc, ← hm]
    obtain ⟨_,_,hcase⟩ := cut_shape k
    rcases hcase with ⟨_,h0,heq⟩|⟨hmin,hfit,L,hl,hr⟩
    · change u k = 0 at h0
      change gaps (k+1) = gaps k at heq
      simp [mass,h0,heq]
    · have hpos : 0 < u k := lt_of_lt_of_le (by dsimp [p]; positivity : 0 < p k*p (k+1)) hmin
      have hx : p n ≤ (cut k).1 := hb.trans hfit
      change Multiset.ofList (gaps k) = cut k ::ₘ L at hl
      change Multiset.ofList (gaps (k+1)) =
        box (cut k).1 (u k) ::ₘ box (d k) (p (k+1)) ::ₘ L at hr
      dsimp only [mass]
      rw [hr,hl,if_pos hpos]
      simp only [Multiset.map_cons, Multiset.sum_cons, box, hf _ hx, clip _ _ hx,
        min_comm (d k), clip _ _ ha]
      ring

/- Greedy choices. A competing gap bounds the selected short side from above. -/
lemma cut_bound (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    (cut i).1 ≤ 1 := by
  intro p box best gaps cut
  have price (j : ℕ) : p j ≤ 1 := by
    simpa only [p,Nat.cast_zero,zero_add,div_one] using (price_mono (Nat.zero_le j))
  have upper (j : ℕ) : ∀ z ∈ gaps j, z.2 ≤ 1 := by
    induction j with
    | zero =>
      intro z hz
      change z ∈ ([(1,1)] : List (ℚ × ℚ)) at hz
      obtain rfl := List.mem_singleton.mp hz
      exact le_rfl
    | succ j ih =>
      intro z hz
      have step : gaps (j+1) = (best j (gaps j)).elim (gaps j) (fun v =>
          box v.1 (v.2 - p (j+1)) :: box (v.1 - p j) (p (j+1)) ::
          @List.erase _ instBEqOfDecidableEq (gaps j) v) := rfl
      rw [step] at hz
      cases hb : best j (gaps j) with
      | none =>
        rw [hb] at hz
        exact ih z hz
      | some v =>
        have hv := (List.mem_filter.mp (List.argmin_eq_some_iff.mp hb).1).1
        have hl : v.2 ≤ 1 := ih v hv
        have hw := (gap_order j v hv).trans hl
        rw [hb] at hz
        simp only [Option.elim_some, List.mem_cons] at hz
        rcases hz with rfl|rfl|hz
        · exact max_le hw ((sub_le_self _ (by dsimp [p]; positivity)).trans hl)
        · exact max_le ((sub_le_self _ (by dsimp [p]; positivity)).trans hw) (price _)
        · exact ih _ (@List.mem_of_mem_erase _ instBEqOfDecidableEq _ _ _ hz)
  unfold cut
  cases hb : best i (gaps i) with
  | none => exact price i
  | some v =>
    have hv := (List.mem_filter.mp (List.argmin_eq_some_iff.mp hb).1).1
    exact (gap_order i v hv).trans (upper i v hv)

lemma cheapest (i : ℕ) (z : ℚ × ℚ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    z ∈ gaps i → p i ≤ z.1 → (cut i).1 ≤ z.1 := by
  intro p box best gaps cut hz hfit
  unfold cut
  cases hb : best i (gaps i) with
  | none => exact hfit
  | some v =>
    have h := (List.argmin_eq_some_iff.mp hb).2.1 z (List.mem_filter.mpr ⟨hz,decide_eq_true hfit⟩)
    rcases Prod.Lex.toLex_le_toLex.mp h with hl|he
    · exact hl.le
    · exact he.1.le

/- A side strip of dimensions y by a with a ≥ K y guards the next K choices.
After s steps either it is untouched or its remaining length is at least
a - s y. Each choice in this time has short side at most y. -/
lemma strip_guard (i K t : ℕ) (ht : t < K) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    (K : ℚ) * p (i+1) ≤ (cut i).1 - p i →
    (cut (i+1+t)).1 ≤ p (i+1) := by
  intro p box best gaps cut hK
  let y := p (i+1)
  let a := (cut i).1 - p i
  have hy : 0 < y := (reciprocal_data i).1
  have grow (s : ℕ) (hs : s < K) : y + (s:ℚ)*y ≤ a := by
    have hc : (s:ℚ)+1 ≤ K := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right hc hy.le, show (K:ℚ)*y ≤ a from hK]
  have strip (s : ℕ) (hs : s < K) :
      ∃ w : ℚ, a ≤ w + s*y ∧ (y,w) ∈ gaps (i+1+s) := by
    induction s with
    | zero =>
      have hu : y ≤ a := by simpa only [Nat.cast_zero,zero_mul,add_zero] using grow 0 hs
      rcases (cut_shape i).2.2 with h|⟨_,_,L,_,h⟩
      · have ha : a = 0 := h.1
        linarith only [hu,hy,ha]
      refine ⟨a,by simp,?_⟩
      change (y,a) ∈ Multiset.ofList (gaps (i+1))
      rw [h]
      exact Multiset.mem_cons.mpr (.inr (Multiset.mem_cons.mpr
        (.inl (show (y,a) = box a y by dsimp [box]; rw [min_eq_right hu,max_eq_left hu]))))
    | succ s ih =>
      obtain ⟨w,hw,hz⟩ := ih (by omega)
      let j := i+1+s
      have hyw := grow (s+1) hs
      push_cast at hyw
      have hx : p (j+1) ≤ y := price_mono (by dsimp only [j]; omega)
      have hw' : y ≤ w - p (j+1) := by linarith only [hw,hyw,hx]
      have stay : a ≤ w + (↑(s+1) : ℚ)*y := by push_cast; linarith only [hw,hy]
      change (y,w) ∈ Multiset.ofList (gaps j) at hz
      change ∃ w : ℚ, a ≤ w + (↑(s+1) : ℚ)*y ∧ (y,w) ∈ Multiset.ofList (gaps (j+1))
      rcases (cut_shape j).2.2 with h|⟨_,_,L,h₀,h₁⟩
      · exact ⟨w,stay,by rw [show gaps (j+1) = gaps j from h.2.2]; exact hz⟩
      rw [h₀] at hz
      rw [h₁]
      rcases Multiset.mem_cons.mp hz with he|hl
      · refine ⟨w - p (j+1),by push_cast; linarith only [hw,hx],?_⟩
        apply Multiset.mem_cons.mpr
        left
        change (y,w - p (j+1)) = box (cut j).1 ((cut j).2 - p (j+1))
        change (y,w) = cut j at he
        rw [← he]
        dsimp only [box]
        rw [min_eq_left hw',max_eq_right hw']
      · exact ⟨w,stay,Multiset.mem_cons.mpr (.inr (Multiset.mem_cons.mpr (.inr hl)))⟩
  obtain ⟨w,_,hw⟩ := strip t ht
  exact cheapest _ (y,w) hw (price_mono (Nat.le_add_right _ _))

/- Since the unit square bounds K by i, the guard excludes even a strip
as long as it is wide during those K steps. -/
lemma strip_size (i K : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    (K:ℚ)*p (i+1) ≤ (cut i).1 - p i → K ≤ i := by
  intro p box best gaps cut h
  have hm : p (i+1) < p i := (reciprocal_data i).2.1
  have hu : (cut i).1 ≤ 1 := cut_bound i
  have hlt : ((K:ℚ)+1)*p (i+1) < 1 := by linarith only [h,hm,hu]
  dsimp only [p] at hlt
  push_cast at hlt
  field_simp at hlt
  have hs : (K:ℚ) < i+1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hs)

lemma strip_space (i j K : ℕ) (hij : i < j) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    (K:ℚ)*p (i+1) ≤ (cut i).1 - p i →
    p (j+1) ≤ (cut j).1 - p j → i + K < j := by
  intro p box best gaps cut hi hj
  have hk := strip_size i K hi
  by_contra! h
  have wt : (cut j).1 ≤ p (i+1) := by
    have hg : (cut (i+1+(j-(i+1)))).1 ≤ p (i+1) :=
      strip_guard i K (j-(i+1)) (by omega) hi
    rwa [show i+1+(j-(i+1)) = j by omega] at hg
  have ht : p (i+1) < 2*p (j+1) := by
    have hc : (j:ℚ) ≤ 2*i := by exact_mod_cast (by omega : j ≤ 2*i)
    dsimp [p]
    push_cast
    field_simp
    linarith
  have hp : p (j+1) < p j := (reciprocal_data j).2.1
  linarith only [hp,ht,wt,hj]

/- Pack the resulting disjoint index intervals, allowing a known initial
segment in which no large strips occur. -/
lemma spaced_card (K b : ℕ) (S : Finset ℕ)
    (first : ∀ i ∈ S, K+b ≤ i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i + K < j) :
    ∀ n : ℕ, (∀ i ∈ S, i < n) → (K+1)*S.card ≤ n-b := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    intro n hn
    have hsub (x : ℕ) (hx : x ∈ S) : x ∈ insert a S := Finset.mem_insert_of_mem hx
    have tail := ih (fun x hx => first x (hsub x hx))
      (fun i hi j hj => sep i (hsub i hi) j (hsub j hj)) (a-K)
    have h₁ : (K+1)*S.card ≤ a-K-b := by
      apply tail
      intro i hi
      have := sep i (hsub i hi) a (Finset.mem_insert_self _ _) (lt i hi)
      omega
    have h₂ := first a (Finset.mem_insert_self _ _)
    have h₃ := hn a (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem (fun h => (lt_irrefl a) (lt a h)), Nat.mul_succ]
    omega

lemma strip_count (K b n : ℕ) (hK : 1 ≤ K) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    (∀ i < K+b, (cut i).1-p i < (K:ℚ)*p (i+1)) →
    (K+1)*((Finset.range n).filter (fun i => (K:ℚ)*p (i+1) ≤ (cut i).1 - p i)).card ≤ n-b := by
  intro p box best gaps cut head
  apply spaced_card
  · intro i hi
    exact Nat.le_of_not_gt (fun h => (head i h).not_ge (Finset.mem_filter.mp hi).2)
  · intro i hi j hj hij
    have hk : (1:ℚ) ≤ K := by exact_mod_cast hK
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ p (j+1) from (reciprocal_data j).1.le)
    rw [one_mul] at h
    exact strip_space i j K hij (Finset.mem_filter.mp hi).2 (h.trans (Finset.mem_filter.mp hj).2)
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1

/- The certificate below excludes ratio 63 before cut 10880. Thus large
strips cost at most (n - 10817) / 64, absorbing the constant in H1. -/
lemma moderate_enough (n : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let born := (Finset.range n).filter (fun i => p n ≤ (cut i).1 - p i)
    let medium := (Finset.range n).filter (fun i =>
      p n ≤ (cut i).1 - p i ∧ (cut i).1 - p i < 63*p (i+1))
    10880 < n → (∀ i < 10880, (cut i).1-p i < 63*p (i+1)) →
    medium.card ≤ n/48 + 160 → 192*(1 + born.card) ≤ 7*(n+1) := by
  intro p box best gaps cut born medium hn head h
  let big := (Finset.range n).filter (fun i => (63:ℚ)*p (i+1) ≤ (cut i).1 - p i)
  have sub : born ⊆ medium ∪ big := by
    intro i hi
    obtain ⟨hr,hx⟩ := Finset.mem_filter.mp hi
    rcases lt_or_ge ((cut i).1 - p i) (63*p (i+1)) with hs|hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hx,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hs⟩)
  have hb : 64*big.card ≤ n-10817 := by
    have hhead : ∀ i < 63+10817, (cut i).1-p i < (↑(63:ℕ):ℚ)*p (i+1) := by
      norm_num only [Nat.cast_ofNat]
      exact head
    have hstrip : (63+1)*((Finset.range n).filter
        (fun i => (↑(63:ℕ):ℚ)*p (i+1) ≤ (cut i).1 - p i)).card ≤ n-10817 :=
      strip_count 63 10817 n (by norm_num) hhead
    norm_num only [Nat.cast_ofNat] at hstrip
    exact hstrip
  have hs := (Finset.card_le_card sub).trans (Finset.card_union_le medium big)
  omega

/- A counts losses, born counts side strips and live counts gaps at scale.
The identity includes the original square and handles empty choices. -/
lemma filter_mass (L : List (ℚ × ℚ)) (x : ℚ) :
    ((Multiset.ofList L).map (fun z => if x ≤ z.1 then (1:ℚ) else 0)).sum =
      ((L.filter (fun z => decide (x ≤ z.1))).length:ℚ) := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have h : Multiset.ofList (z::L) = z ::ₘ Multiset.ofList L := rfl
    rw [h,Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases hle : x ≤ z.1 <;> simp [hle,add_comm]

lemma balance (n k : ℕ) (hk : k ≤ n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let born := fun n k : ℕ => ((Finset.range k).filter (fun i => p n ≤ (cut i).1 - p i)).card
    let live := fun n k : ℕ => ((gaps k).filter (fun z => decide (p n ≤ z.1))).length
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let A := fun n k : ℕ => ∑ i ∈ Finset.range k, E n i
    A n k + live n k = 1 + (born n k : ℚ) := by
  intro p box best gaps cut u born live E A
  let d : ℕ → ℚ := fun i => (cut i).1 - p i
  let present := fun x : ℚ => if p n ≤ x then (1:ℚ) else 0
  have hp : 0 < p n := by dsimp [p]; positivity
  have h := inventory n k hk present 1 (fun _ hx => if_pos hx)
  have step (i : ℕ) :
      (if 0 < u i then present (d i) + present (u i) - 1 else 0) =
        present (d i) - E n i := by
    have hd : d i ≤ u i := (cut_shape i).2.1
    by_cases ht : 0 < u i
    · rcases le_or_gt (p n) (u i) with hu|hu
      · simp [present,E,ht,hu,not_lt.mpr hu]
      · simp [present,E,ht,hu,not_le.mpr hu]
    · have hv : d i < p n := (hd.trans (not_lt.mp ht)).trans_lt hp
      simp [present,E,ht,not_le.mpr hv]
  change ((Multiset.ofList (gaps k)).map (fun z => present z.1)).sum =
      1 + ∑ i ∈ Finset.range k, (if 0 < u i then present (d i) + present (u i) - 1 else 0) at h
  have hl : ((Multiset.ofList (gaps k)).map (fun z => present z.1)).sum =
      (live n k : ℚ) := filter_mass _ _
  have hb : (∑ i ∈ Finset.range k, present (d i)) = (born n k : ℚ) := by
    dsimp only [present,d,born]
    rw [← Finset.sum_filter]
    simp
  simp only [hl,step,Finset.sum_sub_distrib,hb] at h
  unfold A
  linarith only [h]

lemma early_empty (n k : ℕ) (hn : 10880 < n) (hk : k ≤ 159) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let A := fun n k : ℕ => ∑ i ∈ Finset.range k, E n i
    (∀ j < 159, p 10880 ≤ u j) → A n k = 0 := by
  intro p box best gaps cut u E A head
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply if_neg
  rintro ⟨_,hu⟩
  exact hu.not_ge ((show p n ≤ p 10880 from price_mono hn.le).trans (head i (by omega)))

/- Freeze the weight at p m after m cuts. Summation by parts leaves a
sum of prefix counts multiplied by p k - p (k+1). The extra unit in the
profile bound telescopes from the first possible loss. -/
lemma by_parts (n : ℕ) (E q : ℕ → ℚ) :
    let A := fun k => ∑ i ∈ Finset.range k, E i
    (∑ i ∈ Finset.range n, q (i+1)*E i) =
      q n*A n + ∑ k ∈ Finset.range n, (q k - q (k+1))*A k := by
  intro A
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have ha : A (n+1) = A n + E n := Finset.sum_range_succ E n
    rw [Finset.sum_range_succ, ih, ha, Finset.sum_range_succ]
    ring

lemma truncated_sum (n m : ℕ) (hm : m ≤ n) (E : ℕ → ℚ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let A := fun k => ∑ i ∈ Finset.range k, E i
    (∑ i ∈ Finset.range n, (p (min (i+1) m) + p n)*E i) =
      (p m+p n)*A n + ∑ k ∈ Finset.range m, (p k-p (k+1))*A k := by
  intro p A
  let q := fun k => p (min k m) + p n
  have hq : q n = p m + p n := by simp [q,min_eq_right hm]
  have h := by_parts n E q
  have hf : (∑ k ∈ Finset.range n, (q k-q (k+1))*A k) =
      (∑ k ∈ Finset.range m, (p k-p (k+1))*A k) := by
    rw [← Finset.sum_subset (Finset.range_mono hm) (f:=fun k => (q k-q (k+1))*A k) ?_]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkm := Finset.mem_range.mp hk
      simp [q, min_eq_left hkm.le, min_eq_left (show k+1 ≤ m from hkm)]
    · intro k _ hk
      have hmk : m ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      simp [q,min_eq_right hmk,min_eq_right (show m ≤ k+1 by omega)]
  change (∑ i ∈ Finset.range n, q (i+1)*E i) =
    q n*A n + ∑ k ∈ Finset.range n, (q k-q (k+1))*A k at h
  rw [hq,hf] at h
  exact h

lemma history (n m : ℕ) (A : ℕ → ℚ)
    (he : ∀ k ≤ 159, A k = 0)
    (hcap : ∀ k < m, 14*((n:ℚ)+1) * (A k - 1) ≤ ((k:ℚ)+1)^2) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    (∑ k ∈ Finset.range m, (p k - p (k+1))*A k) ≤ p 159 + m*p n/14 := by
  intro p
  have hp : ∀ j : ℕ, 0 < p j := by intro j; dsimp [p]; positivity
  have aux (j : ℕ) (hj : j ≤ m) :
      (∑ k ∈ Finset.range j, (p k - p (k+1))*A k) ≤
        p 159 - p (max 159 j) + j*p n/14 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have pre := ih (by omega)
      rw [Finset.sum_range_succ]
      push_cast
      rcases le_or_gt 159 j with h|h
      · have hw : (p j - p (j+1)) * (A j - 1) ≤ p n / 14 := by
          have hcap' := hcap j hj
          obtain ⟨_,hle,hd⟩ := reciprocal_data j
          change p j - p (j+1) = p j*p (j+1) at hd
          by_cases hlow : A j ≤ 1
          · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle.le)
              (sub_nonpos.mpr hlow)).trans (div_nonneg (hp _).le (by norm_num))
          have hb : p j - p (j+1) ≤ p j*p j := by
            rw [hd]
            exact mul_le_mul_of_nonneg_left hle.le (hp _).le
          apply le_trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (le_of_not_ge hlow)))
          dsimp [p]
          field_simp
          linarith only [hcap']
        rw [max_eq_right h] at pre
        rw [max_eq_right (by omega : 159 ≤ j+1)]
        linarith only [pre,hw]
      · rw [he j h.le,mul_zero,add_zero,max_eq_left (by omega : j+1 ≤ 159)]
        rw [max_eq_left h.le] at pre
        linarith only [pre,hp n]
  linarith only [aux m le_rfl,hp (max 159 m)]

/- With m near two thirds of n the final count costs at most 35/384.
The prefix costs at most 1/160 + 1/21. All three fit in the desired margin. -/
lemma margin (n m : ℕ) (hn : 10880 < n) (hm : m = (2*n+1)/3) (v t : ℚ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    0 ≤ v → 192*v ≤ 7*((n:ℚ)+1) → t ≤ p 159 + m*p n/14 →
    p n * ((p m+p n)*v + t) ≤ (1/6)*(p n - p (n*8)) := by
  intro p hv hc ht
  have hmn : 2*((n:ℚ)+1) ≤ 3*((m:ℚ)+1) := by
    exact_mod_cast (by omega : 2*(n+1) ≤ 3*(m+1))
  have hml : (3:ℚ)*m ≤ 2*n+1 := by exact_mod_cast (by omega : 3*m ≤ 2*n+1)
  have hh : 0 < p n := by dsimp [p]; positivity
  have hx : p m ≤ (3/2)*p n := by
    dsimp [p]
    field_simp
    linarith only [hmn]
  have hv' : (5/2)*p n*v ≤ 35/384 := by
    dsimp [p]
    field_simp
    linarith only [hc]
  have hm' : m*p n/14 ≤ 1/21 := by
    dsimp [p]
    field_simp
    linarith only [hml]
  have hq : p 159 = 1/160 := by norm_num [p]
  have hinner : (p m + p n)*v + t ≤ 35/384 + 1/160 + 1/21 := by
    linarith only [mul_le_mul_of_nonneg_right hx hv, hv', hm', hq, ht]
  apply (mul_le_mul_of_nonneg_left hinner hh.le).trans
  have hn' : (10880:ℚ) < n := by exact_mod_cast hn
  dsimp [p]
  push_cast
  field_simp
  linarith

lemma majorize (n m i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    long n i ≤ p n * ((p (min (i+1) m) + p n)*E n i) := by
  intro p box best gaps cut long u E
  have hp : ∀ k : ℕ, 0 < p k := by intro k; dsimp [p]; positivity
  have he : 0 ≤ E n i := by unfold E; split <;> norm_num
  dsimp only [long]
  split
  · rename_i h
    have hu : 0 < u i := (hp _).trans_le h.1
    have hv : u i < p n := h.2
    have hi : p (i+1) ≤ p (min (i+1) m) := price_mono (min_le_left _ _)
    have hb : (cut i).2 ≤ p (min (i+1) m) + p n := by
      unfold u at hv
      linarith only [hi, hv]
    have hone : E n i = 1 := if_pos ⟨hu,hv⟩
    rw [hone,mul_one,mul_comm (p n)]
    exact mul_le_mul hb hv.le hu.le (add_nonneg (hp _).le (hp _).le)
  · exact mul_nonneg (hp _).le (mul_nonneg (add_nonneg (hp _).le (hp _).le) he)

lemma count_suffices (n : ℕ) (hn : 10880 < n) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let A := fun n k : ℕ => ∑ i ∈ Finset.range k, E n i
    (∀ j < 159, p 10880 ≤ u j) →
    192*A n n ≤ 7*((n:ℚ)+1) →
    (∀ k < (2*n+1)/3, 14*((n:ℚ)+1)*(A n k-1) ≤ ((k:ℚ)+1)^2) →
    (∑ i ∈ Finset.range n, long n i) ≤ (1/6)*(p n - p (n*8)) := by
  intro p box best gaps cut long u E A head hend hearly
  let m := (2*n+1)/3
  have hm : m ≤ n := by dsimp only [m]; omega
  have hx : 0 ≤ A n n := Finset.sum_nonneg (fun i _ => by dsimp only [E]; split <;> norm_num)
  have hz : ∀ k ≤ 159, A n k = 0 := fun k hk => early_empty n k hn hk head
  have hs : (∑ i ∈ Finset.range n, long n i) ≤
      ∑ i ∈ Finset.range n, p n * ((p (min (i+1) m)+p n)*E n i) :=
    Finset.sum_le_sum (fun i _ => majorize n m i)
  apply hs.trans
  rw [← Finset.mul_sum]
  have ht := truncated_sum n m hm (E n)
  change (∑ i ∈ Finset.range n, (p (min (i+1) m) + p n)*E n i) =
      (p m+p n)*A n n + ∑ k ∈ Finset.range m, (p k-p (k+1))*A n k at ht
  rw [ht]
  exact margin n m hn rfl (A n n) _ hx hend (history n m (A n) hz hearly)

/- Integer replay. Use a common denominator D. Keep a list for the next
64 steps and a waiting list. Permanently omitted gaps have width below
1/N. The invariants account for their multiplicities as a multiset. -/
lemma waiting_partition (W : List (ℕ × ℕ)) (D E : ℕ) :
    Multiset.ofList (W.filter (fun w => decide (D ≤ w.1*E))) +
      Multiset.ofList (W.filter (fun w => decide (w.1*E < D))) = Multiset.ofList W := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have hc (t : List (ℕ × ℕ)) : Multiset.ofList (w::t) = w ::ₘ Multiset.ofList t := rfl
    rcases le_or_gt D (w.1*E) with h|h
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_lt.mpr h),
        Bool.false_eq_true, if_true, if_false]
      rw [hc,hc,Multiset.cons_add, ih]
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_le.mpr h),
        Bool.false_eq_true, if_true, if_false]
      rw [hc,hc,Multiset.add_cons, ih]

lemma refresh_ok (D i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide (D ≤ w.1*(i+64)))) ++ s.1,
          s.2.filter (fun w => decide (w.1*(i+64) < D)))
    waits e s →
    i < (refresh i e s).1 ∧ waits (refresh i e s).1 (refresh i e s).2 ∧
      whole (refresh i e s).2 = whole s := by
  intro whole waits refresh hw
  unfold refresh
  split
  · exact ⟨by simpa,hw,rfl⟩
  · refine ⟨by dsimp; omega,?_,?_⟩
    · intro w h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · dsimp only [whole]
      rw [← Multiset.coe_add, add_right_comm, waiting_partition, add_comm]

lemma place_ok (D N E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (z : ℕ × ℕ) (R : Multiset (ℕ × ℕ)) :
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1*N < D then s else if z.1*E < D then (s.1,z::s.2) else (z::s.1,s.2)
    waits E s → (∀ w ∈ R, w.1*N < D) →
    waits E (place E z s) ∧ ∃ R' : Multiset (ℕ × ℕ), (∀ w ∈ R', w.1*N < D) ∧
      whole (place E z s) + R' = z ::ₘ (whole s + R) := by
  intro whole waits place hw hr
  unfold place
  split
  · refine ⟨hw,z ::ₘ R,?_,?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · assumption
      · exact hr _ hy
    · rw [Multiset.add_cons]
  · split
    · refine ⟨?_, R, hr, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · assumption
        · exact hw _ hy
      · change (Multiset.ofList s.1 + z ::ₘ Multiset.ofList s.2) + R = _
        rw [Multiset.add_cons, Multiset.cons_add]
    · refine ⟨hw, R, hr, ?_⟩
      change (z ::ₘ Multiset.ofList s.1 + Multiset.ofList s.2) + R = _
      rw [Multiset.cons_add, Multiset.cons_add]

lemma drop_chosen (S : List (ℕ × ℕ)) (i : ℕ) :
    let z := (S[i]?).getD (0,0)
    0 < z.1 → Multiset.ofList S = z ::ₘ Multiset.ofList (S.eraseIdx i) := by
  induction S generalizing i with
  | nil => simp
  | cons w S ih =>
    cases i with
    | zero => intro z _; rfl
    | succ i =>
      intro z hz
      change w ::ₘ Multiset.ofList S = z ::ₘ w ::ₘ Multiset.ofList (S.eraseIdx i)
      rw [ih i hz]
      exact Multiset.cons_swap _ _ _

/- For a whole interval of checkpoints charge b u if i is before its upper
endpoint and u is below the threshold at its lower endpoint. -/
lemma bound_step (D i b r : ℕ) (T : List (ℕ × ℕ × ℕ)) (hD : 0 < D) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D)) then q.2.1*q.2.2 else 0
    let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
    let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
      ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B →
        (∑ i ∈ Finset.range (min k n), long n i) * (D : ℚ)^2 ≤ cost T A B
    (cut i).2 = (b : ℚ)/D → (cut i).2 - p (i+1) = (r : ℚ)/D →
    bounds i T → bounds (i+1) (if r*1537 < D then (i,b,r)::T else T) := by
  intro p box best gaps cut long charge cost bounds hb hr h A B n hA hAn hnB
  let T' := if r*1537 < D then (i,b,r)::T else T
  have hmon : (cost T A B : ℚ) ≤ cost T' A B := by
    unfold T'
    split
    · dsimp only [cost, List.map_cons, List.sum_cons]
      exact_mod_cast Nat.le_add_left _ _
    · exact le_rfl
  have hi := h A B n hA hAn hnB
  by_cases hin : i < n
  · rw [min_eq_left hin.le] at hi
    rw [min_eq_left hin, Finset.sum_range_succ, add_mul]
    dsimp only [long]
    split
    · rename_i ht
      have hlt : r*(n+1) < D := by
        have hq : (r : ℚ)/D < 1 / ((n:ℚ)+1) := hr ▸ ht.2
        rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hq
        exact_mod_cast hq
      have ha : r*(A+1) < D := (Nat.mul_le_mul_left r (by omega : A+1 ≤ n+1)).trans_lt hlt
      have h1 : r*1537 < D := (Nat.mul_le_mul_left r (by omega : 1537 ≤ A+1)).trans_lt ha
      have hq : charge A B (i,b,r) = b*r := by
        apply if_pos
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true (hin.trans_le hnB),decide_eq_true ha⟩
      rw [if_pos h1]
      change _ ≤ (↑(charge A B (i,b,r) + cost T A B) : ℚ)
      have he : (cut i).2 * ((cut i).2 - p (i+1)) * (D:ℚ)^2 = b*r := by
        rw [hr,hb]
        field_simp
      rw [hq,Nat.cast_add,Nat.cast_mul,he,add_comm ((b:ℚ)*r)]
      exact add_le_add_left hi _
    · rw [zero_mul,add_zero]
      exact hi.trans hmon
  · rw [min_eq_right (by omega : n ≤ i+1)]
    rw [min_eq_right (by omega : n ≤ i)] at hi
    exact hi.trans hmon

/- A proposed list index is only a witness. Check the two divisions, fit
and lexicographic minimum. Transfer one integer update to the rational gaps. -/
lemma exact_grid_step (D N i E x y : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ))
    (hD : 0 < D) (hi : i+1 ≤ N) (he : i < E)
    (hu : x * (i+1) = D) (hv : y * (i+2) = D) (hyx : y ≤ x)
    (hfit : x ≤ z.1) (hz : z.1 ≤ z.2) (S' : List (ℕ × ℕ))
    (hmem : Multiset.ofList s.1 = z ::ₘ Multiset.ofList S')
    (hmin : ∀ w ∈ s.1, w.1 < x ∨ z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1*N < D then s else if z.1*E < D then (s.1,z::s.2) else (z::s.1,s.2)
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
    let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
        Multiset.ofList (gaps k) = (whole s + R).map pair
    let t := (S',s.2)
    let next := place E (nb z.1 (z.2-y)) (place E (nb (z.1-x) y) t)
    good i E s →
    good (i+1) E next ∧ (cut i).1 = (z.1:ℚ)/D ∧ (cut i).2 = (z.2:ℚ)/D ∧
        (cut i).2 - p (i+1) = ((z.2-y : ℕ):ℚ)/D := by
  rintro p box best gaps cut nb place whole waits pair good t next ⟨hw,R,hR,hG⟩
  have hpos : (0 : ℚ) < D := by exact_mod_cast hD
  let f := fun a : ℕ => (a:ℚ)/D
  have scale_le (a b : ℕ) : f a ≤ f b ↔ a ≤ b :=
    (div_le_div_iff_of_pos_right hpos).trans Nat.cast_le
  have scale_lt (a b : ℕ) : f a < f b ↔ a < b :=
    (div_lt_div_iff_of_pos_right hpos).trans Nat.cast_lt
  have scale_sub (a b : ℕ) (hle : b ≤ a) : f (a-b) = f a - f b := by
    unfold f
    rw [Nat.cast_sub hle, sub_div]
  have scale_box (a b : ℕ) : pair (nb a b) = box (f a) (f b) := by
    dsimp [pair,nb,box,f]
    rw [Nat.cast_min, Nat.cast_max, min_div_div_right hpos.le, max_div_div_right hpos.le]
  have hx : f x = p i := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D i x hD hu
  have hy : f y = p (i+1) := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D (i+1) y hD hv
  have hsplit : whole s + R = z ::ₘ (whole t + R) := by
    dsimp only [whole,t]
    rw [hmem,Multiset.cons_add,Multiset.cons_add]
  have hzlist : Multiset.ofList (gaps i) = pair z ::ₘ (whole t + R).map pair := by
    rw [hG, hsplit, Multiset.map_cons]
  have hbest : best i (gaps i) = some (pair z) := by
    apply OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.best_eq i (gaps i) (pair z)
    · apply Multiset.mem_coe.mp
      rw [hzlist]
      exact Multiset.mem_cons_self _ _
    · exact hx.ge.trans ((scale_le _ _).mpr hfit)
    · intro w hwl hsel
      have hmm := Multiset.mem_coe.mpr hwl
      rw [hG] at hmm
      obtain ⟨v,hv',rfl⟩ := Multiset.mem_map.mp hmm
      have he' : x ≤ v.1 := (scale_le _ _).mp (hx.le.trans hsel)
      have hvs : v ∈ s.1 := by
        rcases Multiset.mem_add.mp hv' with hv'|hr
        · rcases Multiset.mem_add.mp hv' with h | h
          · exact Multiset.mem_coe.mp h
          · exact False.elim ((hw _ (Multiset.mem_coe.mp h)).not_ge
              (hu.ge.trans (Nat.mul_le_mul he' he)))
        · exact False.elim ((hR v hr).not_ge (hu.ge.trans (Nat.mul_le_mul he' hi)))
      rcases hmin v hvs with h|h|⟨h,h'⟩
      · exact (h.not_ge he').elim
      · exact .inl ((scale_lt _ _).mpr h)
      · exact .inr ⟨congrArg f h,(scale_le _ _).mpr h'⟩
  have hc : cut i = pair z := by unfold cut; rw [hbest]; rfl
  have herase : Multiset.ofList (@List.erase _ instBEqOfDecidableEq (gaps i) (pair z)) =
      (whole t + R).map pair := by
    rw [← Multiset.coe_erase, hzlist, Multiset.erase_cons_head]
  have hstep : gaps (i+1) = (best i (gaps i)).elim (gaps i) (fun z =>
      box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
      @List.erase _ instBEqOfDecidableEq (gaps i) z) := rfl
  have hw' : waits E t := hw
  obtain ⟨hw₁,R₁,hR₁,h₁⟩ := place_ok D N E t (nb (z.1-x) y) R hw' hR
  obtain ⟨hw₂,R₂,hR₂,h₂⟩ := place_ok D N E (place E (nb (z.1-x) y) t)
    (nb z.1 (z.2-y)) R₁ hw₁ hR₁
  have hsub := scale_sub z.2 y (hyx.trans (hfit.trans hz))
  refine ⟨⟨hw₂,R₂,hR₂,?_⟩,by rw [hc],by rw [hc],?_⟩
  · change whole next + R₂ = _ at h₂
    change whole (place E (nb (z.1-x) y) t) + R₁ = _ at h₁
    rw [hstep,hbest,h₂,h₁,Multiset.map_cons,Multiset.map_cons,scale_box,scale_box,
      scale_sub _ _ hfit,hsub,hx,hy,← herase]
    rfl
  · rw [hc,← hy]
    exact hsub.symm

/- For each prefix interval [A,B], order candidate residuals through B.
If the entry at zero-based rank b is a loss at n, the integer test
14 b D ≤ (A+1)^2 r together with r (n+1) < D bounds the new count.
Any ordering passing the test works. Only the permutation is needed. -/
lemma by_rank (D d n : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    let hit := fun (z : ℕ × ℕ × ℕ) => if z.2.2 * (n+1) < D then (1:ℚ) else 0
    ∀ b j : ℕ, j ≤ b → 14*(n+1)*j ≤ 14*(n+1)+d →
    (L.zipIdx b).all (fun q => decide (14*q.2*D ≤ d*q.1.2.2)) = true →
    14*((n:ℚ)+1)*(j + (L.map hit).sum) ≤ 14*((n:ℚ)+1)+d := by
  intro hit
  induction L with
  | nil =>
    intro b j _ h _
    simp only [List.map_nil,List.sum_nil,add_zero]
    exact_mod_cast h
  | cons x L ih =>
    intro b j hj hc h
    rw [List.zipIdx_cons,List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.sum_cons,← add_assoc]
    by_cases hx : x.2.2 * (n+1) < D
    · have hr : 14*b*D ≤ d*x.2.2 := of_decide_eq_true h.1
      have ht : 14*(n+1)*j ≤ d := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
        calc
          _ = 14*j*D*(n+1) := by ring
          _ ≤ d*x.2.2*(n+1) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right D
                (Nat.mul_le_mul_left 14 hj)).trans hr)
          _ ≤ d*D := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hx.le
      have hh : hit x = 1 := if_pos hx
      rw [hh,← Nat.cast_succ j]
      exact ih (b+1) (j+1) (by omega) (by rw [Nat.mul_succ]; omega) h.2
    · have hh : hit x = 0 := if_neg hx
      rw [hh,add_zero]
      exact ih (b+1) j (by omega) hc h.2

/- Keep every possible positive loss at all scales n ≥ 11008 in one list.
Its length at a given threshold dominates the actual loss count. -/
lemma profile_step (D i b r : ℕ) (T : List (ℕ × ℕ × ℕ)) (hD : 0 < D) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let hit := fun (n : ℕ) (z : ℕ × ℕ × ℕ) => if z.2.2 * (n+1) < D then (1:ℚ) else 0
    let small := fun (T : List (ℕ × ℕ × ℕ)) => T.filter (fun z => decide (z.2.2*11009 < D))
    let before := fun (B : ℕ) (z : ℕ × ℕ × ℕ) => decide (z.1 < B)
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let profile := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) => ∀ n : ℕ, 11008 ≤ n → ∀ B : ℕ,
      (∑ i ∈ Finset.range k, if i < B then E n i else 0) ≤
        (((small T).filter (before B)).map (hit n)).sum
    u i = (r:ℚ)/D → profile i T →
    profile (i+1) (if r*1537 < D then (i,b,r)::T else T) := by
  intro p box best gaps cut hit small before u E profile hr h n hn B
  rw [Finset.sum_range_succ]
  have hp := h n hn B
  let T' := if r*1537 < D then (i,b,r)::T else T
  let score := fun (W : List (ℕ × ℕ × ℕ)) => ((W.filter (before B)).map (hit n)).sum
  have hmono : score (small T) ≤ score (small T') := by
    dsimp only [T']
    split
    · simp only [small, List.filter_cons]
      split
      · simp only [score, List.filter_cons]
        split
        · rw [List.map_cons,List.sum_cons]
          exact le_add_of_nonneg_left (by dsimp [hit]; split <;> norm_num)
        · exact le_rfl
      · exact le_rfl
    · exact le_rfl
  change _ ≤ score (small T')
  by_cases hi : i < B
  · rw [if_pos hi]
    by_cases hsmall : 0 < u i ∧ u i < p n
    · have he : E n i = 1 := if_pos hsmall
      have hh : r*(n+1) < D := by
        have hz : (r:ℚ)/D < 1/((n:ℚ)+1) := hr ▸ hsmall.2
        rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hz
        exact_mod_cast hz
      have he₁ := (Nat.mul_le_mul_left r (by omega : 1537 ≤ n+1)).trans_lt hh
      have he₂ := (Nat.mul_le_mul_left r (by omega : 11009 ≤ n+1)).trans_lt hh
      have hs : score (small T') = 1 + score (small T) := by
        dsimp only [T']
        rw [if_pos he₁]
        simp [score,small,before,he₂,hi,hit,hh]
      rw [he,hs,add_comm _ (1:ℚ)]
      exact add_le_add_right hp _
    · rw [show E n i = 0 from if_neg hsmall,add_zero]
      exact hp.trans hmono
  · rw [if_neg hi,add_zero]
    exact hp.trans hmono

lemma profile_cap (D N n k A B : ℕ) (T : List (ℕ × ℕ × ℕ))
    (hn : 11008 ≤ n) (hnk : k ≤ N) (hak : A ≤ k) (hkb : k ≤ B) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let hit := fun (n : ℕ) (z : ℕ × ℕ × ℕ) => if z.2.2 * (n+1) < D then (1:ℚ) else 0
    let small := fun (T : List (ℕ × ℕ × ℕ)) => T.filter (fun z => decide (z.2.2*11009 < D))
    let before := fun (B : ℕ) (z : ℕ × ℕ × ℕ) => decide (z.1 < B)
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let profile := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) => ∀ n : ℕ, 11008 ≤ n → ∀ B : ℕ,
      (∑ i ∈ Finset.range k, if i < B then E n i else 0) ≤
        (((small T).filter (before B)).map (hit n)).sum
    let ranked := (T.filter (fun z => decide (z.2.2 * 11009 < D))).insertionSort
      (fun v w => v.2.2 ≤ w.2.2)
    let test := fun iv : ℕ × ℕ =>
      ((ranked.filter (fun z => decide (z.1 < iv.2))).zipIdx).all
        (fun q => decide (14*q.2*D ≤ (iv.1+1)^2*q.1.2.2))
    profile N T → test (A,B) = true →
    14*((n:ℚ)+1)*((∑ i ∈ Finset.range k, E n i)-1) ≤ ((k:ℚ)+1)^2 := by
  intro p box best gaps cut hit small before u E profile ranked test hp ht
  have hsum := hp n hn B
  have hcount : (∑ i ∈ Finset.range k, E n i) ≤
      (∑ i ∈ Finset.range N, if i < B then E n i else 0) := by
    have h : (∑ i ∈ Finset.range k, E n i) =
        (∑ i ∈ Finset.range k, if i < B then E n i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos ((Finset.mem_range.mp hi).trans_le hkb)]
    rw [h]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk)
    intro i _ _
    unfold E
    split_ifs <;> norm_num
  have perm : ranked.Perm (small T) := List.perm_insertionSort _ _
  have hperm := ((perm.filter (before B)).map (hit n)).sum_eq
  rw [← hperm] at hsum
  have hr : 14*((n:ℚ)+1)*(↑(0:ℕ) +
      ((ranked.filter (before B)).map (hit n)).sum) ≤ 14*((n:ℚ)+1)+↑((A+1)^2 : ℕ) :=
    by_rank D ((A+1)^2) n (ranked.filter (before B)) 0 0 le_rfl (by simp) ht
  push_cast at hr
  have hest := mul_le_mul_of_nonneg_left (hcount.trans hsum)
    (show 0 ≤ 14*((n:ℚ)+1) by positivity)
  have hsq : ((A:ℚ)+1)^2 ≤ ((k:ℚ)+1)^2 := by
    gcongr
  linarith only [hest, hr, hsq]

/- A successful tick preserves the geometry, the interval estimate, two
initial exclusions and the count at each prefix and later scale. -/
set_option maxHeartbeats 900000 in
lemma correct_tick (D N : ℕ) (hD : 0 < D) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1*N < D then s else if z.1*E < D then (s.1,z::s.2) else (z::s.1,s.2)
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
    let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
        Multiset.ofList (gaps k) = (whole s + R).map pair
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D)) then q.2.1*q.2.2 else 0
    let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
    let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
      ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B →
        (∑ i ∈ Finset.range (min k n), long n i) * (D : ℚ)^2 ≤ cost T A B
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide (D ≤ w.1*(i+64)))) ++ s.1,
          s.2.filter (fun w => decide (w.1*(i+64) < D)))
    let tick : (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) → ℕ → (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) :=
      fun state pos =>
        let i := state.2.1
        let r := refresh i state.2.2.1 (state.2.2.2.1,state.2.2.2.2.1)
        let T := state.2.2.2.2.2
        let S := r.2.1
        let z := (S[pos]?).getD (0,0)
        let x := D / (i+1)
        let y := D / (i+2)
        let ok := state.1 && decide (x * (i+1) = D) && decide (y * (i+2) = D) &&
          decide (z.1 < x + 63*y) && (decide (159 ≤ i) || decide (D ≤ (z.2-y)*10881)) &&
          decide (x ≤ z.1) && decide (z.1 ≤ z.2) &&
          S.all (fun w => decide (w.1 < x) || (decide (z.1 < w.1) || (decide (z.1 = w.1) && decide (z.2 ≤ w.2))))
        let t := (S.eraseIdx pos, r.2.2)
        let w := place r.1 (nb z.1 (z.2-y)) (place r.1 (nb (z.1-x) y) t)
        (ok,i+1,r.1,w.1,w.2,if (z.2-y)*1537 < D then (i,z.2,z.2-y)::T else T)
    let safe := fun k : ℕ => ∀ i < k,
      (cut i).1 - p i < 63*p (i+1) ∧ (i < 159 → p 10880 ≤ (cut i).2 - p (i+1))
    let hit := fun (n : ℕ) (z : ℕ × ℕ × ℕ) => if z.2.2 * (n+1) < D then (1:ℚ) else 0
    let small := fun (T : List (ℕ × ℕ × ℕ)) => T.filter (fun z => decide (z.2.2*11009 < D))
    let before := fun (B : ℕ) (z : ℕ × ℕ × ℕ) => decide (z.1 < B)
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let profile := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) => ∀ n : ℕ, 11008 ≤ n → ∀ B : ℕ,
      (∑ i ∈ Finset.range k, if i < B then E n i else 0) ≤
        (((small T).filter (before B)).map (hit n)).sum
    let valid := fun t : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      good t.2.1 t.2.2.1 (t.2.2.2.1,t.2.2.2.2.1) ∧ bounds t.2.1 t.2.2.2.2.2 ∧ safe t.2.1 ∧
        profile t.2.1 t.2.2.2.2.2
    ∀ (state : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) (pos : ℕ), state.2.1+1 ≤ N →
      (state.1 = true → valid state) → (tick state pos).1 = true → valid (tick state pos) := by
  intro p box best gaps cut nb place whole waits pair good long charge cost bounds refresh tick safe hit small before u E profile valid
  rintro ⟨ok,i,e,S,W,T⟩ pos hi ih
  let r := refresh i e (S,W)
  let z := (r.2.1[pos]?).getD (0,0)
  let x := D / (i+1)
  let y := D / (i+2)
  dsimp only [tick]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
  rintro ⟨⟨⟨⟨⟨⟨⟨h0,hu⟩,hv⟩,hstrip⟩,hhead⟩,hfit⟩,hz⟩,hmin⟩
  change x * (i+1) = D at hu
  change y * (i+2) = D at hv
  have hyx : y ≤ x := by
    have ha := Nat.mul_le_mul_left y (by omega : i+1 ≤ i+2)
    rw [hv, ← hu] at ha
    exact Nat.le_of_mul_le_mul_right ha (Nat.succ_pos _)
  have hx : 0 < x := by
    by_contra hf
    rw [Nat.eq_zero_of_not_pos hf, zero_mul] at hu
    exact hD.ne hu
  have hmem := drop_chosen r.2.1 pos (hx.trans_le hfit)
  obtain ⟨⟨hw,R,hR,heq⟩,hcharge,hsafe,hprof⟩ := ih h0
  obtain ⟨he,hw',hs⟩ := refresh_ok D i e (S,W) hw
  have hg : good i r.1 r.2 := by
    refine ⟨hw',R,hR,?_⟩
    change whole r.2 = whole (S,W) at hs
    rw [hs]
    exact heq
  obtain ⟨hg',ha,hb,hr⟩ := exact_grid_step D N i r.1 x y z r.2 hD hi he hu hv hyx hfit hz _ hmem hmin hg
  refine ⟨hg',bound_step D i z.2 (z.2-y) T hD hb hr hcharge,?_,profile_step D i z.2 (z.2-y) T hD hr hprof⟩
  change safe (i+1)
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|heq
  · exact hsafe j h
  subst j
  change z.1 < x + 63*y at hstrip
  change 159 ≤ i ∨ D ≤ (z.2-y)*10881 at hhead
  change (cut i).1 = (z.1:ℚ)/D at ha
  change (cut i).2 - p (i+1) = ((z.2-y:ℕ):ℚ)/D at hr
  have hx' : (x:ℚ)/D = p i := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D i x hD hu
  have hy' : (y:ℚ)/D = p (i+1) := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D (i+1) y hD hv
  constructor
  · rw [ha,← hx',← hy']
    have hl : (z.1:ℚ) < x + 63*y := by exact_mod_cast hstrip
    field_simp
    linarith
  · intro hh
    have hl : (D:ℚ) ≤ ((z.2-y:ℕ):ℚ)*10881 := by
      exact_mod_cast hhead.resolve_left hh.not_ge
    rw [hr]
    change 1 / ((10880:ℕ) + (1:ℚ)) ≤ _
    push_cast
    field_simp
    linarith

lemma interval_bound {D n B C : ℕ} (hD : 0 < D) (hn : 1 ≤ n) (hB : n ≤ B)
    (hC : 48*(B+2)*C ≤ 7*D*D) (v : ℚ) (hv : v * (D:ℚ)^2 ≤ C) :
    v ≤ (1/6)*(1 / ((n:ℚ)+1) - 1 / (((n*8 : ℕ):ℚ)+1)) := by
  have hpos : (0:ℚ) < D := by exact_mod_cast hD
  have hcn : (48 : ℚ)*((n:ℚ)+2)*C ≤ 7*D*D := by
    exact_mod_cast le_trans
      (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 48 (Nat.add_le_add_right hB 2))) hC
  have hh : v ≤ 7/(48*((n:ℚ)+2)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    have hp := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℚ) ≤ 48*((n:ℚ)+2))
    linarith only [hcn,hp]
  apply hh.trans
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  push_cast
  field_simp
  nlinarith

/- Induct over the supplied indices. The two interval covers below are
independent. One bounds area and the other bounds all later prefix counts. -/
set_option maxHeartbeats 1200000 in
lemma replay (D N : ℕ) (cert : List ℕ) (blocks spans : List (ℕ × ℕ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1*N < D then s else if z.1*E < D then (s.1,z::s.2) else (z::s.1,s.2)
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D)) then q.2.1*q.2.2 else 0
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide (D ≤ w.1*(i+64)))) ++ s.1,
          s.2.filter (fun w => decide (w.1*(i+64) < D)))
    let tick : (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) → ℕ → (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) :=
      fun state pos =>
        let i := state.2.1
        let r := refresh i state.2.2.1 (state.2.2.2.1,state.2.2.2.2.1)
        let T := state.2.2.2.2.2
        let S := r.2.1
        let z := (S[pos]?).getD (0,0)
        let x := D / (i+1)
        let y := D / (i+2)
        let ok := state.1 && decide (x * (i+1) = D) && decide (y * (i+2) = D) &&
          decide (z.1 < x + 63*y) && (decide (159 ≤ i) || decide (D ≤ (z.2-y)*10881)) &&
          decide (x ≤ z.1) && decide (z.1 ≤ z.2) &&
          S.all (fun w => decide (w.1 < x) || (decide (z.1 < w.1) || (decide (z.1 = w.1) && decide (z.2 ≤ w.2))))
        let t := (S.eraseIdx pos, r.2.2)
        let w := place r.1 (nb z.1 (z.2-y)) (place r.1 (nb (z.1-x) y) t)
        (ok,i+1,r.1,w.1,w.2,if (z.2-y)*1537 < D then (i,z.2,z.2-y)::T else T)
    let passes := fun (T : List (ℕ × ℕ × ℕ)) (iv : ℕ × ℕ) =>
      decide (48 * (iv.2+2) * (T.map (charge iv.1 iv.2)).sum ≤ 7 * D * D)
    let start : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) := (true,0,0,[(D,D)],[],[])
    let out := cert.foldl tick start
    let ranked := (out.2.2.2.2.2.filter (fun z => decide (z.2.2 * 11009 < D))).insertionSort
      (fun v w => v.2.2 ≤ w.2.2)
    let test := fun iv : ℕ × ℕ =>
      ((ranked.filter (fun z => decide (z.1 < iv.2))).zipIdx).all
        (fun q => decide (14*q.2*D ≤ (iv.1+1)^2*q.1.2.2))
    let hit := fun (n : ℕ) (z : ℕ × ℕ × ℕ) => if z.2.2 * (n+1) < D then (1:ℚ) else 0
    let small := fun (T : List (ℕ × ℕ × ℕ)) => T.filter (fun z => decide (z.2.2*11009 < D))
    let before := fun (B : ℕ) (z : ℕ × ℕ × ℕ) => decide (z.1 < B)
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    let _profile := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) => ∀ n : ℕ, 11008 ≤ n → ∀ B : ℕ,
      (∑ i ∈ Finset.range k, if i < B then E n i else 0) ≤
        (((small T).filter (before B)).map (hit n)).sum
    (0 < D ∧ cert.length = N ∧ out.1 = true ∧ blocks.all (passes out.2.2.2.2.2) = true ∧ spans.all test = true) →
    (∀ i < N, (cut i).1 - p i < 63*p (i+1) ∧ (i < 159 → p 10880 ≤ (cut i).2 - p (i+1))) ∧
    (∀ n k : ℕ, 11008 ≤ n → k ≤ N → (∃ iv ∈ spans, iv.1 ≤ k ∧ k ≤ iv.2) →
      14*((n:ℚ)+1)*((∑ i ∈ Finset.range k, E n i)-1) ≤ ((k:ℚ)+1)^2) ∧
    ∀ n ≤ N, (∃ iv ∈ blocks, 1536 ≤ iv.1 ∧ iv.1 ≤ n ∧ n ≤ iv.2) →
      (∑ i ∈ Finset.range n, long n i) ≤ (1/6)*(p n - p (n*8)) := by
  intro p box best gaps cut nb place long charge refresh tick passes start out ranked test hit small before u E profile h
  let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
    Multiset.ofList s.1 + Multiset.ofList s.2
  let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
  let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
  let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
    waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
      Multiset.ofList (gaps k) = (whole s + R).map pair
  let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
  let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
    ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B →
      (∑ i ∈ Finset.range (min k n), long n i) * (D : ℚ)^2 ≤ cost T A B
  let safe := fun k : ℕ => ∀ i < k,
    (cut i).1 - p i < 63*p (i+1) ∧ (i < 159 → p 10880 ≤ (cut i).2 - p (i+1))
  let valid := fun t : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
    good t.2.1 t.2.2.1 (t.2.2.2.1,t.2.2.2.2.1) ∧ bounds t.2.1 t.2.2.2.2.2 ∧ safe t.2.1 ∧
      profile t.2.1 t.2.2.2.2.2
  obtain ⟨hD,hN,hcheck,hblocks,hspans⟩ := h
  have count (xs : List ℕ) : (xs.foldl tick start).2.1 = xs.length := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      rw [List.foldl_append,List.length_append]
      exact congrArg Nat.succ ih
  have hv (xs : List ℕ) : xs.length ≤ N → (xs.foldl tick start).1 = true →
      valid (xs.foldl tick start) := by
    induction xs using List.reverseRecOn with
    | nil =>
      intro _ _
      change good 0 0 ([(D,D)],[]) ∧ bounds 0 [] ∧ safe 0 ∧ profile 0 []
      refine ⟨⟨by simp [waits],0,by simp,?_⟩,?_,by simp [safe],by simp [profile,small]⟩
      · have hd : (D:ℚ) ≠ 0 := by positivity
        change Multiset.ofList ([(1,1)] : List (ℚ × ℚ)) =
          ((Multiset.ofList [(D,D)] + Multiset.ofList []) + 0).map pair
        simp [pair,hd]
      · intro A B n _ _ _
        simp [cost]
    | append_singleton xs x ih =>
      intro hx
      rw [List.length_append,List.length_singleton] at hx
      rw [List.foldl_append]
      exact correct_tick D N hD _ x (by rw [count]; exact hx) (ih (by omega))
  have hv' := hv cert hN.le hcheck
  constructor
  · have hs := hv'.2.2.1
    rw [count cert,hN] at hs
    exact hs
  constructor
  · intro n k hn hk span
    obtain ⟨⟨A,B⟩,hm,ha,hb⟩ := span
    have hs := hv'.2.2.2
    rw [count cert,hN] at hs
    exact profile_cap D N n k A B out.2.2.2.2.2 hn hk ha hb hs
      (List.all_eq_true.mp hspans _ hm)
  intro n hn cover
  obtain ⟨⟨A,B⟩,hi,ha,han,hnb⟩ := cover
  have hpass := of_decide_eq_true (List.all_eq_true.mp hblocks (A,B) hi)
  have hc := hv'.2.1 A B n ha han hnb
  change 1536 ≤ A at ha
  change A ≤ n at han
  rw [count cert, hN, min_eq_right hn] at hc
  exact interval_bound (C:=cost out.2.2.2.2.2 A B) hD (by omega) hnb hpass _ hc

/- D is the least common multiple through 10881. Each list entry selects
a position after refreshing eligibility. All checks run in the kernel. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 34000 in
lemma finite_band :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
    let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
    (∀ i < 10880, (cut i).1 - p i < 63*p (i+1) ∧ (i < 159 → p 10880 ≤ (cut i).2 - p (i+1))) ∧
    (∀ n k : ℕ, 11008 ≤ n → k ≤ 10880 →
      14*((n:ℚ)+1)*((∑ i ∈ Finset.range k, E n i)-1) ≤ ((k:ℚ)+1)^2) ∧
    ∀ n : ℕ, 1536 ≤ n → n ≤ 10880 →
      (∑ i ∈ Finset.range n, long n i) ≤ (1/6)*(p n - p (n*8)) := by
  intro p box best gaps cut long u E
  let D : ℕ := 29452742662578184167956171809952758241895642035003880651655770382909682353828420481022391798394424840679657315288985450217740342691151848770615123256495976817829010268942430875503736225574472852622682587442079996336727953512965021456821294143006497711582762903063258075289367713876550918159466346112210815166815002142906170210243845186186356823530821672723232638869335951873604540190447779372921160542916400625213885467087189256124508760194761247496960076037763110474824337224700002551438532285145409808280761628285511496769753253936071170008214000259243244696374934833725576378968805182295586971006980568648310173227361215313881782205021565535590528728666701378164301630678528277021790161537644861383357930277398812697183485166432265090912121934752381213691260045482071211653031091519520796681143698588228919360525431074896579784777289309787374403686702895468294053717738175181114702572136245546790958772368427029077595454628975423408647520065022926840858440950369667204052721906573121076077067404571991579915737124492873223421384041270391606446574569305076706097720799602981602343342699340394356181288943803734262072336419617579106659418784116701488153085092744314229386963335557063721514930167481566917277047970734686970915418340017087604701520870444285878765008674224786476578156799222676114299140640905448073781769132211396598965695339666948995419575095035570718093193881856042470189639775036427239971100577953870036451701261217476977403968043603818922736324919058908754603076015260874847424220765262896110055993602951422920142388067633327777031522543144474626977218914709852711314561066691070276243127079125829116284503610186784301151585011704665721576527245207115282456674930225986441868015045944680478911059295340150799205441073148036042082379369662707995623933831258648824550845446827017787518607947365302838325226579700289116944110659622655224468053345928703534448616507512883313731262364022300813075109828774543259006692317300022366627518364629704514754160783102399132939932523150255225713026240159543699506342776156687847258646832115591635634039466573949787726493377156255226262709615843558763109680768537218496083345187093527653971661124901798274963179324280260794751468647451425172715677370735699342641989389859774885466968851712891755250089759001657524707838713432944695975477967942951034812048497000250122340365875965255000577212890145465515370842556037247005056043017737072028789223615874675772694732187570135344363071554052613841423398904025809815875134765368677825454945174979326607390937645023618396861280884207971488899633163354768152460043380373223014344586238368530058693863822674713683268946710826660819280416397708546987542557838394442453400030995505829057156976721242730980805232280032066960374531727718071840965402130949446567804323415401635025442254838446576732939587632807405525949066998412339106551239847826204666989671866783454129037635700354006797142141007437463357469282238056261876817778797642198582982288698602925487271073657659580042783476661385193119224342040595057173960398301172715592070538238149356338314486076826216916073735522524128536712926853189760922106881329280297111626308339823782120768603054037342335082180883439792717477105683613056710716424174564306365616159031660065279608607588347927439681610603913610268576542674705630001578869394730107008767599304217416296828823804116851497846589990641128946821642587093353711978533830329091444080493032949807889065570104638741028244879439160210254567108528261898927238613416680436174815354219740687159548395066906157475102926937576613498335602995432382983210991317266898823996856558519993577885540736894145786813886201867593386840233799006208263288130068141900220343415214791992343330854652725320508860413179561920757661176270584701621179438275492538341042116178126108745735565532601883054580561125845497891667698733217990665105464309093248734491347773820968459102056420639691972502495748548440741887961970960033041174017520156754901360640654793501495319745145723405820065284154964611653614972145407277208268386070514461971687618367749056103902592326597030977798547653054054417009558804368302590658489011035705044067916382137686319085074157225505469267585286015561351909526808112810876460271692562688117970246817372073712273627284015198426154849889640200032036483384329073037497931982878074431320899016554826239475695540391518010049713095499069059802519097096997412895059773652344516329348468901418617817894448421547879824791355623751736924466297773023848399932569874295312815528116085875739671015010573545360945214911938250298289338720303181208480633553569255991327686551844015723150925899785255314473304104197817406502871082102906342575069175842718581641163282058651983232075495018408512950246034787464262809652925909557454554700800000
  let N : ℕ := 10880
  let cert : List ℕ := [0,0,0,0,0,2,3,0,3,1,5,0,2,1,1,1,1,1,2,5,5,0,0,3,6,0,0,5,1,8,1,8,1,2,1,0,2,1,1,0,10,5,0,10,
    0,0,11,7,5,7,7,2,0,8,0,3,4,0,6,0,1,0,1,0,10,11,0,8,0,14,0,15,1,0,0,0,1,1,2,15,0,3,13,0,4,0,0,0,
    3,2,9,3,0,0,0,0,0,0,0,0,5,0,0,1,0,6,0,0,0,6,0,0,0,0,0,3,6,0,0,4,0,0,3,0,0,0,0,0,0,0,9,0,
    0,0,0,0,3,0,0,12,1,0,0,0,0,0,0,0,0,1,0,0,10,8,1,1,4,0,0,0,0,1,1,0,0,0,0,0,6,0,9,0,0,0,0,5,
    0,2,0,7,4,0,6,0,0,5,0,0,4,0,3,0,3,9,0,0,0,0,0,0,9,9,1,0,0,0,0,0,0,0,0,0,8,0,0,8,0,0,8,1,
    0,0,0,6,0,0,2,0,1,0,0,2,0,0,0,0,0,0,0,3,0,2,0,0,1,0,0,2,0,0,0,0,0,0,0,0,6,1,0,0,0,0,0,0,
    0,0,5,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,4,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,3,0,
    0,0,2,0,0,2,0,0,0,0,0,0,10,0,0,5,0,0,9,1,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,5,
    0,3,5,0,0,0,0,0,0,1,1,0,0,0,0,6,0,0,4,0,0,2,0,0,0,0,0,2,0,0,1,0,11,0,0,3,0,0,0,4,0,0,8,9,
    0,4,6,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,1,0,0,0,0,3,3,2,
    0,0,0,1,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,3,2,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,9,3,0,0,0,4,0,0,0,0,0,0,0,0,0,1,
    2,5,0,0,4,0,1,0,0,0,1,4,0,0,4,0,0,0,0,0,0,0,0,5,1,0,0,2,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,
    0,1,2,2,11,0,0,11,3,7,0,5,0,0,0,0,0,0,7,0,0,0,0,6,0,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,2,0,0,0,0,0,2,1,0,0,0,3,0,0,0,0,0,2,0,0,5,0,4,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,2,2,0,0,0,0,1,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,1,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,3,
    0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,9,0,8,0,
    0,9,0,5,3,0,0,6,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,6,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,0,0,0,4,0,0,0,0,0,0,0,
    0,0,3,1,0,4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,
    0,0,0,4,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,3,0,7,0,0,0,0,7,1,0,0,0,0,0,5,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,
    0,0,0,1,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,4,0,4,9,0,9,7,0,0,0,6,0,0,0,0,
    0,7,0,0,0,2,0,0,0,2,0,6,1,4,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,1,0,0,2,3,0,4,6,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,5,2,0,0,0,0,0,0,3,0,0,0,
    0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,1,0,0,0,0,0,0,2,0,5,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,
    0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,5,0,0,0,5,2,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,
    0,4,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
    0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,5,1,0,0,0,0,0,4,0,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,3,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,
    0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,0,0,0,0,0,5,0,3,0,0,
    0,8,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,5,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,1,4,4,0,0,0,0,0,0,4,0,0,0,0,0,0,4,
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,3,0,3,
    0,0,0,0,5,0,0,0,6,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
    0,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,5,1,0,0,0,0,0,0,2,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,4,0,0,0,0,0,0,0,0,0,3,0,0,0,4,0,0,0,0,0,0,4,0,0,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,2,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,
    4,0,0,0,5,0,0,0,4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,0,0,
    2,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,
    0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,4,0,4,0,0,0,0,0,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,5,0,0,0,0,0,0,0,0,0,3,0,
    0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,2,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0,7,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,7,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,2,0,0,
    0,0,0,0,1,0,2,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,9,
    0,0,0,0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,2,0,0,4,3,0,0,0,0,0,0,0,0,4,0,0,5,0,0,5,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,
    0,0,0,0,0,6,0,5,0,3,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,0,0,3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,
    0,0,0,0,2,0,4,0,4,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    0,3,0,0,0,0,0,1,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,4,0,0,0,0,0,0,0,0,
    0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,1,1,0,0,
    0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,0,3,0,0,0,2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    0,0,0,0,0,0,0,1,0,1,0,2,0,0,0,0,0,0,0,0,0,0,3,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,2,3,1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,5,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,4,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,3,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
    0,0,0,1,13,0,0,0,0,0,11,0,0,0,0,0,0,7,0,5,0,0,0,0,0,9,0,0,0,4,0,0,0,0,0,0,0,0,3,0,5,0,0,0,
    0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,4,3,3,4,0,4,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,
    0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    5,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,5,0,0,0,5,1,0,0,
    0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,4,4,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,3,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,6,1,4,0,4,0,0,3,0,3,
    0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
    0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,
    0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,5,0,0,0,
    1,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,
    0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,5,5,0,0,0,
    0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,2,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,4,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,3,0,1,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,
    0,5,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,5,0,5,0,0,0,
    4,3,0,0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2,2,0,0,0,0,0,0,0,0,7,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,6,0,0,6,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,2,4,0,5,5,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,4,4,0,0,0,
    0,0,0,0,0,0,0,4,0,1,1,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,
    0,0,0,0,4,0,0,0,0,0,0,0,3,0,0,8,0,0,0,0,7,0,0,0,0,0,4,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,4,
    0,4,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,1,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,4,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,
    2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,
    0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3,0,
    0,0,0,0,0,0,0,2,5,0,0,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,3,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,0,2,0,0,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    0,0,2,2,3,0,3,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,
    7,0,1,0,0,0,6,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,3,0,0,0,0,0,0,3,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,
    0,0,2,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,3,0,0,0,
    0,0,3,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,2,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,
    0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,2,1,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,4,0,4,1,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,2,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,0,0,0,0,0,0,0,0,3,0,0,0,0,0,3,0,0,4,0,0,0,0,
    4,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,2,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,4,0,0,0,4,0,0,0,
    0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,5,0,4,0,
    0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,2,
    0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,
    0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,4,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,3,1,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,2,0,
    0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,2,0,0,0,0,0,2,2,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,2,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,
    0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,3,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    0,0,0,0,0,0,0,2,0,0,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,7,0,2,3,0,0,7,0,0,0,0,7,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,
    6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,4,0,0,4,0,0,0,0,0,0,0,0,0,0,4,0,0,
    0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,
    0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,
    0,3,1,0,0,0,0,0,0,4,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,2,0]
  let blocks : List (ℕ × ℕ) := [(1536,2048),(2049,2560),(2561,3072),(3073,4096),(4097,5120),(5121,6144),(6145,9216),(9217,10880)]
  let spans : List (ℕ × ℕ) := [(0,632),(633,937),(938,1184),(1185,1364),(1365,1416),(1417,1468),(1469,1616),(1617,1749),(1750,1919),(1920,2063),(2064,2424),(2425,2795),(2796,3105),(3106,3428),(3429,3939),(3940,4416),(4417,5059),(5060,6013),(6014,7513),(7514,10294),(10295,10880)]
  have hcheck := replay D N cert blocks spans (by decide +kernel)
  refine ⟨hcheck.1,?_,?_⟩
  · intro n k hn hk
    apply hcheck.2.1 n k hn hk
    by_cases h0 : k ≤ 632
    · exact ⟨(0,632),by decide,show 0 ≤ k by omega,show k ≤ 632 by omega⟩
    by_cases h1 : k ≤ 937
    · exact ⟨(633,937),by decide,show 633 ≤ k by omega,show k ≤ 937 by omega⟩
    by_cases h2 : k ≤ 1184
    · exact ⟨(938,1184),by decide,show 938 ≤ k by omega,show k ≤ 1184 by omega⟩
    by_cases h3 : k ≤ 1364
    · exact ⟨(1185,1364),by decide,show 1185 ≤ k by omega,show k ≤ 1364 by omega⟩
    by_cases h4 : k ≤ 1416
    · exact ⟨(1365,1416),by decide,show 1365 ≤ k by omega,show k ≤ 1416 by omega⟩
    by_cases h5 : k ≤ 1468
    · exact ⟨(1417,1468),by decide,show 1417 ≤ k by omega,show k ≤ 1468 by omega⟩
    by_cases h6 : k ≤ 1616
    · exact ⟨(1469,1616),by decide,show 1469 ≤ k by omega,show k ≤ 1616 by omega⟩
    by_cases h7 : k ≤ 1749
    · exact ⟨(1617,1749),by decide,show 1617 ≤ k by omega,show k ≤ 1749 by omega⟩
    by_cases h8 : k ≤ 1919
    · exact ⟨(1750,1919),by decide,show 1750 ≤ k by omega,show k ≤ 1919 by omega⟩
    by_cases h9 : k ≤ 2063
    · exact ⟨(1920,2063),by decide,show 1920 ≤ k by omega,show k ≤ 2063 by omega⟩
    by_cases h10 : k ≤ 2424
    · exact ⟨(2064,2424),by decide,show 2064 ≤ k by omega,show k ≤ 2424 by omega⟩
    by_cases h11 : k ≤ 2795
    · exact ⟨(2425,2795),by decide,show 2425 ≤ k by omega,show k ≤ 2795 by omega⟩
    by_cases h12 : k ≤ 3105
    · exact ⟨(2796,3105),by decide,show 2796 ≤ k by omega,show k ≤ 3105 by omega⟩
    by_cases h13 : k ≤ 3428
    · exact ⟨(3106,3428),by decide,show 3106 ≤ k by omega,show k ≤ 3428 by omega⟩
    by_cases h14 : k ≤ 3939
    · exact ⟨(3429,3939),by decide,show 3429 ≤ k by omega,show k ≤ 3939 by omega⟩
    by_cases h15 : k ≤ 4416
    · exact ⟨(3940,4416),by decide,show 3940 ≤ k by omega,show k ≤ 4416 by omega⟩
    by_cases h16 : k ≤ 5059
    · exact ⟨(4417,5059),by decide,show 4417 ≤ k by omega,show k ≤ 5059 by omega⟩
    by_cases h17 : k ≤ 6013
    · exact ⟨(5060,6013),by decide,show 5060 ≤ k by omega,show k ≤ 6013 by omega⟩
    by_cases h18 : k ≤ 7513
    · exact ⟨(6014,7513),by decide,show 6014 ≤ k by omega,show k ≤ 7513 by omega⟩
    by_cases h19 : k ≤ 10294
    · exact ⟨(7514,10294),by decide,show 7514 ≤ k by omega,show k ≤ 10294 by omega⟩
    exact ⟨(10295,10880),by decide,show 10295 ≤ k by omega,show k ≤ 10880 by omega⟩
  intro n hn hN
  apply hcheck.2.2 n hN
  by_cases h0 : n ≤ 2048
  · exact ⟨(1536,2048),by decide,by decide,show 1536 ≤ n by omega,show n ≤ 2048 by omega⟩
  by_cases h1 : n ≤ 2560
  · exact ⟨(2049,2560),by decide,by decide,show 2049 ≤ n by omega,show n ≤ 2560 by omega⟩
  by_cases h2 : n ≤ 3072
  · exact ⟨(2561,3072),by decide,by decide,show 2561 ≤ n by omega,show n ≤ 3072 by omega⟩
  by_cases h3 : n ≤ 4096
  · exact ⟨(3073,4096),by decide,by decide,show 3073 ≤ n by omega,show n ≤ 4096 by omega⟩
  by_cases h4 : n ≤ 5120
  · exact ⟨(4097,5120),by decide,by decide,show 4097 ≤ n by omega,show n ≤ 5120 by omega⟩
  by_cases h5 : n ≤ 6144
  · exact ⟨(5121,6144),by decide,by decide,show 5121 ≤ n by omega,show n ≤ 6144 by omega⟩
  by_cases h6 : n ≤ 9216
  · exact ⟨(6145,9216),by decide,by decide,show 6145 ≤ n by omega,show n ≤ 9216 by omega⟩
  exact ⟨(9217,10880),by decide,by decide,show 9217 ≤ n by omega,show n ≤ 10880 by omega⟩

/- Round a long prefix upward to the next sample. The new length is at
most 9/8 of the original. The slack from 18 to 14 covers its square. -/
lemma next_sample (k : ℕ) (hk : 10880 < k) :
    ∃ t j : ℕ, 8 < j ∧ j ≤ 16 ∧ k ≤ j*2^t ∧ 8*(j*2^t) ≤ 9*k := by
  have upper : ∃ t : ℕ, k ≤ 16*2^t := by
    refine ⟨k,?_⟩
    have := Nat.lt_two_pow_self (n:=k)
    omega
  let t := Nat.find upper
  have ht : k ≤ 16*2^t := Nat.find_spec upper
  have hb : 8*2^t < k := by
    cases he : t with
    | zero => norm_num; omega
    | succ l =>
      have hl : l < Nat.find upper := by
        change l < t
        rw [he]
        omega
      have := Nat.find_min upper hl
      rw [pow_succ]
      omega
  have candidates : ∃ j : ℕ, k ≤ j*2^t := ⟨16,ht⟩
  let j := Nat.find candidates
  have hj : k ≤ j*2^t := Nat.find_spec candidates
  have hj' : 8 < j := by
    by_contra! h
    exact hb.not_ge (hj.trans (Nat.mul_le_mul_right _ h))
  have hu : j ≤ 16 := Nat.find_min' candidates ht
  refine ⟨t,j,hj',hu,hj,?_⟩
  have hlt : j-1 < Nat.find candidates := by change j-1 < j; omega
  have h := Nat.find_min candidates hlt
  change ¬ k ≤ (j-1)*2^t at h
  rw [Nat.sub_mul, one_mul] at h
  omega

lemma carry_profile (n k l : ℕ) (hl : 8*l ≤ 9*k) (a b : ℚ) (hab : a ≤ b)
    (hb : 18*((n:ℚ)+1)*(b-1) ≤ ((l:ℚ)+1)^2) :
    14*((n:ℚ)+1)*(a-1) ≤ ((k:ℚ)+1)^2 := by
  have hx : (8:ℚ)*l ≤ 9*k := by exact_mod_cast hl
  have hh : (8*((l:ℚ)+1))^2 ≤ (9*((k:ℚ)+1))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have ha := mul_le_mul_of_nonneg_left hab (show 0 ≤ (n:ℚ)+1 by positivity)
  linarith only [ha,hb,hh,sq_nonneg ((k:ℚ)+1)]

/- The first checkpoint after 10880 is 11008. Apply the certificate for
prefixes through 10880 and monotonicity between later samples. -/
lemma large_checkpoint (h₁ : H1) (h₂ : H2) (r e : ℕ)
    (hr : 48 ≤ r) (hr' : r < 96) (he : 5 ≤ e) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let long := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).2 - p (i+1) ∧ (cut i).2 - p (i+1) < p n
      then (cut i).2 * ((cut i).2 - p (i+1)) else 0
    let n := r * 2^e
    10880 < n →
    (∑ i ∈ Finset.range n, long n i) ≤ (1/6)*(p n - p (n*8)) := by
  intro p box best gaps cut long n hn
  let born := fun n k : ℕ => ((Finset.range k).filter (fun i => p n ≤ (cut i).1 - p i)).card
  let live := fun n k : ℕ => ((gaps k).filter (fun z => decide (p n ≤ z.1))).length
  let u : ℕ → ℚ := fun i => (cut i).2 - p (i+1)
  let E := fun n i : ℕ => if 0 < u i ∧ u i < p n then (1:ℚ) else 0
  let A := fun n k : ℕ => ∑ i ∈ Finset.range k, E n i
  have bal (k : ℕ) (hk : k ≤ n) : A n k + live n k = 1 + (born n k:ℚ) := balance n k hk
  have checked : ∀ i < 10880, (cut i).1 - p i < 63*p (i+1) ∧
      (i < 159 → p 10880 ≤ (cut i).2 - p (i+1)) := finite_band.1
  apply count_suffices n hn
  · intro j hj
    exact (checked j (by omega)).2 hj
  · have h : 192*(1 + born n n) ≤ 7*(n+1) :=
      moderate_enough n hn (fun i hi => (checked i hi).1) (h₁ r e hr hr' he hn)
    have hh : 192*(1 + (born n n:ℚ)) ≤ 7*((n:ℚ)+1) := by exact_mod_cast h
    change 192*A n n ≤ 7*((n:ℚ)+1)
    linarith only [hh,bal n le_rfl, Nat.cast_nonneg (α := ℚ) (live n n)]
  · intro k hk
    rcases le_or_gt k 10880 with hs|hs
    · have h7 : 7 ≤ e := by
        by_contra! h
        have hv := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : e ≤ 6)
        have hu := Nat.mul_le_mul (show r ≤ 95 by omega) hv
        change n ≤ 95*2^6 at hu
        omega
      have hd : 128 ∣ n := dvd_mul_of_dvd_right (pow_dvd_pow 2 h7) _
      obtain ⟨j,hj⟩ := hd
      exact finite_band.2.1 n k (by omega) hs
    obtain ⟨t,j,hj,hj',hkl,hsize⟩ := next_sample k hs
    let l := j*2^t
    have hl : l ≤ n := by change 8*l ≤ 9*k at hsize; omega
    have h : 18*(n+1)*born n l ≤ (l+1)^2 + 18*(n+1)*live n l :=
      h₂ r e hr hr' he j t hj hj' (hs.trans_le hkl) hl
    have hh : 18*((n:ℚ)+1)*born n l ≤ ((l:ℚ)+1)^2 + 18*((n:ℚ)+1)*live n l := by
      exact_mod_cast h
    have hq := congrArg (fun x : ℚ => 18*((n:ℚ)+1)*x) (bal l hl)
    have hsub : A n k ≤ A n l := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl)
      intro i _ _
      dsimp only [E]
      split <;> norm_num
    exact carry_profile n k l hsize _ _ hsub (by linarith only [hh,hq])

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.H1
  intro p box best gaps cut r e hr hr' he
  let n := r*2^e
  have hn : 1536 ≤ n :=
    calc
      1536 = (48:ℕ)*2^5 := by norm_num
      _ ≤ r*2^e := Nat.mul_le_mul hr (Nat.pow_le_pow_right (by decide) he)
  rcases le_or_gt n 10880 with h|h
  · exact finite_band.2.2 n hn h
  · exact large_checkpoint h₁ h₂ r e hr hr' he h

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H1_R1
