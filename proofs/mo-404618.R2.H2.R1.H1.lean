import OMAReductions.R_mo_404618_R2_H2_R1

-- Proof of mo-404618.R2.H2.R1.H1: finite strip x ≤ 54 of MathOverflow 404618.
-- Credit: @bdolan02.
-- Adapted machinery:
--   * `repeat_block`, `board_agrees`, `drift_ne` adapted from @kumagi
--     (mo-404618.R2.H1.R2).
--   * `Travelling` (`Grid`, `Window`, `Seed`, `compareAt`, `follow`, `close`,
--     `travel`) adapted from @longvvy (mo-404618.R2.H1.R2.H2), unified here
--     with head-on exchange endpoints and a single-ant non-interacting
--     bounding-box certificate covering 120 of the 303 offsets.
--   * Reduction `mo-404618.R2.H2.R1` by @sbkoth; `toggle_mem` from
--     `mo-404618.R2` by @Aranduil.

open OMA.S_mo_404618 Function

namespace MO404618_R2H2R1H1

/-! ### Part 1: Unswapped periodicity, exchange contradiction, and escape contradiction -/

def tauFixed (s : Configuration) : Prop :=
  s.first.position =
    (s.second.position.1 - s.second.direction.1,
     s.second.position.2 - s.second.direction.2) ∧
  s.first.direction =
    (-s.second.direction.1, -s.second.direction.2)

private lemma ant_phase (s0 : Configuration)
    (h0 : s0.first.direction = (0, 1) ∧ s0.first.position = (0, 0)) (t : ℕ) :
    let a := (step^[t] s0).first
    (t % 2 = 0 → a.direction.1 = 0 ∧ (a.position.1 + a.position.2) % 2 = 0) ∧
    (t % 2 = 1 → a.direction.2 = 0 ∧ (a.position.1 + a.position.2) % 2 = 1) ∧
    (a.direction.1.natAbs + a.direction.2.natAbs = 1) := by
  induction t with
  | zero =>
    simp [h0.1, h0.2]
  | succ t ih =>
    rw [iterate_succ_apply']
    rcases ih with ⟨he, ho, hlen⟩
    generalize step^[t] s0 = s at he ho hlen ⊢
    rcases s with ⟨B, ⟨⟨x, y⟩, ⟨dx, dy⟩⟩, a2⟩
    dsimp only [step, moveAnt] at he ho hlen ⊢
    by_cases hmem : (x, y) ∈ B <;> simp only [hmem, ↓reduceIte]
    · refine ⟨fun h => ?_, fun h => ?_, by omega⟩
      · have hodd : t % 2 = 1 := by omega
        obtain ⟨hdy, hp⟩ := ho hodd
        have hdx : dx = 1 ∨ dx = -1 := by omega
        rcases hdx with rfl | rfl <;> simp [hdy] <;> omega
      · have heven : t % 2 = 0 := by omega
        obtain ⟨hdx, hp⟩ := he heven
        have hdy : dy = 1 ∨ dy = -1 := by omega
        rcases hdy with rfl | rfl <;> simp [hdx] <;> omega
    · refine ⟨fun h => ?_, fun h => ?_, by omega⟩
      · have hodd : t % 2 = 1 := by omega
        obtain ⟨hdy, hp⟩ := ho hodd
        have hdx : dx = 1 ∨ dx = -1 := by omega
        rcases hdx with rfl | rfl <;> simp [hdy] <;> omega
      · have heven : t % 2 = 0 := by omega
        obtain ⟨hdx, hp⟩ := he heven
        have hdy : dy = 1 ∨ dy = -1 := by omega
        rcases hdy with rfl | rfl <;> simp [hdx] <;> omega

lemma return_eq_self {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs) {T : ℕ}
    (hret : Returns 0 (x, y) T) :
    step^[T] (initial 0 (x, y)) = initial 0 (x, y) := by
  have hph := ant_phase (initial 0 (x, y)) ⟨rfl, rfl⟩ T
  rcases hret with ⟨hb, ⟨hf, hs⟩ | ⟨hf, hs⟩⟩
  · cases hst : step^[T] (initial 0 (x, y)) with
    | mk B a1 a2 =>
      simp only [hst] at hb hf hs
      change Configuration.mk B a1 a2 = Configuration.mk (initial 0 (x, y)).black
        (initial 0 (x, y)).first (initial 0 (x, y)).second
      rw [hb, hf, hs]
  · exfalso
    have hdir : (step^[T] (initial 0 (x, y))).first.direction = (0, 1) := by
      rw [hf]; rfl
    have hpos : (step^[T] (initial 0 (x, y))).first.position = (x, y) := by
      rw [hf]; rfl
    have hTeven : T % 2 = 0 := by
      by_contra hodd
      have h1 : T % 2 = 1 := by omega
      have hdy := (hph.2.1 h1).1
      rw [hdir] at hdy
      omega
    have hsum := (hph.1 hTeven).2
    rw [hpos] at hsum
    obtain ⟨kx, hkx⟩ := ho
    obtain ⟨ky, hky⟩ := he
    omega

lemma iterate_mul_fixed {s : Configuration} {T : ℕ} (h : step^[T] s = s) (k : ℕ) :
    step^[k * T] s = s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, iterate_add_apply, h, ih]

lemma iterate_mod_fixed {s : Configuration} {T : ℕ} (h : step^[T] s = s) (m : ℕ) :
    step^[m] s = step^[m % T] s := by
  conv_lhs => rw [show m = m % T + m / T * T by rw [Nat.mul_comm, Nat.mod_add_div]]
  rw [iterate_add_apply, iterate_mul_fixed h]

lemma false_of_tauFixed {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs) {T : ℕ}
    (hT : IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T)
    (hnomid : ∀ k : ℕ, k < T → ¬ tauFixed (step^[k] (initial 0 (x, y))))
    {m : ℕ} (hm : tauFixed (step^[m] (initial 0 (x, y)))) : False := by
  have hfix := return_eq_self ho he hT.1.2
  rw [iterate_mod_fixed hfix m] at hm
  exact hnomid (m % T) (Nat.mod_lt m hT.1.1) hm

-- Adapted from @kumagi (mo-404618.R2.H1.R2)
lemma shifted_move (s t : Finset Cell) (u v : Ant) (d : Cell)
    (e : v = ⟨u.position + d, u.direction⟩)
    (h : u.position + d ∈ t ↔ u.position ∈ s) :
    moveAnt t v = ⟨(moveAnt s u).position + d, (moveAnt s u).direction⟩ := by
  subst v
  rcases u with ⟨p, ⟨x, y⟩⟩
  change p + d ∈ t ↔ p ∈ s at h
  by_cases k : p ∈ s <;> simp [moveAnt, h, k, Prod.ext_iff] <;> constructor <;> ring

lemma shifted_toggles (s t : Finset Cell) (x y z a b : Cell)
    (h : z + a ∈ t ↔ z ∈ s)
    (hy : y + b = z + a ↔ y = z) :
    z + a ∈ toggle (toggle t (x + a)) (y + b) ↔ z ∈ toggle (toggle s x) y := by
  simp only [OMA.R_mo_404618_R2.toggle_mem, hy, add_left_inj, h]

lemma repeat_block (s : Configuration) (L : ℕ) (a b : Cell) (U V : Cell → Prop)
    (ua : ∀ z, U z → U (z + a)) (vb : ∀ z, V z → V (z + b))
    (sep : a = b ∨ ∀ z, U z → V z → False)
    (path : ∀ i < L, U (step^[i] s).first.position ∧ V (step^[i] s).second.position)
    (fa : (step^[L] s).first = ⟨s.first.position + a, s.first.direction⟩)
    (fb : (step^[L] s).second = ⟨s.second.position + b, s.second.direction⟩)
    (ca : ∀ z, U z → (z + a ∈ (step^[L] s).black ↔ z ∈ s.black))
    (cb : ∀ z, V z → (z + b ∈ (step^[L] s).black ↔ z ∈ s.black)) (m : ℕ) :
    (step^[L * m] s).first.position = s.first.position + m • a := by
  let matchAt := fun (n : ℕ) (r t : Configuration) =>
    t.first = ⟨r.first.position + n • a, r.first.direction⟩ ∧
    t.second = ⟨r.second.position + n • b, r.second.direction⟩ ∧
    (∀ z, U z → (z + n • a ∈ t.black ↔ z ∈ r.black)) ∧
    (∀ z, V z → (z + n • b ∈ t.black ↔ z ∈ r.black))
  have advance (W : Cell → Prop) (d : Cell) (cl : ∀ z, W z → W (z + d))
      (z : Cell) (h : W z) (n : ℕ) : W (z + n • d) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact cl _ ih
  have pair (n : ℕ) (x y : Cell) (hx : U x) (hy : V y) :
      x + n • a = y + n • b ↔ x = y := by
    rcases sep with eq | disj
    · rw [eq, add_left_inj]
    constructor
    · intro e
      exact (disj _ (advance U a ua x hx n) (e.symm ▸ advance V b vb y hy n)).elim
    · rintro rfl
      exact (disj x hx hy).elim
  have sameStep (n : ℕ) (r t : Configuration) (h : matchAt n r t)
      (x : U r.first.position) (y : V r.second.position) :
      matchAt n (step r) (step t) := by
    obtain ⟨f, g, c, d⟩ := h
    refine ⟨shifted_move _ _ _ _ _ f (c _ x), shifted_move _ _ _ _ _ g (d _ y), ?_, ?_⟩
    · intro z hz
      simp only [step, f, g]
      apply shifted_toggles _ _ _ _ _ _ _ (c z hz)
      rw [eq_comm, pair _ _ _ hz y, eq_comm]
    · intro z hz
      simp only [step, f, g, OMA.R_mo_404618_R2.toggle_mem, add_left_inj,
        pair n _ _ x hz, d z hz]
  have all (n : ℕ) : matchAt n s (step^[L * n] s) := by
    induction n with
    | zero => simp [matchAt]
    | succ n ih =>
      have block (i : ℕ) (hi : i ≤ L) :
          matchAt n (step^[i] s) (step^[i] (step^[L * n] s)) := by
        induction i with
        | zero => exact ih
        | succ i ih' =>
          rw [iterate_succ_apply', iterate_succ_apply' step i]
          exact sameStep _ _ _ (ih' (by omega)) (path i hi).1 (path i hi).2
      obtain ⟨f, g, c, d⟩ := block L le_rfl
      rw [Nat.mul_succ, Nat.add_comm (L * n) L, iterate_add_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [f, fa, succ_nsmul, add_comm (n • a), ← add_assoc]
      · rw [g, fb, succ_nsmul, add_comm (n • b), ← add_assoc]
      · intro z hz
        rw [succ_nsmul, add_comm (n • a), ← add_assoc, c _ (ua _ hz), ca _ hz]
      · intro z hz
        rw [succ_nsmul, add_comm (n • b), ← add_assoc, d _ (vb _ hz), cb _ hz]
  exact congrArg Ant.position (all m).1

lemma board_agrees (s t : Finset Cell) (d : Cell) (U : Cell → Prop)
    (hc : (∀ z ∈ s, U z → z + d ∈ t) ∧ (∀ z ∈ t, U (z - d) → z - d ∈ s)) :
    ∀ z, U z → (z + d ∈ t ↔ z ∈ s) := by
  intro z hz
  constructor
  · intro hit
    have back := hc.2 (z + d) hit
    rw [add_sub_cancel_right] at back
    exact back hz
  · exact fun h => hc.1 z h hz

lemma drift_ne (x a : Cell) (m : ℕ) (hm : 0 < m) (ha : a.1.natAbs = 2) :
    x ≠ x + m • a := by
  intro shift
  have dx := congrArg Prod.fst shift
  change x.1 = x.1 + m • a.1 at dx
  rw [nsmul_eq_mul] at dx
  have hn : (m : ℤ) * a.1 = 0 := by omega
  rcases mul_eq_zero.mp hn with e | e <;> omega

lemma false_of_repeat {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs) {T : ℕ}
    (hT : IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T)
    (N : ℕ) (a b : Cell) (U V : Cell → Prop)
    (ha : a.1.natAbs = 2)
    (ua : ∀ z, U z → U (z + a)) (vb : ∀ z, V z → V (z + b))
    (sep : a = b ∨ ∀ z, U z → V z → False)
    (path : ∀ i < 104, U (step^[i] (step^[N] (initial 0 (x, y)))).first.position ∧
      V (step^[i] (step^[N] (initial 0 (x, y)))).second.position)
    (fa : (step^[104] (step^[N] (initial 0 (x, y)))).first =
      ⟨(step^[N] (initial 0 (x, y))).first.position + a, (step^[N] (initial 0 (x, y))).first.direction⟩)
    (fb : (step^[104] (step^[N] (initial 0 (x, y)))).second =
      ⟨(step^[N] (initial 0 (x, y))).second.position + b, (step^[N] (initial 0 (x, y))).second.direction⟩)
    (ca : ∀ z, U z → (z + a ∈ (step^[104] (step^[N] (initial 0 (x, y)))).black ↔
      z ∈ (step^[N] (initial 0 (x, y))).black))
    (cb : ∀ z, V z → (z + b ∈ (step^[104] (step^[N] (initial 0 (x, y)))).black ↔
      z ∈ (step^[N] (initial 0 (x, y))).black)) : False := by
  set s := step^[N] (initial 0 (x, y))
  have shift := repeat_block s 104 a b U V ua vb sep path fa fb ca cb T
  have hfix := return_eq_self ho he hT.1.2
  have rep : step^[104 * T] s = s := by
    change step^[104 * T] (step^[N] (initial 0 (x, y))) = step^[N] (initial 0 (x, y))
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, iterate_mul_fixed hfix 104]
  rw [rep] at shift
  exact drift_ne s.first.position a T hT.1.1 ha shift

/-! ### Part 2: Travelling Grid, Window, Seed, and Unified Exchange/Escape Engine
    (adapted from @longvvy's `Travelling` in mo-404618.R2.H1.R2.H2) -/

structure Grid where
  v : ℕ
  w : ℕ
  h : ℕ
  X : ℤ
  Y : ℤ

def Grid.ok (g : Grid) := 1 ≤ g.v ∧ g.v ≤ g.w + 1 ∧ g.w ≤ g.v + 1 ∧ 10 ≤ g.w ∧ 10 ≤ g.h

def Grid.row (g : Grid) (z : Cell) := g.Y + z.2
def Grid.col (g : Grid) (z : Cell) := g.X + z.1 + ((g.v : ℤ) - g.w) * z.2
def Grid.addr (g : Grid) (z : Cell) := g.X + g.w * g.Y + z.1 + g.v * z.2
def Grid.idx (g : Grid) (z : Cell) := (g.addr z).toNat
def Grid.fits (g : Grid) (z : Cell) (m : ℤ) :=
  m ≤ g.row z ∧ g.row z + m < g.h ∧ m ≤ g.col z ∧ g.col z + m < g.w

def Grid.holds (g : Grid) (S : Finset Cell) (b : ℕ) :=
  (∀ z ∈ S, g.fits z 4) ∧
  ∀ z, g.fits z 0 → (z ∈ S ↔ b.testBit (g.idx z) = true)

def low (k : ℕ) := (1 <<< k) - 1

lemma low_bit (k i : ℕ) : (low k).testBit i = decide (i < k) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def rows (w d h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => d ||| (t <<< w)) h

lemma rows_bit (w d h j i : ℕ) (hd : ∀ a ≥ w, d.testBit a = false)
    (hj : j < h) (hi : i < w) :
    (rows w d h).testBit (w * j + i) = d.testBit i := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    change (d ||| (rows w d h <<< w)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [Nat.not_le.mpr hi]
    | succ j =>
      rw [Nat.mul_succ, hd _ (by omega), decide_eq_true (by omega : w * j + w + i ≥ w),
        show w * j + w + i - w = w * j + i by omega, ih j (by omega)]
      simp

def Grid.safe (g : Grid) :=
  rows g.w ((low (g.w - 8)) <<< 4) (g.h - 8) <<< (g.w * 4)

variable {g : Grid}

lemma split_addr (g : Grid) (z : Cell) : g.addr z = g.w * g.row z + g.col z := by
  unfold Grid.addr Grid.row Grid.col
  ring

lemma index_eq {z : Cell} (hz : g.fits z 0) :
    g.idx z = g.w * (g.row z).toNat + (g.col z).toNat ∧ (g.idx z : ℤ) = g.addr z := by
  have e : ((g.w * (g.row z).toNat + (g.col z).toNat : ℕ) : ℤ) = g.addr z := by
    rw [split_addr, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hz.1,
      Int.toNat_of_nonneg hz.2.2.1]
  unfold Grid.idx
  omega

lemma unique_idx {p q : Cell} (hp : g.fits p 0) (hq : g.fits q 0)
    (h : g.idx p = g.idx q) : p = q := by
  have he := (index_eq hp).1.symm.trans (h.trans (index_eq hq).1)
  have hw := hp.2.2.1
  have cp : (g.col p).toNat < g.w := by have := hp.2.2.2; omega
  have cq : (g.col q).toNat < g.w := by have := hq.2.2.2; omega
  have er := congrArg (fun n => n / g.w) he
  simp only [Nat.add_comm (g.w * _), Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
    Nat.div_eq_of_lt cp, Nat.div_eq_of_lt cq] at er
  have ep := (index_eq hp).2
  have eq := (index_eq hq).2
  have rp := hp.1
  have rq := hq.1
  unfold Grid.row at er rp rq
  have ey : p.2 = q.2 := by omega
  unfold Grid.addr at ep eq
  rw [ey] at ep
  exact Prod.ext (by omega) ey

lemma relax {z : Cell} (h : g.fits z 4) : g.fits z 0 := by
  unfold Grid.fits at *; omega

lemma safe_sound (hg : g.ok) {z : Cell} (hz : g.fits z 0)
    (h : g.safe.testBit (g.idx z) = true) : g.fits z 4 := by
  have hw := hg.2.2.2.1
  have hh := hg.2.2.2.2
  rw [Grid.safe, (index_eq hz).1, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  let i := (g.col z).toNat
  let j := (g.row z).toNat
  have hi : i < g.w := by unfold i; have := hz.2.2.2; omega
  have hj : 4 ≤ j := by
    by_contra! H
    have := Nat.mul_le_mul_left g.w (show j + 1 ≤ 4 by omega)
    rw [Nat.mul_succ] at this
    change g.w * 4 ≤ g.w * j + i ∧ _ at h
    omega
  have hd : ∀ a ≥ g.w, (low (g.w - 8) <<< 4).testBit a = false := by
    intro a ha
    rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (by omega : ¬ a - 4 < g.w - 8)]
    simp
  have r := h.2
  change (rows _ _ _).testBit (g.w * j + i - g.w * 4) = true at r
  rw [show g.w * j + i - g.w * 4 = g.w * (j - 4) + i by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left g.w hj; omega] at r
  have jt : j - 4 < g.h - 8 := by
    by_contra! hn
    have aux : ∀ n k, n ≤ k → (rows g.w (low (g.w - 8) <<< 4) n).testBit (g.w * k + i) = false := by
      intro n
      induction n with
      | zero => intro k _; exact Nat.zero_testBit _
      | succ n ih =>
        rintro (_ | k) hk
        · omega
        change (_ ||| (rows _ _ n <<< g.w)).testBit _ = false
        rw [Nat.testBit_or, Nat.mul_succ, hd _ (by omega), Nat.testBit_shiftLeft,
          show g.w * k + g.w + i - g.w = g.w * k + i by omega, ih _ (by omega)]
        simp
    rw [aux _ _ hn] at r
    contradiction
  rw [rows_bit _ _ _ _ _ hd jt hi, Nat.testBit_shiftLeft, low_bit] at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  unfold i j at *
  unfold Grid.fits at *
  omega

lemma inside_move (hg : g.ok) {p d : Cell} (hp : g.fits p 4)
    (hx : d.1.natAbs ≤ 2) (hy : d.2.natAbs ≤ 2) : g.fits (p + d) 0 := by
  have dxy : ((g.v : ℤ) - g.w) * d.2 = 0 ∨ ((g.v : ℤ) - g.w) * d.2 = d.2 ∨
      ((g.v : ℤ) - g.w) * d.2 = -d.2 := by
    unfold Grid.ok at hg
    rcases (show (g.v : ℤ) - g.w = 0 ∨ (g.v : ℤ) - g.w = 1 ∨ (g.v : ℤ) - g.w = -1 by omega)
      with e | e | e <;> simp [e]
  simp only [Grid.fits, Grid.row, Grid.col, Prod.fst_add, Prod.snd_add, mul_add] at hp ⊢
  omega

lemma toggle_sound {S : Finset Cell} {b : ℕ} (hb : g.holds S b)
    {p : Cell} (hp : g.fits p 4) :
    g.holds (toggle S p) (b ^^^ (1 <<< g.idx p)) := by
  constructor
  · intro z hz
    rw [OMA.R_mo_404618_R2.toggle_mem] at hz
    split at hz
    · subst z; exact hp
    · exact hb.1 z hz
  · intro z hz
    rw [OMA.R_mo_404618_R2.toggle_mem, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = z
    · subst z; simp [hb.2 p (relax hp)]
    · have hn : g.idx p ≠ g.idx z := fun e => h (unique_idx (relax hp) hz e)
      simp [h, hn, hb.2 z hz]

abbrev Cont := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def face (c u : ℕ) : Cell :=
  if c = 0 then (0, if u = 0 then 1 else -1)
  else (if u = 0 then 1 else -1, 0)

def pose (g : Grid) (a : Ant) (c x u : ℕ) :=
  g.fits a.position 0 ∧ g.idx a.position = x ∧ a.direction = face c u ∧ u ≤ 1

def state (g : Grid) (s : Configuration) (c b x y u v : ℕ) :=
  g.holds s.black b ∧ pose g s.first c x u ∧ pose g s.second c y v

def sign (b i u c : ℕ) := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b i))
def shift (x t u : ℕ) := Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) u)
def stride (g : Grid) (c : ℕ) := if c = 0 then 1 else g.v

lemma bit_val (b i : ℕ) : 1 &&& (b >>> i) = if b.testBit i then 1 else 0 := by
  have h : (b >>> i).testBit 0 = b.testBit i := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.one_and_eq_mod_two, ← h, Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma legal_eq (a e x y : ℕ) :
    Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 = true ↔
      a.testBit x = true ∧ e.testBit y = true := by
  rw [Nat.beq_eq]
  change (1 &&& (a >>> x) &&& (e >>> y)) = 1 ↔ _
  rw [bit_val]
  cases a.testBit x <;> simp only [Bool.false_eq_true, if_false, if_true,
    Nat.zero_and, bit_val] <;> cases e.testBit y <;> decide

lemma advance (hg : g.ok) {S : Finset Cell} {c b x u : ℕ} (hc : c ≤ 1) (hb : g.holds S b)
    {a : Ant} (ha : pose g a c x u) (hs : g.safe.testBit x = true)
    (i t : ℕ) (he : t.testBit i = b.testBit x) :
    pose g (moveAnt S a) (1 - c) (shift x (stride g c) (sign t i u c)) (sign t i u c) := by
  obtain ⟨ha, rfl, hd, hu⟩ := ha
  have hp := safe_sound hg ha hs
  have e := hb.2 _ ha
  let d := sign t i u c
  have rot : moveAnt S a = ⟨a.position + face (1 - c) d, face (1 - c) d⟩ ∧ d ≤ 1 := by
    have ed : d = (u ^^^ c ^^^ (if b.testBit (g.idx a.position) then 1 else 0)) := by
      change u ^^^ c ^^^ (1 &&& (t >>> i)) = _
      rw [bit_val, he]
    rw [ed]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;>
      cases he' : b.testBit (g.idx a.position) <;>
      simp [moveAnt, hd, e, he', face, Prod.ext_iff]
  rw [rot.1]
  have hmove : g.fits (a.position + face (1 - c) d) 0 := by
    apply inside_move hg hp <;> unfold face <;> split_ifs <;> decide
  refine ⟨hmove, ?_, rfl, rot.2⟩
  change g.idx (a.position + face (1 - c) d) = shift _ _ d
  have h₁ := (index_eq hmove).2
  have h₂ := (index_eq ha).2
  have hd' := rot.2
  change _ = (_ + stride g c - (stride g c + stride g c) * d)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show d = 0 ∨ d = 1 by omega) with h | h <;>
    simp [h, stride, face, Grid.addr, mul_add] at h₁ h₂ ⊢ <;> omega

lemma actual (hg : g.ok) {s : Configuration} {c b x y u v : ℕ} (hc : c ≤ 1)
    (h : state g s c b x y u v)
    (hx : g.safe.testBit x = true) (hy : g.safe.testBit y = true)
    (t i j : ℕ) (hi : t.testBit i = b.testBit x) (hj : t.testBit j = b.testBit y) :
    let m := sign t i u c
    let n := sign t j v c
    state g (step s) (1 - c) (b ^^^ ((1 <<< x) ^^^ (1 <<< y)))
      (shift x (stride g c) m) (shift y (stride g c) n) m n := by
  refine ⟨?_, advance hg hc h.1 h.2.1 hx i t hi, advance hg hc h.1 h.2.2 hy j t hj⟩
  rw [← Nat.xor_assoc, ← h.2.1.2.1, ← h.2.2.2.1]
  rw [← h.2.1.2.1] at hx
  rw [← h.2.2.2.1] at hy
  exact toggle_sound (toggle_sound h.1 (safe_sound hg h.2.1.1 hx)) (safe_sound hg h.2.2.1 hy)

def act (a e t c : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let m := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b x))
  let n := Nat.xor (Nat.xor v c) (Nat.land 1 (Nat.shiftRight b y))
  Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 &&
    f (Nat.xor b (Nat.xor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)))
      (Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) m))
      (Nat.sub (Nat.add y t) (Nat.mul (Nat.add t t) n)) m n

lemma act_sound (hg : g.ok) {s : Configuration} {c b x y u v : ℕ} (hc : c ≤ 1)
    (h : state g s c b x y u v) {f : Cont}
    (ok : act g.safe g.safe (stride g c) c f b x y u v = true) :
    ∃ B X Y U V, state g (step s) (1 - c) B X Y U V ∧ f B X Y U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  exact ⟨_, _, _, _, _, actual hg hc h ok.1.1 ok.1.2 b x y rfl rfl, ok.2⟩

structure Window where
  l : ℕ
  h : ℕ
  k : ℕ

namespace Window
variable (s : Window)

def load (b : ℕ) :=
  ((b >>> s.l) &&& low s.k) ||| (((b >>> (s.h + s.k)) &&& low s.k) <<< s.k)

def spread (b : ℕ) :=
  ((b &&& low s.k) <<< s.l) ^^^ ((b >>> s.k) <<< (s.h + s.k))

def save (b t : ℕ) := b ^^^ s.spread (s.load b ^^^ t)

def dst (i : ℕ) := (if i < s.k then s.l else s.h) + i

def permit (g : Grid) (o : ℕ) :=
  let f := low (if o = s.h then s.k + s.k else s.k)
  let a := if o = s.l then g.v else max g.v s.k
  (s.load g.safe &&& f) >>> a <<< a

lemma load_bit (b i : ℕ) (hi : i < s.k + s.k) :
    (s.load b).testBit i = b.testBit (s.dst i) := by
  simp only [load, Nat.testBit_or, Nat.testBit_and, low_bit, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, dst]
  split
  · rename_i h
    simp [h, Nat.not_le.mpr h]
  · rename_i h
    simp [h, Nat.le_of_not_lt h, show i - s.k < s.k by omega,
      show s.h + s.k + (i - s.k) = s.h + i by omega]

lemma allowed {g : Grid} {o i : ℕ} (_ho : o = s.l ∨ o = s.h)
    (h : (s.permit g o).testBit i = true) :
    g.v ≤ i ∧ i < s.k + s.k ∧ s.dst i = o + i ∧ g.safe.testBit (o + i) = true := by
  simp only [permit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and,
    low_bit, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.add_sub_of_le h.1] at h
  have a := h.1
  have b := h.2.2
  suffices g.v ≤ i ∧ i < s.k + s.k ∧ s.dst i = o + i by
    rw [load_bit _ _ _ this.2.1, this.2.2] at h
    exact ⟨this.1, this.2.1, this.2.2, h.2.1⟩
  unfold dst
  split_ifs at a b ⊢ <;> omega

lemma spread_bit (hs : s.l ≤ s.h) (v i : ℕ) :
    (s.spread v).testBit (s.dst i) = v.testBit i := by
  simp only [spread, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, low_bit, dst]
  split
  · rename_i hi
    simp [hi, show ¬ s.l + i ≥ s.h + s.k by omega]
  · have hl : s.h + i - s.l ≥ s.k := by omega
    simp [Nat.not_lt.mpr hl, show s.h + i ≥ s.h + s.k by omega,
      show s.k + (s.h + i - (s.h + s.k)) = i by omega]

lemma read (hs : s.l ≤ s.h) (b t i : ℕ) (hi : i < s.k + s.k) :
    (s.save b t).testBit (s.dst i) = t.testBit i := by
  rw [save, Nat.testBit_xor, spread_bit _ hs, Nat.testBit_xor, load_bit _ _ _ hi]
  cases b.testBit (s.dst i) <;> cases t.testBit i <;> decide

lemma spread_xor (b t : ℕ) : s.spread (b ^^^ t) = s.spread b ^^^ s.spread t := by
  unfold spread
  rw [Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib,
    Nat.shiftLeft_xor_distrib, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc ((t &&& low s.k) <<< s.l), Nat.xor_comm ((t &&& low s.k) <<< s.l),
    Nat.xor_assoc]

lemma spread_one (i : ℕ) : s.spread (1 <<< i) = 1 <<< s.dst i := by
  have a : (1 <<< i) &&& low s.k = if i < s.k then (1 <<< i) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j; split <;> simp_all [Nat.one_shiftLeft, low_bit]
    · split <;> simp [Nat.one_shiftLeft, h]
  have b : (1 : ℕ) <<< i >>> s.k = if i < s.k then 0 else 1 <<< (i - s.k) := by
    apply Nat.eq_of_testBit_eq
    intro j
    split
    · simp [Nat.one_shiftLeft, Nat.testBit_shiftRight, show i ≠ s.k + j by omega]
    · simp only [Nat.one_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow, decide_eq_decide]
      omega
  rw [spread, a, b, dst]
  split
  · simp [← Nat.shiftLeft_add, Nat.add_comm i s.l]
  · simp [← Nat.shiftLeft_add, show i - s.k + (s.h + s.k) = s.h + i by omega]

lemma write (b t i j : ℕ) :
    s.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j))) =
    s.save b t ^^^ ((1 <<< s.dst i) ^^^ (1 <<< s.dst j)) := by
  rw [save, ← Nat.xor_assoc, spread_xor, spread_xor _ (1 <<< i), spread_one, spread_one,
    ← Nat.xor_assoc]
  rfl

lemma restore (b : ℕ) : s.save b (s.load b) = b := by
  simp [save, spread]

end Window

def run (v a e n : ℕ) (f : Cont) : Cont :=
  Nat.rec (motive := fun _ => Cont) f
    (fun _ k => act a e 1 0 (act a e v 1 k)) n

def windowAt (r x y : ℕ) :=
  let l := Nat.sub (min x y) r
  let h := max l (Nat.sub (max x y) (Nat.mul 3 r))
  Window.mk l h (Nat.add r r)

def block (g : Grid) (r n : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let s := windowAt r x y
  let a := if x ≤ y then s.l else s.h
  let e := if x ≤ y then s.h else s.l
  run g.v (s.permit g a) (s.permit g e) n
    (fun t i j => f (s.save b t) (a + i) (e + j)) (s.load b) (x - a) (y - e) u v

def travel (g : Grid) (r blk m : ℕ) (f : Cont) : Cont :=
  let step2 := 2 * blk
  Nat.rec (motive := fun _ => Cont) (block g r (m % step2 / 2) f)
    (fun _ k => block g r blk k) (m / step2)

lemma shift_add (o i d k : ℕ) (hd : d ≤ 1) (hk : k ≤ i) :
    shift (o + i) k d = o + shift i k d := by
  change o + i + k - (k + k) * d = o + (i + k - (k + k) * d)
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp <;> omega

lemma local_step (hg : g.ok) {w : Window} {s : Configuration} {b a e t c i j u v : ℕ} {f : Cont}
    (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (hc : c ≤ 1) (h : state g s c (w.save b t) (a + i) (e + j) u v)
    (ok : act (w.permit g a) (w.permit g e) (stride g c) c f t i j u v = true) :
    ∃ T I J U V, state g (step s) (1 - c) (w.save b T) (a + I) (e + J) U V ∧ f T I J U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  obtain ⟨ia, ib, ic, id⟩ := w.allowed ha ok.1.1
  obtain ⟨ja, jb, jc, jd⟩ := w.allowed he ok.1.2
  have ri := w.read hw b t i ib
  have rj := w.read hw b t j jb
  rw [ic] at ri
  rw [jc] at rj
  have z := actual hg hc h id jd t i j ri.symm rj.symm
  dsimp only at z
  have hle : stride g c ≤ g.v := by unfold stride; split; exact hg.1; exact le_rfl
  have hi := shift_add a i _ _ z.2.1.2.2.2 (hle.trans ia)
  have hj := shift_add e j _ _ z.2.2.2.2.2 (hle.trans ja)
  rw [hi, hj] at z
  refine ⟨_, _, _, _, _, ?_, ok.2⟩
  change state _ _ _ (w.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j)))) _ _ _ _
  rw [Window.write, ic, jc]
  exact z

lemma run_sound (hg : g.ok) {w : Window} {s : Configuration} {b a e t i j u v : ℕ} {f : Cont}
    (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (h : state g s 0 (w.save b t) (a + i) (e + j) u v)
    (n : ℕ) (ok : run g.v (w.permit g a) (w.permit g e) n f t i j u v = true) :
    ∃ T I J U V, state g (step^[2 * n] s) 0 (w.save b T) (a + I) (e + J) U V ∧ f T I J U V = true := by
  induction n generalizing t i j u v s with
  | zero => exact ⟨_, _, _, _, _, h, ok⟩
  | succ n ih =>
    let k := run g.v (w.permit g a) (w.permit g e) n f
    change act _ _ 1 0 (act (w.permit g a) (w.permit g e) g.v 1 k) _ _ _ _ _ = true at ok
    obtain ⟨_, _, _, _, _, h₁, e₁⟩ := local_step hg hw ha he (by decide : 0 ≤ 1) h ok
    obtain ⟨_, _, _, _, _, h₂, e₂⟩ := local_step hg hw ha he (by decide : 1 ≤ 1) h₁ e₁
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih h₂ e₂

lemma block_sound (hg : g.ok) {s : Configuration} {b x y u v : ℕ} {f : Cont}
    (h : state g s 0 b x y u v)
    (r n : ℕ) (ok : block g r n f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2 * n] s) 0 B X Y U V ∧ f B X Y U V = true := by
  let z := windowAt r x y
  let l := if x ≤ y then z.l else z.h
  let k := if x ≤ y then z.h else z.l
  have hl : l = z.l ∨ l = z.h := by unfold l; split <;> simp
  have hk : k = z.l ∨ k = z.h := by unfold k; split <;> simp
  have hw : z.l ≤ z.h := le_max_left _ _
  have bounds : l ≤ x ∧ k ≤ y := by
    simp only [l, k, z, windowAt, Nat.sub_eq, Nat.mul_eq]
    split <;> omega
  have start : state g s 0 (z.save b (z.load b)) (l + (x - l)) (k + (y - k)) u v := by
    rwa [Window.restore, Nat.add_sub_of_le bounds.1, Nat.add_sub_of_le bounds.2]
  obtain ⟨T, I, J, U, V, p, q⟩ := run_sound hg hw hl hk start n
    (f := fun t i j => f (z.save b t) (l + i) (k + j)) ok
  exact ⟨_, _, _, _, _, p, q⟩

lemma travel_sound (hg : g.ok) {s : Configuration} {b x y u v : ℕ} {f : Cont}
    (h : state g s 0 b x y u v)
    (r blk m : ℕ) (hblk : 0 < blk) (ok : travel g r blk m f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2 * (m / 2)] s) 0 B X Y U V ∧ f B X Y U V = true := by
  unfold travel at ok
  have hdiv : 2 * (m / 2) = 2 * (m % (2 * blk) / 2) + (2 * blk) * (m / (2 * blk)) := by
    have h1 := Nat.div_add_mod m (2 * blk)
    have h2 : (m % (2 * blk)) % 2 = m % 2 := Nat.mod_mod_of_dvd m ⟨blk, rfl⟩
    omega
  rw [hdiv]
  generalize m / (2 * blk) = n at ok ⊢
  induction n generalizing s b x y u v with
  | zero => simpa using block_sound hg h r (m % (2 * blk) / 2) ok
  | succ n ih =>
    let k := Nat.rec (motive := fun _ => Cont) (block g r (m % (2 * blk) / 2) f)
      (fun _ t => block g r blk t) n
    obtain ⟨_, _, _, _, _, h', ok'⟩ := block_sound hg h r blk (f := k) ok
    rw [Nat.mul_succ, ← Nat.add_assoc, iterate_add_apply]
    exact ih h' ok'

-- Shared pre-collision single-ant Seed
structure Seed where
  v : ℕ
  n : ℕ
  W : ℕ
  B : ℕ
  z : ℕ
  u : ℕ

def base (v : ℕ) := 26 + v * 26

abbrev Solo := ℕ → ℕ → ℕ → Bool

def single (a : Seed) (t c : ℕ) (f : Solo) : Solo := fun b x u =>
  let m := sign b x u c
  Nat.beq (Nat.land 1 (Nat.shiftRight a.W x)) 1 && Nat.ble a.v x &&
    f (b ^^^ (1 <<< x)) (shift x t m) m

lemma marked (w i : ℕ) :
    Nat.beq (Nat.land 1 (Nat.shiftRight w i)) 1 = true ↔ w.testBit i = true := by
  rw [Nat.beq_eq]
  change 1 &&& (w >>> i) = 1 ↔ _
  rw [bit_val]
  cases w.testBit i <;> decide

def walk (a : Seed) (n : ℕ) : Solo :=
  Nat.rec (motive := fun _ => Solo)
    (fun b x u => decide (b = a.B ∧ x = a.z ∧ u = a.u))
    (fun _ f => single a 1 0 (single a a.v 1 f)) n

def Seed.check (a : Seed) := walk a a.n 0 (base a.v) 0

def both (l r b : ℕ) := (b <<< l) ^^^ (b <<< r)

abbrev apart (g : Grid) (a : Seed) (l r : ℕ) :=
  a.v = g.v ∧ ((a.W <<< l) &&& (a.W <<< r)) = 0 ∧
  ((a.W <<< l) &&& g.safe) = (a.W <<< l) ∧ ((a.W <<< r) &&& g.safe) = (a.W <<< r)

def sub (b w : ℕ) := ∀ i, b.testBit i = true → w.testBit i = true

lemma copy_bit (l r w b i : ℕ) (hw : w.testBit i = true) (hb : sub b w)
    (hd : ((w <<< l) &&& (w <<< r)) = 0)
    (hs : ((w <<< l) &&& g.safe) = (w <<< l)) :
    g.safe.testBit (l + i) = true ∧ (both l r b).testBit (l + i) = b.testBit i := by
  have z := congrArg (fun d : ℕ => d.testBit (l + i)) hd
  have y := congrArg (fun d : ℕ => d.testBit (l + i)) hs
  have wi : (w <<< l).testBit (l + i) = true := by simp [Nat.testBit_shiftLeft, hw]
  simp only [Nat.testBit_and, wi, Bool.true_and, Nat.zero_testBit] at z y
  have hz : (b <<< r).testBit (l + i) = false := by
    rw [Nat.testBit_shiftLeft] at z ⊢
    cases h : b.testBit (l + i - r)
    · simp
    · rwa [hb _ h] at z
  rw [both, Nat.testBit_xor, hz]
  simp [y, Nat.testBit_shiftLeft]

lemma one_copy (hg : g.ok) {a : Seed} {l r b i u c : ℕ} {s : Configuration}
    (ha : apart g a l r)
    (hc : c ≤ 1) (h : state g s c (both l r b) (l + i) (r + i) u u)
    (hb : sub b a.W) (hw : a.W.testBit i = true) (hi : a.v ≤ i) :
    let m := sign b i u c
    let j := shift i (stride g c) m
    state g (step s) (1 - c) (both l r (b ^^^ (1 <<< i))) (l + j) (r + j) m m ∧
      sub (b ^^^ (1 <<< i)) a.W := by
  obtain ⟨hv, hd, hl, hr⟩ := ha
  obtain ⟨el, bl⟩ := copy_bit l r _ _ _ hw hb hd hl
  obtain ⟨er, br⟩ := copy_bit r l _ _ _ hw hb ((Nat.and_comm _ _).trans hd) hr
  rw [both, Nat.xor_comm, ← both] at br
  have z := actual hg hc h el er b i i bl.symm br.symm
  dsimp only at z
  have ht : stride g c ≤ i := by
    unfold stride; have := hg.1; split <;> omega
  rw [shift_add l i _ _ z.2.1.2.2.2 ht, shift_add r i _ _ z.2.2.2.2.2 ht] at z
  constructor
  · have e : both l r (b ^^^ (1 <<< i)) = both l r b ^^^ ((1 <<< (l + i)) ^^^ (1 <<< (r + i))) := by
      unfold both
      rw [Nat.shiftLeft_xor_distrib, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add,
        ← Nat.shiftLeft_add, Nat.add_comm i l, Nat.add_comm i r]
      simp only [Nat.xor_assoc]
      rw [← Nat.xor_assoc (1 <<< (l + i)), Nat.xor_comm (1 <<< (l + i)), Nat.xor_assoc]
    rw [e]
    exact z
  · intro k hk
    by_cases hki : i = k
    · exact hki ▸ hw
    · apply hb
      simpa [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hki] using hk

lemma walk_sound (hg : g.ok) {a : Seed} {l r b i u : ℕ} {s : Configuration}
    (ha : apart g a l r)
    (h : state g s 0 (both l r b) (l + i) (r + i) u u) (hb : sub b a.W)
    (n : ℕ) (ok : walk a n b i u = true) :
    state g (step^[2 * n] s) 0 (both l r a.B) (l + a.z) (r + a.z) a.u a.u := by
  induction n generalizing s b i u with
  | zero =>
    change decide (b = a.B ∧ i = a.z ∧ u = a.u) = true at ok
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true ok
    exact h
  | succ n ih =>
    change single a 1 0 (single a a.v 1 (walk a n)) b i u = true at ok
    simp only [single, Bool.and_eq_true, marked, Nat.ble_eq] at ok
    obtain ⟨⟨hi, hj⟩, ⟨hk, hm⟩, hn⟩ := ok
    obtain ⟨h₁, b₁⟩ := one_copy hg ha (by decide : 0 ≤ 1) h hb hi hj
    obtain ⟨h₂, b₂⟩ := one_copy hg ha (by decide : 1 ≤ 1) h₁ b₁ hk hm
    rw [show stride g (1 - 0) = a.v from ha.1.symm] at h₂
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih h₂ b₂ hn

-- Escape comparison (compareAt / close)
abbrev front (d p z : Cell) :=
  d.1 * p.1 ≤ d.1 * z.1 ∧ d.2 * p.2 ≤ d.2 * z.2

def agrees (S T : Finset Cell) (d p : Cell) :=
  (∀ z ∈ S, front d p z → z + d ∈ T) ∧
  (∀ z ∈ T, front d p (z - d) → z - d ∈ S)

abbrev speed (d : Cell) := d.1.natAbs = 2 ∧ d.2.natAbs = 2

def diff (g : Grid) (b t : ℕ) (d : Cell) :=
  (b <<< (2 * g.v + 2)) ^^^
    (t <<< ((2 * g.v + 2 : ℤ) - (d.1 + g.v * d.2)).toNat)

def line (g : Grid) (D : ℕ) (d p : Cell) (j : ℕ) : Bool :=
  let y := (j : ℤ) - g.Y
  let k := g.X + p.1 + ((g.v : ℤ) - g.w) * y
  let b := (D >>> (2 * g.v + 2 + g.w * j)) &&& low g.w
  if d.2 * p.2 ≤ d.2 * y then
    if 0 < d.1 then decide (b >>> k.toNat = 0)
    else decide (b &&& low (k + 1).toNat = 0)
  else true

def every (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun j k => f j && k) n

lemma every_spec {n : ℕ} {f : ℕ → Bool} (h : every n f = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    · exact ih h.2 j lt

def compareAt (g : Grid) (b t : ℕ) (d p : Cell) :=
  every g.h (line g (diff g b t d) d p)

lemma row_clear {B : ℕ} {k : ℤ} {i : ℕ} {d : Cell} (hd : speed d) (hf : d.1 * k ≤ d.1 * (i : ℤ))
    (h : (if 0 < d.1 then decide (B >>> k.toNat = 0)
        else decide (B &&& low (k + 1).toNat = 0)) = true) : B.testBit i = false := by
  have dx : d.1 = 2 ∨ d.1 = -2 := by have := hd.1; omega
  split at h
  · have hh : k.toNat ≤ i := by rcases dx with e | e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit (i - k.toNat)) (of_decide_eq_true h)
    rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hh, Nat.zero_testBit] at a
  · have hh : i < (k + 1).toNat := by rcases dx with e | e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit i) (of_decide_eq_true h)
    rwa [Nat.testBit_and, low_bit, decide_eq_true hh, Bool.and_true, Nat.zero_testBit] at a

lemma same_bit {b f : ℕ} {d p z : Cell} (hd : speed d) (ok : compareAt g b f d p = true)
    (hz : g.fits z 0) (hz' : g.fits (z + d) 0) (hf : front d p z) :
    b.testBit (g.idx z) = f.testBit (g.idx (z + d)) := by
  have hi : (g.col z).toNat < g.w := by have := hz.2.2.2; have := hz.2.2.1; omega
  have hj : (g.row z).toNat < g.h := by have := hz.1; have := hz.2.1; omega
  have hl := every_spec ok _ hj
  dsimp only [line] at hl
  rw [show ((g.row z).toNat : ℤ) - g.Y = z.2 by
        rw [Int.toNat_of_nonneg hz.1, Grid.row]; omega, if_pos hf.2] at hl
  have hc : d.1 * (g.X + p.1 + ((g.v : ℤ) - g.w) * z.2) ≤ d.1 * ((g.col z).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hz.2.2.1, Grid.col]
    linarith only [hf.1]
  have h := row_clear hd hc hl
  rw [Nat.testBit_and, low_bit, decide_eq_true hi, Bool.and_true, Nat.testBit_shiftRight,
    Nat.add_assoc (2 * g.v + 2), ← (index_eq hz).1, diff, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft] at h
  have delta : (g.idx (z + d) : ℤ) = g.idx z + (d.1 + g.v * d.2) := by
    rw [(index_eq hz').2, (index_eq hz).2]
    simp only [Grid.addr, Prod.fst_add, Prod.snd_add]
    ring
  have dx := hd.1
  have dy := hd.2
  have hp : d.1 + g.v * d.2 ≤ (2 * g.v + 2 : ℤ) := by
    rcases (show d.2 = 2 ∨ d.2 = -2 by omega) with e | e <;> rw [e] <;> omega
  let a := ((2 * g.v + 2 : ℤ) - (d.1 + g.v * d.2)).toNat
  have eq : 2 * g.v + 2 + g.idx z = a + g.idx (z + d) := by unfold a; omega
  rw [decide_eq_true (by omega : 2 * g.v + 2 + g.idx z ≥ 2 * g.v + 2), Bool.true_and,
    Nat.add_sub_cancel_left, eq, decide_eq_true (by omega : a + g.idx (z + d) ≥ a),
    Bool.true_and, Nat.add_sub_cancel_left] at h
  cases e : b.testBit (g.idx z) <;> cases e' : f.testBit (g.idx (z + d)) <;> simp [e, e'] at h <;> rfl

lemma agree_sound (hg : g.ok) {S T : Finset Cell} {b f : ℕ} {d p : Cell}
    (hs : g.holds S b) (ht : g.holds T f)
    (hd : speed d) (h : compareAt g b f d p = true) : agrees S T d p := by
  constructor
  · intro z hz hf
    have a := relax (hs.1 z hz)
    have e := inside_move hg (hs.1 z hz) hd.1.le hd.2.le
    exact (ht.2 _ e).2 ((same_bit hd h a e hf).symm.trans ((hs.2 z a).1 hz))
  · intro z hz hf
    have e := ht.1 z hz
    have a : g.fits (z - d) 0 := by
      rw [sub_eq_add_neg]
      apply inside_move hg e <;> simp [hd.1, hd.2]
    have u : g.fits (z - d + d) 0 := by simpa using relax e
    apply (hs.2 _ a).2
    rw [same_bit hd h a u hf, sub_add_cancel]
    exact (ht.2 _ (relax e)).1 hz

def decode (g : Grid) (i : ℕ) : Cell :=
  let y := (i / g.w : ℕ) - (g.Y : ℤ)
  ((i % g.w : ℕ) - g.X - ((g.v : ℤ) - g.w) * y, y)

def ant (g : Grid) (c i u : ℕ) : Ant := ⟨decode g i, face c u⟩

lemma pose_eq {a : Ant} {c x u : ℕ} (h : pose g a c x u) : ant g c x u = a := by
  obtain ⟨ha, rfl, hd, _⟩ := h
  have hi : (g.col a.position).toNat < g.w := by
    have := ha.2.2.1; have := ha.2.2.2; omega
  have q := (index_eq ha).1
  rw [Nat.add_comm] at q
  have z : decode g (g.idx a.position) = a.position := by
    dsimp only [decode]
    rw [q, Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
      Nat.div_eq_of_lt hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, zero_add,
      Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg ha.2.2.1, Grid.col, Grid.row]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [ant, z, ← hd]

structure Cut where
  a : Cell
  b : Cell
  p : Cell
  q : Cell

abbrev Cut.ok (d : Cut) :=
  speed d.a ∧ speed d.b ∧
  (d.a = d.b ∨ (d.a.1 = -d.b.1 ∧ d.a.1 * d.q.1 < d.a.1 * d.p.1) ∨
    (d.a.2 = -d.b.2 ∧ d.a.2 * d.q.2 < d.a.2 * d.p.2))

abbrev EndTest := ℕ → Cont

def follow (g : Grid) (d : Cut) (f : EndTest) (n : ℕ) : EndTest :=
  Nat.rec (motive := fun _ => EndTest) f (fun _ k c b x y u v =>
    decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
    act g.safe g.safe (stride g c) c (k (1 - c)) b x y u v) n

def stays (d : Cut) (s : Configuration) (n : ℕ) :=
  ∀ i : ℕ, i < n → front d.a d.p (step^[i] s).first.position ∧
    front d.b d.q (step^[i] s).second.position

lemma follow_sound (hg : g.ok) {s : Configuration} {c b x y u v : ℕ}
    (hc : c ≤ 1) (h : state g s c b x y u v)
    (d : Cut) (f : EndTest) (n : ℕ) (ok : follow g d f n c b x y u v = true) :
    stays d s n ∧ ∃ C B X Y U V, state g (step^[n] s) C B X Y U V ∧ f C B X Y U V = true := by
  induction n generalizing s c b x y u v with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, _, _, _, _, _, _, h, ok⟩
  | succ n ih =>
    change (decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
      act g.safe g.safe (stride g c) c (follow g d f n (1 - c)) b x y u v) = true at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨_, _, _, _, _, h₁, h₂⟩ := act_sound hg hc h ok.2
    obtain ⟨hs, he⟩ := ih (by omega : 1 - c ≤ 1) h₁ h₂
    rw [iterate_succ_apply]
    refine ⟨?_, he⟩
    intro i hi
    cases i with
    | zero =>
      change front _ _ s.first.position ∧ front _ _ s.second.position
      rw [← pose_eq h.2.1, ← pose_eq h.2.2]
      exact ok.1
    | succ i => rw [iterate_succ_apply]; exact hs i (by omega)

def moved (a : Ant) (d : Cell) : Ant := ⟨a.position + d, a.direction⟩

def close (g : Grid) (d : Cut) : EndTest := fun c b x y u v =>
  follow g d (fun C B X Y U V =>
    decide (ant g C X U = moved (ant g c x u) d.a ∧
      ant g C Y V = moved (ant g c y v) d.b) &&
    compareAt g b B d.a d.p && compareAt g b B d.b d.q) 104 c b x y u v

def success (s : Configuration) (d : Cut) :=
  let t := step^[104] s
  stays d s 104 ∧ t.first = moved s.first d.a ∧ t.second = moved s.second d.b ∧
  agrees s.black t.black d.a d.p ∧ agrees s.black t.black d.b d.q

lemma close_sound (hg : g.ok) {s : Configuration} {c b x y u v : ℕ}
    (h : state g s c b x y u v)
    (hc : c ≤ 1) (d : Cut) (hd : d.ok) (ok : close g d c b x y u v = true) :
    success s d := by
  unfold close at ok
  obtain ⟨hs, _, _, _, _, _, _, ht, e⟩ := follow_sound hg hc h d _ 104 ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, pose_eq ht.2.1, pose_eq ht.2.2,
    pose_eq h.2.1, pose_eq h.2.2] at e
  exact ⟨hs, e.1.1.1, e.1.1.2, agree_sound hg h.1 ht.1 hd.1 e.1.2,
    agree_sound hg h.1 ht.1 hd.2.1 e.2⟩

-- Unified Solved predicate (either exchange OR escape!)
def Solved (z : Cell) : Prop :=
  (∃ m : ℕ, tauFixed (step^[m] (initial 0 z))) ∨
  (∃ N : ℕ, ∃ d : Cut, d.ok ∧ success (step^[N] (initial 0 z)) d)

lemma false_of_solved {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs) {T : ℕ}
    (hT : IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T)
    (hnomid : ∀ k : ℕ, k < T → ¬ tauFixed (step^[k] (initial 0 (x, y))))
    (hsol : Solved (x, y)) : False := by
  rcases hsol with ⟨m, hm⟩ | ⟨N, d, hd, hstays, hfa, hfb, hca, hcb⟩
  · exact false_of_tauFixed ho he hT hnomid hm
  · have cl (e c z : Cell) (hz : front e c z) : front e c (z + e) := by
      simp only [front, Prod.fst_add, Prod.snd_add] at *
      constructor <;> nlinarith [sq_nonneg e.1, sq_nonneg e.2, hz.1, hz.2]
    have dis : d.a = d.b ∨ ∀ z, front d.a d.p z → front d.b d.q z → False := by
      rcases hd.2.2 with eq | ⟨u, v⟩ | ⟨u, v⟩
      · exact Or.inl eq
      · right; intro z hz hw; rw [u] at v; have h1 := hz.1; rw [u] at h1; linarith [hw.1]
      · right; intro z hz hw; rw [u] at v; have h2 := hz.2; rw [u] at h2; linarith [hw.2]
    exact false_of_repeat ho he hT N d.a d.b (front d.a d.p) (front d.b d.q)
      hd.1.1 (cl d.a d.p) (cl d.b d.q) dis hstays hfa hfb
      (board_agrees _ _ d.a _ hca) (board_agrees _ _ d.b _ hcb)

-- Exchange endpoint check
def exchCheck (g : Grid) (c : ℕ) : Cont := fun _ x y u v =>
  let p1 := decode g x
  let p2 := decode g y
  let d1 := face c u
  let d2 := face c v
  decide (p1 = (p2.1 - d2.1, p2.2 - d2.2) ∧ d1 = (-d2.1, -d2.2))

lemma exchCheck_sound {s : Configuration} {c b x y u v : ℕ}
    (h : state g s c b x y u v) (ok : exchCheck g c b x y u v = true) :
    tauFixed s := by
  unfold exchCheck at ok
  have h1 := pose_eq h.2.1
  have h2 := pose_eq h.2.2
  have hp1 : decode g x = s.first.position := congrArg Ant.position h1
  have hd1 : face c u = s.first.direction := congrArg Ant.direction h1
  have hp2 : decode g y = s.second.position := congrArg Ant.position h2
  have hd2 : face c v = s.second.direction := congrArg Ant.direction h2
  rw [hp1, hp2, hd1, hd2, decide_eq_true_eq] at ok
  exact ok

def exchTail (g : Grid) (m : ℕ) : Cont :=
  if m % 2 = 0 then exchCheck g 0 else act g.safe g.safe 1 0 (exchCheck g 1)

lemma exchTail_sound (hg : g.ok) {s : Configuration} {b x y u v : ℕ}
    (h : state g s 0 b x y u v) (m : ℕ) (ok : exchTail g m b x y u v = true) :
    tauFixed (step^[m % 2] s) := by
  unfold exchTail at ok
  split at ok
  · rename_i he
    rw [he]
    exact exchCheck_sound h ok
  · rw [show m % 2 = 1 by omega]
    obtain ⟨_, _, _, _, _, h', e⟩ := act_sound hg (by decide : 0 ≤ 1) h ok
    exact exchCheck_sound h' e

def escTail (g : Grid) (d : Cut) (m : ℕ) : Cont :=
  if m % 2 = 0 then close g d 0 else act g.safe g.safe 1 0 (close g d 1)

lemma escTail_sound (hg : g.ok) {s : Configuration} {b x y u v : ℕ}
    (h : state g s 0 b x y u v) (d : Cut) (hd : d.ok)
    (m : ℕ) (ok : escTail g d m b x y u v = true) :
    success (step^[m % 2] s) d := by
  unfold escTail at ok
  split at ok
  · rename_i he
    rw [he]
    exact close_sound hg h (by decide) d hd ok
  · rw [show m % 2 = 1 by omega]
    obtain ⟨_, _, _, _, _, h', e⟩ := act_sound hg (by decide : 0 ≤ 1) h ok
    exact close_sound hg h' (by decide) d hd e

-- Indexing over x in {1,3,...,53}, x - y in {-15,-13,...,75}:
-- idx = 46 * (x.toNat / 2) + (x - y + 15).toNat / 2
def point (i : ℕ) : Cell :=
  let x : ℤ := (2 * (i / 46) + 1 : ℕ)
  let d : ℤ := (2 * (i % 46) : ℕ) - 15
  (x, x - d)

def covers (bits : ℕ) := ∀ i, bits.testBit i = true → Solved (point i)

lemma join {m n : ℕ} (hm : covers m) (hn : covers n) : covers (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

-- Seeded and unseeded leaf/checkpoint helpers
structure Snapshot where
  b : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

def Snapshot.atState (z : Snapshot) (g : Grid) (s : Configuration) :=
  state g s 0 z.b z.x z.y z.u z.v

def Snapshot.check (z : Snapshot) : Cont := fun b x y u v =>
  decide (b = z.b ∧ x = z.x ∧ y = z.y ∧ u = z.u ∧ v = z.v)

def seedSnap (a : Seed) (l r : ℕ) : Snapshot :=
  ⟨both l r a.B, l + a.z, r + a.z, a.u, a.u⟩

def zeroSnap (g : Grid) (z : Cell) : Snapshot :=
  ⟨0, g.idx (0, 0), g.idx z, 0, 0⟩

def seedReady (a : Seed) (g : Grid) (i l r blk : ℕ) : Bool :=
  let z := point i
  letI : Decidable (g.ok ∧ g.fits (0, 0) 0 ∧ g.fits z 0 ∧
    g.idx (0, 0) = l + base a.v ∧ g.idx z = r + base a.v ∧
    apart g a l r ∧ 0 < blk) := by
    unfold Grid.ok Grid.fits apart; infer_instance
  decide (g.ok ∧ g.fits (0, 0) 0 ∧ g.fits z 0 ∧
    g.idx (0, 0) = l + base a.v ∧ g.idx z = r + base a.v ∧
    apart g a l r ∧ 0 < blk)

def zeroReady (g : Grid) (i blk : ℕ) : Bool :=
  let z := point i
  letI : Decidable (g.ok ∧ g.fits (0, 0) 0 ∧ g.fits z 0 ∧ 0 < blk) := by
    unfold Grid.ok Grid.fits; infer_instance
  decide (g.ok ∧ g.fits (0, 0) 0 ∧ g.fits z 0 ∧ 0 < blk)

lemma begin_seed (a : Seed) (g : Grid) (i l r blk : ℕ)
    (ha : a.check = true) (hr : seedReady a g i l r blk = true) :
    g.ok ∧ 0 < blk ∧ (seedSnap a l r).atState g (step^[2 * a.n] (initial 0 (point i))) := by
  simp only [seedReady, decide_eq_true_eq] at hr
  obtain ⟨hg, h₁, h₂, e₁, e₂, ap, hblk⟩ := hr
  refine ⟨hg, hblk, ?_⟩
  have start : state g (initial 0 (point i)) 0 (both l r 0) (l + base a.v) (r + base a.v) 0 0 := by
    refine ⟨?_, ⟨h₁, e₁, rfl, by decide⟩, ⟨h₂, e₂, rfl, by decide⟩⟩
    simp [Grid.holds, initial, both]
  exact walk_sound hg ap start (by simp [sub]) a.n ha

lemma begin_zero (g : Grid) (i blk : ℕ) (hr : zeroReady g i blk = true) :
    g.ok ∧ 0 < blk ∧ (zeroSnap g (point i)).atState g (step^[0] (initial 0 (point i))) := by
  simp only [zeroReady, decide_eq_true_eq] at hr
  obtain ⟨hg, h₁, h₂, hblk⟩ := hr
  refine ⟨hg, hblk, ?_⟩
  simp only [Snapshot.atState, zeroSnap, state, iterate_zero_apply]
  refine ⟨?_, ⟨h₁, rfl, rfl, by decide⟩, ⟨h₂, rfl, rfl, by decide⟩⟩
  simp [Grid.holds, initial]

lemma linkSnap {g : Grid} {i r blk n j : ℕ} {z : Snapshot} (w : Snapshot)
    (hg : g.ok) (hblk : 0 < blk)
    (hz : z.atState g (step^[j] (initial 0 (point i))))
    (ok : travel g r blk (2 * n) w.check z.b z.x z.y z.u z.v = true) :
    w.atState g (step^[2 * n + j] (initial 0 (point i))) := by
  obtain ⟨B, X, Y, U, V, p, q⟩ := travel_sound hg hz r blk (2 * n) hblk ok
  simp only [Snapshot.check, decide_eq_true_eq] at q
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := q
  rw [iterate_add_apply]
  simpa only [Snapshot.atState, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using p

lemma finishExch {g : Grid} {i r blk m j : ℕ} {z : Snapshot}
    (hg : g.ok) (hblk : 0 < blk)
    (hz : z.atState g (step^[j] (initial 0 (point i))))
    (ok : travel g r blk m (exchTail g m) z.b z.x z.y z.u z.v = true) :
    covers (1 <<< i) := by
  intro k hk
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hk
  subst k
  obtain ⟨_, _, _, _, _, p, q⟩ := travel_sound hg hz r blk m hblk ok
  refine Or.inl ⟨m % 2 + (2 * (m / 2) + j), ?_⟩
  rw [iterate_add_apply, iterate_add_apply]
  exact exchTail_sound hg p m q

lemma finishEsc {g : Grid} {i r blk m j : ℕ} {z : Snapshot} {d : Cut}
    (hg : g.ok) (hblk : 0 < blk) (hd : d.ok)
    (hz : z.atState g (step^[j] (initial 0 (point i))))
    (ok : travel g r blk m (escTail g d m) z.b z.x z.y z.u z.v = true) :
    covers (1 <<< i) := by
  intro k hk
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hk
  subst k
  obtain ⟨_, _, _, _, _, p, q⟩ := travel_sound hg hz r blk m hblk ok
  refine Or.inr ⟨m % 2 + (2 * (m / 2) + j), d, hd, ?_⟩
  rw [iterate_add_apply, iterate_add_apply]
  exact escTail_sound hg p d hd m q

lemma exchSeedLeaf (a : Seed) (i : ℕ) (g : Grid) (l r rad blk m : ℕ)
    (ha : a.check = true)
    (ok : (seedReady a g i l r blk &&
      travel g rad blk m (exchTail g m) (both l r a.B) (l + a.z) (r + a.z) a.u a.u) = true) :
    covers (1 <<< i) := by
  rw [Bool.and_eq_true] at ok
  obtain ⟨hg, hblk, hst⟩ := begin_seed a g i l r blk ha ok.1
  exact finishExch hg hblk hst ok.2

lemma escSeedLeaf (a : Seed) (i : ℕ) (g : Grid) (l r rad blk m : ℕ) (d : Cut)
    (ha : a.check = true)
    (ok : (seedReady a g i l r blk && decide d.ok &&
      travel g rad blk m (escTail g d m) (both l r a.B) (l + a.z) (r + a.z) a.u a.u) = true) :
    covers (1 <<< i) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hg, hblk, hst⟩ := begin_seed a g i l r blk ha ok.1.1
  exact finishEsc hg hblk ok.1.2 hst ok.2

lemma escZeroLeaf (i : ℕ) (g : Grid) (rad blk m : ℕ) (d : Cut)
    (ok : (zeroReady g i blk && decide d.ok &&
      travel g rad blk m (escTail g d m) 0 (g.idx (0, 0)) (g.idx (point i)) 0 0) = true) :
    covers (1 <<< i) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hg, hblk, hst⟩ := begin_zero g i blk ok.1.1
  exact finishEsc hg hblk ok.1.2 hst ok.2

/-! ### Part 3: One-shot Single-Ant Non-Interacting Certificate (covers 120 / 303 offsets) -/

def singleStep (p : Finset Cell × Ant) : Finset Cell × Ant :=
  (toggle p.1 p.2.position, moveAnt p.1 p.2)

def sInit : Finset Cell × Ant := (∅, ⟨(0, 0), (0, 1)⟩)

def Rbox (z : Cell) : Prop :=
  -23 ≤ z.1 ∧ z.1 ≤ 29 ∧ -22 ≤ z.2 ∧ z.2 ≤ 22 ∧ -34 ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ 48

def Ustrip (z : Cell) : Prop :=
  z.1 ≤ -17 ∧ z.2 ≤ 7 ∧ -28 ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ -18

def noninterBBox (x y : ℤ) : Prop :=
  (x > 52 ∨ y > 44 ∨ y < -44 ∨ x - y > 82 ∨ x - y < -82) ∧
  (-23 + x > -17 ∨ -22 + y > 7 ∨ -34 + (x - y) > -18 ∨ 48 + (x - y) < -28) ∧
  (-23 > -17 + x ∨ -22 > 7 + y ∨ -34 > -18 + (x - y) ∨ 48 < -28 + (x - y))

instance (x y : ℤ) : Decidable (noninterBBox x y) := by
  unfold noninterBBox; infer_instance

lemma noninter_disj {x y : ℤ} (h : noninterBBox x y) :
    (∀ w z, Rbox w → Rbox z → w ≠ z + (x, y)) ∧
    (∀ w, Rbox w → ¬ Ustrip (w + (x, y))) ∧
    (∀ w, Rbox w → ¬ Ustrip (w - (x, y))) := by
  unfold noninterBBox Rbox Ustrip at *
  refine ⟨fun ⟨w1, w2⟩ ⟨z1, z2⟩ hw hz heq => ?_,
          fun ⟨w1, w2⟩ hw hu => ?_,
          fun ⟨w1, w2⟩ hw hu => ?_⟩
  · simp only [Prod.mk_add_mk, Prod.mk.injEq] at heq; omega
  · simp only [Prod.fst_add, Prod.snd_add] at hu; omega
  · simp only [Prod.fst_sub, Prod.snd_sub] at hu; omega

lemma two_of_disjoint {o : Cell} {M : ℕ}
    (hR : ∀ t < M, Rbox (singleStep^[t] sInit).2.position)
    (hdisj : ∀ w z, Rbox w → Rbox z → w ≠ z + o) :
    ∀ t ≤ M,
      let st := singleStep^[t] sInit
      (step^[t] (initial 0 o)).black = st.1 ∪ st.1.image (· + o) ∧
      (step^[t] (initial 0 o)).first = st.2 ∧
      (step^[t] (initial 0 o)).second = ⟨st.2.position + o, st.2.direction⟩ ∧
      (∀ z ∈ st.1, Rbox z) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨by simp [sInit, initial], rfl, ?_, by simp [sInit]⟩
    simp [sInit, initial, Prod.ext_iff]
  | succ t ih =>
    obtain ⟨hB, hf, hs, hsub⟩ := ih (by omega)
    have hpR : Rbox (singleStep^[t] sInit).2.position := hR t (by omega)
    rw [iterate_succ_apply', iterate_succ_apply']
    rcases hst : singleStep^[t] sInit with ⟨B, a⟩
    rw [hst] at hB hf hs hsub hpR
    dsimp only at hB hf hs hsub hpR
    have hnot1 : a.position ∉ B.image (· + o) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro z hz heq
      exact hdisj a.position z hpR (hsub z hz) heq.symm
    have hnot2 : a.position + o ∉ B := by
      intro hmem
      exact hdisj (a.position + o) a.position (hsub _ hmem) hpR rfl
    have hne : a.position ≠ a.position + o := hdisj a.position a.position hpR hpR
    have hmem1 : a.position ∈ B ∪ B.image (· + o) ↔ a.position ∈ B := by
      simp only [Finset.mem_union, hnot1, or_false]
    have hmem2 : a.position + o ∈ B ∪ B.image (· + o) ↔ a.position ∈ B := by
      rw [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨w, hw, heq⟩)
        · exact absurd h hnot2
        · exact add_right_cancel heq ▸ hw
      · intro h; exact Or.inr ⟨a.position, h, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [step, singleStep, hB, hf, hs]
      ext z
      simp only [OMA.R_mo_404618_R2.toggle_mem, Finset.mem_union, Finset.mem_image]
      by_cases h1 : a.position = z
      · subst z
        have hba : a.position + o ≠ a.position := Ne.symm hne
        simp only [hba, ↓reduceIte]
        constructor
        · intro h
          exact Or.inl (fun hm => h (Or.inl hm))
        · rintro (h | ⟨w, hw, heq⟩)
          · rintro (hm | ⟨w, hw, heq⟩)
            · exact h hm
            · exact hdisj a.position w hpR (hsub w hw) heq.symm
          · exfalso
            have hwR : Rbox w := by
              by_cases hw' : a.position = w
              · exact hw' ▸ hpR
              · simp only [hw', ↓reduceIte] at hw; exact hsub w hw
            exact hdisj a.position w hpR hwR heq.symm
      · by_cases h2 : a.position + o = z
        · subst z
          simp only [↓reduceIte, h1]
          constructor
          · intro h
            refine Or.inr ⟨a.position, ?_, rfl⟩
            simp only [↓reduceIte]
            exact fun hm => h (Or.inr ⟨a.position, hm, rfl⟩)
          · rintro (h | ⟨w, hw, heq⟩)
            · exact absurd h hnot2
            · have : w = a.position := add_right_cancel heq
              subst w
              simp only [↓reduceIte] at hw
              rintro (hm | ⟨u, hu, heq'⟩)
              · exact hnot2 hm
              · exact hw (add_right_cancel heq' ▸ hu)
        · simp only [h2, ↓reduceIte, h1]
          constructor
          · rintro (h | ⟨w, hw, rfl⟩)
            · exact Or.inl h
            · have hwne : a.position ≠ w := fun e => h2 (by rw [e])
              exact Or.inr ⟨w, by simp only [hwne, ↓reduceIte]; exact hw, rfl⟩
          · rintro (h | ⟨w, hw, rfl⟩)
            · exact Or.inl h
            · have hwne : a.position ≠ w := fun e => h2 (by rw [e])
              simp only [hwne, ↓reduceIte] at hw
              exact Or.inr ⟨w, hw, rfl⟩
    · simp only [step, singleStep, hB, hf]
      rcases a with ⟨p, ⟨dx, dy⟩⟩
      simp only [moveAnt, hmem1]
    · simp only [step, singleStep, hB, hs]
      exact shifted_move B (B ∪ B.image (· + o)) a ⟨a.position + o, a.direction⟩ o rfl hmem2
    · intro z hz
      simp only [singleStep, OMA.R_mo_404618_R2.toggle_mem] at hz
      split at hz
      · subst z; exact hpR
      · exact hsub z hz

-- Single-ant verifier on a 68x68 grid (4624 bits)
def g1 : Grid := ⟨68, 68, 68, 32, 32⟩

def soloState (B : Finset Cell) (a : Ant) (c b x u : ℕ) :=
  g1.holds B b ∧ pose g1 a c x u

def inRBool (p : Cell) : Bool :=
  decide (-23 ≤ p.1 ∧ p.1 ≤ 29 ∧ -22 ≤ p.2 ∧ p.2 ≤ 22 ∧ -34 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 48)

def inUBool (p : Cell) : Bool :=
  decide (p.1 ≤ -17 ∧ p.2 ≤ 7 ∧ -28 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ -18)

lemma g1_ok : g1.ok := by
  unfold Grid.ok g1
  decide

lemma inR_safe {p : Cell} (h : inRBool p = true) : Rbox p ∧ g1.fits p 4 := by
  simp only [inRBool, decide_eq_true_eq] at h
  refine ⟨h, ?_⟩
  simp only [Grid.fits, Grid.row, Grid.col, g1]
  omega

def soloAct (c : ℕ) (f : ℕ → ℕ → ℕ → Bool) (b x u : ℕ) : Bool :=
  let m := sign b x u c
  inRBool (decode g1 x) && f (b ^^^ (1 <<< x)) (shift x (stride g1 c) m) m

lemma soloAct_sound {B : Finset Cell} {a : Ant} {c b x u : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hc : c ≤ 1) (h : soloState B a c b x u) (ok : soloAct c f b x u = true) :
    Rbox a.position ∧
    ∃ B' X U, soloState (singleStep (B, a)).1 (singleStep (B, a)).2 (1 - c) B' X U ∧
      f B' X U = true := by
  simp only [soloAct, Bool.and_eq_true] at ok
  have hp : decode g1 x = a.position := congrArg Ant.position (pose_eq h.2)
  rw [hp] at ok
  obtain ⟨hR, hfit4⟩ := inR_safe ok.1
  have hsafe : g1.safe.testBit x = true := by
    rw [← h.2.2.1]
    have hfit4' : 4 ≤ g1.row a.position ∧ g1.row a.position + 4 < 68 ∧
        4 ≤ g1.col a.position ∧ g1.col a.position + 4 < 68 := by
      simpa [Grid.fits, g1] using hfit4
    have hi : (g1.col a.position).toNat < 68 := by omega
    have hj1 : 4 ≤ (g1.row a.position).toNat := by omega
    have hj2 : (g1.row a.position).toNat - 4 < 60 := by omega
    have hci1 : 4 ≤ (g1.col a.position).toNat := by omega
    have hci2 : (g1.col a.position).toNat - 4 < 60 := by omega
    rw [Grid.safe, (index_eq h.2.1).1, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    have hw : g1.w = 68 := rfl
    have hh : g1.h = 68 := rfl
    rw [hw, hh]
    have hge : 68 * 4 ≤ 68 * (g1.row a.position).toNat + (g1.col a.position).toNat := by omega
    refine ⟨hge, ?_⟩
    rw [show 68 * (g1.row a.position).toNat + (g1.col a.position).toNat - 68 * 4 =
        68 * ((g1.row a.position).toNat - 4) + (g1.col a.position).toNat by omega]
    have hd : ∀ k ≥ 68, (low (68 - 8) <<< 4).testBit k = false := by
      intro k hk
      rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (by omega : ¬ k - 4 < 68 - 8)]
      simp
    rw [rows_bit 68 _ (68 - 8) _ _ hd hj2 hi, Nat.testBit_shiftLeft, low_bit]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨hR, _, _, _, ⟨?_, advance g1_ok hc h.1 h.2 hsafe x b rfl⟩, ok.2⟩
  rw [singleStep, ← h.2.2.1]
  exact toggle_sound h.1 hfit4

def soloPairs (n : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) f
    (fun _ k => soloAct 0 (soloAct 1 k)) n

lemma soloPairs_sound {B : Finset Cell} {a : Ant} {b x u : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (h : soloState B a 0 b x u) (n : ℕ) (ok : soloPairs n f b x u = true) :
    (∀ t < 2 * n, Rbox (singleStep^[t] (B, a)).2.position) ∧
    ∃ B' X U, soloState (singleStep^[2 * n] (B, a)).1 (singleStep^[2 * n] (B, a)).2 0 B' X U ∧
      f B' X U = true := by
  induction n generalizing B a b x u with
  | zero => exact ⟨fun t ht => (Nat.not_lt_zero t ht).elim, _, _, _, h, ok⟩
  | succ n ih =>
    change soloAct 0 (soloAct 1 (soloPairs n f)) b x u = true at ok
    obtain ⟨hR0, _, _, _, h1, ok1⟩ := soloAct_sound (by decide : 0 ≤ 1) h ok
    obtain ⟨hR1, _, _, _, h2, ok2⟩ := soloAct_sound (by decide : 1 ≤ 1) h1 ok1
    obtain ⟨hRt, B', X, U, hfin, hf⟩ := ih h2 ok2
    refine ⟨fun t ht => ?_, B', X, U, ?_, hf⟩
    · cases t with
      | zero => exact hR0
      | succ t =>
        cases t with
        | zero => exact hR1
        | succ t =>
          rw [iterate_succ_apply, iterate_succ_apply]
          exact hRt t (by omega)
    · rw [Nat.mul_succ, iterate_add_apply]
      exact hfin

def soloFollowU (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
    (fun _ k c b x u => inUBool (decode g1 x) && soloAct c (k (1 - c)) b x u) n

lemma soloFollowU_sound {B : Finset Cell} {a : Ant} {c b x u : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (hc : c ≤ 1) (h : soloState B a c b x u) (n : ℕ) (ok : soloFollowU n f c b x u = true) :
    (∀ t < n, Rbox (singleStep^[t] (B, a)).2.position ∧ Ustrip (singleStep^[t] (B, a)).2.position) ∧
    ∃ C B' X U, soloState (singleStep^[n] (B, a)).1 (singleStep^[n] (B, a)).2 C B' X U ∧
      f C B' X U = true := by
  induction n generalizing B a c b x u with
  | zero => exact ⟨fun t ht => (Nat.not_lt_zero t ht).elim, _, _, _, _, h, ok⟩
  | succ n ih =>
    change (inUBool (decode g1 x) && soloAct c (soloFollowU n f (1 - c)) b x u) = true at ok
    rw [Bool.and_eq_true] at ok
    have hU0 : Ustrip a.position := by
      have hp : decode g1 x = a.position := congrArg Ant.position (pose_eq h.2)
      rw [hp] at ok
      simpa [inUBool, Ustrip] using ok.1
    obtain ⟨hR0, _, _, _, h1, ok1⟩ := soloAct_sound hc h ok.2
    obtain ⟨hrest, C, B', X, U, hfin, hf⟩ := ih (by omega : 1 - c ≤ 1) h1 ok1
    refine ⟨fun t ht => ?_, C, B', X, U, ?_, hf⟩
    · cases t with
      | zero => exact ⟨hR0, hU0⟩
      | succ t => rw [iterate_succ_apply]; exact hrest t (by omega)
    · rw [iterate_succ_apply]; exact hfin

def singleHwyCheck : Bool :=
  soloPairs 5091 (fun b1 x1 u1 =>
    soloFollowU 104 (fun c2 b2 x2 u2 =>
      decide (ant g1 c2 x2 u2 = moved (ant g1 0 x1 u1) (-2, -2)) &&
      compareAt g1 b1 b2 (-2, -2) (-17, 7)) 0 b1 x1 u1) 0 (g1.idx (0, 0)) 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma singleHwyCheck_ok : singleHwyCheck = true := by decide +kernel

lemma singleHwy_of_check (n : ℕ)
    (hok : soloPairs n (fun b1 x1 u1 =>
      soloFollowU 104 (fun c2 b2 x2 u2 =>
        decide (ant g1 c2 x2 u2 = moved (ant g1 0 x1 u1) (-2, -2)) &&
        compareAt g1 b1 b2 (-2, -2) (-17, 7)) 0 b1 x1 u1) 0 (g1.idx (0, 0)) 0 = true) :
    ∃ N : ℕ,
      (∀ t < N + 104, Rbox (singleStep^[t] sInit).2.position) ∧
      (∀ i < 104, Ustrip (singleStep^[i] (singleStep^[N] sInit)).2.position) ∧
      (singleStep^[104] (singleStep^[N] sInit)).2 =
        moved (singleStep^[N] sInit).2 (-2, -2) ∧
      agrees (singleStep^[N] sInit).1 (singleStep^[104] (singleStep^[N] sInit)).1 (-2, -2) (-17, 7) := by
  have hfit0 : g1.fits sInit.2.position 0 := by
    simp only [Grid.fits, Grid.row, Grid.col, g1, sInit]
    omega
  have hinit : soloState sInit.1 sInit.2 0 0 (g1.idx (0, 0)) 0 := by
    refine ⟨by simp [Grid.holds, sInit], ⟨hfit0, rfl, rfl, by decide⟩⟩
  obtain ⟨hR1, B1, X1, U1, hs1, hok1⟩ := soloPairs_sound hinit n hok
  obtain ⟨hRU2, C2, B2, X2, U2, hs2, hok2⟩ := soloFollowU_sound (by decide : 0 ≤ 1) hs1 104 hok1
  simp only [Bool.and_eq_true, decide_eq_true_eq, pose_eq hs1.2, pose_eq hs2.2] at hok2
  refine ⟨2 * n, fun t ht => ?_, fun i hi => (hRU2 i hi).2, hok2.1,
    agree_sound g1_ok hs1.1 hs2.1 (by decide) hok2.2⟩
  by_cases hlt : t < 2 * n
  · exact hR1 t hlt
  · have h2 := (hRU2 (t - 2 * n) (by omega)).1
    rw [← iterate_add_apply, Nat.sub_add_cancel (le_of_not_gt hlt)] at h2
    exact h2

lemma singleHwy_spec :
    ∃ N : ℕ,
      (∀ t < N + 104, Rbox (singleStep^[t] sInit).2.position) ∧
      (∀ i < 104, Ustrip (singleStep^[i] (singleStep^[N] sInit)).2.position) ∧
      (singleStep^[104] (singleStep^[N] sInit)).2 =
        moved (singleStep^[N] sInit).2 (-2, -2) ∧
      agrees (singleStep^[N] sInit).1 (singleStep^[104] (singleStep^[N] sInit)).1 (-2, -2) (-17, 7) :=
  singleHwy_of_check 5091 singleHwyCheck_ok

lemma false_of_noninter {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs) {T : ℕ}
    (hT : IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T)
    (hni : noninterBBox x y) : False := by
  obtain ⟨N, hR, hU, hmov, hagr⟩ := singleHwy_spec
  obtain ⟨hdisj, hnoU1, hnoU2⟩ := noninter_disj hni
  have htwo := two_of_disjoint hR hdisj
  have hs0 := htwo N (by omega)
  have hs104 := htwo (N + 104) (by omega)
  have h104eq : step^[104] (step^[N] (initial 0 (x, y))) = step^[N + 104] (initial 0 (x, y)) := by
    rw [← iterate_add_apply, Nat.add_comm]
  have hs104' : singleStep^[104] (singleStep^[N] sInit) = singleStep^[N + 104] sInit := by
    rw [← iterate_add_apply, Nat.add_comm]
  rw [hs104'] at hmov hagr
  have hagr_iff : ∀ z, Ustrip z →
      (z + (-2, -2) ∈ (singleStep^[N + 104] sInit).1 ↔ z ∈ (singleStep^[N] sInit).1) := by
    intro z hz
    have hf : front (-2, -2) (-17, 7) z := by unfold front Ustrip at *; omega
    exact board_agrees _ _ (-2, -2) (front (-2, -2) (-17, 7)) hagr z hf
  have hUcl : ∀ z, Ustrip z → Ustrip (z + (-2, -2)) := by
    intro ⟨z1, z2⟩ hz; unfold Ustrip at *; simp only [Prod.mk_add_mk] at *; omega
  have hVcl : ∀ z, Ustrip (z - (x, y)) → Ustrip (z + (-2, -2) - (x, y)) := by
    intro ⟨z1, z2⟩ hz; unfold Ustrip at *; simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at *; omega
  refine false_of_repeat ho he hT N (-2, -2) (-2, -2) Ustrip (fun z => Ustrip (z - (x, y)))
    (by decide) hUcl hVcl (Or.inl rfl) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hti := htwo (i + N) (by omega)
    rw [← iterate_add_apply] at *
    have hui := hU i hi
    rw [← iterate_add_apply] at hui
    rw [hti.2.1, hti.2.2.1]
    exact ⟨hui, by simpa using hui⟩
  · rw [h104eq, hs104.2.1, hs0.2.1, hmov]; rfl
  · rw [h104eq, hs104.2.2.1, hs0.2.2.1, hmov]
    simp [moved, Prod.ext_iff]; constructor <;> ring
  · intro z hz
    rw [h104eq, hs104.1, hs0.1, Finset.mem_union, Finset.mem_union]
    have hnoA : z ∉ (singleStep^[N] sInit).1.image (· + (x, y)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq; exact hnoU1 w (hs0.2.2.2 w hw) (heq.symm ▸ hz)
    have hnoB : z + (-2, -2) ∉ (singleStep^[N + 104] sInit).1.image (· + (x, y)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq; exact hnoU1 w (hs104.2.2.2 w hw) (heq.symm ▸ hUcl z hz)
    simp only [hnoA, hnoB, or_false]
    exact hagr_iff z hz
  · intro z hz
    rw [h104eq, hs104.1, hs0.1, Finset.mem_union, Finset.mem_union]
    have hnoA : z ∉ (singleStep^[N] sInit).1 := fun hw => hnoU2 z (hs0.2.2.2 z hw) hz
    have hnoB : z + (-2, -2) ∉ (singleStep^[N + 104] sInit).1 := fun hw =>
      hnoU2 _ (hs104.2.2.2 _ hw) (hVcl z hz)
    simp only [hnoA, hnoB, false_or, Finset.mem_image]
    have hiff : ∀ (S : Finset Cell) (w : Cell), (∃ u ∈ S, u + (x, y) = w) ↔ w - (x, y) ∈ S := by
      intro S w; constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro hw; exact ⟨w - (x, y), hw, sub_add_cancel w (x, y)⟩
    rw [hiff, hiff, show z + (-2, -2) - (x, y) = z - (x, y) + (-2, -2) by
      simp [Prod.ext_iff]; constructor <;> ring]
    exact hagr_iff (z - (x, y)) hz

-- Helper for 2048-bit hex chunk assembly (adapted from @longvvy)
def pieces (xs : List ℕ) := xs.foldl (fun b i => Nat.lor (Nat.shiftLeft b 2048) i) 0


def s180_10094 : Seed := ⟨180, 5047,
  (pieces [0x33ffcc00000000000000000000000000000000000000077fffe000000000000000000000000000000000000000ffffff00000000000000000000000000,
    0xffffff000000000000000000000000000000000000003ffffff300000000000000000000000000000000000003fffffffe0000000000000000000000000000000000033fffffffe000000000000000000000000000000000007ffffff7fe00000000000000000000000000000000000ffffffffff00000000000000000000000000000000000ffffffffff800000000000000000000000000000000007fffffffff80000000000000000000000000000000001bffffffffe00000000000000000000000000000000003bfffffffff00000000000000000000000000000000007ffffffffff80000000000000000000000000000000007ffffff,
    0xffff80000000000000000000000000000000003ffffffffff0000000000000000000000000000000000dffffffffff0000000000000000000000000000000001fffffffff9f8000000000000000000000000000000003e7fffffffdf8000000000000000000000000000000003fffffffffef0000000000000000000000000000000001fbfffffffe60000000000000000000000000000000001fffffffff800000000000000000000000000000000003fffffffffb00000000000000000000000000000000003ffffffffff80000000000000000000000000000000001ffffffffffc0000000000000000000000000000000001f7ffffffffc0000000000000,
    0x1ffffffffffc0000000000000000000000000000000000ffffffffffc0000000000000000000000000000000000ffffffffff80000000000000000000000000000000000ffffffffb300000000000000000000000000000000000ffffffc7c000000000000000000000000000000000000ffffffe7c000000000000000000000000000000000000ffffffe78000000000000000000000000000000000000ffffffe30000000000000000000000000000000000000ffffffe00000000000000000000000000000000000001ffdc7dc00000000000000000000000000000000000003ffd86180000000000000000000000000000000000,
    0x3ffc000000000000000000000000000000000000000003fe0000000000000000000000000000000000000000003fe000000000000000000000000000000000000000000fff000000000000000000000000000000000000000000fff80000000000000000000000000000000000000000079f80000000000000000000000000000000000000000030700000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0x33ffcc0000000000000000000000000000000000000006400f2000000000000000000000000000000000000000b000c700000000000000000000000000,
    0x84802500000000000000000000000000000000000000203802b3000000000000000000000000000000000000039b04112e00000000000000000000000000000000000334a37b3940000000000000000000000000000000000071c15cd37400000000000000000000000000000000000ab89e57c41000000000000000000000000000000000008bafdb3d1b800000000000000000000000000000000006ef8b6d5ae80000000000000000000000000000000001a1e511da28000000000000000000000000000000000030583236009000000000000000000000000000000000059b883276a3800000000000000000000000000000000047b2138,
    0xd8cc0000000000000000000000000000000000209da6f52890000000000000000000000000000000000c96e04e90d500000000000000000000000000000000011bcf7ccd6878000000000000000000000000000000002215181aba568000000000000000000000000000000002047bc062cef0000000000000000000000000000000001084f2ffe626000000000000000000000000000000000190c9ff33d000000000000000000000000000000000002f348eed8d30000000000000000000000000000000000231dc2b5bf480000000000000000000000000000000001185941f5f040000000000000000000000000000000001259229bed040000000000000,
    0x18ffc6f9788400000000000000000000000000000000001bd89e246340000000000000000000000000000000000524a11632f80000000000000000000000000000000000664d5b0ab3000000000000000000000000000000000005e6aff4240000000000000000000000000000000000005923602240000000000000000000000000000000000007b1990248000000000000000000000000000000000000e88660230000000000000000000000000000000000000f77879a000000000000000000000000000000000000012b4c3cc00000000000000000000000000000000000003edd86180000000000000000000000000000000000,
    0x3cb40000000000000000000000000000000000000000036c00000000000000000000000000000000000000000000c000000000000000000000000000000000000000000bcd000000000000000000000000000000000000000000e7480000000000000000000000000000000000000000049680000000000000000000000000000000000000000030300000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 5947, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s180_10094_ok : s180_10094.check = true := by decide +kernel

-- (31,46), exch N=12085, m=1991
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c690 : covers (1 <<< 690) :=
  exchSeedLeaf s180_10094 690 ⟨180, 181, 137, 53, 64⟩ 6931 15242 5040 64 1991 s180_10094_ok (by decide +kernel)

-- (33,48), exch N=12157, m=2063
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c736 : covers (1 <<< 736) :=
  exchSeedLeaf s180_10094 736 ⟨180, 181, 137, 53, 62⟩ 6569 15242 4680 64 2063 s180_10094_ok (by decide +kernel)

-- (33,46), exch N=12453, m=2359
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c737 : covers (1 <<< 737) :=
  exchSeedLeaf s180_10094 737 ⟨180, 181, 137, 51, 64⟩ 6929 15242 4680 64 2359 s180_10094_ok (by decide +kernel)

-- (35,50), esc N=21216, m=11122
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c782 : covers (1 <<< 782) :=
  escSeedLeaf s180_10094 782 ⟨180, 180, 185, 89, 108⟩ 14823 23858 6120 64 11122 ⟨(-2, -2), (2, -2), (-78, -9), (-16, -73)⟩ s180_10094_ok (by decide +kernel)

-- (35,48), exch N=12561, m=2467
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c783 : covers (1 <<< 783) :=
  exchSeedLeaf s180_10094 783 ⟨180, 181, 138, 51, 63⟩ 6748 15423 4500 64 2467 s180_10094_ok (by decide +kernel)

-- (35,46), exch N=12961, m=2867
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c784 : covers (1 <<< 784) :=
  exchSeedLeaf s180_10094 784 ⟨180, 181, 150, 49, 77⟩ 9280 17595 4500 64 2867 s180_10094_ok (by decide +kernel)

-- (37,52), exch N=12419, m=2325
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c828 : covers (1 <<< 828) :=
  exchSeedLeaf s180_10094 828 ⟨180, 181, 143, 53, 64⟩ 6931 16328 4320 64 2325 s180_10094_ok (by decide +kernel)

-- (37,50), exch N=12149, m=2055
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c829 : covers (1 <<< 829) :=
  exchSeedLeaf s180_10094 829 ⟨180, 181, 136, 51, 59⟩ 6024 15061 4140 64 2055 s180_10094_ok (by decide +kernel)

-- (37,48), exch N=12761, m=2667
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c830 : covers (1 <<< 830) :=
  exchSeedLeaf s180_10094 830 ⟨180, 181, 146, 49, 71⟩ 8194 16871 4500 64 2667 s180_10094_ok (by decide +kernel)

-- (37,46), exch N=12129, m=2035
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c831 : covers (1 <<< 831) :=
  exchSeedLeaf s180_10094 831 ⟨180, 181, 130, 47, 57⟩ 5658 13975 4140 64 2035 s180_10094_ok (by decide +kernel)

-- (39,54), exch N=13077, m=2983
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c874 : covers (1 <<< 874) :=
  exchSeedLeaf s180_10094 874 ⟨180, 181, 153, 53, 72⟩ 8379 18138 4320 64 2983 s180_10094_ok (by decide +kernel)

-- (39,52), exch N=13055, m=2961
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c875 : covers (1 <<< 875) :=
  exchSeedLeaf s180_10094 875 ⟨180, 181, 143, 51, 64⟩ 6929 16328 4320 64 2961 s180_10094_ok (by decide +kernel)

-- (39,50), exch N=12917, m=2823
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c876 : covers (1 <<< 876) :=
  exchSeedLeaf s180_10094 876 ⟨180, 181, 154, 49, 77⟩ 9280 18319 4500 64 2823 s180_10094_ok (by decide +kernel)

-- (39,48), exch N=11929, m=1835
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c877 : covers (1 <<< 877) :=
  exchSeedLeaf s180_10094 877 ⟨180, 181, 129, 47, 54⟩ 5115 13794 4320 64 1835 s180_10094_ok (by decide +kernel)

-- (39,46), exch N=12961, m=2867
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c878 : covers (1 <<< 878) :=
  exchSeedLeaf s180_10094 878 ⟨180, 181, 150, 45, 77⟩ 9276 17595 4500 64 2867 s180_10094_ok (by decide +kernel)

-- (41,56), exch N=13185, m=3091
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c920 : covers (1 <<< 920) :=
  exchSeedLeaf s180_10094 920 ⟨180, 181, 162, 53, 79⟩ 9646 19767 4860 64 3091 s180_10094_ok (by decide +kernel)

-- (41,54), exch N=12361, m=2267
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c921 : covers (1 <<< 921) :=
  exchSeedLeaf s180_10094 921 ⟨180, 181, 143, 51, 62⟩ 6567 16328 4320 64 2267 s180_10094_ok (by decide +kernel)

-- (41,52), exch N=12989, m=2895
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c922 : covers (1 <<< 922) :=
  exchSeedLeaf s180_10094 922 ⟨180, 181, 152, 49, 73⟩ 8556 17957 4500 64 2895 s180_10094_ok (by decide +kernel)

-- (41,50), exch N=12085, m=1991
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c923 : covers (1 <<< 923) :=
  exchSeedLeaf s180_10094 923 ⟨180, 181, 137, 47, 60⟩ 6201 15242 4320 64 1991 s180_10094_ok (by decide +kernel)

-- (41,48), exch N=12761, m=2667
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c924 : covers (1 <<< 924) :=
  exchSeedLeaf s180_10094 924 ⟨180, 181, 146, 45, 71⟩ 8190 16871 4500 64 2667 s180_10094_ok (by decide +kernel)

-- (41,46), exch N=13905, m=3811
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c925 : covers (1 <<< 925) :=
  exchSeedLeaf s180_10094 925 ⟨180, 181, 166, 43, 93⟩ 12170 20491 4500 64 3811 s180_10094_ok (by decide +kernel)

-- (43,58), exch N=12773, m=2679
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c966 : covers (1 <<< 966) :=
  exchSeedLeaf s180_10094 966 ⟨180, 181, 158, 53, 73⟩ 8560 19043 4860 64 2679 s180_10094_ok (by decide +kernel)

-- (43,56), exch N=12489, m=2395
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c967 : covers (1 <<< 967) :=
  exchSeedLeaf s180_10094 967 ⟨180, 181, 145, 51, 62⟩ 6567 16690 4320 64 2395 s180_10094_ok (by decide +kernel)

-- (43,54), esc N=28288, m=18194
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c968 : covers (1 <<< 968) :=
  escSeedLeaf s180_10094 968 ⟨180, 181, 291, 68, 210⟩ 33372 43135 11160 64 18194 ⟨(-2, -2), (-2, 2), (-156, -141), (-13, 32)⟩ s180_10094_ok (by decide +kernel)

-- (43,52), exch N=12157, m=2063
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c969 : covers (1 <<< 969) :=
  exchSeedLeaf s180_10094 969 ⟨180, 181, 141, 47, 62⟩ 6563 15966 4680 64 2063 s180_10094_ok (by decide +kernel)

-- (43,50), exch N=12917, m=2823
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c970 : covers (1 <<< 970) :=
  exchSeedLeaf s180_10094 970 ⟨180, 181, 154, 45, 77⟩ 9276 18319 4500 64 2823 s180_10094_ok (by decide +kernel)

-- (43,48), exch N=14061, m=3967
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c971 : covers (1 <<< 971) :=
  exchSeedLeaf s180_10094 971 ⟨180, 181, 170, 43, 95⟩ 12532 21215 4500 64 3967 s180_10094_ok (by decide +kernel)

-- (43,46), exch N=12669, m=2575
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c972 : covers (1 <<< 972) :=
  exchSeedLeaf s180_10094 972 ⟨180, 181, 145, 41, 72⟩ 8367 16690 4320 64 2575 s180_10094_ok (by decide +kernel)

-- (45,60), exch N=14793, m=4699
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1012 : covers (1 <<< 1012) :=
  exchSeedLeaf s180_10094 1012 ⟨180, 181, 173, 53, 86⟩ 10913 21758 6120 64 4699 s180_10094_ok (by decide +kernel)

-- (45,58), exch N=12573, m=2479
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1013 : covers (1 <<< 1013) :=
  exchSeedLeaf s180_10094 1013 ⟨180, 181, 153, 51, 68⟩ 7653 18138 4320 64 2479 s180_10094_ok (by decide +kernel)

-- (45,56), exch N=13251, m=3157
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1014 : covers (1 <<< 1014) :=
  exchSeedLeaf s180_10094 1014 ⟨180, 181, 166, 49, 83⟩ 10366 20491 4500 64 3157 s180_10094_ok (by decide +kernel)

-- (45,54), exch N=12787, m=2693
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1015 : covers (1 <<< 1015) :=
  exchSeedLeaf s180_10094 1015 ⟨180, 181, 157, 47, 76⟩ 9097 18862 6120 64 2693 s180_10094_ok (by decide +kernel)

-- (45,52), exch N=12989, m=2895
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1016 : covers (1 <<< 1016) :=
  exchSeedLeaf s180_10094 1016 ⟨180, 181, 152, 45, 73⟩ 8552 17957 4500 64 2895 s180_10094_ok (by decide +kernel)

-- (45,50), exch N=14133, m=4039
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1017 : covers (1 <<< 1017) :=
  exchSeedLeaf s180_10094 1017 ⟨180, 181, 172, 43, 95⟩ 12532 21577 4500 64 4039 s180_10094_ok (by decide +kernel)

-- (45,48), exch N=14635, m=4541
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1018 : covers (1 <<< 1018) :=
  exchSeedLeaf s180_10094 1018 ⟨180, 181, 157, 41, 82⟩ 10177 18862 5760 64 4541 s180_10094_ok (by decide +kernel)

-- (45,46), exch N=21641, m=11547
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1019 : covers (1 <<< 1019) :=
  exchSeedLeaf s180_10094 1019 ⟨180, 181, 151, 41, 78⟩ 9453 17778 4680 64 11547 s180_10094_ok (by decide +kernel)

-- (47,62), exch N=12985, m=2891
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1058 : covers (1 <<< 1058) :=
  exchSeedLeaf s180_10094 1058 ⟨180, 181, 162, 53, 73⟩ 8560 19767 4500 64 2891 s180_10094_ok (by decide +kernel)

-- (47,60), exch N=25999, m=15905
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1059 : covers (1 <<< 1059) :=
  exchSeedLeaf s180_10094 1059 ⟨180, 181, 162, 51, 75⟩ 8920 19767 4500 64 15905 s180_10094_ok (by decide +kernel)

-- (47,58), exch N=13909, m=3815
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1060 : covers (1 <<< 1060) :=
  exchSeedLeaf s180_10094 1060 ⟨180, 181, 172, 49, 87⟩ 11090 21577 4500 64 3815 s180_10094_ok (by decide +kernel)

-- (47,56), exch N=12419, m=2325
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1061 : covers (1 <<< 1061) :=
  exchSeedLeaf s180_10094 1061 ⟨180, 181, 147, 47, 64⟩ 6925 17052 4320 64 2325 s180_10094_ok (by decide +kernel)

-- (47,54), esc N=31304, m=21210
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1062 : covers (1 <<< 1062) :=
  escSeedLeaf s180_10094 1062 ⟨180, 181, 343, 68, 262⟩ 42784 52551 11160 64 21210 ⟨(-2, -2), (-2, -2), (-214, -199), (-55, -74)⟩ s180_10094_ok (by decide +kernel)

-- (47,52), esc N=28288, m=18194
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1063 : covers (1 <<< 1063) :=
  escSeedLeaf s180_10094 1063 ⟨180, 181, 292, 68, 200⟩ 31562 40969 11520 64 18194 ⟨(-2, -2), (-2, 2), (-150, -135), (31, 80)⟩ s180_10094_ok (by decide +kernel)

-- (47,50), exch N=12881, m=2787
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1064 : covers (1 <<< 1064) :=
  exchSeedLeaf s180_10094 1064 ⟨180, 181, 148, 41, 71⟩ 8186 17233 4500 64 2787 s180_10094_ok (by decide +kernel)

-- (47,48), exch N=13487, m=3393
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1065 : covers (1 <<< 1065) :=
  exchSeedLeaf s180_10094 1065 ⟨180, 181, 156, 41, 81⟩ 9996 18683 4500 64 3393 s180_10094_ok (by decide +kernel)

-- (47,46), exch N=12153, m=2059
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1066 : covers (1 <<< 1066) :=
  exchSeedLeaf s180_10094 1066 ⟨180, 181, 135, 38, 62⟩ 6554 14881 4680 64 2059 s180_10094_ok (by decide +kernel)

-- (49,64), exch N=13113, m=3019
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1104 : covers (1 <<< 1104) :=
  exchSeedLeaf s180_10094 1104 ⟨180, 181, 170, 53, 79⟩ 9646 21215 4500 64 3019 s180_10094_ok (by decide +kernel)

-- (49,62), exch N=13383, m=3289
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1105 : covers (1 <<< 1105) :=
  exchSeedLeaf s180_10094 1105 ⟨180, 181, 166, 51, 77⟩ 9282 20491 4500 64 3289 s180_10094_ok (by decide +kernel)

-- (49,60), exch N=14017, m=3923
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1106 : covers (1 <<< 1106) :=
  exchSeedLeaf s180_10094 1106 ⟨180, 181, 178, 49, 91⟩ 11814 22663 4500 64 3923 s180_10094_ok (by decide +kernel)

-- (49,58), exch N=13077, m=2983
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1107 : covers (1 <<< 1107) :=
  exchSeedLeaf s180_10094 1107 ⟨180, 181, 157, 47, 72⟩ 8373 18862 4320 64 2983 s180_10094_ok (by decide +kernel)

-- (49,56), exch N=13251, m=3157
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1108 : covers (1 <<< 1108) :=
  exchSeedLeaf s180_10094 1108 ⟨180, 181, 166, 45, 83⟩ 10362 20491 4500 64 3157 s180_10094_ok (by decide +kernel)

-- (49,54), exch N=14395, m=4301
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1109 : covers (1 <<< 1109) :=
  exchSeedLeaf s180_10094 1109 ⟨180, 181, 184, 43, 103⟩ 13980 23749 4500 64 4301 s180_10094_ok (by decide +kernel)

-- (49,52), exch N=13009, m=2915
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1110 : covers (1 <<< 1110) :=
  exchSeedLeaf s180_10094 1110 ⟨180, 181, 152, 41, 73⟩ 8548 17957 4500 64 2915 s180_10094_ok (by decide +kernel)

-- (49,50), exch N=13607, m=3513
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1111 : covers (1 <<< 1111) :=
  exchSeedLeaf s180_10094 1111 ⟨180, 181, 161, 41, 84⟩ 10539 19588 4680 64 3513 s180_10094_ok (by decide +kernel)

-- (49,48), exch N=12281, m=2187
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1112 : covers (1 <<< 1112) :=
  exchSeedLeaf s180_10094 1112 ⟨180, 181, 137, 38, 62⟩ 6554 15243 4320 64 2187 s180_10094_ok (by decide +kernel)

-- (49,46), exch N=12189, m=2095
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1113 : covers (1 <<< 1113) :=
  exchSeedLeaf s180_10094 1113 ⟨180, 181, 133, 38, 60⟩ 6192 14521 4320 64 2095 s180_10094_ok (by decide +kernel)

-- (49,44), exch N=11865, m=1771
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1114 : covers (1 <<< 1114) :=
  exchSeedLeaf s180_10094 1114 ⟨180, 181, 122, 38, 51⟩ 4563 12532 4500 64 1771 s180_10094_ok (by decide +kernel)

-- (49,42), exch N=13431, m=3337
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1115 : covers (1 <<< 1115) :=
  exchSeedLeaf s180_10094 1115 ⟨180, 181, 137, 48, 68⟩ 7650 15259 4680 64 3337 s180_10094_ok (by decide +kernel)

-- (49,40), exch N=11685, m=1591
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1116 : covers (1 <<< 1116) :=
  exchSeedLeaf s180_10094 1116 ⟨180, 181, 116, 38, 49⟩ 4201 11450 4140 64 1591 s180_10094_ok (by decide +kernel)

-- (49,38), exch N=11741, m=1647
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1117 : covers (1 <<< 1117) :=
  exchSeedLeaf s180_10094 1117 ⟨180, 181, 116, 38, 51⟩ 4563 11452 4500 64 1647 s180_10094_ok (by decide +kernel)

-- (49,36), exch N=11841, m=1747
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1118 : covers (1 <<< 1118) :=
  exchSeedLeaf s180_10094 1118 ⟨180, 181, 114, 38, 51⟩ 4563 11092 4500 64 1747 s180_10094_ok (by decide +kernel)

-- (49,34), exch N=11637, m=1543
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1119 : covers (1 <<< 1119) :=
  exchSeedLeaf s180_10094 1119 ⟨180, 181, 113, 38, 52⟩ 4744 10913 4680 64 1543 s180_10094_ok (by decide +kernel)

-- (49,32), exch N=11669, m=1575
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1120 : covers (1 <<< 1120) :=
  exchSeedLeaf s180_10094 1120 ⟨180, 181, 112, 38, 53⟩ 4925 10734 4500 64 1575 s180_10094_ok (by decide +kernel)

-- (49,30), exch N=11949, m=1855
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1121 : covers (1 <<< 1121) :=
  exchSeedLeaf s180_10094 1121 ⟨180, 181, 111, 38, 54⟩ 5106 10555 4320 64 1855 s180_10094_ok (by decide +kernel)

-- (49,28), exch N=17077, m=6983
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1122 : covers (1 <<< 1122) :=
  exchSeedLeaf s180_10094 1122 ⟨180, 181, 212, 38, 157⟩ 23749 28838 4500 64 6983 s180_10094_ok (by decide +kernel)

-- (49,26), exch N=16169, m=6075
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1123 : covers (1 <<< 1123) :=
  exchSeedLeaf s180_10094 1123 ⟨180, 181, 188, 38, 135⟩ 19767 24496 4500 64 6075 s180_10094_ok (by decide +kernel)

-- (49,24), esc (unseeded) N=31200, m=31200
set_option maxRecDepth 120000 in
set_option maxHeartbeats 80000000 in
lemma c1124 : covers (1 <<< 1124) :=
  escZeroLeaf 1124 ⟨273, 273, 399, 182, 347⟩ 3276 16 31200 ⟨(2, 2), (2, -2), (79, 22), (9, -330)⟩ (by decide +kernel)

-- (49,22), esc N=15080, m=4986
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1125 : covers (1 <<< 1125) :=
  escSeedLeaf s180_10094 1125 ⟨180, 181, 161, 38, 112⟩ 15604 19613 3960 64 4986 ⟨(-2, -2), (-2, 2), (-112, -88), (9, 22)⟩ s180_10094_ok (by decide +kernel)

-- (49,20), exch N=14953, m=4859
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1126 : covers (1 <<< 1126) :=
  exchSeedLeaf s180_10094 1126 ⟨180, 181, 158, 41, 111⟩ 15426 19075 4500 64 4859 s180_10094_ok (by decide +kernel)

-- (49,18), exch N=15485, m=5391
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1127 : covers (1 <<< 1127) :=
  exchSeedLeaf s180_10094 1127 ⟨180, 181, 171, 38, 126⟩ 18138 21427 4680 64 5391 s180_10094_ok (by decide +kernel)

-- (49,16), exch N=15177, m=5083
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1128 : covers (1 <<< 1128) :=
  exchSeedLeaf s180_10094 1128 ⟨180, 181, 151, 41, 108⟩ 14883 17812 7560 64 5083 s180_10094_ok (by decide +kernel)

-- (49,14), esc N=17992, m=7898
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1129 : covers (1 <<< 1129) :=
  escSeedLeaf s180_10094 1129 ⟨180, 181, 213, 38, 166⟩ 25378 27947 3960 64 7898 ⟨(-2, -2), (-2, 2), (-168, -144), (28, 35)⟩ s180_10094_ok (by decide +kernel)

-- (49,12), esc N=12064, m=1970
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1130 : covers (1 <<< 1130) :=
  escSeedLeaf s180_10094 1130 ⟨180, 181, 94, 38, 49⟩ 4201 6410 2340 64 1970 ⟨(-2, -2), (-2, 2), (-54, -30), (28, 33)⟩ s180_10094_ok (by decide +kernel)

-- (49,10), esc N=14040, m=3946
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1131 : covers (1 <<< 1131) :=
  escSeedLeaf s180_10094 1131 ⟨180, 181, 133, 38, 90⟩ 11622 13471 3600 64 3946 ⟨(-2, -2), (-2, 2), (-92, -68), (28, 31)⟩ s180_10094_ok (by decide +kernel)

-- (49,8), exch N=12145, m=2051
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1132 : covers (1 <<< 1132) :=
  exchSeedLeaf s180_10094 1132 ⟨180, 181, 90, 41, 55⟩ 5290 6779 4860 64 2051 s180_10094_ok (by decide +kernel)

-- (49,6), esc N=32240, m=22146
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1133 : covers (1 <<< 1133) :=
  escSeedLeaf s180_10094 1133 ⟨180, 181, 499, 38, 448⟩ 76420 77549 4680 64 22146 ⟨(-2, -2), (-2, -2), (-442, -418), (-1, -21)⟩ s180_10094_ok (by decide +kernel)

-- (49,4), exch N=11489, m=1395
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1134 : covers (1 <<< 1134) :=
  exchSeedLeaf s180_10094 1134 ⟨180, 180, 76, 51, 45⟩ 3445 4214 4140 64 1395 s180_10094_ok (by decide +kernel)

-- (49,2), exch N=11477, m=1383
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1135 : covers (1 <<< 1135) :=
  exchSeedLeaf s180_10094 1135 ⟨180, 180, 76, 51, 47⟩ 3805 4214 4500 64 1383 s180_10094_ok (by decide +kernel)

-- (49,0), exch N=11429, m=1335
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1136 : covers (1 <<< 1136) :=
  exchSeedLeaf s180_10094 1136 ⟨180, 180, 75, 49, 47⟩ 3803 3852 4500 64 1335 s180_10094_ok (by decide +kernel)

-- (49,-2), exch N=11429, m=1335
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1137 : covers (1 <<< 1137) :=
  exchSeedLeaf s180_10094 1137 ⟨180, 180, 73, 49, 45⟩ 3443 3132 4140 64 1335 s180_10094_ok (by decide +kernel)

-- (49,-4), exch N=11429, m=1335
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1138 : covers (1 <<< 1138) :=
  exchSeedLeaf s180_10094 1138 ⟨180, 180, 75, 49, 47⟩ 3803 3132 4500 64 1335 s180_10094_ok (by decide +kernel)

-- (49,-6), esc N=38272, m=28178
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1139 : covers (1 <<< 1139) :=
  escSeedLeaf s180_10094 1139 ⟨180, 180, 120, 51, 63⟩ 6685 5654 4860 64 28178 ⟨(2, -2), (2, 2), (21, -36), (27, 45)⟩ s180_10094_ok (by decide +kernel)

-- (49,-8), exch N=11461, m=1367
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1140 : covers (1 <<< 1140) :=
  exchSeedLeaf s180_10094 1140 ⟨180, 180, 75, 49, 47⟩ 3803 2412 4500 64 1367 s180_10094_ok (by decide +kernel)

-- (49,-10), esc N=25376, m=15282
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1141 : covers (1 <<< 1141) :=
  escSeedLeaf s180_10094 1141 ⟨180, 181, 350, 38, 318⟩ 52890 51139 4680 64 15282 ⟨(-2, -2), (2, 2), (-310, -286), (81, -1)⟩ s180_10094_ok (by decide +kernel)

-- (49,-12), exch N=20269, m=10175
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1142 : covers (1 <<< 1142) :=
  exchSeedLeaf s180_10094 1142 ⟨180, 181, 248, 38, 218⟩ 34790 32679 5040 64 10175 s180_10094_ok (by decide +kernel)

-- (49,-14), exch N=13557, m=3463
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1143 : covers (1 <<< 1143) :=
  exchSeedLeaf s180_10094 1143 ⟨180, 181, 115, 38, 87⟩ 11079 8608 4500 64 3463 s180_10094_ok (by decide +kernel)

-- (49,-16), exch N=26785, m=16691
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1144 : covers (1 <<< 1144) :=
  exchSeedLeaf s180_10094 1144 ⟨180, 181, 336, 38, 308⟩ 51080 48249 11880 64 16691 s180_10094_ok (by decide +kernel)

-- (49,-18), exch N=19219, m=9125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1145 : covers (1 <<< 1145) :=
  exchSeedLeaf s180_10094 1145 ⟨180, 181, 228, 38, 198⟩ 31170 27979 4680 64 9125 s180_10094_ok (by decide +kernel)

-- (49,-20), esc N=18720, m=8626
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1146 : covers (1 <<< 1146) :=
  escSeedLeaf s180_10094 1146 ⟨180, 181, 210, 38, 183⟩ 28455 24904 3420 64 8626 ⟨(-2, -2), (-2, -2), (-182, -158), (65, -40)⟩ s180_10094_ok (by decide +kernel)

-- (49,-22), exch N=20577, m=10483
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1147 : covers (1 <<< 1147) :=
  exchSeedLeaf s180_10094 1147 ⟨180, 181, 251, 38, 221⟩ 35333 31422 4500 64 10483 s180_10094_ok (by decide +kernel)

-- (49,-24), exch N=28265, m=18171
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1148 : covers (1 <<< 1148) :=
  exchSeedLeaf s180_10094 1148 ⟨180, 181, 400, 38, 372⟩ 62664 58393 4680 64 18171 s180_10094_ok (by decide +kernel)

-- (49,-26), esc N=20800, m=10706
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1149 : covers (1 <<< 1149) :=
  escSeedLeaf s180_10094 1149 ⟨180, 181, 246, 38, 219⟩ 34971 30340 3780 64 10706 ⟨(-2, -2), (2, 2), (-222, -198), (31, 9)⟩ s180_10094_ok (by decide +kernel)

-- (51,66), exch N=13197, m=3103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1150 : covers (1 <<< 1150) :=
  exchSeedLeaf s180_10094 1150 ⟨180, 181, 176, 53, 83⟩ 10370 22301 4500 64 3103 s180_10094_ok (by decide +kernel)

-- (51,64), exch N=13503, m=3409
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1151 : covers (1 <<< 1151) :=
  exchSeedLeaf s180_10094 1151 ⟨180, 181, 172, 51, 81⟩ 10006 21577 4500 64 3409 s180_10094_ok (by decide +kernel)

-- (51,62), exch N=13605, m=3511
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1152 : covers (1 <<< 1152) :=
  exchSeedLeaf s180_10094 1152 ⟨180, 181, 176, 49, 87⟩ 11090 22301 4500 64 3511 s180_10094_ok (by decide +kernel)

-- (51,60), exch N=13185, m=3091
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1153 : covers (1 <<< 1153) :=
  exchSeedLeaf s180_10094 1153 ⟨180, 181, 163, 47, 76⟩ 9097 19948 4320 64 3091 s180_10094_ok (by decide +kernel)

-- (51,58), exch N=13909, m=3815
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1154 : covers (1 <<< 1154) :=
  exchSeedLeaf s180_10094 1154 ⟨180, 181, 172, 45, 87⟩ 11086 21577 4500 64 3815 s180_10094_ok (by decide +kernel)

-- (51,56), exch N=15053, m=4959
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1155 : covers (1 <<< 1155) :=
  exchSeedLeaf s180_10094 1155 ⟨180, 181, 193, 43, 110⟩ 15247 25378 4680 64 4959 s180_10094_ok (by decide +kernel)

-- (51,54), exch N=13093, m=2999
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1156 : covers (1 <<< 1156) :=
  exchSeedLeaf s180_10094 1156 ⟨180, 181, 160, 41, 79⟩ 9634 19405 4500 64 2999 s180_10094_ok (by decide +kernel)

-- (51,52), exch N=13187, m=3093
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1157 : covers (1 <<< 1157) :=
  exchSeedLeaf s180_10094 1157 ⟨180, 181, 162, 39, 83⟩ 10356 19767 4500 64 3093 s180_10094_ok (by decide +kernel)

-- (51,50), exch N=12365, m=2271
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1158 : covers (1 <<< 1158) :=
  exchSeedLeaf s180_10094 1158 ⟨180, 181, 138, 38, 61⟩ 6373 15424 4140 64 2271 s180_10094_ok (by decide +kernel)

-- (51,48), exch N=12261, m=2167
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1159 : covers (1 <<< 1159) :=
  exchSeedLeaf s180_10094 1159 ⟨180, 181, 135, 38, 60⟩ 6192 14883 4320 64 2167 s180_10094_ok (by decide +kernel)

-- (51,46), exch N=11949, m=1855
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1160 : covers (1 <<< 1160) :=
  exchSeedLeaf s180_10094 1160 ⟨180, 181, 128, 38, 55⟩ 5287 13618 4500 64 1855 s180_10094_ok (by decide +kernel)

-- (51,44), exch N=12337, m=2243
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1161 : covers (1 <<< 1161) :=
  exchSeedLeaf s180_10094 1161 ⟨180, 181, 133, 38, 62⟩ 6554 14525 4320 64 2243 s180_10094_ok (by decide +kernel)

-- (51,42), exch N=11801, m=1707
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1162 : covers (1 <<< 1162) :=
  exchSeedLeaf s180_10094 1162 ⟨180, 181, 119, 38, 50⟩ 4382 11993 4320 64 1707 s180_10094_ok (by decide +kernel)

-- (51,40), exch N=18555, m=8461
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1163 : covers (1 <<< 1163) :=
  exchSeedLeaf s180_10094 1163 ⟨180, 181, 126, 41, 59⟩ 6014 13265 4860 64 8461 s180_10094_ok (by decide +kernel)

-- (51,38), exch N=11969, m=1875
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1164 : covers (1 <<< 1164) :=
  exchSeedLeaf s180_10094 1164 ⟨180, 181, 120, 38, 55⟩ 5287 12178 4500 64 1875 s180_10094_ok (by decide +kernel)

-- (51,36), exch N=16033, m=5939
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1165 : covers (1 <<< 1165) :=
  exchSeedLeaf s180_10094 1165 ⟨180, 181, 142, 51, 79⟩ 9644 16175 7740 64 5939 s180_10094_ok (by decide +kernel)

-- (51,34), exch N=11741, m=1647
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1166 : covers (1 <<< 1166) :=
  exchSeedLeaf s180_10094 1166 ⟨180, 181, 112, 38, 51⟩ 4563 10734 4500 64 1647 s180_10094_ok (by decide +kernel)

-- (51,32), exch N=12101, m=2007
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1167 : covers (1 <<< 1167) :=
  exchSeedLeaf s180_10094 1167 ⟨180, 181, 119, 38, 60⟩ 6192 12003 4320 64 2007 s180_10094_ok (by decide +kernel)

-- (51,30), exch N=17149, m=7055
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1168 : covers (1 <<< 1168) :=
  exchSeedLeaf s180_10094 1168 ⟨180, 181, 215, 38, 158⟩ 23930 29381 4680 64 7055 s180_10094_ok (by decide +kernel)

-- (51,28), exch N=17799, m=7705
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1169 : covers (1 <<< 1169) :=
  exchSeedLeaf s180_10094 1169 ⟨180, 181, 206, 48, 151⟩ 22673 27764 4500 64 7705 s180_10094_ok (by decide +kernel)

-- (51,26), esc (unseeded) N=38272, m=38272
set_option maxRecDepth 120000 in
set_option maxHeartbeats 80000000 in
lemma c1170 : covers (1 <<< 1170) :=
  escZeroLeaf 1170 ⟨345, 345, 527, 252, 460⟩ 4485 16 38272 ⟨(2, 2), (2, -2), (82, 24), (-17, -444)⟩ (by decide +kernel)

-- (51,24), esc N=15184, m=5090
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1171 : covers (1 <<< 1171) :=
  escSeedLeaf s180_10094 1171 ⟨180, 181, 162, 38, 111⟩ 15423 19794 3780 64 5090 ⟨(-2, -2), (-2, 2), (-114, -90), (9, 22)⟩ s180_10094_ok (by decide +kernel)

-- (51,22), exch N=14541, m=4447
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1172 : covers (1 <<< 1172) :=
  exchSeedLeaf s180_10094 1172 ⟨180, 181, 152, 38, 103⟩ 13975 17986 4500 64 4447 s180_10094_ok (by decide +kernel)

-- (51,20), exch N=15589, m=5495
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1173 : covers (1 <<< 1173) :=
  exchSeedLeaf s180_10094 1173 ⟨180, 181, 172, 38, 125⟩ 17957 21608 4500 64 5495 s180_10094_ok (by decide +kernel)

-- (51,18), exch N=13563, m=3469
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1174 : covers (1 <<< 1174) :=
  exchSeedLeaf s180_10094 1174 ⟨180, 181, 134, 38, 89⟩ 11441 14732 4500 64 3469 s180_10094_ok (by decide +kernel)

-- (51,16), esc N=23192, m=13098
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1175 : covers (1 <<< 1175) :=
  escSeedLeaf s180_10094 1175 ⟨180, 181, 345, 38, 277⟩ 45469 48400 4860 64 13098 ⟨(-2, -2), (-2, 2), (-268, -244), (37, 56)⟩ s180_10094_ok (by decide +kernel)

-- (51,14), exch N=17487, m=7393
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1176 : covers (1 <<< 1176) :=
  exchSeedLeaf s180_10094 1176 ⟨180, 181, 196, 48, 141⟩ 20863 23434 4500 64 7393 s180_10094_ok (by decide +kernel)

-- (51,12), exch N=17961, m=7867
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1177 : covers (1 <<< 1177) :=
  exchSeedLeaf s180_10094 1177 ⟨180, 181, 224, 38, 171⟩ 26283 28494 4860 64 7867 s180_10094_ok (by decide +kernel)

-- (51,10), exch N=11733, m=1639
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1178 : covers (1 <<< 1178) :=
  exchSeedLeaf s180_10094 1178 ⟨180, 181, 88, 38, 51⟩ 4563 6414 4500 64 1639 s180_10094_ok (by decide +kernel)

-- (51,8), esc N=14976, m=4882
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1179 : covers (1 <<< 1179) :=
  escSeedLeaf s180_10094 1179 ⟨180, 181, 145, 38, 110⟩ 15242 16733 3600 64 4882 ⟨(-2, -2), (-2, -2), (-110, -86), (-1, -20)⟩ s180_10094_ok (by decide +kernel)

-- (51,6), exch N=13119, m=3025
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1180 : covers (1 <<< 1180) :=
  exchSeedLeaf s180_10094 1180 ⟨180, 181, 90, 48, 57⟩ 5659 6790 4500 64 3025 s180_10094_ok (by decide +kernel)

-- (51,4), exch N=11593, m=1499
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1181 : covers (1 <<< 1181) :=
  exchSeedLeaf s180_10094 1181 ⟨180, 180, 80, 53, 49⟩ 4167 4938 4140 64 1499 s180_10094_ok (by decide +kernel)

-- (51,2), exch N=11581, m=1487
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1182 : covers (1 <<< 1182) :=
  exchSeedLeaf s180_10094 1182 ⟨180, 180, 78, 53, 49⟩ 4167 4578 4140 64 1487 s180_10094_ok (by decide +kernel)

-- (51,0), exch N=11533, m=1439
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1183 : covers (1 <<< 1183) :=
  exchSeedLeaf s180_10094 1183 ⟨180, 180, 77, 51, 49⟩ 4165 4216 4140 64 1439 s180_10094_ok (by decide +kernel)

-- (51,-2), esc N=27664, m=17570
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1184 : covers (1 <<< 1184) :=
  escSeedLeaf s180_10094 1184 ⟨180, 181, 209, 68, 170⟩ 26132 25823 5400 64 17570 ⟨(-2, -2), (-2, -2), (-154, -139), (45, -44)⟩ s180_10094_ok (by decide +kernel)

-- (51,-4), exch N=11529, m=1435
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1185 : covers (1 <<< 1185) :=
  exchSeedLeaf s180_10094 1185 ⟨180, 180, 78, 51, 50⟩ 4345 3676 4320 64 1435 s180_10094_ok (by decide +kernel)

-- (51,-6), exch N=11533, m=1439
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1186 : covers (1 <<< 1186) :=
  exchSeedLeaf s180_10094 1186 ⟨180, 180, 79, 51, 51⟩ 4525 3496 4500 64 1439 s180_10094_ok (by decide +kernel)

-- (51,-8), esc N=14144, m=4050
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1187 : covers (1 <<< 1187) :=
  escSeedLeaf s180_10094 1187 ⟨180, 181, 122, 38, 89⟩ 11441 10052 3420 64 4050 ⟨(-2, -2), (-2, 2), (-94, -70), (36, 21)⟩ s180_10094_ok (by decide +kernel)

-- (51,-10), exch N=11941, m=1847
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1188 : covers (1 <<< 1188) :=
  exchSeedLeaf s180_10094 1188 ⟨180, 180, 85, 59, 55⟩ 5253 3504 4500 64 1847 s180_10094_ok (by decide +kernel)

-- (51,-12), exch N=32267, m=22173
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1189 : covers (1 <<< 1189) :=
  exchSeedLeaf s180_10094 1189 ⟨180, 181, 296, 51, 264⟩ 43129 41020 11880 64 22173 s180_10094_ok (by decide +kernel)

-- (51,-14), exch N=24533, m=14439
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1190 : covers (1 <<< 1190) :=
  exchSeedLeaf s180_10094 1190 ⟨180, 181, 325, 38, 298⟩ 49270 46801 5040 64 14439 s180_10094_ok (by decide +kernel)

-- (51,-16), esc N=22568, m=12474
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1191 : covers (1 <<< 1191) :=
  escSeedLeaf s180_10094 1191 ⟨180, 181, 287, 38, 260⟩ 42392 39563 4320 64 12474 ⟨(-2, -2), (-2, -2), (-256, -232), (63, -40)⟩ s180_10094_ok (by decide +kernel)

-- (51,-18), exch N=25357, m=15263
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1192 : covers (1 <<< 1192) :=
  exchSeedLeaf s180_10094 1192 ⟨180, 181, 345, 38, 318⟩ 52890 49701 4680 64 15263 s180_10094_ok (by decide +kernel)

-- (51,-20), esc N=21528, m=11434
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1193 : covers (1 <<< 1193) :=
  escSeedLeaf s180_10094 1193 ⟨180, 181, 278, 38, 242⟩ 39134 35585 4320 64 11434 ⟨(-2, -2), (-2, 2), (-236, -212), (19, 24)⟩ s180_10094_ok (by decide +kernel)

-- (51,-22), exch N=24725, m=14631
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1194 : covers (1 <<< 1194) :=
  exchSeedLeaf s180_10094 1194 ⟨180, 181, 324, 41, 297⟩ 49092 45183 4500 64 14631 s180_10094_ok (by decide +kernel)

-- (51,-24), exch N=25183, m=15089
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1195 : covers (1 <<< 1195) :=
  exchSeedLeaf s180_10094 1195 ⟨180, 181, 319, 48, 291⟩ 48013 43744 4500 64 15089 s180_10094_ok (by decide +kernel)

-- (53,68), esc N=37232, m=27138
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1196 : covers (1 <<< 1196) :=
  escSeedLeaf s180_10094 1196 ⟨180, 181, 451, 66, 85⟩ 10745 23038 4500 64 27138 ⟨(2, 2), (2, 2), (71, 62), (386, 354)⟩ s180_10094_ok (by decide +kernel)

-- (53,66), exch N=13083, m=2989
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1197 : covers (1 <<< 1197) :=
  exchSeedLeaf s180_10094 1197 ⟨180, 181, 171, 51, 78⟩ 9463 21396 4320 64 2989 s180_10094_ok (by decide +kernel)

-- (53,64), exch N=15775, m=5681
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1198 : covers (1 <<< 1198) :=
  exchSeedLeaf s180_10094 1198 ⟨180, 181, 217, 49, 126⟩ 18149 29722 9720 64 5681 s180_10094_ok (by decide +kernel)

-- (53,62), exch N=12773, m=2679
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1199 : covers (1 <<< 1199) :=
  exchSeedLeaf s180_10094 1199 ⟨180, 181, 162, 47, 73⟩ 8554 19767 4860 64 2679 s180_10094_ok (by decide +kernel)

-- (53,60), exch N=14017, m=3923
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1200 : covers (1 <<< 1200) :=
  exchSeedLeaf s180_10094 1200 ⟨180, 181, 178, 45, 91⟩ 11810 22663 4500 64 3923 s180_10094_ok (by decide +kernel)

-- (53,58), exch N=15161, m=5067
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1201 : covers (1 <<< 1201) :=
  exchSeedLeaf s180_10094 1201 ⟨180, 181, 198, 43, 113⟩ 15790 26283 4500 64 5067 s180_10094_ok (by decide +kernel)

-- (53,56), esc N=27456, m=17362
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1202 : covers (1 <<< 1202) :=
  escSeedLeaf s180_10094 1202 ⟨180, 180, 195, 88, 98⟩ 13022 23155 6480 64 17362 ⟨(-2, 2), (2, -2), (-49, 85), (-69, -60)⟩ s180_10094_ok (by decide +kernel)

-- (53,54), exch N=13289, m=3195
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1203 : covers (1 <<< 1203) :=
  exchSeedLeaf s180_10094 1203 ⟨180, 181, 164, 39, 83⟩ 10356 20129 4500 64 3195 s180_10094_ok (by decide +kernel)

-- (53,52), exch N=19821, m=9727
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1204 : covers (1 <<< 1204) :=
  exchSeedLeaf s180_10094 1204 ⟨180, 181, 149, 41, 70⟩ 8005 17418 4680 64 9727 s180_10094_ok (by decide +kernel)

-- (53,50), exch N=27889, m=17795
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1205 : covers (1 <<< 1205) :=
  exchSeedLeaf s180_10094 1205 ⟨180, 181, 180, 81, 103⟩ 14018 23071 8100 64 17795 s180_10094_ok (by decide +kernel)

-- (53,48), exch N=19177, m=9083
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1206 : covers (1 <<< 1206) :=
  exchSeedLeaf s180_10094 1206 ⟨180, 181, 136, 41, 61⟩ 6376 15069 4500 64 9083 s180_10094_ok (by decide +kernel)

-- (53,46), exch N=12137, m=2043
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1207 : covers (1 <<< 1207) :=
  exchSeedLeaf s180_10094 1207 ⟨180, 181, 133, 38, 60⟩ 6192 14525 4320 64 2043 s180_10094_ok (by decide +kernel)

-- (53,44), exch N=13431, m=3337
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1208 : covers (1 <<< 1208) :=
  exchSeedLeaf s180_10094 1208 ⟨180, 181, 139, 48, 68⟩ 7650 15623 4680 64 3337 s180_10094_ok (by decide +kernel)

-- (53,42), exch N=12551, m=2457
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1209 : covers (1 <<< 1209) :=
  exchSeedLeaf s180_10094 1209 ⟨180, 181, 132, 41, 63⟩ 6738 14351 4500 64 2457 s180_10094_ok (by decide +kernel)

-- (53,40), exch N=12053, m=1959
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1210 : covers (1 <<< 1210) :=
  exchSeedLeaf s180_10094 1210 ⟨180, 181, 128, 38, 61⟩ 6373 13626 4500 64 1959 s180_10094_ok (by decide +kernel)

-- (53,38), exch N=11899, m=1805
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1211 : covers (1 <<< 1211) :=
  exchSeedLeaf s180_10094 1211 ⟨180, 181, 122, 38, 57⟩ 5649 12542 4500 64 1805 s180_10094_ok (by decide +kernel)

-- (53,36), exch N=25225, m=15131
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1212 : covers (1 <<< 1212) :=
  exchSeedLeaf s180_10094 1212 ⟨180, 180, 228, 69, 165⟩ 25063 31596 7740 64 15131 s180_10094_ok (by decide +kernel)

-- (53,34), exch N=12217, m=2123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1213 : covers (1 <<< 1213) :=
  exchSeedLeaf s180_10094 1213 ⟨180, 181, 122, 38, 61⟩ 6373 12546 4500 64 2123 s180_10094_ok (by decide +kernel)

-- (53,32), exch N=18285, m=8191
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1214 : covers (1 <<< 1214) :=
  exchSeedLeaf s180_10094 1214 ⟨180, 181, 263, 41, 204⟩ 32259 38072 11880 64 8191 s180_10094_ok (by decide +kernel)

-- (53,30), exch N=16705, m=6611
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1215 : covers (1 <<< 1215) :=
  exchSeedLeaf s180_10094 1215 ⟨180, 181, 205, 38, 148⟩ 22120 27573 4680 64 6611 s180_10094_ok (by decide +kernel)

-- (53,28), exch N=29317, m=19223
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1216 : covers (1 <<< 1216) :=
  exchSeedLeaf s180_10094 1216 ⟨180, 181, 460, 38, 393⟩ 66465 71558 4860 64 19223 s180_10094_ok (by decide +kernel)

-- (53,26), esc N=15288, m=5194
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1217 : covers (1 <<< 1217) :=
  escSeedLeaf s180_10094 1217 ⟨180, 181, 169, 38, 116⟩ 16328 21061 3960 64 5194 ⟨(-2, -2), (-2, 2), (-116, -92), (9, 22)⟩ s180_10094_ok (by decide +kernel)

-- (53,24), exch N=15925, m=5831
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1218 : covers (1 <<< 1218) :=
  exchSeedLeaf s180_10094 1218 ⟨180, 181, 161, 38, 110⟩ 15242 19615 4680 64 5831 s180_10094_ok (by decide +kernel)

-- (53,22), exch N=15741, m=5647
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1219 : covers (1 <<< 1219) :=
  exchSeedLeaf s180_10094 1219 ⟨180, 181, 180, 38, 131⟩ 19043 23056 4500 64 5647 s180_10094_ok (by decide +kernel)

-- (53,20), exch N=14221, m=4127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1220 : covers (1 <<< 1220) :=
  exchSeedLeaf s180_10094 1220 ⟨180, 181, 141, 41, 94⟩ 12349 16002 4320 64 4127 s180_10094_ok (by decide +kernel)

-- (53,18), esc N=21008, m=10914
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1221 : covers (1 <<< 1221) :=
  escSeedLeaf s180_10094 1221 ⟨180, 181, 279, 38, 228⟩ 36600 39893 3960 64 10914 ⟨(-2, -2), (-2, 2), (-226, -202), (32, 39)⟩ s180_10094_ok (by decide +kernel)

-- (53,16), exch N=22859, m=12765
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1222 : covers (1 <<< 1222) :=
  exchSeedLeaf s180_10094 1222 ⟨180, 181, 320, 38, 265⟩ 43297 46230 4860 64 12765 s180_10094_ok (by decide +kernel)

-- (53,14), esc N=23296, m=13202
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1223 : covers (1 <<< 1223) :=
  escSeedLeaf s180_10094 1223 ⟨180, 181, 330, 38, 277⟩ 45469 48042 4860 64 13202 ⟨(-2, -2), (2, -2), (-270, -246), (44, -10)⟩ s180_10094_ok (by decide +kernel)

-- (53,12), exch N=50627, m=40533
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1224 : covers (1 <<< 1224) :=
  exchSeedLeaf s180_10094 1224 ⟨180, 181, 201, 76, 148⟩ 22158 24371 5040 64 40533 s180_10094_ok (by decide +kernel)

-- (53,10), esc N=15080, m=4986
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1225 : covers (1 <<< 1225) :=
  escSeedLeaf s180_10094 1225 ⟨180, 181, 145, 38, 108⟩ 14880 16733 3240 64 4986 ⟨(-2, -2), (-2, -2), (-112, -88), (-1, -20)⟩ s180_10094_ok (by decide +kernel)

-- (53,8), exch N=12025, m=1931
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1226 : covers (1 <<< 1226) :=
  exchSeedLeaf s180_10094 1226 ⟨180, 181, 88, 38, 53⟩ 4925 6418 4140 64 1931 s180_10094_ok (by decide +kernel)

-- (53,6), exch N=13223, m=3129
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1227 : covers (1 <<< 1227) :=
  exchSeedLeaf s180_10094 1227 ⟨180, 181, 94, 48, 61⟩ 6383 7516 4140 64 3129 s180_10094_ok (by decide +kernel)

-- (53,4), exch N=11697, m=1603
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1228 : covers (1 <<< 1228) :=
  exchSeedLeaf s180_10094 1228 ⟨180, 181, 80, 38, 49⟩ 4201 4974 4140 64 1603 s180_10094_ok (by decide +kernel)

-- (53,2), exch N=11685, m=1591
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1229 : covers (1 <<< 1229) :=
  exchSeedLeaf s180_10094 1229 ⟨180, 180, 78, 55, 49⟩ 4169 4582 4140 64 1591 s180_10094_ok (by decide +kernel)

-- (53,0), exch N=11691, m=1597
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1230 : covers (1 <<< 1230) :=
  exchSeedLeaf s180_10094 1230 ⟨180, 180, 79, 55, 51⟩ 4529 4582 4500 64 1597 s180_10094_ok (by decide +kernel)

-- (53,-2), exch N=11657, m=1563
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1231 : covers (1 <<< 1231) :=
  exchSeedLeaf s180_10094 1231 ⟨180, 180, 80, 54, 52⟩ 4708 4401 4680 64 1563 s180_10094_ok (by decide +kernel)

-- (53,-4), esc N=31096, m=21002
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1232 : covers (1 <<< 1232) :=
  escSeedLeaf s180_10094 1232 ⟨180, 181, 271, 68, 234⟩ 37716 37049 4680 64 21002 ⟨(-2, -2), (-2, -2), (-220, -204), (47, -47)⟩ s180_10094_ok (by decide +kernel)

-- (53,-6), esc N=23504, m=13410
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1233 : covers (1 <<< 1233) :=
  escSeedLeaf s180_10094 1233 ⟨180, 181, 309, 38, 273⟩ 44745 43718 4140 64 13410 ⟨(-2, -2), (-2, -2), (-274, -250), (71, -25)⟩ s180_10094_ok (by decide +kernel)

-- (53,-8), esc (unseeded) N=70616, m=70616
set_option maxRecDepth 120000 in
set_option maxHeartbeats 80000000 in
lemma c1234 : covers (1 <<< 1234) :=
  escZeroLeaf 1234 ⟨651, 650, 793, 557, 755⟩ 11718 16 70616 ⟨(2, -2), (2, -2), (-31, -32), (729, -734)⟩ (by decide +kernel)

-- (53,-10), exch N=13951, m=3857
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1235 : covers (1 <<< 1235) :=
  exchSeedLeaf s180_10094 1235 ⟨180, 181, 107, 48, 77⟩ 9279 7532 4500 64 3857 s180_10094_ok (by decide +kernel)

-- (53,-12), esc N=16640, m=6546
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1236 : covers (1 <<< 1236) :=
  escSeedLeaf s180_10094 1236 ⟨180, 181, 182, 38, 144⟩ 21396 19289 3960 64 6546 ⟨(-2, -2), (-2, 2), (-142, -118), (40, 28)⟩ s180_10094_ok (by decide +kernel)

-- (53,-14), esc N=21112, m=11018
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1237 : covers (1 <<< 1237) :=
  escSeedLeaf s180_10094 1237 ⟨180, 181, 255, 38, 228⟩ 36600 34133 3960 64 11018 ⟨(-2, -2), (-2, -2), (-228, -204), (69, -35)⟩ s180_10094_ok (by decide +kernel)

-- (53,-16), exch N=16093, m=5999
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1238 : covers (1 <<< 1238) :=
  exchSeedLeaf s180_10094 1238 ⟨180, 181, 158, 41, 131⟩ 19046 16219 4500 64 5999 s180_10094_ok (by decide +kernel)

-- (53,-18), exch N=30751, m=20657
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1239 : covers (1 <<< 1239) :=
  exchSeedLeaf s180_10094 1239 ⟨180, 181, 446, 41, 419⟩ 71174 67987 5220 64 20657 s180_10094_ok (by decide +kernel)

-- (53,-20), esc N=23400, m=13306
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1240 : covers (1 <<< 1240) :=
  escSeedLeaf s180_10094 1240 ⟨180, 181, 303, 38, 276⟩ 45288 41741 4680 64 13306 ⟨(-2, -2), (2, 2), (-272, -248), (85, -11)⟩ s180_10094_ok (by decide +kernel)

-- (53,-22), exch N=35761, m=25667
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
lemma c1241 : covers (1 <<< 1241) :=
  exchSeedLeaf s180_10094 1241 ⟨180, 181, 545, 38, 515⟩ 88547 84640 5220 64 25667 s180_10094_ok (by decide +kernel)

def targetMask : ℕ := 0x3ffffffffffffffffffffffffffffffffff0000000007fc000000000ff0000000001fc0000000003f00000000007c0000000000f00000000001c000000000030000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma table : covers targetMask := by
  have h := (join (join (join (join (join (join (join c690 c736) (join c737 (join c782 c783))) (join (join c784 (join c828 c829)) (join c830 (join c831 c874)))) (join (join (join c875 c876) (join c877 (join c878 c920))) (join (join c921 (join c922 c923)) (join c924 (join c925 c966))))) (join (join (join (join c967 c968) (join c969 (join c970 c971))) (join (join c972 (join c1012 c1013)) (join c1014 (join c1015 c1016)))) (join (join (join c1017 (join c1018 c1019)) (join c1058 (join c1059 c1060))) (join (join c1061 (join c1062 c1063)) (join c1064 (join c1065 c1066)))))) (join (join (join (join (join c1104 c1105) (join c1106 (join c1107 c1108))) (join (join c1109 (join c1110 c1111)) (join c1112 (join c1113 c1114)))) (join (join (join c1115 (join c1116 c1117)) (join c1118 (join c1119 c1120))) (join (join c1121 (join c1122 c1123)) (join c1124 (join c1125 c1126))))) (join (join (join (join c1127 c1128) (join c1129 (join c1130 c1131))) (join (join c1132 (join c1133 c1134)) (join c1135 (join c1136 c1137)))) (join (join (join c1138 (join c1139 c1140)) (join c1141 (join c1142 c1143))) (join (join c1144 (join c1145 c1146)) (join c1147 (join c1148 c1149))))))) (join (join (join (join (join (join c1150 c1151) (join c1152 (join c1153 c1154))) (join (join c1155 (join c1156 c1157)) (join c1158 (join c1159 c1160)))) (join (join (join c1161 (join c1162 c1163)) (join c1164 (join c1165 c1166))) (join (join c1167 (join c1168 c1169)) (join c1170 (join c1171 c1172))))) (join (join (join (join c1173 c1174) (join c1175 (join c1176 c1177))) (join (join c1178 (join c1179 c1180)) (join c1181 (join c1182 c1183)))) (join (join (join c1184 (join c1185 c1186)) (join c1187 (join c1188 c1189))) (join (join c1190 (join c1191 c1192)) (join c1193 (join c1194 c1195)))))) (join (join (join (join (join c1196 c1197) (join c1198 (join c1199 c1200))) (join (join c1201 (join c1202 c1203)) (join c1204 (join c1205 c1206)))) (join (join (join c1207 (join c1208 c1209)) (join c1210 (join c1211 c1212))) (join (join c1213 (join c1214 c1215)) (join c1216 (join c1217 c1218))))) (join (join (join (join c1219 c1220) (join c1221 (join c1222 c1223))) (join (join c1224 (join c1225 c1226)) (join c1227 (join c1228 c1229)))) (join (join (join c1230 (join c1231 c1232)) (join c1233 (join c1234 c1235))) (join (join c1236 (join c1237 c1238)) (join c1239 (join c1240 c1241))))))))
  have heq : ((((((((1 <<< 690) ||| (1 <<< 736)) ||| ((1 <<< 737) ||| ((1 <<< 782) ||| (1 <<< 783)))) ||| (((1 <<< 784) ||| ((1 <<< 828) ||| (1 <<< 829))) ||| ((1 <<< 830) ||| ((1 <<< 831) ||| (1 <<< 874))))) ||| ((((1 <<< 875) ||| (1 <<< 876)) ||| ((1 <<< 877) ||| ((1 <<< 878) ||| (1 <<< 920)))) ||| (((1 <<< 921) ||| ((1 <<< 922) ||| (1 <<< 923))) ||| ((1 <<< 924) ||| ((1 <<< 925) ||| (1 <<< 966)))))) ||| (((((1 <<< 967) ||| (1 <<< 968)) ||| ((1 <<< 969) ||| ((1 <<< 970) ||| (1 <<< 971)))) ||| (((1 <<< 972) ||| ((1 <<< 1012) ||| (1 <<< 1013))) ||| ((1 <<< 1014) ||| ((1 <<< 1015) ||| (1 <<< 1016))))) ||| ((((1 <<< 1017) ||| ((1 <<< 1018) ||| (1 <<< 1019))) ||| ((1 <<< 1058) ||| ((1 <<< 1059) ||| (1 <<< 1060)))) ||| (((1 <<< 1061) ||| ((1 <<< 1062) ||| (1 <<< 1063))) ||| ((1 <<< 1064) ||| ((1 <<< 1065) ||| (1 <<< 1066))))))) ||| ((((((1 <<< 1104) ||| (1 <<< 1105)) ||| ((1 <<< 1106) ||| ((1 <<< 1107) ||| (1 <<< 1108)))) ||| (((1 <<< 1109) ||| ((1 <<< 1110) ||| (1 <<< 1111))) ||| ((1 <<< 1112) ||| ((1 <<< 1113) ||| (1 <<< 1114))))) ||| ((((1 <<< 1115) ||| ((1 <<< 1116) ||| (1 <<< 1117))) ||| ((1 <<< 1118) ||| ((1 <<< 1119) ||| (1 <<< 1120)))) ||| (((1 <<< 1121) ||| ((1 <<< 1122) ||| (1 <<< 1123))) ||| ((1 <<< 1124) ||| ((1 <<< 1125) ||| (1 <<< 1126)))))) ||| (((((1 <<< 1127) ||| (1 <<< 1128)) ||| ((1 <<< 1129) ||| ((1 <<< 1130) ||| (1 <<< 1131)))) ||| (((1 <<< 1132) ||| ((1 <<< 1133) ||| (1 <<< 1134))) ||| ((1 <<< 1135) ||| ((1 <<< 1136) ||| (1 <<< 1137))))) ||| ((((1 <<< 1138) ||| ((1 <<< 1139) ||| (1 <<< 1140))) ||| ((1 <<< 1141) ||| ((1 <<< 1142) ||| (1 <<< 1143)))) ||| (((1 <<< 1144) ||| ((1 <<< 1145) ||| (1 <<< 1146))) ||| ((1 <<< 1147) ||| ((1 <<< 1148) ||| (1 <<< 1149)))))))) ||| (((((((1 <<< 1150) ||| (1 <<< 1151)) ||| ((1 <<< 1152) ||| ((1 <<< 1153) ||| (1 <<< 1154)))) ||| (((1 <<< 1155) ||| ((1 <<< 1156) ||| (1 <<< 1157))) ||| ((1 <<< 1158) ||| ((1 <<< 1159) ||| (1 <<< 1160))))) ||| ((((1 <<< 1161) ||| ((1 <<< 1162) ||| (1 <<< 1163))) ||| ((1 <<< 1164) ||| ((1 <<< 1165) ||| (1 <<< 1166)))) ||| (((1 <<< 1167) ||| ((1 <<< 1168) ||| (1 <<< 1169))) ||| ((1 <<< 1170) ||| ((1 <<< 1171) ||| (1 <<< 1172)))))) ||| (((((1 <<< 1173) ||| (1 <<< 1174)) ||| ((1 <<< 1175) ||| ((1 <<< 1176) ||| (1 <<< 1177)))) ||| (((1 <<< 1178) ||| ((1 <<< 1179) ||| (1 <<< 1180))) ||| ((1 <<< 1181) ||| ((1 <<< 1182) ||| (1 <<< 1183))))) ||| ((((1 <<< 1184) ||| ((1 <<< 1185) ||| (1 <<< 1186))) ||| ((1 <<< 1187) ||| ((1 <<< 1188) ||| (1 <<< 1189)))) ||| (((1 <<< 1190) ||| ((1 <<< 1191) ||| (1 <<< 1192))) ||| ((1 <<< 1193) ||| ((1 <<< 1194) ||| (1 <<< 1195))))))) ||| ((((((1 <<< 1196) ||| (1 <<< 1197)) ||| ((1 <<< 1198) ||| ((1 <<< 1199) ||| (1 <<< 1200)))) ||| (((1 <<< 1201) ||| ((1 <<< 1202) ||| (1 <<< 1203))) ||| ((1 <<< 1204) ||| ((1 <<< 1205) ||| (1 <<< 1206))))) ||| ((((1 <<< 1207) ||| ((1 <<< 1208) ||| (1 <<< 1209))) ||| ((1 <<< 1210) ||| ((1 <<< 1211) ||| (1 <<< 1212)))) ||| (((1 <<< 1213) ||| ((1 <<< 1214) ||| (1 <<< 1215))) ||| ((1 <<< 1216) ||| ((1 <<< 1217) ||| (1 <<< 1218)))))) ||| (((((1 <<< 1219) ||| (1 <<< 1220)) ||| ((1 <<< 1221) ||| ((1 <<< 1222) ||| (1 <<< 1223)))) ||| (((1 <<< 1224) ||| ((1 <<< 1225) ||| (1 <<< 1226))) ||| ((1 <<< 1227) ||| ((1 <<< 1228) ||| (1 <<< 1229))))) ||| ((((1 <<< 1230) ||| ((1 <<< 1231) ||| (1 <<< 1232))) ||| ((1 <<< 1233) ||| ((1 <<< 1234) ||| (1 <<< 1235)))) ||| (((1 <<< 1236) ||| ((1 <<< 1237) ||| (1 <<< 1238))) ||| ((1 <<< 1239) ||| ((1 <<< 1240) ||| (1 <<< 1241))))))))) = targetMask := by decide +kernel
  rwa [heq] at h


lemma mask_complete : ∀ a < 27, ∀ b < 46,
    let x : ℤ := (2 * a + 1 : ℕ)
    let y : ℤ := x - ((2 * b : ℕ) - 15)
    (49 ≤ x ∨ y < -44 ∨ 44 < y) → ¬ noninterBBox x y →
    targetMask.testBit (46 * a + b) = true := by
  decide +kernel

lemma deliver : OMA.R_mo_404618_R2_H2_R1.H1 := by
  intro x y hx hx54 hreg hlo hhi ho he T hT hnomid
  exfalso
  by_cases hni : noninterBBox x y
  · exact false_of_noninter ho he hT hni
  · have ⟨kx, hkx⟩ := ho
    have ⟨ky, hky⟩ := he
    let a : ℕ := x.toNat / 2
    let b : ℕ := (x - y + 15).toNat / 2
    have ha : a < 27 := by unfold a; omega
    have hb : b < 46 := by unfold b; omega
    have hxy : point (46 * a + b) = (x, y) := by
      unfold point a b
      have hdiv : (46 * (x.toNat / 2) + (x - y + 15).toNat / 2) / 46 = x.toNat / 2 := by omega
      have hmod : (46 * (x.toNat / 2) + (x - y + 15).toNat / 2) % 46 = (x - y + 15).toNat / 2 := by omega
      rw [hdiv, hmod]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hbit : targetMask.testBit (46 * a + b) = true := by
      have hm := mask_complete a ha b hb
      dsimp only at hm
      have hx' : ((2 * a + 1 : ℕ) : ℤ) = x := by unfold a; omega
      have hy' : x - ((2 * b : ℕ) - 15) = y := by unfold b; omega
      rw [hx', hy'] at hm
      exact hm hreg hni
    have hsol := table (46 * a + b) hbit
    rw [hxy] at hsol
    exact false_of_solved ho he hT hnomid hsol

end MO404618_R2H2R1H1

theorem OMA.solution : OMA.R_mo_404618_R2_H2_R1.H1 :=
  MO404618_R2H2R1H1.deliver
