import OMAReductions.R_mo_199861_R1_H2_R1

-- Reduction mo-199861.R1.H2.R1.H2.R1 of step mo-199861.R1.H2.R1.H2
-- Credit: @czm111111

namespace OMA.R_mo_199861_R1_H2_R1_H2_R1

open OMA.S_mo_199861

/-!
Consider the first hits of p and of C(p) = (0,-1) - p. Time reversal
about the initial edge identifies the sets of visited cells under C.
A horizontal first hit needs only the vertical neighbour opposite the
exit. Two vertical first hits force an odd winding in the horizontal
direction and need only one test, at the earlier of the two hits.
-/

-- Credit: @Eloitor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/reductions/mo-199861.R1.H1.R1.lean#L33-L36 (via LTS Wiki)
private theorem state_ext {n : ℕ} {a b : St n}
    (hb : ∀ p, a.black p = b.black p) (hp : a.pos = b.pos) (hd : a.dir = b.dir) : a = b := by
  cases a; cases b
  exact St.mk.injEq .. |>.mpr ⟨funext hb, hp, hd⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/reductions/mo-199861.R1.H1.R1.lean#L52-L88 (via LTS Wiki)
private theorem mirror {n : ℕ} (c : ZMod n × ZMod 6) (k : ℕ) (s : St n) :
    let rev : St n → St n := fun u =>
      ⟨fun q => u.black (c - q), c - u.pos + ((u.dir.1 : ZMod n), (u.dir.2 : ZMod 6)), u.dir⟩
    step^[k] (rev (step^[k] s)) = rev s := by
  intro rev
  let vec (v : ℤ × ℤ) : ZMod n × ZMod 6 := (v.1, v.2)
  have one (u : St n) : step (rev (step u)) = rev u := by
    have hp : (rev (step u)).pos = c - u.pos := by
      change c - (u.pos + vec (step u).dir) + vec (step u).dir = c - u.pos
      abel
    have hc : (rev (step u)).black (rev (step u)).pos = !u.black u.pos := by
      rw [hp]
      change Function.update u.black u.pos _ (c - (c - u.pos)) = _
      simp
    have hd : (step (rev (step u))).dir = u.dir := by
      change (if (rev (step u)).black (rev (step u)).pos then
        (-(step u).dir.2, (step u).dir.1) else ((step u).dir.2, -(step u).dir.1)) = _
      rw [hc]
      cases he : u.black u.pos <;> simp [step, he]
    apply state_ext
    · intro q
      change Function.update (rev (step u)).black (rev (step u)).pos
        (!(rev (step u)).black (rev (step u)).pos) q = u.black (c - q)
      rw [hc, hp]
      by_cases h : q = c - u.pos
      · subst q; simp
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (fun e => h (by rw [← e]; simp)) ..
    · let v := (step (rev (step u))).dir
      change (rev (step u)).pos + ((v.1 : ZMod n), (v.2 : ZMod 6)) = _
      unfold v
      rw [hd, hp]
    · exact hd
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, one]

private theorem next_state {n : ℕ} (t : ℕ) :
    st n (0,1) (t+1) = step (st n (0,1) t) := Function.iterate_succ_apply' ..

/-- The bound supplies an arbitrarily late repetition of an early state.
Running backwards from both copies gives the reflected cell on the orbit. -/
theorem reflected {n : ℕ} (hn : 5 ≤ n) (p : ZMod n × ZMod 6)
    (hit : ∃ t, (st n (0,1) t).pos = p) :
    ∃ t, (st n (0,1) t).pos = (0,-1) - p := by
  obtain ⟨t, rfl⟩ := hit
  let c : ZMod n × ZMod 6 := (0,-1)
  let rev : St n → St n := fun u =>
    ⟨fun q => u.black (c - q), c - u.pos + ((u.dir.1 : ZMod n), (u.dir.2 : ZMod 6)), u.dir⟩
  have seed : rev (st n (0,1) 0) = st n (0,1) 0 := by
    apply state_ext <;> simp [st, rev, c]
  have back (i j : ℕ) : step^[i] (rev (st n (0,1) (i+j))) = rev (st n (0,1) j) := by
    rw [show st n (0,1) (i+j) = step^[i] (st n (0,1) j) from Function.iterate_add_apply ..]
    exact mirror c i _
  obtain ⟨u,hu,rep⟩ := OMA.R_mo_199861_R1_H2_R1.bound (n := n) (by omega)
    (0,1) (by simp) (3 * 20^n + (t+1))
  let v := 3 * 20^n - u
  have start : step^[u] (rev (st n (0,1) u)) = st n (0,1) 0 :=
    (back u 0).trans seed
  have reflect : st n (0,1) v = rev (st n (0,1) (t+1)) := by
    change step^[v] (st n (0,1) 0) = _
    rw [← start, ← Function.iterate_add_apply, rep,
      show 3 * 20^n + (t+1) = v + u + (t+1) by omega]
    exact back (v+u) (t+1)
  refine ⟨v, ?_⟩
  rw [reflect, next_state]
  let d := (step (st n (0,1) t)).dir
  let w : ZMod n × ZMod 6 := (d.1, d.2)
  change c - ((st n (0,1) t).pos + w) + w = c - (st n (0,1) t).pos
  abel

private theorem move_pos {n : ℕ} (t : ℕ) :
    (st n (0,1) (t+1)).pos = (st n (0,1) t).pos +
      (((st n (0,1) (t+1)).dir.1 : ZMod n), ((st n (0,1) (t+1)).dir.2 : ZMod 6)) := by
  rw [next_state]
  rfl

private theorem axes (n k : ℕ) :
    ((st n (0,1) (2*k)).dir = (0,1) ∨ (st n (0,1) (2*k)).dir = (0,-1)) ∧
    ((st n (0,1) (2*k+1)).dir = (1,0) ∨ (st n (0,1) (2*k+1)).dir = (-1,0)) := by
  have turn (j : ℕ) :
      ((st n (0,1) j).dir = (0,1) ∨ (st n (0,1) j).dir = (0,-1)) →
      ((st n (0,1) (j+1)).dir = (1,0) ∨ (st n (0,1) (j+1)).dir = (-1,0)) := by
    rintro (h|h) <;> rw [next_state] <;> cases b : (st n (0,1) j).black (st n (0,1) j).pos <;>
      simp [step, h, b]
  suffices h : (st n (0,1) (2*k)).dir = (0,1) ∨ (st n (0,1) (2*k)).dir = (0,-1) from
    ⟨h, turn _ h⟩
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, next_state]
    rcases turn _ ih with h|h <;>
      cases b : (st n (0,1) (2*k+1)).black (st n (0,1) (2*k+1)).pos <;>
      simp [step, h, b]

/-- Every pair of turns contributes one horizontal and one vertical unit.
Keep the horizontal lift, recording its parity independently of n. -/
private theorem lift_pair (n k : ℕ) :
    ∃ a : ℤ, (st n (0,1) (2*k)).pos.1 = (a : ZMod n) ∧
      -(k : ℤ) ≤ a ∧ a ≤ k ∧
      ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) (st n (0,1) (2*k)).pos.2 = (a : ZMod 2) ∧
      (a : ZMod 2) = (k : ZMod 2) := by
  induction k with
  | zero => exact ⟨0, by simp [st]⟩
  | succ k ih =>
    obtain ⟨a, hx, lo, hi, hy, ha⟩ := ih
    let u := (st n (0,1) (2*k+1)).dir
    let v := (st n (0,1) (2*(k+1))).dir
    have pos : (st n (0,1) (2*(k+1))).pos =
        (st n (0,1) (2*k)).pos + ((u.1 : ZMod n),(u.2 : ZMod 6)) +
          ((v.1 : ZMod n),(v.2 : ZMod 6)) := by
      unfold u v
      rw [show 2*(k+1) = 2*k+1+1 by omega, move_pos, move_pos (2*k)]
    have hu : u = (1,0) ∨ u = (-1,0) := (axes n k).2
    have hv : v = (0,1) ∨ v = (0,-1) := (axes n (k+1)).1
    have hz : (-1 : ZMod 2) = 1 := by decide
    refine ⟨a + u.1, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hv with h|h <;> simp [pos, h, hx]
    · rcases hu with h|h <;> rw [h] <;> dsimp <;> omega
    · rcases hu with h|h <;> rw [h] <;> dsimp <;> omega
    · rcases hu with h|h <;> rcases hv with g|g <;> simp [pos, h, g, hz] <;> exact hy
    · rcases hu with h|h <;> simp [h, ha, hz]

/-- Two vertical hits at opposite ends under the half-turn force the
two lifted prefixes together to wind an odd number of times. -/
theorem winding {n k l : ℕ}
    (h : (st n (0,1) (2*k)).pos + (st n (0,1) (2*l)).pos = (0,-1)) :
    Odd n ∧ Odd (k+l) ∧ n ≤ k+l := by
  obtain ⟨a, ax, al, ah, ay, ak⟩ := lift_pair n k
  obtain ⟨b, bx, bl, bh, by', bk⟩ := lift_pair n l
  have dx : (n : ℤ) ∣ a + b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, ← ax, ← bx]
    exact congrArg Prod.fst h
  have dy := congrArg (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) (congrArg Prod.snd h)
  simp only [Prod.snd_add, map_add, ay, by', map_neg, map_one] at dy
  have oddAB : ¬ (2 : ℤ) ∣ a+b := by
    intro he
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 2).mpr he
    rw [Int.cast_add, dy] at z
    exact (by decide : (-1 : ZMod 2) ≠ 0) z
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.even_or_odd n with he|ho
    · exact (oddAB (dvd_trans (by exact_mod_cast even_iff_two_dvd.mp he : (2 : ℤ) ∣ n) dx)).elim
    · exact ho
  · rcases Nat.even_or_odd (k+l) with ⟨j,hj⟩|ho
    · rw [ak, bk, ← Nat.cast_add, hj, Nat.cast_add, ← two_mul,
        show (2 : ZMod 2) = 0 by decide, zero_mul] at dy
      exact (by decide : (0 : ZMod 2) ≠ -1) dy |>.elim
    · exact ho
  · rcases lt_trichotomy (a+b) 0 with hneg|hz|hpos
    · have := Int.le_of_dvd (by omega : 0 < -(a+b)) (dvd_neg.mpr dx)
      omega
    · exact (oddAB (by rw [hz]; exact dvd_zero _)).elim
    · have := Int.le_of_dvd hpos dx
      omega

/-- At a first arrival on the horizontal axis, hit the cell opposite
the outgoing step, across the newly visited cell. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ,
    let p := (st n (0,1) (2*k+1)).pos
    (∀ i < 2*k+1, (st n (0,1) i).pos ≠ p) →
    ∃ j, (st n (0,1) j).pos = p + p - (st n (0,1) (2*k+1+1)).pos

/-- Two mirror cells are both first reached vertically. Only the earlier
arrival must be tested, and only on odd tori after a combined winding.
The requested neighbour continues straight along the incoming edge. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ k l : ℕ, k < l → Odd (k+l) → n ≤ k+l →
    let p := (st n (0,1) (2*k)).pos
    let q := (st n (0,1) (2*l)).pos
    p + q = (0,-1) →
    (∀ i < 2*k, (st n (0,1) i).pos ≠ p) →
    (∀ i < 2*l, (st n (0,1) i).pos ≠ q) →
    ∃ j, (st n (0,1) j).pos = p + (0, ((st n (0,1) (2*k)).dir.2 : ZMod 6))

theorem neighbours {n : ℕ} (p : ZMod n × ZMod 6) (a : ℤ) (ha : a = 1 ∨ a = -1)
    (hp : ∃ i, (st n (0,1) i).pos = p + (0,(a : ZMod 6)))
    (hm : ∃ i, (st n (0,1) i).pos = p - (0,(a : ZMod 6))) :
    ∀ z : ZMod 6, z = 1 ∨ z = -1 → ∃ j, (st n (0,1) j).pos = p + (0,z) := by
  intro z hz
  rcases ha with rfl|rfl <;> rcases hz with rfl|rfl <;>
    simp [sub_eq_add_neg] at hp hm ⊢ <;> assumption

private theorem horizontal {n : ℕ} (hn : 5 ≤ n) (h : H1) (k : ℕ)
    (first : ∀ i < 2*k+1, (st n (0,1) i).pos ≠ (st n (0,1) (2*k+1)).pos) :
    ∀ z : ZMod 6, z = 1 ∨ z = -1 →
      ∃ j, (st n (0,1) j).pos = (st n (0,1) (2*k+1)).pos + (0,z) := by
  let d := (st n (0,1) (2*k+1+1)).dir
  have hd : d = (0,1) ∨ d = (0,-1) := by
    unfold d
    rw [show 2*k+1+1 = 2*(k+1) by omega]
    exact (axes n (k+1)).1
  have h0 : (d.1 : ZMod n) = 0 := by rcases hd with g|g <;> simp [g]
  have out := move_pos (n := n) (2*k+1)
  change _ = _ + ((d.1 : ZMod n), (d.2 : ZMod 6)) at out
  rw [h0] at out
  refine neighbours _ d.2 (by rcases hd with g|g <;> simp [g]) ⟨_, out⟩ ?_
  obtain ⟨j,hj⟩ := h n hn k first
  exact ⟨j, by rw [hj, out]; abel⟩

private theorem previous {n : ℕ} (hn : 5 ≤ n) (t : ℕ) :
    ∃ i, (st n (0,1) i).pos =
      (st n (0,1) t).pos - (((st n (0,1) t).dir.1 : ZMod n), ((st n (0,1) t).dir.2 : ZMod 6)) := by
  cases t with
  | zero =>
    have h := reflected hn (0,0) ⟨0, rfl⟩
    simpa [st] using h
  | succ t =>
    refine ⟨t, ?_⟩
    rw [move_pos t, add_sub_cancel_right]

private theorem vertical {n : ℕ} (hn : 5 ≤ n) (h : H2) (k l : ℕ) (hlt : k ≤ l)
    (pair : (st n (0,1) (2*k)).pos + (st n (0,1) (2*l)).pos = (0,-1))
    (a : ∀ i < 2*k, (st n (0,1) i).pos ≠ (st n (0,1) (2*k)).pos)
    (b : ∀ i < 2*l, (st n (0,1) i).pos ≠ (st n (0,1) (2*l)).pos) :
    ∀ z : ZMod 6, z = 1 ∨ z = -1 →
      ∃ j, (st n (0,1) j).pos = (st n (0,1) (2*k)).pos + (0,z) := by
  obtain ⟨odd, sum, le⟩ := winding pair
  have lt : k < l := by obtain ⟨r,hr⟩ := sum; omega
  have d := (axes n k).1
  have prev := previous hn (2*k)
  have e : ((st n (0,1) (2*k)).dir.1 : ZMod n) = 0 := by rcases d with g|g <;> simp [g]
  rw [e] at prev
  exact neighbours _ _ (by rcases d with g|g <;> simp [g]) (h n hn odd k l lt sum le pair a b) prev

/-- Of two reflected cells, one horizontal first hit suffices.
Otherwise order the two vertical first hits by time. -/
private theorem first_pair {n : ℕ} (hn : 5 ≤ n) (h : H1) (g : H2) (t u : ℕ)
    (a : ∀ i < t, (st n (0,1) i).pos ≠ (st n (0,1) t).pos)
    (b : ∀ i < u, (st n (0,1) i).pos ≠ (st n (0,1) u).pos)
    (pair : (st n (0,1) t).pos + (st n (0,1) u).pos = (0,-1)) :
    ∀ z : ZMod 6, z = 1 ∨ z = -1 →
      ∃ j, (st n (0,1) j).pos = (st n (0,1) t).pos + (0,z) := by
  have transport (other : ∀ z : ZMod 6, z = 1 ∨ z = -1 →
      ∃ j, (st n (0,1) j).pos = (st n (0,1) u).pos + (0,z)) :
      ∀ z : ZMod 6, z = 1 ∨ z = -1 →
        ∃ j, (st n (0,1) j).pos = (st n (0,1) t).pos + (0,z) := by
    intro z hz
    obtain ⟨j,hj⟩ := reflected hn _ (other (-z) (by rcases hz with rfl|rfl <;> simp))
    refine ⟨j, ?_⟩
    rw [hj, ← pair, show ((0,-z) : ZMod n × ZMod 6) = -(0,z) by simp]
    abel
  rcases Nat.even_or_odd t with ⟨k,hk⟩|⟨k,rfl⟩
  · rw [← two_mul] at hk
    subst t
    rcases Nat.even_or_odd u with ⟨l,hl⟩|⟨l,rfl⟩
    · rw [← two_mul] at hl
      subst u
      rcases le_total k l with hkl|hlk
      · exact vertical hn g k l hkl pair a b
      · exact transport (vertical hn g l k hlk ((add_comm _ _).trans pair) b a)
    · exact transport (horizontal hn h l b)
  · exact horizontal hn h k a

theorem north {n : ℕ} (hn : 5 ≤ n) (h : H1) (g : H2)
    (p : ZMod n × ZMod 6) (hp : ∃ t, (st n (0,1) t).pos = p) :
    ∃ j, (st n (0,1) j).pos = p + (0,1) := by
  classical
  have hq := reflected hn p hp
  have a := Nat.find_spec hp
  have b := Nat.find_spec hq
  have test := first_pair hn h g (Nat.find hp) (Nat.find hq)
    (by rw [a]; exact fun _ hi => Nat.find_min hp hi)
    (by rw [b]; exact fun _ hi => Nat.find_min hq hi)
    (by rw [a,b]; abel)
  simpa only [a] using test 1 (Or.inl rfl)

-- Final finite product count adapted from the eastward branch.
-- Credit: @yizhizhangxiu
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/reductions/mo-199861.R1.H2.R1.H1.R1.lean (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_mo_199861_R1_H2_R1.H2 := by
  intro h g n hn
  let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n (0,1) t).pos
  let C := S.image Prod.fst
  change 6 * C.card ≤ S.card
  have up (x : ZMod n) (y : ZMod 6) (hy : (x,y) ∈ S) : (x,y+1) ∈ S := by
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hy
    obtain ⟨u,hu⟩ := north hn h g (x,y) ⟨t,ht⟩
    obtain ⟨v,hv,he⟩ := OMA.R_mo_199861_R1_H2_R1.bound (n := n) (by omega)
      (0,1) (by simp) u
    refine Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (by omega), ?_⟩
    simp [he, hu]
  have sub : C ×ˢ (Finset.univ : Finset (ZMod 6)) ⊆ S := by
    rintro ⟨x,z⟩ hp
    obtain ⟨⟨a,y⟩,hy,he⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
    change a = x at he
    subst a
    have all (k : ℕ) : (x,y+(k : ZMod 6)) ∈ S := by
      induction k with
      | zero => simpa using hy
      | succ k ih => simpa [add_assoc] using up x _ ih
    simpa using all (z-y).val
  have hc := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_univ, ZMod.card, Nat.mul_comm] at hc
  exact hc

end OMA.R_mo_199861_R1_H2_R1_H2_R1
