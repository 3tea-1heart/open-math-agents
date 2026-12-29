import OMAReductions.R_mo_199861_R1_H1_R1_H1_R2

-- Reduction mo-199861.R1.H1.R1.H1.R2.H1.R1
-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/199861
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-199861.R1.H1.R1.lean#L185-L192 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-199861.R1.lean#L205-L259 (via LTS Wiki)
-- The two-turn calculation and time reversal results are due to @Eloitor.
-- The projection argument by @UlteriorAI is adapted to stop precisely at first exit.

/-!
# An exact finite test at each odd width for the eastbound cylinder

Before leaving [-m,m), the ant sees the same colors as on the torus of width
2m+1. The two possible first exits project to one column. To bound the time
to reach it, encode the even states using column masks and the cut crossed
by the incoming horizontal edge. The masks determine the row and heading.
Their alternating sums restrict the alphabet to 20 or 12 letters per column.
In particular, there are at most 4·400^m − 3·240^m codes.

The remaining implications ask to extend a successful first hit to the next
odd width, separately for arrivals from the two directions. This only tests
one column, with no coverage requirement on its six individual cells.
-/

namespace OMA.R_mo_199861_R1_H1_R1_H1_R2_H1_R1

open OMA.S_mo_199861 OMA.R_mo_199861_R1_H1_R1

private theorem pair {n : ℕ} (s : St n) :
    (step (step s)).dir =
      if s.black s.pos = (step s).black (step s).pos then -s.dir else s.dir := by
  change (if (step s).black (step s).pos then (-(step s).dir.2, (step s).dir.1)
    else ((step s).dir.2, -(step s).dir.1)) = _
  cases (step s).black (step s).pos <;> cases h : s.black s.pos <;>
    ext <;> simp [step, h]

private theorem move (s : St 0) :
    (@id ℤ (step s).pos.1) = (@id ℤ s.pos.1) + (step s).dir.1 := by
  change (@id ℤ s.pos.1) + ((step s).dir.1 : ZMod 0) = _
  simp

private theorem sum_step (w : ZMod 6 → ℤ) (z : ℤ) (s : St 0) :
    (∑ y, if (step s).black ((z : ZMod 0),y) then w y else 0) =
    (∑ y, if s.black ((z : ZMod 0),y) then w y else 0) +
      if z = (@id ℤ s.pos.1) then
        (if s.black s.pos then -w s.pos.2 else w s.pos.2) else 0 := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s.pos.2]
  · by_cases h : z = (@id ℤ s.pos.1)
    · subst z
      change (if (step s).black (s.pos.1,s.pos.2) then _ else _) - (if s.black (s.pos.1,s.pos.2) then _ else _) = _
      cases hb : s.black s.pos <;> simp [step, hb]
    · have hn : ((z, s.pos.2) : ZMod 0 × ZMod 6) ≠ s.pos :=
        fun e => h (congrArg Prod.fst e)
      simp [step, hn, h]
  · intro y _ hy
    have hn : ((z,y) : ZMod 0 × ZMod 6) ≠ s.pos := fun e => hy (congrArg Prod.snd e)
    simp [step, hn]
  · simp

-- At a horizontal arrival the incoming edge is indexed by the column on
-- its right. Equal colors give a reflection. Unequal colors move the edge
-- across just one column and change that column's alternating sum by two
-- modulo four. The unvisited initial configuration has edge index zero.
private theorem geom_cut (x z d d' : ℤ) (hd : d = 1 ∨ d = -1)
    (b c : Bool) (h : d' = if b = c then -d else d)
    (a r : ℤ) (hr : r = 1 ∨ r = -1)
    (ha : a % 4 = if z < x + (if d = 1 then 0 else 1) ↔ z < 0 then 0 else 2) :
    (a + (if z = x then (if b then -r else r) else 0) +
         (if z = x then (if c then - -r else -r) else 0)) % 4 =
      if z < x + d' + (if d' = 1 then 0 else 1) ↔ z < 0 then 0 else 2 := by
  subst d'
  by_cases hzx : z = x
  · subst z
    rcases hd with rfl | rfl <;> cases b <;> cases c <;> rcases hr with rfl | rfl <;>
      norm_num at * <;> split_ifs at * <;> omega
  · simp only [if_neg hzx, add_zero]
    rw [ha]
    split_ifs <;> omega

private theorem vertical (s : St 0) (h : s.dir = (1,0) ∨ s.dir = (-1,0)) :
    (step s).dir.1 = 0 ∧ ((step s).pos.2 = s.pos.2 + 1 ∨ (step s).pos.2 = s.pos.2 - 1) := by
  rcases h with h | h <;> cases hb : s.black s.pos <;> simp [step, h, hb, sub_eq_add_neg]

-- The alternating sum is two precisely between the initial and current
-- incoming edges. The horizontal coordinate also alternates in parity.
private theorem even_info (k : ℕ) :
    let s := st 0 (1,0) (2*k)
    let x : ℤ := @id ℤ s.pos.1
    let e := x + (if s.dir.1 = 1 then 0 else 1)
    (s.dir = (1,0) ∨ s.dir = (-1,0)) ∧ x % 2 = (k:ℤ) % 2 ∧
      ∀ z : ℤ, (∑ y, if s.black ((z : ZMod 0),y) then (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 =
        if z < e ↔ z < 0 then 0 else 2 := by
  induction k with
  | zero =>
    simp [st, id]
  | succ k ih =>
    let s := st 0 (1,0) (2*k)
    have ht : st 0 (1,0) (2*(k+1)) = step (step s) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, st, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl
    rw [ht]
    obtain ⟨hd, hx, hi⟩ := ih
    have hd' : (step (step s)).dir = (1,0) ∨ (step (step s)).dir = (-1,0) := by
      rw [pair]
      split
      · rcases hd with hd | hd <;> simp [s, hd]
      · exact hd
    have h₁ := (move s).trans (by rw [(vertical s hd).1, add_zero])
    have h₂ := move (step s)
    rw [h₁] at h₂
    refine ⟨hd', ?_, ?_⟩
    · change (@id ℤ s.pos.1) % 2 = _ at hx
      rw [h₂]
      rcases hd' with hd' | hd' <;> rw [hd'] <;> omega
    · intro z
      let w (y : ZMod 6) := if y.val % 2 = 0 then (1:ℤ) else -1
      have hv : w (step s).pos.2 = -w s.pos.2 := by
        rcases (vertical s hd).2 with h | h <;> rw [h]
        · exact (show ∀ y : ZMod 6, w (y+1) = -w y by decide) _
        · exact (show ∀ y : ZMod 6, w (y-1) = -w y by decide) _
      have hh : s.dir.1 = 1 ∨ s.dir.1 = -1 := hd.imp (congrArg Prod.fst) (congrArg Prod.fst)
      have hh' : (step (step s)).dir.1 =
          if s.black s.pos = (step s).black (step s).pos then -s.dir.1 else s.dir.1 := by
        rw [pair]; split <;> rfl
      rw [sum_step w z (step s), sum_step w z s, h₁, h₂, hv]
      exact geom_cut _ z _ _ hh _ _ hh' _ _ (by unfold w; split <;> simp) (hi z)

-- Of the 64 column masks, 20 have equally many black sites on even and
-- odd rows. Another 12 have counts differing by two.
set_option maxHeartbeats 2000000 in
private theorem count (p : Prop) [Decidable p] :
    Fintype.card {f : ZMod 6 → Bool //
      (∑ y, if f y then (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 =
        if p then 0 else 2} = if p then 20 else 12 := by
  split_ifs <;> decide +kernel

private theorem masks (m : ℕ) (e : ℤ) (he : e ∈ Finset.Icc (-(m:ℤ)) m) :
    (∏ z ∈ Finset.Ico (-(m:ℤ)) m, if z < e ↔ z < 0 then 20 else 12 : ℕ) =
    20^(2*m-e.natAbs) * 12^e.natAbs := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hn : (Finset.Ico (-(m:ℤ)) m).filter (fun z => ¬(z < e ↔ z < 0)) =
      Finset.Ico (min e 0) (max e 0) := by
    simp only [Finset.mem_Icc] at he
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Ico (-(m:ℤ)) m)
    (fun z => z < e ↔ z < 0)
  rw [hn, Int.card_Ico, Int.card_Ico] at hc
  rw [hn, Int.card_Ico]
  congr 2 <;> omega

/-- Exact size of the mask code. Each new pair of columns multiplies the old count
by 400. The two new cuts contribute 240^(m+1) words apiece. -/
theorem shell_count (m : ℕ) :
    (∑ e ∈ Finset.Icc (-(m:ℤ)) m,
      (∏ z ∈ Finset.Ico (-(m:ℤ)) m, if z < e ↔ z < 0 then 20 else 12 : ℕ)) +
        3 * 240^m = 4 * 400^m := by
  let f (n : ℕ) (e : ℤ) := (20:ℕ)^(2*n-e.natAbs) * 12^e.natAbs
  have eqn (n : ℕ) : (∑ e ∈ Finset.Icc (-(n:ℤ)) n, f n e) + 3 * 240^n = 4 * 400^n := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      let I := Finset.Icc (-(n:ℤ)) n
      let a := (↑(n+1) : ℤ)
      have hs : Finset.Icc (-a) a = insert (-a) (insert a I) := by
        ext x; simp [a, I]; omega
      have hn : -a ∉ insert a I := by simp [I,a]; omega
      have hp : a ∉ I := by simp [I,a]
      have ha : f (n+1) a = 240^(n+1) := by
        simp only [f, a, Int.natAbs_natCast, show 2*(n+1)-(n+1) = n+1 by omega]
        rw [← mul_pow, show (20:ℕ)*12 = 240 by rfl]
      have hb : f (n+1) (-a) = 240^(n+1) := by simpa [f] using ha
      have hsum : (∑ e ∈ I, f (n+1) e) = 400 * ∑ e ∈ I, f n e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro e he
        simp only [I, Finset.mem_Icc] at he
        unfold f
        rw [show 2*(n+1)-e.natAbs = 2*n-e.natAbs+2 by omega, pow_add]
        ring
      rw [hs, Finset.sum_insert hn, Finset.sum_insert hp, ha, hb, hsum, pow_succ, pow_succ]
      unfold I
      linarith
  have hh := eqn m
  rw [Finset.sum_congr (s₁ := Finset.Icc (-(m:ℤ)) m) rfl (masks m)]
  exact hh

private theorem sums (W : Finset ℤ) (w : ZMod 6 → ℤ) (s : St 0)
    (hs : @id ℤ s.pos.1 ∈ W) :
    (∑ z ∈ W, ∑ y, if (step s).black ((z : ZMod 0),y) then w y else 0) =
    (∑ z ∈ W, ∑ y, if s.black ((z : ZMod 0),y) then w y else 0) +
      if s.black s.pos then -w s.pos.2 else w s.pos.2 := by
  simp_rw [sum_step w]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hs]

private theorem row_update (a b c d : ℤ) (u v : Bool) (h : (a+d)%2 = b) :
    (a + (if u then -b else b) + (if v then -c else c) + d)%2 = c%2 := by
  cases u <;> cases v <;> simp only [if_true, if_false, reduceCtorEq] <;> omega

/-- Within any observed interval the masks determine both the row and heading.
Row parities record the two endpoints of the vertical walk. The total number
of black cells modulo four distinguishes the two horizontal directions. -/
theorem recover (W : Finset ℤ) (k : ℕ)
    (hw : ∀ i < k, @id ℤ (st 0 (1,0) (2*i)).pos.1 ∈ W) :
    let s := st 0 (1,0) (2*k)
    let sum := fun w : ZMod 6 → ℤ =>
      ∑ z ∈ W, ∑ y, if s.black ((z : ZMod 0),y) then w y else 0
    (sum (fun _ => 1) % 4 = if s.dir.1 = 1 then 0 else 2) ∧
      ∀ y, ((sum (fun r => if r = y then 1 else 0) + if y = 0 then 1 else 0) % 2 =
        if s.pos.2 = y then 1 else 0) := by
  induction k with
  | zero =>
    simp [st, eq_comm]; intro y; split <;> norm_num
  | succ k ih =>
    let s := st 0 (1,0) (2*k)
    have ht : st 0 (1,0) (2*(k+1)) = step (step s) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, st, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl
    rw [ht]
    have hd : s.dir = (1,0) ∨ s.dir = (-1,0) := (even_info k).1
    have hs : @id ℤ s.pos.1 ∈ W := hw k (by omega)
    have hu : @id ℤ (step s).pos.1 ∈ W := by
      rw [move, (vertical s hd).1, add_zero]
      exact hs
    obtain ⟨hi, hr⟩ := ih (fun i h => hw i (by omega))
    rw [← show s = st 0 (1,0) (2*k) from rfl] at hi hr
    dsimp only at hi hr ⊢
    constructor
    · rw [sums _ _ _ hu, sums _ _ _ hs, pair]
      rcases hd with hd | hd <;> cases h : s.black s.pos <;>
        cases h' : (step s).black (step s).pos <;>
        simp only [hd, if_true, if_false, reduceCtorEq, Prod.fst_neg,
          neg_neg] at hi ⊢ <;> norm_num at hi ⊢ <;> omega
    · intro y
      specialize hr y
      have hy : (step (step s)).pos.2 = (step s).pos.2 := by
        change (step s).pos.2 + ((step (step s)).dir.2 : ZMod 6) = _
        rw [pair]; split <;> rcases hd with hd | hd <;> simp [hd]
      rw [sums _ _ _ hu, sums _ _ _ hs, hy]
      refine (row_update _ _ (if (step s).pos.2 = y then 1 else 0) _ (s.black s.pos)
        ((step s).black (step s).pos) hr).trans ?_
      split <;> decide

private theorem white (W : Finset ℤ) (k : ℕ)
    (hw : ∀ i < k, @id ℤ (st 0 (1,0) (2*i)).pos.1 ∈ W)
    (q : ZMod 0 × ZMod 6) (hq : @id ℤ q.1 ∉ W) :
    (st 0 (1,0) (2*k)).black q = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := st 0 (1,0) (2*k)
    have ht : st 0 (1,0) (2*(k+1)) = step (step s) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, st, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl
    have hs : @id ℤ s.pos.1 ∈ W := hw k (by omega)
    have hu : @id ℤ (step s).pos.1 ∈ W := by
      rw [move, (vertical s (even_info k).1).1, add_zero]
      exact hs
    have hn : q ≠ (step s).pos := by rintro rfl; contradiction
    have hn' : q ≠ s.pos := by rintro rfl; contradiction
    rw [ht]
    exact (Function.update_of_ne hn _ _).trans
      ((Function.update_of_ne hn' _ _).trans (ih (fun i h => hw i (by omega))))

-- Decode a state from just the incoming edge and the masks in the window.
private theorem unpack (W : Finset ℤ) (i j : ℕ)
    (hi : ∀ k < i, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∈ W)
    (hj : ∀ k < j, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∈ W)
    (he : @id ℤ (st 0 (1,0) (2*i)).pos.1 + (if (st 0 (1,0) (2*i)).dir.1 = 1 then 0 else 1) =
          @id ℤ (st 0 (1,0) (2*j)).pos.1 + (if (st 0 (1,0) (2*j)).dir.1 = 1 then 0 else 1))
    (hc : ∀ z : W, ∀ y, (st 0 (1,0) (2*i)).black ((z.val : ZMod 0),y) =
                         (st 0 (1,0) (2*j)).black ((z.val : ZMod 0),y)) :
    st 0 (1,0) (2*i) = st 0 (1,0) (2*j) := by
  have hb : (st 0 (1,0) (2*i)).black = (st 0 (1,0) (2*j)).black := by
    funext q
    by_cases hq : @id ℤ q.1 ∈ W
    · exact hc ⟨_,hq⟩ q.2
    · rw [white W i hi q hq, white W j hj q hq]
  obtain ⟨di, yi⟩ := recover W i hi
  obtain ⟨dj, yj⟩ := recover W j hj
  rw [hb] at di yi
  have hy : (st 0 (1,0) (2*i)).pos.2 = (st 0 (1,0) (2*j)).pos.2 := by
    have h := (yi (st 0 (1,0) (2*j)).pos.2).symm.trans (yj _)
    split_ifs at h <;> first | assumption | contradiction
  have hd : (st 0 (1,0) (2*i)).dir = (st 0 (1,0) (2*j)).dir := by
    have h := di.symm.trans dj
    rcases (even_info i).1 with h1 | h1 <;> rcases (even_info j).1 with h2 | h2 <;>
      simp [h1,h2] at h ⊢
  rw [hd] at he
  have hp : (st 0 (1,0) (2*i)).pos = (st 0 (1,0) (2*j)).pos :=
    Prod.ext (add_right_cancel (G := ℤ) he) hy
  cases h : st 0 (1,0) (2*i)
  cases h' : st 0 (1,0) (2*j)
  rw [h,h'] at hb hp hd
  exact (St.mk.injEq ..).mpr ⟨hb,hp,hd⟩

-- A repeated state strictly before a first exit would shorten the exit time.
private theorem minimal {m n : ℕ}
    (hout : @id ℤ (st 0 (1,0) (2*n)).pos.1 ∉ Finset.Ico (-(m:ℤ)) m)
    (hw : ∀ k < n, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∈ Finset.Ico (-(m:ℤ)) m)
    {i j : ℕ} (hij : i < j) (hj : j < n)
    (he : st 0 (1,0) (2*i) = st 0 (1,0) (2*j)) : False := by
  have h : st 0 (1,0) (2*(n-j+i)) = st 0 (1,0) (2*n) := by
    conv_rhs => rw [show 2*n = 2*(n-j)+2*j by omega]
    rw [mul_add, st, st, Function.iterate_add_apply, Function.iterate_add_apply]
    exact congrArg (step^[2*(n-j)]) he
  have h' := hw (n-j+i) (by omega)
  rw [h] at h'
  contradiction

/-- Any first exit from the 2m-column window occurs within this many pairs of steps. -/
theorem exit_bound (m n : ℕ)
    (hout : @id ℤ (st 0 (1,0) (2*n)).pos.1 ∉ Finset.Ico (-(m:ℤ)) m)
    (hw : ∀ k < n, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∈ Finset.Ico (-(m:ℤ)) m) :
    n + 3 * 240^m ≤ 4 * 400^m := by
  let W := Finset.Ico (-(m:ℤ)) m
  let E := Finset.Icc (-(m:ℤ)) m
  let A (e : E) (z : W) := {f : ZMod 6 → Bool //
    (∑ y, if f y then (if y.val % 2 = 0 then (1:ℤ) else -1) else 0) % 4 =
      if z.val < e.val ↔ z.val < 0 then 0 else 2}
  let s (i : Fin n) := st 0 (1,0) (2*i.val)
  let cut (i : Fin n) : E :=
    ⟨@id ℤ (s i).pos.1 + (if (s i).dir.1 = 1 then 0 else 1), by
      have hh : @id ℤ (s i).pos.1 ∈ W := hw i i.isLt
      simp only [W, Finset.mem_Ico] at hh
      simp only [E, Finset.mem_Icc]
      split <;> omega⟩
  let code (i : Fin n) : Σ e : E, (z : W) → A e z :=
    ⟨cut i, fun z => ⟨fun y => (s i).black ((z.val : ZMod 0), y),
      (even_info i.val).2.2 z.val⟩⟩
  have inj : Function.Injective code := by
    intro i j hij
    have h := unpack W i j (fun _ hk => hw _ (hk.trans i.isLt))
      (fun _ hk => hw _ (hk.trans j.isLt))
      (congrArg (fun c => c.1.val) hij)
      (fun z y => congrArg (fun c => (c.2 z).val y) hij)
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact minimal hout hw hlt j.isLt h
    · exact minimal hout hw hlt i.isLt h.symm
  have hc := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fin, Fintype.card_sigma] at hc
  have calc_card (e : E) : Fintype.card ((z : W) → A e z) =
      ∏ z ∈ W, (if z < e.val ↔ z < 0 then 20 else 12 : ℕ) := by
    rw [Fintype.card_pi, Finset.prod_subtype W (p := fun z => z ∈ W) (fun z => Iff.rfl)]
    exact Finset.prod_congr rfl fun z _ => count _
  simp_rw [calc_card] at hc
  rw [← Finset.sum_subtype E (p := fun e => e ∈ E) (fun e => Iff.rfl)
    (fun e => ∏ z ∈ W, (if z < e ↔ z < 0 then 20 else 12 : ℕ))] at hc
  exact (Nat.add_le_add_right hc _).trans_eq (shell_count m)

private theorem cast_injective_on_interval {n : ℕ} {lo hi x y : ℤ}
    (width : hi - lo < n) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (he : (x : ZMod n) = y) : x = y := by
  have hs : ((x - lo : ℤ) : ZMod n) = ((y - lo : ℤ) : ZMod n) := by push_cast; rw [he]
  have hh := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hs
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

private theorem follow_until (m t : ℕ)
    (hw : ∀ i < t, @id ℤ (st 0 (1,0) i).pos.1 ∈ Finset.Ico (-(m:ℤ)) m) :
    (st (2*m+1) (1,0) t).pos.1 = ((@id ℤ (st 0 (1,0) t).pos.1 : ℤ) : ZMod (2*m+1)) := by
  let n := 2*m+1
  let lo := -(m:ℤ)
  let hi := (m:ℤ)-1
  let d : ℤ × ℤ := (1,0)
  have width : hi - lo + 1 < (n:ℤ) := by dsimp [hi,lo,n]; omega
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (n : ℕ) (d : ℤ × ℤ) : (ZMod n × ZMod 6) := (d.1, d.2)
  let proj (q : (ZMod 0 × ZMod 6)) : (ZMod n × ZMod 6) := (((show ℤ from q.1) : ZMod n), q.2)
  let inside (q : (ZMod 0 × ZMod 6)) : Prop := lo ≤ (show ℤ from q.1) ∧ (show ℤ from q.1) ≤ hi
  have inj {q r : (ZMod 0 × ZMod 6)} (hq : inside q) (hr : inside r) (he : proj q = proj r) : q = r := by
    apply Prod.ext
    · exact cast_injective_on_interval (by omega : hi - lo < (n : ℤ)) hq hr (congrArg Prod.fst he)
    · exact congrArg (fun p : (ZMod n × ZMod 6) => p.2) he
  have move (q : (ZMod 0 × ZMod 6)) (v : ℤ × ℤ) : proj (q + vec 0 v) = proj q + vec n v := by
    apply Prod.ext
    · exact Int.cast_add (R := ZMod n) (show ℤ from q.1) v.1
    · rfl
  let agrees (a : St 0) (b : St n) : Prop :=
    b.pos = proj a.pos ∧ b.dir = a.dir ∧ ∀ q, inside q → b.black (proj q) = a.black q
  have follow {a : St 0} {b : St n} (h : agrees a b) (ha : inside a.pos) :
      agrees (step a) (step b) := by
    obtain ⟨hp, hd, hb⟩ := h
    have hc : b.black b.pos = a.black a.pos := hp ▸ hb _ ha
    have ht : turn (b.black b.pos) b.dir = turn (a.black a.pos) a.dir := by rw [hc, hd]
    refine ⟨?_, ht, ?_⟩
    · change b.pos + vec n (turn _ _) = proj (a.pos + vec 0 (turn _ _))
      rw [move, ht, hp]
    · intro q hq
      change Function.update b.black b.pos (!b.black b.pos) (proj q) =
        Function.update a.black a.pos (!a.black a.pos) q
      rw [hc, hp]
      by_cases eq : q = a.pos
      · subst q; simp
      · simp [Function.update_of_ne eq, Function.update_of_ne (fun e => eq (inj hq ha e)), hb q hq]
  have same (k : ℕ) (hk : k ≤ t) : agrees (st 0 d k) (st n d k) := by
    induction k with
    | zero => exact ⟨Prod.ext (Int.cast_zero (R := ZMod n)).symm rfl, rfl, fun _ _ => rfl⟩
    | succ k ih =>
      have h := Finset.mem_Ico.mp (hw k hk)
      have hstep (r : ℕ) : st r d (k+1) = step (st r d k) := Function.iterate_succ_apply' ..
      rw [hstep, hstep]
      apply follow (ih (by omega))
      exact ⟨h.1, Int.le_sub_one_of_lt h.2⟩
  exact congrArg Prod.fst (same t le_rfl).1

private theorem odd_column (k : ℕ) :
    @id ℤ (st 0 (1,0) (2*k+1)).pos.1 = @id ℤ (st 0 (1,0) (2*k)).pos.1 := by
  have h : st 0 (1,0) (2*k+1) = step (st 0 (1,0) (2*k)) := Function.iterate_succ_apply' ..
  rw [h, move, (vertical _ (even_info k).1).1, add_zero]

private theorem first_hit (m n : ℕ)
    (hout : @id ℤ (st 0 (1,0) (2*n)).pos.1 ∉ Finset.Ico (-(m:ℤ)) m)
    (hw : ∀ k < n, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∈ Finset.Ico (-(m:ℤ)) m) :
    (st (2*m+1) (1,0) (2*n)).pos.1 = (m : ZMod (2*m+1)) := by
  have hb : ∀ i < 2*n, @id ℤ (st 0 (1,0) i).pos.1 ∈ Finset.Ico (-(m:ℤ)) m := by
    intro i hi
    rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h | h
    · rw [h]; exact hw _ (by omega)
    · rw [h, odd_column]; exact hw _ (by omega)
  rw [follow_until m _ hb]
  have edge : @id ℤ (st 0 (1,0) (2*n)).pos.1 = (m:ℤ) ∨
      @id ℤ (st 0 (1,0) (2*n)).pos.1 = -(m:ℤ)-1 := by
    simp only [Finset.mem_Ico] at hout
    cases n with
    | zero =>
      change ¬ (-(m:ℤ) ≤ 0 ∧ (0:ℤ) < m) at hout
      left; change (0:ℤ) = m; omega
    | succ n =>
      have h := Finset.mem_Ico.mp (hw n (by omega))
      have hstep : @id ℤ (st 0 (1,0) (2*(n+1))).pos.1 =
          @id ℤ (st 0 (1,0) (2*n)).pos.1 + (st 0 (1,0) (2*(n+1))).dir.1 := by
        rw [show 2*(n+1) = 2*n+1+1 by omega]
        have he : st 0 (1,0) (2*n+1+1) = step (st 0 (1,0) (2*n+1)) :=
          Function.iterate_succ_apply' ..
        rw [he, move, odd_column]
      rcases (even_info (n+1)).1 with hd | hd <;> rw [hd] at hstep <;> omega
  rcases edge with h | h
  · rw [h]; simp
  · rw [h]
    conv_rhs => rw [← Int.cast_natCast]
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
    conv_rhs => rw [← show -(m:ℤ)-1+↑(2*m+1 : ℕ) = m by omega]
    rw [Int.add_emod (-(m:ℤ)-1) (↑(2*m+1 : ℕ))]
    simp

/-- A single finite test at each odd width. On width 2m+1 both ends of the
window lead to the same marked column m. -/
theorem finite_tests :
    OMA.R_mo_199861_R1_H1_R1_H1_R2.H1 ↔
      ∀ m : ℕ, ∃ k : ℕ, k + 3 * 240^m ≤ 4 * 400^m ∧
        (st (2*m+1) (1,0) (2*k)).pos.1 = (m : ZMod (2*m+1)) := by
  constructor
  · intro h m
    have esc : (Set.range (fun t : ℕ => (st 0 (1,0) t).pos.1)).Infinite := by
      apply (escape_iff (1,0) (Or.inl rfl)).mpr
      intro t hs
      have pose := pose_of_symmetry (1,0) (Or.inl rfl) t hs
      have ht : t = 2*(t/2) := by
        rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with he | he
        · exact he
        · have hstep : st 0 (1,0) t = step (st 0 (1,0) (2*(t/2))) := by
            exact (congrArg (st 0 (1,0)) he).trans (Function.iterate_succ_apply' ..)
          rw [hstep] at pose
          have hh := (vertical _ (even_info (t/2)).1).1
          rw [pose.2] at hh
          contradiction
      have hx := (even_info (t/2)).2.1
      rw [← ht, pose.1] at hx
      change (0:ℤ) % 2 = _ at hx
      have h4 : t % 4 = 0 := by omega
      exact h t h4 hs
    have hex : ∃ k, @id ℤ (st 0 (1,0) (2*k)).pos.1 ∉ Finset.Ico (-(m:ℤ)) m := by
      by_contra! hf
      apply esc
      let I : Set (ZMod 0) := {x | @id ℤ x ∈ Finset.Ico (-(m:ℤ)) m}
      have hI : I.Finite := (Finset.Ico (-(m:ℤ)) m).finite_toSet
      apply hI.subset
      rintro _ ⟨t,rfl⟩
      change @id ℤ (st 0 (1,0) t).pos.1 ∈ _
      rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with he | he
      · rw [he]; exact hf _
      · rw [he, odd_column]; exact hf _
    have hm : ∀ i < Nat.find hex, @id ℤ (st 0 (1,0) (2*i)).pos.1 ∈ Finset.Ico (-(m:ℤ)) m :=
      fun _ hi => not_not.mp (Nat.find_min hex hi)
    exact ⟨_, exit_bound m _ (Nat.find_spec hex) hm, first_hit m _ (Nat.find_spec hex) hm⟩
  · intro h
    have esc : (Set.range (fun t : ℕ => (st 0 (1,0) t).pos.1)).Infinite := by
      intro hf
      let R := Set.range (fun t : ℕ => @id ℤ (st 0 (1,0) t).pos.1)
      have hR : R.Finite := hf
      obtain ⟨a,ha⟩ := hR.bddBelow
      obtain ⟨b,hb⟩ := hR.bddAbove
      let m := a.natAbs + b.natAbs + 1
      have hw (t : ℕ) : -(m:ℤ) ≤ @id ℤ (st 0 (1,0) t).pos.1 ∧
          @id ℤ (st 0 (1,0) t).pos.1 ≤ (m:ℤ)-1 := by
        have hl := ha (show @id ℤ (st 0 (1,0) t).pos.1 ∈ R from ⟨t,rfl⟩)
        have hu := hb (show @id ℤ (st 0 (1,0) t).pos.1 ∈ R from ⟨t,rfl⟩)
        unfold m; omega
      obtain ⟨k,_,he⟩ := h m
      have hh := OMA.R_mo_199861_R1.misses_column_of_trapped (1,0) hw
        (n := 2*m+1) (by omega) (2*k)
      apply hh
      simpa using he
    intro t _ hs
    exact (escape_iff (1,0) (Or.inl rfl)).mp esc t hs

private theorem horizontal (n k : ℕ) :
    (st n (1,0) (2*k)).dir = (1,0) ∨ (st n (1,0) (2*k)).dir = (-1,0) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have ht : st n (1,0) (2*(k+1)) = step (step (st n (1,0) (2*k))) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, st, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl
    rw [ht, pair]
    split
    · rcases ih with h | h <;> simp [h]
    · exact ih

/-- Extension after a first eastbound arrival. All times are measured in pairs. -/
def H1 : Prop :=
  ∀ m k : ℕ, k + 3 * 240^m ≤ 4 * 400^m →
    (st (2*m+1) (1,0) (2*k)).pos.1 = (m : ZMod (2*m+1)) →
    (∀ i < k, (st (2*m+1) (1,0) (2*i)).pos.1 ≠ (m : ZMod (2*m+1))) →
    (st (2*m+1) (1,0) (2*k)).dir = (1,0) →
    ∃ j : ℕ, j + 3 * 240^(m+1) ≤ 4 * 400^(m+1) ∧
      (st (2*(m+1)+1) (1,0) (2*j)).pos.1 = (m+1 : ZMod (2*(m+1)+1))

/-- Extension after a first westbound arrival. -/
def H2 : Prop :=
  ∀ m k : ℕ, k + 3 * 240^m ≤ 4 * 400^m →
    (st (2*m+1) (1,0) (2*k)).pos.1 = (m : ZMod (2*m+1)) →
    (∀ i < k, (st (2*m+1) (1,0) (2*i)).pos.1 ≠ (m : ZMod (2*m+1))) →
    (st (2*m+1) (1,0) (2*k)).dir = (-1,0) →
    ∃ j : ℕ, j + 3 * 240^(m+1) ≤ 4 * 400^(m+1) ∧
      (st (2*(m+1)+1) (1,0) (2*j)).pos.1 = (m+1 : ZMod (2*(m+1)+1))

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H1_R1_H1_R2.H1 := by
  intro east west
  apply finite_tests.mpr
  intro m
  induction m with
  | zero => exact ⟨0, by decide, by simp [st]⟩
  | succ m ih =>
    obtain ⟨k,hk,hh⟩ := ih
    have hex : ∃ i, (st (2*m+1) (1,0) (2*i)).pos.1 = (m : ZMod (2*m+1)) := ⟨k,hh⟩
    have he := Nat.find_spec hex
    have hb := (Nat.add_le_add_right (Nat.find_min' hex hh) _).trans hk
    rw [Nat.cast_succ]
    rcases horizontal (2*m+1) (Nat.find hex) with hd | hd
    · exact east m _ hb he (fun _ h => Nat.find_min hex h) hd
    · exact west m _ hb he (fun _ h => Nat.find_min hex h) hd

theorem converse (h : OMA.R_mo_199861_R1_H1_R1_H1_R2.H1) : H1 ∧ H2 := by
  constructor <;> intro m _ _ _ _ _ <;> simpa only [Nat.cast_succ] using finite_tests.mp h (m+1)

end OMA.R_mo_199861_R1_H1_R1_H1_R2_H1_R1
