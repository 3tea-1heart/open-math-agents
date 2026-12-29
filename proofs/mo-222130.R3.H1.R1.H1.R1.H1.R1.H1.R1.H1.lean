import OMAReductions.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Batcher ===
section
section
namespace OAI.NumberTheory.Transcendence.Batcher
section Network
public abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α
private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]
public def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩
public def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩
public def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩
@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]
@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]
@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]
variable {α : Type*} [LinearOrder α]
public def lower (up : Bool) (x y : α) : α := if up then min x y else max x y
public def upper (up : Bool) (x y : α) : α := if up then max x y else min x y
public def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))
public def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))
section Map
variable {β : Type*} [LinearOrder β]
omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl
end Map
end Network
section Perm
variable {α : Type*}
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]
private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]
variable [LinearOrder α]
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)
end Perm
section Pulse
public def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)
private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [if_pos (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega
end Pulse
section Correct
private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]
private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i
public def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)
private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl
private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl
private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl
private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega
private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]
private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)
end Correct
section Routing
public def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j
@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)
theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)
private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]
end Routing
section Layers
variable {α : Type*}
public def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)
private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl
private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]
@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]
@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega
variable [LinearOrder α]
public def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)
public def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)
private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [if_pos (by have := Nat.two_pow_pos k; omega)]
private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    if_neg (by omega)]
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega
public def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)
@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]
public def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]
end Layers
theorem phaseDirection_eq (a i : ℕ) : phaseDirection a i = !(i.testBit a) := by
  simp [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]
theorem lt_partner_iff (j i : ℕ) : i < partner j i ↔ i.testBit j = false := by
  have h : (partner j i).testBit j = !(i.testBit j) := by
    simp [partner]
  have h' (k : ℕ) (hk : j < k) : i.testBit k = (partner j i).testBit k := by
    simp [partner, hk.ne]
  constructor
  · intro hi
    by_contra! hj
    simp at hj
    exact hi.asymm (Nat.lt_of_testBit j (by simp [h, hj]) hj (fun k hk => (h' k hk).symm))
  · intro hj
    exact Nat.lt_of_testBit j hj (by simp [h, hj]) h'
variable {α : Type*} [LinearOrder α]
theorem comparatorLayer_eq (j a : ℕ) (x : ℕ → α) (i : ℕ) :
    comparatorLayer j (phaseDirection a) x i =
      if i.testBit j = i.testBit a then min (x i) (x (partner j i))
      else max (x i) (x (partner j i)) := by
  unfold comparatorLayer
  simp only [phaseDirection_eq, lt_partner_iff, lower, upper]
  cases i.testBit j <;> cases i.testBit a <;> simp [min_comm, max_comm]
public structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ
variable {b : ℕ}
public def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩
public def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)
public def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b
public def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i
theorem advance_firstBlock (l : Layer b) (x : ℕ → α) :
    advance (firstBlock b x) l =
      firstBlock b (comparatorLayer l.j (phaseDirection l.a) x) := by
  funext i
  simp [advance, firstBlock, Layer.minSel, comparatorLayer_eq, xorBit]
public def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)
@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]
theorem strides_fold (a k : ℕ) (h : k ≤ b) (x : ℕ → α) :
    (strides b a k h).foldl advance (firstBlock b x) =
      firstBlock b (runStrides k (phaseDirection a) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [strides, List.foldl_cons, advance_firstBlock, ih]
    rfl
public def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h
theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
theorem phases_fold (a : ℕ) (h : a ≤ b) (x : ℕ → α) :
    (phases b a h).foldl advance (firstBlock b x) = firstBlock b (runPhases a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.foldl_append, ih, strides_fold]
    rfl
public def layers (b : ℕ) : List (Layer b) := phases b b le_rfl
theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _
theorem layers_fold (x : Wires b α) :
    (layers b).foldl advance x = sort b true x := by
  let y (i : ℕ) := if h : i < 2 ^ b then x ⟨i,h⟩ else x 0
  have hx : x = firstBlock b y := by funext i; simp [firstBlock,y,i.isLt]
  rw [hx, layers, phases_fold]
  have hb (z : ℕ → α) : block b 0 z = firstBlock b z := by
    funext i; simp [block,firstBlock]
  simpa [hb] using block_runPhases b 0 y
public def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x
@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]
@[simp] theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort b true x := by simp [logbook, layers_fold]
theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl
theorem eq_logbook_iff (x : Wires b α) (w : Fin ((layers b).length + 1) → Wires b α) :
    w = logbook x ↔ w 0 = x ∧
      ∀ i : Fin (layers b).length, w i.succ = advance (w i.castSucc) ((layers b).get i) := by
  constructor
  · rintro rfl
    exact ⟨logbook_first x, logbook_succ x⟩
  · rintro ⟨h₀,h⟩
    funext j
    induction j using Fin.induction with
    | zero => simp [h₀]
    | succ i ih => rw [h,logbook_succ,ih]
end OAI.NumberTheory.Transcendence.Batcher
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ
theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h
theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h
theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))
namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k (a i)) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) (fun s => f (a · s)) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a (e.symm i))
    (fun i => ⟨_, rfl⟩) (fun u => f fun i => u (e i))
variable {a b c : σ → Bool}
theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))
theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))
theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))
theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
theorem and (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s && b s) := h.map₂ g _
theorem or (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s || b s) := h.map₂ g _
theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)
end Bit
namespace Test
variable {P Q : σ → Prop}
theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)
theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)
theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _
theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)
theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)
theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s → Q s) := h.map₂ g (· → ·)
theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ↔ Q s) := h.map₂ g (· ↔ ·)
theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)
theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)
end Test
public def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S
theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq
theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩
theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩
theorem Test.pull {P : σ → Prop} (h : Test w S k P) (f : τ → σ) :
    Test w (S.pull f) k (fun t => P (f t)) := Bit.pull h f
theorem Digits.pull {z : σ → ℤ} (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k (fun t => z (f t)) :=
  fun i => (h i).pull f
theorem Codec.Easy.pull {c : Codec α} {x : σ → α} (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k (fun t => x (f t)) :=
  fun i => (h i).pull f
section Comp
variable {c : Codec τ} {y : σ → τ}
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make
theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g
theorem Digits.comp {z : τ → ℤ} (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) (fun s => z (y s)) :=
  fun i => (h i).comp g
theorem Codec.Easy.comp {d : Codec α} {x : τ → α} (h : d.Easy w c.src k x)
    (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) (fun s => x (y s)) :=
  fun i => (h i).comp g
end Comp
section CompWord
variable [Finite I] {u : σ → I → Bool}
theorem Bit.comp_word {b : (I → Bool) → Bool} (h : Bit w (coords I) k b) (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) (fun s => b (u s)) :=
  Bit.comp (c := Codec.word I) h g
theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g
theorem Test.rewire {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => P (u s)) := by
  simpa using h.comp_word g
end CompWord
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩
theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩
theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩
theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..
theorem Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x :=
  Bit.extend (by rwa [coords_pull_val])
theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])
theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)
theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])
theorem Digits.ite {P : σ → Prop} [DecidablePred P] {x y : σ → ℤ}
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Bit.by_cases {P : σ → Prop} {a : σ → Bool}
    (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l (fun s : {s // P s} => a s.val))
    (no : Bit w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => a s.val)) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro s
  split
  · exact hy' ⟨_, by assumption⟩
  · exact hn' ⟨_, by assumption⟩
theorem Test.by_cases {P Q : σ → Prop}
    (h : Test w S k P)
    (yes : Test w (S.pull Subtype.val) l (fun s : {s // P s} => Q s.val))
    (no : Test w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => Q s.val)) :
    Test w S (k+l+m+1) Q :=
  Bit.by_cases h yes no
theorem Digits.by_cases {P : σ → Prop} {x : σ → ℤ}
    (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : Digits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    Digits w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
theorem Codec.Easy.by_cases {c : Codec α} {P : σ → Prop} {x : σ → α}
    (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : c.Easy w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    c.Easy w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
section Cover
variable [Finite I] {P : I → σ → Prop}
theorem Bit.cover {a : σ → Bool}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Bit w (S.pull Subtype.val) l (fun s : {s // P i s} => a s.val)) :
    Bit w S (Nat.card I * (k+l+2)) a := by
  choose b hb he using fun i => (g i).extend
  apply test_bit_iff.mp
  apply (Test.ex (fun i => (h i).and (hb i).test)).congr
  intro s
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact (he i ⟨s,hi⟩).symm.trans hi'
  · intro hs
    obtain ⟨i, hi⟩ := hall s
    exact ⟨i, hi, (he i ⟨s,hi⟩).trans hs⟩
theorem Test.cover {Q : σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Test w (S.pull Subtype.val) l (fun s : {s // P i s} => Q s.val)) :
    Test w S (Nat.card I * (k+l+2)) Q :=
  Bit.cover h hall g
theorem Digits.cover {x : σ → ℤ}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Digits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    Digits w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
theorem Codec.Easy.cover {c : Codec α} {x : σ → α}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, c.Easy w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    c.Easy w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
end Cover
namespace Codec
variable {c : Codec α} {d : Codec β} {x y : σ → α}
theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)
theorem Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len * (k+2)) (fun s => x s = a) :=
  h.eq (l:=0) (.const a)
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) (fun s => f (x s)) := by
  let g := Function.extend c.val f (fun _ => false)
  exact (Bit.gate h hw g).congr (fun s => c.inj.extend_apply ..)
theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) (fun s => P (x s)) :=
  h.gate hw (fun a => decide (P a))
theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => (f a).testBit j)
theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => d.val (f a) j)
theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w (c.len+1) where
  len_le := by omega
  test := by
    have h := Bit.gate (I:=c.idx) (fun i => Bit.coord (k:=0) i) hw
      (fun u => decide (u ∈ Set.range c.val))
    exact (h.test.congr (by simp)).mono (by simp)
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩
theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu
theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu
@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl
theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)
@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp
theorem easy_bool_iff {a : σ → Bool} : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩
theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)
@[simp] theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp
theorem easy_trivial [Subsingleton α] : (Codec.trivial α).Easy w S k x := fun i => Empty.elim i
theorem fast_trivial (α : Type) [Subsingleton α] : (Codec.trivial α).Fast w 0 where
  len_le := len_trivial.le
  test := (Test.const (Nonempty α)).congr
    (fun _ => ⟨fun ⟨a⟩ => ⟨a,funext fun i => Empty.elim i⟩, fun ⟨a,_⟩ => ⟨a⟩⟩)
@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl
theorem easy_restrict_iff {f : β → α} {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k (fun s => f (z s)) := Iff.rfl
theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl
theorem easy_subtype_iff {p : α → Prop} {z : σ → {a // p a}} :
    (c.subtype p).Easy w S k z ↔ c.Easy w S k (fun s => (z s).val) := Iff.rfl
theorem Easy.val {p : α → Prop} {z : σ → {a // p a}} (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k (fun s => (z s).val) := h
theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)
theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)
theorem Fast.subtype (h : c.Fast w k) {p : α → Prop} (g : Test w c.src l p) :
    (c.subtype p).Fast w (k+l+1) :=
  h.restrict (g.congr (fun a => ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,
    by rintro ⟨b,rfl⟩; exact b.property⟩))
@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl
theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩
theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1
theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2
theorem Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s, z s)) :=
  easy_prod_iff.mpr ⟨h,g⟩
theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}
@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]
theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
theorem Easy.apply {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := easy_pi_iff.mp h i
theorem Easy.pi {z : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (z i)) :
    (Codec.pi e).Easy w S k (fun s i => z i s) := easy_pi_iff.mpr h
theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩
end Pi
@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]
theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k (fun s => some (x s)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact h i
theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())
theorem Easy.of_some (h : c.option.Easy w S k (fun s => Option.some (x s))) :
    c.Easy w S k x := fun i => h (.inr i)
theorem Easy.get {z : σ → Option α} (h : c.option.Easy w S k z)
    (g : ∀ s, (z s).isSome) :
    c.Easy w S k (fun s => (z s).get (g s)) :=
  of_some (h.congr (by simp))
theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [if_neg (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [if_pos (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega
@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  change Nat.card ((Unit ⊕ c.idx) ⊕ (Unit ⊕ d.idx)) = (1 + c.len) + (1 + d.len)
  simp [len, Nat.card_sum]
theorem Easy.inl (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun s => Sum.inl (x s)) :=
  h.some.prod (.const none : d.option.Easy ..)
theorem Easy.inr {z : σ → β} (h : d.Easy w S k z) :
    (c.sum d).Easy w S k (fun s => Sum.inr (z s)) :=
  (.const none : c.option.Easy w S k _).prod h.some
namespace Easy
variable {z : σ → α ⊕ β}
theorem getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun s => (z s).getLeft?) :=
  ((easy_restrict_iff.mp h).fst).congr (by intro s; cases z s <;> rfl)
theorem getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun s => (z s).getRight?) :=
  ((easy_restrict_iff.mp h).snd).congr (by intro s; cases z s <;> rfl)
theorem isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isLeft) :=
  h.getLeft?.isSome.congr (by intro s; cases z s <;> rfl)
theorem isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isRight) :=
  h.getRight?.isSome.congr (by intro s; cases z s <;> rfl)
theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k (fun s => (z s).getLeft (g s)) :=
  of_some (h.getLeft?.congr (by simp))
theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k (fun s => (z s).getRight (g s)) :=
  of_some (h.getRight?.congr (by simp))
end Easy
theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
end Codec
section Lookup
variable [Finite I] {c : Codec I} {i : σ → I}
theorem Bit.lookup {a : I → σ → Bool}
    (hi : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  cover hi.eq_const (fun s => ⟨_, rfl⟩)
    (fun j => ((h j).pull Subtype.val).congr (fun s => by rw [s.property]))
theorem Test.lookup {p : I → σ → Prop}
    (hi : c.Easy w S k i) (h : ∀ j, Test w S l (p j)) :
    Test w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => p (i s) s) :=
  Bit.lookup hi h
theorem Digits.lookup {a : I → σ → ℤ}
    (hi : c.Easy w S k i) (h : ∀ j, Digits w S l (a j)) :
    Digits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
theorem Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (hi : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
end Lookup
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}
public def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)
public def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)
namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk
theorem more (h : Low w S k n x) {D : Signals σ} (hs : S ⊆ D) : Low w D k n x :=
  Makes.more h hs
theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h
theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)
theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)
theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)
theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)
theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩
theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)
theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩
theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))
private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c
private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)
theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)
theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)
private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]
theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
end Low
namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)
theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]
theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd
theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd
theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd
theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)
theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)
theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)
theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low (.prod t (fun i hi => (h i hi).low _)) bd
theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  apply prod t h 0
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Int.natAbs_mul]
    exact Nat.mul_le_mul (bd i (by simp) s)
      (ih (fun j hj => bd j (by simp [hj])))
end Digits
namespace Codec
@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp
theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩
theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h
end Codec
theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)
public def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)
namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h
theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem widen (h : NDigits w S k x) {w' : ℕ} (hw : w ≤ w') :
    NDigits w' S k x := h.cast.widen hw
theorem more (h : NDigits w S k x) {D : Signals σ} (hs : S ⊆ D) :
    NDigits w D k x := h.cast.more hs
theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _
theorem congr (h : NDigits w S k x) (he : ∀ s, x s = y s) : NDigits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : NDigits w S k x) {T : Signals σ} (g : Makes w T l S) :
    NDigits w T (l+k) x := h.cast.after g
theorem pull (h : NDigits w S k x) (f : τ → σ) :
    NDigits w (S.pull f) k (fun t => x (f t)) := h.cast.pull f
theorem comp {c : Codec α} {z : α → ℕ} {a : σ → α} (h : NDigits w c.src k z)
    (g : c.Easy w S l a) :
    NDigits w S (c.len*l+k) (fun s => z (a s)) := h.cast.comp g
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : NDigits w S l x) (i : NDigits w S m y) :
    NDigits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  (Digits.ite h g.cast i.cast).congr (fun s => by by_cases hs : P s <;> simp [hs])
theorem by_cases {P : σ → Prop}
    (h : Test w S k P)
    (yes : NDigits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : NDigits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    NDigits w S (k+l+m+1) x :=
  Digits.by_cases h yes no
theorem cover [Finite I] {P : I → σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, NDigits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    NDigits w S (Nat.card I * (k+l+2)) x :=
  Digits.cover h hall g
theorem lookup [Finite I] {c : Codec I} {i : σ → I} {a : I → σ → ℕ}
    (hi : c.Easy w S k i) (h : ∀ j, NDigits w S l (a j)) :
    NDigits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  Digits.lookup hi (fun j => (h j).cast)
theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s
theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s
theorem sum (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_sum]
  apply Digits.sum t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_sum, Int.natAbs_natCast]
  exact bd s
theorem prod (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_prod]
  apply Digits.prod t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_prod, Int.natAbs_natCast]
  exact bd s
theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)
theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)
theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)
end NDigits
theorem Codec.Easy.gate_ndigits {c : Codec α} {x : σ → α}
    (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℕ) :
    NDigits w S (c.len*k+1) (fun s => f (x s)) :=
  h.gate_digits hw (fun a => f a)
theorem Digits.toNat {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+k+1) (fun s => (x s).toNat) :=
  (Digits.ite (h.sign_test n bd) (.const (k:=0) 0) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem Digits.natAbs {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+(n+2)*(k+3)+k+1) (fun s => (x s).natAbs) :=
  (Digits.ite (h.sign_test n bd) (h.neg n bd) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem NDigits.sub {x y : σ → ℕ} (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    NDigits w S (2*((n+2)*(k+l+3))+1) (fun s => x s - y s) := by
  have bd (s) : ((x s : ℤ) - y s).natAbs ≤ 2^n := by
    have := hx s
    have := hy s
    omega
  rw [two_mul]
  exact ((h.cast.sub g.cast n bd).toNat n bd).congr (by intro; omega)
namespace Codec
@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp
@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)
theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h
end Codec
theorem NDigits.fin {x : σ → ℕ} (h : NDigits w S k x) (m : ℕ) (hx : ∀ s, x s < m) :
    (Codec.fin m).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_fin_iff.mpr h
theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]
theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)
namespace Codec
theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))
theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩
theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
theorem fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _
theorem Easy.fin_lt {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)) (fun s => x s < y s) :=
  h.fin_val.lt g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem Easy.fin_le {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)+1) (fun s => x s ≤ y s) :=
  h.fin_val.le g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]
theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)
variable (c : Codec α)
public def pos : c.idx ≃ Fin c.len := Finite.equivFin _
public def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'
public def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)
theorem testBit_encNat (a : α) (i : c.idx) :
    (c.encNat a).val.testBit (c.pos i) = c.val a i := by
  change (Nat.ofBits (fun j => c.val a (c.pos.symm j))).testBit _ = _
  rw [testBit_ofBits_fin, Equiv.symm_apply_apply]
theorem range_embedFin (hm : 2^c.len ≤ m) (j : Fin m) :
    j ∈ Set.range (c.embedFin hm) ↔
      j.val < 2^c.len ∧ (fun i => j.val.testBit (c.pos i)) ∈ Set.range c.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(c.encNat a).isLt,a,funext (fun i => (c.testBit_encNat a i).symm)⟩
  · rintro ⟨hj,a,ha⟩
    refine ⟨a, Fin.ext ?_⟩
    change Nat.ofBits (fun i => c.val a (c.pos.symm i)) = j.val
    simp only [ha, Equiv.apply_symm_apply, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
public abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective
variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  constructor
  · intro h i
    exact (h.testBit (c.pos i)).congr (fun _ => c.testBit_encNat ..)
  · intro h
    exact NDigits.ofBits_iff.mpr (fun i => h (c.pos.symm i))
theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff
theorem Easy.embedFin (h : c.Easy w S k x) (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) := (easy_embedFin_iff hm).mpr h
theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Fast.range_embedFin (h : c.Fast w k) (hm : 2^c.len ≤ m) :
    Test w (fin m).src ((Nat.clog 2 m + 3) * 3 + k + 1)
      (fun j => j ∈ Set.range (c.embedFin hm)) := by
  have he := (Easy.id (w:=w) (k:=0) (fin m)).fin_val
  have hm' := Nat.le_pow_clog (b:=2) (by decide) m
  have hlt := he.lt (.const (k:=0) (2^c.len)) (Nat.clog 2 m)
    (fun j => j.isLt.le.trans hm') (fun _ => hm.trans hm')
  have hr := h.check_input (fun (j : Fin m) i => j.val.testBit (c.pos i))
    (fun i => he.testBit (c.pos i))
  exact (hlt.and hr).congr (fun j => (c.range_embedFin hm j).symm)
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q _root_.id) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
lemma Easy.injective (h : c.Easy w (d.ofFn f) q _root_.id) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
public def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
public def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
public def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
public abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
public def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
public abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
public def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
public def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]
variable {c : Codec σ} {n : ℕ}
public def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact .refl _
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskCable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [if_pos rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
public def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
public def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
public def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
public def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
private theorem blocks_aux (l : List (List Map.Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Map.Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
theorem area_rev_neg {n : ℕ} (f g : Fin n → Map.Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
public abbrev Pos (b : ℕ) := Fin (2 ^ b)
public abbrev Block (h : ℕ) (α : Type) := Pos h → α
public abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c
theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)
theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))
public def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)
public def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]
theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]
public def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)
theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl
public def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))
theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _
public abbrev Dir (s : Scale) := Option (Fin s.L)
public def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)
theorem look_none (p : s.pid) : look p none = p := rfl
public abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p
public def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)
theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)
theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)
public structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))
namespace Net
public def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)
variable (N : Net (s.L+h) α)
public abbrev Trace := Fin (N.depth+1) → Block h α
public abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)
public def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))
public def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)
theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]
theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)
public def last (v : N.Trace) : Block h α := v (Fin.last _)
theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl
public def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1
variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)
public def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))
theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))
end Net
public def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i
section
variable [LinearOrder α]
private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x
theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..
theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq
theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))
theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp
public def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i
theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]
theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))
end
public def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
namespace Shift
open Classical
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false
private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)
private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]
private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']
private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩
private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]
private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm
private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]
end Shift
open Shift
open Classical in
public def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl
theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl
theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)
private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩
theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf
theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public def span := s.B (10^610)
public def ch := (peak-gap/20) * s.T
theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm
public abbrev Label := Fin (span s) → Bool
public abbrev labelCodec : Codec (Label s) := word _
public abbrev Box := Bool × Label s
public abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
public abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
public abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)
public abbrev Amt := Signed (span s)
public abbrev amtCodec : Codec (Amt s) := signed _
public structure Letter where
  addr : Addr s
  amt : Amt s
public def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
variable {s}
public def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
public def limit (d : Addr s) : ℤ := (threshold d).toNat
theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _
theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide
public def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d
theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := if_neg h
public def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d
namespace Letter
public def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)
public instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))
private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h
theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))
end Letter
public instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]
theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]
namespace Cargo
public abbrev b (s : Scale) := s.L + ch s
public def accBits (s : Scale) := b s + span s
public abbrev Acc (s : Scale) := Signed (accBits s)
public abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
public abbrev Bundle (s : Scale) := Letter s × Acc s
public abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)
public def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr
open Classical
public def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section Running
variable (a : Block (b s) (Letter s))
public def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩
private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm
private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := if_neg hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]
private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := if_pos hi
    omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm
private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm
private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩
theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := if_neg hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩
end Running
public abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
public abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)
public abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
public abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
public abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
public abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))
public def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)
public def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)
section
variable (x : s.pid → CargoBlock s)
public def sorted := (sortNet s).output (flatten s _ x)
public def totals := (flatten s _).symm (running (sorted x))
public def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)
public def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)
theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]
theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl
theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl
theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩
end
end Cargo
theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)
section
variable (s) (w : ℕ)
theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 1 + s.B (10^610) + 1 ≤ s.B (10^611)
    calc
      1 + s.B (10^610) + 1 ≤ 3 * s.B (10^610) := by omega
      _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    have hL : s.L ≤ s.B (10^611) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^611) := s.B_pos _
    calc
      3 * (s.B (10^611) + (3 * ((2 + 3) * 3 + s.L) + 5)) + 5 ≤ 200 * s.B (10^611) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by omega : 200 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * s.B (10^610) + 37 ≤ s.B (10^612)
    calc
      7 * s.B (10^610) + 37 ≤ 44 * s.B (10^610) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by decide : 44 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by
    have h1 : 1 ≤ s.B (10^612) := s.B_pos _
    calc
      s.B (10^612) + s.B (10^612) + 1 ≤ 3 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
namespace Cargo
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have hch' : ch s ≤ s.B (10^610) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * (s.L + ch s + s.B (10^610)) + 37 ≤ s.B (10^613)
    calc
      7 * (s.L + ch s + s.B (10^610)) + 37 ≤ 60 * s.B (10^610) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 60 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by
    have h1 : 1 ≤ s.B (10^613) := s.B_pos _
    calc
      s.B (10^613) + s.B (10^613) + 1 ≤ 3 * s.B (10^613) := by omega
      _ ≤ s.B (10^614) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      have hch : ch s ≤ s.B 2 := by
        rw [ch]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
      have hsd : (sortNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hshd : (shiftNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sh_depth s).trans (hb1.trans (s.B_mono (by omega : 1000001 ≤ 2000002)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hmid : s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1 ≤ s.B (peak - gap / 20 + 10^615) := by
        have h1 : s.B (10^614) + 1 ≤ s.B (10^614 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 20) * (s.B (10^614) + 1) ≤ s.B (peak - gap / 20 + 10^614 + 1) :=
          (Nat.mul_le_mul_left _ h1).trans (by rw [← s.B_add, Nat.add_assoc])
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^614 + 10^614 ≤ 10^615 := add_ten_pow_le (a := 614) (b := 614) (c := 615) (by decide) (by decide)
          have h2p : 2 ≤ 10^614 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          exact (by rw [Nat.add_assoc, Nat.add_assoc] : peak - gap / 20 + 10^614 + 1 + 1 = peak - gap / 20 + (10^614 + 2)).le.trans
            (Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^614)) h2p).trans h10))))
      have htr1 : ((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^613) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        have hle := s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))
        refine (Nat.mul_le_mul hsd ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hle le_rfl)) le_rfl).trans hmid)).trans
          (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have htr2 : ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        refine (Nat.mul_le_mul hshd hmid).trans (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have hacc : s.B (peak - gap / 20) * (s.B (10^613) + 1) ≤ s.B (peak - gap / 20 + 10^616) :=
        le_trans (Nat.le_succ _) ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
          (s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))) le_rfl)) le_rfl).trans
          (hmid.trans (s.B_mono (by have := ten_pow_le (a := 615) (b := 616) (by decide); omega))))
      have hsub := Scale.peak_sub_gap_add_le (a := 30) (b := 20) (k := 10^617)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have h1 : 1 ≤ s.B (peak - gap / 20 + 10^616) := s.B_pos _
      calc
        _ ≤ 5 * s.B (peak - gap / 20 + 10^616) := by omega
        _ ≤ s.B 1 * s.B (peak - gap / 20 + 10^616) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (peak - gap / 20 + 10^616 + 1) := by rw [← s.B_add, Nat.add_comm 1]
        _ ≤ s.B (peak - gap / 30) := s.B_mono (by
          have h17 := add_ten_pow_le (a := 616) (b := 616) (c := 617) (by decide) (by decide)
          have h1p : 1 ≤ 10^616 := ten_pow_pos _
          have : peak - gap / 20 + 10^616 + 1 ≤ peak - gap / 20 + 10^617 := by
            rw [Nat.add_assoc]; exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^616)) h1p).trans h17)
          exact this.trans hsub))
end Cargo
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl
theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)
theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff
namespace Cargo
theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono (by
    have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
    have hm : (amtCodec s).len ≤ s.B (10^612) := (fast_amt s w).len_le
    have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
    have h15 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    calc
      ((addrCodec s).len + 3) * (1 + 1 + 3) +
          ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) + 1
          ≤ 112 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 112 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
      _ ≤ s.B (10^615) := h15)
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl
variable {p : σ → s.pid}
open Classical
theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by
      have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
      have hL : s.L ≤ s.B (10^612) := s.L_le_B_ten (by decide)
      have hch : ch s ≤ s.B (10^612) := by
        rw [ch]
        exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans
          (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
      calc
        (s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2) + 1) + 1
            ≤ 20 * s.B (10^612) := by omega
        _ ≤ s.B (10^615) := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by
    have hch : ch s ≤ s.B (10^610) := by
      rw [ch]
      exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    have hacc : accBits s ≤ s.B (10^611) := by
      change s.L + ch s + s.B (10^610) ≤ _
      calc
        _ ≤ 3 * s.B (10^610) := by omega
        _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have h15 : s.B (10^615) ≤ s.B (10^615) := le_rfl
    have hacc' : accBits s ≤ s.B (10^615) := hacc.trans (s.B_mono (ten_pow_le (by decide)))
    have h2 : s.B (10^615) * s.B (10^615) ≤ s.B (10^616) :=
      s.B_mul_B_le_ten (a := 615) (b := 615) (c := 616) (by decide) (by decide)
    have h3 : s.B (10^616) ≤ s.B (10^620) := s.B_mono (ten_pow_le (by decide))
    have hacc1 : accBits s + 1 ≤ 2 * s.B (10^615) := by have := s.B_pos (10^615); omega
    have h15p : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    have h16p : 1 ≤ s.B (10^616) := s.B_pos (10^616)
    have h17p : 1 ≤ s.B (10^617) := s.B_pos (10^617)
    have h15_17 : s.B (10^615) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h16_17 : s.B (10^616) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h23 : s.B (10^616) * s.B (10^615) ≤ s.B (10^617) :=
      s.B_mul_B_le_ten (a := 616) (b := 615) (c := 617) (by decide) (by decide)
    have hA : (accBits s).succ + 2 ≤ 4 * s.B (10^615) := by omega
    have hB : accBits s + 1 + 2 ≤ 4 * s.B (10^615) := by omega
    have hC : 1 + (s.B (10^615) + 0 + 1 + 1) + 2 ≤ 6 * s.B (10^615) := by omega
    have hBC : (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) ≤ 24 * s.B (10^616) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (6 * s.B (10^615)) := Nat.mul_le_mul hB hC
        _ = 24 * (s.B (10^615) * s.B (10^615)) := by ring
        _ ≤ 24 * s.B (10^616) := Nat.mul_le_mul_left 24 h2
    have hBC3 : 1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2 ≤ 27 * s.B (10^616) := by omega
    have hABC : ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) ≤ 108 * s.B (10^617) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (27 * s.B (10^616)) := Nat.mul_le_mul hA hBC3
        _ = 108 * (s.B (10^616) * s.B (10^615)) := by ring
        _ ≤ 108 * s.B (10^617) := Nat.mul_le_mul_left 108 h23
    have htail : s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1 ≤ 30 * s.B (10^615) := by omega
    calc
      ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) +
          (s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) + 1
          ≤ 140 * s.B (10^617) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten (m := 140) (a := 617) (c := 620)
          ((by omega : 140 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
    have hsd : (sortNet s).depth ≤ s.B (10^7) :=
      ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))).trans
        (s.B_mono (by omega : 2000002 ≤ 10^7))
    have hshd : (shiftNet s).depth ≤ s.B (10^7) :=
      ((sh_depth s).trans hb1).trans (s.B_mono (by omega : 1000001 ≤ 10^7))
    have hl : (letterCodec s).len ≤ s.B (10^613) := (fast_letter s w).len_le
    have hbu : (bundleCodec s).len ≤ s.B (10^614) := (fast_bundle s w).len_le
    have hbp : s.B (peak - gap / 20) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have h614 : s.B (10^614) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h613 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^615)
    have hmul : s.B (10^615) * (4 * s.B (10^615)) + 1 ≤ s.B (10^620) := by
      have : 4 * s.B (10^615) ≤ s.B (10^616) :=
        s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ this) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
    have hsort1 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hsort2 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1 ≤ s.B (10^620) := by
        have h10 : 1 + (4 * 1 + s.B (10^615) + 3) + 2 ≤ 11 * s.B (10^615) := by omega
        have h11 : 11 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 11 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hl.trans h613) (h10.trans h11)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2 : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (bundleCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have hch15 : ch s ≤ s.B (10^615) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have hL15 : s.L ≤ s.B (10^615) := s.L_le_B_ten (by decide)
      have ha : (bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1 ≤ s.B (10^620) := by
        have h12 : 1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2 ≤ 15 * s.B (10^615) := by omega
        have h15 : 15 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 15 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hbu.trans h614) (h12.trans h15)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hstep_c : s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : s.B (10^620) + 1 ≤ s.B (10^621) :=
        s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          ((Nat.add_le_add (le_refl (10^620)) (ten_pow_pos 620)).trans
            (add_ten_pow_le (a := 620) (b := 620) (c := 621) (by decide) (by decide)))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 621) (c := 1010) (by decide) (by decide))
    have ht1 : (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hsd hsort2).trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have ht2 : (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hshd hshift2').trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have h1010 : s.B (10^1010) ≤ s.B (10^1011) := s.B_mono (ten_pow_le (by decide))
    have hp11 : 1 ≤ s.B (10^1011) := s.B_pos (10^1011)
    have hsort1' : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hsort1.trans h1010)
    have hshift1' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hshift2.trans h1010)
    have hstep' : s.B (peak - gap / 20) * (s.B (10^620) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hstep_c.trans h1010)
    calc
      (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) +
        (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) + 1) +
        ((s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) +
          (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) +
          s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1) + 1
          ≤ 10 * s.B (10^1011) := by omega
      _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
end Cargo
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  refine (fast_fin _).mono ?_
  calc
    (Nat.clog 2 (s.D + 1) + 3) * 3 ≤ (2 * s.L + 1 + 3) * 3 := by omega
    _ = 6 * s.L + 12 := by ring
    _ ≤ 18 * s.L := by have := s.L_pos; omega
    _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul (s.lit_le_B (ten_pow_le_horizon (a := 2) (by decide) |>.trans' (by decide)) le_rfl) le_rfl
    _ ≤ s.B (1 + 1000000) := by rw [← s.B_add]
    _ ≤ s.B (10^8) := s.B_mono (by
      calc
        1 + 1000000 ≤ 2 * 1000000 := by omega
        _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
        _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
        _ ≤ 10^8 := ten_pow_le (by decide))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos _
    calc
      s.L + (1 + s.B (10^8) + 1) + 1 ≤ 5 * s.B (10^8) := by omega
      _ ≤ s.B 1 * s.B (10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 10^8) := (s.B_add 1 (10^8)).symm
      _ ≤ s.B (10^9) := s.B_mono (le_trans (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))) (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by
    simp only [Nat.card_fin]
    have hn : s.n + 1 ≤ s.B 1 * s.n := by
      have h2 := s.two_le_B (i := 1) le_rfl
      have hp := s.n_pos
      nlinarith
    calc
      s.L * (s.n + 1) ≤ s.B 1000000 * (s.B 1 * s.B peak) := Nat.mul_le_mul le_rfl hn
      _ = s.B (1000000 + (1 + peak)) := by rw [← s.B_add, ← s.B_add]
      _ ≤ s.B (peak + 10^8) := s.B_mono (by
        have h7 : 1000000 + 1 ≤ 10^8 := by
          calc
            1000000 + 1 ≤ 2 * 1000000 := by omega
            _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
            _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
            _ ≤ 10^8 := ten_pow_le (by decide)
        calc
          1000000 + (1 + peak) = peak + (1000000 + 1) := by omega
          _ ≤ peak + 10^8 := Nat.add_le_add le_rfl h7))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by
    have h1 : s.B (10^9) ≤ s.B (peak + 10^8) :=
      s.B_mono ((ten_pow_le_peak (a := 9) (by decide)).trans (Nat.le_add_right _ _))
    have h2 : 1 ≤ s.B (peak + 10^8) := s.B_pos _
    calc
      s.B (10^9) + s.B (peak + 10^8) + 1 ≤ 3 * s.B (peak + 10^8) := by omega
      _ ≤ s.B 1 * s.B (peak + 10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 3 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + (peak + 10^8)) := (s.B_add 1 _).symm
      _ ≤ s.B (peak + 10^9) := s.B_mono (by
        have h9 : 1 + 10^8 ≤ 10^9 :=
          (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))).trans (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))
        rw [← Nat.add_assoc, Nat.add_comm 1 peak, Nat.add_assoc]
        exact Nat.add_le_add le_rfl h9))
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev Weight := Signed 0
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
public abbrev arity := s.B (10^600)
public abbrev Notes := Fin (arity s) → Box s × Amt s
public abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
public structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
public def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
public abbrev Data := Option s.Header × Payload s
public abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
public abbrev testBudget := s.B (10^700)
public abbrev arityGate := s.B 30000
public abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
public abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
public structure Packet where
  body : Payload s
  script : Script s
public def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
public instance : Finite (Packet s) := (packetCodec s).finite_dom
public instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by
    have h1 := s.B_pos (10^612)
    have h10 : s.B (10^610) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h11 : s.B (10^611) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h600 : s.B (10^600) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have hmul : s.B (10^612) * s.B (10^612) ≤ s.B (10^613) := s.B_mul_B_le_ten (by decide) (by decide)
    have h13 : s.B (10^612) ≤ s.B (10^613) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^613)
    have hmul2 : s.B (10^600) * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by
      have : s.B (10^611) + s.B (10^612) + 1 + 1 ≤ 4 * s.B (10^612) := by omega
      calc
        _ ≤ s.B (10^612) * (4 * s.B (10^612)) := Nat.mul_le_mul h600 this
        _ = 4 * (s.B (10^612) * s.B (10^612)) := by ring
        _ ≤ 4 * s.B (10^613) := Nat.mul_le_mul_left 4 hmul
    have hsp : span s = s.B (10^610) := rfl
    have har : arity s = s.B (10^600) := rfl
    have hmul2' : arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by rw [har]; exact hmul2
    have h12_13 : s.B (10^612) ≤ s.B (10^613) := h13
    have h10_13 : s.B (10^610) ≤ s.B (10^613) := h10.trans h13
    calc
      span s + (7 * 0 + 37 + (3 * (s.B (10^612) + 1) + arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) + 1) + 1) + 1
          ≤ 100 * s.B (10^613) := by omega
      _ ≤ s.B (10^615) := s.mul_B_le_ten ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by
    have h1 : 1 ≤ s.B (10^700) := s.B_pos (10^700)
    have h15 : s.B (10^615) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
    have h30 : s.B 30000 ≤ s.B (10^700) := s.B_mono (le_trans (by omega : 30000 ≤ 10^5) (ten_pow_le (by decide)))
    have hmul : testBudget s * (arityGate s + 1) ≤ 2 * s.B (10^701) := by
      change s.B (10^700) * (s.B 30000 + 1) ≤ _
      calc
        _ ≤ s.B (10^700) * (2 * s.B (10^700)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (s.B (10^700) * s.B (10^700)) := by ring
        _ ≤ 2 * s.B (10^701) := Nat.mul_le_mul_left 2 (s.B_mul_B_le_ten (a := 700) (b := 700) (c := 701) (by decide) (by decide))
    have h00 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^701) := s.B_pos (10^701)
    calc
      s.B (10^615) + testBudget s * (arityGate s + 1) + 1 ≤ 10 * s.B (10^701) := by omega
      _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by
    have h9 : s.B (10^9) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h1 : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    calc
      3 * s.B (10^9) + 1 + s.B (10^615) + 1 ≤ 10 * s.B (10^615) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
  have h1 : s.B (10^620) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
  have hp := s.B_pos (10^700)
  have h01 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
  calc
    _ ≤ 10 * s.B (10^701) := by
      have hmul : s.B (10^700) * s.B (10^700) ≤ s.B (10^701) := s.B_mul_B_le_ten (by decide) (by decide)
      nlinarith [s.B_pos (10^701)]
    _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    refine (requests_le s).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^710 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^710 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have h30 : arityGate s + arityGate s ≤ s.B 30001 := s.B_add_le (by omega) (by omega)
  exact (Nat.add_le_add h h30).trans (s.B_add_le (i := 1) (j := 30001) (k := 1000000) (by omega) (by omega))
public def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
public abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
public abbrev Plan := Seat s → Packet s
public abbrev Plans := s.pid → Plan s
public abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : s.B (10^710) + 1 ≤ s.B (10^711) :=
      s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide); have := ten_pow_pos 710; omega)
    refine (Nat.mul_le_mul h1 h2).trans (s.B_mul_le ?_)
    have hsub := Scale.peak_sub_gap_add_le (a := 15) (b := 10) (k := 10^712)
      (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
    have := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
    have : 1 ≤ 10^711 := ten_pow_pos _
    omega)
variable {s}
public def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
public def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
public def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
public def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
public def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
public def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
public def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
public def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
public def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
public def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
public structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
public def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
public def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
public def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
public def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
public abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
public def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
public def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
public abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
public def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
public def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    have hreq := requests_le s
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : arity s + (3 + requests s) ≤ s.B (10^711) := by
      have ha : s.B (10^600) ≤ s.B (10^710) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        s.B (10^600) + (3 + requests s) ≤ 5 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have hmul := (Nat.mul_le_mul h1 h2).trans (s.B_mul_le (k := peak - gap / 20 - 1) (by
      have hsub := Scale.peak_sub_gap_add_le (a := 20) (b := 10) (k := 10^712)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have hge : 1 ≤ peak - gap / 20 := by
        have := Nat.div_le_self gap 20
        have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
        rw [gap_eq, peak_eq]; omega
      have h10 := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
      have h2p : 2 ≤ 10^711 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
      have hstep : peak - gap / 10 + (1 + 10^711) + 1 ≤ peak - gap / 10 + 10^712 := by
        rw [Nat.add_assoc (peak - gap / 10) (1 + 10^711) 1]
        have : 1 + 10^711 + 1 = 10^711 + 2 := by omega
        rw [this]
        exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^711)) h2p).trans h10)
      omega))
    exact (Nat.add_le_add hmul le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
      have := Nat.div_le_self gap 20
      have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      rw [gap_eq, peak_eq]; omega))))
public def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
public def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
public def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
public abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
public def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
public def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    classical
    refine Eq.symm ?_
    trans (∑ p : Reqs s, if q = req x i v p then (1 : ℤ) else 0)
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : q = req x i v p <;> simp [h]
    · simp only [Fintype.sum_prod_type, req, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by by_cases h : q = request (tag (header x i a) b) (v a b) c <;> simp [h]
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  have h2 : (s.B (peak - gap / 10) + 1) * requests s ≤ 2 ^ s.B 1 := by
    have ha : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
        ((Nat.add_le_add ((Nat.sub_le peak _).trans peak_eq.le) le_rfl).trans
          (le_trans (by have := ten_pow_pos 1000; omega)
            (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
    have hb : requests s ≤ s.B (10^710) := requests_le s
    refine ((Nat.mul_le_mul ha hb).trans (s.B_mul_B_le_ten (a := 1001) (b := 710) (c := 1002) (by decide) (by decide))).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^1002 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^1002 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  calc
    s.N * ((s.B (peak - gap / 10) + 1) * requests s)
        ≤ 2 ^ s.L * 2 ^ s.B 1 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (s.B 1000000 + s.B 1) := (pow_add ..).symm
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
        ((s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)).trans (s.B_mono (by
          exact (by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))))
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
        s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
          ((Nat.add_le_add ((Nat.sub_le _ _).trans peak_eq.le) le_rfl).trans
            (le_trans (by have := ten_pow_pos 1000; omega) (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
      have hpos := s.B_pos (10^1001)
      calc
        (s.B (peak - gap / 10) + 1) * (2 * (0 + 6)) ≤ 12 * s.B (10^1001) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left 12 h1
        _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostVerify ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev queueNet := sorter (s.L + qh s) (Packet s)
public abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
public abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
public abbrev Star := Dir s → State s
public abbrev Site := s.Header × Star s
public abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
variable {s}
public def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)
open Classical in
public def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide
public abbrev States (s : Scale) := s.pid → State s
section
variable (x : s.Input) (i : s.Pin)
public def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)
public def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)
public def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)
theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩
theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm
theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => if_pos (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩
end
section
variable (s) (w : ℕ)
theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      have hqh : qh s ≤ s.B 2 := by
        rw [qh]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hdp : (queueNet s).depth + 1 ≤ s.B 3000000 := by
        have hsum : s.L + qh s ≤ s.B 1000001 :=
          (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (by omega) (by omega))
        have hsq : (s.L + qh s) ^ 2 ≤ s.B 2000002 :=
          (Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (by decide))
        exact (Nat.add_le_add (queue_depth s) le_rfl).trans
          ((Nat.add_le_add hsq le_rfl).trans (s.B_add_lit_le (by
            rw [horizon_eq]; exact ten_pow_pos 5000) (by decide)))
      have hinner : s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1 ≤
          s.B (peak - gap / 10 + 10^711) := by
        have h1 : s.B (10^710) + 1 ≤ s.B (10^710 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 10) * (s.B (10^710) + 1) ≤ s.B (peak - gap / 10 + 10^710 + 1) := by
          calc
            _ ≤ s.B (peak - gap / 10) * s.B (10^710 + 1) := Nat.mul_le_mul_left _ h1
            _ = s.B (peak - gap / 10 + (10^710 + 1)) := (s.B_add _ _).symm
            _ = s.B (peak - gap / 10 + 10^710 + 1) := by rw [← Nat.add_assoc]
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^710 + 10^710 ≤ 10^711 := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide)
          have hpos : 2 ≤ 10^710 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          rw [Nat.add_assoc (peak - gap / 10), Nat.add_assoc (peak - gap / 10)]
          exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^710)) hpos).trans h10)))
      have hq : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) ≤
          s.B (peak - gap / 40 - 2) := by
        refine (Nat.mul_le_mul hdp hinner).trans (s.B_mul_le ?_)
        have hk : 3000000 + 10^711 + 2 ≤ 10^800 := by
          have h3 : 3000002 ≤ 10^711 := (by omega : 3000002 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 711) (by decide))
          have h11 := add_ten_pow_le (a := 711) (b := 711) (c := 800) (by decide) (by decide)
          calc
            3000000 + 10^711 + 2 = 10^711 + 3000002 := by omega
            _ ≤ 10^711 + 10^711 := Nat.add_le_add le_rfl h3
            _ ≤ 10^800 := h11
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 10) (k := 3000000 + 10^711 + 2)
          (by decide) (by decide) (by decide) (by decide) hk
        have h2 : 2 ≤ peak - gap / 40 := by
          have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
          have hp : gap + 2 ≤ peak :=
            (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
              (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
          omega
        omega
      have h15 : s.B (peak - gap / 15) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 15) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have h30 : s.B (peak - gap / 30) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 30) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have hsub : 2 ≤ peak - gap / 40 := by
        have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
        have hp : gap + 2 ≤ peak :=
          (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
            (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
        omega
      have hsum1 : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
          s.B (peak - gap / 30) + 1 ≤ s.B (peak - gap / 40 - 1) := by
        have hpos : 1 ≤ s.B (peak - gap / 40 - 2) := s.B_pos _
        calc
          _ ≤ 3 * s.B (peak - gap / 40 - 2) := by omega
          _ ≤ s.B 1 * s.B (peak - gap / 40 - 2) := Nat.mul_le_mul_right _
            (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
          _ = s.B (1 + (peak - gap / 40 - 2)) := (s.B_add 1 _).symm
          _ ≤ s.B (peak - gap / 40 - 1) := s.B_mono (by omega)
      calc
        s.B (peak - gap / 15) +
            (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
              s.B (peak - gap / 30) + 1) + 1
            ≤ s.B (peak - gap / 40 - 1) + s.B (peak - gap / 40 - 1) + 1 := by
              have := s.B_mono (show peak - gap / 40 - 2 ≤ peak - gap / 40 - 1 by omega)
              omega
        _ ≤ 3 * s.B (peak - gap / 40 - 1) := by have := s.B_pos (peak - gap / 40 - 1); omega
        _ ≤ s.B 1 * s.B (peak - gap / 40 - 1) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (1 + (peak - gap / 40 - 1)) := (s.B_add 1 _).symm
        _ = s.B (peak - gap / 40) := congrArg s.B (by omega))
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    have hL1 : s.L + 1 ≤ s.B 1000001 := s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hst : s.B (peak - gap / 40) + 1 ≤ s.B (peak - gap / 40 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hpi : (s.L + 1) * (s.B (peak - gap / 40) + 1) ≤ s.B (peak - gap / 40 + 1000002) :=
      (Nat.mul_le_mul hL1 hst).trans (s.B_mul_le (by omega))
    have hsub := Scale.peak_sub_gap_add_le (a := 50) (b := 40) (k := 1000004)
      (by decide) (by decide) (by decide) (by decide)
      ((by omega : 1000004 ≤ 10^7).trans (ten_pow_le (by decide)))
    have hhdr : s.B (10^9) ≤ s.B (peak - gap / 40 + 1000002) := s.B_mono (by
      have hg : gap / 40 ≤ 10^900 := (Nat.div_le_self gap 40).trans gap_eq.le
      have hp : 10^900 + 10^900 ≤ peak := by
        rw [peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      have h9 : 10^9 ≤ 10^900 := ten_pow_le (a := 9) (b := 900) (by decide)
      have hsub9 : 10^900 ≤ peak - gap / 40 := Nat.le_sub_of_add_le ((Nat.add_le_add_left hg (10^900)).trans hp)
      exact (h9.trans hsub9).trans (Nat.le_add_right _ _))
    calc
      s.B (10^9) + (s.L + 1) * (s.B (peak - gap / 40) + 1) + 1
          ≤ 3 * s.B (peak - gap / 40 + 1000002) := by
            have := s.B_pos (peak - gap / 40 + 1000002); omega
      _ ≤ s.B 1 * s.B (peak - gap / 40 + 1000002) := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) le_rfl)
      _ = s.B (peak - gap / 40 + 1000003) := by rw [← s.B_add, Nat.add_comm 1, Nat.add_assoc]
      _ ≤ s.B (peak - gap / 50) := s.B_mono (by omega))
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  have h1 := (fast_state s 0).len_le
  have hpos : 0 < gap / 40 := by
    rw [gap_eq]
    have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
    have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
    exact lt_of_lt_of_le (ten_pow_pos 898) (h10.trans hdiv)
  have hgp : gap / 40 ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  calc
    2 * (stateCodec s).len ≤ s.B 1 * s.B (peak - gap / 40) :=
      Nat.mul_le_mul (s.two_le_B le_rfl) h1
    _ = s.B (1 + (peak - gap / 40)) := (s.B_add 1 _).symm
    _ < s.B peak := s.B_strictMono (by
      have h2 : 2 ≤ gap / 40 := by
        rw [gap_eq]
        have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
        have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
        exact ((by decide : 2 ≤ 10^1).trans (ten_pow_le (a := 1) (b := 898) (by decide))).trans (h10.trans hdiv)
      omega)
theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    have hqh : qh s ≤ s.B 2 := by
      rw [qh]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hdp : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B 3000000 := by
      have hsum : s.L + qh s ≤ s.B 1000001 :=
        (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (i := 1000000) (j := 2) (k := 1000001) (by omega) (by omega))
      exact (sorter_depth (s.L + qh s) (Packet s)).trans
        ((Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (i := 1000001) (d := 2) (k := 3000000) (by omega)))
    have hlen : (packetCodec s).len ≤ s.B (10^710) := (fast_packet s w).len_le
    have hbp : s.B (peak - gap / 10) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have hk1 : 0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2 ≤ s.B (10^711) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        _ ≤ 18 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 18) (a := 710) (c := 711)
          ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)
    have hk2 : (packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1 ≤
        s.B (10^713) :=
      (Nat.add_le_add (Nat.mul_le_mul hlen hk1) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 710) (b := 711) (c := 713) (by decide) (by decide))
    have hterm : s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1 ≤
        s.B (10^1010) :=
      (Nat.add_le_add (Nat.mul_le_mul hbp hk2) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 713) (c := 1010) (by decide) (by decide))
    have hlin : s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) ≤ s.B (10^1010) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      have ha : (packetCodec s).len * (0 + 0 + 2) + 1 ≤ s.B (10^711) := by
        calc
          _ ≤ 3 * s.B (10^710) := by omega
          _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 3) (a := 710) (c := 711)
            ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      exact (Nat.mul_le_mul hbp ha).trans
        (s.B_mul_B_le_ten (a := 1000) (b := 711) (c := 1010) (by decide) (by decide))
    have hdp_big : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B (10^1010) :=
      hdp.trans (s.B_mono ((by omega : 3000000 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 1010) (by decide))))
    have hmul : (sorter (s.L + qh s) (Packet s)).depth *
        (s.B (peak - gap / 10) *
          ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) ≤
        s.B (10^1011) :=
      (Nat.mul_le_mul hdp_big hterm).trans
        (s.B_mul_B_le_ten (a := 1010) (b := 1010) (c := 1011) (by decide) (by decide))
    have hm10 : s.B (10^1010) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1010) (b := 1020) (by decide))
    have hm11 : s.B (10^1011) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1011) (b := 1020) (by decide))
    have hpos : 1 ≤ s.B (10^1020) := s.B_pos (10^1020)
    have hsum :
        s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          (sorter (s.L + qh s) (Packet s)).depth *
            (s.B (peak - gap / 10) *
              ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) +
          1 +
          s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          1 +
          s.B (10^1020) +
          1 ≤
        7 * s.B (10^1020) := by omega
    exact hsum.trans (s.mul_B_le_ten (m := 7) (a := 1020) (c := 1030)
      ((by decide : 7 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)))
theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by
      have h1 : s.B (10^1030) + s.B (10^1020) ≤ s.B (10^1031) :=
        s.B_add_B_le_ten (a := 1030) (b := 1020) (c := 1031) (by decide) (by decide)
      have hpos : 1 ≤ s.B (10^1031) := s.B_pos _
      have h2 : s.B (10^1031) + s.B (10^1031) ≤ s.B (10^1100) :=
        s.B_add_B_le_ten (a := 1031) (b := 1031) (c := 1100) (by decide) (by decide)
      omega)
end
public def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false
theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega
public def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩
theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dif_pos (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]
public def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩
theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dif_neg, dif_neg]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _
public def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))
public def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)
theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _
theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..
public def hot (s : Scale) : s.Cables := fun _ _ => true
theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h
open Classical in
public def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u
public def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)
theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, if_neg (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)
theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  if_pos rfl
theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, if_neg e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩
theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _
theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      have hpin := s.pin_len
      have hcab := s.cables_len.le
      have hinv := (s.fast_invocCodec (w := 0)).len_le
      have h1 : s.B (peak + 10^9) ≤ s.B (10^1001) := s.B_mono (by
        rw [peak_eq]; exact add_ten_pow_le (a := 1000) (b := 9) (c := 1001) (by decide) (by decide))
      have h2 : s.B (peak - gap / 50) ≤ s.B (10^1001) := s.B_mono (by
        exact ((Nat.sub_le _ _).trans peak_eq.le).trans (ten_pow_le (a := 1000) (b := 1001) (by decide)))
      have h3 : s.B (10^1100) ≤ s.B (10^1100) := le_rfl
      have h4 : s.B (10^1001) ≤ s.B (10^1100) := s.B_mono (ten_pow_le (a := 1001) (b := 1100) (by decide))
      have h5 : s.invocCodec.len ≤ s.B (10^1100) := hinv.trans (h1.trans h4)
      have h6 : s.cablesCodec.len ≤ s.B (10^1100) := hcab.trans (by
        calc
          s.L * s.n = s.B (1000000 + peak) := (s.B_add _ _).symm
          _ ≤ s.B (10^1100) := s.B_mono (by
            rw [peak_eq]
            have : 1000000 ≤ 10^1000 := (by omega : 1000000 ≤ 10^6).trans (ten_pow_le (a := 6) (b := 1000) (by decide))
            exact (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide)).trans' (by omega)
              |>.trans (ten_pow_le (a := 1001) (b := 1100) (by decide))))
      have h7 : s.pinCodec.len ≤ s.B (10^1100) := hpin.trans (by
        have hL := s.L_le_B_ten (c := 1000) (by decide)
        calc
          2 * s.L + 1 ≤ 3 * s.B (10^1000) := by have := s.B_pos (10^1000); omega
          _ ≤ s.B (10^1100) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide))
      have h8 : s.B 50 ≤ s.B (10^1100) := s.B_mono (le_trans (by decide : 50 ≤ 10^2) (ten_pow_le (a := 2) (b := 1100) (by decide)))
      have h2' : s.B (peak - gap / 50) ≤ s.B (10^1100) := h2.trans h4
      have hpos : 1 ≤ s.B (10^1100) := s.B_pos (10^1100)
      have hsum : s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) +
          (0 + (s.B (peak - gap / 50) + s.B (10^1100) + s.invocCodec.len * (0 + 2) + 2)) + 1 ≤
          12 * s.B (10^1100) := by omega
      exact hsum.trans (s.mul_B_le_ten (m := 12) (a := 1100) (c := 1200)
        ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)))
public def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩
public def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩
theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))
theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm
private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z
private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)
theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
public def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
public def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
public def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
public abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
public def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
public structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)
namespace Faithful
variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by
    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))
end Faithful
end Jobs
namespace Recut
 public structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
public abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
public abbrev length (C : Capsule Key Packet b) := C.index.val+1
public abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
public instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
public def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
public def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => simp [Jobs.total]
  | some a => change (Multiset.map f {a}).sum = f a; simp
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))
variable [LinearOrder I] [LinearOrder (Option α)]
theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, if_neg (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, if_pos (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]
theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]
end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
variable {flavor : Flavor} [Working flavor]
open Codec
variable {s : Scale}
public structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)
namespace Sim
variable {A : Soup s} (S : Sim A)
public def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (s.B_mono (ten_pow_le (by decide))))) c)
theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)
section
variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))
public def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by omega : 600 ≤ 610))))⟩)
theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl
theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (fun h => hb ⟨_, h.symm⟩)
theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        have hc := S.data.coord_fast.len_le
        refine (Nat.add_le_add (Nat.mul_le_mul hc le_rfl) le_rfl).trans ?_
        exact (Nat.add_le_add (s.B_mul_B_le_ten (a := 600) (b := 600) (c := 601) (by decide) (by decide)) le_rfl).trans
          ((Nat.add_le_add_right (s.B_mono (ten_pow_le (a := 601) (b := 602) (by decide))) _).trans
            (s.B_add_B_le_ten (a := 602) (b := 600) (c := 610) (by decide) (by decide))))
    · exact ((r.dst_easy j).patch _).mono (s.B_mono (ten_pow_le (by decide)))
  · exact (r.amount_easy j).mono (s.B_mono (ten_pow_le (by decide)))
end
public def rowEm := Classical.choice S.data.charge_emits.pad
public def extEm := Classical.choice S.data.ext_emits.pad
public def unit : Weight := ⟨1, le_rfl⟩
public def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)
theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]
public def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩
public def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v
public def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))⟩
public def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (s.B_mono (ten_pow_le (by decide))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r
public def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row
theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e
theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)
public def base (s : Scale) : s.pid := fun _ => false
public def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  refine S.small.trans ?_
  rw [Scale.N, span]
  have h1 : s.B (peak - gap / 10) ≤ 2 ^ s.B 1 := by
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have hsub : peak - gap / 10 ≤ s.T := s.lit_le_T ((Nat.sub_le _ _).trans peak_le_horizon)
      exact (Nat.mul_le_mul_right s.T hsub).trans
        ((pow_two s.T).symm.le.trans (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide)))).le))
  have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
    s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
  have h610 : s.B 1000001 ≤ s.B (10^610) :=
    s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))
  have hL_eq : s.L = s.B 1000000 := rfl
  rw [hL_eq]
  exact (Nat.mul_le_mul_left (2 ^ s.B 1000000) h1).trans
    ((Nat.pow_add 2 (s.B 1000000) (s.B 1)).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans hsum h610)))⟩
public def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  refine i.isLt.le.trans ?_
  rw [Scale.D_eq_two_pow]
  have h1 : 2 * s.L + 1 ≤ s.B 1000001 := by
    calc
      2 * s.B 1000000 + 1 ≤ 3 * s.B 1000000 := by have := s.B_pos 1000000; omega
      _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B 1000001 := (s.B_add 1 1000000).symm
  have hp : 1 ≤ 2 ^ (2 * s.L) := Nat.pow_pos (by decide)
  calc
    2 ^ (2 * s.L) + 1 ≤ 2 ^ (2 * s.L + 1) := by rw [pow_succ']; omega
    _ ≤ 2 ^ s.B 1000001 := Nat.pow_le_pow_right (by decide) h1
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
      (s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (by decide))))⟩
public def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)
public def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b
private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (s.B_mono (ten_pow_le (by decide))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by
      have hspan : span s = s.B (10^610) := rfl
      have harity : arity s = s.B (10^600) := rfl
      rw [hspan, harity]
      have h1 : s.B (10^610) + 2 ≤ s.B (10^611) := by
        have hp : 1 ≤ s.B (10^610) := s.B_pos (10^610)
        calc
          _ ≤ 3 * s.B (10^610) := by omega
          _ ≤ s.B (10^611) := s.mul_B_le_ten (m := 3) (a := 610) (c := 611)
            ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      have h2 : s.B (10^600) + 3 ≤ s.B (10^611) := by
        have hm := s.B_mono (ten_pow_le (a := 600) (b := 610) (by decide))
        have hp : 1 ≤ s.B (10^610) := s.B_pos (10^610)
        calc
          _ ≤ 4 * s.B (10^610) := by omega
          _ ≤ s.B (10^611) := s.mul_B_le_ten (m := 4) (a := 610) (c := 611)
            ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      exact (Nat.mul_le_mul h1 h2).trans
        (s.B_mul_B_le_ten (a := 611) (b := 611) (c := 620) (by decide) (by decide))))
theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (s.B_mono (ten_pow_le (by decide)))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (s.B_mono (ten_pow_le (by decide)))⟩
theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      have hpid : s.pidCodec.len ≤ s.B (10^7) := s.pid_len.le.trans (s.L_le_B_ten (by decide))
      have h1 : s.B (10^7) ≤ s.B (10^620) := s.B_mono (ten_pow_le (by decide))
      have hp := s.B_pos (10^620)
      calc
        _ ≤ 10 * s.B (10^620) := by omega
        _ ≤ s.B (10^630) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by
        rw [Nat.mul_zero, Nat.zero_add]
        exact s.B_mono (ten_pow_le (a := 610) (b := 630) (by decide)))
theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
    have h600 : s.B (10^600) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 600) (b := 630) (by decide))
    have h620 : s.B (10^620) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 620) (b := 630) (by decide))
    have h9 : s.B (10^9) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 9) (b := 630) (by decide))
    have hp := s.B_pos (10^630)
    have hmul : s.B (10^630) * s.B (10^630) ≤ s.B (10^631) :=
      s.B_mul_B_le_ten (a := 630) (b := 630) (c := 631) (by decide) (by decide)
    have hsq : s.B (10^630) ≤ s.B (10^631) := s.B_mono (ten_pow_le (a := 630) (b := 631) (by decide))
    have hp1 := s.B_pos (10^631)
    nlinarith [s.mul_B_le_ten (m := 100) (a := 631) (c := 700)
      ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)])
public structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script
theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s :=
    ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) |> fun h =>
      s.lit_le_B h (by omega : 1 ≤ 30000)
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩
namespace Session
variable {S} (J : S.Session)
public def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩
public def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩
theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩
theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩
theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)
public abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)
public def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))
variable (i : s.Pin)
theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩
theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j
open Recut
theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl
theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)
variable (a : Tape A)
theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h
theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c
theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb
public def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val
theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]
theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega
public def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)
theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _
public abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}
theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact if_pos a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (if_neg h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩
theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]
end Session
end Sim
theorem stepFlavor : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
theorem assemblyStep :
    HostDiagonal := stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

theorem OMA.solution : OMA.R_mo_222130_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep
