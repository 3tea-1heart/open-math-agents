import OMAReductions.R_oeis_a159629_R1_H2_R1

-- Reduction oeis-a159629.R1.H2.R1.H1.R1 of step oeis-a159629.R1.H2.R1.H1
-- Credit: @billylubanski

-- Written with Codex (gpt-6.3-astra) for @billylubanski.

/-!
# Two finite matching tests for the inner square-block condition

Source: https://oeis.org/A159629 (V. Shevelev). We use the statement
by @max-otc and reductions oeis-a159629.R1 and oeis-a159629.R1.H2.R1.
Arithmetic and the bitset idea are adapted from the proof of
oeis-a159629.R1.H2.R1.H2 by @billylubanski (PR #261575).
The upper-crossing construction is adapted from the last_short_block
lemma in the parent. The scaling argument is credited below.

Let a block at k consist of the inputs from k²+1 to (k+1)².
A match from rank u to rank v places their colors in order in
(u²,v²]. The left boundary itself has no color constraint.

* H1 only asks about individual blocks. After a short upper match
  there must be another short upper match or a failure of a wider fit.
* H2 only tests accessible lower short matches. Compare matching a
  word and matching it with its first block deleted, starting both at
  the same output. Their minimum endpoints must eventually agree.

Theorem criterion proves equivalence, including both converses.
The first loss of a second rank forces the deletion comparison.
If no second rank is lost, the last drop from the doubled boundary
leaves a path of ranks 2k-1, which H1 excludes.

For the opposite direction of research, uniform_barrier and four_strips
give necessary tests starting at input 79². A counterexample to even
one of these tests would refute the step, and hence the original
conjecture by the necessity theorems in the two ancestor reductions.
No infinite test is assumed to have passed.
-/

namespace OMA.R_oeis_a159629_R1_H2_R1_H1_R1
open OMA.S_oeis_a159629

/-- After a block fitting from rank 2k to 2k+1, some later block
either fits from 2j to 2j+1 or fails even from 2j-1 to 2j+1.
Each comparison here uses only a single block. -/
def H1 : Prop :=
  ∀ k : ℕ, 47 ≤ k →
    (∃ g : ℕ → ℕ, (2*k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) →
    ∃ j > k,
      (∃ g : ℕ → ℕ, (2*j)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j+1)^2 ∧
        ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∨
      ¬ (∃ g : ℕ → ℕ, (2*j-1)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j+1)^2 ∧
        ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))

/-- Only test blocks that can be traversed from rank 2j-1 to 2j
after a compatible prefix. Start at the SAME value (2j)^2, either
just before this block or just after it. At some later square the
least possible endpoints must agree. The two starts have the same
output, and differ by a whole block on the input side. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∃ p : ℕ → ℕ, 4 ≤ p 1 ∧ p (j^2) ≤ (2*j-1)^2 ∧
      ∀ i, 1 ≤ i → i < j^2 → p i < p (i+1) ∧ c (p (i+1)) = c (i+1)) →
    (∃ g : ℕ → ℕ, (2*j-1)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j)^2 ∧
      ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) →
    ∃ m > j+1, ∃ f : ℕ → ℕ, (2*j)^2 ≤ f (j^2) ∧
      (∀ i, j^2 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1)) ∧
      ∀ v : ℕ → ℕ, (2*j)^2 ≤ v ((j+1)^2) →
        (∀ i, (j+1)^2 ≤ i → i < m^2 → v i < v (i+1) ∧ c (v (i+1)) = c (i+1)) →
        f (m^2) ≤ v (m^2)

section Arithmetic

-- Scaling proof by @Geespe, adapted from @anywheredoor.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a159629.R1.lean#L26-L96 (via LTS Wiki)
private theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  have hs : {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}.Nonempty :=
    ⟨4, represents_four n⟩
  exact Nat.sInf_mem hs

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

private theorem arithmetic : OMA.R_oeis_a159629_R1_H2_R1.H2 := by
  refine ⟨c_four_mul, ?_⟩
  intro x hx
  constructor
  · intro hc
    have rep := represents_c x
    rw [hc] at rep
    obtain ⟨f, hf⟩ := rep
    exact ⟨f 0, by simpa using hf.symm⟩
  · rintro ⟨r, hr⟩
    have hle : c x ≤ 1 := c_le ⟨fun _ => r, by simpa using hr.symm⟩
    have hne : c x ≠ 0 := by
      intro hz
      have rep := represents_c x
      rw [hz] at rep
      obtain ⟨f, hf⟩ := rep
      simp at hf
      omega
    omega


end Arithmetic

/-- Soundness of concatenating checkpoints for a one-pass match. -/
private theorem assemble (table : ℕ → ℕ) (scan : ℕ → ℕ → ℕ → ℕ) (cut : ℕ → ℕ)
    (ble : ∀ x y : ℕ, x ≤ 23716 → y ≤ 23716 →
      (∀ k : Fin 4, (table k).testBit x = (table k).testBit y) → c x ≤ c y)
    (zero : ∀ b w, scan b w 0 = b)
    (step : ∀ b w n, scan b w (n+1) =
      if ∀ k : Fin 4, (table k).testBit (scan b w n+1) = (table k).testBit (w+n+1)
      then scan b w n+1 else scan b w n)
    (checked : ∀ r : Fin 196, scan (cut r) (4900 + 96*r.val) 96 = cut (r.val+1))
    (short : scan 2209 8836 189 = 2304)
    (h0 : cut 0 = 1225) (hlast : cut 196 = 6241) :
    (∃ g : ℕ → ℕ, (2*47)^2 ≤ g (47^2) ∧ g ((47+1)^2) ≤ (2*47+1)^2 ∧
      ∀ i, 47^2 ≤ i → i < (47+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∧
    (∃ g : ℕ → ℕ, 4900 ≤ g 1225 ∧ g 6241 ≤ 23716 ∧
      ∀ i, 1225 ≤ i → i < 6241 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) := by
  let state := fun (a z b w : ℕ) => a ≤ b ∧ b ≤ w ∧
    ∃ g : ℕ → ℕ, z ≤ g a ∧ g b ≤ w ∧
      ∀ i, a ≤ i → i < b → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)
  have init (a z : ℕ) (haz : a ≤ z) : state a z a z :=
    ⟨le_rfl, haz, fun _ => z, le_rfl, le_rfl, fun _ hi hi' => False.elim (by omega)⟩
  have advance (a z b w : ℕ) (h : state a z b w) (n : ℕ) :
      w+n ≤ 23716 → state a z (scan b w n) (w+n) := by
    induction n with
    | zero => rw [zero]; exact fun _ => h
    | succ n ih =>
      intro hn
      let s := scan b w n
      obtain ⟨ha, hw, f, hf, hf', fs⟩ := ih (by omega)
      rw [step]
      change state a z
        (if ∀ k : Fin 4, (table k).testBit (s+1) = (table k).testBit (w+n+1)
          then s+1 else s) (w+n+1)
      change a ≤ s at ha
      change s ≤ w+n at hw
      change f s ≤ w+n at hf'
      split
      next same =>
        refine ⟨by omega, by omega, fun t => if t ≤ s then f t else w+n+1,
          by simpa only [if_pos ha] using hf, by simp, ?_⟩
        intro i hi hi'
        dsimp only
        by_cases hlt : i < s
        · rw [if_pos hlt.le, if_pos (show i+1 ≤ s by omega)]
          exact fs i hi hlt
        have he : i = s := by omega
        subst i
        rw [if_pos le_rfl, if_neg (show ¬ s+1 ≤ s by omega)]
        exact ⟨by omega, le_antisymm
          (ble _ _ hn (by omega) (fun k => (same k).symm))
          (ble _ _ (by omega) hn same)⟩
      next => exact ⟨ha, by omega, f, hf, by omega, fs⟩
  have left := advance 2209 8836 2209 8836 (init _ _ (by decide)) 189 (by decide)
  rw [short] at left
  have walk (n : ℕ) (hn : n ≤ 196) : state 1225 4900 (cut n) (4900 + 96*n) := by
    induction n with
    | zero =>
      rw [h0]
      exact init _ _ (by decide)
    | succ n ih =>
      have h := advance _ _ _ _ (ih (by omega)) 96 (by omega)
      have hs : scan (cut n) (4900 + 96*n) 96 = cut (n+1) := checked ⟨n, by omega⟩
      rw [hs] at h
      rwa [show 4900 + 96*(n+1) = 4900 + 96*n + 96 by omega]
  have right := walk 196 le_rfl
  rw [hlast] at right
  exact ⟨left.2.2, right.2.2⟩

/- Verify two finite matches from the definition of c. Adapted from
@billylubanski's proof of oeis-a159629.R1.H2.R1.H2. Bit n of row k
records representability by k squares (zeros allowed). The scan reads
candidate outputs in order, consuming the next input if colors agree.
The hexadecimal integer is a table of 197 checkpoints, least significant
16-bit word first. Every transition of 96 candidate outputs is checked
in the kernel. No theorem about the distribution of sums of squares
or precomputed color table is assumed. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem finite_matches :
    (∃ g : ℕ → ℕ, (2*47)^2 ≤ g (47^2) ∧ g ((47+1)^2) ≤ (2*47+1)^2 ∧
      ∀ i, 47^2 ≤ i → i < (47+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∧
    (∃ g : ℕ → ℕ, 4900 ≤ g 1225 ∧ g 6241 ≤ 23716 ∧
      ∀ i, 1225 ≤ i → i < 6241 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) := by
  let addSq := fun (bits : ℕ) (m : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) bits (fun a prev => prev ||| (bits <<< (a+1)^2)) m
  have spec (bits m n : ℕ) : (addSq bits m).testBit n = true ↔
      ∃ a ≤ m, a^2 ≤ n ∧ bits.testBit (n-a^2) = true := by
    induction m with
    | zero => simp [addSq]
    | succ m ih =>
      change (addSq bits m ||| (bits <<< (m+1)^2)).testBit n = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨a, ha, h⟩ | h)
        · exact ⟨a, ha.trans (Nat.le_succ _), h⟩
        · exact ⟨m+1, le_rfl, h⟩
      · rintro ⟨a, ha, h⟩
        rcases lt_or_eq_of_le ha with hl|rfl
        · exact Or.inl ⟨a, by omega, h⟩
        · exact Or.inr h
  let table := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ t => addSq t 154) k
  have th (k n : ℕ) (hn : n ≤ 23716) :
      (table k).testBit n = true ↔ ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n := by
    induction k generalizing n with
    | zero =>
      change (1 : ℕ).testBit n = true ↔ _
      rw [show 1 = (2 : ℕ)^0 by decide, Nat.testBit_two_pow]
      simp
    | succ k ih =>
      change (addSq (table k) 154).testBit n = true ↔ _
      rw [spec]
      constructor
      · rintro ⟨a, _, hle, hbit⟩
        obtain ⟨f, hf⟩ := (ih (n-a^2) (by omega)).mp hbit
        refine ⟨Fin.cons a f, ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]
        omega
      · rintro ⟨f, hf⟩
        rw [Fin.sum_univ_succ] at hf
        have hb : (f 0)^2 ≤ 23716 := by omega
        refine ⟨f 0, by nlinarith, by omega, (ih _ (by omega)).mpr ?_⟩
        refine ⟨fun i => f i.succ, ?_⟩
        change (∑ i : Fin k, (f i.succ)^2) = n - (f 0)^2
        omega
  have ble (x y : ℕ) (hx : x ≤ 23716) (hy : y ≤ 23716)
      (he : ∀ k : Fin 4, (table k).testBit x = (table k).testBit y) : c x ≤ c y := by
    by_cases h : c y < 4
    · have hy' := (th _ _ hy).mpr (represents_c y)
      have hx' := (he ⟨c y,h⟩).trans hy'
      exact Nat.sInf_le ((th _ _ hx).mp hx')
    · exact (c_le_four x).trans (by omega)
  let scan := fun (a z n : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) a (fun i v =>
      if ∀ k : Fin 4, (table k).testBit (v+1) = (table k).testBit (z+i+1)
      then v+1 else v) n
  let packed : ℕ := 0x18611831180117ce17c317c317bf1792176a173e172817281721170216db16b1168f168f168f16801655162315f815f815f815db15b91589156615631563153e151e14f614d314d014d014be14921465143f143f143f1434140413d613ae1376134413231323132112f612d412aa1298129812861261123b1210120f120f11f611d011a41188118811881163113611041103110110e610bb1092108010801074104c10220fff0fff0ff60fcd0fa30f800f800f740f4e0f2b0f040f030f030ede0eb40e8d0e880e7e0e5b0e3b0e100e0f0e0f0de40dbe0d980d980d980d740d410d230d230d0e0ce60cc30cb00cb00c940c690c400c3f0c360c120beb0bd00bd00bbe0b950b640b630b5b0b2c0b090af80af80adb0aae0a8f0a8f0a810a560a280a280a2009f209c409c309c309920964096009510926090008ff08f308cb08a008a00883085b08430843082307fa07e807e807c30790076607380738071306ee06e306d606b306900690066b0641063f0626060305f005e305ba05a3058e05690558054a052404fb04c9
  let cut := fun r : ℕ => (packed >>> (16*r)) % 65536
  have checked : ∀ r : Fin 196,
      scan (cut r) (4900 + 96*r.val) 96 = cut (r.val+1) := by
    unfold scan cut packed table addSq
    decide +kernel
  have short : scan 2209 8836 189 = 2304 := by
    unfold scan table addSq
    decide +kernel
  refine assemble table scan cut ble (fun _ _ => rfl) (fun _ _ _ => rfl) checked short ?_ ?_
  · unfold cut packed
    decide +kernel
  · unfold cut packed
    decide +kernel


/-- Finite block witnesses concatenate even if the endpoint is below
the next starting value. The join itself keeps the earlier value. -/
private theorem chain (y : ℕ → ℕ)
    (blocks : ∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ f : ℕ → ℕ, (y a)^2 ≤ f (a^2) ∧ f (b^2) ≤ (y b)^2 ∧
      ∀ i, a^2 ≤ i → i < b^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨fun _ => (y a)^2, le_rfl, le_rfl, fun _ h h' => False.elim (by omega)⟩
  | succ b hb ih =>
    obtain ⟨p, hp, hp', ps⟩ := ih
    obtain ⟨q, hq, hq', qs⟩ := blocks b (by omega)
    have ab := Nat.pow_le_pow_left hb 2
    have bb : b^2 < (b+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self b) (by decide)
    refine ⟨fun i => if i ≤ b^2 then p i else q i, by simpa only [if_pos ab] using hp,
      by simpa only [if_neg bb.not_ge] using hq', ?_⟩
    intro i hi hi'
    dsimp only
    by_cases hi₁ : i < b^2
    · rw [if_pos hi₁.le, if_pos (show i+1 ≤ b^2 by omega)]
      exact ps i hi hi₁
    obtain ⟨hlt, hc⟩ := qs i (by omega) hi'
    rw [if_neg (show ¬ i+1 ≤ b^2 by omega)]
    refine ⟨?_, hc⟩
    split
    · have he : i = b^2 := by omega
      subst i
      exact (hp'.trans hq).trans_lt hlt
    · exact hlt

/-- A match of the square color is a square. Thus a positive
clearance at a square input is at least one whole rank. -/
private theorem clearance (x k r : ℕ) (hk : 1 ≤ k)
    (hc : c x = c (k^2)) (hx : r^2 < x) : (r+1)^2 ≤ x := by
  have ht := (arithmetic.2 (k^2) (by positivity)).mpr ⟨k,rfl⟩
  obtain ⟨s, hs⟩ := (arithmetic.2 x (by omega)).mp (hc.trans ht)
  rw [hs] at hx ⊢
  exact Nat.pow_le_pow_left (show r+1 ≤ s from by nlinarith) 2


/-- A second lost rank is impossible if the block-deletion test holds.
Use the FIRST second loss. A competing match starting one square higher
must then remain strictly higher at every subsequent square, contradicting
the test on the two starts with common output (2j)^2. -/
private theorem shallow (two : H2) (y : ℕ → ℕ) (h1 : y 1 = 2)
    (hy : ∀ k ≥ 1, y k < y (k+1) ∧ y k ≤ 2*k)
    (blocks : ∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))
    (no : ¬ ∃ k ≥ 1, y k < 2*k ∧ ∃ g : ℕ → ℕ,
      (y k+1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) :
    ∀ n ≥ 1, 2*n-1 ≤ y n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ j hj ih =>
    by_contra deep
    have hinc := (hy j hj).1
    have hyj : y j = 2*j-1 := by omega
    have hyj' : y (j+1) = 2*j := by omega
    obtain ⟨p, hp, hpend, ps⟩ := chain y blocks 1 j le_rfl hj
    rw [h1, one_pow] at hp
    rw [hyj] at hpend
    simp only [one_pow] at ps
    have block := blocks j hj
    rw [hyj, hyj'] at block
    obtain ⟨m, hm, f, start, steps, catches⟩ := two j hj ⟨p, hp, hpend, ps⟩ block
    have below (k : ℕ) (hk : j ≤ k) : y k < 2*k := by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ihk =>
        by_contra hh
        refine no ⟨k, by omega, ihk, fun i => 4*i, ?_, ?_, ?_⟩
        · have h := Nat.pow_le_pow_left (show y k+1 ≤ 2*k by omega) 2
          nlinarith
        · have h := Nat.pow_le_pow_left (show 2*(k+1) ≤ y (k+1) by omega) 2
          nlinarith
        · exact fun i _ _ => ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (by decide : 0 < 4), c_four_mul _⟩
    have above (k : ℕ) (hk : j ≤ k) : k ≤ m → (y k+1)^2 ≤ f (k^2) := by
      induction k, hk using Nat.le_induction with
      | base => intro _; rwa [show y j+1 = 2*j by omega]
      | succ k hk ihk =>
        intro hkm
        have lo := Nat.pow_le_pow_left hk 2
        have hi := Nat.pow_le_pow_left hkm 2
        have strict : (y (k+1))^2 < f ((k+1)^2) := by
          by_contra! hbad
          exact no ⟨k, by omega, below k hk, f, ihk (by omega), hbad,
            fun i hi₁ hi₂ => steps i (lo.trans hi₁) (hi₂.trans_le hi)⟩
        have lt : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
        have hc := (steps ((k+1)^2-1) (by omega) (by omega)).2
        rw [Nat.sub_add_cancel (show 1 ≤ (k+1)^2 by omega)] at hc
        exact clearance _ _ _ (by omega : 1 ≤ k+1) hc strict
    obtain ⟨v, hv, hend, vs⟩ := chain y blocks (j+1) m (by omega) hm.le
    rw [hyj'] at hv
    have absurd := (above m (by omega) le_rfl).trans ((catches v hv vs).trans hend)
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_self (y m)) (by decide : 2 ≠ 0)).not_ge absurd


/-- In the absence of a spare square, the last time y k = 2k
is a short block. After that time the only possible rank is 2j-1.
The single-block test (and the certificate at 47) exclude this. -/
theorem main : H1 → H2 → OMA.R_oeis_a159629_R1_H2_R1.H1 := by
  classical
  intro one two y h1 hy htail blocks
  by_contra no
  have bound := shallow two y h1 hy blocks no
  obtain ⟨T, hT⟩ := htail
  let k := Nat.findGreatest (fun r => y r = 2*r) T
  have hT' : 1 < T := by
    by_contra! hh
    have := hT 1 hh
    omega
  have hk : 1 ≤ k := Nat.le_findGreatest hT'.le (by simpa using h1)
  have hit : y k = 2*k := Nat.findGreatest_spec (P := fun r => y r = 2*r) hT'.le (by simpa using h1)
  have tail (j : ℕ) (hj : k < j) : y j = 2*j-1 := by
    have b := bound j (by omega)
    have u := (hy j (by omega)).2
    by_cases h : j ≤ T
    · by_contra bad
      have he : y j = 2*j := by omega
      exact hj.not_ge (Nat.le_findGreatest h he)
    · have := hT j (by omega)
      omega
  have step (j : ℕ) (hj : k ≤ j) : y (j+1) = 2*j+1 := by
    rw [tail (j+1) (by omega)]
    omega
  have notShort (j : ℕ) (hj : k < j)
      (h : ∃ g : ℕ → ℕ, (2*j)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j+1)^2 ∧
        ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) : False := by
    have ht := tail j hj
    refine no ⟨j, by omega, by omega, ?_⟩
    rwa [show y j+1 = 2*j by omega, step j hj.le]
  have late : 47 ≤ k := by
    by_contra! he
    exact notShort 47 he finite_matches.1
  have crossing := blocks k hk
  rw [hit, step k le_rfl] at crossing
  obtain ⟨j,hj, hs | hf⟩ := one k late crossing
  · exact notShort j hj hs
  · apply hf
    have h := blocks j (by omega)
    rwa [tail j hj, step j hj.le] at h


/-- Conversely, an upper crossing followed only by full fits and no
further upper crossing would give an explicit path with no spare rank. -/
theorem one_necessary (goal : OMA.R_oeis_a159629_R1_H2_R1.H1) : H1 := by
  intro K hK crossing
  by_contra fail
  have full (k : ℕ) (hk : K < k) :
      ∃ g : ℕ → ℕ, (2*k-1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
        ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
    by_contra h
    exact fail ⟨k,hk,Or.inr h⟩
  let y := fun k => if k ≤ K then 2*k else 2*k-1
  have hy1 : y 1 = 2 := by simp [y, show 1 ≤ K by omega]
  have hy (k : ℕ) (_ : 1 ≤ k) : y k < y (k+1) ∧ y k ≤ 2*k := by
    unfold y
    split_ifs <;> omega
  have ht : ∃ T, ∀ k ≥ T, y k < 2*k := by
    refine ⟨K+1, ?_⟩
    intro k hk
    unfold y
    split <;> omega
  have tail (k : ℕ) (hk : K ≤ k) : y (k+1) = 2*k+1 := by
    unfold y
    split <;> omega
  have blocks : ∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
    intro k hk
    rcases lt_trichotomy k K with hlt | rfl | hgt
    · simp only [y, if_pos hlt.le, if_pos (show k+1 ≤ K by omega)]
      exact ⟨fun i => 4*i, by nlinarith, by nlinarith,
        fun i _ _ => ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (by decide : 0 < 4), c_four_mul _⟩⟩
    · rw [tail k le_rfl]
      simpa only [y, if_pos le_rfl] using crossing
    · rw [tail k hgt.le]
      simpa only [y, if_neg hgt.not_ge] using full k hgt
  obtain ⟨k, _, hl, g, hg, hend, hs⟩ := goal y hy1 hy ht blocks
  have hgt : K < k := by unfold y at hl; split at hl <;> omega
  have he : y k+1 = 2*k := by unfold y; split <;> omega
  rw [he] at hg
  rw [tail k hgt.le] at hend
  exact fail ⟨k, hgt, Or.inl ⟨g, hg, hend, hs⟩⟩


/-- The ordinary greedy walk has the smallest endpoint even when
compared against a finite match that starts somewhere in its middle. -/
private theorem follow (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (v : ℕ → ℕ)
    (hs : seq 4 (a-1) ≤ v a)
    (hv : ∀ i, a ≤ i → i < b → v i < v (i+1) ∧ c (v (i+1)) = c (i+1)) :
    seq 4 (b-1) ≤ v b := by
  induction b, hab using Nat.le_induction with
  | base => exact hs
  | succ b hb ih =>
    have h := (ih (fun i hi hi' => hv i hi (by omega))).trans_lt (hv b hb (by omega)).1
    have hh : c (v (b+1)) = c (b-1+2) := by
      rw [show b-1+2 = b+1 by omega]
      exact (hv b hb (by omega)).2
    rw [show b+1-1 = b-1+1 by omega, seq]
    exact Nat.sInf_le (show v (b+1) ∈ {x : ℕ | seq 4 (b-1) < x ∧ c x = c (b-1+2)} from ⟨h,hh⟩)

/-- Extend a descent from the doubled boundary by following the base
walk, so the comparison can be made at a later square input. -/
private theorem descent (goal : OMA.R_oeis_a159629_R1_H2_R1.H1) (j : ℕ) (hj : 1 ≤ j) :
    ∃ m > j+1, ∃ f : ℕ → ℕ, (2*j)^2 ≤ f (j^2) ∧
      (∀ i, j^2 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1)) ∧
      f (m^2) ≤ seq 4 (m^2-1) := by
  have hj2 : 1 ≤ j^2 := Nat.one_le_pow _ _ hj
  have descend := OMA.R_oeis_a159629_R1_H2_R1.main goal arithmetic
  obtain ⟨l, hl, f, fs, fe, steps⟩ := descend (j^2-1)
  let m := l+j+2
  have hm : j+1 < m := by unfold m; omega
  have hm' : l+1 < m^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) m
    unfold m at *
    omega
  let F := fun i => if i ≤ l+1 then f (i-1) else seq 4 (i-1)
  refine ⟨m, hm, F, ?_, ?_, ?_⟩
  · rw [show j^2-1+1 = j^2 by omega] at fs
    simp only [F, if_pos (show j^2 ≤ l+1 by omega)]
    exact le_trans (by nlinarith : (2*j)^2 ≤ 4*j^2) fs
  · intro i hi _
    by_cases hli : i+1 ≤ l+1
    · have st := steps (i-1) (by omega) (by omega)
      rw [show i-1+1 = i by omega, show i-1+2 = i+1 by omega] at st
      simpa only [F, if_pos hli, if_pos (show i ≤ l+1 by omega), Nat.add_sub_cancel] using st
    · obtain ⟨hstep,hcol,_⟩ := OMA.R_oeis_a159629_R1_H2_R1.base_step arithmetic i (by omega)
      simp only [F, if_neg hli, Nat.add_sub_cancel]
      refine ⟨?_, hcol⟩
      split
      · have : i = l+1 := by omega
        subst i
        rw [Nat.add_sub_cancel] at hstep ⊢
        exact fe.trans_lt hstep
      · exact hstep
  · simp only [F, if_neg hm'.not_ge, le_refl]

/-- Necessity of the deletion test. Start the descent from 4j² at
input j², then continue on the greedy walk after it catches up. The
prefix and the one-block fit ensure that the other walk, starting at
4j² at input (j+1)², cannot go below that same greedy walk. -/
theorem two_necessary (goal : OMA.R_oeis_a159629_R1_H2_R1.H1) : H2 := by
  intro j hj startMatch lower
  obtain ⟨p, hp, hp', ps⟩ := startMatch
  obtain ⟨g, hg, hg', gs⟩ := lower
  have hj2 : 1 ≤ j^2 := by exact Nat.one_le_pow _ _ hj
  have js : j^2 < (j+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have start : seq 4 (1-1) ≤ p 1 := by change 4 ≤ p 1; exact hp
  have bp := follow 1 (j^2) le_rfl hj2 p start ps
  have bg := follow (j^2) ((j+1)^2) hj2 js.le g (bp.trans (hp'.trans hg)) gs
  obtain ⟨m, hm, f, fs, steps, last⟩ := descent goal j hj
  refine ⟨m,hm,f,fs,steps,?_⟩
  intro v hv vs
  exact last.trans (follow ((j+1)^2) (m^2) (by omega) (Nat.pow_le_pow_left hm.le 2) v
    (bg.trans (hg'.trans hv)) vs)

/-- The two tests are necessary as well as jointly sufficient. -/
theorem criterion : OMA.R_oeis_a159629_R1_H2_R1.H1 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨one_necessary h, two_necessary h⟩, fun h => main h.1 h.2⟩


/-- One horizon, simultaneously for *all* cuts starting between ranks
154 and 157 at input 79². No monotonicity assumptions on r are needed.
The two alternatives say either the upper start fits below the next
cut or even the lower start fails. Thus any single persistent separating
cut would refute the step. -/
theorem uniform_barrier (goal : OMA.R_oeis_a159629_R1_H2_R1.H1) :
    ∃ m > 79, ∀ r : ℕ → ℕ, 154 ≤ r 79 → r 79 ≤ 157 →
      ∃ k, 79 ≤ k ∧ k < m ∧
        ((∃ g : ℕ → ℕ, (r k+1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (r (k+1))^2 ∧
            ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∨
        ¬ (∃ g : ℕ → ℕ, (r k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (r (k+1))^2 ∧
            ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))) := by
  obtain ⟨p, hp, hp', ps⟩ := finite_matches.2
  have early : seq 4 (1225-1) ≤ 4900 :=
    (OMA.R_oeis_a159629_R1_H2_R1.base_step arithmetic 1224 (by decide)).2.2
  have init := (follow 1225 6241 (by decide) (by decide) p (early.trans hp) ps).trans hp'
  obtain ⟨m, hm, f, start, fs, last⟩ := descent goal 79 (by decide)
  refine ⟨m, by omega, ?_⟩
  intro r hr hr'
  by_contra fail
  have separated (k : ℕ) (hk : 79 ≤ k) : k ≤ m →
      seq 4 (k^2-1) ≤ (r k)^2 ∧ (r k + 1)^2 ≤ f (k^2) := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact ⟨init.trans (Nat.pow_le_pow_left hr 2),
        (Nat.pow_le_pow_left (show r 79+1 ≤ 2*79 by omega) 2).trans start⟩
    | succ k hk ih =>
      intro hkm
      obtain ⟨bot,top⟩ := ih (by omega)
      have lo := Nat.pow_le_pow_left hk 2
      have hi := Nat.pow_le_pow_left hkm 2
      have step : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      constructor
      · by_contra bad
        apply fail
        refine ⟨k,hk,hkm,Or.inr ?_⟩
        rintro ⟨g,hg,hend,gs⟩
        exact bad ((follow _ _ (by omega) step.le g (bot.trans hg) gs).trans hend)
      · have strict : (r (k+1))^2 < f ((k+1)^2) := by
          by_contra! bad
          exact fail ⟨k,hk,hkm,Or.inl ⟨f,top,bad,
            fun i h h' => fs i (lo.trans h) (h'.trans_le hi)⟩⟩
        have hc := (fs ((k+1)^2-1) (by omega) (by omega)).2
        rw [Nat.sub_add_cancel (show 1 ≤ (k+1)^2 by omega)] at hc
        exact clearance _ _ _ (by omega : 1 ≤ k+1) hc strict
  obtain ⟨a,b⟩ := separated m (by omega) le_rfl
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self (r m)) (by decide : 2 ≠ 0)).not_ge
    (b.trans (last.trans a))

/-- In particular four parallel strips have to break, each at its own
index before the common horizon. Each test uses just one source block.
Putting d = 0 recovers the original two-rank comparison on this tail. -/
theorem four_strips (goal : OMA.R_oeis_a159629_R1_H2_R1.H1) :
    ∃ m > 79, ∀ d : ℕ, d < 4 → ∃ k, 79 ≤ k ∧ k < m ∧
      ((∃ g : ℕ → ℕ, (2*k-d)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1-d)^2 ∧
          ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∨
      ¬ (∃ g : ℕ → ℕ, (2*k-1-d)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1-d)^2 ∧
          ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))) := by
  obtain ⟨m,hm,cut⟩ := uniform_barrier goal
  refine ⟨m,hm,?_⟩
  intro d hd
  obtain ⟨k,hk,hkm,h⟩ := cut (fun i => 2*i-1-d) (by dsimp; omega) (by dsimp; omega)
  rw [show 2*k-1-d+1 = 2*k-d by omega, show 2*(k+1)-1-d = 2*k+1-d by omega] at h
  exact ⟨k,hk,hkm,h⟩

end OMA.R_oeis_a159629_R1_H2_R1_H1_R1
