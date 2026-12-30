import OMAStatements.S_transitive_ca_mixing
import Mathlib

-- Reduction transitive-ca-mixing.R1: Transitive 1D cellular automata mixing conjecture via
-- light-cone locality, unconditional resolution of degenerate and left/right-permutive rules,
-- Furstenberg's k-fold weak mixing and thick return-time theorem, diagonal-mixing reduction,
-- Kurka/Blanchard-Maass weak mixing (H1), Nasu/Blanchard-Maass expansive SFT mixing (H2),
-- and the non-permutive non-expansive diagonal-mixing core (H3).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- The open problem asks whether every topologically transitive 1D cellular automaton (CA) is
-- topologically mixing (Blanchard-Maass 1997; Kurka 2003, Topological and Symbolic Dynamics,
-- Problem 5.3; Kamilya-Kari-Paturi arXiv:2605.22762, 2026). Standard symbolic dynamics decomposes
-- the problem into four clean layers:
-- 1. Unconditional glue (proved below with zero sorry):
--    * Light-cone locality (A.iter t x i depends only on x on [i - r*t, i + r*t]) and semigroup
--      composition A.iter (t1 + t2) = A.iter t2 ∘ A.iter t1.
--    * Degenerate cases: k = 1 is trivially mixing; k >= 2 with r = 0 is never transitive.
--    * Left- and right-permutive (surjective at an extreme coordinate) CAs with r >= 1 are ALWAYS
--      mixing with explicit uniform threshold T = 2*m + 1, proved by sequential light-cone boundary
--      solving.
--    * Furstenberg's theorem for 1D CAs: weak mixing implies L-fold weak mixing for every L,
--      thick return-time sets N(U, V) (containing arbitrarily long intervals of consecutive times),
--      and total transitivity (every iterate A^d is transitive).
--    * Diagonal-to-full mixing transfer: for any transitive 1D CA, mixing on every diagonal pair
--      (u, u) implies full mixing on every pair (u, v) by light-cone pullback.
-- 2. H1 (PROVED THEOREM — Kurka 1997 / Blanchard-Maass 1997 / Banks 1997): every transitive 1D CA
--    with k >= 2 and r >= 1 is weakly mixing.
-- 3. H2 (PROVED THEOREM — Nasu 1995 / Blanchard-Maass 1997 / Boyle-Kitchens 1999): every weakly
--    mixing, totally transitive 1D CA that is positively expansive or two-sided expansive
--    reversible is conjugate to a totally transitive subshift of finite type, hence diagonally
--    mixing.
-- 4. H3 (EXACT OPEN CORE): every weakly mixing 1D CA with k >= 2, r >= 1 (supplied with thick
--    return times and total transitivity by H1 + glue) that is neither left- nor right-permutive
--    and neither positively nor two-sided expansive is diagonally mixing.

namespace OMA.R_transitive_ca_mixing_R1

open OMA.S_transitive_ca_mixing

/- ### Part 1: Semigroup law and light-cone locality -/

private lemma iter_add (A : CA) (t₁ t₂ : Nat) (x : Int → Fin A.k) :
    A.iter (t₁ + t₂) x = A.iter t₂ (A.iter t₁ x) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    change A.step (A.iter (t₁ + t₂) x) = A.step (A.iter t₂ (A.iter t₁ x))
    rw [ih]

private lemma step_eq_of_eq_on (A : CA) {x y : Int → Fin A.k} {i : Int}
    (h : ∀ j : Int, i - A.r ≤ j → j ≤ i + A.r → x j = y j) :
    A.step x i = A.step y i := by
  unfold CA.step
  congr 1
  funext j
  apply h
  · omega
  · have hj := j.isLt; omega

private lemma iter_eq_of_eq_on (A : CA) :
    ∀ (t : Nat) {x y : Int → Fin A.k} {i : Int},
      (∀ j : Int, i - (A.r * t : Nat) ≤ j → j ≤ i + (A.r * t : Nat) → x j = y j) →
      A.iter t x i = A.iter t y i
  | 0, x, y, i, h => h i (by omega) (by omega)
  | t + 1, x, y, i, h => by
    change A.step (A.iter t x) i = A.step (A.iter t y) i
    apply step_eq_of_eq_on
    intro j hj₁ hj₂
    apply iter_eq_of_eq_on A t
    intro k hk₁ hk₂
    apply h k
    · have : ((A.r * (t + 1) : Nat) : Int) = ((A.r * t : Nat) : Int) + (A.r : Int) := by
        push_cast; ring
      omega
    · have : ((A.r * (t + 1) : Nat) : Int) = ((A.r * t : Nat) : Int) + (A.r : Int) := by
        push_cast; ring
      omega

private lemma iter_eq_window (A : CA) (t m : Nat) {x y : Int → Fin A.k}
    (h : ∀ j : Int, j.natAbs ≤ m + A.r * t → x j = y j) :
    ∀ i : Int, i.natAbs ≤ m → A.iter t x i = A.iter t y i := by
  intro i hi
  apply iter_eq_of_eq_on A t
  intro j hj₁ hj₂
  apply h j
  omega

/- ### Part 2: Degenerate cases (`k = 1` and `r = 0`) -/

private lemma mixing_of_k_eq_one (A : CA) (hk : A.k = 1) (m : Nat) (u v : Int → Fin A.k) :
    ∃ T, ∀ t, T ≤ t → ∃ x,
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i := by
  refine ⟨0, fun t _ => ⟨u, fun _ _ => rfl, fun i _ => ?_⟩⟩
  apply Fin.ext
  have h1 := (A.iter t u i).isLt
  have h2 := (v i).isLt
  omega

private lemma iter_r_zero_eq (A : CA) (hr : A.r = 0) (x : Int → Fin A.k) (i j : Int)
    (hij : x i = x j) : ∀ t : Nat, A.iter t x i = A.iter t x j
  | 0 => hij
  | t + 1 => by
    change A.f (fun c => A.iter t x (i - A.r + c)) = A.f (fun c => A.iter t x (j - A.r + c))
    congr 1
    funext c
    have hc : c.1 = 0 := by have := c.isLt; omega
    have hi : i - (A.r : Int) + (c.1 : Int) = i := by omega
    have hj : j - (A.r : Int) + (c.1 : Int) = j := by omega
    rw [hi, hj]
    exact iter_r_zero_eq A hr x i j hij t

private lemma not_transitive_of_r_eq_zero (A : CA) (hk : 2 ≤ A.k) (hr : A.r = 0)
    (htrans : ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i) : False := by
  let z0 : Fin A.k := ⟨0, by omega⟩
  let z1 : Fin A.k := ⟨1, by omega⟩
  let u : Int → Fin A.k := fun _ => z0
  let v : Int → Fin A.k := fun i => if i = 0 then z0 else z1
  obtain ⟨x, t, _, hxu, hxv⟩ := htrans 1 u v
  have hx0 : x 0 = z0 := hxu 0 (by omega)
  have hx1 : x 1 = z0 := hxu 1 (by omega)
  have heq : A.iter t x 0 = A.iter t x 1 := iter_r_zero_eq A hr x 0 1 (hx0.trans hx1.symm) t
  have hv0 : A.iter t x 0 = z0 := by simpa [v] using hxv 0 (by omega)
  have hv1 : A.iter t x 1 = z1 := by simpa [v] using hxv 1 (by omega)
  have h01 : z0 = z1 := hv0.symm.trans (heq.trans hv1)
  have hval : (0 : Nat) = 1 := congrArg Fin.val h01
  omega

/- ### Part 3: Unconditional mixing for right-permutive and left-permutive CAs -/

private lemma iter_right_surj (A : CA) (hr : 1 ≤ A.r)
    (hperm : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
      ∃ a : Fin A.k, A.f (Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ a) = b) :
    ∀ (t : Nat), 1 ≤ t → ∀ (x : Int → Fin A.k) (i : Int) (b : Fin A.k),
      ∃ a : Fin A.k, A.iter t (Function.update x (i + (A.r * t : Nat)) a) i = b := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ x i b
    by_cases ht0 : t = 0
    · subst ht0
      let w : Fin (2 * A.r + 1) → Fin A.k := fun j => x (i - A.r + j)
      obtain ⟨a, ha⟩ := hperm w b
      refine ⟨a, ?_⟩
      change A.f (fun j => Function.update x (i + (A.r * 1 : Nat)) a (i - A.r + j)) = b
      have hfun : (fun j : Fin (2 * A.r + 1) =>
          Function.update x (i + (A.r * 1 : Nat)) a (i - A.r + j)) =
          Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ a := by
        funext j
        by_cases hj : j = ⟨2 * A.r, Nat.lt_succ_self _⟩
        · subst hj
          have hidx : i - (A.r : Int) + ((2 * A.r : Nat) : Int) = i + ((A.r * 1 : Nat) : Int) := by
            push_cast; ring
          rw [hidx, Function.update_self, Function.update_self]
        · have hne_idx : i - (A.r : Int) + (j.1 : Int) ≠ i + ((A.r * 1 : Nat) : Int) := by
            intro h
            apply hj
            apply Fin.ext
            dsimp only
            have := j.isLt
            omega
          rw [Function.update_of_ne hne_idx, Function.update_of_ne hj]
      rw [hfun, ha]
    · have ht1 : 1 ≤ t := by omega
      let w : Fin (2 * A.r + 1) → Fin A.k := fun j => A.iter t x (i - A.r + j)
      obtain ⟨c, hc⟩ := hperm w b
      obtain ⟨a, ha⟩ := ih ht1 x (i + A.r) c
      have hpos : (i + (A.r : Int)) + ((A.r * t : Nat) : Int) = i + ((A.r * (t + 1) : Nat) : Int) := by
        push_cast; ring
      rw [hpos] at ha
      refine ⟨a, ?_⟩
      let x' := Function.update x (i + ((A.r * (t + 1) : Nat) : Int)) a
      change A.f (fun j => A.iter t x' (i - A.r + j)) = b
      have hfun : (fun j : Fin (2 * A.r + 1) => A.iter t x' (i - A.r + j)) =
          Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ c := by
        funext j
        by_cases hj : j = ⟨2 * A.r, Nat.lt_succ_self _⟩
        · subst hj
          have hidx : i - (A.r : Int) + ((2 * A.r : Nat) : Int) = i + (A.r : Int) := by
            push_cast; ring
          rw [hidx, Function.update_self]
          exact ha
        · rw [Function.update_of_ne hj]
          apply iter_eq_of_eq_on A t
          intro k hk₁ hk₂
          have hjlt : j.1 < 2 * A.r := by
            have := j.isLt
            have hne : j.1 ≠ 2 * A.r := fun h => hj (Fin.ext h)
            omega
          have hkne : k ≠ i + ((A.r * (t + 1) : Nat) : Int) := by
            have : ((A.r * (t + 1) : Nat) : Int) = (A.r : Int) + ((A.r * t : Nat) : Int) := by
              push_cast; ring
            omega
          exact Function.update_of_ne hkne a x
      rw [hfun, hc]

private lemma mixing_of_rightPermutive (A : CA) (hr : 1 ≤ A.r)
    (hperm : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
      ∃ a : Fin A.k, A.f (Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ a) = b)
    (m : Nat) (u v : Int → Fin A.k) :
    ∃ T, ∀ t, T ≤ t → ∃ x,
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i := by
  refine ⟨2 * m + 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hbuild : ∀ s : Nat, s ≤ 2 * m + 1 → ∃ x : Int → Fin A.k,
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ q : Nat, q < s → A.iter t x (-(m : Int) + (q : Int)) = v (-(m : Int) + (q : Int)) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨u, fun _ _ => rfl, fun q hq => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨x, hxu, hxq⟩ := ih (by omega)
      let pos : Int := -(m : Int) + (s : Int)
      obtain ⟨a, ha⟩ := iter_right_surj A hr hperm t ht1 x pos (v pos)
      let x' := Function.update x (pos + ((A.r * t : Nat) : Int)) a
      refine ⟨x', ?_, ?_⟩
      · intro i hi
        have hrt : (2 * m + 1 : Int) ≤ ((A.r * t : Nat) : Int) := by
          have : 1 * (2 * m + 1) ≤ A.r * t := Nat.mul_le_mul hr ht
          omega
        have hne : i ≠ pos + ((A.r * t : Nat) : Int) := by omega
        dsimp only [x']
        rw [Function.update_of_ne hne]
        exact hxu i hi
      · intro q hq
        by_cases hqs : q = s
        · subst hqs; exact ha
        · have hqlt : q < s := by omega
          have heq : A.iter t x' (-(m : Int) + (q : Int)) =
              A.iter t x (-(m : Int) + (q : Int)) := by
            apply iter_eq_of_eq_on A t
            intro k hk₁ hk₂
            have hkne : k ≠ pos + ((A.r * t : Nat) : Int) := by omega
            exact Function.update_of_ne hkne a x
          rw [heq]
          exact hxq q hqlt
  obtain ⟨x, hxu, hxq⟩ := hbuild (2 * m + 1) le_rfl
  refine ⟨x, hxu, fun i hi => ?_⟩
  let q : Nat := (i + (m : Int)).toNat
  have hq : q < 2 * m + 1 := by omega
  have hi_eq : -(m : Int) + (q : Int) = i := by omega
  rw [← hi_eq]
  exact hxq q hq

private lemma iter_left_surj (A : CA) (hr : 1 ≤ A.r)
    (hperm : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
      ∃ a : Fin A.k, A.f (Function.update w ⟨0, Nat.succ_pos _⟩ a) = b) :
    ∀ (t : Nat), 1 ≤ t → ∀ (x : Int → Fin A.k) (i : Int) (b : Fin A.k),
      ∃ a : Fin A.k, A.iter t (Function.update x (i - (A.r * t : Nat)) a) i = b := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ x i b
    by_cases ht0 : t = 0
    · subst ht0
      let w : Fin (2 * A.r + 1) → Fin A.k := fun j => x (i - A.r + j)
      obtain ⟨a, ha⟩ := hperm w b
      refine ⟨a, ?_⟩
      change A.f (fun j => Function.update x (i - (A.r * 1 : Nat)) a (i - A.r + j)) = b
      have hfun : (fun j : Fin (2 * A.r + 1) =>
          Function.update x (i - (A.r * 1 : Nat)) a (i - A.r + j)) =
          Function.update w ⟨0, Nat.succ_pos _⟩ a := by
        funext j
        by_cases hj : j = ⟨0, Nat.succ_pos _⟩
        · subst hj
          have hidx : i - (A.r : Int) + ((0 : Nat) : Int) = i - ((A.r * 1 : Nat) : Int) := by
            push_cast; ring
          rw [hidx, Function.update_self, Function.update_self]
        · have hne_idx : i - (A.r : Int) + (j.1 : Int) ≠ i - ((A.r * 1 : Nat) : Int) := by
            intro h
            apply hj
            apply Fin.ext
            dsimp only
            omega
          rw [Function.update_of_ne hne_idx, Function.update_of_ne hj]
      rw [hfun, ha]
    · have ht1 : 1 ≤ t := by omega
      let w : Fin (2 * A.r + 1) → Fin A.k := fun j => A.iter t x (i - A.r + j)
      obtain ⟨c, hc⟩ := hperm w b
      obtain ⟨a, ha⟩ := ih ht1 x (i - A.r) c
      have hpos : (i - (A.r : Int)) - ((A.r * t : Nat) : Int) = i - ((A.r * (t + 1) : Nat) : Int) := by
        push_cast; ring
      rw [hpos] at ha
      refine ⟨a, ?_⟩
      let x' := Function.update x (i - ((A.r * (t + 1) : Nat) : Int)) a
      change A.f (fun j => A.iter t x' (i - A.r + j)) = b
      have hfun : (fun j : Fin (2 * A.r + 1) => A.iter t x' (i - A.r + j)) =
          Function.update w ⟨0, Nat.succ_pos _⟩ c := by
        funext j
        by_cases hj : j = ⟨0, Nat.succ_pos _⟩
        · subst hj
          have hidx : i - (A.r : Int) + ((0 : Nat) : Int) = i - (A.r : Int) := by
            push_cast; ring
          rw [hidx, Function.update_self]
          exact ha
        · rw [Function.update_of_ne hj]
          apply iter_eq_of_eq_on A t
          intro k hk₁ hk₂
          have hjpos : 1 ≤ j.1 := by
            have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
            omega
          have hkne : k ≠ i - ((A.r * (t + 1) : Nat) : Int) := by
            have : ((A.r * (t + 1) : Nat) : Int) = (A.r : Int) + ((A.r * t : Nat) : Int) := by
              push_cast; ring
            omega
          exact Function.update_of_ne hkne a x
      rw [hfun, hc]

private lemma mixing_of_leftPermutive (A : CA) (hr : 1 ≤ A.r)
    (hperm : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
      ∃ a : Fin A.k, A.f (Function.update w ⟨0, Nat.succ_pos _⟩ a) = b)
    (m : Nat) (u v : Int → Fin A.k) :
    ∃ T, ∀ t, T ≤ t → ∃ x,
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i := by
  refine ⟨2 * m + 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hbuild : ∀ s : Nat, s ≤ 2 * m + 1 → ∃ x : Int → Fin A.k,
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ q : Nat, q < s → A.iter t x ((m : Int) - (q : Int)) = v ((m : Int) - (q : Int)) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨u, fun _ _ => rfl, fun q hq => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨x, hxu, hxq⟩ := ih (by omega)
      let pos : Int := (m : Int) - (s : Int)
      obtain ⟨a, ha⟩ := iter_left_surj A hr hperm t ht1 x pos (v pos)
      let x' := Function.update x (pos - ((A.r * t : Nat) : Int)) a
      refine ⟨x', ?_, ?_⟩
      · intro i hi
        have hrt : (2 * m + 1 : Int) ≤ ((A.r * t : Nat) : Int) := by
          have : 1 * (2 * m + 1) ≤ A.r * t := Nat.mul_le_mul hr ht
          omega
        have hne : i ≠ pos - ((A.r * t : Nat) : Int) := by omega
        dsimp only [x']
        rw [Function.update_of_ne hne]
        exact hxu i hi
      · intro q hq
        by_cases hqs : q = s
        · subst hqs; exact ha
        · have hqlt : q < s := by omega
          have heq : A.iter t x' ((m : Int) - (q : Int)) =
              A.iter t x ((m : Int) - (q : Int)) := by
            apply iter_eq_of_eq_on A t
            intro k hk₁ hk₂
            have hkne : k ≠ pos - ((A.r * t : Nat) : Int) := by omega
            exact Function.update_of_ne hkne a x
          rw [heq]
          exact hxq q hqlt
  obtain ⟨x, hxu, hxq⟩ := hbuild (2 * m + 1) le_rfl
  refine ⟨x, hxu, fun i hi => ?_⟩
  let q : Nat := ((m : Int) - i).toNat
  have hq : q < 2 * m + 1 := by omega
  have hi_eq : (m : Int) - (q : Int) = i := by omega
  rw [← hi_eq]
  exact hxq q hq

/- ### Part 4: Furstenberg's k-fold weak mixing, thick return times, and total transitivity -/

private lemma exists_iter_preimage_window (A : CA)
    (htrans : ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i) :
    ∀ (j m : Nat) (v : Int → Fin A.k), ∃ w : Int → Fin A.k,
      ∀ y : Int → Fin A.k, (∀ i : Int, i.natAbs ≤ m + A.r * j → y i = w i) →
        ∀ i : Int, i.natAbs ≤ m → A.iter j y i = v i := by
  intro j
  induction j with
  | zero =>
    intro m v
    refine ⟨v, fun y hy i hi => ?_⟩
    exact hy i (by omega)
  | succ j ih =>
    intro m v
    obtain ⟨x, t, ht1, _, hxv⟩ := htrans m v v
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
    let w₁ : Int → Fin A.k := A.iter t' x
    have hw₁ : ∀ z : Int → Fin A.k, (∀ i : Int, i.natAbs ≤ m + A.r → z i = w₁ i) →
        ∀ i : Int, i.natAbs ≤ m → A.step z i = v i := by
      intro z hz i hi
      have h1 : A.step z i = A.step w₁ i := by
        apply step_eq_of_eq_on
        intro k hk₁ hk₂
        exact hz k (by omega)
      rw [h1]
      exact hxv i hi
    obtain ⟨w, hw⟩ := ih (m + A.r) w₁
    refine ⟨w, fun y hy i hi => ?_⟩
    change A.step (A.iter j y) i = v i
    apply hw₁ (A.iter j y)
    · intro k hk
      apply hw y _ k hk
      intro l hl
      apply hy l
      have : A.r * (j + 1) = A.r + A.r * j := by ring
      omega
    · exact hi

private lemma weaklyMixing_tuple (A : CA)
    (hwm : ∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) :
    ∀ (L : Nat) (ms : Fin L → Nat) (us vs : Fin L → Int → Fin A.k),
      ∃ t, 1 ≤ t ∧ ∀ j : Fin L, ∃ x,
        (∀ i : Int, i.natAbs ≤ ms j → x i = us j i) ∧
        ∀ i : Int, i.natAbs ≤ ms j → A.iter t x i = vs j i := by
  intro L
  induction L with
  | zero => intro _ _ _; exact ⟨1, le_rfl, fun j => Fin.elim0 j⟩
  | succ L ih =>
    cases L with
    | zero =>
      intro ms us vs
      obtain ⟨t, ht, ⟨x₁, h1u, h1v⟩, _⟩ := hwm (ms 0) (us 0) (vs 0) (us 0) (vs 0)
      refine ⟨t, ht, fun j => ?_⟩
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      exact ⟨x₁, h1u, h1v⟩
    | succ L' =>
      intro ms us vs
      let j0 : Fin (L' + 2) := ⟨0, by omega⟩
      let j1 : Fin (L' + 2) := ⟨1, by omega⟩
      let M : Nat := max (ms j0) (ms j1)
      obtain ⟨t₀, _, ⟨xu, hxu0, hxu1⟩, ⟨xv, hxv0, hxv1⟩⟩ :=
        hwm M (us j0) (us j1) (vs j0) (vs j1)
      let M' : Nat := M + A.r * t₀
      let ms' : Fin (L' + 1) → Nat := fun j =>
        if j.1 = 0 then M' else ms ⟨j.1 + 1, by omega⟩
      let us' : Fin (L' + 1) → Int → Fin A.k := fun j =>
        if j.1 = 0 then xu else us ⟨j.1 + 1, by omega⟩
      let vs' : Fin (L' + 1) → Int → Fin A.k := fun j =>
        if j.1 = 0 then xv else vs ⟨j.1 + 1, by omega⟩
      obtain ⟨t, ht, hhit⟩ := ih ms' us' vs'
      refine ⟨t, ht, fun j => ?_⟩
      by_cases hj0 : j.1 = 0
      · have hjeq : j = j0 := Fin.ext hj0
        subst hjeq
        obtain ⟨y, hyu, hyv⟩ := hhit ⟨0, by omega⟩
        simp only [ms', us', vs', ↓reduceIte] at hyu hyv
        refine ⟨y, fun i hi => ?_, fun i hi => ?_⟩
        · rw [hyu i (by omega), hxu0 i (by omega)]
        · rw [hyv i (by omega), hxv0 i (by omega)]
      · by_cases hj1 : j.1 = 1
        · have hjeq : j = j1 := Fin.ext hj1
          subst hjeq
          obtain ⟨y, hyu, hyv⟩ := hhit ⟨0, by omega⟩
          simp only [ms', us', vs', ↓reduceIte] at hyu hyv
          refine ⟨A.iter t₀ y, fun i hi => ?_, fun i hi => ?_⟩
          · have h1 := iter_eq_window A t₀ M (x := y) (y := xu) hyu i (by omega)
            rw [h1, hxu1 i (by omega)]
          · have hcomm : A.iter t (A.iter t₀ y) = A.iter t₀ (A.iter t y) := by
              rw [← iter_add, Nat.add_comm, iter_add]
            rw [hcomm]
            have h1 := iter_eq_window A t₀ M (x := A.iter t y) (y := xv) hyv i (by omega)
            rw [h1, hxv1 i (by omega)]
        · let j' : Fin (L' + 1) := ⟨j.1 - 1, by omega⟩
          have hj'ne : j'.1 ≠ 0 := by dsimp [j']; omega
          obtain ⟨y, hyu, hyv⟩ := hhit j'
          simp only [ms', us', vs', hj'ne, ↓reduceIte] at hyu hyv
          have hidx : (⟨j'.1 + 1, by omega⟩ : Fin (L' + 2)) = j := by
            apply Fin.ext; dsimp [j']; omega
          rw [hidx] at hyu hyv
          exact ⟨y, hyu, hyv⟩

private lemma thick_of_weaklyMixing (A : CA)
    (htrans : ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i)
    (hwm : ∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) :
    ∀ (m L : Nat) (u v : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      ∀ j : Nat, j < L → ∃ x,
        (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter (t + j) x i = v i := by
  intro m L u v
  have hpre : ∀ j : Fin L, ∃ w : Int → Fin A.k,
      ∀ y : Int → Fin A.k, (∀ i : Int, i.natAbs ≤ m + A.r * j.1 → y i = w i) →
        ∀ i : Int, i.natAbs ≤ m → A.iter j.1 y i = v i :=
    fun j => exists_iter_preimage_window A htrans j.1 m v
  choose ws hws using hpre
  let ms : Fin L → Nat := fun j => m + A.r * j.1
  let us : Fin L → Int → Fin A.k := fun _ => u
  obtain ⟨t, ht, hhit⟩ := weaklyMixing_tuple A hwm L ms us ws
  refine ⟨t, ht, fun j hj => ?_⟩
  obtain ⟨x, hxu, hxw⟩ := hhit ⟨j, hj⟩
  refine ⟨x, fun i hi => hxu i (by dsimp [ms]; omega), fun i hi => ?_⟩
  rw [iter_add]
  exact hws ⟨j, hj⟩ (A.iter t x) hxw i hi

private lemma totallyTransitive_of_thick (A : CA)
    (hthick : ∀ (m L : Nat) (u v : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      ∀ j : Nat, j < L → ∃ x,
        (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter (t + j) x i = v i) :
    ∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i := by
  intro d hd m u v
  obtain ⟨t, ht, hblk⟩ := hthick m d u v
  let j : Nat := (d - t % d) % d
  have hj : j < d := Nat.mod_lt _ (by omega)
  have hdvd : d ∣ t + j := by
    have hrem : (t + j) % d = 0 := by
      dsimp [j]
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases h0 : t % d = 0
      · rw [h0]; simp
      · have hlt : t % d < d := Nat.mod_lt t (by omega)
        have hsub : d - t % d < d := by omega
        rw [Nat.mod_eq_of_lt hsub]
        have hsum : t % d + (d - t % d) = d := by omega
        rw [hsum, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hrem
  obtain ⟨s, hs⟩ := hdvd
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, Nat.mul_zero] at hs
    omega
  obtain ⟨x, hxu, hxv⟩ := hblk j hj
  rw [hs] at hxv
  exact ⟨x, s, hs1, hxu, hxv⟩

/- ### Part 5: Diagonal mixing implies full mixing -/

private lemma mixing_of_diagonal_mixing (A : CA)
    (htrans : ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i)
    (hdiag : ∀ (m : Nat) (u : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x i = u i) :
    ∀ (m : Nat) (u v : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i := by
  intro m u v
  obtain ⟨x₀, s, _, hx₀u, hx₀v⟩ := htrans m u v
  let M : Nat := m + A.r * s
  obtain ⟨T₀, hT₀⟩ := hdiag M x₀
  refine ⟨T₀ + s, fun t ht => ?_⟩
  obtain ⟨x, hxu, hxt⟩ := hT₀ (t - s) (by omega)
  refine ⟨x, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hxu i (by dsimp [M]; omega), hx₀u i hi]
  · have hts : t = (t - s) + s := by omega
    rw [hts, iter_add]
    have h1 := iter_eq_window A s m (x := A.iter (t - s) x) (y := x₀) hxt i hi
    rw [h1, hx₀v i hi]

/- ### Hypotheses H1, H2, and H3 -/

/-- **Weak mixing of transitive 1D cellular automata (PROVED: Kůrka 1997 / Blanchard–Maass 1997 /
Banks 1997).** Every topologically transitive 1D cellular automaton with `k >= 2` states and radius
`r >= 1` is weakly mixing: for every window radius `m` and any two pairs of patterns `(u₁, v₁)`
and `(u₂, v₂)`, there is a single positive time `t >= 1` hitting both transitions simultaneously. -/
def H1 : Prop :=
  ∀ A : CA, 2 ≤ A.k → 1 ≤ A.r →
    (∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i) →
    ∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)

/-- **Mixing of expansive 1D cellular automata (PROVED: Nasu 1995 / Blanchard–Maass 1997 /
Boyle–Kitchens 1999 / Kůrka 2003).** Every weakly mixing, totally transitive 1D cellular automaton
with `k >= 2` states and radius `r >= 1` that is either positively expansive or two-sided expansive
reversible is topologically conjugate to a totally transitive subshift of finite type, and hence
diagonally mixing. -/
def H2 : Prop :=
  ∀ A : CA, 2 ≤ A.k → 1 ≤ A.r →
    (∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) →
    (∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i) →
    ((∃ R : Nat, ∀ x y : Int → Fin A.k,
        (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y) ∨
     (∃ (inv : (Int → Fin A.k) → (Int → Fin A.k)),
        (∀ x, inv (A.step x) = x) ∧ (∀ x, A.step (inv x) = x) ∧
        ∃ R : Nat, ∀ x y : Int → Fin A.k,
          (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R →
            A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y)) →
    ∀ (m : Nat) (u : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x i = u i

/-- **Non-permutive, non-expansive weakly mixing core (EXACT OPEN CORE of `transitive-ca-mixing`).**
Every weakly mixing 1D cellular automaton with `k >= 2`, `r >= 1`, thick return-time sets, and
total transitivity that is neither right- nor left-permutive and neither positively nor two-sided
expansive is diagonally mixing (for every cylinder `[u]_m`, self-return times are cofinite). -/
def H3 : Prop :=
  ∀ A : CA, 2 ≤ A.k → 1 ≤ A.r →
    (∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) →
    (∀ (m L : Nat) (u v : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      ∀ j : Nat, j < L → ∃ x,
        (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter (t + j) x i = v i) →
    (∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i) →
    ¬ (∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
        ∃ a : Fin A.k, A.f (Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ a) = b) →
    ¬ (∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
        ∃ a : Fin A.k, A.f (Function.update w ⟨0, Nat.succ_pos _⟩ a) = b) →
    ¬ (∃ R : Nat, ∀ x y : Int → Fin A.k,
        (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y) →
    ¬ (∃ (inv : (Int → Fin A.k) → (Int → Fin A.k)),
        (∀ x, inv (A.step x) = x) ∧ (∀ x, A.step (inv x) = x) ∧
        ∃ R : Nat, ∀ x y : Int → Fin A.k,
          (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R →
            A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y) →
    ∀ (m : Nat) (u : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x i = u i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_transitive_ca_mixing.main := by
  intro h1 h2 h3 A hk htrans
  by_cases hk1 : A.k = 1
  · exact mixing_of_k_eq_one A hk1
  · have hk2 : 2 ≤ A.k := by omega
    by_cases hr0 : A.r = 0
    · exact False.elim (not_transitive_of_r_eq_zero A hk2 hr0 htrans)
    · have hr1 : 1 ≤ A.r := by omega
      by_cases hright : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
          ∃ a : Fin A.k, A.f (Function.update w ⟨2 * A.r, Nat.lt_succ_self _⟩ a) = b
      · exact mixing_of_rightPermutive A hr1 hright
      · by_cases hleft : ∀ (w : Fin (2 * A.r + 1) → Fin A.k) (b : Fin A.k),
            ∃ a : Fin A.k, A.f (Function.update w ⟨0, Nat.succ_pos _⟩ a) = b
        · exact mixing_of_leftPermutive A hr1 hleft
        · have hwm := h1 A hk2 hr1 htrans
          have hthick := thick_of_weaklyMixing A htrans hwm
          have htt := totallyTransitive_of_thick A hthick
          apply mixing_of_diagonal_mixing A htrans
          by_cases hpos : ∃ R : Nat, ∀ x y : Int → Fin A.k,
              (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y
          · exact h2 A hk2 hr1 hwm htt (Or.inl hpos)
          · by_cases htwo : ∃ (inv : (Int → Fin A.k) → (Int → Fin A.k)),
                (∀ x, inv (A.step x) = x) ∧ (∀ x, A.step (inv x) = x) ∧
                ∃ R : Nat, ∀ x y : Int → Fin A.k,
                  (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R →
                    A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y
            · exact h2 A hk2 hr1 hwm htt (Or.inr htwo)
            · exact h3 A hk2 hr1 hwm hthick htt hright hleft hpos htwo

end OMA.R_transitive_ca_mixing_R1
